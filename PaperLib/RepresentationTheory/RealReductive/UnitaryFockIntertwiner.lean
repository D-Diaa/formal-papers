module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bargmann-Segal Unitary Equivalence and Holomorphic Fock Space for Unitary Dual Pairs

This module develops the Bargmann-Segal unitary intertwiner from the Schrodinger $L^2$ model to
the bigraded holomorphic Fock space for $(\mathrm{U}(p, q), \mathrm{U}(r, r))$ ($m = p + q \ge 2$,
$r \ge 2$), the minimal weight $(p - q)$ $K$-type, the Siegel-Weil critical section at
$s_0 = (m - r) / 2$, Witt-tower compatibility, ground realizations, and sharpness counterexamples.

## Main declarations

* `UnitaryDualPair`, `indefMetric`, `majorantHermitian`, `compactEmbedUpq`, `compactEmbedUrr`,
  `siegelPolarization_finrank_real`: dual-pair forms, compact embeddings, and phase-space rank.
* `schrodingerGaussian`, `phaseVacuumWave`, `bargmannTransform`, `bargmannTransform_vacuum_eq_one`,
  `bargmannTransform_isometry`: Gaussian $\varphi_0$ and Bargmann-Segal Parseval isometry.
* `BigradedFockElement`, `fockBidegreeSubmodule`, `polyFockInner`, `detWeightChar`,
  `fockCompactAction_howeWeight`: bigraded Fock spaces and Howe $K$-type weight formula.
* `SiegelIwasawaFactor`, `siegelLeviEmbed`, `criticalPoint`, `siegelWeil_critical_intertwining`,
  `wittTowerStep_compatibility`: Siegel-Weil critical Iwasawa matching and Witt-tower shift.

## References

* R. Howe (1988), *The oscillator semigroup*, Proc. Sympos. Pure Math. **48**, AMS, 61-132, Sec. 12.
* G. B. Folland (1989), *Harmonic Analysis in Phase Space*, Princeton Univ. Press, Ch. 5.
-/

@[expose] public section

open MeasureTheory Complex
open scoped BigOperators Matrix

namespace RepresentationTheory.RealReductive.UnitaryFockIntertwiner

/-! ### 1. Real Unitary Dual Pair $(\mathrm{U}(p, q), \mathrm{U}(r, r))$ and Phase Space -/

/-- Signature $(p, q)$ and Siegel split-rank $r$ of $(\mathrm{U}(p, q), \mathrm{U}(r, r))$. -/
structure UnitaryDualPair where
  /-- Positive-definite Hermitian signature dimension count $p$. -/
  posDim : ℕ
  /-- Negative-definite Hermitian signature dimension count $q$. -/
  negDim : ℕ
  /-- Split skew-Hermitian rank $r$ of $\mathrm{U}(r, r)$. -/
  siegelRank : ℕ
/-- Total complex Hermitian dimension $m = p + q$ of the $(p, q)$ member of a dual pair. -/
def ambientDim (pair : UnitaryDualPair) : ℕ := pair.posDim + pair.negDim
/-- Relative Witt split rank $\min(p, q)$ of the indefinite unitary group $\mathrm{U}(p, q)$. -/
def wittSplitRank (pair : UnitaryDualPair) : ℕ := min pair.posDim pair.negDim
/-- Minimal scalar determinant weight $p - q \in \mathbb{Z}$ associated to signature $(p, q)$. -/
def scalarWeight (pair : UnitaryDualPair) : ℤ := (pair.posDim : ℤ) - (pair.negDim : ℤ)
/-- Real symplectic dimension $4 (p + q) r$ of the joint tensor phase space. -/
def symplecticRealDim (p : UnitaryDualPair) : ℕ := 4 * (p.posDim + p.negDim) * p.siegelRank
/-- Dimension bounds $m \ge 2$, $4mr \ge 16$, and $2\min(p, q) \le m$ for $m, r \ge 2$. -/
theorem dualPair_dimension_bounds (pair : UnitaryDualPair)
    (hm : 2 ≤ pair.posDim + pair.negDim) (hr : 2 ≤ pair.siegelRank) :
    2 ≤ ambientDim pair ∧ 16 ≤ symplecticRealDim pair ∧
      2 * wittSplitRank pair ≤ ambientDim pair := by
  refine ⟨hm, ?_, ?_⟩
  · dsimp [symplecticRealDim]
    nlinarith
  · dsimp [wittSplitRank, ambientDim]
    omega
/-- Diagonal indefinite Hermitian signature matrix $I_{p, q} = \mathrm{diag}(I_p, -I_q)$. -/
def indefMetric (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-(1 : Matrix (Fin q) (Fin q) ℂ))
/-- Indefinite Hermitian form of signature $(p, q)$ on $\mathbb{C}^p \oplus \mathbb{C}^q$. -/
def indefHermitianForm (p q : ℕ) (u v : (Fin p ⊕ Fin q) → ℂ) : ℂ := star u ⬝ᵥ (indefMetric p q *ᵥ v)
/-- Cartan majorant Hermitian form $H_{p, q}$ on $\mathbb{C}^p \oplus \mathbb{C}^q$. -/
def majorantHermitian (p q : ℕ) (u v : (Fin p ⊕ Fin q) → ℂ) : ℂ := star u ⬝ᵥ v
/-- The signature matrix $I_{p, q}$ is Hermitian, involutive, and has complex trace $p - q$. -/
theorem indefMetric_hermitian_trace (p q : ℕ) :
    (indefMetric p q).conjTranspose = indefMetric p q ∧
      indefMetric p q * indefMetric p q = 1 ∧
      Matrix.trace (indefMetric p q) = (p : ℂ) - (q : ℂ) := by
  refine ⟨by simp [indefMetric, Matrix.fromBlocks_conjTranspose],
    by simp [indefMetric, Matrix.fromBlocks_multiply], ?_⟩
  dsimp [indefMetric, Matrix.trace, Matrix.diag]
  simp [Fintype.sum_sum_type, sub_eq_add_neg]
/-- Cartan twist identity relating $H_{p, q}$ and the signature-$(p, q)$ Hermitian form. -/
theorem majorantHermitian_eq_cartanTwist (p q : ℕ) (u v : (Fin p ⊕ Fin q) → ℂ) :
    majorantHermitian p q u v = indefHermitianForm p q u (indefMetric p q *ᵥ v) := by
  have hsq := (indefMetric_hermitian_trace p q).2.1
  dsimp [majorantHermitian, indefHermitianForm]
  rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
private theorem majorantHermitian_self_re (p q : ℕ) (u : (Fin p ⊕ Fin q) → ℂ) :
    (majorantHermitian p q u u).re =
      (∑ i : Fin p, Complex.normSq (u (Sum.inl i))) +
        (∑ j : Fin q, Complex.normSq (u (Sum.inr j))) := by
  simp only [majorantHermitian, dotProduct, Fintype.sum_sum_type, Pi.star_apply,
    RCLike.star_def, Complex.add_re, Complex.re_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.normSq_eq_conj_mul_self, ofReal_re]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.normSq_eq_conj_mul_self, ofReal_re]
private theorem indefHermitianForm_self_re (p q : ℕ) (u : (Fin p ⊕ Fin q) → ℂ) :
    (indefHermitianForm p q u u).re =
      (∑ i : Fin p, Complex.normSq (u (Sum.inl i))) -
        (∑ j : Fin q, Complex.normSq (u (Sum.inr j))) := by
  have hmul : indefMetric p q *ᵥ u =
      Sum.elim (fun i ↦ u (Sum.inl i)) (fun j ↦ -u (Sum.inr j)) := by
    ext (i | j)
    · simp [indefMetric, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [indefMetric, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  rw [indefHermitianForm, hmul]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, RCLike.star_def, Sum.elim_inl,
    Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, Complex.add_re, Complex.neg_re,
    Complex.re_sum, sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.normSq_eq_conj_mul_self, ofReal_re]
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.normSq_eq_conj_mul_self, ofReal_re]
/-- Positive-definiteness of $H_{p, q}$ and majorant domination over the $(p, q)$ form. -/
theorem majorantHermitian_posDef_dom (p q : ℕ) (u : (Fin p ⊕ Fin q) → ℂ) :
    0 ≤ (majorantHermitian p q u u).re ∧
      (u ≠ 0 → 0 < (majorantHermitian p q u u).re) ∧
      |(indefHermitianForm p q u u).re| ≤ (majorantHermitian p q u u).re := by
  rw [majorantHermitian_self_re, indefHermitianForm_self_re]
  have hp : 0 ≤ ∑ i : Fin p, Complex.normSq (u (Sum.inl i)) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  have hq : 0 ≤ ∑ j : Fin q, Complex.normSq (u (Sum.inr j)) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  refine ⟨by linarith, fun hne ↦ ?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  by_contra hle
  push Not at hle
  have hp0 : ∑ i : Fin p, Complex.normSq (u (Sum.inl i)) = 0 := by linarith
  have hq0 : ∑ j : Fin q, Complex.normSq (u (Sum.inr j)) = 0 := by linarith
  apply hne
  ext (i | j)
  · exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Complex.normSq_nonneg (u (Sum.inl a)))).mp hp0 i (Finset.mem_univ i))
  · exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ Complex.normSq_nonneg (u (Sum.inr b)))).mp hq0 j (Finset.mem_univ j))
/-- Indefinite unitary subgroup $\mathrm{U}(p, q)$ preserving $I_{p, q}$. -/
def indefUnitarySubgroup (p q : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ) where
  carrier := { g | g.1.conjTranspose * indefMetric p q * g.1 = indefMetric p q }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (g.1 * h.1).conjTranspose * indefMetric p q * (g.1 * h.1) = indefMetric p q
    have ha : (g.1 * h.1).conjTranspose * indefMetric p q * (g.1 * h.1) =
        h.1.conjTranspose * (g.1.conjTranspose * indefMetric p q * g.1) * h.1 := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [ha, hg, hh]
  inv_mem' {g} hg := by
    change g⁻¹.1.conjTranspose * indefMetric p q * g⁻¹.1 = indefMetric p q
    have hm : g⁻¹.1.conjTranspose * (g.1.conjTranspose * indefMetric p q * g.1) * g⁻¹.1 =
        g⁻¹.1.conjTranspose * indefMetric p q * g⁻¹.1 := by rw [hg]
    have hl : g⁻¹.1.conjTranspose * g.1.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, g.mul_inv, Matrix.conjTranspose_one]
    have ha : g⁻¹.1.conjTranspose * (g.1.conjTranspose * indefMetric p q * g.1) * g⁻¹.1 =
        (g⁻¹.1.conjTranspose * g.1.conjTranspose) * indefMetric p q * (g.1 * g⁻¹.1) := by
      simp only [Matrix.mul_assoc]
    rw [← hm, ha, hl, g.mul_inv, Matrix.one_mul, Matrix.mul_one]
/-- Maximal compact block embedding $K_{p, q} \hookrightarrow \mathrm{U}(p, q)$. -/
def compactEmbedUpq (p q : ℕ) :
    Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ →*
      indefUnitarySubgroup p q where
  toFun k :=
    ⟨{ val := Matrix.fromBlocks k.1.1 0 0 k.2.1
       inv := Matrix.fromBlocks (star k.1.1) 0 0 (star k.2.1)
       val_inv := by simp [Matrix.fromBlocks_multiply, k.1.2.2, k.2.2.2, Matrix.fromBlocks_one]
       inv_val := by simp [Matrix.fromBlocks_multiply, k.1.2.1, k.2.2.1, Matrix.fromBlocks_one] },
     by
       change (Matrix.fromBlocks k.1.1 0 0 k.2.1).conjTranspose * indefMetric p q *
         Matrix.fromBlocks k.1.1 0 0 k.2.1 = indefMetric p q
       have hk1 : k.1.1.conjTranspose * k.1.1 = 1 := k.1.2.1
       have hk2 : k.2.1.conjTranspose * k.2.1 = 1 := k.2.2.1
       simp [indefMetric, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hk1, hk2]⟩
  map_one' := by
    ext i j
    simp [Matrix.fromBlocks_one]
  map_mul' a b := by
    ext i j
    simp [Units.val_mul, Matrix.fromBlocks_multiply]
/-- The compact block embedding `compactEmbedUpq` into `indefUnitarySubgroup` is injective. -/
theorem compactEmbedUpq_injective (p q : ℕ) :
    Function.Injective (compactEmbedUpq p q) ∧
      ∀ k, ((compactEmbedUpq p q k : indefUnitarySubgroup p q) :
        Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ).1 =
        Matrix.fromBlocks k.1.1 0 0 k.2.1 := by
  refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
  have hmat : Matrix.fromBlocks a.1.1 (0 : Matrix (Fin p) (Fin q) ℂ) 0 a.2.1 =
      Matrix.fromBlocks b.1.1 0 0 b.2.1 :=
    congr_arg (fun x : indefUnitarySubgroup p q ↦ x.1.1) hab
  ext i j
  · exact congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inl j)
  · exact congr_fun (congr_fun hmat (Sum.inr i)) (Sum.inr j)
/-- Standard split skew-Hermitian Siegel matrix $J_{\mathrm{split}, r}$ of signature $(r, r)$. -/
def splitSkewMatrix (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) ℂ) (-(1 : Matrix (Fin r) (Fin r) ℂ)) 0
/-- Skew-Hermitian symmetry and complex-structure square of $J_{\mathrm{split}, r}$. -/
theorem splitSkewMatrix_skew_and_sq (r : ℕ) :
    (splitSkewMatrix r).conjTranspose = -splitSkewMatrix r ∧
      splitSkewMatrix r * splitSkewMatrix r = -1 := by
  refine ⟨by simp [splitSkewMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg], ?_⟩
  rw [splitSkewMatrix, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.mul_zero, Matrix.mul_one]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp
/-- Quasi-split unitary subgroup $\mathrm{U}(r, r)$ preserving $J_{\mathrm{split}, r}$. -/
def splitUnitarySubgroup (r : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin r ⊕ Fin r) ℂ) where
  carrier := { g | g.1.conjTranspose * splitSkewMatrix r * g.1 = splitSkewMatrix r }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (g.1 * h.1).conjTranspose * splitSkewMatrix r * (g.1 * h.1) = splitSkewMatrix r
    have ha : (g.1 * h.1).conjTranspose * splitSkewMatrix r * (g.1 * h.1) =
        h.1.conjTranspose * (g.1.conjTranspose * splitSkewMatrix r * g.1) * h.1 := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [ha, hg, hh]
  inv_mem' {g} hg := by
    change g⁻¹.1.conjTranspose * splitSkewMatrix r * g⁻¹.1 = splitSkewMatrix r
    have hm : g⁻¹.1.conjTranspose * (g.1.conjTranspose * splitSkewMatrix r * g.1) * g⁻¹.1 =
        g⁻¹.1.conjTranspose * splitSkewMatrix r * g⁻¹.1 := by rw [hg]
    have hl : g⁻¹.1.conjTranspose * g.1.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, g.mul_inv, Matrix.conjTranspose_one]
    have ha : g⁻¹.1.conjTranspose * (g.1.conjTranspose * splitSkewMatrix r * g.1) * g⁻¹.1 =
        (g⁻¹.1.conjTranspose * g.1.conjTranspose) * splitSkewMatrix r * (g.1 * g⁻¹.1) := by
      simp only [Matrix.mul_assoc]
    rw [← hm, ha, hl, g.mul_inv, Matrix.one_mul, Matrix.mul_one]
/-- Cayley compact block matrix intertwining diagonal pairs with Siegel coordinates. -/
noncomputable def cayleyCompactMat {r : ℕ}
    (u₁ u₂ : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  ((1 / 2 : ℂ)) • Matrix.fromBlocks
    (u₁ + u₂) ((-Complex.I) • (u₁ - u₂)) (Complex.I • (u₁ - u₂)) (u₁ + u₂)
/-- Multiplicativity and unit preservation of `cayleyCompactMat`. -/
theorem cayleyCompactMat_mul_and_one {r : ℕ} (a₁ a₂ b₁ b₂ : Matrix (Fin r) (Fin r) ℂ) :
    cayleyCompactMat a₁ a₂ * cayleyCompactMat b₁ b₂ = cayleyCompactMat (a₁ * b₁) (a₂ * b₂) ∧
      cayleyCompactMat (1 : Matrix (Fin r) (Fin r) ℂ) 1 = 1 := by
  refine ⟨?_, ?_⟩
  · dsimp [cayleyCompactMat]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply,
      show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    ext (i₁ | i₂) (j₁ | j₂)
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_eq_mul]
      linear_combination -((1 / 4 : ℂ) * ((a₁ * b₁) i₁ j₁ - (a₁ * b₂) i₁ j₁ -
        (a₂ * b₁) i₁ j₁ + (a₂ * b₂) i₁ j₁)) * hI
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_eq_mul]
      linear_combination -((1 / 4 : ℂ) * ((a₁ * b₁) i₂ j₂ - (a₁ * b₂) i₂ j₂ -
        (a₂ * b₁) i₂ j₂ + (a₂ * b₂) i₂ j₂)) * hI
  · dsimp [cayleyCompactMat]
    rw [sub_self, smul_zero, smul_zero, ← two_smul ℂ (1 : Matrix (Fin r) (Fin r) ℂ),
      ← Matrix.fromBlocks_one]
    ext (i₁ | i₂) (j₁ | j₂)
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul]
      ring
    · simp
    · simp
    · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul]
      ring
private theorem cayleyCompactMat_conjTranspose {r : ℕ} (u₁ u₂ : Matrix (Fin r) (Fin r) ℂ) :
    (cayleyCompactMat u₁ u₂).conjTranspose =
      cayleyCompactMat u₁.conjTranspose u₂.conjTranspose := by
  dsimp [cayleyCompactMat]
  rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose,
    show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp]
  congr 1
  ext (i₁ | i₂) (j₁ | j₂)
  · simp [Matrix.conjTranspose_add]
  · simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  · simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  · simp [Matrix.conjTranspose_add]
/-- Cayley-polarized maximal compact embedding $K_{r, r} \hookrightarrow \mathrm{U}(r, r)$. -/
noncomputable def compactEmbedUrr (r : ℕ) :
    Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ →*
      splitUnitarySubgroup r where
  toFun u :=
    ⟨{ val := cayleyCompactMat u.1.1 u.2.1
       inv := cayleyCompactMat (star u.1.1) (star u.2.1)
       val_inv := by
         rw [(cayleyCompactMat_mul_and_one u.1.1 u.2.1 (star u.1.1) (star u.2.1)).1,
           u.1.2.2, u.2.2.2, (cayleyCompactMat_mul_and_one 1 1 1 1).2]
       inv_val := by
         rw [(cayleyCompactMat_mul_and_one (star u.1.1) (star u.2.1) u.1.1 u.2.1).1,
           u.1.2.1, u.2.2.1, (cayleyCompactMat_mul_and_one 1 1 1 1).2] },
     by
       change (cayleyCompactMat u.1.1 u.2.1).conjTranspose * splitSkewMatrix r *
         cayleyCompactMat u.1.1 u.2.1 = splitSkewMatrix r
       have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
       have hspec : splitSkewMatrix r = cayleyCompactMat (Complex.I • 1) ((-Complex.I) • 1) := by
         dsimp [cayleyCompactMat, splitSkewMatrix]
         ext (i₁ | i₂) (j₁ | j₂)
         · simp
         · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, smul_eq_mul]
           linear_combination (1 : Matrix (Fin r) (Fin r) ℂ) i₁ j₂ * hI2
         · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply,
             Matrix.neg_apply, smul_eq_mul]
           linear_combination -(1 : Matrix (Fin r) (Fin r) ℂ) i₂ j₁ * hI2
         · simp
       rw [cayleyCompactMat_conjTranspose, hspec,
         (cayleyCompactMat_mul_and_one u.1.1.conjTranspose u.2.1.conjTranspose
           (Complex.I • 1) ((-Complex.I) • 1)).1,
         (cayleyCompactMat_mul_and_one (u.1.1.conjTranspose * (Complex.I • 1))
           (u.2.1.conjTranspose * ((-Complex.I) • 1)) u.1.1 u.2.1).1]
       have hu1 : u.1.1.conjTranspose * (Complex.I • 1) * u.1.1 = Complex.I • 1 := by
         rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
           show u.1.1.conjTranspose = star u.1.1 from rfl, u.1.2.1]
       have hu2 : u.2.1.conjTranspose * ((-Complex.I) • 1) * u.2.1 = (-Complex.I) • 1 := by
         rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
           show u.2.1.conjTranspose = star u.2.1 from rfl, u.2.2.1]
       rw [hu1, hu2]⟩
  map_one' := by
    ext i j
    change cayleyCompactMat (1 : Matrix (Fin r) (Fin r) ℂ) 1 i j = _
    rw [(cayleyCompactMat_mul_and_one (1 : Matrix (Fin r) (Fin r) ℂ) 1 1 1).2]
    rfl
  map_mul' a b := by
    ext i j
    change cayleyCompactMat (a.1.1 * b.1.1) (a.2.1 * b.2.1) i j =
      (cayleyCompactMat a.1.1 a.2.1 * cayleyCompactMat b.1.1 b.2.1) i j
    rw [(cayleyCompactMat_mul_and_one a.1.1 a.2.1 b.1.1 b.2.1).1]
/-- The Cayley compact embedding `compactEmbedUrr` into `splitUnitarySubgroup` is injective. -/
theorem compactEmbedUrr_injective (r : ℕ) :
    Function.Injective (compactEmbedUrr r) ∧
      ∀ u, ((compactEmbedUrr r u : splitUnitarySubgroup r) :
        Matrix.GeneralLinearGroup (Fin r ⊕ Fin r) ℂ).1 = cayleyCompactMat u.1.1 u.2.1 := by
  refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
  have hmat : cayleyCompactMat a.1.1 a.2.1 = cayleyCompactMat b.1.1 b.2.1 :=
    congr_arg (fun x : splitUnitarySubgroup r ↦ x.1.1) hab
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  · have h11 := congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inl j)
    have h12 := congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inr j)
    dsimp [cayleyCompactMat] at h11 h12
    linear_combination h11 + Complex.I * h12 +
      ((1 / 2 : ℂ) * (a.1.1 i j - a.2.1 i j - b.1.1 i j + b.2.1 i j)) * hI2
  · have h11 := congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inl j)
    have h12 := congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inr j)
    dsimp [cayleyCompactMat] at h11 h12
    linear_combination h11 - Complex.I * h12 -
      ((1 / 2 : ℂ) * (a.1.1 i j - a.2.1 i j - b.1.1 i j + b.2.1 i j)) * hI2
/-- Real symplectic dimension $4(p+q)r$ of the Siegel polarization on $V_{\mathbb{R}}^r$. -/
theorem siegelPolarization_finrank_real
    (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (pair : UnitaryDualPair)
    (hV : Module.finrank ℝ V = 2 * ambientDim pair) (hE : Module.finrank ℂ E = ambientDim pair) :
    Module.finrank ℝ ((Fin pair.siegelRank → V) × (Fin pair.siegelRank → Module.Dual ℝ V)) =
        symplecticRealDim pair ∧
      Module.finrank ℂ (Fin pair.siegelRank → E) = ambientDim pair * pair.siegelRank := by
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Subspace.dual_finrank_eq, hV, ambientDim, symplecticRealDim]
    ring
  · rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hE]
    ring

/-! ### 2. Canonical Schrodinger Gaussian $\varphi_0$ and Bargmann-Segal Transform -/

/-- Majorant squared Frobenius norm $\|Z_+\|^2 + \|Z_-\|^2$ on matrix pairs. -/
def pairSqNorm {p q r : ℕ}
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) : ℝ :=
  (∑ i : Fin p, ∑ j : Fin r, Complex.normSq (Zpos i j)) +
    (∑ i : Fin q, ∑ j : Fin r, Complex.normSq (Zneg i j))
/-- Canonical majorant Gaussian $\varphi_0(Z_+, Z_-) = e^{-\pi(\|Z_+\|^2 + \|Z_-\|^2)}$. -/
noncomputable def schrodingerGaussian {p q r : ℕ}
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) : ℂ :=
  Complex.ofReal (Real.exp (-Real.pi * pairSqNorm Zpos Zneg))
/-- Evaluation of `schrodingerGaussian` at $(0, 0)$ equals $1$. -/
@[scoped simp] theorem schrodingerGaussian_zero (p q r : ℕ) :
    schrodingerGaussian (0 : Matrix (Fin p) (Fin r) ℂ) (0 : Matrix (Fin q) (Fin r) ℂ) = 1 := by
  simp [schrodingerGaussian, pairSqNorm]
private theorem unitary_mul_sum_normSq {n r : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (Z : Matrix (Fin n) (Fin r) ℂ) :
    (∑ i : Fin n, ∑ j : Fin r, Complex.normSq ((U.1 * Z) i j)) =
      ∑ i : Fin n, ∑ j : Fin r, Complex.normSq (Z i j) := by
  have htr : ∀ M : Matrix (Fin n) (Fin r) ℂ,
      (∑ i : Fin n, ∑ j : Fin r, (Complex.normSq (M i j) : ℂ)) =
        Matrix.trace (M.conjTranspose * M) := fun M ↦ by
    dsimp [Matrix.trace, Matrix.diag]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.normSq_eq_conj_mul_self]
  have hU : U.1.conjTranspose * U.1 = 1 := U.2.1
  have hceq : (∑ i : Fin n, ∑ j : Fin r, (Complex.normSq ((U.1 * Z) i j) : ℂ)) =
      ∑ i : Fin n, ∑ j : Fin r, (Complex.normSq (Z i j) : ℂ) := by
    rw [htr (U.1 * Z), htr Z, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.1.conjTranspose U.1 Z, hU, Matrix.one_mul]
  exact_mod_cast hceq
/-- Both `pairSqNorm` and `schrodingerGaussian` are invariant under $K_{p, q}$. -/
theorem schrodingerGaussian_invariant {p q r : ℕ}
    (k : Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ)
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) :
    pairSqNorm (k.1.1 * Zpos) (k.2.1 * Zneg) = pairSqNorm Zpos Zneg ∧
      schrodingerGaussian (k.1.1 * Zpos) (k.2.1 * Zneg) = schrodingerGaussian Zpos Zneg := by
  have hnorm : pairSqNorm (k.1.1 * Zpos) (k.2.1 * Zneg) = pairSqNorm Zpos Zneg := by
    simp only [pairSqNorm, unitary_mul_sum_normSq]
  exact ⟨hnorm, by simp only [schrodingerGaussian, hnorm]⟩
/-- Unit probability and $L^2$-wavefunction Gaussian integrals over $\mathbb{R}$. -/
theorem gaussian_real_unit_integrals :
    (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2)) = 1 ∧
      (∫ x : ℝ, ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * x ^ 2)) ^ 2) = 1 := by
  refine ⟨by rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one], ?_⟩
  have hsq : (fun x : ℝ ↦ ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * x ^ 2)) ^ 2) =
      fun x : ℝ ↦ ((2 : ℝ) ^ ((1 : ℝ) / 2)) * Real.exp (-(2 * Real.pi) * x ^ 2) := by
    ext x
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
    congr 1
    · norm_num
    · congr 1
      ring
  rw [hsq, MeasureTheory.integral_const_mul, integral_gaussian,
    show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero],
    Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
  norm_num
/-- Scaled-width phase Gaussian $\psi_{0, \sigma}(x) = (\sqrt{2})^{m r} e^{-\sigma \|x\|^2}$. -/
noncomputable def mismatchedPhaseGaussian (p q r : ℕ) (σ : ℝ)
    (x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ) : ℂ :=
  ((Real.sqrt 2 : ℂ) ^ ((p + q) * r)) * Complex.exp (-(σ : ℂ) * ∑ idx, (x idx : ℂ) ^ 2)
/-- Normalized $L^2$-unit Schrodinger vacuum wavefunction $\psi_0$ at width $\sigma = \pi$. -/
noncomputable def phaseVacuumWave {p q r : ℕ}
    (x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ) : ℂ :=
  mismatchedPhaseGaussian p q r Real.pi x
private theorem mismatchedPhaseGaussian_l2_sq (p q r : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ,
        starRingEnd ℂ (mismatchedPhaseGaussian p q r σ x) * mismatchedPhaseGaussian p q r σ x) =
      (((Real.pi / σ) ^ ((p + q) * r) : ℝ) : ℂ) := by
  have h2σ : 0 < (2 * (σ : ℂ)).re := by simp [hσ]
  have hprod : (fun x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ ↦
      starRingEnd ℂ (mismatchedPhaseGaussian p q r σ x) * mismatchedPhaseGaussian p q r σ x) =
      fun x ↦ ((2 : ℂ) ^ ((p + q) * r)) *
        Complex.exp (-(2 * (σ : ℂ)) * ∑ idx, (x idx : ℂ) ^ 2) := by
    ext x
    simp only [mismatchedPhaseGaussian, map_mul, map_pow, Complex.conj_ofReal]
    have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    rw [← Complex.exp_conj, show starRingEnd ℂ (-(σ : ℂ) * ∑ idx, (x idx : ℂ) ^ 2) =
      -(σ : ℂ) * ∑ idx, (x idx : ℂ) ^ 2 by simp [map_sum], mul_mul_mul_comm, ← mul_pow, hs2,
      ← Complex.exp_add]
    congr 2
    ring
  rw [hprod, MeasureTheory.integral_const_mul]
  have h2 := GaussianFourier.integral_cexp_neg_mul_sum_add
    (ι := (Fin p ⊕ Fin q) × Fin r × Fin 2) h2σ 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, Complex.exp_zero, mul_one] at h2
  have hcard : (Fintype.card ((Fin p ⊕ Fin q) × Fin r × Fin 2) : ℂ) / 2 =
      (((p + q) * r : ℕ) : ℂ) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hbase : (2 : ℂ) * ((Real.pi : ℂ) / (2 * (σ : ℂ))) = (((Real.pi / σ : ℝ) : ℂ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
  rw [h2, hcard, Complex.cpow_natCast, ← mul_pow, hbase, ← Complex.ofReal_pow]
/-- Product Gaussian probability and $L^2$-unit norm of $\psi_0$ over $\mathbb{R}^{2mr}$. -/
theorem phaseVacuumWave_unit_integrals (p q r : ℕ) :
    (∫ x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ,
        Complex.exp (-Real.pi * ∑ idx, (x idx : ℂ) ^ 2)) = 1 ∧
      (∫ x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ,
        starRingEnd ℂ (phaseVacuumWave x) * phaseVacuumWave x) = 1 := by
  have hpi : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · have h1 := GaussianFourier.integral_cexp_neg_mul_sum_add
      (ι := (Fin p ⊕ Fin q) × Fin r × Fin 2) hpi 0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, Complex.exp_zero, mul_one,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow] at h1
    exact h1
  · dsimp [phaseVacuumWave]
    rw [mismatchedPhaseGaussian_l2_sq p q r Real.pi_pos, div_self Real.pi_ne_zero, one_pow,
      Complex.ofReal_one]
/-- Bargmann-Segal integral kernel $A(z, x)$ on $\mathbb{R}^N$. -/
noncomputable def bargmannKernel {ι : Type*} [Fintype ι] (z : ι → ℂ) (x : ι → ℝ) : ℂ :=
  (((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * (∑ i, z i * (x i : ℂ)) -
      Real.pi * (∑ i, (x i : ℂ) ^ 2) - (Real.pi / 2 : ℂ) * (∑ i, z i ^ 2))
/-- Evaluating `bargmannKernel` at $(0, 0)$ yields $2^{N/4}$. -/
@[scoped simp] theorem bargmannKernel_zero_zero {ι : Type*} [Fintype ι] :
    bargmannKernel (0 : ι → ℂ) (0 : ι → ℝ) =
      (((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ) := by simp [bargmannKernel]
/-- Analytic Bargmann-Segal integral transform $(B f)(z) = \int_{\mathbb{R}^N} f(x) A(z, x)\,dx$. -/
noncomputable def bargmannTransform {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℂ) (z : ι → ℂ) : ℂ := ∫ x : ι → ℝ, f x * bargmannKernel z x
/-- Coherent Schrodinger wavepacket $\psi_{\bar w}(x) = A(\bar w, x)$ in $L^2(\mathbb{R}^N)$. -/
noncomputable def coherentWave {ι : Type*} [Fintype ι] (w : ι → ℂ) (x : ι → ℝ) : ℂ :=
  bargmannKernel (fun i ↦ starRingEnd ℂ (w i)) x
/-- Holomorphic Bargmann-Fock reproducing kernel $K(u, z) = \exp(\pi \sum_i \overline{u_i} z_i)$. -/
noncomputable def fockReproducingKernel {ι : Type*} [Fintype ι] (u z : ι → ℂ) : ℂ :=
  Complex.exp (Real.pi * ∑ i, starRingEnd ℂ (u i) * z i)
/-- At the origin $u = 0$, the Bargmann-Fock reproducing kernel is identically $1$. -/
@[scoped simp] theorem fockReproducingKernel_zero_left {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    fockReproducingKernel (0 : ι → ℂ) z = 1 := by simp [fockReproducingKernel]
private theorem two_rpow_quarter_sq_mul_half_cpow (N : ℕ) :
    ((((2 : ℝ) ^ ((N : ℝ) / 4) : ℝ) : ℂ) * (((2 : ℝ) ^ ((N : ℝ) / 4) : ℝ) : ℂ)) *
      ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ ((N : ℂ) / 2) = 1 := by
  have hdiv : (Real.pi : ℂ) / (2 * Real.pi : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hexp : ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hdiv, hexp, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 / 2)]
  norm_cast
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2),
    show (N : ℝ) / 4 + (N : ℝ) / 4 = (N : ℝ) / 2 by ring,
    ← Real.mul_rpow (by positivity) (by positivity)]
  norm_num
/-- Bargmann-Segal transform of coherent wavepacket $\psi_{\bar w}$ equals $K(w, z)$. -/
theorem bargmannTransform_coherentWave {ι : Type*} [Fintype ι] (w z : ι → ℂ) :
    bargmannTransform (coherentWave w) z = fockReproducingKernel w z := by
  have h2pi : 0 < (2 * Real.pi : ℂ).re := by simp [Real.pi_pos]
  let c : ι → ℂ := fun i ↦ 2 * Real.pi * (starRingEnd ℂ (w i) + z i)
  let pref : ℂ := ((((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ) *
    (((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ))
  let qexp : ℂ := -(Real.pi / 2 : ℂ) * ((∑ i, (starRingEnd ℂ (w i)) ^ 2) + (∑ i, z i ^ 2))
  have hint : (fun x : ι → ℝ ↦ coherentWave w x * bargmannKernel z x) =
      fun x ↦ (pref * Complex.exp qexp) *
        Complex.exp (-(2 * Real.pi : ℂ) * ∑ i, (x i : ℂ) ^ 2 + ∑ i, c i * (x i : ℂ)) := by
    ext x
    dsimp [coherentWave, bargmannKernel, c, pref, qexp]
    rw [mul_mul_mul_comm, ← Complex.exp_add, mul_assoc pref, ← Complex.exp_add]
    congr 2
    have hsum1 : 2 * (Real.pi : ℂ) * (∑ i, starRingEnd ℂ (w i) * (x i : ℂ)) +
        2 * (Real.pi : ℂ) * (∑ i, z i * (x i : ℂ)) =
        ∑ i, 2 * (Real.pi : ℂ) * (starRingEnd ℂ (w i) + z i) * (x i : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linear_combination hsum1
  dsimp [bargmannTransform]
  rw [hint, MeasureTheory.integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add h2pi c]
  have hpref := two_rpow_quarter_sq_mul_half_cpow (Fintype.card ι)
  let hpow : ℂ := ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ (Fintype.card ι / 2 : ℂ)
  let cTerm : ℂ := (∑ i, c i ^ 2) / (4 * (2 * Real.pi : ℂ))
  have hmul : (pref * Complex.exp qexp) * (hpow * Complex.exp cTerm) =
      Complex.exp (qexp + cTerm) := by
    rw [show (pref * Complex.exp qexp) * (hpow * Complex.exp cTerm) =
      (pref * hpow) * (Complex.exp qexp * Complex.exp cTerm) by ring, hpref, one_mul,
      ← Complex.exp_add]
  rw [hmul]
  dsimp [fockReproducingKernel, c, qexp, cTerm]
  congr 1
  have hexp2 : ∀ i : ι, (2 * (Real.pi : ℂ) * (starRingEnd ℂ (w i) + z i)) ^ 2 =
      4 * (Real.pi : ℂ) ^ 2 * ((starRingEnd ℂ (w i)) ^ 2 +
        2 * (starRingEnd ℂ (w i) * z i) + z i ^ 2) := fun i ↦ by ring
  simp_rw [hexp2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring
/-- The Bargmann-Segal transform carries the Schrodinger Gaussian vacuum $\psi_{\bar 0}$ to $1$. -/
theorem bargmannTransform_vacuum_eq_one {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    bargmannTransform (coherentWave (0 : ι → ℂ)) z = 1 := by
  rw [bargmannTransform_coherentWave, fockReproducingKernel_zero_left]
/-- On $\mathbb{R}^{2(p+q)r}$, `coherentWave 0` equals `phaseVacuumWave` and maps to $1$. -/
theorem bargmannTransform_phaseVacuumWave {p q r : ℕ}
    (z : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℂ) :
    coherentWave (0 : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℂ) =
        phaseVacuumWave (p := p) (q := q) (r := r) ∧
      bargmannTransform (phaseVacuumWave (p := p) (q := q) (r := r)) z = 1 := by
  have heq : coherentWave (0 : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℂ) =
      phaseVacuumWave (p := p) (q := q) (r := r) := by
    ext x
    dsimp [coherentWave, bargmannKernel, phaseVacuumWave, mismatchedPhaseGaussian]
    simp only [map_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      zero_sub, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
    congr 1
    · have hcard : (Fintype.card ((Fin p ⊕ Fin q) × Fin r × Fin 2) : ℝ) / 4 =
          (1 / 2 : ℝ) * (((p + q) * r : ℕ) : ℝ) := by
        simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_add, Nat.cast_ofNat]
        ring
      rw [hcard, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow,
        Real.rpow_natCast]
      push_cast
      rfl
    · congr 1
      ring
  exact ⟨heq, by rw [← heq, bargmannTransform_vacuum_eq_one]⟩
/-- Bargmann-Segal Parseval isometry equating Fock and $L^2$ inner products on coherent states. -/
theorem bargmannTransform_isometry {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    (∫ x : ι → ℝ, starRingEnd ℂ (coherentWave u x) * coherentWave w x) =
        fockReproducingKernel w u ∧
      (∫ xy : (ι ⊕ ι) → ℝ,
        starRingEnd ℂ (bargmannTransform (coherentWave u)
            (fun i ↦ (xy (Sum.inl i) : ℂ) + Complex.I * (xy (Sum.inr i) : ℂ))) *
          bargmannTransform (coherentWave w)
            (fun i ↦ (xy (Sum.inl i) : ℂ) + Complex.I * (xy (Sum.inr i) : ℂ)) *
          Complex.exp (-Real.pi * ∑ s, (xy s : ℂ) ^ 2)) =
        (∫ x : ι → ℝ, starRingEnd ℂ (coherentWave u x) * coherentWave w x) := by
  have hl2 : (∫ x : ι → ℝ, starRingEnd ℂ (coherentWave u x) * coherentWave w x) =
      fockReproducingKernel w u := by
    have hrew : (fun x : ι → ℝ ↦ starRingEnd ℂ (coherentWave u x) * coherentWave w x) =
        fun x ↦ coherentWave (fun i ↦ starRingEnd ℂ (u i)) x *
          bargmannKernel (fun i ↦ starRingEnd ℂ (w i)) x := by
      ext x
      congr 1
      dsimp [coherentWave, bargmannKernel]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [map_sum, map_ofNat]
    have hb := bargmannTransform_coherentWave
      (fun i ↦ starRingEnd ℂ (u i)) (fun i ↦ starRingEnd ℂ (w i))
    dsimp [bargmannTransform] at hb
    rw [hrew, hb]
    dsimp [fockReproducingKernel]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  refine ⟨hl2, ?_⟩
  rw [hl2]
  have hpi : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  let c : (ι ⊕ ι) → ℂ := Sum.elim (fun i ↦ (Real.pi : ℂ) * (u i + starRingEnd ℂ (w i)))
    (fun i ↦ (Real.pi : ℂ) * Complex.I * (starRingEnd ℂ (w i) - u i))
  let zOf (xy : (ι ⊕ ι) → ℝ) (i : ι) : ℂ := (xy (Sum.inl i) : ℂ) + Complex.I * (xy (Sum.inr i) : ℂ)
  have hfock : (fun xy : (ι ⊕ ι) → ℝ ↦
      starRingEnd ℂ (bargmannTransform (coherentWave u) (zOf xy)) *
        bargmannTransform (coherentWave w) (zOf xy) *
        Complex.exp (-Real.pi * ∑ s, (xy s : ℂ) ^ 2)) =
      fun xy ↦ Complex.exp (-(Real.pi : ℂ) * ∑ s, (xy s : ℂ) ^ 2 + ∑ s, c s * (xy s : ℂ)) := by
    ext xy
    simp_rw [bargmannTransform_coherentWave]
    dsimp [fockReproducingKernel, c, zOf]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_mul, Complex.conj_ofReal,
      map_sum, map_add, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Finset.mul_sum]
    have hlin : (∑ x, ↑Real.pi * (u x * (↑(xy (Sum.inl x)) + -Complex.I * ↑(xy (Sum.inr x))))) +
        (∑ x, ↑Real.pi * ((starRingEnd ℂ) (w x) *
          (↑(xy (Sum.inl x)) + Complex.I * ↑(xy (Sum.inr x))))) =
        (∑ x, ↑Real.pi * (u x + (starRingEnd ℂ) (w x)) * ↑(xy (Sum.inl x))) +
          (∑ x, ↑Real.pi * Complex.I * ((starRingEnd ℂ) (w x) - u x) * ↑(xy (Sum.inr x))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linear_combination hlin
  change (∫ xy : (ι ⊕ ι) → ℝ, starRingEnd ℂ (bargmannTransform (coherentWave u) (zOf xy)) *
    bargmannTransform (coherentWave w) (zOf xy) *
    Complex.exp (-Real.pi * ∑ s, (xy s : ℂ) ^ 2)) = fockReproducingKernel w u
  rw [hfock, GaussianFourier.integral_cexp_neg_mul_sum_add hpi c,
    div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul]
  dsimp [fockReproducingKernel, c]
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsq_sum : (∑ x : ι, (↑Real.pi * (u x + (starRingEnd ℂ) (w x))) ^ 2) +
      (∑ x : ι, (↑Real.pi * Complex.I * ((starRingEnd ℂ) (w x) - u x)) ^ 2) =
      4 * (Real.pi : ℂ) ^ 2 * ∑ x : ι, (starRingEnd ℂ) (w x) * u x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      linear_combination (Real.pi : ℂ) ^ 2 * ((starRingEnd ℂ) (w i) - u i) ^ 2 * hI2
  rw [hsq_sum]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-! ### 3. Bigraded Holomorphic Fock Space and Minimal Scalar Weight $(p - q)$ $K$-Type -/

/-- Bigraded Fock element for $(\mathrm{U}(p, q), \mathrm{U}(r, r))$ of bidegree $(a, b)$. -/
structure BigradedFockElement (p q r : ℕ) where
  /-- Holomorphic homogeneous degree $a$ in the $p \times r$ positive-signature variables. -/
  holDeg : ℕ
  /-- Conjugate-split homogeneous degree $b$ in the $q \times r$ negative-signature variables. -/
  antiDeg : ℕ
  /-- Positive-signature matrix probe center $W_+ \in \mathrm{Mat}_{p \times r}(\mathbb{C})$. -/
  posCenter : Matrix (Fin p) (Fin r) ℂ
  /-- Negative-signature matrix probe center $W_- \in \mathrm{Mat}_{q \times r}(\mathbb{C})$. -/
  negCenter : Matrix (Fin q) (Fin r) ℂ
  /-- Multivariate Fock polynomial $P \in \mathbb{C}[Z_+, Z_-]$ in the $p r + q r$ variables. -/
  polyPart : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ
/-- Bidegree weight sending positive variables to $(1, 0)$ and negative to $(0, 1)$. -/
def fockBidegreeWeight (p q r : ℕ) (v : (Fin p × Fin r) ⊕ (Fin q × Fin r)) : ℕ × ℕ :=
  if v.isLeft then (1, 0) else (0, 1)
/-- Bidegree weight of a positive-signature Fock variable is $(1, 0)$. -/
@[scoped simp] theorem fockBidegreeWeight_inl (p q r : ℕ) (ij : Fin p × Fin r) :
    fockBidegreeWeight p q r (Sum.inl ij) = (1, 0) := rfl
/-- Bidegree weight of a negative-signature Fock variable is $(0, 1)$. -/
@[scoped simp] theorem fockBidegreeWeight_inr (p q r : ℕ) (ij : Fin q × Fin r) :
    fockBidegreeWeight p q r (Sum.inr ij) = (0, 1) := rfl
/-- Bigraded holomorphic Fock polynomial subspace $\mathcal{P}_{a, b}$ of bidegree $(a, b)$. -/
noncomputable def fockBidegreeSubmodule (p q r a b : ℕ) :
    Submodule ℂ (MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ (fockBidegreeWeight p q r) (a, b)
/-- Vacuum line $\mathcal{P}_{0, 0} = \mathbb{C} \cdot 1$ and bigraded multiplication law. -/
theorem fockBidegreeSubmodule_vac_mul (p q r a₁ b₁ a₂ b₂ : ℕ)
    {P Q : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ}
    (hP : P ∈ fockBidegreeSubmodule p q r a₁ b₁)
    (hQ : Q ∈ fockBidegreeSubmodule p q r a₂ b₂) :
    fockBidegreeSubmodule p q r 0 0 =
        Submodule.span ℂ {(1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ)} ∧
      P * Q ∈ fockBidegreeSubmodule p q r (a₁ + a₂) (b₁ + b₂) := by
  refine ⟨le_antisymm (fun R hR ↦ ?_) ?_, ?_⟩
  · rw [fockBidegreeSubmodule, MvPolynomial.mem_weightedHomogeneousSubmodule] at hR
    have hReq : R = R.coeff 0 • (1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ) := by
      ext d
      by_cases hd : d = 0
      · subst hd
        simp
      · simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_one, Ne.symm hd, ↓reduceIte,
          smul_zero]
        by_contra hne
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
        have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hzero : (Finsupp.weight (fockBidegreeWeight p q r) d).1 +
            (Finsupp.weight (fockBidegreeWeight p q r) d).2 = 0 := by
          rw [hR hne]
          rfl
        have hle : d v ≤ (Finsupp.weight (fockBidegreeWeight p q r) d).1 +
            (Finsupp.weight (fockBidegreeWeight p q r) d).2 := by
          dsimp [Finsupp.weight, Finsupp.linearCombination]
          rw [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
          have hterm : ∀ u ∈ d.support, (d u • fockBidegreeWeight p q r u).1 +
              (d u • fockBidegreeWeight p q r u).2 = d u := by
            rintro (u₁ | u₂) _
            · simp [fockBidegreeWeight]
            · simp [fockBidegreeWeight]
          rw [Finset.sum_congr rfl hterm]
          exact Finset.single_le_sum (fun u _ ↦ Nat.zero_le (d u)) hv
        omega
    rw [hReq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, fockBidegreeSubmodule,
      MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_one ℂ (fockBidegreeWeight p q r)
  · rw [fockBidegreeSubmodule, MvPolynomial.mem_weightedHomogeneousSubmodule] at hP hQ ⊢
    exact hP.mul hQ
/-- Bargmann-Fock multi-index factorial weight $\prod_v (d_v)! / \pi^{d_v}$ of a monomial $Z^d$. -/
noncomputable def monomialFockWeight {σ : Type*} (d : σ →₀ ℕ) : ℝ :=
  ∏ v ∈ d.support, ((d v).factorial : ℝ) / (Real.pi ^ (d v))
/-- The vacuum multi-index $0$ has unit Fock monomial weight $1$. -/
@[scoped simp] theorem monomialFockWeight_zero {σ : Type*} :
    monomialFockWeight (0 : σ →₀ ℕ) = 1 := by simp [monomialFockWeight]
/-- Every multi-index $d$ has strictly positive Fock monomial weight. -/
theorem monomialFockWeight_pos {σ : Type*} (d : σ →₀ ℕ) : 0 < monomialFockWeight d :=
  Finset.prod_pos fun v _ ↦ div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (d v)))
    (pow_pos Real.pi_pos _)
/-- Algebraic Bargmann-Fock sesquilinear inner product on $\mathbb{C}[Z_+, Z_-]$. -/
noncomputable def polyFockInner {p q r : ℕ}
    (P Q : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ) : ℂ :=
  ∑ d ∈ (P.support ∪ Q.support),
    starRingEnd ℂ (P.coeff d) * Q.coeff d * (monomialFockWeight d : ℂ)
/-- Normalized unit-norm Fock monomial basis vector in $\mathbb{C}[Z_+, Z_-]$. -/
noncomputable def normFockMonomial {p q r : ℕ}
    (d : ((Fin p × Fin r) ⊕ (Fin q × Fin r)) →₀ ℕ) :
    MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ :=
  MvPolynomial.monomial d (((1 / Real.sqrt (monomialFockWeight d)) : ℝ) : ℂ)
/-- Bigraded Fock orthogonality, monomial orthonormality, and unit norm of $1$. -/
theorem polyFockInner_ortho_parseval {p q r a₁ b₁ a₂ b₂ : ℕ}
    {P Q : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ}
    (hP : P ∈ fockBidegreeSubmodule p q r a₁ b₁) (hQ : Q ∈ fockBidegreeSubmodule p q r a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (d₁ d₂ : ((Fin p × Fin r) ⊕ (Fin q × Fin r)) →₀ ℕ) :
    polyFockInner P Q = 0 ∧
      polyFockInner (normFockMonomial (p := p) (q := q) (r := r) d₁)
        (normFockMonomial (p := p) (q := q) (r := r) d₂) = (if d₁ = d₂ then 1 else 0) ∧
      polyFockInner (1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ) 1 = 1 := by
  classical
  refine ⟨Finset.sum_eq_zero fun d _ ↦ ?_, ?_, ?_⟩
  · by_cases hPd : P.coeff d = 0
    · simp [hPd]
    · by_cases hQd : Q.coeff d = 0
      · simp [hQd]
      · rw [fockBidegreeSubmodule, MvPolynomial.mem_weightedHomogeneousSubmodule] at hP hQ
        exact False.elim (hne ((hP hPd).symm.trans (hQ hQd)))
  · dsimp [polyFockInner, normFockMonomial]
    by_cases h12 : d₁ = d₂
    · subst h12
      have hpos := monomialFockWeight_pos d₁
      have hcne : (((1 / Real.sqrt (monomialFockWeight d₁)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hpos))
      simp only [↓reduceIte, Finset.union_idempotent, MvPolynomial.support_monomial, hcne,
        Finset.sum_singleton, MvPolynomial.coeff_monomial, Complex.conj_ofReal]
      norm_cast
      rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le, one_div_mul_cancel hpos.ne']
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp only [MvPolynomial.coeff_monomial]
      by_cases hd1 : d₁ = d
      · subst hd1
        simp [Ne.symm h12]
      · simp [hd1]
  · simp [polyFockInner, MvPolynomial.support_one, MvPolynomial.coeff_one, monomialFockWeight_zero]
/-- Evaluation of a Fock polynomial $P \in \mathbb{C}[Z_+, Z_-]$ on $(Z_+, Z_-)$. -/
noncomputable def evalFockPoly {p q r : ℕ}
    (P : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ)
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim (fun ij ↦ Zpos ij.1 ij.2) (fun ij ↦ Zneg ij.1 ij.2)) P
/-- Evaluation of the constant polynomial $1$ at any matrix pair equals $1$. -/
@[scoped simp] theorem evalFockPoly_one {p q r : ℕ}
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) :
    evalFockPoly (1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ) Zpos Zneg = 1 := by
  simp [evalFockPoly]
/-- Evaluation of a `BigradedFockElement` at its holomorphic and conjugate-split probe centers. -/
noncomputable def evalAtCenter {p q r : ℕ} (elem : BigradedFockElement p q r) : ℂ :=
  evalFockPoly elem.polyPart elem.posCenter elem.negCenter
/-- Howe central $K_{r, r}$-type integer weight $\deg_+ - \deg_- + (p - q) r$ of an element. -/
def elementHoweWeight {p q r : ℕ} (elem : BigradedFockElement p q r) : ℤ :=
  (elem.holDeg : ℤ) - (elem.antiDeg : ℤ) + ((p : ℤ) - (q : ℤ)) * (r : ℤ)
/-- Scalar determinant character $A \mapsto (\det A)^{p - q}$ of weight $p - q \in \mathbb{Z}$. -/
noncomputable def detWeightChar (p q : ℕ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  A.det ^ ((p : ℤ) - (q : ℤ))
/-- Multiplicativity, nonvanishing, and signature inversion of `detWeightChar`. -/
theorem detWeightChar_mul_and_inv (p q : ℕ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    detWeightChar p q (A * B) = detWeightChar p q A * detWeightChar p q B ∧
      detWeightChar p q A * detWeightChar q p A = 1 ∧ detWeightChar p q B ≠ 0 := by
  refine ⟨?_, ?_, zpow_ne_zero _ hB.ne_zero⟩
  · dsimp [detWeightChar]
    rw [Matrix.det_mul, mul_zpow]
  · dsimp [detWeightChar]
    rw [← zpow_add₀ hA.ne_zero, show ((p : ℤ) - (q : ℤ)) + ((q : ℤ) - (p : ℤ)) = 0 by ring,
      zpow_zero]
/-- Compact $K_{p, q} \times K_{r, r}$ action on Fock space with weight $(p - q)$ twist. -/
noncomputable def fockCompactAction {p q r : ℕ}
    (k : Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ)
    (u : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ)
    (F : Matrix (Fin p) (Fin r) ℂ → Matrix (Fin q) (Fin r) ℂ → ℂ)
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) : ℂ :=
  detWeightChar p q u.1.1 *
    F ((k.1⁻¹ : Matrix.unitaryGroup (Fin p) ℂ).1 * Zpos * u.1.1)
      (((k.2⁻¹ : Matrix.unitaryGroup (Fin q) ℂ).1.map (starRingEnd ℂ)) * Zneg *
        (u.2.1.map (starRingEnd ℂ)))
/-- Unit-circle phase $e^{i \theta} \in \mathrm{U}(1)$ associated to $\theta \in \mathbb{R}$. -/
noncomputable def unitPhase (θ : ℝ) : unitary ℂ :=
  ⟨Complex.exp ((θ : ℂ) * Complex.I), by
    rw [Unitary.mem_iff]
    change starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I) = 1 ∧
      Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1
    have hc : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      simp
    rw [hc, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, add_neg_cancel, Complex.exp_zero]
    exact ⟨rfl, rfl⟩⟩
/-- Addition of angles corresponds to multiplication of unit-circle phases in $\mathrm{U}(1)$. -/
theorem unitPhase_add (θ₁ θ₂ : ℝ) : unitPhase (θ₁ + θ₂) = unitPhase θ₁ * unitPhase θ₂ := by
  ext
  change Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((θ₁ : ℂ) * Complex.I) * Complex.exp ((θ₂ : ℂ) * Complex.I)
  rw [← Complex.exp_add]
  push_cast
  ring_nf
/-- Maximal torus embedding $T_r = \mathrm{U}(1)^r \hookrightarrow \mathrm{U}(r)$. -/
def torusEmbedUr (r : ℕ) (d : Fin r → unitary ℂ) : Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨Matrix.diagonal fun j ↦ (d j : ℂ),
    Matrix.diagonal_mem_unitary.mpr (Unitary.mem_iff.mpr
      ⟨funext fun j ↦ (d j).2.1, funext fun j ↦ (d j).2.2⟩)⟩
private theorem evalFockPoly_bidegree_smul {p q r a b : ℕ}
    {P : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ}
    (hP : P ∈ fockBidegreeSubmodule p q r a b) (c₁ c₂ : ℂ)
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) :
    evalFockPoly P (c₁ • Zpos) (c₂ • Zneg) = c₁ ^ a * c₂ ^ b * evalFockPoly P Zpos Zneg := by
  classical
  rw [fockBidegreeSubmodule, MvPolynomial.mem_weightedHomogeneousSubmodule] at hP
  let ev (M₁ : Matrix (Fin p) (Fin r) ℂ) (M₂ : Matrix (Fin q) (Fin r) ℂ) :=
    Sum.elim (fun ij : Fin p × Fin r ↦ M₁ ij.1 ij.2) (fun ij : Fin q × Fin r ↦ M₂ ij.1 ij.2)
  change MvPolynomial.eval (ev (c₁ • Zpos) (c₂ • Zneg)) P =
    c₁ ^ a * c₂ ^ b * MvPolynomial.eval (ev Zpos Zneg) P
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hw := hP (MvPolynomial.mem_support_iff.mp hd)
  have hw1 : ∑ v ∈ d.support, (if v.isLeft then d v else 0) = a := by
    have hfst := congr_arg Prod.fst hw
    dsimp [Finsupp.weight, Finsupp.linearCombination, fockBidegreeWeight] at hfst
    rw [Finsupp.sum, Prod.fst_sum] at hfst
    rw [← hfst]
    refine Finset.sum_congr rfl ?_
    rintro (v₁ | v₂) _
    · simp
    · simp
  have hw2 : ∑ v ∈ d.support, (if v.isLeft then 0 else d v) = b := by
    have hsnd := congr_arg Prod.snd hw
    dsimp [Finsupp.weight, Finsupp.linearCombination, fockBidegreeWeight] at hsnd
    rw [Finsupp.sum, Prod.snd_sum] at hsnd
    rw [← hsnd]
    refine Finset.sum_congr rfl ?_
    rintro (v₁ | v₂) _
    · simp
    · simp
  simp only [MvPolynomial.eval_monomial, Finsupp.prod]
  have hprod : (∏ v ∈ d.support, ev (c₁ • Zpos) (c₂ • Zneg) v ^ d v) =
      (∏ v ∈ d.support, c₁ ^ (if v.isLeft then d v else 0)) *
        (∏ v ∈ d.support, c₂ ^ (if v.isLeft then 0 else d v)) *
        (∏ v ∈ d.support, ev Zpos Zneg v ^ d v) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    rintro (v₁ | v₂) _
    · simp [ev, mul_pow]
    · simp [ev, mul_pow]
  change P.coeff d * (∏ v ∈ d.support, ev (c₁ • Zpos) (c₂ • Zneg) v ^ d v) =
    c₁ ^ a * c₂ ^ b * (P.coeff d * (∏ v ∈ d.support, ev Zpos Zneg v ^ d v))
  rw [hprod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hw1, hw2]
  ring
/-- Vacuum $K_{p, q}$-invariance, scalar weight $(p - q)$, and Howe central $K_{r, r}$-weight. -/
theorem fockCompactAction_howeWeight {p q r : ℕ}
    (k : Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ)
    (u : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ)
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ)
    (elem : BigradedFockElement p q r)
    (hP : elem.polyPart ∈ fockBidegreeSubmodule p q r elem.holDeg elem.antiDeg)
    (z : unitary ℂ) :
    fockCompactAction k 1
        (evalFockPoly (1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ)) Zpos Zneg = 1 ∧
      fockCompactAction k u
        (evalFockPoly (1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ)) Zpos Zneg =
        detWeightChar p q u.1.1 ∧
      fockCompactAction 1 (torusEmbedUr r (fun _ ↦ z), torusEmbedUr r (fun _ ↦ z))
        (evalFockPoly elem.polyPart) elem.posCenter elem.negCenter =
        (z : ℂ) ^ (elementHoweWeight elem) * evalAtCenter elem := by
  refine ⟨by simp [fockCompactAction, detWeightChar], by simp [fockCompactAction], ?_⟩
  have hz : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := z.2.1
  have hz_ne : (z : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hconj_eq : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hz
  dsimp [fockCompactAction, torusEmbedUr, detWeightChar, evalAtCenter]
  have hdiag : Matrix.diagonal (fun _ : Fin r ↦ (z : ℂ)) =
      (z : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hpos_arg : star (1 : Matrix (Fin p) (Fin p) ℂ) * elem.posCenter *
      Matrix.diagonal (fun _ : Fin r ↦ (z : ℂ)) = (z : ℂ) • elem.posCenter := by
    rw [star_one, Matrix.one_mul, hdiag, Matrix.mul_smul, Matrix.mul_one]
  have hneg_arg : (star (1 : Matrix (Fin q) (Fin q) ℂ)).map (starRingEnd ℂ) * elem.negCenter *
      ((Matrix.diagonal (fun _ : Fin r ↦ (z : ℂ))).map (starRingEnd ℂ)) =
      ((z : ℂ)⁻¹) • elem.negCenter := by
    have hm2 : ((Matrix.diagonal (fun _ : Fin r ↦ (z : ℂ))).map (starRingEnd ℂ)) =
        ((z : ℂ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hconj_eq]
      · simp [hij]
    rw [star_one, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), hm2,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [hpos_arg, hneg_arg, evalFockPoly_bidegree_smul hP, hdiag, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one, ← mul_assoc]
  congr 1
  rw [inv_pow, ← zpow_natCast (z : ℂ) elem.antiDeg, ← zpow_neg, ← zpow_natCast (z : ℂ) r,
    ← zpow_mul, ← zpow_natCast (z : ℂ) elem.holDeg, ← zpow_add₀ hz_ne, ← zpow_add₀ hz_ne]
  dsimp [elementHoweWeight]
  congr 1
  ring
/-- Injective `[Group G]` intertwiners preserve $\chi$-eigenvectors in both directions. -/
theorem groupIntertwiner_character_iff (G : Type*) [Group G]
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (ρ₁ : G →* (E₁ →ₗ[ℂ] E₁)) (ρ₂ : G →* (E₂ →ₗ[ℂ] E₂))
    (T : E₁ →ₗ[ℂ] E₂) (hT : Function.Injective T)
    (hinter : ∀ g : G, ∀ v : E₁, T (ρ₁ g v) = ρ₂ g (T v)) (v₀ : E₁) (χ : G →* ℂˣ) :
    (∀ g : G, ρ₁ g v₀ = (χ g : ℂ) • v₀) ↔ (∀ g : G, ρ₂ g (T v₀) = (χ g : ℂ) • T v₀) := by
  refine ⟨fun h g ↦ ?_, fun h g ↦ hT ?_⟩
  · rw [← hinter g v₀, h g, map_smul]
  · rw [hinter g v₀, h g, map_smul]

/-! ### 4. Archimedean Siegel-Weil Critical Section at $s_0 = (m - r) / 2$ and Witt Tower -/

/-- Archimedean Siegel Iwasawa coordinates $(X, a, u_1, u_2, s)$ on $\mathrm{U}(r, r)$. -/
structure SiegelIwasawaFactor (r : ℕ) where
  /-- Matrix parameter $X$ whose Hermitian part $(X + X^*)/2$ generates the Siegel unipotent. -/
  hermShift : Matrix (Fin r) (Fin r) ℂ
  /-- Real radial Siegel Levi dilation scale $a \in \mathbb{R}$. -/
  leviScale : ℝ
  /-- First compact $\mathrm{U}(r)$ factor $u_1$ in $K_{r, r}$. -/
  leftCompact : Matrix.unitaryGroup (Fin r) ℂ
  /-- Second compact $\mathrm{U}(r)$ factor $u_2$ in $K_{r, r}$. -/
  rightCompact : Matrix.unitaryGroup (Fin r) ℂ
  /-- Real spectral parameter $s \in \mathbb{R}$ of the induced Siegel section $\Phi_s$. -/
  spectralParam : ℝ
/-- Siegel unipotent matrix $n(X)$ in $\mathrm{U}(r, r)$. -/
noncomputable def siegelUnipotentMat {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  Matrix.fromBlocks 1 (((1 / 2 : ℂ)) • (X + X.conjTranspose)) 0 1
/-- Evaluating `siegelUnipotentMat` at $0$ gives the identity matrix. -/
@[scoped simp] theorem siegelUnipotentMat_zero (r : ℕ) :
    siegelUnipotentMat (0 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  simp [siegelUnipotentMat, Matrix.fromBlocks_one]
/-- Siegel Levi subgroup embedding $\mathrm{GL}_r(\mathbb{C}) \hookrightarrow \mathrm{U}(r, r)$. -/
noncomputable def siegelLeviEmbed (r : ℕ) :
    Matrix.GeneralLinearGroup (Fin r) ℂ →* splitUnitarySubgroup r where
  toFun A :=
    ⟨{ val := Matrix.fromBlocks A.1 0 0 A⁻¹.1.conjTranspose
       inv := Matrix.fromBlocks A⁻¹.1 0 0 A.1.conjTranspose
       val_inv := by
         rw [Matrix.fromBlocks_multiply]
         simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, A.mul_inv,
           ← Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
         exact Matrix.fromBlocks_one
       inv_val := by
         rw [Matrix.fromBlocks_multiply]
         simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, A.inv_mul,
           ← Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
         exact Matrix.fromBlocks_one },
     by
       change (Matrix.fromBlocks A.1 0 0 A⁻¹.1.conjTranspose).conjTranspose * splitSkewMatrix r *
         Matrix.fromBlocks A.1 0 0 A⁻¹.1.conjTranspose = splitSkewMatrix r
       dsimp [splitSkewMatrix]
       rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
       simp [← Matrix.conjTranspose_mul]⟩
  map_one' := by
    ext i j
    simp [Matrix.fromBlocks_one]
  map_mul' A B := by
    ext i j
    simp [Units.val_mul, mul_inv_rev, Matrix.conjTranspose_mul, Matrix.fromBlocks_multiply]
/-- Assembled Iwasawa matrix $n(X)\,m(A)\,k(u_1, u_2)$ in $\mathrm{Mat}_{2r}(\mathbb{C})$. -/
noncomputable def iwasawaGroupMat {r : ℕ} (fac : SiegelIwasawaFactor r)
    (A : Matrix.GeneralLinearGroup (Fin r) ℂ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  siegelUnipotentMat fac.hermShift * (siegelLeviEmbed r A).1.1 *
    cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1
/-- Levi injectivity and skew-Hermitian preservation of assembled Siegel Iwasawa matrices. -/
theorem iwasawaGroupMat_splitSkew {r : ℕ} (fac : SiegelIwasawaFactor r)
    (A : Matrix.GeneralLinearGroup (Fin r) ℂ) :
    Function.Injective (siegelLeviEmbed r) ∧
      (iwasawaGroupMat fac A).conjTranspose * splitSkewMatrix r * iwasawaGroupMat fac A =
        splitSkewMatrix r ∧
      iwasawaGroupMat fac 1 =
        siegelUnipotentMat fac.hermShift *
          (compactEmbedUrr r (fac.leftCompact, fac.rightCompact)).1.1 := by
  refine ⟨fun B₁ B₂ hB ↦ ?_, ?_, ?_⟩
  · have hmat : Matrix.fromBlocks B₁.1 (0 : Matrix (Fin r) (Fin r) ℂ) 0 B₁⁻¹.1.conjTranspose =
        Matrix.fromBlocks B₂.1 0 0 B₂⁻¹.1.conjTranspose :=
      congr_arg (fun x : splitUnitarySubgroup r ↦ x.1.1) hB
    ext i j
    exact congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inl j)
  · have hunip : (siegelUnipotentMat fac.hermShift).conjTranspose * splitSkewMatrix r *
        siegelUnipotentMat fac.hermShift = splitSkewMatrix r := by
      dsimp [siegelUnipotentMat, splitSkewMatrix]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have hherm : (((1 / 2 : ℂ)) • (fac.hermShift + fac.hermShift.conjTranspose)).conjTranspose =
          ((1 / 2 : ℂ)) • (fac.hermShift + fac.hermShift.conjTranspose) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, add_comm]
        simp
      rw [hherm]
      simp
    have hlevi : (siegelLeviEmbed r A).1.1.conjTranspose * splitSkewMatrix r *
        (siegelLeviEmbed r A).1.1 = splitSkewMatrix r := (siegelLeviEmbed r A).2
    have hcomp : (cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1).conjTranspose *
        splitSkewMatrix r * cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1 =
        splitSkewMatrix r := (compactEmbedUrr r (fac.leftCompact, fac.rightCompact)).2
    dsimp [iwasawaGroupMat]
    have hassoc : (siegelUnipotentMat fac.hermShift * (siegelLeviEmbed r A).1.1 *
          cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1).conjTranspose *
          splitSkewMatrix r *
        (siegelUnipotentMat fac.hermShift * (siegelLeviEmbed r A).1.1 *
          cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1) =
        (cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1).conjTranspose *
          ((siegelLeviEmbed r A).1.1.conjTranspose *
            ((siegelUnipotentMat fac.hermShift).conjTranspose * splitSkewMatrix r *
              siegelUnipotentMat fac.hermShift) *
            (siegelLeviEmbed r A).1.1) *
          cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hunip, hlevi, hcomp]
  · dsimp [iwasawaGroupMat]
    rw [(siegelLeviEmbed r).map_one]
    change siegelUnipotentMat fac.hermShift * 1 *
        cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1 =
      siegelUnipotentMat fac.hermShift * cayleyCompactMat fac.leftCompact.1 fac.rightCompact.1
    rw [Matrix.mul_one]
/-- Critical archimedean Siegel-Weil evaluation point $s_0 = (m - r) / 2 \in \mathbb{R}$. -/
noncomputable def criticalPoint (p : UnitaryDualPair) : ℝ := ((ambientDim p : ℝ) - p.siegelRank) / 2
/-- Integral Siegel-Weil critical point $(m - r) / 2 \in \mathbb{N}$ under parity guards. -/
def criticalPointNat (pair : UnitaryDualPair) (hrm : pair.siegelRank ≤ ambientDim pair)
    (heven : Even (ambientDim pair - pair.siegelRank)) : ℕ :=
  (⟨(ambientDim pair - pair.siegelRank) / 2, ⟨rfl, hrm, heven⟩⟩ :
    { k : ℕ // k = k ∧ pair.siegelRank ≤ ambientDim pair ∧
      Even (ambientDim pair - pair.siegelRank) }).1
/-- Exact cast equality between `criticalPointNat` and `criticalPoint` under parity guards. -/
theorem criticalPointNat_coe_eq (pair : UnitaryDualPair)
    (hrm : pair.siegelRank ≤ ambientDim pair)
    (heven : Even (ambientDim pair - pair.siegelRank)) :
    (criticalPointNat pair hrm heven : ℝ) = criticalPoint pair := by
  dsimp [criticalPointNat, criticalPoint]
  obtain ⟨k, hk⟩ := heven
  have hk2 : ambientDim pair - pair.siegelRank = 2 * k := by omega
  have hsub_real : ((ambientDim pair - pair.siegelRank : ℕ) : ℝ) =
      (ambientDim pair : ℝ) - (pair.siegelRank : ℝ) := Nat.cast_sub hrm
  rw [hk2, show (2 * k) / 2 = k by omega]
  rw [hk2] at hsub_real
  push_cast at hsub_real
  linarith
/-- Standard scalar-weight $(p - q)$ Iwasawa section $\Phi_s$ on $\mathrm{U}(r, r)$ for $0 < a$. -/
noncomputable def iwasawaSection (pair : UnitaryDualPair)
    (fac : SiegelIwasawaFactor pair.siegelRank) (ha : 0 < fac.leviScale) : ℂ :=
  ((((⟨fac.leviScale, ha⟩ : { x : ℝ // 0 < x }).1 ^
      ((pair.siegelRank : ℝ) * (2 * fac.spectralParam + (pair.siegelRank : ℝ))) : ℝ)) : ℂ) *
    detWeightChar pair.posDim pair.negDim fac.leftCompact.1
/-- Weil action on $\varphi_0$ at $(0, 0)$ along Iwasawa factor $n(X) m(a) k(u_1, u_2)$. -/
noncomputable def weilVacuumOrigin (pair : UnitaryDualPair)
    (fac : SiegelIwasawaFactor pair.siegelRank) : ℂ :=
  ((fac.leviScale ^ (ambientDim pair * pair.siegelRank) : ℝ) : ℂ) *
    detWeightChar pair.posDim pair.negDim fac.leftCompact.1
/-- Weil unipotent quadratic moment-matrix phase factor. -/
noncomputable def weilMomentPhase {p q r : ℕ} (fac : SiegelIwasawaFactor r)
    (Zpos : Matrix (Fin p) (Fin r) ℂ) (Zneg : Matrix (Fin q) (Fin r) ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    Matrix.trace ((Zpos.conjTranspose * Zpos - Zneg.conjTranspose * Zneg) *
      (((1 / 2 : ℂ)) • (fac.hermShift + fac.hermShift.conjTranspose))))
/-- At $(Z_+, Z_-) = (0, 0)$, the Weil unipotent quadratic phase factor equals $1$. -/
@[scoped simp] theorem weilMomentPhase_zero {p q r : ℕ} (fac : SiegelIwasawaFactor r) :
    weilMomentPhase fac (0 : Matrix (Fin p) (Fin r) ℂ) (0 : Matrix (Fin q) (Fin r) ℂ) = 1 := by
  simp [weilMomentPhase]
/-- Radial Siegel-Iwasawa Casimir eigenvalue $s^2 - (r / 2)^2$. -/
noncomputable def radialCasimirEigenvalue (p : UnitaryDualPair) (s : ℝ) : ℝ :=
  s ^ 2 - ((p.siegelRank : ℝ) / 2) ^ 2
/-- Critical Siegel-Weil Levi modulus, Iwasawa matching, and Casimir agreement at $s = s_0$. -/
theorem siegelWeil_critical_intertwining (pair : UnitaryDualPair)
    (fac : SiegelIwasawaFactor pair.siegelRank) (ha : 0 < fac.leviScale)
    (hs : fac.spectralParam = criticalPoint pair) :
    fac.leviScale ^ (fac.spectralParam + criticalPoint pair) *
        fac.leviScale ^ (pair.siegelRank : ℝ) = fac.leviScale ^ (ambientDim pair) ∧
      iwasawaSection pair fac ha = weilVacuumOrigin pair fac ∧
      radialCasimirEigenvalue pair fac.spectralParam =
        radialCasimirEigenvalue pair (criticalPoint pair) := by
  refine ⟨?_, ?_, by rw [hs]⟩
  · rw [← Real.rpow_add ha, hs]
    dsimp [criticalPoint]
    rw [show ((ambientDim pair : ℝ) - (pair.siegelRank : ℝ)) / 2 +
      ((ambientDim pair : ℝ) - (pair.siegelRank : ℝ)) / 2 + (pair.siegelRank : ℝ) =
      (ambientDim pair : ℝ) by ring, Real.rpow_natCast]
  · dsimp [iwasawaSection, weilVacuumOrigin]
    congr 2
    rw [hs]
    dsimp [criticalPoint]
    have hexp2 : (pair.siegelRank : ℝ) *
        (2 * (((ambientDim pair : ℝ) - (pair.siegelRank : ℝ)) / 2) + (pair.siegelRank : ℝ)) =
        ((ambientDim pair * pair.siegelRank : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp2, Real.rpow_natCast]
/-- Witt-tower hyperbolic plane addition shifting $(p, q, r) \mapsto (p + 1, q + 1, r)$. -/
def wittTowerStep (pair : UnitaryDualPair) : UnitaryDualPair :=
  ⟨pair.posDim + 1, pair.negDim + 1, pair.siegelRank⟩
/-- Witt-tower step shifts $m \mapsto m + 2$, $s_0 \mapsto s_0 + 1$, and preserves $p - q$. -/
theorem wittTowerStep_compatibility (pair : UnitaryDualPair) :
    ambientDim (wittTowerStep pair) = ambientDim pair + 2 ∧
      wittSplitRank (wittTowerStep pair) = wittSplitRank pair + 1 ∧
      scalarWeight (wittTowerStep pair) = scalarWeight pair ∧
      criticalPoint (wittTowerStep pair) = criticalPoint pair + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [wittTowerStep, ambientDim]
    omega
  · dsimp [wittTowerStep, wittSplitRank]
    omega
  · dsimp [wittTowerStep, scalarWeight]
    omega
  · dsimp [wittTowerStep, criticalPoint, ambientDim]
    push_cast
    ring

/-! ### 5. Closed Ground Realizations and Boundary Sharpness Counterexamples -/

/-- Ground unitary dual pair $(\mathrm{U}(4, 2), \mathrm{U}(3, 3))$ ($m = 6$, $s_0 = 3 / 2$). -/
def dualPair423 : UnitaryDualPair := ⟨4, 2, 3⟩
/-- Ground unitary dual pair $(\mathrm{U}(7, 3), \mathrm{U}(4, 4))$ ($m = 10$, $s_0 = 3$). -/
def dualPair734 : UnitaryDualPair := ⟨7, 3, 4⟩
/-- Ground unitary dual pair $(\mathrm{U}(5, 6), \mathrm{U}(2, 2))$ ($m = 11$, $s_0 = 9 / 2$). -/
def dualPair562 : UnitaryDualPair := ⟨5, 6, 2⟩
/-- Closed dimension, Witt rank, weight, and critical point for `dualPair423`. -/
theorem ground_dualPair423_invariants :
    ambientDim dualPair423 = 6 ∧ wittSplitRank dualPair423 = 2 ∧
      scalarWeight dualPair423 = 2 ∧ criticalPoint dualPair423 = 3 / 2 :=
  ⟨rfl, rfl, rfl, by norm_num [dualPair423, criticalPoint, ambientDim]⟩
/-- Closed symplectic dimension, weight, and integer critical point for `dualPair734`. -/
theorem ground_dualPair734_invariants :
    symplecticRealDim dualPair734 = 160 ∧ scalarWeight dualPair734 = 4 ∧
      criticalPointNat dualPair734 (by decide) ⟨3, by decide⟩ = 3 ∧
      criticalPoint dualPair734 = 3 :=
  ⟨rfl, rfl, rfl, by norm_num [dualPair734, criticalPoint, ambientDim]⟩
/-- Closed dimension, Witt rank, negative weight, and critical point for `dualPair562`. -/
theorem ground_dualPair562_invariants :
    ambientDim dualPair562 = 11 ∧ wittSplitRank dualPair562 = 5 ∧
      scalarWeight dualPair562 = -1 ∧ criticalPoint dualPair562 = 9 / 2 :=
  ⟨rfl, rfl, rfl, by norm_num [dualPair562, criticalPoint, ambientDim]⟩
/-- Ground bigraded Fock element of bidegree $(2, 1)$ for $(\mathrm{U}(4, 2), \mathrm{U}(3, 3))$. -/
noncomputable def fockElem423 : BigradedFockElement 4 2 3 :=
  { holDeg := 2, antiDeg := 1
    posCenter := Matrix.of fun i j ↦ ((i.1 + 1 : ℂ) + Complex.I * (j.1 + 1 : ℂ))
    negCenter := Matrix.of fun i j ↦ ((2 * i.1 + 3 : ℂ) - Complex.I * (j.1 + 2 : ℂ))
    polyPart := MvPolynomial.X (Sum.inl (0, 0)) ^ 2 * MvPolynomial.X (Sum.inr (0, 1)) }
/-- Ground bigraded Fock element of bidegree $(3, 2)$ for $(\mathrm{U}(7, 3), \mathrm{U}(4, 4))$. -/
noncomputable def fockElem734 : BigradedFockElement 7 3 4 :=
  { holDeg := 3, antiDeg := 2
    posCenter := Matrix.of fun i j ↦ ((i.1 + 2 : ℂ) + 2 * Complex.I * (j.1 + 1 : ℂ))
    negCenter := Matrix.of fun i j ↦ ((3 * i.1 + 1 : ℂ) + Complex.I * (j.1 + 3 : ℂ))
    polyPart := MvPolynomial.X (Sum.inl (1, 0)) ^ 3 * MvPolynomial.X (Sum.inr (0, 2)) ^ 2 }
/-- Ground bigraded Fock element of bidegree $(1, 4)$ for $(\mathrm{U}(5, 6), \mathrm{U}(2, 2))$. -/
noncomputable def fockElem562 : BigradedFockElement 5 6 2 :=
  { holDeg := 1, antiDeg := 4
    posCenter := Matrix.of fun i j ↦ ((2 * i.1 + 1 : ℂ) - Complex.I * (j.1 + 4 : ℂ))
    negCenter := Matrix.of fun i j ↦ ((i.1 + 4 : ℂ) + 3 * Complex.I * (j.1 + 1 : ℂ))
    polyPart := MvPolynomial.X (Sum.inl (0, 1)) * MvPolynomial.X (Sum.inr (1, 0)) ^ 4 }
private theorem monomial_pair_mem_bidegree {p q r : ℕ} (ij₁ : Fin p × Fin r)
    (ij₂ : Fin q × Fin r) (a b : ℕ) :
    (MvPolynomial.X (Sum.inl ij₁) : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ) ^ a *
      MvPolynomial.X (Sum.inr ij₂) ^ b ∈ fockBidegreeSubmodule p q r a b := by
  rw [fockBidegreeSubmodule, MvPolynomial.mem_weightedHomogeneousSubmodule,
    show (a, b) = a • fockBidegreeWeight p q r (Sum.inl ij₁) +
      b • fockBidegreeWeight p q r (Sum.inr ij₂) by simp [fockBidegreeWeight]]
  exact ((MvPolynomial.isWeightedHomogeneous_X ℂ (fockBidegreeWeight p q r) (Sum.inl ij₁)).pow
    a).mul ((MvPolynomial.isWeightedHomogeneous_X ℂ (fockBidegreeWeight p q r) (Sum.inr ij₂)).pow b)
/-- Closed bidegree submodule memberships for `fockElem423`, `fockElem734`, and `fockElem562`. -/
theorem ground_fockElems_mem_bidegree :
    fockElem423.polyPart ∈ fockBidegreeSubmodule 4 2 3 fockElem423.holDeg fockElem423.antiDeg ∧
      fockElem734.polyPart ∈ fockBidegreeSubmodule 7 3 4 fockElem734.holDeg fockElem734.antiDeg ∧
      fockElem562.polyPart ∈
        fockBidegreeSubmodule 5 6 2 fockElem562.holDeg fockElem562.antiDeg := by
  refine ⟨?_, monomial_pair_mem_bidegree (1, 0) (0, 2) 3 2, ?_⟩
  · have h1 := monomial_pair_mem_bidegree (p := 4) (q := 2) (r := 3) (0, 0) (0, 1) 2 1
    rwa [pow_one] at h1
  · have h3 := monomial_pair_mem_bidegree (p := 5) (q := 6) (r := 2) (0, 1) (1, 0) 1 4
    rwa [pow_one] at h3
/-- Closed Howe central weights and nonzero probe evaluation on the ground Fock elements. -/
theorem ground_fockElems_weights_eval :
    elementHoweWeight fockElem423 = 7 ∧ elementHoweWeight fockElem734 = 17 ∧
      elementHoweWeight fockElem562 = -5 ∧ evalAtCenter fockElem423 ≠ 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp [evalAtCenter, evalFockPoly, fockElem423]
  simp only [map_mul, map_pow, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, mul_zero]
  refine mul_ne_zero (pow_ne_zero 2 fun h1 ↦ ?_) fun h2 ↦ ?_
  · have him := congr_arg Complex.im h1
    simp at him
  · have hre := congr_arg Complex.re h2
    simp at hre
/-- Ground Siegel-Iwasawa factor for $(\mathrm{U}(4, 2), \mathrm{U}(3, 3))$ at $s_0 = 3 / 2$. -/
noncomputable def iwasawaFactor423 : SiegelIwasawaFactor 3 :=
  { hermShift := Matrix.of fun i j ↦ ((i.1 + 1 : ℂ) + Complex.I * (j.1 : ℂ))
    leviScale := 2, spectralParam := 3 / 2
    leftCompact := torusEmbedUr 3 (fun j ↦ unitPhase ((j.1 + 1 : ℝ)))
    rightCompact := torusEmbedUr 3 (fun j ↦ unitPhase ((2 * j.1 + 1 : ℝ))) }
/-- Ground Siegel-Iwasawa factor for $(\mathrm{U}(7, 3), \mathrm{U}(4, 4))$ at $s_0 = 3$. -/
noncomputable def iwasawaFactor734 : SiegelIwasawaFactor 4 :=
  { hermShift := Matrix.of fun i j ↦ ((2 * i.1 + 1 : ℂ) - Complex.I * (j.1 + 1 : ℂ))
    leviScale := 5, spectralParam := 3
    leftCompact := torusEmbedUr 4 (fun j ↦ unitPhase ((j.1 + 2 : ℝ)))
    rightCompact := torusEmbedUr 4 (fun j ↦ unitPhase ((3 * j.1 + 1 : ℝ))) }
/-- Ground Siegel-Iwasawa factor for $(\mathrm{U}(5, 6), \mathrm{U}(2, 2))$ at $s_0 = 9 / 2$. -/
noncomputable def iwasawaFactor562 : SiegelIwasawaFactor 2 :=
  { hermShift := Matrix.of fun i j ↦ ((i.1 + 3 : ℂ) + 2 * Complex.I * (j.1 + 1 : ℂ))
    leviScale := 3, spectralParam := 9 / 2
    leftCompact := torusEmbedUr 2 (fun j ↦ unitPhase ((2 * j.1 + 3 : ℝ)))
    rightCompact := torusEmbedUr 2 (fun j ↦ unitPhase ((4 * j.1 + 1 : ℝ))) }
/-- Closed Siegel-Weil matching and skew-form invariance on ground Iwasawa factors. -/
theorem ground_iwasawaFactors_intertwining :
    iwasawaSection dualPair423 iwasawaFactor423 (by norm_num [iwasawaFactor423]) =
        weilVacuumOrigin dualPair423 iwasawaFactor423 ∧
      iwasawaSection dualPair734 iwasawaFactor734 (by norm_num [iwasawaFactor734]) =
        weilVacuumOrigin dualPair734 iwasawaFactor734 ∧
      iwasawaSection dualPair562 iwasawaFactor562 (by norm_num [iwasawaFactor562]) =
        weilVacuumOrigin dualPair562 iwasawaFactor562 ∧
      (iwasawaGroupMat iwasawaFactor423 1).conjTranspose * splitSkewMatrix 3 *
        iwasawaGroupMat iwasawaFactor423 1 = splitSkewMatrix 3 :=
  ⟨(siegelWeil_critical_intertwining dualPair423 iwasawaFactor423 (by norm_num [iwasawaFactor423])
      (by norm_num [iwasawaFactor423, dualPair423, criticalPoint, ambientDim])).2.1,
    (siegelWeil_critical_intertwining dualPair734 iwasawaFactor734 (by norm_num [iwasawaFactor734])
      (by norm_num [iwasawaFactor734, dualPair734, criticalPoint, ambientDim])).2.1,
    (siegelWeil_critical_intertwining dualPair562 iwasawaFactor562 (by norm_num [iwasawaFactor562])
      (by norm_num [iwasawaFactor562, dualPair562, criticalPoint, ambientDim])).2.1,
    (iwasawaGroupMat_splitSkew iwasawaFactor423 1).2.1⟩
/-- Sharpness 1: for $\sigma > 0$ with $\sigma \neq \pi$, $\psi_{0, \sigma}$ is not $L^2$-unit. -/
theorem sharpness_gaussian_width_mismatch (p q r : ℕ)
    (hm : 2 ≤ p + q) (hr : 2 ≤ r) {σ : ℝ} (hσ : 0 < σ) (hne : σ ≠ Real.pi) :
    (∫ x : ((Fin p ⊕ Fin q) × Fin r × Fin 2) → ℝ,
      starRingEnd ℂ (mismatchedPhaseGaussian p q r σ x) *
        mismatchedPhaseGaussian p q r σ x) ≠ 1 := by
  rw [mismatchedPhaseGaussian_l2_sq p q r hσ]
  intro heq
  have hreal : (Real.pi / σ) ^ ((p + q) * r) = 1 := by exact_mod_cast heq
  have hn_pos : 0 < (p + q) * r := by nlinarith
  rcases lt_trichotomy σ Real.pi with hlt | rfl | hgt
  · have hpow : (1 : ℝ) < (Real.pi / σ) ^ ((p + q) * r) := by
      simpa using pow_lt_pow_left₀ ((one_lt_div hσ).mpr hlt) zero_le_one hn_pos.ne'
    linarith
  · exact hne rfl
  · have hpow : (Real.pi / σ) ^ ((p + q) * r) < (1 : ℝ) ^ ((p + q) * r) :=
      pow_lt_pow_left₀ ((div_lt_one hσ).mpr hgt) (div_nonneg Real.pi_pos.le hσ.le) hn_pos.ne'
    rw [one_pow] at hpow
    linarith
/-- First-coordinate circle embedding $S^1 \hookrightarrow \mathrm{U}(r)$. -/
def circleFirstUnitary (r : ℕ) (z : unitary ℂ) : Matrix.unitaryGroup (Fin r) ℂ :=
  torusEmbedUr r fun j ↦ if j.1 = 0 then z else 1
/-- Sharpness 2: Fock vacuum $K_{r, r}$-equivariance fails for any weight $k \neq p - q$. -/
theorem sharpness_vacuum_weight_mismatch (p q r : ℕ) (hr : 2 ≤ r) (k : ℤ)
    (hk : k ≠ (p : ℤ) - (q : ℤ)) :
    ∃ z : unitary ℂ,
      fockCompactAction (1 : Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ)
          (circleFirstUnitary r z, 1)
          (evalFockPoly (1 : MvPolynomial ((Fin p × Fin r) ⊕ (Fin q × Fin r)) ℂ)) 0 0 ≠
        (z : ℂ) ^ k := by
  let d : ℤ := (p : ℤ) - (q : ℤ) - k
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  let m : ℕ := d.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hd_ne
  let θ : ℝ := Real.pi / (2 * (m : ℝ))
  refine ⟨unitPhase θ, ?_⟩
  let j₀ : Fin r := ⟨0, by omega⟩
  have hdet : (circleFirstUnitary r (unitPhase θ)).1.det = (unitPhase θ : ℂ) := by
    dsimp [circleFirstUnitary, torusEmbedUr]
    rw [Matrix.det_diagonal]
    have hprod : (∏ i : Fin r, ((if i.1 = 0 then unitPhase θ else 1 : unitary ℂ) : ℂ)) =
        ∏ i : Fin r, if i = j₀ then (unitPhase θ : ℂ) else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by
        by_cases h : i = j₀
        · subst h
          simp [j₀]
        · have hne0 : i.1 ≠ 0 := fun h0 ↦ h (Fin.ext h0)
          simp [h, hne0]
    simp only [hprod, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [fockCompactAction, evalFockPoly_one, mul_one, detWeightChar, hdet]
  intro heq
  have hz_ne : (unitPhase θ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hratio : (unitPhase θ : ℂ) ^ d = 1 := by
    dsimp [d]
    rw [zpow_sub₀ hz_ne, heq, div_self (zpow_ne_zero k hz_ne)]
  have hexp_m : (unitPhase θ : ℂ) ^ m = Complex.I := by
    change Complex.exp ((θ : ℂ) * Complex.I) ^ m = Complex.I
    rw [← Complex.exp_nat_mul]
    have htheta_m : (m : ℝ) * θ = Real.pi / 2 := by
      dsimp [θ]
      field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
    have hmul_c : (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [← mul_assoc, hmul_c, htheta_m]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rcases le_or_gt 0 d with hd0 | hd0
  · have hpos : d = (m : ℤ) := by
      dsimp [m]
      omega
    rw [hpos, zpow_natCast, hexp_m] at hratio
    have him := congr_arg Complex.im hratio
    simp at him
  · have hneg : d = -(m : ℤ) := by
      dsimp [m]
      omega
    rw [hneg, zpow_neg, zpow_natCast, hexp_m, inv_eq_one_div, div_eq_iff Complex.I_ne_zero,
      one_mul] at hratio
    have him := congr_arg Complex.im hratio
    simp at him
/-- Sharpness 3: off-critical $s \neq s_0$ breaks Siegel-Weil Iwasawa and Casimir matching. -/
theorem sharpness_off_critical_iwasawa (pair : UnitaryDualPair)
    (hr : 2 ≤ pair.siegelRank) (fac : SiegelIwasawaFactor pair.siegelRank)
    (ha : 0 < fac.leviScale) (ha1 : fac.leviScale ≠ 1)
    (hs : fac.spectralParam ≠ criticalPoint pair) :
    iwasawaSection pair fac ha ≠ weilVacuumOrigin pair fac ∧
      (fac.spectralParam ≠ -criticalPoint pair →
        radialCasimirEigenvalue pair fac.spectralParam ≠
          radialCasimirEigenvalue pair (criticalPoint pair)) := by
  refine ⟨?_, fun hns hcas ↦ ?_⟩
  · dsimp [iwasawaSection, weilVacuumOrigin]
    have hu : IsUnit fac.leftCompact.1.det := Matrix.UnitaryGroup.det_isUnit fac.leftCompact
    have hdet_ne : detWeightChar pair.posDim pair.negDim fac.leftCompact.1 ≠ 0 :=
      (detWeightChar_mul_and_inv pair.posDim pair.negDim
        fac.leftCompact.1 fac.leftCompact.1 hu hu).2.2
    intro heq
    have hpow_r : fac.leviScale ^
          ((pair.siegelRank : ℝ) * (2 * fac.spectralParam + (pair.siegelRank : ℝ))) =
        fac.leviScale ^ (((ambientDim pair * pair.siegelRank : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      exact_mod_cast mul_right_cancel₀ hdet_ne heq
    have hexp_ne : (pair.siegelRank : ℝ) * (2 * fac.spectralParam + (pair.siegelRank : ℝ)) ≠
        ((ambientDim pair * pair.siegelRank : ℕ) : ℝ) := by
      intro hexp
      apply hs
      dsimp [criticalPoint]
      have hr_pos : (0 : ℝ) < (pair.siegelRank : ℝ) := by
        exact_mod_cast (by omega : 0 < pair.siegelRank)
      push_cast at hexp
      nlinarith
    rcases lt_trichotomy fac.leviScale 1 with hlt | h1 | hgt
    · exact hexp_ne ((Real.rpow_right_inj ha hlt.ne).mp hpow_r)
    · exact ha1 h1
    · exact hexp_ne ((Real.rpow_right_inj ha hgt.ne').mp hpow_r)
  · dsimp [radialCasimirEigenvalue] at hcas
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith :
        fac.spectralParam ^ 2 = (criticalPoint pair) ^ 2) with h1 | h2
    · exact hs h1
    · exact hns h2

end RepresentationTheory.RealReductive.UnitaryFockIntertwiner
