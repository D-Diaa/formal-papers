module

public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Probability.EmpiricalProcess.TalagrandCountable
import PaperLib.Probability.EmpiricalProcess.TalagrandInequality
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Restricted Isometry Property for Discrete Bounded Orthonormal Systems

Discrete $K$-bounded orthonormal systems $(\Phi_0, p)$ over $\mathbb{C}$ with respect to a
probability mass function $p : \mathrm{PMF}\,n$, row-rescaled unitary constructors, the quadratic
Rademacher-Dudley bootstrap for the expected sparse-net supremum discrepancy, high-probability
restricted isometry guarantees via Ledoux–Talagrand weak-versus-strong variance comparison and
Talagrand's countable empirical Bernstein inequality, order-$2 s$ recovery specializations at
$\delta = 1 / 3 < \sqrt{2} - 1$, and standard Lean axioms positive and sharpness witnesses.

## Main declarations

- `Matrix.IsBoundedOrthonormalSystem`, `Matrix.IsBoundedOrthonormalSystem.one_le_K`,
  `Matrix.isBoundedOrthonormalSystem_of_mem_unitaryGroup`.
- `ProbabilityTheory.boundedOrthonormalConstC`, `ProbabilityTheory.boundedOrthonormalConstD`,
  `ProbabilityTheory.boundedOrthonormalRecoveryConstC`,
  `ProbabilityTheory.boundedOrthonormalRecoveryConstD`.
- `ProbabilityTheory.iidSampleRipProb`,
  `ProbabilityTheory.bounded_orthonormal_expected_discrepancy_le`,
  `ProbabilityTheory.bounded_orthonormal_rip_sum_ge`,
  `ProbabilityTheory.one_sub_le_iidSampleRipProb`,
  `ProbabilityTheory.one_third_lt_sqrt_two_sub_one`,
  `ProbabilityTheory.one_sub_le_iidSampleRipProb_two_mul_one_third`.
- `Matrix.isBoundedOrthonormalSystem_sqrt_two_smul_one`,
  `Matrix.isBoundedOrthonormalSystem_hadamard_fin2`,
  `Matrix.not_isBoundedOrthonormalSystem_of_lt_one`,
  `ProbabilityTheory.exists_not_bounded_orthonormal_rip_at_S_eq_one`,
  `ProbabilityTheory.exists_bounded_orthonormal_rip_witness`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Discrete Bounded Orthonormal Systems -/

namespace Matrix

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (z : n → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = ∑ j : n, ‖z j‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) (WithLp.toLp 2 z)

section BoundedOrthonormalSystem
variable {n : Type*} [Fintype n]

/-- Discrete $K$-bounded orthonormal system $(\Phi_0, p)$ on a finite index type $n$: $K \ge 0$,
$\|\Phi_0(i, j)\| \le K$ for all $i, j \in n$, and $\sum_{i \in n} p(i)\,\|(\Phi_0 x)_i\|^2 =
\|x\|_2^2$ for all $x : n \to \mathbb{C}$. -/
def IsBoundedOrthonormalSystem (Φ₀ : Matrix n n ℂ) (p : PMF n) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ i j : n, ‖Φ₀ i j‖ ≤ K) ∧
    ∀ x : n → ℂ, ∑ i : n, (p i).toReal * ‖(Φ₀.mulVec x) i‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2

lemma isBoundedOrthonormalSystem_def (Φ₀ : Matrix n n ℂ) (p : PMF n) (K : ℝ) :
    IsBoundedOrthonormalSystem Φ₀ p K = (0 ≤ K ∧ (∀ i j : n, ‖Φ₀ i j‖ ≤ K) ∧
      ∀ x : n → ℂ, ∑ i : n, (p i).toReal * ‖(Φ₀.mulVec x) i‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2) := rfl

@[simp, grind =] theorem isBoundedOrthonormalSystem_iff {Φ₀ : Matrix n n ℂ} {p : PMF n} {K : ℝ} :
    IsBoundedOrthonormalSystem Φ₀ p K ↔ 0 ≤ K ∧ (∀ i j : n, ‖Φ₀ i j‖ ≤ K) ∧
      ∀ x : n → ℂ, ∑ i : n, (p i).toReal * ‖(Φ₀.mulVec x) i‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := Iff.rfl

/-- Nonnegativity $K \ge 0$ of the coherence parameter in `IsBoundedOrthonormalSystem`. -/
theorem IsBoundedOrthonormalSystem.K_nonneg {Φ₀ : Matrix n n ℂ} {p : PMF n} {K : ℝ}
    (h : IsBoundedOrthonormalSystem Φ₀ p K) : 0 ≤ K := h.1

/-- Entrywise modulus bound $\|\Phi_0(i, j)\| \le K$ for a $K$-bounded orthonormal system. -/
theorem IsBoundedOrthonormalSystem.norm_entry_le {Φ₀ : Matrix n n ℂ} {p : PMF n} {K : ℝ}
    (h : IsBoundedOrthonormalSystem Φ₀ p K) (i j : n) : ‖Φ₀ i j‖ ≤ K := h.2.1 i j

/-- Weighted Parseval identity $\sum_{i \in n} p(i)\,\|(\Phi_0 x)_i\|^2 = \|x\|_2^2$ for a
$K$-bounded orthonormal system. -/
theorem IsBoundedOrthonormalSystem.sum_toReal_mul_norm_mulVec_sq {Φ₀ : Matrix n n ℂ} {p : PMF n}
    {K : ℝ} (h : IsBoundedOrthonormalSystem Φ₀ p K) (x : n → ℂ) :
    ∑ i : n, (p i).toReal * ‖(Φ₀.mulVec x) i‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := h.2.2 x

/-- Monotonicity of `IsBoundedOrthonormalSystem` in the coherence bound $K_1 \le K_2$. -/
theorem IsBoundedOrthonormalSystem.mono {Φ₀ : Matrix n n ℂ} {p : PMF n} {K₁ K₂ : ℝ}
    (h : IsBoundedOrthonormalSystem Φ₀ p K₁) (hK : K₁ ≤ K₂) :
    IsBoundedOrthonormalSystem Φ₀ p K₂ :=
  ⟨h.1.trans hK, fun i j ↦ (h.2.1 i j).trans hK, h.2.2⟩

/-- On any nonempty finite index type $n$, every $K$-bounded orthonormal system satisfies
$1 \le K$. -/
theorem IsBoundedOrthonormalSystem.one_le_K [Nonempty n] {Φ₀ : Matrix n n ℂ} {p : PMF n} {K : ℝ}
    (h : IsBoundedOrthonormalSystem Φ₀ p K) : 1 ≤ K := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let e : n → ℂ := Pi.single j₀ 1
  have he_norm : ‖WithLp.toLp 2 e‖ ^ 2 = 1 := by
    rw [norm_toLp_two_sq, Finset.sum_eq_single j₀]
    · simp [e]
    · intro j _ hj; rw [show e j = 0 from Pi.single_eq_of_ne hj 1]; simp
    · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))
  have he_mulVec : ∀ i : n, (Φ₀.mulVec e) i = Φ₀ i j₀ := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  have h1 : (1 : ℝ) ≤ K ^ 2 := by
    have hparseval := h.sum_toReal_mul_norm_mulVec_sq e
    simp_rw [he_mulVec, he_norm] at hparseval; rw [← hparseval]
    exact PMF.sum_toReal_mul_le p Finset.univ (sq_nonneg K) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (h.norm_entry_le i j₀) 2
  nlinarith [h.K_nonneg]

private lemma sum_norm_mulVec_sq_of_mem_unitaryGroup [DecidableEq n] {A₀ : Matrix n n ℂ}
    (hA₀ : A₀ ∈ Matrix.unitaryGroup n ℂ) (x : n → ℂ) :
    ∑ i : n, ‖(A₀.mulVec x) i‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  have hstar_mul : star A₀ * A₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hA₀
  have hre_dot : ∀ z : n → ℂ, (star z ⬝ᵥ z).re = ∑ i : n, ‖z i‖ ^ 2 := fun z ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hunit : star (A₀.mulVec x) ⬝ᵥ A₀.mulVec x = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hstar_mul, Matrix.vecMul_one]
  rw [norm_toLp_two_sq, ← hre_dot (A₀.mulVec x), ← hre_dot x, hunit]

/-- Row-rescaled unitary constructor for `IsBoundedOrthonormalSystem`: if $A_0 \in U(n)$ is a
unitary complex matrix, $p : \mathrm{PMF}\,n$ assigns nonzero mass to every coordinate, $K \ge 0$,
and $\|A_0(i, j) / \sqrt{p(i)}\| \le K$ for all $i, j \in n$, then the row-normalized matrix
$\Phi_0(i, j) = A_0(i, j) / \sqrt{p(i)}$ forms a $K$-bounded orthonormal system with respect to
$p$. -/
theorem isBoundedOrthonormalSystem_of_mem_unitaryGroup [DecidableEq n] {A₀ : Matrix n n ℂ}
    (hA₀ : A₀ ∈ Matrix.unitaryGroup n ℂ) {p : PMF n} (hp : ∀ i : n, p i ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ i j : n, ‖A₀ i j / (Real.sqrt (p i).toReal : ℂ)‖ ≤ K) :
    IsBoundedOrthonormalSystem
      (Matrix.of fun i j : n ↦ A₀ i j / (Real.sqrt (p i).toReal : ℂ)) p K := by
  refine ⟨hK, fun i j ↦ by simpa using hbound i j, fun x ↦ ?_⟩
  rw [← sum_norm_mulVec_sq_of_mem_unitaryGroup hA₀ x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi_pos : 0 < (p i).toReal := ENNReal.toReal_pos (hp i) (p.apply_ne_top i)
  have hsqrt_pos : 0 < Real.sqrt (p i).toReal := Real.sqrt_pos.mpr hpi_pos
  have hmul : ((Matrix.of fun r s : n ↦ A₀ r s / (Real.sqrt (p r).toReal : ℂ)).mulVec x) i =
      (A₀.mulVec x) i / (Real.sqrt (p i).toReal : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, div_mul_eq_mul_div, Finset.sum_div]
  rw [hmul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, div_pow,
    Real.sq_sqrt hpi_pos.le, mul_div_cancel₀ _ hpi_pos.ne']

end BoundedOrthonormalSystem

/-! ### 2. Coherence Witnesses on `Fin 2` and General Sharpness of `1 ≤ K` (under standard Lean
  axioms) -/

section MatrixWitnesses

/-- Positive witness (under standard Lean axioms) on `Fin 2`: under the uniform probability mass
  function, the scaled
identity $\sqrt{2}\,I_2$ forms a $\sqrt{2}$-bounded orthonormal system. -/
theorem isBoundedOrthonormalSystem_sqrt_two_smul_one :
    IsBoundedOrthonormalSystem ((Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
        (by rw [Fin.sum_univ_two, ENNReal.add_halves])) (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg 2, fun i j ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · rw [norm_toLp_two_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PMF.ofFintype_apply, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_mulVec, one_mulVec, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt zero_le_two]
    ring

/-- Positive witness (under standard Lean axioms) on `Fin 2`: under the uniform probability mass
  function, the
unnormalized $2 \times 2$ Hadamard matrix $\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1
\end{smallmatrix}\bigr)$ forms a $1$-bounded orthonormal system achieving the optimal coherence
bound $K = 1$. -/
theorem isBoundedOrthonormalSystem_hadamard_fin2 :
    IsBoundedOrthonormalSystem
      (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1)
      (PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
        (by rw [Fin.sum_univ_two, ENNReal.add_halves])) 1 := by
  refine ⟨zero_le_one, fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
    fun x ↦ ?_⟩
  rw [norm_toLp_two_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PMF.ofFintype_apply, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    false_and, and_false, and_self, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- Sharpness of $1 \le K$: on any nonempty finite index type $n$, no matrix $\Phi_0$ and
probability mass function $p$ can form a $K$-bounded orthonormal system with $K < 1$. -/
theorem not_isBoundedOrthonormalSystem_of_lt_one {n : Type*} [Fintype n] [Nonempty n]
    (Φ₀ : Matrix n n ℂ) (p : PMF n) {K : ℝ} (hK : K < 1) : ¬ IsBoundedOrthonormalSystem Φ₀ p K :=
  fun h ↦ not_le_of_gt hK h.one_le_K

end MatrixWitnesses
end Matrix

/-! ### 3. Expected Discrepancy and High-Probability Restricted Isometry -/

namespace ProbabilityTheory

/-- Universal sample-complexity constant $C_{\mathrm{BOS}} = 36{,}000{,}000$ in the expected and
high-probability restricted isometry bounds for discrete bounded orthonormal systems. -/
def boundedOrthonormalConstC : ℝ := 36000000

lemma boundedOrthonormalConstC_def : boundedOrthonormalConstC = 36000000 := rfl

/-- Positivity of `boundedOrthonormalConstC`. -/
theorem boundedOrthonormalConstC_pos : 0 < boundedOrthonormalConstC := by
  norm_num [boundedOrthonormalConstC_def]

/-- Universal tail-concentration constant $D_{\mathrm{BOS}} = 1{,}536$ in the high-probability
restricted isometry bound for discrete bounded orthonormal systems. -/
def boundedOrthonormalConstD : ℝ := 1536

lemma boundedOrthonormalConstD_def : boundedOrthonormalConstD = 1536 := rfl

/-- Positivity of `boundedOrthonormalConstD`. -/
theorem boundedOrthonormalConstD_pos : 0 < boundedOrthonormalConstD := by
  norm_num [boundedOrthonormalConstD_def]

/-- Universal sample-complexity constant $C_\star = 2{,}592{,}000{,}000$ for order-$2 s$ sparse
recovery at restricted isometry constant $\delta = 1 / 3$. -/
def boundedOrthonormalRecoveryConstC : ℝ := 2592000000

lemma boundedOrthonormalRecoveryConstC_def : boundedOrthonormalRecoveryConstC = 2592000000 := rfl

/-- Positivity of `boundedOrthonormalRecoveryConstC`. -/
theorem boundedOrthonormalRecoveryConstC_pos : 0 < boundedOrthonormalRecoveryConstC := by
  norm_num [boundedOrthonormalRecoveryConstC_def]

/-- Universal tail-concentration constant $D_\star = 27{,}648$ for order-$2 s$ sparse recovery at
restricted isometry constant $\delta = 1 / 3$. -/
def boundedOrthonormalRecoveryConstD : ℝ := 27648

lemma boundedOrthonormalRecoveryConstD_def : boundedOrthonormalRecoveryConstD = 27648 := rfl

/-- Positivity of `boundedOrthonormalRecoveryConstD`. -/
theorem boundedOrthonormalRecoveryConstD_pos : 0 < boundedOrthonormalRecoveryConstD := by
  norm_num [boundedOrthonormalRecoveryConstD_def]

/-- Probability under $m$ independent draws $\omega \sim p^{\otimes m}$ that the normalized
row-subsampled matrix $m^{-1/2} B(\omega)$ satisfies the complex $(S, \delta)$-restricted isometry
property. -/
noncomputable def iidSampleRipProb {n : Type*} [Fintype n] (Φ₀ : Matrix n n ℂ) (p : PMF n)
    (m S : ℕ) (δ : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → n ↦
      Matrix.IsComplexRestrictedIsometry (((Real.sqrt m)⁻¹ : ℂ) • Matrix.rowSubmatrix Φ₀ ω) S δ),
    ∏ k : Fin m, (p (ω k)).toReal

lemma iidSampleRipProb_def {n : Type*} [Fintype n] (Φ₀ : Matrix n n ℂ) (p : PMF n) (m S : ℕ)
    (δ : ℝ) : let _ := Classical.propDecidable; iidSampleRipProb Φ₀ p m S δ =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → n ↦ Matrix.IsComplexRestrictedIsometry
          (((Real.sqrt m)⁻¹ : ℂ) • Matrix.rowSubmatrix Φ₀ ω) S δ),
        ∏ k : Fin m, (p (ω k)).toReal := rfl

private lemma sum_prod_toReal_eq_one {n : Type*} [Fintype n] (p : PMF n) (m : ℕ) :
    (∑ ω : Fin m → n, ∏ k : Fin m, (p (ω k)).toReal) = 1 := by
  have hprod :
      (∏ _k : Fin m, ∑ i : n, (p i).toReal) = ∑ ω : Fin m → n, ∏ k : Fin m, (p (ω k)).toReal := by
    simpa only [Fintype.piFinset_univ] using (Finset.prod_univ_sum
      (t := fun _ : Fin m ↦ (Finset.univ : Finset n)) (f := fun _ i ↦ (p i).toReal))
  rw [← hprod, PMF.sum_toReal_eq_one p, Finset.prod_const_one]

/-- Nonnegativity of `iidSampleRipProb`. -/
theorem iidSampleRipProb_nonneg {n : Type*} [Fintype n] (Φ₀ : Matrix n n ℂ) (p : PMF n) (m S : ℕ)
    (δ : ℝ) : 0 ≤ iidSampleRipProb Φ₀ p m S δ := by
  classical rw [iidSampleRipProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `iidSampleRipProb Φ₀ p m S δ ≤ 1`. -/
theorem iidSampleRipProb_le_one {n : Type*} [Fintype n] (Φ₀ : Matrix n n ℂ) (p : PMF n) (m S : ℕ)
    (δ : ℝ) : iidSampleRipProb Φ₀ p m S δ ≤ 1 := by
  classical rw [iidSampleRipProb_def, ← sum_prod_toReal_eq_one p m]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

section Helpers

private lemma norm_rowSubmatrix_mulVec_sq {n : Type*} [Fintype n] {m : ℕ} (Φ₀ : Matrix n n ℂ)
    (ω : Fin m → n) (x : n → ℂ) :
    ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x)‖ ^ 2 =
      ∑ k : Fin m, Matrix.rowSqProfile Φ₀ x (ω k) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.rowSqProfile_apply]
  exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
    (by simp [Matrix.mulVec, dotProduct, Matrix.rowSubmatrix_apply])

private lemma norm_inv_sqrt_smul_rowSubmatrix_sq {n : Type*} [Fintype n] {m : ℕ}
    (Φ₀ : Matrix n n ℂ) (ω : Fin m → n) (x : n → ℂ) :
    ‖WithLp.toLp 2 ((((Real.sqrt m)⁻¹ : ℂ) • Matrix.rowSubmatrix Φ₀ ω).mulVec x)‖ ^ 2 =
      (m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x)‖ ^ 2 := by
  rw [Matrix.smul_mulVec]
  change ‖((Real.sqrt m : ℂ)⁻¹) • WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x)‖ ^ 2 = _
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg m),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

private lemma bddAbove_denseNet_discrepancy {n : Type*} [Fintype n] {m : ℕ} (S : ℕ)
    {Φ₀ : Matrix n n ℂ} {K : ℝ} (hK : 0 ≤ K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (ω : Fin m → n) :
    BddAbove (range fun x : ↥(Matrix.complexSparseDenseNet S n) ↦
      |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
        ‖WithLp.toLp 2 x.1‖ ^ 2|) := by
  refine ⟨K ^ 2 * (S : ℝ) + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := Matrix.complexSparseDenseNet_subset_complexSparseUnitBall S n x.2
  have hx_norm : ‖WithLp.toLp 2 x.1‖ ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (norm_nonneg _) hx.2 2).trans_eq (one_pow 2)
  have hemp : (m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 ≤
      K ^ 2 * (S : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [Nat.cast_zero, inv_zero, zero_mul]; positivity
    · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      rw [norm_rowSubmatrix_mulVec_sq]
      calc (m : ℝ)⁻¹ * ∑ k : Fin m, Matrix.rowSqProfile Φ₀ x.1 (ω k)
        _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (K ^ 2 * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans
              (Matrix.abs_rowSqProfile_le_of_mem_complexSparseUnitBall hK hΦ₀ hx (ω k)))
              (inv_nonneg.mpr hm_r.le)
        _ = K ^ 2 * (S : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hm_r.ne']
  have h1 : 0 ≤ (m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ ‖WithLp.toLp 2 x.1‖ ^ 2 := sq_nonneg _
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith)

private lemma absEmpiricalRademacherComplexity_denseNet_le {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {m S : ℕ} (hm : 2 ≤ m) (hS : 2 ≤ S) {Φ₀ : Matrix n n ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (ω : Fin m → n) :
    let Δω : ℝ := ⨆ x : ↥(Matrix.complexSparseDenseNet S n),
      |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
        ‖WithLp.toLp 2 x.1‖ ^ 2|
    absEmpiricalRademacherComplexity
        (Matrix.rowSqProfile Φ₀ '' Matrix.complexSparseDenseNet S n) ω ≤
      1000 * Real.sqrt (1 + Δω) *
        (K * Real.sqrt S * Real.log S *
          Real.sqrt (Real.log (Fintype.card n) * Real.log m) / Real.sqrt m) := by
  classical
  set 𝒟 : Set (n → ℂ) := Matrix.complexSparseDenseNet S n
  set ℱ_net : Set (n → ℝ) := Matrix.rowSqProfile Φ₀ '' 𝒟
  set Δω : ℝ := ⨆ x : ↥𝒟,
    |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
      ‖WithLp.toLp 2 x.1‖ ^ 2|
  have hbdd_Δ := bddAbove_denseNet_discrepancy S hK hΦ₀ ω
  have hΔ_nn : 0 ≤ Δω :=
    (abs_nonneg _).trans (le_ciSup hbdd_Δ ⟨0, Matrix.zero_mem_complexSparseDenseNet S n⟩)
  set β : ℝ := Real.sqrt (1 + Δω)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by linarith)
  set γ : ℝ := K * Real.sqrt S * Real.log S *
    Real.sqrt (Real.log (Fintype.card n) * Real.log m) / Real.sqrt m
  have hstage : ∀ q : ℕ, absEmpiricalRademacherComplexity
      (Matrix.rowSqProfile Φ₀ '' (Matrix.complexSparseDenseFinset S n q : Set (n → ℂ))) ω ≤
        1000 * β * γ := fun q ↦ by
    refine Matrix.absEmpiricalRademacherComplexity_rowSqProfile_image_le hn hm hS hK hΦ₀ ω
      (Matrix.zero_mem_complexSparseDenseFinset S n q)
      (Matrix.complexSparseDenseFinset_subset_complexSparseUnitBall S n q) hβ_pos fun z hz ↦ ?_
    have hz_ball := Matrix.complexSparseDenseFinset_subset_complexSparseUnitBall S n q hz
    have hz_net : z ∈ 𝒟 := by
      dsimp only [𝒟]; rw [Matrix.complexSparseDenseNet_eq_iUnion]; exact mem_iUnion.mpr ⟨q, hz⟩
    have hz_disc := le_ciSup hbdd_Δ ⟨z, hz_net⟩
    have hz_norm_sq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) hz_ball.2 2).trans_eq (one_pow 2)
    have hsq_le :
        ((Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec z)‖) ^ 2 ≤ β ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (by linarith)]
      linarith [(abs_sub_le_iff.mp hz_disc).1]
    exact (abs_le_of_sq_le_sq' hsq_le hβ_pos.le).2
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let ψ (ε : Fin m → ℤˣ) (f : n → ℝ) : ℝ :=
    |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (ω k)|
  have hℱ_ne : ℱ_net.Nonempty := ⟨Matrix.rowSqProfile Φ₀ 0, 0,
    Matrix.zero_mem_complexSparseDenseNet S n, rfl⟩
  have hex : ∀ ε : Fin m → ℤˣ, ∃ q : ℕ, ∃ x ∈ Matrix.complexSparseDenseFinset S n q,
      sSup (ψ ε '' ℱ_net) - η < ψ ε (Matrix.rowSqProfile Φ₀ x) := fun ε ↦ by
    obtain ⟨_, ⟨f, ⟨x, hx, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (hℱ_ne.image (ψ ε)) (sub_lt_self _ hη)
    dsimp only [𝒟] at hx; rw [Matrix.complexSparseDenseNet_eq_iUnion] at hx
    obtain ⟨q, hxq⟩ := mem_iUnion.mp hx; exact ⟨q, x, hxq, hlt⟩
  choose qε xε hxε hltε using hex
  let Q : ℕ := Finset.univ.sup qε
  have hε_le : ∀ ε : Fin m → ℤˣ, sSup (ψ ε '' ℱ_net) ≤
      sSup (ψ ε '' (Matrix.rowSqProfile Φ₀ ''
        (Matrix.complexSparseDenseFinset S n Q : Set (n → ℂ)))) + η := fun ε ↦ by
    have hxQ := Matrix.monotone_complexSparseDenseFinset S n
      (Finset.le_sup (Finset.mem_univ ε)) (hxε ε)
    have hbddQ : BddAbove (ψ ε '' (Matrix.rowSqProfile Φ₀ ''
        (Matrix.complexSparseDenseFinset S n Q : Set (n → ℂ)))) :=
      (((Matrix.complexSparseDenseFinset S n Q).finite_toSet.image _).image _).bddAbove
    linarith [hltε ε, le_csSup hbddQ ⟨Matrix.rowSqProfile Φ₀ (xε ε), ⟨xε ε, hxQ, rfl⟩, rfl⟩]
  have hrad_eq : ∀ 𝒢 : Set (n → ℝ),
      absEmpiricalRademacherComplexity 𝒢 ω = 𝔼 ε : Fin m → ℤˣ, sSup (ψ ε '' 𝒢) := fun 𝒢 ↦ by
    have h := absEmpiricalRademacherComplexity_def 𝒢 ω; dsimp only at h; convert h
  rw [hrad_eq ℱ_net]
  calc (𝔼 ε : Fin m → ℤˣ, sSup (ψ ε '' ℱ_net))
    _ ≤ 𝔼 ε : Fin m → ℤˣ, (sSup (ψ ε '' (Matrix.rowSqProfile Φ₀ ''
          (Matrix.complexSparseDenseFinset S n Q : Set (n → ℂ)))) + η) :=
        Finset.expect_le_expect fun ε _ ↦ hε_le ε
    _ = absEmpiricalRademacherComplexity (Matrix.rowSqProfile Φ₀ ''
          (Matrix.complexSparseDenseFinset S n Q : Set (n → ℂ))) ω + η := by
        rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← hrad_eq]
    _ ≤ 1000 * β * γ + η := by linarith [hstage Q]

private lemma pmf_pi_measureReal_singleton {n : Type*} [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (p : PMF n) {m : ℕ} (ω : Fin m → n) :
    (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).real {ω} = ∏ k : Fin m, (p (ω k)).toReal := by
  have hset : ({ω} : Set (Fin m → n)) = Set.univ.pi (fun k : Fin m ↦ {ω k}) := by
    ext ω'; simp [funext_iff]
  rw [measureReal_def, hset, Measure.pi_pi]
  have hsing : ∀ k : Fin m, p.toMeasure {ω k} = p (ω k) := fun k ↦
    p.toMeasure_apply_singleton (ω k) (measurableSet_singleton _)
  simp_rw [hsing, ENNReal.toReal_prod]

end Helpers

/-- **Expected restricted isometry discrepancy via quadratic bootstrap**: for $|n| \ge 2$,
$m \ge 2$, $S \ge 2$, $\delta \in (0, 1]$, and a $K$-bounded orthonormal system $(\Phi_0, p)$ on
$n$, whenever $C_{\mathrm{BOS}}\,\delta^{-2} K^2 S \log^2(S) \log |n| \le m / \log m$, the
$p^{\otimes m}$-expected supremum discrepancy over `Matrix.complexSparseDenseNet S n` is at most
$\delta / 2$. -/
theorem bounded_orthonormal_expected_discrepancy_le {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {m S : ℕ} (hm : 2 ≤ m) (hS : 2 ≤ S) {δ K : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {Φ₀ : Matrix n n ℂ} {p : PMF n} (hbos : Matrix.IsBoundedOrthonormalSystem Φ₀ p K)
    (hsample :
      boundedOrthonormalConstC * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * (Real.log S) ^ 2 *
        Real.log (Fintype.card n) ≤ (m : ℝ) / Real.log m) :
    ∑ ω : Fin m → n, (∏ k : Fin m, (p (ω k)).toReal) *
        (⨆ x : ↥(Matrix.complexSparseDenseNet S n),
          |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
            ‖WithLp.toLp 2 x.1‖ ^ 2|) ≤ δ / 2 := by
  let _ : MeasurableSpace n := ⊤
  have _ : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  let P : Measure n := p.toMeasure
  let μ : Measure (Fin m → n) := Measure.pi (fun _ : Fin m ↦ P)
  have _ : MeasurableSingletonClass (Fin m → n) := ⟨fun ω ↦ by
    rw [show ({ω} : Set (Fin m → n)) = Set.univ.pi (fun k : Fin m ↦ {ω k}) by
      ext; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin m → n) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  set 𝒟 : Set (n → ℂ) := Matrix.complexSparseDenseNet S n
  set ℱ_net : Set (n → ℝ) := Matrix.rowSqProfile Φ₀ '' 𝒟
  let Δ (ω : Fin m → n) : ℝ := ⨆ x : ↥𝒟,
    |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
      ‖WithLp.toLp 2 x.1‖ ^ 2|
  have hΔ_eq : ∀ ω : Fin m → n, Δ ω = empiricalSupDiscrepancy P ℱ_net ω := fun ω ↦ by
    rw [empiricalSupDiscrepancy_def]; dsimp only [ℱ_net]; rw [← Set.image_comp, Set.image_eq_range]
    refine congrArg (fun g : ↥𝒟 → ℝ ↦ sSup (range g)) (funext fun x ↦ ?_)
    simp only [Function.comp_apply]
    rw [empiricalExpectation_def, Fintype.card_fin, norm_rowSubmatrix_mulVec_sq,
      PMF.integral_eq_sum]
    have hint : ∑ i : n, (p i).toReal • Matrix.rowSqProfile Φ₀ x.1 i = ‖WithLp.toLp 2 x.1‖ ^ 2 := by
      simpa only [smul_eq_mul, Matrix.rowSqProfile_apply] using
        hbos.sum_toReal_mul_norm_mulVec_sq x.1
    rw [hint]
  rw [show (∑ ω : Fin m → n, (∏ k : Fin m, (p (ω k)).toReal) * Δ ω) = ∫ ω : Fin m → n, Δ ω ∂μ by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [pmf_pi_measureReal_singleton p ω, smul_eq_mul]]
  set E : ℝ := ∫ ω : Fin m → n, Δ ω ∂μ
  have hΔ_nn : ∀ ω : Fin m → n, 0 ≤ Δ ω := fun ω ↦ by
    rw [hΔ_eq ω]; exact empiricalSupDiscrepancy_nonneg P ℱ_net ω
  have hE_nn : 0 ≤ E := integral_nonneg hΔ_nn
  have hsym : E ≤ 2 * absPopulationRademacherComplexity (Fin m) P ℱ_net := by
    rw [show E = ∫ ω : Fin m → n, empiricalSupDiscrepancy P ℱ_net ω ∂μ from
      integral_congr_ae (ae_of_all μ hΔ_eq)]
    exact integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P
      ((Matrix.countable_complexSparseDenseNet S n).image (Matrix.rowSqProfile Φ₀))
      (fun f _ ↦ measurable_of_finite f) (mul_nonneg (sq_nonneg K) (Nat.cast_nonneg S))
      fun f hf i ↦ by
        obtain ⟨x, hx, rfl⟩ := hf
        exact Matrix.abs_rowSqProfile_le_of_mem_complexSparseUnitBall hbos.K_nonneg
          hbos.norm_entry_le (Matrix.complexSparseDenseNet_subset_complexSparseUnitBall S n hx) i
  set γ : ℝ := K * Real.sqrt S * Real.log S *
    Real.sqrt (Real.log (Fintype.card n) * Real.log m) / Real.sqrt m
  have hK_nn : 0 ≤ K := hbos.K_nonneg
  have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S))
  have hlogN_nn : 0 ≤ Real.log (Fintype.card n) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card n))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hγ_nn : 0 ≤ γ := by positivity
  have hrad_int : absPopulationRademacherComplexity (Fin m) P ℱ_net ≤
      1000 * γ * ∫ ω : Fin m → n, Real.sqrt (1 + Δ ω) ∂μ := by
    rw [absPopulationRademacherComplexity_def, ← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      (absEmpiricalRademacherComplexity_denseNet_le hn hm hS hK_nn hbos.norm_entry_le ω).trans_eq
        (by ring)
  set c : ℝ := Real.sqrt (1 + E)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hjensen : ∫ ω : Fin m → n, Real.sqrt (1 + Δ ω) ∂μ ≤ c := by
    have hpt : ∀ ω : Fin m → n, Real.sqrt (1 + Δ ω) ≤ c / 2 + (2 * c)⁻¹ * (1 + Δ ω) := fun ω ↦ by
      have hsq : 0 ≤ (Real.sqrt (1 + Δ ω) - c) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt (1 + Δ ω) - c) ^ 2 =
          (1 + Δ ω) - 2 * c * Real.sqrt (1 + Δ ω) + c ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (by linarith [hΔ_nn ω])]; ring
      have hmul : 2 * c * Real.sqrt (1 + Δ ω) ≤ c ^ 2 + (1 + Δ ω) := by linarith
      exact ((le_div_iff₀' (by positivity : 0 < 2 * c)).mpr hmul).trans_eq
        (by field_simp [hc_pos.ne'])
    calc ∫ ω : Fin m → n, Real.sqrt (1 + Δ ω) ∂μ
      _ ≤ ∫ ω : Fin m → n, (c / 2 + (2 * c)⁻¹ * (1 + Δ ω)) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = c / 2 + (2 * c)⁻¹ * (1 + E) := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
            probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
            integral_add Integrable.of_finite Integrable.of_finite, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ = c := by
          have hc_sq : c ^ 2 = 1 + E := Real.sq_sqrt (by linarith)
          rw [← hc_sq]; field_simp [hc_pos.ne']; ring
  have h6000γ : 6000 * γ ≤ δ := by
    refine (abs_le_of_sq_le_sq' ?_ hδ0.le).2
    have hmul := mul_le_mul_of_nonneg_right hsample
      (show 0 ≤ δ ^ 2 * (Real.log m / (m : ℝ)) by positivity)
    have hlhs : boundedOrthonormalConstC * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * (Real.log S) ^ 2 *
        Real.log (Fintype.card n) * (δ ^ 2 * (Real.log m / (m : ℝ))) = (6000 * γ) ^ 2 := by
      rw [boundedOrthonormalConstC_def]; dsimp only [γ]
      rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg S), Real.sq_sqrt (mul_nonneg hlogN_nn hlogm_pos.le),
        Real.sq_sqrt hm_pos.le]
      field_simp [hδ0.ne', hm_pos.ne']; ring
    have hrhs : (m : ℝ) / Real.log m * (δ ^ 2 * (Real.log m / (m : ℝ))) = δ ^ 2 := by
      field_simp [hm_pos.ne', hlogm_pos.ne']
    rwa [hlhs, hrhs] at hmul
  have hE_le : 3 * E ≤ δ * c := by
    have h1 : E ≤ 2000 * γ * c :=
      (hsym.trans (mul_le_mul_of_nonneg_left hrad_int zero_le_two)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjensen (by positivity))
          zero_le_two).trans_eq (by ring))
    nlinarith [hc_pos]
  have hquad : 9 * E ^ 2 ≤ δ ^ 2 * (1 + E) := by
    calc 9 * E ^ 2 = (3 * E) ^ 2 := by ring
      _ ≤ (δ * c) ^ 2 := pow_le_pow_left₀ (by positivity) hE_le 2
      _ = δ ^ 2 * (1 + E) := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  by_contra hgt; push Not at hgt
  have hid : 9 * E ^ 2 - δ ^ 2 * (1 + E) =
      (2 * E - δ) * (4 * E + δ) + E ^ 2 + δ * E * (2 - δ) := by ring
  linarith [mul_pos (by linarith : 0 < 2 * E - δ) (by linarith : 0 < 4 * E + δ),
    sq_pos_of_pos (by linarith : 0 < E),
    mul_nonneg (mul_nonneg hδ0.le hE_nn) (by linarith : 0 ≤ 2 - δ)]

/-- **High-probability restricted isometry for bounded orthonormal systems** (explicit finite-sum
form): for $|n| \ge 2$, $m \ge 2$, $S \ge 2$, $\delta \in (0, 1]$, $\varepsilon \in (0, 1]$, and a
$K$-bounded orthonormal system $(\Phi_0, p)$ on $n$, under the sample-complexity bounds
$C_{\mathrm{BOS}}\,\delta^{-2} K^2 S \log^2(S) \log |n| \le m / \log m$ and
$D_{\mathrm{BOS}}\,\delta^{-2} K^2 S \log(\varepsilon^{-1}) \le m$, the $p^{\otimes m}$-probability
that $m^{-1/2} B(\omega)$ satisfies the complex $(S, \delta)$-restricted isometry property is at
least $1 - \varepsilon$. -/
theorem bounded_orthonormal_rip_sum_ge {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    {m S : ℕ} (hm : 2 ≤ m) (hS : 2 ≤ S) {δ ε K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Φ₀ : Matrix n n ℂ} {p : PMF n}
    (hbos : Matrix.IsBoundedOrthonormalSystem Φ₀ p K)
    (hsample_mean :
      boundedOrthonormalConstC * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * (Real.log S) ^ 2 *
        Real.log (Fintype.card n) ≤ (m : ℝ) / Real.log m)
    (hsample_tail :
      boundedOrthonormalConstD * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * Real.log (ε⁻¹) ≤ (m : ℝ)) :
    let _ := Classical.propDecidable
    1 - ε ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → n ↦
        Matrix.IsComplexRestrictedIsometry
          (((Real.sqrt m)⁻¹ : ℂ) • Matrix.rowSubmatrix Φ₀ ω) S δ),
      ∏ k : Fin m, (p (ω k)).toReal := by
  classical
  rcases eq_or_lt_of_le hε1 with rfl | _hε_lt
  · dsimp only; rw [sub_self]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  let _ : MeasurableSpace n := ⊤
  have _ : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  let P : Measure n := p.toMeasure
  let μ : Measure (Fin m → n) := Measure.pi (fun _ : Fin m ↦ P)
  have _ : MeasurableSingletonClass (Fin m → n) := ⟨fun ω ↦ by
    rw [show ({ω} : Set (Fin m → n)) = Set.univ.pi (fun k : Fin m ↦ {ω k}) by
      ext; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin m → n) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hK1 : 1 ≤ K := hbos.one_le_K
  set a : ℝ := K ^ 2 * (S : ℝ)
  have ha_ge_two : 2 ≤ a := by have hS2 : (2 : ℝ) ≤ S := Nat.ofNat_le_cast.mpr hS; nlinarith
  have ha_pos : 0 < a := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set 𝒟 : Set (n → ℂ) := Matrix.complexSparseDenseNet S n
  have _ : Countable ↥𝒟 := (Matrix.countable_complexSparseDenseNet S n).to_subtype
  have _ : Nonempty ↥𝒟 := ⟨⟨0, Matrix.zero_mem_complexSparseDenseNet S n⟩⟩
  let ι := ↥𝒟 × Bool
  let X : Fin m → (Fin m → n) → n := fun k ω ↦ ω k
  have hX_meas : ∀ k : Fin m, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hX_indep : iIndepFun X μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let f : ι → n → ℝ := fun j i ↦
    (if j.2 then (1 : ℝ) else -1) * (Matrix.rowSqProfile Φ₀ j.1.1 i - ‖WithLp.toLp 2 j.1.1‖ ^ 2)
  have hf_meas : ∀ j : ι, Measurable (f j) := fun j ↦ measurable_of_finite (f j)
  have hf_bdd : ∀ (j : ι) (i : n), |f j i| ≤ a := fun j i ↦ by
    have hx := Matrix.complexSparseDenseNet_subset_complexSparseUnitBall S n j.1.2
    have hg_nn : 0 ≤ Matrix.rowSqProfile Φ₀ j.1.1 i := Matrix.rowSqProfile_nonneg Φ₀ j.1.1 i
    have hg_le : Matrix.rowSqProfile Φ₀ j.1.1 i ≤ a :=
      (le_abs_self _).trans (Matrix.abs_rowSqProfile_le_of_mem_complexSparseUnitBall hbos.K_nonneg
        hbos.norm_entry_le hx i)
    have hnorm_nn : 0 ≤ ‖WithLp.toLp 2 j.1.1‖ ^ 2 := sq_nonneg _
    have hnorm_le : ‖WithLp.toLp 2 j.1.1‖ ^ 2 ≤ a :=
      ((pow_le_pow_left₀ (norm_nonneg _) hx.2 2).trans_eq (one_pow 2)).trans (by linarith)
    have hsign : |if j.2 then (1 : ℝ) else -1| = 1 := by cases j.2 <;> norm_num
    rw [abs_mul, hsign, one_mul, abs_le]; exact ⟨by linarith, by linarith⟩
  have hf_mean_P : ∀ j : ι, ∫ i : n, f j i ∂P = 0 := fun j ↦ by
    dsimp only [f]
    rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, smul_eq_mul, one_mul, PMF.integral_eq_sum]
    have hp_eq : ∑ i : n, (p i).toReal • Matrix.rowSqProfile Φ₀ j.1.1 i =
        ‖WithLp.toLp 2 j.1.1‖ ^ 2 := by
      simpa only [smul_eq_mul, Matrix.rowSqProfile_apply] using
        hbos.sum_toReal_mul_norm_mulVec_sq j.1.1
    rw [hp_eq, sub_self, mul_zero]
  have hmap_eval : ∀ k : Fin m, μ.map (X k) = P := fun k ↦
    (measurePreserving_eval (fun _ : Fin m ↦ P) k).map_eq
  have hf_mean : ∀ (j : ι) (k : Fin m), ∫ ω, f j (X k ω) ∂μ = 0 := fun j k ↦ by
    rw [← integral_map (hX_meas k).aemeasurable (hf_meas j).aestronglyMeasurable, hmap_eval k,
      hf_mean_P j]
  have hf_var_P : ∀ j : ι, ∫ i : n, (f j i) ^ 2 ∂P ≤ a := fun j ↦ by
    have hx := Matrix.complexSparseDenseNet_subset_complexSparseUnitBall S n j.1.2
    set μx : ℝ := ‖WithLp.toLp 2 j.1.1‖ ^ 2
    have hμx_le : μx ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hx.2 2).trans_eq (one_pow 2)
    have hsq_eq : ∀ i : n, (f j i) ^ 2 = (Matrix.rowSqProfile Φ₀ j.1.1 i - μx) ^ 2 := fun i ↦ by
      dsimp only [f]; rw [mul_pow]
      have hs1 : (if j.2 then (1 : ℝ) else -1) ^ 2 = 1 := by cases j.2 <;> norm_num
      rw [hs1, one_mul]
    have hint_g : ∫ i : n, Matrix.rowSqProfile Φ₀ j.1.1 i ∂P = μx := by
      rw [PMF.integral_eq_sum]
      simpa only [smul_eq_mul, Matrix.rowSqProfile_apply] using
        hbos.sum_toReal_mul_norm_mulVec_sq j.1.1
    have hint_expand : ∫ i : n, (f j i) ^ 2 ∂P =
        (∫ i : n, (Matrix.rowSqProfile Φ₀ j.1.1 i) ^ 2 ∂P) - μx ^ 2 := by
      have hfun : (fun i : n ↦ (f j i) ^ 2) = fun i : n ↦
          ((Matrix.rowSqProfile Φ₀ j.1.1 i) ^ 2 - 2 * μx * Matrix.rowSqProfile Φ₀ j.1.1 i) +
            μx ^ 2 := by ext i; rw [hsq_eq i]; ring
      rw [hfun, integral_add Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, hint_g,
        integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
    have hg2_le : ∫ i : n, (Matrix.rowSqProfile Φ₀ j.1.1 i) ^ 2 ∂P ≤ a * μx := by
      rw [← hint_g, ← integral_const_mul]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun i ↦ ?_
      have hnn := Matrix.rowSqProfile_nonneg Φ₀ j.1.1 i
      have hle := (le_abs_self _).trans (Matrix.abs_rowSqProfile_le_of_mem_complexSparseUnitBall
        hbos.K_nonneg hbos.norm_entry_le hx i)
      nlinarith
    nlinarith [sq_nonneg μx]
  let Δ (ω : Fin m → n) : ℝ := ⨆ x : ↥𝒟,
    |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
      ‖WithLp.toLp 2 x.1‖ ^ 2|
  have hsum_f : ∀ (x : ↥𝒟) (ω : Fin m → n),
      ∑ k : Fin m, (Matrix.rowSqProfile Φ₀ x.1 (ω k) - ‖WithLp.toLp 2 x.1‖ ^ 2) =
        (m : ℝ) * ((m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
          ‖WithLp.toLp 2 x.1‖ ^ 2) := fun x ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← norm_rowSubmatrix_mulVec_sq, mul_sub, mul_inv_cancel_left₀ hm_pos.ne']
  have hbdd_sum : ∀ ω : Fin m → n, BddAbove (range fun j : ι ↦ ∑ k : Fin m, f j (X k ω)) ∧
      BddAbove (range fun j : ι ↦ |∑ k : Fin m, f j (X k ω)|) := fun ω ↦ by
    have hbound : ∀ j : ι, |∑ k : Fin m, f j (X k ω)| ≤ (m : ℝ) * a := fun j ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : Fin m ↦ a) fun k _ ↦ hf_bdd j (ω k)).trans_eq (by simp))
    exact ⟨⟨(m : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hbound j)⟩,
      ⟨(m : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact hbound j⟩⟩
  have hZ_eq : ∀ ω : Fin m → n, (⨆ j : ι, ∑ k : Fin m, f j (X k ω)) = (m : ℝ) * Δ ω := fun ω ↦ by
    have hbdd_Δ := bddAbove_denseNet_discrepancy S hbos.K_nonneg hbos.norm_entry_le ω
    refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
    · have hj_abs : ∑ k : Fin m, f j (X k ω) ≤
          (m : ℝ) * |(m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec j.1.1)‖ ^ 2 -
            ‖WithLp.toLp 2 j.1.1‖ ^ 2| := by
        dsimp only [f, X]; rw [← Finset.mul_sum, hsum_f j.1 ω]
        cases j.2
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) hm_pos.le
        · simp only [↓reduceIte, one_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) hm_pos.le
      exact hj_abs.trans (mul_le_mul_of_nonneg_left (le_ciSup hbdd_Δ j.1) hm_pos.le)
    · dsimp only [Δ]; rw [Real.mul_iSup_of_nonneg hm_pos.le]; refine ciSup_le fun x ↦ ?_
      set r : ℝ := (m : ℝ)⁻¹ * ‖WithLp.toLp 2 ((Matrix.rowSubmatrix Φ₀ ω).mulVec x.1)‖ ^ 2 -
        ‖WithLp.toLp 2 x.1‖ ^ 2
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr, show (m : ℝ) * r = ∑ k : Fin m, f (x, true) (X k ω) by
          dsimp only [f, X]; simp only [↓reduceIte, one_mul]; exact (hsum_f x ω).symm]
        exact le_ciSup (hbdd_sum ω).1 (x, true)
      · rw [abs_of_nonpos hr, mul_neg, show -((m : ℝ) * r) = ∑ k : Fin m, f (x, false) (X k ω) by
          dsimp only [f, X]
          simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Finset.sum_neg_distrib]
          rw [hsum_f x ω]]
        exact le_ciSup (hbdd_sum ω).1 (x, false)
  have hZ_abs_eq : ∀ ω : Fin m → n,
      (⨆ j : ι, |∑ k : Fin m, f j (X k ω)|) = ⨆ j : ι, ∑ k : Fin m, f j (X k ω) := fun ω ↦ by
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun j ↦ (le_abs_self _).trans (le_ciSup (hbdd_sum ω).2 j))
    rcases le_abs.mp (le_refl |∑ k : Fin m, f j (X k ω)|) with hpos | hneg
    · exact hpos.trans (le_ciSup (hbdd_sum ω).1 j)
    · have hflip : -(∑ k : Fin m, f j (X k ω)) = ∑ k : Fin m, f (j.1, !j.2) (X k ω) := by
        dsimp only [f, X]; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by cases j.2 <;> simp
      exact (hneg.trans_eq hflip).trans (le_ciSup (hbdd_sum ω).1 (j.1, !j.2))
  have hEZ_le : ∫ ω, (⨆ j : ι, ∑ k : Fin m, f j (X k ω)) ∂μ ≤ (m : ℝ) * (δ / 2) := by
    rw [show (fun ω ↦ ⨆ j : ι, ∑ k : Fin m, f j (X k ω)) = fun ω ↦ (m : ℝ) * Δ ω from
      funext hZ_eq, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    rw [integral_fintype Integrable.of_finite, show (∑ ω : Fin m → n, μ.real {ω} • Δ ω) =
      ∑ ω : Fin m → n, (∏ k : Fin m, (p (ω k)).toReal) * Δ ω from
        Finset.sum_congr rfl fun ω _ ↦ by rw [pmf_pi_measureReal_singleton p ω, smul_eq_mul]]
    exact bounded_orthonormal_expected_discrepancy_le hn hm hS hδ0 hδ1 hbos hsample_mean
  have hσ_le : (⨆ j : ι, ∑ k : Fin m, ∫ ω, (f j (X k ω)) ^ 2 ∂μ) ≤ (m : ℝ) * a := by
    refine ciSup_le fun j ↦ ?_
    calc ∑ k : Fin m, ∫ ω, (f j (X k ω)) ^ 2 ∂μ
      _ = ∑ _k : Fin m, ∫ i : n, (f j i) ^ 2 ∂P := Finset.sum_congr rfl fun k _ ↦ by
          rw [← hmap_eval k]
          exact (integral_map (hX_meas k).aemeasurable
            ((hf_meas j).pow_const 2).aestronglyMeasurable).symm
      _ ≤ ∑ _k : Fin m, a := Finset.sum_le_sum fun _ _ ↦ hf_var_P j
      _ = (m : ℝ) * a := by simp
  set V : ℝ := ∫ ω, (⨆ j : ι, ∑ k : Fin m, (f j (X k ω)) ^ 2) ∂μ
  have hma_nn : 0 ≤ (m : ℝ) * a := by positivity
  have hV_le : V ≤ 5 * (m : ℝ) * a := by
    have hlt := integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_eight_mul
      hX_meas hX_indep hf_meas ha_pos.le hf_bdd hf_mean
    rw [integral_congr_ae (ae_of_all μ hZ_abs_eq)] at hlt
    have h8 : 8 * a * ∫ ω, (⨆ j : ι, ∑ k : Fin m, f j (X k ω)) ∂μ ≤ 4 * ((m : ℝ) * a) := by
      calc 8 * a * ∫ ω, (⨆ j : ι, ∑ k : Fin m, f j (X k ω)) ∂μ
        _ ≤ 8 * a * ((m : ℝ) * (δ / 2)) := mul_le_mul_of_nonneg_left hEZ_le (by positivity)
        _ = 4 * δ * ((m : ℝ) * a) := by ring
        _ ≤ 4 * 1 * ((m : ℝ) * a) := by gcongr
        _ = 4 * ((m : ℝ) * a) := by ring
    linarith
  set t : ℝ := (m : ℝ) * δ / 2
  have ht_nn : 0 ≤ t := by positivity
  have htail_bern := talagrand_empirical_upper_bernstein hX_meas hX_indep hf_meas ha_pos hf_bdd
    ht_nn
  have hexp_le_ε : Real.exp (-(1 / 64) * (t ^ 2 / (V + a * t))) ≤ ε := by
    have hbdd_sq : ∀ ω : Fin m → n,
        BddAbove (range fun j : ι ↦ ∑ k : Fin m, (f j (X k ω)) ^ 2) := fun ω ↦
      ⟨(m : ℝ) * a ^ 2, by
        rintro _ ⟨j, rfl⟩
        exact (Finset.sum_le_sum (g := fun _ : Fin m ↦ a ^ 2) fun k _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd j (ω k)) 2).trans_eq
            (by simp)⟩
    have hVat_pos : 0 < V + a * t := by
      have j₀ : ι := (⟨0, Matrix.zero_mem_complexSparseDenseNet S n⟩, true)
      have hV_nn : 0 ≤ V := integral_nonneg fun ω ↦
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (le_ciSup (hbdd_sq ω) j₀)
      linarith [mul_pos ha_pos (by positivity : 0 < t)]
    have hat_le : a * t ≤ (1 / 2) * ((m : ℝ) * a) := by
      calc a * t = (δ / 2) * ((m : ℝ) * a) := by dsimp only [t]; ring
        _ ≤ (1 / 2) * ((m : ℝ) * a) := by gcongr
    have hVat_le : V + a * t ≤ 6 * (m : ℝ) * a := by linarith
    have hquot_ge : (m : ℝ) * δ ^ 2 / (1536 * a) ≤ (1 / 64) * (t ^ 2 / (V + a * t)) := by
      have h1 : t ^ 2 / (6 * (m : ℝ) * a) ≤ t ^ 2 / (V + a * t) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hVat_pos hVat_le
      have h2 : (1 / 64) * (t ^ 2 / (6 * (m : ℝ) * a)) = (m : ℝ) * δ ^ 2 / (1536 * a) := by
        dsimp only [t]; field_simp [hm_pos.ne', ha_pos.ne']; ring
      linarith
    have hlog_le : Real.log (ε⁻¹) ≤ (m : ℝ) * δ ^ 2 / (1536 * a) := by
      rw [le_div_iff₀ (by positivity : 0 < 1536 * a)]
      have hm_tail := mul_le_mul_of_nonneg_right hsample_tail (sq_nonneg δ)
      rw [boundedOrthonormalConstD_def] at hm_tail
      have hlhs : 1536 * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * Real.log (ε⁻¹) * δ ^ 2 =
          Real.log (ε⁻¹) * (1536 * a) := by dsimp only [a]; field_simp [hδ0.ne']
      rwa [hlhs] at hm_tail
    have hexp_arg : -(1 / 64) * (t ^ 2 / (V + a * t)) ≤ Real.log ε := by
      have hinv_log : -Real.log (ε⁻¹) = Real.log ε := by rw [Real.log_inv, neg_neg]
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hε0)
  let Good : (Fin m → n) → Prop := fun ω ↦
    Matrix.IsComplexRestrictedIsometry (((Real.sqrt m)⁻¹ : ℂ) • Matrix.rowSubmatrix Φ₀ ω) S δ
  let Bad : Set (Fin m → n) :=
    {ω | ∫ ω', (⨆ j : ι, ∑ k : Fin m, f j (X k ω')) ∂μ + t ≤ ⨆ j : ι, ∑ k : Fin m, f j (X k ω)}
  have hcomp_sub : {ω : Fin m → n | ¬ Good ω} ⊆ Bad := fun ω hnot ↦ by
    change ∫ ω', (⨆ j : ι, ∑ k : Fin m, f j (X k ω')) ∂μ + t ≤ ⨆ j : ι, ∑ k : Fin m, f j (X k ω)
    by_contra hlt; push Not at hlt
    have hmΔ_lt : (m : ℝ) * Δ ω < (m : ℝ) * δ := by
      rw [← hZ_eq ω]; dsimp only [t] at hlt; linarith [hEZ_le]
    have hΔ_le : Δ ω ≤ δ := (lt_of_mul_lt_mul_left hmΔ_lt hm_pos.le).le
    apply hnot; change Matrix.IsComplexRestrictedIsometry _ S δ
    rw [Matrix.isComplexRestrictedIsometry_iff_forall_complexSparseDenseNet _ S hδ0.le]
    intro x hx; rw [norm_inv_sqrt_smul_rowSubmatrix_sq]
    exact (le_ciSup (bddAbove_denseNet_discrepancy S hbos.K_nonneg hbos.norm_entry_le ω)
      ⟨x, hx⟩).trans hΔ_le
  let Fbad : Finset (Fin m → n) := Finset.univ.filter (fun ω : Fin m → n ↦ ¬ Good ω)
  have hbad_prob : (∑ ω ∈ Fbad, ∏ k : Fin m, (p (ω k)).toReal) ≤ ε := by
    have hmeas_eq :
        (∑ ω ∈ Fbad, ∏ k : Fin m, (p (ω k)).toReal) = μ.real {ω : Fin m → n | ¬ Good ω} := by
      have hset : {ω : Fin m → n | ¬ Good ω} = (Fbad : Set (Fin m → n)) := by ext; simp [Fbad]
      rw [hset, measureReal_def, ← sum_measure_singleton,
        ENNReal.toReal_sum fun ω _ ↦ measure_ne_top μ {ω}]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [← measureReal_def, pmf_pi_measureReal_singleton p ω]
    exact hmeas_eq.trans_le ((measureReal_mono hcomp_sub).trans (htail_bern.trans hexp_le_ε))
  let Fgood : Finset (Fin m → n) := Finset.univ.filter Good
  have hpart : (∑ ω ∈ Fgood, ∏ k : Fin m, (p (ω k)).toReal) +
      ∑ ω ∈ Fbad, ∏ k : Fin m, (p (ω k)).toReal = 1 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ Good _).trans (sum_prod_toReal_eq_one p m)
  have hgood_ge : 1 - ε ≤ ∑ ω ∈ Fgood, ∏ k : Fin m, (p (ω k)).toReal := by linarith
  dsimp only
  exact hgood_ge.trans_eq (Finset.sum_congr (by ext ω; simp [Fgood, Good]) fun _ _ ↦ rfl)

/-- **High-probability restricted isometry for bounded orthonormal systems** (`iidSampleRipProb`
form): under the hypotheses of `bounded_orthonormal_rip_sum_ge`,
$1 - \varepsilon \le \mathrm{iidSampleRipProb}\,\Phi_0\,p\,m\,S\,\delta$. -/
theorem one_sub_le_iidSampleRipProb {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    {m S : ℕ} (hm : 2 ≤ m) (hS : 2 ≤ S) {δ ε K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Φ₀ : Matrix n n ℂ} {p : PMF n}
    (hbos : Matrix.IsBoundedOrthonormalSystem Φ₀ p K)
    (hsample_mean :
      boundedOrthonormalConstC * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * (Real.log S) ^ 2 *
        Real.log (Fintype.card n) ≤ (m : ℝ) / Real.log m)
    (hsample_tail :
      boundedOrthonormalConstD * δ⁻¹ ^ 2 * K ^ 2 * (S : ℝ) * Real.log (ε⁻¹) ≤ (m : ℝ)) :
    1 - ε ≤ iidSampleRipProb Φ₀ p m S δ :=
  bounded_orthonormal_rip_sum_ge hn hm hS hδ0 hδ1 hε0 hε1 hbos hsample_mean hsample_tail

/-- The restricted isometry threshold $1 / 3$ lies strictly below $\sqrt{2} - 1$. -/
theorem one_third_lt_sqrt_two_sub_one : (1 / 3 : ℝ) < Real.sqrt 2 - 1 := by
  have h : (4 / 3 : ℝ) < Real.sqrt 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 / 3 : ℝ) ^ 2 < 2))
  linarith

/-- **Order-$2 s$ sparse-recovery specialization at $\delta = 1 / 3 < \sqrt{2} - 1$**: for
$|n| \ge 2$, $m \ge 2$, $s \ge 2$, $\varepsilon \in (0, 1]$, and a $K$-bounded orthonormal system
$(\Phi_0, p)$ on $n$, if $C_\star K^2 s \log^2(s) \log |n| \le m / \log m$ and
$D_\star K^2 s \log(\varepsilon^{-1}) \le m$, then $m^{-1/2} B(\omega)$ satisfies the complex
$(2 s, 1 / 3)$-restricted isometry property with probability at least $1 - \varepsilon$. -/
theorem one_sub_le_iidSampleRipProb_two_mul_one_third {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {m s : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s) {ε K : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Φ₀ : Matrix n n ℂ} {p : PMF n}
    (hbos : Matrix.IsBoundedOrthonormalSystem Φ₀ p K)
    (hsample_mean : boundedOrthonormalRecoveryConstC * K ^ 2 * (s : ℝ) * (Real.log s) ^ 2 *
      Real.log (Fintype.card n) ≤ (m : ℝ) / Real.log m)
    (hsample_tail : boundedOrthonormalRecoveryConstD * K ^ 2 * (s : ℝ) * Real.log (ε⁻¹) ≤ (m : ℝ)) :
    1 - ε ≤ iidSampleRipProb Φ₀ p m (2 * s) (1 / 3) := by
  refine one_sub_le_iidSampleRipProb hn hm (by omega) (by norm_num) (by norm_num) hε0 hε1 hbos ?_ ?_
  · have hs2 : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    have hlog2s_nn : 0 ≤ Real.log (2 * (s : ℝ)) := Real.log_nonneg (by linarith)
    have hlog2s_le : Real.log (2 * (s : ℝ)) ≤ 2 * Real.log s :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * (s : ℝ) ≤ (s : ℝ) ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hlog2s_sq : (Real.log (2 * (s : ℝ))) ^ 2 ≤ 4 * (Real.log s) ^ 2 :=
      (pow_le_pow_left₀ hlog2s_nn hlog2s_le 2).trans_eq (by ring)
    have hlogN_nn : 0 ≤ Real.log (Fintype.card n) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card n))
    refine (?_ : _ ≤ boundedOrthonormalRecoveryConstC * K ^ 2 * (s : ℝ) * (Real.log s) ^ 2 *
        Real.log (Fintype.card n)).trans hsample_mean
    rw [boundedOrthonormalConstC_def, boundedOrthonormalRecoveryConstC_def]; push_cast
    calc 36000000 * (1 / 3 : ℝ)⁻¹ ^ 2 * K ^ 2 * (2 * (s : ℝ)) *
          (Real.log (2 * (s : ℝ))) ^ 2 * Real.log (Fintype.card n)
      _ = 36000000 * (1 / 3 : ℝ)⁻¹ ^ 2 * K ^ 2 * (2 * (s : ℝ)) *
            Real.log (Fintype.card n) * (Real.log (2 * (s : ℝ))) ^ 2 := by ring
      _ ≤ 36000000 * (1 / 3 : ℝ)⁻¹ ^ 2 * K ^ 2 * (2 * (s : ℝ)) *
            Real.log (Fintype.card n) * (4 * (Real.log s) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog2s_sq (by positivity)
      _ = 2592000000 * K ^ 2 * (s : ℝ) * (Real.log s) ^ 2 * Real.log (Fintype.card n) := by ring
  · refine (?_ : _ ≤ boundedOrthonormalRecoveryConstD * K ^ 2 * (s : ℝ) *
        Real.log (ε⁻¹)).trans hsample_tail
    rw [boundedOrthonormalConstD_def, boundedOrthonormalRecoveryConstD_def]; push_cast
    exact le_of_eq (by ring)

/-! ### 4. Joint Non-Vacuity and Sharpness Counterexample at $S = 1$ -/

section RipWitnesses

/-- Sharpness of $S \ge 2$ in the logarithmic sample-complexity bound: on `Fin 3` with
$\Phi_0 = \sqrt{3}\,I_3$ and uniform $p$, every $2$-sample realization misses at least one
coordinate in `Fin 3` and therefore fails the $(1, 1 / 2)$-restricted isometry property with
probability $1$ ($\mathrm{iidSampleRipProb}\,\Phi_0\,p\,2\,1\,(1 / 2) = 0$), even though at $S = 1$
for every $C \in \mathbb{R}$ and $D > 0$ there exists $\varepsilon \in (0, 1)$ satisfying both
sample-complexity inequalities while $\mathrm{iidSampleRipProb}\,\Phi_0\,p\,2\,1\,(1 / 2) <
1 - \varepsilon$. -/
theorem exists_not_bounded_orthonormal_rip_at_S_eq_one :
    ∃ (Φ₀ : Matrix (Fin 3) (Fin 3) ℂ) (p : PMF (Fin 3)),
      Matrix.IsBoundedOrthonormalSystem Φ₀ p (Real.sqrt 3) ∧
      iidSampleRipProb Φ₀ p 2 1 (1 / 2) = 0 ∧
      ∀ (C : ℝ) {D : ℝ}, 0 < D →
        ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
          C * (1 / 2 : ℝ)⁻¹ ^ 2 * (Real.sqrt 3) ^ 2 * ((1 : ℕ) : ℝ) *
            (Real.log (1 : ℕ)) ^ 2 * Real.log (Fintype.card (Fin 3)) ≤
              ((2 : ℕ) : ℝ) / Real.log (2 : ℕ) ∧
          D * (1 / 2 : ℝ)⁻¹ ^ 2 * (Real.sqrt 3) ^ 2 * ((1 : ℕ) : ℝ) *
            Real.log (ε⁻¹) ≤ ((2 : ℕ) : ℝ) ∧
          iidSampleRipProb Φ₀ p 2 1 (1 / 2) < 1 - ε := by
  classical
  let Φ₀ : Matrix (Fin 3) (Fin 3) ℂ := (Real.sqrt 3 : ℂ) • 1
  have hp_sum : ∑ _i : Fin 3, (3 : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let p : PMF (Fin 3) := PMF.ofFintype (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹) hp_sum
  have hbos : Matrix.IsBoundedOrthonormalSystem Φ₀ p (Real.sqrt 3) := by
    refine ⟨Real.sqrt_nonneg 3, fun i j ↦ ?_, fun x ↦ ?_⟩
    · by_cases hij : i = j <;> simp [Φ₀, hij, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
    · rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [p, Φ₀, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      change 3⁻¹ * (3 * ‖x i‖ ^ 2) = ‖x i‖ ^ 2; ring
  have hprob_zero : iidSampleRipProb Φ₀ p 2 1 (1 / 2) = 0 := by
    rw [iidSampleRipProb_def]; refine Finset.sum_eq_zero fun ω hω ↦ ?_; exfalso
    have hrip := (Finset.mem_filter.mp hω).2
    have hcard_lt : (Finset.univ.image ω).card < (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_image_le.trans_lt (by simp)
    obtain ⟨j₀, _, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    let e : Fin 3 → ℂ := Pi.single j₀ 1
    have he_sp : Matrix.IsComplexSparseVec 1 e :=
      Matrix.isComplexSparseVec_of_support_subset (T := {j₀})
        (Matrix.complexSparseSupport_subset_iff.mpr fun j hj ↦
          Pi.single_eq_of_ne (Finset.notMem_singleton.mp hj) 1) (by simp)
    have he_norm : ‖WithLp.toLp 2 e‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j₀]
      · simp [e]
      · intro j _ hj
        simp only [e, Pi.single_eq_of_ne hj 1, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
    have hmul_zero :
        (((Real.sqrt (2 : ℕ))⁻¹ : ℂ) • Matrix.rowSubmatrix Φ₀ ω).mulVec e = 0 := by
      ext k
      have hne : ω k ≠ j₀ := fun heq ↦ hj₀_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq⟩)
      simp [Matrix.mulVec, dotProduct, Matrix.rowSubmatrix_apply, Φ₀, e, Matrix.one_apply, hne]
    have hlow := (hrip.2 e he_sp).1
    rw [he_norm, hmul_zero, WithLp.toLp_zero, norm_zero] at hlow; norm_num at hlow
  refine ⟨Φ₀, p, hbos, hprob_zero, fun C {D} hD ↦ ?_⟩
  let ε : ℝ := Real.exp (-(12 * D)⁻¹)
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr (by positivity)))
  refine ⟨ε, hε0, hε1, ?_, ?_, by rw [hprob_zero]; linarith⟩
  · simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul]
    exact div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  · have hlog_inv : Real.log (ε⁻¹) = (12 * D)⁻¹ := by
      dsimp only [ε]; rw [← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog_inv, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hlhs : D * (1 / 2 : ℝ)⁻¹ ^ 2 * 3 * ((1 : ℕ) : ℝ) * (12 * D)⁻¹ = 1 := by
      push_cast; field_simp [hD.ne']; norm_num
    rw [hlhs]; norm_num

/-- Joint main-theorem non-vacuity witness: on `Fin 2` under the uniform probability mass function
and the $2 \times 2$ Hadamard system ($K = 1$), there exists $m \ge 2$ satisfying all hypotheses of
`one_sub_le_iidSampleRipProb` simultaneously at $S = 2$, $\delta = 1$, and $\varepsilon = 1 / 2$,
yielding $\mathrm{iidSampleRipProb}\,\Phi_0\,p\,m\,2\,1 \ge 1 / 2$. -/
theorem exists_bounded_orthonormal_rip_witness :
    ∃ (Φ₀ : Matrix (Fin 2) (Fin 2) ℂ) (p : PMF (Fin 2)) (m : ℕ),
      2 ≤ Fintype.card (Fin 2) ∧ 2 ≤ m ∧
      Matrix.IsBoundedOrthonormalSystem Φ₀ p 1 ∧
      boundedOrthonormalConstC * (1 : ℝ)⁻¹ ^ 2 * 1 ^ 2 * ((2 : ℕ) : ℝ) *
        (Real.log (2 : ℕ)) ^ 2 * Real.log (Fintype.card (Fin 2)) ≤ (m : ℝ) / Real.log m ∧
      boundedOrthonormalConstD * (1 : ℝ)⁻¹ ^ 2 * 1 ^ 2 * ((2 : ℕ) : ℝ) *
        Real.log ((1 / 2 : ℝ)⁻¹) ≤ (m : ℝ) ∧
      (1 / 2 : ℝ) ≤ iidSampleRipProb Φ₀ p m 2 1 := by
  let Φ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  let p : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two, ENNReal.add_halves])
  have hbos : Matrix.IsBoundedOrthonormalSystem Φ₀ p 1 :=
    Matrix.isBoundedOrthonormalSystem_hadamard_fin2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
  let m : ℕ := 2 ^ 32
  have hm2 : 2 ≤ m := by dsimp only [m]; norm_num
  have hm_eq : (m : ℝ) = (2 : ℝ) ^ (32 : ℕ) := by dsimp only [m]; norm_num
  have hmean : boundedOrthonormalConstC * (1 : ℝ)⁻¹ ^ 2 * 1 ^ 2 * ((2 : ℕ) : ℝ) *
      (Real.log (2 : ℕ)) ^ 2 * Real.log (Fintype.card (Fin 2)) ≤ (m : ℝ) / Real.log m := by
    rw [boundedOrthonormalConstC_def, Fintype.card_fin]
    have hlog2_cube : (Real.log 2) ^ 2 * Real.log 2 ≤ 1 := by nlinarith [sq_nonneg (Real.log 2)]
    have hlhs : 36000000 * (1 : ℝ)⁻¹ ^ 2 * 1 ^ 2 * ((2 : ℕ) : ℝ) *
        (Real.log (2 : ℕ)) ^ 2 * Real.log (2 : ℕ) ≤ 72000000 := by push_cast; nlinarith
    have hlogm_pos : 0 < Real.log (m : ℝ) := by rw [hm_eq]; exact Real.log_pos (by norm_num)
    have hlogm_le : Real.log (m : ℝ) ≤ 32 := by
      rw [hm_eq, Real.log_pow, Nat.cast_ofNat]; nlinarith
    have hm_ge : (2304000000 : ℝ) ≤ (m : ℝ) := by rw [hm_eq]; norm_num
    exact hlhs.trans ((le_div_iff₀ hlogm_pos).mpr (by linarith))
  have htail : boundedOrthonormalConstD * (1 : ℝ)⁻¹ ^ 2 * 1 ^ 2 * ((2 : ℕ) : ℝ) *
      Real.log ((1 / 2 : ℝ)⁻¹) ≤ (m : ℝ) := by
    rw [boundedOrthonormalConstD_def, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num, hm_eq]
    have hm_ge : (3072 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
    push_cast; linarith
  refine ⟨Φ₀, p, m, by simp, hm2, hbos, hmean, htail, ?_⟩
  linarith [one_sub_le_iidSampleRipProb (n := Fin 2) (by simp) hm2 (le_refl 2) zero_lt_one le_rfl
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hbos hmean htail]

end RipWitnesses
end ProbabilityTheory
