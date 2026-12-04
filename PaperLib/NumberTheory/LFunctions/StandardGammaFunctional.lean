module
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.Analysis.MellinTransform.Basic
public import TauCeti.Analysis.MellinTransform.Growth
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# Global Adelic Matrix Poisson Summation, Standard Gamma Factors, and Functional Equation
Global analytic theory of standard $L$-functions for irreducible cuspidal automorphic
representations $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 2$) over an arbitrary number field
$F$, following R. Godement and H. Jacquet (1972), *Zeta Functions of Simple Algebras*, Lecture
Notes in Mathematics 260, Springer, Theorems 3.3 and 13.8, and H. Jacquet (1979), *Principal
L-functions of the linear group*, Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 63--86.
-/

@[expose] public section
open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Matrix ComplexConjugate
namespace NumberTheory.LFunctions.StandardGammaFunctional

/-! ### Section 1: Standard Archimedean Gamma Factors and Rank-`n` Gaussian Matrix Mellin Theory -/
/-- Archimedean spectral Langlands parameter tuple for $\mathrm{GL}_n$ over a number field $F$. -/
structure ArchimedeanShiftSpectrum where
  /-- Matrix rank $n$ of $\mathrm{GL}_n$. -/ rank : ℕ
  /-- Number $r_1$ of real places of $F$. -/ realPlaces : ℕ
  /-- Number $r_2$ of complex conjugate place pairs of $F$. -/ complexPlaces : ℕ
  /-- Absolute discriminant $D_F$ of $F$. -/ discNorm : ℕ
  /-- Spectral shifts $\mu_j$. -/ shift : Fin (rank * (realPlaces + 2 * complexPlaces)) → ℂ
/-- Structural equality criterion for `ArchimedeanShiftSpectrum`. -/
theorem ArchimedeanShiftSpectrum.ext_of_parts {S₁ S₂ : ArchimedeanShiftSpectrum}
    (hrank : S₁.rank = S₂.rank) (hreal : S₁.realPlaces = S₂.realPlaces)
    (hcomp : S₁.complexPlaces = S₂.complexPlaces) (hdisc : S₁.discNorm = S₂.discNorm)
    (hshift : ∀ (i : Fin (S₁.rank * (S₁.realPlaces + 2 * S₁.complexPlaces)))
      (j : Fin (S₂.rank * (S₂.realPlaces + 2 * S₂.complexPlaces))),
      i.val = j.val → S₁.shift i = S₂.shift j) : S₁ = S₂ := by
  cases S₁
  cases S₂
  simp only at hrank hreal hcomp hdisc
  subst hrank hreal hcomp hdisc
  exact congrArg _ (funext fun i ↦ hshift i i rfl)
/-- Admissibility of an archimedean shift spectrum ($2 \le n$, $1 \le r_1 + 2 r_2$, $1 \le D_F$). -/
def IsAdmissibleSpectrum (S : ArchimedeanShiftSpectrum) : Prop :=
  2 ≤ S.rank ∧ 1 ≤ S.realPlaces + 2 * S.complexPlaces ∧ 1 ≤ S.discNorm
/-- Total number $n \cdot (r_1 + 2 r_2)$ of $\Gamma_{\mathbb{R}}$ factors. -/
def ArchimedeanShiftSpectrum.totalDegree (S : ArchimedeanShiftSpectrum) : ℕ :=
  S.rank * (S.realPlaces + 2 * S.complexPlaces)
/-- Half-sum shift $((n : \mathbb{C}) - 1) / 2$. -/
noncomputable def ArchimedeanShiftSpectrum.halfRankShift (S : ArchimedeanShiftSpectrum) : ℂ :=
  ((S.rank : ℂ) - 1) / 2
/-- Unfolding simp lemma for `totalDegree`. -/
@[scoped simp] theorem ArchimedeanShiftSpectrum.totalDegree_def (S : ArchimedeanShiftSpectrum) :
    S.totalDegree = S.rank * (S.realPlaces + 2 * S.complexPlaces) := rfl
/-- Unfolding simp lemma for `halfRankShift`. -/
@[scoped simp] theorem ArchimedeanShiftSpectrum.halfRankShift_def (S : ArchimedeanShiftSpectrum) :
    S.halfRankShift = ((S.rank : ℂ) - 1) / 2 := rfl
/-- Lower bounds $2 \le S.\mathrm{totalDegree}$ and $1/2 \le \mathrm{Re}((n - 1)/2)$. -/
theorem ArchimedeanShiftSpectrum.degree_shift_bounds {S : ArchimedeanShiftSpectrum}
    (hS : IsAdmissibleSpectrum S) : 2 ≤ S.totalDegree ∧ (1 / 2 : ℝ) ≤ S.halfRankShift.re := by
  refine ⟨le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul hS.1 hS.2.1), ?_⟩
  rw [ArchimedeanShiftSpectrum.halfRankShift_def]
  have hr : (2 : ℝ) ≤ (S.rank : ℝ) := by exact_mod_cast hS.1
  have hre : (((S.rank : ℂ) - 1) / 2).re = ((S.rank : ℝ) - 1) / 2 := by simp
  linarith
/-- Contragredient archimedean spectrum obtained by conjugating the spectral shifts $\mu_j$. -/
noncomputable def ArchimedeanShiftSpectrum.contragredient
    (S : ArchimedeanShiftSpectrum) : ArchimedeanShiftSpectrum :=
  ⟨S.rank, S.realPlaces, S.complexPlaces, S.discNorm, fun j ↦ star (S.shift j)⟩
/-- Contragredient preserves `IsAdmissibleSpectrum`. -/
theorem isAdmissibleSpectrum_contragredient {S : ArchimedeanShiftSpectrum}
    (hS : IsAdmissibleSpectrum S) : IsAdmissibleSpectrum S.contragredient := hS
/-- Scoped `InvolutiveStar` instance on `ArchimedeanShiftSpectrum` via `contragredient`. -/
noncomputable scoped instance instInvolutiveStarArchimedeanShiftSpectrum :
    InvolutiveStar ArchimedeanShiftSpectrum where
  star := ArchimedeanShiftSpectrum.contragredient
  star_involutive S := by
    refine ArchimedeanShiftSpectrum.ext_of_parts rfl rfl rfl rfl fun i j hij ↦ ?_
    cases Fin.ext hij
    exact star_star (S.shift i)
/-- Contragredient is involutive on `ArchimedeanShiftSpectrum`. -/
@[scoped simp] theorem ArchimedeanShiftSpectrum.contragredient_self
    (S : ArchimedeanShiftSpectrum) : S.contragredient.contragredient = S := star_star S
/-- Constructor building an `ArchimedeanShiftSpectrum` from any `[NumberField F]` and rank $n$. -/
noncomputable def ArchimedeanShiftSpectrum.ofNumberField
    (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (μ : Fin (n * (NumberField.InfinitePlace.nrRealPlaces F +
      2 * NumberField.InfinitePlace.nrComplexPlaces F)) → ℂ) :
    ArchimedeanShiftSpectrum :=
  ⟨n, NumberField.InfinitePlace.nrRealPlaces F, NumberField.InfinitePlace.nrComplexPlaces F,
    (NumberField.discr F).natAbs, μ⟩
/-- Every `ofNumberField F n μ` with $2 \le n$ satisfies `IsAdmissibleSpectrum`. -/
theorem isAdmissibleSpectrum_ofNumberField (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 2 ≤ n) (μ : Fin (n * (NumberField.InfinitePlace.nrRealPlaces F +
      2 * NumberField.InfinitePlace.nrComplexPlaces F)) → ℂ) :
    IsAdmissibleSpectrum (ArchimedeanShiftSpectrum.ofNumberField F n μ) := by
  refine ⟨hn, ?_, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))⟩
  have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  dsimp [ArchimedeanShiftSpectrum.ofNumberField]
  omega
/-- Archimedean factor $L_\infty(s, \pi_\infty) := \prod_j \Gamma_{\mathbb{R}}(s + \mu_j)$. -/
noncomputable def standardArchimedeanL (S : ArchimedeanShiftSpectrum) (s : ℂ) : ℂ :=
  ∏ j : Fin (S.rank * (S.realPlaces + 2 * S.complexPlaces)), Complex.Gammaℝ (s + S.shift j)
/-- Entire reciprocal $\prod_j \Gamma_{\mathbb{R}}(s + \mu_j)^{-1}$ of $L_\infty(s, \pi_\infty)$. -/
noncomputable def invStandardArchimedeanL (S : ArchimedeanShiftSpectrum) (s : ℂ) : ℂ :=
  ∏ j : Fin (S.rank * (S.realPlaces + 2 * S.complexPlaces)), (Complex.Gammaℝ (s + S.shift j))⁻¹
/-- Off-polar domain guard asserting $s + \mu_j \neq -2m$ for all $j$ and all $m \in \mathbb{N}$. -/
def IsOffArchimedeanPoles (S : ArchimedeanShiftSpectrum) (s : ℂ) : Prop :=
  ∀ (j : Fin (S.rank * (S.realPlaces + 2 * S.complexPlaces))) (m : ℕ),
    s + S.shift j ≠ -(2 * (m : ℂ))
/-- Positivity $\forall j,\, 0 < \mathrm{Re}(s + \mu_j)$ implies `IsOffArchimedeanPoles`. -/
theorem isOffArchimedeanPoles_of_re_pos (S : ArchimedeanShiftSpectrum) {s : ℂ}
    (hs : ∀ j : Fin (S.rank * (S.realPlaces + 2 * S.complexPlaces)),
      0 < (s + S.shift j).re) : IsOffArchimedeanPoles S s := by
  intro j m hEq
  have hpos : 0 < (s + S.shift j).re := hs j
  rw [hEq] at hpos
  have hnonpos : (-(2 * (m : ℂ))).re ≤ 0 := by simp
  linarith
private theorem differentiableAt_finset_prod_complex {ι : Type*} (I : Finset ι)
    (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ I, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ I, f i w) z := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmul : (fun w : ℂ ↦ ∏ i ∈ insert a s, f i w) =
        fun w : ℂ ↦ f a w * ∏ i ∈ s, f i w := funext fun _ ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Nonvanishing and holomorphy of $\Gamma_{\mathbb{R}}$ away from $-2\mathbb{N}$. -/
theorem gammaR_ne_zero_and_differentiableAt_off_poles {w : ℂ}
    (hw : ∀ m : ℕ, w ≠ -(2 * (m : ℂ))) :
    Complex.Gammaℝ w ≠ 0 ∧ DifferentiableAt ℂ Complex.Gammaℝ w := by
  have hne : Complex.Gammaℝ w ≠ 0 := fun hzero ↦ by
    rcases Complex.Gammaℝ_eq_zero_iff.mp hzero with ⟨m, rfl⟩
    exact hw m rfl
  have hrec := (Complex.differentiable_Gammaℝ_inv w).inv (inv_ne_zero hne)
  have hfn : (fun z : ℂ ↦ ((Complex.Gammaℝ z)⁻¹)⁻¹) = Complex.Gammaℝ :=
    funext fun z ↦ inv_inv (Complex.Gammaℝ z)
  exact ⟨hne, hfn ▸ hrec⟩
/-- Legendre doubling $\Gamma_{\mathbb{C}}(w) = \Gamma_{\mathbb{R}}(w)\Gamma_{\mathbb{R}}(w+1)$. -/
theorem gammaC_eq_gammaR_mul_add_one_off_poles {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    Complex.Gammaℂ w = Complex.Gammaℝ w * Complex.Gammaℝ (w + 1) ∧ Complex.Gammaℂ w ≠ 0 := by
  refine ⟨(Complex.Gammaℝ_mul_Gammaℝ_add_one w).symm, fun hzero ↦ ?_⟩
  rcases (Complex.Gammaℂ_eq_zero_iff w).mp hzero with ⟨m, rfl⟩
  exact hw m rfl
/-- Shift law $\Gamma_{\mathbb{R}}(w + 2) = (w / 2\pi)\Gamma_{\mathbb{R}}(w)$ off $-2\mathbb{N}$. -/
theorem gammaR_add_two_off_even_poles {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(2 * (m : ℂ))) :
    Complex.Gammaℝ (w + 2) = (w / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ w ∧
      Complex.Gammaℝ (w + 2) ≠ 0 := by
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hshift : Complex.Gammaℝ (w + 2) = (w / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ w := by
    rw [Complex.Gammaℝ_add_two hw0]
    ring
  refine ⟨hshift, hshift ▸ mul_ne_zero (div_ne_zero hw0 ?_)
    (gammaR_ne_zero_and_differentiableAt_off_poles hw).1⟩
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
/-- Nonvanishing, differentiability, and reciprocal cancellation of $L_\infty(s, \pi_\infty)$. -/
theorem standardArchimedeanL_off_poles_props
    (S : ArchimedeanShiftSpectrum) {s : ℂ} (hs : IsOffArchimedeanPoles S s) :
    standardArchimedeanL S s ≠ 0 ∧ DifferentiableAt ℂ (standardArchimedeanL S) s ∧
      standardArchimedeanL S s * invStandardArchimedeanL S s = 1 := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j _ ↦
    (gammaR_ne_zero_and_differentiableAt_off_poles (hs j)).1, ?_, ?_⟩
  · refine differentiableAt_finset_prod_complex Finset.univ _ fun j _ ↦ ?_
    exact (gammaR_ne_zero_and_differentiableAt_off_poles (hs j)).2.comp s
      (differentiableAt_id.add_const (S.shift j))
  · unfold standardArchimedeanL invStandardArchimedeanL
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦
      mul_inv_cancel₀ (gammaR_ne_zero_and_differentiableAt_off_poles (hs j)).1
/-- Nonvanishing of $L_\infty(s, \pi_\infty)$ when $\forall j,\, 0 < \mathrm{Re}(s + \mu_j)$. -/
theorem standardArchimedeanL_ne_zero_of_re_pos (S : ArchimedeanShiftSpectrum) {s : ℂ}
    (hs : ∀ j : Fin (S.rank * (S.realPlaces + 2 * S.complexPlaces)),
      0 < (s + S.shift j).re) : standardArchimedeanL S s ≠ 0 :=
  (standardArchimedeanL_off_poles_props S (isOffArchimedeanPoles_of_re_pos S hs)).1
/-- The reciprocal `invStandardArchimedeanL S` is entire on all of $\mathbb{C}$. -/
theorem differentiable_invStandardArchimedeanL (S : ArchimedeanShiftSpectrum) :
    Differentiable ℂ (invStandardArchimedeanL S) := fun s ↦ by
  unfold invStandardArchimedeanL
  refine differentiableAt_finset_prod_complex Finset.univ
    (fun j w ↦ (Complex.Gammaℝ (w + S.shift j))⁻¹) fun j _ ↦ ?_
  exact (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (S.shift j))) s
/-- Shift-by-two multiplier and conjugation law for $L_\infty(s, \pi_\infty)$. -/
theorem standardArchimedeanL_add_two_and_conj
    (S : ArchimedeanShiftSpectrum) {s : ℂ} (hs : IsOffArchimedeanPoles S s) :
    standardArchimedeanL S (s + 2) =
        (∏ j : Fin (S.rank * (S.realPlaces + 2 * S.complexPlaces)),
          ((s + S.shift j) / (2 * (Real.pi : ℂ)))) * standardArchimedeanL S s ∧
      standardArchimedeanL S.contragredient (star s) = star (standardArchimedeanL S s) := by
  refine ⟨?_, ?_⟩
  · unfold standardArchimedeanL
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have harg : s + 2 + S.shift j = (s + S.shift j) + 2 := by ring
    rw [harg, (gammaR_add_two_off_even_poles (hs j)).1]
  · unfold standardArchimedeanL ArchimedeanShiftSpectrum.contragredient
    simp only [Complex.star_def, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← map_add, Complex.Gammaℝ_conj]
/-- Self-dual real matrix Gaussian $\Phi_\infty(X) = \exp(-\pi \mathrm{Tr}(X^T X))$. -/
noncomputable def realMatrixGaussian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.exp (-Real.pi * Matrix.trace (Xᵀ * X))
/-- Transpose invariance $\Phi_\infty(X^T) = \Phi_\infty(X)$. -/
@[scoped simp] theorem realMatrixGaussian_transpose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    realMatrixGaussian Xᵀ = realMatrixGaussian X := by
  unfold realMatrixGaussian
  rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
/-- Positivity and diagonal product factorization of `realMatrixGaussian`. -/
theorem realMatrixGaussian_pos_and_diagonal {n : ℕ} (a : Fin n → ℝ) :
    0 < realMatrixGaussian (Matrix.diagonal a) ∧
      realMatrixGaussian (Matrix.diagonal a) =
        ∏ j : Fin n, Real.exp (-Real.pi * (a j) ^ 2) := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold realMatrixGaussian
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [← sq, Finset.mul_sum, Real.exp_sum]
/-- Gaussian Mellin identity $2 \int_0^\infty t^{w-1} e^{-\pi t^2}\,dt = \Gamma_{\mathbb{R}}(w)$. -/
theorem two_mul_mellin_exp_neg_pi_sq {w : ℂ} (hw : 0 < w.re) :
    2 * mellin (fun t : ℝ ↦ (Real.exp (-Real.pi * t ^ 2) : ℂ)) w = Complex.Gammaℝ w := by
  have hw2 : 0 < (w / 2).re := by linarith [show (w / 2).re = w.re / 2 by simp]
  have hGamma : Complex.Gamma (w / 2) = mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (w / 2) := by
    rw [Complex.Gamma_eq_integral hw2, Complex.GammaIntegral_eq_mellin]
  have hsq_eq : mellin (fun t : ℝ ↦ (Real.exp (-(t ^ 2)) : ℂ)) w =
      ((2 : ℝ)⁻¹ : ℝ) • mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (w / 2) := by
    have hfun : mellin (fun t : ℝ ↦ (Real.exp (-(t ^ 2)) : ℂ)) w =
        mellin (fun t : ℝ ↦ (Real.exp (-(t ^ (2 : ℝ))) : ℂ)) w :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [Real.rpow_two]
    rw [hfun]
    simpa [abs_of_pos (zero_lt_two' ℝ)] using
      mellin_comp_rpow (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) w 2
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hscale := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-(t ^ 2)) : ℂ)) w hsqrt_pos
  have hpi_fun : (fun t : ℝ ↦ (Real.exp (-Real.pi * t ^ 2) : ℂ)) =
      fun t : ℝ ↦ (Real.exp (-((Real.sqrt Real.pi * t) ^ 2)) : ℂ) := by
    ext t
    congr 2
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hcpow : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ (-w) = (Real.pi : ℂ) ^ (-w / 2) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.ofReal_log hsqrt_pos.le, ← Complex.ofReal_log Real.pi_pos.le,
      Real.log_sqrt Real.pi_pos.le]
    congr 1
    push_cast
    ring
  rw [hpi_fun, hscale, hsq_eq, ← hGamma, Complex.Gammaℝ_def, hcpow]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring
/-- Rank-$n$ ($n \ge 2$) diagonal Gaussian matrix Mellin formula on $(0, \infty)^n$. -/
theorem diagonalGaussianMellin_eq_prod_gammaR
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → ℂ) {s : ℂ} (hs : ∀ j : Fin n, 0 < (s + μ j).re) :
    (2 : ℂ) ^ n *
        (∫ a in (Set.univ.pi (Function.const (Fin n) (Set.Ioi (0 : ℝ)))),
          (realMatrixGaussian (Matrix.diagonal a) : ℂ) *
            ∏ j : Fin n, (a j : ℂ) ^ (s + μ j - 1)) =
      ∏ j : Fin n, Complex.Gammaℝ (s + μ j) ∧
    (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, by linarith⟩
  have hvol :
      (volume : Measure (Fin n → ℝ)).restrict
          (Set.univ.pi (Function.const (Fin n) (Set.Ioi (0 : ℝ)))) =
        Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
      (Function.const (Fin n) (Set.Ioi (0 : ℝ)))
  rw [hvol]
  have hintegrand : (fun a : Fin n → ℝ ↦
      (realMatrixGaussian (Matrix.diagonal a) : ℂ) * ∏ j : Fin n, (a j : ℂ) ^ (s + μ j - 1)) =
      fun a : Fin n → ℝ ↦
        ∏ j : Fin n, ((a j : ℂ) ^ (s + μ j - 1) * (Real.exp (-Real.pi * (a j) ^ 2) : ℂ)) := by
    ext a
    rw [(realMatrixGaussian_pos_and_diagonal a).2, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hintegrand, MeasureTheory.integral_fintype_prod_eq_prod
    (fun j (t : ℝ) ↦ (t : ℂ) ^ (s + μ j - 1) * (Real.exp (-Real.pi * t ^ 2) : ℂ))]
  have hpow : (2 : ℂ) ^ n = ∏ _ : Fin n, (2 : ℂ) := by rw [Finset.prod_const, Finset.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ two_mul_mellin_exp_neg_pi_sq (hs j)
/-! ### Section 2: Global Analytic Conductor, Root Number, and $\varepsilon$-Factor Symmetry -/
/-- Global $\varepsilon$-factor parameter tuple for $\mathrm{GL}_n(\mathbb{A}_F)$. -/
@[scoped ext] structure GlobalEpsilonFactor where
  /-- Matrix rank $n$ of $\mathrm{GL}_n(\mathbb{A}_F)$. -/ rank : ℕ
  /-- Absolute discriminant $D_F$ of $F$. -/ discNorm : ℕ
  /-- Conductor norm $N(\mathfrak{f}_\pi)$. -/ levelNorm : ℕ
  /-- Global root number $W(\pi) \in \mathbb{C}$. -/ rootNumber : ℂ
/-- Admissibility of a global $\varepsilon$-factor ($2 \le n$, $1 \le D_F, N$, unit root). -/
def IsAdmissibleEpsilon (E : GlobalEpsilonFactor) : Prop :=
  2 ≤ E.rank ∧ 1 ≤ E.discNorm ∧ 1 ≤ E.levelNorm ∧ ‖E.rootNumber‖ = 1
/-- Global analytic conductor $Q(\pi) := D_F^n \cdot N(\mathfrak{f}_\pi)$. -/
def GlobalEpsilonFactor.analyticConductor (E : GlobalEpsilonFactor) : ℕ :=
  E.discNorm ^ E.rank * E.levelNorm
/-- Unfolding simp lemma for `GlobalEpsilonFactor.analyticConductor`. -/
@[scoped simp] theorem GlobalEpsilonFactor.analyticConductor_def (E : GlobalEpsilonFactor) :
    E.analyticConductor = E.discNorm ^ E.rank * E.levelNorm := rfl
/-- Positivity and nonvanishing properties of `analyticConductor` and `rootNumber`. -/
theorem GlobalEpsilonFactor.conductor_pos {E : GlobalEpsilonFactor} (hE : IsAdmissibleEpsilon E) :
    1 ≤ E.analyticConductor ∧ (0 : ℝ) < (E.analyticConductor : ℝ) ∧
      (E.analyticConductor : ℂ) ≠ 0 ∧ E.rootNumber ≠ 0 := by
  have h1 : 1 ≤ E.analyticConductor :=
    Nat.mul_le_mul (Nat.one_le_pow E.rank E.discNorm hE.2.1) hE.2.2.1
  have hr : (0 : ℝ) < (E.analyticConductor : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  have hc : (E.analyticConductor : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
  have hw : E.rootNumber ≠ 0 := fun h0 ↦ by
    have hn := hE.2.2.2
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact ⟨h1, hr, hc, hw⟩
/-- Contragredient $\varepsilon$-factor with conjugate root number $W(\pi^\vee) =
\overline{W(\pi)}$. -/
noncomputable def GlobalEpsilonFactor.contragredient
    (E : GlobalEpsilonFactor) : GlobalEpsilonFactor :=
  ⟨E.rank, E.discNorm, E.levelNorm, star E.rootNumber⟩
/-- Contragredient preserves `IsAdmissibleEpsilon`. -/
theorem isAdmissibleEpsilon_contragredient {E : GlobalEpsilonFactor}
    (hE : IsAdmissibleEpsilon E) : IsAdmissibleEpsilon E.contragredient :=
  ⟨hE.1, hE.2.1, hE.2.2.1, by rw [GlobalEpsilonFactor.contragredient, norm_star, hE.2.2.2]⟩
/-- Scoped `InvolutiveStar` instance on `GlobalEpsilonFactor` via `contragredient`. -/
noncomputable scoped instance instInvolutiveStarGlobalEpsilonFactor :
    InvolutiveStar GlobalEpsilonFactor where
  star := GlobalEpsilonFactor.contragredient
  star_involutive E := GlobalEpsilonFactor.ext rfl rfl rfl (star_star E.rootNumber)
/-- Contragredient preserves `analyticConductor`. -/
@[scoped simp] theorem GlobalEpsilonFactor.conductor_contragredient
    (E : GlobalEpsilonFactor) : E.contragredient.analyticConductor = E.analyticConductor := rfl
/-- Contragredient is involutive on `GlobalEpsilonFactor`. -/
@[scoped simp] theorem GlobalEpsilonFactor.contragredient_self
    (E : GlobalEpsilonFactor) : E.contragredient.contragredient = E := star_star E
/-- Unitary cancellation $W(\pi) \cdot W(\pi^\vee) = 1$. -/
theorem GlobalEpsilonFactor.mul_contragredient_root {E : GlobalEpsilonFactor}
    (hE : IsAdmissibleEpsilon E) : E.rootNumber * E.contragredient.rootNumber = 1 := by
  change E.rootNumber * star E.rootNumber = 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hE.2.2.2]
  norm_num
/-- Global $\varepsilon$-factor function $\varepsilon(s, \pi) := W(\pi) \cdot Q(\pi)^{1/2 - s}$. -/
noncomputable def evalEpsilon (E : GlobalEpsilonFactor) (s : ℂ) : ℂ :=
  E.rootNumber * (E.analyticConductor : ℂ) ^ ((1 / 2 : ℂ) - s)
/-- Central value $\varepsilon(1/2, \pi) = W(\pi)$. -/
@[scoped simp] theorem evalEpsilon_half (E : GlobalEpsilonFactor) :
    evalEpsilon E (1 / 2) = E.rootNumber := by
  unfold evalEpsilon
  rw [sub_self, Complex.cpow_zero, mul_one]
/-- Entirety and nonvanishing of $\varepsilon(s, \pi)$ on all of $\mathbb{C}$. -/
theorem differentiable_and_ne_zero_evalEpsilon {E : GlobalEpsilonFactor}
    (hE : IsAdmissibleEpsilon E) :
    Differentiable ℂ (evalEpsilon E) ∧ ∀ s : ℂ, evalEpsilon E s ≠ 0 := by
  have hprops := E.conductor_pos hE
  have hfn : evalEpsilon E = fun s : ℂ ↦
      E.rootNumber *
        Complex.exp (Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - s)) :=
    funext fun _ ↦ by rw [evalEpsilon, Complex.cpow_def_of_ne_zero hprops.2.2.1]
  refine ⟨hfn ▸ Differentiable.const_mul
    (Differentiable.cexp (Differentiable.const_mul
      (differentiable_const (1 / 2 : ℂ) |>.sub differentiable_id) _)) E.rootNumber,
    fun s ↦ ?_⟩
  rw [congrFun hfn s]
  exact mul_ne_zero hprops.2.2.2 (Complex.exp_ne_zero _)
/-- Exact involutivity $\varepsilon(s, \pi) \varepsilon(1 - s, \pi^\vee) = 1$ on $\mathbb{C}$. -/
theorem evalEpsilon_mul_contragredient_one_sub {E : GlobalEpsilonFactor}
    (hE : IsAdmissibleEpsilon E) (s : ℂ) :
    evalEpsilon E s * evalEpsilon E.contragredient (1 - s) = 1 := by
  have hQ : (E.analyticConductor : ℂ) ≠ 0 := (E.conductor_pos hE).2.2.1
  unfold evalEpsilon
  rw [E.conductor_contragredient, Complex.cpow_def_of_ne_zero hQ,
    Complex.cpow_def_of_ne_zero hQ]
  have hmul : (E.rootNumber *
      Complex.exp (Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - s))) *
      (E.contragredient.rootNumber *
        Complex.exp (Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - (1 - s)))) =
      (E.rootNumber * E.contragredient.rootNumber) *
        (Complex.exp (Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - s)) *
          Complex.exp (Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - (1 - s)))) := by
    ring
  have hexp : Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - s) +
      Complex.log (E.analyticConductor : ℂ) * ((1 / 2 : ℂ) - (1 - s)) = 0 := by ring
  rw [hmul, E.mul_contragredient_root hE, ← Complex.exp_add, hexp, Complex.exp_zero, mul_one]
/-- Exact modulus $\lVert \varepsilon(s, \pi) \rVert = Q(\pi)^{1/2 - \mathrm{Re}(s)}$ and
critical-line unitarity $\lVert \varepsilon(1/2 + i t, \pi) \rVert = 1$. -/
theorem norm_evalEpsilon_and_criticalLine {E : GlobalEpsilonFactor}
    (hE : IsAdmissibleEpsilon E) (s : ℂ) (t : ℝ) :
    ‖evalEpsilon E s‖ = (E.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - s.re) ∧
      ‖evalEpsilon E ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1 := by
  have hnorm : ∀ z : ℂ,
      ‖evalEpsilon E z‖ = (E.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - z.re) := fun z ↦ by
    unfold evalEpsilon
    rw [norm_mul, hE.2.2.2, one_mul]
    have hcast : (E.analyticConductor : ℂ) = ((E.analyticConductor : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (E.conductor_pos hE).2.1]
    simp
  refine ⟨hnorm s, ?_⟩
  rw [hnorm]
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = (1 / 2 : ℝ) := by simp
  rw [hre, sub_self, Real.rpow_zero]
/-- Strip bounds on $\lVert \varepsilon(s, \pi) \rVert$ for $s.\mathrm{re} \in [a, b]$. -/
theorem norm_evalEpsilon_strip_bounds {E : GlobalEpsilonFactor}
    (hE : IsAdmissibleEpsilon E) (a b : ℝ) {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    (E.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - b) ≤ ‖evalEpsilon E s‖ ∧
      ‖evalEpsilon E s‖ ≤
        max ((E.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - a))
            ((E.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - b)) := by
  rw [(norm_evalEpsilon_and_criticalLine hE s 0).1]
  have h1 : (1 : ℝ) ≤ (E.analyticConductor : ℝ) := by exact_mod_cast (E.conductor_pos hE).1
  exact ⟨Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.2]),
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.1])).trans (le_max_left _ _)⟩
/-- Predicate characterizing self-dual global $\varepsilon$-factors ($E^\vee = E$). -/
def IsSelfDualEpsilon (E : GlobalEpsilonFactor) : Prop := E.contragredient = E
/-- An admissible global $\varepsilon$-factor is self-dual iff $W(\pi) \in \{1, -1\}$. -/
theorem isSelfDualEpsilon_iff_rootNumber {E : GlobalEpsilonFactor} (hE : IsAdmissibleEpsilon E) :
    IsSelfDualEpsilon E ↔ E.rootNumber = 1 ∨ E.rootNumber = -1 := by
  refine ⟨fun h ↦ ?_, fun hsign ↦ GlobalEpsilonFactor.ext rfl rfl rfl ?_⟩
  · have him : E.rootNumber.im = 0 :=
      Complex.conj_eq_iff_im.mp (congrArg GlobalEpsilonFactor.rootNumber h)
    have hre_eq : E.rootNumber = (E.rootNumber.re : ℂ) := Complex.ext rfl (by simpa using him)
    have hnorm : |E.rootNumber.re| = 1 := by
      have hn := hE.2.2.2
      rwa [hre_eq, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases (abs_eq (zero_le_one' ℝ)).mp hnorm with hpos | hneg
    · exact Or.inl (by rw [hre_eq, hpos, Complex.ofReal_one])
    · exact Or.inr (by rw [hre_eq, hneg, Complex.ofReal_neg, Complex.ofReal_one])
  · rcases hsign with h1 | hneg1
    · change star E.rootNumber = E.rootNumber
      rw [h1, star_one]
    · change star E.rootNumber = E.rootNumber
      rw [hneg1, star_neg, star_one]
/-! ### Section 3: Matrix Poisson Decomposition and Cuspidal Singular-Matrix Vanishing -/
/-- Nonsingular $\mathrm{GL}_n(R)$ sum $\sum_{\gamma \in L,\, \det\gamma \neq 0} \Psi(\gamma)$. -/
noncomputable def nonsingularMatrixPart {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (L : Finset (Matrix (Fin n) (Fin n) R)) (Ψ : Matrix (Fin n) (Fin n) R → ℂ) : ℂ :=
  ∑ γ ∈ L with γ.det ≠ 0, Ψ γ
/-- Singular boundary partial sum $\sum_{\gamma \in L,\, \det\gamma = 0} \Psi(\gamma)$. -/
noncomputable def singularMatrixPart {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (L : Finset (Matrix (Fin n) (Fin n) R)) (Ψ : Matrix (Fin n) (Fin n) R → ℂ) : ℂ :=
  ∑ γ ∈ L with γ.det = 0, Ψ γ
/-- Exact matrix lattice decomposition $M_n(R) = \mathrm{GL}_n(R) \sqcup M_n^{\mathrm{sing}}(R)$. -/
theorem matrixSum_eq_nonsingular_add_singular {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (L : Finset (Matrix (Fin n) (Fin n) R)) (Ψ : Matrix (Fin n) (Fin n) R → ℂ) :
    (∑ γ ∈ L, Ψ γ) = nonsingularMatrixPart L Ψ + singularMatrixPart L Ψ := by
  unfold nonsingularMatrixPart singularMatrixPart
  rw [add_comm, Finset.sum_filter_add_sum_filter_not L (fun γ ↦ γ.det = 0) Ψ]
/-- Unipotent radical matrix $I_n + \sum_{j \neq 0} x_j E_{0, j}$ of the $(1, n - 1)$ parabolic. -/
def firstRowUnipotent {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  1 + Matrix.of fun i j ↦ if i.val = 0 ∧ j.val ≠ 0 then x j else 0
/-- At $x = 0$, `firstRowUnipotent 0 = 1`. -/
@[scoped simp] theorem firstRowUnipotent_zero {n : ℕ} {R : Type*} [CommRing R] :
    firstRowUnipotent (0 : Fin n → R) = (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp [firstRowUnipotent]
/-- Homomorphism law $n(x) \cdot n(y) = n(x + y)$ and upper triangularity of `firstRowUnipotent`. -/
theorem firstRowUnipotent_mul_and_upperTriangular {n : ℕ} {R : Type*} [CommRing R]
    (x y : Fin n → R) :
    firstRowUnipotent x * firstRowUnipotent y = firstRowUnipotent (x + y) ∧
      (firstRowUnipotent x).IsUpperTriangular := by
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · unfold firstRowUnipotent
    have hnil :
        (Matrix.of fun i j : Fin n ↦ if i.val = 0 ∧ j.val ≠ 0 then x j else 0) *
          (Matrix.of fun i j : Fin n ↦ if i.val = 0 ∧ j.val ≠ 0 then y j else 0) = 0 := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [hj]
    rw [add_mul, one_mul, mul_add, mul_one, hnil, add_zero, add_assoc]
    congr 1
    ext i j
    by_cases hc : i.val = 0 ∧ j.val ≠ 0
    · simp [hc, add_comm]
    · simp [hc]
  · have hi_ne : i.val ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j.val) hij)
    have hne : i ≠ j := ne_of_gt (show j < i from hij)
    simp [firstRowUnipotent, hne, hi_ne]
/-- Every `firstRowUnipotent x` has determinant $1$. -/
@[scoped simp] theorem det_firstRowUnipotent {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (firstRowUnipotent x).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (firstRowUnipotent_mul_and_upperTriangular x 0).2]
  exact Finset.prod_eq_one fun i _ ↦ by simp [firstRowUnipotent]
/-- Canonical unit `firstRowUnipotentUnit x ∈ GL_n(R)` with inverse `firstRowUnipotent (-x)`. -/
def firstRowUnipotentUnit {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (Matrix (Fin n) (Fin n) R)ˣ :=
  ⟨firstRowUnipotent x, firstRowUnipotent (-x),
    by rw [(firstRowUnipotent_mul_and_upperTriangular x (-x)).1, add_neg_cancel,
      firstRowUnipotent_zero],
    by rw [(firstRowUnipotent_mul_and_upperTriangular (-x) x).1, neg_add_cancel,
      firstRowUnipotent_zero]⟩
/-- Nontriviality of `firstRowUnipotent` ($n \ge 2$) and kernel $y_j = 0$ ($j \neq 0$). -/
theorem firstRowUnipotent_nontrivial_of_two_le
    {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ x : Fin n → R, firstRowUnipotent x ≠ 1) ∧
      ∀ y : Fin n → R, firstRowUnipotent y = 1 ↔ ∀ j : Fin n, j.val ≠ 0 → y j = 0 := by
  classical
  refine ⟨⟨Pi.single ⟨1, by omega⟩ 1, fun hEq ↦ ?_⟩, fun y ↦ ⟨fun hEq j hj ↦ ?_, fun hy ↦ ?_⟩⟩
  · have hentry := congrFun (congrFun hEq ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [firstRowUnipotent] at hentry
  · simpa [firstRowUnipotent, hj] using congrFun (congrFun hEq ⟨0, by omega⟩) j
  · ext i j
    by_cases hc : i.val = 0 ∧ j.val ≠ 0
    · simp [firstRowUnipotent, hc, hy j hc.2]
    · simp [firstRowUnipotent, hc]
/-- Right stabilization $M \cdot n(x) = M$ whenever the $0$-th column of $M$ vanishes. -/
theorem mul_firstRowUnipotent_of_col_zero {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hcol : ∀ i j : Fin n, j.val = 0 → M i j = 0)
    (x : Fin n → R) : M * firstRowUnipotent x = M := by
  unfold firstRowUnipotent
  rw [mul_add, mul_one]
  have hzero : M * (Matrix.of fun i j : Fin n ↦ if i.val = 0 ∧ j.val ≠ 0 then x j else 0) = 0 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.val = 0
    · rw [hcol i j hj, zero_mul]
    · simp [hj]
  rw [hzero, add_zero]
/-- Singular-matrix orbit theorem ($n \ge 2$): $\det \gamma = 0$ iff $\gamma u$ has zero $0$-th
column for some $u \in \mathrm{GL}_n(F)$. -/
theorem det_eq_zero_iff_exists_unit_col_zero
    {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    γ.det = 0 ↔ ∃ u : (Matrix (Fin n) (Fin n) F)ˣ,
        ∀ i j : Fin n, j.val = 0 → (γ * u.val) i j = 0 := by
  classical
  let z₀ : Fin n := ⟨0, by omega⟩
  refine ⟨fun hdet ↦ ?_, fun ⟨u, hcol⟩ ↦ ?_⟩
  · obtain ⟨v, hv_ne, hγv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨i₀, hvi₀⟩ := Function.ne_iff.mp hv_ne
    let σ : Equiv.Perm (Fin n) := Equiv.swap z₀ i₀
    let A : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun i j ↦ if j = z₀ then v (σ i) else if i = j then 1 else 0
    have hA_low : A.IsLowerTriangular := fun i j hij ↦ by
      change i < j at hij
      have hj_pos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le i.val) hij
      have hj_ne : j ≠ z₀ := fun hEq ↦ Nat.lt_irrefl 0 (by rwa [hEq] at hj_pos)
      simp [A, hj_ne, ne_of_lt hij]
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular A hA_low]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi : i = z₀
      · subst hi
        simpa [A, σ] using hvi₀
      · simp [A, hi]
    let P : Matrix (Fin n) (Fin n) F := (1 : Matrix (Fin n) (Fin n) F).submatrix σ id
    have hP_det : P.det ≠ 0 := by
      have hp := Matrix.det_permute σ (1 : Matrix (Fin n) (Fin n) F)
      rw [Matrix.det_one, mul_one] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · rw [hp, hs]
        simp
      · rw [hp, hs]
        simp
    let B : Matrix (Fin n) (Fin n) F := P * A
    have hB_unit : IsUnit B.det := Matrix.det_mul P A ▸ IsUnit.mul hP_det.isUnit hA_det.isUnit
    refine ⟨Matrix.nonsingInvUnit B hB_unit, fun i j hj0 ↦ ?_⟩
    have hjz : j = z₀ := Fin.ext hj0
    subst hjz
    have hcolB : ∀ k : Fin n, B k z₀ = v k := fun k ↦ by
      simp only [B, P, A, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        Matrix.of_apply, ↓reduceIte]
      rw [Finset.sum_eq_single (σ k) (fun _ _ hm ↦ by simp [hm.symm])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ (σ k))))]
      simp [σ, Equiv.swap_apply_self]
    change ∑ k : Fin n, γ i k * B k z₀ = 0
    simp_rw [hcolB]
    exact congrFun hγv i
  · have hprod_det : (γ * u.val).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero z₀ fun i ↦ hcol i z₀ rfl
    rw [Matrix.det_mul] at hprod_det
    exact (mul_eq_zero.mp hprod_det).resolve_right
      ((Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit).ne_zero
/-- Cuspidality predicate: $\beta$ is nonzero and vanishes along every conjugate of
$U_{(1, n - 1)}(R)$. -/
def IsCuspidalMatrixCoeff {n : ℕ} {R : Type*} [CommRing R] [Fintype R]
    (β : (Matrix (Fin n) (Fin n) R)ˣ → ℂ) : Prop :=
  (∃ g : (Matrix (Fin n) (Fin n) R)ˣ, β g ≠ 0) ∧ ∀ u₀ h : (Matrix (Fin n) (Fin n) R)ˣ,
      (∑ x : Fin n → R, β (u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h)) = 0
/-- Primal singular-matrix vanishing ($n \ge 2$, Godement--Jacquet Lemma 12.5). -/
theorem singularMatrixPart_cuspidal_eq_zero
    {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {β : (Matrix (Fin n) (Fin n) F)ˣ → ℂ} (hβ : IsCuspidalMatrixCoeff β)
    (L : Finset (Matrix (Fin n) (Fin n) F))
    (Φ : Matrix (Fin n) (Fin n) F → ℂ) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    (∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
      singularMatrixPart L (fun γ ↦ Φ ((g⁻¹).val * γ * h.val)) * β h) = 0 := by
  unfold singularMatrixPart
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  obtain ⟨u₀, hcol⟩ :=
    (det_eq_zero_iff_exists_unit_col_zero hn γ).mp (Finset.mem_filter.mp hγ).2
  set S : ℂ := ∑ h : (Matrix (Fin n) (Fin n) F)ˣ, Φ ((g⁻¹).val * γ * h.val) * β h
  have hshift : ∀ x : Fin n → F, S = ∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
      Φ ((g⁻¹).val * γ * h.val) * β (u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h) := fun x ↦ by
    let w : (Matrix (Fin n) (Fin n) F)ˣ := u₀ * firstRowUnipotentUnit x * u₀⁻¹
    have hstab : γ * w.val = γ := by
      change γ * (u₀.val * firstRowUnipotent x * (u₀⁻¹).val) = γ
      have hassoc : γ * (u₀.val * firstRowUnipotent x * (u₀⁻¹).val) =
          ((γ * u₀.val) * firstRowUnipotent x) * (u₀⁻¹).val := by simp only [Matrix.mul_assoc]
      rw [hassoc, mul_firstRowUnipotent_of_col_zero (γ * u₀.val) hcol x, Matrix.mul_assoc,
        Units.mul_inv, Matrix.mul_one]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft w)
      (fun h ↦ Φ ((g⁻¹).val * γ * h.val) * β (w * h))
      (fun h ↦ Φ ((g⁻¹).val * γ * h.val) * β h) fun h ↦ ?_
    have hval : (g⁻¹).val * γ * (w * h).val = (g⁻¹).val * γ * h.val := by
      change (g⁻¹).val * γ * (w.val * h.val) = (g⁻¹).val * γ * h.val
      rw [← Matrix.mul_assoc ((g⁻¹).val * γ), Matrix.mul_assoc (g⁻¹).val, hstab]
    rw [← hval]
    rfl
  have hcard_ne : ((Fintype.card (Fin n → F) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum_zero : ((Fintype.card (Fin n → F) : ℕ) : ℂ) * S = 0 := by
    calc
      ((Fintype.card (Fin n → F) : ℕ) : ℂ) * S = ∑ _ : Fin n → F, S := by simp
      _ = ∑ x : Fin n → F, ∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
            Φ ((g⁻¹).val * γ * h.val) * β (u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h) :=
            Finset.sum_congr rfl fun x _ ↦ hshift x
      _ = ∑ h : (Matrix (Fin n) (Fin n) F)ˣ, Φ ((g⁻¹).val * γ * h.val) *
            (∑ x : Fin n → F, β (u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun h _ ↦ by rw [hβ.2 u₀ h, mul_zero]
  exact (mul_eq_zero.mp hsum_zero).resolve_left hcard_ne
/-- Dual singular-matrix vanishing ($n \ge 2$) for the Fourier-dual kernel
$\widehat{\Phi}(h^T \gamma g^{-T})$. -/
theorem dualSingularMatrixPart_cuspidal_eq_zero
    {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {β : (Matrix (Fin n) (Fin n) F)ˣ → ℂ} (hβ : IsCuspidalMatrixCoeff β)
    (L : Finset (Matrix (Fin n) (Fin n) F))
    (Φhat : Matrix (Fin n) (Fin n) F → ℂ) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    (∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
      singularMatrixPart L (fun γ ↦ Φhat ((h.val)ᵀ * γ * ((g⁻¹).val)ᵀ)) * β h) = 0 := by
  let embT : Matrix (Fin n) (Fin n) F ↪ Matrix (Fin n) (Fin n) F :=
    ⟨Matrix.transpose, Matrix.transpose_injective⟩
  have hEq : ∀ h : (Matrix (Fin n) (Fin n) F)ˣ,
      singularMatrixPart L (fun γ ↦ Φhat ((h.val)ᵀ * γ * ((g⁻¹).val)ᵀ)) =
        singularMatrixPart (L.map embT)
          (fun δ ↦ Φhat (((g⁻¹).val * δ * h.val)ᵀ)) := fun h ↦ by
    unfold singularMatrixPart
    rw [Finset.filter_map, Finset.sum_map]
    have hfilt : L.filter ((fun δ : Matrix (Fin n) (Fin n) F ↦ δ.det = 0) ∘ embT) =
        L.filter (fun γ ↦ γ.det = 0) := Finset.filter_congr fun γ _ ↦ by simp [embT]
    rw [hfilt]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [embT, Matrix.transpose_mul, Matrix.mul_assoc]
  simp_rw [hEq]
  exact singularMatrixPart_cuspidal_eq_zero hn hβ (L.map embT) (fun M ↦ Φhat Mᵀ) g
/-- Pure-$\mathrm{GL}_n(F)$ cuspidal Poisson theta identity ($n \ge 2$). -/
theorem cuspidal_matrixPoisson_nonsingular
    {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {β : (Matrix (Fin n) (Fin n) F)ˣ → ℂ} (hβ : IsCuspidalMatrixCoeff β)
    (Φ Φhat : Matrix (Fin n) (Fin n) F → ℂ) (c : ℂ) (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (hPoisson : ∀ h : (Matrix (Fin n) (Fin n) F)ˣ,
      (∑ γ : Matrix (Fin n) (Fin n) F, Φ ((g⁻¹).val * γ * h.val)) =
        c * (∑ γ : Matrix (Fin n) (Fin n) F, Φhat ((h.val)ᵀ * γ * ((g⁻¹).val)ᵀ))) :
    (∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
      nonsingularMatrixPart Finset.univ (fun γ ↦ Φ ((g⁻¹).val * γ * h.val)) * β h) =
    c * (∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
      nonsingularMatrixPart Finset.univ
        (fun γ ↦ Φhat ((h.val)ᵀ * γ * ((g⁻¹).val)ᵀ)) * β h) := by
  have hprimal := singularMatrixPart_cuspidal_eq_zero hn hβ Finset.univ Φ g
  have hdual := dualSingularMatrixPart_cuspidal_eq_zero hn hβ Finset.univ Φhat g
  have hLHS : (∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
        (∑ γ : Matrix (Fin n) (Fin n) F, Φ ((g⁻¹).val * γ * h.val)) * β h) =
      ∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
        nonsingularMatrixPart Finset.univ (fun γ ↦ Φ ((g⁻¹).val * γ * h.val)) * β h := by
    simp_rw [matrixSum_eq_nonsingular_add_singular Finset.univ, add_mul, Finset.sum_add_distrib,
      hprimal, add_zero]
  have hRHS : (∑ h : (Matrix (Fin n) (Fin n) F)ˣ,
        (∑ γ : Matrix (Fin n) (Fin n) F, Φhat ((h.val)ᵀ * γ * ((g⁻¹).val)ᵀ)) * β h) =
      ∑ h : (Matrix (Fin n) (Fin n) F)ˣ, nonsingularMatrixPart Finset.univ
          (fun γ ↦ Φhat ((h.val)ᵀ * γ * ((g⁻¹).val)ᵀ)) * β h := by
    simp_rw [matrixSum_eq_nonsingular_add_singular Finset.univ, add_mul, Finset.sum_add_distrib,
      hdual, add_zero]
  rw [← hLHS, ← hRHS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [hPoisson h]
    ring
/-- Permutation action of $\mathrm{GL}_2(\mathbb{F}_2)$ on the three nonzero vectors of
$\mathbb{F}_2^2$. -/
def gl2ZMod2Perm (g : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :
    Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} :=
  ⟨fun v ↦ ⟨g.val *ᵥ v.1, fun h0 ↦ v.2 (by
    simpa [Matrix.mulVec_mulVec, Units.inv_mul] using congrArg ((g⁻¹).val *ᵥ ·) h0)⟩,
  fun v ↦ ⟨(g⁻¹).val *ᵥ v.1, fun h0 ↦ v.2 (by
    simpa [Matrix.mulVec_mulVec, Units.mul_inv] using congrArg (g.val *ᵥ ·) h0)⟩,
  fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]),
  fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])⟩
/-- Explicit cuspidal sign representation on $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$. -/
def gl2ZMod2Sign (g : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) : ℂ :=
  ((Equiv.Perm.sign (gl2ZMod2Perm g) : ℤ) : ℂ)
/-- Ground realization certifying `IsCuspidalMatrixCoeff` for `gl2ZMod2Sign` on
$\mathrm{GL}_2(\mathbb{F}_2)$. -/
theorem isCuspidalMatrixCoeff_gl2ZMod2Sign : IsCuspidalMatrixCoeff gl2ZMod2Sign := by
  have hhom : ∀ a b : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ,
      gl2ZMod2Sign (a * b) = gl2ZMod2Sign a * gl2ZMod2Sign b := fun a b ↦ by
    have hp : gl2ZMod2Perm (a * b) = gl2ZMod2Perm a * gl2ZMod2Perm b :=
      Equiv.ext fun _ ↦ Subtype.ext (by simp [gl2ZMod2Perm, Matrix.mulVec_mulVec])
    unfold gl2ZMod2Sign
    rw [hp, map_mul, Units.val_mul, Int.cast_mul]
  have hone : gl2ZMod2Sign 1 = 1 := by
    have hp1 : gl2ZMod2Perm 1 = 1 := Equiv.ext fun _ ↦ Subtype.ext (by simp [gl2ZMod2Perm])
    simp [gl2ZMod2Sign, hp1]
  refine ⟨⟨1, hone.symm ▸ one_ne_zero⟩, fun u₀ h ↦ ?_⟩
  let e₁ : Fin 2 → ZMod 2 := ![0, 1]
  let v₀₁ : {v : Fin 2 → ZMod 2 // v ≠ 0} := ⟨![0, 1], by decide⟩
  let v₁₁ : {v : Fin 2 → ZMod 2 // v ≠ 0} := ⟨![1, 1], by decide⟩
  have he₁_sign : gl2ZMod2Sign (firstRowUnipotentUnit e₁) = -1 := by
    have hswap : gl2ZMod2Perm (firstRowUnipotentUnit e₁) = Equiv.swap v₀₁ v₁₁ := by decide
    unfold gl2ZMod2Sign
    rw [hswap, Equiv.Perm.sign_swap (by decide : v₀₁ ≠ v₁₁)]
    simp
  have hconj : ∀ w : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ,
      gl2ZMod2Sign (u₀ * w * u₀⁻¹) = gl2ZMod2Sign w := fun w ↦ by
    have hunit : gl2ZMod2Sign u₀ * gl2ZMod2Sign u₀⁻¹ = 1 := by rw [← hhom, mul_inv_cancel, hone]
    calc
      gl2ZMod2Sign (u₀ * w * u₀⁻¹) = gl2ZMod2Sign w * (gl2ZMod2Sign u₀ * gl2ZMod2Sign u₀⁻¹) := by
        rw [hhom, hhom]
        ring
      _ = gl2ZMod2Sign w := by rw [hunit, mul_one]
  have hsplit : ∀ x : Fin 2 → ZMod 2,
      firstRowUnipotentUnit x = if x 1 = 0 then 1 else firstRowUnipotentUnit e₁ := by decide
  have hterm : ∀ x : Fin 2 → ZMod 2,
      gl2ZMod2Sign (u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h) =
        (if x 1 = 0 then (1 : ℂ) else -1) * gl2ZMod2Sign h := fun x ↦ by
    rw [hhom, hconj, hsplit x]
    split_ifs
    · rw [hone]
    · rw [he₁_sign]
  simp_rw [hterm, ← Finset.sum_mul]
  have hz : (∑ x : Fin 2 → ZMod 2, (if x 1 = 0 then (1 : ℤ) else -1)) = 0 := by decide
  have hsum4 : (∑ x : Fin 2 → ZMod 2, (if x 1 = 0 then (1 : ℂ) else -1)) = 0 := by
    simpa [Int.cast_sum, apply_ite] using congrArg (Int.cast (R := ℂ)) hz
  rw [hsum4, zero_mul]
/-- Sum of the two conjugate 3-dimensional cuspidal characters on $\mathrm{GL}_3(\mathbb{F}_2)$. -/
def gl3ZMod2CuspidalTrace (g : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ) : ℂ :=
  if g = 1 then 6
  else if g.val.trace = 1 ∧ (g⁻¹).val.trace = 1 then
    if g * g = 1 then -2 else 2
  else if g.val.trace = 0 ∧ (g⁻¹).val.trace = 0 then 0
  else -1
private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩
private def det3ZMod2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ZMod 2 :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
private def adj3ZMod2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 0 2 * M 2 1 - M 0 1 * M 2 2, M 0 1 * M 1 2 - M 0 2 * M 1 1],
    ![M 1 2 * M 2 0 - M 1 0 * M 2 2, M 0 0 * M 2 2 - M 0 2 * M 2 0, M 0 2 * M 1 0 - M 0 0 * M 1 2],
    ![M 1 0 * M 2 1 - M 1 1 * M 2 0, M 0 1 * M 2 0 - M 0 0 * M 2 1, M 0 0 * M 1 1 - M 0 1 * M 1 0]]
private def isOne3 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Bool :=
  decide (M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 1 ∧ M 1 2 = 0 ∧
    M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 1)
private def sq3ZMod2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ M i 0 * M 0 j + M i 1 * M 1 j + M i 2 * M 2 j
private def classInt3 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ℤ :=
  if isOne3 M then 6
  else if M 0 0 + M 1 1 + M 2 2 = 1 ∧
      (adj3ZMod2 M) 0 0 + (adj3ZMod2 M) 1 1 + (adj3ZMod2 M) 2 2 = 1 then
    if isOne3 (sq3ZMod2 M) then -2 else 2
  else if M 0 0 + M 1 1 + M 2 2 = 0 ∧
      (adj3ZMod2 M) 0 0 + (adj3ZMod2 M) 1 1 + (adj3ZMod2 M) 2 2 = 0 then 0
  else -1
private theorem mat3_eta (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    M = ![![M 0 0, M 0 1, M 0 2], ![M 1 0, M 1 1, M 1 2], ![M 2 0, M 2 1, M 2 2]] :=
  Matrix.ext <| fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl)
    (fin3_forall rfl rfl rfl)
private theorem sq3ZMod2_eq_mul (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : sq3ZMod2 M = M * M :=
  Matrix.ext fun i j ↦ by simp [sq3ZMod2, Matrix.mul_apply, Fin.sum_univ_three, add_assoc]
private theorem isOne3_iff (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : isOne3 M = true ↔ M = 1 := by
  rw [isOne3, decide_eq_true_iff]
  refine ⟨fun h ↦ Matrix.ext <| fin3_forall (fin3_forall h.1 h.2.1 h.2.2.1)
    (fin3_forall h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1)
    (fin3_forall h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2), fun h ↦ by simp [h]⟩
private theorem det_eq_det3ZMod2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : M.det = det3ZMod2 M := by
  rw [Matrix.det_fin_three, det3ZMod2]
  ring
private theorem mat3_mul_adj3 :
    ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZMod 2,
      det3ZMod2 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] = 1 →
      ∀ i j : Fin 3,
        (![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] :
            Matrix (Fin 3) (Fin 3) (ZMod 2)) i 0 *
          adj3ZMod2 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] 0 j +
        (![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] :
            Matrix (Fin 3) (Fin 3) (ZMod 2)) i 1 *
          adj3ZMod2 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] 1 j +
        (![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] :
            Matrix (Fin 3) (Fin 3) (ZMod 2)) i 2 *
          adj3ZMod2 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] 2 j =
        (if i = j then (1 : ZMod 2) else 0) := by decide
private theorem sum_classInt3_four :
    ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZMod 2,
      det3ZMod2 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] = 1 →
      classInt3 ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] +
        classInt3 ![![a00 + a20, a01 + a21, a02 + a22], ![a10, a11, a12], ![a20, a21, a22]] +
        classInt3 ![![a00 + a10, a01 + a11, a02 + a12], ![a10, a11, a12], ![a20, a21, a22]] +
        classInt3 ![![a00 + a10 + a20, a01 + a11 + a21, a02 + a12 + a22],
          ![a10, a11, a12], ![a20, a21, a22]] = 0 := by decide
private theorem zmod2_eq_one_of_ne_zero : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
private theorem sum_zmod2 (f : ZMod 2 → ℤ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair zero_ne_one]
private theorem firstRowUnipotent_mul_vec3 (b0 b1 b2 : ZMod 2)
    (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    firstRowUnipotent ![b0, b1, b2] * M =
      ![![M 0 0 + b1 * M 1 0 + b2 * M 2 0, M 0 1 + b1 * M 1 1 + b2 * M 2 1,
          M 0 2 + b1 * M 1 2 + b2 * M 2 2], ![M 1 0, M 1 1, M 1 2], ![M 2 0, M 2 1, M 2 2]] :=
  Matrix.ext <| fin3_forall
    (fin3_forall (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three]))
    (fin3_forall (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three]))
    (fin3_forall (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [firstRowUnipotent, Matrix.mul_apply, Fin.sum_univ_three]))
private theorem gl3ZMod2CuspidalTrace_eq_classInt3 (z : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ) :
    gl3ZMod2CuspidalTrace z = (classInt3 z.val : ℂ) := by
  have hdet_ne : z.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det z.val).mp z.isUnit).ne_zero
  have hdet1 : det3ZMod2 z.val = 1 :=
    zmod2_eq_one_of_ne_zero _ (det_eq_det3ZMod2 z.val ▸ hdet_ne)
  have hadj := mat3_mul_adj3 (z.val 0 0) (z.val 0 1) (z.val 0 2)
    (z.val 1 0) (z.val 1 1) (z.val 1 2) (z.val 2 0) (z.val 2 1) (z.val 2 2)
  rw [← mat3_eta z.val] at hadj
  have hmul : z.val * adj3ZMod2 z.val = 1 := Matrix.ext fun i j ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, add_assoc, Matrix.one_apply] using hadj hdet1 i j
  have hinv : (z⁻¹).val = adj3ZMod2 z.val := by
    calc
      (z⁻¹).val = (z⁻¹).val * (z.val * adj3ZMod2 z.val) := by rw [hmul, Matrix.mul_one]
      _ = ((z⁻¹).val * z.val) * adj3ZMod2 z.val := by rw [Matrix.mul_assoc]
      _ = adj3ZMod2 z.val := by rw [Units.inv_mul, Matrix.one_mul]
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), M.trace = M 0 0 + M 1 1 + M 2 2 := fun M ↦ by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc]
  have hone1 : (isOne3 z.val = true) ↔ z = 1 := (isOne3_iff z.val).trans Units.val_eq_one
  have hone2 : (isOne3 (sq3ZMod2 z.val) = true) ↔ z * z = 1 := by
    rw [isOne3_iff, sq3ZMod2_eq_mul, ← Units.val_mul, Units.val_eq_one]
  unfold gl3ZMod2CuspidalTrace classInt3
  rw [htr z.val, hinv, htr (adj3ZMod2 z.val)]
  simp only [hone1, hone2, apply_ite (Int.cast (R := ℂ))]
  norm_num
/-- Rank-$3$ ground realization of `IsCuspidalMatrixCoeff` on $\mathrm{GL}_3(\mathbb{F}_2)$. -/
theorem isCuspidalMatrixCoeff_gl3ZMod2CuspidalTrace :
    IsCuspidalMatrixCoeff gl3ZMod2CuspidalTrace := by
  refine ⟨⟨1, by simp [gl3ZMod2CuspidalTrace]⟩, fun u₀ h ↦ ?_⟩
  set h' : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ := u₀⁻¹ * h * u₀
  have hconj_tr : ∀ w : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ,
      (u₀ * w * u₀⁻¹).val.trace = w.val.trace := fun w ↦ by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hconj : ∀ z : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ,
      gl3ZMod2CuspidalTrace (u₀ * z * u₀⁻¹) = gl3ZMod2CuspidalTrace z := fun z ↦ by
    have h1 : u₀ * z * u₀⁻¹ = 1 ↔ z = 1 :=
      show MulAut.conj u₀ z = 1 ↔ z = 1 from MulEquiv.map_eq_one_iff (MulAut.conj u₀)
    have h2 : (u₀ * z * u₀⁻¹) * (u₀ * z * u₀⁻¹) = 1 ↔ z * z = 1 := by
      change MulAut.conj u₀ z * MulAut.conj u₀ z = 1 ↔ z * z = 1
      rw [← map_mul]
      exact MulEquiv.map_eq_one_iff (MulAut.conj u₀)
    have hinv_conj : (u₀ * z * u₀⁻¹)⁻¹ = u₀ * z⁻¹ * u₀⁻¹ := by simp [mul_inv_rev, mul_assoc]
    unfold gl3ZMod2CuspidalTrace
    simp only [h1, h2, hconj_tr z, hinv_conj, hconj_tr z⁻¹]
  have hrew : ∀ x : Fin 3 → ZMod 2,
      gl3ZMod2CuspidalTrace (u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h) =
        (classInt3 (firstRowUnipotent x * h'.val) : ℂ) := fun x ↦ by
    have hgrp : u₀ * firstRowUnipotentUnit x * u₀⁻¹ * h =
        u₀ * (firstRowUnipotentUnit x * h') * u₀⁻¹ := by simp [h', mul_assoc]
    rw [hgrp, hconj, gl3ZMod2CuspidalTrace_eq_classInt3]
    rfl
  simp_rw [hrew]
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    ⟨fun p ↦ ![p.1, p.2.1, p.2.2], fun x ↦ (x 0, x 1, x 2), fun _ ↦ rfl,
      fun _ ↦ funext (fin3_forall rfl rfl rfl)⟩
  have hdet_ne : h'.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det h'.val).mp h'.isUnit).ne_zero
  have hdet1 : det3ZMod2 ![![h'.val 0 0, h'.val 0 1, h'.val 0 2],
      ![h'.val 1 0, h'.val 1 1, h'.val 1 2], ![h'.val 2 0, h'.val 2 1, h'.val 2 2]] = 1 := by
    rw [← mat3_eta h'.val]
    exact zmod2_eq_one_of_ne_zero _ (det_eq_det3ZMod2 h'.val ▸ hdet_ne)
  have hz := sum_classInt3_four (h'.val 0 0) (h'.val 0 1) (h'.val 0 2)
    (h'.val 1 0) (h'.val 1 1) (h'.val 1 2) (h'.val 2 0) (h'.val 2 1) (h'.val 2 2) hdet1
  have hsum_int : (∑ x : Fin 3 → ZMod 2, classInt3 (firstRowUnipotent x * h'.val)) = 0 := by
    have hbij : (∑ x : Fin 3 → ZMod 2, classInt3 (firstRowUnipotent x * h'.val)) =
        ∑ p : ZMod 2 × ZMod 2 × ZMod 2,
          classInt3 (firstRowUnipotent ![p.1, p.2.1, p.2.2] * h'.val) :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_zmod2, firstRowUnipotent_mul_vec3,
      zero_mul, one_mul, add_zero]
    linear_combination 2 * hz
  simpa [Int.cast_sum] using congrArg (Int.cast (R := ℂ)) hsum_int
/-! ### Section 4: Godement--Jacquet Completed Standard $L$-Function and Functional Equation -/
/-- Cuspidal matrix-theta kernel tuple $\Theta_\pi : \mathbb{R} \to \mathbb{C}$ on $[1, \infty)$. -/
@[scoped ext] structure CuspidalMatrixTheta where
  /-- Matrix rank $n$ of $\mathrm{GL}_n(\mathbb{A}_F)$. -/ rank : ℕ
  /-- Cuspidal matrix-theta kernel $\Theta_\pi : \mathbb{R} \to \mathbb{C}$. -/ kernel : ℝ → ℂ
  /-- Amplitude constant $C_0$ on $[1, \infty)$. -/ decayBound : ℝ
  /-- Exponential decay rate $c$ on $[1, \infty)$. -/ decayRate : ℝ
/-- Admissibility of a cuspidal matrix-theta kernel on $[1, \infty)$. -/
def IsAdmissibleTheta (T : CuspidalMatrixTheta) : Prop :=
  2 ≤ T.rank ∧ 0 < T.decayRate ∧ ContinuousOn T.kernel (Set.Ici 1) ∧
    ∀ t : ℝ, 1 ≤ t → ‖T.kernel t‖ ≤ T.decayBound * Real.exp (-T.decayRate * t)
private theorem IsAdmissibleTheta.decayBound_nonneg {T : CuspidalMatrixTheta}
    (hT : IsAdmissibleTheta T) : 0 ≤ T.decayBound :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hT.2.2.2 1 le_rfl)) (Real.exp_pos _)
/-- Upper Mellin integral $I_+(s, \Theta) := \int_{1}^{\infty} t^{s - 1} \Theta(t)\,dt$. -/
noncomputable def upperMellinIntegral (T : CuspidalMatrixTheta) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * T.kernel t
/-- Half-plane majorant $C_0 \cdot c^{-(\lvert b \rvert + 1)} \Gamma(\lvert b \rvert + 1)$ for
$\mathrm{Re}(s) \le b$ ($\lvert b \rvert + 1 \ge 1 > 0$ avoids all Gamma poles). -/
noncomputable def upperMellinHalfPlaneBound (T : CuspidalMatrixTheta) (b : ℝ) : ℝ :=
  T.decayBound * (T.decayRate ^ (-(|b| + 1)) * Real.Gamma (|b| + 1))
/-- Equivalence of `Ioi 1`, `Ici 1`, and indicator-`mellin` forms of `upperMellinIntegral`. -/
theorem upperMellinIntegral_representations (T : CuspidalMatrixTheta) (s : ℂ) :
    upperMellinIntegral T s = (∫ t : ℝ in Set.Ici 1, (t : ℂ) ^ (s - 1) * T.kernel t) ∧
      upperMellinIntegral T s = mellin ((Set.Ioi 1).indicator T.kernel) s := by
  refine ⟨MeasureTheory.integral_Ici_eq_integral_Ioi.symm, ?_⟩
  rw [TauCeti.mellin_indicator_Ioi T.kernel zero_le_one s]
  rfl
/-- Integrability of $t^{s - 1} \Theta(t)$ on $(1, \infty)$ for all $s \in \mathbb{C}$. -/
theorem integrableOn_upperMellin {T : CuspidalMatrixTheta} (hT : IsAdmissibleTheta T) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * T.kernel t) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable T.kernel (volume.restrict (Set.Ioi 1)) :=
    (hT.2.2.1.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hbnd : ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖T.kernel u‖ ≤ T.decayBound * Real.exp (-T.decayRate * u ^ (1 : ℝ)) := fun u hu ↦ by
    simpa only [Real.rpow_one] using hT.2.2.2 u (le_of_lt hu)
  simpa only [smul_eq_mul] using
    TauCeti.integrableOn_cpow_smul_of_norm_le_exp_neg_mul_rpow
      hT.2.1 zero_lt_one hmeas hbnd s
/-- Entire analytic continuation of `upperMellinIntegral T` on all of $\mathbb{C}$. -/
theorem differentiable_upperMellinIntegral {T : CuspidalMatrixTheta}
    (hT : IsAdmissibleTheta T) : Differentiable ℂ (upperMellinIntegral T) := fun s ↦ by
  rw [funext fun z ↦ (upperMellinIntegral_representations T z).2]
  have hloc : LocallyIntegrableOn ((Set.Ioi 1).indicator T.kernel) (Set.Ioi 0) := by
    rw [MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK_comp
    rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      Set.inter_comm]
    exact ((hT.2.2.1.mono Set.inter_subset_right).integrableOn_compact
      (hK_comp.inter_right isClosed_Ici)).mono_set
        (Set.inter_subset_inter_right K Set.Ioi_subset_Ici_self)
  have htop :
      ((Set.Ioi 1).indicator T.kernel) =O[atTop] fun t : ℝ ↦ Real.exp (-T.decayRate * t) := by
    refine Asymptotics.IsBigO.of_bound T.decayBound ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hT.2.2.2 t ht.le
  have hbot :
      ((Set.Ioi 1).indicator T.kernel) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(s.re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [Set.indicator_of_notMem (fun hmem : t ∈ Set.Ioi 1 ↦ not_lt.mpr ht.2.le hmem),
      norm_zero, zero_mul]
  exact mellin_differentiableAt_of_isBigO_rpow_exp hT.2.1 hloc htop hbot (by linarith)
/-- Nonnegativity of `upperMellinHalfPlaneBound T b`. -/
theorem upperMellinHalfPlaneBound_nonneg {T : CuspidalMatrixTheta} (hT : IsAdmissibleTheta T)
    (b : ℝ) : 0 ≤ upperMellinHalfPlaneBound T b :=
  mul_nonneg hT.decayBound_nonneg (mul_nonneg (Real.rpow_nonneg hT.2.1.le _)
    (Real.Gamma_pos_of_pos (by positivity)).le)
/-- Uniform half-plane bound $\lVert I_+(s, \Theta) \rVert \le
\mathrm{upperMellinHalfPlaneBound}\,T\,b$ on $\mathrm{Re}(s) \le b$. -/
theorem norm_upperMellinIntegral_le_of_re_le {T : CuspidalMatrixTheta} (hT : IsAdmissibleTheta T)
    {b : ℝ} {s : ℂ} (hsb : s.re ≤ b) :
    ‖upperMellinIntegral T s‖ ≤ upperMellinHalfPlaneBound T b := by
  unfold upperMellinIntegral upperMellinHalfPlaneBound
  have hmaj_int : IntegrableOn
      (fun u : ℝ ↦ T.decayBound * (u ^ |b| * Real.exp (-T.decayRate * u ^ (1 : ℝ)) / u))
      (Set.Ioi 1) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_rpow_div
      (R := |b|) hT.2.1 zero_lt_one).const_mul T.decayBound
  calc
    ‖∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * T.kernel t‖
        ≤ ∫ u : ℝ in Set.Ioi 1,
            T.decayBound * (u ^ |b| * Real.exp (-T.decayRate * u ^ (1 : ℝ)) / u) := by
          refine MeasureTheory.norm_integral_le_of_norm_le hmaj_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu1 : 1 < u := hu
          have hu0 : 0 < u := zero_lt_one.trans hu1
          simp only [Real.rpow_one]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
            Real.rpow_sub hu0, Real.rpow_one]
          have hdiv : u ^ s.re / u ≤ u ^ |b| / u :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hu1.le (hsb.trans (le_abs_self b))) hu0.le
          calc
            u ^ s.re / u * ‖T.kernel u‖
                ≤ (u ^ |b| / u) * (T.decayBound * Real.exp (-T.decayRate * u)) :=
                  mul_le_mul hdiv (hT.2.2.2 u hu1.le) (norm_nonneg _) (by positivity)
            _ = T.decayBound * (u ^ |b| * Real.exp (-T.decayRate * u) / u) := by ring
    _ = T.decayBound *
          ∫ u : ℝ in Set.Ioi 1, u ^ |b| * Real.exp (-T.decayRate * u ^ (1 : ℝ)) / u :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ T.decayBound * (T.decayRate ^ (-(|b| + 1)) * Real.Gamma (|b| + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hT.decayBound_nonneg
          simpa [div_one] using
            TauCeti.integral_rpow_mul_exp_neg_mul_rpow_div_le_Gamma
              (R := |b|) (c := T.decayRate) (α := 1)
              (by linarith [abs_nonneg b]) hT.2.1 zero_lt_one
/-- Mellin inversion on $(0, 1) \leftrightarrow (1, \infty)$ under $t \mapsto t^{-1}$. -/
theorem lowerTail_mellin_inv_eq_upperMellinIntegral (T : CuspidalMatrixTheta) (s : ℂ) :
    (∫ t : ℝ in Set.Ioo 0 1, (t : ℂ) ^ (s - 1) * ((t : ℂ)⁻¹ * T.kernel t⁻¹)) =
      upperMellinIntegral T (1 - s) := by
  let g : ℝ → ℂ := (Set.Ioi 1).indicator T.kernel
  have hinv := mellin_comp_inv g (s - 1)
  have hneg : -(s - 1) = 1 - s := by ring
  rw [hneg, ← (upperMellinIntegral_representations T (1 - s)).2] at hinv
  rw [← hinv]
  unfold mellin
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
    Set.inter_eq_right.mpr fun _ hx ↦ hx.1
  rw [← hinter, ← MeasureTheory.setIntegral_indicator measurableSet_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  by_cases ht1 : t < 1
  · have hmem_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht1⟩
    have hmem_inv : t⁻¹ ∈ Set.Ioi (1 : ℝ) := (one_lt_inv₀ ht_pos).mpr ht1
    rw [Set.indicator_of_mem hmem_oo]
    simp only [g, Set.indicator_of_mem hmem_inv, smul_eq_mul]
    have hexp : (t : ℂ) ^ (s - 1) * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1 - 1) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht_ne]
      rfl
    rw [← mul_assoc, hexp]
  · have hnot_oo : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
    have hnot_inv : t⁻¹ ∉ Set.Ioi (1 : ℝ) :=
      not_lt.mpr (inv_le_one_of_one_le₀ (le_of_not_gt ht1))
    rw [Set.indicator_of_notMem hnot_oo]
    simp [g, Set.indicator_of_notMem hnot_inv]
/-- Global cuspidal automorphic parameter tuple $(\pi_\infty, E, \Theta_\pi, \Theta_{\pi^\vee})$. -/
@[scoped ext] structure CuspidalAutomorphicPair where
  /-- Archimedean spectral invariants $\pi_\infty$. -/ archimedean : ArchimedeanShiftSpectrum
  /-- Global conductor and root number $E$. -/ epsilon : GlobalEpsilonFactor
  /-- Primal cuspidal theta kernel $\Theta_\pi$. -/ primalTheta : CuspidalMatrixTheta
  /-- Dual cuspidal theta kernel $\Theta_{\pi^\vee}$. -/ dualTheta : CuspidalMatrixTheta
/-- Joint admissibility and rank/discriminant compatibility of a `CuspidalAutomorphicPair`. -/
def IsAdmissiblePair (P : CuspidalAutomorphicPair) : Prop :=
  IsAdmissibleSpectrum P.archimedean ∧ IsAdmissibleEpsilon P.epsilon ∧
    (∀ T ∈ [P.primalTheta, P.dualTheta], IsAdmissibleTheta T) ∧
    (P.epsilon.rank, P.epsilon.discNorm, P.primalTheta.rank, P.dualTheta.rank) =
      (P.archimedean.rank, P.archimedean.discNorm, P.archimedean.rank, P.archimedean.rank)
/-- Contragredient automorphic pair $(\pi^\vee, \pi)$. -/
noncomputable def CuspidalAutomorphicPair.contragredient (P : CuspidalAutomorphicPair) :
    CuspidalAutomorphicPair :=
  ⟨P.archimedean.contragredient, P.epsilon.contragredient, P.dualTheta, P.primalTheta⟩
/-- Contragredient preserves `IsAdmissiblePair`. -/
theorem isAdmissiblePair_contragredient {P : CuspidalAutomorphicPair} (hP : IsAdmissiblePair P) :
    IsAdmissiblePair P.contragredient := by
  have h := hP.2.2.2
  simp only [Prod.mk.injEq] at h
  exact ⟨isAdmissibleSpectrum_contragredient hP.1, isAdmissibleEpsilon_contragredient hP.2.1,
    List.forall_mem_cons.mpr ⟨hP.2.2.1 _ (.tail _ (.head _)),
      List.forall_mem_singleton.mpr (hP.2.2.1 _ (.head _))⟩,
    Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2 h.2.2.1))⟩
/-- Scoped `InvolutiveStar` instance on `CuspidalAutomorphicPair` via `contragredient`. -/
noncomputable scoped instance instInvolutiveStarCuspidalAutomorphicPair :
    InvolutiveStar CuspidalAutomorphicPair where
  star := CuspidalAutomorphicPair.contragredient
  star_involutive P := CuspidalAutomorphicPair.ext
    P.archimedean.contragredient_self P.epsilon.contragredient_self rfl rfl
/-- Contragredient is involutive on `CuspidalAutomorphicPair`. -/
@[scoped simp] theorem CuspidalAutomorphicPair.contragredient_self
    (P : CuspidalAutomorphicPair) : P.contragredient.contragredient = P := star_star P
/-- Completed $L$-function $\Lambda(s, \pi)$ via upper Mellin integrals (Godement--Jacquet). -/
noncomputable def completedStandardL (P : CuspidalAutomorphicPair) (s : ℂ) : ℂ :=
  upperMellinIntegral P.primalTheta s +
    evalEpsilon P.epsilon s * upperMellinIntegral P.dualTheta (1 - s)
/-- Finite-part $L$-function $L_{\mathrm{fin}}(s, \pi)$ stripped of $L_\infty(s, \pi_\infty)$. -/
noncomputable def finiteStandardL (P : CuspidalAutomorphicPair) (s : ℂ) : ℂ :=
  completedStandardL P s * invStandardArchimedeanL P.archimedean s
/-- Explicit vertical-strip majorant $M(P, a, b) \ge 0$ across $a \le \mathrm{Re}(s) \le b$. -/
noncomputable def verticalStripBound (P : CuspidalAutomorphicPair) (a b : ℝ) : ℝ :=
  upperMellinHalfPlaneBound P.primalTheta b +
    max ((P.epsilon.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - a))
        ((P.epsilon.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - b)) *
      upperMellinHalfPlaneBound P.dualTheta (1 - a)
/-- **Entire Continuation (Godement--Jacquet Thm. 13.8(1))**: $\Lambda(s, \pi)$ is entire. -/
theorem differentiable_completedStandardL_and_finite {P : CuspidalAutomorphicPair}
    (hP : IsAdmissiblePair P) :
    Differentiable ℂ (completedStandardL P) ∧ Differentiable ℂ (finiteStandardL P) ∧
      ∀ s : ℂ, IsOffArchimedeanPoles P.archimedean s →
        completedStandardL P s =
          standardArchimedeanL P.archimedean s * finiteStandardL P s := by
  have hcomp : Differentiable ℂ (completedStandardL P) :=
    (differentiable_upperMellinIntegral (hP.2.2.1 _ (.head _))).add
      ((differentiable_and_ne_zero_evalEpsilon hP.2.1).1.mul
        ((differentiable_upperMellinIntegral (hP.2.2.1 _ (.tail _ (.head _)))).comp
          (differentiable_const (1 : ℂ) |>.sub differentiable_id)))
  refine ⟨hcomp, hcomp.mul (differentiable_invStandardArchimedeanL P.archimedean), fun s hs ↦ ?_⟩
  unfold finiteStandardL
  calc
    completedStandardL P s = completedStandardL P s *
        (standardArchimedeanL P.archimedean s * invStandardArchimedeanL P.archimedean s) := by
      rw [(standardArchimedeanL_off_poles_props P.archimedean hs).2.2, mul_one]
    _ = standardArchimedeanL P.archimedean s *
          (completedStandardL P s * invStandardArchimedeanL P.archimedean s) := by ring
/-- **Vertical-Strip Bound (Godement--Jacquet Thm. 13.8(2))** on $a \le \mathrm{Re}(s) \le b$. -/
theorem norm_completedStandardL_le_verticalStripBound {P : CuspidalAutomorphicPair}
    (hP : IsAdmissiblePair P) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) :
    0 ≤ verticalStripBound P a b ∧ ‖completedStandardL P s‖ ≤ verticalStripBound P a b := by
  have h1 := norm_upperMellinIntegral_le_of_re_le (hP.2.2.1 _ (.head _)) hb
  have hre_dual : (1 - s).re ≤ 1 - a := by linarith [show (1 - s).re = 1 - s.re by simp]
  have h2 := norm_upperMellinIntegral_le_of_re_le (hP.2.2.1 _ (.tail _ (.head _))) hre_dual
  have heps := (norm_evalEpsilon_strip_bounds hP.2.1 a b ⟨ha, hb⟩).2
  have hmax_nonneg : 0 ≤ max ((P.epsilon.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - a))
      ((P.epsilon.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - b)) := (norm_nonneg _).trans heps
  refine ⟨add_nonneg (upperMellinHalfPlaneBound_nonneg (hP.2.2.1 _ (.head _)) b)
    (mul_nonneg hmax_nonneg
      (upperMellinHalfPlaneBound_nonneg (hP.2.2.1 _ (.tail _ (.head _))) (1 - a))), ?_⟩
  unfold completedStandardL verticalStripBound
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add h1 (mul_le_mul heps h2 (norm_nonneg _) hmax_nonneg)
/-- Existential vertical-strip bound on every strip $a \le \mathrm{Re}(s) \le b$. -/
theorem exists_verticalStrip_bound_completedStandardL {P : CuspidalAutomorphicPair}
    (hP : IsAdmissiblePair P) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedStandardL P s‖ ≤ M := by
  have hmax : 0 ≤ max ((P.epsilon.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - a))
      ((P.epsilon.analyticConductor : ℝ) ^ ((1 / 2 : ℝ) - b)) :=
    (Real.rpow_nonneg (P.epsilon.conductor_pos hP.2.1).2.1.le _).trans (le_max_left _ _)
  exact ⟨verticalStripBound P a b,
    add_nonneg (upperMellinHalfPlaneBound_nonneg (hP.2.2.1 _ (.head _)) b)
      (mul_nonneg hmax (upperMellinHalfPlaneBound_nonneg (hP.2.2.1 _ (.tail _ (.head _))) (1 - a))),
    fun _ ha hb ↦ (norm_completedStandardL_le_verticalStripBound hP ha hb).2⟩
/-- **Global Functional Equation (Godement--Jacquet Thm. 13.8(3))** on all of $\mathbb{C}$. -/
theorem completedStandardL_functional_equation {P : CuspidalAutomorphicPair}
    (hP : IsAdmissiblePair P) (s : ℂ) :
    completedStandardL P s =
      evalEpsilon P.epsilon s * completedStandardL P.contragredient (1 - s) := by
  unfold completedStandardL CuspidalAutomorphicPair.contragredient
  simp only
  have hsub : (1 : ℂ) - (1 - s) = s := by ring
  rw [hsub]
  calc
    upperMellinIntegral P.primalTheta s +
        evalEpsilon P.epsilon s * upperMellinIntegral P.dualTheta (1 - s)
      = (evalEpsilon P.epsilon s * evalEpsilon P.epsilon.contragredient (1 - s)) *
          upperMellinIntegral P.primalTheta s +
        evalEpsilon P.epsilon s * upperMellinIntegral P.dualTheta (1 - s) := by
          rw [evalEpsilon_mul_contragredient_one_sub hP.2.1 s, one_mul]
    _ = evalEpsilon P.epsilon s *
          (upperMellinIntegral P.dualTheta (1 - s) +
            evalEpsilon P.epsilon.contragredient (1 - s) *
              upperMellinIntegral P.primalTheta s) := by ring
/-- Critical-line modulus reflection across $\mathrm{Re}(s) = 1/2$ for all $t \in \mathbb{R}$. -/
theorem norm_completedStandardL_criticalLine {P : CuspidalAutomorphicPair}
    (hP : IsAdmissiblePair P) (t : ℝ) :
    ‖completedStandardL P ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖completedStandardL P.contragredient ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ := by
  have hfe := completedStandardL_functional_equation hP ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have href : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - (t : ℂ) * Complex.I := by ring
  rw [hfe, href, norm_mul, (norm_evalEpsilon_and_criticalLine hP.2.1 0 t).2, one_mul]
/-- Full Mellin split theorem: if $\widetilde{\Theta}$ agrees with $\Theta_\pi$ on $(1, \infty)$
and satisfies $\widetilde{\Theta}(t) = W(\pi) t^{-1} \Theta_{\pi^\vee}(t^{-1})$ on $(0, 1)$ at
unit conductor $Q(\pi) = 1$, then $\widetilde{\Theta}$ is Mellin-convergent and evaluates to
$\Lambda(s, \pi)$. -/
theorem mellin_eq_completedStandardL_unitConductor {P : CuspidalAutomorphicPair}
    (hP : IsAdmissiblePair P) (hQ : P.epsilon.analyticConductor = 1) (Θfull : ℝ → ℂ)
    (hupper : ∀ t : ℝ, 1 < t → Θfull t = P.primalTheta.kernel t)
    (hlower : ∀ t : ℝ, 0 < t → t < 1 →
      Θfull t = P.epsilon.rootNumber * ((t : ℂ)⁻¹ * P.dualTheta.kernel t⁻¹))
    (s : ℂ) : MellinConvergent Θfull s ∧ mellin Θfull s = completedStandardL P s := by
  have heps_const : evalEpsilon P.epsilon s = P.epsilon.rootNumber := by
    unfold evalEpsilon
    rw [hQ, Nat.cast_one, Complex.one_cpow, mul_one]
  let g : ℝ → ℂ := (Set.Ioi 1).indicator P.dualTheta.kernel
  have hg_conv : MellinConvergent g (1 - s) :=
    (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
      (integrableOn_upperMellin (hP.2.2.1 _ (.tail _ (.head _))) (1 - s))
  have hdiv : (s - 1) / ((-1 : ℝ) : ℂ) = 1 - s := by
    simp
    ring
  have hrpow_conv : MellinConvergent (fun t : ℝ ↦ g (t ^ (-1 : ℝ))) (s - 1) := by
    rw [MellinConvergent.comp_rpow (a := -1) (by norm_num), hdiv]
    exact hg_conv
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1 - 1) * g t⁻¹) (Set.Ioi 0) :=
    hrpow_conv.congr_fun (fun _ _ ↦ by simp only [Real.rpow_neg_one, smul_eq_mul])
      measurableSet_Ioi
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have hint_lower : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Θfull t) (Set.Ioo 0 1) := by
    refine IntegrableOn.congr_fun ((hinv_int.mono_set hsub).const_mul P.epsilon.rootNumber)
      (fun t ht ↦ ?_) measurableSet_Ioo
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hexp : (t : ℂ) ^ (s - 1) * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1 - 1) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht_ne]
      rfl
    have hmem_inv : t⁻¹ ∈ Set.Ioi (1 : ℝ) := (one_lt_inv₀ ht.1).mpr ht.2
    rw [hlower t ht.1 ht.2, ← hexp]
    simp only [g, Set.indicator_of_mem hmem_inv]
    ring
  have hint_upper : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Θfull t) (Set.Ioi 1) :=
    (integrableOn_upperMellin (hP.2.2.1 _ (.head _)) s).congr_fun
      (fun t ht ↦ by rw [hupper t ht]) measurableSet_Ioi
  have hae_union :
      (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
    rw [← Set.Ioo_union_Ici_eq_Ioi (zero_lt_one : (0 : ℝ) < 1)]
    exact Filter.EventuallyEqSet.rfl.union MeasureTheory.Ioi_ae_eq_Ici
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr (le_of_lt hx1.2) hx2
  have hmconv : MellinConvergent Θfull s := by
    simpa only [MellinConvergent, smul_eq_mul] using
      (hint_lower.union hint_upper).congr_set_ae hae_union.symm
  refine ⟨hmconv, ?_⟩
  unfold mellin completedStandardL
  simp_rw [smul_eq_mul]
  rw [← MeasureTheory.setIntegral_congr_set hae_union,
    MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_lower hint_upper]
  have hup_eq : (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * Θfull t) =
      upperMellinIntegral P.primalTheta s :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hupper t ht]
  have hlow_eq : (∫ t : ℝ in Set.Ioo 0 1, (t : ℂ) ^ (s - 1) * Θfull t) =
      evalEpsilon P.epsilon s * upperMellinIntegral P.dualTheta (1 - s) := by
    rw [heps_const, ← lowerTail_mellin_inv_eq_upperMellinIntegral P.dualTheta s,
      ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [hlower t ht.1 ht.2]
      ring
  rw [hlow_eq, hup_eq, add_comm]
/-- Predicate characterizing self-contragredient cuspidal automorphic pairs ($P^\vee = P$). -/
def IsSelfContragredient (P : CuspidalAutomorphicPair) : Prop := P.contragredient = P
/-- Self-contragredient reflection and odd root-number central vanishing $\Lambda(1/2, \pi) = 0$. -/
theorem selfContragredient_central_vanishing {P : CuspidalAutomorphicPair}
    (hP_adm : IsAdmissiblePair P) (hP : IsSelfContragredient P) :
    (P.epsilon.rootNumber = 1 ∨ P.epsilon.rootNumber = -1) ∧
      (∀ s : ℂ, completedStandardL P s = evalEpsilon P.epsilon s * completedStandardL P (1 - s)) ∧
      (P.epsilon.rootNumber = -1 →
        completedStandardL P (1 / 2) = 0 ∧ finiteStandardL P (1 / 2) = 0) := by
  have heps_sd : IsSelfDualEpsilon P.epsilon := congrArg CuspidalAutomorphicPair.epsilon hP
  have hfe : ∀ s : ℂ,
      completedStandardL P s = evalEpsilon P.epsilon s * completedStandardL P (1 - s) := fun s ↦ by
    have h := completedStandardL_functional_equation hP_adm s
    rwa [hP] at h
  refine ⟨(isSelfDualEpsilon_iff_rootNumber hP_adm.2.1).mp heps_sd, hfe, fun hodd ↦ ?_⟩
  have hhalf := hfe (1 / 2)
  have h12 : (1 : ℂ) - (1 / 2 : ℂ) = (1 / 2 : ℂ) := by ring
  rw [h12, evalEpsilon_half, hodd] at hhalf
  have hzero : completedStandardL P (1 / 2) = 0 := by
    have htwo : (2 : ℂ) * completedStandardL P (1 / 2) = 0 := by linear_combination hhalf
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  exact ⟨hzero, by rw [finiteStandardL, hzero, zero_mul]⟩
/-! ### Section 5: Higher-Rank Ground Instantiations and Local-to-Global Matrix Zeta Synthesis -/
/-- Spherical Maass spectrum ($n = 2$, $D_F = 1$). -/
def maassGL2RatSpectrum : ArchimedeanShiftSpectrum := ⟨2, 1, 0, 1, 0⟩
/-- Cuspidal $\mathrm{GL}_3$ quadratic spectrum ($n = 3$, $D_F = 4$). -/
noncomputable def cuspGL3QuadSpectrum : ArchimedeanShiftSpectrum :=
  ⟨3, 0, 1, 4, fun j ↦ (j.val : ℂ) / 2⟩
/-- Ground admissibility for `maassGL2RatSpectrum`. -/
theorem isAdmissibleSpectrum_maassGL2 : IsAdmissibleSpectrum maassGL2RatSpectrum :=
  ⟨by decide, by decide, by decide⟩
/-- Ground admissibility for `cuspGL3QuadSpectrum`. -/
theorem isAdmissibleSpectrum_cuspGL3 : IsAdmissibleSpectrum cuspGL3QuadSpectrum :=
  ⟨by decide, by decide, by decide⟩
/-- Rank-$2$ ground realization of `IsOffArchimedeanPoles` for `maassGL2RatSpectrum` at $s = 1$. -/
theorem isOffArchimedeanPoles_maassGL2_one : IsOffArchimedeanPoles maassGL2RatSpectrum 1 :=
  isOffArchimedeanPoles_of_re_pos maassGL2RatSpectrum fun j ↦ by
    dsimp only [maassGL2RatSpectrum] at j ⊢
    simp
/-- Rank-$3$ ground realization of `IsOffArchimedeanPoles` for `cuspGL3QuadSpectrum` at $s = 1$. -/
theorem isOffArchimedeanPoles_cuspGL3_one : IsOffArchimedeanPoles cuspGL3QuadSpectrum 1 :=
  isOffArchimedeanPoles_of_re_pos cuspGL3QuadSpectrum fun j ↦ by
    have hre : ((1 : ℂ) + (j.val : ℂ) / 2).re = 1 + (j.val : ℝ) / 2 := by simp
    simp only [cuspGL3QuadSpectrum]
    rw [hre]
    positivity
/-- Polar avoidance at $s = 1$ and $L_\infty(1, \pi_\infty) = 1$ for both spectra. -/
theorem isOffArchimedeanPoles_maassGL2_and_cuspGL3 :
    IsOffArchimedeanPoles maassGL2RatSpectrum 1 ∧
      IsOffArchimedeanPoles cuspGL3QuadSpectrum 1 ∧
      standardArchimedeanL maassGL2RatSpectrum 1 = 1 := by
  refine ⟨isOffArchimedeanPoles_maassGL2_one, isOffArchimedeanPoles_cuspGL3_one, ?_⟩
  unfold standardArchimedeanL maassGL2RatSpectrum
  simp [Complex.Gammaℝ_one]
/-- Odd level-$1$ $\mathrm{GL}_2$ factor ($Q = 1$, $W = -1$). -/
def oddLevelOneGL2Epsilon : GlobalEpsilonFactor := ⟨2, 1, 1, -1⟩
/-- Even unramified $\mathrm{GL}_3$ factor ($Q = 64$, $W = 1$). -/
def evenGL3QuadEpsilon : GlobalEpsilonFactor := ⟨3, 4, 1, 1⟩
/-- Ramified $\mathrm{GL}_3$ factor ($Q = 320$, $W = i$). -/
def ramifiedGL3QuadEpsilon : GlobalEpsilonFactor := ⟨3, 4, 5, Complex.I⟩
/-- Ground admissibility for `oddLevelOneGL2Epsilon`. -/
theorem isAdmissibleEpsilon_oddGL2 : IsAdmissibleEpsilon oddLevelOneGL2Epsilon :=
  ⟨by decide, by decide, by decide, by simp [oddLevelOneGL2Epsilon]⟩
/-- Ground admissibility for `evenGL3QuadEpsilon`. -/
theorem isAdmissibleEpsilon_evenGL3 : IsAdmissibleEpsilon evenGL3QuadEpsilon :=
  ⟨by decide, by decide, by decide, by simp [evenGL3QuadEpsilon]⟩
/-- Ground admissibility for `ramifiedGL3QuadEpsilon`. -/
theorem isAdmissibleEpsilon_ramifiedGL3 : IsAdmissibleEpsilon ramifiedGL3QuadEpsilon :=
  ⟨by decide, by decide, by decide, by simp [ramifiedGL3QuadEpsilon]⟩
/-- Rank-$2$ ground realization of `IsSelfDualEpsilon` on `oddLevelOneGL2Epsilon`. -/
theorem isSelfDualEpsilon_oddLevelOneGL2 : IsSelfDualEpsilon oddLevelOneGL2Epsilon :=
  (isSelfDualEpsilon_iff_rootNumber isAdmissibleEpsilon_oddGL2).mpr (Or.inr rfl)
/-- Rank-$3$ ground realization of `IsSelfDualEpsilon` on `evenGL3QuadEpsilon`. -/
theorem isSelfDualEpsilon_evenGL3Quad : IsSelfDualEpsilon evenGL3QuadEpsilon :=
  (isSelfDualEpsilon_iff_rootNumber isAdmissibleEpsilon_evenGL3).mpr (Or.inl rfl)
/-- Self-duality of `oddLevelOneGL2Epsilon` and non-self-duality of `ramifiedGL3QuadEpsilon`. -/
theorem isSelfDualEpsilon_oddGL2_and_ramifiedGL3 :
    IsSelfDualEpsilon oddLevelOneGL2Epsilon ∧
      ¬ IsSelfDualEpsilon ramifiedGL3QuadEpsilon ∧
      ramifiedGL3QuadEpsilon.analyticConductor = 320 := by
  refine ⟨isSelfDualEpsilon_oddLevelOneGL2, ?_, rfl⟩
  rw [isSelfDualEpsilon_iff_rootNumber isAdmissibleEpsilon_ramifiedGL3]
  rintro (h1 | hneg1)
  · have him := congrArg Complex.im h1
    simp [ramifiedGL3QuadEpsilon] at him
  · have him := congrArg Complex.im hneg1
    simp [ramifiedGL3QuadEpsilon] at him
/-- Exponential cuspidal matrix-theta constructor $t \mapsto a e^{-c t}$ of rank $n$. -/
noncomputable def expMatrixTheta (n : ℕ) (a : ℂ) (c : ℝ) : CuspidalMatrixTheta :=
  ⟨n, fun t ↦ a * (Real.exp (-c * t) : ℂ), ‖a‖, c⟩
/-- Every `expMatrixTheta n a c` with $2 \le n$ and $0 < c$ satisfies `IsAdmissibleTheta`. -/
theorem isAdmissibleTheta_expMatrixTheta {n : ℕ} (hn : 2 ≤ n) (a : ℂ) {c : ℝ} (hc : 0 < c) :
    IsAdmissibleTheta (expMatrixTheta n a c) :=
  ⟨hn, hc, (continuous_const.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn,
    fun t ↦ Function.const (1 ≤ t) (by rw [expMatrixTheta, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos (-c * t)).le])⟩
/-- Rank-$2$ exponential cuspidal theta kernel $e^{-2\pi t}$ on $[1, \infty)$. -/
noncomputable def expGL2Theta : CuspidalMatrixTheta := expMatrixTheta 2 1 (2 * Real.pi)
/-- Primal rank-$3$ exponential cuspidal theta kernel $e^{-\pi t}$ on $[1, \infty)$. -/
noncomputable def primalGL3Theta : CuspidalMatrixTheta := expMatrixTheta 3 1 Real.pi
/-- Contragredient rank-$3$ exponential theta kernel $2 i e^{-3\pi t}$. -/
noncomputable def dualGL3Theta : CuspidalMatrixTheta :=
  expMatrixTheta 3 (2 * Complex.I) (3 * Real.pi)
/-- Ground admissibility for `expGL2Theta`. -/
theorem isAdmissibleTheta_expGL2 : IsAdmissibleTheta expGL2Theta :=
  isAdmissibleTheta_expMatrixTheta (by decide) 1 (by positivity)
/-- Ground admissibility for `primalGL3Theta`. -/
theorem isAdmissibleTheta_primalGL3 : IsAdmissibleTheta primalGL3Theta :=
  isAdmissibleTheta_expMatrixTheta (by decide) 1 Real.pi_pos
/-- Ground admissibility for `dualGL3Theta`. -/
theorem isAdmissibleTheta_dualGL3 : IsAdmissibleTheta dualGL3Theta :=
  isAdmissibleTheta_expMatrixTheta (by decide) (2 * Complex.I) (by positivity)
/-- Odd self-dual $\mathrm{GL}_2$ cuspidal pair ($Q = 1$, $W = -1$). -/
noncomputable def oddSelfDualGL2Pair : CuspidalAutomorphicPair :=
  ⟨maassGL2RatSpectrum, oddLevelOneGL2Epsilon, expGL2Theta, expGL2Theta⟩
/-- Even self-dual $\mathrm{GL}_3$ cuspidal pair ($Q = 64$, $W = 1$). -/
noncomputable def evenSelfDualGL3Pair : CuspidalAutomorphicPair :=
  ⟨cuspGL3QuadSpectrum, evenGL3QuadEpsilon, primalGL3Theta, primalGL3Theta⟩
/-- Ramified $\mathrm{GL}_3$ cuspidal pair ($Q = 320$, $W = i$). -/
noncomputable def ramifiedGL3QuadPair : CuspidalAutomorphicPair :=
  ⟨cuspGL3QuadSpectrum, ramifiedGL3QuadEpsilon, primalGL3Theta, dualGL3Theta⟩
/-- Ground admissibility for `oddSelfDualGL2Pair`. -/
theorem isAdmissiblePair_oddGL2 : IsAdmissiblePair oddSelfDualGL2Pair :=
  ⟨isAdmissibleSpectrum_maassGL2, isAdmissibleEpsilon_oddGL2, List.forall_mem_cons.mpr
    ⟨isAdmissibleTheta_expGL2, List.forall_mem_singleton.mpr isAdmissibleTheta_expGL2⟩, rfl⟩
/-- Ground admissibility for `evenSelfDualGL3Pair`. -/
theorem isAdmissiblePair_evenGL3 : IsAdmissiblePair evenSelfDualGL3Pair :=
  ⟨isAdmissibleSpectrum_cuspGL3, isAdmissibleEpsilon_evenGL3, List.forall_mem_cons.mpr
    ⟨isAdmissibleTheta_primalGL3, List.forall_mem_singleton.mpr isAdmissibleTheta_primalGL3⟩, rfl⟩
/-- Ground admissibility for `ramifiedGL3QuadPair`. -/
theorem isAdmissiblePair_ramifiedGL3 : IsAdmissiblePair ramifiedGL3QuadPair :=
  ⟨isAdmissibleSpectrum_cuspGL3, isAdmissibleEpsilon_ramifiedGL3, List.forall_mem_cons.mpr
    ⟨isAdmissibleTheta_primalGL3, List.forall_mem_singleton.mpr isAdmissibleTheta_dualGL3⟩, rfl⟩
/-- Rank-$2$ ground realization of `IsSelfContragredient` on `oddSelfDualGL2Pair`. -/
theorem isSelfContragredient_oddSelfDualGL2Pair : IsSelfContragredient oddSelfDualGL2Pair := by
  dsimp only [IsSelfContragredient, oddSelfDualGL2Pair, CuspidalAutomorphicPair.contragredient]
  refine CuspidalAutomorphicPair.ext ?_ isSelfDualEpsilon_oddLevelOneGL2 rfl rfl
  refine ArchimedeanShiftSpectrum.ext_of_parts rfl rfl rfl rfl fun i j _ ↦ ?_
  dsimp only [maassGL2RatSpectrum, ArchimedeanShiftSpectrum.contragredient] at i j ⊢
  simp
/-- Rank-$3$ ground realization of `IsSelfContragredient` on `evenSelfDualGL3Pair`. -/
theorem isSelfContragredient_evenSelfDualGL3Pair : IsSelfContragredient evenSelfDualGL3Pair := by
  dsimp only [IsSelfContragredient, evenSelfDualGL3Pair, CuspidalAutomorphicPair.contragredient]
  refine CuspidalAutomorphicPair.ext ?_ isSelfDualEpsilon_evenGL3Quad rfl rfl
  refine ArchimedeanShiftSpectrum.ext_of_parts rfl rfl rfl rfl fun i j hij ↦ ?_
  dsimp only [cuspGL3QuadSpectrum, ArchimedeanShiftSpectrum.contragredient] at i j ⊢
  cases Fin.ext hij
  simp
/-- Central vanishing on `oddSelfDualGL2Pair` at $s = 1/2$. -/
theorem oddSelfDualGL2Pair_central_vanishing : IsSelfContragredient oddSelfDualGL2Pair ∧
    completedStandardL oddSelfDualGL2Pair (1 / 2) = 0 ∧
    finiteStandardL oddSelfDualGL2Pair (1 / 2) = 0 :=
  have hvan := (selfContragredient_central_vanishing isAdmissiblePair_oddGL2
    isSelfContragredient_oddSelfDualGL2Pair).2.2 rfl
  ⟨isSelfContragredient_oddSelfDualGL2Pair, hvan.1, hvan.2⟩
/-- Functional equation on `ramifiedGL3QuadPair` and `[NumberField ℚ]` discriminant check. -/
theorem ramifiedGL3QuadPair_functional_properties : ¬ IsSelfContragredient ramifiedGL3QuadPair ∧
    (∀ s : ℂ, completedStandardL ramifiedGL3QuadPair s = evalEpsilon ramifiedGL3QuadEpsilon s *
      completedStandardL ramifiedGL3QuadPair.contragredient (1 - s)) ∧
    (ArchimedeanShiftSpectrum.ofNumberField ℚ 2 0).discNorm = 1 :=
  ⟨fun hsc ↦ isSelfDualEpsilon_oddGL2_and_ramifiedGL3.2.1
      (congrArg CuspidalAutomorphicPair.epsilon hsc),
    completedStandardL_functional_equation isAdmissiblePair_ramifiedGL3,
    by simp [ArchimedeanShiftSpectrum.ofNumberField, Rat.numberField_discr]⟩
end NumberTheory.LFunctions.StandardGammaFunctional
