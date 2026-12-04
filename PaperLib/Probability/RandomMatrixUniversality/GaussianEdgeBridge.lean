module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianPerturbed
public import PaperLib.Probability.RandomMatrixUniversality.JohanssonAiry

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Generalized Gaussian Edge Bridge: Divisibility, Simple Spectrum, and Johansson Good Events

This module connects the uniform-in-`D` perturbed generalized-Gaussian resolvent concentration
(`GaussianPerturbed`) with the finite-`ε`-net Johansson--Airy steepest-descent Fredholm closeness
theorem (`JohanssonAiry`), with zero dependency on `DysonFredholm`:

1. **Exact Gaussian divisibility with deterministic perturbation `D`**:
   `ProbabilityTheory.hasLaw_perturbedGUE_add_generalized` (and its GUE specialization
   `ProbabilityTheory.hasLaw_perturbedGUE_add_gueScaledProfile`) identifies the law of
   `perturbedGUE (gaussianProfileMatrix a g₁ + D) t g₂` with `gaussianProfileMatrix s' g + D`.
2. **Measurable almost-sure eigenvalue simplicity**:
   `ProbabilityTheory.ae_injective_eigenvalues_gaussianProfileMatrix_add` constructs an open
   (hence measurable) full-measure set `S_inj` on which `gaussianProfileMatrix a g + D` has
   injective eigenvalues, assuming only strictly positive off-diagonal variances `a i j > 0`
   (`i ≠ j`) — allowing zero diagonal variance `a i i = 0`.
3. **Uniform-in-`D` Johansson Fredholm good event**:
   `ProbabilityTheory.johanssonFredholmSum` defines the finite-`N` Johansson Fredholm determinant
   series, and `ProbabilityTheory.exists_uniform_johansson_fredholm_good_event` constructs a
   measurable good event `G_good` of complement measure `< η_err` (uniformly over all admissible
   deterministic Hermitian perturbations `D`) on which the spectrum of `A_N + D` is simple and
   its edge-rescaled Johansson Fredholm series is within `η_err` of `airyFredholmSeries s`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Exact Gaussian Divisibility with Deterministic Perturbation -/

/-- **Exact generalized Gaussian divisibility with deterministic perturbation `D`**: for
`0 < t ≤ c₁`, `0 ≤ s i i`, and `c₁ / N ≤ s i j` (`i ≠ j`), adding an independent `√t GUE(N)`
matrix to `gaussianProfileMatrix a g₁ + D` (where `a i j = s i j - t / N` off the diagonal) has
the exact law of `gaussianProfileMatrix s' g + D` (where `s' i i = s i i + t / N`). -/
theorem hasLaw_perturbedGUE_add_generalized {N : ℕ} {t c₁ : ℝ} (ht0 : 0 < t) (htc₁ : t ≤ c₁)
    (s : Fin N → Fin N → ℝ) (hdiag : ∀ i, 0 ≤ s i i)
    (hoff : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ s i j) (D : Matrix (Fin N) (Fin N) ℂ) :
    let a : Fin N → Fin N → ℝ := fun i j ↦ if i = j then s i i else s i j - t / (N : ℝ)
    let s' : Fin N → Fin N → ℝ := fun i j ↦ if i = j then s i i + t / (N : ℝ) else s i j
    HasLaw
      (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        perturbedGUE (gaussianProfileMatrix a p.1 + D) t p.2)
      ((gaussianMatrixMeasure N).map (fun g ↦ gaussianProfileMatrix s' g + D))
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) := by
  intro a s'
  have ha_nn : ∀ i j, 0 ≤ a i j := fun i j ↦ by
    dsimp only [a]; split_ifs with h
    · subst h; exact hdiag i
    · linarith [div_le_div_of_nonneg_right htc₁ (Nat.cast_nonneg N), hoff i j h]
  have hs_eq : (fun i j ↦ a i j + t / (N : ℝ)) = s' := by
    funext i j; dsimp only [a, s']; split_ifs <;> ring
  let fAdd : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun p ↦ gaussianProfileMatrix a p.1 + gaussianProfileMatrix (fun _ _ ↦ t / (N : ℝ)) p.2
  let shiftD : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun M ↦ M + D
  have hfun : (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      perturbedGUE (gaussianProfileMatrix a p.1 + D) t p.2) = shiftD ∘ fAdd := by
    funext p
    rw [Function.comp_apply, perturbedGUE_def,
      ← gaussianProfileMatrix_const_eq_smul_gaussianEnsemble ht0.le p.2]
    dsimp only [shiftD, fAdd]
    abel
  have hmeas_add : Measurable fAdd :=
    ((measurable_gaussianProfileMatrix a).comp measurable_fst).add
      ((measurable_gaussianProfileMatrix _).comp measurable_snd)
  have hmeas_shift : Measurable shiftD := measurable_id.add measurable_const
  refine ⟨(hmeas_shift.comp hmeas_add).aemeasurable.congr (Eventually.of_forall fun p ↦
      (congrFun hfun p).symm), ?_⟩
  rw [hfun, ← Measure.map_map hmeas_shift hmeas_add,
    gaussianProfileMatrix_add_map_eq ha_nn (fun _ _ ↦ div_nonneg ht0.le (Nat.cast_nonneg N)),
    hs_eq, Measure.map_map hmeas_shift (measurable_gaussianProfileMatrix s')]
  rfl

/-- **Exact GUE Gaussian divisibility with deterministic perturbation `D`**: for `0 < t < 1`,
`perturbedGUE (gaussianProfileMatrix (gueScaledProfile t N) g₁ + D) t g₂` under the product
Gaussian measure has the exact law of `gaussianEnsemble 2 N g + D`. -/
theorem hasLaw_perturbedGUE_add_gueScaledProfile {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    HasLaw
      (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        perturbedGUE (gaussianProfileMatrix (gueScaledProfile t N) p.1 + D) t p.2)
      ((gaussianMatrixMeasure N).map (fun g ↦ gaussianEnsemble 2 N g + D))
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) := by
  let fAdd : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun p ↦ gaussianProfileMatrix (gueScaledProfile t N) p.1 +
      gaussianProfileMatrix (fun _ _ ↦ t / (N : ℝ)) p.2
  let shiftD : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun M ↦ M + D
  have hfun : (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      perturbedGUE (gaussianProfileMatrix (gueScaledProfile t N) p.1 + D) t p.2) =
      shiftD ∘ fAdd := by
    funext p
    rw [Function.comp_apply, perturbedGUE_def,
      ← gaussianProfileMatrix_const_eq_smul_gaussianEnsemble ht0.le p.2]
    dsimp only [shiftD, fAdd]
    abel
  have hsum : (fun i j : Fin N ↦ gueScaledProfile t N i j + t / (N : ℝ)) =
      fun _ _ ↦ (1 : ℝ) / (N : ℝ) := by
    funext i j; rw [gueScaledProfile_apply]; ring
  have hgue : gaussianProfileMatrix (fun _ _ : Fin N ↦ (1 : ℝ) / (N : ℝ)) =
      gaussianEnsemble 2 N := by
    funext g
    rw [gaussianProfileMatrix_const_eq_smul_gaussianEnsemble zero_le_one g,
      Real.sqrt_one, Complex.ofReal_one, one_smul]
  have hmeas_add : Measurable fAdd :=
    ((measurable_gaussianProfileMatrix _).comp measurable_fst).add
      ((measurable_gaussianProfileMatrix _).comp measurable_snd)
  have hmeas_shift : Measurable shiftD := measurable_id.add measurable_const
  refine ⟨(hmeas_shift.comp hmeas_add).aemeasurable.congr (Eventually.of_forall fun p ↦
      (congrFun hfun p).symm), ?_⟩
  rw [hfun, ← Measure.map_map hmeas_shift hmeas_add,
    gaussianProfileMatrix_add_map_eq (gueScaledProfile_nonneg ht1.le N)
      (fun _ _ ↦ div_nonneg ht0.le (Nat.cast_nonneg N)),
    hsum, Measure.map_map hmeas_shift (measurable_gaussianProfileMatrix _), hgue]
  rfl

/-! ### Section 2: Almost-Sure Eigenvalue Simplicity with Measurable Witness -/

section SimpleSpectrum

/-- Polynomial-entry version of `gaussianProfileMatrix a g + D` over `MvPolynomial _ ℂ`. -/
private def shiftedProfilePolyMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
  Matrix.of fun i j ↦
    (if i = j then MvPolynomial.C ((Real.sqrt (a i i) : ℝ) : ℂ) * MvPolynomial.X (i, i)
    else if i < j then MvPolynomial.C ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
      (MvPolynomial.X (i, j) + MvPolynomial.C Complex.I * MvPolynomial.X (j, i))
    else MvPolynomial.C ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
      (MvPolynomial.X (j, i) - MvPolynomial.C Complex.I * MvPolynomial.X (i, j))) +
    MvPolynomial.C (D i j)

/-- Applies a real-linear functional `L : ℂ →L[ℝ] ℝ` coefficientwise to a complex multivariate
polynomial. -/
private def coeffPartMvPoly {ι : Type*} (L : ℂ →L[ℝ] ℝ) (P : MvPolynomial ι ℂ) :
    MvPolynomial ι ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (L (P.coeff m))

private lemma eval_coeffPartMvPoly {ι : Type*} (L : ℂ →L[ℝ] ℝ)
    (hL_mul : ∀ (z : ℂ) (r : ℝ), L (z * (r : ℂ)) = L z * r)
    (P : MvPolynomial ι ℂ) (g : ι → ℝ) :
    MvPolynomial.eval g (coeffPartMvPoly L P) = L (MvPolynomial.eval (fun p ↦ (g p : ℂ)) P) := by
  rw [coeffPartMvPoly, map_sum, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ m.support, (g i : ℂ) ^ m i) = ((m.prod fun n e ↦ g n ^ e : ℝ) : ℂ) := by
    rw [Finsupp.prod]; push_cast; rfl
  rw [hprod, hL_mul]

private lemma charpoly_eq_prod_eigenvalues_fin {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) := by
  have h1 := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (Matrix.charpoly_monic A) IsAlgClosed.card_roots_eq_natDegree).symm
  rw [hA.roots_charpoly_eq_eigenvalues] at h1
  rw [h1, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

private lemma injective_eigenvalues_of_charpoly_discr_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hdiscr : A.charpoly.discr ≠ 0) :
    Function.Injective hA.eigenvalues := by
  rw [charpoly_eq_prod_eigenvalues_fin hA, Polynomial.discr_prod_X_sub_C] at hdiscr
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    exact (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hdiscr) i (Finset.mem_univ i)))
      j (Finset.mem_Ioi.mpr hlt) (by rw [hij, sub_self, zero_pow two_ne_zero])
  · rfl
  · exfalso
    exact (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hdiscr) j (Finset.mem_univ j)))
      i (Finset.mem_Ioi.mpr hgt) (by rw [hij, sub_self, zero_pow two_ne_zero])

private lemma charpoly_smul_real_eq_prod {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C ((c * hM.eigenvalues i : ℝ) : ℂ)) := by
  rw [show (c : ℂ) • M = Unitary.conjStarAlgAut ℂ _ hM.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ ((c * hM.eigenvalues i : ℝ) : ℂ)) by
      conv_lhs => rw [hM.spectral_theorem, ← map_smul]
      congr 1; ext i j; by_cases hij : i = j <;> simp [hij],
    Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Matrix.charpoly_diagonal]

private lemma exists_array_charpoly_discr_add_ne_zero {N : ℕ}
    {a : Fin N → Fin N → ℝ} (hoff : ∀ i j, i ≠ j → 0 < a i j)
    {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian) :
    ∃ g : Fin N × Fin N → ℝ, (gaussianProfileMatrix a g + D).charpoly.discr ≠ 0 := by
  obtain ⟨g₀, hg₀⟩ := (ae_charpoly_discr_ne_zero_gaussianProfileMatrix a hoff).exists
  let A₀ : Matrix (Fin N) (Fin N) ℂ := gaussianProfileMatrix a g₀
  have hA₀ : A₀.IsHermitian := isHermitian_gaussianProfileMatrix a g₀
  let Qmat : Matrix (Fin N) (Fin N) (Polynomial ℂ) :=
    A₀.map Polynomial.C + D.map (fun z ↦ Polynomial.C z * Polynomial.X)
  let Q : Polynomial ℂ := Qmat.charpoly.discr
  have hQ_eval (r : ℝ) : Polynomial.eval (r : ℂ) Q = (A₀ + (r : ℂ) • D).charpoly.discr := by
    let φ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom (r : ℂ)
    have hmap : Qmat.map φ = A₀ + (r : ℂ) • D := by
      ext i j
      simp only [Qmat, φ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    have hchar : Qmat.charpoly.map φ = (A₀ + (r : ℂ) • D).charpoly := by
      rw [← Matrix.charpoly_map, hmap]
    change φ Qmat.charpoly.discr = (A₀ + (r : ℂ) • D).charpoly.discr
    rw [← hchar, ← (Matrix.charpoly_monic Qmat).discr_map φ]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hval := hQ_eval 0
    rw [h0, Polynomial.eval_zero, Complex.ofReal_zero, zero_smul, add_zero] at hval
    exact hg₀ hval.symm
  have hinf : (((↑) : ℝ → ℂ) '' Set.Ioi (0 : ℝ)).Infinite :=
    (Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_not_root⟩ := hinf.exists_notMem_finset Q.roots.toFinset
  have hr₀_pos : 0 < r₀ := hr₀
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  have hM_discr : (A₀ + (r₀ : ℂ) • D).charpoly.discr ≠ 0 := by
    rw [← hQ_eval r₀]
    intro h0
    exact hr₀_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0))
  let M : Matrix (Fin N) (Fin N) ℂ := A₀ + (r₀ : ℂ) • D
  have hM : M.IsHermitian := hA₀.add (hD.smul (Complex.conj_ofReal r₀))
  have hinjM : Function.Injective hM.eigenvalues :=
    injective_eigenvalues_of_charpoly_discr_ne_zero hM hM_discr
  let R : ℝ := r₀⁻¹
  have hR_ne : R ≠ 0 := inv_ne_zero hr₀_ne
  refine ⟨R • g₀, ?_⟩
  have hsmul : gaussianProfileMatrix a (R • g₀) = (R : ℂ) • A₀ := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [gaussianProfileMatrix_apply_of_lt _ _ h, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, A₀]; push_cast; ring
    · simp only [gaussianProfileMatrix_apply_self, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, A₀]; push_cast; ring
    · simp only [gaussianProfileMatrix_apply_of_gt _ _ h, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, A₀]; push_cast; ring
  have hEq : gaussianProfileMatrix a (R • g₀) + D = (R : ℂ) • M := by
    dsimp only [M, R]
    rw [hsmul, smul_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr₀_ne,
      Complex.ofReal_one, one_smul]
  rw [hEq, charpoly_smul_real_eq_prod hM R, Polynomial.discr_prod_X_sub_C]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hne : hM.eigenvalues i ≠ hM.eigenvalues j :=
    hinjM.ne (ne_of_lt (Finset.mem_Ioi.mp hj))
  refine pow_ne_zero 2 (sub_ne_zero.mpr (Complex.ofReal_injective.ne ?_))
  exact fun heq ↦ hne (mul_left_cancel₀ hR_ne heq)

/-- **Measurable almost-sure eigenvalue simplicity for `gaussianProfileMatrix a g + D`**:
for any variance profile `a` with strictly positive off-diagonal entries (`i ≠ j → 0 < a i j`,
allowing `a i i = 0`) and any deterministic Hermitian matrix `D`, there exists an open (hence
measurable) full-measure event `S_inj` on which `gaussianProfileMatrix a g + D` has injective
eigenvalues. -/
theorem ae_injective_eigenvalues_gaussianProfileMatrix_add {N : ℕ}
    {a : Fin N → Fin N → ℝ} (hoff : ∀ i j, i ≠ j → 0 < a i j)
    {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian) :
    ∃ S_inj : Set (Fin N × Fin N → ℝ),
      MeasurableSet S_inj ∧
      gaussianMatrixMeasure N S_injᶜ = 0 ∧
      ∀ g ∈ S_inj, Function.Injective
        (((isHermitian_gaussianProfileMatrix a g).add hD).eigenvalues) := by
  let P : MvPolynomial (Fin N × Fin N) ℂ := (shiftedProfilePolyMatrix a D).charpoly.discr
  have hP_eval (g : Fin N × Fin N → ℝ) :
      MvPolynomial.eval (fun p ↦ (g p : ℂ)) P = (gaussianProfileMatrix a g + D).charpoly.discr := by
    let φ : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ := MvPolynomial.eval (fun p ↦ (g p : ℂ))
    have hmap : (shiftedProfilePolyMatrix a D).map φ = gaussianProfileMatrix a g + D := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, shiftedProfilePolyMatrix,
        gaussianProfileMatrix_def, Matrix.of_apply, φ]
      split_ifs <;> simp
    have hchar : (shiftedProfilePolyMatrix a D).charpoly.map φ =
        (gaussianProfileMatrix a g + D).charpoly := by
      rw [← Matrix.charpoly_map, hmap]
    rw [← hchar, ← (Matrix.charpoly_monic (shiftedProfilePolyMatrix a D)).discr_map φ]
  have hcont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      (gaussianProfileMatrix a g + D).charpoly.discr) := by
    have heq : (fun g : Fin N × Fin N → ℝ ↦ (gaussianProfileMatrix a g + D).charpoly.discr) =
        fun g ↦ ∑ m ∈ P.support, P.coeff m * ∏ i ∈ m.support, (g i : ℂ) ^ m i := by
      funext g; rw [← hP_eval g, MvPolynomial.eval_eq]
    rw [heq]
    fun_prop
  let S_inj : Set (Fin N × Fin N → ℝ) :=
    {g | (gaussianProfileMatrix a g + D).charpoly.discr ≠ 0}
  have hS_open : IsOpen S_inj := isOpen_ne_fun hcont continuous_const
  obtain ⟨g₀, hg₀⟩ := exists_array_charpoly_discr_add_ne_zero hoff hD
  have hP_ne : MvPolynomial.eval (fun p ↦ (g₀ p : ℂ)) P ≠ 0 := by rw [hP_eval]; exact hg₀
  have hre_or_im : coeffPartMvPoly Complex.reCLM P ≠ 0 ∨ coeffPartMvPoly Complex.imCLM P ≠ 0 := by
    by_contra h; push Not at h; apply hP_ne; apply Complex.ext
    · change Complex.reCLM _ = 0
      rw [← eval_coeffPartMvPoly Complex.reCLM Complex.re_mul_ofReal P g₀, h.1, map_zero]
    · change Complex.imCLM _ = 0
      rw [← eval_coeffPartMvPoly Complex.imCLM Complex.im_mul_ofReal P g₀, h.2, map_zero]
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : gaussianMatrixMeasure N S_injᶜ = 0 := by
    have hcompl : S_injᶜ = {g | (gaussianProfileMatrix a g + D).charpoly.discr = 0} := by
      ext g; simp [S_inj]
    rw [hcompl, gaussianMatrixMeasure_def]
    rcases hre_or_im with hre | him
    · refine measure_mono_null (fun g hg ↦ ?_)
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1) _ hre)
      simp only [mem_ofPred_eq] at hg ⊢
      rw [eval_coeffPartMvPoly Complex.reCLM Complex.re_mul_ofReal, hP_eval, hg, map_zero]
    · refine measure_mono_null (fun g hg ↦ ?_)
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1) _ him)
      simp only [mem_ofPred_eq] at hg ⊢
      rw [eval_coeffPartMvPoly Complex.imCLM Complex.im_mul_ofReal, hP_eval, hg, map_zero]
  exact ⟨S_inj, hS_open.measurableSet, hnull, fun g hg ↦
    injective_eigenvalues_of_charpoly_discr_ne_zero
      ((isHermitian_gaussianProfileMatrix a g).add hD) hg⟩

/-- Almost-everywhere corollary of `ae_injective_eigenvalues_gaussianProfileMatrix_add`. -/
theorem eventually_injective_eigenvalues_gaussianProfileMatrix_add {N : ℕ}
    {a : Fin N → Fin N → ℝ} (hoff : ∀ i j, i ≠ j → 0 < a i j)
    {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian) :
    ∀ᵐ g ∂gaussianMatrixMeasure N, Function.Injective
      (((isHermitian_gaussianProfileMatrix a g).add hD).eigenvalues) := by
  obtain ⟨S_inj, _, hnull, hinj⟩ := ae_injective_eigenvalues_gaussianProfileMatrix_add hoff hD
  have hS_ae : S_inj ∈ ae (gaussianMatrixMeasure N) := by rwa [mem_ae_iff]
  exact Filter.mem_of_superset hS_ae hinj

/-- Specialization of `ae_injective_eigenvalues_gaussianProfileMatrix_add` to `gueScaledProfile`. -/
theorem ae_injective_eigenvalues_gueScaledProfile_add {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht1 : t < 1) {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian) :
    ∃ S_inj : Set (Fin N × Fin N → ℝ),
      MeasurableSet S_inj ∧
      gaussianMatrixMeasure N S_injᶜ = 0 ∧
      ∀ g ∈ S_inj, Function.Injective
        (((isHermitian_gaussianProfileMatrix (gueScaledProfile t N) g).add hD).eigenvalues) :=
  ae_injective_eigenvalues_gaussianProfileMatrix_add
    (fun _ _ _ ↦ by
      rw [gueScaledProfile_apply]
      exact div_pos (sub_pos.mpr ht1) (Nat.cast_pos.mpr hN)) hD

end SimpleSpectrum

/-! ### Section 3: Johansson Fredholm Sum and Uniform-in-`D` Good Events -/

/-- Finite-`N` Johansson Fredholm determinant expansion at cutoff `r`. -/
def johanssonFredholmSum (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi r),
      (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det

/-- Definitional expansion of `ProbabilityTheory.johanssonFredholmSum`. -/
theorem johanssonFredholmSum_def (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (r : ℝ) :
    johanssonFredholmSum t a r =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi r),
          (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det :=
  (rfl)

/-- For `N = 0`, the finite-`N` Johansson Fredholm determinant sum equals `1`. -/
@[simp] theorem johanssonFredholmSum_zero (t : ℝ) (a : Fin 0 → ℝ) (r : ℝ) :
    johanssonFredholmSum t a r = 1 := by
  rw [johanssonFredholmSum_def]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, Matrix.det_fin_zero]
  have hpi : Set.pi (Set.univ : Set (Fin 0)) (fun _ : Fin 0 ↦ Set.Ioi r) = Set.univ := by
    ext x; simp
  have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]; simp
  rw [hpi, Measure.restrict_univ, integral_const, smul_eq_mul, mul_one, Measure.real, huniv,
    ENNReal.toReal_one]

section UniformGoodEvent

/-- Combined compact exterior domain containing `exteriorCompact t` and the real edge segment
`[2 - t, 3]`. -/
private def edgeExteriorCompact (t : ℝ) : Set ℂ :=
  exteriorCompact t ∪ (((↑) : ℝ → ℂ) '' Set.Icc (2 - t) 3)

private lemma isCompact_edgeExteriorCompact (t : ℝ) : IsCompact (edgeExteriorCompact t) :=
  (isCompact_exteriorCompact t).union (isCompact_Icc.image Complex.continuous_ofReal)

private lemma norm_sub_ge_of_mem_edgeExteriorCompact {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {z : ℂ} (hz : z ∈ edgeExteriorCompact t)
    {x : ℝ} (hx : x ∈ Set.Icc (-(2 * Real.sqrt (1 - t) + t ^ 2 / 64))
      (2 * Real.sqrt (1 - t) + t ^ 2 / 64)) :
    t ^ 2 / 64 ≤ ‖(x : ℂ) - z‖ := by
  rcases hz with hz_ext | ⟨u, hu, rfl⟩
  · rw [norm_sub_rev]
    exact norm_sub_a_ge_of_mem_exteriorCompact (a := fun _ : Fin 1 ↦ x)
      (fun _ ↦ abs_le.mpr hx) hz_ext 0
  · have hgap := two_sub_t_sub_two_sqrt_ge ht0 (by linarith)
    have hdiff_nn : 0 ≤ u - x := by nlinarith [hu.1, hx.2, sq_nonneg t]
    rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
    nlinarith [hu.1, hx.2, sq_nonneg t]

private lemma edgeExteriorCompact_subset_compl {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) :
    edgeExteriorCompact t ⊆ (((↑) : ℝ → ℂ) ''
      Set.Icc (-(2 * Real.sqrt (1 - t) + t ^ 2 / 128))
        (2 * Real.sqrt (1 - t) + t ^ 2 / 128))ᶜ := by
  rintro z hz ⟨x, hx, rfl⟩
  have hsep := norm_sub_ge_of_mem_edgeExteriorCompact ht0 ht1 hz (x := x)
    ⟨by nlinarith [hx.1, sq_nonneg t], by nlinarith [hx.2, sq_nonneg t]⟩
  rw [sub_self, norm_zero] at hsep
  have hpos : 0 < t ^ 2 / 64 := by positivity
  linarith

/-- On the closed operator-norm ball `E_supp = {g | ‖A g + D‖ ≤ R}`, any single-point resolvent
trace error constraint `‖-N⁻¹ Tr((A g + D - ζ • 1)⁻¹) - c‖ ≤ δ` (for `ζ` separated from
`[-R, R]`) carves out a closed subset of `E_supp`. -/
private lemma isClosed_inter_resolvent_trace_le {N : ℕ} (a : Fin N → Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian) {R r : ℝ} (hr : 0 < r)
    {ζ c : ℂ} (hsep : ∀ x ∈ Set.Icc (-R) R, r ≤ ‖(x : ℂ) - ζ‖) {α δ : ℝ} :
    IsClosed ({g | ‖gaussianProfileMatrix a g + D‖ ≤ R} ∩
      {g | α * ‖-((N : ℂ)⁻¹ * (gaussianProfileMatrix a g + D - ζ • 1)⁻¹.trace) - c‖ ≤ δ}) := by
  let H : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun g ↦ gaussianProfileMatrix a g + D
  have hH_cont : Continuous H := (continuous_gaussianProfileMatrix a).add continuous_const
  have hE_closed : IsClosed {g | ‖H g‖ ≤ R} := isClosed_le hH_cont.norm continuous_const
  let F : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    α * ‖-((N : ℂ)⁻¹ * (H g - ζ • 1)⁻¹.trace) - c‖
  have hF_contOn : ContinuousOn F {g | ‖H g‖ ≤ R} := by
    intro g hg
    obtain ⟨u0, hux⟩ := isUnit_sub_smul_one_of_forall_Icc
      ((isHermitian_gaussianProfileMatrix a g).add hD) hr hg hsep
    have hinv_u : ContinuousAt (Ring.inverse : Matrix (Fin N) (Fin N) ℂ →
        Matrix (Fin N) (Fin N) ℂ) (H g - ζ • 1) := by
      rw [← hux]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u0).continuousAt
    have hinv : ContinuousAt (fun u ↦ (H u - ζ • 1)⁻¹) g := by
      have hc := ContinuousAt.comp
        (g := (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ))
        (f := fun u : Fin N × Fin N → ℝ ↦ H u - ζ • (1 : Matrix (Fin N) (Fin N) ℂ))
        hinv_u (hH_cont.sub continuous_const).continuousAt
      simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hc
    have htr : ContinuousAt (fun u ↦ (H u - ζ • 1)⁻¹.trace) g :=
      (Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.continuousAt.comp hinv
    exact (continuousAt_const.mul
      (((htr.const_mul (N : ℂ)⁻¹).neg.sub continuousAt_const).norm)).continuousWithinAt
  exact hF_contOn.preimage_isClosed_of_isClosed hE_closed isClosed_Iic

/-- **Core Uniform-in-`D` Johansson Fredholm Good-Event Theorem (generalized profile `a`)**:
for `t ∈ (0, 1/8]` and any generalized variance profile family `a` with symmetry, nonnegativity,
strictly positive off-diagonal entries for `N > 0`, entry bound `a N u v ≤ c₂ / N`, and row-sum
concentration `|∑_j a N i j - (1 - t)| ≤ c₃ / N`, there exists `N₀ : ℕ` (uniform in `D`) such
that for every `N ≥ N₀` and every Hermitian `D` satisfying the `L²`, diagonal-`L¹`, and
Frobenius-`L²` bounds, there is a measurable good event `G_good` with complement probability
`< η_err` on which `A_N + D` has simple spectrum and its edge-rescaled Johansson Fredholm series
is within `η_err` of `airyFredholmSeries s`. -/
theorem exists_uniform_johansson_fredholm_good_event_of_profile
    {t c₂ c₃ C_D δ_D : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hCD : 0 < C_D) (hδD : 0 < δ_D)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u)
    (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N u v, a N u v ≤ c₂ / (N : ℝ))
    (hoff : ∀ N, 0 < N → ∀ u v, u ≠ v → 0 < a N u v)
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - (1 - t)| ≤ c₃ / (N : ℝ))
    (s : ℝ) {η_err : ℝ} (hη : 0 < η_err) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
        ‖D‖ ≤ t ^ 2 / 128 →
        (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
          C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        ∃ G_good : Set (Fin N × Fin N → ℝ),
          MeasurableSet G_good ∧
          (gaussianMatrixMeasure N).real G_goodᶜ < η_err ∧
          ∀ g ∈ G_good,
            Function.Injective
              (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues) ∧
            |johanssonFredholmSum t
              (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues)
              (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s) - airyFredholmSeries s| < η_err := by
  obtain ⟨N_J, δ_J, S, hδJ, hS_sub, hJ_close⟩ :=
    exists_uniform_johansson_fredholm_close_of_pointwise ht0 ht1 s hη
  have hMD_nn : (0 : ℝ) ≤ t ^ 2 / 128 := by positivity
  have hδtail_pos : (0 : ℝ) < t ^ 2 / 128 := by positivity
  obtain ⟨C₁, C₂, C₃, N_p, hC₁, hC₂, hC₃, hpert⟩ :=
    exists_uniform_measure_perturbed_eigenvalues_bad_le ht0 ht1 hc₂ hc₃ hMD_nn hδtail_pos
      a hsym hnn hmax hrow (isCompact_edgeExteriorCompact t)
      (edgeExteriorCompact_subset_compl ht0 ht1)
  have hN_pow_neg (α : ℝ) (hα : 0 < α) :
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev_edge : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 2 := by
    have h := (hN_pow_neg (1 / 4) (by norm_num)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    simpa [neg_div] using h
  have hev_eps : ∀ᶠ N : ℕ in atTop, δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 := by
    have h0 : Tendsto (fun N : ℕ ↦ δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3)) atTop (𝓝 0) := by
      have := (hN_pow_neg (2 / 3) (by norm_num)).const_mul δ_J
      simpa [neg_div, mul_zero] using this
    exact h0.eventually (ge_mem_nhds zero_lt_one)
  have hev_LF : ∀ᶠ N : ℕ in atTop, 2 * C₂ * C_D * (N : ℝ) ^ (-δ_D) ≤ δ_J / 2 := by
    have h0 : Tendsto (fun N : ℕ ↦ 2 * C₂ * C_D * (N : ℝ) ^ (-δ_D)) atTop (𝓝 0) := by
      simpa [mul_zero] using (hN_pow_neg δ_D hδD).const_mul (2 * C₂ * C_D)
    exact h0.eventually (ge_mem_nhds (half_pos hδJ))
  have hev_prob : ∀ᶠ N : ℕ in atTop,
      C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
        (δ_J⁻¹ + (δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹) < η_err := by
    have h1 : Tendsto (fun N : ℕ ↦ C₁ / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv, mul_zero] using hsq.const_mul C₁
    have h2 : Tendsto (fun N : ℕ ↦ C₃ * (δ_J⁻¹ + 3) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C₃ * (δ_J⁻¹ + 3))
    have h3 : Tendsto (fun N : ℕ ↦ C₃ * δ_J⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      have := (hN_pow_neg (1 / 3) (by norm_num)).const_mul (C₃ * δ_J⁻¹)
      simpa [neg_div, mul_zero] using this
    have hsum : Tendsto (fun N : ℕ ↦
        C₁ / (N : ℝ) ^ 2 + C₃ * (δ_J⁻¹ + 3) * (N : ℝ)⁻¹ +
          C₃ * δ_J⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [add_zero] using (h1.add h2).add h3
    refine (hsum.eventually (gt_mem_nhds hη)).mp
      (Filter.eventually_atTop.mpr ⟨1, fun N hN1 hlt ↦ ?_⟩)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (N : ℝ)⁻¹ * ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
      congr 1; ring
    have heq : C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
          (δ_J⁻¹ + (δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹) =
        C₁ / (N : ℝ) ^ 2 + C₃ * (δ_J⁻¹ + 3) * (N : ℝ)⁻¹ +
          C₃ * δ_J⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [mul_inv, inv_one]
      calc C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
              (δ_J⁻¹ + δ_J⁻¹ * ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ + 1 + 1 + 1)
          = C₁ / (N : ℝ) ^ 2 + C₃ * (δ_J⁻¹ + 3) * (N : ℝ)⁻¹ +
              C₃ * δ_J⁻¹ * ((N : ℝ)⁻¹ * ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹) := by ring
        _ = C₁ / (N : ℝ) ^ 2 + C₃ * (δ_J⁻¹ + 3) * (N : ℝ)⁻¹ +
              C₃ * δ_J⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 3) := by rw [hpow]
    rwa [heq]
  have hev_all : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ N_J ≤ N ∧ N_p ≤ N ∧
      (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 2 ∧
      δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 ∧
      2 * C₂ * C_D * (N : ℝ) ^ (-δ_D) ≤ δ_J / 2 ∧
      C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
        (δ_J⁻¹ + (δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹) < η_err := by
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N_J,
      Filter.eventually_ge_atTop N_p, hev_edge, hev_eps, hev_LF, hev_prob]
      with N h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N₀, fun {N} hN D hD hD_norm hD_diag hD_frob ↦ ?_⟩
  obtain ⟨hN1, hN_J, hN_p, hN_edge, hN_eps, hN_LF, hN_prob⟩ := hN₀ N hN
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  obtain ⟨S_inj, hS_inj_meas, hS_inj_null, hS_inj_spec⟩ :=
    ae_injective_eigenvalues_gaussianProfileMatrix_add (hoff N hNpos_nat) hD
  let R_supp : ℝ := 2 * Real.sqrt (1 - t) + t ^ 2 / 64
  have hR_supp_nn : 0 ≤ R_supp := by
    dsimp only [R_supp]; linarith [Real.sqrt_nonneg (1 - t), sq_nonneg t]
  let H : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun g ↦ gaussianProfileMatrix (a N) g + D
  let hH : ∀ g, (H g).IsHermitian := fun g ↦ (isHermitian_gaussianProfileMatrix (a N) g).add hD
  let E_supp : Set (Fin N × Fin N → ℝ) := {g | ‖H g‖ ≤ R_supp}
  let z_edge : Fin 3 → ℂ := fun j ↦
    ((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)
  have hz_edge_mem (j : Fin 3) : z_edge j ∈ edgeExteriorCompact t := by
    right
    refine ⟨(2 - t) + (j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4), ⟨?_, ?_⟩, ?_⟩
    · have : (0 : ℝ) ≤ (j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
      linarith
    · have hj_le : (j : ℝ) ≤ 2 := by
        exact_mod_cast (show (j : ℕ) ≤ 2 by omega)
      have hprod : (j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        calc (j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (1 / 2) :=
              mul_le_mul hj_le hN_edge (by positivity) (by norm_num)
          _ = 1 := by norm_num
      linarith
    · exact Complex.ofReal_add (2 - t) ((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4))
  let E_S : Set (Fin N × Fin N → ℝ) :=
    ⋂ ζ ∈ S, (E_supp ∩ {g | 1 * ‖-((N : ℂ)⁻¹ * (H g - ζ • 1)⁻¹.trace) -
      scaledSemicircleCauchy t ζ‖ ≤ δ_J})
  let E_3 : Set (Fin N × Fin N → ℝ) :=
    ⋂ j : Fin 3, (E_supp ∩ {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖-((N : ℂ)⁻¹ * (H g - z_edge j • 1)⁻¹.trace) -
        scaledSemicircleCauchy t (z_edge j)‖ ≤ δ_J})
  let G_good : Set (Fin N × Fin N → ℝ) := S_inj ∩ E_supp ∩ E_S ∩ E_3
  have hE_supp_meas : MeasurableSet E_supp :=
    (isClosed_le (((continuous_gaussianProfileMatrix (a N)).add continuous_const).norm)
      continuous_const).measurableSet
  have hE_S_meas : MeasurableSet E_S :=
    Finset.measurableSet_biInter S fun ζ hζ ↦
      (isClosed_inter_resolvent_trace_le (a N) D hD (by positivity : (0 : ℝ) < t ^ 2 / 64)
        (fun x hx ↦ norm_sub_ge_of_mem_edgeExteriorCompact ht0 ht1
          (Or.inl (hS_sub ζ hζ)) hx)).measurableSet
  have hE_3_meas : MeasurableSet E_3 :=
    MeasurableSet.iInter fun j ↦
      (isClosed_inter_resolvent_trace_le (a N) D hD (by positivity : (0 : ℝ) < t ^ 2 / 64)
        (fun x hx ↦ norm_sub_ge_of_mem_edgeExteriorCompact ht0 ht1
          (hz_edge_mem j) hx)).measurableSet
  have hG_meas : MeasurableSet G_good :=
    ((hS_inj_meas.inter hE_supp_meas).inter hE_S_meas).inter hE_3_meas
  let L_D : ℝ := C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D)
  let ε₀ : ℝ := δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hLD_nn : 0 ≤ L_D := by dsimp only [L_D]; positivity
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hε₀_le_δJ : ε₀ ≤ δ_J := by
    have hpow_le : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
    calc ε₀ = δ_J * (N : ℝ) ^ (-(2 : ℝ) / 3) := rfl
      _ ≤ δ_J * 1 := mul_le_mul_of_nonneg_left hpow_le hδJ.le
      _ = δ_J := mul_one δ_J
  have hmin_eq : min δ_J (min ε₀ (min (1 : ℝ) (min 1 1))) = ε₀ := by
    rw [min_self, min_self, min_eq_left hN_eps, min_eq_right hε₀_le_δJ]
  have hLF_cond : C₂ * (L_D + L_D) ≤ min δ_J (min ε₀ (min (1 : ℝ) (min 1 1))) / 2 := by
    rw [hmin_eq]
    have hpow_split : (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) =
        (N : ℝ) ^ (-δ_D) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hmul_eq : C₂ * (L_D + L_D) =
        (2 * C₂ * C_D * (N : ℝ) ^ (-δ_D)) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      dsimp only [L_D]; rw [hpow_split]; ring
    rw [hmul_eq]
    calc (2 * C₂ * C_D * (N : ℝ) ^ (-δ_D)) * (N : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (δ_J / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hN_LF (by positivity)
      _ = ε₀ / 2 := by dsimp only [ε₀]; ring
  have hpert_bd := hpert hN_p D hD hD_norm hLD_nn hLD_nn hδJ hε₀_pos zero_lt_one zero_lt_one
    zero_lt_one hD_diag hD_frob hLF_cond
  have hcompl_sub : G_goodᶜ ⊆ S_injᶜ ∪
      {g | ¬((∀ i : Fin N, |(hH g).eigenvalues i| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 128 +
          t ^ 2 / 128) ∧
        (∀ z ∈ edgeExteriorCompact t, ‖empiricalCauchy (hH g).eigenvalues z -
          scaledSemicircleCauchy t z‖ ≤ δ_J) ∧
        (∀ z ∈ edgeExteriorCompact t, ‖iteratedDeriv 0 (fun w ↦ empiricalCauchy
          (hH g).eigenvalues w - scaledSemicircleCauchy t w) z‖ ≤ ε₀) ∧
        (∀ z ∈ edgeExteriorCompact t, ‖iteratedDeriv 1 (fun w ↦ empiricalCauchy
          (hH g).eigenvalues w - scaledSemicircleCauchy t w) z‖ ≤ 1) ∧
        (∀ z ∈ edgeExteriorCompact t, ‖iteratedDeriv 2 (fun w ↦ empiricalCauchy
          (hH g).eigenvalues w - scaledSemicircleCauchy t w) z‖ ≤ 1) ∧
        (∀ z ∈ edgeExteriorCompact t, ‖iteratedDeriv 3 (fun w ↦ empiricalCauchy
          (hH g).eigenvalues w - scaledSemicircleCauchy t w) z‖ ≤ 1))} := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨hg_inj, hg_eig, hg_eta, hg_d0, _, _, _⟩ := hnot
    have hg_supp : g ∈ E_supp := by
      change ‖H g‖ ≤ R_supp
      rw [(hH g).l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hR_supp_nn]
      intro i
      rw [Real.norm_eq_abs]
      have h1 := hg_eig i
      dsimp only [R_supp]; linarith
    have heq_cauchy {z : ℂ} (hz : z ∈ edgeExteriorCompact t) :
        -((N : ℂ)⁻¹ * (H g - z • 1)⁻¹.trace) = empiricalCauchy (hH g).eigenvalues z := by
      have hu : IsUnit (H g - z • 1) :=
        isUnit_sub_smul_one_of_forall_Icc (hH g) (by positivity : (0 : ℝ) < t ^ 2 / 64)
          hg_supp (fun x hx ↦ norm_sub_ge_of_mem_edgeExteriorCompact ht0 ht1 hz hx)
      exact (empiricalCauchy_eigenvalues_eq_neg_inv_mul_trace (hH g) hu).symm
    have hg_S : g ∈ E_S := by
      simp only [E_S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      intro ζ hζ
      refine ⟨hg_supp, ?_⟩
      rw [one_mul, heq_cauchy (Or.inl (hS_sub ζ hζ))]
      exact hg_eta ζ (Or.inl (hS_sub ζ hζ))
    have hg_3 : g ∈ E_3 := by
      simp only [E_3, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      intro j
      refine ⟨hg_supp, ?_⟩
      rw [heq_cauchy (hz_edge_mem j)]
      have hd0 := hg_d0 (z_edge j) (hz_edge_mem j)
      rw [iteratedDeriv_zero] at hd0
      have hprod : (N : ℝ) ^ ((2 : ℝ) / 3) * ε₀ = δ_J := by
        dsimp only [ε₀]
        rw [← mul_assoc, mul_comm ((N : ℝ) ^ ((2 : ℝ) / 3)) δ_J, mul_assoc,
          ← Real.rpow_add hNpos, show (2 : ℝ) / 3 + -(2 : ℝ) / 3 = 0 by ring,
          Real.rpow_zero, mul_one]
      calc (N : ℝ) ^ ((2 : ℝ) / 3) *
            ‖empiricalCauchy (hH g).eigenvalues (z_edge j) - scaledSemicircleCauchy t (z_edge j)‖
          ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * ε₀ := mul_le_mul_of_nonneg_left hd0 (by positivity)
        _ = δ_J := hprod
    exact hg ⟨⟨⟨hg_inj, hg_supp⟩, hg_S⟩, hg_3⟩
  have hmeas_enn : gaussianMatrixMeasure N G_goodᶜ ≤
      ENNReal.ofReal (C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
        (δ_J⁻¹ + ε₀⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹)) := by
    calc gaussianMatrixMeasure N G_goodᶜ
        ≤ gaussianMatrixMeasure N S_injᶜ + _ :=
          (measure_mono hcompl_sub).trans (measure_union_le _ _)
      _ = 0 + _ := by rw [hS_inj_null]
      _ = _ := zero_add _
      _ ≤ ENNReal.ofReal (C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
            (δ_J⁻¹ + ε₀⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹)) := hpert_bd
  have hB_nn : 0 ≤ C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) * (δ_J⁻¹ + ε₀⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹) := by
    positivity
  have hmeas_real : (gaussianMatrixMeasure N).real G_goodᶜ < η_err := by
    calc (gaussianMatrixMeasure N).real G_goodᶜ
        = (gaussianMatrixMeasure N G_goodᶜ).toReal := rfl
      _ ≤ (ENNReal.ofReal (C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) *
            (δ_J⁻¹ + ε₀⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_enn
      _ = C₁ / (N : ℝ) ^ 2 + C₃ / (N : ℝ) * (δ_J⁻¹ + ε₀⁻¹ + 1⁻¹ + 1⁻¹ + 1⁻¹) :=
          ENNReal.toReal_ofReal hB_nn
      _ < η_err := hN_prob
  refine ⟨G_good, hG_meas, hmeas_real, fun g ⟨⟨⟨hg_inj, hg_supp⟩, hg_S⟩, hg_3⟩ ↦ ?_⟩
  have hinj : Function.Injective (hH g).eigenvalues := hS_inj_spec g hg_inj
  refine ⟨hinj, ?_⟩
  have ha_supp : ∀ m : Fin N, |(hH g).eigenvalues m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64 := by
    intro m
    have hnorm : ‖(hH g).eigenvalues‖ ≤ R_supp := by
      rwa [← (hH g).l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_eq_abs, R_supp] using (norm_le_pi_norm (hH g).eigenvalues m).trans hnorm
  have heq_cauchy {z : ℂ} (hz : z ∈ edgeExteriorCompact t) :
      empiricalCauchy (hH g).eigenvalues z = -((N : ℂ)⁻¹ * (H g - z • 1)⁻¹.trace) :=
    empiricalCauchy_eigenvalues_eq_neg_inv_mul_trace (hH g)
      (isUnit_sub_smul_one_of_forall_Icc (hH g) (by positivity : (0 : ℝ) < t ^ 2 / 64)
        hg_supp (fun x hx ↦ norm_sub_ge_of_mem_edgeExteriorCompact ht0 ht1 hz hx))
  have hS_bd : ∀ ζ ∈ S, ‖empiricalCauchy (hH g).eigenvalues ζ -
      scaledSemicircleCauchy t ζ‖ ≤ δ_J := by
    intro ζ hζ
    simp only [E_S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg_S
    rw [heq_cauchy (Or.inl (hS_sub ζ hζ))]
    simpa only [one_mul] using (hg_S ζ hζ).2
  have h3_bd : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy (hH g).eigenvalues (z_edge j) -
        scaledSemicircleCauchy t (z_edge j)‖ ≤ δ_J := by
    intro j
    simp only [E_3, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg_3
    rw [heq_cauchy (hz_edge_mem j)]
    exact (hg_3 j).2
  exact hJ_close N hN_J (hH g).eigenvalues hinj ha_supp hS_bd h3_bd

/-- **Uniform-in-`D` Johansson Fredholm Good-Event Theorem for Generalized Wigner Profiles**:
given a generalized Wigner variance profile family `s_prof` (`0 < c₁`, `0 ≤ c₂`, `0 ≤ c₃`,
`s_prof N u v ≤ c₂ / N`, `i ≠ j → c₁ / N ≤ s_prof N i j`, `|∑_j s_prof N i j - 1| ≤ c₃ / N`)
and Gaussian-divisibility time `0 < t ≤ min (c₁ / 2) (1 / 8)`, setting
`a N i j := if i = j then s_prof N i i else s_prof N i j - t / N`, there exists `N₀ : ℕ`
(uniform in `D`) such that for every `N ≥ N₀` and every Hermitian `D` satisfying the `L²`,
diagonal-`L¹`, and Frobenius-`L²` bounds, there is a measurable good event `G_good` with
`(gaussianMatrixMeasure N).real G_goodᶜ < η_err` on which `gaussianProfileMatrix (a N) g + D`
has injective eigenvalues and its edge-rescaled Johansson Fredholm series is within `η_err` of
`airyFredholmSeries s`. -/
theorem exists_uniform_johansson_fredholm_good_event
    {c₁ c₂ c₃ t C_D δ_D : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (ht0 : 0 < t) (ht_c₁ : t ≤ c₁ / 2) (ht1 : t ≤ 1 / 8)
    (hCD : 0 < C_D) (hδD : 0 < δ_D)
    (s_prof : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, s_prof N u v = s_prof N v u)
    (hnn : ∀ N u v, 0 ≤ s_prof N u v)
    (hle : ∀ N u v, s_prof N u v ≤ c₂ / (N : ℝ))
    (hge : ∀ (N : ℕ) u v, u ≠ v → c₁ / (N : ℝ) ≤ s_prof N u v)
    (hrow : ∀ N i, |∑ j : Fin N, s_prof N i j - 1| ≤ c₃ / (N : ℝ))
    (s : ℝ) {η_err : ℝ} (hη : 0 < η_err) :
    let a : (N : ℕ) → Fin N → Fin N → ℝ := fun N i j ↦
      if i = j then s_prof N i i else s_prof N i j - t / (N : ℝ)
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
        ‖D‖ ≤ t ^ 2 / 128 →
        (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
          C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        ∃ G_good : Set (Fin N × Fin N → ℝ),
          MeasurableSet G_good ∧
          (gaussianMatrixMeasure N).real G_goodᶜ < η_err ∧
          ∀ g ∈ G_good,
            Function.Injective
              (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues) ∧
            |johanssonFredholmSum t
              (((isHermitian_gaussianProfileMatrix (a N) g).add hD).eigenvalues)
              (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s) - airyFredholmSeries s| < η_err := by
  intro a
  have ha_sym : ∀ N u v, a N u v = a N v u := fun N u v ↦ by
    dsimp only [a]
    by_cases h : u = v
    · subst h; rfl
    · simp [h, Ne.symm h, hsym N u v]
  have ha_nn : ∀ N u v, 0 ≤ a N u v := fun N u v ↦ by
    dsimp only [a]; split_ifs with h
    · exact hnn N u u
    · linarith [div_le_div_of_nonneg_right (by linarith : t ≤ c₁) (Nat.cast_nonneg N),
        hge N u v h]
  have ha_max : ∀ N u v, a N u v ≤ c₂ / (N : ℝ) := fun N u v ↦ by
    dsimp only [a]; split_ifs with h
    · exact hle N u u
    · linarith [div_nonneg ht0.le (Nat.cast_nonneg N), hle N u v]
  have ha_off : ∀ N, 0 < N → ∀ u v, u ≠ v → 0 < a N u v := fun N hN u v huv ↦ by
    dsimp only [a]; simp only [huv, ↓reduceIte]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 : t / (N : ℝ) ≤ (c₁ / 2) / (N : ℝ) := div_le_div_of_nonneg_right ht_c₁ hNpos.le
    have h2 : 0 < (c₁ / 2) / (N : ℝ) := div_pos (half_pos hc₁) hNpos
    linarith [hge N u v huv, show c₁ / (N : ℝ) - (c₁ / 2) / (N : ℝ) = (c₁ / 2) / (N : ℝ) by ring]
  have ha_row : ∀ N i, |∑ j : Fin N, a N i j - (1 - t)| ≤ (c₃ + t) / (N : ℝ) := fun N i ↦ by
    cases N with
    | zero => exact Fin.elim0 i
    | succ n =>
      have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hsum : ∑ j : Fin (n + 1), a (n + 1) i j =
          (∑ j : Fin (n + 1), s_prof (n + 1) i j) - t + t / ((n + 1 : ℕ) : ℝ) := by
        have hrew : ∀ j : Fin (n + 1), a (n + 1) i j =
            s_prof (n + 1) i j - (if j = i then 0 else t / ((n + 1 : ℕ) : ℝ)) := fun j ↦ by
          dsimp only [a]; by_cases h : i = j <;> simp [h, eq_comm]
        simp_rw [hrew, Finset.sum_sub_distrib]
        have hsub : ∑ j : Fin (n + 1), (if j = i then (0 : ℝ) else t / ((n + 1 : ℕ) : ℝ)) =
            t - t / ((n + 1 : ℕ) : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          have herase : ∑ j ∈ Finset.univ.erase i,
              (if j = i then (0 : ℝ) else t / ((n + 1 : ℕ) : ℝ)) =
              ∑ _j ∈ Finset.univ.erase i, (t / ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          field_simp [hNpos.ne']
          ring
        rw [hsub]; ring
      rw [hsum, show (∑ j : Fin (n + 1), s_prof (n + 1) i j) - t + t / ((n + 1 : ℕ) : ℝ) -
          (1 - t) = (∑ j : Fin (n + 1), s_prof (n + 1) i j - 1) + t / ((n + 1 : ℕ) : ℝ) by ring]
      calc |(∑ j : Fin (n + 1), s_prof (n + 1) i j - 1) + t / ((n + 1 : ℕ) : ℝ)|
          ≤ |∑ j : Fin (n + 1), s_prof (n + 1) i j - 1| + |t / ((n + 1 : ℕ) : ℝ)| :=
            abs_add_le _ _
        _ ≤ c₃ / ((n + 1 : ℕ) : ℝ) + t / ((n + 1 : ℕ) : ℝ) := by
            rw [abs_of_nonneg (div_nonneg ht0.le hNpos.le)]
            exact add_le_add (hrow (n + 1) i) le_rfl
        _ = (c₃ + t) / ((n + 1 : ℕ) : ℝ) := by ring
  exact exists_uniform_johansson_fredholm_good_event_of_profile ht0 ht1 hc₂
    (add_nonneg hc₃ ht0.le) hCD hδD a ha_sym ha_nn ha_max ha_off ha_row s hη

/-- Specialization of `exists_uniform_johansson_fredholm_good_event_of_profile` to the constant
scaled GUE profile `gueScaledProfile t`. -/
theorem exists_uniform_johansson_fredholm_good_event_gue
    {t C_D δ_D : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (hCD : 0 < C_D) (hδD : 0 < δ_D)
    (s : ℝ) {η_err : ℝ} (hη : 0 < η_err) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian),
        ‖D‖ ≤ t ^ 2 / 128 →
        (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤ C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
          C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) →
        ∃ G_good : Set (Fin N × Fin N → ℝ),
          MeasurableSet G_good ∧
          (gaussianMatrixMeasure N).real G_goodᶜ < η_err ∧
          ∀ g ∈ G_good,
            Function.Injective
              (((isHermitian_gaussianProfileMatrix (gueScaledProfile t N) g).add hD).eigenvalues) ∧
            |johanssonFredholmSum t
              (((isHermitian_gaussianProfileMatrix (gueScaledProfile t N) g).add hD).eigenvalues)
              (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s) - airyFredholmSeries s| < η_err :=
  exists_uniform_johansson_fredholm_good_event_of_profile ht0 ht1 (by linarith : 0 ≤ 1 - t)
    le_rfl hCD hδD (gueScaledProfile t) (gueScaledProfile_symm t)
    (gueScaledProfile_nonneg (by linarith)) (fun _ _ _ ↦ (gueScaledProfile_apply _ _ _ _).le)
    (fun _ hN _ _ _ ↦ by
      rw [gueScaledProfile_apply]
      exact div_pos (by linarith) (Nat.cast_pos.mpr hN))
    (abs_sum_gueScaledProfile_sub t) s hη

end UniformGoodEvent

end ProbabilityTheory
