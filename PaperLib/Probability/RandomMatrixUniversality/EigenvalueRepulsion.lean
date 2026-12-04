module

public import PaperLib.Probability.RandomMatrixUniversality.EigenvectorSmallBall

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Smooth Eigenvalue Cutoffs, 1-Gap Level Repulsion, and Resolvent `Q`-Functional Bounds

This module builds the level-repulsion and smooth-cutoff infrastructure needed for the
Tao--Vu four-moment eigenvalue comparison proof:

1. **Smooth cutoff** `smoothCutoff`: equals `1` on `(-∞, 1]`, equals `0` on `[2, ∞)`, lies in
   `[0, 1]`, is `C^∞`, and has uniformly bounded derivatives of all orders.
2. **Eigenvalue `Q`-functional** `eigenvalueQ` and collision-safe cutoff `eigenvalueQCutoff`:
   continuous and bounded in `[0, 1]` on the subtype of Hermitian matrices.
3. **Measurable unit eigenvector selector** via `Q_k(B) = (1 + (k + 1) (B - μ I)^2)⁻¹ → P_ker(B)`.
4. **1D Berry--Esseen small-ball bound** for linear combinations of independent sub-Gaussian
   entries, working uniformly for both real symmetric (`β = 1`) and complex Hermitian (`β = 2`)
   Wigner matrices.
5. **1-gap eigenvalue repulsion** `exists_eigenvalue_gap_repulsion` and **dyadic-shell `Q_α`
   high-probability bound** `exists_eigenvalueQ_prob`.

## Main declarations

* `smoothCutoff`, `smoothCutoff_eq_one`, `smoothCutoff_eq_zero`, `smoothCutoff_nonneg`,
  `smoothCutoff_le_one`, `contDiff_smoothCutoff`, `exists_norm_iteratedDeriv_smoothCutoff_le`.
* `eigenvalueQ`, `eigenvalueQ_nonneg`, `eigenvalueQCutoff`, `eigenvalueQCutoff_nonneg`,
  `eigenvalueQCutoff_le_one`, `eigenvalueQCutoff_eq_one_of_le`,
  `eigenvalueQCutoff_eq_zero_of_collision`, `eigenvalueQCutoff_eq_zero_of_ge`,
  `continuous_eigenvalueQCutoff`.
* `exists_eigenvalue_gap_repulsion`, `exists_eigenvalueQ_prob`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Smooth cutoff function -/

section SmoothCutoff

/-- Smooth decreasing cutoff function on `ℝ`: identically `1` on `(-∞, 1]`, identically `0` on
`[2, ∞)`, and smooth everywhere. -/
def smoothCutoff (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (x - 1)

/-- `smoothCutoff` equals `1` on `(-∞, 1]`. -/
theorem smoothCutoff_eq_one {x : ℝ} (hx : x ≤ 1) : smoothCutoff x = 1 := by
  simp [smoothCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0)]

/-- `smoothCutoff 1 = 1`. -/
@[simp]
theorem smoothCutoff_one : smoothCutoff 1 = 1 := smoothCutoff_eq_one le_rfl

/-- `smoothCutoff` equals `0` on `[2, ∞)`. -/
theorem smoothCutoff_eq_zero {x : ℝ} (hx : 2 ≤ x) : smoothCutoff x = 0 := by
  simp [smoothCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1)]

/-- `smoothCutoff 2 = 0`. -/
@[simp]
theorem smoothCutoff_two : smoothCutoff 2 = 0 := smoothCutoff_eq_zero le_rfl

/-- `smoothCutoff` is nonneg everywhere. -/
theorem smoothCutoff_nonneg (x : ℝ) : 0 ≤ smoothCutoff x := by
  simp only [smoothCutoff, sub_nonneg]
  exact Real.smoothTransition.le_one _

/-- `smoothCutoff` is at most `1` everywhere. -/
theorem smoothCutoff_le_one (x : ℝ) : smoothCutoff x ≤ 1 := by
  simp only [smoothCutoff, sub_le_self_iff]
  exact Real.smoothTransition.nonneg _

/-- `smoothCutoff` is infinitely differentiable. -/
theorem contDiff_smoothCutoff {n : ℕ∞} : ContDiff ℝ n smoothCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- Every iterated derivative of `smoothCutoff` is uniformly bounded on `ℝ`. -/
theorem exists_norm_iteratedDeriv_smoothCutoff_le (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, ‖iteratedDeriv d smoothCutoff x‖ ≤ C := by
  cases d with
  | zero =>
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (smoothCutoff_nonneg x)]
    exact smoothCutoff_le_one x
  | succ k =>
    have hcont : Continuous (iteratedDeriv (k + 1) smoothCutoff) :=
      (contDiff_smoothCutoff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv (k + 1) (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (1 : ℝ) 2) hcont.continuousOn
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
    by_cases h1 : x < 1
    · have hev : smoothCutoff =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds h1] with y hy
        exact smoothCutoff_eq_one hy.le
      rw [hev.iteratedDeriv_eq (k + 1), iteratedDeriv_const,
        ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · by_cases h2 : 2 < x
      · have hev : smoothCutoff =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h2] with y hy
          exact smoothCutoff_eq_zero hy.le
        rw [hev.iteratedDeriv_eq (k + 1), iteratedDeriv_const,
          ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), norm_zero]
        exact le_trans zero_le_one (le_max_right _ _)
      · exact (hM x ⟨not_lt.mp h1, not_lt.mp h2⟩).trans (le_max_left _ _)

end SmoothCutoff

/-! ### Eigenvalue `Q`-functional and collision-safe cutoff -/

section EigenvalueQ

/-- The inverse-squared-gap functional `Q_α(A) = m⁻² ∑_{β ≠ α} (λ_β(A) - λ_α(A))⁻²` controlling
analyticity radii and derivative sizes around the `α`-th ordered eigenvalue of a Hermitian matrix
`A`. -/
def eigenvalueQ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (α : Fin (Fintype.card (Fin m))) : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ *
    ∑ β ∈ Finset.univ.erase α, ((hA.eigenvalues₀ β - hA.eigenvalues₀ α) ^ 2)⁻¹

/-- Equation lemma for `eigenvalueQ` avoiding cross-file unfolding. -/
theorem eigenvalueQ_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (α : Fin (Fintype.card (Fin m))) :
    eigenvalueQ A hA α = ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ Finset.univ.erase α,
      ((hA.eigenvalues₀ β - hA.eigenvalues₀ α) ^ 2)⁻¹ := by
  unfold eigenvalueQ; rfl

/-- `eigenvalueQ` is always nonneg. -/
theorem eigenvalueQ_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (α : Fin (Fintype.card (Fin m))) : 0 ≤ eigenvalueQ A hA α :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Collision-safe smooth cutoff `χ(Q_α(A) / B)` vanishing identically whenever `λ_α(A)` has
multiplicity `> 1` or `Q_α(A) ≥ 2 B`. -/
def eigenvalueQCutoff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (α : Fin (Fintype.card (Fin m))) (B : ℝ) : ℝ :=
  if ∀ β : Fin (Fintype.card (Fin m)), β ≠ α → hA.eigenvalues₀ β ≠ hA.eigenvalues₀ α then
    smoothCutoff (eigenvalueQ A hA α / B)
  else 0

/-- Equation lemma for `eigenvalueQCutoff` when `λ_α(A)` is simple. -/
theorem eigenvalueQCutoff_eq_of_simple {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hA.eigenvalues₀ β ≠ hA.eigenvalues₀ α) (B : ℝ) :
    eigenvalueQCutoff A hA α B = smoothCutoff (eigenvalueQ A hA α / B) := by
  dsimp only [eigenvalueQCutoff]
  exact ite_eq_left hsimple

/-- `eigenvalueQCutoff` is nonneg. -/
theorem eigenvalueQCutoff_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (α : Fin (Fintype.card (Fin m))) (B : ℝ) : 0 ≤ eigenvalueQCutoff A hA α B := by
  unfold eigenvalueQCutoff
  split_ifs
  · exact smoothCutoff_nonneg _
  · exact le_rfl

/-- `eigenvalueQCutoff` is at most `1`. -/
theorem eigenvalueQCutoff_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (α : Fin (Fintype.card (Fin m))) (B : ℝ) : eigenvalueQCutoff A hA α B ≤ 1 := by
  unfold eigenvalueQCutoff
  split_ifs
  · exact smoothCutoff_le_one _
  · exact zero_le_one

/-- `eigenvalueQCutoff` equals `1` when `λ_α(A)` is simple and `Q_α(A) ≤ B` (`B > 0`). -/
theorem eigenvalueQCutoff_eq_one_of_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {B : ℝ} (hB : 0 < B)
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α → hA.eigenvalues₀ β ≠ hA.eigenvalues₀ α)
    (hQ : eigenvalueQ A hA α ≤ B) : eigenvalueQCutoff A hA α B = 1 := by
  rw [eigenvalueQCutoff_eq_of_simple hA hsimple]
  exact smoothCutoff_eq_one ((div_le_one hB).mpr hQ)

/-- `eigenvalueQCutoff` equals `0` whenever `λ_α(A)` collides with another eigenvalue. -/
theorem eigenvalueQCutoff_eq_zero_of_collision {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {α : Fin (Fintype.card (Fin m))} (B : ℝ)
    (hcol : ∃ β : Fin (Fintype.card (Fin m)), β ≠ α ∧ hA.eigenvalues₀ β = hA.eigenvalues₀ α) :
    eigenvalueQCutoff A hA α B = 0 := by
  unfold eigenvalueQCutoff
  refine ite_eq_right fun h ↦ ?_
  obtain ⟨β, hβα, hbeq⟩ := hcol
  exact absurd hbeq (h β hβα)

/-- `eigenvalueQCutoff` equals `0` whenever `2 * B ≤ eigenvalueQ A hA α` (`B > 0`). -/
theorem eigenvalueQCutoff_eq_zero_of_ge {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {α : Fin (Fintype.card (Fin m))} {B : ℝ} (hB : 0 < B)
    (hQ : 2 * B ≤ eigenvalueQ A hA α) : eigenvalueQCutoff A hA α B = 0 := by
  unfold eigenvalueQCutoff
  split_ifs
  · exact smoothCutoff_eq_zero ((le_div_iff₀ hB).mpr hQ)
  · rfl

/-- `eigenvalueQCutoff` is continuous on the subtype of Hermitian matrices for any `B > 0`. -/
theorem continuous_eigenvalueQCutoff {m : ℕ} (α : Fin (Fintype.card (Fin m))) {B : ℝ}
    (hB : 0 < B) :
    Continuous fun A : {A : Matrix (Fin m) (Fin m) ℂ // A.IsHermitian} ↦
      eigenvalueQCutoff A.1 A.2 α B := by
  rw [continuous_iff_continuousAt]
  intro A
  have heig (β : Fin (Fintype.card (Fin m))) :
      Continuous fun M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} ↦
        M.2.eigenvalues₀ β :=
    (continuous_apply β).comp (Matrix.continuous_eigenvalues₀ (n := Fin m) (𝕜 := ℂ))
  by_cases hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      A.2.eigenvalues₀ β ≠ A.2.eigenvalues₀ α
  · have hopen : ∀ᶠ M in 𝓝 A, ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
        M.2.eigenvalues₀ β ≠ M.2.eigenvalues₀ α := by
      have hfin : ∀ β ∈ Finset.univ.erase α,
          ∀ᶠ M in 𝓝 A, M.2.eigenvalues₀ β ≠ M.2.eigenvalues₀ α := fun β hβ ↦ by
        have hne_open : IsOpen
            {M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} |
              M.2.eigenvalues₀ β ≠ M.2.eigenvalues₀ α} :=
          (isClosed_eq (heig β) (heig α)).isOpen_compl
        exact hne_open.mem_nhds (hsimple β (Finset.ne_of_mem_erase hβ))
      filter_upwards [(Filter.eventually_all_finset (Finset.univ.erase α)).mpr hfin] with M hM β hβα
      exact hM β (Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ β⟩)
    have hcont_Q : ContinuousAt (fun M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} ↦
        smoothCutoff (eigenvalueQ M.1 M.2 α / B)) A := by
      refine (contDiff_smoothCutoff (n := 1)).continuous.continuousAt.comp ?_
      refine ContinuousAt.div_const ?_ B
      refine ContinuousAt.mul continuousAt_const ?_
      have hsum_cont : ∀ s : Finset (Fin (Fintype.card (Fin m))),
          (∀ β ∈ s, ContinuousAt (fun M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} ↦
            ((M.2.eigenvalues₀ β - M.2.eigenvalues₀ α) ^ 2)⁻¹) A) →
          ContinuousAt (fun M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} ↦
            ∑ β ∈ s, ((M.2.eigenvalues₀ β - M.2.eigenvalues₀ α) ^ 2)⁻¹) A := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; simp [continuousAt_const]
        | cons β s hβ ih =>
          intro h
          simp_rw [Finset.sum_cons]
          exact (h β (Finset.mem_cons_self β s)).add
            (ih fun γ hγ ↦ h γ (Finset.mem_cons_of_mem hγ))
      refine hsum_cont _ fun β hβ ↦ ?_
      have hne : (A.2.eigenvalues₀ β - A.2.eigenvalues₀ α) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (sub_ne_zero.mpr (hsimple β (Finset.ne_of_mem_erase hβ)))
      exact (((heig β).continuousAt.sub (heig α).continuousAt).pow 2).inv₀ hne
    refine hcont_Q.congr ?_
    filter_upwards [hopen] with M hM
    exact (eigenvalueQCutoff_eq_of_simple M.2 hM B).symm
  · push Not at hsimple
    obtain ⟨β, hβα, hbeq⟩ := hsimple
    have hm_pos : (0 : ℝ) < m := by
      have hpos : 0 < Fintype.card (Fin m) := Fin.pos α
      rw [Fintype.card_fin] at hpos
      exact_mod_cast hpos
    set δ : ℝ := ((m : ℝ) * Real.sqrt (3 * B))⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hnear : ∀ᶠ M in 𝓝 A, |M.2.eigenvalues₀ β - M.2.eigenvalues₀ α| < δ := by
      have hcont_diff : ContinuousAt
          (fun M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} ↦
            |M.2.eigenvalues₀ β - M.2.eigenvalues₀ α|) A :=
        continuous_abs.continuousAt.comp ((heig β).continuousAt.sub (heig α).continuousAt)
      have h0 : |A.2.eigenvalues₀ β - A.2.eigenvalues₀ α| < δ := by
        rw [hbeq, sub_self, abs_zero]; exact hδ_pos
      exact hcont_diff.eventually (Iio_mem_nhds h0)
    have hev0 : (fun M : {M : Matrix (Fin m) (Fin m) ℂ // M.IsHermitian} ↦
        eigenvalueQCutoff M.1 M.2 α B) =ᶠ[𝓝 A] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnear] with M hM
      by_cases hMs : ∀ γ : Fin (Fintype.card (Fin m)), γ ≠ α →
          M.2.eigenvalues₀ γ ≠ M.2.eigenvalues₀ α
      · refine eigenvalueQCutoff_eq_zero_of_ge M.2 hB ?_
        have hne : M.2.eigenvalues₀ β - M.2.eigenvalues₀ α ≠ 0 := sub_ne_zero.mpr (hMs β hβα)
        have hsq_pos : 0 < (M.2.eigenvalues₀ β - M.2.eigenvalues₀ α) ^ 2 := sq_pos_of_ne_zero hne
        have hsq_lt : (M.2.eigenvalues₀ β - M.2.eigenvalues₀ α) ^ 2 < δ ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (M.2.eigenvalues₀ β -
            M.2.eigenvalues₀ α)]) hM
        have hinv_gt : (δ ^ 2)⁻¹ < ((M.2.eigenvalues₀ β - M.2.eigenvalues₀ α) ^ 2)⁻¹ :=
          inv_strictAnti₀ hsq_pos hsq_lt
        have hterm : ((M.2.eigenvalues₀ β - M.2.eigenvalues₀ α) ^ 2)⁻¹ ≤
            ∑ γ ∈ Finset.univ.erase α, ((M.2.eigenvalues₀ γ - M.2.eigenvalues₀ α) ^ 2)⁻¹ :=
          Finset.single_le_sum (f := fun γ ↦ ((M.2.eigenvalues₀ γ - M.2.eigenvalues₀ α) ^ 2)⁻¹)
            (fun _ _ ↦ by positivity)
            (Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ β⟩)
        have hδsq : ((m : ℝ) ^ 2)⁻¹ * (δ ^ 2)⁻¹ = 3 * B := by
          dsimp only [δ]
          rw [inv_pow, inv_inv, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * B),
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne'), one_mul]
        have hQ_gt : 3 * B < eigenvalueQ M.1 M.2 α := by
          rw [eigenvalueQ, ← hδsq]
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hinv_gt (by positivity))
            (mul_le_mul_of_nonneg_left hterm (by positivity))
        linarith
      · exact eigenvalueQCutoff_eq_zero_of_collision M.2 B (by push Not at hMs; exact hMs)
    exact continuousAt_const.congr hev0.symm

end EigenvalueQ

/-! ### Minor rescaling, 1-gap repulsion, and `Q_α` high-probability bound -/

section Repulsion

private lemma isSubgaussianWignerMatrix_minor_rescaled {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0} {c_v : ℝ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : IsSubgaussianWignerMatrix A P K c_v)
    (a : Fin (n + 1)) :
    let s : ℝ := Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ))
    let K' : ℝ≥0 := ⟨(((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (K : ℝ), by positivity⟩
    IsSubgaussianWignerMatrix
      (fun ω ↦ (s : ℂ) • (A ω).submatrix a.succAbove a.succAbove) P K' c_v := by
  intro s K'
  have hA_def := (isSubgaussianWignerMatrix_def A P K c_v).mp hA
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs_sq : s ^ 2 = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rw [isSubgaussianWignerMatrix_def]
  refine ⟨fun ω ↦ ?_, fun i j ↦ ?_, ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i ↦ ?_⟩
  · have hsub : ((A ω).submatrix a.succAbove a.succAbove).IsHermitian :=
      (hA_def.1 ω).submatrix a.succAbove
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, show star ((A ω).submatrix a.succAbove a.succAbove j i) =
      (A ω).submatrix a.succAbove a.succAbove i j from hsub.apply i j]
  · exact (hA_def.2.1 (a.succAbove i) (a.succAbove j)).const_mul (s : ℂ)
  · let emb : {ij : Fin n × Fin n // ij.1 ≤ ij.2} →
        {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≤ ij.2} := fun p ↦
      ⟨(a.succAbove p.1.1, a.succAbove p.1.2), a.succAbove_le_succAbove_iff.mpr p.2⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ h
      simp only [emb, Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (a.succAbove_right_injective h.1)
        (a.succAbove_right_injective h.2))
    exact (hA_def.2.2.1.precomp hemb_inj).comp (fun _ z ↦ (s : ℂ) * z)
      fun _ ↦ measurable_const.mul measurable_id
  · have hlt : a.succAbove i < a.succAbove j := a.succAbove_lt_succAbove_iff.mpr hij
    have hmul_meas : Measurable (fun x : ℝ ↦ s * x) := measurable_const.mul measurable_id
    have h1 := (hA_def.2.2.2.1 (a.succAbove i) (a.succAbove j) hlt).comp hmul_meas hmul_meas
    simpa only [Function.comp_def, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] using h1
  · have hle : a.succAbove i ≤ a.succAbove j := a.succAbove_le_succAbove_iff.mpr hij
    have h1 := (hA_def.2.2.2.2.1 (a.succAbove i) (a.succAbove j) hle).const_mul s
    have hK'_eq : (⟨s ^ 2, sq_nonneg s⟩ * K : ℝ≥0) = K' := by
      ext
      change s ^ 2 * (K : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (K : ℝ)
      rw [hs_sq]
    rw [hK'_eq] at h1
    simpa only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h1
  · have hle : a.succAbove i ≤ a.succAbove j := a.succAbove_le_succAbove_iff.mpr hij
    have h1 := (hA_def.2.2.2.2.2.1 (a.succAbove i) (a.succAbove j) hle).const_mul s
    have hK'_eq : (⟨s ^ 2, sq_nonneg s⟩ * K : ℝ≥0) = K' := by
      ext
      change s ^ 2 * (K : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (K : ℝ)
      rw [hs_sq]
    rw [hK'_eq] at h1
    simpa only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using h1
  · have hterm (j : Fin n) :
        |∫ ω, ‖((s : ℂ) • (A ω).submatrix a.succAbove a.succAbove) i j‖ ^ 2 ∂P - (n : ℝ)⁻¹| =
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
            |∫ ω, ‖A ω (a.succAbove i) (a.succAbove j)‖ ^ 2 ∂P - ((n + 1 : ℕ) : ℝ)⁻¹| := by
      have hnorm (ω : Ω) : ‖((s : ℂ) • (A ω).submatrix a.succAbove a.succAbove) i j‖ ^ 2 =
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ‖A ω (a.succAbove i) (a.succAbove j)‖ ^ 2 := by
        simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg hs_nn, hs_sq]
      simp_rw [hnorm, integral_const_mul]
      have hratio : (n : ℝ)⁻¹ = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp [hn_pos.ne', hm_pos.ne']
      rw [hratio, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.univ.erase i,
          |∫ ω, ‖A ω (a.succAbove i) (a.succAbove j)‖ ^ 2 ∂P - ((n + 1 : ℕ) : ℝ)⁻¹| ≤
        ∑ l ∈ Finset.univ.erase (a.succAbove i),
          |∫ ω, ‖A ω (a.succAbove i) l‖ ^ 2 ∂P - ((n + 1 : ℕ) : ℝ)⁻¹| := by
      have hinj : Set.InjOn a.succAbove (Finset.univ.erase i : Set (Fin n)) :=
        fun _ _ _ _ h ↦ a.succAbove_right_injective h
      rw [← Finset.sum_image (f := fun l ↦
        |∫ ω, ‖A ω (a.succAbove i) l‖ ^ 2 ∂P - ((n + 1 : ℕ) : ℝ)⁻¹|) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr
        ⟨fun heq ↦ (Finset.ne_of_mem_erase hj) (a.succAbove_right_injective heq),
            Finset.mem_univ _⟩
    calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i,
            |∫ ω, ‖A ω (a.succAbove i) (a.succAbove j)‖ ^ 2 ∂P - ((n + 1 : ℕ) : ℝ)⁻¹|
        ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (c_v / ((n + 1 : ℕ) : ℝ)) := by
            gcongr; exact hsum_le.trans (hA_def.2.2.2.2.2.2 (a.succAbove i))
      _ = c_v / (n : ℝ) := by field_simp [hm_pos.ne']

private lemma abs_eigenvalues₀_le_norm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin m))) :
    |hA.eigenvalues₀ i| ≤ ‖A‖ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have h1 : ‖hA.eigenvalues (e i)‖ ≤ ‖hA.eigenvalues‖ := norm_le_pi_norm _ _
  rw [← hA.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
  simpa [Matrix.IsHermitian.eigenvalues, e] using h1

private lemma measureReal_le_of_sum_indicator_ge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} {S T : ι → Set Ω}
    {c : ℝ} (hc : 0 < c)
    (hcount : ∀ ω ∈ E, c ≤ ∑ a : ι,
      (Set.indicator (S a) (fun _ ↦ (1 : ℝ)) ω + Set.indicator (T a) (fun _ ↦ (1 : ℝ)) ω)) :
    P.real E ≤ c⁻¹ * ∑ a : ι, (P.real (S a) + P.real (T a)) := by
  classical
  let M_a (a : ι) : Set Ω := toMeasurable P (S a)
  let N_a (a : ι) : Set Ω := toMeasurable P (T a)
  let g (a : ι) (ω : Ω) : ℝ≥0∞ :=
    Set.indicator (M_a a) (1 : Ω → ℝ≥0∞) ω + Set.indicator (N_a a) (1 : Ω → ℝ≥0∞) ω
  have hg_meas (a : ι) : Measurable (g a) :=
    (measurable_const.indicator (measurableSet_toMeasurable P _)).add
      (measurable_const.indicator (measurableSet_toMeasurable P _))
  let f : Ω → ℝ≥0∞ := fun ω ↦ ∑ a : ι, g a ω
  have hf_meas : Measurable f := Finset.measurable_sum _ fun a _ ↦ hg_meas a
  have hsub_ge : E ⊆ {ω | ENNReal.ofReal c ≤ f ω} := by
    intro ω hω
    simp only [mem_ofPred_eq]
    have hreal_hull : c ≤ ∑ a : ι,
        (Set.indicator (M_a a) (fun _ ↦ (1 : ℝ)) ω + Set.indicator (N_a a) (fun _ ↦ (1 : ℝ)) ω) :=
      (hcount ω hω).trans (Finset.sum_le_sum fun a _ ↦ add_le_add
        (Set.indicator_le_indicator_of_subset (subset_toMeasurable P _) (fun _ ↦ zero_le_one) ω)
        (Set.indicator_le_indicator_of_subset (subset_toMeasurable P _) (fun _ ↦ zero_le_one) ω))
    have hofReal : ENNReal.ofReal (∑ a : ι,
        (Set.indicator (M_a a) (fun _ ↦ (1 : ℝ)) ω +
          Set.indicator (N_a a) (fun _ ↦ (1 : ℝ)) ω)) = f ω := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ add_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
      congr 1
      · by_cases h : ω ∈ M_a a <;> simp [h]
      · by_cases h : ω ∈ N_a a <;> simp [h]
    rw [← hofReal]
    exact ENNReal.ofReal_le_ofReal hreal_hull
  have hlint_sum : ∀ s : Finset ι, ∫⁻ ω, ∑ a ∈ s, g a ω ∂P = ∑ a ∈ s, ∫⁻ ω, g a ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hg_meas a), ih]
  have hlint_eq : ∫⁻ ω, f ω ∂P = ∑ a : ι, (P (S a) + P (T a)) := by
    dsimp only [f]
    rw [hlint_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [g, M_a, N_a]
    rw [lintegral_add_left (measurable_one.indicator (measurableSet_toMeasurable P _)),
      lintegral_indicator_one (measurableSet_toMeasurable P _),
      lintegral_indicator_one (measurableSet_toMeasurable P _),
      measure_toMeasurable, measure_toMeasurable]
  have hle_enn : ENNReal.ofReal c * P E ≤ ∑ a : ι, (P (S a) + P (T a)) := by
    calc ENNReal.ofReal c * P E
        ≤ ENNReal.ofReal c * P {ω | ENNReal.ofReal c ≤ f ω} :=
          mul_le_mul_right (measure_mono hsub_ge) _
      _ ≤ ∫⁻ ω, f ω ∂P := mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable (ENNReal.ofReal c)
      _ = ∑ a : ι, (P (S a) + P (T a)) := hlint_eq
  have hfin_rhs : ∑ a : ι, (P (S a) + P (T a)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have htoReal := ENNReal.toReal_mono hfin_rhs hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)]
    at htoReal
  have hrhs_eq : ∑ a : ι, (P (S a) + P (T a)).toReal = ∑ a : ι, (P.real (S a) + P.real (T a)) :=
    Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  rw [hrhs_eq] at htoReal
  have hmul := mul_le_mul_of_nonneg_left htoReal (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

private lemma rpow_ge_const_of_pos {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C ≤ (m : ℝ) ^ α := by
  let M : ℕ := Nat.ceil ((max C 1) ^ α⁻¹) + 1
  refine ⟨M, fun m hm ↦ ?_⟩
  have hm_ge : (max C 1) ^ α⁻¹ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_add_right _ 1) hm))
  have h1 := Real.rpow_le_rpow (by positivity) hm_ge hα.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h1
  exact (le_max_left C 1).trans h1

/-- **1-gap eigenvalue repulsion**: for any `0 < δ ≤ 1/4`, `0 < ε ≤ δ/120`, and `c_v`, there exist
`m₀` and `C > 0` such that for every `m ≥ m₀` and every sub-Gaussian Wigner matrix `A` on `Fin m`
with `K ≤ m^(-1 + 3ε)` and off-diagonal variances `≥ (2m)⁻¹`, every adjacent eigenvalue gap
`λ_{i₀}(A) - λ_{i₁}(A)` is at most `m^(-1 - δ)` with probability at most `C * m^(-δ/2)`. -/
theorem exists_eigenvalue_gap_repulsion {δ ε c_v : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hε : 0 < ε) (hε_le : ε ≤ δ / 120) :
    ∃ m₀ : ℕ, ∃ C > (0 : ℝ), ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {K : ℝ≥0} {A : Ω → Matrix (Fin m) (Fin m) ℂ},
        (K : ℝ) ≤ (m : ℝ) ^ (-1 + 3 * ε) →
        (hA : IsSubgaussianWignerMatrix A P K c_v) →
        (∀ i j : Fin m, i ≠ j → (2 * (m : ℝ))⁻¹ ≤ ∫ ω, ‖A ω i j‖ ^ 2 ∂P) →
        ∀ i₀ i₁ : Fin (Fintype.card (Fin m)), i₁.val = i₀.val + 1 →
          P.real {ω | (((isSubgaussianWignerMatrix_def A P K c_v).mp hA).1 ω).eigenvalues₀ i₀ -
            (((isSubgaussianWignerMatrix_def A P K c_v).mp hA).1 ω).eigenvalues₀ i₁ ≤
              (m : ℝ) ^ (-1 - δ)} ≤ C * (m : ℝ) ^ (-δ / 2) := by
  have hε_100 : ε ≤ 1 / 100 := by linarith
  have h2ε_100 : 2 * ε ≤ 1 / 100 := by linarith
  obtain ⟨m₁, hm₁⟩ := PaperLib.ProbabilityTheory.exists_localResolventBound_prob
    (ε := ε) (c_v := c_v) (D := 2) hε hε_100
  obtain ⟨m₂, hm₂⟩ := PaperLib.ProbabilityTheory.exists_localResolventBound_prob
    (ε := 2 * ε) (c_v := c_v) (D := 2) (by linarith) h2ε_100
  refine ⟨max 4 (max m₁ (m₂ + 1)), 20000000, by norm_num, fun m hm Ω _ P _ K A hK_le hA hvar_lo
    i₀ i₁ hi₁ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn4 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hm_ge1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hA_def := (isSubgaussianWignerMatrix_def A P K c_v).mp hA
  set M : ℝ := 12 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε) + 4
  set M' : ℝ := 12 * (n : ℝ) ^ (4 * ε) + 4
  set s : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-1 - δ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hm_pos _
  set sc : ℝ := Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ))
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  set D' : ℝ := 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε)
  have hD'_pos : 0 < D' := by positivity
  let i' : Fin (Fintype.card (Fin n)) := ⟨i₀.val, by
    have h1 : i₁.val < n + 1 := by simpa using i₁.isLt
    exact lt_of_lt_of_eq (by omega : i₀.val < n) (Fintype.card_fin n).symm⟩
  let E_gap : Set Ω := {ω | (hA_def.1 ω).eigenvalues₀ i₀ - (hA_def.1 ω).eigenvalues₀ i₁ ≤ s}
  let GoodA : Set Ω := {ω | HasLocalResolventBound (A ω) ε M (((n + 1 : ℕ) : ℝ) ^ (-4 * ε)) ∧
    ‖A ω‖ ≤ 12 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε)}
  let B_a (a : Fin (n + 1)) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
    (sc : ℂ) • (A ω).submatrix a.succAbove a.succAbove
  let GoodMin (a : Fin (n + 1)) : Set Ω :=
    {ω | HasLocalResolventBound (B_a a ω) (2 * ε) M' ((n : ℝ) ^ (-8 * ε)) ∧
      ‖B_a a ω‖ ≤ 12 * (n : ℝ) ^ (4 * ε)}
  let v_of (B : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
    if hB : B.IsHermitian then measurableEigenvector i' ⟨B, hB⟩ else 0
  let F_min : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {B | B.IsHermitian ∧ ∀ k : Fin n, ‖v_of B k‖ ≤ D'}
  let Hit (a : Fin (n + 1)) : Set Ω :=
    {ω | (A ω).submatrix a.succAbove a.succAbove ∈ F_min ∧
      ‖star (v_of ((A ω).submatrix a.succAbove a.succAbove)) ⬝ᵥ
        fun k : Fin n ↦ A ω (a.succAbove k) a‖ ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * s}
  -- Step 1: Failure probability of GoodA
  have hbadA : P.real GoodAᶜ ≤ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have h1 := hm₁ (n + 1) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm) hK_le hA
    exact h1
  -- Step 2: Failure probability of GoodMin a
  have hbadMin (a : Fin (n + 1)) : P.real (GoodMin a)ᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
    let K' : ℝ≥0 := ⟨(((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (K : ℝ), by positivity⟩
    have hBa : IsSubgaussianWignerMatrix (B_a a) P K' c_v :=
      isSubgaussianWignerMatrix_minor_rescaled (by omega) hA a
    have hK'_le : (K' : ℝ) ≤ (n : ℝ) ^ (-1 + 3 * (2 * ε)) := by
      have hm_le_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
      have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      calc (K' : ℝ)
          = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (K : ℝ) := rfl
        _ ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-1 + 3 * ε) := by gcongr
        _ = (n : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 + 3 * ε)) := by ring
        _ = (n : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (3 * ε) := by
            congr 1
            conv_lhs => lhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
            rw [← Real.rpow_add hm_pos]; congr 1; ring
        _ ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)) ^ (3 * ε) := by
            gcongr
        _ = (n : ℝ)⁻¹ * (2 ^ (3 * ε) * (n : ℝ) ^ (3 * ε)) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) ^ (3 * ε) * (n : ℝ) ^ (3 * ε)) := by
            gcongr
        _ = (n : ℝ) ^ (-1 + 3 * (2 * ε)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 1; ring
    have h1 := hm₂ n (by omega) hK'_le hBa
    change P.real {ω | ¬ (HasLocalResolventBound (B_a a ω) (2 * ε) M' ((n : ℝ) ^ (-8 * ε)) ∧
      ‖B_a a ω‖ ≤ 12 * (n : ℝ) ^ (4 * ε))} ≤ (n : ℝ) ^ (-2 : ℝ)
    simpa only [M', show 2 * (2 * ε) = 4 * ε by ring,
      show -4 * (2 * ε) = -8 * ε by ring] using h1
  -- Step 3: On GoodMin a, the unscaled minor lies in F_min
  have hGoodMin_sub (a : Fin (n + 1)) : GoodMin a ⊆
      {ω | (A ω).submatrix a.succAbove a.succAbove ∈ F_min} := by
    intro ω hω
    obtain ⟨hloc, hnorm⟩ := hω
    have hsub_herm : ((A ω).submatrix a.succAbove a.succAbove).IsHermitian :=
      (hA_def.1 ω).submatrix a.succAbove
    refine ⟨hsub_herm, fun k ↦ ?_⟩
    have hspec := measurableEigenvector_spec i' ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩
    have hv_def : v_of ((A ω).submatrix a.succAbove a.succAbove) =
        measurableEigenvector i' ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩ := by
      simp [v_of, hsub_herm]
    rw [hv_def]
    set μ := hsub_herm.eigenvalues₀ i'
    have hBa_eig : B_a a ω *ᵥ (WithLp.toLp 2 (measurableEigenvector i'
        ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩)).ofLp =
        ((sc * μ : ℝ) : ℂ) • (WithLp.toLp 2 (measurableEigenvector i'
          ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩)).ofLp := by
      change ((sc : ℂ) • (A ω).submatrix a.succAbove a.succAbove) *ᵥ _ = _
      rw [Matrix.smul_mulVec, hspec.2, smul_smul, Complex.ofReal_mul]
    have hμ_le : |sc * μ| ≤ M' := by
      have h1 : |μ| ≤ ‖(A ω).submatrix a.succAbove a.succAbove‖ :=
        abs_eigenvalues₀_le_norm hsub_herm i'
      have hnorm_sc : ‖B_a a ω‖ = sc * ‖(A ω).submatrix a.succAbove a.succAbove‖ := by
        change ‖(sc : ℂ) • (A ω).submatrix a.succAbove a.succAbove‖ = _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
      rw [abs_mul, abs_of_pos hsc_pos]
      have h2 : sc * |μ| ≤ ‖B_a a ω‖ := by
        rw [hnorm_sc]; exact mul_le_mul_of_nonneg_left h1 hsc_pos.le
      dsimp only [M']; linarith
    have hΛ_le1 : (n : ℝ) ^ (-8 * ε) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
    have hη_le2 : (n : ℝ) ^ (-1 + 30 * (2 * ε)) ≤ 2 :=
      ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans_eq (Real.rpow_zero _)).trans
        (by norm_num)
    have hdeloc := hloc.norm_eigenvector_apply_le (by omega) hΛ_le1 hη_le2 hspec.1 hμ_le hBa_eig k
    refine hdeloc.trans ?_
    have hratio : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hpow_le : (n : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε) ≤
        2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε) := by
      have hexp_neg : -(1 : ℝ) / 2 + 30 * ε ≤ 0 := by linarith
      have h1 : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε) ≥
          (2 * (n : ℝ)) ^ (-(1 : ℝ) / 2 + 30 * ε) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hratio hexp_neg
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at h1
      have h2ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε) := by
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      nlinarith [Real.rpow_pos_of_pos hn_pos (-(1 : ℝ) / 2 + 30 * ε)]
    have heq30 : -(1 : ℝ) / 2 + 15 * (2 * ε) = -(1 : ℝ) / 2 + 30 * ε := by ring
    rw [heq30]
    dsimp only [D']
    linarith
  -- Step 4: Small-ball probability bound on Hit a via independence of minor and column
  have hHit_prob (a : Fin (n + 1)) : P.real (Hit a) ≤
      12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) +
        5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε) := by
    have hF_meas : MeasurableSet F_min := by
      have hHerm : MeasurableSet {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian} := by
        have heq : {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian} =
            ⋂ p, ⋂ q, {B | star (B q p) = B p q} := by
          ext B; simp only [mem_ofPred_eq, mem_iInter]
          exact ⟨fun h p q ↦ h.apply p q, fun h ↦ by ext p q; exact h p q⟩
        rw [heq]
        refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦
          measurableSet_eq_fun (continuous_star.measurable.comp
            ((measurable_pi_apply p).comp (measurable_pi_apply q)))
            ((measurable_pi_apply q).comp (measurable_pi_apply p))
      have hv_meas : Measurable v_of := by
        intro S hS
        have himg : MeasurableSet
            (Subtype.val '' ((measurableEigenvector i') ⁻¹' S) ∩
              {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian}) :=
          ((MeasurableEmbedding.subtype_coe hHerm).measurableSet_image.mpr
            ((measurable_measurableEigenvector i') hS)).inter hHerm
        by_cases h0 : (0 : Fin n → ℂ) ∈ S
        · have hpre : v_of ⁻¹' S =
              ((Subtype.val '' ((measurableEigenvector i') ⁻¹' S)) ∩
                {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian}) ∪
              {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian}ᶜ := by
            ext B
            simp only [mem_preimage, mem_union, mem_inter_iff, mem_image, mem_ofPred_eq,
              mem_compl_iff]
            by_cases hB : B.IsHermitian
            · simp [v_of, hB]
            · simp [v_of, hB, h0]
          rw [hpre]
          exact himg.union hHerm.compl
        · have hpre : v_of ⁻¹' S =
              ((Subtype.val '' ((measurableEigenvector i') ⁻¹' S)) ∩
                {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian}) := by
            ext B
            simp only [mem_preimage, mem_inter_iff, mem_image, mem_ofPred_eq]
            by_cases hB : B.IsHermitian
            · simp [v_of, hB]
            · simp [v_of, hB, h0]
          rw [hpre]
          exact himg
      have hBnd : MeasurableSet {B : Matrix (Fin n) (Fin n) ℂ | ∀ k : Fin n, ‖v_of B k‖ ≤ D'} := by
        have heq : {B : Matrix (Fin n) (Fin n) ℂ | ∀ k : Fin n, ‖v_of B k‖ ≤ D'} =
            ⋂ k : Fin n, {B | ‖v_of B k‖ ≤ D'} := by ext B; simp
        rw [heq]
        refine MeasurableSet.iInter fun k ↦
          measurableSet_le (continuous_norm.measurable.comp ((measurable_pi_apply k).comp hv_meas))
            measurable_const
      exact hHerm.inter hBnd
    have hMin_meas : Measurable (fun ω ↦ (A ω).submatrix a.succAbove a.succAbove) :=
      Matrix.measurable_iff.mpr fun p q ↦ hA_def.2.1 (a.succAbove p) (a.succAbove q)
    have hCol_meas : Measurable (fun ω (k : Fin n) ↦ A ω (a.succAbove k) a) :=
      measurable_pi_iff.mpr fun k ↦ hA_def.2.1 (a.succAbove k) a
    -- Transfer `indepFun_minor_col` from `{b // b ≠ a}` to `Fin n` via `a.succAbove`
    have hind_mc : IndepFun (fun ω ↦ (A ω).submatrix a.succAbove a.succAbove)
        (fun ω (k : Fin n) ↦ A ω (a.succAbove k) a) P := by
      let f₁ : Matrix {b : Fin (n + 1) // b ≠ a} {b : Fin (n + 1) // b ≠ a} ℂ →
          Matrix (Fin n) (Fin n) ℂ :=
        fun M p q ↦ M ⟨a.succAbove p, a.succAbove_ne p⟩ ⟨a.succAbove q, a.succAbove_ne q⟩
      let f₂ : ({b : Fin (n + 1) // b ≠ a} → ℂ) → (Fin n → ℂ) :=
        fun col k ↦ col ⟨a.succAbove k, a.succAbove_ne k⟩
      have hf₁ : Measurable f₁ := Matrix.measurable_iff.mpr fun p q ↦
        (measurable_pi_apply _).comp (measurable_pi_apply _)
      have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
      exact (hA.indepFun_minor_col a).comp hf₁ hf₂
    have hS_meas : MeasurableSet {p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) |
        ‖star (v_of p.1) ⬝ᵥ p.2‖ ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * s} := by
      have hv_meas : Measurable v_of := by
        intro S hS
        have hHerm : MeasurableSet {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian} := by
          have heq : {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian} =
              ⋂ p, ⋂ q, {B | star (B q p) = B p q} := by
            ext B; simp only [mem_ofPred_eq, mem_iInter]
            exact ⟨fun h p q ↦ h.apply p q, fun h ↦ by ext p q; exact h p q⟩
          rw [heq]
          refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦
            measurableSet_eq_fun (continuous_star.measurable.comp
              ((measurable_pi_apply p).comp (measurable_pi_apply q)))
              ((measurable_pi_apply q).comp (measurable_pi_apply p))
        have himg : MeasurableSet (Subtype.val '' ((measurableEigenvector i') ⁻¹' S)) :=
          (MeasurableEmbedding.subtype_coe hHerm).measurableSet_image.mpr
            ((measurable_measurableEigenvector i') hS)
        by_cases h0 : (0 : Fin n → ℂ) ∈ S
        · have hpre : v_of ⁻¹' S =
              (Subtype.val '' ((measurableEigenvector i') ⁻¹' S)) ∪
                {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian}ᶜ := by
            ext B
            simp only [mem_preimage, mem_union, mem_image, mem_ofPred_eq, mem_compl_iff]
            by_cases hB : B.IsHermitian
            · simp [v_of, hB]
            · simp [v_of, hB, h0]
          rw [hpre]
          exact himg.union hHerm.compl
        · have hpre : v_of ⁻¹' S = Subtype.val '' ((measurableEigenvector i') ⁻¹' S) := by
            ext B
            simp only [mem_preimage, mem_image]
            by_cases hB : B.IsHermitian
            · simp [v_of, hB]
            · simp [v_of, hB, h0]
          rw [hpre]
          exact himg
      have hdot : Measurable (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) ↦
          star (v_of p.1) ⬝ᵥ p.2) := by
        change Measurable (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) ↦
          ∑ k : Fin n, star (v_of p.1 k) * p.2 k)
        refine Finset.measurable_sum _ fun k _ ↦ ?_
        have h1 : Measurable (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) ↦
            star (v_of p.1 k)) :=
          continuous_star.measurable.comp
            ((measurable_pi_apply k).comp (hv_meas.comp measurable_fst))
        exact h1.mul ((measurable_pi_apply k).comp measurable_snd)
      exact measurableSet_le (continuous_norm.measurable.comp hdot) measurable_const
    refine indepFun_measureReal_and_le hMin_meas hCol_meas hind_mc hS_meas hF_meas
      (by positivity) fun B hB ↦ ?_
    obtain ⟨hB_herm, hv_bnd⟩ := hB
    have hspec := measurableEigenvector_spec i' ⟨B, hB_herm⟩
    have hv_norm1 : ∑ k : Fin n, ‖v_of B k‖ ^ 2 = 1 := by
      have h1 : ‖WithLp.toLp 2 (v_of B)‖ ^ 2 = 1 := by
        rw [show v_of B = measurableEigenvector i' ⟨B, hB_herm⟩ by simp [v_of, hB_herm], hspec.1,
          one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    have hcol_ind : iIndepFun (fun k : Fin n ↦ fun ω ↦ A ω (a.succAbove k) a) P := by
      let emb : Fin n → {b : Fin (n + 1) // b ≠ a} := fun k ↦ ⟨a.succAbove k, a.succAbove_ne k⟩
      have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦
        a.succAbove_right_injective (congrArg Subtype.val h)
      exact (hA.col_iIndepFun a).precomp hemb_inj
    have hcol_re_im (k : Fin n) :
        IndepFun (fun ω ↦ (A ω (a.succAbove k) a).re) (fun ω ↦ (A ω (a.succAbove k) a).im) P :=
      hA.col_indepFun_re_im a ⟨a.succAbove k, a.succAbove_ne k⟩
    have hbe := measureReal_norm_dotProduct_le_of_subgaussian
      (X := fun (k : Fin n) ω ↦ A ω (a.succAbove k) a)
      (fun k ↦ hA_def.2.1 (a.succAbove k) a) hcol_ind hcol_re_im
      (fun k ↦ hA.entry_hasSubgaussianMGF_re (a.succAbove k) a)
      (fun k ↦ hA.entry_hasSubgaussianMGF_im (a.succAbove k) a)
      (c_lo := (2 * ((n + 1 : ℕ) : ℝ))⁻¹) (by positivity)
      (fun k ↦ hvar_lo (a.succAbove k) a (a.succAbove_ne k))
      hv_norm1 hv_bnd (t := Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * s) (by positivity)
    refine hbe.trans ?_
    have hterm1 : 3 * (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) * s) /
        Real.sqrt ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ / 2) ≤ 12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
      have hden : Real.sqrt ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ / 2) =
          (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, Real.sqrt_inv,
          show (2 * ((n + 1 : ℕ) : ℝ)) * 2 = 2 ^ 2 * ((n + 1 : ℕ) : ℝ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hnum : Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) =
          Real.sqrt 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
      rw [hden, div_inv_eq_mul, hnum]
      have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hm_pos.le
      have hms : ((n + 1 : ℕ) : ℝ) * s = ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
        dsimp only [s]
        conv_lhs => lhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc 3 * (Real.sqrt 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) * s) *
            (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))
          = 6 * Real.sqrt 2 * ((Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) * s) :=
              by ring
        _ = 6 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ (-δ) := by rw [hsq, hms]
        _ ≤ 12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
            gcongr; linarith
    have hterm2 : 54 * ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ / 2) ^ (-(3 / 2 : ℝ)) *
        (48 * (K : ℝ) ^ (3 / 2 : ℝ) * D') ≤
        5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε) := by
      have hbase : ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ / 2) ^ (-(3 / 2 : ℝ)) =
          8 * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← mul_inv,
          show 2 * ((n + 1 : ℕ) : ℝ) * 2 = 4 * ((n + 1 : ℕ) : ℝ) by ring,
          Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
          Real.mul_rpow (by norm_num) hm_pos.le]
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hK32 : (K : ℝ) ^ (3 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2 + 9 / 2 * ε) := by
        calc (K : ℝ) ^ (3 / 2 : ℝ)
            ≤ (((n + 1 : ℕ) : ℝ) ^ (-1 + 3 * ε)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow K.coe_nonneg hK_le (by norm_num)
          _ = ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2 + 9 / 2 * ε) := by
              rw [← Real.rpow_mul hm_pos.le]; congr 1; ring
      rw [hbase]
      calc 54 * (8 * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * (48 * (K : ℝ) ^ (3 / 2 : ℝ) * D')
          ≤ 54 * (8 * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
              (48 * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2 + 9 / 2 * ε) * D') := by gcongr
        _ = 432 * 48 * 4 * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
              ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2 + 9 / 2 * ε) *
              ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 30 * ε)) := by dsimp only [D']; ring
        _ = 432 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 69 / 2 * ε) := by
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 2; ring
        _ ≤ 5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε) := by
            have h1 : (432 : ℝ) ≤ 5184 * Real.sqrt 2 := by
              nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
            have h2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 69 / 2 * ε) ≤
                ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε) :=
              Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
            exact mul_le_mul (by gcongr) h2 (by positivity) (by positivity)
    linarith
  -- Step 5: Deterministic Markov counting on E_gap ∩ GoodA
  have hcount (ω : Ω) (hω : ω ∈ E_gap ∩ GoodA) :
      ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 8 ≤
        ∑ a : Fin (n + 1), (Set.indicator (GoodMin a)ᶜ (fun _ ↦ (1 : ℝ)) ω +
          Set.indicator (Hit a) (fun _ ↦ (1 : ℝ)) ω) := by
    obtain ⟨hgap, hloc, hnorm⟩ := hω
    set u : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 (measurableEigenvector i₀ ⟨A ω, hA_def.1 ω⟩)
    have hu_spec := measurableEigenvector_spec i₀ ⟨A ω, hA_def.1 ω⟩
    have hΛ_le1 : ((n + 1 : ℕ) : ℝ) ^ (-4 * ε) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
    have hη_le2 : ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) ≤ 2 :=
      ((Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)).trans
        (by norm_num)
    have hlam0_le : |(hA_def.1 ω).eigenvalues₀ i₀| ≤ M := by
      have h1 := abs_eigenvalues₀_le_norm (hA_def.1 ω) i₀
      dsimp only [M]; linarith
    have hu_deloc (a : Fin (n + 1)) :
        ‖u.ofLp a‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε) :=
      hloc.norm_eigenvector_apply_le (by omega) hΛ_le1 hη_le2 hu_spec.1 hlam0_le hu_spec.2 a
    let Sbig : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun a ↦ (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ≤ ‖u.ofLp a‖ ^ 2
    have hSbig_card : ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 8 ≤ (Sbig.card : ℝ) := by
      have h1 : (1 : ℝ) = ∑ a : Fin (n + 1), ‖u.ofLp a‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, hu_spec.1, one_pow]
      have hsplit : ∑ a : Fin (n + 1), ‖u.ofLp a‖ ^ 2 =
          ∑ a ∈ Sbig, ‖u.ofLp a‖ ^ 2 + ∑ a ∈ Finset.univ \ Sbig, ‖u.ofLp a‖ ^ 2 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hsmall : ∑ a ∈ Finset.univ \ Sbig, ‖u.ofLp a‖ ^ 2 ≤ 1 / 2 := by
        calc ∑ a ∈ Finset.univ \ Sbig, ‖u.ofLp a‖ ^ 2
            ≤ ∑ _a ∈ Finset.univ \ Sbig, (2 * ((n + 1 : ℕ) : ℝ))⁻¹ :=
              Finset.sum_le_sum fun a ha ↦ by
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Sbig, Finset.mem_filter,
                  not_le] at ha
                exact ha.le
          _ ≤ ∑ _a : Fin (n + 1), (2 * ((n + 1 : ℕ) : ℝ))⁻¹ :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
          _ = 1 / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_pos.ne']
      have hbig : ∑ a ∈ Sbig, ‖u.ofLp a‖ ^ 2 ≤
          (Sbig.card : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε)) := by
        calc ∑ a ∈ Sbig, ‖u.ofLp a‖ ^ 2
            ≤ ∑ _a ∈ Sbig, (2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) ^ 2 :=
              Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu_deloc a) 2
          _ = (Sbig.card : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_pow,
                ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
                show (-(1 : ℝ) / 2 + 15 * ε) * ((2 : ℕ) : ℝ) = -1 + 30 * ε by push_cast; ring]
              norm_num
      have hhalf : (1 / 2 : ℝ) ≤ (Sbig.card : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hhalf
        (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 4)
      have hcancel : 4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) *
          (((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 4) = 1 := by
        have hpow : ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) = 1 := by
          rw [← Real.rpow_add hm_pos, show (-1 + 30 * ε) + (1 - 30 * ε) = 0 by ring, Real.rpow_zero]
        linarith
      have hmul2 : ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 8 ≤
          (Sbig.card : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) *
            (((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 4)) := by
        linarith [hmul, show (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 4) =
            ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 8 by ring,
          show (Sbig.card : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε)) *
              (((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 4) =
            (Sbig.card : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) *
              (((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 4)) by ring]
      rw [hcancel, mul_one] at hmul2
      exact hmul2
    -- Every a ∈ Sbig belongs to (GoodMin a)ᶜ ∪ Hit a
    have hmem_Sbig (a : Fin (n + 1)) (ha : a ∈ Sbig) :
        (1 : ℝ) ≤ Set.indicator (GoodMin a)ᶜ (fun _ ↦ (1 : ℝ)) ω +
          Set.indicator (Hit a) (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hgm : ω ∈ GoodMin a
      · have hhit : ω ∈ Hit a := by
          refine ⟨hGoodMin_sub a hgm, ?_⟩
          have hsub_herm := (hA_def.1 ω).submatrix a.succAbove
          have hv_def : v_of ((A ω).submatrix a.succAbove a.succAbove) =
              measurableEigenvector i' ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩ := by
            simp [v_of, hsub_herm]
          rw [hv_def]
          have hv_spec := measurableEigenvector_spec i'
            ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩
          have hprod := norm_eigenvector_mul_norm_dotProduct_le (hA_def.1 ω) a hu_spec.1 hu_spec.2
            (v := WithLp.toLp 2 (measurableEigenvector i'
              ⟨(A ω).submatrix a.succAbove a.succAbove, hsub_herm⟩)) hv_spec.1 hv_spec.2
          -- Cauchy interlacing: λ_{i₁}(A) ≤ λ_{i'}(minor) ≤ λ_{i₀}(A)
          have hint_hi : hsub_herm.eigenvalues₀ i' ≤ (hA_def.1 ω).eigenvalues₀ i₀ := by
            have h1 := (hA_def.1 ω).eigenvalues₀_submatrix_le a.succAboveEmb i'
            exact h1.trans_eq (congrArg (hA_def.1 ω).eigenvalues₀ (Fin.ext rfl))
          have hint_lo : (hA_def.1 ω).eigenvalues₀ i₁ ≤ hsub_herm.eigenvalues₀ i' := by
            have h1 := (hA_def.1 ω).eigenvalues₀_le_eigenvalues₀_submatrix a.succAboveEmb i'
            exact (congrArg (hA_def.1 ω).eigenvalues₀
              (Fin.ext (by simp [i', hi₁, Fintype.card_fin]))).trans_le h1
          have hdiff_le : |(hA_def.1 ω).eigenvalues₀ i₀ - hsub_herm.eigenvalues₀ i'| ≤ s := by
            rw [abs_of_nonneg (by linarith)]
            simp only [E_gap, mem_ofPred_eq] at hgap
            linarith
          have hu_ge : (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)))⁻¹ ≤ ‖u.ofLp a‖ := by
            have hsq : (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ≤ ‖u.ofLp a‖ ^ 2 := (Finset.mem_filter.mp ha).2
            have h1 := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)] at h1
          have hmul_le : (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)))⁻¹ *
              ‖star (measurableEigenvector i' ⟨(A ω).submatrix a.succAbove a.succAbove,
                hsub_herm⟩) ⬝ᵥ fun k ↦ A ω (a.succAbove k) a‖ ≤ s :=
            (mul_le_mul_of_nonneg_right hu_ge (norm_nonneg _)).trans (hprod.trans hdiff_le)
          have h2 := mul_le_mul_of_nonneg_left hmul_le
            (Real.sqrt_nonneg (2 * ((n + 1 : ℕ) : ℝ)))
          rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul] at h2
        rw [Set.indicator_of_mem hhit]
        linarith [Set.indicator_nonneg (s := (GoodMin a)ᶜ) (f := fun _ ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) ω]
      · rw [Set.indicator_of_mem hgm]
        linarith [Set.indicator_nonneg (s := Hit a) (f := fun _ ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) ω]
    calc ((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 8
        ≤ (Sbig.card : ℝ) := hSbig_card
      _ = ∑ _a ∈ Sbig, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ a ∈ Sbig, (Set.indicator (GoodMin a)ᶜ (fun _ ↦ (1 : ℝ)) ω +
            Set.indicator (Hit a) (fun _ ↦ (1 : ℝ)) ω) := Finset.sum_le_sum hmem_Sbig
      _ ≤ ∑ a : Fin (n + 1), (Set.indicator (GoodMin a)ᶜ (fun _ ↦ (1 : ℝ)) ω +
            Set.indicator (Hit a) (fun _ ↦ (1 : ℝ)) ω) :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦
            add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  -- Step 6: Integrate Markov inequality via ENNReal lintegral using measurable hulls
  have hmarkov : P.real (E_gap ∩ GoodA) ≤
      8 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) *
        ∑ a : Fin (n + 1), (P.real (GoodMin a)ᶜ + P.real (Hit a)) := by
    have h1 := measureReal_le_of_sum_indicator_ge (P := P) (E := E_gap ∩ GoodA)
      (S := fun a ↦ (GoodMin a)ᶜ) (T := Hit) (by positivity) hcount
    have hinv : (((n + 1 : ℕ) : ℝ) ^ (1 - 30 * ε) / 8)⁻¹ =
        8 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) := by
      rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
      congr 2; ring
    rwa [hinv] at h1
  -- Step 7: Combine all bounds into C * m^(-δ/2)
  have hsub_union : E_gap ⊆ GoodAᶜ ∪ (E_gap ∩ GoodA) := fun ω hω ↦ by
    by_cases hg : ω ∈ GoodA
    · exact Or.inr ⟨hω, hg⟩
    · exact Or.inl hg
  have hn2_le : (n : ℝ) ^ (-2 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have hratio : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≥ (2 * (n : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hratio (by norm_num)
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at h1
    have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]; norm_num
    rw [h2] at h1; linarith
  have hsum_bound : ∑ a : Fin (n + 1), (P.real (GoodMin a)ᶜ + P.real (Hit a)) ≤
      ((n + 1 : ℕ) : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) +
        12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) +
        5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) := by
    calc ∑ a : Fin (n + 1), (P.real (GoodMin a)ᶜ + P.real (Hit a))
        ≤ ∑ _a : Fin (n + 1), (4 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) +
            12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) +
            5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          linarith [hbadMin a, hn2_le, hHit_prob a]
      _ = ((n + 1 : ℕ) : ℝ) * _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hprod_simp : 8 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 30 * ε) * ((n + 1 : ℕ) : ℝ) =
      8 * ((n + 1 : ℕ) : ℝ) ^ (30 * ε) := by
    rw [mul_assoc]
    congr 1
    conv_lhs => rhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have h1_le : ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have h2_le : ((n + 1 : ℕ) : ℝ) ^ (30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by
    rw [← Real.rpow_add hm_pos]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have h3_le : ((n + 1 : ℕ) : ℝ) ^ (30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (-δ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by
    rw [← Real.rpow_add hm_pos]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have h4_le : ((n + 1 : ℕ) : ℝ) ^ (30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by
    rw [← Real.rpow_add hm_pos]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    exact (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by linarith)
  have hmarkov2 : P.real (E_gap ∩ GoodA) ≤
      8 * ((n + 1 : ℕ) : ℝ) ^ (30 * ε) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) +
        12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) +
        5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) := by
    have hstep := hmarkov.trans (mul_le_mul_of_nonneg_left hsum_bound (by positivity))
    rw [← mul_assoc, hprod_simp] at hstep
    exact hstep
  have hmarkov3 : P.real (E_gap ∩ GoodA) ≤ 19999999 * ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by
    have hcoeff : 5184 * Real.sqrt 2 * 48 * 4 ≤ 2000000 := by linarith
    have hterm4 : 8 * ((n + 1 : ℕ) : ℝ) ^ (30 * ε) *
        (5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) ≤
        16000000 * ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by
      calc 8 * ((n + 1 : ℕ) : ℝ) ^ (30 * ε) *
            (5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε))
          = (8 * (5184 * Real.sqrt 2 * 48 * 4)) *
              (((n + 1 : ℕ) : ℝ) ^ (30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) := by
            ring
        _ ≤ (8 * 2000000) * ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) :=
            mul_le_mul (by linarith) h4_le (by positivity) (by positivity)
        _ = 16000000 * ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by norm_num
    have hexpand : 8 * ((n + 1 : ℕ) : ℝ) ^ (30 * ε) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) +
          12 * ((n + 1 : ℕ) : ℝ) ^ (-δ) +
          5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) =
        32 * (((n + 1 : ℕ) : ℝ) ^ (30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) +
        96 * (((n + 1 : ℕ) : ℝ) ^ (30 * ε) * ((n + 1 : ℕ) : ℝ) ^ (-δ)) +
        8 * ((n + 1 : ℕ) : ℝ) ^ (30 * ε) *
          (5184 * Real.sqrt 2 * 48 * 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 + 35 * ε)) := by
      ring
    linarith [hmarkov2, hexpand, h2_le, h3_le, hterm4,
      Real.rpow_pos_of_pos hm_pos (-δ / 2)]
  calc P.real E_gap
      ≤ P.real (GoodAᶜ ∪ (E_gap ∩ GoodA)) := measureReal_mono hsub_union
    _ ≤ P.real GoodAᶜ + P.real (E_gap ∩ GoodA) := measureReal_union_le _ _
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) + 19999999 * ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by
        linarith [hbadA, hmarkov3]
    _ ≤ 20000000 * ((n + 1 : ℕ) : ℝ) ^ (-δ / 2) := by linarith

/-- **High-probability bound on `eigenvalueQ` and eigenvalue simplicity**: for any `0 < δ ≤ 1/4`,
`0 < ε ≤ δ/120`, and `c_v`, there exist `m₀` and `C > 0` such that for every `m ≥ m₀`, every
sub-Gaussian Wigner matrix `A` on `Fin m` with `K ≤ m^(-1 + 3ε)` and off-diagonal variances
`≥ (2m)⁻¹`, and every eigenvalue index `α`, the event that `λ_α(A)` collides with another
eigenvalue or `Q_α(A) > m^(3δ)` has probability at most `C * m^(-δ/2)`. -/
theorem exists_eigenvalueQ_prob {δ ε c_v : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hε : 0 < ε) (hε_le : ε ≤ δ / 120) :
    ∃ m₀ : ℕ, ∃ C > (0 : ℝ), ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {K : ℝ≥0} {A : Ω → Matrix (Fin m) (Fin m) ℂ},
        (K : ℝ) ≤ (m : ℝ) ^ (-1 + 3 * ε) →
        (hA : IsSubgaussianWignerMatrix A P K c_v) →
        (∀ i j : Fin m, i ≠ j → (2 * (m : ℝ))⁻¹ ≤ ∫ ω, ‖A ω i j‖ ^ 2 ∂P) →
        ∀ α : Fin (Fintype.card (Fin m)),
          P.real {ω |
            (∃ β : Fin (Fintype.card (Fin m)), β ≠ α ∧
              (((isSubgaussianWignerMatrix_def A P K c_v).mp hA).1 ω).eigenvalues₀ β =
                (((isSubgaussianWignerMatrix_def A P K c_v).mp hA).1 ω).eigenvalues₀ α) ∨
            (m : ℝ) ^ (3 * δ) <
              eigenvalueQ (A ω) (((isSubgaussianWignerMatrix_def A P K c_v).mp hA).1 ω) α} ≤
            C * (m : ℝ) ^ (-δ / 2) := by
  have hε_100 : ε ≤ 1 / 100 := by linarith
  obtain ⟨m₁, hm₁⟩ := PaperLib.ProbabilityTheory.exists_localResolventBound_prob
    (ε := ε) (c_v := c_v) (D := 2) hε hε_100
  obtain ⟨m₂, C_rep, hC_rep, hm₂⟩ := exists_eigenvalue_gap_repulsion hδ hδ_le hε hε_le (c_v := c_v)
  obtain ⟨m₃, hm₃⟩ := rpow_ge_const_of_pos (α := δ / 2) (by linarith) 20
  refine ⟨max 4 (max m₁ (max m₂ m₃)), 2 * C_rep + 1, by linarith,
    fun m hm Ω _ P _ K A hK_le hA hvar_lo α ↦ ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h20_le : (20 : ℝ) ≤ (m : ℝ) ^ (δ / 2) :=
    hm₃ m (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hm)
  have hA_def := (isSubgaussianWignerMatrix_def A P K c_v).mp hA
  set M : ℝ := 12 * (m : ℝ) ^ (2 * ε) + 4
  set η₀ : ℝ := (m : ℝ) ^ (-1 + 30 * ε)
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hm_pos _
  let BadLoc : Set Ω := {ω | ¬ (HasLocalResolventBound (A ω) ε M ((m : ℝ) ^ (-4 * ε)) ∧
    ‖A ω‖ ≤ 12 * (m : ℝ) ^ (2 * ε))}
  let BadLeft : Set Ω := if h : 0 < α.val then
      {ω | (hA_def.1 ω).eigenvalues₀ ⟨α.val - 1, by omega⟩ -
        (hA_def.1 ω).eigenvalues₀ α ≤ (m : ℝ) ^ (-1 - δ)}
    else ∅
  let BadRight : Set Ω := if h : α.val + 1 < Fintype.card (Fin m) then
      {ω | (hA_def.1 ω).eigenvalues₀ α -
        (hA_def.1 ω).eigenvalues₀ ⟨α.val + 1, h⟩ ≤ (m : ℝ) ^ (-1 - δ)}
    else ∅
  have hBadLoc : P.real BadLoc ≤ (m : ℝ) ^ (-δ / 2) := by
    have h1 := hm₁ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm) hK_le hA
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith))
  have hBadLeft : P.real BadLeft ≤ C_rep * (m : ℝ) ^ (-δ / 2) := by
    dsimp only [BadLeft]
    split_ifs with h
    · exact hm₂ m (le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hm) hK_le hA hvar_lo
        ⟨α.val - 1, by omega⟩ α (by dsimp; omega)
    · rw [measureReal_empty]; positivity
  have hBadRight : P.real BadRight ≤ C_rep * (m : ℝ) ^ (-δ / 2) := by
    dsimp only [BadRight]
    split_ifs with h
    · exact hm₂ m (le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hm) hK_le hA hvar_lo
        α ⟨α.val + 1, h⟩ rfl
    · rw [measureReal_empty]; positivity
  -- Good local law + both neighbor gaps > m^(-1-δ) ⇒ no collision and Q ≤ m^(3δ)
  have hsub : {ω | (∃ β : Fin (Fintype.card (Fin m)), β ≠ α ∧
        (hA_def.1 ω).eigenvalues₀ β = (hA_def.1 ω).eigenvalues₀ α) ∨
        (m : ℝ) ^ (3 * δ) < eigenvalueQ (A ω) (hA_def.1 ω) α} ⊆
      BadLoc ∪ BadLeft ∪ BadRight := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hloc_not, hleft_not⟩, hright_not⟩ := hnot
    simp only [BadLoc, mem_ofPred_eq, not_not] at hloc_not
    obtain ⟨hloc, hnorm⟩ := hloc_not
    -- Lower bound on |λ_β - λ_α| for all β ≠ α
    have hgap_all (β : Fin (Fintype.card (Fin m))) (hβα : β ≠ α) :
        (m : ℝ) ^ (-1 - δ) < |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hβα) with hlt | hgt
      · have hα_pos : 0 < α.val := by omega
        have hL : (m : ℝ) ^ (-1 - δ) <
            (hA_def.1 ω).eigenvalues₀ ⟨α.val - 1, by omega⟩ - (hA_def.1 ω).eigenvalues₀ α := by
          simp only [BadLeft, hα_pos, ↓reduceDIte, mem_ofPred_eq, not_le] at hleft_not
          exact hleft_not
        have hanti : (hA_def.1 ω).eigenvalues₀ ⟨α.val - 1, by omega⟩ ≤
            (hA_def.1 ω).eigenvalues₀ β :=
          (hA_def.1 ω).eigenvalues₀_antitone (show β ≤ ⟨α.val - 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))
        have hpos_diff : 0 < (hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α := by
          linarith [Real.rpow_pos_of_pos hm_pos (-1 - δ)]
        rw [abs_of_pos hpos_diff]; linarith
      · have hα_lt : α.val + 1 < Fintype.card (Fin m) := by omega
        have hR : (m : ℝ) ^ (-1 - δ) <
            (hA_def.1 ω).eigenvalues₀ α - (hA_def.1 ω).eigenvalues₀ ⟨α.val + 1, hα_lt⟩ := by
          simp only [BadRight, hα_lt, ↓reduceDIte, mem_ofPred_eq, not_le] at hright_not
          exact hright_not
        have hanti : (hA_def.1 ω).eigenvalues₀ β ≤
            (hA_def.1 ω).eigenvalues₀ ⟨α.val + 1, hα_lt⟩ :=
          (hA_def.1 ω).eigenvalues₀_antitone (show ⟨α.val + 1, hα_lt⟩ ≤ β by
            exact Fin.mk_le_mk.mpr (by omega))
        have hneg_diff : (hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α < 0 := by
          linarith [Real.rpow_pos_of_pos hm_pos (-1 - δ)]
        rw [abs_of_neg hneg_diff]; linarith
    rcases hω with ⟨β, hβα, hbeq⟩ | hQ_gt
    · have h1 := hgap_all β hβα
      rw [hbeq, sub_self, abs_zero] at h1
      linarith [Real.rpow_pos_of_pos hm_pos (-1 - δ)]
    · -- Bound eigenvalueQ by splitting into near (≤ η₀) and far (> η₀) dyadic shells
      have hΛ_le1 : (m : ℝ) ^ (-4 * ε) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
      have hnorm_M2 : ‖A ω‖ ≤ M - 2 := by dsimp only [M]; linarith
      let S_near := (Finset.univ.erase α).filter fun β ↦
        |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤ η₀
      let S_far := (Finset.univ.erase α).filter fun β ↦
        η₀ < |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α|
      have hsplit : ∑ β ∈ Finset.univ.erase α,
            (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ =
          ∑ β ∈ S_near, (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ +
          ∑ β ∈ S_far, (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase α)
          (fun β ↦ |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤ η₀)]
        congr 1
        refine Finset.sum_congr (by ext β; simp [S_far, not_le]) fun _ _ ↦ rfl
      -- Near sum bound: ≤ 4 * m^(2 + 2δ + 30ε)
      have hnear_le : ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ S_near,
            (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤
          4 * (m : ℝ) ^ (2 * δ + 30 * ε) := by
        have hcard : (S_near.card : ℝ) ≤ 4 * (m : ℝ) * η₀ := by
          have hsub_s : S_near ⊆ Finset.univ.filter fun β ↦
              |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤ η₀ :=
            Finset.filter_subset_filter _ (Finset.erase_subset _ _)
          have h1 : (S_near.card : ℝ) ≤ ((Finset.univ.filter fun β ↦
              |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤ η₀).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_s
          exact h1.trans (hloc.card_eigenvalues₀_mem_Icc_le (by omega) hΛ_le1 hnorm_M2
            ((hA_def.1 ω).eigenvalues₀ α) le_rfl)
        have hterm (β : Fin (Fintype.card (Fin m))) (hβ : β ∈ S_near) :
            (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤
              (m : ℝ) ^ (2 + 2 * δ) := by
          have hβα : β ≠ α := Finset.ne_of_mem_erase (Finset.mem_filter.mp hβ).1
          have hgt := hgap_all β hβα
          have hsq : ((m : ℝ) ^ (-1 - δ)) ^ 2 ≤
              ((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2 := by
            conv_rhs => rw [← sq_abs]
            exact pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le _) hgt.le 2
          have hinv := inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hm_pos _) 2) hsq
          refine hinv.trans_eq ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_neg hm_pos.le]
          congr 1; push_cast; ring
        calc ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ S_near,
              (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹
            ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ _β ∈ S_near, (m : ℝ) ^ (2 + 2 * δ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = ((m : ℝ) ^ 2)⁻¹ * ((S_near.card : ℝ) * (m : ℝ) ^ (2 + 2 * δ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((m : ℝ) ^ 2)⁻¹ * ((4 * (m : ℝ) * η₀) * (m : ℝ) ^ (2 + 2 * δ)) := by gcongr
          _ = 4 * (m : ℝ) ^ (2 * δ + 30 * ε) := by
              dsimp only [η₀]
              calc ((m : ℝ) ^ 2)⁻¹ * ((4 * (m : ℝ) * (m : ℝ) ^ (-1 + 30 * ε)) *
                    (m : ℝ) ^ (2 + 2 * δ))
                  = 4 * ((m : ℝ) ^ (-2 : ℝ) * (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-1 + 30 * ε) *
                      (m : ℝ) ^ (2 + 2 * δ)) := by
                    rw [show ((m : ℝ) ^ 2)⁻¹ = (m : ℝ) ^ (-2 : ℝ) by
                      rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hm_pos.le]; norm_num,
                      Real.rpow_one]
                    ring
                _ = 4 * (m : ℝ) ^ (2 * δ + 30 * ε) := by
                    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
                    congr 2; ring
      -- Far sum bound via dyadic shells: ≤ 16
      have hfar_le : ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ S_far,
            (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤ 16 := by
        let J : ℕ := 2 * m + 10
        let shell (j : ℕ) : Finset (Fin (Fintype.card (Fin m))) :=
          Finset.univ.filter fun β ↦
            (2 : ℝ) ^ j * η₀ < |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ∧
            |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤ (2 : ℝ) ^ (j + 1) * η₀
        have heig_le (β : Fin (Fintype.card (Fin m))) :
            |(hA_def.1 ω).eigenvalues₀ β| ≤ 12 * (m : ℝ) ^ (2 * ε) :=
          (abs_eigenvalues₀_le_norm (hA_def.1 ω) β).trans hnorm
        have htop : 24 * (m : ℝ) ^ (2 * ε) ≤ (2 : ℝ) ^ J * η₀ := by
          have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
          have h2J : 1024 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ J := by
            have hpow : (2 : ℝ) ^ J = 1024 * ((2 : ℝ) ^ m) ^ 2 := by
              dsimp only [J]
              rw [pow_add, show 2 * m = m * 2 by ring, pow_mul]
              norm_num; ring
            rw [hpow]
            gcongr
          have hη_ge : (m : ℝ)⁻¹ ≤ η₀ := by
            dsimp only [η₀]; rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
          have h2ε_le : (m : ℝ) ^ (2 * ε) ≤ (m : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_one _)
          calc 24 * (m : ℝ) ^ (2 * ε) ≤ 24 * (m : ℝ) := by gcongr
            _ ≤ 1024 * (m : ℝ) := by linarith
            _ = (1024 * (m : ℝ) ^ 2) * (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
            _ ≤ (2 : ℝ) ^ J * η₀ := mul_le_mul h2J hη_ge (by positivity) (by positivity)
        have hcover : S_far ⊆ (Finset.range J).biUnion shell := by
          intro β hβ
          have hgt : η₀ < |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| :=
            (Finset.mem_filter.mp hβ).2
          have hle : |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤
              (2 : ℝ) ^ J * η₀ := by
            have htri : |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤
                |(hA_def.1 ω).eigenvalues₀ β| + |(hA_def.1 ω).eigenvalues₀ α| := abs_sub _ _
            linarith [heig_le β, heig_le α, htop]
          suffices hex : ∀ K : ℕ, ∀ x : ℝ, η₀ < x → x ≤ (2 : ℝ) ^ K * η₀ →
              ∃ j < K, (2 : ℝ) ^ j * η₀ < x ∧ x ≤ (2 : ℝ) ^ (j + 1) * η₀ by
            obtain ⟨j, hj, hlo, hhi⟩ := hex J _ hgt hle
            exact Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩⟩
          intro K
          induction K with
          | zero => intro x h1 h2; simp at h2; linarith
          | succ K ih =>
            intro x h1 h2
            by_cases hmid : x ≤ (2 : ℝ) ^ K * η₀
            · obtain ⟨j, hj, hlo, hhi⟩ := ih x h1 hmid
              exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
            · exact ⟨K, Nat.lt_succ_self K, not_le.mp hmid, h2⟩
        have hshell_le (j : ℕ) : ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ shell j,
              (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤
            8 * ((m : ℝ) * η₀)⁻¹ * ((2 : ℝ)⁻¹) ^ j := by
          have hcard : ((shell j).card : ℝ) ≤ 4 * (m : ℝ) * ((2 : ℝ) ^ (j + 1) * η₀) := by
            have hsub_s : shell j ⊆ Finset.univ.filter fun β ↦
                |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤
                  (2 : ℝ) ^ (j + 1) * η₀ :=
              fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2.2⟩
            have h1 : ((shell j).card : ℝ) ≤ ((Finset.univ.filter fun β ↦
                |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| ≤
                  (2 : ℝ) ^ (j + 1) * η₀).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub_s
            have hr_ge : η₀ ≤ (2 : ℝ) ^ (j + 1) * η₀ :=
              le_mul_of_one_le_left hη₀_pos.le (one_le_pow₀ (by norm_num))
            exact h1.trans (hloc.card_eigenvalues₀_mem_Icc_le (by omega) hΛ_le1 hnorm_M2
              ((hA_def.1 ω).eigenvalues₀ α) hr_ge)
          have hterm (β : Fin (Fintype.card (Fin m))) (hβ : β ∈ shell j) :
              (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤
                (((2 : ℝ) ^ j * η₀) ^ 2)⁻¹ := by
            have hlo : (2 : ℝ) ^ j * η₀ <
                |(hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α| :=
              (Finset.mem_filter.mp hβ).2.1
            have hsq : ((2 : ℝ) ^ j * η₀) ^ 2 ≤
                ((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2 := by
              conv_rhs => rw [← sq_abs]
              exact pow_le_pow_left₀ (by positivity) hlo.le 2
            exact inv_anti₀ (by positivity) hsq
          calc ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ shell j,
                (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹
              ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ _β ∈ shell j, (((2 : ℝ) ^ j * η₀) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
            _ = ((m : ℝ) ^ 2)⁻¹ * (((shell j).card : ℝ) * (((2 : ℝ) ^ j * η₀) ^ 2)⁻¹) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((m : ℝ) ^ 2)⁻¹ *
                  ((4 * (m : ℝ) * ((2 : ℝ) ^ (j + 1) * η₀)) * (((2 : ℝ) ^ j * η₀) ^ 2)⁻¹) := by
                gcongr
            _ = 8 * ((m : ℝ) * η₀)⁻¹ * ((2 : ℝ)⁻¹) ^ j := by
                rw [pow_succ, inv_pow]
                have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
                field_simp [hm_pos.ne', hη₀_pos.ne', h2j]
                ring
        have hsum_biUnion : ∑ β ∈ S_far,
              (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤
            ∑ j ∈ Finset.range J, ∑ β ∈ shell j,
              (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)).trans ?_
          have hbi : ∀ s : Finset ℕ,
              ∑ β ∈ s.biUnion shell,
                (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ ≤
              ∑ j ∈ s, ∑ β ∈ shell j,
                (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hj]
              exact ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq
                Finset.sum_union_inter).trans (add_le_add le_rfl ih)
          exact hbi (Finset.range J)
        have hgeom : ∑ j ∈ Finset.range J, ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ J := by positivity
          have heq : (((2 : ℝ)⁻¹) ^ J - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - ((2 : ℝ)⁻¹) ^ J) := by
            ring
          linarith
        have hmη_ge1 : 1 ≤ (m : ℝ) * η₀ := by
          dsimp only [η₀]
          conv_rhs => lhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_pos, show (1 : ℝ) + (-1 + 30 * ε) = 30 * ε by ring]
          exact (Real.rpow_zero (m : ℝ)).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith))
        calc ((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ S_far,
              (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹
            ≤ ∑ j ∈ Finset.range J, (((m : ℝ) ^ 2)⁻¹ * ∑ β ∈ shell j,
                (((hA_def.1 ω).eigenvalues₀ β - (hA_def.1 ω).eigenvalues₀ α) ^ 2)⁻¹) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left hsum_biUnion (by positivity)
          _ ≤ ∑ j ∈ Finset.range J, (8 * ((m : ℝ) * η₀)⁻¹ * ((2 : ℝ)⁻¹) ^ j) :=
              Finset.sum_le_sum fun j _ ↦ hshell_le j
          _ = 8 * ((m : ℝ) * η₀)⁻¹ * ∑ j ∈ Finset.range J, ((2 : ℝ)⁻¹) ^ j := by
              rw [← Finset.mul_sum]
          _ ≤ 8 * 1 * 2 := by
              have hinv1 : ((m : ℝ) * η₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmη_ge1
              exact mul_le_mul (by linarith) hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (by norm_num)
          _ = 16 := by norm_num
      have hQ_le : eigenvalueQ (A ω) (hA_def.1 ω) α ≤ (m : ℝ) ^ (3 * δ) := by
        rw [eigenvalueQ, hsplit, mul_add]
        have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 * δ + 30 * ε) :=
          (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith))
        have h20 : 20 * (m : ℝ) ^ (2 * δ + 30 * ε) ≤ (m : ℝ) ^ (3 * δ) := by
          calc 20 * (m : ℝ) ^ (2 * δ + 30 * ε)
              ≤ (m : ℝ) ^ (δ / 2) * (m : ℝ) ^ (2 * δ + 30 * ε) := by gcongr
            _ = (m : ℝ) ^ (δ / 2 + (2 * δ + 30 * ε)) := (Real.rpow_add hm_pos _ _).symm
            _ ≤ (m : ℝ) ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        linarith
      linarith
  calc P.real {ω | (∃ β : Fin (Fintype.card (Fin m)), β ≠ α ∧
            (hA_def.1 ω).eigenvalues₀ β = (hA_def.1 ω).eigenvalues₀ α) ∨
          (m : ℝ) ^ (3 * δ) < eigenvalueQ (A ω) (hA_def.1 ω) α}
      ≤ P.real (BadLoc ∪ BadLeft ∪ BadRight) := measureReal_mono hsub
    _ ≤ P.real (BadLoc ∪ BadLeft) + P.real BadRight := measureReal_union_le _ _
    _ ≤ P.real BadLoc + P.real BadLeft + P.real BadRight := by
        linarith [measureReal_union_le (μ := P) BadLoc BadLeft]
    _ ≤ (2 * C_rep + 1) * (m : ℝ) ^ (-δ / 2) := by linarith [hBadLoc, hBadLeft, hBadRight]

end Repulsion

end ProbabilityTheory

