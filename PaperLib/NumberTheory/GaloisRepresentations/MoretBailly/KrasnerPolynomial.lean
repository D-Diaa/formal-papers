module

public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Krasner's Lemma, Ultrametric Monic Perturbation, and Totally Split Stability

This module develops quantitative nonarchimedean polynomial perturbation theory over ultrametric
normed fields, connecting coefficient-space ultrametric geometry to Galois root containment and
the openness of the totally split separable monic locus.

## Main declarations

* `NumberTheory.GaloisRepresentations.KrasnerPolynomial.maxCoeffDist`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.maxCoeffDist_triangle`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.norm_aeval_sub_le_maxCoeffDist`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.norm_eval_sub_eval_sub_le`: ultrametric
  coefficient distance, strong triangle inequality, evaluation perturbation bound, and closed-ball
  Lipschitz estimate.
* `NumberTheory.GaloisRepresentations.KrasnerPolynomial.isKrasner_of_completeSpace_general`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.exists_pos_conjRoot_sep`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.krasner_adjoin_le`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.krasner_adjoin_eq_of_natDegree_le`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.krasner_adjoin_eq_complete`: quantitative
  Krasner containment `K⟮α⟯ ≤ K⟮β⟯`, degree divisibility, field equality `K⟮α⟯ = K⟮β⟯`, and
  `Module.finrank` coincidence across arbitrary normed field extensions.
* `NumberTheory.GaloisRepresentations.KrasnerPolynomial.monicSplitProd`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.existsUnique_root_in_closedBall`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.totallySplit_perturbation`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.exists_pos_radius_totallySplit`:
  linear-factor product constructor, local ball unique root persistence, global complete linear
  splitting, and openness of the separable totally split monic locus.
* `NumberTheory.GaloisRepresentations.KrasnerPolynomial.padicThreePerturbedQuad`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.padicFivePerturbedQuad`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.padicThree_ramified_krasner_witness`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.padicFive_ramified_krasner_witness`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.inseparablePerturbThree`,
  `NumberTheory.GaloisRepresentations.KrasnerPolynomial.inseparablePerturbThree_no_root`:
  concrete `ℚ_[3]` and `ℚ_[5]` witnesses and proved repeated-root sharpness counterexample.

## References

* L. Moret-Bailly, *Groupes de Picard et problèmes de Skolem I*, Ann. Sci. École Norm. Sup. (4)
  **22** (1989), 161–179, §1.
* S. Lang, *Algebraic Number Theory*, 2nd ed., Graduate Texts in Mathematics **110**, Springer,
  1994, Chapter II, §2.
* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen
  Wissenschaften **261**, Springer, 1984, §3.4.
-/

@[expose] public section

noncomputable section

open Filter IntermediateField Polynomial
open scoped NNReal Topology

namespace NumberTheory.GaloisRepresentations.KrasnerPolynomial

/-! ### 1. Coefficient-Space Ultrametric Distance and Evaluation Bounds -/

/-- The sup-norm distance between the coefficients of two polynomials `f, g : Polynomial K` over
a normed field `K`, computed over `0 ≤ i ≤ max f.natDegree g.natDegree`. -/
def maxCoeffDist {K : Type*} [NormedField K] (f g : Polynomial K) : ℝ :=
  (((Finset.range (max f.natDegree g.natDegree + 1)).sup fun i ↦
    ‖f.coeff i - g.coeff i‖₊ : ℝ≥0) : ℝ)

/-- Unfolding identity for `maxCoeffDist`. -/
theorem maxCoeffDist_def {K : Type*} [NormedField K] (f g : Polynomial K) :
    maxCoeffDist f g =
      (((Finset.range (max f.natDegree g.natDegree + 1)).sup fun i ↦
        ‖f.coeff i - g.coeff i‖₊ : ℝ≥0) : ℝ) :=
  rfl

/-- The coefficient distance `maxCoeffDist f g` is nonnegative. -/
theorem maxCoeffDist_nonneg {K : Type*} [NormedField K] (f g : Polynomial K) :
    0 ≤ maxCoeffDist f g :=
  NNReal.coe_nonneg _

/-- Every individual coefficient difference is bounded above by `maxCoeffDist f g`. -/
theorem norm_coeff_sub_le_maxCoeffDist {K : Type*} [NormedField K]
    (f g : Polynomial K) (i : ℕ) :
    ‖f.coeff i - g.coeff i‖ ≤ maxCoeffDist f g := by
  by_cases hi : i < max f.natDegree g.natDegree + 1
  · exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun j ↦ ‖f.coeff j - g.coeff j‖₊) (Finset.mem_range.mpr hi))
  · have hgt : max f.natDegree g.natDegree < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((le_max_left _ _).trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((le_max_right _ _).trans_lt hgt),
      sub_self, norm_zero]
    exact maxCoeffDist_nonneg f g

/-- For `B ≥ 0`, `maxCoeffDist f g ≤ B` holds if and only if every coefficient difference has
norm at most `B`. -/
theorem maxCoeffDist_le_iff {K : Type*} [NormedField K] {f g : Polynomial K} {B : ℝ}
    (hB : 0 ≤ B) :
    maxCoeffDist f g ≤ B ↔ ∀ i : ℕ, ‖f.coeff i - g.coeff i‖ ≤ B := by
  refine ⟨fun h i ↦ (norm_coeff_sub_le_maxCoeffDist f g i).trans h, fun h ↦ ?_⟩
  rw [maxCoeffDist_def]
  have hnn :
      (Finset.range (max f.natDegree g.natDegree + 1)).sup
        (fun i ↦ ‖f.coeff i - g.coeff i‖₊) ≤ (⟨B, hB⟩ : ℝ≥0) :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (h i)
  exact NNReal.coe_le_coe.mpr hnn

/-- The coefficient distance from any polynomial to itself is zero. -/
@[simp]
theorem maxCoeffDist_self {K : Type*} [NormedField K] (f : Polynomial K) :
    maxCoeffDist f f = 0 :=
  le_antisymm ((maxCoeffDist_le_iff le_rfl).mpr fun _ ↦ by simp) (maxCoeffDist_nonneg f f)

/-- Symmetry of `maxCoeffDist`. -/
theorem maxCoeffDist_comm {K : Type*} [NormedField K] (f g : Polynomial K) :
    maxCoeffDist f g = maxCoeffDist g f := by
  refine le_antisymm ((maxCoeffDist_le_iff (maxCoeffDist_nonneg g f)).mpr fun i ↦ ?_)
    ((maxCoeffDist_le_iff (maxCoeffDist_nonneg f g)).mpr fun i ↦ ?_)
  · rw [norm_sub_rev]
    exact norm_coeff_sub_le_maxCoeffDist g f i
  · rw [norm_sub_rev]
    exact norm_coeff_sub_le_maxCoeffDist f g i

/-- `maxCoeffDist f g` vanishes if and only if `f = g`. -/
theorem maxCoeffDist_eq_zero_iff {K : Type*} [NormedField K] {f g : Polynomial K} :
    maxCoeffDist f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i
    have hi : ‖f.coeff i - g.coeff i‖ ≤ 0 := h ▸ norm_coeff_sub_le_maxCoeffDist f g i
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))
  · rintro rfl
    exact maxCoeffDist_self f

/-- Simultaneous negation preserves `maxCoeffDist`. -/
@[simp]
theorem maxCoeffDist_neg_neg {K : Type*} [NormedField K] (f g : Polynomial K) :
    maxCoeffDist (-f) (-g) = maxCoeffDist f g := by
  refine le_antisymm ((maxCoeffDist_le_iff (maxCoeffDist_nonneg f g)).mpr fun i ↦ ?_)
    ((maxCoeffDist_le_iff (maxCoeffDist_nonneg (-f) (-g))).mpr fun i ↦ ?_)
  · rw [Polynomial.coeff_neg, Polynomial.coeff_neg, neg_sub_neg, norm_sub_rev]
    exact norm_coeff_sub_le_maxCoeffDist f g i
  · have hi := norm_coeff_sub_le_maxCoeffDist (-f) (-g) i
    rwa [Polynomial.coeff_neg, Polynomial.coeff_neg, neg_sub_neg, norm_sub_rev] at hi

/-- Right translation invariance of `maxCoeffDist`. -/
@[simp]
theorem maxCoeffDist_add_right {K : Type*} [NormedField K] (f g h : Polynomial K) :
    maxCoeffDist (f + h) (g + h) = maxCoeffDist f g := by
  refine le_antisymm ((maxCoeffDist_le_iff (maxCoeffDist_nonneg f g)).mpr fun i ↦ ?_)
    ((maxCoeffDist_le_iff (maxCoeffDist_nonneg (f + h) (g + h))).mpr fun i ↦ ?_)
  · simpa [Polynomial.coeff_add, add_sub_add_right_eq_sub] using
      norm_coeff_sub_le_maxCoeffDist f g i
  · have hi := norm_coeff_sub_le_maxCoeffDist (f + h) (g + h) i
    simpa [Polynomial.coeff_add, add_sub_add_right_eq_sub] using hi

/-- Left translation invariance of `maxCoeffDist`. -/
@[simp]
theorem maxCoeffDist_add_left {K : Type*} [NormedField K] (f g h : Polynomial K) :
    maxCoeffDist (h + f) (h + g) = maxCoeffDist f g := by
  rw [add_comm h f, add_comm h g, maxCoeffDist_add_right]

/-- Right subtraction invariance of `maxCoeffDist`. -/
@[simp]
theorem maxCoeffDist_sub_right {K : Type*} [NormedField K] (f g h : Polynomial K) :
    maxCoeffDist (f - h) (g - h) = maxCoeffDist f g := by
  simp [sub_eq_add_neg]

/-- Distance from `f - g` to `0` equals `maxCoeffDist f g`. -/
theorem maxCoeffDist_sub_zero {K : Type*} [NormedField K] (f g : Polynomial K) :
    maxCoeffDist (f - g) 0 = maxCoeffDist f g := by
  simpa using maxCoeffDist_sub_right f g g

/-- On constant polynomials, `maxCoeffDist (C a) (C b)` equals `‖a - b‖`. -/
theorem maxCoeffDist_C {K : Type*} [NormedField K] (a b : K) :
    maxCoeffDist (Polynomial.C a) (Polynomial.C b) = ‖a - b‖ := by
  refine le_antisymm ((maxCoeffDist_le_iff (norm_nonneg (a - b))).mpr fun i ↦ ?_) ?_
  · rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [Polynomial.coeff_C_of_ne_zero hi]
  · simpa using norm_coeff_sub_le_maxCoeffDist (Polynomial.C a) (Polynomial.C b) 0

/-- Strong ultrametric triangle inequality for `maxCoeffDist` over an ultrametric normed field. -/
theorem maxCoeffDist_triangle {K : Type*} [NormedField K] [IsUltrametricDist K]
    (f g h : Polynomial K) :
    maxCoeffDist f h ≤ max (maxCoeffDist f g) (maxCoeffDist g h) := by
  rw [maxCoeffDist_le_iff (le_max_of_le_left (maxCoeffDist_nonneg f g))]
  intro i
  rw [show f.coeff i - h.coeff i = (f.coeff i - g.coeff i) + (g.coeff i - h.coeff i) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_coeff_sub_le_maxCoeffDist f g i) (norm_coeff_sub_le_maxCoeffDist g h i))

private lemma norm_sub_le_max_ultra {S : Type*} [SeminormedAddCommGroup S] [IsUltrametricDist S]
    (x y : S) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma pow_le_max_one_pow {r : ℝ} (hr : 0 ≤ r) {i N : ℕ} (hi : i ≤ N) :
    r ^ i ≤ max 1 (r ^ N) := by
  rcases le_total r 1 with h1 | h1
  · exact (pow_le_one₀ hr h1).trans (le_max_left 1 (r ^ N))
  · exact (pow_le_pow_right₀ h1 hi).trans (le_max_right 1 (r ^ N))

/-- Ultrametric polynomial evaluation perturbation bound in any normed `K`-algebra `L`:
`‖aeval x g - aeval x f‖ ≤ maxCoeffDist f g * max 1 (‖x‖ ^ max f.natDegree g.natDegree)`. -/
theorem norm_aeval_sub_le_maxCoeffDist {K L : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField L] [NormedAlgebra K L] (f g : Polynomial K) (x : L) :
    ‖Polynomial.aeval x g - Polynomial.aeval x f‖ ≤
      maxCoeffDist f g * max 1 (‖x‖ ^ max f.natDegree g.natDegree) := by
  have hUltraL : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let N := max f.natDegree g.natDegree
  have hdeg : (g - f).natDegree < N + 1 := by
    have hle := Polynomial.natDegree_sub_le g f
    have hcomm : max g.natDegree f.natDegree = N := max_comm g.natDegree f.natDegree
    omega
  have haeval :
      Polynomial.aeval x g - Polynomial.aeval x f =
        ∑ i ∈ Finset.range (N + 1), algebraMap K L (g.coeff i - f.coeff i) * x ^ i := by
    rw [← map_sub, Polynomial.aeval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_sub, Algebra.smul_def]
  rw [haeval]
  have hB_nonneg : 0 ≤ maxCoeffDist f g * max 1 (‖x‖ ^ N) :=
    mul_nonneg (maxCoeffDist_nonneg f g) (zero_le_one.trans (le_max_left 1 (‖x‖ ^ N)))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (M := L) hB_nonneg fun i hi ↦ ?_
  rw [norm_mul, norm_algebraMap', norm_pow, norm_sub_rev]
  exact mul_le_mul (norm_coeff_sub_le_maxCoeffDist f g i)
    (pow_le_max_one_pow (norm_nonneg x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (pow_nonneg (norm_nonneg x) i) (maxCoeffDist_nonneg f g)

/-- Ultrametric evaluation perturbation bound for `Polynomial.eval` over `K`. -/
theorem norm_eval_sub_le_maxCoeffDist {K : Type*} [NormedField K] [IsUltrametricDist K]
    (f g : Polynomial K) (x : K) :
    ‖g.eval x - f.eval x‖ ≤ maxCoeffDist f g * max 1 (‖x‖ ^ max f.natDegree g.natDegree) := by
  simpa using norm_aeval_sub_le_maxCoeffDist (L := K) f g x

/-- Closed-ball specialization of `norm_aeval_sub_le_maxCoeffDist` when `‖x‖ ≤ R`, `1 ≤ R`, and
both polynomials have degree at most `d`. -/
theorem norm_aeval_sub_le_of_norm_le {K L : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField L] [NormedAlgebra K L] {f g : Polynomial K} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) {x : L} {R : ℝ} (hR1 : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖Polynomial.aeval x g - Polynomial.aeval x f‖ ≤ maxCoeffDist f g * R ^ d :=
  (norm_aeval_sub_le_maxCoeffDist f g x).trans
    (mul_le_mul_of_nonneg_left
      (max_le (one_le_pow₀ hR1)
        ((pow_le_pow_left₀ (norm_nonneg x) hx _).trans (pow_le_pow_right₀ hR1 (max_le hf hg))))
      (maxCoeffDist_nonneg f g))

private lemma norm_pow_sub_pow_le_ultrametric {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} {R : ℝ} (hR1 : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∀ k : ℕ, ‖x ^ k - y ^ k‖ ≤ R ^ k * ‖x - y‖
  | 0 => by simp
  | k + 1 => by
    rw [show x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      have hxpow : ‖x‖ ^ k ≤ R ^ (k + 1) :=
        (pow_le_pow_left₀ (norm_nonneg x) hx k).trans (pow_le_pow_right₀ hR1 (Nat.le_succ k))
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hxpow (norm_nonneg (x - y))
    · rw [norm_mul]
      calc
        ‖y‖ * ‖x ^ k - y ^ k‖ ≤ R * (R ^ k * ‖x - y‖) :=
          mul_le_mul hy (norm_pow_sub_pow_le_ultrametric hR1 hx hy k) (norm_nonneg _)
            (zero_le_one.trans hR1)
        _ = R ^ (k + 1) * ‖x - y‖ := by ring

/-- Ultrametric Lipschitz bound for a polynomial `p` of degree at most `d` on the closed ball of
radius `R ≥ 1`. -/
theorem norm_eval_sub_eval_le_of_natDegree_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : Polynomial K} {d : ℕ} (hp : p.natDegree ≤ d) {x y : K} {R : ℝ}
    (hR1 : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖p.eval x - p.eval y‖ ≤ maxCoeffDist p 0 * R ^ d * ‖x - y‖ := by
  have hlt : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  have hdiff :
      p.eval x - p.eval y = ∑ k ∈ Finset.range (d + 1), p.coeff k * (x ^ k - y ^ k) := by
    rw [Polynomial.eval_eq_sum_range' hlt x, Polynomial.eval_eq_sum_range' hlt y,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  have hB0 : 0 ≤ maxCoeffDist p 0 * R ^ d * ‖x - y‖ :=
    mul_nonneg (mul_nonneg (maxCoeffDist_nonneg p 0) (pow_nonneg (zero_le_one.trans hR1) d))
      (norm_nonneg (x - y))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (M := K) hB0 fun k hk ↦ ?_
  rw [norm_mul]
  have hcoeff : ‖p.coeff k‖ ≤ maxCoeffDist p 0 := by
    simpa using norm_coeff_sub_le_maxCoeffDist p 0 k
  have hpow : ‖x ^ k - y ^ k‖ ≤ R ^ d * ‖x - y‖ :=
    (norm_pow_sub_pow_le_ultrametric hR1 hx hy k).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        (norm_nonneg (x - y)))
  exact (mul_le_mul hcoeff hpow (norm_nonneg _) (maxCoeffDist_nonneg p 0)).trans_eq (by ring)

/-- Ultrametric Lipschitz bound for the perturbation difference `g - f` on a ball of radius
`R ≥ 1`. -/
theorem norm_eval_sub_eval_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f g : Polynomial K} {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    {x y : K} {R : ℝ} (hR1 : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(g - f).eval x - (g - f).eval y‖ ≤ maxCoeffDist f g * R ^ d * ‖x - y‖ := by
  have h := norm_eval_sub_eval_le_of_natDegree_le
    ((Polynomial.natDegree_sub_le g f).trans (max_le hg hf)) hR1 hx hy
  rwa [maxCoeffDist_sub_zero, maxCoeffDist_comm g f] at h

/-! ### 2. Quantitative Krasner Root Containment and Field Equality -/

/-- Every separable element `α : L` over `K` admits a strictly positive lower bound `r > 0`
on the distances `‖α - α'‖` to all distinct `K`-conjugate roots `α' ∈ L`. -/
theorem exists_pos_conjRoot_sep {K L : Type*} [Field K] [NormedField L] [Algebra K L]
    {α : L} (hα : IsSeparable K α) :
    ∃ r > 0, ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖ := by
  classical
  let S : Finset L := ((minpoly K α).rootSet L).toFinset.erase α
  have hmemS : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → α' ∈ S := fun α' hconj hne ↦
    Finset.mem_erase.mpr ⟨hne, Set.mem_toFinset.mpr
      ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hα.isIntegral)).mpr hconj.aeval_eq_zero)⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨1, zero_lt_one, fun α' hconj hne ↦
      False.elim (Finset.notMem_empty α' (hS ▸ hmemS α' hconj hne))⟩
  · exact ⟨S.inf' hS (fun α' ↦ ‖α - α'‖),
      (Finset.lt_inf'_iff hS).mpr fun α' hα' ↦
        norm_sub_pos_iff.mpr (Finset.mem_erase.mp hα').1.symm,
      fun α' hconj hne ↦ Finset.inf'_le (fun z ↦ ‖α - z‖) (hmemS α' hconj hne)⟩

private lemma splits_in_intermediateField_of_rootSet_subset {K L : Type*} [Field K] [Field L]
    [Algebra K L] {p : Polynomial K} (hp : p.Monic)
    (hsp : (p.map (algebraMap K L)).Splits) {E : IntermediateField K L}
    (hsub : p.rootSet L ⊆ (E : Set L)) :
    (p.map (algebraMap K E)).Splits := by
  classical
  let pE : Polynomial E := p.map (algebraMap K E)
  let pL : Polynomial L := p.map (algebraMap K L)
  have hpL_eq : pE.map E.val.toRingHom = pL := by
    rw [Polynomial.map_map]
    rfl
  have hpL_monic : pL.Monic := hp.map (algebraMap K L)
  have hprodL : (pL.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = pL :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpL_monic
      (Polynomial.Splits.natDegree_eq_card_roots hsp).symm
  have hmem_E : ∀ a ∈ pL.roots, a ∈ E := fun a ha ↦ by
    apply hsub
    rw [Polynomial.mem_rootSet_of_ne hp.ne_zero]
    rwa [Polynomial.mem_roots hpL_monic.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def] at ha
  let rootsE : Multiset E := pL.roots.pmap (fun a ha ↦ (⟨a, ha⟩ : E)) hmem_E
  have hmap_prod :
      ((rootsE.map fun b : E ↦ Polynomial.X - Polynomial.C b).prod).map E.val.toRingHom = pL := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_pmap]
    have hpmap :
        Multiset.pmap
          (fun a ha ↦ (Polynomial.map E.val.toRingHom ∘ fun b ↦ Polynomial.X - Polynomial.C b)
            (⟨a, ha⟩ : E)) pL.roots hmem_E =
        Multiset.pmap (fun a _ha ↦ Polynomial.X - Polynomial.C a) pL.roots hmem_E :=
      Multiset.pmap_congr _ fun a _ _ _ ↦ by simp [Function.comp]
    rw [hpmap, Multiset.pmap_eq_map, hprodL]
  have hpE_eq : (rootsE.map fun b : E ↦ Polynomial.X - Polynomial.C b).prod = pE :=
    Polynomial.map_injective E.val.toRingHom E.val.injective (hmap_prod.trans hpL_eq.symm)
  change pE.Splits
  rw [← hpE_eq]
  refine Polynomial.Splits.multisetProd fun q hq ↦ ?_
  rcases Multiset.mem_map.mp hq with ⟨b, _, rfl⟩
  simpa [sub_eq_add_neg] using Polynomial.Splits.X_add_C (-b)

/-- General Krasner property `IsKrasner K L` for any normed field extension `L/K` over a complete
nontrivially normed ultrametric field `K`, without assuming `L/K` is globally algebraic. -/
theorem isKrasner_of_completeSpace_general {K L : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] :
    IsKrasner K L where
  krasner' {x} {y} xsep sp yint kr := by
    let S : Set L := insert y ((minpoly K x).rootSet L)
    have hS_fin : S.Finite := Set.Finite.insert y ((minpoly K x).rootSet_finite L)
    let E : IntermediateField K L := IntermediateField.adjoin K S
    have hS_int : ∀ z ∈ S, IsIntegral K z := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz_root
      · exact yint
      · rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero xsep.isIntegral)] at hz_root
        exact ⟨minpoly K x, minpoly.monic xsep.isIntegral, hz_root⟩
    have hE_fin : FiniteDimensional K E := by
      let T : Finset L := hS_fin.toFinset
      have hET : E = ⨆ z ∈ T, K⟮z⟯ := by
        dsimp [E]
        rw [← IntermediateField.biSup_adjoin_simple]
        simp [T]
      rw [hET]
      exact IntermediateField.finiteDimensional_iSup_of_finset' fun z hzT ↦
        IntermediateField.adjoin.finiteDimensional (hS_int z (hS_fin.mem_toFinset.mp hzT))
    have hE_alg : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
    let instNormAlgE : NormedAlgebra K E := ⟨fun c z ↦ norm_smul_le c (z : L)⟩
    have hKrasnerE : IsKrasner K E := @IsKrasner.of_completeSpace K E _ _ _ _ instNormAlgE hE_alg
    have hx_root : x ∈ (minpoly K x).rootSet L :=
      (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero xsep.isIntegral)).mpr (minpoly.aeval K x)
    let xE : E := ⟨x, IntermediateField.subset_adjoin K S (Set.mem_insert_of_mem y hx_root)⟩
    let yE : E := ⟨y, IntermediateField.subset_adjoin K S (Set.mem_insert y _)⟩
    have hmin_x : minpoly K xE = minpoly K x :=
      (minpoly.algebraMap_eq E.val.injective xE).symm
    have hxE_sep : IsSeparable K xE := by
      change (minpoly K xE).Separable
      rwa [hmin_x]
    have hspE : ((minpoly K xE).map (algebraMap K E)).Splits := by
      rw [hmin_x]
      exact splits_in_intermediateField_of_rootSet_subset (minpoly.monic xsep.isIntegral) sp
        fun z hz ↦ IntermediateField.subset_adjoin K S (Set.mem_insert_of_mem y hz)
    have hkrE : ∀ x' : E, IsConjRoot K xE x' → xE ≠ x' → ‖xE - yE‖ < ‖xE - x'‖ := by
      intro x' hconj hne
      have hconjL : IsConjRoot K x (x' : L) := by
        rw [isConjRoot_def, ← hmin_x, isConjRoot_def.mp hconj]
        exact (minpoly.algebraMap_eq E.val.injective x').symm
      exact kr (x' : L) hconjL (fun h ↦ hne (Subtype.ext h))
    have hxE_mem : xE ∈ K⟮yE⟯ :=
      @IsKrasner.krasner K E _ _ _ hKrasnerE xE yE hxE_sep hspE (IsIntegral.of_finite K yE) hkrE
    have hmap : E.val xE ∈ (K⟮yE⟯).map E.val := ⟨xE, hxE_mem, rfl⟩
    simpa [IntermediateField.adjoin_map, Set.image_singleton] using hmap

/-- Quantitative Krasner membership: if `α` is separable over `K` with conjugate-root separation
at least `r` in `L` and `‖β - α‖ < r` for integral `β`, then `α ∈ K⟮β⟯`. -/
theorem krasner_mem_adjoin {K L : Type*} [Field K] [NormedField L] [Algebra K L] [IsKrasner K L]
    {α β : L} {r : ℝ} (hα : IsSeparable K α) (hsp : ((minpoly K α).map (algebraMap K L)).Splits)
    (hβ : IsIntegral K β) (hsep : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖)
    (hclose : ‖β - α‖ < r) :
    α ∈ K⟮β⟯ := by
  refine IsKrasner.krasner hα hsp hβ fun α' hconj hne ↦ ?_
  rw [norm_sub_rev α β]
  exact hclose.trans_le (hsep α' hconj hne.symm)

/-- Quantitative Krasner field containment `K⟮α⟯ ≤ K⟮β⟯` under `‖β - α‖ < r`. -/
theorem krasner_adjoin_le {K L : Type*} [Field K] [NormedField L] [Algebra K L] [IsKrasner K L]
    {α β : L} {r : ℝ} (hα : IsSeparable K α) (hsp : ((minpoly K α).map (algebraMap K L)).Splits)
    (hβ : IsIntegral K β) (hsep : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖)
    (hclose : ‖β - α‖ < r) :
    K⟮α⟯ ≤ K⟮β⟯ :=
  IntermediateField.adjoin_simple_le_iff.mpr (krasner_mem_adjoin hα hsp hβ hsep hclose)

/-- Quantitative Krasner degree divisibility: under `‖β - α‖ < r`, `(minpoly K α).natDegree`
divides `(minpoly K β).natDegree`. -/
theorem krasner_natDegree_dvd {K L : Type*} [Field K] [NormedField L] [Algebra K L] [IsKrasner K L]
    {α β : L} {r : ℝ} (hα : IsSeparable K α) (hsp : ((minpoly K α).map (algebraMap K L)).Splits)
    (hβ : IsIntegral K β) (hsep : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖)
    (hclose : ‖β - α‖ < r) :
    (minpoly K α).natDegree ∣ (minpoly K β).natDegree := by
  have hle : K⟮α⟯ ≤ K⟮β⟯ := krasner_adjoin_le hα hsp hβ hsep hclose
  let E := IntermediateField.extendScalars hle
  have hfinE : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hβ
  rw [← IntermediateField.adjoin.finrank hα.isIntegral, ← IntermediateField.adjoin.finrank hβ]
  exact ⟨Module.finrank K⟮α⟯ E, (Module.finrank_mul_finrank K K⟮α⟯ E).symm⟩

/-- Quantitative Krasner field equality and `finrank` coincidence: if `‖β - α‖ < r` and
`(minpoly K β).natDegree ≤ (minpoly K α).natDegree`, then `K⟮α⟯ = K⟮β⟯` and their `finrank`s and
minimal-polynomial degrees over `K` coincide. -/
theorem krasner_adjoin_eq_of_natDegree_le {K L : Type*} [Field K] [NormedField L] [Algebra K L]
    [IsKrasner K L] {α β : L} {r : ℝ} (hα : IsSeparable K α)
    (hsp : ((minpoly K α).map (algebraMap K L)).Splits) (hβ : IsIntegral K β)
    (hsep : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖) (hclose : ‖β - α‖ < r)
    (hdeg : (minpoly K β).natDegree ≤ (minpoly K α).natDegree) :
    K⟮α⟯ = K⟮β⟯ ∧
      Module.finrank K K⟮α⟯ = Module.finrank K K⟮β⟯ ∧
      (minpoly K β).natDegree = (minpoly K α).natDegree := by
  have hle : K⟮α⟯ ≤ K⟮β⟯ := krasner_adjoin_le hα hsp hβ hsep hclose
  have hfinB : Module.Finite K K⟮β⟯.toSubalgebra.toSubmodule :=
    IntermediateField.adjoin.finiteDimensional hβ
  have hsub_le : K⟮α⟯.toSubalgebra.toSubmodule ≤ K⟮β⟯.toSubalgebra.toSubmodule := hle
  have hfr_le :
      Module.finrank K K⟮β⟯.toSubalgebra.toSubmodule ≤
        Module.finrank K K⟮α⟯.toSubalgebra.toSubmodule := by
    change Module.finrank K K⟮β⟯ ≤ Module.finrank K K⟮α⟯
    rwa [IntermediateField.adjoin.finrank hβ, IntermediateField.adjoin.finrank hα.isIntegral]
  have heq : K⟮α⟯ = K⟮β⟯ :=
    IntermediateField.toSubalgebra_injective
      (Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hsub_le hfr_le))
  have hfr_eq : Module.finrank K K⟮α⟯ = Module.finrank K K⟮β⟯ := by
    rw [heq]
  have hdeg_eq : (minpoly K β).natDegree = (minpoly K α).natDegree := by
    rw [← IntermediateField.adjoin.finrank hβ, ← IntermediateField.adjoin.finrank hα.isIntegral,
      hfr_eq]
  exact ⟨heq, hfr_eq, hdeg_eq⟩

/-- Complete-field quantitative Krasner containment `K⟮α⟯ ≤ K⟮β⟯` over any complete nontrivially
normed ultrametric field `K` and arbitrary normed extension `L/K`. -/
theorem krasner_adjoin_le_complete {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] {α β : L} {r : ℝ}
    (hα : IsSeparable K α) (hsp : ((minpoly K α).map (algebraMap K L)).Splits)
    (hβ : IsIntegral K β) (hsep : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖)
    (hclose : ‖β - α‖ < r) :
    K⟮α⟯ ≤ K⟮β⟯ :=
  @krasner_adjoin_le K L _ _ _ isKrasner_of_completeSpace_general α β r hα hsp hβ hsep hclose

/-- Complete-field quantitative Krasner field equality `K⟮α⟯ = K⟮β⟯` and `finrank` coincidence
over any complete nontrivially normed ultrametric field `K` and normed extension `L/K`. -/
theorem krasner_adjoin_eq_complete {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] {α β : L} {r : ℝ}
    (hα : IsSeparable K α) (hsp : ((minpoly K α).map (algebraMap K L)).Splits)
    (hβ : IsIntegral K β) (hsep : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → r ≤ ‖α - α'‖)
    (hclose : ‖β - α‖ < r) (hdeg : (minpoly K β).natDegree ≤ (minpoly K α).natDegree) :
    K⟮α⟯ = K⟮β⟯ ∧
      Module.finrank K K⟮α⟯ = Module.finrank K K⟮β⟯ ∧
      (minpoly K β).natDegree = (minpoly K α).natDegree :=
  @krasner_adjoin_eq_of_natDegree_le K L _ _ _ isKrasner_of_completeSpace_general α β r hα hsp
    hβ hsep hclose hdeg

/-! ### 3. Totally Split Monic Polynomial Openness and Local Ball Root Persistence -/

/-- The monic totally split polynomial `∏ i : Fin d, (X - C (a i))` associated to a tuple of
roots `a : Fin d → R`. -/
def monicSplitProd {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) : Polynomial R :=
  ∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))

/-- Unfolding identity for `monicSplitProd`. -/
theorem monicSplitProd_def {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) :
    monicSplitProd a = ∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)) :=
  rfl

/-- Empty-tuple base case `monicSplitProd a = 1` for `d = 0`. -/
@[simp]
theorem monicSplitProd_zero {R : Type*} [CommRing R] (a : Fin 0 → R) :
    monicSplitProd a = 1 := by
  simp [monicSplitProd_def]

/-- Cons recursion for `monicSplitProd` along `Fin (d + 1)`. -/
@[simp]
theorem monicSplitProd_succ {R : Type*} [CommRing R] {d : ℕ} (a : Fin (d + 1) → R) :
    monicSplitProd a =
      (Polynomial.X - Polynomial.C (a 0)) * monicSplitProd (a ∘ Fin.succ) := by
  rw [monicSplitProd_def, Fin.prod_univ_succ, monicSplitProd_def]
  rfl

/-- Every `monicSplitProd a` is monic. -/
theorem monic_monicSplitProd {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (monicSplitProd a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (a i)

/-- Over a nontrivial commutative ring, `monicSplitProd a` has `natDegree = d`. -/
theorem natDegree_monicSplitProd {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (a : Fin d → R) :
    (monicSplitProd a).natDegree = d := by
  rw [monicSplitProd_def, Polynomial.natDegree_prod_of_monic]
  · simp
  · exact fun i _ ↦ Polynomial.monic_X_sub_C (a i)

/-- Pointwise evaluation formula `(monicSplitProd a).eval x = ∏ i : Fin d, (x - a i)`. -/
theorem eval_monicSplitProd {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) (x : R) :
    (monicSplitProd a).eval x = ∏ i : Fin d, (x - a i) := by
  rw [monicSplitProd_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Each entry `a i` is a root of `monicSplitProd a`. -/
theorem isRoot_monicSplitProd_self {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) (i : Fin d) :
    (monicSplitProd a).IsRoot (a i) := by
  rw [Polynomial.IsRoot.def, eval_monicSplitProd]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (a i))

/-- Every `monicSplitProd a` splits completely over `R`. -/
theorem splits_monicSplitProd {R : Type*} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (monicSplitProd a).Splits := by
  rw [monicSplitProd_def]
  refine Polynomial.Splits.prod fun i _ ↦ ?_
  simpa [sub_eq_add_neg] using Polynomial.Splits.X_add_C (-a i)

private lemma norm_prod_one_add_le_one {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Finset ι) {β : ι → K} {u : K} (h : ∀ j ∈ s, ‖β j * u‖ ≤ 1) :
    ‖∏ j ∈ s, (1 + β j * u)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.prod_insert hjt, norm_mul]
    have hj1 : ‖1 + β j * u‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max 1 (β j * u)).trans ?_
      rw [norm_one]
      exact max_le le_rfl (h j (Finset.mem_insert_self j t))
    exact (mul_le_mul hj1 (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma norm_prod_one_add_sub_prod_le {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Finset ι) {β : ι → K} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hβ : ∀ j ∈ s, ‖β j‖ ≤ Λ) {u v : K} (hu1 : Λ * ‖u‖ ≤ 1) (hv1 : Λ * ‖v‖ ≤ 1) :
    ‖(∏ j ∈ s, (1 + β j * u)) - (∏ j ∈ s, (1 + β j * v))‖ ≤ Λ * ‖u - v‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, norm_zero]
    exact mul_nonneg hΛ (norm_nonneg (u - v))
  | @insert j t hjt ih =>
    have hβ_j : ‖β j‖ ≤ Λ := hβ j (Finset.mem_insert_self j t)
    have hβ_t : ∀ k ∈ t, ‖β k‖ ≤ Λ := fun k hk ↦ hβ k (Finset.mem_insert_of_mem hk)
    have hprod_tu : ‖∏ k ∈ t, (1 + β k * u)‖ ≤ 1 :=
      norm_prod_one_add_le_one t fun k hk ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hβ_t k hk) (norm_nonneg u)).trans hu1
    have h1v : ‖1 + β j * v‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max 1 (β j * v)).trans ?_
      rw [norm_one, norm_mul]
      exact max_le le_rfl ((mul_le_mul_of_nonneg_right hβ_j (norm_nonneg v)).trans hv1)
    rw [Finset.prod_insert hjt, Finset.prod_insert hjt]
    have hsplit :
        (1 + β j * u) * (∏ k ∈ t, (1 + β k * u)) -
          (1 + β j * v) * (∏ k ∈ t, (1 + β k * v)) =
        β j * (u - v) * (∏ k ∈ t, (1 + β k * u)) +
          (1 + β j * v) * ((∏ k ∈ t, (1 + β k * u)) - (∏ k ∈ t, (1 + β k * v))) := by
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hβ_j (norm_nonneg (u - v))) hprod_tu
        (norm_nonneg _) (mul_nonneg hΛ (norm_nonneg _))).trans_eq (mul_one _)
    · rw [norm_mul]
      exact (mul_le_mul h1v (ih hβ_t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **Local Ball Root Persistence**: Let `f = monicSplitProd a` over a complete ultrametric field
`K`, and let `i : Fin d` be a root index separated by `δ` from all other root indices (`j ≠ i`).
For any `0 < ε < δ`, `R ≥ max 1 (max ‖a i‖ ε)`, and any polynomial `g : Polynomial K` of degree
at most `d` satisfying `maxCoeffDist (monicSplitProd a) g * R ^ d ≤ ε * δ ^ (d - 1) / max 1 δ`,
there exists a unique root `b ∈ K` of `g` inside the closed ball `‖b - a i‖ ≤ ε`. -/
theorem existsUnique_root_in_closedBall {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {d : ℕ} (a : Fin d → K) (i : Fin d) {δ ε R : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hsep : ∀ j : Fin d, j ≠ i → δ ≤ ‖a i - a j‖)
    (hR1 : 1 ≤ R) (hRa : ‖a i‖ ≤ R) (hRε : ε ≤ R) {g : Polynomial K} (hg_deg : g.natDegree ≤ d)
    (hdist : maxCoeffDist (monicSplitProd a) g * R ^ d ≤ ε * δ ^ (d - 1) / max 1 δ) :
    ∃! b : K, ‖b - a i‖ ≤ ε ∧ g.IsRoot b := by
  have hδ : 0 < δ := hε.trans hεδ
  have hmax1δ : 0 < max 1 δ := zero_lt_one.trans_le (le_max_left 1 δ)
  let s : Finset (Fin d) := Finset.univ.erase i
  let c : K := ∏ j ∈ s, (a i - a j)
  let β : Fin d → K := fun j ↦ (a i - a j)⁻¹
  have hs_card : s.card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hdiff_ne : ∀ j ∈ s, a i - a j ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr (norm_sub_pos_iff.mp (hδ.trans_le (hsep j (Finset.mem_erase.mp hj).1)))
  have hc_norm : δ ^ (d - 1) ≤ ‖c‖ := by
    rw [← hs_card]
    dsimp [c]
    have hpow_prod : ∀ t : Finset (Fin d), (∀ j ∈ t, δ ≤ ‖a i - a j‖) →
        δ ^ t.card ≤ ‖∏ j ∈ t, (a i - a j)‖ := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j r hjr ih =>
        rw [Finset.card_insert_of_notMem hjr, pow_succ', Finset.prod_insert hjr, norm_mul]
        exact mul_le_mul (ht j (Finset.mem_insert_self j r))
          (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
          (pow_nonneg hδ.le r.card) (norm_nonneg _)
    exact hpow_prod s fun j hj ↦ hsep j (Finset.mem_erase.mp hj).1
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp ((pow_pos hδ (d - 1)).trans_le hc_norm).ne'
  have hβ_le : ∀ j ∈ s, ‖β j‖ ≤ δ⁻¹ := fun j hj ↦ by
    simpa [β, norm_inv] using inv_anti₀ hδ (hsep j (Finset.mem_erase.mp hj).1)
  have heval_f : ∀ u : K,
      (monicSplitProd a).eval (a i + u) = c * (u * ∏ j ∈ s, (1 + β j * u)) := by
    intro u
    rw [eval_monicSplitProd,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ a i + u - a j) (Finset.mem_univ i),
      add_sub_cancel_left]
    have htail : (∏ j ∈ s, (a i + u - a j)) = c * (∏ j ∈ s, (1 + β j * u)) := by
      dsimp [c]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      dsimp [β]
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (hdiff_ne j hj), one_mul]
      ring
    rw [htail]
    ring
  let Rrem : K → K := fun u ↦ u * ((∏ j ∈ s, (1 + β j * u)) - 1)
  let Φ : K → K := fun u ↦ -Rrem u - c⁻¹ * (g - monicSplitProd a).eval (a i + u)
  have hfp_iff : ∀ u : K, Function.IsFixedPt Φ u ↔ g.IsRoot (a i + u) := by
    intro u
    change Φ u = u ↔ g.eval (a i + u) = 0
    have hident : c * (u - Φ u) = g.eval (a i + u) := by
      dsimp [Φ, Rrem]
      have h1 : c * (u + u * ((∏ j ∈ s, (1 + β j * u)) - 1)) =
          (monicSplitProd a).eval (a i + u) := by
        rw [heval_f u]
        ring
      have h2 : c * (c⁻¹ * (g - monicSplitProd a).eval (a i + u)) =
          g.eval (a i + u) - (monicSplitProd a).eval (a i + u) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, Polynomial.eval_sub]
      calc
        c * (u - (- (u * ((∏ j ∈ s, (1 + β j * u)) - 1)) -
            c⁻¹ * (g - monicSplitProd a).eval (a i + u)))
            = c * (u + u * ((∏ j ∈ s, (1 + β j * u)) - 1)) +
              c * (c⁻¹ * (g - monicSplitProd a).eval (a i + u)) := by ring
        _ = g.eval (a i + u) := by rw [h1, h2, add_sub_cancel]
    exact ⟨fun hfp ↦ by rw [← hident, hfp, sub_self, mul_zero],
      fun hg0 ↦ (sub_eq_zero.mp ((mul_eq_zero.mp (hident.trans hg0)).resolve_left hc_ne)).symm⟩
  have hf_deg : (monicSplitProd a).natDegree ≤ d := (natDegree_monicSplitProd a).le
  have hpert_scale :
      ‖c⁻¹‖ * (maxCoeffDist (monicSplitProd a) g * R ^ d) ≤ ε / max 1 δ := by
    rw [norm_inv]
    calc
      ‖c‖⁻¹ * (maxCoeffDist (monicSplitProd a) g * R ^ d)
          ≤ (δ ^ (d - 1))⁻¹ * (ε * δ ^ (d - 1) / max 1 δ) :=
        mul_le_mul (inv_anti₀ (pow_pos hδ (d - 1)) hc_norm) hdist
          (mul_nonneg (maxCoeffDist_nonneg _ _) (pow_nonneg (zero_le_one.trans hR1) d))
          (inv_nonneg.mpr (pow_nonneg hδ.le (d - 1)))
      _ = ε / max 1 δ := by
        have hpow_ne : δ ^ (d - 1) ≠ 0 := (pow_pos hδ (d - 1)).ne'
        field_simp [hpow_ne, hmax1δ.ne']
  have hball_one : ∀ u : K, ‖u‖ ≤ ε → δ⁻¹ * ‖u‖ ≤ 1 := fun u hu ↦
    (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hδ.le)).trans
      ((by ring : δ⁻¹ * ε = ε / δ).trans_le ((div_lt_one hδ).mpr hεδ).le)
  have hRrem_lip : ∀ u v : K, ‖u‖ ≤ ε → ‖v‖ ≤ ε →
      ‖Rrem u - Rrem v‖ ≤ (ε / δ) * ‖u - v‖ := by
    intro u v hu hv
    dsimp [Rrem]
    rw [show u * ((∏ j ∈ s, (1 + β j * u)) - 1) - v * ((∏ j ∈ s, (1 + β j * v)) - 1) =
      (u - v) * ((∏ j ∈ s, (1 + β j * u)) - 1) +
        v * ((∏ j ∈ s, (1 + β j * u)) - (∏ j ∈ s, (1 + β j * v))) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h0_one : δ⁻¹ * ‖(0 : K)‖ ≤ 1 := by simp
      have h1 := norm_prod_one_add_sub_prod_le s (inv_nonneg.mpr hδ.le) hβ_le
        (hball_one u hu) h0_one
      simp only [mul_zero, add_zero, Finset.prod_const_one, sub_zero] at h1
      exact (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hδ.le)))
        (norm_nonneg (u - v))).trans_eq (by ring)
    · rw [norm_mul]
      have h2 := norm_prod_one_add_sub_prod_le s (inv_nonneg.mpr hδ.le) hβ_le
        (hball_one u hu) (hball_one v hv)
      exact (mul_le_mul hv h2 (norm_nonneg _) hε.le).trans_eq (by ring)
  let B : Set K := Metric.closedBall (0 : K) ε
  have hMaps : Set.MapsTo Φ B B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hau_R : ‖a i + u‖ ≤ R :=
      (IsUltrametricDist.norm_add_le_max (a i) u).trans (max_le hRa (hu.trans hRε))
    dsimp [Φ]
    rw [sub_eq_add_neg, ← neg_add, norm_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have h0ε : ‖(0 : K)‖ ≤ ε := by simpa using hε.le
      have hR0 : ‖Rrem u‖ ≤ (ε / δ) * ‖u‖ := by
        simpa [Rrem] using hRrem_lip u 0 hu h0ε
      exact (hR0.trans (mul_le_mul_of_nonneg_left hu (div_nonneg hε.le hδ.le))).trans
        (mul_le_of_le_one_left hε.le ((div_lt_one hδ).mpr hεδ).le)
    · rw [norm_mul, Polynomial.eval_sub]
      have hev : ‖g.eval (a i + u) - (monicSplitProd a).eval (a i + u)‖ ≤
          maxCoeffDist (monicSplitProd a) g * R ^ d := by
        simpa using norm_aeval_sub_le_of_norm_le (L := K) hf_deg hg_deg hR1 hau_R
      exact (mul_le_mul_of_nonneg_left hev (norm_nonneg c⁻¹)).trans
        (hpert_scale.trans (div_le_self hε.le (le_max_left 1 δ)))
  let κ : ℝ≥0 := ⟨ε / δ, div_nonneg hε.le hδ.le⟩
  have hκ_lt : κ < 1 := by
    change (ε / δ : ℝ) < 1
    exact (div_lt_one hδ).mpr hεδ
  have hContract : ContractingWith κ (hMaps.restrict Φ B B) := by
    refine ⟨hκ_lt, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖Φ u - Φ v‖ ≤ (ε / δ) * ‖u - v‖
    have hau_R : ‖a i + u‖ ≤ R :=
      (IsUltrametricDist.norm_add_le_max (a i) u).trans (max_le hRa (hu.trans hRε))
    have hav_R : ‖a i + v‖ ≤ R :=
      (IsUltrametricDist.norm_add_le_max (a i) v).trans (max_le hRa (hv.trans hRε))
    rw [show Φ u - Φ v = -(Rrem u - Rrem v) -
      c⁻¹ * ((g - monicSplitProd a).eval (a i + u) - (g - monicSplitProd a).eval (a i + v)) by
      dsimp [Φ]
      ring]
    rw [sub_eq_add_neg, ← neg_add, norm_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hRrem_lip u v hu hv) ?_)
    rw [norm_mul]
    have hlip := norm_eval_sub_eval_sub_le hf_deg hg_deg hR1 hau_R hav_R
    rw [show (a i + u) - (a i + v) = u - v by ring] at hlip
    calc
      ‖c⁻¹‖ * ‖(g - monicSplitProd a).eval (a i + u) - (g - monicSplitProd a).eval (a i + v)‖
          ≤ (‖c⁻¹‖ * (maxCoeffDist (monicSplitProd a) g * R ^ d)) * ‖u - v‖ :=
        (mul_le_mul_of_nonneg_left hlip (norm_nonneg c⁻¹)).trans_eq (by ring)
      _ ≤ (ε / δ) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right
          (hpert_scale.trans (div_le_div_of_nonneg_left hε.le hδ (le_max_right 1 δ)))
          (norm_nonneg (u - v))
  have hComp : IsComplete B := Metric.isClosed_closedBall.isComplete
  obtain ⟨u₀, hu₀B, hu₀_fp, -, -⟩ :=
    hContract.exists_fixedPoint' hComp hMaps (Metric.mem_closedBall_self hε.le)
      (edist_ne_top 0 (Φ 0))
  refine ⟨a i + u₀, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hu₀B
    exact ⟨by simpa [add_sub_cancel_left] using hu₀B, (hfp_iff u₀).mp hu₀_fp⟩
  · rintro b ⟨hb_ball, hb_root⟩
    let u : K := b - a i
    have huB : u ∈ B := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hb_eq : a i + u = b := add_sub_cancel (a i) b
    have hsub_u : Function.IsFixedPt (hMaps.restrict Φ B B) ⟨u, huB⟩ :=
      Subtype.ext ((hfp_iff u).mpr (hb_eq.symm ▸ hb_root))
    have hsub_u0 : Function.IsFixedPt (hMaps.restrict Φ B B) ⟨u₀, hu₀B⟩ := Subtype.ext hu₀_fp
    have hu_eq : u = u₀ := congrArg Subtype.val (hContract.fixedPoint_unique' hsub_u hsub_u0)
    rw [← hb_eq, hu_eq]

/-- **Quantitative Totally Split Monic Stability**: Let `f = monicSplitProd a` over a complete
ultrametric field `K` with pairwise root separation `δ ≤ ‖a i - a j‖` (`i ≠ j`), `0 < ε < δ`,
and `R ≥ max 1 (max_i ‖a i‖, ε)`. Every monic degree-`d` polynomial `g : Polynomial K` with
`maxCoeffDist (monicSplitProd a) g * R ^ d ≤ ε * δ ^ (d - 1) / max 1 δ` factors completely as
`g = monicSplitProd b` for `d` pairwise `δ`-separated roots `b : Fin d → K` satisfying
`‖b i - a i‖ ≤ ε` for every `i : Fin d`, and therefore splits completely over `K`. -/
theorem totallySplit_perturbation {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {d : ℕ} (a : Fin d → K) {δ ε R : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hsep : ∀ i j : Fin d, i ≠ j → δ ≤ ‖a i - a j‖)
    (hR1 : 1 ≤ R) (hRa : ∀ i : Fin d, ‖a i‖ ≤ R) (hRε : ε ≤ R)
    {g : Polynomial K} (hg_monic : g.Monic) (hg_deg : g.natDegree = d)
    (hdist : maxCoeffDist (monicSplitProd a) g * R ^ d ≤ ε * δ ^ (d - 1) / max 1 δ) :
    ∃ b : Fin d → K,
      (∀ i : Fin d, ‖b i - a i‖ ≤ ε) ∧
      (∀ i j : Fin d, i ≠ j → δ ≤ ‖b i - b j‖) ∧
      Function.Injective b ∧
      (∀ i : Fin d, g.IsRoot (b i)) ∧
      g = monicSplitProd b ∧
      g.Splits := by
  have hex : ∀ i : Fin d, ∃ b : K, ‖b - a i‖ ≤ ε ∧ g.IsRoot b := fun i ↦ by
    obtain ⟨b, hb, -⟩ :=
      existsUnique_root_in_closedBall a i hε hεδ (fun j hj ↦ hsep i j hj.symm)
        hR1 (hRa i) hRε hg_deg.le hdist
    exact ⟨b, hb⟩
  choose b hb_ball hb_root using hex
  have hb_sep : ∀ i j : Fin d, i ≠ j → δ ≤ ‖b i - b j‖ := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have herr : ‖(a i - b i) + (b j - a j)‖ ≤ ε := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_sub_rev (a i) (b i)]
      exact max_le (hb_ball i) (hb_ball j)
    have hle : ‖a i - a j‖ < δ := by
      rw [show a i - a j = ((a i - b i) + (b j - a j)) + (b i - b j) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (herr.trans_lt hεδ) hlt)
    exact (hle.trans_le (hsep i j hij)).false
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    by_contra hne
    have hpos : 0 < ‖b i - b j‖ := (hε.trans hεδ).trans_le (hb_sep i j hne)
    rw [hij, sub_self, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdvd : monicSplitProd b ∣ g := by
    rw [monicSplitProd_def]
    exact Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ Polynomial.pairwise_coprime_X_sub_C hb_inj hij)
      (fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hb_root i))
  have hdeg_le : g.natDegree ≤ (monicSplitProd b).natDegree := by
    rw [hg_deg, natDegree_monicSplitProd b]
  have hg_eq : g = monicSplitProd b := by
    simpa [hg_monic.leadingCoeff] using
      Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
        (monic_monicSplitProd b) hdvd hdeg_le
  exact ⟨b, hb_ball, hb_sep, hb_inj, hb_root, hg_eq, hg_eq ▸ splits_monicSplitProd b⟩

/-- **Topological Openness of Separable Totally Split Monic Polynomials**: For any injective root
tuple `a : Fin d → K` over a complete ultrametric field `K` and any ball radius `ε > 0`, there
exists `η > 0` such that every monic degree-`d` polynomial `g` with
`maxCoeffDist (monicSplitProd a) g < η` splits completely into `d` distinct linear factors over
`K` with roots inside `closedBall (a i) ε`. -/
theorem exists_pos_radius_totallySplit {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {d : ℕ} {a : Fin d → K} (ha : Function.Injective a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η > 0, ∀ g : Polynomial K, g.Monic → g.natDegree = d →
      maxCoeffDist (monicSplitProd a) g < η →
      ∃ b : Fin d → K,
        (∀ i : Fin d, ‖b i - a i‖ ≤ ε) ∧
        Function.Injective b ∧
        g = monicSplitProd b ∧
        g.Splits := by
  let P : Finset (Fin d × Fin d) := Finset.univ.filter (fun q ↦ q.1 ≠ q.2)
  have hex_δ : ∃ δ > 0, ∀ i j : Fin d, i ≠ j → δ ≤ ‖a i - a j‖ := by
    rcases P.eq_empty_or_nonempty with hP | hP
    · exact ⟨1, zero_lt_one, fun i j hij ↦ False.elim (Finset.notMem_empty (i, j)
        (hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩))⟩
    · exact ⟨P.inf' hP (fun q ↦ ‖a q.1 - a q.2‖),
        (Finset.lt_inf'_iff hP).mpr fun q hq ↦
          norm_sub_pos_iff.mpr (ha.ne (Finset.mem_filter.mp hq).2),
        fun i j hij ↦ Finset.inf'_le (f := fun q : Fin d × Fin d ↦ ‖a q.1 - a q.2‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)⟩
  obtain ⟨δ, hδ, hsep⟩ := hex_δ
  let ε' : ℝ := min ε (δ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hδ)
  have hε'δ : ε' < δ := (min_le_right ε (δ / 2)).trans_lt (half_lt_self hδ)
  let R : ℝ := max 1 (max (((Finset.univ : Finset (Fin d)).sup fun i ↦ ‖a i‖₊ : ℝ≥0) : ℝ) ε')
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hRa : ∀ i : Fin d, ‖a i‖ ≤ R := fun i ↦
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖a j‖₊) (Finset.mem_univ i))).trans
      ((le_max_left _ ε').trans (le_max_right 1 _))
  let η : ℝ := (ε' * δ ^ (d - 1) / max 1 δ) / R ^ d
  have hη_pos : 0 < η := div_pos
    (div_pos (mul_pos hε'_pos (pow_pos hδ (d - 1))) (zero_lt_one.trans_le (le_max_left 1 δ)))
    (pow_pos hR0 d)
  refine ⟨η, hη_pos, fun g hg_monic hg_deg hlt ↦ ?_⟩
  obtain ⟨b, hb_ball, -, hb_inj, -, hg_eq, hg_sp⟩ :=
    totallySplit_perturbation a hε'_pos hε'δ hsep hR1 hRa
      ((le_max_right _ ε').trans (le_max_right 1 _)) hg_monic hg_deg
      ((lt_div_iff₀ (pow_pos hR0 d)).mp hlt).le
  exact ⟨b, fun i ↦ (hb_ball i).trans (min_le_left ε (δ / 2)), hb_inj, hg_eq, hg_sp⟩

/-! ### 4. Concrete `p`-adic Witnesses and Inseparable Sharpness Counterexample -/

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma monic_and_natDegree_quad {R : Type*} [CommRing R] [Nontrivial R] (u v : R) :
    (Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C v).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 2 := by
  have hdeg_lt :
      (Polynomial.C u * Polynomial.X + Polynomial.C v).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
    calc
      (Polynomial.C u * Polynomial.X + Polynomial.C v).degree
          ≤ max (Polynomial.C u * Polynomial.X).degree (Polynomial.C v).degree :=
        Polynomial.degree_add_le _ _
      _ ≤ 1 := max_le (Polynomial.degree_C_mul_X_le u)
          (Polynomial.degree_C_le.trans zero_le_one)
      _ < 2 := by decide
      _ = (Polynomial.X ^ 2 : Polynomial R).degree := (Polynomial.degree_X_pow 2).symm
  rw [add_assoc]
  exact ⟨by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt]
      exact (Polynomial.monic_X_pow 2).leadingCoeff,
    by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]⟩

private lemma padic_two_roots_sep {p : ℕ} [Fact (Nat.Prime p)] (r : ℤ)
    (h2r : ¬ (p : ℤ) ∣ 2 * r) :
    (∀ i j : Fin 2, i ≠ j → (1 : ℝ) ≤ ‖(![(r : ℚ_[p]), -(r : ℚ_[p])] : Fin 2 → ℚ_[p]) i -
      (![(r : ℚ_[p]), -(r : ℚ_[p])] : Fin 2 → ℚ_[p]) j‖) ∧
    (∀ i : Fin 2, ‖(![(r : ℚ_[p]), -(r : ℚ_[p])] : Fin 2 → ℚ_[p]) i‖ ≤ 1) := by
  have hnorm_2r : ‖((2 * r : ℤ) : ℚ_[p])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one (2 * r))
      (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp h2r))
  have hr_le : ‖(r : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one r
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · fin_cases j
      · exact (hij rfl).elim
      · change (1 : ℝ) ≤ ‖(r : ℚ_[p]) - -(r : ℚ_[p])‖
        have hdiff : (r : ℚ_[p]) - -(r : ℚ_[p]) = ((2 * r : ℤ) : ℚ_[p]) := by
          push_cast
          ring
        rw [hdiff, hnorm_2r]
    · fin_cases j
      · change (1 : ℝ) ≤ ‖-(r : ℚ_[p]) - (r : ℚ_[p])‖
        have hdiff : -(r : ℚ_[p]) - (r : ℚ_[p]) = -((2 * r : ℤ) : ℚ_[p]) := by
          push_cast
          ring
        rw [hdiff, norm_neg, hnorm_2r]
      · exact (hij rfl).elim
  · fin_cases i
    · simpa using hr_le
    · simpa using hr_le

/-- Concrete `3`-adic perturbed quadratic `(X ^ 2 - 1) + (9 X + 9)` over `ℚ_[3]`. -/
def padicThreePerturbedQuad : Polynomial ℚ_[3] :=
  (Polynomial.X ^ 2 - 1) + (Polynomial.C 9 * Polynomial.X + Polynomial.C 9)

/-- Unfolding identity for `padicThreePerturbedQuad`. -/
theorem padicThreePerturbedQuad_def :
    padicThreePerturbedQuad =
      (Polynomial.X ^ 2 - 1) + (Polynomial.C 9 * Polynomial.X + Polynomial.C 9) :=
  rfl

/-- Exact `3`-adic coefficient distance
`maxCoeffDist (X ^ 2 - 1) padicThreePerturbedQuad = 1 / 9`. -/
theorem maxCoeffDist_padicThreePerturbedQuad :
    maxCoeffDist (Polynomial.X ^ 2 - 1 : Polynomial ℚ_[3]) padicThreePerturbedQuad =
      (9 : ℝ)⁻¹ := by
  have h9 : ‖(9 : ℚ_[3])‖ = (9 : ℝ)⁻¹ := by
    rw [show (9 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) ^ (2 : ℕ) by norm_num, Padic.norm_p_pow]
    norm_num
  refine le_antisymm ((maxCoeffDist_le_iff (by positivity)).mpr fun i ↦ ?_) ?_
  · rw [padicThreePerturbedQuad_def]
    rcases i with _ | _ | i
    · simpa [norm_neg] using h9.le
    · simpa [norm_neg] using h9.le
    · simp
  · have h0 := norm_coeff_sub_le_maxCoeffDist
      (Polynomial.X ^ 2 - 1 : Polynomial ℚ_[3]) padicThreePerturbedQuad 0
    have hcoeff :
        (Polynomial.X ^ 2 - 1 : Polynomial ℚ_[3]).coeff 0 - padicThreePerturbedQuad.coeff 0 =
          -(9 : ℚ_[3]) := by
      rw [padicThreePerturbedQuad_def]
      simp
    rwa [hcoeff, norm_neg, h9] at h0

/-- Concrete `ℚ_[3]` witness: `(X ^ 2 - 1) + (9 X + 9)` splits completely over `ℚ_[3]` into two
distinct linear factors with roots within `1 / 3` of `1` and `-1`. -/
theorem padicThreePerturbedQuad_splits_in_balls :
    ∃ b : Fin 2 → ℚ_[3],
      (∀ i : Fin 2, ‖b i - (![1, -1] : Fin 2 → ℚ_[3]) i‖ ≤ (3 : ℝ)⁻¹) ∧
      Function.Injective b ∧
      padicThreePerturbedQuad = monicSplitProd b ∧
      padicThreePerturbedQuad.Splits := by
  let a : Fin 2 → ℚ_[3] := ![1, -1]
  have hf_eq : monicSplitProd a = (Polynomial.X ^ 2 - 1 : Polynomial ℚ_[3]) := by
    rw [monicSplitProd_succ, monicSplitProd_succ, monicSplitProd_zero]
    simp [a]
    ring
  obtain ⟨hsep, hRa⟩ := padic_two_roots_sep (p := 3) 1 (by decide)
  have hg_eq :
      padicThreePerturbedQuad =
        Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X + Polynomial.C 8 := by
    rw [padicThreePerturbedQuad_def, Polynomial.C_ofNat 9, Polynomial.C_ofNat 8]
    ring
  obtain ⟨hg_monic, hg_deg⟩ := hg_eq ▸ monic_and_natDegree_quad (9 : ℚ_[3]) (8 : ℚ_[3])
  have hdist :
      maxCoeffDist (monicSplitProd a) padicThreePerturbedQuad * (1 : ℝ) ^ 2 ≤
        (3 : ℝ)⁻¹ * (1 : ℝ) ^ (2 - 1) / max 1 1 := by
    rw [hf_eq, maxCoeffDist_padicThreePerturbedQuad]
    norm_num
  obtain ⟨b, hb_ball, -, hb_inj, -, hb_prod, hb_sp⟩ :=
    totallySplit_perturbation a (ε := (3 : ℝ)⁻¹) (δ := 1) (R := 1) (by norm_num) (by norm_num)
      (by simpa [a] using hsep) le_rfl (by simp [a] at hRa ⊢) (by norm_num) hg_monic hg_deg hdist
  exact ⟨b, hb_ball, hb_inj, hb_prod, hb_sp⟩

/-- Concrete `5`-adic perturbed quadratic `(X ^ 2 - 4) + (5 X + 5) = X ^ 2 + 5 X + 1` over
`ℚ_[5]` (irreducible over `ℚ`, discriminant `21`). -/
def padicFivePerturbedQuad : Polynomial ℚ_[5] :=
  (Polynomial.X ^ 2 - Polynomial.C 4) + (Polynomial.C 5 * Polynomial.X + Polynomial.C 5)

/-- Unfolding identity for `padicFivePerturbedQuad`. -/
theorem padicFivePerturbedQuad_def :
    padicFivePerturbedQuad =
      (Polynomial.X ^ 2 - Polynomial.C 4) + (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) :=
  rfl

/-- Exact `5`-adic coefficient distance
`maxCoeffDist (X ^ 2 - C 4) padicFivePerturbedQuad = 1 / 5`. -/
theorem maxCoeffDist_padicFivePerturbedQuad :
    maxCoeffDist (Polynomial.X ^ 2 - Polynomial.C 4 : Polynomial ℚ_[5]) padicFivePerturbedQuad =
      (5 : ℝ)⁻¹ := by
  have h5 : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := Padic.norm_p
  refine le_antisymm ((maxCoeffDist_le_iff (by positivity)).mpr fun i ↦ ?_) ?_
  · rw [padicFivePerturbedQuad_def]
    rcases i with _ | _ | i
    · simpa [norm_neg] using h5.le
    · simpa [norm_neg] using h5.le
    · simp
  · have h1 := norm_coeff_sub_le_maxCoeffDist
      (Polynomial.X ^ 2 - Polynomial.C 4 : Polynomial ℚ_[5]) padicFivePerturbedQuad 1
    have hcoeff :
        (Polynomial.X ^ 2 - Polynomial.C 4 : Polynomial ℚ_[5]).coeff 1 -
          padicFivePerturbedQuad.coeff 1 = -(5 : ℚ_[5]) := by
      rw [padicFivePerturbedQuad_def]
      simp
    rwa [hcoeff, norm_neg, h5] at h1

/-- Concrete `ℚ_[5]` witness: `(X ^ 2 - 4) + (5 X + 5)` splits completely over `ℚ_[5]` into two
distinct linear factors with roots within `1 / 5` of `2` and `-2`. -/
theorem padicFivePerturbedQuad_splits_in_balls :
    ∃ b : Fin 2 → ℚ_[5],
      (∀ i : Fin 2, ‖b i - (![2, -2] : Fin 2 → ℚ_[5]) i‖ ≤ (5 : ℝ)⁻¹) ∧
      Function.Injective b ∧
      padicFivePerturbedQuad = monicSplitProd b ∧
      padicFivePerturbedQuad.Splits := by
  let a : Fin 2 → ℚ_[5] := ![2, -2]
  have hf_eq : monicSplitProd a = (Polynomial.X ^ 2 - Polynomial.C 4 : Polynomial ℚ_[5]) := by
    rw [monicSplitProd_succ, monicSplitProd_succ, monicSplitProd_zero]
    simp [a, Polynomial.C_ofNat]
    ring
  obtain ⟨hsep, hRa⟩ := padic_two_roots_sep (p := 5) 2 (by decide)
  have hg_eq :
      padicFivePerturbedQuad =
        Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 1 := by
    rw [padicFivePerturbedQuad_def, Polynomial.C_ofNat 4, Polynomial.C_ofNat 5,
      map_one Polynomial.C]
    ring
  obtain ⟨hg_monic, hg_deg⟩ := hg_eq ▸ monic_and_natDegree_quad (5 : ℚ_[5]) (1 : ℚ_[5])
  have hdist :
      maxCoeffDist (monicSplitProd a) padicFivePerturbedQuad * (1 : ℝ) ^ 2 ≤
        (5 : ℝ)⁻¹ * (1 : ℝ) ^ (2 - 1) / max 1 1 := by
    rw [hf_eq, maxCoeffDist_padicFivePerturbedQuad]
    norm_num
  obtain ⟨b, hb_ball, -, hb_inj, -, hb_prod, hb_sp⟩ :=
    totallySplit_perturbation a (ε := (5 : ℝ)⁻¹) (δ := 1) (R := 1) (by norm_num) (by norm_num)
      (by simpa [a] using hsep) le_rfl (by simpa [a] using hRa) (by norm_num) hg_monic hg_deg hdist
  exact ⟨b, hb_ball, hb_inj, hb_prod, hb_sp⟩

private lemma no_square_eq_prime_odd_pow {p : ℕ} [hp : Fact (Nat.Prime p)] (k : ℕ) (x : ℚ_[p]) :
    x ^ 2 ≠ (p : ℚ_[p]) ^ (2 * k + 1) := by
  intro heq
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hx_ne : x ≠ 0 := fun hx0 ↦
    pow_ne_zero (2 * k + 1) hp_ne (by rw [← heq, hx0, zero_pow two_ne_zero])
  have hval := congrArg Padic.valuation heq
  rw [Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_p] at hval
  omega

private lemma irreducible_X_sq_sub_prime {p : ℕ} [Fact (Nat.Prime p)] :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (p : ℚ_[p])) := by
  let f : Polynomial ℚ_[p] := Polynomial.X ^ 2 - Polynomial.C (p : ℚ_[p])
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (p : ℚ_[p]) two_ne_zero
  have hf_deg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (p : ℚ_[p]))
  have hf_ne_one : f ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1
    rw [hf_deg, Polynomial.natDegree_one] at hd
    omega
  rw [Polynomial.Monic.irreducible_iff_degree_lt hf_monic hf_ne_one]
  intro q hq_deg hq_dvd
  rw [hf_deg] at hq_deg
  have hq_ne : q ≠ 0 := fun h0 ↦ hf_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ hq_dvd))
  rcases lt_or_eq_of_le hq_deg with hlt | heq1
  · have h0le : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq_ne
    rcases q_deg_eq : q.degree with _ | n
    · rw [q_deg_eq] at h0le
      exact (not_le_of_gt (WithBot.bot_lt_coe 0) h0le).elim
    · rw [q_deg_eq] at hlt
      have hn0 : n = 0 := Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (q_deg_eq.trans (hn0 ▸ rfl))
  · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one heq1
    have hf_root : f.eval x = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hq_dvd hx
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hf_root
    exact (no_square_eq_prime_odd_pow (p := p) 0 x (by simpa using hf_root)).elim

private lemma ramified_prime_krasner_witness {p : ℕ} [hp : Fact (Nat.Prime p)] (hp_odd : p ≠ 2) :
    ∃ α β : PadicAlgCl p,
      α ^ 2 = (p : PadicAlgCl p) ∧
      β ^ 2 + (p ^ 2 : PadicAlgCl p) * β = (p : PadicAlgCl p) ∧
      ℚ_[p]⟮α⟯ = ℚ_[p]⟮β⟯ ∧
      Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ = 2 ∧
      Module.finrank ℚ_[p] ℚ_[p]⟮β⟯ = 2 := by
  let f : Polynomial ℚ_[p] := Polynomial.X ^ 2 - Polynomial.C (p : ℚ_[p])
  let g : Polynomial ℚ_[p] :=
    Polynomial.X ^ 2 + Polynomial.C ((p : ℚ_[p]) ^ 2) * Polynomial.X + Polynomial.C (-(p : ℚ_[p]))
  have hf_irr : Irreducible f := irreducible_X_sq_sub_prime
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (p : ℚ_[p]) two_ne_zero
  have hf_deg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (p : ℚ_[p]))
  obtain ⟨hg_monic, hg_deg⟩ := monic_and_natDegree_quad ((p : ℚ_[p]) ^ 2) (-(p : ℚ_[p]))
  have hfL_deg : (f.map (algebraMap ℚ_[p] (PadicAlgCl p))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective,
      Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    decide
  have hgL_deg : (g.map (algebraMap ℚ_[p] (PadicAlgCl p))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective,
      Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
    decide
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_root _ hfL_deg
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hgL_deg
  have hα₀_sq : α₀ ^ 2 = (p : PadicAlgCl p) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hα₀
    simpa [f, sub_eq_zero] using hα₀
  have hβ_eq : β ^ 2 + (p ^ 2 : PadicAlgCl p) * β = (p : PadicAlgCl p) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hβ_root
    dsimp [g] at hβ_root
    rw [map_neg] at hβ_root
    simpa [← sub_eq_add_neg, sub_eq_zero] using hβ_root
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_norm_alg : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]
  have hβ_le_one : ‖β‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heq_β : β ^ 2 = (p : PadicAlgCl p) - (p ^ 2 : PadicAlgCl p) * β :=
      eq_sub_of_add_eq hβ_eq
    have hrhs : ‖(p : PadicAlgCl p) - (p ^ 2 : PadicAlgCl p) * β‖ < ‖β‖ ^ 2 := by
      refine (norm_sub_le_max_ultra _ _).trans_lt (max_lt ?_ ?_)
      · rw [hp_norm_alg]
        exact (inv_lt_one_of_one_lt₀ hp_gt1).trans (one_lt_pow₀ hgt two_ne_zero)
      · rw [norm_mul, norm_pow, hp_norm_alg]
        have hp2_lt : ((p : ℝ)⁻¹) ^ 2 < 1 :=
          pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1) two_ne_zero
        exact (mul_lt_mul_of_pos_right hp2_lt (zero_lt_one.trans hgt)).trans (by nlinarith)
    rw [← heq_β, norm_pow] at hrhs
    exact lt_irrefl _ hrhs
  have hprod_norm : ‖β - α₀‖ * ‖β - (-α₀)‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
    have hprod_diff : (β - α₀) * (β + α₀) = -(p ^ 2 : PadicAlgCl p) * β := by
      calc
        (β - α₀) * (β + α₀) = β ^ 2 - α₀ ^ 2 := by ring
        _ = ((p : PadicAlgCl p) - (p ^ 2 : PadicAlgCl p) * β) - (p : PadicAlgCl p) := by
          rw [eq_sub_of_add_eq hβ_eq, hα₀_sq]
        _ = -(p ^ 2 : PadicAlgCl p) * β := by ring
    rw [sub_neg_eq_add, ← norm_mul, hprod_diff, norm_mul, norm_neg, norm_pow, hp_norm_alg]
    exact (mul_le_mul_of_nonneg_left hβ_le_one (by positivity)).trans_eq (mul_one _)
  have hchoose : ‖β - α₀‖ ≤ (p : ℝ)⁻¹ ∨ ‖β - (-α₀)‖ ≤ (p : ℝ)⁻¹ := by
    by_contra hboth
    push Not at hboth
    have hmul : ((p : ℝ)⁻¹) ^ 2 < ‖β - α₀‖ * ‖β - (-α₀)‖ := by
      rw [sq]
      exact mul_lt_mul'' hboth.1 hboth.2 (by positivity) (by positivity)
    exact (hmul.trans_le hprod_norm).false
  have h2_norm_p : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[p] (PadicAlgCl p)) 2, PadicAlgCl.norm_extends]
    have hle : ‖((2 : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one 2
    have hnlt : ¬ ‖((2 : ℤ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]
      exact fun hdvd ↦ hp_odd
        (le_antisymm (Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hdvd)) hp.out.two_le)
    push_cast at hle hnlt
    exact le_antisymm hle (not_lt.mp hnlt)
  let α : PadicAlgCl p := if ‖β - α₀‖ ≤ (p : ℝ)⁻¹ then α₀ else -α₀
  have hα_sq : α ^ 2 = (p : PadicAlgCl p) := by
    dsimp [α]
    split_ifs
    · exact hα₀_sq
    · rw [neg_sq, hα₀_sq]
  have hclose_p : ‖β - α‖ ≤ (p : ℝ)⁻¹ := by
    dsimp [α]
    split_ifs with hif
    · exact hif
    · exact hchoose.resolve_left hif
  have hα_gt : (p : ℝ)⁻¹ < ‖α‖ := by
    have hsq_lt : ((p : ℝ)⁻¹) ^ 2 < ‖α‖ ^ 2 := by
      rw [← norm_pow, hα_sq, hp_norm_alg]
      exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1) (by decide)
    nlinarith [norm_nonneg α]
  have hmin_α : minpoly ℚ_[p] α = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr (by simp [f, hα_sq]) hf_monic).symm
  have hα_sep : IsSeparable ℚ_[p] α := by
    change (minpoly ℚ_[p] α).Separable
    rw [hmin_α]
    exact hf_irr.separable
  have hβ_aeval : Polynomial.aeval β g = 0 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hβ_root
  have hβ_int : IsIntegral ℚ_[p] β := ⟨g, hg_monic, hβ_aeval⟩
  have hdeg_β : (minpoly ℚ_[p] β).natDegree ≤ (minpoly ℚ_[p] α).natDegree := by
    rw [hmin_α, hf_deg, ← hg_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[p] β hβ_aeval) hg_monic.ne_zero
  have hconj_sep : ∀ α' : PadicAlgCl p, IsConjRoot ℚ_[p] α α' → α' ≠ α → ‖α‖ ≤ ‖α - α'‖ := by
    intro α' hconj hne
    have haev : Polynomial.aeval α' f = 0 := hmin_α ▸ hconj.aeval_eq_zero
    have hα'_sq : α' ^ 2 = α ^ 2 := by
      have h1 : α' ^ 2 = (p : PadicAlgCl p) := by simpa [f, sub_eq_zero] using haev
      rw [h1, hα_sq]
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp hα'_sq).resolve_left hne, sub_neg_eq_add, ← two_mul,
      norm_mul, h2_norm_p, one_mul]
  obtain ⟨heq_fld, hfr_eq, -⟩ :=
    krasner_adjoin_eq_complete hα_sep (IsAlgClosed.splits _) hβ_int hconj_sep
      (hclose_p.trans_lt hα_gt) hdeg_β
  have hfr_α : Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hα_sep.isIntegral, hmin_α, hf_deg]
  exact ⟨α, β, hα_sq, hβ_eq, heq_fld, hfr_α, hfr_eq.symm.trans hfr_α⟩

/-- Concrete degree-`2` ramified Krasner field-equality witness over `ℚ_[3]` in `PadicAlgCl 3`:
perturbing `X ^ 2 - 3` to `X ^ 2 + 9 X - 3` preserves the ramified quadratic field extension
`ℚ_[3]⟮α⟯ = ℚ_[3]⟮β⟯` of `finrank = 2`. -/
theorem padicThree_ramified_krasner_witness :
    ∃ α β : PadicAlgCl 3,
      α ^ 2 = (3 : PadicAlgCl 3) ∧
      β ^ 2 + (9 : PadicAlgCl 3) * β = (3 : PadicAlgCl 3) ∧
      ℚ_[3]⟮α⟯ = ℚ_[3]⟮β⟯ ∧
      Module.finrank ℚ_[3] ℚ_[3]⟮α⟯ = 2 ∧
      Module.finrank ℚ_[3] ℚ_[3]⟮β⟯ = 2 := by
  obtain ⟨α, β, hα, hβ, heq, hf1, hf2⟩ := ramified_prime_krasner_witness (p := 3) (by decide)
  exact ⟨α, β, hα, by simpa [(by norm_num : (3 : PadicAlgCl 3) ^ 2 = 9)] using hβ, heq, hf1, hf2⟩

/-- Concrete degree-`2` ramified Krasner field-equality witness over `ℚ_[5]` in `PadicAlgCl 5`:
perturbing `X ^ 2 - 5` to `X ^ 2 + 25 X - 5` preserves the ramified quadratic field extension
`ℚ_[5]⟮α⟯ = ℚ_[5]⟮β⟯` of `finrank = 2`. -/
theorem padicFive_ramified_krasner_witness :
    ∃ α β : PadicAlgCl 5,
      α ^ 2 = (5 : PadicAlgCl 5) ∧
      β ^ 2 + (25 : PadicAlgCl 5) * β = (5 : PadicAlgCl 5) ∧
      ℚ_[5]⟮α⟯ = ℚ_[5]⟮β⟯ ∧
      Module.finrank ℚ_[5] ℚ_[5]⟮α⟯ = 2 ∧
      Module.finrank ℚ_[5] ℚ_[5]⟮β⟯ = 2 := by
  obtain ⟨α, β, hα, hβ, heq, hf1, hf2⟩ := ramified_prime_krasner_witness (p := 5) (by decide)
  exact ⟨α, β, hα, by simpa [(by norm_num : (5 : PadicAlgCl 5) ^ 2 = 25)] using hβ, heq, hf1, hf2⟩

/-- Sharpness counterexample family `g_k(X) = X ^ 2 - 3 ^ (2 * k + 1)` over `ℚ_[3]` perturbing
the repeated-root totally split polynomial `X ^ 2 = monicSplitProd ![0, 0]`. -/
def inseparablePerturbThree (k : ℕ) : Polynomial ℚ_[3] :=
  Polynomial.X ^ 2 - Polynomial.C ((3 : ℚ_[3]) ^ (2 * k + 1))

/-- Unfolding identity for `inseparablePerturbThree`. -/
theorem inseparablePerturbThree_def (k : ℕ) :
    inseparablePerturbThree k =
      Polynomial.X ^ 2 - Polynomial.C ((3 : ℚ_[3]) ^ (2 * k + 1)) :=
  rfl

/-- Constant coefficient of `inseparablePerturbThree k`. -/
theorem inseparablePerturbThree_zero_coeff (k : ℕ) :
    (inseparablePerturbThree k).coeff 0 = -((3 : ℚ_[3]) ^ (2 * k + 1)) := by
  rw [inseparablePerturbThree_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (by decide), zero_sub, Polynomial.coeff_C_zero]

/-- Exact `3`-adic coefficient distance
`maxCoeffDist (X ^ 2) (inseparablePerturbThree k) = 3 ^ (-(2 * k + 1 : ℤ))`. -/
theorem maxCoeffDist_inseparablePerturbThree (k : ℕ) :
    maxCoeffDist (Polynomial.X ^ 2 : Polynomial ℚ_[3]) (inseparablePerturbThree k) =
      (3 : ℝ) ^ (-(2 * (k : ℤ) + 1)) := by
  have hnorm : ‖(3 : ℚ_[3]) ^ (2 * k + 1)‖ = (3 : ℝ) ^ (-(2 * (k : ℤ) + 1)) := by
    rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) from rfl, Padic.norm_p_pow]
    push_cast
    rfl
  refine le_antisymm ((maxCoeffDist_le_iff (by positivity)).mpr fun i ↦ ?_) ?_
  · rw [show (Polynomial.X ^ 2 : Polynomial ℚ_[3]).coeff i - (inseparablePerturbThree k).coeff i =
      (Polynomial.C ((3 : ℚ_[3]) ^ (2 * k + 1))).coeff i by
      rw [inseparablePerturbThree_def, Polynomial.coeff_sub]
      ring]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Polynomial.coeff_C_zero, hnorm]
    · rw [Polynomial.coeff_C_of_ne_zero hi, norm_zero]
      positivity
  · have h0 := norm_coeff_sub_le_maxCoeffDist
      (Polynomial.X ^ 2 : Polynomial ℚ_[3]) (inseparablePerturbThree k) 0
    have hsub0 :
        (Polynomial.X ^ 2 : Polynomial ℚ_[3]).coeff 0 - (inseparablePerturbThree k).coeff 0 =
          (3 : ℚ_[3]) ^ (2 * k + 1) := by
      rw [inseparablePerturbThree_zero_coeff, Polynomial.coeff_X_pow, ite_eq_right (by decide),
        zero_sub, neg_neg]
    rwa [hsub0, hnorm] at h0

/-- The perturbations `inseparablePerturbThree k` converge to `X ^ 2` in `maxCoeffDist` as
`k → ∞`. -/
theorem tendsto_maxCoeffDist_inseparablePerturbThree :
    Filter.Tendsto
      (fun k : ℕ ↦
        maxCoeffDist (Polynomial.X ^ 2 : Polynomial ℚ_[3]) (inseparablePerturbThree k))
      Filter.atTop (𝓝 0) := by
  have heq :
      (fun k : ℕ ↦
        maxCoeffDist (Polynomial.X ^ 2 : Polynomial ℚ_[3]) (inseparablePerturbThree k)) =
      fun k : ℕ ↦ (3 : ℝ)⁻¹ * ((9 : ℝ)⁻¹) ^ k := by
    ext k
    rw [maxCoeffDist_inseparablePerturbThree]
    have hexp : -(2 * (k : ℤ) + 1) = (-1 : ℤ) + (-2 : ℤ) * (k : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_neg_one, zpow_mul, zpow_natCast,
      show (3 : ℝ) ^ (-2 : ℤ) = (9 : ℝ)⁻¹ by norm_num]
  rw [heq, ← mul_zero (3 : ℝ)⁻¹]
  exact tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

/-- For every `k : ℕ` and every `x : ℚ_[3]`, `(inseparablePerturbThree k).eval x ≠ 0`. -/
theorem inseparablePerturbThree_eval_ne_zero (k : ℕ) (x : ℚ_[3]) :
    (inseparablePerturbThree k).eval x ≠ 0 := by
  rw [inseparablePerturbThree_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_ne_zero]
  exact no_square_eq_prime_odd_pow (p := 3) k x

/-- **Sharpness of Distinct-Root Separability**: Although `X ^ 2 = monicSplitProd ![0, 0]` splits
completely over `ℚ_[3]` and `maxCoeffDist (X ^ 2) (inseparablePerturbThree k) → 0`, for every
`k : ℕ` the perturbed monic quadratic `inseparablePerturbThree k` has **no root in `ℚ_[3]`**. -/
theorem inseparablePerturbThree_no_root :
    (Polynomial.X ^ 2 : Polynomial ℚ_[3]) = monicSplitProd (![0, 0] : Fin 2 → ℚ_[3]) ∧
    (Polynomial.X ^ 2 : Polynomial ℚ_[3]).Splits ∧
    (∀ k : ℕ, ¬ ∃ x : ℚ_[3], (inseparablePerturbThree k).IsRoot x) := by
  refine ⟨?_, Polynomial.Splits.X_pow 2, fun k ⟨x, hx⟩ ↦
    inseparablePerturbThree_eval_ne_zero k x hx⟩
  rw [monicSplitProd_succ, monicSplitProd_succ, monicSplitProd_zero]
  simp [sq]

/-- Consequently, `inseparablePerturbThree k` never splits over `ℚ_[3]` for any `k : ℕ`. -/
theorem not_splits_inseparablePerturbThree (k : ℕ) :
    ¬ (inseparablePerturbThree k).Splits := by
  intro hsp
  have hdeg_ne : (inseparablePerturbThree k).degree ≠ 0 := by
    rw [inseparablePerturbThree_def, Polynomial.degree_X_pow_sub_C (by decide)]
    decide
  obtain ⟨x, hx⟩ := Polynomial.Splits.exists_eval_eq_zero hsp hdeg_ne
  exact inseparablePerturbThree_eval_ne_zero k x hx

end NumberTheory.GaloisRepresentations.KrasnerPolynomial
