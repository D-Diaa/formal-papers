module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Low-Degree Polynomial MMSE and Correlation on Euclidean Space

This module develops the finite-dimensional $L^2(P)$ Hilbert-space theory of low-degree
polynomial estimation on joint measures $P$ on $\mathbb{R}^n \times \mathbb{R}^n$
(represented as `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`), where one estimates
the first coordinate $X = z.1$ using degree-$\le D$ multivariate polynomials in the second
coordinate $Y = z.2$:

1. **Core quantities**: `Statistics.polyEvalSnd`, `Statistics.polyCoordCorr`,
   `Statistics.polyCorr`, `Statistics.polyMMSE`, and `Statistics.trivialMMSE`, together with
   nonnegativity and degree monotonicity (`polyMMSE_anti_degree`, `polyCoordCorr_mono_degree`,
   `polyCorr_mono_degree`).
2. **Finite-dimensional $L^2(P)$ orthogonal projection**: `Statistics.lowDegreePolySubspace`,
   proved finite-dimensional via a linear map from a submodule of
   `MvPolynomial.restrictTotalDegree (Fin n) ℝ D`, yielding exact Pythagorean identities equating
   `polyCoordCorr`, `polyCorr`, and `polyMMSE` to norms and residual norms of
   `Submodule.starProjection`, as well as `polyMMSE_zero_eq_trivialMMSE`,
   `polyMMSE_le_trivialMMSE`, and `polyCorr_sq_add_trivialMMSE`.
3. **Independence characterization and canonical witnesses**: exact collapse under
   `IndepFun Prod.fst Prod.snd P`, linear-signal separation witnesses (`Y = X`) under both
   Rademacher and standard Gaussian laws (`polyMMSE P 0 = 1 > 0 = polyMMSE P 1`), and
   independent-noise witnesses (`X ⊥ Y`) in dimension 1.

## Main declarations

- `Statistics.polyEvalSnd`, `Statistics.polyCoordCorr`, `Statistics.polyCorr`,
  `Statistics.polyMMSE`, `Statistics.trivialMMSE`, `Statistics.lowDegreePolySubspace`.
- `Statistics.polyMMSE_nonneg`, `Statistics.polyCoordCorr_nonneg`, `Statistics.polyCorr_nonneg`,
  `Statistics.polyMMSE_anti_degree`, `Statistics.polyCoordCorr_mono_degree`,
  `Statistics.polyCorr_mono_degree`.
- `Statistics.polyCoordCorr_eq_norm_starProjection`,
  `Statistics.polyCorr_eq_sqrt_sum_norm_starProjection_sq`,
  `Statistics.polyMMSE_eq_sum_norm_sub_starProjection_sq`,
  `Statistics.polyCorr_sq_eq_sum_polyCoordCorr_sq`,
  `Statistics.polyMMSE_eq_sub_sum_polyCoordCorr_sq`,
  `Statistics.polyMMSE_eq_sub_polyCorr_sq`, `Statistics.polyMMSE_zero_eq_trivialMMSE`,
  `Statistics.polyMMSE_le_trivialMMSE`, `Statistics.polyCorr_sq_add_trivialMMSE`,
  `Statistics.polyMMSE_add_polyCorr_sq`, `Statistics.polyMMSE_eq_trivialMMSE_sub_polyCorr_sq`,
  `Statistics.trivialMMSE_sub_polyMMSE`.
- `Statistics.polyMMSE_eq_trivialMMSE_of_indepFun`,
  `Statistics.polyCoordCorr_eq_zero_of_indepFun`, `Statistics.polyCorr_eq_zero_of_indepFun`.
- `Statistics.rademacherDiagMeasure`, `Statistics.gaussianDiagMeasure`,
  `Statistics.rademacherProdMeasure`, `Statistics.exists_polyMMSE_one_lt_polyMMSE_zero`,
  `Statistics.exists_indep_polyCorr_zero_polyMMSE_eq_trivialMMSE`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Statistics

/-! ### Core Definitions -/

section CoreDefs

variable {n : ℕ}

/-- Evaluation of a multivariate polynomial `f : MvPolynomial (Fin n) ℝ` on the second component
of a pair `z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyEvalSnd (f : MvPolynomial (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval z.2.ofLp f

/-- Unapplied definitional unfolding of `Statistics.polyEvalSnd`. -/
lemma polyEvalSnd_def (f : MvPolynomial (Fin n) ℝ) :
    polyEvalSnd f = fun z ↦ MvPolynomial.eval z.2.ofLp f := by rfl

/-- Evaluation equation for `Statistics.polyEvalSnd`. -/
@[simp, grind =]
lemma polyEvalSnd_apply (f : MvPolynomial (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    polyEvalSnd f z = MvPolynomial.eval z.2.ofLp f := by rfl

private lemma polyEvalSnd_zero : polyEvalSnd (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  ext z; simp

private lemma polyEvalSnd_add (f g : MvPolynomial (Fin n) ℝ) :
    polyEvalSnd (f + g) = polyEvalSnd f + polyEvalSnd g := by
  ext z; simp

private lemma polyEvalSnd_neg (f : MvPolynomial (Fin n) ℝ) :
    polyEvalSnd (-f) = -polyEvalSnd f := by
  ext z; simp

private lemma polyEvalSnd_smul (c : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    polyEvalSnd (c • f) = c • polyEvalSnd f := by
  ext z; simp [Algebra.smul_def]

private lemma continuous_mvPolynomial_eval (f : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (continuous_apply i)

private lemma continuous_polyEvalSnd (f : MvPolynomial (Fin n) ℝ) :
    Continuous (polyEvalSnd f) :=
  (continuous_mvPolynomial_eval f).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- Maximum degree-`≤ D` polynomial correlation with the `i`-th coordinate of `z.1` under `P`. -/
noncomputable def polyCoordCorr
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (D : ℕ) (i : Fin n) : ℝ :=
  sSup {r : ℝ | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
    MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp g) 2 P ∧
    (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1) ∧
    r = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P}

/-- Definitional unfolding of `Statistics.polyCoordCorr`. -/
lemma polyCoordCorr_def
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (D : ℕ) (i : Fin n) :
    polyCoordCorr P D i =
      sSup {r : ℝ | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
        MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp g) 2 P ∧
        (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1) ∧
        r = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P} := by rfl

/-- Total degree-`≤ D` polynomial correlation between `z.1` and degree-`≤ D` polynomial estimators
in `z.2` under `P`. -/
noncomputable def polyCorr
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (D : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
    (∀ i, (f i).totalDegree ≤ D ∧
      MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
    (∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
    r = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P}

/-- Definitional unfolding of `Statistics.polyCorr`. -/
lemma polyCorr_def
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (D : ℕ) :
    polyCorr P D =
      sSup {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (f i).totalDegree ≤ D ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
        (∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
        r = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P} := by rfl

/-- Degree-`≤ D` polynomial minimum mean-square error for estimating `z.1` from `z.2` under `P`.
-/
noncomputable def polyMMSE
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (D : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
    (∀ i, (f i).totalDegree ≤ D ∧
      MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
    r = ∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i) - z.1 i) ^ 2 ∂P}

/-- Definitional unfolding of `Statistics.polyMMSE`. -/
lemma polyMMSE_def
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (D : ℕ) :
    polyMMSE P D =
      sInf {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (f i).totalDegree ≤ D ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
        r = ∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i) - z.1 i) ^ 2 ∂P} := by rfl

/-- Trivial (constant-predictor) minimum mean-square error `∫ z, ‖z.1 - ∫ w, w.1 ∂P‖ ^ 2 ∂P`. -/
noncomputable def trivialMMSE
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ z, ‖z.1 - ∫ w, w.1 ∂P‖ ^ 2 ∂P

/-- Definitional unfolding of `Statistics.trivialMMSE`. -/
lemma trivialMMSE_def
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    trivialMMSE P = ∫ z, ‖z.1 - ∫ w, w.1 ∂P‖ ^ 2 ∂P := by rfl

end CoreDefs

/-! ### Basic Bounds and Monotonicity in Degree -/

section BoundsAndMono

variable {n : ℕ}
variable (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

private lemma memLp_toLp_inner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
  rw [hfz, hgz, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]
  rfl

private lemma memLp_toLp_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, memLp_toLp_inner_eq hf hf]
  refine integral_congr_ae (ae_of_all μ fun z ↦ by ring)

private lemma memLp_toLp_sub_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ z, (f z - g z) ^ 2 ∂μ := by
  have hsub : hf.toLp f - hg.toLp g = (hf.sub hg).toLp (f - g) := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp,
      (hf.sub hg).coeFn_toLp] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  rw [hsub, memLp_toLp_norm_sq_eq (hf.sub hg)]
  rfl

private lemma real_sSup_nonneg_of_neg_mem {S : Set ℝ} (hSymm : ∀ r ∈ S, -r ∈ S) :
    0 ≤ sSup S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · obtain ⟨r, hr⟩ := hne
      have hpos : |r| ∈ S := by
        rcases le_total 0 r with hr0 | hr0
        · simpa [abs_of_nonneg hr0] using hr
        · simpa [abs_of_nonpos hr0] using hSymm r hr
      exact (abs_nonneg r).trans (le_csSup hbdd hpos)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma polyMMSE_bddBelow (D : ℕ) :
    BddBelow {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
      (∀ i, (f i).totalDegree ≤ D ∧
        MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
      r = ∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i) - z.1 i) ^ 2 ∂P} := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ sq_nonneg _

private lemma totalDegree_neg_le {n : ℕ} {g : MvPolynomial (Fin n) ℝ} {D : ℕ}
    (h : g.totalDegree ≤ D) : (-g).totalDegree ≤ D := by
  rw [← neg_one_smul ℝ g]
  exact (MvPolynomial.totalDegree_smul_le (-1) g).trans h

/-- The polynomial MMSE is always nonnegative. -/
theorem polyMMSE_nonneg (D : ℕ) : 0 ≤ polyMMSE P D := by
  rw [polyMMSE_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨f, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ sq_nonneg _

/-- The coordinatewise polynomial correlation is always nonnegative. -/
theorem polyCoordCorr_nonneg (D : ℕ) (i : Fin n) : 0 ≤ polyCoordCorr P D i := by
  rw [polyCoordCorr_def]
  refine real_sSup_nonneg_of_neg_mem ?_
  rintro r ⟨g, hgdeg, hgmem, hgnorm, rfl⟩
  refine ⟨-g, totalDegree_neg_le hgdeg,
    by simpa only [← polyEvalSnd_apply, polyEvalSnd_neg] using hgmem.neg,
    by simpa only [map_neg, neg_sq] using hgnorm, by simp [neg_mul, integral_neg]⟩

/-- The total polynomial correlation is always nonnegative. -/
theorem polyCorr_nonneg (D : ℕ) : 0 ≤ polyCorr P D := by
  rw [polyCorr_def]
  refine real_sSup_nonneg_of_neg_mem ?_
  rintro r ⟨f, hf, hfnorm, rfl⟩
  refine ⟨fun i ↦ -f i, fun i ↦
    ⟨totalDegree_neg_le (hf i).1,
      by simpa only [← polyEvalSnd_apply, polyEvalSnd_neg] using (hf i).2.neg⟩,
    by simpa only [map_neg, neg_sq] using hfnorm,
    by simp [neg_mul, integral_neg, Finset.sum_neg_distrib]⟩

/-- Increasing the polynomial degree bound cannot increase `polyMMSE`. -/
theorem polyMMSE_anti_degree {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    polyMMSE P D₂ ≤ polyMMSE P D₁ := by
  rw [polyMMSE_def, polyMMSE_def]
  refine csInf_le_csInf (polyMMSE_bddBelow P D₂) ?_ ?_
  · refine ⟨_, fun _ ↦ 0, fun _ ↦ ⟨by simp, ?_⟩, rfl⟩
    have h0 : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval z.2.ofLp (0 : MvPolynomial (Fin n) ℝ)) = 0 := by
      ext z; simp
    rw [h0]
    exact MemLp.zero
  · rintro r ⟨f, hf, rfl⟩
    exact ⟨f, fun i ↦ ⟨(hf i).1.trans hD, (hf i).2⟩, rfl⟩

/-- Increasing the polynomial degree bound cannot decrease `polyCoordCorr`. -/
theorem polyCoordCorr_mono_degree {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {i : Fin n}
    (hx : MemLp (fun z ↦ z.1 i) 2 P) :
    polyCoordCorr P D₁ i ≤ polyCoordCorr P D₂ i := by
  rw [polyCoordCorr_def, polyCoordCorr_def]
  by_cases hne :
      {r : ℝ | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D₁ ∧
        MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp g) 2 P ∧
        (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1) ∧
        r = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P}.Nonempty
  · refine csSup_le_csSup ?_ hne ?_
    · refine ⟨‖hx.toLp _‖, ?_⟩
      rintro r ⟨g, _, hgmem, hgnorm, rfl⟩
      rw [← memLp_toLp_inner_eq hgmem hx]
      have hnorm : ‖hgmem.toLp _‖ = 1 := by
        have hsq : ‖hgmem.toLp _‖ ^ 2 = 1 := by
          rw [memLp_toLp_norm_sq_eq hgmem, hgnorm]
        nlinarith [norm_nonneg (hgmem.toLp _)]
      calc
        ⟪hgmem.toLp _, hx.toLp _⟫
          ≤ ‖hgmem.toLp _‖ * ‖hx.toLp _‖ := real_inner_le_norm _ _
        _ = ‖hx.toLp _‖ := by rw [hnorm, one_mul]
    · rintro r ⟨g, hgdeg, hgmem, hgnorm, rfl⟩
      exact ⟨g, hgdeg.trans hD, hgmem, hgnorm, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    simpa only [polyCoordCorr_def] using polyCoordCorr_nonneg P D₂ i

/-- Increasing the polynomial degree bound cannot decrease `polyCorr`. -/
theorem polyCorr_mono_degree {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyCorr P D₁ ≤ polyCorr P D₂ := by
  rw [polyCorr_def, polyCorr_def]
  by_cases hne :
      {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (f i).totalDegree ≤ D₁ ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
        (∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
        r = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P}.Nonempty
  · refine csSup_le_csSup ?_ hne ?_
    · refine ⟨Real.sqrt (∑ i : Fin n, ‖(hX i).toLp _‖ ^ 2), ?_⟩
      rintro r ⟨f, hf, hfnorm, rfl⟩
      have hterm : ∀ i : Fin n,
          ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P ≤
            ‖(hf i).2.toLp _‖ * ‖(hX i).toLp _‖ := fun i ↦ by
        rw [← memLp_toLp_inner_eq (hf i).2 (hX i)]
        exact real_inner_le_norm _ _
      calc
        ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P
          ≤ ∑ i : Fin n, ‖(hf i).2.toLp _‖ * ‖(hX i).toLp _‖ :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ ≤ Real.sqrt (∑ i : Fin n, ‖(hf i).2.toLp _‖ ^ 2) *
              Real.sqrt (∑ i : Fin n, ‖(hX i).toLp _‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = Real.sqrt (∑ i : Fin n, ‖(hX i).toLp _‖ ^ 2) := by
            have hsum1 : ∑ i : Fin n, ‖(hf i).2.toLp _‖ ^ 2 = 1 := by
              simp_rw [memLp_toLp_norm_sq_eq (hf _).2]
              exact hfnorm
            rw [hsum1, Real.sqrt_one, one_mul]
    · rintro r ⟨f, hf, hfnorm, rfl⟩
      exact ⟨f, fun i ↦ ⟨(hf i).1.trans hD, (hf i).2⟩, hfnorm, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    simpa only [polyCorr_def] using polyCorr_nonneg P D₂

end BoundsAndMono

/-! ### Finite-Dimensional Low-Degree Polynomial Subspace in $L^2(P)$ -/

section Subspace

variable {n : ℕ}
variable (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

private lemma memLp_polyEvalSnd_zero : MemLp (polyEvalSnd (0 : MvPolynomial (Fin n) ℝ)) 2 P := by
  rw [polyEvalSnd_zero]
  exact MemLp.zero

private lemma memLp_polyEvalSnd_add {f g : MvPolynomial (Fin n) ℝ}
    (hf : MemLp (polyEvalSnd f) 2 P) (hg : MemLp (polyEvalSnd g) 2 P) :
    MemLp (polyEvalSnd (f + g)) 2 P := by
  simpa only [polyEvalSnd_add] using hf.add hg

private lemma memLp_polyEvalSnd_smul (c : ℝ) {f : MvPolynomial (Fin n) ℝ}
    (hf : MemLp (polyEvalSnd f) 2 P) :
    MemLp (polyEvalSnd (c • f)) 2 P := by
  simpa only [polyEvalSnd_smul] using hf.const_smul c

/-- The subspace of `Lp ℝ 2 P` consisting of classes represented by degree-`≤ D` multivariate
polynomials in the second coordinate `z.2`. -/
noncomputable def lowDegreePolySubspace (D : ℕ) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {u : Lp ℝ 2 P | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
    ∃ hg : MemLp (polyEvalSnd g) 2 P, hg.toLp (polyEvalSnd g) = u}
  zero_mem' := ⟨0, by simp, memLp_polyEvalSnd_zero P, by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_polyEvalSnd_zero P).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with z h1 h2
    rw [h1, h2, polyEvalSnd_zero]⟩
  add_mem' := by
    rintro u v ⟨f, hfdeg, hfmem, rfl⟩ ⟨g, hgdeg, hgmem, rfl⟩
    refine ⟨f + g, (MvPolynomial.totalDegree_add f g).trans (max_le hfdeg hgdeg),
      memLp_polyEvalSnd_add P hfmem hgmem, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [(memLp_polyEvalSnd_add P hfmem hgmem).coeFn_toLp,
      Lp.coeFn_add (hfmem.toLp (polyEvalSnd f)) (hgmem.toLp (polyEvalSnd g)),
      hfmem.coeFn_toLp, hgmem.coeFn_toLp] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, polyEvalSnd_add, Pi.add_apply]
  smul_mem' := by
    rintro c u ⟨g, hgdeg, hgmem, rfl⟩
    refine ⟨c • g, (MvPolynomial.totalDegree_smul_le c g).trans hgdeg,
      memLp_polyEvalSnd_smul P c hgmem, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [(memLp_polyEvalSnd_smul P c hgmem).coeFn_toLp,
      Lp.coeFn_smul c (hgmem.toLp (polyEvalSnd g)), hgmem.coeFn_toLp] with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, polyEvalSnd_smul, Pi.smul_apply]

/-- Definitional characterization of membership in `Statistics.lowDegreePolySubspace`. -/
lemma lowDegreePolySubspace_def (D : ℕ) :
    (lowDegreePolySubspace P D : Set (Lp ℝ 2 P)) =
      {u : Lp ℝ 2 P | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
        ∃ hg : MemLp (polyEvalSnd g) 2 P, hg.toLp (polyEvalSnd g) = u} := by rfl

/-- Membership equivalence for `Statistics.lowDegreePolySubspace`. -/
@[simp, grind =]
lemma mem_lowDegreePolySubspace_iff {D : ℕ} {u : Lp ℝ 2 P} :
    u ∈ lowDegreePolySubspace P D ↔
      ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
        ∃ hg : MemLp (polyEvalSnd g) 2 P, hg.toLp (polyEvalSnd g) = u := by rfl

private lemma toLp_polyEvalSnd_mem {D : ℕ} {g : MvPolynomial (Fin n) ℝ}
    (hgdeg : g.totalDegree ≤ D) (hgmem : MemLp (polyEvalSnd g) 2 P) :
    hgmem.toLp (polyEvalSnd g) ∈ lowDegreePolySubspace P D :=
  ⟨g, hgdeg, hgmem, rfl⟩

private def restrictedMemLpSubmodule (D : ℕ) :
    Submodule ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ D) where
  carrier := {g | MemLp (polyEvalSnd (g : MvPolynomial (Fin n) ℝ)) 2 P}
  zero_mem' := memLp_polyEvalSnd_zero P
  add_mem' hf hg := memLp_polyEvalSnd_add P hf hg
  smul_mem' c _ hg := memLp_polyEvalSnd_smul P c hg

private noncomputable def restrictedToLp (D : ℕ) :
    restrictedMemLpSubmodule P D →ₗ[ℝ] Lp ℝ 2 P where
  toFun g := g.2.toLp (polyEvalSnd (g.1 : MvPolynomial (Fin n) ℝ))
  map_add' f g := by
    rw [Lp.ext_iff]
    filter_upwards [(f + g).2.coeFn_toLp,
      Lp.coeFn_add (f.2.toLp (polyEvalSnd (f.1 : MvPolynomial (Fin n) ℝ)))
        (g.2.toLp (polyEvalSnd (g.1 : MvPolynomial (Fin n) ℝ))),
      f.2.coeFn_toLp, g.2.coeFn_toLp] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    change polyEvalSnd ((f.1 : MvPolynomial (Fin n) ℝ) + (g.1 : MvPolynomial (Fin n) ℝ)) z =
      polyEvalSnd (f.1 : MvPolynomial (Fin n) ℝ) z +
        polyEvalSnd (g.1 : MvPolynomial (Fin n) ℝ) z
    rw [polyEvalSnd_add, Pi.add_apply]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [(c • g).2.coeFn_toLp,
      Lp.coeFn_smul c (g.2.toLp (polyEvalSnd (g.1 : MvPolynomial (Fin n) ℝ))),
      g.2.coeFn_toLp] with z h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    change polyEvalSnd (c • (g.1 : MvPolynomial (Fin n) ℝ)) z =
      c • polyEvalSnd (g.1 : MvPolynomial (Fin n) ℝ) z
    rw [polyEvalSnd_smul, Pi.smul_apply]

private lemma range_restrictedToLp_eq (D : ℕ) :
    LinearMap.range (restrictedToLp P D) = lowDegreePolySubspace P D := by
  ext u
  constructor
  · rintro ⟨⟨⟨g, hgdeg⟩, hgmem⟩, rfl⟩
    rw [MvPolynomial.mem_restrictTotalDegree] at hgdeg
    exact ⟨g, hgdeg, hgmem, rfl⟩
  · rintro ⟨g, hgdeg, hgmem, rfl⟩
    refine ⟨⟨⟨g, (MvPolynomial.mem_restrictTotalDegree (Fin n) D g).mpr hgdeg⟩, hgmem⟩, rfl⟩

/-- `Statistics.lowDegreePolySubspace P D` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalLowDegreePolySubspace (D : ℕ) :
    FiniteDimensional ℝ (lowDegreePolySubspace P D) := by
  rw [← range_restrictedToLp_eq P D]
  infer_instance

/-- `Statistics.lowDegreePolySubspace P D` admits an orthogonal projection in `Lp ℝ 2 P`. -/
instance instHasOrthogonalProjectionLowDegreePolySubspace (D : ℕ) :
    (lowDegreePolySubspace P D).HasOrthogonalProjection := by
  have : CompleteSpace (lowDegreePolySubspace P D) := FiniteDimensional.completeSpace ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

end Subspace

/-! ### Hilbert Projection Identities and Trivial MMSE -/

section ProjectionIdentities

variable {n : ℕ}
variable (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

private lemma memLp_polyEvalSnd_C [IsFiniteMeasure P] (c : ℝ) :
    MemLp (polyEvalSnd (MvPolynomial.C c : MvPolynomial (Fin n) ℝ)) 2 P := by
  have hEq : polyEvalSnd (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = fun _ ↦ c := by
    ext z; simp
  rw [hEq]
  exact memLp_const c

private lemma memLp_fst
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1) 2 P := by
  rw [memLp_two_iff_integrable_sq_norm continuous_fst.aestronglyMeasurable]
  have hpt : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1‖ ^ 2) =
      fun z ↦ ∑ i : Fin n, (z.1 i) ^ 2 := by
    ext z
    simp [PiLp.norm_sq_eq_of_L2]
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_sq

private lemma integral_fst_apply [IsFiniteMeasure P]
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) (i : Fin n) :
    (∫ z, z.1 ∂P) i = ∫ z, z.1 i ∂P := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1) P :=
    (memLp_fst P hX).integrable one_le_two
  simpa using (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint).symm

private lemma integral_norm_fst_sq
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    ∫ z, ‖z.1‖ ^ 2 ∂P = ∑ i : Fin n, ∫ z, (z.1 i) ^ 2 ∂P := by
  have hpt : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1‖ ^ 2) =
      fun z ↦ ∑ i : Fin n, (z.1 i) ^ 2 := by
    ext z
    simp [PiLp.norm_sq_eq_of_L2]
  rw [hpt, MeasureTheory.integral_finsetSum]
  intro i _
  exact (hX i).integrable_sq

private lemma starProjection_inner_eq (V : Submodule ℝ (Lp ℝ 2 P)) [V.HasOrthogonalProjection]
    (x u : Lp ℝ 2 P) (hu : u ∈ V) :
    ⟪u, x⟫ = ⟪u, V.starProjection x⟫ := by
  have hperp : ⟪u, x - V.starProjection x⟫ = 0 :=
    (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal x) u hu
  rw [inner_sub_right, sub_eq_zero] at hperp
  exact hperp

private lemma norm_sub_starProjection_le (V : Submodule ℝ (Lp ℝ 2 P)) [V.HasOrthogonalProjection]
    (x u : Lp ℝ 2 P) (hu : u ∈ V) :
    ‖x - V.starProjection x‖ ≤ ‖x - u‖ := by
  have horth : ⟪x - V.starProjection x, V.starProjection x - u⟫ = 0 := by
    rw [real_inner_comm]
    exact (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal x) _
      (V.sub_mem (V.starProjection_apply_mem x) hu)
  have hsplit : x - u = (x - V.starProjection x) + (V.starProjection x - u) := by abel
  have hsq : ‖x - u‖ ^ 2 = ‖x - V.starProjection x‖ ^ 2 + ‖V.starProjection x - u‖ ^ 2 := by
    rw [hsplit, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  nlinarith [norm_nonneg (x - V.starProjection x), norm_nonneg (x - u),
    sq_nonneg ‖V.starProjection x - u‖]

private lemma integral_C_inv_sqrt_sq [IsFiniteMeasure P] (hP0 : P ≠ 0) :
    ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (MvPolynomial.eval z.2.ofLp (MvPolynomial.C (Real.sqrt (P.real Set.univ))⁻¹)) ^ 2 ∂P =
      1 := by
  have hpos : 0 < P.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hP0) (measure_ne_top P Set.univ)
  have hsq : ((Real.sqrt (P.real Set.univ))⁻¹) ^ 2 * P.real Set.univ = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  simpa [smul_eq_mul, mul_comm] using hsq

/-- Coordinatewise low-degree correlation equals the $L^2(P)$-norm of the orthogonal
projection of `z.1 i` onto `Statistics.lowDegreePolySubspace P D`. -/
theorem polyCoordCorr_eq_norm_starProjection [IsFiniteMeasure P] {D : ℕ} {i : Fin n}
    (hx : MemLp (fun z ↦ z.1 i) 2 P) :
    polyCoordCorr P D i =
      ‖(lowDegreePolySubspace P D).starProjection (hx.toLp (fun z ↦ z.1 i))‖ := by
  set V := lowDegreePolySubspace P D
  let xi : Lp ℝ 2 P := hx.toLp (fun z ↦ z.1 i)
  let pi : Lp ℝ 2 P := V.starProjection xi
  have hpiMem : pi ∈ V := V.starProjection_apply_mem xi
  rw [polyCoordCorr_def]
  by_cases hP0 : P = 0
  · have hzero_int (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
        ∫ z, f z ∂P = 0 := by
      rw [hP0]
      simp
    have hnorm0 : ‖pi‖ = 0 := by
      rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, L2.inner_def, hzero_int]
    have hEmpty :
        {r : ℝ | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp g) 2 P ∧
          (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1) ∧
          r = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P} = ∅ := by
      ext r; simp [hP0]
    rw [hEmpty, Real.sSup_empty, hnorm0]
  · have hne :
        {r : ℝ | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp g) 2 P ∧
          (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1) ∧
          r = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P}.Nonempty := by
      let c := (Real.sqrt (P.real Set.univ))⁻¹
      refine ⟨_, MvPolynomial.C c, by simp, ?_, integral_C_inv_sqrt_sq P hP0, rfl⟩
      simpa only [← polyEvalSnd_apply] using memLp_polyEvalSnd_C P c
    have hUpper : ∀ r ∈
        {r : ℝ | ∃ g : MvPolynomial (Fin n) ℝ, g.totalDegree ≤ D ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp g) 2 P ∧
          (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1) ∧
          r = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P}, r ≤ ‖pi‖ := by
      rintro r ⟨g, hgdeg, hgmem, hgnorm, rfl⟩
      have hgmem' : MemLp (polyEvalSnd g) 2 P := by
        simpa only [polyEvalSnd_def] using hgmem
      let u := hgmem'.toLp (polyEvalSnd g)
      have hunorm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [memLp_toLp_norm_sq_eq hgmem']
          simpa only [polyEvalSnd_apply] using hgnorm
        nlinarith [norm_nonneg u]
      have hru : ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P = ⟪u, pi⟫ := by
        rw [← starProjection_inner_eq P V xi u (toLp_polyEvalSnd_mem P hgdeg hgmem'),
          memLp_toLp_inner_eq hgmem' hx]
        simp only [polyEvalSnd_apply]
      rw [hru]
      exact (real_inner_le_norm u pi).trans_eq (by rw [hunorm, one_mul])
    refine le_antisymm (csSup_le hne hUpper) ?_
    by_cases hpi0 : pi = 0
    · change ‖pi‖ ≤ _
      rw [hpi0, norm_zero]
      simpa only [polyCoordCorr_def] using polyCoordCorr_nonneg P D i
    · have hpiPos : 0 < ‖pi‖ := norm_pos_iff.mpr hpi0
      let u : Lp ℝ 2 P := (‖pi‖)⁻¹ • pi
      obtain ⟨g, hgdeg, hgmem, hgu⟩ := (mem_lowDegreePolySubspace_iff P).mp (V.smul_mem _ hpiMem)
      have hgnorm : ∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P = 1 := by
        have h1 : (∫ z, (MvPolynomial.eval z.2.ofLp g) ^ 2 ∂P) = ‖u‖ ^ 2 := by
          simp only [← polyEvalSnd_apply]
          rw [← memLp_toLp_norm_sq_eq hgmem, hgu]
        rw [h1]
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpiPos.le),
          inv_mul_cancel₀ hpiPos.ne', one_pow]
      have hr : ‖pi‖ = ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P := by
        have h1 : ∫ z, MvPolynomial.eval z.2.ofLp g * z.1 i ∂P = ⟪u, xi⟫ := by
          simp only [← polyEvalSnd_apply]
          rw [← memLp_toLp_inner_eq hgmem hx, hgu]
        rw [h1, starProjection_inner_eq P V xi u (V.smul_mem _ hpiMem)]
        dsimp [u]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hpiPos.ne', one_mul]
      exact le_csSup ⟨‖pi‖, hUpper⟩ ⟨g, hgdeg, hgmem, hgnorm, hr⟩

/-- Total degree-`≤ D` polynomial correlation equals the Euclidean norm of the coordinatewise
orthogonal projections onto `Statistics.lowDegreePolySubspace P D`. -/
theorem polyCorr_eq_sqrt_sum_norm_starProjection_sq [IsFiniteMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyCorr P D =
      Real.sqrt (∑ i : Fin n,
        ‖(lowDegreePolySubspace P D).starProjection ((hX i).toLp (fun z ↦ z.1 i))‖ ^ 2) := by
  set V := lowDegreePolySubspace P D
  let x : Fin n → Lp ℝ 2 P := fun i ↦ (hX i).toLp (fun z ↦ z.1 i)
  let p : Fin n → Lp ℝ 2 P := fun i ↦ V.starProjection (x i)
  let M : ℝ := Real.sqrt (∑ i : Fin n, ‖p i‖ ^ 2)
  have hpMem : ∀ i, p i ∈ V := fun i ↦ V.starProjection_apply_mem (x i)
  rw [polyCorr_def]
  by_cases hn0 : n = 0
  · subst hn0
    have hEmpty :
        {r : ℝ | ∃ f : Fin 0 → MvPolynomial (Fin 0) ℝ,
          (∀ i, (f i).totalDegree ≤ D ∧
            MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
          (∑ i : Fin 0, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
          r = ∑ i : Fin 0, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P} = ∅ := by
      ext r; simp
    rw [hEmpty, Real.sSup_empty]
    simp
  · have : NeZero n := ⟨hn0⟩
    by_cases hP0 : P = 0
    · have hEmpty :
          {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
            (∀ i, (f i).totalDegree ≤ D ∧
              MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
            (∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
            r = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P} = ∅ := by
        ext r; simp [hP0]
      have hnorm0 : ∀ i : Fin n, ‖p i‖ = 0 := fun i ↦ by
        have hp0 : p i = 0 := Lp.ext <| by
          rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
          conv_lhs => arg 1; rw [hP0]
          rfl
        rw [hp0, norm_zero]
      rw [hEmpty, Real.sSup_empty]
      dsimp only [M]
      change 0 = Real.sqrt (∑ i : Fin n, ‖p i‖ ^ 2)
      simp [hnorm0]
    · have hne :
          {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
            (∀ i, (f i).totalDegree ≤ D ∧
              MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
            (∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
            r = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P}.Nonempty := by
        let c := (Real.sqrt (P.real Set.univ))⁻¹
        let f0 : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ if i = 0 then MvPolynomial.C c else 0
        refine ⟨_, f0, fun i ↦ ⟨by by_cases hi : i = 0 <;> simp [f0, hi], ?_⟩, ?_, rfl⟩
        · by_cases hi : i = 0
          · simpa only [f0, hi, ↓reduceIte, ← polyEvalSnd_apply] using memLp_polyEvalSnd_C P c
          · simpa only [f0, hi, ↓reduceIte, ← polyEvalSnd_apply] using memLp_polyEvalSnd_zero P
        · have hterm : ∀ i : Fin n,
              ∫ z, (MvPolynomial.eval z.2.ofLp (f0 i)) ^ 2 ∂P = if i = 0 then 1 else 0 := by
            intro i
            by_cases hi : i = 0
            · simp only [f0, hi, ↓reduceIte]
              exact integral_C_inv_sqrt_sq P hP0
            · simp [f0, hi]
          simp [hterm]
      have hUpper : ∀ r ∈
          {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
            (∀ i, (f i).totalDegree ≤ D ∧
              MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
            (∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1) ∧
            r = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P}, r ≤ M := by
        rintro r ⟨f, hf, hfnorm, rfl⟩
        have hf' : ∀ i, MemLp (polyEvalSnd (f i)) 2 P := fun i ↦ by
          simpa only [polyEvalSnd_def] using (hf i).2
        let u : Fin n → Lp ℝ 2 P := fun i ↦ (hf' i).toLp (polyEvalSnd (f i))
        have huV : ∀ i, u i ∈ V := fun i ↦ toLp_polyEvalSnd_mem P (hf i).1 (hf' i)
        have hunormSq : ∑ i : Fin n, ‖u i‖ ^ 2 = 1 := by
          have hterm : ∀ i, ‖u i‖ ^ 2 = ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P :=
            fun i ↦ by
              rw [memLp_toLp_norm_sq_eq (hf' i)]
              simp only [polyEvalSnd_apply]
          simp_rw [hterm]
          exact hfnorm
        have hinner : ∀ i, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P = ⟪u i, p i⟫ := by
          intro i
          rw [← starProjection_inner_eq P V (x i) (u i) (huV i),
            memLp_toLp_inner_eq (hf' i) (hX i)]
          simp only [polyEvalSnd_apply]
        simp_rw [hinner]
        calc
          ∑ i : Fin n, ⟪u i, p i⟫
            ≤ ∑ i : Fin n, ‖u i‖ * ‖p i‖ := Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _
          _ ≤ Real.sqrt (∑ i : Fin n, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin n, ‖p i‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ = M := by rw [hunormSq, Real.sqrt_one, one_mul]
      refine le_antisymm (csSup_le hne hUpper) ?_
      by_cases hM0 : ∑ i : Fin n, ‖p i‖ ^ 2 = 0
      · have hMzero : M = 0 := by simp [M, hM0]
        change M ≤ _
        rw [hMzero]
        simpa only [polyCorr_def] using polyCorr_nonneg P D
      · have hMsqPos : 0 < ∑ i : Fin n, ‖p i‖ ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hM0)
        have hMPos : 0 < M := Real.sqrt_pos.mpr hMsqPos
        let u : Fin n → Lp ℝ 2 P := fun i ↦ M⁻¹ • p i
        have huV : ∀ i, u i ∈ V := fun i ↦ V.smul_mem _ (hpMem i)
        choose f hfdeg hfmem hfu using fun i ↦ (mem_lowDegreePolySubspace_iff P).mp (huV i)
        have hfnorm : ∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = 1 := by
          have hterm : ∀ i, ∫ z, (MvPolynomial.eval z.2.ofLp (f i)) ^ 2 ∂P = ‖u i‖ ^ 2 := by
            intro i
            simp only [← polyEvalSnd_apply]
            rw [← memLp_toLp_norm_sq_eq (hfmem i), hfu i]
          simp_rw [hterm]
          have hu_sq : ∀ i, ‖u i‖ ^ 2 = (M⁻¹) ^ 2 * ‖p i‖ ^ 2 := fun i ↦ by
            dsimp [u]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMPos.le), mul_pow]
          simp_rw [hu_sq, ← Finset.mul_sum]
          have hMsq : M ^ 2 = ∑ i : Fin n, ‖p i‖ ^ 2 := Real.sq_sqrt hMsqPos.le
          rw [← hMsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hMPos.ne')]
        have hMval : M = ∑ i : Fin n, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P := by
          have hterm : ∀ i, ∫ z, MvPolynomial.eval z.2.ofLp (f i) * z.1 i ∂P = ⟪u i, x i⟫ := by
            intro i
            simp only [← polyEvalSnd_apply]
            rw [← memLp_toLp_inner_eq (hfmem i) (hX i), hfu i]
          simp_rw [hterm]
          have hterm2 : ∀ i, ⟪u i, x i⟫ = M⁻¹ * ‖p i‖ ^ 2 := fun i ↦ by
            rw [starProjection_inner_eq P V (x i) (u i) (huV i)]
            dsimp [u]
            rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
          simp_rw [hterm2, ← Finset.mul_sum]
          have hMsq : M ^ 2 = ∑ i : Fin n, ‖p i‖ ^ 2 := Real.sq_sqrt hMsqPos.le
          rw [← hMsq, sq, ← mul_assoc, inv_mul_cancel₀ hMPos.ne', one_mul]
        exact le_csSup ⟨M, hUpper⟩ ⟨f, fun i ↦ ⟨hfdeg i, hfmem i⟩, hfnorm, hMval⟩

/-- The degree-`≤ D` polynomial MMSE equals the sum of squared distances from each coordinate
`z.1 i` to its orthogonal projection onto `Statistics.lowDegreePolySubspace P D`. -/
theorem polyMMSE_eq_sum_norm_sub_starProjection_sq (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyMMSE P D =
      ∑ i : Fin n,
        ‖(hX i).toLp (fun z ↦ z.1 i) -
          (lowDegreePolySubspace P D).starProjection ((hX i).toLp (fun z ↦ z.1 i))‖ ^ 2 := by
  set V := lowDegreePolySubspace P D
  let x : Fin n → Lp ℝ 2 P := fun i ↦ (hX i).toLp (fun z ↦ z.1 i)
  let p : Fin n → Lp ℝ 2 P := fun i ↦ V.starProjection (x i)
  rw [polyMMSE_def]
  choose fp hfpdeg hfpmem hfpu using
    fun i ↦ (mem_lowDegreePolySubspace_iff P).mp (V.starProjection_apply_mem (x i))
  have hmem : ∑ i : Fin n, ‖x i - p i‖ ^ 2 ∈
      {r : ℝ | ∃ f : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (f i).totalDegree ≤ D ∧
          MemLp (fun z ↦ MvPolynomial.eval z.2.ofLp (f i)) 2 P) ∧
        r = ∑ i : Fin n, ∫ z, (MvPolynomial.eval z.2.ofLp (f i) - z.1 i) ^ 2 ∂P} := by
    refine ⟨fp, fun i ↦ ⟨hfpdeg i, hfpmem i⟩, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p]
    rw [norm_sub_rev (x i) (V.starProjection (x i)), ← hfpu i,
      memLp_toLp_sub_norm_sq_eq (hfpmem i) (hX i)]
    simp only [polyEvalSnd_apply]
  refine le_antisymm (csInf_le (polyMMSE_bddBelow P D) hmem) ?_
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hf' : MemLp (polyEvalSnd (f i)) 2 P := by
    simpa only [polyEvalSnd_def] using (hf i).2
  let u : Lp ℝ 2 P := hf'.toLp (polyEvalSnd (f i))
  have hnorm_eq : ∫ z, (MvPolynomial.eval z.2.ofLp (f i) - z.1 i) ^ 2 ∂P = ‖x i - u‖ ^ 2 := by
    rw [norm_sub_rev (x i) u, memLp_toLp_sub_norm_sq_eq hf' (hX i)]
    simp only [polyEvalSnd_apply]
  rw [hnorm_eq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_starProjection_le P V (x i) u (toLp_polyEvalSnd_mem P (hf i).1 hf')) 2

/-- Pythagorean relation between total polynomial correlation and coordinatewise correlations:
`(polyCorr P D) ^ 2 = ∑ i, (polyCoordCorr P D i) ^ 2`. -/
theorem polyCorr_sq_eq_sum_polyCoordCorr_sq [IsFiniteMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    (polyCorr P D) ^ 2 = ∑ i : Fin n, (polyCoordCorr P D i) ^ 2 := by
  rw [polyCorr_eq_sqrt_sum_norm_starProjection_sq P D hX,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyCoordCorr_eq_norm_starProjection P (hX i)]

/-- Variance-explained identity in terms of coordinatewise correlations:
`polyMMSE P D = (∑ i, ∫ z, (z.1 i) ^ 2 ∂P) - ∑ i, (polyCoordCorr P D i) ^ 2`. -/
theorem polyMMSE_eq_sub_sum_polyCoordCorr_sq [IsFiniteMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyMMSE P D =
      (∑ i : Fin n, ∫ z, (z.1 i) ^ 2 ∂P) - ∑ i : Fin n, (polyCoordCorr P D i) ^ 2 := by
  rw [polyMMSE_eq_sum_norm_sub_starProjection_sq P D hX]
  simp_rw [polyCoordCorr_eq_norm_starProjection P (hX _)]
  have hterm : ∀ i : Fin n,
      ‖(hX i).toLp (fun z ↦ z.1 i) -
        (lowDegreePolySubspace P D).starProjection ((hX i).toLp (fun z ↦ z.1 i))‖ ^ 2 =
        ∫ z, (z.1 i) ^ 2 ∂P -
          ‖(lowDegreePolySubspace P D).starProjection ((hX i).toLp (fun z ↦ z.1 i))‖ ^ 2 := by
    intro i
    have hpyth := (lowDegreePolySubspace P D).norm_sq_eq_add_norm_sq_starProjection
      ((hX i).toLp (fun z ↦ z.1 i))
    have hcomp :
        (lowDegreePolySubspace P D)ᗮ.starProjection ((hX i).toLp (fun z ↦ z.1 i)) =
          (hX i).toLp (fun z ↦ z.1 i) -
            (lowDegreePolySubspace P D).starProjection ((hX i).toLp (fun z ↦ z.1 i)) := by
      simp [Submodule.starProjection_orthogonal]
    rw [hcomp, memLp_toLp_norm_sq_eq (hX i)] at hpyth
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib]

/-- Variance-explained identity in terms of total correlation:
`polyMMSE P D = (∫ z, ‖z.1‖ ^ 2 ∂P) - (polyCorr P D) ^ 2`. -/
theorem polyMMSE_eq_sub_polyCorr_sq [IsFiniteMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyMMSE P D = (∫ z, ‖z.1‖ ^ 2 ∂P) - (polyCorr P D) ^ 2 := by
  rw [polyMMSE_eq_sub_sum_polyCoordCorr_sq P D hX, ← integral_norm_fst_sq P hX,
    ← polyCorr_sq_eq_sum_polyCoordCorr_sq P D hX]

/-- Degree-`0` polynomial MMSE equals the trivial (constant-predictor) MMSE, for all `n ≥ 0`. -/
theorem polyMMSE_zero_eq_trivialMMSE [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyMMSE P 0 = trivialMMSE P := by
  let μ : Fin n → ℝ := fun i ↦ ∫ z, z.1 i ∂P
  have hμ : ∀ i, (∫ w, w.1 ∂P) i = μ i := integral_fst_apply P hX
  have htriv : trivialMMSE P = ∑ i : Fin n, ∫ z, (μ i - z.1 i) ^ 2 ∂P := by
    rw [trivialMMSE_def]
    have hpt : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.1 - ∫ w, w.1 ∂P‖ ^ 2) =
        fun z ↦ ∑ i : Fin n, (μ i - z.1 i) ^ 2 := by
      ext z
      simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hμ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpt, MeasureTheory.integral_finsetSum]
    intro i _
    exact ((memLp_const (μ i)).sub (hX i)).integrable_sq
  have hquad : ∀ (i : Fin n) (c : ℝ),
      ∫ z, (c - z.1 i) ^ 2 ∂P = (c - μ i) ^ 2 + ∫ z, (μ i - z.1 i) ^ 2 ∂P := by
    intro i c
    have hint1 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (c - μ i) ^ 2) P := integrable_const _
    have hint2 : Integrable (fun z ↦ (μ i - z.1 i) ^ 2) P :=
      ((memLp_const (μ i)).sub (hX i)).integrable_sq
    have hint3 : Integrable (fun z ↦ 2 * (c - μ i) * (μ i - z.1 i)) P :=
      ((integrable_const (μ i)).sub ((hX i).integrable one_le_two)).const_mul _
    have hpt : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (c - z.1 i) ^ 2) =
        fun z ↦ ((c - μ i) ^ 2 + (μ i - z.1 i) ^ 2) + 2 * (c - μ i) * (μ i - z.1 i) := by
      ext z
      ring
    have hcross : ∫ z, 2 * (c - μ i) * (μ i - z.1 i) ∂P = 0 := by
      have hconst : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          2 * (c - μ i) * (μ i - z.1 i)) =
          fun z ↦ (2 * (c - μ i)) * (μ i - z.1 i) := rfl
      rw [hconst, integral_const_mul,
        integral_sub (integrable_const (μ i)) ((hX i).integrable one_le_two)]
      simp [μ]
    have hint12 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (c - μ i) ^ 2 + (μ i - z.1 i) ^ 2) P := hint1.add hint2
    rw [hpt, integral_add hint12 hint3, integral_add hint1 hint2, hcross, add_zero]
    simp
  rw [polyMMSE_def, htriv]
  refine le_antisymm ?_ ?_
  · refine csInf_le (polyMMSE_bddBelow P 0) ?_
    refine ⟨fun i ↦ MvPolynomial.C (μ i), fun i ↦ ⟨by simp, ?_⟩, by simp⟩
    simpa only [← polyEvalSnd_apply] using memLp_polyEvalSnd_C P (μ i)
  · refine le_csInf ⟨_, fun i ↦ MvPolynomial.C (μ i), fun i ↦ ⟨by simp, ?_⟩, rfl⟩ ?_
    · simpa only [← polyEvalSnd_apply] using memLp_polyEvalSnd_C P (μ i)
    · rintro r ⟨f, hf, rfl⟩
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let c0 := (f i).coeff 0
      have hc : f i = MvPolynomial.C c0 :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hf i).1)
      have heval : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          MvPolynomial.eval z.2.ofLp (f i) = c0 := fun z ↦ by
        rw [hc, MvPolynomial.eval_C]
      simp_rw [heval, hquad i c0]
      linarith [sq_nonneg (c0 - μ i)]

/-- For every degree `D`, `polyMMSE P D ≤ trivialMMSE P`. -/
theorem polyMMSE_le_trivialMMSE [IsProbabilityMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyMMSE P D ≤ trivialMMSE P :=
  (polyMMSE_anti_degree P (Nat.zero_le D)).trans_eq (polyMMSE_zero_eq_trivialMMSE P hX)

/-- Complementarity at degree `0`: `(polyCorr P 0) ^ 2 + trivialMMSE P = ∫ z, ‖z.1‖ ^ 2 ∂P`. -/
theorem polyCorr_sq_add_trivialMMSE [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    (polyCorr P 0) ^ 2 + trivialMMSE P = ∫ z, ‖z.1‖ ^ 2 ∂P := by
  have h0 := polyMMSE_eq_sub_polyCorr_sq P 0 hX
  rw [polyMMSE_zero_eq_trivialMMSE P hX] at h0
  linarith

/-- Sum identity at arbitrary degree `D`: `polyMMSE P D + (polyCorr P D) ^ 2 = ∫ z, ‖z.1‖ ^ 2 ∂P`.
-/
theorem polyMMSE_add_polyCorr_sq [IsFiniteMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    polyMMSE P D + (polyCorr P D) ^ 2 = ∫ z, ‖z.1‖ ^ 2 ∂P := by
  linarith [polyMMSE_eq_sub_polyCorr_sq P D hX]

/-- When `z.1` is centered (`∫ z, z.1 ∂P = 0`),
`polyMMSE P D = trivialMMSE P - (polyCorr P D) ^ 2`. -/
theorem polyMMSE_eq_trivialMMSE_sub_polyCorr_sq [IsProbabilityMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) (hMean : ∫ z, z.1 ∂P = 0) :
    polyMMSE P D = trivialMMSE P - (polyCorr P D) ^ 2 := by
  have htriv : trivialMMSE P = ∫ z, ‖z.1‖ ^ 2 ∂P := by
    rw [trivialMMSE_def, hMean]
    simp
  rw [htriv]
  exact polyMMSE_eq_sub_polyCorr_sq P D hX

/-- Excess error reduction relative to the trivial estimator:
`trivialMMSE P - polyMMSE P D = (polyCorr P D) ^ 2 - (polyCorr P 0) ^ 2`. -/
theorem trivialMMSE_sub_polyMMSE [IsProbabilityMeasure P] (D : ℕ)
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P) :
    trivialMMSE P - polyMMSE P D = (polyCorr P D) ^ 2 - (polyCorr P 0) ^ 2 := by
  linarith [polyCorr_sq_add_trivialMMSE P hX, polyMMSE_add_polyCorr_sq P D hX]

end ProjectionIdentities

/-! ### Independence Characterization and Concrete Witnesses -/

section IndependenceAndWitnesses

section Independence

variable {n : ℕ}
variable (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

private lemma starProjection_eq_const_of_indepFun [IsProbabilityMeasure P] (D : ℕ)
    (hInd : IndepFun Prod.fst Prod.snd P) {i : Fin n} (hx : MemLp (fun z ↦ z.1 i) 2 P) :
    (lowDegreePolySubspace P D).starProjection (hx.toLp (fun z ↦ z.1 i)) =
      (memLp_polyEvalSnd_C P (∫ z, z.1 i ∂P)).toLp
        (polyEvalSnd (MvPolynomial.C (∫ z, z.1 i ∂P))) := by
  set V := lowDegreePolySubspace P D
  set c : ℝ := ∫ z, z.1 i ∂P
  let xi : Lp ℝ 2 P := hx.toLp (fun z ↦ z.1 i)
  let cLp : Lp ℝ 2 P := (memLp_polyEvalSnd_C P c).toLp (polyEvalSnd (MvPolynomial.C c))
  have hcV : cLp ∈ V := toLp_polyEvalSnd_mem P (by simp) (memLp_polyEvalSnd_C P c)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hcV fun u hu ↦ ?_
  obtain ⟨g, _, hgmem, rfl⟩ := (mem_lowDegreePolySubspace_iff P).mp hu
  rw [inner_sub_left, memLp_toLp_inner_eq hx hgmem, memLp_toLp_inner_eq
    (memLp_polyEvalSnd_C P c) hgmem, sub_eq_zero]
  have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hg_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp g) :=
    ((continuous_mvPolynomial_eval g).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hcross : ∫ z, z.1 i * polyEvalSnd g z ∂P =
      c * ∫ z, MvPolynomial.eval z.2.ofLp g ∂P := by
    have hmul : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        z.1 i * polyEvalSnd g z) =
        fun z ↦ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) z.1 *
          (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp g) z.2 := rfl
    rw [hmul, hInd.integral_fun_comp_mul_comp measurable_fst.aemeasurable
      measurable_snd.aemeasurable hf_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable]
  have hconst : ∫ z, polyEvalSnd (MvPolynomial.C c) z * polyEvalSnd g z ∂P =
      c * ∫ z, MvPolynomial.eval z.2.ofLp g ∂P := by
    simp only [polyEvalSnd_apply, MvPolynomial.eval_C, integral_const_mul]
  exact hcross.trans hconst.symm

/-- When `z.1` and `z.2` are independent under `P`, `polyMMSE P D = trivialMMSE P` for every
degree `D`. -/
theorem polyMMSE_eq_trivialMMSE_of_indepFun [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P)
    (hInd : IndepFun Prod.fst Prod.snd P) (D : ℕ) :
    polyMMSE P D = trivialMMSE P := by
  rw [polyMMSE_eq_sum_norm_sub_starProjection_sq P D hX]
  have hterm : ∀ i : Fin n,
      ‖(hX i).toLp (fun z ↦ z.1 i) -
        (lowDegreePolySubspace P D).starProjection ((hX i).toLp (fun z ↦ z.1 i))‖ ^ 2 =
        ‖(hX i).toLp (fun z ↦ z.1 i) -
          (lowDegreePolySubspace P 0).starProjection ((hX i).toLp (fun z ↦ z.1 i))‖ ^ 2 := by
    intro i
    rw [starProjection_eq_const_of_indepFun P D hInd (hX i),
      starProjection_eq_const_of_indepFun P 0 hInd (hX i)]
  simp_rw [hterm]
  rw [← polyMMSE_eq_sum_norm_sub_starProjection_sq P 0 hX]
  exact polyMMSE_zero_eq_trivialMMSE P hX

/-- When `z.1` and `z.2` are independent and `z.1` has mean zero, every coordinatewise polynomial
correlation vanishes. -/
theorem polyCoordCorr_eq_zero_of_indepFun [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P)
    (hInd : IndepFun Prod.fst Prod.snd P) (hMean : ∫ z, z.1 ∂P = 0)
    (D : ℕ) (i : Fin n) :
    polyCoordCorr P D i = 0 := by
  rw [polyCoordCorr_eq_norm_starProjection P (hX i),
    starProjection_eq_const_of_indepFun P D hInd (hX i)]
  have hi0 : ∫ z, z.1 i ∂P = 0 := by
    rw [← integral_fst_apply P hX i, hMean]
    simp
  have hzero :
      (memLp_polyEvalSnd_C P (∫ z, z.1 i ∂P)).toLp
        (polyEvalSnd (MvPolynomial.C (∫ z, z.1 i ∂P))) = 0 := by
    rw [hi0, Lp.ext_iff]
    filter_upwards [(memLp_polyEvalSnd_C P 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with z h1 h2
    rw [h1, h2, polyEvalSnd_apply, MvPolynomial.eval_C, Pi.zero_apply]
  rw [hzero, norm_zero]

/-- When `z.1` and `z.2` are independent and `z.1` has mean zero, `polyCorr P D = 0` for every
degree `D`. -/
theorem polyCorr_eq_zero_of_indepFun [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (fun z ↦ z.1 i) 2 P)
    (hInd : IndepFun Prod.fst Prod.snd P) (hMean : ∫ z, z.1 ∂P = 0) (D : ℕ) :
    polyCorr P D = 0 := by
  have hsq : (polyCorr P D) ^ 2 = 0 := by
    rw [polyCorr_sq_eq_sum_polyCoordCorr_sq P D hX]
    simp [polyCoordCorr_eq_zero_of_indepFun P hX hInd hMean D]
  exact sq_eq_zero_iff.mp hsq

end Independence

section Witnesses

private lemma measurable_scalarToEuclid1 :
    Measurable (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).measurable

private lemma measurable_diagEuclid1 :
    Measurable (fun x : ℝ ↦
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) :=
  measurable_scalarToEuclid1.prodMk measurable_scalarToEuclid1

private lemma isProb_map_scalarToEuclid1 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_scalarToEuclid1.aemeasurable).mpr
    inferInstance

private lemma isProb_map_diag1 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map fun x ↦
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) :=
  (Measure.isProbabilityMeasure_map_iff measurable_diagEuclid1.aemeasurable).mpr inferInstance

private lemma memLp_fst_diag1 {μ : Measure ℝ} (hμ : MemLp id 2 μ) (i : Fin 1) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.1 i) 2
      (μ.map fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) := by
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.1 i)
      (μ.map fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) :=
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).aestronglyMeasurable
  rw [memLp_map_measure_iff hmeas measurable_diagEuclid1.aemeasurable]
  exact hμ

private lemma memLp_eval_X_diag1 {μ : Measure ℝ} (hμ : MemLp id 2 μ) :
    MemLp (polyEvalSnd (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)) 2
      (μ.map fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) := by
  rw [memLp_map_measure_iff (continuous_polyEvalSnd _).aestronglyMeasurable
    measurable_diagEuclid1.aemeasurable]
  have hid : (polyEvalSnd (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ∘
      fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) = id := by
    ext x; simp
  rw [hid]
  exact hμ

private lemma polyMMSE_one_diag1 {μ : Measure ℝ} (hμ : MemLp id 2 μ) :
    polyMMSE (μ.map fun x ↦
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) 1 = 0 := by
  let P := μ.map fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
  refine le_antisymm ?_ (polyMMSE_nonneg P 1)
  rw [polyMMSE_def]
  refine csInf_le (polyMMSE_bddBelow P 1) ⟨fun _ ↦ MvPolynomial.X 0, fun _ ↦ ⟨by simp, ?_⟩, ?_⟩
  · simpa only [← polyEvalSnd_apply] using memLp_eval_X_diag1 hμ
  · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (MvPolynomial.eval z.2.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) - z.1 0) ^ 2) :=
      ((continuous_polyEvalSnd (MvPolynomial.X 0)).sub
        ((EuclideanSpace.proj 0).continuous.comp continuous_fst)).pow 2
    have hzero : ∫ z, (MvPolynomial.eval z.2.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) -
        z.1 0) ^ 2 ∂P = 0 := by
      rw [integral_map measurable_diagEuclid1.aemeasurable hcont.aestronglyMeasurable]
      simp
    rw [Fin.sum_univ_one, hzero]

private lemma integral_norm_sq_diag1 (μ : Measure ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), ‖z.1‖ ^ 2
      ∂(μ.map fun x ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) =
      ∫ x : ℝ, x ^ 2 ∂μ := by
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ‖z.1‖ ^ 2)
      (μ.map fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) :=
    (continuous_fst.norm.pow 2).aestronglyMeasurable
  rw [integral_map measurable_diagEuclid1.aemeasurable hmeas]
  congr 1
  ext x
  simp [PiLp.norm_sq_eq_of_L2]

private lemma polyMMSE_zero_diag1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hMean0 : ∫ x : ℝ, x ∂μ = 0) :
    polyMMSE (μ.map fun x ↦
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) 0 =
      ∫ x : ℝ, x ^ 2 ∂μ := by
  let P := μ.map fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
  have : IsProbabilityMeasure P := isProb_map_diag1 μ
  have hX := memLp_fst_diag1 hμ
  rw [polyMMSE_zero_eq_trivialMMSE P hX, trivialMMSE_def]
  have hMean : ∫ w, w.1 ∂P = 0 := by
    ext i
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.1 i) P :=
      ((EuclideanSpace.proj i).continuous.comp continuous_fst).aestronglyMeasurable
    rw [integral_fst_apply P hX i]
    dsimp [P]
    rw [integral_map measurable_diagEuclid1.aemeasurable hmeas]
    simpa using hMean0
  rw [hMean]
  simp only [sub_zero]
  exact integral_norm_sq_diag1 μ

/-- Diagonal Rademacher joint distribution in dimension `1`: `X = Y ~ Rademacher`. -/
noncomputable def rademacherDiagMeasure :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.Probability.rademacherMeasure.map fun x ↦
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))

/-- Definitional unfolding of `Statistics.rademacherDiagMeasure`. -/
lemma rademacherDiagMeasure_def :
    rademacherDiagMeasure =
      TauCeti.Probability.rademacherMeasure.map fun x ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by rfl

/-- `Statistics.rademacherDiagMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRademacherDiagMeasure :
    IsProbabilityMeasure rademacherDiagMeasure :=
  isProb_map_diag1 TauCeti.Probability.rademacherMeasure

private lemma memLp_id_rademacher : MemLp id 2 TauCeti.Probability.rademacherMeasure := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact TauCeti.Probability.integrable_rademacherMeasure _

/-- Under the diagonal Rademacher law, degree-`0` polynomial MMSE equals `1`. -/
theorem polyMMSE_rademacherDiagMeasure_zero :
    polyMMSE rademacherDiagMeasure 0 = 1 := by
  rw [rademacherDiagMeasure_def,
    polyMMSE_zero_diag1 memLp_id_rademacher TauCeti.Probability.integral_id_rademacherMeasure,
    TauCeti.Probability.integral_pow_rademacherMeasure 2]
  simp

/-- Under the diagonal Rademacher law, degree-`1` polynomial MMSE equals `0`. -/
theorem polyMMSE_rademacherDiagMeasure_one :
    polyMMSE rademacherDiagMeasure 1 = 0 :=
  polyMMSE_one_diag1 memLp_id_rademacher

/-- Under the diagonal Rademacher law, degree-`0` polynomial correlation equals `0`. -/
theorem polyCorr_rademacherDiagMeasure_zero :
    polyCorr rademacherDiagMeasure 0 = 0 := by
  have hX := memLp_fst_diag1 memLp_id_rademacher
  have h := polyCorr_sq_add_trivialMMSE rademacherDiagMeasure hX
  have htriv : trivialMMSE rademacherDiagMeasure = 1 := by
    rw [← polyMMSE_zero_eq_trivialMMSE rademacherDiagMeasure hX,
      polyMMSE_rademacherDiagMeasure_zero]
  have hnorm : ∫ z, ‖z.1‖ ^ 2 ∂rademacherDiagMeasure = 1 := by
    rw [rademacherDiagMeasure_def, integral_norm_sq_diag1,
      TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp
  rw [htriv, hnorm] at h
  exact sq_eq_zero_iff.mp (by linarith)

/-- Under the diagonal Rademacher law, degree-`1` polynomial correlation equals `1`. -/
theorem polyCorr_rademacherDiagMeasure_one :
    polyCorr rademacherDiagMeasure 1 = 1 := by
  have hX := memLp_fst_diag1 memLp_id_rademacher
  have h := polyMMSE_add_polyCorr_sq rademacherDiagMeasure 1 hX
  have hnorm : ∫ z, ‖z.1‖ ^ 2 ∂rademacherDiagMeasure = 1 := by
    rw [rademacherDiagMeasure_def, integral_norm_sq_diag1,
      TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp
  rw [polyMMSE_rademacherDiagMeasure_one, hnorm, zero_add] at h
  have hnonneg : 0 ≤ polyCorr rademacherDiagMeasure 1 := polyCorr_nonneg rademacherDiagMeasure 1
  nlinarith

/-- Linear signal separation witness in dimension `1`: there exists a probability measure `P` with
`MemLp` coordinates such that `polyMMSE P 0 = 1`, `polyMMSE P 1 = 0`, and
`polyMMSE P 1 < polyMMSE P 0`. -/
theorem exists_polyMMSE_one_lt_polyMMSE_zero :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧
      (∀ i : Fin 1, MemLp (fun z ↦ z.1 i) 2 P) ∧
      polyMMSE P 0 = 1 ∧ polyMMSE P 1 = 0 ∧ polyMMSE P 1 < polyMMSE P 0 :=
  ⟨rademacherDiagMeasure, instIsProbabilityMeasureRademacherDiagMeasure,
    memLp_fst_diag1 memLp_id_rademacher, polyMMSE_rademacherDiagMeasure_zero,
    polyMMSE_rademacherDiagMeasure_one, by
      rw [polyMMSE_rademacherDiagMeasure_one, polyMMSE_rademacherDiagMeasure_zero]
      exact zero_lt_one⟩

/-- Diagonal standard Gaussian joint distribution in dimension `1`: `X = Y ~ N(0, 1)`. -/
noncomputable def gaussianDiagMeasure :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (ProbabilityTheory.gaussianReal 0 1).map fun x ↦
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))

/-- Definitional unfolding of `Statistics.gaussianDiagMeasure`. -/
lemma gaussianDiagMeasure_def :
    gaussianDiagMeasure =
      (ProbabilityTheory.gaussianReal 0 1).map fun x ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by rfl

/-- `Statistics.gaussianDiagMeasure` is a probability measure. -/
instance instIsProbabilityMeasureGaussianDiagMeasure :
    IsProbabilityMeasure gaussianDiagMeasure :=
  isProb_map_diag1 (ProbabilityTheory.gaussianReal 0 1)

/-- Under the diagonal standard Gaussian law, degree-`0` polynomial MMSE equals `1`. -/
theorem polyMMSE_gaussianDiagMeasure_zero :
    polyMMSE gaussianDiagMeasure 0 = 1 := by
  rw [gaussianDiagMeasure_def,
    polyMMSE_zero_diag1 (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top) ProbabilityTheory.integral_id_gaussianReal]
  have hvar : (fun x : ℝ ↦ x ^ 2) =
      fun x ↦ (x - ∫ y, y ∂(ProbabilityTheory.gaussianReal 0 1)) ^ 2 := by
    ext x; simp [ProbabilityTheory.integral_id_gaussianReal]
  rw [hvar, ← ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    show Var[fun a : ℝ ↦ a; ProbabilityTheory.gaussianReal 0 1] =
      Var[id; ProbabilityTheory.gaussianReal 0 1] from rfl,
    ProbabilityTheory.variance_id_gaussianReal]
  simp

/-- Under the diagonal standard Gaussian law, degree-`1` polynomial MMSE equals `0`. -/
theorem polyMMSE_gaussianDiagMeasure_one :
    polyMMSE gaussianDiagMeasure 1 = 0 :=
  polyMMSE_one_diag1
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)

/-- Product of two independent Rademacher variables in dimension `1`. -/
noncomputable def rademacherProdMeasure :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)).prod
    (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))

/-- Definitional unfolding of `Statistics.rademacherProdMeasure`. -/
lemma rademacherProdMeasure_def :
    rademacherProdMeasure =
      (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)).prod
        (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
  by rfl

/-- `Statistics.rademacherProdMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRademacherProdMeasure :
    IsProbabilityMeasure rademacherProdMeasure := by
  rw [rademacherProdMeasure_def]
  have : IsProbabilityMeasure
      (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    isProb_map_scalarToEuclid1 TauCeti.Probability.rademacherMeasure
  infer_instance

private lemma memLp_fst_prod1 {μ ν : Measure ℝ} [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ)
    (i : Fin 1) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.1 i) 2
      ((μ.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)).prod
        (ν.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))) := by
  have hν : IsProbabilityMeasure (ν.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    isProb_map_scalarToEuclid1 ν
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x i)
      (μ.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  have hL1 : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x i) 2
      (μ.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
    rw [memLp_map_measure_iff hmeas measurable_scalarToEuclid1.aemeasurable]
    exact hμ
  exact hL1.comp_fst _

private lemma indepFun_rademacherProd :
    IndepFun Prod.fst Prod.snd rademacherProdMeasure := by
  rw [rademacherProdMeasure_def]
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private lemma integral_fst_rademacherProd : ∫ z, z.1 ∂rademacherProdMeasure = 0 := by
  have hX : ∀ i : Fin 1, MemLp (fun z ↦ z.1 i) 2 rademacherProdMeasure :=
    fun i ↦ memLp_fst_prod1 memLp_id_rademacher i
  have hP : IsProbabilityMeasure
      (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    isProb_map_scalarToEuclid1 TauCeti.Probability.rademacherMeasure
  ext i
  rw [integral_fst_apply rademacherProdMeasure hX i, rademacherProdMeasure_def,
    MeasureTheory.integral_fun_fst (fun x : EuclideanSpace ℝ (Fin 1) ↦ x i)]
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x i)
      (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_map measurable_scalarToEuclid1.aemeasurable hmeas]
  simp [TauCeti.Probability.integral_id_rademacherMeasure]

/-- For the independent Rademacher product law in dimension `1`, `polyCorr` vanishes at every
degree `D`. -/
theorem polyCorr_rademacherProdMeasure (D : ℕ) :
    polyCorr rademacherProdMeasure D = 0 :=
  polyCorr_eq_zero_of_indepFun rademacherProdMeasure (memLp_fst_prod1 memLp_id_rademacher)
    indepFun_rademacherProd integral_fst_rademacherProd D

/-- For the independent Rademacher product law in dimension `1`, `polyMMSE` equals `trivialMMSE`
at every degree `D`. -/
theorem polyMMSE_rademacherProdMeasure (D : ℕ) :
    polyMMSE rademacherProdMeasure D = trivialMMSE rademacherProdMeasure :=
  polyMMSE_eq_trivialMMSE_of_indepFun rademacherProdMeasure (memLp_fst_prod1 memLp_id_rademacher)
    indepFun_rademacherProd D

/-- For the independent Rademacher product law in dimension `1`, `trivialMMSE` equals `1`. -/
theorem trivialMMSE_rademacherProdMeasure :
    trivialMMSE rademacherProdMeasure = 1 := by
  have hP : IsProbabilityMeasure
      (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    isProb_map_scalarToEuclid1 TauCeti.Probability.rademacherMeasure
  rw [trivialMMSE_def, integral_fst_rademacherProd]
  simp only [sub_zero, rademacherProdMeasure_def]
  rw [MeasureTheory.integral_fun_fst (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)]
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (TauCeti.Probability.rademacherMeasure.map fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_map measurable_scalarToEuclid1.aemeasurable hmeas]
  have hsq : (fun x : ℝ ↦ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ ^ 2) = fun x ↦ x ^ 2 := by
    ext x; simp [PiLp.norm_sq_eq_of_L2]
  rw [hsq, TauCeti.Probability.integral_pow_rademacherMeasure 2]
  simp

/-- Independent noise witness in dimension `1`: there exists a probability measure `P` with
`IndepFun Prod.fst Prod.snd P` such that `polyCorr P D = 0` and `polyMMSE P D = trivialMMSE P`
for every degree `D`. -/
theorem exists_indep_polyCorr_zero_polyMMSE_eq_trivialMMSE :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧
      IndepFun Prod.fst Prod.snd P ∧
      (∀ i : Fin 1, MemLp (fun z ↦ z.1 i) 2 P) ∧
      (∀ D : ℕ, polyCorr P D = 0 ∧ polyMMSE P D = trivialMMSE P) :=
  ⟨rademacherProdMeasure, instIsProbabilityMeasureRademacherProdMeasure,
    indepFun_rademacherProd, memLp_fst_prod1 memLp_id_rademacher,
    fun D ↦ ⟨polyCorr_rademacherProdMeasure D, polyMMSE_rademacherProdMeasure D⟩⟩

end Witnesses

end IndependenceAndWitnesses

end Statistics
