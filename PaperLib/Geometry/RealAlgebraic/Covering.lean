module

public import PaperLib.Geometry.RealAlgebraic.Degree
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.RealAlgebraic.SemialgebraicCovering
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bourgain's Ball-Covering Theorem for Semi-Algebraic Subsets of the Unit Cube

Establishes the metric ball-covering theory of degree-bounded closed semi-algebraic subsets
$S \subseteq [0, 1]^b$ of small Lebesgue measure
(`MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b)`), following Bourgain (2005), *Green's Function
Estimates for Lattice Schrödinger Operators and Applications*, Chapter 9, Corollary 9.6, proved
unconditionally under standard Lean axioms:

* **Bourgain's Euclidean and sup-norm ball-covering bounds**: for every dimension $b \ge 1$, there
  exists an exponent $C = C(b) \ge 1$ such that every semi-algebraic subset $S \subseteq [0, 1]^b$
  of degree at most $B$ with $\mathrm{vol}(S) \le \varepsilon^b$ ($0 < \varepsilon \le 1$) can be
  covered by at most $B^C \varepsilon^{1 - b}$ closed Euclidean (and a fortiori $\ell^\infty$)
  balls of radius $\varepsilon$.
* **Explicit low-degree and one-dimensional exponents**:
  - `ball_covering_of_degree_le_one`: proves the exact covering bound with $C = 1$ for all
    dimensions $b \ge 1$ whenever $B \le 1$ (without requiring $\varepsilon \le 1$ or the volume
    bound).
  - `ball_covering_dim_one` (and its existential wrapper `bourgain_ball_covering_dim_one`): proves
    the complete one-dimensional ($b = 1$) Bourgain ball-covering theorem for all
    $B \in \mathbb{N}$ with explicit exponent $C = 3$, via univariate polynomial root counting and
    the intermediate value theorem.
* **Hypothesis-sharpness counterexamples**:
  - `not_ball_covering_without_volume_bound`: refutes the $B^C \varepsilon^{1 - b}$ bound when the
    volume hypothesis $\mathrm{vol}(S) \le \varepsilon^b$ is omitted ($S = [0, 1]^1$, $B = 2$).
  - `not_ball_covering_without_eps_le_one`: refutes the $B^C \varepsilon^{1 - b}$ bound when the
    scale hypothesis $\varepsilon \le 1$ is omitted ($b = 2$, $S = \{(1/2, 1/2)\}$, $B = 2$).

## Main declarations

* `PaperLib.Semialgebraic.ball_covering_of_degree_le_one`:
  explicit low-degree ($B \le 1$) Euclidean ball-covering bound with $C = 1$ in all dimensions
  $b \ge 1$.
* `PaperLib.Semialgebraic.bourgain_ball_covering`:
  Bourgain's Euclidean ($\ell^2$) $\varepsilon$-ball covering theorem on $[0, 1]^b$ proved under
  standard Lean axioms.
* `PaperLib.Semialgebraic.norm_le_norm_toLp_two`,
  `PaperLib.Semialgebraic.euclideanClosedBall_subset_closedBall`:
  comparison between $\ell^2$ and $\ell^\infty$ norms and closed balls on `Fin b → ℝ`.
* `PaperLib.Semialgebraic.bourgain_closedBall_covering`,
  `PaperLib.Semialgebraic.bourgain_ball_covering_lt`,
  `PaperLib.Semialgebraic.bourgain_closedBall_covering_lt`:
  corollaries for sup-norm closed balls `Metric.closedBall c ε` and strict cardinality bounds when
  $B \ge 2$.
* `PaperLib.Semialgebraic.ball_covering_dim_one`,
  `PaperLib.Semialgebraic.bourgain_ball_covering_dim_one`:
  direct one-dimensional ($b = 1$) theorem with explicit exponent $C = 3$ (and its existential
  corollary matching `bourgain_ball_covering`).
* `PaperLib.Semialgebraic.not_ball_covering_without_volume_bound`,
  `PaperLib.Semialgebraic.not_ball_covering_without_eps_le_one`:
  hypothesis-sharpness counterexamples showing necessity of $\mathrm{vol}(S) \le \varepsilon^b$
  and $\varepsilon \le 1$.

## References

* J. Bourgain (2005), *Green's Function Estimates for Lattice Schrödinger Operators and
  Applications*, Annals of Mathematics Studies, vol. 158, Princeton Univ. Press, Chapter 9,
  Corollary 9.6, DOI `10.1515/9781400837144`.
* S. Basu, R. Pollack, and M.-F. Roy (2006), *Algorithms in Real Algebraic Geometry*, Springer,
  DOI `10.1007/3-540-33099-2`.
* Y. Yomdin and G. Comte (2004), *Tame Geometry with Application in Smooth Analysis*, Lecture
  Notes in Mathematics, vol. 1834, Springer, DOI `10.1007/b94624`.
-/

public section

open PaperLib MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.Semialgebraic

/-! ### 1. Low-Degree Case, Bourgain's Ball-Covering Theorem, and Corollaries -/

private def PolySignRel.toWeakSignCond : PolySignRel → MvPolynomial.WeakSignCond
  | .ge => .geZero
  | .le => .leZero
  | .eq => .eqZero

private lemma PolySignRel.toWeakSignCond_eval (r : PolySignRel) (v : ℝ) :
    r.toWeakSignCond.eval v ↔ r.eval v := by
  cases r <;> simp [PolySignRel.toWeakSignCond]

private lemma IsWithDegree.to_isSemialgebraicOfDegree {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsWithDegree b B S) :
    MvPolynomial.IsSemialgebraicOfDegree b B S := by
  rcases (isWithDegree_def b B S).mp hS with ⟨s, d, m, P, L, rel, hsd, hdeg, hEq⟩
  refine ⟨s, d, m, P, L, fun j l ↦ (rel j l).toWeakSignCond, hsd, hdeg, ?_⟩
  rw [hEq]
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, PolySignRel.toWeakSignCond_eval]

/-- **Low-degree ($B \le 1$) ball-covering theorem**: for every dimension $b \ge 1$, every subset
$S \subseteq [0, 1]^b$ of semi-algebraic degree at most $B \le 1$, and every $\varepsilon > 0$,
$S$ can be covered by at most $B^1 \varepsilon^{1 - b}$ closed Euclidean $\varepsilon$-balls. -/
theorem ball_covering_of_degree_le_one {b B : ℕ} (hb : 1 ≤ b) (hB : B ≤ 1)
    {S : Set (Fin b → ℝ)} {ε : ℝ}
    (hsub : S ⊆ Set.Icc 0 1) (hS : IsWithDegree b B S) (hε : 0 < ε) :
    ∃ t : Finset (Fin b → ℝ),
      (t.card : ℝ) ≤ (B : ℝ) ^ (1 : ℕ) * ε ^ (1 - (b : ℝ)) ∧
      S ⊆ ⋃ c ∈ t, {x : Fin b → ℝ | ‖WithLp.toLp 2 (x - c)‖ ≤ ε} := by
  rcases (show B = 0 ∨ B = 1 by omega) with rfl | rfl
  · rw [eq_empty_of_subset_Icc_of_isWithDegree_zero hb hsub hS]
    exact ⟨∅, by simp, Set.empty_subset _⟩
  · rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
    · have hsub1 : S.Subsingleton :=
        subsingleton_of_subset_Icc_of_isWithDegree_one_dim_one hsub hS
      rcases hsub1.eq_empty_or_singleton with rfl | ⟨x₀, rfl⟩
      · refine ⟨∅, ?_, Set.empty_subset _⟩
        simp
      · refine ⟨{x₀}, ?_, ?_⟩
        · simp
        · intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop]
          exact ⟨x₀, rfl, by simp [hε.le]⟩
    · rw [eq_empty_of_subset_Icc_of_isWithDegree_one_of_two_le hb2 hsub hS]
      refine ⟨∅, ?_, Set.empty_subset _⟩
      simp only [Finset.card_empty, Nat.cast_zero, Nat.cast_one, pow_one, one_mul]
      exact Real.rpow_nonneg hε.le _

/-- **Bourgain's Semi-Algebraic Ball-Covering Theorem** (Bourgain 2005, *Green's Function
Estimates for Lattice Schrödinger Operators and Applications*, Annals of Mathematics Studies,
vol. 158, Princeton University Press, Corollary 9.6): for every dimension $b \ge 1$, there exists an
integer exponent $C \ge 1$ depending only on $b$ such that every subset $S \subseteq [0, 1]^b$ of
semi-algebraic degree at most $B$ satisfying $\mathrm{vol}(S) \le \varepsilon^b$
($0 < \varepsilon \le 1$) can be covered by at most $B^C \varepsilon^{1 - b}$ closed Euclidean
$\varepsilon$-balls in $\mathbb{R}^b$. -/
theorem bourgain_ball_covering (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (B : ℕ) (S : Set (Fin b → ℝ)) (ε : ℝ),
        S ⊆ Set.Icc 0 1 →
        IsWithDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ t : Finset (Fin b → ℝ),
          (t.card : ℝ) ≤ (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) ∧
          S ⊆ ⋃ c ∈ t, {x : Fin b → ℝ | ‖WithLp.toLp 2 (x - c)‖ ≤ ε} := by
  classical
  obtain ⟨C, hC_pos, hcov⟩ :=
    MvPolynomial.exists_finset_euclideanBall_cover_pow_of_two_le_degree b hb
  refine ⟨C, hC_pos, fun B S ε hsub hS hε hε1 hvol ↦ ?_⟩
  by_cases hB1 : B ≤ 1
  · obtain ⟨t, ht_le, ht_cov⟩ := ball_covering_of_degree_le_one hb hB1 hsub hS hε
    refine ⟨t, ht_le.trans ?_, ht_cov⟩
    rcases (show B = 0 ∨ B = 1 by omega) with rfl | rfl
    · simp [Nat.pos_iff_ne_zero.mp hC_pos]
    · simp
  · have hB2 : 2 ≤ B := by omega
    let S' : Set (EuclideanSpace ℝ (Fin b)) := WithLp.toLp 2 '' S
    have hpre : WithLp.toLp 2 ⁻¹' S' = S :=
      Set.preimage_image_eq S (WithLp.equiv 2 (Fin b → ℝ)).symm.injective
    have hS'_cube : S' ⊆ {x : EuclideanSpace ℝ (Fin b) | ∀ i : Fin b, x i ∈ Set.Icc (0 : ℝ) 1} := by
      rintro _ ⟨x, hxS, rfl⟩ i
      have hxIcc := hsub hxS
      exact ⟨hxIcc.1 i, hxIcc.2 i⟩
    have hS'_deg : MvPolynomial.IsSemialgebraicOfDegree b B (WithLp.toLp 2 ⁻¹' S') := by
      rw [hpre]
      exact hS.to_isSemialgebraicOfDegree
    have hS'_meas : MeasurableSet S' := by
      refine (MeasurableEquiv.toLp 2 (Fin b → ℝ)).measurableSet_preimage.mp ?_
      change MeasurableSet (WithLp.toLp 2 ⁻¹' S')
      rw [hpre]
      exact hS.isClosed.measurableSet
    have hS'_vol : MeasureTheory.volume S' ≤ ENNReal.ofReal (ε ^ b) := by
      have hpres :=
        (PiLp.volume_preserving_toLp (Fin b)).measure_preimage hS'_meas.nullMeasurableSet
      rw [← hpres, hpre]
      exact hvol
    obtain ⟨T, -, hT_cov, hT_lt⟩ := hcov hB2 hS'_cube hS'_deg hε hε1 hS'_vol
    refine ⟨T.image WithLp.ofLp, ?_, ?_⟩
    · exact (Nat.cast_le.mpr Finset.card_image_le).trans hT_lt.le
    · intro x hxS
      have hxS' : WithLp.toLp 2 x ∈ S' := ⟨x, hxS, rfl⟩
      obtain ⟨c, hcT, hxc⟩ := Set.mem_iUnion₂.mp (hT_cov hxS')
      refine Set.mem_iUnion₂.mpr ⟨WithLp.ofLp c, Finset.mem_image_of_mem _ hcT, ?_⟩
      have hdist : ‖WithLp.toLp 2 x - c‖ < ε := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hxc
      have hsub_eq : WithLp.toLp 2 (x - WithLp.ofLp c) = WithLp.toLp 2 x - c := by
        ext i
        rfl
      rw [Set.mem_ofPred_eq, hsub_eq]
      exact hdist.le

/-- On `Fin b → ℝ`, the supremum norm is bounded above by the Euclidean ($\ell^2$) norm. -/
theorem norm_le_norm_toLp_two {b : ℕ} (v : Fin b → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 v))).mpr fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 v) i

/-- Every closed Euclidean $\varepsilon$-ball in `Fin b → ℝ` is contained in the corresponding
$\ell^\infty$ closed ball `Metric.closedBall c ε`. -/
theorem euclideanClosedBall_subset_closedBall {b : ℕ} (c : Fin b → ℝ) (ε : ℝ) :
    {x : Fin b → ℝ | ‖WithLp.toLp 2 (x - c)‖ ≤ ε} ⊆ Metric.closedBall c ε := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_norm_toLp_two (x - c)).trans hx

/-- Strict-inequality form of Bourgain's Euclidean ball-covering theorem for degree bounds
$B \ge 2$, obtained by incrementing the degree exponent $C \mapsto C + 1$. -/
theorem bourgain_ball_covering_lt (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (B : ℕ) (S : Set (Fin b → ℝ)) (ε : ℝ),
        2 ≤ B →
        S ⊆ Set.Icc 0 1 →
        IsWithDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ t : Finset (Fin b → ℝ),
          (t.card : ℝ) < (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) ∧
          S ⊆ ⋃ c ∈ t, {x : Fin b → ℝ | ‖WithLp.toLp 2 (x - c)‖ ≤ ε} := by
  obtain ⟨C, _, hcov⟩ := bourgain_ball_covering b hb
  refine ⟨C + 1, by omega, fun B S ε hB2 hsub hS hε hε1 hvol ↦ ?_⟩
  obtain ⟨t, ht_le, ht_sub⟩ := hcov B S ε hsub hS hε hε1 hvol
  refine ⟨t, ht_le.trans_lt ?_, ht_sub⟩
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hpow : (B : ℝ) ^ C < (B : ℝ) ^ (C + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos ( zero_lt_one.trans hB1 ) C) hB1
  exact mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hε _)

/-- **Sup-norm (`Metric.closedBall`) form of Bourgain's ball-covering theorem**: every subset
$S \subseteq [0, 1]^b$ ($b \ge 1$) of semi-algebraic degree at most $B$ with
$\mathrm{vol}(S) \le \varepsilon^b$ ($0 < \varepsilon \le 1$) can be covered by at most
$B^C \varepsilon^{1 - b}$ closed $\ell^\infty$ balls `Metric.closedBall c ε`. -/
theorem bourgain_closedBall_covering (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (B : ℕ) (S : Set (Fin b → ℝ)) (ε : ℝ),
        S ⊆ Set.Icc 0 1 →
        IsWithDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ t : Finset (Fin b → ℝ),
          (t.card : ℝ) ≤ (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) ∧
          S ⊆ ⋃ c ∈ t, Metric.closedBall c ε := by
  obtain ⟨C, hC1, hcov⟩ := bourgain_ball_covering b hb
  refine ⟨C, hC1, fun B S ε hsub hS hε hε1 hvol ↦ ?_⟩
  obtain ⟨t, ht_le, ht_sub⟩ := hcov B S ε hsub hS hε hε1 hvol
  refine ⟨t, ht_le, ht_sub.trans ?_⟩
  exact Set.iUnion₂_mono fun c _ ↦ euclideanClosedBall_subset_closedBall c ε

/-- **Strict sup-norm form of Bourgain's ball-covering theorem**: when $B \ge 2$, the covering
cardinality satisfies the strict inequality $(\# t : \mathbb{R}) < B^C \varepsilon^{1 - b}$. -/
theorem bourgain_closedBall_covering_lt (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (B : ℕ) (S : Set (Fin b → ℝ)) (ε : ℝ),
        2 ≤ B →
        S ⊆ Set.Icc 0 1 →
        IsWithDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ t : Finset (Fin b → ℝ),
          (t.card : ℝ) < (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) ∧
          S ⊆ ⋃ c ∈ t, Metric.closedBall c ε := by
  obtain ⟨C, hC1, hcov⟩ := bourgain_ball_covering_lt b hb
  refine ⟨C, hC1, fun B S ε hB2 hsub hS hε hε1 hvol ↦ ?_⟩
  obtain ⟨t, ht_lt, ht_sub⟩ := hcov B S ε hB2 hsub hS hε hε1 hvol
  refine ⟨t, ht_lt, ht_sub.trans ?_⟩
  exact Set.iUnion₂_mono fun c _ ↦ euclideanClosedBall_subset_closedBall c ε

/-! ### 2. Explicit One-Dimensional Case ($b = 1$, $C = 3$) -/

private lemma norm_toLp_two_fin_one (v : Fin 1 → ℝ) :
    ‖WithLp.toLp 2 v‖ = |v 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

private lemma eval_univariate_eq (p : MvPolynomial (Fin 1) ℝ) (x : Fin 1 → ℝ) :
    Polynomial.eval (x 0) (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) p) =
      MvPolynomial.eval x p := by
  rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
  change ((Polynomial.aeval (x 0)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)))) p =
    MvPolynomial.aeval x p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  rw [Fin.eq_zero i]
  simp

private lemma natDegree_univariate_le (p : MvPolynomial (Fin 1) ℝ) :
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) p).natDegree ≤
      p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le p.support _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun v hv ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hv)
  by_cases hv0 : v 0 = 0
  · have hv_zero : v = 0 := Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; exact hv0
    subst hv_zero
    rw [Finsupp.prod_zero_index, Polynomial.natDegree_one]
    exact Nat.zero_le _
  · have hsupp : v.support = {0} := Finset.ext fun i ↦ by rw [Fin.eq_zero i]; simp [hv0]
    rw [Finsupp.prod, hsupp, Finset.prod_singleton, Polynomial.natDegree_X_pow]
    have hsum : (v.sum fun _ k ↦ k) = v 0 := by
      rw [Finsupp.sum, hsupp, Finset.sum_singleton]
    omega

private lemma polySignRel_congr_of_no_root (p : Polynomial ℝ) {t₁ t₂ : ℝ}
    (hnoroot : p ≠ 0 → ∀ r ∈ Set.uIcc t₁ t₂, r ∉ p.roots) (rel : PolySignRel) :
    rel.eval (p.eval t₁) ↔ rel.eval (p.eval t₂) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hne : ∀ r ∈ Set.uIcc t₁ t₂, p.eval r ≠ 0 := fun r hr h0 ↦
    hnoroot hp r hr ((Polynomial.mem_roots hp).mpr h0)
  have ht₁ : p.eval t₁ ≠ 0 := hne t₁ Set.left_mem_uIcc
  have ht₂ : p.eval t₂ ≠ 0 := hne t₂ Set.right_mem_uIcc
  have hpos_iff : 0 < p.eval t₁ ↔ 0 < p.eval t₂ := by
    constructor
    · intro h1
      by_contra h2
      have hlt2 : p.eval t₂ < 0 := lt_of_le_of_ne (le_of_not_gt h2) ht₂
      have h0mem : (0 : ℝ) ∈ Set.uIcc (p.eval t₁) (p.eval t₂) :=
        Set.mem_uIcc.mpr (Or.inr ⟨hlt2.le, h1.le⟩)
      obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc p.continuous.continuousOn h0mem
      exact hne r hr hr0
    · intro h2
      by_contra h1
      have hlt1 : p.eval t₁ < 0 := lt_of_le_of_ne (le_of_not_gt h1) ht₁
      have h0mem : (0 : ℝ) ∈ Set.uIcc (p.eval t₁) (p.eval t₂) :=
        Set.mem_uIcc.mpr (Or.inl ⟨hlt1.le, h2.le⟩)
      obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc p.continuous.continuousOn h0mem
      exact hne r hr hr0
  cases rel with
  | eq =>
    simp [ht₁, ht₂]
  | ge =>
    simp only [PolySignRel.eval_ge]
    exact ⟨fun h ↦ (hpos_iff.mp (lt_of_le_of_ne h ht₁.symm)).le,
      fun h ↦ (hpos_iff.mpr (lt_of_le_of_ne h ht₂.symm)).le⟩
  | le =>
    simp only [PolySignRel.eval_le]
    exact ⟨fun h ↦ le_of_not_gt fun h2 ↦ not_lt_of_ge h (hpos_iff.mpr h2),
      fun h ↦ le_of_not_gt fun h1 ↦ not_lt_of_ge h (hpos_iff.mp h1)⟩

private lemma length_le_of_Ioo_subset_volume_le {u v ε : ℝ} {S : Set (Fin 1 → ℝ)}
    (hε : 0 < ε)
    (hsub : {x : Fin 1 → ℝ | u < x 0 ∧ x 0 < v} ⊆ S)
    (hvol : MeasureTheory.volume S ≤ ENNReal.ofReal ε) :
    v - u ≤ ε := by
  by_contra hgt
  let δ : ℝ := (v - u - ε) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let a : Fin 1 → ℝ := fun _ ↦ u + δ
  let b : Fin 1 → ℝ := fun _ ↦ v - δ
  have hbox_sub : Set.Icc a b ⊆ S := by
    intro x hx
    apply hsub
    have hlo : u + δ ≤ x 0 := hx.1 0
    have hhi : x 0 ≤ v - δ := hx.2 0
    exact ⟨by linarith, by linarith⟩
  have hvol_box : ENNReal.ofReal ((v - u + ε) / 2) ≤ ENNReal.ofReal ε := by
    have heq : (v - δ) - (u + δ) = (v - u + ε) / 2 := by dsimp only [δ]; ring
    calc ENNReal.ofReal ((v - u + ε) / 2)
        = ∏ i : Fin 1, ENNReal.ofReal (b i - a i) := by
            rw [Fintype.prod_unique]; dsimp only [a, b]; rw [heq]
      _ = MeasureTheory.volume (Set.Icc a b) := Real.volume_Icc_pi.symm
      _ ≤ MeasureTheory.volume S := measure_mono hbox_sub
      _ ≤ ENNReal.ofReal ε := hvol
  have hle_real : (v - u + ε) / 2 ≤ ε :=
    (ENNReal.ofReal_le_ofReal_iff hε.le).mp hvol_box
  linarith

/-- **Explicit one-dimensional ($b = 1$) ball-covering theorem**: for every $B \in \mathbb{N}$,
$S \subseteq [0, 1]^1$ of semi-algebraic degree at most $B$, and $\varepsilon > 0$ with
$\mathrm{vol}(S) \le \varepsilon$, $S$ can be covered by at most $B^3$ closed Euclidean
$\varepsilon$-balls (explicit exponent $C = 3$). -/
theorem ball_covering_dim_one {B : ℕ} {S : Set (Fin 1 → ℝ)} {ε : ℝ}
    (hsub : S ⊆ Set.Icc 0 1) (hS : IsWithDegree 1 B S) (hε : 0 < ε)
    (hvol : MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ (1 : ℕ))) :
    ∃ t : Finset (Fin 1 → ℝ),
      (t.card : ℝ) ≤ (B : ℝ) ^ (3 : ℕ) * ε ^ (1 - ((1 : ℕ) : ℝ)) ∧
      S ⊆ ⋃ c ∈ t, {x : Fin 1 → ℝ | ‖WithLp.toLp 2 (x - c)‖ ≤ ε} := by
  classical
  by_cases hB1 : B ≤ 1
  · obtain ⟨t, ht_le, ht_cov⟩ := ball_covering_of_degree_le_one le_rfl hB1 hsub hS hε
    refine ⟨t, ht_le.trans ?_, ht_cov⟩
    rcases (show B = 0 ∨ B = 1 by omega) with rfl | rfl <;> norm_num
  rcases (isWithDegree_def 1 B S).mp hS with ⟨s, d, m, P, L, rel, hsd, hdeg, hSEq⟩
  let q : Fin s → Polynomial ℝ := fun i ↦
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) (P i)
  let R : Finset ℝ := Finset.univ.biUnion fun i : Fin s ↦ (q i).roots.toFinset
  have hR_card : R.card ≤ B := by
    calc R.card
        ≤ ∑ i : Fin s, (q i).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin s, Multiset.card (q i).roots :=
          Finset.sum_le_sum fun i _ ↦ Multiset.toFinset_card_le _
      _ ≤ ∑ i : Fin s, (q i).natDegree :=
          Finset.sum_le_sum fun i _ ↦ Polynomial.card_roots' (q i)
      _ ≤ ∑ _i : Fin s, d :=
          Finset.sum_le_sum fun i _ ↦ (natDegree_univariate_le (P i)).trans (hdeg i)
      _ = s * d := by simp
      _ ≤ B := hsd
  let F : Finset ℝ := insert 0 (insert 1 (R.filter fun r ↦ 0 ≤ r ∧ r ≤ 1))
  have h0F : (0 : ℝ) ∈ F := Finset.mem_insert_self 0 _
  have h1F : (1 : ℝ) ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hF_card : F.card ≤ B + 2 := by
    calc F.card
        ≤ (insert (1 : ℝ) (R.filter fun r ↦ 0 ≤ r ∧ r ≤ 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (R.filter fun r ↦ 0 ≤ r ∧ r ≤ 1).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ R.card + 2 := by
          have := Finset.card_filter_le R (fun r ↦ 0 ≤ r ∧ r ≤ 1)
          omega
      _ ≤ B + 2 := Nat.add_le_add_right hR_card 2
  let F_lt : Finset ℝ := F.filter fun u ↦ u < 1
  have hF_lt_sub : F_lt ⊆ F.erase 1 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨ne_of_lt hu.2, hu.1⟩
  have hF_lt_card : F_lt.card ≤ B + 1 := by
    have herase : (F.erase 1).card = F.card - 1 := Finset.card_erase_of_mem h1F
    have hle := Finset.card_le_card hF_lt_sub
    omega
  let nextF : ℝ → ℝ := fun u ↦
    if hu : (F.filter fun b ↦ u < b).Nonempty then (F.filter fun b ↦ u < b).min' hu else 1
  have hnextF_spec : ∀ {u : ℝ}, u < 1 →
      nextF u ∈ F ∧ u < nextF u ∧ nextF u ≤ 1 ∧ ∀ b ∈ F, u < b → nextF u ≤ b := by
    intro u hu
    have hne : (F.filter fun b ↦ u < b).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨h1F, hu⟩⟩
    have heq : nextF u = (F.filter fun b ↦ u < b).min' hne := dite_eq_left hne
    have hmem := Finset.min'_mem (F.filter fun b ↦ u < b) hne
    rw [Finset.mem_filter] at hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [heq]; exact hmem.1
    · rw [heq]; exact hmem.2
    · rw [heq]; exact Finset.min'_le _ 1 (Finset.mem_filter.mpr ⟨h1F, hu⟩)
    · intro b hb hub
      rw [heq]
      exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hb, hub⟩)
  let U_good : Finset ℝ := F_lt.filter fun u ↦
    ∃ y : Fin 1 → ℝ, y ∈ S ∧ u < y 0 ∧ y 0 < nextF u
  let t : Finset (Fin 1 → ℝ) :=
    F.image (fun r : ℝ ↦ fun _ : Fin 1 ↦ r) ∪
      U_good.image (fun u : ℝ ↦ fun _ : Fin 1 ↦ (u + nextF u) / 2)
  refine ⟨t, ?_, ?_⟩
  · have ht_card_nat : t.card ≤ B ^ 3 := by
      have hU_card : U_good.card ≤ B + 1 := (Finset.card_filter_le _ _).trans hF_lt_card
      have ht_sum : t.card ≤ F.card + U_good.card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      have ht_lin : t.card ≤ 2 * B + 3 := by omega
      let k : ℕ := B - 2
      have hBk : B = k + 2 := by omega
      have hpoly : 2 * B + 3 ≤ B ^ 3 := by
        rw [hBk]
        calc 2 * (k + 2) + 3 = 2 * k + 7 := by ring
          _ ≤ k ^ 3 + 6 * k ^ 2 + 12 * k + 8 := by nlinarith
          _ = (k + 2) ^ 3 := by ring
      exact ht_lin.trans hpoly
    have hcast : (t.card : ℝ) ≤ (B : ℝ) ^ 3 := by exact_mod_cast ht_card_nat
    simpa only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] using hcast
  · intro x hxS
    have hxIcc := hsub hxS
    have hx0 : 0 ≤ x 0 := hxIcc.1 0
    have hx1 : x 0 ≤ 1 := hxIcc.2 0
    by_cases hxF : x 0 ∈ F
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun _ ↦ x 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxF), ?_⟩
      have hxeq : x - (fun _ : Fin 1 ↦ x 0) = 0 := by
        ext i; rw [Fin.eq_zero i]; simp
      rw [hxeq]
      simp [hε.le]
    · have hx_gt0 : 0 < x 0 := lt_of_le_of_ne hx0 fun h ↦ hxF (h ▸ h0F)
      have hx_lt1 : x 0 < 1 := lt_of_le_of_ne hx1 fun h ↦ hxF (h ▸ h1F)
      have hlo_ne : (F.filter fun a ↦ a < x 0).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨h0F, hx_gt0⟩⟩
      let u : ℝ := (F.filter fun a ↦ a < x 0).max' hlo_ne
      have hu_mem_filt := Finset.max'_mem (F.filter fun a ↦ a < x 0) hlo_ne
      rw [Finset.mem_filter] at hu_mem_filt
      have huF : u ∈ F := hu_mem_filt.1
      have hux : u < x 0 := hu_mem_filt.2
      have hu_lt1 : u < 1 := hux.trans hx_lt1
      have hu_F_lt : u ∈ F_lt := Finset.mem_filter.mpr ⟨huF, hu_lt1⟩
      obtain ⟨_, _, hnext_le1, hnext_min⟩ := hnextF_spec hu_lt1
      have hu_nonneg : 0 ≤ u := by
        rcases Finset.mem_insert.mp huF with hu0 | h1
        · linarith
        · rcases Finset.mem_insert.mp h1 with hu1 | h2
          · linarith
          · exact (Finset.mem_filter.mp h2).2.1
      have hx_lt_next : x 0 < nextF u := by
        by_contra hge
        have hle : nextF u ≤ x 0 := le_of_not_gt hge
        have hlt : nextF u < x 0 := lt_of_le_of_ne hle fun h ↦
          hxF (h ▸ (hnextF_spec hu_lt1).1)
        have hle_u : nextF u ≤ u :=
          Finset.le_max' _ (nextF u)
            (Finset.mem_filter.mpr ⟨(hnextF_spec hu_lt1).1, hlt⟩)
        linarith
      have hu_good : u ∈ U_good :=
        Finset.mem_filter.mpr ⟨hu_F_lt, ⟨x, hxS, hux, hx_lt_next⟩⟩
      have hIoo_sub : {z : Fin 1 → ℝ | u < z 0 ∧ z 0 < nextF u} ⊆ S := by
        intro z ⟨huz, hz_next⟩
        have hno_root : ∀ (i : Fin s), q i ≠ 0 →
            ∀ r ∈ Set.uIcc (x 0) (z 0), r ∉ (q i).roots := by
          intro i _ r hr hr_root
          have hr_gt_u : u < r := by
            rcases Set.mem_uIcc.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          have hr_lt_next : r < nextF u := by
            rcases Set.mem_uIcc.mp hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
          have hrR : r ∈ R := Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr hr_root⟩
          have hrF : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hrR, by linarith, by linarith⟩))
          have := hnext_min r hrF hr_gt_u
          linarith
        rw [hSEq] at hxS ⊢
        simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hxS ⊢
        rcases hxS with ⟨j, hj⟩
        refine ⟨j, fun l hl ↦ ?_⟩
        have hx_eval := hj l hl
        rw [← eval_univariate_eq] at hx_eval ⊢
        exact (polySignRel_congr_of_no_root (q l) (hno_root l) (rel j l)).mp hx_eval
      have hlen_le : nextF u - u ≤ ε := by
        have hvol' : MeasureTheory.volume S ≤ ENNReal.ofReal ε := by
          simpa only [pow_one] using hvol
        exact length_le_of_Ioo_subset_volume_le hε hIoo_sub hvol'
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun _ ↦ (u + nextF u) / 2,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu_good), ?_⟩
      rw [norm_toLp_two_fin_one]
      simp only [Pi.sub_apply]
      rw [abs_le]
      constructor <;> linarith

/-- **One-dimensional ($b = 1$) Bourgain ball-covering theorem**: existential corollary of
`ball_covering_dim_one` matching the signature of `bourgain_ball_covering` with $C = 3$. -/
theorem bourgain_ball_covering_dim_one :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (B : ℕ) (S : Set (Fin 1 → ℝ)) (ε : ℝ),
        S ⊆ Set.Icc 0 1 →
        IsWithDegree 1 B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ (1 : ℕ)) →
        ∃ t : Finset (Fin 1 → ℝ),
          (t.card : ℝ) ≤ (B : ℝ) ^ C * ε ^ (1 - ((1 : ℕ) : ℝ)) ∧
          S ⊆ ⋃ c ∈ t, {x : Fin 1 → ℝ | ‖WithLp.toLp 2 (x - c)‖ ≤ ε} :=
  ⟨3, by decide, fun _ _ _ hsub hS hε _ hvol ↦
    ball_covering_dim_one hsub hS hε hvol⟩

/-! ### 3. Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

/-- **Sharpness of the volume bound $\mathrm{vol}(S) \le \varepsilon^b$**: in dimension $b = 1$,
$S = [0, 1]^1$ satisfies `IsWithDegree 1 2 S` (`isWithDegree_unitCube 1`), yet whenever
$\varepsilon > 0$ and $2 \varepsilon \cdot 2^C < 1$, no family $t$ of at most
$2^C \varepsilon^{1 - 1} = 2^C$ closed $\varepsilon$-balls can cover $[0, 1]^1$. -/
theorem not_ball_covering_without_volume_bound (C : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 2 * ε * (2 : ℝ) ^ C < 1) :
    ¬ ∃ t : Finset (Fin 1 → ℝ),
      (t.card : ℝ) ≤ (2 : ℝ) ^ C * ε ^ (1 - ((1 : ℕ) : ℝ)) ∧
      Set.Icc (0 : Fin 1 → ℝ) 1 ⊆ ⋃ c ∈ t, Metric.closedBall c ε := by
  rintro ⟨t, ht_card, ht_cov⟩
  have hball_vol : ∀ c : Fin 1 → ℝ,
      MeasureTheory.volume (Metric.closedBall c ε) = ENNReal.ofReal (2 * ε) := by
    intro c
    have hball_eq : Metric.closedBall c ε =
        Set.Icc (fun _ : Fin 1 ↦ c 0 - ε) (fun _ : Fin 1 ↦ c 0 + ε) := by
      ext x
      simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_Icc, Pi.le_def]
      rw [pi_norm_le_iff_of_nonneg hε.le]
      simp only [Fin.forall_fin_one, Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hball_eq, Real.volume_Icc_pi, Fintype.prod_unique]
    ring_nf
  have hcube_vol : MeasureTheory.volume (Set.Icc (0 : Fin 1 → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi, Fintype.prod_unique]
    simp
  have hvol_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((t.card : ℝ) * (2 * ε)) := by
    calc (1 : ℝ≥0∞)
        = MeasureTheory.volume (Set.Icc (0 : Fin 1 → ℝ) 1) := hcube_vol.symm
      _ ≤ MeasureTheory.volume (⋃ c ∈ t, Metric.closedBall c ε) := measure_mono ht_cov
      _ ≤ ∑ c ∈ t, MeasureTheory.volume (Metric.closedBall c ε) := measure_biUnion_finset_le t _
      _ = ∑ _c ∈ t, ENNReal.ofReal (2 * ε) := Finset.sum_congr rfl fun c _ ↦ hball_vol c
      _ = (t.card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by simp
      _ = ENNReal.ofReal ((t.card : ℝ) * (2 * ε)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg t.card), ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_one] at hvol_le
  have hreal_le : 1 ≤ (t.card : ℝ) * (2 * ε) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (by linarith))).mp hvol_le
  have hcard_le : (t.card : ℝ) ≤ (2 : ℝ) ^ C := by
    simpa only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] using ht_card
  have hmul_le : (t.card : ℝ) * (2 * ε) ≤ (2 : ℝ) ^ C * (2 * ε) :=
    mul_le_mul_of_nonneg_right hcard_le (by linarith)
  linarith

/-- **Sharpness of the scale bound $\varepsilon \le 1$**: in dimension $b = 2$, the singleton
$S = \{(1/2, 1/2)\} \subseteq [0, 1]^2$ satisfies `IsWithDegree 2 2 S` (`isWithDegree_singleton`)
and $\mathrm{vol}(S) = 0 \le \varepsilon^2$, yet for $\varepsilon = 2^{C + 1} > 1$ the bound
$2^C \varepsilon^{1 - 2} = 1/2 < 1$ forces any admissible cover $t$ to be empty, which cannot
cover $S$. -/
theorem not_ball_covering_without_eps_le_one (C : ℕ) :
    ¬ ∃ t : Finset (Fin 2 → ℝ),
      (t.card : ℝ) ≤
        (2 : ℝ) ^ C * ((2 : ℝ) ^ (C + 1)) ^ (1 - ((2 : ℕ) : ℝ)) ∧
      ({fun _ : Fin 2 ↦ (2 : ℝ)⁻¹} : Set (Fin 2 → ℝ)) ⊆
        ⋃ c ∈ t, Metric.closedBall c ((2 : ℝ) ^ (C + 1)) := by
  rintro ⟨t, ht_card, ht_cov⟩
  have hrhs : (2 : ℝ) ^ C * ((2 : ℝ) ^ (C + 1)) ^ (1 - ((2 : ℕ) : ℝ)) = 1 / 2 := by
    have hexp : (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, pow_succ]
    have h2C_ne : (2 : ℝ) ^ C ≠ 0 := pow_ne_zero C (by norm_num)
    field_simp [h2C_ne]
  rw [hrhs] at ht_card
  have ht0 : t.card = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  have htempty : t = ∅ := Finset.card_eq_zero.mp ht0
  subst htempty
  have hmem := ht_cov (Set.mem_singleton (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹))
  simp at hmem

end PaperLib.Semialgebraic
