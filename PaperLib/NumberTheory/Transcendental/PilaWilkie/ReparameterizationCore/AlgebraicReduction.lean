module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Geometry.RealAlgebraic.Nash.Comp
import TauCeti.Geometry.RealAlgebraic.Nash.Graph
import TauCeti.Geometry.RealAlgebraic.Nash.Implicit
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Pila's Bounded-Degree Algebraic Reduction for O-Minimal Point Counting

Proves, under standard Lean axioms, Pila's (2009) bounded-degree algebraic reduction: reducing
$|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$ for definable $X \subseteq \mathbb{R}^n$ to
covering rational points $Z(\mathbb{Q}, T')$ of definable lifts $Z \subseteq \mathbb{R}^M$ by at
most $C' (T')^{\varepsilon'}$ regular Nash blocks.

## Main definitions

- `PaperLib.Real.monicPolyOfVec`: the monic degree-$d$ real polynomial attached to a coefficient
  vector in $\mathbb{R}^d$.
- `PaperLib.Real.separableRealRootLocus`: the locus of coefficient vectors whose monic polynomial
  has a prescribed number of distinct simple real roots.
- `PaperLib.Real.orderedRealRoot`: the $r$-th smallest real root branch on the simple real-root
  locus.

## Main results

- `PaperLib.Real.isOpen_separableRealRootLocus`, `PaperLib.Real.continuousOn_orderedRealRoot`,
  `PaperLib.Real.OMinimalStructure.isDefinable_separableRealRootLocus`,
  `PaperLib.Real.OMinimalStructure.isDefinableFun_orderedRealRoot`,
  `PaperLib.Real.isSemialgebraic_separableRealRootLocus`,
  `PaperLib.Real.isSemialgebraicOn_orderedRealRoot`, `PaperLib.Real.isNashAt_orderedRealRoot`:
  openness, continuity, o-minimal definability, semialgebraicity, and Nash regularity of simple
  real-root branches.
- `PaperLib.Real.exists_monicMinpoly_ratCoeffs_height_le`: Mahler-measure height bound
  $2^k T^k$ on minimal polynomial coefficients.
- `PaperLib.Real.OMinimalStructure.subsingleton_image_inter_transcendentalPart_of_isRegularBlock`,
  `PaperLib.Real.OMinimalStructure.card_image_inter_transcendentalPart_le_one_of_isRegularBlock`:
  Nash block collapse into $X^{\mathrm{alg}}$ or a singleton.
- `PaperLib.Real.OMinimalStructure.pila_boundedDegree_of_blockCover`: bounded-degree counting
  reduction from rational regular Nash block coverings.

## References

- J. Pila, *On the algebraic points of a definable set*, Selecta Math. (N.S.) 15 (2009), no. 1,
  151–170.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
- L. van den Dries, *Tame Topology and o-Minimal Structures*, London Math. Soc. Lecture Note Ser.
  248, Cambridge Univ. Press, 1998.
-/

public section

open Filter IntermediateField Polynomial Real Set Topology
open Real.OMinimalStructure

namespace PaperLib.Real

/-! ### Monic Real Polynomials and the Simple Real-Root Locus -/

/-- The monic real polynomial $X^d + \sum_{m < d} c_m X^m$ associated to a coefficient vector
`c : Fin d → ℝ`. -/
noncomputable def monicPolyOfVec {d : ℕ} (c : Fin d → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ d + ∑ m : Fin d, Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)

/-- Explicit unfolding of `PaperLib.Real.monicPolyOfVec`. -/
theorem monicPolyOfVec_def {d : ℕ} (c : Fin d → ℝ) :
    monicPolyOfVec c =
      Polynomial.X ^ d + ∑ m : Fin d, Polynomial.C (c m) * Polynomial.X ^ (m : ℕ) := by rfl

private lemma degree_lower_sum_lt {d : ℕ} (c : Fin d → ℝ) :
    (∑ m : Fin d, Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)).degree <
      (Polynomial.X ^ d : Polynomial ℝ).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun m _ ↦ ?_)
  calc (Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)).degree
      ≤ (Polynomial.C (c m)).degree + (Polynomial.X ^ (m : ℕ)).degree := Polynomial.degree_mul_le ..
    _ ≤ 0 + (m : ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
    _ = ((m : ℕ) : WithBot ℕ) := zero_add _
    _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr m.isLt

/-- The polynomial `PaperLib.Real.monicPolyOfVec c` is monic. -/
theorem monic_monicPolyOfVec {d : ℕ} (c : Fin d → ℝ) : (monicPolyOfVec c).Monic :=
  (Polynomial.monic_X_pow d).add_of_left (degree_lower_sum_lt c)

/-- The polynomial `PaperLib.Real.monicPolyOfVec c` has natural degree `d`. -/
@[simp]
theorem natDegree_monicPolyOfVec {d : ℕ} (c : Fin d → ℝ) : (monicPolyOfVec c).natDegree = d := by
  rw [monicPolyOfVec_def, Polynomial.natDegree_add_eq_left_of_degree_lt (degree_lower_sum_lt c),
    Polynomial.natDegree_X_pow]

/-- Evaluation formula for `PaperLib.Real.monicPolyOfVec`. -/
@[simp, grind =]
theorem eval_monicPolyOfVec {d : ℕ} (c : Fin d → ℝ) (t : ℝ) :
    (monicPolyOfVec c).eval t = t ^ d + ∑ m : Fin d, c m * t ^ (m : ℕ) := by
  rw [monicPolyOfVec_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    ← Polynomial.coe_evalRingHom, map_sum]; simp

private lemma eval_derivative_monicPolyOfVec {d : ℕ} (c : Fin d → ℝ) (t : ℝ) :
    (monicPolyOfVec c).derivative.eval t =
      (d : ℝ) * t ^ (d - 1) + ∑ m : Fin d, c m * ((m : ℝ) * t ^ ((m : ℕ) - 1)) := by
  rw [monicPolyOfVec_def, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_sum, Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.derivative_X_pow]

/-- The **simple real-root locus** `PaperLib.Real.separableRealRootLocus d s`: coefficient vectors
`c : Fin d → ℝ` whose monic polynomial `PaperLib.Real.monicPolyOfVec c` has exact count `s` of
distinct real roots, all of which are simple. -/
def separableRealRootLocus (d s : ℕ) : Set (Fin d → ℝ) :=
  {c : Fin d → ℝ | ∃ α : Fin s → ℝ, StrictMono α ∧
    (∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = α r) ∧
    (∀ r : Fin s, (monicPolyOfVec c).derivative.eval (α r) ≠ 0)}

/-- Explicit set-builder definition of `PaperLib.Real.separableRealRootLocus`. -/
theorem separableRealRootLocus_def (d s : ℕ) :
    separableRealRootLocus d s =
      {c : Fin d → ℝ | ∃ α : Fin s → ℝ, StrictMono α ∧
        (∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = α r) ∧
        (∀ r : Fin s, (monicPolyOfVec c).derivative.eval (α r) ≠ 0)} := by rfl

/-- Membership characterization for `PaperLib.Real.separableRealRootLocus`. -/
@[grind =]
theorem mem_separableRealRootLocus_iff {d s : ℕ} {c : Fin d → ℝ} :
    c ∈ separableRealRootLocus d s ↔
      ∃ α : Fin s → ℝ, StrictMono α ∧
        (∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = α r) ∧
        (∀ r : Fin s, (monicPolyOfVec c).derivative.eval (α r) ≠ 0) := by rfl

private lemma strictMono_eq_of_exists_iff {s : ℕ} {α β : Fin s → ℝ}
    (hα : StrictMono α) (hβ : StrictMono β)
    (hrange : ∀ t : ℝ, (∃ r : Fin s, t = α r) ↔ (∃ r : Fin s, t = β r)) : α = β := by
  classical
  by_contra hne
  have hex : ∃ n : ℕ, ∃ h : n < s, α ⟨n, h⟩ ≠ β ⟨n, h⟩ := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne; exact ⟨r.1, r.2, hr⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hne₀⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin s, j.1 < n₀ → α j = β j := fun j hj ↦
    by_contra fun hne' ↦ Nat.find_min hex hj ⟨j.2, hne'⟩
  let r₀ : Fin s := ⟨n₀, hn₀⟩
  rcases lt_or_gt_of_ne hne₀ with hlt | hgt
  · obtain ⟨j, hj⟩ := (hrange (α r₀)).mp ⟨r₀, rfl⟩
    rcases lt_or_ge j.1 n₀ with hjlt | hjge
    · exact (ne_of_gt (hα (show j < r₀ from hjlt))) (hj.trans (hmin j hjlt).symm)
    · linarith [hβ.monotone (show r₀ ≤ j from hjge)]
  · obtain ⟨j, hj⟩ := (hrange (β r₀)).mpr ⟨r₀, rfl⟩
    rcases lt_or_ge j.1 n₀ with hjlt | hjge
    · exact (ne_of_gt (hβ (show j < r₀ from hjlt))) (hj.trans (hmin j hjlt))
    · linarith [hα.monotone (show r₀ ≤ j from hjge)]

section OrderedRealRoot

/-- The `r`-th smallest real root of `PaperLib.Real.monicPolyOfVec c` for
`c ∈ separableRealRootLocus d s`, and `0` outside the locus. -/
noncomputable def orderedRealRoot (d s : ℕ) (r : Fin s) (c : Fin d → ℝ) : ℝ :=
  @dite ℝ (c ∈ separableRealRootLocus d s) (Classical.propDecidable _)
    (fun hc ↦ Classical.choose hc r) (fun _ ↦ 0)

/-- Outside `PaperLib.Real.separableRealRootLocus d s`, `PaperLib.Real.orderedRealRoot` takes the
default value `0`. -/
theorem orderedRealRoot_of_notMem {d s : ℕ} (r : Fin s) {c : Fin d → ℝ}
    (hc : c ∉ separableRealRootLocus d s) : orderedRealRoot d s r c = 0 := by
  simp only [orderedRealRoot, hc, ↓reduceDIte]

/-- Specification of `PaperLib.Real.orderedRealRoot`: on `PaperLib.Real.separableRealRootLocus d s`,
the branches `r ↦ orderedRealRoot d s r c` strictly increasingly enumerate all real roots of
`PaperLib.Real.monicPolyOfVec c`, and every root is simple. -/
theorem orderedRealRoot_spec {d s : ℕ} {c : Fin d → ℝ} (hc : c ∈ separableRealRootLocus d s) :
    StrictMono (fun r : Fin s ↦ orderedRealRoot d s r c) ∧
      (∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = orderedRealRoot d s r c) ∧
      (∀ r : Fin s, (monicPolyOfVec c).derivative.eval (orderedRealRoot d s r c) ≠ 0) := by
  have hfun : ∀ r : Fin s, orderedRealRoot d s r c = Classical.choose hc r := fun r ↦ by
    simp only [orderedRealRoot, hc, ↓reduceDIte]
  simp_rw [hfun]; exact Classical.choose_spec hc

end OrderedRealRoot

/-- Uniqueness of `PaperLib.Real.orderedRealRoot`: any strictly increasing enumeration of the real
roots of `PaperLib.Real.monicPolyOfVec c` for `c ∈ separableRealRootLocus d s` agrees with
`PaperLib.Real.orderedRealRoot`. -/
theorem orderedRealRoot_eq_of_spec {d s : ℕ} {c : Fin d → ℝ} (hc : c ∈ separableRealRootLocus d s)
    {α : Fin s → ℝ} (hα : StrictMono α)
    (hroots : ∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = α r) (r : Fin s) :
    orderedRealRoot d s r c = α r := by
  obtain ⟨hmono, hspec, _⟩ := orderedRealRoot_spec hc
  exact congrFun (strictMono_eq_of_exists_iff hmono hα fun t ↦ (hspec t).symm.trans (hroots t)) r

/-! ### Openness and Continuity of Simple Real Roots -/

private lemma eval_monicPolyOfVec_ne_zero_of_large {d : ℕ} {c₀ c : Fin d → ℝ}
    (hdist : ‖c - c₀‖ < 1) {t : ℝ} (ht : 2 + ∑ m : Fin d, (|c₀ m| + 1) ≤ |t|) :
    (monicPolyOfVec c).eval t ≠ 0 := by
  intro heval
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [eval_monicPolyOfVec] at heval
  · have hsum_nonneg : 0 ≤ ∑ m : Fin d, (|c₀ m| + 1) :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    have ht1 : 1 ≤ |t| := by linarith
    have hpow_eq : |t| ^ d = |∑ m : Fin d, c m * t ^ (m : ℕ)| := by
      rw [eval_monicPolyOfVec] at heval
      rw [← abs_pow, show t ^ d = -(∑ m : Fin d, c m * t ^ (m : ℕ)) by linarith, abs_neg]
    have hle : |t| ^ d ≤ (∑ m : Fin d, (|c₀ m| + 1)) * |t| ^ (d - 1) := by
      rw [hpow_eq, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [abs_mul, abs_pow]
      have hdiff : |c m - c₀ m| < 1 := (norm_le_pi_norm (c - c₀) m).trans_lt hdist
      have hcm : |c m| ≤ |c₀ m| + 1 := by linarith [abs_sub_abs_le_abs_sub (c m) (c₀ m)]
      exact mul_le_mul hcm (pow_le_pow_right₀ ht1 (Nat.le_sub_one_of_lt m.isLt))
        (pow_nonneg (abs_nonneg t) _) (by positivity)
    have hdiv : |t| ≤ ∑ m : Fin d, (|c₀ m| + 1) := le_of_mul_le_mul_right (by
      rwa [show |t| * |t| ^ (d - 1) = |t| ^ d by
        conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']]) (pow_pos (by linarith) (d - 1))
    linarith

private lemma abs_sum_mul_sub_le {d : ℕ} (c c₀ g B : Fin d → ℝ) (hg : ∀ m, |g m| ≤ B m) :
    |∑ m : Fin d, (c m - c₀ m) * g m| ≤ (1 + ∑ m : Fin d, B m) * ‖c - c₀‖ := by
  calc |∑ m : Fin d, (c m - c₀ m) * g m|
      ≤ ∑ m : Fin d, |(c m - c₀ m) * g m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin d, ‖c - c₀‖ * B m := Finset.sum_le_sum fun m _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (c - c₀) m) (hg m) (abs_nonneg _) (norm_nonneg _)
    _ = (∑ m : Fin d, B m) * ‖c - c₀‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ m : Fin d, B m) * ‖c - c₀‖ := by nlinarith [norm_nonneg (c - c₀)]

private lemma abs_eval_monicPolyOfVec_sub_le {d : ℕ} (c c₀ : Fin d → ℝ) {R t : ℝ} (ht : |t| ≤ R) :
    |(monicPolyOfVec c).eval t - (monicPolyOfVec c₀).eval t| ≤
      (1 + ∑ m : Fin d, R ^ (m : ℕ)) * ‖c - c₀‖ := by
  rw [show (monicPolyOfVec c).eval t - (monicPolyOfVec c₀).eval t =
      ∑ m : Fin d, (c m - c₀ m) * t ^ (m : ℕ) by
    simp only [eval_monicPolyOfVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]]
  exact abs_sum_mul_sub_le c c₀ _ _ fun m ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht _

private lemma abs_eval_deriv_monicPolyOfVec_sub_le {d : ℕ} (c c₀ : Fin d → ℝ) {R t : ℝ}
    (ht : |t| ≤ R) :
    |(monicPolyOfVec c).derivative.eval t - (monicPolyOfVec c₀).derivative.eval t| ≤
      (1 + ∑ m : Fin d, (m : ℝ) * R ^ ((m : ℕ) - 1)) * ‖c - c₀‖ := by
  rw [show (monicPolyOfVec c).derivative.eval t - (monicPolyOfVec c₀).derivative.eval t =
      ∑ m : Fin d, (c m - c₀ m) * ((m : ℝ) * t ^ ((m : ℕ) - 1)) by
    simp only [eval_derivative_monicPolyOfVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← sub_mul]]
  exact abs_sum_mul_sub_le c c₀ _ _ fun m ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.1), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht _) (Nat.cast_nonneg _)

private lemma exists_pos_forall_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  cases nonempty_fintype ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ f hne
    exact ⟨f i₀, hf i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  · exact ⟨1, one_pos, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩

private lemma exists_unique_simple_root_of_scaled {P : Polynomial ℝ} {a b s : ℝ} (hab : a < b)
    (hs : s ≠ 0) (ha : s * P.eval a < 0) (hb : 0 < s * P.eval b)
    (hder : ∀ t ∈ Set.Icc a b, 0 < s * P.derivative.eval t) :
    ∃ β ∈ Set.Ioo a b, P.eval β = 0 ∧ P.derivative.eval β ≠ 0 ∧
      ∀ t ∈ Set.Icc a b, P.eval t = 0 → t = β := by
  let Q : Polynomial ℝ := Polynomial.C s * P
  have hQ_eval : ∀ t, Q.eval t = s * P.eval t := fun t ↦ by simp [Q]
  have hQ_der : ∀ t, deriv (fun u ↦ Q.eval u) t = s * P.derivative.eval t := fun t ↦ by
    rw [(Q.hasDerivAt t).deriv]; simp [Q]
  have hmono : StrictMonoOn (fun u ↦ Q.eval u) (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) Q.continuous.continuousOn fun t ht ↦ by
      rw [hQ_der]; exact hder t (interior_subset ht)
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc hab.le Q.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Q.eval a) (Q.eval b) from
      ⟨by rw [hQ_eval]; exact ha.le, by rw [hQ_eval]; exact hb.le⟩)
  have hPβ : P.eval β = 0 := (mul_eq_zero.mp (hQ_eval β ▸ hβ_eq)).resolve_left hs
  refine ⟨β, ⟨lt_of_le_of_ne hβ_mem.1 fun h ↦ by rw [h, hPβ, mul_zero] at ha; exact lt_irrefl 0 ha,
    lt_of_le_of_ne hβ_mem.2 fun h ↦ by rw [← h, hPβ, mul_zero] at hb; exact lt_irrefl 0 hb⟩, hPβ,
    fun h0 ↦ by have := hder β hβ_mem; rw [h0, mul_zero] at this; exact lt_irrefl 0 this,
    fun t ht ht0 ↦ hmono.injOn ht hβ_mem (by rw [hQ_eval, ht0, mul_zero]; exact hβ_eq.symm)⟩

private lemma exists_ball_separableRealRootLocus_and_dist_lt {d s : ℕ} {c₀ : Fin d → ℝ}
    (hc₀ : c₀ ∈ separableRealRootLocus d s) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c ∈ Metric.ball c₀ ρ,
      c ∈ separableRealRootLocus d s ∧
        ∀ r : Fin s, |orderedRealRoot d s r c - orderedRealRoot d s r c₀| < ε := by
  let α : Fin s → ℝ := fun r ↦ orderedRealRoot d s r c₀
  obtain ⟨hα_mono, hα_roots, hα_deriv⟩ := orderedRealRoot_spec hc₀
  let P₀ : Polynomial ℝ := monicPolyOfVec c₀
  let R : ℝ := 2 + ∑ m : Fin d, (|c₀ m| + 1)
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ m : Fin d, (|c₀ m| + 1) := Finset.sum_nonneg fun m _ ↦ by positivity
    linarith
  have hα_lt_R : ∀ r : Fin s, |α r| < R := fun r ↦ by_contra fun hge ↦
    eval_monicPolyOfVec_ne_zero_of_large (c₀ := c₀) (c := c₀) (by simp)
      (not_lt.mp hge) ((hα_roots (α r)).mpr ⟨r, rfl⟩)
  choose δ_d hδ_d_pos hδ_d using (show ∀ r : Fin s, ∃ δ > 0, ∀ t : ℝ, |t - α r| ≤ δ →
      |P₀.derivative.eval t - P₀.derivative.eval (α r)| ≤ |P₀.derivative.eval (α r)| / 2 from
    fun r ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp P₀.derivative.continuous.continuousAt
        _ (half_pos (abs_pos.mpr (hα_deriv r)))
      exact ⟨δ / 2, half_pos hδ_pos, fun t ht ↦ (hδ (by rw [Real.dist_eq]; linarith)).le⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_forall_le
    (fun r : Fin s ↦ min (δ_d r) ((R - |α r|) / 2))
    (fun r ↦ lt_min (hδ_d_pos r) (half_pos (sub_pos.mpr (hα_lt_R r))))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_forall_le
    (fun p : {p : Fin s × Fin s // p.1 < p.2} ↦ (α p.1.2 - α p.1.1) / 3)
    (fun p ↦ by linarith [hα_mono p.2])
  let δ : ℝ := min ε (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hε (lt_min hδ₁_pos hδ₂_pos)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_der : ∀ r : Fin s, δ ≤ δ_d r := fun r ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans ((hδ₁ r).trans (min_le_left _ _)))
  have hδ_in_R : ∀ r : Fin s, ∀ t ∈ Set.Icc (α r - δ) (α r + δ), |t| ≤ R := fun r t ht ↦ by
    have hRα : δ ≤ (R - |α r|) / 2 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans ((hδ₁ r).trans (min_le_right _ _)))
    have hαR := hα_lt_R r; have habs := abs_le.mp (le_refl |α r|)
    rw [abs_le]; exact ⟨by linarith [ht.1, habs.1], by linarith [ht.2, habs.2]⟩
  have hδ_disj : ∀ r₁ r₂ : Fin s, r₁ < r₂ → α r₁ + δ < α r₂ - δ := fun r₁ r₂ hlt ↦ by
    have h3 : δ ≤ (α r₂ - α r₁) / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (hδ₂ ⟨(r₁, r₂), hlt⟩))
    linarith [hα_mono hlt]
  let sg : Fin s → ℝ := fun r ↦ if 0 < P₀.derivative.eval (α r) then 1 else -1
  have hsg_ne : ∀ r, sg r ≠ 0 := fun r ↦ by dsimp only [sg]; split_ifs <;> norm_num
  have hsg_abs : ∀ r, |sg r| = 1 := fun r ↦ by dsimp only [sg]; split_ifs <;> norm_num
  have hsg_der : ∀ r, sg r * P₀.derivative.eval (α r) = |P₀.derivative.eval (α r)| := fun r ↦ by
    dsimp only [sg]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (hα_deriv r))]
  have hsg_Icc : ∀ r : Fin s, ∀ t ∈ Set.Icc (α r - δ) (α r + δ),
      |P₀.derivative.eval (α r)| / 2 ≤ sg r * P₀.derivative.eval t := fun r t ht ↦ by
    have h1 := hδ_d r t (abs_le.mpr ⟨by linarith [ht.1, hδ_le_der r],
      by linarith [ht.2, hδ_le_der r]⟩)
    have h2 : |sg r * P₀.derivative.eval t - sg r * P₀.derivative.eval (α r)| ≤
        |P₀.derivative.eval (α r)| / 2 := by
      rw [← mul_sub, abs_mul, hsg_abs r, one_mul]; exact h1
    rw [hsg_der r] at h2; linarith [(abs_le.mp h2).1]
  have hP₀_end : ∀ r : Fin s,
      sg r * P₀.eval (α r - δ) < 0 ∧ 0 < sg r * P₀.eval (α r + δ) := fun r ↦ by
    let Q₀ : Polynomial ℝ := Polynomial.C (sg r) * P₀
    have hzero : Q₀.eval (α r) = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        show P₀.eval (α r) = 0 from (hα_roots (α r)).mpr ⟨r, rfl⟩, mul_zero]
    have hmono : StrictMonoOn (fun u ↦ Q₀.eval u) (Set.Icc (α r - δ) (α r + δ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) Q₀.continuous.continuousOn fun t ht ↦ by
        rw [(Q₀.hasDerivAt t).deriv]; simp only [Q₀, Polynomial.derivative_C_mul,
          Polynomial.eval_mul, Polynomial.eval_C]
        linarith [hsg_Icc r t (interior_subset ht), abs_pos.mpr (hα_deriv r)]
    have h1 := hmono (a := α r - δ) (b := α r) ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    have h2 := hmono (a := α r) (b := α r + δ) ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp only at h1 h2; rw [hzero] at h1 h2
    exact ⟨by simpa [Q₀] using h1, by simpa [Q₀] using h2⟩
  let K : Set ℝ := Set.Icc (-R) R \ ⋃ r : Fin s, Set.Ioo (α r - δ) (α r + δ)
  obtain ⟨η, hη_pos, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ t ∈ K, η ≤ |P₀.eval t| := by
    by_cases hne : K.Nonempty
    · obtain ⟨t₀, ht₀, hmin⟩ :=
        (isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)).exists_isMinOn hne
          P₀.continuous.abs.continuousOn
      have hne0 : P₀.eval t₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨r, rfl⟩ := (hα_roots t₀).mp h0
        exact ht₀.2 (mem_iUnion.mpr ⟨r, by linarith, by linarith⟩)
      exact ⟨|P₀.eval t₀|, abs_pos.mpr hne0, fun t ht ↦ hmin ht⟩
    · exact ⟨1, one_pos, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩
  obtain ⟨η_end, hη_end_pos, hη_end⟩ := exists_pos_forall_le
    (fun r : Fin s ↦ min (-(sg r * P₀.eval (α r - δ))) (sg r * P₀.eval (α r + δ)))
    (fun r ↦ lt_min (by linarith [(hP₀_end r).1]) (hP₀_end r).2)
  obtain ⟨η_der, hη_der_pos, hη_der⟩ := exists_pos_forall_le
    (fun r : Fin s ↦ |P₀.derivative.eval (α r)| / 2)
    (fun r ↦ half_pos (abs_pos.mpr (hα_deriv r)))
  let M₀ : ℝ := 1 + ∑ m : Fin d, R ^ (m : ℕ)
  let M₁ : ℝ := 1 + ∑ m : Fin d, (m : ℝ) * R ^ ((m : ℕ) - 1)
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ m : Fin d, R ^ (m : ℕ) := Finset.sum_nonneg fun m _ ↦ pow_nonneg hR_pos.le _
    linarith
  have hM₁_pos : 0 < M₁ := by
    have : 0 ≤ ∑ m : Fin d, (m : ℝ) * R ^ ((m : ℕ) - 1) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR_pos.le _)
    linarith
  let ρ : ℝ := min 1 (min (η / (2 * M₀)) (min (η_end / (2 * M₀)) (η_der / (2 * M₁))))
  refine ⟨ρ, lt_min one_pos (lt_min (div_pos hη_pos (by linarith))
    (lt_min (div_pos hη_end_pos (by linarith)) (div_pos hη_der_pos (by linarith)))),
    fun c hc ↦ ?_⟩
  have hdist : ‖c - c₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
  have hM₀_eta : M₀ * ‖c - c₀‖ < η / 2 := by
    linarith [(lt_div_iff₀ (show 0 < 2 * M₀ by linarith)).mp
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))]
  have hM₀_end : M₀ * ‖c - c₀‖ < η_end / 2 := by
    linarith [(lt_div_iff₀ (show 0 < 2 * M₀ by linarith)).mp
      (hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))]
  have hM₁_der : M₁ * ‖c - c₀‖ < η_der / 2 := by
    linarith [(lt_div_iff₀ (show 0 < 2 * M₁ by linarith)).mp
      (hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))]
  let Pc : Polynomial ℝ := monicPolyOfVec c
  choose β hβ_open hβ_root hβ_deriv hβ_uniq using fun r : Fin s ↦ by
    have hsub_end : ∀ t ∈ Set.Icc (α r - δ) (α r + δ),
        |sg r * Pc.eval t - sg r * P₀.eval t| < η_end / 2 := fun t ht ↦ by
      rw [← mul_sub, abs_mul, hsg_abs r, one_mul]
      exact (abs_eval_monicPolyOfVec_sub_le c c₀ (hδ_in_R r t ht)).trans_lt hM₀_end
    have hsub_der : ∀ t ∈ Set.Icc (α r - δ) (α r + δ),
        |sg r * Pc.derivative.eval t - sg r * P₀.derivative.eval t| < η_der / 2 := fun t ht ↦ by
      rw [← mul_sub, abs_mul, hsg_abs r, one_mul]
      exact (abs_eval_deriv_monicPolyOfVec_sub_le c c₀ (hδ_in_R r t ht)).trans_lt hM₁_der
    refine exists_unique_simple_root_of_scaled (P := Pc) (a := α r - δ) (b := α r + δ)
      (by linarith) (hsg_ne r) ?_ ?_ fun t ht ↦ ?_
    · linarith [(abs_lt.mp (hsub_end (α r - δ) ⟨le_rfl, by linarith⟩)).2,
        (hη_end r).trans (min_le_left _ _)]
    · linarith [(abs_lt.mp (hsub_end (α r + δ) ⟨by linarith, le_rfl⟩)).1,
        (hη_end r).trans (min_le_right _ _)]
    · linarith [hsg_Icc r t ht, hη_der r, (abs_lt.mp (hsub_der t ht)).1]
  have hβ_mono : StrictMono β := fun r₁ r₂ hlt ↦ by
    linarith [(hβ_open r₁).2, (hβ_open r₂).1, hδ_disj r₁ r₂ hlt]
  have hβ_all : ∀ t : ℝ, Pc.eval t = 0 ↔ ∃ r : Fin s, t = β r := fun t ↦ by
    refine ⟨fun ht0 ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hβ_root r⟩
    have ht_lt_R : |t| < R := by_contra fun hge ↦
      eval_monicPolyOfVec_ne_zero_of_large (hdist.trans_le (min_le_left _ _)) (not_lt.mp hge) ht0
    by_cases htU : t ∈ ⋃ r : Fin s, Set.Ioo (α r - δ) (α r + δ)
    · obtain ⟨r, hr⟩ := mem_iUnion.mp htU
      exact ⟨r, hβ_uniq r t ⟨hr.1.le, hr.2.le⟩ ht0⟩
    · have h1 := hη t ⟨abs_le.mp ht_lt_R.le, htU⟩
      have h2 := (abs_eval_monicPolyOfVec_sub_le c c₀ ht_lt_R.le).trans_lt hM₀_eta
      rw [ht0, zero_sub, abs_neg] at h2; linarith
  have hc_mem : c ∈ separableRealRootLocus d s := ⟨β, hβ_mono, hβ_all, hβ_deriv⟩
  refine ⟨hc_mem, fun r ↦ ?_⟩
  rw [orderedRealRoot_eq_of_spec hc_mem hβ_mono hβ_all r, abs_lt]
  exact ⟨by linarith [(hβ_open r).1, hδ_le_ε], by linarith [(hβ_open r).2, hδ_le_ε]⟩

/-- The simple real-root locus `PaperLib.Real.separableRealRootLocus d s` is open in `Fin d → ℝ`.
-/
theorem isOpen_separableRealRootLocus (d s : ℕ) : IsOpen (separableRealRootLocus d s) :=
  Metric.isOpen_iff.mpr fun _ hc₀ ↦
    let ⟨ρ, hρ_pos, hρ⟩ := exists_ball_separableRealRootLocus_and_dist_lt hc₀ one_pos
    ⟨ρ, hρ_pos, fun c hc ↦ (hρ c hc).1⟩

/-- Every ordered simple real-root branch `PaperLib.Real.orderedRealRoot d s r` is continuous on
`PaperLib.Real.separableRealRootLocus d s`. -/
theorem continuousOn_orderedRealRoot (d s : ℕ) (r : Fin s) :
    ContinuousOn (orderedRealRoot d s r) (separableRealRootLocus d s) := fun _ hc₀ ↦
  Metric.continuousWithinAt_iff.mpr fun _ hε ↦
    let ⟨ρ, hρ_pos, hρ⟩ := exists_ball_separableRealRootLocus_and_dist_lt hc₀ hε
    ⟨ρ, hρ_pos, fun c _ hc ↦ by simpa [Real.dist_eq] using (hρ c hc).2 r⟩

/-! ### O-Minimal Definability, Semialgebraicity, and Nash Regularity -/

private noncomputable def monicPolyMv (d : ℕ) : MvPolynomial (Fin (d + 1)) ℝ :=
  (MvPolynomial.X (Fin.last d)) ^ d +
    ∑ m : Fin d, MvPolynomial.X (Fin.castSucc m) * (MvPolynomial.X (Fin.last d)) ^ (m : ℕ)

private noncomputable def monicPolyDerivMv (d : ℕ) : MvPolynomial (Fin (d + 1)) ℝ :=
  MvPolynomial.C (d : ℝ) * (MvPolynomial.X (Fin.last d)) ^ (d - 1) +
    ∑ m : Fin d, MvPolynomial.X (Fin.castSucc m) *
      (MvPolynomial.C (m : ℝ) * (MvPolynomial.X (Fin.last d)) ^ ((m : ℕ) - 1))

private lemma eval_monicPolyMv {d : ℕ} (c : Fin d → ℝ) (t : ℝ) :
    MvPolynomial.eval (Fin.snoc c t) (monicPolyMv d) = (monicPolyOfVec c).eval t := by
  simp [monicPolyMv, eval_monicPolyOfVec, map_sum]

private lemma eval_monicPolyDerivMv {d : ℕ} (c : Fin d → ℝ) (t : ℝ) :
    MvPolynomial.eval (Fin.snoc c t) (monicPolyDerivMv d) =
      (monicPolyOfVec c).derivative.eval t := by
  simp [monicPolyDerivMv, eval_derivative_monicPolyOfVec, map_sum]

private lemma isDefinable_iInter_fin {D : OMinimalStructure} {k n : ℕ}
    {F : Fin k → Set (Fin n → ℝ)} (hF : ∀ i : Fin k, D.IsDefinable (F i)) :
    D.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (Real.OMinimalStructure.IsDefinable.univ D n).of_eq (by ext x; simp)
  | succ k ih =>
    exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x
      simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)

private lemma isDefinable_iUnion_fin {D : OMinimalStructure} {k n : ℕ}
    {F : Fin k → Set (Fin n → ℝ)} (hF : ∀ i : Fin k, D.IsDefinable (F i)) :
    D.IsDefinable (⋃ i : Fin k, F i) :=
  (isDefinable_iInter_fin fun i ↦ (hF i).compl).compl.of_eq (by ext x; simp)

private def separableRootRel (d s : ℕ) : Set (Fin (d + s) → ℝ) :=
  {z : Fin (d + s) → ℝ |
    let c : Fin d → ℝ := fun m ↦ z (Fin.castAdd s m)
    let α : Fin s → ℝ := fun r ↦ z (Fin.natAdd d r)
    StrictMono α ∧
      (∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = α r) ∧
      (∀ r : Fin s, (monicPolyOfVec c).derivative.eval (α r) ≠ 0)}

private lemma isDefinable_poly_snoc (D : OMinimalStructure) {d N : ℕ}
    (P : MvPolynomial (Fin (d + 1)) ℝ) (f : Fin d → Fin N) (k : Fin N) :
    D.IsDefinable {z : Fin N → ℝ | MvPolynomial.eval (Fin.snoc (z ∘ f) (z k)) P = 0} :=
  ((Real.OMinimalStructure.IsDefinable.poly_zero D P).preimage_coord (Fin.lastCases k f)).of_eq (by
    ext z
    have h : z ∘ Fin.lastCases k f = Fin.snoc (z ∘ f) (z k) := by
      ext i; refine Fin.lastCases ?_ (fun m ↦ ?_) i <;> simp
    simp [mem_ofPred_eq, h])

private lemma isDefinable_separableRootRel (D : OMinimalStructure) (d s : ℕ) :
    D.IsDefinable (separableRootRel d s) := by
  have hmono : D.IsDefinable
      {z : Fin (d + s) → ℝ | StrictMono (fun r : Fin s ↦ z (Fin.natAdd d r))} := by
    have hi : ∀ i j : Fin s, D.IsDefinable (if i < j then
        {z : Fin (d + s) → ℝ | z (Fin.natAdd d i) < z (Fin.natAdd d j)} else Set.univ) :=
      fun i j ↦ by
        split_ifs
        · exact Real.OMinimalStructure.IsDefinable.lt_coord D (Fin.natAdd d i) (Fin.natAdd d j)
        · exact Real.OMinimalStructure.IsDefinable.univ D (d + s)
    refine (isDefinable_iInter_fin fun i ↦ isDefinable_iInter_fin (hi i)).of_eq ?_
    ext z; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij ↦ by simpa [hij] using h i j,
      fun h i j ↦ by
        split_ifs with hij
        · exact h hij
        · trivial⟩
  have heval_r : ∀ r : Fin s, D.IsDefinable
      {z : Fin (d + s) → ℝ |
        (monicPolyOfVec (fun m ↦ z (Fin.castAdd s m))).eval (z (Fin.natAdd d r)) = 0} := fun r ↦
    (isDefinable_poly_snoc D (monicPolyMv d) (Fin.castAdd s) (Fin.natAdd d r)).of_eq (by
      ext z; simp [eval_monicPolyMv, Function.comp_def])
  have hderiv_r : ∀ r : Fin s, D.IsDefinable
      {z : Fin (d + s) → ℝ |
        (monicPolyOfVec (fun m ↦ z (Fin.castAdd s m))).derivative.eval (z (Fin.natAdd d r)) ≠
          0} := fun r ↦
    (isDefinable_poly_snoc D (monicPolyDerivMv d) (Fin.castAdd s) (Fin.natAdd d r)).compl.of_eq (by
      ext z; simp [eval_monicPolyDerivMv, Function.comp_def])
  have hall_roots : D.IsDefinable
      {z : Fin (d + s) → ℝ | ∀ t : ℝ,
        (monicPolyOfVec (fun m ↦ z (Fin.castAdd s m))).eval t = 0 →
          ∃ r : Fin s, t = z (Fin.natAdd d r)} := by
    have hne0 : D.IsDefinable {w : Fin (d + s + 1) → ℝ |
        (monicPolyOfVec (fun m ↦ w (Fin.castAdd s m).castSucc)).eval (w (Fin.last (d + s))) ≠
          0} :=
      (isDefinable_poly_snoc D (monicPolyMv d) (fun m ↦ (Fin.castAdd s m).castSucc)
        (Fin.last (d + s))).compl.of_eq (by ext w; simp [eval_monicPolyMv, Function.comp_def])
    have heq_r : D.IsDefinable (⋃ r : Fin s, {w : Fin (d + s + 1) → ℝ |
        w (Fin.last (d + s)) = w (Fin.natAdd d r).castSucc}) :=
      isDefinable_iUnion_fin fun r ↦
        Real.OMinimalStructure.IsDefinable.eq_coord D (Fin.last (d + s)) (Fin.natAdd d r).castSucc
    refine (hne0.union heq_r).forall_snoc.of_eq ?_
    ext z; simp only [mem_ofPred_eq, mem_union, mem_iUnion, Fin.snoc_castSucc, Fin.snoc_last]
    exact forall_congr' fun _ ↦ by tauto
  refine (hmono.inter ((isDefinable_iInter_fin heval_r).inter
    ((isDefinable_iInter_fin hderiv_r).inter hall_roots))).of_eq ?_
  ext z; simp only [separableRootRel, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  exact ⟨fun ⟨hm, hev, hdv, hall⟩ ↦ ⟨hm, fun t ↦ ⟨hall t, fun ⟨r, hr⟩ ↦ hr ▸ hev r⟩, hdv⟩,
    fun ⟨hm, hiff, hdv⟩ ↦ ⟨hm, fun r ↦ (hiff _).mpr ⟨r, rfl⟩, hdv, fun t ht ↦ (hiff t).mp ht⟩⟩

/-- The simple real-root locus `PaperLib.Real.separableRealRootLocus d s` is definable in every
o-minimal structure `D` on `ℝ`. -/
theorem OMinimalStructure.isDefinable_separableRealRootLocus (D : OMinimalStructure) (d s : ℕ) :
    D.IsDefinable (separableRealRootLocus d s) :=
  (isDefinable_separableRootRel D d s).exists_append.of_eq (by
    ext c; simp only [separableRealRootLocus, separableRootRel, mem_ofPred_eq,
      Fin.append_left, Fin.append_right])

/-- Every ordered simple real-root branch `PaperLib.Real.orderedRealRoot d s r` is a definable
function on `PaperLib.Real.separableRealRootLocus d s` in every o-minimal structure `D` on `ℝ`. -/
theorem OMinimalStructure.isDefinableFun_orderedRealRoot (D : OMinimalStructure) (d s : ℕ)
    (r : Fin s) :
    D.IsDefinableFun (separableRealRootLocus d s) (orderedRealRoot d s r) := by
  rw [Real.OMinimalStructure.isDefinableFun_iff]
  let σ : Fin (d + s) → Fin ((d + 1) + s) :=
    Fin.addCases (fun m ↦ Fin.castAdd s m.castSucc) (fun j ↦ Fin.natAdd (d + 1) j)
  refine (((isDefinable_separableRootRel D d s).preimage_coord σ).inter
    (Real.OMinimalStructure.IsDefinable.eq_coord D (Fin.castAdd s (Fin.last d))
      (Fin.natAdd (d + 1) r))).exists_append.of_eq ?_
  ext w; simp only [mem_ofPred_eq, mem_inter_iff]
  have hcomp : ∀ α : Fin s → ℝ, Fin.append w α ∘ σ = Fin.append (Fin.init w) α := fun α ↦ by
    ext i; refine Fin.addCases (fun m ↦ ?_) (fun j ↦ ?_) i <;> simp [σ, Fin.init]
  constructor
  · rintro ⟨α, hα_rel, hα_eq⟩
    rw [hcomp] at hα_rel
    simp only [separableRootRel, mem_ofPred_eq, Fin.append_left, Fin.append_right] at hα_rel
    have hw_mem : Fin.init w ∈ separableRealRootLocus d s := ⟨α, hα_rel⟩
    refine ⟨hw_mem, ?_⟩
    rw [orderedRealRoot_eq_of_spec hw_mem hα_rel.1 hα_rel.2.1 r]
    simpa [Fin.append_left, Fin.append_right] using hα_eq
  · rintro ⟨hw_mem, hw_eq⟩
    obtain ⟨hmono, hroots, hderiv⟩ := orderedRealRoot_spec hw_mem
    refine ⟨fun j ↦ orderedRealRoot d s j (Fin.init w), ?_, by
      simpa [Fin.append_left, Fin.append_right] using hw_eq⟩
    rw [hcomp]; change StrictMono _ ∧ _ ∧ _
    simp only [Fin.append_left, Fin.append_right]; exact ⟨hmono, hroots, hderiv⟩

/-- The simple real-root locus `PaperLib.Real.separableRealRootLocus d s` is semialgebraic. -/
theorem isSemialgebraic_separableRealRootLocus (d s : ℕ) :
    TauCeti.IsSemialgebraic (separableRealRootLocus d s) :=
  Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp
    (OMinimalStructure.isDefinable_separableRealRootLocus semialgebraicOMinimalStructure d s)

/-- Every ordered simple real-root branch `PaperLib.Real.orderedRealRoot d s r` is semialgebraic on
`PaperLib.Real.separableRealRootLocus d s`. -/
theorem isSemialgebraicOn_orderedRealRoot (d s : ℕ) (r : Fin s) :
    TauCeti.IsSemialgebraicOn (fun c (_ : Unit) ↦ orderedRealRoot d s r c)
      (separableRealRootLocus d s) := by
  have hgraph_sa : TauCeti.IsSemialgebraic {w : Fin (d + 1) → ℝ |
      Fin.init w ∈ separableRealRootLocus d s ∧
        w (Fin.last d) = orderedRealRoot d s r (Fin.init w)} :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp
      ((Real.OMinimalStructure.isDefinableFun_iff).mp
        (OMinimalStructure.isDefinableFun_orderedRealRoot semialgebraicOMinimalStructure d s r))
  rw [TauCeti.isSemialgebraicOn_iff_graph]
  let e : Fin (d + 1) → Fin d ⊕ Unit := Fin.lastCases (Sum.inr ()) Sum.inl
  convert hgraph_sa.preimage_comp e using 1
  ext z
  have hinit : Fin.init (z ∘ e) = z ∘ Sum.inl := by ext m; simp [e, Fin.init]
  simp only [mem_preimage, mem_ofPred_eq, hinit, show (z ∘ e) (Fin.last d) = z (Sum.inr ()) by
    simp [e], Set.mem_graphOn]
  exact ⟨fun ⟨hc, hval⟩ ↦ ⟨hc, (congrFun hval ()).symm⟩,
    fun ⟨hc, hval⟩ ↦ ⟨hc, funext fun u ↦ by cases u; exact hval.symm⟩⟩

/-- Every ordered simple real-root branch `PaperLib.Real.orderedRealRoot d s r` is a Nash germ at
every point `c ∈ PaperLib.Real.separableRealRootLocus d s`. -/
theorem isNashAt_orderedRealRoot (d s : ℕ) (r : Fin s) {c : Fin d → ℝ}
    (hc : c ∈ separableRealRootLocus d s) : TauCeti.IsNashAt (orderedRealRoot d s r) c := by
  let P : MvPolynomial (Fin d ⊕ Unit) ℝ := (MvPolynomial.X (Sum.inr ())) ^ d +
    ∑ m : Fin d, MvPolynomial.X (Sum.inl m) * (MvPolynomial.X (Sum.inr ())) ^ (m : ℕ)
  let f : (Fin d ⊕ Unit → ℝ) → ℝ := fun p ↦ MvPolynomial.eval p P
  have hf_eval : ∀ (y : Fin d → ℝ) (t : ℝ),
      f (Sum.elim y (fun _ ↦ t)) = (monicPolyOfVec y).eval t := fun y t ↦ by
    simp [f, P, eval_monicPolyOfVec, map_sum]
  refine TauCeti.IsNashAt.implicit (f := f) (MvPolynomial.isNashAt_eval P)
    ((continuousOn_orderedRealRoot d s r).continuousAt
      ((isOpen_separableRealRootLocus d s).mem_nhds hc)) ?_ ?_
  · filter_upwards [(isOpen_separableRealRootLocus d s).mem_nhds hc] with y hy
    rw [hf_eval]; exact ((orderedRealRoot_spec hy).2.1 _).mpr ⟨r, rfl⟩
  · rw [show (fun t ↦ f (Sum.elim c (fun _ ↦ t))) = fun t ↦ (monicPolyOfVec c).eval t from
      funext (hf_eval c), ((monicPolyOfVec c).hasDerivAt _).deriv]
    exact (orderedRealRoot_spec hc).2.2 r

/-! ### Mahler-Measure Height Bound on Minimal Polynomial Coefficients -/

private lemma rat_mulHeight₁_le_of_div_int {q : ℚ} {a b : ℤ} (hb : 0 < b)
    (hq : (a : ℚ) = (b : ℚ) * q) {B : ℝ} (ha : (a.natAbs : ℝ) ≤ B) (hbB : (b : ℝ) ≤ B) :
    NumberField.absMulHeight₁ (q : ℝ) ≤ B := by
  rw [NumberField.absMulHeight₁_ratCast, Rat.mulHeight₁_eq_max, Nat.cast_max]
  have hmul : (q.num : ℤ) * b = a * (q.den : ℤ) := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq' : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (b : ℚ) = (b : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
            field_simp [hden]
        _ = (b : ℚ) * q * (q.den : ℚ) := by rw [Rat.num_div_den q]
        _ = (a : ℚ) * (q.den : ℚ) := by rw [hq]
    exact_mod_cast hq'
  have hnat : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
  refine max_le ?_ ?_
  · rcases eq_or_ne a 0 with rfl | ha0
    · have hq0 : q = 0 := by
        have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
        simpa [hb0] using hq.symm
      rw [hq0]; simpa using (Nat.cast_nonneg _).trans ha
    · have hdvd : q.num.natAbs ∣ a.natAbs :=
        q.reduced.dvd_of_dvd_mul_right ⟨b.natAbs, by linarith⟩
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hdvd)).trans ha
  · have hdvd : q.den ∣ b.natAbs := (q.reduced.symm).dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩
    have hb_eq : (b.natAbs : ℝ) = (b : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb.le]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hb.ne') hdvd)).trans
      (hb_eq.symm ▸ hbB)

/-- Every algebraic real number $x$ of degree at most $k \ge 1$ and absolute multiplicative Weil
height at most $T \ge 1$ is realized as an ordered simple real root of its monic minimal polynomial
over $\mathbb{Q}$, with rational coefficients in `Real.rationalPoints Set.univ (2 ^ k * T ^ k)`. -/
theorem exists_monicMinpoly_ratCoeffs_height_le {x : ℝ} {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 1 ≤ T)
    (hrank : Module.rank ℚ ℚ⟮x⟯ ≤ (k : Cardinal))
    (hheight : NumberField.absMulHeight₁ x ≤ T) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (_ : d ≤ k) (s : ℕ) (_ : 1 ≤ s) (_ : s ≤ d) (r : Fin s)
      (c : Fin d → ℝ),
      c ∈ separableRealRootLocus d s ∧ orderedRealRoot d s r c = x ∧
      c ∈ Real.rationalPoints Set.univ ((2 : ℝ) ^ k * T ^ k) := by
  classical
  obtain ⟨hx_alg, hdeg⟩ := (rank_adjoin_le_natCast_iff hk).mp hrank
  have hx_int : IsIntegral ℚ x := hx_alg.isIntegral
  let P : Polynomial ℚ := minpoly ℚ x
  let d : ℕ := P.natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hx_int
  have hd_le : d ≤ k := Polynomial.natDegree_le_iff_degree_le.mpr hdeg
  let Pℝ : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hP_monic : P.Monic := minpoly.monic hx_int
  have hPℝ_monic : Pℝ.Monic := hP_monic.map (algebraMap ℚ ℝ)
  let c : Fin d → ℝ := fun m ↦ ((P.coeff (m : ℕ) : ℚ) : ℝ)
  have hpoly_eq : monicPolyOfVec c = Pℝ := by
    ext j
    rw [monicPolyOfVec_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Pℝ, Polynomial.coeff_map,
      eq_ratCast]
    rcases lt_trichotomy j d with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, zero_add, Finset.sum_eq_single ⟨j, hlt⟩]
      · simp [c]
      · intro m _ hm; exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hm (Fin.ext heq.symm))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (ne_of_gt m.isLt),
        add_zero, show P.coeff d = 1 from hP_monic.leadingCoeff, Rat.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', zero_add,
        Finset.sum_eq_zero fun m _ ↦
          ite_eq_right_iff.mpr fun heq ↦ absurd heq (ne_of_gt (m.isLt.trans hgt)),
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Rat.cast_zero]
  let S : Finset ℝ := Pℝ.roots.toFinset
  let s : ℕ := S.card
  let α : Fin s → ℝ := fun r ↦ S.orderEmbOfFin rfl r
  have hα_mono : StrictMono α := (S.orderEmbOfFin rfl).strictMono
  have hα_roots : ∀ t : ℝ, (monicPolyOfVec c).eval t = 0 ↔ ∃ r : Fin s, t = α r := fun t ↦ by
    rw [hpoly_eq, show (Pℝ.eval t = 0) ↔ t ∈ S by
      simp [S, Polynomial.mem_roots hPℝ_monic.ne_zero, Polynomial.IsRoot]]
    refine ⟨fun ht ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem S rfl r⟩
    have hmem : t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact ht
    obtain ⟨r, hr⟩ := hmem; exact ⟨r, hr.symm⟩
  have hα_deriv : ∀ r : Fin s, (monicPolyOfVec c).derivative.eval (α r) ≠ 0 := fun r h0 ↦ by
    rw [hpoly_eq] at h0
    have hroot : Pℝ.eval (α r) = 0 := by rw [← hpoly_eq]; exact (hα_roots _).mpr ⟨r, rfl⟩
    have hsep : Pℝ.Separable := (minpoly.irreducible hx_int).separable.map
    obtain ⟨u, v, huv⟩ := hsep
    have h1 := congrArg (Polynomial.eval (α r)) huv
    simp [hroot, h0] at h1
  have hx_root : Pℝ.eval x = 0 := by
    have haev : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at haev
  obtain ⟨r, hr_eq⟩ := (hα_roots x).mp (hpoly_eq.symm ▸ hx_root)
  have hs_pos : 1 ≤ s := by have := r.isLt; omega
  have hs_le : s ≤ d := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' Pℝ).trans_eq (hP_monic.natDegree_map (algebraMap ℚ ℝ)))
  have hc_mem : c ∈ separableRealRootLocus d s := ⟨α, hα_mono, hα_roots, hα_deriv⟩
  have hc_rat : c ∈ Real.rationalPoints Set.univ ((2 : ℝ) ^ k * T ^ k) := by
    rw [Real.mem_rationalPoints_iff]
    refine ⟨Set.mem_univ c, fun m ↦ ⟨⟨P.coeff (m : ℕ), rfl⟩, ?_⟩⟩
    let Q : Polynomial ℤ := TauCeti.primitiveMinpoly x
    have hM_le : TauCeti.mahlerMeasure x ≤ T ^ k := by
      rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
      exact (pow_le_pow_left₀ (zero_le_one.trans (NumberField.one_le_absMulHeight₁ x)) hheight
        d).trans (pow_le_pow_right₀ hT hd_le)
    have ha_le : (Q.leadingCoeff : ℝ) ≤ (2 : ℝ) ^ k * T ^ k :=
      ((TauCeti.leadingCoeff_le_mahlerMeasure x).trans hM_le).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    have hcoeff_le : ((Q.coeff (m : ℕ)).natAbs : ℝ) ≤ (2 : ℝ) ^ k * T ^ k := by
      let Qℂ : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
      have hQℂ_deg : Qℂ.natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
          TauCeti.natDegree_primitiveMinpoly]
      have hchoose : (d.choose (m : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        have hle1 : d.choose (m : ℕ) ≤ 2 ^ d := by
          rw [← Nat.sum_range_choose d]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt m.isLt))
        exact_mod_cast hle1.trans (Nat.pow_le_pow_right (by norm_num) hd_le)
      calc ((Q.coeff (m : ℕ)).natAbs : ℝ) = ‖Qℂ.coeff (m : ℕ)‖ := by simp [Qℂ]
        _ ≤ (Qℂ.natDegree.choose (m : ℕ) : ℝ) * Qℂ.mahlerMeasure :=
          Polynomial.norm_coeff_le_choose_mul_mahlerMeasure (m : ℕ) Qℂ
        _ = (d.choose (m : ℕ) : ℝ) * TauCeti.mahlerMeasure x := by
          rw [hQℂ_deg, TauCeti.mahlerMeasure_def]
        _ ≤ (2 : ℝ) ^ k * T ^ k := mul_le_mul hchoose hM_le
          (zero_le_one.trans (TauCeti.one_le_mahlerMeasure x)) (by positivity)
    exact rat_mulHeight₁_le_of_div_int (TauCeti.leadingCoeff_primitiveMinpoly_pos x)
      (TauCeti.coeff_primitiveMinpoly hx_alg (m : ℕ)) hcoeff_le ha_le
  exact ⟨d, hd_pos, hd_le, s, hs_pos, hs_le, r, c, hc_mem,
    (orderedRealRoot_eq_of_spec hc_mem hα_mono hα_roots r).trans hr_eq.symm, hc_rat⟩

/-! ### Nash Block Collapse and Bounded-Degree Reduction -/

namespace OMinimalStructure

private lemma infinite_of_isConnected_nontrivial {n : ℕ} {S : Set (Fin n → ℝ)}
    (hconn : IsConnected S) (hnt : S.Nontrivial) : S.Infinite := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hci := (hconn.image (fun z : Fin n →
    ℝ ↦ z i) (continuous_apply i).continuousOn).isPreconnected
  have hmin : min (x i) (y i) ∈ (fun z : Fin n → ℝ ↦ z i) '' S := by
    rcases min_choice (x i) (y i) with h | h <;> rw [h]
    exacts [mem_image_of_mem _ hx, mem_image_of_mem _ hy]
  have hmax : max (x i) (y i) ∈ (fun z : Fin n → ℝ ↦ z i) '' S := by
    rcases max_choice (x i) (y i) with h | h <;> rw [h]
    exacts [mem_image_of_mem _ hx, mem_image_of_mem _ hy]
  exact ((Ioo_infinite (min_lt_max.mpr hi)).mono
    (Ioo_subset_Icc_self.trans (hci.Icc_subset hmin hmax))).of_image _

/-- **Nash block collapse lemma (subsingleton form).** If `B ⊆ U_dom ⊆ ℝ^M` is a regular Nash block
and `ρ : ℝ^M → ℝ^n` is coordinatewise Nash on `U_dom` mapping `B` into `X`, then
`ρ '' B ∩ Real.transcendentalPart X` is a subsingleton: either `ρ` is constant on `B`, or every
image point lies in `Real.algebraicPart X`. -/
theorem subsingleton_image_inter_transcendentalPart_of_isRegularBlock (D : OMinimalStructure)
    {b M n : ℕ} {B U_dom : Set (Fin M → ℝ)} (hB : IsRegularBlock D b B) (hBU : B ⊆ U_dom)
    {ρ : (Fin M → ℝ) → (Fin n → ℝ)}
    (hρ_nash : ∀ c ∈ U_dom, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ ρ v i) c)
    {X : Set (Fin n → ℝ)} (hρX : Set.MapsTo ρ B X) :
    (ρ '' B ∩ Real.transcendentalPart X).Subsingleton := by
  rw [OMinimalStructure.isRegularBlock_iff] at hB
  obtain ⟨_, _, _, U, ψ, hUo, hUconn, _, _, hψNash, rfl⟩ := hB
  let F : (Fin b → ℝ) → (Fin n → ℝ) := ρ ∘ ψ
  rw [(Set.image_comp ρ ψ U).symm]
  by_cases hsub : (F '' U).Subsingleton
  · exact hsub.anti inter_subset_left
  · have hF_nash : ∀ u ∈ U, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ F v i) u := fun u huU i ↦
      (hρ_nash (ψ u) (hBU (mem_image_of_mem ψ huU)) i).comp (hψNash u huU)
    have hF_an : AnalyticOnNhd ℝ F U := fun u huU ↦
      (TauCeti.forall_isNashAt_apply_iff_exists_isSemialgebraicOn.mp (hF_nash u huU)).1
    have hF_alg : F '' U ⊆ Real.algebraicPart X := by
      rintro _ ⟨u, huU, rfl⟩
      obtain ⟨_, V, hVo, huV, hF_sa⟩ :=
        TauCeti.forall_isNashAt_apply_iff_exists_isSemialgebraicOn.mp (hF_nash u huU)
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hUo.inter hVo) u ⟨huU, huV⟩
      let cube : Set (Fin b → ℝ) := Set.pi Set.univ fun k ↦ Set.Ioo (u k - r / 2) (u k + r / 2)
      have hcb : cube ⊆ Metric.ball u r := fun v hv ↦ by
        rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro k
        obtain ⟨h1, h2⟩ := mem_pi.mp hv k (mem_univ k)
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hu_cube : u ∈ cube := fun k _ ↦ ⟨by linarith, by linarith⟩
      have hcube_conn : IsConnected cube :=
        ⟨⟨u, hu_cube⟩, (convex_pi fun _ _ ↦ convex_Ioo _ _).isPreconnected⟩
      have hcube_sa : TauCeti.IsSemialgebraic cube :=
        Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp
          (IsSmoothCell.isSmoothCell_box Real.semialgebraicOMinimalStructure 0
            (a := fun k ↦ u k - r / 2) (b := fun k ↦ u k + r / 2) fun _ ↦ by linarith).isDefinable
      have himg_conn : IsConnected (F '' cube) := hcube_conn.image F fun v hv ↦
        (hF_an v (hball (hcb hv)).1).continuousAt.continuousWithinAt
      have himg_sa : TauCeti.IsSemialgebraic (F '' cube) :=
        (hF_sa.mono hcube_sa fun v hv ↦ (hball (hcb hv)).2).isSemialgebraic_image
      have himg_nt : (F '' cube).Nontrivial := by
        by_contra hnot_nt; rw [Set.not_nontrivial_iff] at hnot_nt
        have hconst := hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          hUconn.isPreconnected huU <| Filter.eventually_of_mem
            ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hu_cube) fun v hv ↦
              hnot_nt (mem_image_of_mem F hv) (mem_image_of_mem F hu_cube)
        refine hsub ?_; rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
        exact (hconst hv₁).trans (hconst hv₂).symm
      exact Real.subset_algebraicPart_of_isConnected_isSemialgebraic
        (by rintro _ ⟨v, hv, rfl⟩; exact hρX (mem_image_of_mem ψ (hball (hcb hv)).1))
        himg_conn himg_sa (himg_sa.infinite_iff_one_le_semialgebraicDim.mp
          (infinite_of_isConnected_nontrivial himg_conn himg_nt)) (mem_image_of_mem F hu_cube)
    have hempty : F '' U ∩ Real.transcendentalPart X = ∅ := by
      ext y; simp only [mem_inter_iff, mem_transcendentalPart_iff, mem_empty_iff_false, iff_false,
        not_and]; exact fun hy _ hnot_alg ↦ hnot_alg (hF_alg hy)
    rw [hempty]; exact Set.subsingleton_empty

/-- **Nash block collapse lemma (cardinality form).** Under the hypotheses of
`subsingleton_image_inter_transcendentalPart_of_isRegularBlock`, the intersection
`ρ '' B ∩ Real.transcendentalPart X` has cardinality at most `1`. -/
theorem card_image_inter_transcendentalPart_le_one_of_isRegularBlock (D : OMinimalStructure)
    {b M n : ℕ} {B U_dom : Set (Fin M → ℝ)} (hB : IsRegularBlock D b B) (hBU : B ⊆ U_dom)
    {ρ : (Fin M → ℝ) → (Fin n → ℝ)}
    (hρ_nash : ∀ c ∈ U_dom, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ ρ v i) c)
    {X : Set (Fin n → ℝ)} (hρX : Set.MapsTo ρ B X) :
    (ρ '' B ∩ Real.transcendentalPart X).ncard ≤ 1 := by
  have hsub := subsingleton_image_inter_transcendentalPart_of_isRegularBlock D hB hBU hρ_nash hρX
  by_cases hne : (ρ '' B ∩ Real.transcendentalPart X).Nonempty
  · obtain ⟨y, hy⟩ := hne
    rw [show ρ '' B ∩ Real.transcendentalPart X = {y} by
      ext z; exact ⟨fun hz ↦ hsub hz hy, fun hz ↦ hz ▸ hy⟩, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le 1

private abbrev RootConfig (n k : ℕ) := Fin n → Fin k × (s : Fin k) × Fin (s.1 + 1)

private def coordMap {n k : ℕ} (γ : RootConfig n k) (i : Fin n) :
    Fin ((γ i).1.1 + 1) → Fin (n * k) :=
  fun m ↦ finProdFinEquiv (i, ⟨m.1, lt_of_lt_of_le m.2 (γ i).1.2⟩)

private def configDomain {n k : ℕ} (γ : RootConfig n k) : Set (Fin (n * k) → ℝ) :=
  ⋂ i : Fin n, {v : Fin (n * k) → ℝ |
    v ∘ coordMap γ i ∈ separableRealRootLocus ((γ i).1.1 + 1) ((γ i).2.1.1 + 1)}

private noncomputable def configRootMap {n k : ℕ} (γ : RootConfig n k) :
    (Fin (n * k) → ℝ) → (Fin n → ℝ) :=
  fun v i ↦ orderedRealRoot ((γ i).1.1 + 1) ((γ i).2.1.1 + 1) (γ i).2.2 (v ∘ coordMap γ i)

private lemma isDefinable_configDomain (D : OMinimalStructure) {n k : ℕ} (γ : RootConfig n k) :
    D.IsDefinable (configDomain γ) :=
  isDefinable_iInter_fin fun i ↦
    (isDefinable_separableRealRootLocus D _ _).preimage_coord (coordMap γ i)

private lemma isNashAt_configRootMap {n k : ℕ} (γ : RootConfig n k) {v : Fin (n * k) → ℝ}
    (hv : v ∈ configDomain γ) (i : Fin n) :
    TauCeti.IsNashAt (fun w ↦ configRootMap γ w i) v :=
  (isNashAt_orderedRealRoot _ _ _ (mem_iInter.mp hv i)).comp fun m ↦
    TauCeti.isNashAt_apply (coordMap γ i m)

private lemma isDefinable_configPreimage (D : OMinimalStructure) {n k : ℕ} (γ : RootConfig n k)
    {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X) :
    D.IsDefinable (configDomain γ ∩ configRootMap γ ⁻¹' X) := by
  have hG_i : ∀ i : Fin n, D.IsDefinable
      {z : Fin (n * k + n) → ℝ |
        (fun a ↦ z (Fin.castAdd n a)) ∈ configDomain γ ∧
          z (Fin.natAdd (n * k) i) = configRootMap γ (fun a ↦ z (Fin.castAdd n a)) i} := by
    intro i
    have hfun : D.IsDefinableFun (configDomain γ) (fun w ↦ configRootMap γ w i) :=
      (isDefinableFun_orderedRealRoot D _ _ (γ i).2.2).comp_map
        ((isDefinableMap_iff).mpr ⟨isDefinable_configDomain D γ,
          fun m ↦ IsDefinableFun.proj (isDefinable_configDomain D γ) (coordMap γ i m)⟩)
        (fun _ hw ↦ mem_iInter.mp hw i)
    let σ : Fin (n * k + 1) → Fin (n * k + n) :=
      Fin.lastCases (Fin.natAdd (n * k) i) (Fin.castAdd n)
    refine (((isDefinableFun_iff).mp hfun).preimage_coord σ).of_eq ?_
    ext z; have hinit : Fin.init (z ∘ σ) = fun a ↦ z (Fin.castAdd n a) := by
      ext a; simp [σ, Fin.init]
    simp [mem_ofPred_eq, hinit, σ]
  refine (((isDefinable_configDomain D γ).preimage_coord (Fin.castAdd n)).inter
    ((hX.preimage_coord (Fin.natAdd (n * k))).inter
      (isDefinable_iInter_fin hG_i))).exists_append.of_eq ?_
  ext v; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Function.comp_def,
    Fin.append_left, Fin.append_right]
  exact ⟨fun ⟨y, hvU, hyX, hyEq⟩ ↦ ⟨hvU, (funext fun i ↦ (hyEq i).2) ▸ hyX⟩,
    fun ⟨hvU, hvX⟩ ↦ ⟨configRootMap γ v, hvU, hvX, fun _ ↦ ⟨hvU, rfl⟩⟩⟩

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite) : (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, show (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b by ext; simp]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (ih fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)) _)

private lemma separableRealRootLocus_cast {d₁ d₂ s₁ s₂ : ℕ} (hd : d₁ = d₂) (hs : s₁ = s₂)
    {c₁ : Fin d₂ → ℝ} (h : c₁ ∈ separableRealRootLocus d₂ s₂) :
    (fun m : Fin d₁ ↦ c₁ (Fin.cast hd m)) ∈ separableRealRootLocus d₁ s₁ := by
  subst hd; subst hs; exact h

private lemma orderedRealRoot_cast {d₁ d₂ s₁ s₂ : ℕ} (hd : d₁ = d₂) (hs : s₁ = s₂) (r₀ : Fin s₂)
    (c₁ : Fin d₂ → ℝ) :
    orderedRealRoot d₁ s₁ (Fin.cast hs.symm r₀) (fun m : Fin d₁ ↦ c₁ (Fin.cast hd m)) =
      orderedRealRoot d₂ s₂ r₀ c₁ := by
  subst hd; subst hs; rfl

/-- **Pila's (2009) bounded-degree reduction.** If an o-minimal structure `D` on `ℝ` satisfies the
rational regular Nash block-covering property (for every `M`, every `D`-definable `Z ⊆ ℝ^M`, and
every `ε' > 0`, `Z(ℚ, T')` is covered by at most `C' * (T') ^ ε'` regular Nash blocks contained in
`Z`), then for every `D`-definable set `X ⊆ ℝ^n`, degree bound `k ≥ 1`, and `ε > 0`, there exists
`C > 0` such that `|X^{trans}(k, T)| ≤ C * T ^ ε` for all `T ≥ 1`. -/
theorem pila_boundedDegree_of_blockCover (D : OMinimalStructure)
    (hblock : ∀ (M : ℕ) (Z : Set (Fin M → ℝ)), D.IsDefinable Z →
      ∀ ε' : ℝ, 0 < ε' → ∃ C' : ℝ, 0 < C' ∧ ∀ T' : ℝ, 1 ≤ T' →
        ∃ ℬ : Finset (Set (Fin M → ℝ)),
          (ℬ.card : ℝ) ≤ C' * T' ^ ε' ∧
          (∀ B ∈ ℬ, B ⊆ Z ∧ ∃ b : ℕ, IsRegularBlock D b B) ∧
          Real.rationalPoints Z T' ⊆ ⋃ B ∈ ℬ, B)
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((Real.boundedDegreePoints (Real.transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let ε' : ℝ := ε / (k : ℝ)
  choose C' hC'_pos hC' using fun γ : RootConfig n k ↦
    hblock (n * k) (configDomain γ ∩ configRootMap γ ⁻¹' X)
      (isDefinable_configPreimage D γ hX) ε' (div_pos hε hk_pos)
  let C : ℝ := 1 + ∑ γ : RootConfig n k, C' γ * (2 : ℝ) ^ ε
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ γ : RootConfig n k, C' γ * (2 : ℝ) ^ ε :=
      Finset.sum_nonneg fun γ _ ↦ mul_nonneg (hC'_pos γ).le (by positivity)
    linarith
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  let T' : ℝ := (2 : ℝ) ^ k * T ^ k
  have hT'_ge : 1 ≤ T' := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ T ^ k := one_le_pow₀ hT
    nlinarith
  have hT'_rpow : T' ^ ε' = (2 : ℝ) ^ ε * T ^ ε := by
    dsimp only [T']
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast T k,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (zero_le_one.trans hT),
      mul_div_cancel₀ ε hk_pos.ne']
  let S : RootConfig n k → Set (Fin n → ℝ) := fun γ ↦
    configRootMap γ '' Real.rationalPoints (configDomain γ ∩ configRootMap γ ⁻¹' X) T' ∩
      Real.transcendentalPart X
  have hS_fin : ∀ γ : RootConfig n k, (S γ).Finite := fun γ ↦
    ((Real.finite_rationalPoints _ T').image (configRootMap γ)).subset inter_subset_left
  have hS_card : ∀ γ : RootConfig n k, ((S γ).ncard : ℝ) ≤ C' γ * (2 : ℝ) ^ ε * T ^ ε := by
    intro γ
    obtain ⟨ℬ, hℬ_card, hℬ_prop, hℬ_cov⟩ := hC' γ T' hT'_ge
    have hsub : S γ ⊆ ⋃ B ∈ ℬ, (configRootMap γ '' B ∩ Real.transcendentalPart X) := by
      rintro x ⟨⟨v, hv, rfl⟩, hx_tr⟩
      obtain ⟨B, hBℬ, hvB⟩ := mem_iUnion₂.mp (hℬ_cov hv)
      exact mem_iUnion₂.mpr ⟨B, hBℬ, ⟨mem_image_of_mem _ hvB, hx_tr⟩⟩
    have hfin_B : ∀ B ∈ ℬ, (configRootMap γ '' B ∩ Real.transcendentalPart X).Finite := fun B hB ↦
      let ⟨hBZ, _, hBreg⟩ := hℬ_prop B hB
      (subsingleton_image_inter_transcendentalPart_of_isRegularBlock D hBreg
        (hBZ.trans inter_subset_left) (fun c hc i ↦ isNashAt_configRootMap γ hc i)
        (fun c hc ↦ (hBZ hc).2)).finite
    have hle_B : ∀ B ∈ ℬ, (configRootMap γ '' B ∩ Real.transcendentalPart X).ncard ≤ 1 := fun B hB ↦
      let ⟨hBZ, _, hBreg⟩ := hℬ_prop B hB
      card_image_inter_transcendentalPart_le_one_of_isRegularBlock D hBreg
        (hBZ.trans inter_subset_left) (fun c hc i ↦ isNashAt_configRootMap γ hc i)
        (fun c hc ↦ (hBZ hc).2)
    have hncard_le : (S γ).ncard ≤ ℬ.card :=
      (Set.ncard_le_ncard hsub (ℬ.finite_toSet.biUnion hfin_B)).trans
        ((ncard_biUnion_finset_le ℬ _ hfin_B).trans
          ((Finset.sum_le_sum hle_B).trans (by simp)))
    exact ((Nat.cast_le.mpr hncard_le).trans hℬ_card).trans_eq (by rw [hT'_rpow, mul_assoc])
  have hcover : Real.boundedDegreePoints (Real.transcendentalPart X) k T ⊆
      ⋃ γ ∈ (Finset.univ : Finset (RootConfig n k)), S γ := by
    intro x hx
    obtain ⟨hx_tr, hx_coords⟩ := (Real.mem_boundedDegreePoints_iff).mp hx
    choose d hd1 hdk s hs1 hsd r c hc_loc hc_root hc_rat using fun i : Fin n ↦
      exists_monicMinpoly_ratCoeffs_height_le hk hT (hx_coords i).1 (hx_coords i).2
    let γ : RootConfig n k := fun i ↦
      (⟨d i - 1, by have := hd1 i; have := hdk i; omega⟩,
        ⟨⟨s i - 1, by have := hs1 i; have := hsd i; have := hdk i; omega⟩,
          Fin.cast (by have := hs1 i; dsimp; omega) (r i)⟩)
    have hd_eq : ∀ i : Fin n, (γ i).1.1 + 1 = d i := fun i ↦ by
      have := hd1 i; dsimp only [γ]; omega
    have hs_eq : ∀ i : Fin n, (γ i).2.1.1 + 1 = s i := fun i ↦ by
      have := hs1 i; dsimp only [γ]; omega
    let v : Fin (n * k) → ℝ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      if hm : p.2.1 < d p.1 then c p.1 ⟨p.2.1, hm⟩ else 0
    have hv_comp : ∀ i : Fin n,
        v ∘ coordMap γ i = fun m : Fin ((γ i).1.1 + 1) ↦ c i (Fin.cast (hd_eq i) m) := by
      intro i; ext m; have hm_lt : m.1 < d i := by have := hd_eq i; omega
      change (let p := finProdFinEquiv.symm (finProdFinEquiv (i, ⟨m.1, _⟩))
        if hm : p.2.1 < d p.1 then c p.1 ⟨p.2.1, hm⟩ else 0) = c i (Fin.cast (hd_eq i) m)
      rw [Equiv.symm_apply_apply]; simp only [hm_lt, ↓reduceDIte, Fin.cast]
    have hv_loc : v ∈ configDomain γ := mem_iInter.mpr fun i ↦ by
      rw [mem_ofPred_eq,
        hv_comp i]; exact separableRealRootLocus_cast (hd_eq i) (hs_eq i) (hc_loc i)
    have hv_root : configRootMap γ v = x := by
      ext i; dsimp only [configRootMap]; rw [hv_comp i]
      exact (orderedRealRoot_cast (hd_eq i) (hs_eq i) (r i) (c i)).trans (hc_root i)
    have hv_rat : v ∈ Real.rationalPoints (configDomain γ ∩ configRootMap γ ⁻¹' X) T' := by
      rw [Real.mem_rationalPoints_iff]
      refine ⟨⟨hv_loc, by rw [mem_preimage, hv_root]; exact
        (Real.mem_transcendentalPart_iff.mp hx_tr).1⟩, fun idx ↦ ?_⟩
      dsimp only [v]; split_ifs with hm
      · exact ((Real.mem_rationalPoints_iff).mp (hc_rat (finProdFinEquiv.symm idx).1)).2
          ⟨(finProdFinEquiv.symm idx).2.1, hm⟩
      · exact ⟨⟨0, by simp⟩, by simpa [NumberField.absMulHeight₁_zero] using hT'_ge⟩
    exact mem_iUnion₂.mpr ⟨γ, Finset.mem_univ γ, ⟨⟨v, hv_rat, hv_root⟩, hx_tr⟩⟩
  have hncard_tot :
      (Real.boundedDegreePoints (Real.transcendentalPart X) k T).ncard ≤
        ∑ γ : RootConfig n k, (S γ).ncard :=
    (Set.ncard_le_ncard hcover (Finset.univ.finite_toSet.biUnion fun γ _ ↦ hS_fin γ)).trans
      (ncard_biUnion_finset_le Finset.univ S fun γ _ ↦ hS_fin γ)
  calc ((Real.boundedDegreePoints (Real.transcendentalPart X) k T).ncard : ℝ)
      ≤ ∑ γ : RootConfig n k, ((S γ).ncard : ℝ) := by exact_mod_cast hncard_tot
    _ ≤ ∑ γ : RootConfig n k, C' γ * (2 : ℝ) ^ ε * T ^ ε := Finset.sum_le_sum fun γ _ ↦ hS_card γ
    _ = (∑ γ : RootConfig n k, C' γ * (2 : ℝ) ^ ε) * T ^ ε := (Finset.sum_mul _ _ _).symm
    _ ≤ C * T ^ ε := by
      have hTpow : 0 ≤ T ^ ε := Real.rpow_nonneg (zero_le_one.trans hT) ε
      dsimp only [C]; nlinarith

end OMinimalStructure

end PaperLib.Real
