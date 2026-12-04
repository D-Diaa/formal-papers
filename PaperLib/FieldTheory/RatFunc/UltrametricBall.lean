module

public import PaperLib.FieldTheory.RatFunc.InftyComplex
public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Ultrametric Ball Geometry, Polynomial Counting, and Hausdorff Dimension over $F((T^{-1}))$

Over a finite field $F$ ($q = |F| \ge 2$), let $K_\infty = F((T^{-1}))$ denote the normed
completion `RatFunc.InftyField F` of $F(T)$ at infinity normalized by $\|T\| = q$. This module
develops the metric, measure-theoretic, and Hausdorff-dimension foundations of the supremum-normed
spaces $K_\infty^d = \mathrm{Fin}\,d \to \mathrm{InftyField}\,F$:

1. **Bounded-norm polynomial counting**: exact cardinalities of polynomial balls and spheres in
   $F[T]$ at powers $q^k$ and integer powers $q^m$, upper bound $\lceil q r \rceil$ for arbitrary
   real thresholds $r > 0$, finiteness of bounded-norm polynomial sets, and unit-ball gap bounds.
2. **Properness and ultrametric ball geometry**: compactness of closed balls (`ProperSpace` for
   `InftyField F` and hence `Fin d → InftyField F`), the $q^{\mathbb{Z}}$ value group and
   ultrametric maximum law on `Fin d → InftyField F`, closed-ball diameters, and the closed-ball
   distance dichotomy in `ℝ` and `ℝ≥0∞`.
3. **Hausdorff dimension**: exact Hausdorff dimension $d$ for the closed unit ball
   $\overline{B}(0, 1)$ and ambient space $K_\infty^d$, dimension $d - 1$ for affine hyperplanes,
   upper bound $d - 1$ for the $F[T]$-affinely dependent locus, and the product bound
   $\dim_{\mathrm{H}}(\overline{B}(0, 1) \times S) \le m + \dim_{\mathrm{H}}(S)$.

## Main declarations

- `RatFunc.InftyField.card_poly_norm_le`, `RatFunc.InftyField.card_poly_norm_lt`,
  `RatFunc.InftyField.card_poly_norm_eq_zpow`, `RatFunc.InftyField.card_poly_norm_le_real`,
  `RatFunc.InftyField.card_poly_norm_le_zpow`, `RatFunc.InftyField.finite_poly_norm_le`,
  `RatFunc.InftyField.one_le_norm_poly`, `RatFunc.InftyField.norm_le_inv_q_of_norm_lt_one`,
  `RatFunc.InftyField.algebraMap_poly_injective`: exact and real-threshold polynomial counts,
  finiteness, and norm bounds in $F[T]$.
- `RatFunc.InftyField.instProperSpace`, `RatFunc.InftyField.isNonarchimedean_pi`,
  `RatFunc.InftyField.norm_add_eq_max_of_ne_pi`, `RatFunc.InftyField.norm_eq_q_zpow_pi`,
  `RatFunc.InftyField.diam_closedBall_le`, `RatFunc.InftyField.diam_closedBall_zpow`,
  `RatFunc.InftyField.exists_mem_closedBall_dist_le_iff`,
  `RatFunc.InftyField.sInf_dist_closedBall_closedBall`,
  `RatFunc.InftyField.infEdist_closedBall_closedBall`: properness and ultrametric ball geometry.
- `RatFunc.InftyField.dimH_closedBall_pi_eq`, `RatFunc.InftyField.dimH_univ_pi_eq`,
  `RatFunc.InftyField.dimH_affine_hyperplane_eq`, `RatFunc.InftyField.dimH_affine_hyperplane_le`,
  `RatFunc.InftyField.dimH_ratFunc_linearlyDependent_le`,
  `RatFunc.InftyField.dimH_prod_closedBall_le`: Hausdorff dimensions in $K_\infty^d$.
- `RatFunc.InftyField.witness_ultrametricBall_zmod2`: non-vacuity and sharpness witnesses over
  $\mathbb{F}_2$.
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory MeasureTheory.Measure Metric Filter Set TopologicalSpace
open scoped Polynomial NNReal ENNReal Topology Pointwise

namespace RatFunc.InftyField

section DegreeLTHelpers

private lemma degreeLT_zero_subsingleton (R : Type*) [Semiring R] :
    Subsingleton (Polynomial.degreeLT R 0) :=
  (Polynomial.degreeLTEquiv R 0).toEquiv.subsingleton

private lemma natCard_pi_degreeLT (R : Type*) [Semiring R] (d n : ℕ) :
    Nat.card (Fin d → Polynomial.degreeLT R n) = Nat.card R ^ (d * n) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_congr (Polynomial.degreeLTEquiv R n).toEquiv,
    Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm]

end DegreeLTHelpers

section MetricAndHausdorff

private abbrev elemT (F : Type*) [Field F] [Finite F] : InftyField F :=
  algebraMap (RatFunc F) (InftyField F) RatFunc.X

variable {F : Type*} [Field F] [Finite F]

private lemma one_lt_q : (1 : ℝ) < (Nat.card F : ℝ) := by
  exact_mod_cast (Finite.one_lt_card (α := F))

private lemma q_pos : (0 : ℝ) < (Nat.card F : ℝ) := zero_lt_one.trans one_lt_q

private lemma q_ne_zero : (Nat.card F : ℝ) ≠ 0 := q_pos.ne'

private lemma natCard_F_ne_zero : Nat.card F ≠ 0 :=
  (zero_lt_one.trans (Finite.one_lt_card (α := F))).ne'

private lemma norm_elemT : ‖elemT F‖ = (Nat.card F : ℝ) := norm_T F

private lemma elemT_ne_zero : elemT F ≠ 0 :=
  norm_ne_zero_iff.mp (norm_elemT.trans_ne q_ne_zero)

private lemma natCast_le_q_pow (n : ℕ) : (n : ℝ) ≤ (Nat.card F : ℝ) ^ n := by
  have h2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finite.one_lt_card (α := F))
  exact (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ (2 : ℝ) ^ n).trans
    (pow_le_pow_left₀ (by norm_num) h2 n)

/-- The canonical embedding of $F[X]$ into `InftyField F` is injective. -/
theorem algebraMap_poly_injective :
    Function.Injective (algebraMap F[X] (InftyField F)) := by
  rw [IsScalarTower.algebraMap_eq F[X] (RatFunc F) (InftyField F)]
  exact (RingHom.injective (algebraMap (RatFunc F) (InftyField F))).comp
    (RatFunc.algebraMap_injective F)

/-- Every nonzero polynomial $p \in F[X]$ has infinity norm at least $1$ in `InftyField F`. -/
theorem one_le_norm_poly {p : F[X]} (hp : p ≠ 0) :
    1 ≤ ‖algebraMap F[X] (InftyField F) p‖ :=
  norm_polynomial F hp ▸ one_le_pow₀ one_lt_q.le

/-- Any element $x \in \mathrm{InftyField}\,F$ with $\|x\| < 1$ satisfies $\|x\| \le |F|^{-1}$. -/
theorem norm_le_inv_q_of_norm_lt_one {x : InftyField F} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ (Nat.card F : ℝ)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [q_pos.le]
  · obtain ⟨k, hk⟩ := norm_eq_q_zpow F hx0
    rw [hk] at hx ⊢
    have hk_neg : k < 0 := by
      rwa [← zpow_zero (Nat.card F : ℝ), zpow_lt_zpow_iff_right₀ one_lt_q] at hx
    simpa [zpow_neg_one] using zpow_le_zpow_right₀ one_lt_q.le (by omega : k ≤ -1)

private lemma poly_norm_le_zpow_iff_degree_lt (p : F[X]) (k : ℕ) :
    ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k ↔ p.degree < (k + 1 : ℕ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [map_zero, norm_zero, Polynomial.degree_zero]
    exact ⟨fun _ ↦ WithBot.bot_lt_coe _, fun _ ↦ by positivity⟩
  · rw [norm_polynomial F hp, pow_le_pow_iff_right₀ one_lt_q, Polynomial.degree_eq_natDegree hp]
    exact_mod_cast Nat.le_iff_lt_add_one

/-- Exact count of polynomials in $F[X]$ of infinity norm at most $|F|^k$ ($k \in \mathbb{N}$). -/
theorem card_poly_norm_le (k : ℕ) :
    Nat.card {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k} =
      Nat.card F ^ (k + 1) := by
  let e : {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k} ≃
      Polynomial.degreeLT F (k + 1) :=
    Equiv.subtypeEquivRight fun p ↦
      (poly_norm_le_zpow_iff_degree_lt p k).trans Polynomial.mem_degreeLT.symm
  rw [Nat.card_congr e, Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv, Nat.card_fun,
    Nat.card_fin]

private lemma set_poly_norm_lt_one_eq {r : ℝ} (hr0 : 0 < r) (hlt : r < 1) :
    {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ r} = {0} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hp ↦ by_contra fun hne ↦ not_lt_of_ge ((one_le_norm_poly hne).trans hp) hlt,
    fun hp ↦ by simp [hp, hr0.le]⟩

/-- Exact count of polynomials in $F[X]$ of infinity norm strictly less than $|F|^k$. -/
theorem card_poly_norm_lt (k : ℕ) :
    Nat.card {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ < (Nat.card F : ℝ) ^ k} =
      Nat.card F ^ k := by
  cases k with
  | zero =>
    have heq : {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ < (Nat.card F : ℝ) ^ 0} = {0} := by
      ext p
      simp only [pow_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hp ↦ by_contra fun hne ↦ not_lt_of_ge (one_le_norm_poly hne) hp,
        fun hp ↦ by simp [hp]⟩
    rw [heq, Nat.card_unique, pow_zero]
  | succ m =>
    have heq : {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ < (Nat.card F : ℝ) ^ (m + 1)} =
        {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ m} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rcases eq_or_ne p 0 with rfl | hp
      · simp only [map_zero, norm_zero]
        exact ⟨fun _ ↦ pow_nonneg q_pos.le m, fun _ ↦ pow_pos q_pos (m + 1)⟩
      · rw [norm_polynomial F hp, pow_lt_pow_iff_right₀ one_lt_q, pow_le_pow_iff_right₀ one_lt_q,
          Nat.lt_succ_iff]
    rw [heq, card_poly_norm_le]

/-- For every real threshold $r$, the set of polynomials in $F[X]$ of infinity norm at most $r$ is
finite. -/
theorem finite_poly_norm_le (r : ℝ) :
    {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ r}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max r 0)
  have hfin : {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_poly_norm_le]; exact pow_ne_zero _ natCard_F_ne_zero)
  exact hfin.subset fun p hp ↦
    hp.trans ((le_max_left r 0).trans (hk.le.trans (natCast_le_q_pow k)))

/-- Exact count of polynomials in $F[X]$ of infinity norm equal to $|F|^k$ ($k \in \mathbb{N}$). -/
theorem card_poly_norm_eq_zpow (k : ℕ) :
    Nat.card {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ = (Nat.card F : ℝ) ^ k} =
      (Nat.card F - 1) * Nat.card F ^ k := by
  let s_le := {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k}
  let s_lt := {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ < (Nat.card F : ℝ) ^ k}
  let s_eq := {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ = (Nat.card F : ℝ) ^ k}
  have hfin_le : s_le.Finite := finite_poly_norm_le ((Nat.card F : ℝ) ^ k)
  have hdisj : Disjoint s_lt s_eq :=
    Set.disjoint_left.mpr fun _ (h1 : _ < _) (h2 : _ = _) ↦ h1.ne h2
  have hunion : s_le = s_lt ∪ s_eq := by ext p; simp [s_le, s_lt, s_eq, le_iff_lt_or_eq]
  have hsum : Nat.card s_le = Nat.card s_lt + Nat.card s_eq := by
    simp only [Nat.card_coe_set_eq, hunion]
    exact Set.ncard_union_eq hdisj (hfin_le.subset fun _ (h : _ < _) ↦ h.le)
      (hfin_le.subset fun _ (h : _ = _) ↦ h.le)
  rw [card_poly_norm_le, card_poly_norm_lt] at hsum
  calc
    Nat.card s_eq = Nat.card F ^ (k + 1) - Nat.card F ^ k := by omega
    _ = Nat.card F * Nat.card F ^ k - 1 * Nat.card F ^ k := by rw [pow_succ', one_mul]
    _ = (Nat.card F - 1) * Nat.card F ^ k := (Nat.sub_mul _ 1 _).symm

/-- For every real threshold $r > 0$, the number of polynomials in $F[X]$ of infinity norm at most
$r$ is at most $\lceil |F| r \rceil$. -/
theorem card_poly_norm_le_real {r : ℝ} (hr : 0 < r) :
    Nat.card {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ r} ≤
      Nat.ceil ((Nat.card F : ℝ) * r) := by
  by_cases hr1 : r < 1
  · rw [set_poly_norm_lt_one_eq hr hr1, Nat.card_unique]
    exact Nat.ceil_pos.mpr (mul_pos q_pos hr)
  · push Not at hr1
    classical
    have hex : ∃ n : ℕ, r < (Nat.card F : ℝ) ^ n :=
      let ⟨n, hn⟩ := exists_nat_gt r; ⟨n, hn.trans_le (natCast_le_q_pow n)⟩
    let n := Nat.find hex
    have hn_spec : r < (Nat.card F : ℝ) ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hn_spec; linarith
    let k := n - 1
    have hnk : n = k + 1 := (Nat.sub_add_cancel hn_pos).symm
    rw [hnk] at hn_spec
    have hqk_le : (Nat.card F : ℝ) ^ k ≤ r :=
      not_lt.mp fun hlt ↦ Nat.find_min hex (by omega : k < n) hlt
    have heq : {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ r} =
        {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k} := by
      ext p; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hp ↦ ?_, fun hp ↦ hp.trans hqk_le⟩
      rcases eq_or_ne p 0 with rfl | hp0
      · simp only [map_zero, norm_zero]; positivity
      · rw [norm_polynomial F hp0] at hp ⊢
        exact pow_le_pow_right₀ one_lt_q.le (Nat.lt_succ_iff.mp
          ((pow_lt_pow_iff_right₀ one_lt_q).mp (hp.trans_lt hn_spec)))
    rw [heq, card_poly_norm_le]
    have hle_real : ((Nat.card F ^ (k + 1) : ℕ) : ℝ) ≤ (Nat.card F : ℝ) * r := by
      push_cast; rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hqk_le q_pos.le
    exact Nat.cast_le.mp (hle_real.trans (Nat.le_ceil _))

/-- Exact polynomial count at integer powers of $|F|$: for every $m \in \mathbb{Z}$, the number of
polynomials in $F[X]$ of infinity norm at most $|F|^m$ equals $\lceil |F| \cdot |F|^m \rceil$. -/
theorem card_poly_norm_le_zpow (m : ℤ) :
    Nat.card {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ m} =
      Nat.ceil ((Nat.card F : ℝ) * (Nat.card F : ℝ) ^ m) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [zpow_natCast, card_poly_norm_le, ← pow_succ']
    have hcast : ((Nat.card F ^ (m + 1) : ℕ) : ℝ) = (Nat.card F : ℝ) ^ (m + 1) := by
      push_cast; rfl
    rw [← hcast, Nat.ceil_natCast]
  · push Not at hm
    have hlt1 : (Nat.card F : ℝ) ^ m < 1 := zpow_lt_one_of_neg₀ one_lt_q hm
    have hpos : 0 < (Nat.card F : ℝ) ^ m := zpow_pos q_pos m
    rw [set_poly_norm_lt_one_eq hpos hlt1, Nat.card_unique]
    have hmul_le : (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ m ≤ 1 := by
      calc
        (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ m = (Nat.card F : ℝ) ^ (1 + m) := by
          rw [zpow_add₀ q_ne_zero, zpow_one]
        _ ≤ (Nat.card F : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ one_lt_q.le (by omega)
        _ = 1 := zpow_zero _
    exact (le_antisymm (Nat.ceil_le.mpr (by simpa using hmul_le))
      (Nat.ceil_pos.mpr (mul_pos q_pos hpos))).symm

omit [Field F] [Finite F] in
/-- Over a finite field $F$, the completion $K_\infty = F((T^{-1}))$ at infinity is a proper metric
space (every closed ball is compact). Consequently, every finite product `Fin d → InftyField F` is
automatically a `ProperSpace`. -/
instance instProperSpace (F : Type*) [Field F] [Finite F] : ProperSpace (InftyField F) := by
  suffices LocallyCompactSpace (InftyField F) from
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (InftyField F)
  refine IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup ?_
    (Metric.closedBall_mem_nhds (0 : InftyField F) zero_lt_one)
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, isClosed_closedBall.isComplete⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_q (F := F)))
  let S : Set F[X] := {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ n}
  refine ⟨(fun p : F[X] ↦ elemT F ^ (-(n : ℤ)) * algebraMap F[X] (InftyField F) p) '' S,
    (finite_poly_norm_le _).image _, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  obtain ⟨p, hp, -⟩ := existsUnique_polynomial_add_norm_lt_one F (elemT F ^ n * x)
  have hpS : p ∈ S := by
    change ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ n
    rw [show algebraMap F[X] (InftyField F) p =
      (elemT F ^ n * x) + -(elemT F ^ n * x - algebraMap F[X] (InftyField F) p) by ring]
    refine (isNonarchimedean F _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow, norm_elemT]; exact mul_le_of_le_one_right (by positivity) hx
    · rw [norm_neg]; exact hp.le.trans (one_le_pow₀ one_lt_q.le)
  rw [Set.mem_iUnion₂]
  refine ⟨elemT F ^ (-(n : ℤ)) * algebraMap F[X] (InftyField F) p, ⟨p, hpS, rfl⟩, ?_⟩
  have hfac : x - elemT F ^ (-(n : ℤ)) * algebraMap F[X] (InftyField F) p =
      elemT F ^ (-(n : ℤ)) * (elemT F ^ n * x - algebraMap F[X] (InftyField F) p) := by
    rw [mul_sub, ← mul_assoc, ← zpow_natCast (elemT F) n, ← zpow_add₀ elemT_ne_zero,
      neg_add_cancel, zpow_zero, one_mul]
  rw [Metric.mem_ball, dist_eq_norm, hfac, norm_mul, norm_zpow, norm_elemT, zpow_neg,
    zpow_natCast, ← inv_pow]
  exact (mul_lt_of_lt_one_right (pow_pos (inv_pos.mpr q_pos) n) hp).trans hn

/-- The supremum norm on `Fin d → InftyField F` is nonarchimedean. -/
theorem isNonarchimedean_pi {d : ℕ} : IsNonarchimedean (norm : (Fin d → InftyField F) → ℝ) := by
  intro x y
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i ↦ (isNonarchimedean F (x i) (y i)).trans
    (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))

/-- Ultrametric maximum equality on `Fin d → InftyField F`: whenever `‖x‖ ≠ ‖y‖`,
`‖x + y‖ = max ‖x‖ ‖y‖`. -/
theorem norm_add_eq_max_of_ne_pi {d : ℕ} {x y : Fin d → InftyField F} (hne : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ := by
  have aux : ∀ {u v : Fin d → InftyField F}, ‖v‖ < ‖u‖ → ‖u + v‖ = max ‖u‖ ‖v‖ :=
    fun {u v} hlt ↦ by
      rw [max_eq_left hlt.le]
      refine le_antisymm ((isNonarchimedean_pi u v).trans (max_le le_rfl hlt.le)) ?_
      have hge : ‖u‖ ≤ max ‖u + v‖ ‖v‖ := by
        simpa [add_neg_cancel_right, norm_neg] using isNonarchimedean_pi (u + v) (-v)
      exact (le_max_iff.mp hge).resolve_right (not_le_of_gt hlt)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [add_comm, max_comm]; exact aux hlt
  · exact aux hgt

/-- Value group of `Fin d → InftyField F`: every nonzero vector has norm $|F|^k$ for some
$k \in \mathbb{Z}$. -/
theorem norm_eq_q_zpow_pi {d : ℕ} {v : Fin d → InftyField F} (hv : v ≠ 0) :
    ∃ k : ℤ, ‖v‖ = (Nat.card F : ℝ) ^ k := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hv
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ (‖v ·‖₊)
  have hnorm_eq : ‖v‖ = ‖v j‖ := congrArg ((↑) : ℝ≥0 → ℝ) hj
  have hvj : v j ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr hv)
  obtain ⟨k, hk⟩ := norm_eq_q_zpow F hvj
  exact ⟨k, hnorm_eq.trans hk⟩

private lemma ediam_closedBall_le_ofReal {d : ℕ} (x : Fin d → InftyField F) (r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal r := by
  refine Metric.ediam_le fun y hy z hz ↦ ?_
  rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hy hz
  rw [dist_eq_norm, show y - z = (y - x) + (x - z) by abel]
  exact (isNonarchimedean_pi (y - x) (x - z)).trans (max_le hy (by rwa [norm_sub_rev]))

/-- Every closed ball of radius $r \ge 0$ in `Fin d → InftyField F` has diameter at most $r$. -/
theorem diam_closedBall_le {d : ℕ} (x : Fin d → InftyField F) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.closedBall x r) ≤ r := by
  refine Metric.diam_le_of_forall_dist_le hr fun y hy z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hy hz
  rw [dist_eq_norm, show y - z = (y - x) + (x - z) by abel]
  exact (isNonarchimedean_pi (y - x) (x - z)).trans (max_le hy (by rwa [norm_sub_rev]))

/-- In positive dimension $d \ge 1$, every closed ball of radius $|F|^k$ ($k \in \mathbb{Z}$) in
`Fin d → InftyField F` has diameter equal to $|F|^k$. -/
theorem diam_closedBall_zpow {d : ℕ} [NeZero d] (x : Fin d → InftyField F) (k : ℤ) :
    Metric.diam (Metric.closedBall x ((Nat.card F : ℝ) ^ k)) = (Nat.card F : ℝ) ^ k := by
  refine le_antisymm (diam_closedBall_le x (by positivity)) ?_
  let y : Fin d → InftyField F := x + Pi.single ⟨0, NeZero.pos d⟩ (elemT F ^ k)
  have hdist : dist y x = (Nat.card F : ℝ) ^ k := by
    rw [dist_eq_norm, add_sub_cancel_left, Pi.norm_single, norm_zpow, norm_elemT]
  have hy : y ∈ Metric.closedBall x ((Nat.card F : ℝ) ^ k) :=
    Metric.mem_closedBall.mpr hdist.le
  calc
    (Nat.card F : ℝ) ^ k = dist y x := hdist.symm
    _ ≤ Metric.diam (Metric.closedBall x ((Nat.card F : ℝ) ^ k)) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hy
        (Metric.mem_closedBall_self (by positivity))

/-- Ultrametric closed-ball proximity criterion: for $r, r', t \ge 0$, two closed balls
`closedBall u r` and `closedBall u' r'` in `Fin d → InftyField F` contain points at distance at
most $t$ if and only if `dist u u' ≤ max t (max r r')`. -/
theorem exists_mem_closedBall_dist_le_iff {d : ℕ} (u u' : Fin d → InftyField F)
    {r r' t : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ht : 0 ≤ t) :
    (∃ x ∈ Metric.closedBall u r, ∃ y ∈ Metric.closedBall u' r', dist x y ≤ t) ↔
      dist u u' ≤ max t (max r r') := by
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    rw [dist_eq_norm] at hxy ⊢
    rw [show u - u' = (u - x) + ((x - y) + (y - u')) by abel]
    have h1 := (isNonarchimedean_pi (u - x) ((x - y) + (y - u'))).trans
      (max_le_max le_rfl (isNonarchimedean_pi (x - y) (y - u')))
    rw [norm_sub_rev u x] at h1
    exact h1.trans (max_le (le_max_of_le_right (le_max_of_le_left hx))
      (max_le (le_max_of_le_left hxy) (le_max_of_le_right (le_max_of_le_right hy))))
  · rcases le_max_iff.mp hle with htu | hrr'
    · exact ⟨u, Metric.mem_closedBall_self hr, u', Metric.mem_closedBall_self hr', htu⟩
    · rcases le_max_iff.mp hrr' with hru | hr'u
      · exact ⟨u', Metric.mem_closedBall.mpr (dist_comm u u' ▸ hru),
          u', Metric.mem_closedBall_self hr', by simp [ht]⟩
      · exact ⟨u, Metric.mem_closedBall_self hr, u, Metric.mem_closedBall.mpr hr'u, by simp [ht]⟩

/-- Ultrametric closed-ball distance dichotomy in `ℝ`: for $r, r' \ge 0$, the infimum of distances
between `closedBall u r` and `closedBall u' r'` equals $0$ if `‖u - u'‖ ≤ max r r'` and `‖u - u'‖`
otherwise. -/
theorem sInf_dist_closedBall_closedBall {d : ℕ} (u u' : Fin d → InftyField F)
    {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    sInf {δ : ℝ | ∃ x ∈ Metric.closedBall u r, ∃ y ∈ Metric.closedBall u' r', δ = dist x y} =
      if ‖u - u'‖ ≤ max r r' then 0 else ‖u - u'‖ := by
  let D : Set ℝ :=
    {δ : ℝ | ∃ x ∈ Metric.closedBall u r, ∃ y ∈ Metric.closedBall u' r', δ = dist x y}
  have hlb : ∀ δ ∈ D, 0 ≤ δ := fun δ ⟨_, _, _, _, hδ⟩ ↦ hδ ▸ dist_nonneg
  have hmem_self : ‖u - u'‖ ∈ D :=
    ⟨u, Metric.mem_closedBall_self hr, u', Metric.mem_closedBall_self hr', (dist_eq_norm u u').symm⟩
  split_ifs with hle
  · obtain ⟨x, hx, y, hy, hxy⟩ :
        ∃ x ∈ Metric.closedBall u r, ∃ y ∈ Metric.closedBall u' r', dist x y ≤ 0 := by
      rwa [exists_mem_closedBall_dist_le_iff u u' hr hr' le_rfl, dist_eq_norm,
        max_eq_right (le_max_of_le_left hr)]
    have h0_mem : (0 : ℝ) ∈ D := ⟨x, hx, y, hy, (le_antisymm hxy dist_nonneg).symm⟩
    exact le_antisymm (csInf_le ⟨0, hlb⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ hlb)
  · push Not at hle
    refine le_antisymm (csInf_le ⟨0, hlb⟩ hmem_self) (le_csInf ⟨‖u - u'‖, hmem_self⟩ ?_)
    rintro δ ⟨x, hx, y, hy, rfl⟩
    have hub :=
      (exists_mem_closedBall_dist_le_iff u u' hr hr' dist_nonneg).mp ⟨x, hx, y, hy, le_rfl⟩
    rw [dist_eq_norm] at hub
    exact (le_max_iff.mp hub).resolve_right hle.not_ge

/-- Extended-metric closed-ball distance dichotomy in `ℝ≥0∞`. -/
theorem infEdist_closedBall_closedBall {d : ℕ} (u u' : Fin d → InftyField F)
    {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    (⨅ x ∈ Metric.closedBall u r, ⨅ y ∈ Metric.closedBall u' r', edist x y) =
      if ‖u - u'‖ ≤ max r r' then 0 else edist u u' := by
  split_ifs with hle
  · rw [← nonpos_iff_eq_zero]
    obtain ⟨x, hx, y, hy, hxy⟩ :
        ∃ x ∈ Metric.closedBall u r, ∃ y ∈ Metric.closedBall u' r', dist x y ≤ 0 := by
      rwa [exists_mem_closedBall_dist_le_iff u u' hr hr' le_rfl, dist_eq_norm,
        max_eq_right (le_max_of_le_left hr)]
    refine iInf₂_le_of_le x hx (iInf₂_le_of_le y hy ?_)
    rw [edist_dist, le_antisymm hxy dist_nonneg, ENNReal.ofReal_zero]
  · push Not at hle
    refine le_antisymm (iInf₂_le_of_le u (Metric.mem_closedBall_self hr)
      (iInf₂_le_of_le u' (Metric.mem_closedBall_self hr') le_rfl)) ?_
    refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_
    rw [edist_dist, edist_dist]
    have hub :=
      (exists_mem_closedBall_dist_le_iff u u' hr hr' dist_nonneg).mp ⟨x, hx, y, hy, le_rfl⟩
    exact ENNReal.ofReal_le_ofReal
      ((le_max_iff.mp hub).resolve_right (dist_eq_norm u u' ▸ hle.not_ge))

/-! #### Coset decomposition of the closed unit ball in `Fin d → InftyField F` -/

private def unitBallCosetCenter {d : ℕ} (n : ℕ)
    (p : Fin d → Polynomial.degreeLT F n) : Fin d → InftyField F :=
  fun i ↦ elemT F ^ (1 - (n : ℤ)) * algebraMap F[X] (InftyField F) (p i : F[X])

private lemma closedBall_unit_eq_iUnion_cosets (d n : ℕ) :
    Metric.closedBall (0 : Fin d → InftyField F) 1 =
      ⋃ p : Fin d → Polynomial.degreeLT F n,
        Metric.closedBall (unitBallCosetCenter (F := F) n p)
          ((Nat.card F : ℝ) ^ (-(n : ℤ))) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (Polynomial.degreeLT F 0) := degreeLT_zero_subsingleton F
    have hc0 : ∀ p : Fin d → Polynomial.degreeLT F 0, unitBallCosetCenter (F := F) 0 p = 0 :=
      fun p ↦ funext fun i ↦ by
        have hp0 : p i = 0 := Subsingleton.elim (p i) 0
        simp [unitBallCosetCenter, hp0]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun hx ↦ ⟨fun _ ↦ 0, by simpa [hc0] using hx⟩,
      fun ⟨p, hp⟩ ↦ by simpa [hc0 p] using hp⟩
  | succ m =>
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall]
    rw [dist_zero_right]
    simp only [dist_eq_norm]
    refine ⟨fun hx ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · choose q hq using
        fun i : Fin d ↦ existsUnique_polynomial_add_norm_lt_one F (elemT F ^ m * x i)
      have hq_deg : ∀ i : Fin d, (q i).degree < ((m + 1 : ℕ) : WithBot ℕ) := fun i ↦ by
        rw [← poly_norm_le_zpow_iff_degree_lt (F := F)]
        rw [show algebraMap F[X] (InftyField F) (q i) =
            (elemT F ^ m * x i) + -(elemT F ^ m * x i - algebraMap F[X] (InftyField F) (q i))
            by ring]
        refine (isNonarchimedean F _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_pow, norm_elemT]
          exact mul_le_of_le_one_right (by positivity) ((norm_le_pi_norm x i).trans hx)
        · rw [norm_neg]; exact (hq i).1.le.trans (one_le_pow₀ one_lt_q.le)
      refine ⟨fun i ↦ ⟨q i, Polynomial.mem_degreeLT.mpr (hq_deg i)⟩, ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖x i - elemT F ^ (1 - ((m + 1 : ℕ) : ℤ)) *
        algebraMap F[X] (InftyField F) (q i)‖ ≤ _
      have hfac : x i - elemT F ^ (-(m : ℤ)) * algebraMap F[X] (InftyField F) (q i) =
          elemT F ^ (-(m : ℤ)) * (elemT F ^ m * x i - algebraMap F[X] (InftyField F) (q i)) := by
        rw [mul_sub, ← mul_assoc, ← zpow_natCast (elemT F) m, ← zpow_add₀ elemT_ne_zero,
          neg_add_cancel, zpow_zero, one_mul]
      rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, hfac, norm_mul, norm_zpow,
        norm_elemT]
      calc
        (Nat.card F : ℝ) ^ (-(m : ℤ)) * ‖elemT F ^ m * x i - algebraMap F[X] (InftyField F) (q i)‖
            ≤ (Nat.card F : ℝ) ^ (-(m : ℤ)) * (Nat.card F : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_le_inv_q_of_norm_lt_one (hq i).1) (by positivity)
        _ = (Nat.card F : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [← zpow_neg_one, ← zpow_add₀ q_ne_zero]; congr 1; omega
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hpi_le : ‖algebraMap F[X] (InftyField F) (p i : F[X])‖ ≤ (Nat.card F : ℝ) ^ m := by
        rw [poly_norm_le_zpow_iff_degree_lt]; exact Polynomial.mem_degreeLT.mp (p i).2
      have hcenter_le : ‖unitBallCosetCenter (F := F) (m + 1) p i‖ ≤ 1 := by
        change
          ‖elemT F ^ (1 - ((m + 1 : ℕ) : ℤ)) * algebraMap F[X] (InftyField F) (p i : F[X])‖ ≤ 1
        rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, norm_mul, norm_zpow,
          norm_elemT, zpow_neg, zpow_natCast]
        exact inv_mul_le_one_of_le₀ hpi_le (by positivity)
      have hdiff_le : ‖x i - unitBallCosetCenter (F := F) (m + 1) p i‖ ≤ 1 :=
        (norm_le_pi_norm (x - unitBallCosetCenter (F := F) (m + 1) p) i).trans
          (hp.trans (zpow_le_one_of_nonpos₀ one_lt_q.le (by omega)))
      rw [show x i = (x i - unitBallCosetCenter (F := F) (m + 1) p i) +
          unitBallCosetCenter (F := F) (m + 1) p i by abel]
      exact (isNonarchimedean F _ _).trans (max_le hdiff_le hcenter_le)

private lemma pairwise_disjoint_unitBallCosets (d n : ℕ) :
    Pairwise fun p₁ p₂ : Fin d → Polynomial.degreeLT F n ↦
      Disjoint
        (Metric.closedBall (unitBallCosetCenter (F := F) n p₁) ((Nat.card F : ℝ) ^ (-(n : ℤ))))
        (Metric.closedBall (unitBallCosetCenter (F := F) n p₂)
          ((Nat.card F : ℝ) ^ (-(n : ℤ)))) := by
  intro p₁ p₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  cases n with
  | zero =>
    have hsub : Subsingleton (Polynomial.degreeLT F 0) := degreeLT_zero_subsingleton F
    exact Subsingleton.elim p₁ p₂
  | succ m =>
    ext i : 1; apply Subtype.ext
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ hx₂
    let c₁ := unitBallCosetCenter (F := F) (m + 1) p₁
    let c₂ := unitBallCosetCenter (F := F) (m + 1) p₂
    have hdiff : ‖c₁ i - c₂ i‖ ≤ (Nat.card F : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
      refine (norm_le_pi_norm (c₁ - c₂) i).trans ?_
      rw [show c₁ - c₂ = (c₁ - x) + (x - c₂) by abel]
      exact (isNonarchimedean_pi _ _).trans (max_le (by rwa [norm_sub_rev]) hx₂)
    change ‖elemT F ^ (1 - ((m + 1 : ℕ) : ℤ)) *
      algebraMap F[X] (InftyField F) (p₁ i : F[X]) -
      elemT F ^ (1 - ((m + 1 : ℕ) : ℤ)) *
      algebraMap F[X] (InftyField F) (p₂ i : F[X])‖ ≤ _ at hdiff
    rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, ← mul_sub, ← map_sub, norm_mul,
      norm_zpow, norm_elemT] at hdiff
    have hmul := mul_le_mul_of_nonneg_left hdiff (zpow_nonneg (q_pos (F := F)).le (m : ℤ))
    rw [← mul_assoc, ← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero, one_mul,
      ← zpow_add₀ q_ne_zero] at hmul
    have hle_inv : ‖algebraMap F[X] (InftyField F) ((p₁ i : F[X]) - (p₂ i : F[X]))‖ ≤
        (Nat.card F : ℝ)⁻¹ := by
      simpa [show (m : ℤ) + -((m + 1 : ℕ) : ℤ) = -1 by omega, zpow_neg_one] using hmul
    have hlt1 := hle_inv.trans_lt (inv_lt_one_of_one_lt₀ one_lt_q)
    by_contra hp_ne
    exact not_lt_of_ge (one_le_norm_poly (sub_ne_zero.mpr hp_ne)) hlt1

private lemma tendsto_ennreal_q_neg_zpow :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(n : ℤ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((Nat.card F : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_q)
  simpa [zpow_neg, zpow_natCast, inv_pow] using ENNReal.tendsto_ofReal h1

private lemma card_mul_q_neg_pow_eq_one (d n : ℕ) :
    (Nat.card F ^ (d * n) : ℝ≥0∞) * ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(n : ℤ))) ^ d = 1 := by
  rw [← ENNReal.ofReal_pow (by positivity)]
  have hcast : (Nat.card F ^ (d * n) : ℝ≥0∞) = ENNReal.ofReal ((Nat.card F : ℝ) ^ (d * n)) := by
    rw [ENNReal.ofReal_pow q_pos.le, ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
  have hprod : (Nat.card F : ℝ) ^ (d * n) * ((Nat.card F : ℝ) ^ (-(n : ℤ))) ^ d = 1 := by
    rw [← zpow_natCast _ d, ← zpow_mul, ← zpow_natCast _ (d * n), ← zpow_add₀ q_ne_zero]
    have hexp : ((d * n : ℕ) : ℤ) + -(n : ℤ) * (d : ℤ) = 0 := by push_cast; ring
    rw [hexp, zpow_zero]
  rw [hprod, ENNReal.ofReal_one]

private lemma hausdorffMeasure_closedBall_unit_le_one (d : ℕ)
    [MeasurableSpace (Fin d → InftyField F)] [BorelSpace (Fin d → InftyField F)] :
    μH[(d : ℝ)] (Metric.closedBall (0 : Fin d → InftyField F) 1) ≤ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let γ := fun n : ℕ ↦ Fin d → Polynomial.degreeLT F n
  let _ : ∀ n : ℕ, Fintype (Polynomial.degreeLT F n) := fun n ↦
    Fintype.ofEquiv (Fin n → F) (Polynomial.degreeLTEquiv F n).symm.toEquiv
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(n : ℤ)))
  let t : ∀ n : ℕ, γ n → Set (Fin d → InftyField F) := fun n p ↦
    Metric.closedBall (unitBallCosetCenter (F := F) n p) ((Nat.card F : ℝ) ^ (-(n : ℤ)))
  have ht : ∀ᶠ n in atTop, ∀ p : γ n, Metric.ediam (t n p) ≤ r n :=
    Eventually.of_forall fun _ _ ↦ ediam_closedBall_le_ofReal _ _
  have hst : ∀ᶠ n in atTop, Metric.closedBall (0 : Fin d → InftyField F) 1 ⊆ ⋃ p : γ n, t n p :=
    Eventually.of_forall fun n ↦ (closedBall_unit_eq_iUnion_cosets (F := F) d n).subset
  calc
    μH[(d : ℝ)] (Metric.closedBall (0 : Fin d → InftyField F) 1)
        ≤ liminf (fun n : ℕ ↦ ∑ p : γ n, Metric.ediam (t n p) ^ (d : ℝ)) atTop :=
      hausdorffMeasure_le_liminf_sum (d : ℝ) _ r tendsto_ennreal_q_neg_zpow t ht hst
    _ ≤ liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      calc
        (∑ p : γ n, Metric.ediam (t n p) ^ (d : ℝ)) ≤ ∑ _p : γ n, (r n) ^ (d : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦
            ENNReal.rpow_le_rpow (ediam_closedBall_le_ofReal _ _) (Nat.cast_nonneg d)
        _ = (Fintype.card (γ n) : ℝ≥0∞) * (r n) ^ d := by simp [ENNReal.rpow_natCast]
        _ = 1 := by
          rw [← Nat.card_eq_fintype_card, natCard_pi_degreeLT F d n, Nat.cast_pow]
          simpa [r] using card_mul_q_neg_pow_eq_one (F := F) d n
    _ = 1 := liminf_const (1 : ℝ≥0∞)

private lemma ediam_eq_q_zpow_of_pos_le_one {d : ℕ} {s : Set (Fin d → InftyField F)}
    (hpos : 0 < Metric.ediam s) (hle : Metric.ediam s ≤ 1) :
    ∃ k : ℕ, Metric.ediam s = ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k : ℤ))) := by
  classical
  have hex_pair : ∃ x ∈ s, ∃ y ∈ s, edist x y ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpos.not_ge (Metric.ediam_le fun x hx y hy ↦ (hall x hx y hy).le)
  let P : ℕ → Prop := fun k ↦ ∃ x ∈ s, ∃ y ∈ s, dist x y = (Nat.card F : ℝ) ^ (-(k : ℤ))
  have hm_nonpos_of_mem : ∀ {x y} (_ : x ∈ s) (_ : y ∈ s) {m : ℤ},
      ‖x - y‖ = (Nat.card F : ℝ) ^ m → m ≤ 0 := fun {x y} hx hy {m} hm ↦ by
    have hed : edist x y ≤ 1 := (Metric.edist_le_ediam_of_mem hx hy).trans hle
    rw [edist_dist, dist_eq_norm, hm] at hed
    exact not_lt.mp fun hgt ↦
      not_lt_of_ge (ENNReal.ofReal_le_one.mp hed) (one_lt_zpow₀ one_lt_q hgt)
  have hexP : ∃ k : ℕ, P k := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hex_pair
    have hne_xy : x ≠ y := fun heq ↦ hxy (edist_eq_zero.mpr heq)
    obtain ⟨m, hm⟩ := norm_eq_q_zpow_pi (sub_ne_zero.mpr hne_xy)
    have hm0 := hm_nonpos_of_mem hx hy hm
    exact ⟨(-m).toNat, x, hx, y, hy, by rw [dist_eq_norm, hm]; congr 1; omega⟩
  let k₀ := Nat.find hexP
  obtain ⟨x₀, hx₀, y₀, hy₀, hdist₀⟩ := Nat.find_spec hexP
  refine ⟨k₀, le_antisymm (Metric.ediam_le fun x hx y hy ↦ ?_) ?_⟩
  · rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne x y with rfl | hne
    · simp only [dist_self]; positivity
    · obtain ⟨m, hm⟩ := norm_eq_q_zpow_pi (sub_ne_zero.mpr hne)
      have hm0 := hm_nonpos_of_mem hx hy hm
      have hPm : P (-m).toNat :=
        ⟨x, hx, y, hy, by rw [dist_eq_norm, hm]; congr 1; omega⟩
      have hk_le : k₀ ≤ (-m).toNat := Nat.find_min' hexP hPm
      rw [dist_eq_norm, hm]
      exact zpow_le_zpow_right₀ one_lt_q.le (by omega)
  · exact hdist₀ ▸ edist_dist x₀ y₀ ▸ Metric.edist_le_ediam_of_mem hx₀ hy₀

/-- The closed unit ball in `Fin d → InftyField F` has Hausdorff dimension $d$. -/
theorem dimH_closedBall_pi_eq (d : ℕ) :
    dimH (Metric.closedBall (0 : Fin d → InftyField F) 1) = d := by
  cases d with
  | zero =>
    have hsub : (Metric.closedBall (0 : Fin 0 → InftyField F) 1).Subsingleton :=
      fun x _ y _ ↦ Subsingleton.elim x y
    rw [hsub.dimH_zero, Nat.cast_zero]
  | succ m =>
    borelize (Fin (m + 1) → InftyField F)
    let _ : Fintype F := Fintype.ofFinite F
    let B₀ : Set (Fin (m + 1) → InftyField F) := Metric.closedBall 0 1
    let K₀ : PositiveCompacts (Fin (m + 1) → InftyField F) :=
      ⟨⟨B₀, isCompact_closedBall 0 1⟩,
        ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩⟩
    let μ : Measure (Fin (m + 1) → InftyField F) := addHaarMeasure K₀
    have hμ_self : μ B₀ = 1 := addHaarMeasure_self (K₀ := K₀)
    have htrans : ∀ (c : Fin (m + 1) → InftyField F) (r : ℝ),
        μ (Metric.closedBall c r) = μ (Metric.closedBall 0 r) := fun c r ↦ by
      have hpre : (fun x ↦ -c + x) ⁻¹' Metric.closedBall 0 r = Metric.closedBall c r := by
        ext x; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm]
      rw [← hpre, measure_preimage_add]
    have hμ_ball : ∀ n : ℕ,
        μ (Metric.closedBall (0 : Fin (m + 1) → InftyField F) ((Nat.card F : ℝ) ^ (-(n : ℤ)))) =
          ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(n : ℤ))) ^ (m + 1) := fun n ↦ by
      let _ : Fintype (Polynomial.degreeLT F n) :=
        Fintype.ofEquiv (Fin n → F) (Polynomial.degreeLTEquiv F n).symm.toEquiv
      let r_n := (Nat.card F : ℝ) ^ (-(n : ℤ))
      have hmeas : ∀ p : Fin (m + 1) → Polynomial.degreeLT F n,
          MeasurableSet (Metric.closedBall (unitBallCosetCenter (F := F) n p) r_n) :=
        fun _ ↦ isClosed_closedBall.measurableSet
      have hsum : μ B₀ = (Nat.card F ^ ((m + 1) * n) : ℝ≥0∞) * μ (Metric.closedBall 0 r_n) := by
        change μ (Metric.closedBall 0 1) = _
        rw [closedBall_unit_eq_iUnion_cosets (F := F) (m + 1) n,
          measure_iUnion (pairwise_disjoint_unitBallCosets (F := F) (m + 1) n) hmeas, tsum_fintype]
        simp_rw [htrans]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          natCard_pi_degreeLT F (m + 1) n, Nat.cast_pow]
      rw [hμ_self] at hsum
      have hc0 : (Nat.card F ^ ((m + 1) * n) : ℝ≥0∞) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr natCard_F_ne_zero)
      exact (ENNReal.mul_right_inj hc0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).mp
        (hsum.symm.trans (card_mul_q_neg_pow_eq_one (F := F) (m + 1) n).symm)
    have hμ_le : μ ≤ μH[((m + 1 : ℕ) : ℝ)] := by
      refine le_hausdorffMeasure ((m + 1 : ℕ) : ℝ) μ 1 zero_lt_one fun s hs ↦ ?_
      rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · rw [measure_empty]; exact zero_le
      · rcases eq_zero_or_pos (Metric.ediam s) with h0 | hpos
        · have hbound : ∀ n : ℕ,
              μ s ≤ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(n : ℤ))) ^ (m + 1) := fun n ↦ by
            have hsub : s ⊆ Metric.closedBall x₀ ((Nat.card F : ℝ) ^ (-(n : ℤ))) := fun x hx ↦ by
              have hed : edist x x₀ = 0 :=
                le_antisymm ((Metric.edist_le_ediam_of_mem hx hx₀).trans h0.le) zero_le
              rw [edist_eq_zero.mp hed]; exact Metric.mem_closedBall_self (by positivity)
            exact (measure_mono hsub).trans_eq ((htrans x₀ _).trans (hμ_ball n))
          have htend : Tendsto
              (fun n : ℕ ↦ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(n : ℤ))) ^ (m + 1))
              atTop (𝓝 0) := by
            have h1 := ((ENNReal.continuous_rpow_const (y := ((m + 1 : ℕ) : ℝ))).tendsto 0).comp
              (tendsto_ennreal_q_neg_zpow (F := F))
            rw [ENNReal.rpow_natCast, zero_pow (Nat.succ_ne_zero m)] at h1
            exact h1.congr fun n ↦ ENNReal.rpow_natCast _ (m + 1)
          exact (ge_of_tendsto' htend hbound).trans zero_le
        · obtain ⟨k, hk⟩ := ediam_eq_q_zpow_of_pos_le_one hpos hs
          have hsub : s ⊆ Metric.closedBall x₀ ((Nat.card F : ℝ) ^ (-(k : ℤ))) := fun x hx ↦ by
            have hed := hk ▸ Metric.edist_le_ediam_of_mem hx hx₀
            rw [edist_dist] at hed
            exact Metric.mem_closedBall.mpr ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed)
          calc
            μ s ≤ μ (Metric.closedBall x₀ ((Nat.card F : ℝ) ^ (-(k : ℤ)))) := measure_mono hsub
            _ = ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k : ℤ))) ^ (m + 1) :=
              (htrans x₀ _).trans (hμ_ball k)
            _ = Metric.ediam s ^ ((m + 1 : ℕ) : ℝ) := by rw [hk, ENNReal.rpow_natCast]
    have heq1 : μH[((m + 1 : ℕ) : ℝ)] B₀ = 1 :=
      le_antisymm (hausdorffMeasure_closedBall_unit_le_one (m + 1)) (hμ_self ▸ hμ_le B₀)
    let dNN : ℝ≥0 := (m + 1 : ℕ)
    have hdNN : (dNN : ℝ) = ((m + 1 : ℕ) : ℝ) := NNReal.coe_natCast (m + 1)
    rw [show (((m + 1 : ℕ) : ℝ≥0∞)) = (dNN : ℝ≥0∞) from (ENNReal.coe_natCast (m + 1)).symm]
    refine dimH_of_hausdorffMeasure_ne_zero_ne_top (d := dNN) ?_ ?_ <;>
      rw [hdNN, heq1] <;> simp

/-- The ambient vector space `Fin d → InftyField F` has Hausdorff dimension $d$. -/
theorem dimH_univ_pi_eq (d : ℕ) :
    dimH (Set.univ : Set (Fin d → InftyField F)) = d := by
  have huniv : (Set.univ : Set (Fin d → InftyField F)) =
      ⋃ n : ℕ, (elemT F ^ n) • Metric.closedBall (0 : Fin d → InftyField F) 1 := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, ⟨(elemT F ^ n)⁻¹ • x, ?_, smul_inv_smul₀ (pow_ne_zero n elemT_ne_zero) x⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_pow, norm_elemT]
    exact inv_mul_le_one_of_le₀ (hn.le.trans (natCast_le_q_pow n)) (by positivity)
  rw [huniv, dimH_iUnion]
  have heq : ∀ n : ℕ,
      dimH ((elemT F ^ n) • Metric.closedBall (0 : Fin d → InftyField F) 1) = d := fun n ↦ by
    let e : (Fin d → InftyField F) ≃L[InftyField F] (Fin d → InftyField F) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (elemT F ^ n) (pow_ne_zero n elemT_ne_zero))
    rw [← Set.image_smul]
    change dimH (e '' Metric.closedBall 0 1) = d
    rw [e.dimH_image, dimH_closedBall_pi_eq]
  simp_rw [heq]
  exact ciSup_const

/-- Every affine hyperplane $\{v \in K_\infty^d \mid \sum_i c_i v_i = b\}$ ($d \ge 1$, $c \ne 0$)
has Hausdorff dimension $d - 1$. -/
theorem dimH_affine_hyperplane_eq {d : ℕ} (hd : 1 ≤ d) {c : Fin d → InftyField F}
    (hc : c ≠ 0) (b : InftyField F) :
    dimH {v : Fin d → InftyField F | ∑ i, c i * v i = b} = (d - 1 : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc
  let L : (Fin m → InftyField F) →L[InftyField F] (Fin (m + 1) → InftyField F) :=
    ContinuousLinearMap.pi fun i ↦
      if h : i = i₀ then
        -(c i₀)⁻¹ • ∑ j : Fin m, c (i₀.succAbove j) • ContinuousLinearMap.proj j
      else
        ContinuousLinearMap.proj (Fin.exists_succAbove_eq h).choose
  let v₀ : Fin (m + 1) → InftyField F := Pi.single i₀ ((c i₀)⁻¹ * b)
  let Φ : (Fin m → InftyField F) → (Fin (m + 1) → InftyField F) := fun w ↦ v₀ + L w
  have hΦ_succAbove : ∀ (w : Fin m → InftyField F) (j : Fin m), Φ w (i₀.succAbove j) = w j :=
    fun w j ↦ by
      have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
      have hch : (Fin.exists_succAbove_eq hne).choose = j :=
        Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
      simp only [Φ, v₀, L, Pi.add_apply, Pi.single_eq_of_ne hne, zero_add,
        ContinuousLinearMap.pi_apply, hne, ↓reduceDIte, ContinuousLinearMap.proj_apply, hch]
  have hΦ_i₀ : ∀ w : Fin m → InftyField F,
      Φ w i₀ = (c i₀)⁻¹ * (b - ∑ j : Fin m, c (i₀.succAbove j) * w j) := fun w ↦ by
    simp only [Φ, v₀, L, Pi.add_apply, Pi.single_eq_same, ContinuousLinearMap.pi_apply,
      ↓reduceDIte, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hrange : Set.range Φ = {v : Fin (m + 1) → InftyField F | ∑ i, c i * v i = b} := by
    ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hv ↦ ⟨fun j ↦ v (i₀.succAbove j), ?_⟩⟩
    · rintro ⟨w, rfl⟩
      rw [Fin.sum_univ_succAbove _ i₀, hΦ_i₀]
      simp_rw [hΦ_succAbove]
      rw [← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, sub_add_cancel]
    · ext i
      rcases eq_or_ne i i₀ with hi | hne
      · subst hi
        have hsplit := Fin.sum_univ_succAbove (fun k ↦ c k * v k) i
        rw [hv] at hsplit
        rw [hΦ_i₀, ← eq_sub_of_add_eq hsplit.symm, ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hΦ_succAbove _ j
  have hlip : LipschitzWith (‖L‖₊) Φ := LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    dsimp only [Φ]
    rw [coe_nnNorm, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
      ← ContinuousLinearMap.map_sub]
    exact L.le_opNorm (w₁ - w₂)
  have hanti : AntilipschitzWith 1 Φ := AntilipschitzWith.of_le_mul_dist fun w₁ w₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro j
    simpa [hΦ_succAbove] using dist_le_pi_dist (Φ w₁) (Φ w₂) (i₀.succAbove j)
  rw [Nat.add_sub_cancel, ← hrange, ← Set.image_univ]
  exact le_antisymm
    ((hlip.dimH_image_le Set.univ).trans_eq (dimH_univ_pi_eq m))
    ((dimH_univ_pi_eq m).symm.trans_le (hanti.le_dimH_image Set.univ))

/-- Upper bound form of `dimH_affine_hyperplane_eq`. -/
theorem dimH_affine_hyperplane_le {d : ℕ} (hd : 1 ≤ d) {c : Fin d → InftyField F}
    (hc : c ≠ 0) (b : InftyField F) :
    dimH {v : Fin d → InftyField F | ∑ i, c i * v i = b} ≤ (d - 1 : ℕ) :=
  (dimH_affine_hyperplane_eq hd hc b).le

/-- For $d \ge 1$, the set of points $\theta \in K_\infty^d$ satisfying a nontrivial affine-linear
relation over $F[X]$ has Hausdorff dimension at most $d - 1$. -/
theorem dimH_ratFunc_linearlyDependent_le {d : ℕ} (hd : 1 ≤ d) :
    dimH {θ : Fin d → InftyField F | ∃ (c : Fin d → F[X]) (c₀ : F[X]),
      (c ≠ 0 ∨ c₀ ≠ 0) ∧
      ∑ i, algebraMap F[X] (InftyField F) (c i) * θ i +
        algebraMap F[X] (InftyField F) c₀ = 0} ≤ (d - 1 : ℕ) := by
  have hcnt : Countable F[X] := by
    rw [← Set.countable_univ_iff]
    have huniv : (Set.univ : Set F[X]) =
        ⋃ k : ℕ, {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ (Nat.card F : ℝ) ^ k} := by
      ext p
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖algebraMap F[X] (InftyField F) p‖
      exact ⟨k, hk.le.trans (natCast_le_q_pow k)⟩
    rw [huniv]
    exact Set.countable_iUnion fun k ↦ (finite_poly_norm_le _).countable
  let I := {p : (Fin d → F[X]) × F[X] // p.1 ≠ 0 ∨ p.2 ≠ 0}
  have heq : {θ : Fin d → InftyField F | ∃ (c : Fin d → F[X]) (c₀ : F[X]),
      (c ≠ 0 ∨ c₀ ≠ 0) ∧
      ∑ i, algebraMap F[X] (InftyField F) (c i) * θ i +
        algebraMap F[X] (InftyField F) c₀ = 0} =
      ⋃ p : I, {θ : Fin d → InftyField F |
        ∑ i, algebraMap F[X] (InftyField F) (p.1.1 i) * θ i =
          -algebraMap F[X] (InftyField F) p.1.2} := by
    ext θ; simp [I, add_eq_zero_iff_eq_neg]
  rw [heq, dimH_iUnion]
  refine iSup_le fun p ↦ ?_
  by_cases hc : p.1.1 = 0
  · have hc₀ : p.1.2 ≠ 0 := p.2.resolve_left (not_not.mpr hc)
    have hmap_ne : algebraMap F[X] (InftyField F) p.1.2 ≠ 0 :=
      fun h0 ↦ hc₀ (algebraMap_poly_injective (h0.trans (map_zero _).symm))
    have hemp : {θ : Fin d → InftyField F |
        ∑ i, algebraMap F[X] (InftyField F) (p.1.1 i) * θ i =
          -algebraMap F[X] (InftyField F) p.1.2} = ∅ := by ext θ; simp [hc, hmap_ne]
    rw [hemp, dimH_empty]; exact zero_le
  · have hc' : (fun i ↦ algebraMap F[X] (InftyField F) (p.1.1 i)) ≠ 0 := fun h0 ↦
      hc (funext fun i ↦ algebraMap_poly_injective ((congrFun h0 i).trans (map_zero _).symm))
    exact dimH_affine_hyperplane_le hd hc' (-algebraMap F[X] (InftyField F) p.1.2)

/-- Product Hausdorff dimension bound with the closed unit ball in `Fin m → InftyField F`: for any
$m, d \in \mathbb{N}$ and $S \subseteq K_\infty^d$,
$\dim_{\mathrm{H}}(\overline{B}(0, 1) \times S) \le m + \dim_{\mathrm{H}}(S)$. -/
theorem dimH_prod_closedBall_le (m d : ℕ) (S : Set (Fin d → InftyField F)) :
    dimH (Metric.closedBall (0 : Fin m → InftyField F) 1 ×ˢ S) ≤
      (m : ℝ≥0∞) + dimH S := by
  borelize (Fin m → InftyField F) (Fin d → InftyField F)
  let B := Metric.closedBall (0 : Fin m → InftyField F) 1
  by_cases htop : dimH S = ⊤
  · simp [htop]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ≥0 := (dimH S).toNNReal + ε
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    change (0 : ℝ) < ((dimH S).toNNReal : ℝ) + ε
    positivity
  have hS0 : μH[(s : ℝ)] S = 0 := hausdorffMeasure_of_dimH_lt <| by
    rw [← ENNReal.coe_toNNReal htop]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hε)
  suffices h0 : μH[(m : ℝ) + (s : ℝ)] (B ×ˢ S) = 0 by
    have heq_rhs : (m : ℝ≥0∞) + dimH S + (ε : ℝ≥0∞) = (((m : ℝ≥0) + s : ℝ≥0) : ℝ≥0∞) := by
      simp only [s, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_toNNReal htop, add_assoc]
    rw [heq_rhs]
    exact dimH_le_of_hausdorffMeasure_ne_top
      (by simpa [NNReal.coe_add] using h0.trans_ne ENNReal.zero_ne_top)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η₀ hη₀ _ ↦ ?_) zero_le
  rw [zero_add]
  have hη2 : (0 : ℝ≥0∞) < (η₀ : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hη₀.ne') (by norm_num)
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable (ne_of_gt hη2) ℕ
  let rSeq : ℕ → ℝ≥0∞ := fun N ↦ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hrSeq_pos : ∀ N : ℕ, 0 < rSeq N :=
    fun N ↦ ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hrSeq_le_one : ∀ N : ℕ, rSeq N ≤ 1 :=
    fun N ↦ ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos N)
  have hrSeq_tend : Tendsto rSeq atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hex_cover : ∀ N : ℕ, ∃ t : ℕ → Set (Fin d → InftyField F),
      S ⊆ ⋃ n, t n ∧ (∀ n, Metric.ediam (t n) ≤ rSeq N) ∧
      (∑' n, Metric.ediam (t n) ^ (s : ℝ)) < (η₀ : ℝ≥0∞) / 2 := fun N ↦ by
    have hinf0 : (⨅ (t : ℕ → Set (Fin d → InftyField F)) (_ : S ⊆ ⋃ n, t n)
        (_ : ∀ n, Metric.ediam (t n) ≤ rSeq N),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (s : ℝ)) < (η₀ : ℝ≥0∞) / 2 := by
      refine (le_trans ?_ hS0.le).trans_lt hη2
      rw [hausdorffMeasure_apply]; exact le_iSup₂_of_le (rSeq N) (hrSeq_pos N) le_rfl
    rw [iInf_lt_iff] at hinf0; obtain ⟨t, ht₁⟩ := hinf0
    rw [iInf_lt_iff] at ht₁; obtain ⟨hSc, ht₂⟩ := ht₁
    rw [iInf_lt_iff] at ht₂; obtain ⟨htd, hts⟩ := ht₂
    refine ⟨t, hSc, htd, ?_⟩
    refine lt_of_le_of_lt (_root_.tsum_le_tsum fun n ↦ ?_) hts
    by_cases hne : (t n).Nonempty
    · simp [hne]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.ediam_empty,
        ENNReal.zero_rpow_of_pos hs_pos]
      exact zero_le
  choose t ht_cov ht_diam ht_sum using hex_cover
  have hex_k : ∀ N n : ℕ, ∃ k : ℕ,
      ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k : ℤ))) ≤ rSeq N ∧
      Metric.ediam (t N n) ≤ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k : ℤ))) ∧
      ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k : ℤ))) ^ (s : ℝ) ≤
        Metric.ediam (t N n) ^ (s : ℝ) + η n := fun N n ↦ by
    by_cases hpos : 0 < Metric.ediam (t N n)
    · obtain ⟨k, hk⟩ :=
        ediam_eq_q_zpow_of_pos_le_one hpos ((ht_diam N n).trans (hrSeq_le_one N))
      exact ⟨k, hk ▸ ht_diam N n, hk.le, hk ▸ le_self_add⟩
    · have h0 : Metric.ediam (t N n) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      have htend2 : Tendsto
          (fun k : ℕ ↦ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k : ℤ))) ^ (s : ℝ))
          atTop (𝓝 0) := by
        have hc := ((ENNReal.continuous_rpow_const (y := (s : ℝ))).tendsto 0).comp
          (tendsto_ennreal_q_neg_zpow (F := F))
        rwa [ENNReal.zero_rpow_of_pos hs_pos] at hc
      have hη_coe_pos : (0 : ℝ≥0∞) < (η n : ℝ≥0∞) := ENNReal.coe_pos.mpr (hη_pos n)
      obtain ⟨k, hk1, hk2⟩ := ((tendsto_ennreal_q_neg_zpow (F := F)).eventually
        (ge_mem_nhds (hrSeq_pos N)) |>.and (htend2.eventually (ge_mem_nhds hη_coe_pos))).exists
      refine ⟨k, hk1, h0 ▸ zero_le, ?_⟩
      rw [h0, ENNReal.zero_rpow_of_pos hs_pos, zero_add]
      exact hk2
  choose k hk_r hk_diam hk_pow using hex_k
  let _ : Fintype F := Fintype.ofFinite F
  let _ : ∀ j : ℕ, Fintype (Polynomial.degreeLT F j) := fun j ↦
    Fintype.ofEquiv (Fin j → F) (Polynomial.degreeLTEquiv F j).symm.toEquiv
  let ι : ℕ → Type _ := fun N ↦ Σ n : ℕ, (Fin m → Polynomial.degreeLT F (k N n))
  let _ : ∀ N : ℕ, Countable (ι N) := fun _ ↦ inferInstance
  let U : ∀ N : ℕ, ι N → Set ((Fin m → InftyField F) × (Fin d → InftyField F)) :=
    fun N ⟨n, p⟩ ↦
      Metric.closedBall (unitBallCosetCenter (F := F) (k N n) p)
        ((Nat.card F : ℝ) ^ (-(k N n : ℤ))) ×ˢ t N n
  have hU_diam : ∀ N (j : ι N),
      Metric.ediam (U N j) ≤ ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k N j.1 : ℤ))) := by
    rintro N ⟨n, p⟩
    refine Metric.ediam_le fun ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ↦ ?_
    change max (edist x₁ x₂) (edist y₁ y₂) ≤ _
    exact max_le
      ((Metric.edist_le_ediam_of_mem hx₁ hx₂).trans (ediam_closedBall_le_ofReal _ _))
      ((Metric.edist_le_ediam_of_mem hy₁ hy₂).trans (hk_diam N n))
  have hU_r : ∀ᶠ N in atTop, ∀ j : ι N, Metric.ediam (U N j) ≤ rSeq N :=
    Eventually.of_forall fun N j ↦ (hU_diam N j).trans (hk_r N j.1)
  have hU_cov : ∀ᶠ N in atTop, B ×ˢ S ⊆ ⋃ j : ι N, U N j :=
    Eventually.of_forall fun N ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht_cov N hy)
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp
        ((closedBall_unit_eq_iUnion_cosets (F := F) m (k N n)).subset hx)
      exact Set.mem_iUnion.mpr ⟨⟨n, p⟩, hp, hn⟩
  calc
    μH[(m : ℝ) + (s : ℝ)] (B ×ˢ S)
        ≤ liminf (fun N : ℕ ↦ ∑' j : ι N, Metric.ediam (U N j) ^ ((m : ℝ) + (s : ℝ))) atTop :=
      hausdorffMeasure_le_liminf_tsum _ _ rSeq hrSeq_tend U hU_r hU_cov
    _ ≤ liminf (fun _ : ℕ ↦ (η₀ : ℝ≥0∞)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
      rw [_root_.tsum_sigma']
      have hterm : ∀ n : ℕ,
          (∑' p : Fin m → Polynomial.degreeLT F (k N n),
            Metric.ediam (U N ⟨n, p⟩) ^ ((m : ℝ) + (s : ℝ))) ≤
          Metric.ediam (t N n) ^ (s : ℝ) + η n := fun n ↦ by
        let rk := ENNReal.ofReal ((Nat.card F : ℝ) ^ (-(k N n : ℤ)))
        have hrk0 : rk ≠ 0 := (ENNReal.ofReal_pos.mpr (zpow_pos q_pos _)).ne'
        rw [tsum_fintype]
        calc
          (∑ p : Fin m → Polynomial.degreeLT F (k N n),
              Metric.ediam (U N ⟨n, p⟩) ^ ((m : ℝ) + (s : ℝ)))
              ≤ ∑ _p : Fin m → Polynomial.degreeLT F (k N n), rk ^ ((m : ℝ) + (s : ℝ)) :=
            Finset.sum_le_sum fun p _ ↦
              ENNReal.rpow_le_rpow (hU_diam N ⟨n, p⟩) (add_nonneg (Nat.cast_nonneg m) hs_pos.le)
          _ = (Nat.card F ^ (m * k N n) : ℝ≥0∞) * (rk ^ m * rk ^ (s : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
              natCard_pi_degreeLT F m (k N n), Nat.cast_pow,
              ENNReal.rpow_add _ _ hrk0 ENNReal.ofReal_ne_top, ENNReal.rpow_natCast]
          _ = rk ^ (s : ℝ) := by
            rw [← mul_assoc, card_mul_q_neg_pow_eq_one (F := F) m (k N n), one_mul]
          _ ≤ Metric.ediam (t N n) ^ (s : ℝ) + η n := hk_pow N n
      calc
        (∑' n : ℕ, ∑' p, Metric.ediam (U N ⟨n, p⟩) ^ ((m : ℝ) + (s : ℝ)))
            ≤ ∑' n : ℕ, (Metric.ediam (t N n) ^ (s : ℝ) + (η n : ℝ≥0∞)) :=
          _root_.tsum_le_tsum hterm
        _ = (∑' n : ℕ, Metric.ediam (t N n) ^ (s : ℝ)) + ∑' n : ℕ, (η n : ℝ≥0∞) := _root_.tsum_add
        _ ≤ (η₀ : ℝ≥0∞) / 2 + (η₀ : ℝ≥0∞) / 2 := add_le_add (ht_sum N).le hη_sum.le
        _ = (η₀ : ℝ≥0∞) := ENNReal.add_halves _
    _ = (η₀ : ℝ≥0∞) := liminf_const _

end MetricAndHausdorff

/-! ### Non-vacuity and sharpness witnesses over $\mathbb{F}_2$ -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness in dimension $2$ over $\mathbb{F}_2$:
- `Fin 2 → InftyField (ZMod 2)` is a `ProperSpace` whose closed unit ball has Hausdorff
  dimension $2$, and the closed ball of radius $2^1$ has diameter $2$;
- `{p : (ZMod 2)[X] | ‖algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p‖ ≤ 2^1}` has cardinality
  $4$;
- the hyperplane `{v : Fin 2 → InftyField (ZMod 2) | ∑ i, v i = 0}` has Hausdorff dimension $1$,
  whereas the degenerate locus with zero linear coefficients and constant term $1$ is empty;
- equal-norm vectors in `Fin 2 → InftyField (ZMod 2)` can experience strict ultrametric norm drop,
  and unit balls centered at $0$ and $(T, 0)$ contain no points within distance $1$. -/
theorem witness_ultrametricBall_zmod2 :
    ProperSpace (Fin 2 → InftyField (ZMod 2)) ∧
    Nat.card {p : (ZMod 2)[X] |
      ‖algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p‖ ≤ (Nat.card (ZMod 2) : ℝ) ^ 1} = 4 ∧
    Metric.diam (Metric.closedBall (0 : Fin 2 → InftyField (ZMod 2))
      ((Nat.card (ZMod 2) : ℝ) ^ (1 : ℤ))) = 2 ∧
    dimH (Metric.closedBall (0 : Fin 2 → InftyField (ZMod 2)) 1) = 2 ∧
    dimH {v : Fin 2 → InftyField (ZMod 2) | ∑ i : Fin 2, (1 : InftyField (ZMod 2)) * v i = 0} =
      (1 : ℕ) ∧
    (∃ x y : Fin 2 → InftyField (ZMod 2), ‖x‖ = ‖y‖ ∧ ‖x + y‖ < max ‖x‖ ‖y‖) ∧
    (¬ ∃ x ∈ Metric.closedBall (0 : Fin 2 → InftyField (ZMod 2)) 1,
      ∃ y ∈ Metric.closedBall
        (Pi.single 0 (algebraMap (RatFunc (ZMod 2)) (InftyField (ZMod 2)) RatFunc.X) :
          Fin 2 → InftyField (ZMod 2)) 1,
      dist x y ≤ 1) ∧
    {v : Fin 2 → InftyField (ZMod 2) | ∑ i : Fin 2, (0 : InftyField (ZMod 2)) * v i = 1} = ∅ := by
  have hcard2 : (Nat.card (ZMod 2) : ℝ) = 2 := by simp
  have hc_ne : (fun _ : Fin 2 ↦ (1 : InftyField (ZMod 2))) ≠ 0 := by
    intro h0; exact one_ne_zero (congrFun h0 0)
  have hdiam : Metric.diam (Metric.closedBall (0 : Fin 2 → InftyField (ZMod 2))
      ((Nat.card (ZMod 2) : ℝ) ^ (1 : ℤ))) = 2 := by
    rw [diam_closedBall_zpow, zpow_one, hcard2]
  have hpoly : Nat.card {p : (ZMod 2)[X] |
      ‖algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p‖ ≤ (Nat.card (ZMod 2) : ℝ) ^ 1} = 4 := by
    rw [card_poly_norm_le]; simp
  refine ⟨inferInstance, hpoly, hdiam, dimH_closedBall_pi_eq 2,
    dimH_affine_hyperplane_eq (by omega) hc_ne 0, ?_, ?_, ?_⟩
  · refine ⟨Pi.single 0 1, Pi.single 0 1, rfl, ?_⟩
    have hsum : (Pi.single 0 (1 : InftyField (ZMod 2)) : Fin 2 → InftyField (ZMod 2)) +
        Pi.single 0 1 = 0 := by
      ext i; fin_cases i <;> simp [CharTwo.add_self_eq_zero]
    rw [hsum, norm_zero, Pi.norm_single, norm_one, max_self]
    exact zero_lt_one
  · rw [exists_mem_closedBall_dist_le_iff _ _ zero_le_one zero_le_one zero_le_one,
      dist_zero_left, Pi.norm_single, norm_elemT, hcard2]
    norm_num
  · ext v
    simp

end Witnesses

end RatFunc.InftyField
