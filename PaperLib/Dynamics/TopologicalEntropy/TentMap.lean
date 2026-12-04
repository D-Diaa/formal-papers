module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bowen--Dinaburg Metric Entropy, Lipschitz Bounds, and the Tent Map

We develop the metric Bowen--Dinaburg separated-set formulation of topological entropy on
pseudometric spaces (connecting directly to Mathlib's `Dynamics.coverEntropy` and
`Dynamics.netEntropyEntourage`), establish vanishing of topological entropy for non-expansive
(`1`-Lipschitz) and idempotent transformations on totally bounded sets, prove the general Lipschitz
upper bound `coverEntropy T [a, b] ≤ log L` on compact real intervals, and prove that the standard
tent map `T(x) = min(2x, 2(1 - x))` on `[0, 1]` has exact topological entropy `log 2`.

## Main definitions

* `PaperLib.Dynamics.bowenDist`: the `n`-step Bowen dynamical pseudometric
  `max_{0 ≤ i < n} dist (T^[i] x) (T^[i] y)` (taking value `0` for `n = 0`).
* `PaperLib.Dynamics.metricEntourage`: the metric entourage `{(x, y) | dist x y < ε}`.
* `PaperLib.Dynamics.tentMap`: the standard tent map `x ↦ 2x` for `x ≤ 1 / 2` and `2(1 - x)` for
  `x > 1 / 2`.

## Main results

* `PaperLib.Dynamics.pairwise_le_bowenDist_of_isDynNetIn` and
  `PaperLib.Dynamics.isDynNetIn_metricEntourage_of_pairwise`: quantitative equivalence between
  `(n, metricEntourage X ε)`-dynamical nets and Bowen--Dinaburg `(n, ε)`-separated subsets.
* `PaperLib.Dynamics.coverEntropy_eq_iSup_metric_netEntropy` and
  `PaperLib.Dynamics.tendsto_metric_netEntropy_coverEntropy`: `Dynamics.coverEntropy T F` equals
  both `⨆ ε > 0, netEntropyEntourage T F (metricEntourage X ε)` and
  `lim_{ε → 0⁺} netEntropyEntourage T F (metricEntourage X ε)`.
* `PaperLib.Dynamics.coverEntropy_eq_zero_of_lipschitzOnWith_one` and
  `PaperLib.Dynamics.coverEntropy_eq_zero_of_idempotent`: non-expansive maps and uniformly
  continuous idempotent maps on nonempty totally bounded invariant sets have zero topological
  entropy.
* `PaperLib.Dynamics.coverEntropy_Icc_le_log_of_lipschitzOnWith`: an `L`-Lipschitz (`1 ≤ L`)
  self-map of `[a, b]` (`a ≤ b`) has topological entropy at most `Real.log L`.
* `PaperLib.Dynamics.coverEntropy_tentMap_Icc` and
  `PaperLib.Dynamics.coverEntropy_tentMap_Icc_pos`: the standard tent map on `[0, 1]` has exact
  topological entropy `Real.log 2 > 0`.

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc.
  153 (1971), 401–414, doi:10.1090/S0002-9947-1971-0274707-X.
* E. I. Dinaburg, *The relation between topological entropy and metric entropy*, Soviet Math.
  Dokl. 11 (1970), 13–16.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, New York, 1982 (reprinted 2000), Chapter 7, ISBN 978-0-387-95152-2.
* M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press, 2002,
  §2.5, ISBN 978-0-521-80841-5.

## Tags

topological entropy, Bowen metric, separated sets, Lipschitz map, tent map
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology
open scoped ENNReal NNReal Uniformity

/-- The open metric entourage `{(x, y) : X × X | dist x y < ε}` of radius `ε : ℝ`. -/
def metricEntourage (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : SetRel X X :=
  {p : X × X | dist p.1 p.2 < ε}

section BowenMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The `n`-step Bowen dynamical distance `max_{0 ≤ i < n} dist (T^[i] x) (T^[i] y)` on a
pseudometric space `X`, equal to `0` when `n = 0`. -/
noncomputable def bowenDist (T : X → X) (n : ℕ) (x y : X) : ℝ :=
  (((Finset.range n).sup fun i ↦ nndist (T^[i] x) (T^[i] y) : ℝ≥0) : ℝ)

/-- The `0`-step Bowen distance vanishes identically. -/
@[simp]
theorem bowenDist_zero (T : X → X) (x y : X) : bowenDist T 0 x y = 0 := by
  simp [bowenDist]

/-- The Bowen distance is always nonnegative. -/
theorem bowenDist_nonneg (T : X → X) (n : ℕ) (x y : X) : 0 ≤ bowenDist T n x y :=
  NNReal.coe_nonneg _

/-- The Bowen distance vanishes on the diagonal. -/
@[simp]
theorem bowenDist_self (T : X → X) (n : ℕ) (x : X) : bowenDist T n x x = 0 := by
  simp [bowenDist]

/-- The Bowen distance is symmetric. -/
theorem bowenDist_comm (T : X → X) (n : ℕ) (x y : X) :
    bowenDist T n x y = bowenDist T n y x := by
  simp only [bowenDist, nndist_comm]

/-- The Bowen distance satisfies the triangle inequality. -/
theorem bowenDist_triangle (T : X → X) (n : ℕ) (x y z : X) :
    bowenDist T n x z ≤ bowenDist T n x y + bowenDist T n y z := by
  have h : ((Finset.range n).sup fun i ↦ nndist (T^[i] x) (T^[i] z)) ≤
      ((Finset.range n).sup fun i ↦ nndist (T^[i] x) (T^[i] y)) +
        ((Finset.range n).sup fun i ↦ nndist (T^[i] y) (T^[i] z)) :=
    Finset.sup_le fun i hi ↦
      (nndist_triangle (T^[i] x) (T^[i] y) (T^[i] z)).trans
        (add_le_add (Finset.le_sup (f := fun j ↦ nndist (T^[j] x) (T^[j] y)) hi)
          (Finset.le_sup (f := fun j ↦ nndist (T^[j] y) (T^[j] z)) hi))
  simp only [bowenDist]
  rw [← NNReal.coe_add]
  exact NNReal.coe_le_coe.mpr h

/-- For positive `n`, `bowenDist T n x y < ε` iff `dist (T^[i] x) (T^[i] y) < ε` for all
`i < n`. -/
theorem bowenDist_lt_iff {T : X → X} {n : ℕ} (hn : 0 < n) {x y : X} {ε : ℝ} :
    bowenDist T n x y < ε ↔ ∀ i < n, dist (T^[i] x) (T^[i] y) < ε := by
  constructor
  · intro h i hi
    refine lt_of_le_of_lt ?_ h
    have hsup : nndist (T^[i] x) (T^[i] y) ≤
        (Finset.range n).sup fun j ↦ nndist (T^[j] x) (T^[j] y) :=
      Finset.le_sup (f := fun j ↦ nndist (T^[j] x) (T^[j] y)) (Finset.mem_range.mpr hi)
    exact_mod_cast hsup
  · intro h
    have hε : 0 < ε := lt_of_le_of_lt dist_nonneg (h 0 hn)
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range n)
      (Finset.nonempty_range_iff.mpr hn.ne') (fun j ↦ nndist (T^[j] x) (T^[j] y))
    rw [bowenDist, hmax, coe_nndist]
    exact h k (Finset.mem_range.mp hk)

/-- For positive `n`, `ε ≤ bowenDist T n x y` iff there exists `i < n` with
`ε ≤ dist (T^[i] x) (T^[i] y)`. -/
theorem le_bowenDist_iff {T : X → X} {n : ℕ} (hn : 0 < n) {x y : X} {ε : ℝ} :
    ε ≤ bowenDist T n x y ↔ ∃ i < n, ε ≤ dist (T^[i] x) (T^[i] y) := by
  rw [← not_lt, bowenDist_lt_iff hn]
  push Not
  rfl

/-- Membership in `metricEntourage X ε` means `dist x y < ε`. -/
@[simp]
theorem mem_metricEntourage_iff {ε : ℝ} {x y : X} :
    (x, y) ∈ metricEntourage X ε ↔ dist x y < ε :=
  Iff.rfl

/-- For `ε > 0`, `metricEntourage X ε` belongs to the uniformity `𝓤 X`. -/
theorem metricEntourage_mem_uniformity {ε : ℝ} (hε : 0 < ε) :
    metricEntourage X ε ∈ 𝓤 X :=
  Metric.dist_mem_uniformity hε

/-- `metricEntourage X ε` is symmetric. -/
theorem metricEntourage_isSymm (ε : ℝ) : (metricEntourage X ε).IsSymm :=
  ⟨fun {_ _} h ↦ by simpa only [mem_metricEntourage_iff, dist_comm] using h⟩

/-- `metricEntourage X ε` is monotone in `ε`. -/
@[gcongr]
theorem metricEntourage_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    metricEntourage X ε₁ ⊆ metricEntourage X ε₂ :=
  fun _ hp ↦ lt_of_lt_of_le hp h

/-- For positive `n`, the dynamical entourage of `metricEntourage X ε` is the strict `ε`-sublevel
of the Bowen metric `bowenDist T n`. -/
theorem mem_dynEntourage_metricEntourage_iff {T : X → X} {n : ℕ} (hn : 0 < n) {ε : ℝ} {x y : X} :
    (x, y) ∈ _root_.Dynamics.dynEntourage T (metricEntourage X ε) n ↔ bowenDist T n x y < ε := by
  rw [_root_.Dynamics.mem_dynEntourage, bowenDist_lt_iff hn]
  rfl

/-- For positive `n`, every `(n, metricEntourage X ε)`-dynamical net in `F` is `(n, ε)`-separated
in the Bowen metric `bowenDist T n`. -/
theorem pairwise_le_bowenDist_of_isDynNetIn {T : X → X} {F : Set X} {n : ℕ} (hn : 0 < n) {ε : ℝ}
    {s : Set X} (hs : _root_.Dynamics.IsDynNetIn T F (metricEntourage X ε) n s) :
    s ⊆ F ∧ s.Pairwise fun x y ↦ ε ≤ bowenDist T n x y := by
  refine ⟨hs.1, fun x hx y hy hxy ↦ ?_⟩
  by_contra hlt
  have hlt' : bowenDist T n x y < ε := not_le.mp hlt
  have hε : 0 < ε := lt_of_le_of_lt (bowenDist_nonneg T n x y) hlt'
  have hxx : x ∈ (_root_.Dynamics.dynEntourage T (metricEntourage X ε) n).inv.ball x := by
    rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage_metricEntourage_iff hn, bowenDist_self]
    exact hε
  have hxy' : x ∈ (_root_.Dynamics.dynEntourage T (metricEntourage X ε) n).inv.ball y := by
    rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage_metricEntourage_iff hn, bowenDist_comm]
    exact hlt'
  exact Set.disjoint_left.mp (hs.2 hx hy hxy) hxx hxy'

/-- For positive `n`, every subset `s ⊆ F` whose distinct points satisfy
`2 * ε ≤ bowenDist T n x y` is an `(n, metricEntourage X ε)`-dynamical net in `F`. -/
theorem isDynNetIn_metricEntourage_of_pairwise {T : X → X} {F : Set X} {n : ℕ} (hn : 0 < n) {ε : ℝ}
    {s : Set X} (hsF : s ⊆ F) (hsep : s.Pairwise fun x y ↦ 2 * ε ≤ bowenDist T n x y) :
    _root_.Dynamics.IsDynNetIn T F (metricEntourage X ε) n s := by
  refine ⟨hsF, fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  rw [SetRel.mem_ball, SetRel.mem_inv, _root_.Dynamics.mem_dynEntourage] at hzx hzy
  obtain ⟨i, hi, hdist⟩ := (le_bowenDist_iff hn).mp (hsep hx hy hxy)
  have h1 : dist (T^[i] x) (T^[i] z) < ε := mem_metricEntourage_iff.mp (hzx i hi)
  have h2 : dist (T^[i] z) (T^[i] y) < ε := by
    rw [dist_comm]; exact mem_metricEntourage_iff.mp (hzy i hi)
  have htri : dist (T^[i] x) (T^[i] y) < 2 * ε := by
    calc dist (T^[i] x) (T^[i] y)
        ≤ dist (T^[i] x) (T^[i] z) + dist (T^[i] z) (T^[i] y) := dist_triangle _ _ _
      _ < ε + ε := add_lt_add h1 h2
      _ = 2 * ε := by ring
  linarith

/-- Bowen--Dinaburg metric supremum formula: topological entropy `Dynamics.coverEntropy T F` on a
pseudometric space equals the supremum over `ε > 0` of the `(n, ε)`-separated-set growth rate
`Dynamics.netEntropyEntourage T F (metricEntourage X ε)`. -/
theorem coverEntropy_eq_iSup_metric_netEntropy (T : X → X) (F : Set X) :
    _root_.Dynamics.coverEntropy T F =
      ⨆ (ε : ℝ) (_ : 0 < ε), _root_.Dynamics.netEntropyEntourage T F (metricEntourage X ε) :=
  _root_.Dynamics.coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist T F

/-- Metric cover supremum formula: `Dynamics.coverEntropy T F` equals the supremum over `ε > 0` of
`Dynamics.coverEntropyEntourage T F (metricEntourage X ε)`. -/
theorem coverEntropy_eq_iSup_metric_coverEntropy (T : X → X) (F : Set X) :
    _root_.Dynamics.coverEntropy T F =
      ⨆ (ε : ℝ) (_ : 0 < ε), _root_.Dynamics.coverEntropyEntourage T F (metricEntourage X ε) :=
  _root_.Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist T F

/-- Bowen--Dinaburg limit formula: as `ε → 0⁺`, the separated-set exponential growth rate
`Dynamics.netEntropyEntourage T F (metricEntourage X ε)` converges in `EReal` to the topological
entropy `Dynamics.coverEntropy T F`. -/
theorem tendsto_metric_netEntropy_coverEntropy (T : X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ _root_.Dynamics.netEntropyEntourage T F (metricEntourage X ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (_root_.Dynamics.coverEntropy T F)) := by
  let g : Set.Ioi (0 : ℝ) → EReal :=
    fun ε ↦ _root_.Dynamics.netEntropyEntourage T F (metricEntourage X ε.1)
  have hanti : Antitone g := fun a b hab ↦
    _root_.Dynamics.netEntropyEntourage_antitone T F (metricEntourage_mono hab)
  have hsup : ⨆ ε : Set.Ioi (0 : ℝ), g ε = _root_.Dynamics.coverEntropy T F := by
    rw [coverEntropy_eq_iSup_metric_netEntropy]
    exact iSup_subtype
  have htend : Tendsto g atBot (𝓝 (_root_.Dynamics.coverEntropy T F)) :=
    hsup ▸ tendsto_atBot_iSup hanti
  intro S hS
  obtain ⟨a, ha⟩ := Filter.mem_atBot_sets.mp (htend hS)
  rw [Filter.mem_map, mem_nhdsWithin]
  refine ⟨Metric.ball 0 a.1, Metric.isOpen_ball, Metric.mem_ball_self a.2,
    fun ε ⟨hball, hpos⟩ ↦ ha ⟨ε, hpos⟩ ?_⟩
  have hlt : |ε| < a.1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hball
  exact (abs_of_pos hpos ▸ hlt).le

end BowenMetric

section ZeroEntropy

variable {X : Type*} [PseudoMetricSpace X]

omit [PseudoMetricSpace X] in
/-- Helper bounding `coverEntropyEntourage` to zero whenever a uniform finite cover works at all
time horizons `n ≥ N`. -/
private lemma coverEntropyEntourage_eq_zero_of_eventually_finite_cover {T : X → X} {F : Set X}
    (hne : F.Nonempty) {U : SetRel X X} {N : ℕ} {s : Finset X}
    (hs : ∀ n : ℕ, N ≤ n → _root_.Dynamics.IsDynCoverOf T F U n s) :
    _root_.Dynamics.coverEntropyEntourage T F U = 0 := by
  refine le_antisymm ?_ (_root_.Dynamics.coverEntropyEntourage_nonneg T hne U)
  obtain ⟨x₀, hx₀⟩ := hne
  let k : ℕ := max s.card 1
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by positivity
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hle : ∀ᶠ n : ℕ in atTop,
      (_root_.Dynamics.coverMincard T F U n).toENNReal ≤ (k : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcard : _root_.Dynamics.coverMincard T F U n ≤ s.card := (hs n hn).coverMincard_le_card
    have hcard' : _root_.Dynamics.coverMincard T F U n ≤ (k : ℕ∞) :=
      hcard.trans (by exact_mod_cast le_max_left s.card 1)
    exact_mod_cast hcard'
  calc _root_.Dynamics.coverEntropyEntourage T F U
      ≤ ExpGrowth.expGrowthSup (fun _ : ℕ ↦ (k : ℝ≥0∞)) :=
        ExpGrowth.expGrowthSup_eventually_monotone hle
    _ = 0 := ExpGrowth.expGrowthSup_const hk0 hktop

/-- Every non-expansive (`1`-Lipschitz) transformation on a nonempty totally bounded forward-
invariant set has topological entropy `0`. -/
theorem coverEntropy_eq_zero_of_lipschitzOnWith_one {T : X → X} {F : Set X}
    (hF : TotallyBounded F) (hne : F.Nonempty) (hinv : MapsTo T F F)
    (hL : LipschitzOnWith 1 T F) : _root_.Dynamics.coverEntropy T F = 0 := by
  classical
  refine le_antisymm ?_ (_root_.Dynamics.coverEntropy_nonneg T hne)
  rw [coverEntropy_eq_iSup_metric_coverEntropy]
  refine iSup₂_le fun ε hε ↦ le_of_eq ?_
  obtain ⟨t, htsub, htfin, htcover⟩ := Metric.finite_approx_of_totallyBounded hF ε hε
  refine coverEntropyEntourage_eq_zero_of_eventually_finite_cover hne (N := 0) (s := htfin.toFinset)
    fun n _ x hxF ↦ ?_
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (htcover hxF)
  refine ⟨z, Finset.mem_coe.mpr (htfin.mem_toFinset.mpr hzt), ?_⟩
  rw [_root_.Dynamics.mem_dynEntourage]
  intro i _
  rw [mem_metricEntourage_iff]
  have hiter : ∀ j : ℕ, dist (T^[j] x) (T^[j] z) ≤ dist x z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine le_trans ?_ ih
      simpa using hL.dist_le_mul (T^[j] x) (hinv.iterate j hxF)
        (T^[j] z) (hinv.iterate j (htsub hzt))
  exact lt_of_le_of_lt (hiter i) (Metric.mem_ball.mp hxz)

/-- The identity map on any nonempty totally bounded subset of a pseudometric space has
topological entropy `0`. -/
theorem coverEntropy_id_eq_zero {F : Set X} (hF : TotallyBounded F) (hne : F.Nonempty) :
    _root_.Dynamics.coverEntropy (id : X → X) F = 0 :=
  coverEntropy_eq_zero_of_lipschitzOnWith_one hF hne (mapsTo_id F) LipschitzWith.id.lipschitzOnWith

/-- Every isometry preserving a nonempty totally bounded subset of a pseudometric space has
topological entropy `0` on that subset. -/
theorem coverEntropy_eq_zero_of_isometry {T : X → X} {F : Set X} (hF : TotallyBounded F)
    (hne : F.Nonempty) (hinv : MapsTo T F F) (hT : Isometry T) :
    _root_.Dynamics.coverEntropy T F = 0 :=
  coverEntropy_eq_zero_of_lipschitzOnWith_one hF hne hinv hT.lipschitzWith.lipschitzOnWith

/-- Every uniformly continuous idempotent self-map (`T (T x) = T x` for `x ∈ F`) on a nonempty
totally bounded subset `F` has topological entropy `0`. -/
theorem coverEntropy_eq_zero_of_idempotent {T : X → X} {F : Set X} (hF : TotallyBounded F)
    (hne : F.Nonempty) (huc : UniformContinuousOn T F)
    (hidem : ∀ x ∈ F, T (T x) = T x) : _root_.Dynamics.coverEntropy T F = 0 := by
  classical
  refine le_antisymm ?_ (_root_.Dynamics.coverEntropy_nonneg T hne)
  rw [coverEntropy_eq_iSup_metric_coverEntropy]
  refine iSup₂_le fun ε hε ↦ le_of_eq ?_
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  obtain ⟨t, htsub, htfin, htcover⟩ := Metric.finite_approx_of_totallyBounded hF η hη
  have hiter_idem : ∀ x ∈ F, ∀ i : ℕ, 1 ≤ i → T^[i] x = T x := by
    intro x hx i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [Function.iterate_succ_apply', ih, hidem x hx]
  refine coverEntropyEntourage_eq_zero_of_eventually_finite_cover hne (N := 0) (s := htfin.toFinset)
    fun n _ x hxF ↦ ?_
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (htcover hxF)
  refine ⟨z, Finset.mem_coe.mpr (htfin.mem_toFinset.mpr hzt), ?_⟩
  have hxzd : dist x z < η := Metric.mem_ball.mp hxz
  rw [_root_.Dynamics.mem_dynEntourage]
  intro i _
  rw [mem_metricEntourage_iff]
  cases i with
  | zero => exact lt_of_lt_of_le hxzd (min_le_left ε δ)
  | succ k =>
    rw [hiter_idem x hxF (k + 1) (Nat.succ_pos k),
      hiter_idem z (htsub hzt) (k + 1) (Nat.succ_pos k)]
    exact hucδ x hxF z (htsub hzt) (lt_of_lt_of_le hxzd (min_le_right ε δ))

/-- On `[0, 1]`, the diagonal dynamical-net counts of the identity satisfy
`2 ^ k ≤ netMaxcard id [0, 1] (metricEntourage ℝ (1 / 2 ^ (k + 1))) k` for every `k ≥ 1`, even
though `coverEntropy id [0, 1] = 0`. -/
theorem two_pow_le_netMaxcard_id_Icc (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ k : ℕ∞) ≤
      _root_.Dynamics.netMaxcard (id : ℝ → ℝ) (Icc (0 : ℝ) 1)
        (metricEntourage ℝ ((1 : ℝ) / 2 ^ (k + 1))) k ∧
      _root_.Dynamics.coverEntropy (id : ℝ → ℝ) (Icc (0 : ℝ) 1) = 0 := by
  refine ⟨?_, coverEntropy_id_eq_zero isCompact_Icc.totallyBounded
    (nonempty_Icc.mpr zero_le_one)⟩
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) / 2 ^ k
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hinj : Function.Injective f := fun i j hij ↦ by
    have : (i : ℝ) = (j : ℝ) := (div_left_inj₀ h2k.ne').mp hij
    exact_mod_cast this
  let s : Finset ℝ := (Finset.range (2 ^ k)).image f
  have hcard : s.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hnet : _root_.Dynamics.IsDynNetIn (id : ℝ → ℝ) (Icc (0 : ℝ) 1)
      (metricEntourage ℝ ((1 : ℝ) / 2 ^ (k + 1))) k s := by
    refine isDynNetIn_metricEntourage_of_pairwise (Nat.pos_of_ne_zero (by omega)) ?_ ?_
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjlt : (j : ℝ) < 2 ^ k := by exact_mod_cast Finset.mem_range.mp hj
      exact ⟨by positivity, (div_le_one h2k).mpr hjlt.le⟩
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
      rw [le_bowenDist_iff (Nat.pos_of_ne_zero (by omega))]
      refine ⟨0, by omega, ?_⟩
      have h2eps : 2 * ((1 : ℝ) / 2 ^ (k + 1)) = (1 : ℝ) / 2 ^ k := by rw [pow_succ]; ring
      rw [h2eps]
      simp only [Function.iterate_zero, id_eq, Real.dist_eq, f, ← sub_div, abs_div,
        abs_of_pos h2k]
      gcongr
      have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr (by omega))
      exact_mod_cast h1
  have hcard_enat : ((s.card : ℕ) : ℕ∞) = (2 ^ k : ℕ∞) := by rw [hcard]; norm_cast
  exact hcard_enat ▸ hnet.card_le_netMaxcard

end ZeroEntropy

section LipschitzIntervalBound

/-- **Lipschitz upper bound on interval topological entropy**: for any real interval `[a, b]`
(`a ≤ b`), any constant `L ≥ 1`, and any `L`-Lipschitz self-map `T` of `[a, b]`, the topological
entropy satisfies `Dynamics.coverEntropy T [a, b] ≤ Real.log L`. -/
theorem coverEntropy_Icc_le_log_of_lipschitzOnWith {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hL1 : 1 ≤ L) {T : ℝ → ℝ} (hinv : MapsTo T (Icc a b) (Icc a b))
    (hLip : LipschitzOnWith L T (Icc a b)) :
    _root_.Dynamics.coverEntropy T (Icc a b) ≤ (Real.log (L : ℝ) : EReal) := by
  have hLR1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLRpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hLR1
  by_cases heq : a = b
  · subst heq
    have h0 : _root_.Dynamics.coverEntropy T (Icc a a) = 0 := by
      refine coverEntropy_eq_zero_of_lipschitzOnWith_one isCompact_Icc.totallyBounded
        ⟨a, left_mem_Icc.mpr le_rfl⟩ hinv ?_
      intro x hx y hy
      have hxa : x = a := le_antisymm (mem_Icc.mp hx).2 (mem_Icc.mp hx).1
      have hya : y = a := le_antisymm (mem_Icc.mp hy).2 (mem_Icc.mp hy).1
      simp [hxa, hya]
    rw [h0]
    exact_mod_cast Real.log_nonneg hLR1
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hba : 0 < b - a := sub_pos.mpr hlt
  rw [coverEntropy_eq_iSup_metric_coverEntropy]
  refine iSup₂_le fun ε hε ↦ ?_
  let C : ℕ := Nat.ceil ((b - a) / ε) + 2
  have hCpos : 0 < C := by positivity
  -- Construct a cover of `[a, b]` of size `M n ≤ C * ⌈L⌉ ^ n` via a uniform grid.
  have hcover_bound : ∀ n : ℕ,
      (_root_.Dynamics.coverMincard T (Icc a b) (metricEntourage ℝ ε) n).toENNReal ≤
        (C : ℝ≥0∞) * (ENNReal.ofReal (L : ℝ)) ^ n := by
    intro n
    let M : ℕ := Nat.ceil ((b - a) * (L : ℝ) ^ n / ε) + 1
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hstep : (b - a) * (L : ℝ) ^ n / (M : ℝ) < ε := by
      have hceil : (b - a) * (L : ℝ) ^ n / ε < (M : ℝ) := by
        have := Nat.le_ceil ((b - a) * (L : ℝ) ^ n / ε)
        have hcast : ((Nat.ceil ((b - a) * (L : ℝ) ^ n / ε) : ℕ) : ℝ) < (M : ℝ) := by
          exact_mod_cast Nat.lt_succ_self _
        linarith
      rw [div_lt_iff₀ hMpos]
      have := (div_lt_iff₀ hε).mp hceil
      linarith
    let s : Finset ℝ := (Finset.range M).image fun k : ℕ ↦ a + (b - a) * (k : ℝ) / (M : ℝ)
    have hcov : _root_.Dynamics.IsDynCoverOf T (Icc a b) (metricEntourage ℝ ε) n s := by
      intro x hx
      let k : ℕ := min (M - 1) (Nat.floor ((x - a) * (M : ℝ) / (b - a)))
      have hkM : k < M := lt_of_le_of_lt (min_le_left _ _) (by omega)
      let y : ℝ := a + (b - a) * (k : ℝ) / (M : ℝ)
      have hy_mem : y ∈ Icc a b := by
        have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM.le
        refine ⟨by linarith [div_nonneg (mul_nonneg hba.le (Nat.cast_nonneg k)) hMpos.le], ?_⟩
        have : (b - a) * (k : ℝ) / (M : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hMpos]
          nlinarith
        linarith
      have hxy : |x - y| ≤ (b - a) / (M : ℝ) := by
        have hxa : 0 ≤ (x - a) * (M : ℝ) / (b - a) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hMpos.le) hba.le
        have hfl_le : (Nat.floor ((x - a) * (M : ℝ) / (b - a)) : ℝ) ≤
            (x - a) * (M : ℝ) / (b - a) := Nat.floor_le hxa
        have hlt_fl : (x - a) * (M : ℝ) / (b - a) <
            (Nat.floor ((x - a) * (M : ℝ) / (b - a)) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hrat_le : (x - a) * (M : ℝ) / (b - a) ≤ (M : ℝ) := by
          rw [div_le_iff₀ hba]
          nlinarith [hx.2]
        have hk_le' : (k : ℝ) ≤ (x - a) * (M : ℝ) / (b - a) := by
          have : (k : ℝ) ≤ (Nat.floor ((x - a) * (M : ℝ) / (b - a)) : ℝ) := by
            exact_mod_cast min_le_right _ _
          exact this.trans hfl_le
        have hk_ge' : (x - a) * (M : ℝ) / (b - a) ≤ (k : ℝ) + 1 := by
          by_cases hcase : M - 1 ≤ Nat.floor ((x - a) * (M : ℝ) / (b - a))
          · have hk_eq : k = M - 1 := min_eq_left hcase
            have hk1 : (k : ℝ) + 1 = (M : ℝ) := by
              rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
              ring
            linarith
          · have hk_eq : k = Nat.floor ((x - a) * (M : ℝ) / (b - a)) :=
              min_eq_right (le_of_not_ge hcase)
            rw [hk_eq]
            exact hlt_fl.le
        have hsub1 : 0 ≤ x - y := by
          have : (b - a) * (k : ℝ) ≤ (x - a) * (M : ℝ) := by
            have := (le_div_iff₀ hba).mp hk_le'
            linarith
          have : (b - a) * (k : ℝ) / (M : ℝ) ≤ x - a := (div_le_iff₀ hMpos).mpr this
          dsimp only [y]; linarith
        have hsub2 : x - y ≤ (b - a) / (M : ℝ) := by
          have : (x - a) * (M : ℝ) ≤ (b - a) * ((k : ℝ) + 1) := by
            have := (div_le_iff₀ hba).mp hk_ge'
            linarith
          have : x - a ≤ (b - a) * ((k : ℝ) + 1) / (M : ℝ) := (le_div_iff₀ hMpos).mpr this
          have hsplit : (b - a) * ((k : ℝ) + 1) / (M : ℝ) =
              (b - a) * (k : ℝ) / (M : ℝ) + (b - a) / (M : ℝ) := by ring
          dsimp only [y]; linarith
        rw [abs_of_nonneg hsub1]
        exact hsub2
      refine ⟨y, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hkM)), ?_⟩
      rw [_root_.Dynamics.mem_dynEntourage]
      intro i hi
      rw [mem_metricEntourage_iff]
      have hiter : ∀ j : ℕ, dist (T^[j] x) (T^[j] y) ≤ (L : ℝ) ^ j * dist x y := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
          calc dist (T (T^[j] x)) (T (T^[j] y))
              ≤ (L : ℝ) * dist (T^[j] x) (T^[j] y) :=
                hLip.dist_le_mul _ (hinv.iterate j hx) _ (hinv.iterate j hy_mem)
            _ ≤ (L : ℝ) * ((L : ℝ) ^ j * dist x y) := mul_le_mul_of_nonneg_left ih hLRpos.le
            _ = (L : ℝ) * (L : ℝ) ^ j * dist x y := by ring
      have hpow : (L : ℝ) ^ i ≤ (L : ℝ) ^ n := pow_le_pow_right₀ hLR1 hi.le
      calc dist (T^[i] x) (T^[i] y)
          ≤ (L : ℝ) ^ i * dist x y := hiter i
        _ ≤ (L : ℝ) ^ n * ((b - a) / (M : ℝ)) := by
            rw [Real.dist_eq]
            exact mul_le_mul hpow hxy (abs_nonneg _) (by positivity)
        _ = (b - a) * (L : ℝ) ^ n / (M : ℝ) := by ring
        _ < ε := hstep
    have hcard_le : s.card ≤ M := Finset.card_image_le.trans (by simp)
    have hM_real : (M : ℝ) ≤ (C : ℝ) * (L : ℝ) ^ n := by
      have h1 : ((Nat.ceil ((b - a) * (L : ℝ) ^ n / ε) : ℕ) : ℝ) <
          (b - a) * (L : ℝ) ^ n / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (b - a) / ε ≤ (Nat.ceil ((b - a) / ε) : ℝ) := Nat.le_ceil _
      have h3 : (1 : ℝ) ≤ (L : ℝ) ^ n := one_le_pow₀ hLR1
      have hC_eq : (C : ℝ) = (Nat.ceil ((b - a) / ε) : ℝ) + 2 := by exact_mod_cast rfl
      have hM_eq : (M : ℝ) = (Nat.ceil ((b - a) * (L : ℝ) ^ n / ε) : ℝ) + 1 := by
        exact_mod_cast rfl
      have hmul : (b - a) * (L : ℝ) ^ n / ε ≤ (Nat.ceil ((b - a) / ε) : ℝ) * (L : ℝ) ^ n := by
        rw [show (b - a) * (L : ℝ) ^ n / ε = ((b - a) / ε) * (L : ℝ) ^ n by ring]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      nlinarith
    have hmin_le : (_root_.Dynamics.coverMincard T (Icc a b) (metricEntourage ℝ ε) n).toENNReal ≤
        (M : ℝ≥0∞) := by
      have hle : _root_.Dynamics.coverMincard T (Icc a b) (metricEntourage ℝ ε) n ≤ (M : ℕ∞) :=
        hcov.coverMincard_le_card.trans (Nat.cast_le.mpr hcard_le)
      exact_mod_cast hle
    refine hmin_le.trans ?_
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_natCast C,
      ← ENNReal.ofReal_pow hLRpos.le, ← ENNReal.ofReal_mul (Nat.cast_nonneg C)]
    exact ENNReal.ofReal_le_ofReal hM_real
  -- Take `expGrowthSup` of `(C : ℝ≥0∞) * (ofReal L) ^ n`.
  calc _root_.Dynamics.coverEntropyEntourage T (Icc a b) (metricEntourage ℝ ε)
      ≤ ExpGrowth.expGrowthSup (fun n : ℕ ↦ (ENNReal.ofReal (L : ℝ)) ^ n) :=
        ExpGrowth.expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C)
          (Eventually.of_forall hcover_bound)
    _ = ENNReal.log (ENNReal.ofReal (L : ℝ)) := ExpGrowth.expGrowthSup_pow
    _ = (Real.log (L : ℝ) : EReal) := ENNReal.log_ofReal_of_pos hLRpos

end LipschitzIntervalBound

section TentMap

/-- The standard *tent map* on `ℝ`, sending `x ↦ 2 * x` for `x ≤ 1 / 2` and `x ↦ 2 * (1 - x)` for
`x > 1 / 2`. -/
noncomputable def tentMap (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 2 * x else 2 * (1 - x)

/-- Evaluation of `tentMap` on `(-∞, 1 / 2]`. -/
theorem tentMap_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : tentMap x = 2 * x := by
  simp only [tentMap, hx, ↓reduceIte]

/-- Evaluation of `tentMap` on `(1 / 2, ∞)`. -/
theorem tentMap_of_half_lt {x : ℝ} (hx : 1 / 2 < x) : tentMap x = 2 * (1 - x) := by
  simp only [tentMap, not_le.mpr hx, ↓reduceIte]

/-- `tentMap` equals `min (2 * x) (2 * (1 - x))` everywhere on `ℝ`. -/
theorem tentMap_eq_min (x : ℝ) : tentMap x = min (2 * x) (2 * (1 - x)) := by
  by_cases hx : x ≤ 1 / 2
  · rw [tentMap_of_le_half hx, min_eq_left (by linarith)]
  · rw [tentMap_of_half_lt (lt_of_not_ge hx), min_eq_right (by linarith)]

/-- Value of `tentMap` at `0`. -/
@[simp]
theorem tentMap_zero : tentMap 0 = 0 := by
  rw [tentMap_of_le_half (by norm_num), mul_zero]

/-- Value of `tentMap` at the peak `2⁻¹`. -/
@[simp]
theorem tentMap_half : tentMap (2⁻¹) = 1 := by
  rw [tentMap_of_le_half (by norm_num)]; norm_num

/-- Value of `tentMap` at `1`. -/
@[simp]
theorem tentMap_one : tentMap 1 = 0 := by
  rw [tentMap_of_half_lt (by norm_num)]; norm_num

/-- Symmetry of `tentMap` about `1 / 2`: `tentMap (1 - x) = tentMap x`. -/
@[simp]
theorem tentMap_one_sub (x : ℝ) : tentMap (1 - x) = tentMap x := by
  simp only [tentMap_eq_min, sub_sub_cancel, min_comm]

/-- The standard tent map is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_tentMap : Continuous tentMap := by
  have heq : tentMap = fun x ↦ min (2 * x) (2 * (1 - x)) := funext tentMap_eq_min
  rw [heq]
  fun_prop

/-- The standard tent map is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tentMap : LipschitzWith 2 tentMap := by
  have h1 : LipschitzWith 2 (fun x : ℝ ↦ 2 * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Real.dist_eq, NNReal.coe_ofNat]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : LipschitzWith 2 (fun x : ℝ ↦ 2 * (1 - x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Real.dist_eq, NNReal.coe_ofNat]
      rw [show 2 * (1 - x) - 2 * (1 - y) = -(2 * (x - y)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have heq : (fun x : ℝ ↦ min (2 * x) (2 * (1 - x))) = tentMap := (funext tentMap_eq_min).symm
  have hmax : max (2 : ℝ≥0) 2 = 2 := max_self 2
  simpa only [heq, hmax] using h1.min h2

/-- The standard tent map preserves the closed unit interval `[0, 1]`. -/
theorem mapsTo_tentMap_Icc : MapsTo tentMap (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases h : x ≤ 1 / 2
  · rw [tentMap_of_le_half h]
    exact ⟨by linarith [hx.1], by linarith⟩
  · rw [tentMap_of_half_lt (lt_of_not_ge h)]
    exact ⟨by linarith [hx.2], by linarith⟩

/-- Values of `tentMap^[n]` at the precision-`n` dyadic grid points `k / 2 ^ n` (`k ≤ 2 ^ n`):
even numerators map to `0` and odd numerators map to `1`. -/
theorem tentMap_iterate_dyadic (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    tentMap^[n] ((k : ℝ) / 2 ^ n) = if k % 2 = 0 then 0 else 1 := by
  induction n generalizing k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hle : k ≤ 2 ^ n
    · have hhalf : (k : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 := by
        have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hle
        rw [pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [tentMap_of_le_half hhalf,
        show 2 * ((k : ℝ) / 2 ^ (n + 1)) = (k : ℝ) / 2 ^ n by rw [pow_succ]; ring]
      exact ih hle
    · have hgt : 2 ^ n < k := lt_of_not_ge hle
      have hhalf : 1 / 2 < (k : ℝ) / 2 ^ (n + 1) := by
        have hk' : (2 ^ n : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        rw [pow_succ, div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      let k' : ℕ := 2 ^ (n + 1) - k
      have hk'_le : k' ≤ 2 ^ n := by dsimp only [k']; rw [pow_succ] at hk ⊢; omega
      have hval : 2 * (1 - (k : ℝ) / 2 ^ (n + 1)) = (k' : ℝ) / 2 ^ n := by
        have hcast : (k' : ℝ) = 2 ^ (n + 1) - (k : ℝ) := by
          rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
        rw [hcast, pow_succ]
        field_simp
      have hpar : k' % 2 = k % 2 := by
        have heven : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (Nat.succ_ne_zero n)
        obtain ⟨t, ht⟩ := heven
        omega
      rw [tentMap_of_half_lt hhalf, hval, ih hk'_le, hpar]

/-- For every `n : ℕ` and `k < 2 ^ n`, `tentMap^[n]` maps the dyadic subinterval
`[k / 2 ^ n, (k + 1) / 2 ^ n]` onto `[0, 1]`. -/
theorem Icc_subset_image_tentMap_iterate_dyadic (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    Icc (0 : ℝ) 1 ⊆ tentMap^[n] '' Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
  have hle : (k : ℝ) / 2 ^ n ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ n := by gcongr; exact_mod_cast k.le_succ
  have hcont : ContinuousOn (tentMap^[n]) (Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n)) :=
    (continuous_tentMap.iterate n).continuousOn
  have hev1 := tentMap_iterate_dyadic n hk.le
  have hev2 := tentMap_iterate_dyadic n (Nat.succ_le_of_lt hk)
  by_cases hp : k % 2 = 0
  · have hp' : (k + 1) % 2 ≠ 0 := by omega
    simp only [hp, ↓reduceIte] at hev1
    simp only [hp', ↓reduceIte] at hev2
    simpa only [hev1, hev2] using intermediate_value_Icc hle hcont
  · have hp' : (k + 1) % 2 = 0 := by omega
    simp only [hp, ↓reduceIte] at hev1
    simp only [hp', ↓reduceIte] at hev2
    simpa only [hev1, hev2] using intermediate_value_Icc' hle hcont

/-- Every finite itinerary of even dyadic subintervals `[2r / 2^m, (2r + 1) / 2^m]` (`r < 2^(m-1)`)
is realized by an orbit of `tentMap^[m]` in `[0, 1]`. -/
private lemma exists_orbit_tentMap_even_dyadic {m : ℕ} (hm : 1 ≤ m) (q : ℕ)
    (w : Fin q → Fin (2 ^ (m - 1))) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∀ j : Fin q,
      tentMap^[m * j.1] x ∈
        Icc ((2 * (w j).1 : ℝ) / 2 ^ m) ((2 * (w j).1 + 1 : ℝ) / 2 ^ m) := by
  have hJ_sub : ∀ r : Fin (2 ^ (m - 1)),
      Icc ((2 * r.1 : ℝ) / 2 ^ m) ((2 * r.1 + 1 : ℝ) / 2 ^ m) ⊆ Icc (0 : ℝ) 1 := by
    intro r y hy
    have hlt : 2 * r.1 + 1 ≤ 2 ^ m := by
      have hr := r.2
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      omega
    have hlt' : (2 * r.1 + 1 : ℝ) ≤ 2 ^ m := by exact_mod_cast hlt
    exact ⟨le_trans (by positivity) hy.1, hy.2.trans ((div_le_one (by positivity)).mpr hlt')⟩
  induction q with
  | zero => exact ⟨0, left_mem_Icc.mpr zero_le_one, fun j ↦ Fin.elim0 j⟩
  | succ q ih =>
    obtain ⟨y, hy01, hy⟩ := ih (fun j ↦ w j.succ)
    have hklt : 2 * (w 0).1 < 2 ^ m := by
      have hr := (w 0).2
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      omega
    have hsurj := Icc_subset_image_tentMap_iterate_dyadic m hklt hy01
    obtain ⟨x, hxJ, hxy⟩ := hsurj
    have hxJ' : x ∈ Icc ((2 * (w 0).1 : ℝ) / 2 ^ m) ((2 * (w 0).1 + 1 : ℝ) / 2 ^ m) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hxJ
    refine ⟨x, hJ_sub (w 0) hxJ', fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa using hxJ'
    · have hmul : m * j'.succ.1 = m * j'.1 + m := by simp [Fin.val_succ, mul_add]
      rw [hmul, Function.iterate_add_apply, hxy]
      exact hy j'

/-- **Exact topological entropy of the standard tent map**: the topological entropy of `tentMap` on
`[0, 1]` equals `Real.log 2`. -/
theorem coverEntropy_tentMap_Icc :
    _root_.Dynamics.coverEntropy tentMap (Icc (0 : ℝ) 1) = (Real.log 2 : EReal) := by
  refine le_antisymm ?_ ?_
  -- Upper bound from the 2-Lipschitz theorem on `[0, 1]`.
  · simpa using coverEntropy_Icc_le_log_of_lipschitzOnWith (zero_le_one' ℝ)
      (by norm_num : (1 : ℝ≥0) ≤ 2) mapsTo_tentMap_Icc lipschitzWith_tentMap.lipschitzOnWith
  -- Lower bound `((m - 1) / m) * log 2` for every `m ≥ 2` by separated itinerary coding.
  · have hlower : ∀ m : ℕ, 2 ≤ m →
        (((m - 1 : ℝ) / (m : ℝ)) * Real.log 2 : EReal) ≤
          _root_.Dynamics.coverEntropy tentMap (Icc (0 : ℝ) 1) := by
      intro m hm
      have hm1 : 1 ≤ m := by omega
      have hm0 : m ≠ 0 := by omega
      let ε : ℝ := (1 : ℝ) / 2 ^ (m + 1)
      have hε : 0 < ε := by positivity
      have h2ε : 2 * ε = (1 : ℝ) / 2 ^ m := by dsimp only [ε]; rw [pow_succ]; ring
      -- Step 1: Lower-bound `netMaxcard` at times `m * q` (`q ≥ 1`) by `2 ^ ((m - 1) * q)`.
      have hnet_card : ∀ q : ℕ, 1 ≤ q →
          ((2 : ℝ≥0∞) ^ ((m - 1) * q)) ≤
            (_root_.Dynamics.netMaxcard tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε)
              (m * q)).toENNReal := by
        intro q hq
        classical
        choose f hf01 hforb using exists_orbit_tentMap_even_dyadic hm1 q
        have hsep : ∀ w₁ w₂ : Fin q → Fin (2 ^ (m - 1)), w₁ ≠ w₂ →
            2 * ε ≤ bowenDist tentMap (m * q) (f w₁) (f w₂) := by
          intro w₁ w₂ hne
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
          have hjv : (w₁ j).1 ≠ (w₂ j).1 := Fin.val_ne_of_ne hj
          rw [le_bowenDist_iff (Nat.mul_pos (by omega) (by omega))]
          refine ⟨m * j.1, Nat.mul_lt_mul_of_pos_left j.2 (by omega), ?_⟩
          have h1 := hforb w₁ j
          have h2 := hforb w₂ j
          rw [Real.dist_eq]
          rcases lt_or_gt_of_ne hjv with hlt | hgt
          · have hgap : (2 * (w₁ j).1 + 1 : ℝ) + 1 ≤ (2 * (w₂ j).1 : ℝ) := by
              exact_mod_cast (by omega : 2 * (w₁ j).1 + 1 + 1 ≤ 2 * (w₂ j).1)
            have hdiff : 2 * ε ≤ tentMap^[m * j.1] (f w₂) - tentMap^[m * j.1] (f w₁) := by
              have hle1 := h1.2
              have hle2 := h2.1
              have : (2 * (w₁ j).1 + 1 : ℝ) / 2 ^ m + 1 / 2 ^ m ≤ (2 * (w₂ j).1 : ℝ) / 2 ^ m := by
                rw [← add_div]; gcongr
              linarith [h2ε]
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            exact hdiff
          · have hgap : (2 * (w₂ j).1 + 1 : ℝ) + 1 ≤ (2 * (w₁ j).1 : ℝ) := by
              exact_mod_cast (by omega : 2 * (w₂ j).1 + 1 + 1 ≤ 2 * (w₁ j).1)
            have hdiff : 2 * ε ≤ tentMap^[m * j.1] (f w₁) - tentMap^[m * j.1] (f w₂) := by
              have hle1 := h1.1
              have hle2 := h2.2
              have : (2 * (w₂ j).1 + 1 : ℝ) / 2 ^ m + 1 / 2 ^ m ≤ (2 * (w₁ j).1 : ℝ) / 2 ^ m := by
                rw [← add_div]; gcongr
              linarith [h2ε]
            rw [abs_of_nonneg (by linarith)]
            exact hdiff
        have hinj : Function.Injective f := by
          intro w₁ w₂ heq
          by_contra hne
          have := hsep w₁ w₂ hne
          rw [heq, bowenDist_self] at this
          linarith
        let s : Finset ℝ := Finset.univ.image f
        have hscard : s.card = 2 ^ ((m - 1) * q) := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, ← pow_mul]
        have hdyn : _root_.Dynamics.IsDynNetIn tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε)
            (m * q) s := by
          refine isDynNetIn_metricEntourage_of_pairwise (Nat.mul_pos (by omega) (by omega))
            (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
          · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
            exact hf01 w
          · obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            exact hsep w₁ w₂ (fun h ↦ hxy (h ▸ rfl))
        have hle_enat : (2 ^ ((m - 1) * q) : ℕ∞) ≤
            _root_.Dynamics.netMaxcard tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε) (m * q) := by
          have hsc : ((s.card : ℕ) : ℕ∞) = (2 ^ ((m - 1) * q) : ℕ∞) := by rw [hscard]; norm_cast
          exact hsc ▸ hdyn.card_le_netMaxcard
        have hcast : ((2 ^ ((m - 1) * q) : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ ((m - 1) * q) := by
          norm_cast
        rw [← hcast]
        exact_mod_cast hle_enat
      -- Step 2: Take exponential growth rate along `q ↦ m * q`.
      have hmono : Monotone fun n : ℕ ↦
          (_root_.Dynamics.netMaxcard tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε) n).toENNReal :=
        fun _ _ h ↦ ENat.toENNReal_mono (_root_.Dynamics.netMaxcard_monotone_time _ _ _ h)
      have hscale := hmono.expGrowthSup_comp_mul hm0
      have hsubseq : (((m - 1 : ℕ) : ℝ) * Real.log 2 : EReal) ≤
          ExpGrowth.expGrowthSup (fun q : ℕ ↦
            (_root_.Dynamics.netMaxcard tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε)
              (m * q)).toENNReal) := by
        have hev : ∀ᶠ q : ℕ in atTop,
            ((2 : ℝ≥0∞) ^ (m - 1)) ^ q ≤
              (_root_.Dynamics.netMaxcard tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε)
                (m * q)).toENNReal := by
          filter_upwards [eventually_ge_atTop 1] with q hq
          rw [← pow_mul]
          exact hnet_card q hq
        calc (((m - 1 : ℕ) : ℝ) * Real.log 2 : EReal)
            = (Real.log ((2 : ℝ) ^ (m - 1)) : EReal) :=
              congrArg (fun r : ℝ ↦ (r : EReal)) (Real.log_pow 2 (m - 1)).symm
          _ = ENNReal.log (ENNReal.ofReal ((2 : ℝ) ^ (m - 1))) :=
              (ENNReal.log_ofReal_of_pos (by positivity)).symm
          _ = ENNReal.log ((2 : ℝ≥0∞) ^ (m - 1)) := by
              rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          _ = ExpGrowth.expGrowthSup (fun q : ℕ ↦ ((2 : ℝ≥0∞) ^ (m - 1)) ^ q) :=
              ExpGrowth.expGrowthSup_pow.symm
          _ ≤ _ := ExpGrowth.expGrowthSup_eventually_monotone hev
      rw [hscale] at hsubseq
      have hnet_ge : (((m - 1 : ℝ) / (m : ℝ)) * Real.log 2 : EReal) ≤
          _root_.Dynamics.netEntropyEntourage tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub hm1]
        rw [hsub] at hsubseq
        generalize hHeq :
          _root_.Dynamics.netEntropyEntourage tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε) = H
        change (((m : ℝ) - 1) * Real.log 2 : EReal) ≤
          ((m : ℕ) : EReal) *
            _root_.Dynamics.netEntropyEntourage tentMap (Icc (0 : ℝ) 1) (metricEntourage ℝ ε)
          at hsubseq
        rw [hHeq] at hsubseq
        rcases eq_top_or_lt_top H with rfl | hHlt
        · exact le_top
        have hH0 : (0 : EReal) ≤ H := hHeq ▸
          _root_.Dynamics.netEntropyEntourage_nonneg tentMap (nonempty_Icc.mpr zero_le_one) _
        lift H to ℝ using ⟨hHlt.ne, (lt_of_lt_of_le EReal.bot_lt_zero hH0).ne'⟩
        have hreal : ((m : ℝ) - 1) * Real.log 2 ≤ (m : ℝ) * H := by
          have hlhs : ((((m : ℝ) - 1) * Real.log 2 : ℝ) : EReal) =
              (((m : ℝ) - 1 : ℝ) : EReal) * (Real.log 2 : EReal) := EReal.coe_mul _ _
          have hrhs : (((m : ℝ) * H : ℝ) : EReal) = ((m : ℕ) : EReal) * (H : EReal) := by
            rw [EReal.coe_mul, EReal.coe_natCast]
          have hle' : ((((m : ℝ) - 1) * Real.log 2 : ℝ) : EReal) ≤
              (((m : ℝ) * H : ℝ) : EReal) := by
            rw [hlhs, hrhs]; exact hsubseq
          exact EReal.coe_le_coe_iff.mp hle'
        have hdiv : ((m : ℝ) - 1) / (m : ℝ) * Real.log 2 ≤ H := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hmpos, mul_comm H]
          exact hreal
        exact EReal.coe_le_coe_iff.mpr hdiv
      exact hnet_ge.trans (_root_.Dynamics.netEntropyEntourage_le_coverEntropy tentMap (Icc 0 1)
        (metricEntourage_mem_uniformity hε))
    -- Step 3: Pass to the limit `m → ∞`.
    have hE0 : (0 : EReal) ≤ _root_.Dynamics.coverEntropy tentMap (Icc (0 : ℝ) 1) :=
      _root_.Dynamics.coverEntropy_nonneg tentMap (nonempty_Icc.mpr zero_le_one)
    generalize hEeq : _root_.Dynamics.coverEntropy tentMap (Icc (0 : ℝ) 1) = E at hlower hE0 ⊢
    rcases eq_top_or_lt_top E with rfl | hElt
    · exact le_top
    lift E to ℝ using ⟨hElt.ne, (lt_of_lt_of_le EReal.bot_lt_zero hE0).ne'⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have hreal : ∀ m : ℕ, 2 ≤ m → ((m : ℝ) - 1) / (m : ℝ) * Real.log 2 ≤ E := fun m hm ↦ by
      exact EReal.coe_le_coe_iff.mp (hlower m hm)
    by_contra hlt
    push Not at hlt
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 2 / (Real.log 2 - E))
    let M : ℕ := max m 2
    have hM2 : 2 ≤ M := le_max_right m 2
    have hMgt : Real.log 2 / (Real.log 2 - E) < (M : ℝ) :=
      lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 2)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hgap : Real.log 2 < (M : ℝ) * (Real.log 2 - E) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hMgt
    have hleE := hreal M hM2
    have hmulE : ((M : ℝ) - 1) * Real.log 2 ≤ (M : ℝ) * E := by
      have := mul_le_mul_of_nonneg_left hleE hMpos.le
      have hsimp : (M : ℝ) * (((M : ℝ) - 1) / (M : ℝ) * Real.log 2) =
          ((M : ℝ) - 1) * Real.log 2 := by field_simp [hMpos.ne']
      linarith
    linarith

/-- The topological entropy of the standard tent map on `[0, 1]` is strictly positive. -/
theorem coverEntropy_tentMap_Icc_pos :
    (0 : EReal) < _root_.Dynamics.coverEntropy tentMap (Icc (0 : ℝ) 1) := by
  rw [coverEntropy_tentMap_Icc]
  exact_mod_cast Real.log_pos one_lt_two

end TentMap

end PaperLib.Dynamics
