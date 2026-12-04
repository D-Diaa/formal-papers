module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Order.Cadlag

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Compact-Open Metric on $C(\mathbb{R})$, Skorokhod Spaces, and Perturbation Stability

Foundations (under standard Lean axioms) for the Fréchet compact-open metric on $C(\mathbb{R},
\mathbb{R})$, Skorokhod
$J_1$ spaces $\mathscr{D}([a, b], C(\mathbb{R}))$ and $\mathscr{D}((0, T], C(\mathbb{R}))$,
sparse-partition tightness, piecewise-linear spatial interpolation from $\mathbb{Z}$ to
$C(\mathbb{R})$, and compact-space-time perturbation stability.

## Main declarations

- `ProbabilityTheory.lineCompactBoxSup`, `ProbabilityTheory.lineCompactOpenDist`,
  `ProbabilityTheory.lineCompactOpenDist_le_boxSup_add_pow`,
  `ProbabilityTheory.tendsto_iff_tendsto_lineCompactOpenDist`: compact-open metric.
- `ProbabilityTheory.IsIntervalTimeChange`, `ProbabilityTheory.skorokhodAdmissibleSet`,
  `ProbabilityTheory.lineSkorokhodDist`, `ProbabilityTheory.LineSkorokhodSpace`,
  `ProbabilityTheory.LinePosSkorokhodSpace`, `ProbabilityTheory.linePosSkorokhodDist`,
  `ProbabilityTheory.linePosSkorokhodDist_le_sum_add_pow`: Skorokhod $J_1$ spaces.
- `ProbabilityTheory.IsIntervalSparsePartition`, `ProbabilityTheory.IsLineSkorokhodTightSeqOn`,
  `ProbabilityTheory.TendstoProbSeq`, `ProbabilityTheory.TendstoInLawSeq`: tightness and law limits.
- `ProbabilityTheory.unitSpatialLinearInterp`, `ProbabilityTheory.spatialLinearInterp`,
  `ProbabilityTheory.abs_unitSpatialLinearInterp_sub_le`,
  `ProbabilityTheory.abs_spatialLinearInterp_sub_le`: spatial linear interpolation.
- `ProbabilityTheory.tendsto_probabilityMeasure_of_dist_prob_zero`,
  `ProbabilityTheory.tendsto_probReal_lineSkorokhodDist_of_compact_box`,
  `ProbabilityTheory.skorokhod_interval_tight_and_tendsto_of_compact_box`,
  `ProbabilityTheory.skorokhod_interval_tight_and_tendsto_of_compact_perturbation`,
  `ProbabilityTheory.pos_skorokhod_tight_and_tendsto_of_compact_box`,
  `ProbabilityTheory.pos_skorokhod_tight_and_tendsto_of_compact_perturbation`: Slutsky transfer and
  compact-space-time perturbation stability on $[a, b]$ and $(0, T]$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Compact-open metric on `C(ℝ, ℝ)` -/

section CompactOpenMetric

private lemma summable_two_inv_succ : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) := by
  simpa [pow_succ'] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (2⁻¹ : ℝ)

private lemma tsum_two_inv_succ : (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1)) = 1 := by
  rw [show (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) = fun k ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ k by ext; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h1 | h1
  · exact (min_le_left _ _).trans (by rw [min_eq_left h1]; linarith [le_min zero_le_one hb])
  · rcases le_total 1 b with h2 | h2
    · exact (min_le_left _ _).trans (by rw [min_eq_left h2]; linarith [le_min zero_le_one ha])
    · rw [min_eq_right h1, min_eq_right h2]; exact min_le_right _ _

private lemma exists_two_inv_pow_succ_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) < δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹; refine ⟨m, ?_⟩
  rw [inv_pow]
  exact (inv_lt_comm₀ (by positivity) hδ).mpr ((hm.trans (lt_add_one (m : ℝ))).trans
    (by exact_mod_cast Nat.lt_pow_self (n := m + 1) one_lt_two))

private lemma summable_weighted_min (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) :
    Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * min 1 (u k)) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (le_min zero_le_one (hu k)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) summable_two_inv_succ

private lemma tsum_weighted_min_triangle {u v w : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (htri : ∀ k, u k ≤ v k + w k) :
    (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * min 1 (u k)) ≤
      (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * min 1 (v k)) +
        ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * min 1 (w k) := by
  rw [← (summable_weighted_min v hv).tsum_add (summable_weighted_min w hw)]
  refine (summable_weighted_min u hu).tsum_le_tsum (fun k ↦ ?_)
    ((summable_weighted_min v hv).add (summable_weighted_min w hw))
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left
    ((min_le_min_left 1 (htri k)).trans (min_one_add_le (hv k) (hw k))) (by positivity)

private lemma le_zero_of_tsum_weighted_min_eq_zero {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (h0 : (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * min 1 (u k)) = 0) (k : ℕ) : u k ≤ 0 := by
  have hmin : min 1 (u k) ≤ 0 := nonpos_of_mul_nonpos_right
    (((summable_weighted_min u hu).le_tsum k fun _ _ ↦
      mul_nonneg (by positivity) (le_min zero_le_one (hu _))).trans_eq h0) (by positivity)
  rcases min_cases 1 (u k) with ⟨h1, _⟩ | ⟨hb, _⟩ <;> linarith

private lemma tsum_weighted_min_tail_le (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (m₀ : ℕ) :
    (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + m₀ + 1) * min 1 (u (k + m₀))) ≤ (2⁻¹ : ℝ) ^ m₀ := by
  have hp : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + m₀ + 1)) = fun k ↦ (2⁻¹ : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (k + 1) :=
    by ext k; ring
  have hdom := hp ▸ summable_two_inv_succ.mul_left ((2⁻¹ : ℝ) ^ m₀)
  exact ((Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (hu _)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hdom).tsum_le_tsum
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hdom).trans_eq
        (by rw [hp, tsum_mul_left, tsum_two_inv_succ, mul_one])

private lemma finset_sum_range_le_of_le_div {m₀ : ℕ} {c : ℝ} (hc : 0 ≤ c) {u : ℕ → ℝ}
    (hu : ∀ m ∈ Finset.range m₀, u m ≤ c / ((m₀ : ℝ) + 1)) :
    ∑ m ∈ Finset.range m₀, u m ≤ c := by
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (m₀ : ℝ) * (c / ((m₀ : ℝ) + 1)) = c * ((m₀ : ℝ) / ((m₀ : ℝ) + 1)) by ring]
  exact mul_le_of_le_one_right hc ((div_le_one (by positivity)).mpr (by linarith))

/-- Supremum $\sup_{x \in [-R, R]} |f(x) - g(x)|$ on $[-R, R]$ for $f, g \in C(\mathbb{R})$. -/
noncomputable def lineCompactBoxSup (R : ℝ) (f g : C(ℝ, ℝ)) : ℝ :=
  sSup ((fun x : ℝ ↦ |f x - g x|) '' Icc (-R) R)

private lemma bddAbove_lineCompactBoxSup (R : ℝ) (f g : C(ℝ, ℝ)) :
    BddAbove ((fun x : ℝ ↦ |f x - g x|) '' Icc (-R) R) :=
  isCompact_Icc.bddAbove_image (continuous_abs.comp (f.continuous.sub g.continuous)).continuousOn

/-- Symmetry of `lineCompactBoxSup`. -/
lemma lineCompactBoxSup_comm (R : ℝ) (f g : C(ℝ, ℝ)) :
    lineCompactBoxSup R f g = lineCompactBoxSup R g f := by
  simp only [lineCompactBoxSup, abs_sub_comm]

/-- Nonnegativity of `lineCompactBoxSup` on nonempty intervals ($R \ge 0$). -/
lemma lineCompactBoxSup_nonneg {R : ℝ} (hR : 0 ≤ R) (f g : C(ℝ, ℝ)) :
    0 ≤ lineCompactBoxSup R f g :=
  (abs_nonneg _).trans
    (le_csSup (bddAbove_lineCompactBoxSup R f g) ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)

/-- Pointwise evaluation bound $|f(x) - g(x)| \le \sup_{[-R, R]} |f - g|$. -/
lemma abs_sub_le_lineCompactBoxSup {R x : ℝ} (hx : x ∈ Icc (-R) R) (f g : C(ℝ, ℝ)) :
    |f x - g x| ≤ lineCompactBoxSup R f g :=
  le_csSup (bddAbove_lineCompactBoxSup R f g) (mem_image_of_mem _ hx)

/-- Upper-bound characterization of `lineCompactBoxSup` for $R \ge 0$. -/
lemma lineCompactBoxSup_le_iff {R M : ℝ} (hR : 0 ≤ R) {f g : C(ℝ, ℝ)} :
    lineCompactBoxSup R f g ≤ M ↔ ∀ x ∈ Icc (-R) R, |f x - g x| ≤ M := by
  rw [lineCompactBoxSup, csSup_le_iff (bddAbove_lineCompactBoxSup R f g)
    ⟨|f 0 - g 0|, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩]
  exact ⟨fun h x hx ↦ h _ (mem_image_of_mem _ hx), fun h _ ⟨x, hx, hx'⟩ ↦ hx' ▸ h x hx⟩

/-- Diagonal vanishing of `lineCompactBoxSup` for $R \ge 0$. -/
@[simp, grind =] lemma lineCompactBoxSup_self {R : ℝ} (hR : 0 ≤ R) (f : C(ℝ, ℝ)) :
    lineCompactBoxSup R f f = 0 :=
  le_antisymm ((lineCompactBoxSup_le_iff hR).mpr fun _ _ ↦ by simp)
    (lineCompactBoxSup_nonneg hR f f)

/-- Monotonicity of `lineCompactBoxSup` in the box radius $R$. -/
lemma lineCompactBoxSup_mono {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (f g : C(ℝ, ℝ)) :
    lineCompactBoxSup R₁ f g ≤ lineCompactBoxSup R₂ f g :=
  (lineCompactBoxSup_le_iff hR₁).mpr fun _ hx ↦
    abs_sub_le_lineCompactBoxSup ⟨by linarith [hx.1], hx.2.trans hR⟩ f g

/-- Triangle inequality for `lineCompactBoxSup`. -/
lemma lineCompactBoxSup_triangle {R : ℝ} (hR : 0 ≤ R) (f g h : C(ℝ, ℝ)) :
    lineCompactBoxSup R f h ≤ lineCompactBoxSup R f g + lineCompactBoxSup R g h :=
  (lineCompactBoxSup_le_iff hR).mpr fun x hx ↦ (abs_sub_le (f x) (g x) (h x)).trans
    (add_le_add (abs_sub_le_lineCompactBoxSup hx f g) (abs_sub_le_lineCompactBoxSup hx g h))

/-- Bounded Fréchet compact-open metric
$d_{C(\mathbb{R})}(f, g) = \sum_{k=0}^\infty 2^{-(k+1)} \min(1, \sup_{|x| \le k+1} |f(x) - g(x)|)$
on $C(\mathbb{R}, \mathbb{R})$. -/
noncomputable def lineCompactOpenDist (f g : C(ℝ, ℝ)) : ℝ :=
  ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * min 1 (lineCompactBoxSup ((k : ℝ) + 1) f g)

/-- Diagonal vanishing of `lineCompactOpenDist`. -/
@[simp, grind =] lemma lineCompactOpenDist_self (f : C(ℝ, ℝ)) : lineCompactOpenDist f f = 0 := by
  simp [lineCompactOpenDist, fun k : ℕ ↦ lineCompactBoxSup_self (by positivity : (0 : ℝ) ≤ k + 1) f]

/-- Symmetry of `lineCompactOpenDist`. -/
lemma lineCompactOpenDist_comm (f g : C(ℝ, ℝ)) :
    lineCompactOpenDist f g = lineCompactOpenDist g f := by
  simp only [lineCompactOpenDist, lineCompactBoxSup_comm]

/-- Nonnegativity of `lineCompactOpenDist`. -/
lemma lineCompactOpenDist_nonneg (f g : C(ℝ, ℝ)) : 0 ≤ lineCompactOpenDist f g :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity)
    (le_min zero_le_one (lineCompactBoxSup_nonneg (by positivity) f g))

/-- `lineCompactOpenDist` is bounded above by $1$. -/
lemma lineCompactOpenDist_le_one (f g : C(ℝ, ℝ)) : lineCompactOpenDist f g ≤ 1 := by
  simpa [lineCompactOpenDist] using tsum_weighted_min_tail_le
    (fun k ↦ lineCompactBoxSup ((k : ℝ) + 1) f g)
    (fun _ ↦ lineCompactBoxSup_nonneg (by positivity) f g) 0

/-- Triangle inequality for `lineCompactOpenDist`. -/
lemma lineCompactOpenDist_triangle (f g h : C(ℝ, ℝ)) :
    lineCompactOpenDist f h ≤ lineCompactOpenDist f g + lineCompactOpenDist g h :=
  tsum_weighted_min_triangle (fun _ ↦ lineCompactBoxSup_nonneg (by positivity) f h)
    (fun _ ↦ lineCompactBoxSup_nonneg (by positivity) f g)
    (fun _ ↦ lineCompactBoxSup_nonneg (by positivity) g h)
    fun _ ↦ lineCompactBoxSup_triangle (by positivity) f g h

/-- Definiteness of `lineCompactOpenDist`: distance $0$ iff equality in $C(\mathbb{R}, \mathbb{R})$.
-/
lemma lineCompactOpenDist_eq_zero_iff {f g : C(ℝ, ℝ)} : lineCompactOpenDist f g = 0 ↔ f = g := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ lineCompactOpenDist_self f⟩
  ext x; obtain ⟨k, hk⟩ := exists_nat_gt |x|
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_sub_le_lineCompactBoxSup (abs_le.mp (hk.le.trans (by linarith))) f g).trans
      (le_zero_of_tsum_weighted_min_eq_zero
        (fun _ ↦ lineCompactBoxSup_nonneg (by positivity) f g) h0 k)))

/-- Series truncation estimate $d_{C(\mathbb{R})}(f, g) \le \sup_{|x| \le k_0+1} |f(x)-g(x)| +
2^{-(k_0+1)}$. -/
theorem lineCompactOpenDist_le_boxSup_add_pow (k₀ : ℕ) (f g : C(ℝ, ℝ)) :
    lineCompactOpenDist f g ≤ lineCompactBoxSup ((k₀ : ℝ) + 1) f g + (2⁻¹ : ℝ) ^ (k₀ + 1) := by
  let u : ℕ → ℝ := fun k ↦ lineCompactBoxSup ((k : ℝ) + 1) f g
  have hu : ∀ k, 0 ≤ u k := fun _ ↦ lineCompactBoxSup_nonneg (by positivity) f g
  rw [lineCompactOpenDist, ← (summable_weighted_min u hu).sum_add_tsum_nat_add (k₀ + 1)]
  refine add_le_add ?_ (tsum_weighted_min_tail_le u hu (k₀ + 1))
  refine ((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (lineCompactBoxSup_mono (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)) f g)) (by positivity)).trans_eq
    (Finset.sum_mul ..).symm).trans (mul_le_of_le_one_left (hu k₀)
      ((summable_two_inv_succ.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq tsum_two_inv_succ))

/-- Convergence in $C(\mathbb{R}, \mathbb{R})$ with respect to the compact-open topology is
equivalent to convergence to $0$ of `ProbabilityTheory.lineCompactOpenDist`. -/
theorem tendsto_iff_tendsto_lineCompactOpenDist {ι : Type*} {l : Filter ι}
    {F : ι → C(ℝ, ℝ)} {f : C(ℝ, ℝ)} :
    Tendsto F l (𝓝 f) ↔ Tendsto (fun i ↦ lineCompactOpenDist (F i) f) l (𝓝 0) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun h K hK ↦ ?_⟩
  · obtain ⟨k₀, hpow⟩ := exists_two_inv_pow_succ_lt (half_pos hε)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (h (Icc (-((k₀ : ℝ) + 1)) ((k₀ : ℝ) + 1)) isCompact_Icc) (ε / 3) (by positivity)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lineCompactOpenDist_nonneg (F i) f)]
    have hbox : lineCompactBoxSup ((k₀ : ℝ) + 1) (F i) f ≤ ε / 3 :=
      (lineCompactBoxSup_le_iff (by positivity)).mpr fun x hx ↦ by
        simpa [Real.dist_eq, abs_sub_comm] using (hi x hx).le
    linarith [lineCompactOpenDist_le_boxSup_add_pow k₀ (F i) f]
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℝ); obtain ⟨k₀, hk₀⟩ := exists_nat_gt R₀
    filter_upwards [Metric.tendsto_nhds.mp h ((2⁻¹ : ℝ) ^ (k₀ + 1) * min 1 (ε / 2))
      (by positivity)] with i hi x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lineCompactOpenDist_nonneg (F i) f)] at hi
    let u : ℕ → ℝ := fun k ↦ lineCompactBoxSup ((k : ℝ) + 1) (F i) f
    have hmin : min 1 (u k₀) < min 1 (ε / 2) := lt_of_mul_lt_mul_left
      (((summable_weighted_min u fun _ ↦ lineCompactBoxSup_nonneg (by positivity) (F i) f).le_tsum
        k₀ fun _ _ ↦ mul_nonneg (by positivity)
          (le_min zero_le_one (lineCompactBoxSup_nonneg (by positivity) (F i) f))).trans_lt hi)
      (by positivity)
    have hbox : u k₀ < ε := by
      rcases min_cases 1 (u k₀) with ⟨h1, _⟩ | ⟨hb, _⟩ <;>
        linarith [min_le_left 1 (ε / 2), min_le_right 1 (ε / 2)]
    have hx_lt : |x| < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_sub_le_lineCompactBoxSup
      (abs_le.mp (hx_lt.le.trans (hk₀.le.trans (by linarith)))) (F i) f).trans_lt hbox

end CompactOpenMetric

/-! ### Interval time changes and Skorokhod $J_1$ spaces -/

section IntervalTimeChanges

/-- Skorokhod time change $\lambda \in \Lambda_{[a, b]}$ on $[a, b]$ (totalized as $\mathrm{id}$
when $b < a$). -/
def IsIntervalTimeChange (a b : ℝ) (lam : ℝ → ℝ) : Prop :=
  ContinuousOn lam (Icc a b) ∧ StrictMonoOn lam (Icc a b) ∧
    (a ≤ b → lam a = a ∧ lam b = b) ∧ (b < a → lam = id)

/-- Definitional characterization of `IsIntervalTimeChange`. -/
@[simp, grind =] lemma isIntervalTimeChange_iff (a b : ℝ) (lam : ℝ → ℝ) :
    IsIntervalTimeChange a b lam ↔ ContinuousOn lam (Icc a b) ∧ StrictMonoOn lam (Icc a b) ∧
      (a ≤ b → lam a = a ∧ lam b = b) ∧ (b < a → lam = id) := Iff.rfl

/-- The identity map is an interval time change on any $[a, b]$. -/
lemma isIntervalTimeChange_id (a b : ℝ) : IsIntervalTimeChange a b id :=
  ⟨continuousOn_id, strictMonoOn_id, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Positive witness: $t \mapsto t^2$ satisfies `IsIntervalTimeChange` on $[0, 1]$. -/
theorem isIntervalTimeChange_sq_unit : IsIntervalTimeChange 0 1 (fun t ↦ t ^ 2) :=
  ⟨(continuous_pow 2).continuousOn, fun _ hs _ _ hst ↦ pow_lt_pow_left₀ hst hs.1 two_ne_zero,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun h ↦ absurd h (by norm_num)⟩

/-- Non-tautology witness: the constant zero map fails `IsIntervalTimeChange` on $[0, 1]$. -/
theorem not_isIntervalTimeChange_zero_unit : ¬ IsIntervalTimeChange 0 1 (fun _ ↦ 0) :=
  fun h ↦ zero_ne_one (h.2.2.1 zero_le_one).2

variable {a b : ℝ} {lam : ℝ → ℝ}

/-- An interval time change maps $[a, b]$ into itself. -/
lemma IsIntervalTimeChange.mapsTo_Icc (hlam : IsIntervalTimeChange a b lam) :
    MapsTo lam (Icc a b) (Icc a b) := fun _ ht ↦
  let hab := ht.1.trans ht.2
  ⟨(hlam.2.2.1 hab).1 ▸ hlam.2.1.monotoneOn (left_mem_Icc.mpr hab) ht ht.1,
    (hlam.2.2.1 hab).2 ▸ hlam.2.1.monotoneOn ht (right_mem_Icc.mpr hab) ht.2⟩

/-- An interval time change maps $[a, b]$ surjectively onto $[a, b]$ when $a \le b$. -/
lemma IsIntervalTimeChange.image_Icc (hlam : IsIntervalTimeChange a b lam) (hab : a ≤ b) :
    lam '' Icc a b = Icc a b :=
  Subset.antisymm hlam.mapsTo_Icc.image_subset <| by
    simpa [(hlam.2.2.1 hab).1, (hlam.2.2.1 hab).2] using intermediate_value_Icc hab hlam.1

/-- Order isomorphism of $[a, b]$ induced by an interval Skorokhod time change ($a \le b$). -/
noncomputable def IsIntervalTimeChange.orderIso (hlam : IsIntervalTimeChange a b lam)
    (hab : a ≤ b) : Icc a b ≃o Icc a b :=
  (hlam.2.1.orderIso lam (Icc a b)).trans (Set.orderIsoOfEq _ _ (hlam.image_Icc hab))

/-- Evaluation of `IsIntervalTimeChange.orderIso` at a point of $[a, b]$. -/
@[simp, grind =] lemma IsIntervalTimeChange.coe_orderIso_apply
    (hlam : IsIntervalTimeChange a b lam) (hab : a ≤ b) (t : Icc a b) :
    ((hlam.orderIso hab) t : ℝ) = lam t.1 := rfl

/-- Inverse time change $\lambda^{-1}$ on $[a, b]$, extended by the identity outside $[a, b]$. -/
noncomputable def IsIntervalTimeChange.inv (hlam : IsIntervalTimeChange a b lam) (s : ℝ) : ℝ :=
  if hs : s ∈ Icc a b then ((hlam.orderIso (hs.1.trans hs.2)).symm ⟨s, hs⟩ : ℝ) else s

/-- Evaluation of `IsIntervalTimeChange.inv` on $[a, b]$. -/
@[simp, grind =] lemma IsIntervalTimeChange.inv_of_mem (hlam : IsIntervalTimeChange a b lam)
    {s : ℝ} (hs : s ∈ Icc a b) :
    hlam.inv s = ((hlam.orderIso (hs.1.trans hs.2)).symm ⟨s, hs⟩ : ℝ) := dite_eq_left hs

/-- Right-inverse identity $\lambda(\lambda^{-1}(s)) = s$ on $[a, b]$. -/
lemma IsIntervalTimeChange.lam_inv (hlam : IsIntervalTimeChange a b lam) {s : ℝ}
    (hs : s ∈ Icc a b) : lam (hlam.inv s) = s := by
  rw [hlam.inv_of_mem hs, ← hlam.coe_orderIso_apply (hs.1.trans hs.2)]
  exact congr_arg Subtype.val ((hlam.orderIso (hs.1.trans hs.2)).apply_symm_apply ⟨s, hs⟩)

/-- Left-inverse identity $\lambda^{-1}(\lambda(t)) = t$ on $[a, b]$. -/
lemma IsIntervalTimeChange.inv_lam (hlam : IsIntervalTimeChange a b lam) {t : ℝ}
    (ht : t ∈ Icc a b) : hlam.inv (lam t) = t := by
  rw [hlam.inv_of_mem (hlam.mapsTo_Icc ht)]
  exact congr_arg Subtype.val ((hlam.orderIso (ht.1.trans ht.2)).symm_apply_apply ⟨t, ht⟩)

/-- The inverse $\lambda^{-1}$ of an interval time change is again an interval time change. -/
lemma IsIntervalTimeChange.isIntervalTimeChange_inv (hlam : IsIntervalTimeChange a b lam) :
    IsIntervalTimeChange a b hlam.inv := by
  by_cases hab : a ≤ b
  · refine ⟨?_, fun s₁ hs₁ s₂ hs₂ hlt ↦ ?_, fun _ ↦ ⟨?_, ?_⟩, fun hba ↦ absurd hab (not_le.mpr hba)⟩
    · rw [continuousOn_iff_continuous_domRestrict,
        show (Icc a b).domRestrict hlam.inv = fun s : Icc a b ↦ ((hlam.orderIso hab).symm s : ℝ) by
          ext ⟨s, hs⟩; simp [domRestrict, inv, hs]]
      exact continuous_subtype_val.comp (hlam.orderIso hab).symm.continuous
    · simp only [inv, hs₁, hs₂, ↓reduceDIte]; exact (hlam.orderIso hab).symm.strictMono hlt
    · have ha := hlam.inv_lam (left_mem_Icc.mpr hab); rwa [(hlam.2.2.1 hab).1] at ha
    · have hb := hlam.inv_lam (right_mem_Icc.mpr hab); rwa [(hlam.2.2.1 hab).2] at hb
  · rw [show hlam.inv = id by funext x; exact dite_eq_right fun hx ↦ hab (hx.1.trans hx.2)]
    exact isIntervalTimeChange_id a b

/-- Composition of two interval time changes is an interval time change. -/
lemma IsIntervalTimeChange.comp {lam₁ lam₂ : ℝ → ℝ}
    (h₂ : IsIntervalTimeChange a b lam₂) (h₁ : IsIntervalTimeChange a b lam₁) :
    IsIntervalTimeChange a b (lam₂ ∘ lam₁) :=
  ⟨h₂.1.comp h₁.1 h₁.mapsTo_Icc,
    fun _ hx _ hy hxy ↦ h₂.2.1 (h₁.mapsTo_Icc hx) (h₁.mapsTo_Icc hy) (h₁.2.1 hx hy hxy),
    fun hab ↦ ⟨by simp [(h₁.2.2.1 hab).1, (h₂.2.2.1 hab).1],
      by simp [(h₁.2.2.1 hab).2, (h₂.2.2.1 hab).2]⟩,
    fun hba ↦ by rw [h₁.2.2.2 hba, h₂.2.2.2 hba]; rfl⟩

end IntervalTimeChanges

section SkorokhodMetricAndSpaces

/-- Set of admissible Skorokhod $J_1$ distortion bounds between two paths on $[a, b]$. -/
def skorokhodAdmissibleSet (a b : ℝ) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ)) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ lam : ℝ → ℝ, IsIntervalTimeChange a b lam ∧
    ∀ (t : Icc a b) (ht' : lam t.1 ∈ Icc a b),
      |lam t.1 - t.1| ≤ r ∧ lineCompactOpenDist (γ₁ t) (γ₂ ⟨lam t.1, ht'⟩) ≤ r}

/-- Membership characterization of `skorokhodAdmissibleSet`. -/
@[simp, grind =] lemma mem_skorokhodAdmissibleSet_iff (a b : ℝ) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ))
    (r : ℝ) : r ∈ skorokhodAdmissibleSet a b γ₁ γ₂ ↔
      0 ≤ r ∧ ∃ lam : ℝ → ℝ, IsIntervalTimeChange a b lam ∧
        ∀ (t : Icc a b) (ht' : lam t.1 ∈ Icc a b),
          |lam t.1 - t.1| ≤ r ∧ lineCompactOpenDist (γ₁ t) (γ₂ ⟨lam t.1, ht'⟩) ≤ r := Iff.rfl

private lemma nonempty_skorokhodAdmissibleSet (a b : ℝ) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ)) :
    (skorokhodAdmissibleSet a b γ₁ γ₂).Nonempty :=
  ⟨1, zero_le_one, id, isIntervalTimeChange_id a b,
    fun t _ ↦ ⟨by simp, lineCompactOpenDist_le_one (γ₁ t) (γ₂ t)⟩⟩

/-- Skorokhod $J_1$ distance $d_{J_1, [a, b]}(\gamma_1, \gamma_2)$ on $[a, b]$. -/
noncomputable def lineSkorokhodDist (a b : ℝ) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ)) : ℝ :=
  sInf (skorokhodAdmissibleSet a b γ₁ γ₂)

/-- Nonnegativity of `lineSkorokhodDist`. -/
lemma lineSkorokhodDist_nonneg (a b : ℝ) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ)) :
    0 ≤ lineSkorokhodDist a b γ₁ γ₂ :=
  le_csInf (nonempty_skorokhodAdmissibleSet a b γ₁ γ₂) fun _ hr ↦ hr.1

/-- Upper bound for `lineSkorokhodDist` witnessed by an interval time change. -/
lemma lineSkorokhodDist_le_of_isIntervalTimeChange {a b r : ℝ} {γ₁ γ₂ : Icc a b → C(ℝ, ℝ)}
    (hr : 0 ≤ r) {lam : ℝ → ℝ} (hlam : IsIntervalTimeChange a b lam)
    (h : ∀ (t : Icc a b) (ht' : lam t.1 ∈ Icc a b),
      |lam t.1 - t.1| ≤ r ∧ lineCompactOpenDist (γ₁ t) (γ₂ ⟨lam t.1, ht'⟩) ≤ r) :
    lineSkorokhodDist a b γ₁ γ₂ ≤ r :=
  csInf_le ⟨0, fun _ hr' ↦ hr'.1⟩ ⟨hr, lam, hlam, h⟩

/-- Uniform $d_{C(\mathbb{R})}$-proximity dominates the Skorokhod $J_1$ distance ($\lambda =
\mathrm{id}$). -/
lemma lineSkorokhodDist_le_of_uniform {a b r : ℝ} {γ₁ γ₂ : Icc a b → C(ℝ, ℝ)} (hr : 0 ≤ r)
    (h : ∀ t : Icc a b, lineCompactOpenDist (γ₁ t) (γ₂ t) ≤ r) :
    lineSkorokhodDist a b γ₁ γ₂ ≤ r :=
  lineSkorokhodDist_le_of_isIntervalTimeChange hr (isIntervalTimeChange_id a b)
    fun t _ ↦ ⟨by simp [hr], h t⟩

/-- Uniform supremum distance dominates the Skorokhod $J_1$ distance on nonempty $[a, b]$. -/
lemma lineSkorokhodDist_le_sSup {a b : ℝ} (hab : a ≤ b) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ)) :
    lineSkorokhodDist a b γ₁ γ₂ ≤
      sSup ((fun t : Icc a b ↦ lineCompactOpenDist (γ₁ t) (γ₂ t)) '' univ) := by
  have hbdd : BddAbove ((fun t : Icc a b ↦ lineCompactOpenDist (γ₁ t) (γ₂ t)) '' univ) :=
    ⟨1, by rintro _ ⟨t, _, rfl⟩; exact lineCompactOpenDist_le_one _ _⟩
  exact lineSkorokhodDist_le_of_uniform ((lineCompactOpenDist_nonneg _ _).trans
    (le_csSup hbdd ⟨⟨a, left_mem_Icc.mpr hab⟩, mem_univ _, rfl⟩))
    fun t ↦ le_csSup hbdd ⟨t, mem_univ t, rfl⟩

/-- Diagonal vanishing of `lineSkorokhodDist`. -/
@[simp, grind =] lemma lineSkorokhodDist_self (a b : ℝ) (γ : Icc a b → C(ℝ, ℝ)) :
    lineSkorokhodDist a b γ γ = 0 :=
  le_antisymm (lineSkorokhodDist_le_of_uniform le_rfl fun _ ↦ by simp)
    (lineSkorokhodDist_nonneg a b γ γ)

/-- Symmetry of `lineSkorokhodDist`. -/
lemma lineSkorokhodDist_comm (a b : ℝ) (γ₁ γ₂ : Icc a b → C(ℝ, ℝ)) :
    lineSkorokhodDist a b γ₁ γ₂ = lineSkorokhodDist a b γ₂ γ₁ := by
  have hsym (u v : Icc a b → C(ℝ, ℝ)) :
      skorokhodAdmissibleSet a b u v ⊆ skorokhodAdmissibleSet a b v u := by
    rintro r ⟨hr, lam, hlam, hb⟩
    refine ⟨hr, hlam.inv, hlam.isIntervalTimeChange_inv, fun s hs' ↦ ?_⟩
    have hsm : lam (hlam.inv s.1) ∈ Icc a b := by rw [hlam.lam_inv s.2]; exact s.2
    obtain ⟨h1, h2⟩ := hb ⟨hlam.inv s.1, hs'⟩ hsm
    rw [show (⟨lam (hlam.inv s.1), hsm⟩ : Icc a b) = s from Subtype.ext (hlam.lam_inv s.2),
      lineCompactOpenDist_comm] at h2
    dsimp only at h1; rw [hlam.lam_inv s.2, abs_sub_comm] at h1; exact ⟨h1, h2⟩
  rw [lineSkorokhodDist, lineSkorokhodDist, Subset.antisymm (hsym γ₁ γ₂) (hsym γ₂ γ₁)]

/-- Triangle inequality for `lineSkorokhodDist`. -/
lemma lineSkorokhodDist_triangle (a b : ℝ) (γ₁ γ₂ γ₃ : Icc a b → C(ℝ, ℝ)) :
    lineSkorokhodDist a b γ₁ γ₃ ≤
      lineSkorokhodDist a b γ₁ γ₂ + lineSkorokhodDist a b γ₂ γ₃ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, ⟨hr₁, lam₁, hlam₁, hb₁⟩, hlt₁⟩ := exists_lt_of_csInf_lt
    (nonempty_skorokhodAdmissibleSet a b γ₁ γ₂)
    (lt_add_of_pos_right (lineSkorokhodDist a b γ₁ γ₂) (half_pos hε))
  obtain ⟨r₂, ⟨hr₂, lam₂, hlam₂, hb₂⟩, hlt₂⟩ := exists_lt_of_csInf_lt
    (nonempty_skorokhodAdmissibleSet a b γ₂ γ₃)
    (lt_add_of_pos_right (lineSkorokhodDist a b γ₂ γ₃) (half_pos hε))
  have hle : lineSkorokhodDist a b γ₁ γ₃ ≤ r₁ + r₂ :=
    lineSkorokhodDist_le_of_isIntervalTimeChange (add_nonneg hr₁ hr₂) (hlam₂.comp hlam₁)
      fun t ht' ↦ by
        obtain ⟨hd₁, hv₁⟩ := hb₁ t (hlam₁.mapsTo_Icc t.2)
        obtain ⟨hd₂, hv₂⟩ := hb₂ ⟨lam₁ t.1, hlam₁.mapsTo_Icc t.2⟩ ht'
        exact ⟨(abs_sub_le (lam₂ (lam₁ t.1)) (lam₁ t.1) t.1).trans (by linarith),
          (lineCompactOpenDist_triangle _ _ _).trans (add_le_add hv₁ hv₂)⟩
  linarith

/-- Definiteness of `lineSkorokhodDist` on càdlàg paths. -/
lemma eq_of_lineSkorokhodDist_eq_zero {a b : ℝ} {γ₁ γ₂ : Icc a b → C(ℝ, ℝ)}
    (h₁ : IsCadlag γ₁) (h₂ : IsCadlag γ₂) (hd : lineSkorokhodDist a b γ₁ γ₂ = 0) : γ₁ = γ₂ := by
  funext t; have hab : a ≤ b := t.2.1.trans t.2.2
  rcases eq_or_lt_of_le t.2.2 with htb | htb
  · refine lineCompactOpenDist_eq_zero_iff.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (lineCompactOpenDist_nonneg _ _))
    obtain ⟨r, ⟨_, lam, hlam, hb⟩, hr_lt⟩ := exists_lt_of_csInf_lt
      (nonempty_skorokhodAdmissibleSet a b γ₁ γ₂) (show sInf _ < ε by rwa [← lineSkorokhodDist, hd])
    have hm := hlam.mapsTo_Icc t.2; have hv := (hb t hm).2
    rw [show (⟨lam t.1, hm⟩ : Icc a b) = t from
      Subtype.ext ((congrArg lam htb).trans ((hlam.2.2.1 hab).2.trans htb.symm))] at hv; linarith
  · let u : ℕ → Icc a b := fun m ↦ ⟨min b (t.1 + ((m : ℝ) + 1)⁻¹),
      ⟨t.2.1.trans (le_min t.2.2 (by linarith [show 0 < ((m : ℝ) + 1)⁻¹ by positivity])),
        min_le_left _ _⟩⟩
    have hu_gt (m : ℕ) : t < u m := lt_min htb (lt_add_of_pos_right _ (by positivity))
    have hu_sub : Tendsto (fun m : ℕ ↦ (u m).1) atTop (𝓝 t.1) := by
      simpa [u, min_eq_right htb.le] using (tendsto_const_nhds (x := b)).min
        ((tendsto_const_nhds (x := t.1)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div _))
    let δ : ℕ → ℝ := fun m ↦ ((u m).1 - t.1) / 2
    have hex (m : ℕ) : ∃ r ∈ skorokhodAdmissibleSet a b γ₁ γ₂, r < δ m :=
      exists_lt_of_csInf_lt (nonempty_skorokhodAdmissibleSet a b γ₁ γ₂)
        (show sInf _ < δ m by rw [← lineSkorokhodDist, hd]; exact half_pos (sub_pos.mpr (hu_gt m)))
    choose r hr_mem hr_lt using hex; choose _ lam hlam hb using hr_mem
    let v : ℕ → Icc a b := fun m ↦ ⟨lam m (u m).1, (hlam m).mapsTo_Icc (u m).2⟩
    have hlam_lt (m : ℕ) : |lam m (u m).1 - (u m).1| < δ m :=
      ((hb m (u m) ((hlam m).mapsTo_Icc (u m).2)).1).trans_lt (hr_lt m)
    have hv_gt (m : ℕ) : t < v m := by
      have := (abs_sub_lt_iff.mp (hlam_lt m)).2; change t.1 < lam m (u m).1
      dsimp only [δ] at this; linarith [show t.1 < (u m).1 from hu_gt m]
    have hv_sub : Tendsto (fun m : ℕ ↦ (v m).1) atTop (𝓝 t.1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [δ] using hu_sub.add ((hu_sub.sub (tendsto_const_nhds (x := t.1))).div_const 2))
        (fun m ↦ (hv_gt m).le) fun m ↦ by
          have := (abs_sub_lt_iff.mp (hlam_lt m)).1; dsimp only [v, δ] at this ⊢; linarith
    have hrc {γ : Icc a b → C(ℝ, ℝ)} (hγ : IsCadlag γ) {w : ℕ → Icc a b}
        (hlim : Tendsto (fun m ↦ (w m).1) atTop (𝓝 t.1)) (hgt : ∀ m, t < w m) :
        Tendsto (fun m ↦ lineCompactOpenDist (γ (w m)) (γ t)) atTop (𝓝 0) :=
      (tendsto_iff_tendsto_lineCompactOpenDist.mp (hγ.isRightContinuous t)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w
          (tendsto_subtype_rng.mpr hlim) (Eventually.of_forall hgt))
    have h12 : Tendsto (fun m ↦ lineCompactOpenDist (γ₁ (u m)) (γ₂ (v m))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ lineCompactOpenDist_nonneg _ _)
        (fun m ↦ ((hb m (u m) ((hlam m).mapsTo_Icc (u m).2)).2).trans (hr_lt m).le)
        (by simpa [δ] using (hu_sub.sub (tendsto_const_nhds (x := t.1))).div_const 2)
    exact lineCompactOpenDist_eq_zero_iff.mp <| tendsto_nhds_unique tendsto_const_nhds <|
      squeeze_zero (fun _ ↦ lineCompactOpenDist_nonneg _ _)
        (g := fun m ↦ lineCompactOpenDist (γ₁ (u m)) (γ₁ t) +
          lineCompactOpenDist (γ₁ (u m)) (γ₂ (v m)) + lineCompactOpenDist (γ₂ (v m)) (γ₂ t))
        (fun m ↦ by
          have ht1 := lineCompactOpenDist_triangle (γ₁ t) (γ₁ (u m)) (γ₂ t)
          rw [lineCompactOpenDist_comm (γ₁ t) (γ₁ (u m))] at ht1
          linarith [lineCompactOpenDist_triangle (γ₁ (u m)) (γ₂ (v m)) (γ₂ t)])
        (by simpa using ((hrc h₁ hu_sub hu_gt).add h12).add (hrc h₂ hv_sub hv_gt))

/-- Skorokhod $J_1$ space $\mathscr{D}([a, b], C(\mathbb{R}))$ of càdlàg trajectories
$\gamma : [a, b] \to C(\mathbb{R})$. -/
def LineSkorokhodSpace (a b : ℝ) : Type := {γ : Icc a b → C(ℝ, ℝ) // IsCadlag γ}

/-- Function-like coercion from `LineSkorokhodSpace a b` to functions `[a, b] → C(ℝ, ℝ)`. -/
instance instFunLikeLineSkorokhodSpace (a b : ℝ) :
    FunLike (LineSkorokhodSpace a b) (Icc a b) C(ℝ, ℝ) where
  coe γ := γ.1; coe_injective _ _ h := Subtype.ext h

/-- Pointwise extensionality for `LineSkorokhodSpace`. -/
@[ext] lemma LineSkorokhodSpace.ext {a b : ℝ} {γ₁ γ₂ : LineSkorokhodSpace a b}
    (h : ∀ t : Icc a b, γ₁ t = γ₂ t) : γ₁ = γ₂ := DFunLike.ext γ₁ γ₂ h

/-- The constant-zero trajectory in `LineSkorokhodSpace a b`. -/
instance instZeroLineSkorokhodSpace (a b : ℝ) : Zero (LineSkorokhodSpace a b) :=
  ⟨⟨0, continuous_const.isCadlag⟩⟩

/-- Pointwise evaluation of `0 : LineSkorokhodSpace a b`. -/
@[simp, grind =] lemma LineSkorokhodSpace.zero_apply (a b : ℝ) (t : Icc a b) :
    (0 : LineSkorokhodSpace a b) t = 0 := rfl

/-- Skorokhod $J_1$ metric space structure on `ProbabilityTheory.LineSkorokhodSpace`. -/
noncomputable instance instMetricSpaceLineSkorokhodSpace (a b : ℝ) :
    MetricSpace (LineSkorokhodSpace a b) where
  dist γ₁ γ₂ := lineSkorokhodDist a b γ₁.1 γ₂.1
  dist_self γ := lineSkorokhodDist_self a b γ.1
  dist_comm γ₁ γ₂ := lineSkorokhodDist_comm a b γ₁.1 γ₂.1
  dist_triangle γ₁ γ₂ γ₃ := lineSkorokhodDist_triangle a b γ₁.1 γ₂.1 γ₃.1
  eq_of_dist_eq_zero {γ₁ γ₂} hd := Subtype.ext (eq_of_lineSkorokhodDist_eq_zero γ₁.2 γ₂.2 hd)

/-- Definitional formula for `dist` on `LineSkorokhodSpace a b`. -/
lemma LineSkorokhodSpace.dist_eq (a b : ℝ) (γ₁ γ₂ : LineSkorokhodSpace a b) :
    dist γ₁ γ₂ = lineSkorokhodDist a b γ₁.1 γ₂.1 := rfl

/-- Borel measurable space on `LineSkorokhodSpace a b`. -/
noncomputable instance instMeasurableSpaceLineSkorokhodSpace (a b : ℝ) :
    MeasurableSpace (LineSkorokhodSpace a b) := borel _

/-- `LineSkorokhodSpace a b` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceLineSkorokhodSpace (a b : ℝ) : BorelSpace (LineSkorokhodSpace a b) := ⟨rfl⟩

/-- Canonical inclusion $C([a, b], C(\mathbb{R})) \to \mathscr{D}([a, b], C(\mathbb{R}))$. -/
def LineSkorokhodSpace.ofContinuous (a b : ℝ) (F : C(Icc a b, C(ℝ, ℝ))) :
    LineSkorokhodSpace a b := ⟨F, F.continuous.isCadlag⟩

/-- Pointwise evaluation of `LineSkorokhodSpace.ofContinuous`. -/
@[simp, grind =] lemma LineSkorokhodSpace.ofContinuous_apply (a b : ℝ)
    (F : C(Icc a b, C(ℝ, ℝ))) (t : Icc a b) : LineSkorokhodSpace.ofContinuous a b F t = F t := rfl

/-- Continuity of $C([a, b], C(\mathbb{R})) \to \mathscr{D}([a, b], C(\mathbb{R}))$. -/
theorem LineSkorokhodSpace.continuous_ofContinuous (a b : ℝ) :
    Continuous (LineSkorokhodSpace.ofContinuous a b) := by
  refine continuous_iff_continuousAt.mpr fun F ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k₀, hpow⟩ := exists_two_inv_pow_succ_lt (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      ((ContinuousMap.continuous_uncurry (X := Icc a b) (Y := ℝ) (Z := ℝ)).continuousAt
        (x := F)).tendsto) ((univ : Set (Icc a b)) ×ˢ Icc (-((k₀ : ℝ) + 1)) ((k₀ : ℝ) + 1))
      (isCompact_univ.prod isCompact_Icc)) (ε / 3) (by positivity)] with G hG
  exact (lineSkorokhodDist_le_of_uniform (r := ε / 3 + (2⁻¹ : ℝ) ^ (k₀ + 1)) (by positivity)
      fun t ↦ (lineCompactOpenDist_le_boxSup_add_pow k₀ (G t) (F t)).trans (add_le_add
        ((lineCompactBoxSup_le_iff (by positivity)).mpr fun x hx ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using (hG (t, x) ⟨mem_univ t, hx⟩).le) le_rfl)
    ).trans_lt (by linarith)

/-- Measurability of $C([a, b], C(\mathbb{R})) \to \mathscr{D}([a, b], C(\mathbb{R}))$. -/
lemma LineSkorokhodSpace.measurable_ofContinuous (a b : ℝ) :
    Measurable (LineSkorokhodSpace.ofContinuous a b) := (continuous_ofContinuous a b).measurable

/-- Non-vacuity witness: `LineSkorokhodSpace a b` is nontrivial whenever $a \le b$. -/
theorem LineSkorokhodSpace.nontrivial_of_le {a b : ℝ} (hab : a ≤ b) :
    Nontrivial (LineSkorokhodSpace a b) :=
  ⟨⟨0, LineSkorokhodSpace.ofContinuous a b (ContinuousMap.const _ (ContinuousMap.const ℝ 1)),
    fun h ↦ zero_ne_one
      (congrArg (fun γ : LineSkorokhodSpace a b ↦ γ ⟨a, left_mem_Icc.mpr hab⟩ 0) h)⟩⟩

/-- Positive jump witness: $\mathbf{1}_{[1/2, 1]}$ is càdlàg on $[0, 1]$ in $C(\mathbb{R})$. -/
theorem isCadlag_indicator_Ici_half :
    IsCadlag (fun t : Icc (0 : ℝ) 1 ↦
      if (1 / 2 : ℝ) ≤ t.1 then ContinuousMap.const ℝ (1 : ℝ) else 0) := by
  have hpre (s : Icc (0 : ℝ) 1) {U : Set ℝ} (hU : U ∈ 𝓝 s.1) : Subtype.val ⁻¹' U ∈ 𝓝 s :=
    (continuous_subtype_val.continuousAt (x := s)).preimage_mem_nhds hU
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · by_cases h : (1 / 2 : ℝ) ≤ s.1
    · refine tendsto_const_nhds.congr' <|
        (eventually_mem_nhdsWithin (s := Ioi s)).mono fun u (hu : s < u) ↦ by
          dsimp only; split_ifs <;> first | rfl | linarith [show s.1 < u.1 from hu]
    · refine tendsto_const_nhds.congr' <|
        (eventually_nhdsWithin_of_eventually_nhds (hpre s (Iio_mem_nhds (not_le.mp h)))).mono
          fun u (hu : u.1 < 1 / 2) ↦ by dsimp only; split_ifs <;> first | rfl | linarith
  · by_cases h : (1 / 2 : ℝ) < s.1
    · exact ⟨ContinuousMap.const ℝ (1 : ℝ), tendsto_const_nhds.congr' <|
        (eventually_nhdsWithin_of_eventually_nhds (hpre s (Ioi_mem_nhds h))).mono
          fun u (hu : 1 / 2 < u.1) ↦ by dsimp only; split_ifs <;> first | rfl | linarith⟩
    · exact ⟨0, tendsto_const_nhds.congr' <|
        (eventually_mem_nhdsWithin (s := Iio s)).mono fun u (hu : u < s) ↦ by
          dsimp only; split_ifs <;> first | rfl | linarith [show u.1 < s.1 from hu]⟩

/-- Negative witness: $\mathbf{1}_{(1/2, 1]}$ is not càdlàg on $[0, 1]$. -/
theorem not_isCadlag_indicator_Ioi_half :
    ¬ IsCadlag (fun t : Icc (0 : ℝ) 1 ↦
      if (1 / 2 : ℝ) < t.1 then ContinuousMap.const ℝ (1 : ℝ) else 0) := fun hc ↦ by
  let s : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt
    ⟨⟨1, zero_le_one, le_rfl⟩, Subtype.mk_lt_mk.mpr (by norm_num)⟩
  have h1 : Tendsto (fun t : Icc (0 : ℝ) 1 ↦
      if (1 / 2 : ℝ) < t.1 then ContinuousMap.const ℝ (1 : ℝ) else 0) (𝓝[>] s)
      (𝓝 (ContinuousMap.const ℝ (1 : ℝ))) := tendsto_const_nhds.congr' <|
    (eventually_mem_nhdsWithin (s := Ioi s)).mono fun u (hu : s < u) ↦ by
      dsimp only; split_ifs <;> first | rfl | exact absurd (show (1 / 2 : ℝ) < u.1 from hu) ‹_›
  have h0 := congrArg (fun f : C(ℝ, ℝ) ↦ f 0) (tendsto_nhds_unique h1 (hc.isRightContinuous s))
  simp [s] at h0

/-- Positive-time Skorokhod space $\mathscr{D}((0, T], C(\mathbb{R}))$ of càdlàg trajectories
$\gamma : (0, T] \to C(\mathbb{R})$. -/
def LinePosSkorokhodSpace (T : ℝ) : Type := {γ : Ioc (0 : ℝ) T → C(ℝ, ℝ) // IsCadlag γ}

/-- Function-like coercion from `LinePosSkorokhodSpace T` to functions `(0, T] → C(ℝ, ℝ)`. -/
instance instFunLikeLinePosSkorokhodSpace (T : ℝ) :
    FunLike (LinePosSkorokhodSpace T) (Ioc (0 : ℝ) T) C(ℝ, ℝ) where
  coe γ := γ.1; coe_injective _ _ h := Subtype.ext h

/-- Pointwise extensionality for `LinePosSkorokhodSpace`. -/
@[ext] lemma LinePosSkorokhodSpace.ext {T : ℝ} {γ₁ γ₂ : LinePosSkorokhodSpace T}
    (h : ∀ t : Ioc (0 : ℝ) T, γ₁ t = γ₂ t) : γ₁ = γ₂ := DFunLike.ext γ₁ γ₂ h

/-- The constant-zero trajectory in `LinePosSkorokhodSpace T`. -/
instance instZeroLinePosSkorokhodSpace (T : ℝ) : Zero (LinePosSkorokhodSpace T) :=
  ⟨⟨0, continuous_const.isCadlag⟩⟩

/-- Pointwise evaluation of `0 : LinePosSkorokhodSpace T`. -/
@[simp, grind =] lemma LinePosSkorokhodSpace.zero_apply (T : ℝ) (t : Ioc (0 : ℝ) T) :
    (0 : LinePosSkorokhodSpace T) t = 0 := rfl

/-- Restriction $\gamma|_{[\varepsilon, T]} \in \mathscr{D}([\varepsilon, T], C(\mathbb{R}))$ for
$\varepsilon > 0$. -/
def LinePosSkorokhodSpace.restrictIcc {T ε : ℝ} (hε : 0 < ε)
    (γ : LinePosSkorokhodSpace T) : LineSkorokhodSpace ε T :=
  ⟨fun t : Icc ε T ↦ γ ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩, by
    let ι : Icc ε T → Ioc (0 : ℝ) T := fun t ↦ ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩
    have hι : Continuous ι := by fun_prop
    refine ⟨fun s ↦ Tendsto.comp (γ.2.isRightContinuous (ι s))
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
          ((hι.tendsto s).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun _ ht ↦ ht)), fun s ↦ ?_⟩
    obtain ⟨l, hl⟩ := γ.2.tendsto_nhdsLT (ι s)
    exact ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
      ((hι.tendsto s).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ ht ↦ ht))⟩⟩

/-- Pointwise evaluation of `LinePosSkorokhodSpace.restrictIcc`. -/
@[simp, grind =] lemma LinePosSkorokhodSpace.restrictIcc_apply {T ε : ℝ} (hε : 0 < ε)
    (γ : LinePosSkorokhodSpace T) (t : Icc ε T) :
    γ.restrictIcc hε t = γ ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩ := rfl

/-- Stage-$m$ restriction $\gamma|_{[T/(m+2), T]} \in \mathscr{D}([T/(m+2), T], C(\mathbb{R}))$. -/
noncomputable def LinePosSkorokhodSpace.restrictStage {T : ℝ} (hT : 0 < T) (m : ℕ)
    (γ : LinePosSkorokhodSpace T) : LineSkorokhodSpace (T / ((m : ℝ) + 2)) T :=
  γ.restrictIcc (div_pos hT (by positivity))

/-- Pointwise evaluation of `LinePosSkorokhodSpace.restrictStage`. -/
@[simp, grind =] lemma LinePosSkorokhodSpace.restrictStage_apply {T : ℝ} (hT : 0 < T) (m : ℕ)
    (γ : LinePosSkorokhodSpace T) (t : Icc (T / ((m : ℝ) + 2)) T) :
    γ.restrictStage hT m t = γ ⟨t.1, ⟨(div_pos hT (by positivity)).trans_le t.2.1, t.2.2⟩⟩ := rfl

/-- Projective Skorokhod $J_1$ distance $d_{J_1, (0, T]}(\gamma_1, \gamma_2)$. -/
noncomputable def linePosSkorokhodDist (T : ℝ) (γ₁ γ₂ : LinePosSkorokhodSpace T) : ℝ :=
  if hT : 0 < T then
    ∑' m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) * min 1 (dist (γ₁.restrictStage hT m) (γ₂.restrictStage hT m))
  else 0

/-- Series formula for `linePosSkorokhodDist` when $0 < T$. -/
@[simp, grind =] lemma linePosSkorokhodDist_of_pos {T : ℝ} (hT : 0 < T)
    (γ₁ γ₂ : LinePosSkorokhodSpace T) : linePosSkorokhodDist T γ₁ γ₂ =
      ∑' m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) *
        min 1 (dist (γ₁.restrictStage hT m) (γ₂.restrictStage hT m)) := dite_eq_left hT

/-- `linePosSkorokhodDist` vanishes when $T \le 0$. -/
@[simp, grind =] lemma linePosSkorokhodDist_of_nonpos {T : ℝ} (hT : T ≤ 0)
    (γ₁ γ₂ : LinePosSkorokhodSpace T) : linePosSkorokhodDist T γ₁ γ₂ = 0 :=
  dite_eq_right (not_lt.mpr hT)

/-- Projective Skorokhod $J_1$ metric space on `ProbabilityTheory.LinePosSkorokhodSpace`. -/
noncomputable instance instMetricSpaceLinePosSkorokhodSpace (T : ℝ) :
    MetricSpace (LinePosSkorokhodSpace T) where
  dist := linePosSkorokhodDist T
  dist_self γ := by by_cases hT : 0 < T <;> simp [linePosSkorokhodDist, hT]
  dist_comm γ₁ γ₂ := by by_cases hT : 0 < T <;> simp [linePosSkorokhodDist, hT, dist_comm]
  dist_triangle γ₁ γ₂ γ₃ := by
    by_cases hT : 0 < T
    · simp only [linePosSkorokhodDist_of_pos hT]
      exact tsum_weighted_min_triangle (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg)
        (fun _ ↦ dist_nonneg) fun _ ↦ dist_triangle _ _ _
    · simp [linePosSkorokhodDist_of_nonpos (not_lt.mp hT)]
  eq_of_dist_eq_zero {γ₁ γ₂} hd := by
    ext t : 1; have hT : 0 < T := t.2.1.trans_le t.2.2
    rw [linePosSkorokhodDist_of_pos hT] at hd; obtain ⟨m, hm⟩ := exists_nat_gt (T / t.1)
    have hm_le : T / ((m : ℝ) + 2) ≤ t.1 := (div_le_iff₀ (by positivity)).mpr
      (((div_lt_iff₀ t.2.1).mp (hm.trans (by linarith))).le.trans_eq (mul_comm _ _))
    exact congrArg (fun r : LineSkorokhodSpace _ T ↦ r ⟨t.1, hm_le, t.2.2⟩)
      (dist_le_zero.mp (le_zero_of_tsum_weighted_min_eq_zero (fun _ ↦ dist_nonneg) hd m))

/-- Definitional formula for `dist` on `LinePosSkorokhodSpace T`. -/
lemma LinePosSkorokhodSpace.dist_eq (T : ℝ) (γ₁ γ₂ : LinePosSkorokhodSpace T) :
    dist γ₁ γ₂ = linePosSkorokhodDist T γ₁ γ₂ := rfl

/-- Borel measurable space on `LinePosSkorokhodSpace T`. -/
noncomputable instance instMeasurableSpaceLinePosSkorokhodSpace (T : ℝ) :
    MeasurableSpace (LinePosSkorokhodSpace T) := borel _

/-- `LinePosSkorokhodSpace T` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceLinePosSkorokhodSpace (T : ℝ) :
    BorelSpace (LinePosSkorokhodSpace T) := ⟨rfl⟩

/-- Projective truncation estimate for $d_{J_1, (0, T]}$ ($T > 0$). -/
theorem linePosSkorokhodDist_le_sum_add_pow {T : ℝ} (hT : 0 < T) (m₀ : ℕ)
    (γ₁ γ₂ : LinePosSkorokhodSpace T) :
    dist γ₁ γ₂ ≤ (∑ m ∈ Finset.range m₀,
      dist (γ₁.restrictStage hT m) (γ₂.restrictStage hT m)) + (2⁻¹ : ℝ) ^ m₀ := by
  let u : ℕ → ℝ := fun m ↦ dist (γ₁.restrictStage hT m) (γ₂.restrictStage hT m)
  rw [LinePosSkorokhodSpace.dist_eq, linePosSkorokhodDist_of_pos hT,
    ← (summable_weighted_min u fun _ ↦ dist_nonneg).sum_add_tsum_nat_add m₀]
  exact add_le_add (Finset.sum_le_sum fun _ _ ↦ (mul_le_of_le_one_left (le_min zero_le_one
      dist_nonneg) (pow_le_one₀ (by norm_num) (by norm_num))).trans (min_le_right _ _))
    (tsum_weighted_min_tail_le u (fun _ ↦ dist_nonneg) m₀)

/-- Canonical inclusion $C((0, T], C(\mathbb{R})) \to \mathscr{D}((0, T], C(\mathbb{R}))$. -/
def LinePosSkorokhodSpace.ofContinuous (T : ℝ) (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    LinePosSkorokhodSpace T := ⟨F, F.continuous.isCadlag⟩

/-- Pointwise evaluation of `LinePosSkorokhodSpace.ofContinuous`. -/
@[simp, grind =] lemma LinePosSkorokhodSpace.ofContinuous_apply (T : ℝ)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Ioc (0 : ℝ) T) :
    LinePosSkorokhodSpace.ofContinuous T F t = F t := rfl

/-- Continuity of $C((0, T], C(\mathbb{R})) \to \mathscr{D}((0, T], C(\mathbb{R}))$. -/
theorem LinePosSkorokhodSpace.continuous_ofContinuous (T : ℝ) :
    Continuous (LinePosSkorokhodSpace.ofContinuous T) := by
  refine continuous_iff_continuousAt.mpr fun F ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_cases hT : 0 < T
  · obtain ⟨m, hpow_lt⟩ := exists_two_inv_pow_succ_lt (half_pos hε)
    have hterm : ∀ k ∈ Finset.range (m + 1), ∀ᶠ G : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) in 𝓝 F,
        dist ((LinePosSkorokhodSpace.ofContinuous T G).restrictStage hT k)
          ((LinePosSkorokhodSpace.ofContinuous T F).restrictStage hT k) <
          (ε / 2) / (((m + 1 : ℕ) : ℝ) + 1) := fun k _ ↦ by
      let ι : C(Icc (T / ((k : ℝ) + 2)) T, Ioc (0 : ℝ) T) :=
        ⟨fun t ↦ ⟨t.1, ⟨(div_pos hT (by positivity)).trans_le t.2.1, t.2.2⟩⟩, by fun_prop⟩
      exact Metric.tendsto_nhds.mp (((LineSkorokhodSpace.continuous_ofContinuous _ T).comp
        (ContinuousMap.continuous_precomp ι)).continuousAt (x := F)).tendsto _ (by positivity)
    filter_upwards [(Filter.eventually_all_finset (Finset.range (m + 1))).mpr hterm] with G hG
    have hsum_le := finset_sum_range_le_of_le_div (by positivity : (0 : ℝ) ≤ ε / 2)
      fun k hk ↦ (hG k hk).le
    exact (linePosSkorokhodDist_le_sum_add_pow hT (m + 1) _ _).trans_lt (by linarith)
  · exact Eventually.of_forall fun _ ↦ by
      rw [LinePosSkorokhodSpace.dist_eq, linePosSkorokhodDist_of_nonpos (not_lt.mp hT)]; exact hε

/-- Measurability of $C((0, T], C(\mathbb{R})) \to \mathscr{D}((0, T], C(\mathbb{R}))$. -/
lemma LinePosSkorokhodSpace.measurable_ofContinuous (T : ℝ) :
    Measurable (LinePosSkorokhodSpace.ofContinuous T) := (continuous_ofContinuous T).measurable

/-- Non-vacuity witness: `LinePosSkorokhodSpace T` is nontrivial whenever $0 < T$. -/
theorem LinePosSkorokhodSpace.nontrivial_of_pos {T : ℝ} (hT : 0 < T) :
    Nontrivial (LinePosSkorokhodSpace T) :=
  ⟨⟨0, LinePosSkorokhodSpace.ofContinuous T (ContinuousMap.const _ (ContinuousMap.const ℝ 1)),
    fun h ↦ zero_ne_one (congrArg (fun γ : LinePosSkorokhodSpace T ↦ γ ⟨T, hT, le_rfl⟩ 0) h)⟩⟩

end SkorokhodMetricAndSpaces

/-! ### Skorokhod tightness, convergence in probability, and convergence in law -/

section TightnessAndWeakConvergence

/-- $\delta$-sparse partition predicate on $[a, b]$: $p_0 = a$, $p_m = b$, $p$ is nondecreasing
(strictly increasing when $a < b$), and $p_{i+1} - p_i > \delta$ for all $0 \le i < m - 1$. -/
def IsIntervalSparsePartition (a b δ : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) : Prop :=
  p 0 = a ∧ p (Fin.last m) = b ∧ (∀ i : Fin m, p i.castSucc ≤ p i.succ) ∧
    (a < b → StrictMono p) ∧ ∀ i : Fin m, (i : ℕ) + 1 < m → δ < p i.succ - p i.castSucc

/-- Definitional characterization of `IsIntervalSparsePartition`. -/
@[simp, grind =] lemma isIntervalSparsePartition_iff (a b δ : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) :
    IsIntervalSparsePartition a b δ m p ↔
      p 0 = a ∧ p (Fin.last m) = b ∧ (∀ i : Fin m, p i.castSucc ≤ p i.succ) ∧
        (a < b → StrictMono p) ∧
        ∀ i : Fin m, (i : ℕ) + 1 < m → δ < p i.succ - p i.castSucc := Iff.rfl

/-- The trivial one-subinterval partition `![a, b]` is $\delta$-sparse for every $\delta \in
\mathbb{R}$ when $a \le b$. -/
lemma isIntervalSparsePartition_one {a b : ℝ} (hab : a ≤ b) (δ : ℝ) :
    IsIntervalSparsePartition a b δ 1 ![a, b] :=
  ⟨rfl, rfl, fun i ↦ by fin_cases i; exact hab,
    fun hlt i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i hi ↦ absurd hi (by omega)⟩

/-- Positive witness: $![0, 1/2, 1]$ is a $(1/4)$-sparse partition of $[0, 1]$. -/
theorem isIntervalSparsePartition_two_unit :
    IsIntervalSparsePartition 0 1 (1 / 4) 2 ![0, 1 / 2, 1] :=
  ⟨rfl, rfl, fun i ↦ by fin_cases i <;> norm_num,
    fun _ i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num,
    fun i hi ↦ by have : i = 0 := Fin.ext (by omega); subst this; norm_num⟩

/-- Non-tautology witness: $![0, 1/2, 1]$ fails `IsIntervalSparsePartition` at $\delta = 2$. -/
theorem not_isIntervalSparsePartition_two_unit_large :
    ¬ IsIntervalSparsePartition 0 1 2 2 ![0, 1 / 2, 1] :=
  fun h ↦ by have h0 := h.2.2.2.2 0 (by decide); norm_num at h0

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]

/-- Skorokhod $J_1$ tightness predicate on $[a, b]$: uniform compact-space-time boundedness,
spatial equicontinuity on compacts, and sparse-partition oscillation tightness. -/
def IsLineSkorokhodTightSeqOn (a b : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    (X : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b) : Prop :=
  (∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ M ≥ (0 : ℝ), ∀ᶠ N in atTop,
    (P N).real {om | ∃ (t : Icc a b) (x : ℝ), |x| ≤ K ∧ M < |X N om t x|} < ε) ∧
  (∀ K : ℝ, 0 < K → ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ δ > (0 : ℝ), ∀ᶠ N in atTop,
    (P N).real {om | ∃ (t : Icc a b) (x y : ℝ),
      |x| ≤ K ∧ |y| ≤ K ∧ |x - y| ≤ δ ∧ η < |X N om t x - X N om t y|} < ε) ∧
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ δ > (0 : ℝ), ∀ᶠ N in atTop,
    (P N).real {om | ¬ ∃ (m : ℕ) (p : Fin (m + 1) → ℝ),
      IsIntervalSparsePartition a b δ m p ∧
        ∀ (i : Fin m) (s u : Icc a b),
          s.1 ∈ Ico (p i.castSucc) (p i.succ) → u.1 ∈ Ico (p i.castSucc) (p i.succ) →
          lineCompactOpenDist (X N om s) (X N om u) ≤ η} < ε

/-- Positive witness: for $a \le b$, $(t, x) \mapsto x$ satisfies `IsLineSkorokhodTightSeqOn`. -/
theorem isLineSkorokhodTightSeqOn_const_id {a b : ℝ} (hab : a ≤ b)
    (P : ∀ N : ℕ, Measure (Ω N)) :
    IsLineSkorokhodTightSeqOn a b P (fun _ _ ↦ LineSkorokhodSpace.ofContinuous a b
      (ContinuousMap.const (Icc a b) (ContinuousMap.id ℝ))) := by
  have he {N : ℕ} {s : Set (Ω N)} {ε : ℝ} (hε : 0 < ε) (hs : s = ∅) : (P N).real s < ε := by
    rw [hs, measureReal_empty]; exact hε
  refine ⟨fun K hK ε hε ↦ ⟨K, hK.le, Eventually.of_forall fun _ ↦ he hε <|
      eq_empty_of_forall_notMem fun _ ⟨_, _, hx, hgt⟩ ↦ not_lt.mpr hx hgt⟩,
    fun K _ η hη ε hε ↦ ⟨η, hη, Eventually.of_forall fun _ ↦ he hε <|
      eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, hxy, hgt⟩ ↦ not_lt.mpr hxy hgt⟩,
    fun η hη ε hε ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ he hε <|
      eq_empty_of_forall_notMem fun _ hnot ↦
        hnot ⟨1, ![a, b], isIntervalSparsePartition_one hab 1, fun _ _ _ _ _ ↦ by simp [hη.le]⟩⟩⟩

/-- Non-tautology witness: $X^{(N)}_t(x) = N$ fails `IsLineSkorokhodTightSeqOn` on $[0, 1]$. -/
theorem not_isLineSkorokhodTightSeqOn_natCast (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    ¬ IsLineSkorokhodTightSeqOn 0 1 P (fun N _ ↦ LineSkorokhodSpace.ofContinuous 0 1
      (ContinuousMap.const (Icc (0 : ℝ) 1) (ContinuousMap.const ℝ (N : ℝ)))) := by
  rintro ⟨hbdd, _⟩
  obtain ⟨M, _, hM⟩ := hbdd 1 zero_lt_one (1 / 2) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hM; obtain ⟨N₂, hN₂⟩ := exists_nat_gt M
  let N := max N₁ N₂; have hlt := hN₁ N (le_max_left N₁ N₂)
  dsimp only [LineSkorokhodSpace.ofContinuous_apply, ContinuousMap.const_apply] at hlt
  rw [show {om : Ω N | ∃ (_ : Icc (0 : ℝ) 1) (x : ℝ), |x| ≤ 1 ∧ M < |(N : ℝ)|} = univ from
    eq_univ_of_forall fun _ ↦ ⟨⟨0, le_rfl, zero_le_one⟩, 0, by simp, hN₂.trans_le
      (by rw [abs_of_nonneg (Nat.cast_nonneg N)]; exact_mod_cast le_max_right N₁ N₂)⟩,
    probReal_univ] at hlt; linarith

/-- Convergence in probability $X_N \xrightarrow{\mathbb{P}_N} c$ across varying measure spaces. -/
def TendstoProbSeq (P : ∀ N : ℕ, Measure (Ω N)) (X : ∀ N : ℕ, Ω N → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦ (P N).real {om : Ω N | δ < |X N om - c|}) atTop (𝓝 0)

/-- Definitional characterization of `TendstoProbSeq`. -/
@[simp, grind =] lemma tendstoProbSeq_iff (P : ∀ N : ℕ, Measure (Ω N))
    (X : ∀ N : ℕ, Ω N → ℝ) (c : ℝ) : TendstoProbSeq P X c ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ ↦ (P N).real {om : Ω N | δ < |X N om - c|}) atTop (𝓝 0) := Iff.rfl

/-- Positive witness: $(N + 1)^{-1} \xrightarrow{\mathbb{P}_N} 0$. -/
theorem tendstoProbSeq_inv_succ (P : ∀ N : ℕ, Measure (Ω N)) :
    TendstoProbSeq P (fun N _ ↦ ((N : ℝ) + 1)⁻¹) 0 := by
  intro δ hδ; obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [show {om : Ω N | δ < |((N : ℝ) + 1)⁻¹ - 0|} = ∅ from
    eq_empty_of_forall_notMem fun _ hgt ↦ by
      simp only [mem_ofPred, sub_zero, abs_of_pos (by positivity : 0 < ((N : ℝ) + 1)⁻¹)] at hgt
      have hle : ((N : ℝ) + 1)⁻¹ ≤ δ := (inv_le_comm₀ (by positivity) hδ).mpr
        (hN₀.le.trans (by exact_mod_cast hN.trans (Nat.le_succ N)))
      linarith, measureReal_empty]

/-- Non-tautology witness: the constant $1$ sequence does not converge in probability to $0$. -/
theorem not_tendstoProbSeq_const_one_zero (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] : ¬ TendstoProbSeq P (fun _ _ ↦ 1) 0 := fun h ↦ by
  have h1 := h (1 / 2) (by norm_num)
  rw [show (fun N : ℕ ↦ (P N).real {om : Ω N | (1 / 2 : ℝ) < |(1 : ℝ) - 0|}) = fun _ ↦ 1 by
    ext N; rw [show {om : Ω N | (1 / 2 : ℝ) < |(1 : ℝ) - 0|} = univ from
      eq_univ_of_forall fun _ ↦ by norm_num, probReal_univ]] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- Weak convergence in law of random elements $X_N : \Omega_N \to M$ across varying probability
spaces $(\Omega_N, \mathbb{P}_N)$. -/
def TendstoInLawSeq (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (X : ∀ N : ℕ, Ω N → M) (μ : ProbabilityMeasure M) : Prop :=
  (∀ N, AEMeasurable (X N) (P N)) ∧
    Tendsto (fun N : ℕ ↦ ((P N).map (X N)).toProbabilityMeasure) atTop (𝓝 μ)

/-- Bounded-continuous-function test characterization of `TendstoInLawSeq`. -/
lemma tendstoInLawSeq_iff (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (X : ∀ N : ℕ, Ω N → M) (μ : ProbabilityMeasure M) :
    TendstoInLawSeq P X μ ↔ (∀ N, AEMeasurable (X N) (P N)) ∧
      ∀ f : BoundedContinuousFunction M ℝ,
        Tendsto (fun N : ℕ ↦ ∫ om, f (X N om) ∂P N) atTop (𝓝 (∫ x, f x ∂μ)) :=
  and_congr_right fun hX ↦ ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.trans <|
    forall_congr' fun f ↦ tendsto_congr fun N ↦
      integral_map (hX N) f.continuous.aestronglyMeasurable

/-- Any weak subsequential limit of a sequence satisfying `TendstoInLawSeq` equals the full limit
(when `ProbabilityMeasure M` is Hausdorff). -/
lemma TendstoInLawSeq.eq_of_subseq [T2Space (ProbabilityMeasure M)] {P : ∀ N : ℕ, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N : ℕ, Ω N → M} {μ ν : ProbabilityMeasure M}
    (h : TendstoInLawSeq P X μ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun k ↦ ((P (φ k)).map (X (φ k))).toProbabilityMeasure) atTop (𝓝 ν)) :
    ν = μ := tendsto_nhds_unique hν (h.2.comp hφ.tendsto_atTop)

end TightnessAndWeakConvergence

/-! ### Piecewise-linear spatial interpolation from `ℤ` to `C(ℝ, ℝ)` -/

section SpatialLinearInterpolation

/-- Continuity of unit-scale piecewise-linear interpolation of $u : \mathbb{Z} \to \mathbb{R}$. -/
theorem continuous_unitSpatialLinearInterpFun (u : ℤ → ℝ) :
    Continuous (fun y : ℝ ↦ (1 - Int.fract y) * u ⌊y⌋ + Int.fract y * u (⌊y⌋ + 1)) := by
  let aff (k : ℤ) (y : ℝ) : ℝ := (1 - (y - (k : ℝ))) * u k + (y - (k : ℝ)) * u (k + 1)
  have haff (k : ℤ) : Continuous (aff k) := by fun_prop
  have heq {k : ℤ} {y : ℝ} (h1 : (k : ℝ) ≤ y) (h2 : y < (k : ℝ) + 1) :
      aff k y = (1 - Int.fract y) * u ⌊y⌋ + Int.fract y * u (⌊y⌋ + 1) := by
    simp [aff, Int.fract, Int.floor_eq_iff.mpr ⟨h1, h2⟩]
  rw [continuous_iff_continuousAt]; intro y₀; set m : ℤ := ⌊y₀⌋
  rcases eq_or_lt_of_le (Int.floor_le y₀) with hy₀ | hy₀
  · rw [← hy₀, continuousAt_iff_continuous_left'_right']; refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, show (1 - Int.fract (m : ℝ)) * u ⌊(m : ℝ)⌋ +
          Int.fract (m : ℝ) * u (⌊(m : ℝ)⌋ + 1) = aff (m - 1) m by simp [aff, Int.fract_intCast]]
      exact (haff (m - 1)).continuousAt.continuousWithinAt.tendsto.congr' <|
        Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith : (m : ℝ) - 1 < m)) fun _ h ↦
          heq (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])
    · rw [ContinuousWithinAt, show (1 - Int.fract (m : ℝ)) * u ⌊(m : ℝ)⌋ +
          Int.fract (m : ℝ) * u (⌊(m : ℝ)⌋ + 1) = aff m m by simp [aff, Int.fract_intCast]]
      exact (haff m).continuousAt.continuousWithinAt.tendsto.congr' <|
        Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith : (m : ℝ) < m + 1)) fun _ h ↦
          heq h.1.le h.2
  · exact ((haff m).continuousAt (x := y₀)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (Ioo_mem_nhds hy₀ (Int.lt_floor_add_one y₀)) fun _ h ↦
        (heq h.1.le h.2).symm

/-- Unit-scale piecewise-linear interpolation $\mathcal{I}_1(u) \in C(\mathbb{R}, \mathbb{R})$
interpolating $u : \mathbb{Z} \to \mathbb{R}$ linearly between consecutive integers. -/
noncomputable def unitSpatialLinearInterp (u : ℤ → ℝ) : C(ℝ, ℝ) :=
  ⟨fun y : ℝ ↦ (1 - Int.fract y) * u ⌊y⌋ + Int.fract y * u (⌊y⌋ + 1),
    continuous_unitSpatialLinearInterpFun u⟩

/-- Pointwise evaluation of `unitSpatialLinearInterp`. -/
@[simp, grind =] lemma unitSpatialLinearInterp_apply (u : ℤ → ℝ) (y : ℝ) :
    unitSpatialLinearInterp u y = (1 - Int.fract y) * u ⌊y⌋ + Int.fract y * u (⌊y⌋ + 1) := rfl

/-- `unitSpatialLinearInterp` reproduces $u$ at integer points. -/
lemma unitSpatialLinearInterp_intCast (u : ℤ → ℝ) (k : ℤ) :
    unitSpatialLinearInterp u (k : ℝ) = u k := by simp [Int.fract_intCast]

/-- `unitSpatialLinearInterp` sends constant sequences to constant functions. -/
@[simp] lemma unitSpatialLinearInterp_const (c : ℝ) :
    unitSpatialLinearInterp (fun _ : ℤ ↦ c) = ContinuousMap.const ℝ c := by ext y; simp; ring

/-- `unitSpatialLinearInterp` sends $0$ to $0$. -/
@[simp, grind =] lemma unitSpatialLinearInterp_zero : unitSpatialLinearInterp 0 = 0 := by
  ext y; simp

/-- Additivity of `unitSpatialLinearInterp`. -/
lemma unitSpatialLinearInterp_add (u v : ℤ → ℝ) :
    unitSpatialLinearInterp (u + v) = unitSpatialLinearInterp u + unitSpatialLinearInterp v := by
  ext y; simp only [unitSpatialLinearInterp_apply, Pi.add_apply, ContinuousMap.add_apply]; ring

/-- Scalar homogeneity of `unitSpatialLinearInterp`. -/
lemma unitSpatialLinearInterp_smul (c : ℝ) (u : ℤ → ℝ) :
    unitSpatialLinearInterp (c • u) = c • unitSpatialLinearInterp u := by
  ext y; simp only [unitSpatialLinearInterp_apply, Pi.smul_apply, ContinuousMap.smul_apply,
    smul_eq_mul]; ring

/-- Convexity bound for unit-scale piecewise-linear interpolation. -/
theorem abs_unitSpatialLinearInterp_sub_le (u v : ℤ → ℝ) (y : ℝ) :
    |unitSpatialLinearInterp u y - unitSpatialLinearInterp v y| ≤
      max |u ⌊y⌋ - v ⌊y⌋| |u (⌊y⌋ + 1) - v (⌊y⌋ + 1)| := by
  have hθ0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hθ1 : 0 ≤ 1 - Int.fract y := sub_nonneg.mpr (Int.fract_lt_one y).le
  rw [show unitSpatialLinearInterp u y - unitSpatialLinearInterp v y =
      (1 - Int.fract y) * (u ⌊y⌋ - v ⌊y⌋) + Int.fract y * (u (⌊y⌋ + 1) - v (⌊y⌋ + 1)) by
        simp only [unitSpatialLinearInterp_apply]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
  linarith [mul_le_mul_of_nonneg_left (le_max_left |u ⌊y⌋ - v ⌊y⌋| |u (⌊y⌋ + 1) - v (⌊y⌋ + 1)|) hθ1,
    mul_le_mul_of_nonneg_left (le_max_right |u ⌊y⌋ - v ⌊y⌋| |u (⌊y⌋ + 1) - v (⌊y⌋ + 1)|) hθ0]

/-- Macroscopic spatial linear interpolation $\mathcal{I}_N(u) \in C(\mathbb{R}, \mathbb{R})$ at
scale $N \ge 1$ (and $0$ at $N = 0$). -/
noncomputable def spatialLinearInterp (N : ℕ) (u : ℤ → ℝ) : C(ℝ, ℝ) :=
  if N = 0 then 0 else (unitSpatialLinearInterp u).comp ⟨fun x : ℝ ↦ (N : ℝ) * x, by fun_prop⟩

/-- `spatialLinearInterp` vanishes at scale $N = 0$. -/
@[simp, grind =] lemma spatialLinearInterp_zero_scale (u : ℤ → ℝ) :
    spatialLinearInterp 0 u = 0 := rfl

/-- Pointwise evaluation of `spatialLinearInterp` for $N \ne 0$. -/
@[simp, grind =] lemma spatialLinearInterp_apply_of_ne_zero {N : ℕ} (hN : N ≠ 0) (u : ℤ → ℝ)
    (x : ℝ) : spatialLinearInterp N u x =
      (1 - Int.fract ((N : ℝ) * x)) * u ⌊(N : ℝ) * x⌋ +
        Int.fract ((N : ℝ) * x) * u (⌊(N : ℝ) * x⌋ + 1) := by simp [spatialLinearInterp, hN]

/-- `spatialLinearInterp` sends $0$ to $0$. -/
@[simp, grind =] lemma spatialLinearInterp_zero (N : ℕ) : spatialLinearInterp N 0 = 0 := by
  by_cases hN : N = 0 <;> ext x <;> simp [hN]

/-- Additivity of `spatialLinearInterp`. -/
lemma spatialLinearInterp_add (N : ℕ) (u v : ℤ → ℝ) :
    spatialLinearInterp N (u + v) = spatialLinearInterp N u + spatialLinearInterp N v := by
  by_cases hN : N = 0 <;> [ (subst hN; simp) ; (ext x; simp [spatialLinearInterp, hN,
    unitSpatialLinearInterp_add]) ]

/-- Scalar homogeneity of `spatialLinearInterp`. -/
lemma spatialLinearInterp_smul (N : ℕ) (c : ℝ) (u : ℤ → ℝ) :
    spatialLinearInterp N (c • u) = c • spatialLinearInterp N u := by
  by_cases hN : N = 0 <;> [ (subst hN; simp) ; (ext x; simp [spatialLinearInterp, hN,
    unitSpatialLinearInterp_smul]) ]

/-- `spatialLinearInterp N` reproduces $u(k)$ at lattice grid points $k / N$ ($N \ne 0$). -/
lemma spatialLinearInterp_div_intCast {N : ℕ} (hN : N ≠ 0) (u : ℤ → ℝ) (k : ℤ) :
    spatialLinearInterp N u ((k : ℝ) / (N : ℝ)) = u k := by
  rw [spatialLinearInterp_apply_of_ne_zero hN, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
  simp [Int.fract_intCast]

/-- Convexity lattice-window bound for macroscopic spatial linear interpolation. -/
theorem abs_spatialLinearInterp_sub_le (N : ℕ) {K B : ℝ} (hB : 0 ≤ B)
    (u v : ℤ → ℝ) (huv : ∀ y : ℤ, |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 → |u y - v y| ≤ B)
    {x : ℝ} (hx : |x| ≤ K) :
    |spatialLinearInterp N u x - spatialLinearInterp N v x| ≤ B := by
  by_cases hN : N = 0
  · subst hN; simp [hB]
  · set m : ℤ := ⌊(N : ℝ) * x⌋; set R : ℤ := (Nat.ceil (K * (N : ℝ)) : ℤ)
    rcases abs_le.mp (show |(N : ℝ) * x| ≤ (R : ℝ) by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), mul_comm]
      exact (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg N)).trans (Nat.le_ceil _)) with ⟨h1, h2⟩
    have hm_le : m ≤ R := Int.cast_le.mp ((Int.floor_le _).trans h2)
    have hm_gt : -R - 1 < m := Int.cast_lt.mp (show ((-R - 1 : ℤ) : ℝ) < (m : ℝ) by
      push_cast; linarith [Int.sub_one_lt_floor ((N : ℝ) * x), h1])
    simpa [spatialLinearInterp, hN] using
      (abs_unitSpatialLinearInterp_sub_le u v ((N : ℝ) * x)).trans
        (max_le (huv m (abs_le.mpr ⟨by omega, by omega⟩))
          (huv (m + 1) (abs_le.mpr ⟨by omega, by omega⟩)))

end SpatialLinearInterpolation

/-! ### Metric Slutsky transfer and compact-space-time perturbation stability -/

section PerturbationStability

private lemma abs_integral_map_sub_le_of_lipschitzWith {M Ω : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → M} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : M → ℝ} {C : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C)
    {L : NNReal} (hL : LipschitzWith L f) {η : ℝ} (hη : 0 < η) :
    |∫ x, f x ∂P.map U - ∫ x, f x ∂P.map V| ≤
      (L : ℝ) * η + max C 0 * P.real {om | η < dist (U om) (V om)} := by
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra he; have := not_nonempty_iff.mp he
    exact zero_ne_one (α := ENNReal) <| by
      simpa [eq_empty_of_isEmpty (univ : Set Ω)] using (measure_univ : P univ = 1)
  have h_int (W : Ω → M) (hW : AEMeasurable W P) : Integrable (fun om ↦ f (W om)) P :=
    Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (|f (U ω₀)| + max C 0) (ae_of_all _ fun om ↦ by
        rw [Real.norm_eq_abs]
        linarith [show |f (W om) - f (U ω₀)| ≤ C by simpa [Real.dist_eq] using hC (W om) (U ω₀),
          abs_sub_abs_le_abs_sub (f (W om)) (f (U ω₀)), le_max_left C 0])
  have hg : Integrable (fun om ↦ |f (U om) - f (V om)|) P := ((h_int U hU).sub (h_int V hV)).abs
  let A : Set Ω := {om | (L : ℝ) * η < |f (U om) - f (V om)|}
  have hAm : NullMeasurableSet A P :=
    nullMeasurableSet_lt aemeasurable_const hg.aestronglyMeasurable.aemeasurable
  have hAsub : A ⊆ {om | η < dist (U om) (V om)} := fun om hA ↦ by
    by_contra hnot
    linarith [show |f (U om) - f (V om)| ≤ (L : ℝ) * dist (U om) (V om) by
        simpa [Real.dist_eq] using hL.dist_le_mul (U om) (V om),
      mul_le_mul_of_nonneg_left (not_lt.mp hnot) L.coe_nonneg,
      show (L : ℝ) * η < |f (U om) - f (V om)| from hA]
  rw [integral_map hU hL.continuous.aestronglyMeasurable,
    integral_map hV hL.continuous.aestronglyMeasurable,
    ← integral_sub (h_int U hU) (h_int V hV), ← Real.norm_eq_abs]
  calc ‖∫ om, f (U om) - f (V om) ∂P‖
    _ ≤ (∫ om in A, |f (U om) - f (V om)| ∂P) + ∫ om in Aᶜ, |f (U om) - f (V om)| ∂P := by
        rw [integral_add_compl₀ hAm hg]
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun om ↦ f (U om) - f (V om))
    _ ≤ (∫ _ in A, max C 0 ∂P) + ∫ _ in Aᶜ, (L : ℝ) * η ∂P := add_le_add
        (setIntegral_mono hg.integrableOn integrableOn_const fun om ↦
          (show |f (U om) - f (V om)| ≤ C by simpa [Real.dist_eq] using hC (U om) (V om)).trans
            (le_max_left C 0))
        (setIntegral_mono_on₀ hg.integrableOn integrableOn_const hAm.compl fun _ hom ↦
          not_lt.mp hom)
    _ ≤ (L : ℝ) * η + max C 0 * P.real {om | η < dist (U om) (V om)} := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
          smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hAsub) (le_max_right C 0),
          mul_le_mul_of_nonneg_left (measureReal_le_one (μ := P) (s := Aᶜ))
            (by positivity : (0 : ℝ) ≤ (L : ℝ) * η)]

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]

private lemma eventually_probReal_lt_of_subset_union {P : ∀ N : ℕ, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {A B C : ∀ N : ℕ, Set (Ω N)} {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ᶠ N in atTop, (P N).real (B N) < ε / 2)
    (hC : Tendsto (fun N ↦ (P N).real (C N)) atTop (𝓝 0))
    (hsub : ∀ N, A N ⊆ B N ∪ C N) : ∀ᶠ N in atTop, (P N).real (A N) < ε := by
  filter_upwards [hB, (Metric.tendsto_nhds.mp hC) (ε / 2) (half_pos hε)] with N h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2
  linarith [(measureReal_mono (μ := P N) (hsub N)).trans (measureReal_union_le (B N) (C N))]

/-- Generic metric Slutsky weak-convergence transfer across varying probability spaces
$(\Omega_N, \mathbb{P}_N)$ when $\mathbb{P}_N(d(U_N, V_N) > \eta) \to 0$ for every $\eta > 0$. -/
theorem tendsto_probabilityMeasure_of_dist_prob_zero {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : ∀ N : ℕ, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {U V : ∀ N : ℕ, Ω N → M}
    (hU : ∀ N, AEMeasurable (U N) (P N)) (hV : ∀ N, AEMeasurable (V N) (P N))
    {μ : ProbabilityMeasure M}
    (hlimV : Tendsto (fun N : ℕ ↦ ((P N).map (V N)).toProbabilityMeasure) atTop (𝓝 μ))
    (hdist : ∀ η : ℝ, 0 < η →
      Tendsto (fun N : ℕ ↦ (P N).real {om | η < dist (U N om) (V N om)}) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ((P N).map (U N)).toProbabilityMeasure) atTop (𝓝 μ) := by
  refine MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun f ⟨C, hC⟩ ⟨L, hL⟩ ↦ ?_
  have hfV := MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mp hlimV f ⟨C, hC⟩ ⟨L, hL⟩
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  let η : ℝ := δ / (3 * ((L : ℝ) + 1)); have hη_pos : 0 < η := div_pos hδ (by positivity)
  have hLη : (L : ℝ) * η < δ / 2 := by
    have hle : (L : ℝ) / (3 * ((L : ℝ) + 1)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [L.coe_nonneg]
    linarith [show (L : ℝ) * η = δ * ((L : ℝ) / (3 * ((L : ℝ) + 1))) by dsimp [η]; ring,
      mul_le_mul_of_nonneg_left hle hδ.le]
  filter_upwards [Metric.tendsto_nhds.mp (by simpa only [mul_zero] using
      (tendsto_const_nhds (x := max C 0)).mul (hdist η hη_pos)) (δ / 4) (by positivity),
    Metric.tendsto_nhds.mp hfV (δ / 4) (by positivity)] with N hk1 hk2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1; rw [Real.dist_eq] at hk2 ⊢
  have hpert := abs_integral_map_sub_le_of_lipschitzWith (hU N) (hV N) hC hL hη_pos
  have htri := abs_sub_le (∫ x, f x ∂(P N).map (U N)) (∫ x, f x ∂(P N).map (V N)) (∫ x, f x ∂μ)
  change |∫ x, f x ∂(P N).map (U N) - ∫ x, f x ∂μ| < δ
  change |∫ x, f x ∂(P N).map (V N) - ∫ x, f x ∂μ| < δ / 4 at hk2; linarith

variable (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]

private lemma tendsto_probReal_copen_of_box {a b : ℝ}
    {YPath ZPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b}
    (hbox : ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc a b) (x : ℝ),
        |x| ≤ K ∧ δ < |ZPath N om t x - YPath N om t x|}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t : Icc a b,
      η < lineCompactOpenDist (ZPath N om t) (YPath N om t)}) atTop (𝓝 0) := by
  obtain ⟨k₀, hpow⟩ := exists_two_inv_pow_succ_lt (half_pos hη)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono ?_)
    (hbox ((k₀ : ℝ) + 1) (η / 2) (by positivity) (half_pos hη))
  rintro om ⟨t, hgt⟩; simp only [mem_ofPred]; by_contra! hle
  have hbox_le : lineCompactBoxSup ((k₀ : ℝ) + 1) (ZPath N om t) (YPath N om t) ≤ η / 2 :=
    (lineCompactBoxSup_le_iff (by positivity)).mpr fun x hx ↦ hle t x (abs_le.mpr hx)
  linarith [lineCompactOpenDist_le_boxSup_add_pow k₀ (ZPath N om t) (YPath N om t)]

/-- Compact-box sup-error convergence in probability implies Skorokhod $J_1$ distance convergence
to $0$ in probability. -/
theorem tendsto_probReal_lineSkorokhodDist_of_compact_box {a b : ℝ}
    {YPath ZPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b}
    (hbox : ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc a b) (x : ℝ),
        |x| ≤ K ∧ δ < |ZPath N om t x - YPath N om t x|}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ (P N).real {om | η < dist (ZPath N om) (YPath N om)}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono ?_)
    (tendsto_probReal_copen_of_box P hbox hη)
  intro om hgt; simp only [mem_ofPred] at hgt ⊢; by_contra! hle
  linarith [show dist (ZPath N om) (YPath N om) ≤ η from lineSkorokhodDist_le_of_uniform hη.le hle]

/-- Compact-box perturbation stability of Skorokhod tightness and weak convergence in law on
$\mathscr{D}([a, b], C(\mathbb{R}))$. -/
theorem skorokhod_interval_tight_and_tendsto_of_compact_box {a b : ℝ}
    {YPath ZPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b}
    (hZ_meas : ∀ N, AEMeasurable (ZPath N) (P N))
    (hY_tight : IsLineSkorokhodTightSeqOn a b P YPath)
    {μ : ProbabilityMeasure (LineSkorokhodSpace a b)} (hY_lim : TendstoInLawSeq P YPath μ)
    (hbox : ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc a b) (x : ℝ),
        |x| ≤ K ∧ δ < |ZPath N om t x - YPath N om t x|}) atTop (𝓝 0)) :
    IsLineSkorokhodTightSeqOn a b P ZPath ∧ TendstoInLawSeq P ZPath μ := by
  refine ⟨⟨fun K hK ε hε ↦ ?_, fun K hK η hη ε hε ↦ ?_, fun η hη ε hε ↦ ?_⟩, hZ_meas,
    tendsto_probabilityMeasure_of_dist_prob_zero hZ_meas hY_lim.1 hY_lim.2
      fun _ hη ↦ tendsto_probReal_lineSkorokhodDist_of_compact_box P hbox hη⟩
  · obtain ⟨M, _, hYM⟩ := hY_tight.1 K hK (ε / 2) (half_pos hε)
    refine ⟨M + 1, by linarith, eventually_probReal_lt_of_subset_union hε hYM
      (hbox K 1 hK zero_lt_one) fun N om ⟨t, x, hx, hgt⟩ ↦ ?_⟩
    by_cases hy : M < |YPath N om t x|
    · exact Or.inl ⟨t, x, hx, hy⟩
    · exact Or.inr ⟨t, x, hx, by
        linarith [abs_sub_abs_le_abs_sub (ZPath N om t x) (YPath N om t x), not_lt.mp hy]⟩
  · obtain ⟨δ, hδ, hYδ⟩ := hY_tight.2.1 K hK (η / 2) (half_pos hη) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, eventually_probReal_lt_of_subset_union hε hYδ
      (hbox K (η / 4) hK (by positivity)) fun N om ⟨t, x, y, hx, hy, hxy, hgt⟩ ↦ ?_⟩
    by_cases hY_osc : η / 2 < |YPath N om t x - YPath N om t y|
    · exact Or.inl ⟨t, x, y, hx, hy, hxy, hY_osc⟩
    · refine Or.inr ?_; simp only [mem_ofPred]; by_contra! hnot
      have h2 := abs_sub_le (YPath N om t x) (YPath N om t y) (ZPath N om t y)
      rw [abs_sub_comm (YPath N om t y) (ZPath N om t y)] at h2
      linarith [abs_sub_le (ZPath N om t x) (YPath N om t x) (ZPath N om t y),
        not_lt.mp hY_osc, hnot t x hx, hnot t y hy]
  · obtain ⟨δ, hδ, hYδ⟩ := hY_tight.2.2 (η / 2) (half_pos hη) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, eventually_probReal_lt_of_subset_union hε hYδ
      (tendsto_probReal_copen_of_box P hbox (by positivity : 0 < η / 4)) fun N om hnotZ ↦ ?_⟩
    by_cases hY_ok : ∃ (m : ℕ) (p : Fin (m + 1) → ℝ), IsIntervalSparsePartition a b δ m p ∧
        ∀ (i : Fin m) (s u : Icc a b), s.1 ∈ Ico (p i.castSucc) (p i.succ) →
          u.1 ∈ Ico (p i.castSucc) (p i.succ) →
          lineCompactOpenDist (YPath N om s) (YPath N om u) ≤ η / 2
    · refine Or.inr ?_; simp only [mem_ofPred]; by_contra! hle
      rcases hY_ok with ⟨m, p, hp, hosc⟩; refine hnotZ ⟨m, p, hp, fun i s u hs hu ↦ ?_⟩
      have ht2 := lineCompactOpenDist_triangle (YPath N om s) (YPath N om u) (ZPath N om u)
      rw [lineCompactOpenDist_comm (YPath N om u) (ZPath N om u)] at ht2
      linarith [lineCompactOpenDist_triangle (ZPath N om s) (YPath N om s) (ZPath N om u),
        hle s, hle u, hosc i s u hs hu]
    · exact Or.inl hY_ok

private lemma tendsto_probReal_box_of_compact_perturbation {a b : ℝ}
    {Y Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {YPath ZPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b}
    (hY_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Icc a b,
      YPath N om t = spatialLinearInterp N (Y N t.1 · om))
    (hZ_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Icc a b,
      ZPath N om t = spatialLinearInterp N (Z N t.1 · om))
    (hpert : ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc a b, ∃ y : ℤ,
        |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 ∧ δ < |Z N t y om - Y N t y om|}) atTop (𝓝 0))
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc a b) (x : ℝ),
      |x| ≤ K ∧ δ < |ZPath N om t x - YPath N om t x|}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hpert K δ hK hδ)
  filter_upwards [hY_eq, hZ_eq] with N hYN hZN
  let E : Set (Ω N) := {om | (∀ t : Icc a b, YPath N om t = spatialLinearInterp N (Y N t.1 · om)) ∧
    ∀ t : Icc a b, ZPath N om t = spatialLinearInterp N (Z N t.1 · om)}
  have hsub : {om | ∃ (t : Icc a b) (x : ℝ), |x| ≤ K ∧ δ < |ZPath N om t x - YPath N om t x|} ⊆
      Eᶜ ∪ {om | ∃ t ∈ Icc a b, ∃ y : ℤ,
        |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 ∧ δ < |Z N t y om - Y N t y om|} := by
    rintro om ⟨t, x, hx, hgt⟩; by_cases hE : om ∈ E
    · refine Or.inr ?_; simp only [mem_ofPred]; by_contra! hle
      have hbd := abs_spatialLinearInterp_sub_le N hδ.le (Z N t.1 · om) (Y N t.1 · om)
        (fun y hy ↦ hle t.1 t.2 y hy) hx
      rw [← hE.2 t, ← hE.1 t] at hbd; linarith
    · exact Or.inl hE
  simpa [Measure.real_def, show (P N) Eᶜ = 0 from hYN.and hZN] using
    (measureReal_mono (μ := P N) hsub).trans (measureReal_union_le _ _)

/-- Interval Skorokhod tightness and weak-convergence stability under high-probability compact
lattice perturbations on $[a, b]$. -/
theorem skorokhod_interval_tight_and_tendsto_of_compact_perturbation {a b : ℝ}
    {Y Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {YPath ZPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace a b}
    (hY_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Icc a b,
      YPath N om t = spatialLinearInterp N (Y N t.1 · om))
    (hZ_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Icc a b,
      ZPath N om t = spatialLinearInterp N (Z N t.1 · om))
    (hZ_meas : ∀ N, AEMeasurable (ZPath N) (P N))
    (hY_tight : IsLineSkorokhodTightSeqOn a b P YPath)
    {μ : ProbabilityMeasure (LineSkorokhodSpace a b)} (hY_lim : TendstoInLawSeq P YPath μ)
    (hpert : ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc a b, ∃ y : ℤ,
        |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 ∧ δ < |Z N t y om - Y N t y om|}) atTop (𝓝 0)) :
    IsLineSkorokhodTightSeqOn a b P ZPath ∧ TendstoInLawSeq P ZPath μ :=
  skorokhod_interval_tight_and_tendsto_of_compact_box P hZ_meas hY_tight hY_lim
    fun _ _ hK hδ ↦ tendsto_probReal_box_of_compact_perturbation P hY_eq hZ_eq hpert hK hδ

/-- Positive-time compact-box perturbation stability of Skorokhod tightness and weak convergence on
$\mathscr{D}((0, T], C(\mathbb{R}))$ and on every $\mathscr{D}([\varepsilon, T], C(\mathbb{R}))$. -/
theorem pos_skorokhod_tight_and_tendsto_of_compact_box {T : ℝ} (hT : 0 < T)
    {YPath ZPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T}
    (hZ_meas : ∀ N, AEMeasurable (ZPath N) (P N))
    (hZ_sub_meas : ∀ (ε : ℝ) (hε : 0 < ε), ε < T → ∀ N : ℕ,
      AEMeasurable (fun om ↦ (ZPath N om).restrictIcc hε) (P N))
    (hY_tight : ∀ (ε : ℝ) (hε : 0 < ε), ε < T →
      IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (YPath N om).restrictIcc hε))
    {μ : ProbabilityMeasure (LinePosSkorokhodSpace T)}
    {μSub : ∀ (ε : ℝ), 0 < ε → ε < T → ProbabilityMeasure (LineSkorokhodSpace ε T)}
    (hY_lim : TendstoInLawSeq P YPath μ)
    (hY_sub_lim : ∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
      TendstoInLawSeq P (fun N om ↦ (YPath N om).restrictIcc hε) (μSub ε hε hεT))
    (hbox : ∀ (ε : ℝ) (hε : 0 < ε), ε < T → ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc ε T) (x : ℝ), |x| ≤ K ∧
        δ < |(ZPath N om).restrictIcc hε t x - (YPath N om).restrictIcc hε t x|})
        atTop (𝓝 0)) :
    (∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
      IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (ZPath N om).restrictIcc hε) ∧
        TendstoInLawSeq P (fun N om ↦ (ZPath N om).restrictIcc hε) (μSub ε hε hεT)) ∧
      TendstoInLawSeq P ZPath μ := by
  refine ⟨fun ε hε hεT ↦ skorokhod_interval_tight_and_tendsto_of_compact_box P
      (hZ_sub_meas ε hε hεT) (hY_tight ε hε hεT) (hY_sub_lim ε hε hεT) (hbox ε hε hεT),
    hZ_meas, tendsto_probabilityMeasure_of_dist_prob_zero hZ_meas hY_lim.1 hY_lim.2 fun η hη ↦ ?_⟩
  obtain ⟨m, hpow_lt⟩ := exists_two_inv_pow_succ_lt (half_pos hη)
  let m₀ : ℕ := m + 1; let ηm : ℝ := (η / 2) / ((m₀ : ℝ) + 1)
  have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range m₀,
      (P N).real {om | ηm < dist ((ZPath N om).restrictStage hT k)
        ((YPath N om).restrictStage hT k)}) atTop (𝓝 0) := by
    have hts := tendsto_finsetSum (Finset.range m₀) fun k _ ↦
      tendsto_probReal_lineSkorokhodDist_of_compact_box P
        (hbox (T / ((k : ℝ) + 2)) (div_pos hT (by positivity))
          (div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) k]))) (by positivity : 0 < ηm)
    rwa [Finset.sum_const_zero] at hts
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦
    (measureReal_mono (μ := P N) ?_ (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le (Finset.range m₀) _)) hsum_zero
  intro om hgt; simp only [mem_ofPred, mem_iUnion] at hgt ⊢; by_contra! hall
  have hsum_le := finset_sum_range_le_of_le_div (by positivity : (0 : ℝ) ≤ η / 2) hall
  linarith [linePosSkorokhodDist_le_sum_add_pow hT m₀ (ZPath N om) (YPath N om)]

/-- Positive-time compact-space-time lattice perturbation stability on $(0, T]$ and $[\varepsilon,
T]$. -/
theorem pos_skorokhod_tight_and_tendsto_of_compact_perturbation {T : ℝ} (hT : 0 < T)
    {Y Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {YPath ZPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T}
    (hY_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Ioc (0 : ℝ) T,
      YPath N om t = spatialLinearInterp N (Y N t.1 · om))
    (hZ_eq : ∀ᶠ N in atTop, ∀ᵐ om ∂P N, ∀ t : Ioc (0 : ℝ) T,
      ZPath N om t = spatialLinearInterp N (Z N t.1 · om))
    (hZ_meas : ∀ N, AEMeasurable (ZPath N) (P N))
    (hZ_sub_meas : ∀ (ε : ℝ) (hε : 0 < ε), ε < T → ∀ N : ℕ,
      AEMeasurable (fun om ↦ (ZPath N om).restrictIcc hε) (P N))
    (hY_tight : ∀ (ε : ℝ) (hε : 0 < ε), ε < T →
      IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (YPath N om).restrictIcc hε))
    {μ : ProbabilityMeasure (LinePosSkorokhodSpace T)}
    {μSub : ∀ (ε : ℝ), 0 < ε → ε < T → ProbabilityMeasure (LineSkorokhodSpace ε T)}
    (hY_lim : TendstoInLawSeq P YPath μ)
    (hY_sub_lim : ∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
      TendstoInLawSeq P (fun N om ↦ (YPath N om).restrictIcc hε) (μSub ε hε hεT))
    (hpert : ∀ (ε : ℝ), 0 < ε → ε < T → ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc ε T, ∃ y : ℤ,
        |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 ∧ δ < |Z N t y om - Y N t y om|}) atTop (𝓝 0)) :
    (∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
      IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (ZPath N om).restrictIcc hε) ∧
        TendstoInLawSeq P (fun N om ↦ (ZPath N om).restrictIcc hε) (μSub ε hε hεT)) ∧
      TendstoInLawSeq P ZPath μ :=
  pos_skorokhod_tight_and_tendsto_of_compact_box P hT hZ_meas hZ_sub_meas hY_tight hY_lim
    hY_sub_lim fun ε hε hεT _ _ hK hδ ↦
      tendsto_probReal_box_of_compact_perturbation P
        (hY_eq.mono fun _ hYN ↦ hYN.mono fun _ hom t ↦ hom ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩)
        (hZ_eq.mono fun _ hZN ↦ hZN.mono fun _ hom t ↦ hom ⟨t.1, ⟨hε.trans_le t.2.1, t.2.2⟩⟩)
        (hpert ε hε hεT) hK hδ

end PerturbationStability

end ProbabilityTheory
