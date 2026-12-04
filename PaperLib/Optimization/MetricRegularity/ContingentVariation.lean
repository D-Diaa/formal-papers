module

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Frankowska's Contingent Variation of Set-Valued Maps

This module develops Frankowska's contingent variation
$F^{(1)}(x, y) := \limsup_{t \to 0^+} t^{-1}(F(\overline{B}(x, t)) - y)$
for set-valued maps $F : X \rightrightarrows Y$ from a pseudometric space $X$ to a real
seminormed (or normed) vector space $Y$, defined via the Kuratowski limit superior of
difference-quotient sets.

## Main declarations

- `VariationalAnalysis.diffQuotientSet`, `VariationalAnalysis.diffQuotientSet_def`,
  `VariationalAnalysis.mem_diffQuotientSet_iff`,
  `VariationalAnalysis.diffQuotientSet_eq_smul_image`,
  `VariationalAnalysis.diffQuotientSet_mono`,
  `VariationalAnalysis.diffQuotientSet_restrictCodomain_subset`,
  `VariationalAnalysis.diffQuotientSet_empty_of_neg`,
  `VariationalAnalysis.zero_mem_diffQuotientSet_of_mem`:
  difference-quotient sets $t^{-1}(F(\overline{B}(x, t)) - y)$ and their basic properties.
- `VariationalAnalysis.contingentVariation`, `VariationalAnalysis.contingentVariation_def`,
  `VariationalAnalysis.mem_contingentVariation_iff`,
  `VariationalAnalysis.isClosed_contingentVariation`,
  `VariationalAnalysis.contingentVariation_mono`,
  `VariationalAnalysis.contingentVariation_restrictCodomain_subset`,
  `VariationalAnalysis.zero_mem_contingentVariation_of_mem_graph`,
  `VariationalAnalysis.contingentVariation_empty`,
  `VariationalAnalysis.contingentVariation_eq_of_eqOn_closedBall`,
  `VariationalAnalysis.contingentVariation_singleton_subset_closedBall_of_lipschitzWith`,
  `VariationalAnalysis.contingentVariation_idSingleton`,
  `VariationalAnalysis.contingentVariation_const_singleton`,
  `VariationalAnalysis.contingentVariation_const_singleton_of_ne`:
  Frankowska's contingent variation, closedness, monotonicity, domain locality, and evaluations.
- `VariationalAnalysis.mem_contingentVariation_iff_forall_pos`,
  `VariationalAnalysis.mem_contingentVariation_iff_seq_pos`,
  `VariationalAnalysis.mem_contingentVariation_iff_seq`,
  `VariationalAnalysis.mem_contingentVariation_iff_seq_tendsto`,
  `VariationalAnalysis.mem_contingentVariation_iff_seq_residual`:
  $(\varepsilon, \delta)$-neighborhood, positive-step sequential, strictly decreasing sequential
  ($t_n \downarrow 0$), vector-limit, and residual ($y + t_n v = w_n + t_n z_n$) characterizations.
- `VariationalAnalysis.contingentVariation_restrictCodomain_eq_of_isOpen`:
  invariance of `contingentVariation` under codomain restriction $F^V(x) = F(x) \cap V$ when
  $V$ is open and $y \in V$.
- `VariationalAnalysis.contingentVariation_idSingleton_real`,
  `VariationalAnalysis.one_mem_contingentVariation_idSingleton_real`,
  `VariationalAnalysis.two_notMem_contingentVariation_idSingleton_real`,
  `VariationalAnalysis.exists_mem_contingentVariation_real`,
  `VariationalAnalysis.exists_not_mem_contingentVariation_real`:
  concrete evaluation and positive/negative non-vacuity witnesses on `ℝ`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise

namespace VariationalAnalysis

/-! ### Difference Quotient Set and Contingent Variation -/

section DiffQuotientAndVariation

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Difference quotient set $t^{-1}(F(\overline{B}(x, t)) - y)$ of a set-valued map
`F : X → Set Y` at `(x, y)` and radius `t : ℝ`. -/
def diffQuotientSet (F : X → Set Y) (x : X) (y : Y) (t : ℝ) : Set Y :=
  {v : Y | ∃ u ∈ closedBall x t, ∃ w ∈ F u, v = t⁻¹ • (w - y)}

lemma diffQuotientSet_def (F : X → Set Y) (x : X) (y : Y) (t : ℝ) :
    diffQuotientSet F x y t =
      {v : Y | ∃ u ∈ closedBall x t, ∃ w ∈ F u, v = t⁻¹ • (w - y)} := rfl

@[simp, grind =] lemma mem_diffQuotientSet_iff {F : X → Set Y} {x : X} {y v : Y} {t : ℝ} :
    v ∈ diffQuotientSet F x y t ↔
      ∃ u ∈ closedBall x t, ∃ w ∈ F u, v = t⁻¹ • (w - y) := Iff.rfl

/-- Pointwise image characterization matching $t^{-1}(F(\overline{B}(x, t)) - y)$. -/
theorem diffQuotientSet_eq_smul_image (F : X → Set Y) (x : X) (y : Y) (t : ℝ) :
    diffQuotientSet F x y t =
      (t⁻¹ : ℝ) • ((· - y) '' SetValuedMap.image F (closedBall x t)) := by
  ext v
  simp only [mem_diffQuotientSet_iff, mem_smul_set, mem_image, SetValuedMap.mem_image_iff]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    exact ⟨w - y, ⟨w, ⟨u, hu, hw⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, ⟨u, hu, hw⟩, rfl⟩, rfl⟩
    exact ⟨u, hu, w, hw, rfl⟩

/-- Monotonicity of `diffQuotientSet` with respect to pointwise inclusion `F₁ ≤ F₂`. -/
lemma diffQuotientSet_mono {F₁ F₂ : X → Set Y} (hF : F₁ ≤ F₂) (x : X) (y : Y) (t : ℝ) :
    diffQuotientSet F₁ x y t ⊆ diffQuotientSet F₂ x y t := by
  rintro v ⟨u, hu, w, hw, rfl⟩
  exact ⟨u, hu, w, hF u hw, rfl⟩

/-- Restricting the codomain shrinks `diffQuotientSet`. -/
lemma diffQuotientSet_restrictCodomain_subset (F : X → Set Y) (V : Set Y) (x : X) (y : Y)
    (t : ℝ) : diffQuotientSet (SetValuedMap.restrictCodomain F V) x y t ⊆
      diffQuotientSet F x y t :=
  diffQuotientSet_mono (fun _ _ hw ↦ (SetValuedMap.mem_restrictCodomain_iff.mp hw).1) x y t

/-- For negative radius `t < 0`, `diffQuotientSet F x y t` is empty. -/
lemma diffQuotientSet_empty_of_neg (F : X → Set Y) (x : X) (y : Y) {t : ℝ} (ht : t < 0) :
    diffQuotientSet F x y t = ∅ := by
  ext v
  simp [closedBall_eq_empty.mpr ht]

/-- If `y ∈ F x` and `0 ≤ t`, then `0 ∈ diffQuotientSet F x y t`. -/
lemma zero_mem_diffQuotientSet_of_mem {F : X → Set Y} {x : X} {y : Y} (hy : y ∈ F x)
    {t : ℝ} (ht : 0 ≤ t) : (0 : Y) ∈ diffQuotientSet F x y t :=
  ⟨x, mem_closedBall_self ht, y, hy, by simp⟩

/-- Frankowska's **contingent variation**
$F^{(1)}(x, y) := \limsup_{t \to 0^+} t^{-1}(F(\overline{B}(x, t)) - y)$,
defined via the Kuratowski limit superior
$\bigcap_{\delta > 0} \overline{\bigcup_{t \in (0, \delta)} t^{-1}(F(\overline{B}(x, t)) - y)}$. -/
def contingentVariation (F : X → Set Y) (x : X) (y : Y) : Set Y :=
  ⋂ δ > (0 : ℝ), closure (⋃ t ∈ Ioo (0 : ℝ) δ, diffQuotientSet F x y t)

lemma contingentVariation_def (F : X → Set Y) (x : X) (y : Y) :
    contingentVariation F x y =
      ⋂ δ > (0 : ℝ), closure (⋃ t ∈ Ioo (0 : ℝ) δ, diffQuotientSet F x y t) := rfl

@[simp, grind =] lemma mem_contingentVariation_iff {F : X → Set Y} {x : X} {y v : Y} :
    v ∈ contingentVariation F x y ↔
      ∀ δ > (0 : ℝ), v ∈ closure (⋃ t ∈ Ioo (0 : ℝ) δ, diffQuotientSet F x y t) := by
  simp only [contingentVariation_def, mem_iInter]

/-- The contingent variation `contingentVariation F x y` is closed in `Y`. -/
theorem isClosed_contingentVariation (F : X → Set Y) (x : X) (y : Y) :
    IsClosed (contingentVariation F x y) := by
  rw [contingentVariation_def]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `contingentVariation` with respect to pointwise inclusion. -/
theorem contingentVariation_mono {F₁ F₂ : X → Set Y} (hF : ∀ u, F₁ u ⊆ F₂ u) (x : X) (y : Y) :
    contingentVariation F₁ x y ⊆ contingentVariation F₂ x y := by
  intro v hv
  rw [mem_contingentVariation_iff] at hv ⊢
  intro δ hδ
  exact closure_mono (iUnion₂_mono fun t _ ↦ diffQuotientSet_mono hF x y t) (hv δ hδ)

/-- Restricting the codomain shrinks `contingentVariation`. -/
lemma contingentVariation_restrictCodomain_subset (F : X → Set Y) (V : Set Y) (x : X) (y : Y) :
    contingentVariation (SetValuedMap.restrictCodomain F V) x y ⊆ contingentVariation F x y :=
  contingentVariation_mono (fun _ _ hw ↦ (SetValuedMap.mem_restrictCodomain_iff.mp hw).1) x y

/-- At any graph point `(x, y) ∈ SetValuedMap.graph F`, `0 ∈ contingentVariation F x y`. -/
theorem zero_mem_contingentVariation_of_mem_graph {F : X → Set Y} {x : X} {y : Y}
    (hxy : (x, y) ∈ SetValuedMap.graph F) : (0 : Y) ∈ contingentVariation F x y := by
  rw [mem_contingentVariation_iff]
  intro δ hδ
  refine subset_closure (mem_iUnion₂.mpr ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, ?_⟩)
  exact zero_mem_diffQuotientSet_of_mem (SetValuedMap.mem_graph_iff.mp hxy) (half_pos hδ).le

/-- The empty-valued map has empty contingent variation at every point. -/
@[simp] lemma contingentVariation_empty (x : X) (y : Y) :
    contingentVariation (fun _ : X ↦ (∅ : Set Y)) x y = ∅ := by
  ext v
  simp only [mem_contingentVariation_iff, mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1, zero_lt_one, ?_⟩
  have hempty : (⋃ t ∈ Ioo (0 : ℝ) 1, diffQuotientSet (fun _ : X ↦ (∅ : Set Y)) x y t) = ∅ := by
    ext z
    simp
  rw [hempty, closure_empty]
  exact notMem_empty v

/-! ### Neighborhood, Sequential, and Residual Characterizations -/

/-- Neighborhood $(\varepsilon, \delta)$-characterization of `contingentVariation`. -/
theorem mem_contingentVariation_iff_forall_pos {F : X → Set Y} {x : X} {y v : Y} :
    v ∈ contingentVariation F x y ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ t ∈ Ioo (0 : ℝ) δ,
        ∃ u ∈ closedBall x t, ∃ w ∈ F u, ‖v - t⁻¹ • (w - y)‖ < ε := by
  simp only [mem_contingentVariation_iff, Metric.mem_closure_iff, mem_iUnion, exists_prop,
    mem_diffQuotientSet_iff]
  constructor
  · intro h ε hε δ hδ
    obtain ⟨z, ⟨t, ht, u, hu, w, hw, rfl⟩, hdist⟩ := h δ hδ ε hε
    rw [dist_eq_norm] at hdist
    exact ⟨t, ht, u, hu, w, hw, hdist⟩
  · intro h δ hδ ε hε
    obtain ⟨t, ht, u, hu, w, hw, hnorm⟩ := h ε hε δ hδ
    exact ⟨t⁻¹ • (w - y), ⟨t, ht, u, hu, w, hw, rfl⟩, by rwa [dist_eq_norm]⟩

/-- Domain locality: if `F₁` and `F₂` agree on `closedBall x r` for some `0 < r`, then their
contingent variations at `(x, y)` coincide. -/
theorem contingentVariation_eq_of_eqOn_closedBall {F₁ F₂ : X → Set Y} {x : X} {y : Y} {r : ℝ}
    (hr : 0 < r) (heq : ∀ u ∈ closedBall x r, F₁ u = F₂ u) :
    contingentVariation F₁ x y = contingentVariation F₂ x y := by
  ext v
  simp only [mem_contingentVariation_iff_forall_pos]
  constructor <;> intro h ε hε δ hδ
  · obtain ⟨t, ⟨ht_pos, ht_lt⟩, u, hu, w, hw, hnorm⟩ := h ε hε (min δ r) (lt_min hδ hr)
    have hur : u ∈ closedBall x r :=
      closedBall_subset_closedBall (ht_lt.trans_le (min_le_right δ r)).le hu
    exact ⟨t, ⟨ht_pos, ht_lt.trans_le (min_le_left δ r)⟩, u, hu, w, heq u hur ▸ hw, hnorm⟩
  · obtain ⟨t, ⟨ht_pos, ht_lt⟩, u, hu, w, hw, hnorm⟩ := h ε hε (min δ r) (lt_min hδ hr)
    have hur : u ∈ closedBall x r :=
      closedBall_subset_closedBall (ht_lt.trans_le (min_le_right δ r)).le hu
    exact ⟨t, ⟨ht_pos, ht_lt.trans_le (min_le_left δ r)⟩, u, hu, w, (heq u hur).symm ▸ hw, hnorm⟩

/-- Sequential characterization of `contingentVariation` with positive steps $t_n \to 0$. -/
theorem mem_contingentVariation_iff_seq_pos {F : X → Set Y} {x : X} {y v : Y} :
    v ∈ contingentVariation F x y ↔
      ∃ (t : ℕ → ℝ) (u : ℕ → X) (w : ℕ → Y),
        (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧ (∀ n, w n ∈ F (u n)) ∧
        (∀ n, dist x (u n) ≤ t n) ∧
        Tendsto (fun n ↦ ‖v - (t n)⁻¹ • (w n - y)‖) atTop (𝓝 0) := by
  rw [mem_contingentVariation_iff_forall_pos]
  constructor
  · intro h
    have hstep : ∀ n : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        ∃ u ∈ closedBall x t, ∃ w ∈ F u, ‖v - t⁻¹ • (w - y)‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h _ hpos _ hpos
    choose t ht u hu w hw hnorm using hstep
    refine ⟨t, u, w, fun n ↦ (ht n).1, ?_, hw, ?_, ?_⟩
    · exact squeeze_zero (fun n ↦ (ht n).1.le) (fun n ↦ (ht n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · intro n
      rw [dist_comm]
      exact mem_closedBall.mp (hu n)
    · exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hnorm n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨t, u, w, ht_pos, ht_lim, hw, hu, hnorm⟩ ε hε δ hδ
    have hev_t : ∀ᶠ n in atTop, t n < δ := ht_lim.eventually (gt_mem_nhds hδ)
    have hev_n : ∀ᶠ n in atTop, ‖v - (t n)⁻¹ • (w n - y)‖ < ε :=
      hnorm.eventually (gt_mem_nhds hε)
    obtain ⟨n, htn, hnn⟩ := (hev_t.and hev_n).exists
    exact ⟨t n, ⟨ht_pos n, htn⟩, u n, mem_closedBall.mpr (by rw [dist_comm]; exact hu n),
      w n, hw n, hnn⟩

/-- Extract a strictly decreasing subsequence from any positive sequence tending to `0`. -/
private lemma exists_strictMono_strictAnti_comp {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_lim : Tendsto t atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (t ∘ φ) := by
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ t m < t k := by
    intro k
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_lim.eventually (gt_mem_nhds (ht_pos k)))
    exact ⟨max (k + 1) N, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _),
      hN _ (le_max_right _ _)⟩
  choose next hnext_gt hnext_lt using hstep
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  exact ⟨φ, strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n),
    strictAnti_nat_of_succ_lt fun n ↦ hnext_lt (φ n)⟩

/-- Sequential characterization of `contingentVariation` with strictly decreasing steps
$t_n \downarrow 0$. -/
theorem mem_contingentVariation_iff_seq {F : X → Set Y} {x : X} {y v : Y} :
    v ∈ contingentVariation F x y ↔
      ∃ (t : ℕ → ℝ) (u : ℕ → X) (w : ℕ → Y),
        StrictAnti t ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ n, w n ∈ F (u n)) ∧ (∀ n, dist x (u n) ≤ t n) ∧
        Tendsto (fun n ↦ ‖v - (t n)⁻¹ • (w n - y)‖) atTop (𝓝 0) := by
  rw [mem_contingentVariation_iff_seq_pos]
  constructor
  · rintro ⟨t, u, w, ht_pos, ht_lim, hw, hu, hnorm⟩
    obtain ⟨φ, hφ_mono, hφ_anti⟩ := exists_strictMono_strictAnti_comp ht_pos ht_lim
    exact ⟨t ∘ φ, u ∘ φ, w ∘ φ, hφ_anti, fun n ↦ ht_pos (φ n),
      ht_lim.comp hφ_mono.tendsto_atTop, fun n ↦ hw (φ n), fun n ↦ hu (φ n),
      hnorm.comp hφ_mono.tendsto_atTop⟩
  · rintro ⟨t, u, w, _, ht_pos, ht_lim, hw, hu, hnorm⟩
    exact ⟨t, u, w, ht_pos, ht_lim, hw, hu, hnorm⟩

/-- Vector-limit sequential characterization of `contingentVariation` with $t_n \downarrow 0$:
$(t_n)^{-1}(w_n - y) \to v$ in `Y`. -/
theorem mem_contingentVariation_iff_seq_tendsto {F : X → Set Y} {x : X} {y v : Y} :
    v ∈ contingentVariation F x y ↔
      ∃ (t : ℕ → ℝ) (u : ℕ → X) (w : ℕ → Y),
        StrictAnti t ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ n, w n ∈ F (u n)) ∧ (∀ n, dist x (u n) ≤ t n) ∧
        Tendsto (fun n ↦ (t n)⁻¹ • (w n - y)) atTop (𝓝 v) := by
  rw [mem_contingentVariation_iff_seq]
  refine exists₃_congr fun t u w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hrew : (fun n ↦ ‖v - (t n)⁻¹ • (w n - y)‖) =
      (fun n ↦ ‖(t n)⁻¹ • (w n - y) - v‖) := funext fun n ↦ norm_sub_rev _ _
  rw [hrew, ← tendsto_iff_norm_sub_tendsto_zero]

/-- Residual sequential characterization of `contingentVariation`:
$v \in F^{(1)}(x, y)$ iff there exist $t_n \downarrow 0$, $u_n \in X$, $w_n \in F(u_n)$, and
residuals $z_n \in Y$ with $d(x, u_n) \le t_n$, $\|z_n\| \to 0$, and
$y + t_n v = w_n + t_n z_n$. -/
theorem mem_contingentVariation_iff_seq_residual {F : X → Set Y} {x : X} {y v : Y} :
    v ∈ contingentVariation F x y ↔
      ∃ (t : ℕ → ℝ) (u : ℕ → X) (w z : ℕ → Y),
        StrictAnti t ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ n, w n ∈ F (u n)) ∧ (∀ n, dist x (u n) ≤ t n) ∧
        Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 0) ∧
        ∀ n, y + t n • v = w n + t n • z n := by
  rw [mem_contingentVariation_iff_seq]
  constructor
  · rintro ⟨t, u, w, ht_anti, ht_pos, ht_lim, hw, hu, hnorm⟩
    refine ⟨t, u, w, fun n ↦ v - (t n)⁻¹ • (w n - y), ht_anti, ht_pos, ht_lim, hw, hu, hnorm,
      fun n ↦ ?_⟩
    calc y + t n • v
        = w n + (t n • v - (w n - y)) := by abel
      _ = w n + (t n • v - t n • (t n)⁻¹ • (w n - y)) := by
            rw [smul_inv_smul₀ (ht_pos n).ne']
      _ = w n + t n • (v - (t n)⁻¹ • (w n - y)) := by rw [← smul_sub]
  · rintro ⟨t, u, w, z, ht_anti, ht_pos, ht_lim, hw, hu, hz_lim, heq⟩
    refine ⟨t, u, w, ht_anti, ht_pos, ht_lim, hw, hu, ?_⟩
    have hres : ∀ n, v - (t n)⁻¹ • (w n - y) = z n := by
      intro n
      have hsub : w n - y = t n • (v - z n) := by
        rw [smul_sub]
        calc w n - y
            = (w n + t n • z n) - y - t n • z n := by abel
          _ = (y + t n • v) - y - t n • z n := by rw [← heq n]
          _ = t n • v - t n • z n := by abel
      rw [hsub, inv_smul_smul₀ (ht_pos n).ne', sub_sub_cancel]
    simpa only [hres] using hz_lim

/-! ### Open Codomain Restriction Invariance -/

/-- Local invariance of the contingent variation under codomain restriction to an open set:
if `V : Set Y` is open and `v ∈ V`, then
`contingentVariation (SetValuedMap.restrictCodomain F V) x v = contingentVariation F x v`. -/
theorem contingentVariation_restrictCodomain_eq_of_isOpen (F : X → Set Y) {V : Set Y}
    (hV : IsOpen V) (x : X) {v : Y} (hv : v ∈ V) :
    contingentVariation (SetValuedMap.restrictCodomain F V) x v = contingentVariation F x v := by
  refine Subset.antisymm (contingentVariation_restrictCodomain_subset F V x v) fun u' hu' ↦ ?_
  rw [mem_contingentVariation_iff_forall_pos] at hu' ⊢
  intro ε hε δ hδ
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hV v hv
  have hdenom : 0 < ‖u'‖ + ε + 1 := by linarith [norm_nonneg u']
  let δ' : ℝ := min δ (ρ / (‖u'‖ + ε + 1))
  have hδ'_pos : 0 < δ' := lt_min hδ (div_pos hρ_pos hdenom)
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, u, hu, w, hwu, hnorm⟩ := hu' ε hε δ' hδ'_pos
  refine ⟨t, ⟨ht_pos, ht_lt.trans_le (min_le_left _ _)⟩, u, hu, w,
    SetValuedMap.mem_restrictCodomain_iff.mpr ⟨hwu, ?_⟩, hnorm⟩
  apply hρ_sub
  rw [Metric.mem_ball, dist_eq_norm]
  have hquot_norm : ‖t⁻¹ • (w - v)‖ < ‖u'‖ + ε := by
    have htri : ‖t⁻¹ • (w - v)‖ ≤ ‖u'‖ + ‖u' - t⁻¹ • (w - v)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u' (u' - t⁻¹ • (w - v))
    linarith
  have hwv_eq : ‖w - v‖ = t * ‖t⁻¹ • (w - v)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
      mul_inv_cancel_left₀ ht_pos.ne']
  have ht_mul : t * (‖u'‖ + ε + 1) < ρ :=
    (lt_div_iff₀ hdenom).mp (ht_lt.trans_le (min_le_right _ _))
  calc ‖w - v‖ = t * ‖t⁻¹ • (w - v)‖ := hwv_eq
    _ ≤ t * (‖u'‖ + ε) := mul_le_mul_of_nonneg_left hquot_norm.le ht_pos.le
    _ < t * (‖u'‖ + ε + 1) := by linarith
    _ < ρ := ht_mul

/-! ### Lipschitz Bounds and Structural Evaluations -/

/-- For a single-valued `K`-Lipschitz map `f : X → Y`, the contingent variation at `(x, f x)` is
contained in `Metric.closedBall 0 K`. -/
theorem contingentVariation_singleton_subset_closedBall_of_lipschitzWith {f : X → Y} {K : NNReal}
    (hf : LipschitzWith K f) (x : X) :
    contingentVariation (fun u ↦ ({f u} : Set Y)) x (f x) ⊆ closedBall (0 : Y) K := by
  intro v hv
  rw [mem_closedBall, dist_zero_right]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t, ⟨ht_pos, _⟩, u, hu, w, hw, hnorm⟩ :=
    mem_contingentVariation_iff_forall_pos.mp hv ε hε 1 zero_lt_one
  rw [mem_singleton_iff.mp hw] at hnorm
  have hquot : ‖t⁻¹ • (f u - f x)‖ ≤ K := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← dist_eq_norm]
    calc t⁻¹ * dist (f u) (f x) ≤ t⁻¹ * (K * dist u x) :=
          mul_le_mul_of_nonneg_left (hf.dist_le_mul u x) (inv_nonneg.mpr ht_pos.le)
      _ ≤ t⁻¹ * (K * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) K.coe_nonneg)
            (inv_nonneg.mpr ht_pos.le)
      _ = K := by rw [← mul_assoc, mul_comm t⁻¹ (K : ℝ), mul_assoc, inv_mul_cancel₀ ht_pos.ne',
            mul_one]
  have htri : ‖v‖ ≤ ‖v - t⁻¹ • (f u - f x)‖ + ‖t⁻¹ • (f u - f x)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - t⁻¹ • (f u - f x)) (t⁻¹ • (f u - f x))
  linarith

/-- On any real seminormed space `E`, the identity singleton map `u ↦ {u}` has contingent
variation equal to the closed unit ball `closedBall 0 1` at every `(x, x)`. -/
theorem contingentVariation_idSingleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) :
    contingentVariation (fun u : E ↦ ({u} : Set E)) x x = closedBall (0 : E) 1 := by
  refine Subset.antisymm ?_ ?_
  · simpa only [NNReal.coe_one, id_eq] using
      contingentVariation_singleton_subset_closedBall_of_lipschitzWith LipschitzWith.id x
  · intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    rw [mem_contingentVariation_iff_forall_pos]
    intro ε hε δ hδ
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    refine ⟨t, ⟨ht_pos, half_lt_self hδ⟩, x + t • v, ?_, x + t • v, rfl, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      exact mul_le_of_le_one_right ht_pos.le hv
    · rw [add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne', sub_self, norm_zero]
      exact hε

end DiffQuotientAndVariation

section ConstantSingletonNormed

variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At `(x, y)`, the constant singleton map `u ↦ {y}` has contingent variation `{0}`. -/
theorem contingentVariation_const_singleton (x : X) (y : Y) :
    contingentVariation (fun _ : X ↦ ({y} : Set Y)) x y = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    (zero_mem_contingentVariation_of_mem_graph (SetValuedMap.mem_graph_iff.mpr rfl)))
  intro v hv
  have hsub := contingentVariation_singleton_subset_closedBall_of_lipschitzWith
    (LipschitzWith.const (α := X) y) x hv
  simpa only [NNReal.coe_zero, closedBall_zero] using hsub

/-- Away from the constant value (`y' ≠ y`), the constant singleton map `u ↦ {y'}` has empty
contingent variation at `(x, y)`. -/
theorem contingentVariation_const_singleton_of_ne (x : X) {y y' : Y} (hne : y' ≠ y) :
    contingentVariation (fun _ : X ↦ ({y'} : Set Y)) x y = ∅ := by
  ext v
  simp only [mem_empty_iff_false, iff_false]
  intro hv
  have hpos : 0 < ‖y' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdenom : 0 < ‖v‖ + 2 := by linarith [norm_nonneg v]
  let δ : ℝ := ‖y' - y‖ / (‖v‖ + 2)
  have hδ : 0 < δ := div_pos hpos hdenom
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, u, _, w, hw, hnorm⟩ :=
    mem_contingentVariation_iff_forall_pos.mp hv 1 zero_lt_one δ hδ
  rw [mem_singleton_iff.mp hw] at hnorm
  have htri : ‖t⁻¹ • (y' - y)‖ ≤ ‖v‖ + ‖v - t⁻¹ • (y' - y)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le v (v - t⁻¹ • (y' - y))
  have hquot : ‖t⁻¹ • (y' - y)‖ < ‖v‖ + 1 := by linarith
  have hmul : ‖y' - y‖ = t * ‖t⁻¹ • (y' - y)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
      mul_inv_cancel_left₀ ht_pos.ne']
  have hlt : t * (‖v‖ + 2) < ‖y' - y‖ := (lt_div_iff₀ hdenom).mp ht_lt
  have hle : ‖y' - y‖ ≤ t * (‖v‖ + 1) := by
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hquot.le ht_pos.le
  linarith

end ConstantSingletonNormed

/-! ### Concrete Evaluation and Non-Vacuity Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- On `ℝ`, the identity singleton map `u ↦ {u}` has contingent variation `closedBall 0 1` at
every `(x, x)`. -/
theorem contingentVariation_idSingleton_real (x : ℝ) :
    contingentVariation (fun u : ℝ ↦ ({u} : Set ℝ)) x x = closedBall (0 : ℝ) 1 :=
  contingentVariation_idSingleton x

/-- Concrete positive witness on `ℝ`: `1 ∈ contingentVariation (fun u ↦ {u}) 0 0`. -/
theorem one_mem_contingentVariation_idSingleton_real :
    (1 : ℝ) ∈ contingentVariation (fun u : ℝ ↦ ({u} : Set ℝ)) 0 0 := by
  rw [contingentVariation_idSingleton_real, mem_closedBall, dist_zero_right, norm_one]

/-- Concrete negative witness on `ℝ`: `2 ∉ contingentVariation (fun u ↦ {u}) 0 0`. -/
theorem two_notMem_contingentVariation_idSingleton_real :
    (2 : ℝ) ∉ contingentVariation (fun u : ℝ ↦ ({u} : Set ℝ)) 0 0 := by
  rw [contingentVariation_idSingleton_real, mem_closedBall, dist_zero_right, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Positive existential witness on `ℝ` for `contingentVariation`. -/
theorem exists_mem_contingentVariation_real :
    ∃ v : ℝ, v ∈ contingentVariation (fun u : ℝ ↦ ({u} : Set ℝ)) 0 0 :=
  ⟨1, one_mem_contingentVariation_idSingleton_real⟩

/-- Negative existential witness on `ℝ` for `contingentVariation`. -/
theorem exists_not_mem_contingentVariation_real :
    ∃ v : ℝ, v ∉ contingentVariation (fun u : ℝ ↦ ({u} : Set ℝ)) 0 0 :=
  ⟨2, two_notMem_contingentVariation_idSingleton_real⟩

end Witnesses

end VariationalAnalysis
