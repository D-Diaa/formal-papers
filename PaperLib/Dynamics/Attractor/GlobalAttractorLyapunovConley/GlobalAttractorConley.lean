module
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Countable.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Dissipative Semiflows, Global Attractors, LaSalle Structure, and Conley Lyapunov Theory
Topological and dissipative dynamical systems over metric spaces under standard Lean axioms.

## Main declarations
1. **Semiflows & ω-limit sets**: `ContinuousSemiflow`, `semiflowOmegaLimit`,
   `IsAsymptoticallyCompactOn`, `IsStrictlyInvariantSet`, `AttractsSet`.
2. **Global attractors & LaSalle**: `IsBoundedAbsorbingSet`, `IsGlobalAttractorSet`,
   `IsEquilibrium`, `IsStrictLyapunovFunction`, `IsCompleteOrbit`, `alphaLimitSet`.
3. **Conley chains & Lyapunov**: `IsEpsChain`, `ChainReachable`, `chainRecurrentSet`,
   `IsTrappingRegion`, `attractorOf`, `repellerOf`, `conleyPairLyapunov`.
4. **Non-vacuity witnesses**: `exp(-t) * x` on `ℝ` with `V(x) = x^2`, `x ↦ x^2` on `[0, 1]`.

## Source correspondence
- Semiflows, omega-limit sets, global attractors, and LaSalle gradient structure: Hale,
  Temam, and Robinson (*Infinite-Dimensional Dynamical Systems*).
- Discrete-time `ε`-chains, attractor-repeller pairs, and Conley's Fundamental Theorem:
  Conley (1978) and Norton (1995). -/
public section
namespace Combinatorics.KasteleynConleyBellman
open Filter Set Metric Topology
universe u v
/-! ## Section 1: Continuous Semiflows and Omega-Limit Sets -/
/-- A continuous semiflow on a metric space `X`, parametrized by nonnegative real times `t ≥ 0`. -/
@[ext] structure ContinuousSemiflow (X : Type u) [MetricSpace X] where
  /-- The evolution map `(t, x) ↦ S(t) x`. -/
  map : ℝ → X → X
  /-- At time `0`, the semiflow is the identity. -/
  map_zero : ∀ x, map 0 x = x
  /-- Semigroup property for nonnegative times. -/
  map_add : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ x, map (t + s) x = map t (map s x)
  /-- Joint continuity on `[0, ∞) × X`. -/
  continuous_uncurry : Continuous (fun p : Set.Ici (0 : ℝ) × X => map p.1.1 p.2)
attribute [simp] ContinuousSemiflow.map_zero
section SemiflowBasic
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
/-- For every `t ≥ 0`, `S.map t` is continuous on `X`. -/
theorem ContinuousSemiflow.continuous_map (S : ContinuousSemiflow X) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (S.map t) := S.continuous_uncurry.comp ((continuous_const : Continuous fun _ : X =>
      (⟨t, ht⟩ : Set.Ici (0 : ℝ))).prodMk continuous_id)
/-- For every `x ∈ X`, the forward orbit `t ↦ S.map t x` is continuous on `[0, ∞)`. -/
theorem ContinuousSemiflow.continuous_orbit (S : ContinuousSemiflow X) (x : X) :
    Continuous (fun t : Set.Ici (0 : ℝ) => S.map t.1 x) :=
      S.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
/-- For every `x ∈ X`, `t ↦ S.map t x` is continuous on `Set.Ici 0`. -/
theorem ContinuousSemiflow.continuousOn_orbit (S : ContinuousSemiflow X) (x : X) :
    ContinuousOn (fun t : ℝ => S.map t x) (Set.Ici 0) :=
      continuousOn_iff_continuous_domRestrict.mpr (S.continuous_orbit x)
/-- Topological conjugacy of a continuous semiflow along a homeomorphism `e : X ≃ₜ Y`. -/
def ContinuousSemiflow.conj (S : ContinuousSemiflow X) (e : X ≃ₜ Y) : ContinuousSemiflow Y :=
  ⟨fun t y => e (S.map t (e.symm y)), fun y => by simp [S.map_zero],
    fun ht hs y => by simp [S.map_add ht hs], e.continuous.comp (S.continuous_uncurry.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
/-- Evaluation formula for the conjugate semiflow `S.conj e`. -/
@[simp] theorem ContinuousSemiflow.conj_map (S : ContinuousSemiflow X) (e : X ≃ₜ Y) (t : ℝ)
    (y : Y) : (S.conj e).map t y = e (S.map t (e.symm y)) := by rfl
/-- Conjugating a semiflow by the identity homeomorphism returns the original semiflow. -/
@[simp] theorem ContinuousSemiflow.conj_refl (S : ContinuousSemiflow X) :
    S.conj (Homeomorph.refl X) = S := by ext; rfl
/-- The trivial (stationary) semiflow on a metric space `X`. -/
def ContinuousSemiflow.id : ContinuousSemiflow X :=
    ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, continuous_snd⟩
/-- Evaluation formula for the stationary semiflow `ContinuousSemiflow.id`. -/
@[simp] theorem ContinuousSemiflow.id_map (t : ℝ) (x : X) :
    (ContinuousSemiflow.id (X := X)).map t x = x := by rfl
/-- The exponential contraction semiflow `(t, x) ↦ exp(-t) * x` on `ℝ`. -/
noncomputable def ContinuousSemiflow.expDecay : ContinuousSemiflow ℝ :=
  ⟨fun t x => Real.exp (-t) * x, fun x => by simp, fun _ _ x => by rw [neg_add, Real.exp_add]; ring,
    (Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst).neg).mul continuous_snd⟩
/-- Evaluation formula for the exponential contraction semiflow `ContinuousSemiflow.expDecay`. -/
@[simp] theorem ContinuousSemiflow.expDecay_map (t x : ℝ) :
    ContinuousSemiflow.expDecay.map t x = Real.exp (-t) * x := by rfl
/-- The omega-limit set of `B` under `S`, extending Mathlib's `omegaLimit`. -/
def semiflowOmegaLimit (S : ContinuousSemiflow X) (B : Set X) : Set X := omegaLimit atTop S.map B
/-- Definitional equation for `semiflowOmegaLimit`. -/
theorem semiflowOmegaLimit_def (S : ContinuousSemiflow X) (B : Set X) :
    semiflowOmegaLimit S B = omegaLimit atTop S.map B := by rfl
/-- Monotonicity of `semiflowOmegaLimit` with respect to subset inclusion. -/
theorem semiflowOmegaLimit_mono (S : ContinuousSemiflow X) {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    semiflowOmegaLimit S B₁ ⊆ semiflowOmegaLimit S B₂ := fun _ hy => by
  rw [semiflowOmegaLimit_def, omegaLimit_def] at hy ⊢
  exact mem_iInter₂.mpr fun u hu => closure_mono (image2_subset Subset.rfl h)
    (mem_iInter₂.mp hy u hu)
/-- The omega-limit set of the empty set is empty. -/
@[simp] theorem semiflowOmegaLimit_empty (S : ContinuousSemiflow X) :
    semiflowOmegaLimit S ∅ = ∅ := by
  ext y; simp only [mem_empty_iff_false, iff_false]; intro hy
  rw [semiflowOmegaLimit_def, omegaLimit_def] at hy; simpa using mem_iInter₂.mp hy univ univ_mem
/-- Every omega-limit set `semiflowOmegaLimit S B` is closed. -/
theorem isClosed_semiflowOmegaLimit (S : ContinuousSemiflow X) (B : Set X) :
    IsClosed (semiflowOmegaLimit S B) := isClosed_omegaLimit atTop S.map B
private theorem exists_approx_of_mem_omegaLimit {S : ContinuousSemiflow X} {B : Set X} {y : X}
    (hy : y ∈ semiflowOmegaLimit S B) (n : ℕ) :
    ∃ p : X × ℝ, p.1 ∈ B ∧ (n : ℝ) ≤ p.2 ∧ dist (S.map p.2 p.1) y < 1 / ((n : ℝ) + 1) := by
  rw [semiflowOmegaLimit_def, omegaLimit_def] at hy; rcases Metric.mem_closure_iff.mp
    (mem_iInter₂.mp hy (Set.Ici (n : ℝ)) (Ici_mem_atTop (n : ℝ))) (1 / ((n : ℝ) + 1))
    (by positivity) with ⟨_, ⟨t, ht, x, hx, rfl⟩, hdist⟩
  exact ⟨(x, t), hx, ht, by simpa [dist_comm] using hdist⟩
/-- Sequential characterization of `semiflowOmegaLimit`. -/
theorem mem_semiflowOmegaLimit_iff (S : ContinuousSemiflow X) (B : Set X) (y : X) :
    y ∈ semiflowOmegaLimit S B ↔
      ∃ (x : ℕ → X) (t : ℕ → ℝ), (∀ n, x n ∈ B) ∧ Tendsto t atTop atTop ∧
        Tendsto (fun n => S.map (t n) (x n)) atTop (𝓝 y) := by
  refine ⟨fun hy => ?_, fun ⟨x, t, hxB, ht, hconv⟩ => ?_⟩
  · choose p hpB hpt hpdist using exists_approx_of_mem_omegaLimit hy
    exact ⟨fun n => (p n).1, fun n => (p n).2, hpB,
      tendsto_atTop_mono hpt tendsto_natCast_atTop_atTop,
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hpdist n).le) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))⟩
  · rw [semiflowOmegaLimit_def, omegaLimit_def]
    refine mem_iInter₂.mpr fun u hu => mem_closure_of_tendsto hconv ?_
    filter_upwards [ht hu] with n htn; exact ⟨t n, htn, x n, hxB n, rfl⟩
/-- Asymptotic compactness of a semiflow `S` on a set `B`. -/
def IsAsymptoticallyCompactOn (S : ContinuousSemiflow X) (B : Set X) : Prop :=
  ∀ (x : ℕ → X) (t : ℕ → ℝ), (∀ n, x n ∈ B) → Tendsto t atTop atTop →
    ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => S.map (t (φ n)) (x (φ n))) atTop (𝓝 y)
/-- Unapplied definitional equation for `IsAsymptoticallyCompactOn`. -/
theorem isAsymptoticallyCompactOn_def (S : ContinuousSemiflow X) :
    IsAsymptoticallyCompactOn S = fun B => ∀ (x : ℕ → X) (t : ℕ → ℝ), (∀ n, x n ∈ B) →
      Tendsto t atTop atTop → ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => S.map (t (φ n)) (x (φ n))) atTop (𝓝 y) := by rfl
/-- Sequential unfolding characterization of `IsAsymptoticallyCompactOn`. -/
theorem isAsymptoticallyCompactOn_iff (S : ContinuousSemiflow X) (B : Set X) :
    IsAsymptoticallyCompactOn S B ↔ ∀ (x : ℕ → X) (t : ℕ → ℝ), (∀ n, x n ∈ B) →
      Tendsto t atTop atTop → ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => S.map (t (φ n)) (x (φ n))) atTop (𝓝 y) := Iff.rfl
/-- Asymptotic compactness is inherited by subsets. -/
theorem IsAsymptoticallyCompactOn.mono (S : ContinuousSemiflow X) {B₁ B₂ : Set X}
    (h : B₁ ⊆ B₂) (hAC : IsAsymptoticallyCompactOn S B₂) : IsAsymptoticallyCompactOn S B₁ :=
  fun x t hx ht => hAC x t (fun n => h (hx n)) ht
/-- Precompactness of the forward orbit of `B` implies asymptotic compactness on `B`. -/
theorem isAsymptoticallyCompactOn_of_isCompact_closure (S : ContinuousSemiflow X) {B : Set X}
    (hK : IsCompact (closure (⋃ t ∈ Set.Ici (0 : ℝ), S.map t '' B))) :
    IsAsymptoticallyCompactOn S B := fun x t hx ht => by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (Ici_mem_atTop (0 : ℝ)))
  obtain ⟨y, _, ψ, hψ, hconv⟩ := hK.tendsto_subseq fun k : ℕ => subset_closure (mem_iUnion₂.mpr
    ⟨t (k + N), hN (k + N) (Nat.le_add_left N k), x (k + N), hx (k + N), rfl⟩)
  exact ⟨y, fun k => ψ k + N, fun _ _ hab => Nat.add_lt_add_right (hψ hab) N, hconv⟩
/-- Strict invariance: `S(t) A = A` for all `t ≥ 0`. -/
def IsStrictlyInvariantSet (S : ContinuousSemiflow X) (A : Set X) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → S.map t '' A = A
/-- Unfolding characterization of `IsStrictlyInvariantSet`. -/
theorem isStrictlyInvariantSet_def (S : ContinuousSemiflow X) (A : Set X) :
    IsStrictlyInvariantSet S A ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → S.map t '' A = A := by rfl
/-- Uniform attraction of `B` by `A` under `S`, guarding `Metric.infDist _ ∅ = 0`. -/
def AttractsSet (S : ContinuousSemiflow X) (A B : Set X) : Prop :=
  (B.Nonempty → A.Nonempty) ∧ ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ B, Metric.infDist (S.map t x) A < ε
/-- Attraction characterization via `Metric.infDist` when the target set `A` is nonempty. -/
theorem attractsSet_iff_infDist {S : ContinuousSemiflow X} {A B : Set X} (hA : A.Nonempty) :
    AttractsSet S A B ↔ ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ B, Metric.infDist (S.map t x) A < ε :=
  ⟨fun h => h.2, fun h => ⟨fun _ => hA, h⟩⟩
/-- Existential witness characterization of `AttractsSet`. -/
theorem attractsSet_iff_exists (S : ContinuousSemiflow X) (A B : Set X) :
    AttractsSet S A B ↔ ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ B, ∃ a ∈ A, dist (S.map t x) a < ε := by
  refine ⟨fun ⟨hne, h⟩ ε hε => ?_, fun h => ⟨fun ⟨x, hx⟩ => ?_, fun ε hε => ?_⟩⟩
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, le_rfl, fun _ _ _ hx => hx.elim⟩
    · obtain ⟨T, hT, hT'⟩ := h ε hε
      exact ⟨T, hT, fun t ht x hx => (Metric.infDist_lt_iff (hne hB)).mp (hT' t ht x hx)⟩
  · obtain ⟨T, _, hT'⟩ := h 1 zero_lt_one; obtain ⟨a, ha, _⟩ := hT' T le_rfl x hx; exact ⟨a, ha⟩
  · obtain ⟨T, hT, hT'⟩ := h ε hε
    exact ⟨T, hT, fun t ht x hx => by
      obtain ⟨a, ha, hda⟩ := hT' t ht x hx; exact (Metric.infDist_lt_iff ⟨a, ha⟩).mpr ⟨a, ha, hda⟩⟩
private theorem omegaLimit_nonempty_of_ac (S : ContinuousSemiflow X) {B : Set X}
    (hB : B.Nonempty) (hAC : IsAsymptoticallyCompactOn S B) :
    (semiflowOmegaLimit S B).Nonempty := by
  rcases hB with ⟨x₀, hx₀⟩
  obtain ⟨y, φ, hφ, hconv⟩ :=
    hAC (fun _ => x₀) (fun n : ℕ => (n : ℝ)) (fun _ => hx₀) tendsto_natCast_atTop_atTop
  exact ⟨y, (mem_semiflowOmegaLimit_iff S B y).mpr ⟨fun _ => x₀, fun n => (φ n : ℝ), fun _ => hx₀,
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop, hconv⟩⟩
private theorem omegaLimit_isCompact_of_ac (S : ContinuousSemiflow X) {B : Set X}
    (hAC : IsAsymptoticallyCompactOn S B) : IsCompact (semiflowOmegaLimit S B) := by
  rw [isCompact_iff_isSeqCompact]; intro y hy
  choose p hpB hpt hpdist using fun n => exists_approx_of_mem_omegaLimit (hy n) n
  have ht := tendsto_atTop_mono hpt tendsto_natCast_atTop_atTop
  obtain ⟨z, φ, hφ, hconv⟩ := hAC (fun n => (p n).1) (fun n => (p n).2) hpB ht
  refine ⟨z, (mem_semiflowOmegaLimit_iff S B z).mpr ⟨fun n => (p (φ n)).1, fun n => (p (φ n)).2,
    fun n => hpB (φ n), ht.comp hφ.tendsto_atTop, hconv⟩, φ, hφ, tendsto_iff_dist_tendsto_zero.mpr
      ?_⟩
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n => dist (S.map (p (φ n)).2 (p (φ n)).1) (y (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hpdist (φ n)).le) (hzero.comp hφ.tendsto_atTop)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h1.add (tendsto_iff_dist_tendsto_zero.mp hconv))
  simpa [dist_comm] using dist_triangle_left (y (φ n)) z (S.map (p (φ n)).2 (p (φ n)).1)
private theorem omegaLimit_isStrictlyInvariant_of_ac (S : ContinuousSemiflow X) {B : Set X}
    (hAC : IsAsymptoticallyCompactOn S B) : IsStrictlyInvariantSet S (semiflowOmegaLimit S B) := by
  intro s hs; apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, t, hxB, ht, hconv⟩ := (mem_semiflowOmegaLimit_iff S B y).mp hy
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (Ici_mem_atTop (0 : ℝ)))
    exact (mem_semiflowOmegaLimit_iff S B (S.map s y)).mpr ⟨fun k => x (k + N),
      fun k => s + t (k + N), fun k => hxB (k + N),
      tendsto_atTop_add_const_left atTop s (ht.comp (tendsto_add_atTop_nat N)),
      (((S.continuous_map hs).tendsto y).comp (hconv.comp (tendsto_add_atTop_nat N))).congr
        fun k => (S.map_add hs (hN (k + N) (Nat.le_add_left N k)) (x (k + N))).symm⟩
  · intro y hy; obtain ⟨x, t, hxB, ht, hconv⟩ := (mem_semiflowOmegaLimit_iff S B y).mp hy
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (Ici_mem_atTop s))
    have ht' : Tendsto (fun k => t (k + N) - s) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-s) (ht.comp (tendsto_add_atTop_nat N))
    obtain ⟨z, φ, hφ, hzconv⟩ := hAC (fun k => x (k + N)) (fun k => t (k + N) - s)
      (fun k => hxB (k + N)) ht'
    refine ⟨z, (mem_semiflowOmegaLimit_iff S B z).mpr ⟨fun k => x (φ k + N),
      fun k => t (φ k + N) - s, fun k => hxB (φ k + N), ht'.comp hφ.tendsto_atTop, hzconv⟩,
      tendsto_nhds_unique (((S.continuous_map hs).tendsto z).comp hzconv) (((hconv.comp
        (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop).congr fun k => by dsimp; rw [← S.map_add
          hs (sub_nonneg.mpr (hN (φ k + N) (Nat.le_add_left N (φ k)))) _, add_sub_cancel])⟩
private theorem omegaLimit_attracts_of_ac (S : ContinuousSemiflow X) {B : Set X}
    (hB : B.Nonempty) (hAC : IsAsymptoticallyCompactOn S B) :
    AttractsSet S (semiflowOmegaLimit S B) B := by
  rw [attractsSet_iff_infDist (omegaLimit_nonempty_of_ac S hB hAC)]
  intro ε hε; by_contra hnot; push Not at hnot
  choose p hpB hpt hpdist using fun n : ℕ => show ∃ p : X × ℝ, p.1 ∈ B ∧ (n : ℝ) ≤ p.2 ∧
      ε ≤ Metric.infDist (S.map p.2 p.1) (semiflowOmegaLimit S B) from by
    obtain ⟨t, ht, x, hx, hd⟩ := hnot (n : ℝ) (Nat.cast_nonneg n); exact ⟨(x, t), hx, ht, hd⟩
  have ht := tendsto_atTop_mono hpt tendsto_natCast_atTop_atTop
  obtain ⟨y, φ, hφ, hconv⟩ := hAC (fun n => (p n).1) (fun n => (p n).2) hpB ht
  have hy : y ∈ semiflowOmegaLimit S B := (mem_semiflowOmegaLimit_iff S B y).mpr
    ⟨fun n => (p (φ n)).1, fun n => (p (φ n)).2, fun n => hpB (φ n),
      ht.comp hφ.tendsto_atTop, hconv⟩
  linarith [ge_of_tendsto' (squeeze_zero (fun _ => Metric.infDist_nonneg)
    (fun n => Metric.infDist_le_dist_of_mem (x := S.map (p (φ n)).2 (p (φ n)).1) hy)
    (tendsto_iff_dist_tendsto_zero.mp hconv)) (fun n => hpdist (φ n))]
private theorem exists_pos_sep_of_disjoint_isCompact {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) : ∃ δ > 0, ∀ a ∈ K₁, ∀ b ∈ K₂, 2 * δ ≤ dist a b := by
  obtain ⟨a₀, ha₀, hmin⟩ := hK₁.exists_isMinOn hne₁ (Metric.continuous_infDist_pt K₂).continuousOn
  have hpos : 0 < Metric.infDist a₀ K₂ := lt_of_le_of_ne Metric.infDist_nonneg fun h0 =>
    Set.disjoint_left.mp hdisj ha₀ ((hK₂.isClosed.mem_iff_infDist_zero hne₂).mpr h0.symm)
  exact ⟨Metric.infDist a₀ K₂ / 2, by linarith, fun a ha b hb => by
    linarith [show Metric.infDist a₀ K₂ ≤ Metric.infDist a K₂ from hmin ha,
      Metric.infDist_le_dist_of_mem (x := a) hb]⟩
private theorem isConnected_of_compact_approx {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (happrox : ∀ δ > 0, ∃ W : Set X, IsConnected W ∧ (∀ z ∈ W, Metric.infDist z K < δ) ∧
      ∀ U : Set X, IsOpen U → (K ∩ U).Nonempty → (W ∩ U).Nonempty) : IsConnected K := by
  refine ⟨hne, ?_⟩; by_contra hnot; rw [IsPreconnected] at hnot; push Not at hnot
  obtain ⟨U, V, hU, hV, hcov, hneU, hneV, hdisjUV⟩ := hnot
  have hK₁ : IsCompact (K ∩ U) := (show K ∩ U = K \ V from Set.ext fun z =>
    ⟨fun ⟨hz, hzU⟩ => ⟨hz, fun hzV => hdisjUV.subset ⟨hz, hzU, hzV⟩⟩,
     fun ⟨hz, hzV⟩ => ⟨hz, (hcov hz).resolve_right hzV⟩⟩) ▸ hK.diff hV
  have hK₂ : IsCompact (K ∩ V) := (show K ∩ V = K \ U from Set.ext fun z =>
    ⟨fun ⟨hz, hzV⟩ => ⟨hz, fun hzU => hdisjUV.subset ⟨hz, hzU, hzV⟩⟩,
     fun ⟨hz, hzU⟩ => ⟨hz, (hcov hz).resolve_left hzU⟩⟩) ▸ hK.diff hU
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_of_disjoint_isCompact hK₁ hK₂ hneU hneV
    (Set.disjoint_iff.mpr fun _ ⟨⟨hz, hzU⟩, ⟨_, hzV⟩⟩ => hdisjUV.subset ⟨hz, hzU, hzV⟩)
  let U' : Set X := {z | Metric.infDist z (K ∩ U) < δ}
  let V' : Set X := {z | Metric.infDist z (K ∩ V) < δ}
  have hU' : IsOpen U' := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hV' : IsOpen V' := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  obtain ⟨W, hW, hWclose, hWmeet⟩ := happrox δ hδ; have hWsub : W ⊆ U' ∪ V' := fun z hz => by
    obtain ⟨a, ha, hda⟩ := (Metric.infDist_lt_iff hne).mp (hWclose z hz)
    rcases hcov ha with haU | haV
    · exact Or.inl ((Metric.infDist_lt_iff hneU).mpr ⟨a, ⟨ha, haU⟩, hda⟩)
    · exact Or.inr ((Metric.infDist_lt_iff hneV).mpr ⟨a, ⟨ha, haV⟩, hda⟩)
  obtain ⟨z, _, hzU', hzV'⟩ := hW.isPreconnected U' V' hU' hV' hWsub
    (hWmeet U' hU' (hneU.imp fun a ha =>
      ⟨ha.1, by change Metric.infDist a _ < δ; rw [Metric.infDist_zero_of_mem ha]; exact hδ⟩))
    (hWmeet V' hV' (hneV.imp fun a ha =>
      ⟨ha.1, by change Metric.infDist a _ < δ; rw [Metric.infDist_zero_of_mem ha]; exact hδ⟩))
  obtain ⟨a, ha, hda⟩ := (Metric.infDist_lt_iff hneU).mp hzU'
  obtain ⟨b, hb, hdb⟩ := (Metric.infDist_lt_iff hneV).mp hzV'
  linarith [hsep a ha b hb, dist_triangle_left a b z]
private theorem omegaLimit_isConnected_of_ac (S : ContinuousSemiflow X) {B : Set X}
    (hconn : IsConnected B) (hAC : IsAsymptoticallyCompactOn S B) :
    IsConnected (semiflowOmegaLimit S B) := by
  have hne := omegaLimit_nonempty_of_ac S hconn.nonempty hAC
  refine isConnected_of_compact_approx (omegaLimit_isCompact_of_ac S hAC) hne fun δ hδ => ?_
  obtain ⟨T, hT, hT'⟩ := (attractsSet_iff_infDist hne).mp
    (omegaLimit_attracts_of_ac S hconn.nonempty hAC) δ hδ
  have hD_t : IsConnected ({t : Set.Ici (0 : ℝ) | T ≤ t.1}) := by
    have hmap : IsConnected ((fun s : ℝ => (⟨max s 0, le_max_right s 0⟩ : Set.Ici (0 : ℝ))) ''
        Set.Ici T) :=
      isConnected_Ici.image _ ((continuous_id.max continuous_const).subtype_mk _).continuousOn
    convert hmap using 1; ext ⟨t, ht⟩; simp only [mem_ofPred_eq, mem_image, mem_Ici]
    refine ⟨fun hTt => ⟨t, hTt, Subtype.ext (max_eq_left ht)⟩, fun ⟨s, hTs, hst⟩ => ?_⟩
    have hv : max s 0 = t := congrArg Subtype.val hst; exact le_trans hTs (hv ▸ le_max_left s 0)
  refine ⟨(fun p : Set.Ici (0 : ℝ) × X => S.map p.1.1 p.2) ''
      ({t : Set.Ici (0 : ℝ) | T ≤ t.1} ×ˢ B),
    (hD_t.prod hconn).image _ S.continuous_uncurry.continuousOn,
    by rintro _ ⟨⟨⟨t, _⟩, x⟩, ⟨hTt, hxB⟩, rfl⟩; exact hT' t hTt x hxB, ?_⟩
  rintro U hU ⟨y, hyω, hyU⟩
  obtain ⟨x, t, hxB, ht, hconv⟩ := (mem_semiflowOmegaLimit_iff S B y).mp hyω
  obtain ⟨n, hTn, hSn⟩ := ((ht.eventually (Ici_mem_atTop T)).and
    (hconv.eventually (hU.mem_nhds hyU))).exists
  exact ⟨S.map (t n) (x n), ⟨⟨⟨t n, le_trans hT hTn⟩, x n⟩, ⟨hTn, hxB n⟩, rfl⟩, hSn⟩
/-- Fundamental structure theorem for omega-limit sets of asymptotically compact sets. -/
theorem omegaLimitSet_compactConnectedInvariant (S : ContinuousSemiflow X) {B : Set X}
    (hB : B.Nonempty) (hAC : IsAsymptoticallyCompactOn S B) :
    (semiflowOmegaLimit S B).Nonempty ∧ IsCompact (semiflowOmegaLimit S B) ∧
      IsStrictlyInvariantSet S (semiflowOmegaLimit S B) ∧
      AttractsSet S (semiflowOmegaLimit S B) B ∧
      (IsConnected B → IsConnected (semiflowOmegaLimit S B)) :=
  ⟨omegaLimit_nonempty_of_ac S hB hAC, omegaLimit_isCompact_of_ac S hAC,
    omegaLimit_isStrictlyInvariant_of_ac S hAC, omegaLimit_attracts_of_ac S hB hAC,
    fun hconn => omegaLimit_isConnected_of_ac S hconn hAC⟩
/-- Corollary for a single asymptotically compact orbit. -/
theorem omegaLimitSet_singleton_compactConnectedInvariant (S : ContinuousSemiflow X) (x : X)
    (hAC : IsAsymptoticallyCompactOn S {x}) :
    (semiflowOmegaLimit S {x}).Nonempty ∧ IsCompact (semiflowOmegaLimit S {x}) ∧
      IsStrictlyInvariantSet S (semiflowOmegaLimit S {x}) ∧
      AttractsSet S (semiflowOmegaLimit S {x}) {x} ∧ IsConnected (semiflowOmegaLimit S {x}) := by
  have h := omegaLimitSet_compactConnectedInvariant S (singleton_nonempty x) hAC
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2 isConnected_singleton⟩
end SemiflowBasic
/-! ## Section 2: Global Attractors and LaSalle Gradient Structure -/
section GlobalAttractorLyapunov
variable {X : Type u} [MetricSpace X]
/-- A bounded absorbing set `B₀` absorbs every bounded subset of `X` in finite time. -/
def IsBoundedAbsorbingSet (S : ContinuousSemiflow X) (B₀ : Set X) : Prop :=
  Bornology.IsBounded B₀ ∧ ∀ B, Bornology.IsBounded B → ∃ T ≥ 0, ∀ t ≥ T, S.map t '' B ⊆ B₀
/-- Unapplied definitional equation for `IsBoundedAbsorbingSet`. -/
theorem isBoundedAbsorbingSet_def (S : ContinuousSemiflow X) :
    IsBoundedAbsorbingSet S = fun B₀ => Bornology.IsBounded B₀ ∧
      ∀ B, Bornology.IsBounded B → ∃ T ≥ 0, ∀ t ≥ T, S.map t '' B ⊆ B₀ := by rfl
/-- Unfolding characterization of `IsBoundedAbsorbingSet`. -/
theorem isBoundedAbsorbingSet_iff (S : ContinuousSemiflow X) (B₀ : Set X) :
    IsBoundedAbsorbingSet S B₀ ↔ Bornology.IsBounded B₀ ∧
      ∀ B, Bornology.IsBounded B → ∃ T ≥ 0, ∀ t ≥ T, S.map t '' B ⊆ B₀ := Iff.rfl
/-- A global attractor `A` is a compact strictly invariant set attracting every bounded set. -/
def IsGlobalAttractorSet (S : ContinuousSemiflow X) (A : Set X) : Prop :=
  IsCompact A ∧ IsStrictlyInvariantSet S A ∧ ∀ B, Bornology.IsBounded B → AttractsSet S A B
/-- Unapplied definitional equation for `IsGlobalAttractorSet`. -/
theorem isGlobalAttractorSet_def (S : ContinuousSemiflow X) :
    IsGlobalAttractorSet S = fun A => IsCompact A ∧ IsStrictlyInvariantSet S A ∧
      ∀ B, Bornology.IsBounded B → AttractsSet S A B := by rfl
/-- Unfolding characterization of `IsGlobalAttractorSet`. -/
theorem isGlobalAttractorSet_iff (S : ContinuousSemiflow X) (A : Set X) :
    IsGlobalAttractorSet S A ↔ IsCompact A ∧ IsStrictlyInvariantSet S A ∧
      ∀ B, Bornology.IsBounded B → AttractsSet S A B := Iff.rfl
/-- Existence of a global attractor as `semiflowOmegaLimit S B₀`. -/
theorem globalAttractor_exists_of_absorbing (S : ContinuousSemiflow X) {B₀ : Set X}
    (hB₀ : B₀.Nonempty) (hAbs : IsBoundedAbsorbingSet S B₀)
    (hAC : IsAsymptoticallyCompactOn S B₀) : IsGlobalAttractorSet S (semiflowOmegaLimit S B₀) := by
  obtain ⟨hne, hcomp, hinv, hattr, _⟩ := omegaLimitSet_compactConnectedInvariant S hB₀ hAC
  refine ⟨hcomp, hinv, fun B hB => (attractsSet_iff_infDist hne).mpr fun ε hε => ?_⟩
  obtain ⟨T₁, hT₁, hT₁'⟩ := hAbs.2 B hB
  obtain ⟨T₂, hT₂, hT₂'⟩ := (attractsSet_iff_infDist hne).mp hattr ε hε
  refine ⟨T₁ + T₂, by linarith, fun t ht x hx => ?_⟩
  rw [show S.map t x = S.map (t - T₁) (S.map T₁ x) by
    rw [← S.map_add (by linarith) hT₁ x, sub_add_cancel]]
  exact hT₂' (t - T₁) (by linarith) (S.map T₁ x) (hT₁' T₁ le_rfl ⟨x, hx, rfl⟩)
/-- Maximal bounded invariance of a global attractor. -/
theorem globalAttractor_maximal_bounded_invariant (S : ContinuousSemiflow X) {A B : Set X}
    (hA : IsGlobalAttractorSet S A) (hB : Bornology.IsBounded B)
    (hInv : ∀ t ≥ 0, B ⊆ S.map t '' B) : B ⊆ A := fun x hx => by
  have hAttr := hA.2.2 B hB; refine (hA.1.isClosed.mem_iff_infDist_zero (hAttr.1 ⟨x, hx⟩)).mpr
    (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) Metric.infDist_nonneg)
  obtain ⟨T, hT, hT'⟩ := hAttr.2 ε hε
  obtain ⟨y, hyB, hyx⟩ := hInv T hT hx; linarith [hyx ▸ hT' T le_rfl y hyB]
/-- Uniqueness of the global attractor. -/
theorem globalAttractor_unique (S : ContinuousSemiflow X) {A₁ A₂ : Set X}
    (h₁ : IsGlobalAttractorSet S A₁) (h₂ : IsGlobalAttractorSet S A₂) : A₁ = A₂ := Subset.antisymm
  (globalAttractor_maximal_bounded_invariant S h₂ h₁.1.isBounded fun _ t => (h₁.2.1 t).symm.subset)
  (globalAttractor_maximal_bounded_invariant S h₁ h₂.1.isBounded fun _ t => (h₂.2.1 t).symm.subset)
/-- Connectedness of the global attractor given a connected bounded absorbing set. -/
theorem globalAttractor_isConnected_of_absorbing (S : ContinuousSemiflow X) {A B₀ : Set X}
    (hconn : IsConnected B₀) (hAbs : IsBoundedAbsorbingSet S B₀)
    (hAC : IsAsymptoticallyCompactOn S B₀) (hA : IsGlobalAttractorSet S A) : IsConnected A := by
  rw [globalAttractor_unique S hA (globalAttractor_exists_of_absorbing S hconn.nonempty hAbs hAC)]
  exact (omegaLimitSet_compactConnectedInvariant S hconn.nonempty hAC).2.2.2.2 hconn
/-- An equilibrium point of `S`: `S(t) x = x` for all `t ≥ 0`. -/
def IsEquilibrium (S : ContinuousSemiflow X) (x : X) : Prop := ∀ ⦃t : ℝ⦄, 0 ≤ t → S.map t x = x
/-- Unapplied definitional equation for `IsEquilibrium`. -/
theorem isEquilibrium_def (S : ContinuousSemiflow X) :
    IsEquilibrium S = fun x => ∀ ⦃t : ℝ⦄, 0 ≤ t → S.map t x = x := by rfl
/-- Unfolding characterization of `IsEquilibrium`. -/
theorem isEquilibrium_iff (S : ContinuousSemiflow X) (x : X) : IsEquilibrium S x ↔
    ∀ ⦃t : ℝ⦄, 0 ≤ t → S.map t x = x := Iff.rfl
/-- The set of equilibria of `S`. -/
def equilibriaSet (S : ContinuousSemiflow X) : Set X := {x | IsEquilibrium S x}
/-- Membership characterization of `equilibriaSet S`. -/
@[simp] theorem mem_equilibriaSet_iff (S : ContinuousSemiflow X) (x : X) :
    x ∈ equilibriaSet S ↔ IsEquilibrium S x := Iff.rfl
/-- A strict Lyapunov function for `S`: continuous, nonincreasing along trajectories, and strictly
decreasing along every positive time step from any non-equilibrium point. -/
def IsStrictLyapunovFunction (S : ContinuousSemiflow X) (V : X → ℝ) : Prop :=
  Continuous V ∧ (∀ x, ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S.map t x) ≤ V x) ∧
    (∀ x, ¬ IsEquilibrium S x → ∀ ⦃t : ℝ⦄, 0 < t → V (S.map t x) < V x)
/-- Unapplied definitional equation for `IsStrictLyapunovFunction`. -/
theorem isStrictLyapunovFunction_def (S : ContinuousSemiflow X) :
    IsStrictLyapunovFunction S = fun V => Continuous V ∧
      (∀ x, ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S.map t x) ≤ V x) ∧
      (∀ x, ¬ IsEquilibrium S x → ∀ ⦃t : ℝ⦄, 0 < t → V (S.map t x) < V x) := by rfl
/-- Unfolding characterization of `IsStrictLyapunovFunction`. -/
theorem isStrictLyapunovFunction_iff (S : ContinuousSemiflow X) (V : X → ℝ) :
    IsStrictLyapunovFunction S V ↔ Continuous V ∧ (∀ x, ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S.map t x) ≤ V x) ∧
      (∀ x, ¬ IsEquilibrium S x → ∀ ⦃t : ℝ⦄, 0 < t → V (S.map t x) < V x) := Iff.rfl
/-- A point where a strict Lyapunov function is unchanged at some `t > 0` is an equilibrium. -/
theorem IsStrictLyapunovFunction.isEquilibrium_of_eq_pos {S : ContinuousSemiflow X} {V : X → ℝ}
    (hV : IsStrictLyapunovFunction S V) {x : X} {t : ℝ} (ht : 0 < t) (heq : V (S.map t x) = V x) :
    IsEquilibrium S x := by by_contra hne; exact (hV.2.2 x hne ht).ne heq
/-- A point whose forward orbit keeps a strict Lyapunov function constant is an equilibrium. -/
theorem IsStrictLyapunovFunction.isEquilibrium_of_const_orbit {S : ContinuousSemiflow X}
    {V : X → ℝ} (hV : IsStrictLyapunovFunction S V) {x : X}
    (hconst : ∀ t ≥ 0, V (S.map t x) = V x) : IsEquilibrium S x :=
  hV.isEquilibrium_of_eq_pos zero_lt_one (hconst 1 zero_le_one)
/-- A complete orbit of `S`: `S(s) (γ t) = γ (t + s)` for all `t ∈ ℝ` and `s ≥ 0`. -/
def IsCompleteOrbit (S : ContinuousSemiflow X) (γ : ℝ → X) : Prop :=
  ∀ (t : ℝ) ⦃s : ℝ⦄, 0 ≤ s → S.map s (γ t) = γ (t + s)
/-- Unapplied definitional equation for `IsCompleteOrbit`. -/
theorem isCompleteOrbit_def (S : ContinuousSemiflow X) :
    IsCompleteOrbit S = fun γ => ∀ (t : ℝ) ⦃s : ℝ⦄, 0 ≤ s → S.map s (γ t) = γ (t + s) := by rfl
/-- Unfolding characterization of `IsCompleteOrbit`. -/
theorem isCompleteOrbit_iff (S : ContinuousSemiflow X) (γ : ℝ → X) :
    IsCompleteOrbit S γ ↔ ∀ (t : ℝ) ⦃s : ℝ⦄, 0 ≤ s → S.map s (γ t) = γ (t + s) := Iff.rfl
/-- Every complete orbit of a continuous semiflow is continuous on `ℝ`. -/
theorem IsCompleteOrbit.continuous {S : ContinuousSemiflow X} {γ : ℝ → X}
    (hγ : IsCompleteOrbit S γ) : Continuous γ := continuous_iff_continuousAt.mpr fun t₀ => by
  have hg : Continuous (fun t : ℝ => S.map (max (t - (t₀ - 1)) 0) (γ (t₀ - 1))) :=
    (S.continuous_orbit _).comp
      (((continuous_id.sub continuous_const).max continuous_const).subtype_mk fun _ =>
        le_max_right _ _)
  refine hg.continuousAt.congr (Filter.EventuallyEq.symm ?_)
  filter_upwards [Ioi_mem_nhds (by linarith : t₀ - 1 < t₀)] with t ht
  have hnn : 0 ≤ t - (t₀ - 1) := sub_nonneg.mpr (le_of_lt ht)
  change γ t = S.map (max (t - (t₀ - 1)) 0) (γ (t₀ - 1))
  rw [max_eq_left hnn, hγ (t₀ - 1) hnn, add_sub_cancel]
/-- The alpha-limit set of a complete curve `γ : ℝ → X`. -/
def alphaLimitSet (γ : ℝ → X) : Set X :=
  {y | ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧ Tendsto (fun n => γ (t n)) atTop (𝓝 y)}
/-- Membership characterization of `alphaLimitSet γ`. -/
@[simp] theorem mem_alphaLimitSet_iff (γ : ℝ → X) (y : X) :
    y ∈ alphaLimitSet γ ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧ Tendsto (fun n => γ (t n)) atTop (𝓝 y) := Iff.rfl
/-- Complete orbit lifting on strictly invariant sets. -/
theorem exists_completeOrbit_in_invariant (S : ContinuousSemiflow X) {A : Set X}
    (hInv : IsStrictlyInvariantSet S A) {x : X} (hx : x ∈ A) :
    ∃ γ : ℝ → X, IsCompleteOrbit S γ ∧ γ 0 = x ∧ ∀ t, γ t ∈ A := by
  choose pred hpred using fun a : {z : X // z ∈ A} =>
    show ∃ b : {z : X // z ∈ A}, S.map 1 b.1 = a.1 from by
      rcases (hInv zero_le_one).symm.subset a.2 with ⟨b, hbA, hba⟩; exact ⟨⟨b, hbA⟩, hba⟩
  let u : ℕ → {z : X // z ∈ A} := fun n => pred^[n] ⟨x, hx⟩
  have hu_compat : ∀ (n k : ℕ) (r : ℝ), 0 ≤ r →
      S.map (r + (k : ℝ)) (u (n + k)).1 = S.map r (u n).1 := fun n k =>
    Nat.rec (fun _ _ => by simp) (fun k ih r hr => by
      rw [show r + ((k + 1 : ℕ) : ℝ) = (r + (k : ℝ)) + 1 by push_cast; ring,
        S.map_add (by positivity) zero_le_one, show n + (k + 1) = (n + k) + 1 by omega,
        show u ((n + k) + 1) = pred (u (n + k)) from Function.iterate_succ_apply' pred _ _,
        hpred (u (n + k))]; exact ih r hr) k
  let nOf : ℝ → ℕ := fun t => Nat.ceil (max (-t) 0)
  have hnOf : ∀ t : ℝ, 0 ≤ t + (nOf t : ℝ) := fun t => by
    linarith [Nat.le_ceil (max (-t) 0), le_max_left (-t) 0]
  let γ : ℝ → X := fun t => S.map (t + (nOf t : ℝ)) (u (nOf t)).1
  have hγ_eq : ∀ (t : ℝ) (m : ℕ), nOf t ≤ m → γ t = S.map (t + (m : ℝ)) (u m).1 := fun t m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show t + ((nOf t + k : ℕ) : ℝ) = (t + (nOf t : ℝ)) + (k : ℝ) by push_cast; ring]
    exact (hu_compat (nOf t) k (t + (nOf t : ℝ)) (hnOf t)).symm
  refine ⟨γ, fun t s hs => ?_, by change S.map _ _ = x; simp [nOf, u], fun t =>
    (hInv (hnOf t)).subset ⟨(u (nOf t)).1, (u (nOf t)).2, rfl⟩⟩
  let m := max (nOf t) (nOf (t + s))
  have hle : (nOf t : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  rw [hγ_eq t m (le_max_left _ _), hγ_eq (t + s) m (le_max_right _ _),
    ← S.map_add hs (by linarith [hnOf t])]; congr 1; ring
/-- LaSalle's invariance principle for an asymptotically compact single orbit. -/
theorem lasalle_omegaLimit_subset_equilibria (S : ContinuousSemiflow X) {V : X → ℝ}
    (hV : IsStrictLyapunovFunction S V) (x : X) (hAC : IsAsymptoticallyCompactOn S {x}) :
    semiflowOmegaLimit S {x} ⊆ equilibriaSet S := by
  obtain ⟨_, _, hinv, _, _⟩ := omegaLimitSet_singleton_compactConnectedInvariant S x hAC
  have hle : ∀ a ∈ semiflowOmegaLimit S {x}, ∀ b ∈ semiflowOmegaLimit S {x}, V a ≤ V b := by
    intro a ha b hb
    obtain ⟨xa, ta, hxa, hta, hconva⟩ := (mem_semiflowOmegaLimit_iff S {x} a).mp ha
    obtain ⟨xb, tb, hxb, htb, hconvb⟩ := (mem_semiflowOmegaLimit_iff S {x} b).mp hb
    have hVa : Tendsto (fun n => V (S.map (ta n) x)) atTop (𝓝 (V a)) := ((hV.1.tendsto a).comp
      hconva).congr fun n => by dsimp; rw [mem_singleton_iff.mp (hxa n)]
    have hVb : Tendsto (fun n => V (S.map (tb n) x)) atTop (𝓝 (V b)) := ((hV.1.tendsto b).comp
      hconvb).congr fun n => by dsimp; rw [mem_singleton_iff.mp (hxb n)]
    refine ge_of_tendsto hVb (by
      filter_upwards [htb.eventually (Ici_mem_atTop (0 : ℝ))] with m hm
      refine le_of_tendsto hVa ?_
      filter_upwards [hta.eventually (Ici_mem_atTop (tb m))] with n hn
      rw [show S.map (ta n) x = S.map (ta n - tb m) (S.map (tb m) x) by
        rw [← S.map_add (sub_nonneg.mpr hn) hm x, sub_add_cancel]]
      exact hV.2.1 _ (sub_nonneg.mpr hn))
  intro y hy; refine hV.isEquilibrium_of_const_orbit fun t ht => ?_
  have hty : S.map t y ∈ semiflowOmegaLimit S {x} := (hinv ht).subset ⟨y, hy, rfl⟩
  exact le_antisymm (hle _ hty y hy) (hle y hy _ hty)
private theorem alphaLimitSet_eq_iInter (γ : ℝ → X) :
    alphaLimitSet γ = ⋂ T : ℝ, closure (γ '' Set.Iic T) := by
  ext y; rw [mem_alphaLimitSet_iff, mem_iInter]
  refine ⟨fun ⟨t, ht, hconv⟩ T => mem_closure_of_tendsto hconv (by
    filter_upwards [ht.eventually (Iic_mem_atBot T)] with n hn; exact ⟨t n, hn, rfl⟩), fun hy => ?_⟩
  choose t ht hdist using fun n : ℕ => show ∃ t : ℝ, t ≤ -(n : ℝ) ∧
      dist (γ t) y < 1 / ((n : ℝ) + 1) from by
    rcases Metric.mem_closure_iff.mp (hy (-(n : ℝ))) (1 / ((n : ℝ) + 1)) (by positivity) with
      ⟨_, ⟨t, ht, rfl⟩, hdist⟩; exact ⟨t, ht, by simpa [dist_comm] using hdist⟩
  exact ⟨t, tendsto_atBot_mono ht (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))⟩
private theorem alphaLimitSet_properties (S : ContinuousSemiflow X) {A : Set X} {γ : ℝ → X}
    (hK : IsCompact A) (hγ : IsCompleteOrbit S γ) (hγA : ∀ t, γ t ∈ A) :
    (alphaLimitSet γ).Nonempty ∧ IsCompact (alphaLimitSet γ) ∧
      IsStrictlyInvariantSet S (alphaLimitSet γ) ∧
      Tendsto (fun t => Metric.infDist (γ t) (alphaLimitSet γ)) atBot (𝓝 0) ∧
      IsConnected (alphaLimitSet γ) := by
  have hcomp : IsCompact (alphaLimitSet γ) := hK.of_isClosed_subset (alphaLimitSet_eq_iInter γ ▸
    isClosed_iInter fun _ => isClosed_closure) fun y ⟨t, _, hc⟩ =>
      hK.isClosed.mem_of_tendsto hc (Eventually.of_forall fun n => hγA (t n))
  have hne : (alphaLimitSet γ).Nonempty := by
    obtain ⟨y, _, φ, hφ, hconv⟩ := hK.tendsto_subseq (fun n : ℕ => hγA (-(n : ℝ)))
    exact ⟨y, fun n => -(φ n : ℝ), tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop), hconv⟩
  have hinv : IsStrictlyInvariantSet S (alphaLimitSet γ) := fun s hs => Subset.antisymm
    (by rintro _ ⟨y, ⟨t, ht, hconv⟩, rfl⟩
        exact ⟨fun n => t n + s, tendsto_atBot.mpr fun b => by
            filter_upwards [tendsto_atBot.mp ht (b - s)] with n hn; linarith,
          (((S.continuous_map hs).tendsto y).comp hconv).congr fun n => hγ (t n) hs⟩)
    (by rintro y ⟨t, ht, hconv⟩
        obtain ⟨z, _, φ, hφ, hzconv⟩ := hK.tendsto_subseq (fun n => hγA (t n - s))
        exact ⟨z, ⟨fun n => t (φ n) - s, tendsto_atBot.mpr fun b => by
            filter_upwards [tendsto_atBot.mp (ht.comp hφ.tendsto_atTop) (b + s)] with n hn
            dsimp only [Function.comp_apply] at hn; linarith, hzconv⟩,
          tendsto_nhds_unique (((S.continuous_map hs).tendsto z).comp hzconv)
            ((hconv.comp hφ.tendsto_atTop).congr fun n => by
              dsimp only [Function.comp_apply]; rw [hγ (t (φ n) - s) hs, sub_add_cancel])⟩)
  have htend : Tendsto (fun t => Metric.infDist (γ t) (alphaLimitSet γ)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot
    rw [Filter.Eventually, mem_atBot_sets] at hnot; push Not at hnot
    choose t ht hge using fun n : ℕ => show ∃ t : ℝ, t ≤ -(n : ℝ) ∧
        ε ≤ Metric.infDist (γ t) (alphaLimitSet γ) from by
      obtain ⟨t, ht, hg⟩ := hnot (-(n : ℝ))
      exact ⟨t, ht, by simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hg⟩
    obtain ⟨y, _, φ, hφ, hconv⟩ := hK.tendsto_subseq (fun n => hγA (t n))
    have hy : y ∈ alphaLimitSet γ := ⟨fun n => t (φ n), (tendsto_atBot_mono ht
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).comp hφ.tendsto_atTop, hconv⟩
    linarith [ge_of_tendsto' (squeeze_zero (fun _ => Metric.infDist_nonneg)
      (fun n => Metric.infDist_le_dist_of_mem (x := γ (t (φ n))) hy)
      (tendsto_iff_dist_tendsto_zero.mp hconv)) (fun n => hge (φ n))]
  refine ⟨hne, hcomp, hinv, htend, isConnected_of_compact_approx hcomp hne fun δ hδ => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atBot.mp (htend.eventually (Metric.ball_mem_nhds 0 hδ))
  refine ⟨γ '' Set.Iic T, isConnected_Iic.image γ hγ.continuous.continuousOn, fun _ ⟨t, ht, h⟩ =>
    h ▸ by simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hT t ht,
    fun U hU ⟨y, ⟨t, ht, hconv⟩, hyU⟩ => by
      obtain ⟨n, htn, hgn⟩ := ((ht.eventually (Iic_mem_atBot T)).and
        (hconv.eventually (hU.mem_nhds hyU))).exists; exact ⟨γ (t n), ⟨t n, htn, rfl⟩, hgn⟩⟩
private theorem alphaLimitSet_subset_equilibria (S : ContinuousSemiflow X) {A : Set X} {γ : ℝ → X}
    {V : X → ℝ} (hK : IsCompact A) (hγ : IsCompleteOrbit S γ) (hγA : ∀ t, γ t ∈ A)
    (hV : IsStrictLyapunovFunction S V) : alphaLimitSet γ ⊆ equilibriaSet S := by
  obtain ⟨_, _, hinv, _, _⟩ := alphaLimitSet_properties S hK hγ hγA
  have hle : ∀ a ∈ alphaLimitSet γ, ∀ b ∈ alphaLimitSet γ, V a ≤ V b := by
    rintro a ⟨ta, _, hconva⟩ b ⟨tb, htb, hconvb⟩
    refine le_of_tendsto' ((hV.1.tendsto a).comp hconva) fun m =>
      ge_of_tendsto ((hV.1.tendsto b).comp hconvb) (by
        filter_upwards [htb.eventually (Iic_mem_atBot (ta m))] with n hn
        dsimp only [Function.comp_apply]; have hnn : 0 ≤ ta m - tb n := sub_nonneg.mpr hn
        rw [show γ (ta m) = S.map (ta m - tb n) (γ (tb n)) by rw [hγ (tb n) hnn, add_sub_cancel]]
        exact hV.2.1 _ hnn)
  intro y hy; refine hV.isEquilibrium_of_const_orbit fun t ht => ?_
  have hty : S.map t y ∈ alphaLimitSet γ := (hinv ht).subset ⟨y, hy, rfl⟩
  exact le_antisymm (hle _ hty y hy) (hle y hy _ hty)
/-- Main gradient global attractor theorem and unstable-set characterization of `A`. -/
theorem globalAttractor_gradientLyapunov_equilibria (S : ContinuousSemiflow X) {A : Set X}
    {V : X → ℝ} (hA : IsGlobalAttractorSet S A) (hV : IsStrictLyapunovFunction S V) :
    (∀ x ∈ A, ∃ γ : ℝ → X, IsCompleteOrbit S γ ∧ γ 0 = x ∧ (∀ t, γ t ∈ A) ∧
      (semiflowOmegaLimit S {x}).Nonempty ∧ IsCompact (semiflowOmegaLimit S {x}) ∧
      IsConnected (semiflowOmegaLimit S {x}) ∧ semiflowOmegaLimit S {x} ⊆ equilibriaSet S ∧
      (alphaLimitSet γ).Nonempty ∧ IsCompact (alphaLimitSet γ) ∧ IsConnected (alphaLimitSet γ) ∧
      alphaLimitSet γ ⊆ equilibriaSet S ∧
      Tendsto (fun t => Metric.infDist (γ t) (equilibriaSet S)) atTop (𝓝 0) ∧
      Tendsto (fun t => Metric.infDist (γ t) (equilibriaSet S)) atBot (𝓝 0) ∧
      (x ∉ equilibriaSet S → ∀ y_ω ∈ semiflowOmegaLimit S {x}, ∀ y_α ∈ alphaLimitSet γ,
        V y_ω < V x ∧ V x < V y_α)) ∧ (∀ x : X, x ∈ A ↔ ∃ γ : ℝ → X, IsCompleteOrbit S γ ∧
      γ 0 = x ∧ Bornology.IsBounded (Set.range γ) ∧
      Tendsto (fun t => Metric.infDist (γ t) (equilibriaSet S)) atBot (𝓝 0)) := by
  refine ⟨fun x hx => ?_, fun x => ⟨fun hx => ?_, fun ⟨γ, hγ, hγ0, hbd, _⟩ => ?_⟩⟩
  · obtain ⟨γ, hγ, hγ0, hγA⟩ := exists_completeOrbit_in_invariant S hA.2.1 hx
    have hAC : IsAsymptoticallyCompactOn S {x} := isAsymptoticallyCompactOn_of_isCompact_closure S
      (hA.1.of_isClosed_subset isClosed_closure (hA.1.isClosed.closure_subset_iff.mpr
        (iUnion₂_subset fun t ht => by
          rintro _ ⟨z, hz, rfl⟩; rw [mem_singleton_iff.mp hz]
          have hmem : S.map t x ∈ S.map t '' A := ⟨x, hx, rfl⟩; rwa [hA.2.1 ht] at hmem)))
    obtain ⟨hωne, hωcomp, _, hωattr, hωconn⟩ :=
      omegaLimitSet_singleton_compactConnectedInvariant S x hAC
    have hωeq := lasalle_omegaLimit_subset_equilibria S hV x hAC
    obtain ⟨hαne, hαcomp, _, hαtend, hαconn⟩ := alphaLimitSet_properties S hA.1 hγ hγA
    have hαeq := alphaLimitSet_subset_equilibria S hA.1 hγ hγA hV
    have htendTop : Tendsto (fun t => Metric.infDist (γ t) (equilibriaSet S)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨T, hT, hT'⟩ := (attractsSet_iff_infDist hωne).mp hωattr ε hε
      filter_upwards [Ici_mem_atTop T] with t ht
      have hgt : γ t = S.map t x := by rw [← hγ0, hγ 0 (le_trans hT ht), zero_add]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      exact lt_of_le_of_lt (Metric.infDist_le_infDist_of_subset hωeq hωne) (hgt ▸ hT' t ht x rfl)
    refine ⟨γ, hγ, hγ0, hγA, hωne, hωcomp, hωconn, hωeq, hαne, hαcomp, hαconn, hαeq, htendTop,
      squeeze_zero (fun _ => Metric.infDist_nonneg)
        (fun t => Metric.infDist_le_infDist_of_subset hαeq hαne) hαtend,
      fun hnotE y_ω hy_ω y_α hy_α => ⟨?_, ?_⟩⟩
    · obtain ⟨xw, tw, hxw, htw, hconvw⟩ := (mem_semiflowOmegaLimit_iff S {x} y_ω).mp hy_ω
      have hVw : Tendsto (fun n => V (S.map (tw n) x)) atTop (𝓝 (V y_ω)) := ((hV.1.tendsto
        y_ω).comp hconvw).congr fun n => by dsimp; rw [mem_singleton_iff.mp (hxw n)]
      exact lt_of_le_of_lt (le_of_tendsto hVw (by
        filter_upwards [htw.eventually (Ici_mem_atTop (1 : ℝ))] with n hn
        rw [show S.map (tw n) x = S.map (tw n - 1) (S.map 1 x) by
          rw [← S.map_add (sub_nonneg.mpr hn) zero_le_one x, sub_add_cancel]]
        exact hV.2.1 _ (sub_nonneg.mpr hn))) (hV.2.2 x hnotE zero_lt_one)
    · obtain ⟨ta, hta, hconva⟩ := hy_α
      have hle2 : V (γ (-1)) ≤ V y_α := ge_of_tendsto ((hV.1.tendsto y_α).comp hconva) (by
        filter_upwards [hta.eventually (Iic_mem_atBot (-1 : ℝ))] with n hn
        have hnn : 0 ≤ (-1 : ℝ) - ta n := sub_nonneg.mpr hn
        rw [show γ (-1) = S.map ((-1 : ℝ) - ta n) (γ (ta n)) by rw [hγ (ta n) hnn, add_sub_cancel]]
        exact hV.2.1 _ hnn)
      have hrew : S.map 1 (γ (-1)) = x := by rw [hγ (-1) zero_le_one]; simpa using hγ0
      have hnotE' : ¬ IsEquilibrium S (γ (-1)) := fun hEq =>
        hnotE (by rw [← hrew, hEq zero_le_one]; exact hEq)
      exact lt_of_lt_of_le (hrew ▸ hV.2.2 (γ (-1)) hnotE' zero_lt_one) hle2
  · obtain ⟨γ, hγ, hγ0, hγA⟩ := exists_completeOrbit_in_invariant S hA.2.1 hx
    obtain ⟨hαne, _, _, hαtend, _⟩ := alphaLimitSet_properties S hA.1 hγ hγA
    exact ⟨γ, hγ, hγ0, hA.1.isBounded.subset (by rintro _ ⟨t, rfl⟩; exact hγA t),
      squeeze_zero (fun _ => Metric.infDist_nonneg) (fun t => Metric.infDist_le_infDist_of_subset
        (alphaLimitSet_subset_equilibria S hA.1 hγ hγA hV) hαne) hαtend⟩
  · exact globalAttractor_maximal_bounded_invariant S hA hbd
      (by rintro t ht _ ⟨s, hs⟩
          exact ⟨γ (s - t), ⟨s - t, rfl⟩, by rw [hγ (s - t) ht, sub_add_cancel, hs]⟩) ⟨0, hγ0⟩
/-! ### Non-Vacuity Witness for Sections 1 and 2: Exponential Contraction Semiflow on `ℝ` -/
theorem expDecay_isBoundedAbsorbingSet :
    IsBoundedAbsorbingSet ContinuousSemiflow.expDecay (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨isBounded_Icc (-1) 1, fun B hB => ?_⟩; obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1; have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨Real.log M, Real.log_nonneg (le_max_right R 1), fun t ht y ⟨x, hx, hy⟩ => ?_⟩
  subst hy; simp only [ContinuousSemiflow.expDecay_map]; refine abs_le.mp ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]; have hexp : Real.exp (-t) ≤ M⁻¹ := Real.exp_neg t ▸
    inv_anti₀ hMpos (by rw [← Real.exp_log hMpos]; exact Real.exp_le_exp.mpr ht)
  exact (mul_le_mul hexp (le_trans (by simpa [Real.dist_eq] using hR hx) (le_max_left R 1))
    (abs_nonneg x) (inv_nonneg.mpr hMpos.le)).trans_eq (inv_mul_cancel₀ hMpos.ne')
/-- `ContinuousSemiflow.expDecay` is asymptotically compact on `[-1, 1]`. -/
theorem expDecay_isAsymptoticallyCompactOn_Icc :
    IsAsymptoticallyCompactOn ContinuousSemiflow.expDecay (Set.Icc (-1 : ℝ) 1) := by
  refine isAsymptoticallyCompactOn_of_isCompact_closure ContinuousSemiflow.expDecay
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
      ((isClosed_Icc (a := (-1 : ℝ)) (b :=
        1)).closure_subset_iff.mpr (iUnion₂_subset fun t ht => ?_)))
  rintro _ ⟨x, hx, rfl⟩; simp only [ContinuousSemiflow.expDecay_map]; refine abs_le.mp ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht])
  nlinarith [abs_nonneg x, abs_le.mpr hx, Real.exp_pos (-t)]
/-- The omega-limit set of `[-1, 1]` under `ContinuousSemiflow.expDecay` is `{0}`. -/
theorem expDecay_omegaLimit_Icc :
    semiflowOmegaLimit ContinuousSemiflow.expDecay (Set.Icc (-1 : ℝ) 1) = {0} := by
  ext y; rw [mem_semiflowOmegaLimit_iff, mem_singleton_iff]
  refine ⟨fun ⟨x, t, hx, ht, hconv⟩ => tendsto_nhds_unique hconv ?_, fun h => by
    subst h; exact ⟨fun _ => 0, fun n => (n : ℝ), fun _ => by norm_num, tendsto_natCast_atTop_atTop,
      by simp⟩⟩
  simp only [ContinuousSemiflow.expDecay_map]; rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n => Real.exp (-t n)) (fun _ => dist_nonneg) (fun n => ?_)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [abs_le.mpr (hx n), Real.exp_pos (-t n)]
/-- `{0}` is the global attractor of `ContinuousSemiflow.expDecay`. -/
theorem expDecay_isGlobalAttractorSet : IsGlobalAttractorSet ContinuousSemiflow.expDecay {0} :=
  expDecay_omegaLimit_Icc ▸ globalAttractor_exists_of_absorbing ContinuousSemiflow.expDecay
    ⟨0, by norm_num⟩ expDecay_isBoundedAbsorbingSet expDecay_isAsymptoticallyCompactOn_Icc
/-- The equilibria set of `ContinuousSemiflow.expDecay` is `{0}`. -/
theorem expDecay_equilibriaSet : equilibriaSet ContinuousSemiflow.expDecay = {0} := by
  ext x; simp only [mem_equilibriaSet_iff, IsEquilibrium, ContinuousSemiflow.expDecay_map,
    mem_singleton_iff]; refine ⟨fun h => ?_, fun h t _ => by simp [h]⟩
  have h1 := h zero_le_one; have hlt : Real.exp (-1 : ℝ) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  exact (mul_eq_zero.mp (by linarith : (Real.exp (-1 : ℝ) - 1) * x = 0)).resolve_left (by linarith)
/-- `x ↦ x ^ 2` is a strict Lyapunov function for `ContinuousSemiflow.expDecay`. -/
theorem expDecay_isStrictLyapunovFunction :
    IsStrictLyapunovFunction ContinuousSemiflow.expDecay (fun x : ℝ => x ^ 2) := by
  refine ⟨continuous_pow 2, fun x t ht => ?_, fun x hnotE t ht => ?_⟩
  · simp only [ContinuousSemiflow.expDecay_map, mul_pow]
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
    nlinarith [sq_nonneg x]
  · have hx0 : x ≠ 0 := fun hx => hnotE (by
      rw [← mem_equilibriaSet_iff, expDecay_equilibriaSet, mem_singleton_iff]; exact hx)
    simp only [ContinuousSemiflow.expDecay_map, mul_pow]
    have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : Real.exp (-t) ^ 2 < 1 := by nlinarith [Real.exp_pos (-t)]
    nlinarith [sq_pos_of_ne_zero hx0]
end GlobalAttractorLyapunov

/-! ## Section 3: Conley `ε`-Chains, Attractor-Repeller Pairs, and Conley's Fundamental Theorem -/
section ConleyTheory
variable {X : Type u}
/-- The attractor associated to `N`: `A(N) = ⋂ n, f^[n] '' N`. -/
def attractorOf (f : X → X) (N : Set X) : Set X := ⋂ n : ℕ, f^[n] '' N
/-- The dual repeller associated to `N`: `A*(N) = ⋂ n, (f^[n])⁻¹' Nᶜ`. -/
def repellerOf (f : X → X) (N : Set X) : Set X := ⋂ n : ℕ, (f^[n]) ⁻¹' Nᶜ
/-- Definitional equation for `attractorOf`. -/
theorem attractorOf_def (f : X → X) (N : Set X) : attractorOf f N = ⋂ n : ℕ, f^[n] '' N := by rfl
/-- Definitional equation for `repellerOf`. -/
theorem repellerOf_def (f : X → X) (N : Set X) : repellerOf f N = ⋂ n : ℕ, (f^[n]) ⁻¹' Nᶜ := by rfl
/-- Membership characterization of `attractorOf f N`. -/
@[simp] theorem mem_attractorOf_iff (f : X → X) (N : Set X) (x : X) :
    x ∈ attractorOf f N ↔ ∀ n : ℕ, x ∈ f^[n] '' N := by simp [attractorOf_def]
/-- Membership characterization of `repellerOf f N`. -/
@[simp] theorem mem_repellerOf_iff (f : X → X) (N : Set X) (x : X) :
    x ∈ repellerOf f N ↔ ∀ n : ℕ, f^[n] x ∉ N := by simp [repellerOf_def]
variable [MetricSpace X]
/-- An `ε`-chain of length `n > 0` from `x` to `y` under `f`. -/
def IsEpsChain (f : X → X) (ε : ℝ) (x y : X) : Prop := ∃ (n : ℕ), 0 < n ∧ ∃ z : Fin (n + 1) → X,
  z 0 = x ∧ z (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (z i.castSucc)) (z i.succ) < ε
/-- Unapplied definitional equation for `IsEpsChain`. -/
theorem isEpsChain_def (f : X → X) (ε : ℝ) :
    IsEpsChain f ε = fun x y => ∃ (n : ℕ), 0 < n ∧ ∃ z : Fin (n + 1) → X,
      z 0 = x ∧ z (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (z i.castSucc)) (z i.succ) < ε := by rfl
/-- Unfolding characterization of `IsEpsChain`. -/
theorem isEpsChain_iff (f : X → X) (ε : ℝ) (x y : X) :
    IsEpsChain f ε x y ↔ ∃ (n : ℕ), 0 < n ∧ ∃ z : Fin (n + 1) → X,
      z 0 = x ∧ z (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (z i.castSucc)) (z i.succ) < ε := Iff.rfl
/-- `y` is chain-reachable from `x` if there is an `ε`-chain from `x` to `y` for all `ε > 0`. -/
def ChainReachable (f : X → X) (x y : X) : Prop := ∀ ε > 0, IsEpsChain f ε x y
/-- Unapplied definitional equation for `ChainReachable`. -/
theorem chainReachable_def (f : X → X) :
    ChainReachable f = fun x y => ∀ ε > 0, IsEpsChain f ε x y := by rfl
/-- Unfolding characterization of `ChainReachable`. -/
theorem chainReachable_iff (f : X → X) (x y : X) :
    ChainReachable f x y ↔ ∀ ε > 0, IsEpsChain f ε x y := Iff.rfl
/-- The chain-recurrent set `CR(f)` of points chain-reachable from themselves. -/
def chainRecurrentSet (f : X → X) : Set X := {x | ChainReachable f x x}
/-- Membership characterization of `chainRecurrentSet f`. -/
@[simp] theorem mem_chainRecurrentSet_iff (f : X → X) (x : X) :
    x ∈ chainRecurrentSet f ↔ ChainReachable f x x := Iff.rfl
/-- Monotonicity of `IsEpsChain` in the tolerance `ε`. -/
theorem IsEpsChain.mono {f : X → X} {ε₁ ε₂ : ℝ} {x y : X} (hε : ε₁ ≤ ε₂)
    (h : IsEpsChain f ε₁ x y) : IsEpsChain f ε₂ x y := by
  rcases h with ⟨n, hn, z, h0, hl, hs⟩; exact ⟨n, hn, z, h0, hl, fun i => lt_of_lt_of_le (hs i) hε⟩
private theorem epsChain_concat {f : X → X} {ε : ℝ} {x y w : X} {n m : ℕ} (hm : 0 < m)
    (z₁ : Fin (n + 1) → X) (z₂ : Fin (m + 1) → X) (h₁0 : z₁ 0 = x) (h₁l : z₁ (Fin.last n) = y)
    (h₁s : ∀ i : Fin n, dist (f (z₁ i.castSucc)) (z₁ i.succ) < ε) (h₂0 : z₂ 0 = y)
    (h₂l : z₂ (Fin.last m) = w) (h₂s : ∀ i : Fin m, dist (f (z₂ i.castSucc)) (z₂ i.succ) < ε) :
    ∃ z : Fin (n + m + 1) → X, z 0 = x ∧ z (Fin.last (n + m)) = w ∧
      ∀ i : Fin (n + m), dist (f (z i.castSucc)) (z i.succ) < ε := by
  let z : Fin (n + m + 1) → X := fun k =>
    if h : k.1 ≤ n then z₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else z₂ ⟨k.1 - n, by omega⟩
  refine ⟨z, by simp [z, h₁0], ?_, fun i => ?_⟩
  · simp only [z, Fin.val_last]
    split_ifs <;> [omega; (convert h₂l using 2; exact Fin.ext (by simp))]
  · by_cases hi : i.1 < n
    · rw [show z i.castSucc = z₁ ⟨i.1, by omega⟩ by
            simp only [z, Fin.val_castSucc]; split_ifs <;> [rfl; omega],
          show z i.succ = z₁ ⟨i.1 + 1, by omega⟩ by
            simp only [z, Fin.val_succ]; split_ifs <;> [rfl; omega]]; exact h₁s ⟨i.1, hi⟩
    · rw [show z i.castSucc = z₂ ⟨i.1 - n, by omega⟩ by
            simp only [z, Fin.val_castSucc]; split_ifs with h
            · rw [show (⟨i.1, Nat.lt_succ_of_le h⟩ : Fin (n + 1)) = Fin.last n from
                    Fin.ext (by simp; omega), h₁l,
                  show (⟨i.1 - n, by omega⟩ : Fin (m + 1)) = 0 from
                    Fin.ext (by simp; omega), h₂0]
            · rfl,
          show z i.succ = z₂ ⟨i.1 - n + 1, by omega⟩ by
            simp only [z, Fin.val_succ]
            split_ifs <;> [omega; (congr 1; exact Fin.ext (by simp; omega))]]
      exact h₂s ⟨i.1 - n, by omega⟩
/-- Concatenation (transitivity) of `ε`-chains. -/
theorem IsEpsChain.trans {f : X → X} {ε : ℝ} {x y w : X}
    (h₁ : IsEpsChain f ε x y) (h₂ : IsEpsChain f ε y w) : IsEpsChain f ε x w := by
  rcases h₁ with ⟨n, hn, z₁, h₁0, h₁l, h₁s⟩; rcases h₂ with ⟨m, hm, z₂, h₂0, h₂l, h₂s⟩
  obtain ⟨z, hz0, hzl, hzs⟩ := epsChain_concat hm z₁ z₂ h₁0 h₁l h₁s h₂0 h₂l h₂s
  exact ⟨n + m, by omega, z, hz0, hzl, hzs⟩
/-- Transitivity of chain reachability. -/
theorem ChainReachable.trans {f : X → X} {x y w : X} (h₁ : ChainReachable f x y)
    (h₂ : ChainReachable f y w) : ChainReachable f x w := fun ε hε => (h₁ ε hε).trans (h₂ ε hε)
private theorem IsEpsChain.iterate_length {f : X → X} {ε : ℝ} {x : X} (h : IsEpsChain f ε x x)
    (k : ℕ) : ∃ (n : ℕ), k + 1 ≤ n ∧ ∃ z : Fin (n + 1) → X,
      z 0 = x ∧ z (Fin.last n) = x ∧ ∀ i : Fin n, dist (f (z i.castSucc)) (z i.succ) < ε :=
  Nat.rec h (fun _ ih => by
    rcases ih with ⟨n₁, hn₁, z₁, h₁0, h₁l, h₁s⟩; rcases h with ⟨n₂, hn₂, z₂, h₂0, h₂l, h₂s⟩
    obtain ⟨z, hz0, hzl, hzs⟩ := epsChain_concat hn₂ z₁ z₂ h₁0 h₁l h₁s h₂0 h₂l h₂s
    exact ⟨n₁ + n₂, by omega, z, hz0, hzl, hzs⟩) k
/-- Every periodic point belongs to `chainRecurrentSet f`. -/
theorem mem_chainRecurrentSet_of_isPeriodic {f : X → X} {x : X} {n : ℕ} (hn : 0 < n)
    (hper : f^[n] x = x) : x ∈ chainRecurrentSet f := fun ε hε =>
  ⟨n, hn, fun i => f^[i.1] x, by simp, by simpa [Fin.val_last] using hper, fun i => by
    simp only [Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply', dist_self, hε]⟩
/-- Every fixed point belongs to `chainRecurrentSet f`. -/
theorem mem_chainRecurrentSet_of_fixed {f : X → X} {x : X} (hx : f x = x) :
    x ∈ chainRecurrentSet f := mem_chainRecurrentSet_of_isPeriodic zero_lt_one (by simpa using hx)
/-- The chain-recurrent set of a continuous map is closed. -/
theorem isClosed_chainRecurrentSet {f : X → X} (hf : Continuous f) :
    IsClosed (chainRecurrentSet f) := by
  rw [← closure_subset_iff_isClosed]; intro x hx ε hε; have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε / 3) hε3
  obtain ⟨y, hyCR, hdyx⟩ := Metric.mem_closure_iff.mp hx (min δ (ε / 3)) (lt_min hδ hε3)
  have hdyx_ε : dist y x < ε / 3 := dist_comm x y ▸ lt_of_lt_of_le hdyx (min_le_right _ _)
  have hdf : dist (f y) (f x) < ε / 3 := hcont (dist_comm x y ▸ lt_of_lt_of_le hdyx
    (min_le_left _ _)); rcases hyCR (ε / 3) hε3 with ⟨n, hn, z, hz0, hzlast, hzstep⟩
  let z' : Fin (n + 1) → X := fun k => if k.1 = 0 ∨ k.1 = n then x else z k
  refine ⟨n, hn, z', by simp [z'], by simp [z'], fun i => ?_⟩
  have hval : dist (z i.succ) (z' i.succ) < ε / 3 := by
    simp only [z']; split_ifs with h
    · rcases h with h0 | hn'
      · rw [show i.succ = 0 from Fin.ext h0, hz0]; exact hdyx_ε
      · rw [show i.succ = Fin.last n from Fin.ext hn', hzlast]; exact hdyx_ε
    · simpa using hε3
  have hval_f : dist (f (z' i.castSucc)) (f (z i.castSucc)) < ε / 3 := by
    simp only [z', Fin.val_castSucc]; split_ifs with h
    · rw [show i.castSucc = 0 from Fin.ext (by simp; omega), hz0, dist_comm]; exact hdf
    · simpa using hε3
  linarith [dist_triangle (f (z' i.castSucc)) (f (z i.castSucc)) (z' i.succ),
    dist_triangle (f (z i.castSucc)) (z i.succ) (z' i.succ), hzstep i, hval]
/-- A trapping region for `f` is a compact set `N` satisfying `f '' N ⊆ interior N`. -/
def IsTrappingRegion (f : X → X) (N : Set X) : Prop := IsCompact N ∧ f '' N ⊆ interior N
/-- Unapplied definitional equation for `IsTrappingRegion`. -/
theorem isTrappingRegion_def (f : X → X) :
    IsTrappingRegion f = fun N => IsCompact N ∧ f '' N ⊆ interior N := by rfl
/-- Unfolding characterization of `IsTrappingRegion`. -/
theorem isTrappingRegion_iff (f : X → X) (N : Set X) :
    IsTrappingRegion f N ↔ IsCompact N ∧ f '' N ⊆ interior N := Iff.rfl
/-- A trapping region is forward-invariant under `f`. -/
theorem IsTrappingRegion.mapsTo {f : X → X} {N : Set X} (hN : IsTrappingRegion f N) :
    MapsTo f N N := fun _ hx => interior_subset (hN.2 ⟨_, hx, rfl⟩)
/-- Iterated forward images of a trapping region form an antitone sequence of sets. -/
theorem IsTrappingRegion.iter_image_anti {f : X → X} {N : Set X} (hN : IsTrappingRegion f N) :
    Antitone (fun n : ℕ => f^[n] '' N) := antitone_nat_of_succ_le fun n => by
  rw [Function.iterate_succ, Set.image_comp]; exact Set.image_mono (hN.2.trans interior_subset)
/-- The dual repeller of a trapping region equals `⋂ n, (f^[n])⁻¹' (interior N)ᶜ`. -/
theorem IsTrappingRegion.repellerOf_eq_iInter_compl_interior {f : X → X} {N : Set X}
    (hN : IsTrappingRegion f N) : repellerOf f N = ⋂ n : ℕ, (f^[n]) ⁻¹' (interior N)ᶜ := by
  ext x; simp only [mem_repellerOf_iff, mem_iInter, mem_preimage, mem_compl_iff]
  exact ⟨fun h n hm => h n (interior_subset hm), fun h n hm =>
    h (n + 1) (by rw [Function.iterate_succ_apply']; exact hN.2 ⟨f^[n] x, hm, rfl⟩)⟩
/-- The dual repeller of a trapping region is completely preimage-invariant under `f`. -/
theorem IsTrappingRegion.preimage_repellerOf {f : X → X} {N : Set X}
    (hN : IsTrappingRegion f N) : f ⁻¹' repellerOf f N = repellerOf f N := by
  ext x; simp only [mem_preimage, mem_repellerOf_iff]
  exact ⟨fun h => Nat.rec (fun hxN => h 0 (by simpa using hN.mapsTo hxN))
      (fun k _ => by simpa [Function.iterate_succ_apply] using h k),
    fun h n => by simpa [Function.iterate_succ_apply] using h (n + 1)⟩
private theorem IsTrappingRegion.iter_preimage_repellerOf {f : X → X} {N : Set X}
    (hN : IsTrappingRegion f N) (n : ℕ) : f^[n] ⁻¹' repellerOf f N = repellerOf f N := Nat.rec rfl
  (fun _ ih => by rw [Function.iterate_succ, Set.preimage_comp, ih, hN.preimage_repellerOf]) n
private theorem attractorOf_nonempty_of_nonempty {f : X → X} {N : Set X} (hf : Continuous f)
    (hN : IsTrappingRegion f N) (hNne : N.Nonempty) : (attractorOf f N).Nonempty := by
  rcases hNne with ⟨z, hz⟩; rw [attractorOf_def]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => f^[n] '' N)
    (fun n => hN.iter_image_anti (Nat.le_succ n)) (fun n => ⟨f^[n] z, z, hz, rfl⟩)
    (by simpa using hN.1) (fun n => (hN.1.image (hf.iterate n)).isClosed)
private theorem trappingRegion_uniform_attracts {f : X → X} {N : Set X} (hf : Continuous f)
    (hN : IsTrappingRegion f N) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ z ∈ N, Metric.infDist (f^[n] z) (attractorOf f N) < ε := by
  let U : Set X := {z | Metric.infDist z (attractorOf f N) < ε}
  have hU : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hexM : ∃ m : ℕ, f^[m] '' N ⊆ U := by
    by_contra hnot; push Not at hnot
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (f^[n] '' N) \ U)
      (fun n => Set.sdiff_subset_sdiff_left (hN.iter_image_anti (Nat.le_succ n)))
      (fun n => by obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp (hnot n); exact ⟨w, hw1, hw2⟩)
      (by simpa using hN.1.diff hU) (fun n => (hN.1.image (hf.iterate n)).isClosed.sdiff hU)
    have hzA : z ∈ attractorOf f N :=
      (mem_attractorOf_iff f N z).mpr fun n => (mem_iInter.mp hz n).1
    exact (mem_iInter.mp hz 0).2 (by
      change Metric.infDist z _ < ε; rw [Metric.infDist_zero_of_mem hzA]; exact hε)
  obtain ⟨m, hm⟩ := hexM; exact ⟨m, fun n hn z hz => hm (hN.iter_image_anti hn ⟨z, hz, rfl⟩)⟩
/-- Basic properties of an attractor-repeller pair `(attractorOf f N, repellerOf f N)`. -/
theorem attractorRepeller_properties [CompactSpace X] {f : X → X} {N : Set X} (hf : Continuous f)
    (hN : IsTrappingRegion f N) : IsCompact (attractorOf f N) ∧ IsCompact (repellerOf f N) ∧
      Disjoint (attractorOf f N) (repellerOf f N) ∧ f '' attractorOf f N = attractorOf f N ∧
      f '' repellerOf f N ⊆ repellerOf f N ∧ ∀ x ∉ repellerOf f N, Tendsto (fun n =>
        Metric.infDist (f^[n] x) (attractorOf f N)) atTop (𝓝 0) := by
  have hcompA : IsCompact (attractorOf f N) := attractorOf_def f N ▸ IsCompact.of_isClosed_subset
    hN.1 (isClosed_iInter fun n => (hN.1.image (hf.iterate n)).isClosed)
    (by simpa using iInter_subset (fun n => f^[n] '' N) 0)
  have hcompR : IsCompact (repellerOf f N) := hN.repellerOf_eq_iInter_compl_interior ▸
    (isClosed_iInter fun n => isOpen_interior.isClosed_compl.preimage (hf.iterate n)).isCompact
  have hdisj : Disjoint (attractorOf f N) (repellerOf f N) := Set.disjoint_iff.mpr
    fun x ⟨hxA, hxR⟩ => (mem_repellerOf_iff f N x).mp hxR 0
      (by simpa using (mem_attractorOf_iff f N x).mp hxA 0)
  have hinvA : f '' attractorOf f N = attractorOf f N := Subset.antisymm
    (by rintro _ ⟨x, hxA, rfl⟩; rw [mem_attractorOf_iff] at hxA ⊢
        exact Nat.rec (by simpa using hN.mapsTo (by simpa using hxA 0)) (fun k _ => by
          rcases hxA k with ⟨z, hzN, hzx⟩; exact ⟨z, hzN, by rw [Function.iterate_succ_apply',
            hzx]⟩))
    (fun y hyA => by
      have hKcomp : ∀ n, IsCompact ((f^[n] '' N) ∩ f ⁻¹' {y}) := fun n =>
        (hN.1.image (hf.iterate n)).inter_right (isClosed_singleton.preimage hf)
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => (f^[n] '' N) ∩ f ⁻¹' {y})
        (fun n => inter_subset_inter_left _ (hN.iter_image_anti (Nat.le_succ n)))
        (fun n => by
      rcases (mem_attractorOf_iff f N y).mp hyA (n + 1) with ⟨z, hzN, hzy⟩
      rw [Function.iterate_succ_apply'] at hzy; exact ⟨f^[n] z, ⟨z, hzN, rfl⟩, hzy⟩)
        (hKcomp 0) (fun n => (hKcomp n).isClosed)
      exact ⟨x, (mem_attractorOf_iff f N x).mpr fun n => (mem_iInter.mp hx n).1,
        (mem_iInter.mp hx 0).2⟩)
  refine ⟨hcompA, hcompR, hdisj, hinvA,
    by rintro _ ⟨x, hxR, rfl⟩; rw [← hN.preimage_repellerOf] at hxR; exact hxR, fun x hxR => ?_⟩
  rw [mem_repellerOf_iff] at hxR; push Not at hxR; obtain ⟨k, hk⟩ := hxR
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨m, hm⟩ := trappingRegion_uniform_attracts hf hN hε
  filter_upwards [Ici_mem_atTop (k + m)] with n hn; have hge : k + m ≤ n := hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, show f^[n] x =
    f^[n - k] (f^[k] x) by rw [← Function.iterate_add_apply]; congr 1; omega]
  exact hm (n - k) (by omega) (f^[k] x) hk
private noncomputable def conleyRepDist (f : X → X) (N : Set X) (x : X) : ℝ := by
  classical exact if (repellerOf f N).Nonempty then Metric.infDist x (repellerOf f N) else 1
private noncomputable def conleyBaseMap (f : X → X) (N : Set X) (x : X) : ℝ := by
  classical exact if (attractorOf f N).Nonempty then
    Metric.infDist x (attractorOf f N) / (Metric.infDist x (attractorOf f N) + conleyRepDist f N x)
  else 1
private noncomputable def conleySupMap (f : X → X) (N : Set X) (x : X) : ℝ :=
  ⨆ n : ℕ, conleyBaseMap f N (f^[n] x)
/-- Conley's explicit strict Lyapunov function for a trapping region `N`. -/
noncomputable def conleyPairLyapunov (f : X → X) (N : Set X) (x : X) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * conleySupMap f N (f^[k] x)
private theorem continuous_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x => s.sup' hs (fun i => g i x)) := by
  classical induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hg a (Finset.mem_singleton_self a)
    · rw [show (fun x => (insert a t).sup' hs (fun i => g i x)) = fun x => max (g a x)
        (t.sup' ht (fun i => g i x)) from funext fun x => Finset.sup'_insert ht (fun i => g i x)]
      exact (hg a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hg i (Finset.mem_insert_of_mem hi))
private theorem conleyBaseMap_properties [CompactSpace X] {f : X → X} {N : Set X}
    (hf : Continuous f) (hN : IsTrappingRegion f N) :
    Continuous (conleyBaseMap f N) ∧ (∀ x, 0 ≤ conleyBaseMap f N x ∧ conleyBaseMap f N x ≤ 1) ∧
      (∀ x, conleyBaseMap f N x = 0 ↔ x ∈ attractorOf f N) ∧
      (∀ x, conleyBaseMap f N x = 1 ↔ x ∈ repellerOf f N) := by
  classical obtain ⟨hcompA, hcompR, hdisj, _, _, _⟩ := attractorRepeller_properties hf hN
  have hrep_cont : Continuous (conleyRepDist f N) := by
    by_cases hRne : (repellerOf f N).Nonempty
    · exact (show conleyRepDist f N = fun x => Metric.infDist x (repellerOf f N) from
        funext fun x => by simp [conleyRepDist, hRne]) ▸ Metric.continuous_infDist_pt _
    · exact (show conleyRepDist f N = fun _ => 1 from funext fun x => by
        simp [conleyRepDist, hRne]) ▸ continuous_const
  have hrep_nn : ∀ x, 0 ≤ conleyRepDist f N x := fun x => by
    simp only [conleyRepDist]; split_ifs <;> [exact Metric.infDist_nonneg; exact zero_le_one]
  have hrep0 : ∀ x, conleyRepDist f N x = 0 ↔ x ∈ repellerOf f N := fun x => by
    by_cases hRne : (repellerOf f N).Nonempty
    · simp [conleyRepDist, hRne, hcompR.isClosed.mem_iff_infDist_zero hRne]
    · have h1 : conleyRepDist f N x = 1 := by simp [conleyRepDist, hRne]
      rw [h1]; exact ⟨fun h => by norm_num at h, fun hx => (hRne ⟨x, hx⟩).elim⟩
  by_cases hAne : (attractorOf f N).Nonempty
  · have hden : ∀ x, 0 < Metric.infDist x (attractorOf f N) + conleyRepDist f N x := fun x => by
      by_contra hle; have hA0 : Metric.infDist x (attractorOf f N) = 0 := by
        linarith [not_lt.mp hle, Metric.infDist_nonneg (x := x) (s := attractorOf f N), hrep_nn x]
      exact Set.disjoint_left.mp hdisj ((hcompA.isClosed.mem_iff_infDist_zero hAne).mpr hA0)
        ((hrep0 x).mp (by linarith [not_lt.mp hle, hrep_nn x]))
    rw [show conleyBaseMap f N = fun x => Metric.infDist x (attractorOf f N) /
        (Metric.infDist x (attractorOf f N) + conleyRepDist f N x) from
      funext fun x => by simp [conleyBaseMap, hAne]]
    refine ⟨(Metric.continuous_infDist_pt _).div ((Metric.continuous_infDist_pt _).add hrep_cont)
        (fun x => (hden x).ne'), fun x => ⟨div_nonneg Metric.infDist_nonneg (hden x).le,
        (div_le_one (hden x)).mpr (by linarith [hrep_nn x])⟩,
      fun x => by rw [div_eq_zero_iff]; exact ⟨fun h =>
        (hcompA.isClosed.mem_iff_infDist_zero hAne).mpr (h.resolve_right (hden x).ne'),
        fun hx => Or.inl (Metric.infDist_zero_of_mem hx)⟩,
      fun x => by rw [div_eq_one_iff_eq (hden x).ne']; exact ⟨fun heq => (hrep0 x).mp (by linarith),
        fun hx => by rw [(hrep0 x).mpr hx, add_zero]⟩⟩
  · have hNempty : N = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hNne =>
      hAne (attractorOf_nonempty_of_nonempty hf hN hNne)
    rw [show conleyBaseMap f N = fun _ => 1 from funext fun x => by simp [conleyBaseMap, hAne]]
    exact ⟨continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun x => ⟨fun h => by norm_num at h,
      fun hx => (hAne ⟨x, hx⟩).elim⟩, fun x => by simp [hNempty]⟩
private theorem conleyBaseMap_small_of_infDist [CompactSpace X] {f : X → X} {N : Set X}
    (hf : Continuous f) (hN : IsTrappingRegion f N) (hAne : (attractorOf f N).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z, Metric.infDist z (attractorOf f N) < r → conleyBaseMap f N z < ε := by
  obtain ⟨hg_cont, _, hg0, _⟩ := conleyBaseMap_properties hf hN
  rcases ({z | ε ≤ conleyBaseMap f N z}).eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, zero_lt_one, fun z _ => by by_contra h; exact (Set.ext_iff.mp hKe z).mp (not_lt.mp h)⟩
  · obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_of_disjoint_isCompact
      (isClosed_le continuous_const hg_cont).isCompact (attractorRepeller_properties hf hN).1
      hKne hAne (Set.disjoint_iff.mpr fun z ⟨hzK, hzA⟩ =>
        (not_lt_of_ge hzK ((hg0 z).mpr hzA ▸ by positivity : conleyBaseMap f N z < ε)).elim)
    exact ⟨δ, hδ, fun z hz => by
      by_contra h; obtain ⟨a, ha, _⟩ := (Metric.infDist_lt_iff hAne).mp hz
      linarith [hsep z (not_lt.mp h) a ha]⟩
private theorem conleySupMap_properties [CompactSpace X] {f : X → X} {N : Set X} (hf : Continuous f)
    (hN : IsTrappingRegion f N) : Continuous (conleySupMap f N) ∧
      (∀ x, 0 ≤ conleySupMap f N x ∧ conleySupMap f N x ≤ 1) ∧
      (∀ x, conleySupMap f N (f x) ≤ conleySupMap f N x) ∧
      (∀ x, conleySupMap f N x = 0 ↔ x ∈ attractorOf f N) ∧
      (∀ x, conleySupMap f N x = 1 ↔ x ∈ repellerOf f N) ∧
      (∀ x ∉ repellerOf f N, Tendsto (fun k => conleySupMap f N (f^[k] x)) atTop (𝓝 0)) := by
  obtain ⟨hg_cont, hg_bd, hg0, hg1⟩ := conleyBaseMap_properties hf hN
  obtain ⟨_, _, _, hinvA, _, _⟩ := attractorRepeller_properties hf hN
  have hbdd : ∀ x, BddAbove (Set.range fun n : ℕ => conleyBaseMap f N (f^[n] x)) := fun x =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hg_bd _).2⟩
  have hle_sup : ∀ x n, conleyBaseMap f N (f^[n] x) ≤ conleySupMap f N x :=
    fun x n => le_ciSup (hbdd x) n
  have hbd : ∀ x, 0 ≤ conleySupMap f N x ∧ conleySupMap f N x ≤ 1 := fun x =>
    ⟨le_trans (hg_bd x).1 (hle_sup x 0), ciSup_le fun n => (hg_bd _).2⟩
  have hdec : ∀ x, conleySupMap f N (f x) ≤ conleySupMap f N x := fun x =>
    ciSup_le fun n => by simpa [Function.iterate_succ_apply] using hle_sup x (n + 1)
  have hiterA : ∀ {x}, x ∈ attractorOf f N → ∀ n, f^[n] x ∈ attractorOf f N := fun hxA n =>
    Nat.rec (by simpa using hxA) (fun _ ih => by
      rw [Function.iterate_succ_apply', ← hinvA]; exact ⟨_, ih, rfl⟩) n
  have h0 : ∀ x, conleySupMap f N x = 0 ↔ x ∈ attractorOf f N := fun x =>
    ⟨fun hx0 => (hg0 x).mp (le_antisymm (by simpa [hx0] using hle_sup x 0) (hg_bd x).1),
     fun hxA => le_antisymm (ciSup_le fun n => by rw [(hg0 _).mpr (hiterA hxA n)]) (hbd x).1⟩
  have hN_unif : ∀ (hAne : (attractorOf f N).Nonempty) {ε : ℝ}, 0 < ε →
      ∃ m : ℕ, ∀ n ≥ m, ∀ z ∈ N, conleyBaseMap f N (f^[n] z) < ε := fun hAne ε hε => by
    obtain ⟨r, hr, hbr⟩ := conleyBaseMap_small_of_infDist hf hN hAne hε
    obtain ⟨m, hm⟩ :=
      trappingRegion_uniform_attracts hf hN hr; exact ⟨m, fun n hn z hz => hbr _ (hm n hn z hz)⟩
  have hN_hit : ∀ x ∉ repellerOf f N, ∃ k₀, f^[k₀] x ∈ N :=
    fun x hxR => by rw [mem_repellerOf_iff] at hxR; push Not at hxR; exact hxR
  have htend0 : ∀ x ∉ repellerOf f N,
      Tendsto (fun k => conleySupMap f N (f^[k] x)) atTop (𝓝 0) := fun x hxR => by
    obtain ⟨k₀, hk₀⟩ := hN_hit x hxR; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m, hm⟩ := hN_unif (attractorOf_nonempty_of_nonempty hf hN ⟨f^[k₀] x, hk₀⟩) (half_pos hε)
    filter_upwards [Ici_mem_atTop (k₀ + m)] with k hk; have hge : k₀ + m ≤ k := hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbd _).1]
    have hsup_le : conleySupMap f N (f^[k] x) ≤ ε / 2 := ciSup_le fun n => by
      rw [show f^[n] (f^[k] x) = f^[n + (k - k₀)] (f^[k₀] x) by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega]
      exact (hm (n + (k - k₀)) (by omega) (f^[k₀] x) hk₀).le
    linarith
  have h1 : ∀ x, conleySupMap f N x = 1 ↔ x ∈ repellerOf f N := fun x => by
    refine ⟨fun hx1 => ?_, fun hxR => le_antisymm (hbd x).2
      (by have := hle_sup x 0; rwa [Function.iterate_zero_apply, (hg1 x).mpr hxR] at this)⟩
    by_contra hxR; obtain ⟨k₀, hk₀⟩ := hN_hit x hxR
    obtain ⟨m, hm⟩ := hN_unif (attractorOf_nonempty_of_nonempty hf hN ⟨f^[k₀] x, hk₀⟩)
      (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨n₀, _, hmax⟩ := (Finset.range (k₀ + m + 1)).exists_max_image
      (fun n => conleyBaseMap f N (f^[n] x)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hlt_n₀ : conleyBaseMap f N (f^[n₀] x) < 1 := lt_of_le_of_ne (hg_bd _).2 fun h =>
      hxR (by rw [← hN.iter_preimage_repellerOf n₀]; exact (hg1 _).mp h)
    have hbound : conleySupMap f N x ≤ max (conleyBaseMap f N (f^[n₀] x)) (1 / 2) :=
      ciSup_le fun n => by
        by_cases hn : n < k₀ + m + 1
        · exact le_trans (hmax n (Finset.mem_range.mpr hn)) (le_max_left _ _)
        · rw [show f^[n] x = f^[n - k₀] (f^[k₀] x) by
            rw [← Function.iterate_add_apply]; congr 1; omega]
          exact le_trans (hm (n - k₀) (by omega) (f^[k₀] x) hk₀).le (le_max_right _ _)
    linarith [max_lt hlt_n₀ (by norm_num : (1 / 2 : ℝ) < 1)]
  refine ⟨continuous_iff_continuousAt.mpr fun x₀ => ?_, hbd, hdec, h0, h1, htend0⟩
  by_cases hxR : x₀ ∈ repellerOf f N
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x₀)) ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩; have hgy := hball hy; rw [(hg1 x₀).mpr hxR, Real.dist_eq] at hgy
    have h0y : conleyBaseMap f N y ≤ conleySupMap f N y := by simpa using hle_sup y 0
    rw [(h1 x₀).mpr hxR, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hgy).1], by linarith [(hbd y).2]⟩
  · by_cases hxA : x₀ ∈ attractorOf f N
    · rw [Metric.continuousAt_iff]; intro ε hε; obtain ⟨m, hm⟩ := hN_unif ⟨x₀, hxA⟩ (half_pos hε)
      have hxInt : x₀ ∈ interior N := by
        rw [← hinvA] at hxA; rcases hxA with ⟨z, hzA, rfl⟩
        exact hN.2 ⟨z, by simpa using (mem_attractorOf_iff f N z).mp hzA 0, rfl⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and
        (isOpen_interior.mem_nhds hxInt) ((Finset.eventually_all _).mpr fun n _ =>
          (hg_cont.comp (hf.iterate n)).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by
            dsimp only [Function.comp_apply]; rw [(hg0 _).mpr (hiterA hxA n)]; exact half_pos hε))))
      refine ⟨δ, hδ, fun y hy => ?_⟩; obtain ⟨hyInt, hyfin⟩ := hball hy
      have hle : conleySupMap f N y ≤ ε / 2 := ciSup_le fun n =>
        if hn : n < m then (hyfin n (Finset.mem_range.mpr hn)).le
        else (hm n (not_lt.mp hn) y (interior_subset hyInt)).le
      rw [(h0 x₀).mpr hxA, Real.dist_eq, sub_zero, abs_of_nonneg (hbd y).1]; linarith
    · have hgpos : 0 < conleyBaseMap f N x₀ :=
        lt_of_le_of_ne (hg_bd x₀).1 fun h => hxA ((hg0 x₀).mp h.symm)
      obtain ⟨k₀, hk₀⟩ := hN_hit x₀ hxR; have hk1 : f^[k₀ + 1] x₀ ∈ interior N := by
        rw [Function.iterate_succ_apply']; exact hN.2 ⟨f^[k₀] x₀, hk₀, rfl⟩
      obtain ⟨m, hm⟩ :=
        hN_unif (attractorOf_nonempty_of_nonempty hf hN ⟨f^[k₀] x₀, hk₀⟩) (half_pos hgpos)
      let M := k₀ + 1 + m; let hfin : X → ℝ := fun y => (Finset.range (M + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun n => conleyBaseMap f N (f^[n] y))
      have hfin_cont : Continuous hfin :=
        continuous_finset_sup' _ fun n _ => hg_cont.comp (hf.iterate n)
      refine hfin_cont.continuousAt.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [(hf.iterate (k₀ + 1)).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hk1),
        hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hgpos))] with y hy1 hy2
      have hy2' : conleyBaseMap f N x₀ / 2 < conleyBaseMap f N y := hy2
      refine le_antisymm (ciSup_le fun n => ?_) (Finset.sup'_le _ _ fun n _ => hle_sup y n)
      by_cases hn : n ≤ M
      · exact Finset.le_sup' (fun j => conleyBaseMap f N (f^[j] y))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      · rw [show f^[n] y = f^[n - (k₀ + 1)] (f^[k₀ + 1] y) by
          rw [← Function.iterate_add_apply]; congr 1; omega]
        have h0le : conleyBaseMap f N y ≤ hfin y := Finset.le_sup'
          (fun j => conleyBaseMap f N (f^[j] y)) (Finset.mem_range.mpr (Nat.succ_pos M))
        linarith [hm (n - (k₀ + 1)) (by omega) (f^[k₀ + 1] y) (interior_subset hy1)]
private theorem half_pow_succ_eq : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) =
    fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun _ => by ring
private theorem tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  rw [half_pow_succ_eq, tsum_mul_left, tsum_geometric_two]; norm_num
private theorem summable_half_pow_succ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
  half_pow_succ_eq ▸ summable_geometric_two.mul_left (1 / 2)
/-- Complete properties of Conley's explicit strict Lyapunov function `conleyPairLyapunov f N`. -/
theorem conleyPairLyapunov_properties [CompactSpace X] {f : X → X} {N : Set X} (hf : Continuous f)
    (hN : IsTrappingRegion f N) : Continuous (conleyPairLyapunov f N) ∧
      (∀ x, 0 ≤ conleyPairLyapunov f N x ∧ conleyPairLyapunov f N x ≤ 1) ∧
      (∀ x, conleyPairLyapunov f N x = 0 ↔ x ∈ attractorOf f N) ∧
      (∀ x, conleyPairLyapunov f N x = 1 ↔ x ∈ repellerOf f N) ∧
      (∀ x, conleyPairLyapunov f N (f x) ≤ conleyPairLyapunov f N x) ∧
      (∀ x, x ∉ attractorOf f N ∪ repellerOf f N →
        conleyPairLyapunov f N (f x) < conleyPairLyapunov f N x) := by
  obtain ⟨hh_cont, hh_bd, hh_dec, hh0, hh1, hh_tend⟩ := conleySupMap_properties hf hN
  have hterm_bd : ∀ k x, ‖(1 / 2 : ℝ) ^ (k + 1) * conleySupMap f N (f^[k] x)‖ ≤
      (1 / 2 : ℝ) ^ (k + 1) := fun k x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hh_bd _).1)]
    exact mul_le_of_le_one_right (by positivity) (hh_bd _).2
  have hsum : ∀ x, Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * conleySupMap f N (f^[k] x)) :=
    fun x => Summable.of_norm_bounded summable_half_pow_succ (fun k => hterm_bd k x)
  have hle_step : ∀ x k, (1 / 2 : ℝ) ^ (k + 1) * conleySupMap f N (f^[k] (f x)) ≤
      (1 / 2 : ℝ) ^ (k + 1) * conleySupMap f N (f^[k] x) := fun x k => by
    rw [← Function.iterate_succ_apply,
      Function.iterate_succ_apply']; exact mul_le_mul_of_nonneg_left (hh_dec _) (by positivity)
  refine ⟨continuous_tsum (fun k => continuous_const.mul (hh_cont.comp (hf.iterate k)))
      summable_half_pow_succ hterm_bd, fun x => ⟨tsum_nonneg fun k =>
      mul_nonneg (by positivity) (hh_bd _).1, le_trans ((hsum x).tsum_le_tsum
        (fun k => mul_le_of_le_one_right (by positivity) (hh_bd _).2) summable_half_pow_succ)
      tsum_half_pow_succ.le⟩, fun x => ⟨fun hL0 => ?_, fun hxA => ?_⟩, fun x => ⟨fun hL1 => ?_,
        fun hxR => ?_⟩,
    fun x => (hsum (f x)).tsum_le_tsum (hle_step x) (hsum x), fun x hx => ?_⟩
  · have hterm0 : (1 / 2 : ℝ) ^ (0 + 1) * conleySupMap f N (f^[0] x) ≤ conleyPairLyapunov f N x :=
      (hsum x).le_tsum 0 fun k _ => mul_nonneg (by positivity) (hh_bd _).1
    rw [Function.iterate_zero_apply, hL0] at hterm0; exact (hh0 x).mp (by linarith [(hh_bd x).1])
  · rw [conleyPairLyapunov, tsum_congr (g := fun _ => (0 : ℝ)) fun k => ?_, tsum_zero]
    have hle : conleySupMap f N (f^[k] x) ≤ conleySupMap f N x := Nat.rec le_rfl
      (fun _ ih => by rw [Function.iterate_succ_apply']; exact le_trans (hh_dec _) ih) k
    rw [le_antisymm (by rwa [(hh0 x).mpr hxA] at hle) (hh_bd _).1, mul_zero]
  · by_contra hxR
    have hhlt : conleySupMap f N x < 1 := lt_of_le_of_ne (hh_bd x).2 fun h => hxR ((hh1 x).mp h)
    have hlt : conleyPairLyapunov f N x < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
      (hsum x).tsum_lt_tsum (i := 0) (fun k => mul_le_of_le_one_right (by positivity) (hh_bd _).2)
        (by simpa using mul_lt_mul_of_pos_left hhlt (by positivity : (0 : ℝ) < (1 / 2) ^ 1))
        summable_half_pow_succ; linarith [tsum_half_pow_succ]
  · exact (tsum_congr fun k => by
      rw [(hh1 _).mpr (by rw [← hN.iter_preimage_repellerOf k] at hxR; exact hxR),
        mul_one]).trans tsum_half_pow_succ
  · have hhpos : 0 < conleySupMap f N x :=
      lt_of_le_of_ne (hh_bd x).1 fun h => hx (Or.inl ((hh0 x).mp h.symm))
    have hex_drop : ∃ k : ℕ, conleySupMap f N (f^[k + 1] x) < conleySupMap f N (f^[k] x) := by
      by_contra hnot; push Not at hnot
      have hconst : ∀ k, conleySupMap f N (f^[k] x) = conleySupMap f N x := by
        intro k; induction k with
        | zero => rfl
        | succ j ih =>
          have hdec : conleySupMap f N (f^[j + 1] x) ≤ conleySupMap f N (f^[j] x) := by
            rw [Function.iterate_succ_apply']; exact hh_dec _
          linarith [hnot j]
      linarith [tendsto_nhds_unique tendsto_const_nhds
        ((hh_tend x fun h => hx (Or.inr h)).congr hconst)]
    obtain ⟨k, hk⟩ := hex_drop; exact (hsum (f x)).tsum_lt_tsum (i := k) (hle_step x)
      (by rw [← Function.iterate_succ_apply]; exact mul_lt_mul_of_pos_left hk (by positivity))
        (hsum x)
private theorem epsChain_close_to_iterate [CompactSpace X] {f : X → X} (hf : Continuous f) :
    ∀ (k : ℕ) {r : ℝ}, 0 < r → ∃ ε > 0, ∀ {n : ℕ} (z : Fin (n + 1) → X),
      (∀ i : Fin n, dist (f (z i.castSucc)) (z i.succ) < ε) →
      ∀ (a : ℕ) (ha : a + k ≤ n), dist (f^[k] (z ⟨a, by omega⟩)) (z ⟨a + k, by omega⟩) < r := by
  intro k; induction k with
  | zero => intro r hr; exact ⟨1, zero_lt_one, fun _ _ _ _ => by simpa using hr⟩
  | succ k ih =>
    intro r hr; obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (r / 2) (half_pos hr)
    obtain ⟨ε₁, hε₁, hstep⟩ := ih hδ
    refine ⟨min ε₁ (r / 2), lt_min hε₁ (half_pos hr), fun z hz a ha => ?_⟩
    have h1 := hδf (hstep z (fun i => lt_of_lt_of_le (hz i) (min_le_left _ _)) a (by omega))
    have h2 : dist (f (z ⟨a + k, by omega⟩)) (z ⟨a + (k + 1), by omega⟩) < r / 2 :=
      lt_of_lt_of_le (hz ⟨a + k, by omega⟩) (min_le_right _ _)
    rw [Function.iterate_succ_apply']; linarith [dist_triangle (f (f^[k] (z ⟨a, by omega⟩)))
      (f (z ⟨a + k, by omega⟩)) (z ⟨a + (k + 1), by omega⟩)]
private theorem trappingRegion_eps_trap [CompactSpace X] {f : X → X} {N : Set X} (hf : Continuous f)
    (hN : IsTrappingRegion f N) : ∃ δ > 0, ∀ y ∈ N, ∀ w, dist (f y) w < δ → w ∈ interior N := by
  rcases (f '' N).eq_empty_or_nonempty with hfe | hfne
  · exact ⟨1, zero_lt_one, fun y hy _ _ => by
      have h : f y ∈ f '' N := ⟨y, hy, rfl⟩; rw [hfe] at h; exact h.elim⟩
  · rcases (interior N)ᶜ.eq_empty_or_nonempty with hce | hcne
    · exact ⟨1, zero_lt_one, fun _ _ w _ => by by_contra hnot; exact (Set.ext_iff.mp hce w).mp hnot⟩
    · obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_of_disjoint_isCompact (hN.1.image hf)
        isOpen_interior.isClosed_compl.isCompact hfne hcne
        (Set.disjoint_compl_right_iff_subset.mpr hN.2)
      exact ⟨δ, hδ, fun y hy w hdw => by by_contra hnot; linarith [hsep (f y) ⟨y, hy, rfl⟩ w hnot]⟩
private theorem mem_attractor_or_repeller_of_chainRecurrent [CompactSpace X] {f : X → X}
    (hf : Continuous f) {x : X} (hx : x ∈ chainRecurrentSet f) {N : Set X}
    (hN : IsTrappingRegion f N) : x ∈ attractorOf f N ∪ repellerOf f N := by
  by_cases hxR : x ∈ repellerOf f N
  · exact Or.inr hxR
  · left; rw [mem_repellerOf_iff] at hxR; push Not at hxR; obtain ⟨k, hk⟩ := hxR
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (f^[k + 1] x)
      (by rw [Function.iterate_succ_apply']; exact hN.2 ⟨f^[k] x, hk, rfl⟩)
    obtain ⟨δ, hδ, htrap⟩ := trappingRegion_eps_trap hf hN
    obtain ⟨ε₁, hε₁, hclose₁⟩ := epsChain_close_to_iterate hf (k + 1) hr
    have hstay : ∀ {n : ℕ} (z : Fin (n + 1) → X),
        (∀ i : Fin n, dist (f (z i.castSucc)) (z i.succ) < δ) →
        ∀ j₀ (hj₀ : j₀ ≤ n), z ⟨j₀, by omega⟩ ∈ N →
        ∀ j (hj : j₀ ≤ j) (hjn : j ≤ n), z ⟨j, by omega⟩ ∈ N := by
      intro n z hz j₀ hj₀ hz0 j hj hjn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact Nat.rec (fun _ => by simpa using hz0) (fun d ih _ => interior_subset
        (htrap _ (ih (by omega)) _ (hz ⟨j₀ + d, by omega⟩))) d hjn
    have hxN : x ∈ N := by
      obtain ⟨n, hn, z, hz0, hzlast, hzstep⟩ := (hx (min δ ε₁) (lt_min hδ hε₁)).iterate_length k
      have hzk1 : dist (f^[k + 1] x) (z ⟨k + 1, by omega⟩) < r := by
        simpa [hz0] using
          hclose₁ z (fun i => lt_of_lt_of_le (hzstep i) (min_le_right _ _)) 0 (by omega)
      rw [← hzlast]; exact hstay z (fun i => lt_of_lt_of_le (hzstep i) (min_le_left _ _))
        (k + 1) (by omega) (interior_subset (hball (by simpa [dist_comm] using hzk1)))
        n (by omega) le_rfl
    rw [mem_attractorOf_iff]; rintro (_ | m)
    · simpa using hxN
    · rw [← (hN.1.image (hf.iterate (m + 1))).isClosed.closure_eq, Metric.mem_closure_iff]
      intro η hη; obtain ⟨ε₂, hε₂, hclose₂⟩ := epsChain_close_to_iterate hf (m + 1) hη
      obtain ⟨n, hn, z, hz0, hzlast, hzstep⟩ := (hx (min δ ε₂) (lt_min hδ hε₂)).iterate_length m
      have hzmN := hstay z (fun i => lt_of_lt_of_le (hzstep i) (min_le_left _ _))
        0 (Nat.zero_le n) (by simpa [hz0] using hxN) (n - (m + 1)) (Nat.zero_le _) (by omega)
      have hclose := hclose₂ z (fun i => lt_of_lt_of_le (hzstep i) (min_le_right _ _))
        (n - (m + 1)) (by omega)
      rw [show (⟨n - (m + 1) + (m + 1), by omega⟩ : Fin (n + 1)) = Fin.last n from
        Fin.ext (by simp; omega), hzlast] at hclose; exact ⟨f^[m + 1] (z ⟨n - (m + 1), by omega⟩),
          ⟨_, hzmN, rfl⟩, by simpa [dist_comm] using hclose⟩
private theorem epsChain_forward_open_trapping {f : X → X} (hf : Continuous f)
    {x₀ : X} {ε : ℝ} (hε : 0 < ε) :
    let Ω : Set X := {y | IsEpsChain f ε x₀ y}; IsOpen Ω ∧ f x₀ ∈ Ω ∧ f '' closure Ω ⊆ Ω := by
  intro Ω; refine ⟨Metric.isOpen_iff.mpr ?_, ?_, ?_⟩
  · intro y ⟨n, hn, z, hz0, hzlast, hzstep⟩; let i_last : Fin n := ⟨n - 1, by omega⟩
    have hlt : dist (f (z i_last.castSucc)) y < ε := by
      have := hzstep i_last
      rwa [show i_last.succ = Fin.last n from Fin.ext (by simp [i_last]; omega), hzlast] at this
    refine ⟨ε - dist (f (z i_last.castSucc)) y, sub_pos.mpr hlt, fun w hw => ?_⟩
    let z' : Fin (n + 1) → X := fun k => if k = Fin.last n then w else z k; refine ⟨n, hn, z', by
        have hne0 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [z', hne0, hz0], by simp [z'], fun i => ?_⟩
    have hnec : i.castSucc ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [show z' i.castSucc = z i.castSucc by simp [z', hnec]]; by_cases hi : i.succ = Fin.last n
    · simp only [z', ite_eq_left_iff.mpr fun h => (h hi).elim]
      rw [show i = i_last from Fin.ext (by
        have := congrArg Fin.val hi; simp [i_last] at this ⊢; omega)]
      linarith [dist_triangle (f (z i_last.castSucc)) y w,
        show dist y w < ε - dist (f (z i_last.castSucc)) y by
          simpa [Metric.mem_ball, dist_comm] using hw]
    · simp only [z', ite_eq_right_iff.mpr fun h => (hi h).elim]; exact hzstep i
  · exact ⟨1, zero_lt_one, fun i => if i.1 = 0 then x₀ else f x₀, by simp, by simp, fun i => by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp [hε]⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := y)) ε hε
    obtain ⟨w, hwΩ, hdw⟩ := Metric.mem_closure_iff.mp hy δ hδ
    have hdf : dist (f w) (f y) < ε := hcont (by simpa [dist_comm] using hdw)
    exact hwΩ.trans ⟨1, zero_lt_one, fun i => if i.1 = 0 then w else f y, by simp, by simp,
      fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; simpa using hdf⟩
private theorem exists_basis_trapping_separating [CompactSpace X] {f : X → X} (hf : Continuous f)
    {ℬ : Set (Set X)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    {x₀ : X} (hx₀ : x₀ ∉ chainRecurrentSet f) :
    ∃ F : Finset ↥ℬ, IsTrappingRegion f (⋃ B ∈ F, closure (B : Set X)) ∧
      x₀ ∉ attractorOf f (⋃ B ∈ F, closure (B : Set X)) ∪
        repellerOf f (⋃ B ∈ F, closure (B : Set X)) := by
  rw [mem_chainRecurrentSet_iff, ChainReachable] at hx₀; push Not at hx₀
  obtain ⟨ε, hε, hnot⟩ := hx₀; let Ω : Set X := {y | IsEpsChain f ε x₀ y}
  obtain ⟨hΩopen, hfx₀, hfcl⟩ := epsChain_forward_open_trapping hf hε; let K : Set X :=
    f '' closure Ω ∪ {f x₀}
  have hKsub : K ⊆ Ω := union_subset hfcl (singleton_subset_iff.mpr hfx₀)
  choose Bfun hBmem hBcl using fun y (hy : y ∈ K) =>
    show ∃ B : ↥ℬ, y ∈ (B : Set X) ∧ closure (B : Set X) ⊆ Ω from by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩopen y (hKsub hy)
      obtain ⟨U, hUℬ, hyU, hUsub⟩ :=
        hℬ.exists_subset_of_mem_open (mem_ball_self (half_pos hr)) isOpen_ball
      exact ⟨⟨U, hUℬ⟩, hyU, (closure_mono hUsub).trans
        ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans
          ((closedBall_subset_ball (half_lt_self hr)).trans hball))⟩
  obtain ⟨Sfin, hSfin⟩ := ((isClosed_closure.isCompact.image hf).union
    isCompact_singleton).elim_finite_subcover (fun y : ↥K => (Bfun y.1 y.2 : Set X))
    (fun y => hℬ.isOpen (Bfun y.1 y.2).2) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hBmem y hy⟩)
  classical let F : Finset ↥ℬ := Sfin.image (fun y => Bfun y.1 y.2)
  let M : Set X := ⋃ B ∈ F, closure (B : Set X)
  have hMsubΩ : M ⊆ Ω := fun z hz => by
    simp only [M, mem_iUnion] at hz; rcases hz with ⟨B, hBF, hzB⟩
    rcases Finset.mem_image.mp hBF with ⟨y, _, rfl⟩; exact hBcl y.1 y.2 hzB
  have hKsub_open : K ⊆ ⋃ B ∈ F, (B : Set X) := fun z hz => by
    have h1 := hSfin hz; simp only [mem_iUnion] at h1 ⊢
    rcases h1 with ⟨y, hyS, hzB⟩; exact ⟨Bfun y.1 y.2, Finset.mem_image.mpr ⟨y, hyS, rfl⟩, hzB⟩
  have hopen_sub : (⋃ B ∈ F, (B : Set X)) ⊆ interior M := interior_maximal
    (iUnion₂_mono fun _ _ => subset_closure) (isOpen_biUnion fun B _ => hℬ.isOpen B.2)
  have htrap : IsTrappingRegion f M :=
    ⟨F.isCompact_biUnion fun _ _ => isClosed_closure.isCompact,
      ((image_mono (hMsubΩ.trans subset_closure)).trans subset_union_left).trans
        (hKsub_open.trans hopen_sub)⟩
  refine ⟨F, htrap, fun hx => hx.elim (fun hxA => ?_) (fun hxR => ?_)⟩
  · exact hnot (hMsubΩ (by simpa using (mem_attractorOf_iff f M x₀).mp hxA 0))
  · exact (mem_repellerOf_iff f M x₀).mp hxR 1
      (by simpa using interior_subset (hopen_sub (hKsub_open (Or.inr rfl))))
/-- **Conley's Fundamental Theorem of Dynamical Systems**: on a compact metric space `X`, `CR(f)`
equals the intersection of `A(N) ∪ A*(N)` over all trapping regions `N`, and `f` admits a single
continuous complete Conley Lyapunov function `L` whose constancy locus is precisely `CR(f)`. -/
theorem chainRecurrent_conleyLyapunov_characterization [CompactSpace X] {f : X → X}
    (hf : Continuous f) : (∀ x, x ∈ chainRecurrentSet f ↔
        ∀ N, IsTrappingRegion f N → x ∈ attractorOf f N ∪ repellerOf f N) ∧
      ∃ L : X → ℝ, Continuous L ∧ (∀ x, L (f x) ≤ L x) ∧
        (∀ x, L (f x) = L x ↔ x ∈ chainRecurrentSet f) := by
  obtain ⟨ℬ, hℬcount, _, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ↥ℬ := hℬcount.to_subtype
  let M : Finset ↥ℬ → Set X := fun F => ⋃ B ∈ F, closure (B : Set X)
  let TrappingSub := {F : Finset ↥ℬ // IsTrappingRegion f (M F)}; have : Nonempty TrappingSub :=
    ⟨⟨∅, by rw [show M ∅ = ∅ by simp [M]]; exact ⟨isCompact_empty, by simp⟩⟩⟩
  have : Countable TrappingSub := Subtype.countable
  obtain ⟨enum, henum⟩ := exists_surjective_nat TrappingSub
  let L : X → ℝ := fun x => ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * conleyPairLyapunov f (M (enum m).1) x
  have hL_props := fun m => conleyPairLyapunov_properties hf (enum m).2
  have hterm_bd : ∀ m x, ‖(1 / 2 : ℝ) ^ (m + 1) * conleyPairLyapunov f (M (enum m).1) x‖ ≤
      (1 / 2 : ℝ) ^ (m + 1) := fun m x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) ((hL_props m).2.1 x).1)]
    exact mul_le_of_le_one_right (by positivity) ((hL_props m).2.1 x).2
  have hsum : ∀ x, Summable (fun m : ℕ =>
      (1 / 2 : ℝ) ^ (m + 1) * conleyPairLyapunov f (M (enum m).1) x) :=
    fun x => Summable.of_norm_bounded summable_half_pow_succ (fun m => hterm_bd m x)
  have hchar : ∀ x, x ∈ chainRecurrentSet f ↔
      ∀ N, IsTrappingRegion f N → x ∈ attractorOf f N ∪ repellerOf f N := fun x =>
    ⟨fun hx _ hN => mem_attractor_or_repeller_of_chainRecurrent hf hx hN, fun h => by
      by_contra hx; obtain ⟨F, hFtrap, hxnot⟩ := exists_basis_trapping_separating hf hℬbasis hx
      exact hxnot (h (M F) hFtrap)⟩
  refine ⟨hchar, L,
    continuous_tsum (fun m => continuous_const.mul (hL_props m).1) summable_half_pow_succ
    hterm_bd, fun x => (hsum (f x)).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
      ((hL_props m).2.2.2.2.1 x) (by positivity)) (hsum x), fun x => ⟨fun heq => ?_,
        fun hxCR => ?_⟩⟩
  · by_contra hx; obtain ⟨F, hFtrap, hxnot⟩ := exists_basis_trapping_separating hf hℬbasis hx
    obtain ⟨m, hm⟩ := henum ⟨F, hFtrap⟩; have hlt_m : conleyPairLyapunov f (M (enum m).1) (f x) <
        conleyPairLyapunov f (M (enum m).1) x := by rw [congrArg Subtype.val hm]; exact
      (conleyPairLyapunov_properties hf hFtrap).2.2.2.2.2 x hxnot
    exact ((hsum (f x)).tsum_lt_tsum (i := m)
      (fun k => mul_le_mul_of_nonneg_left ((hL_props k).2.2.2.2.1 x) (by positivity))
      (mul_lt_mul_of_pos_left hlt_m (by positivity)) (hsum x)).ne heq
  · refine tsum_congr fun m => congrArg _ ?_; have hAR := attractorRepeller_properties hf (enum m).2
    rcases (hchar x).mp hxCR (M (enum m).1) (enum m).2 with hxA | hxR
    · rw [((hL_props m).2.2.1 (f x)).mpr (by rw [← hAR.2.2.2.1]; exact ⟨x, hxA, rfl⟩),
      ((hL_props m).2.2.1 x).mpr hxA]
    · rw [((hL_props m).2.2.2.1 (f x)).mpr (hAR.2.2.2.2.1 ⟨x, hxR, rfl⟩),
      ((hL_props m).2.2.2.1 x).mpr hxR]
/-! ### Non-Vacuity Witness for Section 3: Squaring Map `x ↦ x^2` on `[0, 1]` -/
/-- The squaring map `x ↦ x^2` on the compact metric space `[0, 1]`. -/
def sqUnitMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
    ⟨x.1 ^ 2, sq_nonneg x.1, by nlinarith [x.2.1, x.2.2]⟩
/-- Underlying real value of `sqUnitMap x`. -/
@[simp] theorem sqUnitMap_val (x : Set.Icc (0 : ℝ) 1) : (sqUnitMap x).1 = x.1 ^ 2 := by rfl
/-- The squaring map `sqUnitMap` is continuous on `[0, 1]`. -/
theorem continuous_sqUnitMap : Continuous sqUnitMap := (continuous_subtype_val.pow 2).subtype_mk _
private theorem sqUnitMap_iterate_val (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    (sqUnitMap^[n] x).1 = x.1 ^ (2 ^ n) := Nat.rec (by simp) (fun _ ih => by
  rw [Function.iterate_succ_apply', sqUnitMap_val, ih, ← pow_mul, pow_succ]) n
/-- `[0, 1/2]` is a trapping region for `sqUnitMap`. -/
theorem sqUnitMap_isTrappingRegion :
    IsTrappingRegion sqUnitMap {x : Set.Icc (0 : ℝ) 1 | x.1 ≤ 1 / 2} := by
  refine ⟨(isClosed_le continuous_subtype_val continuous_const).isCompact, ?_⟩
  have hsub : {x : Set.Icc (0 : ℝ) 1 | x.1 < 1 / 2} ⊆ interior {x : Set.Icc (0 : ℝ) 1 | x.1 ≤
    1 / 2} :=
    interior_maximal (fun (x : Set.Icc (0 : ℝ) 1) (hx : x.1 < 1 / 2) => show x.1 ≤
      1 / 2 from le_of_lt hx)
      (isOpen_lt continuous_subtype_val continuous_const)
  rintro _ ⟨x, hx, rfl⟩; exact hsub (show x.1 ^ 2 < 1 / 2 by nlinarith [x.2.1, show x.1 ≤
    1 / 2 from hx])
/-- The attractor of `[0, 1/2]` under `sqUnitMap` is `{0}`. -/
theorem sqUnitMap_attractorOf :
    attractorOf sqUnitMap {x : Set.Icc (0 : ℝ) 1 | x.1 ≤ 1 / 2} = {⟨0, le_rfl, zero_le_one⟩} := by
  ext x; rw [mem_attractorOf_iff, mem_singleton_iff]
  refine ⟨fun hx => Subtype.ext (le_antisymm ?_ x.2.1), fun h n => by
    subst h; exact ⟨⟨0, le_rfl, zero_le_one⟩, by norm_num, Subtype.ext (by
      rw [sqUnitMap_iterate_val]; exact zero_pow (pow_ne_zero n two_ne_zero))⟩⟩
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) fun n => by
      obtain ⟨y, hy, hyx⟩ := hx n; exact le_trans (le_trans (by rw [← hyx, sqUnitMap_iterate_val])
        (pow_le_pow_left₀ y.2.1 hy (2 ^ n))) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_of_lt Nat.lt_two_pow_self))
/-- The dual repeller of `[0, 1/2]` under `sqUnitMap` is `{1}`. -/
theorem sqUnitMap_repellerOf :
    repellerOf sqUnitMap {x : Set.Icc (0 : ℝ) 1 | x.1 ≤ 1 / 2} = {⟨1, zero_le_one, le_rfl⟩} := by
  ext x; rw [mem_repellerOf_iff, mem_singleton_iff]
  refine ⟨fun hx => Subtype.ext (le_antisymm x.2.2 ?_), fun h n => by
    subst h; change ¬ ((sqUnitMap^[n] ⟨1, zero_le_one, le_rfl⟩).1 ≤ 1 / 2)
    rw [sqUnitMap_iterate_val]; norm_num⟩
  by_contra hlt; obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1
    (not_le.mp hlt)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hle := pow_le_pow_of_le_one x.2.1 x.2.2 (Nat.le_of_lt Nat.lt_two_pow_self (n := n))
  have hnot : ¬ ((sqUnitMap^[n] x).1 ≤ 1 / 2) := hx n; rw [sqUnitMap_iterate_val] at hnot; linarith
/-- The chain-recurrent set of `sqUnitMap` is `{0, 1}`. -/
theorem sqUnitMap_chainRecurrentSet :
    chainRecurrentSet sqUnitMap = {⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} := by
  ext x; refine ⟨fun hx => ?_, ?_⟩
  · have hmem := ((chainRecurrent_conleyLyapunov_characterization continuous_sqUnitMap).1 x).mp
      hx _ sqUnitMap_isTrappingRegion
    rw [sqUnitMap_attractorOf, sqUnitMap_repellerOf] at hmem; rcases hmem with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> exact mem_chainRecurrentSet_of_fixed (Subtype.ext (by norm_num))
end ConleyTheory
end Combinatorics.KasteleynConleyBellman
end
