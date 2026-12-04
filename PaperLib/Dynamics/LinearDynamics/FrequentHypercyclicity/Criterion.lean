module

public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Basic
public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Unconditional
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Bonilla--Grosse-Erdmann Frequent Hypercyclicity Criterion

This module defines the Frequent Hypercyclicity Criterion
(`Dynamics.SatisfiesFrequentHypercyclicityCriterion`) for continuous linear operators on topological
modules, establishes its ambient-map, permutation-convergence, and topological linear conjugacy
equivalences, and proves its core dynamical consequences: topological mixing, topological
transitivity, dense periodic points (Grosse-Erdmann--Peris), Devaney chaos, frequent
hypercyclicity, and hypercyclicity on separable Banach spaces.

## Main declarations

- `Dynamics.SatisfiesFrequentHypercyclicityCriterion`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_def`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_mapsTo`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_of_mapsTo`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_perm`.
- `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate`,
  `ContinuousLinearEquiv.satisfiesFrequentHypercyclicityCriterion_conj_iff`,
  `ContinuousLinearEquiv.satisfiesFrequentHypercyclicityCriterion_arrowCongr_iff`.
- `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isTopologicallyMixing`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isTopologicallyTransitive`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.dense_periodicPts`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isDevaneyChaotic`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isFrequentlyHypercyclic`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isHypercyclic`.
-/

public section

namespace Dynamics

section CriterionDefinition

/-- A continuous $\mathbb{K}$-linear operator $T : X \to_L[\mathbb{K}] X$ satisfies the
**Frequent Hypercyclicity Criterion** if there exist a dense subset $X_0 \subseteq X$ and a
right-inverse map $B : X_0 \to X_0$ such that $\sum_{n=0}^\infty T^n x$ and
$\sum_{n=0}^\infty B^{\circ n}(x)$ are unconditionally summable in $X$ and $T(B(x)) = x$ for
every $x \in X_0$. -/
def SatisfiesFrequentHypercyclicityCriterion {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) : Prop :=
  ∃ (X₀ : Set X) (B : X₀ → X₀),
    Dense X₀ ∧
    (∀ x : X₀, Summable fun n : ℕ ↦ (T ^ n) x.1) ∧
    (∀ x : X₀, Summable fun n : ℕ ↦ (B^[n] x).1) ∧
    (∀ x : X₀, T (B x).1 = x.1)

/-- Logical characterization of `Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
@[simp, grind =]
lemma satisfiesFrequentHypercyclicityCriterion_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T ↔
      ∃ (X₀ : Set X) (B : X₀ → X₀),
        Dense X₀ ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (T ^ n) x.1) ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (B^[n] x).1) ∧
        (∀ x : X₀, T (B x).1 = x.1) :=
  Iff.rfl

/-- Definitional unfolding of `Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
lemma satisfiesFrequentHypercyclicityCriterion_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T =
      ∃ (X₀ : Set X) (B : X₀ → X₀),
        Dense X₀ ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (T ^ n) x.1) ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (B^[n] x).1) ∧
        (∀ x : X₀, T (B x).1 = x.1) :=
  propext (satisfiesFrequentHypercyclicityCriterion_iff T)

/-- Ambient-map formulation of `Dynamics.SatisfiesFrequentHypercyclicityCriterion` via a dense
subset $X_0 \subseteq X$ and a map $B : X \to X$ satisfying `Set.MapsTo B X₀ X₀`. -/
theorem satisfiesFrequentHypercyclicityCriterion_iff_mapsTo {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T ↔
      ∃ (X₀ : Set X) (B : X → X),
        Set.MapsTo B X₀ X₀ ∧
        Dense X₀ ∧
        (∀ x ∈ X₀, Summable fun n : ℕ ↦ (T ^ n) x) ∧
        (∀ x ∈ X₀, Summable fun n : ℕ ↦ B^[n] x) ∧
        (∀ x ∈ X₀, T (B x) = x) := by
  classical
  constructor
  · rintro ⟨X₀, B₀, hD, hT_sum, hB_sum, hTB⟩
    let B : X → X := fun x ↦ if hx : x ∈ X₀ then (B₀ ⟨x, hx⟩).1 else x
    have hmaps : Set.MapsTo B X₀ X₀ := fun x hx ↦ by simp [B, hx]
    have hiter : ∀ (n : ℕ) (x : X₀), B^[n] x.1 = (B₀^[n] x).1 := fun n ↦ by
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
        simp [B, (B₀^[n] x).2]
    refine ⟨X₀, B, hmaps, hD, fun x hx ↦ hT_sum ⟨x, hx⟩, ?_,
      fun x hx ↦ by simpa [B, hx] using hTB ⟨x, hx⟩⟩
    intro x hx
    exact (hB_sum ⟨x, hx⟩).congr fun n ↦ (hiter n ⟨x, hx⟩).symm
  · rintro ⟨X₀, B, hmaps, hD, hT_sum, hB_sum, hTB⟩
    let B₀ : X₀ → X₀ := hmaps.restrict B X₀ X₀
    have hiter : ∀ (n : ℕ) (x : X₀), (B₀^[n] x).1 = B^[n] x.1 := fun n ↦ by
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg B (ih x)
    refine ⟨X₀, B₀, hD, fun x ↦ hT_sum x.1 x.2, ?_, fun x ↦ hTB x.1 x.2⟩
    intro x
    exact (hB_sum x.1 x.2).congr fun n ↦ (hiter n x).symm

/-- Ergonomic constructor for `Dynamics.SatisfiesFrequentHypercyclicityCriterion` from an ambient
map $B : X \to X$ preserving a dense subset $X_0 \subseteq X$. -/
theorem satisfiesFrequentHypercyclicityCriterion_of_mapsTo {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X}
    {X₀ : Set X} {B : X → X} (hmaps : Set.MapsTo B X₀ X₀) (hD : Dense X₀)
    (hT_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ (T ^ n) x)
    (hB_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ B^[n] x)
    (hTB : ∀ x ∈ X₀, T (B x) = x) :
    SatisfiesFrequentHypercyclicityCriterion T :=
  (satisfiesFrequentHypercyclicityCriterion_iff_mapsTo T).mpr
    ⟨X₀, B, hmaps, hD, hT_sum, hB_sum, hTB⟩

/-- Permutation-convergence characterization of
`Dynamics.SatisfiesFrequentHypercyclicityCriterion` on a complete seminormed module. -/
theorem satisfiesFrequentHypercyclicityCriterion_iff_perm {𝕜 X : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T ↔
      ∃ (X₀ : Set X) (B : X₀ → X₀),
        Dense X₀ ∧
        (∀ (x : X₀) (σ : Equiv.Perm ℕ), ∃ s : X,
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (T ^ (σ k)) x.1) Filter.atTop
            (nhds s)) ∧
        (∀ (x : X₀) (σ : Equiv.Perm ℕ), ∃ s : X,
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (B^[σ k] x).1) Filter.atTop
            (nhds s)) ∧
        (∀ x : X₀, T (B x).1 = x.1) := by
  simp_rw [satisfiesFrequentHypercyclicityCriterion_iff, summable_iff_forall_perm_tendsto_sum_nat]

private lemma pow_apply_iterate_eq_of_le {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).1 = x.1) {n m : ℕ} (hnm : n ≤ m) (x : X₀) :
    (T ^ n) (B^[m] x).1 = (B^[m - n] x).1 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hm1 : 1 ≤ m := by omega
    have hstep : (B^[m] x).1 = (B (B^[m - 1] x)).1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, Function.iterate_succ_apply']
    rw [pow_succ, mul_apply_eq_comp, hstep, hTB (B^[m - 1] x), ih (by omega),
      Nat.sub_sub, Nat.add_comm 1 n]

private lemma pow_apply_iterate_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).1 = x.1) (n : ℕ) (x : X₀) :
    (T ^ n) (B^[n] x).1 = x.1 := by
  simpa using pow_apply_iterate_eq_of_le hTB le_rfl x

private lemma pow_apply_iterate_eq_of_ge {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).1 = x.1) {n m : ℕ} (hmn : m ≤ n) (x : X₀) :
    (T ^ n) (B^[m] x).1 = (T ^ (n - m)) x.1 := by
  conv_lhs => rw [← Nat.sub_add_cancel hmn, pow_add, mul_apply_eq_comp,
    pow_apply_iterate_eq_self hTB m x]

end CriterionDefinition

section ConjugacyAndConsequences

private lemma summable_map_cle {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [AddCommMonoid Y]
    [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃L[𝕜] Y)
    {u : ℕ → X} (hu : Summable u) :
    Summable fun n : ℕ ↦ e (u n) := by
  obtain ⟨s, hs⟩ := hu
  refine ⟨e s, ?_⟩
  exact (e.continuous.tendsto s |>.comp hs).congr fun F ↦ map_sum e.toAddMonoidHom u F

private lemma SatisfiesFrequentHypercyclicityCriterion.of_conjugate {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X]
    [TopologicalSpace Y] {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} {e : X ≃L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x))
    (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    SatisfiesFrequentHypercyclicityCriterion S := by
  obtain ⟨X₀, B, hD, hT_sum, hB_sum, hTB⟩ := hT
  let Y₀ : Set Y := e '' X₀
  have hDY : Dense Y₀ := e.surjective.denseRange.dense_image e.continuous hD
  have hy_symm : ∀ y : Y₀, e.symm y.1 ∈ X₀ := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.2
    rwa [← hxy, e.symm_apply_apply]
  let B' : Y₀ → Y₀ := fun y ↦ ⟨e (B ⟨e.symm y.1, hy_symm y⟩).1, ⟨_, (B _).2, rfl⟩⟩
  have hpow : ∀ (n : ℕ) (x : X), e ((T ^ n) x) = (S ^ n) (e x) := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hconj, ih]
  have hB_iter : ∀ (n : ℕ) (y : Y₀),
      (B'^[n] y).1 = e (B^[n] ⟨e.symm y.1, hy_symm y⟩).1 :=
    fun n ↦ by
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        have hz : (⟨e.symm (B'^[n] y).1, hy_symm (B'^[n] y)⟩ : X₀) =
            B^[n] ⟨e.symm y.1, hy_symm y⟩ := by
          apply Subtype.ext
          dsimp only
          rw [ih y, e.symm_apply_apply]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change e (B ⟨e.symm (B'^[n] y).1, hy_symm (B'^[n] y)⟩).1 = _
        rw [hz]
  refine ⟨Y₀, B', hDY, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx, hxy⟩ := y.2
    refine (summable_map_cle e (hT_sum ⟨x, hx⟩)).congr fun n ↦ ?_
    dsimp only
    rw [hpow n x, hxy]
  · intro y
    exact (summable_map_cle e (hB_sum ⟨e.symm y.1, hy_symm y⟩)).congr fun n ↦ (hB_iter n y).symm
  · intro y
    dsimp only [B']
    rw [← hconj, hTB]
    exact e.apply_symm_apply y.1

/-- Invariance of `Dynamics.SatisfiesFrequentHypercyclicityCriterion` under topological linear
conjugacy $\psi \circ T = S \circ \psi$. -/
theorem satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X]
    [TopologicalSpace Y] {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} {e : X ≃L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) :
    SatisfiesFrequentHypercyclicityCriterion T ↔ SatisfiesFrequentHypercyclicityCriterion S :=
  ⟨fun hT ↦ hT.of_conjugate hconj,
    fun hS ↦ hS.of_conjugate (e := e.symm) fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

/-- Every continuous linear operator satisfying the Frequent Hypercyclicity Criterion on a
topological additive group is topologically mixing. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isTopologicallyMixing {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsTopologicallyMixing (⇑T) := by
  classical
  obtain ⟨X₀, B, hD, hT_sum, hB_sum, hTB⟩ := hT
  let S : ℕ → X → X := fun k y ↦ if hy : y ∈ X₀ then (B^[k] ⟨y, hy⟩).1 else 0
  refine isTopologicallyMixing_clm_of_dense_tendsto_zero hD hD (S := S)
    (fun x hx ↦ (hT_sum ⟨x, hx⟩).tendsto_atTop_zero)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · exact (hB_sum ⟨y, hy⟩).tendsto_atTop_zero.congr fun k ↦ by simp [S, hy]
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    simp only [S, hy, ↓reduceDIte]
    exact (pow_apply_iterate_eq_self hTB k ⟨y, hy⟩).symm

/-- Every continuous linear operator satisfying the Frequent Hypercyclicity Criterion on a
topological additive group is topologically transitive. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isTopologicallyTransitive {𝕜 X : Type*}
    [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsTopologicallyTransitive (⇑T) :=
  hT.isTopologicallyMixing.isTopologicallyTransitive

private lemma summable_and_norm_tsum_le_of_step {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {u : ℕ → X} (hu : Summable u) {F₀ : Finset ℕ} {c : ℝ}
    (hF₀ : ∀ F : Finset ℕ, Disjoint F F₀ → ‖∑ n ∈ F, u n‖ < c) {p : ℕ} (hp_pos : 0 < p)
    (hp_gt : ∀ n ∈ F₀, n < p) :
    Summable (fun k : ℕ ↦ u ((k + 1) * p)) ∧ ‖∑' k : ℕ, u ((k + 1) * p)‖ ≤ c := by
  let φ : ℕ → ℕ := fun k ↦ (k + 1) * p
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have := Nat.eq_of_mul_eq_mul_right hp_pos hab
    omega
  have hsum : Summable (u ∘ φ) := hu.comp_injective hφ_inj
  refine ⟨hsum, ?_⟩
  have htend : Filter.Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, u (φ k)‖)
      Filter.atTop (nhds ‖∑' k : ℕ, u (φ k)‖) :=
    hsum.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto' htend fun N ↦ ?_
  have himg : ∑ k ∈ Finset.range N, u (φ k) = ∑ n ∈ (Finset.range N).image φ, u n :=
    (Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h).symm
  rw [himg]
  refine (hF₀ ((Finset.range N).image φ) ?_).le
  rw [Finset.disjoint_left]
  rintro _ hmem hmem₀
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
  have hlt : φ k < p := hp_gt _ hmem₀
  have hge : p ≤ φ k := Nat.le_mul_of_pos_left p (Nat.succ_pos k)
  omega

/-- **Grosse-Erdmann--Peris periodic-point density**: on a complete normed module, every continuous
linear operator satisfying the Frequent Hypercyclicity Criterion has a dense set of periodic
points. -/
theorem SatisfiesFrequentHypercyclicityCriterion.dense_periodicPts {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    Dense (Function.periodicPts (⇑T)) := by
  obtain ⟨X₀, B, hD, hT_sum, hB_sum, hTB⟩ := hT
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨x₀_val, hx₀_ball, hx₀_mem⟩ := hD.inter_open_nonempty (Metric.ball w (ε / 2))
    Metric.isOpen_ball ⟨w, Metric.mem_ball_self (half_pos hε)⟩
  let x₀ : X₀ := ⟨x₀_val, hx₀_mem⟩
  obtain ⟨F₁, hF₁⟩ := summable_iff_vanishing_norm.mp (hT_sum x₀) (ε / 6) (by positivity)
  obtain ⟨F₂, hF₂⟩ := summable_iff_vanishing_norm.mp (hB_sum x₀) (ε / 6) (by positivity)
  let p : ℕ := (F₁ ∪ F₂).sup id + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp₁ : ∀ n ∈ F₁, n < p := fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left F₂ hn))
  have hp₂ : ∀ n ∈ F₂, n < p := fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right F₁ hn))
  obtain ⟨hsum_u, hnorm_u⟩ := summable_and_norm_tsum_le_of_step (hT_sum x₀) hF₁ hp_pos hp₁
  obtain ⟨hsum_v, hnorm_v⟩ := summable_and_norm_tsum_le_of_step (hB_sum x₀) hF₂ hp_pos hp₂
  let u_p : X := ∑' k : ℕ, (T ^ ((k + 1) * p)) x₀.1
  let v_p : X := ∑' k : ℕ, (B^[(k + 1) * p] x₀).1
  let z : X := x₀.1 + u_p + v_p
  have hTu : (T ^ p) x₀.1 + (T ^ p) u_p = u_p := by
    have hmap : (T ^ p) u_p = ∑' k : ℕ, (T ^ ((k + 1 + 1) * p)) x₀.1 := by
      rw [(T ^ p).map_tsum hsum_u]
      refine tsum_congr fun k ↦ ?_
      rw [← mul_apply_eq_comp, ← pow_add, show p + (k + 1) * p = (k + 1 + 1) * p by ring]
    have hsplit : u_p = (T ^ p) x₀.1 + ∑' k : ℕ, (T ^ ((k + 1 + 1) * p)) x₀.1 := by
      simpa only [zero_add, one_mul] using hsum_u.tsum_eq_zero_add
    rw [← hmap] at hsplit
    exact hsplit.symm
  have hTv : (T ^ p) v_p = x₀.1 + v_p := by
    have hsum_Tp : Summable fun k : ℕ ↦ (T ^ p) (B^[(k + 1) * p] x₀).1 :=
      (hsum_v.map (T ^ p) (T ^ p).continuous).congr fun _ ↦ rfl
    rw [(T ^ p).map_tsum hsum_v, hsum_Tp.tsum_eq_zero_add]
    simp only [zero_add, one_mul, pow_apply_iterate_eq_self hTB p x₀]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hle : p ≤ (k + 1 + 1) * p := Nat.le_mul_of_pos_left p (by omega)
    rw [pow_apply_iterate_eq_of_le hTB hle x₀,
      show (k + 1 + 1) * p - p = (k + 1) * p by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]]
  have hper : z ∈ Function.periodicPts (⇑T) := by
    refine Function.mk_mem_periodicPts hp_pos ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate]
    calc (T ^ p) (x₀.1 + u_p + v_p)
        = ((T ^ p) x₀.1 + (T ^ p) u_p) + (T ^ p) v_p := by rw [map_add, map_add]
      _ = u_p + (x₀.1 + v_p) := by rw [hTu, hTv]
      _ = x₀.1 + u_p + v_p := by abel
  refine ⟨z, ?_, hper⟩
  have hdist_zx : dist z x₀.1 < ε / 2 := by
    rw [dist_eq_norm, show z - x₀.1 = u_p + v_p by dsimp [z]; abel]
    calc ‖u_p + v_p‖ ≤ ‖u_p‖ + ‖v_p‖ := norm_add_le _ _
      _ ≤ ε / 6 + ε / 6 := add_le_add hnorm_u hnorm_v
      _ < ε / 2 := by linarith
  exact (dist_triangle z x₀.1 w).trans_lt (add_lt_add hdist_zx hx₀_ball |>.trans_eq (add_halves ε))

/-- On a complete normed module, every continuous linear operator satisfying the Frequent
Hypercyclicity Criterion is Devaney chaotic. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isDevaneyChaotic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsDevaneyChaotic (⇑T) :=
  isDevaneyChaotic_iff.mpr ⟨hT.isTopologicallyTransitive, hT.dense_periodicPts⟩

/-- **Bonilla--Grosse-Erdmann Frequent Hypercyclicity Criterion**: on a separable Banach space
(or more generally a separable complete normed module), every continuous linear operator satisfying
the Frequent Hypercyclicity Criterion is frequently hypercyclic. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isFrequentlyHypercyclic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsFrequentlyHypercyclic T := by
  obtain ⟨X₀, B, hmaps, hD, hT_sum, hB_sum, hTB⟩ :=
    (satisfiesFrequentHypercyclicityCriterion_iff_mapsTo T).mp hT
  exact isFrequentlyHypercyclic_of_criterion hD hmaps hT_sum hB_sum hTB

/-- On a separable complete normed module, every continuous linear operator satisfying the
Frequent Hypercyclicity Criterion is hypercyclic. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isHypercyclic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsHypercyclic T :=
  hT.isFrequentlyHypercyclic.isHypercyclic

end ConjugacyAndConsequences

end Dynamics

namespace ContinuousLinearEquiv

/-- Conjugating $T : X \to_L[\mathbb{K}] X$ by $e : X \simeq_L[\mathbb{K}] Y$ preserves
`Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
theorem satisfiesFrequentHypercyclicityCriterion_conj_iff {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion
        (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.SatisfiesFrequentHypercyclicityCriterion T :=
  (Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate (e := e)
    (fun x ↦ by simp)).symm

/-- `ContinuousLinearEquiv.arrowCongr` conjugacy invariance of
`Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
theorem satisfiesFrequentHypercyclicityCriterion_arrowCongr_iff {𝕜 X Y : Type*}
    [NormedField 𝕜] [AddCommGroup X] [AddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X]
    [IsTopologicalAddGroup Y] [ContinuousConstSMul 𝕜 X] [ContinuousConstSMul 𝕜 Y]
    (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion (e.arrowCongr e T) ↔
      Dynamics.SatisfiesFrequentHypercyclicityCriterion T :=
  e.satisfiesFrequentHypercyclicityCriterion_conj_iff T

end ContinuousLinearEquiv
