module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Bounded, Coercive, and Brézis-Pseudomonotone Dual Operators

Let `V` be a real seminormed or normed space with continuous dual `StrongDual ℝ V`. Following
Brézis (1968) and Roubíček (*Nonlinear Partial Differential Equations with Applications*, 2nd ed.,
Chapter 2), this module develops the operator-theoretic foundations of nonlinear dual-valued
mappings `A : V → StrongDual ℝ V`:

- `NormedSpace.IsBoundedDualOperator`: operators mapping norm-bounded sets in `V` to norm-bounded
  sets in `StrongDual ℝ V`, with closed-ball radius characterization, sequence-range bounds, and
  algebraic closure under `0`, constants, continuous linear maps, negation, addition, subtraction,
  and scalar multiplication.
- `NormedSpace.IsCoerciveDualOperator`: operators satisfying `A u u / ‖u‖ → +∞` along
  `Bornology.cobounded V`, together with stability under dual shifts `A · - g`, strict positivity
  outside a ball, norm boundedness of sequences satisfying `A (u k) (u k) ≤ C * ‖u k‖`, and the
  power-growth criterion `c * ‖u‖ ^ p - C ≤ A u u` (`1 < p`, `0 < c`).
- `NormedSpace.IsPseudomonotoneOperator`: Brézis-pseudomonotone operators formulated via `EReal`
  `limsup`/`liminf` along weakly convergent sequences `u k ⇀ u₀`, together with the real `ε`-filter
  characterization, demicontinuity along norm-convergent sequences, conic closure (`0`, constants,
  nonnegative scalar multiples, and binary sums `A + B`), Minty's criterion for bounded monotone
  radially hemicontinuous operators, and scalar benchmark witnesses and counterexamples on `ℝ`.

## Main declarations

- `NormedSpace.IsBoundedDualOperator`, `NormedSpace.isBoundedDualOperator_iff_forall_radius`,
  `NormedSpace.IsBoundedDualOperator.exists_norm_le_of_isBounded_range`: bounded dual operators.
- `NormedSpace.IsCoerciveDualOperator`, `NormedSpace.IsCoerciveDualOperator.sub_const`,
  `NormedSpace.IsCoerciveDualOperator.exists_sub_const_pos`,
  `NormedSpace.IsCoerciveDualOperator.isBounded_of_eval_le_mul_norm`,
  `NormedSpace.isCoerciveDualOperator_of_rpow_lower_bound`: coercive dual operators.
- `NormedSpace.IsPseudomonotoneOperator`, `NormedSpace.isPseudomonotoneOperator_iff_forall_pos`,
  `NormedSpace.IsPseudomonotoneOperator.tendsto_eval_of_tendsto_norm`,
  `NormedSpace.IsPseudomonotoneOperator.smul_of_nonneg`,
  `NormedSpace.IsPseudomonotoneOperator.add`,
  `NormedSpace.isPseudomonotoneOperator_of_monotone_of_hemicontinuous`: Brézis-pseudomonotone
  operators, demicontinuity, conic closure, and Minty's criterion.
- `NormedSpace.scalarJumpOperator`, `NormedSpace.isPseudomonotoneOperator_mul_real`,
  `NormedSpace.not_isCoerciveDualOperator_zero_real`,
  `NormedSpace.not_isPseudomonotoneOperator_scalarJumpOperator`: scalar benchmark witnesses and
  counterexamples on `ℝ`.
-/

public section

namespace NormedSpace

open Filter Bornology Topology

/-! ### Bounded dual-valued operators -/

section Bounded

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A dual-valued operator `A : V → StrongDual ℝ V` is **bounded** if it maps every norm-bounded
subset of `V` to a norm-bounded subset of `StrongDual ℝ V`. -/
def IsBoundedDualOperator (A : V → StrongDual ℝ V) : Prop :=
  ∀ s : Set V, IsBounded s → IsBounded (A '' s)

/-- Unfolding identity for `IsBoundedDualOperator`. -/
theorem isBoundedDualOperator_def (A : V → StrongDual ℝ V) :
    IsBoundedDualOperator A = ∀ s : Set V, IsBounded s → IsBounded (A '' s) := by
  rfl

@[simp, grind =]
theorem isBoundedDualOperator_iff {A : V → StrongDual ℝ V} :
    IsBoundedDualOperator A ↔ ∀ s : Set V, IsBounded s → IsBounded (A '' s) := by
  rfl

/-- Closed-ball radius characterization of `IsBoundedDualOperator`: `A` maps bounded sets to
bounded sets if and only if on every closed ball `‖u‖ ≤ R` (`0 ≤ R`), `‖A u‖` is uniformly bounded
by some `M ≥ 0`. -/
theorem isBoundedDualOperator_iff_forall_radius {A : V → StrongDual ℝ V} :
    IsBoundedDualOperator A ↔
      ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ u : V, ‖u‖ ≤ R → ‖A u‖ ≤ M := by
  rw [isBoundedDualOperator_iff]
  constructor
  · intro hA R _
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (hA (Metric.closedBall 0 R) Metric.isBounded_closedBall)
    refine ⟨max C 0, le_max_right C 0, fun u hu ↦ ?_⟩
    have hmem : u ∈ Metric.closedBall (0 : V) R := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact (hC (A u) (Set.mem_image_of_mem A hmem)).trans (le_max_left C 0)
  · intro hR s hs
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hs
    obtain ⟨M, _, hM⟩ := hR (max R₀ 0) (le_max_right R₀ 0)
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hM u ((hR₀ u hu).trans (le_max_left R₀ 0))

/-- If `A` is a bounded dual operator and `u : ℕ → V` has norm-bounded range, there exists `M ≥ 0`
such that `‖A (u k)‖ ≤ M` for all `k : ℕ`. -/
theorem IsBoundedDualOperator.exists_norm_le_of_isBounded_range {A : V → StrongDual ℝ V}
    (hA : IsBoundedDualOperator A) {u : ℕ → V} (hu : IsBounded (Set.range u)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖A (u k)‖ ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hA (Set.range u) hu)
  exact ⟨max C 0, le_max_right C 0, fun k ↦
    (hC (A (u k)) (Set.mem_image_of_mem A (Set.mem_range_self k))).trans (le_max_left C 0)⟩

/-- The zero dual operator `0 : V → StrongDual ℝ V` is bounded. -/
theorem isBoundedDualOperator_zero : IsBoundedDualOperator (0 : V → StrongDual ℝ V) :=
  isBoundedDualOperator_iff_forall_radius.mpr fun _ _ ↦
    ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Every constant dual operator `fun _ ↦ g` (`g : StrongDual ℝ V`) is bounded. -/
theorem isBoundedDualOperator_const (g : StrongDual ℝ V) :
    IsBoundedDualOperator (fun _ : V ↦ g) :=
  isBoundedDualOperator_iff_forall_radius.mpr fun _ _ ↦
    ⟨‖g‖, norm_nonneg g, fun _ _ ↦ le_rfl⟩

/-- Every continuous linear operator `L : V →L[ℝ] StrongDual ℝ V` is a bounded dual operator. -/
theorem isBoundedDualOperator_continuousLinearMap (L : V →L[ℝ] StrongDual ℝ V) :
    IsBoundedDualOperator L :=
  isBoundedDualOperator_iff_forall_radius.mpr fun R hR ↦
    ⟨‖L‖ * R, mul_nonneg (norm_nonneg L) hR, fun u hu ↦
      (L.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg L))⟩

/-- Bounded dual operators are closed under negation. -/
theorem IsBoundedDualOperator.neg {A : V → StrongDual ℝ V} (hA : IsBoundedDualOperator A) :
    IsBoundedDualOperator (-A) := by
  rw [isBoundedDualOperator_iff_forall_radius] at hA ⊢
  intro R hR
  obtain ⟨M, hM₀, hM⟩ := hA R hR
  exact ⟨M, hM₀, fun u hu ↦ by simpa using hM u hu⟩

/-- Bounded dual operators are closed under pointwise addition. -/
theorem IsBoundedDualOperator.add {A B : V → StrongDual ℝ V}
    (hA : IsBoundedDualOperator A) (hB : IsBoundedDualOperator B) :
    IsBoundedDualOperator (A + B) := by
  rw [isBoundedDualOperator_iff_forall_radius] at hA hB ⊢
  intro R hR
  obtain ⟨M₁, hM₁₀, hM₁⟩ := hA R hR
  obtain ⟨M₂, hM₂₀, hM₂⟩ := hB R hR
  refine ⟨M₁ + M₂, add_nonneg hM₁₀ hM₂₀, fun u hu ↦ ?_⟩
  exact (norm_add_le (A u) (B u)).trans (add_le_add (hM₁ u hu) (hM₂ u hu))

/-- Bounded dual operators are closed under pointwise subtraction. -/
theorem IsBoundedDualOperator.sub {A B : V → StrongDual ℝ V}
    (hA : IsBoundedDualOperator A) (hB : IsBoundedDualOperator B) :
    IsBoundedDualOperator (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Bounded dual operators are closed under real scalar multiplication. -/
theorem IsBoundedDualOperator.smul {A : V → StrongDual ℝ V}
    (hA : IsBoundedDualOperator A) (c : ℝ) :
    IsBoundedDualOperator (c • A) := by
  rw [isBoundedDualOperator_iff_forall_radius] at hA ⊢
  intro R hR
  obtain ⟨M, hM₀, hM⟩ := hA R hR
  refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM₀, fun u hu ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM u hu) (abs_nonneg c)

end Bounded

/-! ### Coercive dual-valued operators -/

section Coercive

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A dual-valued operator `A : V → StrongDual ℝ V` is **coercive** if
`A u u / ‖u‖ → +∞` along the cobounded filter on `V`. -/
def IsCoerciveDualOperator (A : V → StrongDual ℝ V) : Prop :=
  Tendsto (fun u : V ↦ A u u / ‖u‖) (cobounded V) atTop

/-- Unfolding identity for `IsCoerciveDualOperator`. -/
theorem isCoerciveDualOperator_def (A : V → StrongDual ℝ V) :
    IsCoerciveDualOperator A = Tendsto (fun u : V ↦ A u u / ‖u‖) (cobounded V) atTop := by
  rfl

@[simp, grind =]
theorem isCoerciveDualOperator_iff {A : V → StrongDual ℝ V} :
    IsCoerciveDualOperator A ↔ Tendsto (fun u : V ↦ A u u / ‖u‖) (cobounded V) atTop := by
  rfl

end Coercive

section CoboundedNorm

variable {V : Type*} [SeminormedAddCommGroup V]

private lemma eventually_cobounded_iff {P : V → Prop} :
    (∀ᶠ u : V in cobounded V, P u) ↔ IsBounded {u : V | ¬ P u} := by
  change {u : V | P u} ∈ cobounded V ↔ IsBounded {u : V | P u}ᶜ
  rw [isBounded_def, compl_compl]

private lemma eventually_norm_ge_cobounded (R : ℝ) : ∀ᶠ u : V in cobounded V, R ≤ ‖u‖ := by
  rw [eventually_cobounded_iff]
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := max R 0)).subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hu.le.trans (le_max_left R 0)

private lemma tendsto_norm_cobounded_atTop_seminorm :
    Tendsto (fun u : V ↦ ‖u‖) (cobounded V) atTop :=
  tendsto_atTop.mpr eventually_norm_ge_cobounded

end CoboundedNorm

section CoerciveCalculus

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Subtracting a fixed continuous linear functional `g : StrongDual ℝ V` preserves coercivity:
`(A u - g) u / ‖u‖ → +∞` along `cobounded V`. -/
theorem IsCoerciveDualOperator.sub_const {A : V → StrongDual ℝ V}
    (hA : IsCoerciveDualOperator A) (g : StrongDual ℝ V) :
    IsCoerciveDualOperator (fun u ↦ A u - g) := by
  rw [isCoerciveDualOperator_iff] at hA ⊢
  have hshift : Tendsto (fun u : V ↦ A u u / ‖u‖ - ‖g‖) (cobounded V) atTop :=
    tendsto_atTop_add_const_right _ (-‖g‖) hA
  refine tendsto_atTop_mono' (cobounded V) ?_ hshift
  filter_upwards [eventually_norm_ge_cobounded (V := V) 1] with u hu
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans_le hu
  rw [FunLike.coe_sub, Pi.sub_apply, sub_div]
  have hg_div : g u / ‖u‖ ≤ ‖g‖ := by
    rw [div_le_iff₀ hu_pos]
    exact (le_abs_self (g u)).trans (Real.norm_eq_abs (g u) ▸ g.le_opNorm u)
  linarith

/-- For a coercive dual operator `A`, there exists a radius `R > 0` outside which `0 < A u u`. -/
theorem IsCoerciveDualOperator.exists_pos_of_norm_ge {A : V → StrongDual ℝ V}
    (hA : IsCoerciveDualOperator A) :
    ∃ R > 0, ∀ u : V, R ≤ ‖u‖ → 0 < A u u := by
  have hev : ∀ᶠ u : V in cobounded V, 1 ≤ A u u / ‖u‖ :=
    tendsto_atTop.mp (isCoerciveDualOperator_iff.mp hA) 1
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (eventually_cobounded_iff.mp hev)
  refine ⟨max R₀ 1 + 1, by positivity, fun u hu ↦ ?_⟩
  have hdiv : 1 ≤ A u u / ‖u‖ := by
    by_contra hnot
    linarith [hR₀ u hnot, le_max_left R₀ 1]
  have hu_pos : 0 < ‖u‖ := by linarith [le_max_right R₀ 1]
  have hle : ‖u‖ ≤ A u u := by rwa [le_div_iff₀ hu_pos, one_mul] at hdiv
  exact hu_pos.trans_le hle

/-- If `A` is coercive and `g : StrongDual ℝ V`, there exists `R > 0` such that `0 < (A u - g) u`
for all `u : V` with `R ≤ ‖u‖`. -/
theorem IsCoerciveDualOperator.exists_sub_const_pos {A : V → StrongDual ℝ V}
    (hA : IsCoerciveDualOperator A) (g : StrongDual ℝ V) :
    ∃ R > 0, ∀ u : V, R ≤ ‖u‖ → 0 < (A u - g) u :=
  (hA.sub_const g).exists_pos_of_norm_ge

/-- Positive scalar multiples of coercive dual operators are coercive. -/
theorem IsCoerciveDualOperator.smul_of_pos {A : V → StrongDual ℝ V}
    (hA : IsCoerciveDualOperator A) {c : ℝ} (hc : 0 < c) :
    IsCoerciveDualOperator (c • A) := by
  rw [isCoerciveDualOperator_iff] at hA ⊢
  have hmul : Tendsto (fun u : V ↦ c * (A u u / ‖u‖)) (cobounded V) atTop :=
    Filter.Tendsto.const_mul_atTop hc hA
  refine hmul.congr fun u ↦ ?_
  simp [mul_div_assoc]

/-- If `A` is coercive and a sequence `u : ℕ → V` satisfies `A (u k) (u k) ≤ C * ‖u k‖` for all `k`,
then `Set.range u` is norm-bounded in `V`. -/
theorem IsCoerciveDualOperator.isBounded_of_eval_le_mul_norm {A : V → StrongDual ℝ V}
    (hA : IsCoerciveDualOperator A) {u : ℕ → V} {C : ℝ}
    (hu : ∀ k : ℕ, A (u k) (u k) ≤ C * ‖u k‖) :
    IsBounded (Set.range u) := by
  have hev : ∀ᶠ v : V in cobounded V, C + 1 ≤ A v v / ‖v‖ :=
    tendsto_atTop.mp (isCoerciveDualOperator_iff.mp hA) (C + 1)
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (eventually_cobounded_iff.mp hev)
  refine isBounded_iff_forall_norm_le.mpr ⟨max R₀ 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_contra! hgt
  have huk_pos : 0 < ‖u k‖ := zero_lt_one.trans_le ((le_max_right R₀ 1).trans hgt.le)
  have hdiv : C + 1 ≤ A (u k) (u k) / ‖u k‖ := by
    by_contra hnot
    exact not_lt_of_ge (hR₀ (u k) hnot) ((le_max_left R₀ 1).trans_lt hgt)
  have hupper : A (u k) (u k) / ‖u k‖ ≤ C := (div_le_iff₀ huk_pos).mpr (hu k)
  linarith

/-- Superlinear power-growth coercivity criterion: if `1 < p`, `0 < c`, and
`c * ‖u‖ ^ p - C ≤ A u u` for every `u : V`, then `A` is coercive. -/
theorem isCoerciveDualOperator_of_rpow_lower_bound {A : V → StrongDual ℝ V} {p c C : ℝ}
    (hp : 1 < p) (hc : 0 < c) (h : ∀ u : V, c * ‖u‖ ^ p - C ≤ A u u) :
    IsCoerciveDualOperator A := by
  rw [isCoerciveDualOperator_iff]
  have hrpow : Tendsto (fun t : ℝ ↦ c * t ^ (p - 1) - |C|) atTop atTop :=
    tendsto_atTop_add_const_right _ (-|C|)
      (Filter.Tendsto.const_mul_atTop hc (tendsto_rpow_atTop (sub_pos.mpr hp)))
  have hcomp : Tendsto (fun u : V ↦ c * ‖u‖ ^ (p - 1) - |C|) (cobounded V) atTop :=
    hrpow.comp tendsto_norm_cobounded_atTop_seminorm
  refine tendsto_atTop_mono' (cobounded V) ?_ hcomp
  filter_upwards [eventually_norm_ge_cobounded (V := V) 1] with u hu
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans_le hu
  have hdiv_le : (c * ‖u‖ ^ p - C) / ‖u‖ ≤ A u u / ‖u‖ :=
    div_le_div_of_nonneg_right (h u) hu_pos.le
  have hrpow_div : ‖u‖ ^ p / ‖u‖ = ‖u‖ ^ (p - 1) := by
    rw [Real.rpow_sub hu_pos, Real.rpow_one]
  have hC_div : C / ‖u‖ ≤ |C| := by
    rw [div_le_iff₀ hu_pos]
    calc
      C ≤ |C| := le_abs_self C
      _ = |C| * 1 := (mul_one |C|).symm
      _ ≤ |C| * ‖u‖ := mul_le_mul_of_nonneg_left hu (abs_nonneg C)
  have hrewrite : (c * ‖u‖ ^ p - C) / ‖u‖ = c * ‖u‖ ^ (p - 1) - C / ‖u‖ := by
    rw [sub_div, mul_div_assoc, hrpow_div]
  linarith

end CoerciveCalculus

/-! ### Brézis-pseudomonotone dual-valued operators -/

section Pseudomonotone

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A dual-valued operator `A : V → StrongDual ℝ V` is **pseudomonotone** in the sense of Brézis
(Roubíček, Definition 2.5) if `A` is bounded and whenever `u k ⇀ u₀` weakly in `V` with
`limsup_{k → ∞} ⟨A(u_k), u_k - u_0⟩ ≤ 0` in `EReal`, one has
`⟨A(u_0), u_0 - v⟩ ≤ liminf_{k → ∞} ⟨A(u_k), u_k - v⟩` in `EReal` for every `v : V`. -/
def IsPseudomonotoneOperator (A : V → StrongDual ℝ V) : Prop :=
  IsBoundedDualOperator A ∧
    ∀ (u : ℕ → V) (u₀ : V),
      Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
      limsup (fun k ↦ ((A (u k) (u k - u₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ v : V,
        ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
          liminf (fun k ↦ ((A (u k) (u k - v) : ℝ) : EReal)) atTop

/-- Unfolding identity for `IsPseudomonotoneOperator`. -/
theorem isPseudomonotoneOperator_def (A : V → StrongDual ℝ V) :
    IsPseudomonotoneOperator A =
      (IsBoundedDualOperator A ∧
        ∀ (u : ℕ → V) (u₀ : V),
          Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
          limsup (fun k ↦ ((A (u k) (u k - u₀) : ℝ) : EReal)) atTop ≤ 0 →
          ∀ v : V,
            ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
              liminf (fun k ↦ ((A (u k) (u k - v) : ℝ) : EReal)) atTop) := by
  rfl

@[simp, grind =]
theorem isPseudomonotoneOperator_iff {A : V → StrongDual ℝ V} :
    IsPseudomonotoneOperator A ↔
      IsBoundedDualOperator A ∧
        ∀ (u : ℕ → V) (u₀ : V),
          Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
          limsup (fun k ↦ ((A (u k) (u k - u₀) : ℝ) : EReal)) atTop ≤ 0 →
          ∀ v : V,
            ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
              liminf (fun k ↦ ((A (u k) (u k - v) : ℝ) : EReal)) atTop := by
  rfl

/-- Every Brézis-pseudomonotone operator is a bounded dual operator. -/
theorem IsPseudomonotoneOperator.isBoundedDualOperator {A : V → StrongDual ℝ V}
    (hA : IsPseudomonotoneOperator A) : IsBoundedDualOperator A :=
  hA.1

private lemma ereal_limsup_le_coe_iff {a : ℕ → ℝ} {c : ℝ} :
    limsup (fun k ↦ (a k : EReal)) atTop ≤ (c : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, a k < c + ε := by
  constructor
  · intro hle ε hε
    have hlt : limsup (fun k ↦ (a k : EReal)) atTop < ((c + ε : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right c hε))
    exact (eventually_lt_of_limsup_lt hlt).mono fun _ hk ↦ EReal.coe_lt_coe_iff.mp hk
  · intro h
    have hall : ∀ ε : ℝ, 0 < ε →
        limsup (fun k ↦ (a k : EReal)) atTop ≤ ((c + ε : ℝ) : EReal) := fun ε hε ↦
      limsup_le_of_le (by isBoundedDefault)
        ((h ε hε).mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le)
    generalize limsup (fun k ↦ (a k : EReal)) atTop = x at hall
    induction x with
    | bot => exact bot_le
    | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top _) (hall 1 zero_lt_one))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hgt
      have hmid := EReal.coe_le_coe_iff.mp (hall ((r - c) / 2) (half_pos (sub_pos.mpr hgt)))
      linarith

private lemma coe_le_ereal_liminf_iff {a : ℕ → ℝ} {c : ℝ} :
    (c : EReal) ≤ liminf (fun k ↦ (a k : EReal)) atTop ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, c - ε < a k := by
  constructor
  · intro hle ε hε
    have hlt : ((c - ε : ℝ) : EReal) < liminf (fun k ↦ (a k : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self c hε)).trans_le hle
    exact (eventually_lt_of_lt_liminf hlt).mono fun _ hk ↦ EReal.coe_lt_coe_iff.mp hk
  · intro h
    have hall : ∀ ε : ℝ, 0 < ε →
        ((c - ε : ℝ) : EReal) ≤ liminf (fun k ↦ (a k : EReal)) atTop := fun ε hε ↦
      le_liminf_of_le (by isBoundedDefault)
        ((h ε hε).mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le)
    generalize liminf (fun k ↦ (a k : EReal)) atTop = x at hall
    induction x with
    | top => exact le_top
    | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe _) (hall 1 zero_lt_one))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hlt
      have hmid := EReal.coe_le_coe_iff.mp (hall ((c - r) / 2) (half_pos (sub_pos.mpr hlt)))
      linarith

/-- Real `ε`-filter characterization of `IsPseudomonotoneOperator`, avoiding extended-real
arithmetic in downstream proofs. -/
theorem isPseudomonotoneOperator_iff_forall_pos {A : V → StrongDual ℝ V} :
    IsPseudomonotoneOperator A ↔
      IsBoundedDualOperator A ∧
        ∀ (u : ℕ → V) (u₀ : V),
          Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, A (u k) (u k - u₀) < ε) →
          ∀ (v : V) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, A u₀ (u₀ - v) - ε < A (u k) (u k - v) := by
  rw [isPseudomonotoneOperator_iff]
  refine and_congr_right' (forall₂_congr fun u u₀ ↦ imp_congr_right fun _ ↦ ?_)
  have h0 : limsup (fun k ↦ ((A (u k) (u k - u₀) : ℝ) : EReal)) atTop ≤ 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, A (u k) (u k - u₀) < ε := by
    simpa [EReal.coe_zero, zero_add] using
      (ereal_limsup_le_coe_iff (a := fun k ↦ A (u k) (u k - u₀)) (c := 0))
  rw [h0]
  exact imp_congr_right fun _ ↦ forall_congr' fun v ↦ coe_le_ereal_liminf_iff

/-- **Demicontinuity of pseudomonotone operators**: if `A` is pseudomonotone and `u k → u₀` in norm
in `V`, then `A (u k) w → A u₀ w` for every `w : V`. -/
theorem IsPseudomonotoneOperator.tendsto_eval_of_tendsto_norm {A : V → StrongDual ℝ V}
    (hA : IsPseudomonotoneOperator A) {u : ℕ → V} {u₀ : V} (hu : Tendsto u atTop (𝓝 u₀))
    (w : V) :
    Tendsto (fun k ↦ A (u k) w) atTop (𝓝 (A u₀ w)) := by
  obtain ⟨hA_bdd, hA_pm⟩ := isPseudomonotoneOperator_iff_forall_pos.mp hA
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)) :=
    ((toWeakSpaceCLM ℝ V).continuous.tendsto u₀).comp hu
  obtain ⟨M, _, hM⟩ :=
    hA_bdd.exists_norm_le_of_isBounded_range hu_weak.isBounded_range_of_toWeakSpace
  have hpair_zero : Tendsto (fun k ↦ A (u k) (u k - u₀)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sub : Tendsto (fun k ↦ M * ‖u k - u₀‖) atTop (𝓝 (M * 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul M
    rw [mul_zero] at hnorm_sub
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm_sub
    rw [sub_zero]
    exact ((A (u k)).le_opNorm (u k - u₀)).trans
      (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
  have hlimsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, A (u k) (u k - u₀) < ε := fun ε hε ↦
    (tendsto_order.mp hpair_zero).2 ε hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hlo := hA_pm u u₀ hu_weak hlimsup (u₀ - w) (ε / 2) hhalf
  have hhi := hA_pm u u₀ hu_weak hlimsup (u₀ + w) (ε / 2) hhalf
  have hpair_lt := (tendsto_order.mp hpair_zero).2 (ε / 2) hhalf
  filter_upwards [hlo, hhi, hpair_lt] with k hk_lo hk_hi hk_lt
  have h1 : u₀ - (u₀ - w) = w := sub_sub_cancel u₀ w
  have h2 : u k - (u₀ - w) = (u k - u₀) + w := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
  have h3 : u₀ - (u₀ + w) = -w := sub_add_cancel_left u₀ w
  have h4 : u k - (u₀ + w) = (u k - u₀) - w := sub_add_eq_sub_sub (u k) u₀ w
  rw [h1, h2, map_add] at hk_lo
  rw [h3, map_neg, h4, map_sub] at hk_hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The zero operator `0 : V → StrongDual ℝ V` is pseudomonotone. -/
theorem isPseudomonotoneOperator_zero : IsPseudomonotoneOperator (0 : V → StrongDual ℝ V) :=
  isPseudomonotoneOperator_iff_forall_pos.mpr
    ⟨isBoundedDualOperator_zero, fun _ _ _ _ _ ε hε ↦ Eventually.of_forall fun _ ↦ by simpa⟩

/-- Every constant functional operator `fun _ ↦ g` (`g : StrongDual ℝ V`) is pseudomonotone. -/
theorem isPseudomonotoneOperator_const (g : StrongDual ℝ V) :
    IsPseudomonotoneOperator (fun _ : V ↦ g) := by
  refine isPseudomonotoneOperator_iff_forall_pos.mpr
    ⟨isBoundedDualOperator_const g, fun u u₀ hu _ v ε hε ↦ ?_⟩
  have hconv : Tendsto (fun k ↦ g (u k - v)) atTop (𝓝 (g (u₀ - v))) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) g
    simpa [map_sub] using heval.sub_const (g v)
  exact (tendsto_order.mp hconv).1 (g (u₀ - v) - ε) (sub_lt_self _ hε)

/-- Nonnegative scalar multiples of pseudomonotone operators are pseudomonotone. -/
theorem IsPseudomonotoneOperator.smul_of_nonneg {A : V → StrongDual ℝ V}
    (hA : IsPseudomonotoneOperator A) {c : ℝ} (hc : 0 ≤ c) :
    IsPseudomonotoneOperator (c • A) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa only [zero_smul] using isPseudomonotoneOperator_zero (V := V)
  · obtain ⟨hA_bdd, hA_pm⟩ := isPseudomonotoneOperator_iff_forall_pos.mp hA
    refine isPseudomonotoneOperator_iff_forall_pos.mpr
      ⟨hA_bdd.smul c, fun u u₀ hu hlim v ε hε ↦ ?_⟩
    have hlimA : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, A (u k) (u k - u₀) < δ := fun δ hδ ↦ by
      filter_upwards [hlim (c * δ) (mul_pos hc_pos hδ)] with k hk
      simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul] at hk
      exact lt_of_mul_lt_mul_left hk hc_pos.le
    filter_upwards [hA_pm u u₀ hu hlimA v (ε / c) (div_pos hε hc_pos)] with k hk
    simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
    have hmul := mul_lt_mul_of_pos_left hk hc_pos
    rwa [mul_sub, mul_div_cancel₀ ε hc_pos.ne'] at hmul

/-- **Sum of pseudomonotone operators**: if `A` and `B` are pseudomonotone on `V`, then `A + B` is
pseudomonotone on `V`. -/
theorem IsPseudomonotoneOperator.add {A B : V → StrongDual ℝ V}
    (hA : IsPseudomonotoneOperator A) (hB : IsPseudomonotoneOperator B) :
    IsPseudomonotoneOperator (A + B) := by
  obtain ⟨hA_bdd, hA_pm⟩ := isPseudomonotoneOperator_iff_forall_pos.mp hA
  obtain ⟨hB_bdd, hB_pm⟩ := isPseudomonotoneOperator_iff_forall_pos.mp hB
  refine isPseudomonotoneOperator_iff_forall_pos.mpr
    ⟨hA_bdd.add hB_bdd, fun u u₀ hu hlim v ε hε ↦ ?_⟩
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop,
      (A + B) (u k) (u k - v) ≤ (A + B) u₀ (u₀ - v) - ε := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun _ hk ↦ not_lt.mp hk
  obtain ⟨φ, hφ, hφ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hu_bdd : IsBounded (Set.range u) := hu.isBounded_range_of_toWeakSpace
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  set R : ℝ := max C 0
  have hR : ∀ k : ℕ, ‖u k‖ ≤ R := fun k ↦
    (hC (u k) (Set.mem_range_self k)).trans (le_max_left C 0)
  obtain ⟨MA, hMA₀, hMA⟩ := hA_bdd.exists_norm_le_of_isBounded_range hu_bdd
  obtain ⟨MB, hMB₀, hMB⟩ := hB_bdd.exists_norm_le_of_isBounded_range hu_bdd
  set KA : ℝ := MA * (R + ‖u₀‖)
  set KB : ℝ := MB * (R + ‖u₀‖)
  have ha_mem : ∀ n : ℕ,
      A (u (φ n)) (u (φ n) - u₀) ∈ Set.Icc (-KA) KA := fun n ↦ by
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    calc
      ‖A (u (φ n)) (u (φ n) - u₀)‖ ≤ ‖A (u (φ n))‖ * ‖u (φ n) - u₀‖ :=
        (A (u (φ n))).le_opNorm _
      _ ≤ MA * (R + ‖u₀‖) := mul_le_mul (hMA (φ n))
        ((norm_sub_le _ _).trans (add_le_add (hR (φ n)) le_rfl)) (norm_nonneg _) hMA₀
  obtain ⟨α, -, ψ, hψ, hα⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hb_mem : ∀ n : ℕ,
      B (u (φ (ψ n))) (u (φ (ψ n)) - u₀) ∈ Set.Icc (-KB) KB := fun n ↦ by
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    calc
      ‖B (u (φ (ψ n))) (u (φ (ψ n)) - u₀)‖ ≤ ‖B (u (φ (ψ n)))‖ * ‖u (φ (ψ n)) - u₀‖ :=
        (B (u (φ (ψ n)))).le_opNorm _
      _ ≤ MB * (R + ‖u₀‖) := mul_le_mul (hMB (φ (ψ n)))
        ((norm_sub_le _ _).trans (add_le_add (hR (φ (ψ n))) le_rfl)) (norm_nonneg _) hMB₀
  obtain ⟨β, -, χ, hχ, hβ⟩ := isCompact_Icc.tendsto_subseq hb_mem
  let σ : ℕ → ℕ := fun m ↦ φ (ψ (χ m))
  have hσ : StrictMono σ := hφ.comp (hψ.comp hχ)
  let w : ℕ → V := fun m ↦ u (σ m)
  have hw_weak : Tendsto (fun m ↦ toWeakSpace ℝ V (w m)) atTop (𝓝 (toWeakSpace ℝ V u₀)) :=
    hu.comp hσ.tendsto_atTop
  have hwA : Tendsto (fun m ↦ A (w m) (w m - u₀)) atTop (𝓝 α) := hα.comp hχ.tendsto_atTop
  have hwB : Tendsto (fun m ↦ B (w m) (w m - u₀)) atTop (𝓝 β) := hβ
  have hsum_le : α + β ≤ 0 := by
    by_contra! hpos
    have hev₁ := (tendsto_order.mp (hwA.add hwB)).1 ((α + β) / 2) (half_lt_self hpos)
    have hev₂ := hσ.tendsto_atTop.eventually (hlim ((α + β) / 2) (half_pos hpos))
    obtain ⟨m, hm₁, hm₂⟩ := (hev₁.and hev₂).exists
    simp only [Pi.add_apply, FunLike.coe_add] at hm₁ hm₂
    linarith
  have hα_nonpos_of_β : β ≤ 0 → α ≤ 0 := fun hβ₀ ↦ by
    have hlimB : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, B (w m) (w m - u₀) < δ := fun δ hδ ↦
      (tendsto_order.mp hwB).2 δ (hβ₀.trans_lt hδ)
    have hβ_nonneg : 0 ≤ β := by
      by_contra! hβ_neg
      have hev₁ := hB_pm w u₀ hw_weak hlimB u₀ (-β / 2) (by linarith)
      have hev₂ := (tendsto_order.mp hwB).2 (β / 2) (by linarith)
      obtain ⟨m, hm₁, hm₂⟩ := (hev₁.and hev₂).exists
      rw [sub_self, map_zero, zero_sub, neg_div, neg_neg] at hm₁
      linarith
    linarith
  have hβ_nonpos_of_α : α ≤ 0 → β ≤ 0 := fun hα₀ ↦ by
    have hlimA : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, A (w m) (w m - u₀) < δ := fun δ hδ ↦
      (tendsto_order.mp hwA).2 δ (hα₀.trans_lt hδ)
    have hα_nonneg : 0 ≤ α := by
      by_contra! hα_neg
      have hev₁ := hA_pm w u₀ hw_weak hlimA u₀ (-α / 2) (by linarith)
      have hev₂ := (tendsto_order.mp hwA).2 (α / 2) (by linarith)
      obtain ⟨m, hm₁, hm₂⟩ := (hev₁.and hev₂).exists
      rw [sub_self, map_zero, zero_sub, neg_div, neg_neg] at hm₁
      linarith
    linarith
  have hαβ : α ≤ 0 ∧ β ≤ 0 := by
    by_cases hα₀ : α ≤ 0
    · exact ⟨hα₀, hβ_nonpos_of_α hα₀⟩
    · have hβ₀ : β ≤ 0 := by linarith
      exact ⟨hα_nonpos_of_β hβ₀, hβ₀⟩
  have hevA := hA_pm w u₀ hw_weak
    (fun δ hδ ↦ (tendsto_order.mp hwA).2 δ (hαβ.1.trans_lt hδ)) v (ε / 2) (half_pos hε)
  have hevB := hB_pm w u₀ hw_weak
    (fun δ hδ ↦ (tendsto_order.mp hwB).2 δ (hαβ.2.trans_lt hδ)) v (ε / 2) (half_pos hε)
  obtain ⟨m, hmA, hmB⟩ := (hevA.and hevB).exists
  have hbad := hφ_le (ψ (χ m))
  simp only [Pi.add_apply, FunLike.coe_add] at hbad
  change A (u (φ (ψ (χ m)))) (u (φ (ψ (χ m))) - v) > _ at hmA
  change B (u (φ (ψ (χ m)))) (u (φ (ψ (χ m))) - v) > _ at hmB
  linarith

/-- **Minty's monotonicity–hemicontinuity criterion**: if `A` is bounded, monotone
(`0 ≤ (A u - A v) (u - v)`), and radially hemicontinuous (`Continuous fun t : ℝ ↦ A (u + t • v) w`),
then `A` is Brézis-pseudomonotone. -/
theorem isPseudomonotoneOperator_of_monotone_of_hemicontinuous {A : V → StrongDual ℝ V}
    (hA_bdd : IsBoundedDualOperator A)
    (hmono : ∀ u v : V, 0 ≤ (A u - A v) (u - v))
    (hhemi : ∀ u v w : V, Continuous fun t : ℝ ↦ A (u + t • v) w) :
    IsPseudomonotoneOperator A := by
  refine isPseudomonotoneOperator_iff_forall_pos.mpr ⟨hA_bdd, fun u u₀ hu hlim v ε hε ↦ ?_⟩
  have hpair_zero : Tendsto (fun k ↦ A (u k) (u k - u₀)) atTop (𝓝 0) := by
    have hlo_conv : Tendsto (fun k ↦ A u₀ (u k - u₀)) atTop (𝓝 0) := by
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (A u₀)
      simpa [map_sub, sub_self] using heval.sub_const (A u₀ u₀)
    refine tendsto_order.mpr ⟨fun c hc ↦ ?_, hlim⟩
    filter_upwards [(tendsto_order.mp hlo_conv).1 c hc] with k hk
    have hm := hmono (u k) u₀
    rw [FunLike.coe_sub, Pi.sub_apply] at hm
    linarith
  set y : V := u₀ - v
  have hstep : ∀ t : ℝ, 0 < t → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in atTop, A (u₀ - t • y) y - δ < A (u k) y := by
    intro t ht δ hδ
    set z : V := u₀ - t • y
    have hz_conv : Tendsto (fun k ↦ A z (u k - u₀)) atTop (𝓝 0) := by
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (A z)
      simpa [map_sub, sub_self] using heval.sub_const (A z u₀)
    have htd : 0 < t * δ / 2 := div_pos (mul_pos ht hδ) zero_lt_two
    filter_upwards [(tendsto_order.mp hz_conv).1 (-(t * δ / 2)) (neg_neg_of_pos htd),
      (tendsto_order.mp hpair_zero).2 (t * δ / 2) htd] with k hzk hpk
    have hm := hmono (u k) z
    have hdiff : u k - z = (u k - u₀) + t • y := by
      dsimp only [z]
      rw [sub_sub_eq_add_sub, add_sub_right_comm]
    rw [hdiff, FunLike.coe_sub, Pi.sub_apply, map_add, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at hm
    have hmul : t * (A z y - δ) < t * A (u k) y := by linarith
    exact lt_of_mul_lt_mul_left hmul ht.le
  have hcont_y : Continuous (fun s : ℝ ↦ A (u₀ - s • y) y) := by
    simpa [sub_eq_add_neg, neg_smul] using hhemi u₀ (-y) y
  have hev_s : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), A u₀ y - ε / 3 < A (u₀ - s • y) y := by
    have h0 : Tendsto (fun s : ℝ ↦ A (u₀ - s • y) y) (𝓝 0) (𝓝 (A u₀ y)) := by
      simpa using hcont_y.tendsto 0
    exact (tendsto_order.mp h0).1 (A u₀ y - ε / 3) (by linarith)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev_s
  set t₀ : ℝ := r / 2
  have ht₀_pos : 0 < t₀ := half_pos hr_pos
  have ht₀_val : A u₀ y - ε / 3 < A (u₀ - t₀ • y) y := by
    apply hr_ball
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact half_lt_self hr_pos
  filter_upwards [hstep t₀ ht₀_pos (ε / 3) (by linarith),
    (tendsto_order.mp hpair_zero).1 (-(ε / 3)) (by linarith)] with k hk₁ hk₂
  have hsplit : u k - v = (u k - u₀) + y := by simp [y]
  rw [hsplit, map_add]
  linarith

end Pseudomonotone

/-! ### Concrete scalar benchmark witnesses and counterexamples on `ℝ` -/

section RealBenchmarks

/-- Scalar multiplication `ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] StrongDual ℝ ℝ` is a bounded dual
operator. -/
theorem isBoundedDualOperator_mul_real :
    IsBoundedDualOperator (ContinuousLinearMap.mul ℝ ℝ) :=
  isBoundedDualOperator_continuousLinearMap (ContinuousLinearMap.mul ℝ ℝ)

/-- Scalar multiplication `ContinuousLinearMap.mul ℝ ℝ` is coercive on `ℝ`. -/
theorem isCoerciveDualOperator_mul_real :
    IsCoerciveDualOperator (ContinuousLinearMap.mul ℝ ℝ) := by
  refine isCoerciveDualOperator_of_rpow_lower_bound (p := 2) (c := 1) (C := 0)
    one_lt_two zero_lt_one fun x ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, one_mul, sub_zero,
    ContinuousLinearMap.mul_apply']
  exact le_of_eq (sq x)

/-- Scalar multiplication `ContinuousLinearMap.mul ℝ ℝ` is Brézis-pseudomonotone on `ℝ`. -/
theorem isPseudomonotoneOperator_mul_real :
    IsPseudomonotoneOperator (ContinuousLinearMap.mul ℝ ℝ) := by
  refine isPseudomonotoneOperator_of_monotone_of_hemicontinuous
    isBoundedDualOperator_mul_real (fun u v ↦ ?_) (fun u v w ↦ ?_)
  · simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.mul_apply']
    have hsq : (u - v) * (u - v) = u * (u - v) - v * (u - v) := sub_mul u v (u - v)
    rw [← hsq]
    exact mul_self_nonneg (u - v)
  · simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
    fun_prop

/-- The zero dual operator `0 : ℝ → StrongDual ℝ ℝ` is not coercive on `ℝ`. -/
theorem not_isCoerciveDualOperator_zero_real :
    ¬ IsCoerciveDualOperator (0 : ℝ → StrongDual ℝ ℝ) := by
  intro hcoerc
  obtain ⟨R, hR, hpos⟩ := hcoerc.exists_pos_of_norm_ge
  have hnorm : R ≤ ‖R‖ := by rw [Real.norm_eq_abs, abs_of_pos hR]
  have h0 := hpos R hnorm
  simp at h0

/-- The negative multiplication operator `-(ContinuousLinearMap.mul ℝ ℝ : ℝ → StrongDual ℝ ℝ)` is
not coercive on `ℝ`. -/
theorem not_isCoerciveDualOperator_neg_mul_real :
    ¬ IsCoerciveDualOperator (-(ContinuousLinearMap.mul ℝ ℝ : ℝ → StrongDual ℝ ℝ)) := by
  intro hcoerc
  obtain ⟨R, hR, hpos⟩ := hcoerc.exists_pos_of_norm_ge
  have hnorm : R ≤ ‖R‖ := by rw [Real.norm_eq_abs, abs_of_pos hR]
  have hneg := hpos R hnorm
  simp only [Pi.neg_apply, FunLike.coe_neg, ContinuousLinearMap.mul_apply'] at hneg
  nlinarith [mul_pos hR hR]

/-- On one-dimensional `ℝ`, where weak convergence coincides with norm convergence, the negative
multiplication operator `-(ContinuousLinearMap.mul ℝ ℝ : ℝ → StrongDual ℝ ℝ)` is pseudomonotone. -/
theorem isPseudomonotoneOperator_neg_mul_real :
    IsPseudomonotoneOperator (-(ContinuousLinearMap.mul ℝ ℝ : ℝ → StrongDual ℝ ℝ)) := by
  refine isPseudomonotoneOperator_iff_forall_pos.mpr
    ⟨isBoundedDualOperator_mul_real.neg, fun u u₀ hu _ v ε hε ↦ ?_⟩
  have hu_real : Tendsto u atTop (𝓝 u₀) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (ContinuousLinearMap.id ℝ ℝ)
  have hconv : Tendsto (fun k ↦ -(u k * (u k - v))) atTop (𝓝 (-(u₀ * (u₀ - v)))) :=
    (hu_real.mul (hu_real.sub_const v)).neg
  filter_upwards [(tendsto_order.mp hconv).1 (-(u₀ * (u₀ - v)) - ε)
    (sub_lt_self _ hε)] with k hk
  simpa using hk

/-- Jump-perturbed coercive scalar operator `x ↦ (x + sign₊(x)) • id` on `ℝ`, which is bounded and
coercive on `ℝ` (`⟨J x, x⟩ ≥ |x|^2`) yet fails demicontinuity and pseudomonotonicity at `0`. -/
noncomputable def scalarJumpOperator (x : ℝ) : StrongDual ℝ ℝ :=
  (x + if 0 < x then 1 else -1) • ContinuousLinearMap.id ℝ ℝ

/-- Unfolding identity for `scalarJumpOperator`. -/
theorem scalarJumpOperator_def (x : ℝ) :
    scalarJumpOperator x = (x + if 0 < x then 1 else -1) • ContinuousLinearMap.id ℝ ℝ := by
  rfl

@[simp, grind =]
theorem scalarJumpOperator_apply (x y : ℝ) :
    scalarJumpOperator x y = (x + if 0 < x then 1 else -1) * y := by
  simp [scalarJumpOperator]

/-- `scalarJumpOperator` is a bounded dual operator on `ℝ`. -/
theorem isBoundedDualOperator_scalarJumpOperator :
    IsBoundedDualOperator scalarJumpOperator := by
  refine isBoundedDualOperator_iff_forall_radius.mpr fun R hR ↦
    ⟨R + 1, by positivity, fun x hx ↦ ?_⟩
  rw [scalarJumpOperator_def, norm_smul, Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at hx
  have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hcoeff : |x + if 0 < x then (1 : ℝ) else -1| ≤ R + 1 := by
    refine (abs_add_le x _).trans ?_
    have hsign : |if 0 < x then (1 : ℝ) else -1| ≤ 1 := by
      split_ifs <;> norm_num
    linarith
  calc
    |x + if 0 < x then (1 : ℝ) else -1| * ‖ContinuousLinearMap.id ℝ ℝ‖
      ≤ (R + 1) * 1 := mul_le_mul hcoeff hid (norm_nonneg _) (by positivity)
    _ = R + 1 := mul_one _

/-- `scalarJumpOperator` is coercive on `ℝ` (`x ^ 2 ≤ scalarJumpOperator x x` for all `x : ℝ`). -/
theorem isCoerciveDualOperator_scalarJumpOperator :
    IsCoerciveDualOperator scalarJumpOperator := by
  refine isCoerciveDualOperator_of_rpow_lower_bound (p := 2) (c := 1) (C := 0)
    one_lt_two zero_lt_one fun x ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, one_mul, sub_zero, scalarJumpOperator_apply,
    add_mul]
  have hsq : x ^ 2 = x * x := sq x
  split_ifs with hx
  · linarith
  · linarith

/-- `scalarJumpOperator` is not Brézis-pseudomonotone on `ℝ` because `u_k = 1 / (k + 1) → 0` in norm
while `scalarJumpOperator (u_k) 1 → 1 ≠ -1 = scalarJumpOperator 0 1`. -/
theorem not_isPseudomonotoneOperator_scalarJumpOperator :
    ¬ IsPseudomonotoneOperator scalarJumpOperator := by
  intro hpseudo
  have hu : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heval := hpseudo.tendsto_eval_of_tendsto_norm hu 1
  have hlim_one : Tendsto (fun k : ℕ ↦ scalarJumpOperator (1 / ((k : ℝ) + 1)) 1)
      atTop (𝓝 1) := by
    have hadd : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + 1) atTop (𝓝 (0 + 1)) :=
      hu.add_const (1 : ℝ)
    rw [zero_add] at hadd
    refine hadd.congr fun k ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [scalarJumpOperator_apply, mul_one]
    split_ifs
    rfl
  have heq : scalarJumpOperator 0 1 = 1 := tendsto_nhds_unique heval hlim_one
  rw [scalarJumpOperator_apply] at heq
  split_ifs at heq with h0
  · exact lt_irrefl 0 h0
  · norm_num at heq

end RealBenchmarks

end NormedSpace
