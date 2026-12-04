module

public import PaperLib.Topology.UniformSpace.InducedTopology
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Iterated Entourage Powers, Bases, Uniform Character, and Uniform Premetrics

This module develops $n$-fold relational composition powers $U^n$ of entourages, real-valued
premetrics and quasi-pseudometrics with their duals, forward balls, and $\varepsilon$-level
entourages $[d]_{<\varepsilon}$ and $[d]_{\le\varepsilon}$, pre-uniformity bases, bases and subbases
of quasi-uniformities, the uniform character $\chi(\mathcal{U})$ with its attainment and
countable-base characterizations, and $\mathcal{U}$-uniform premetrics with open forward balls in
induced topologies.

## Main declarations

- `QuasiUniformity.entouragePow`: $n$-fold relational composition powers $U^n$ of relations on $X$.
- `QuasiUniformity.IsPremetric`, `QuasiUniformity.IsQuasiPseudometric`,
  `QuasiUniformity.dualPremetric`, `QuasiUniformity.forwardOpenBall`,
  `QuasiUniformity.forwardClosedBall`, `QuasiUniformity.forwardSetBall`,
  `QuasiUniformity.HasOpenBalls`, `QuasiUniformity.premetricLtEntourage`,
  `QuasiUniformity.premetricLeEntourage`: premetrics, quasi-pseudometrics, dual functions, forward
  balls, and strict and closed $\varepsilon$-entourage relations.
- `QuasiUniformity.IsPreUniformityBase`, `QuasiUniformity.preUniformityOfBase`,
  `QuasiUniformity.IsQuasiUniformityBase`, `QuasiUniformity.finiteInterFamily`,
  `QuasiUniformity.IsQuasiUniformitySubbase`,
  `QuasiUniformity.existsUnique_quasiUniformity_of_base`: filter bases, generated pre-uniformities,
  bases and subbases of quasi-uniformities, and unique quasi-uniformity generation.
- `QuasiUniformity.uniformCharacter`,
  `QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter`,
  `QuasiUniformity.uniformCharacter_le_iff`, `QuasiUniformity.le_uniformCharacter_iff`,
  `QuasiUniformity.uniformCharacter_le_aleph0_iff_exists_countable_base`: uniform character
  $\chi(\mathcal{U})$, attainment of minimum base cardinality, and countable-base equivalence.
- `QuasiUniformity.IsQuasiUniformPremetric`,
  `QuasiUniformity.IsQuasiUniformPremetric.hasOpenBalls_inducedTopology`: $\mathcal{U}$-uniform
  premetrics and openness of forward balls of $\mathcal{U}$-uniform quasi-pseudometrics.
-/

@[expose] public section

namespace QuasiUniformity

section EntouragePowersAndPremetrics

variable {X : Type*}

/-- The $n$-fold relational composition power $U^n$ of $U \subseteq X \times X$, defined
recursively by $U^0 = \Delta_X$ and $U^{n+1} = U^n \circ U$. -/
def entouragePow (U : Set (X × X)) : ℕ → Set (X × X)
  | 0 => Set.diagonal X
  | n + 1 => entourageComp (entouragePow U n) U

/-- Definitional unfolding of `entouragePow`. -/
lemma entouragePow_def (U : Set (X × X)) (n : ℕ) :
    entouragePow U n =
      match n with
      | 0 => Set.diagonal X
      | k + 1 => entourageComp (entouragePow U k) U := by cases n <;> rfl

/-- The zeroth relational power $U^0$ is the diagonal $\Delta_X$. -/
@[simp, grind =]
lemma entouragePow_zero (U : Set (X × X)) : entouragePow U 0 = Set.diagonal X := rfl

/-- Right recursion $U^{n+1} = U^n \circ U$ for relational composition powers. -/
lemma entouragePow_succ (U : Set (X × X)) (n : ℕ) :
    entouragePow U (n + 1) = entourageComp (entouragePow U n) U := rfl

/-- For every relation $U \subseteq X \times X$, $U^1 = U$. -/
@[simp, grind =]
lemma entouragePow_one (U : Set (X × X)) : entouragePow U 1 = U := entourageComp_diagonal_left U

/-- Relational powers satisfy $U^{m+n} = U^m \circ U^n$ for all $m, n \in \mathbb{N}$. -/
theorem entouragePow_add (U : Set (X × X)) (m n : ℕ) :
    entouragePow U (m + n) = entourageComp (entouragePow U m) (entouragePow U n) := by
  induction n with
  | zero => rw [Nat.add_zero, entouragePow_zero, entourageComp_diagonal_right]
  | succ n ih => rw [Nat.add_succ, entouragePow_succ, entouragePow_succ, ih, entourageComp_assoc]

/-- Left recursion $U^{n+1} = U \circ U^n$ for relational composition powers. -/
lemma entouragePow_succ_left (U : Set (X × X)) (n : ℕ) :
    entouragePow U (n + 1) = entourageComp U (entouragePow U n) := by
  rw [Nat.add_comm n 1, entouragePow_add, entouragePow_one]

/-- Every relational power $U^n$ of an entourage $U$ on $X$ is an entourage on $X$. -/
theorem isEntourage_entouragePow {U : Set (X × X)} (hU : IsEntourage U) (n : ℕ) :
    IsEntourage (entouragePow U n) := by
  induction n with
  | zero => exact isEntourage_diagonal
  | succ _ ih => exact isEntourage_entourageComp ih hU

/-- Relational inversion commutes with relational powers: $(U^n)^{-1} = (U^{-1})^n$. -/
@[simp, grind =]
theorem entourageSymm_entouragePow (U : Set (X × X)) (n : ℕ) :
    entourageSymm (entouragePow U n) = entouragePow (entourageSymm U) n := by
  induction n with
  | zero => exact entourageSymm_diagonal
  | succ _ ih => rw [entouragePow_succ, entourageSymm_entourageComp, ih, ← entouragePow_succ_left]

/-- Monotonicity of `entouragePow` in the exponent when $V$ is an entourage: $m \le n \implies
V^m \subseteq V^n$. -/
theorem entouragePow_mono_exp {V : Set (X × X)} (hV : IsEntourage V) {m n : ℕ} (hmn : m ≤ n) :
    entouragePow V m ⊆ entouragePow V n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [entouragePow_add]
  exact subset_entourageComp_left (isEntourage_entouragePow hV k)

/-- Monotonicity of `entouragePow` in the base relation: $V \subseteq W \implies V^n \subseteq
W^n$. -/
theorem entouragePow_mono_base {V W : Set (X × X)} (hVW : V ⊆ W) (n : ℕ) :
    entouragePow V n ⊆ entouragePow W n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ _ ih => exact entourageComp_mono ih hVW

/-- Every positive power $E^k$ ($k \ge 1$) of an idempotent relation $E \circ E = E$ equals $E$. -/
theorem entouragePow_eq_of_idempotent {E : Set (X × X)} (hcomp : entourageComp E E = E) {k : ℕ}
    (hk : 1 ≤ k) : entouragePow E k = E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact entouragePow_one E
  | succ m ih => rw [Nat.add_succ, entouragePow_succ, ih (Nat.le_add_right 1 m), hcomp]

/-- A real-valued binary function $d : X \to X \to \mathbb{R}$ is a *premetric* on $X$ if
$0 \le d(x, y)$ for all $x, y \in X$ and $d(x, x) = 0$ for every $x \in X$. -/
def IsPremetric (d : X → X → ℝ) : Prop := (∀ x y, 0 ≤ d x y) ∧ ∀ x, d x x = 0

/-- Definitional characterization of `IsPremetric`. -/
@[grind =]
lemma isPremetric_iff {d : X → X → ℝ} :
    IsPremetric d ↔ (∀ x y, 0 ≤ d x y) ∧ ∀ x, d x x = 0 := Iff.rfl

/-- Nonnegativity $0 \le d(x, y)$ of a premetric. -/
lemma IsPremetric.nonneg {d : X → X → ℝ} (hd : IsPremetric d) (x y : X) : 0 ≤ d x y := hd.1 x y

/-- Vanishing on the diagonal $d(x, x) = 0$ for a premetric. -/
lemma IsPremetric.self {d : X → X → ℝ} (hd : IsPremetric d) (x : X) : d x x = 0 := hd.2 x

variable (X) in
/-- On any pseudometric space $X$, `dist` is a premetric. -/
theorem isPremetric_dist [PseudoMetricSpace X] : IsPremetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, dist_self⟩

/-- A real-valued binary function $d : X \to X \to \mathbb{R}$ is a *quasi-pseudometric* on $X$ if
it is a premetric satisfying the oriented triangle inequality $d(x, z) \le d(x, y) + d(y, z)$. -/
def IsQuasiPseudometric (d : X → X → ℝ) : Prop :=
  IsPremetric d ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- Definitional characterization of `IsQuasiPseudometric`. -/
@[grind =]
lemma isQuasiPseudometric_iff {d : X → X → ℝ} :
    IsQuasiPseudometric d ↔ IsPremetric d ∧ ∀ x y z, d x z ≤ d x y + d y z := Iff.rfl

/-- Every quasi-pseudometric is a premetric. -/
lemma IsQuasiPseudometric.isPremetric {d : X → X → ℝ} (hd : IsQuasiPseudometric d) :
    IsPremetric d := hd.1

/-- Oriented triangle inequality $d(x, z) \le d(x, y) + d(y, z)$ for a quasi-pseudometric. -/
lemma IsQuasiPseudometric.triangle {d : X → X → ℝ} (hd : IsQuasiPseudometric d) (x y z : X) :
    d x z ≤ d x y + d y z := hd.2 x y z

variable (X) in
/-- On any pseudometric space $X$, `dist` is a quasi-pseudometric. -/
theorem isQuasiPseudometric_dist [PseudoMetricSpace X] : IsQuasiPseudometric (dist : X → X → ℝ) :=
  ⟨isPremetric_dist X, dist_triangle⟩

/-- The *dual* (conjugate) binary function $d^*(x, y) = d(y, x)$ of $d : X \to X \to \mathbb{R}$. -/
def dualPremetric (d : X → X → ℝ) (x y : X) : ℝ := d y x

/-- Pointwise evaluation of `dualPremetric`: $d^*(x, y) = d(y, x)$. -/
@[simp, grind =]
lemma dualPremetric_apply (d : X → X → ℝ) (x y : X) : dualPremetric d x y = d y x := rfl

/-- Taking `dualPremetric` twice is an involution: $(d^*)^* = d$. -/
@[simp, grind =]
lemma dualPremetric_dualPremetric (d : X → X → ℝ) : dualPremetric (dualPremetric d) = d := rfl

/-- The dual function $d^*$ is a premetric on $X$ if and only if $d$ is a premetric on $X$. -/
theorem isPremetric_dualPremetric_iff {d : X → X → ℝ} :
    IsPremetric (dualPremetric d) ↔ IsPremetric d :=
  ⟨fun hd ↦ ⟨fun x y ↦ hd.nonneg y x, hd.self⟩, fun hd ↦ ⟨fun x y ↦ hd.nonneg y x, hd.self⟩⟩

/-- The dual function $d^*$ is a quasi-pseudometric if and only if $d$ is a quasi-pseudometric. -/
theorem isQuasiPseudometric_dualPremetric_iff {d : X → X → ℝ} :
    IsQuasiPseudometric (dualPremetric d) ↔ IsQuasiPseudometric d := by
  refine ⟨fun hd ↦ ⟨isPremetric_dualPremetric_iff.mp hd.isPremetric, fun x y z ↦ ?_⟩,
    fun hd ↦ ⟨isPremetric_dualPremetric_iff.mpr hd.isPremetric, fun x y z ↦ ?_⟩⟩ <;>
    simpa [add_comm] using hd.triangle z y x

/-- The *forward open ball* $B^+_d(x, \varepsilon) = \{y \in X \mid d(x, y) < \varepsilon\}$. -/
def forwardOpenBall (d : X → X → ℝ) (x : X) (ε : ℝ) : Set X := {y : X | d x y < ε}

/-- Definitional unfolding of `forwardOpenBall`. -/
lemma forwardOpenBall_def (d : X → X → ℝ) (x : X) (ε : ℝ) :
    forwardOpenBall d x ε = {y : X | d x y < ε} := rfl

/-- Membership in `forwardOpenBall d x ε`: $y \in B^+_d(x, \varepsilon) \iff d(x, y) <
\varepsilon$. -/
@[simp, grind =]
lemma mem_forwardOpenBall {d : X → X → ℝ} {x y : X} {ε : ℝ} :
    y ∈ forwardOpenBall d x ε ↔ d x y < ε := Iff.rfl

/-- On any pseudometric space $X$, `forwardOpenBall` for `dist` coincides with `Metric.ball`. -/
@[simp, grind =]
theorem forwardOpenBall_dist [PseudoMetricSpace X] (x : X) (ε : ℝ) :
    forwardOpenBall (dist : X → X → ℝ) x ε = Metric.ball x ε := by
  ext y; simp [Metric.mem_ball, dist_comm]

/-- The *forward closed ball* $\overline{B}^+_d(x, \varepsilon) = \{y \in X \mid d(x, y) \le
\varepsilon\}$. -/
def forwardClosedBall (d : X → X → ℝ) (x : X) (ε : ℝ) : Set X := {y : X | d x y ≤ ε}

/-- Definitional unfolding of `forwardClosedBall`. -/
lemma forwardClosedBall_def (d : X → X → ℝ) (x : X) (ε : ℝ) :
    forwardClosedBall d x ε = {y : X | d x y ≤ ε} := rfl

/-- Membership in `forwardClosedBall d x ε`: $y \in \overline{B}^+_d(x, \varepsilon) \iff
d(x, y) \le \varepsilon$. -/
@[simp, grind =]
lemma mem_forwardClosedBall {d : X → X → ℝ} {x y : X} {ε : ℝ} :
    y ∈ forwardClosedBall d x ε ↔ d x y ≤ ε := Iff.rfl

/-- On any pseudometric space $X$, `forwardClosedBall` for `dist` coincides with
`Metric.closedBall`. -/
@[simp, grind =]
theorem forwardClosedBall_dist [PseudoMetricSpace X] (x : X) (ε : ℝ) :
    forwardClosedBall (dist : X → X → ℝ) x ε = Metric.closedBall x ε := by
  ext y; simp [Metric.mem_closedBall, dist_comm]

/-- The *forward set neighborhood* $B_d(A; \varepsilon) = \bigcup_{a \in A} B^+_d(a,
\varepsilon)$. -/
def forwardSetBall (d : X → X → ℝ) (A : Set X) (ε : ℝ) : Set X := ⋃ a ∈ A, forwardOpenBall d a ε

/-- Definitional unfolding of `forwardSetBall`. -/
lemma forwardSetBall_def (d : X → X → ℝ) (A : Set X) (ε : ℝ) :
    forwardSetBall d A ε = ⋃ a ∈ A, forwardOpenBall d a ε := rfl

/-- Membership in `forwardSetBall d A ε`: $y \in B_d(A; \varepsilon) \iff \exists a \in A,\
d(a, y) < \varepsilon$. -/
@[grind =]
lemma mem_forwardSetBall {d : X → X → ℝ} {A : Set X} {ε : ℝ} {y : X} :
    y ∈ forwardSetBall d A ε ↔ ∃ a ∈ A, d a y < ε := by simp [forwardSetBall]

/-- On a topological space $X$, $d : X \to X \to \mathbb{R}$ *has open forward balls* if
$B^+_d(x, \varepsilon)$ is open in $X$ for all $x \in X$ and $\varepsilon > 0$. -/
def HasOpenBalls [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → IsOpen (forwardOpenBall d x ε)

/-- Definitional characterization of `HasOpenBalls`. -/
@[grind =]
lemma hasOpenBalls_iff [TopologicalSpace X] {d : X → X → ℝ} :
    HasOpenBalls d ↔ ∀ x : X, ∀ ε : ℝ, 0 < ε → IsOpen (forwardOpenBall d x ε) := Iff.rfl

/-- The strict $\varepsilon$-entourage relation $[d]_{<\varepsilon} = \{(x, y) \in X \times X \mid
d(x, y) < \varepsilon\}$. -/
def premetricLtEntourage (d : X → X → ℝ) (ε : ℝ) : Set (X × X) := {p : X × X | d p.1 p.2 < ε}

/-- Definitional unfolding of `premetricLtEntourage`. -/
lemma premetricLtEntourage_def (d : X → X → ℝ) (ε : ℝ) :
    premetricLtEntourage d ε = {p : X × X | d p.1 p.2 < ε} := rfl

/-- Membership in `premetricLtEntourage d ε`: $(x, y) \in [d]_{<\varepsilon} \iff
d(x, y) < \varepsilon$. -/
@[simp, grind =]
lemma mem_premetricLtEntourage {d : X → X → ℝ} {ε : ℝ} {p : X × X} :
    p ∈ premetricLtEntourage d ε ↔ d p.1 p.2 < ε := Iff.rfl

/-- The closed $\varepsilon$-entourage relation $[d]_{\le\varepsilon} = \{(x, y) \in X \times X
\mid d(x, y) \le \varepsilon\}$. -/
def premetricLeEntourage (d : X → X → ℝ) (ε : ℝ) : Set (X × X) := {p : X × X | d p.1 p.2 ≤ ε}

/-- Definitional unfolding of `premetricLeEntourage`. -/
lemma premetricLeEntourage_def (d : X → X → ℝ) (ε : ℝ) :
    premetricLeEntourage d ε = {p : X × X | d p.1 p.2 ≤ ε} := rfl

/-- Membership in `premetricLeEntourage d ε`: $(x, y) \in [d]_{\le\varepsilon} \iff
d(x, y) \le \varepsilon$. -/
@[simp, grind =]
lemma mem_premetricLeEntourage {d : X → X → ℝ} {ε : ℝ} {p : X × X} :
    p ∈ premetricLeEntourage d ε ↔ d p.1 p.2 ≤ ε := Iff.rfl

/-- For a premetric $d$ and $\varepsilon > 0$, $[d]_{<\varepsilon}$ is an entourage on $X$. -/
theorem isEntourage_premetricLtEntourage {d : X → X → ℝ} (hd : IsPremetric d) {ε : ℝ}
    (hε : 0 < ε) : IsEntourage (premetricLtEntourage d ε) :=
  isEntourage_of_forall_refl fun x ↦ by simpa [hd.self x] using hε

/-- For a premetric $d$ and $\varepsilon \ge 0$, $[d]_{\le\varepsilon}$ is an entourage on $X$. -/
theorem isEntourage_premetricLeEntourage {d : X → X → ℝ} (hd : IsPremetric d) {ε : ℝ}
    (hε : 0 ≤ ε) : IsEntourage (premetricLeEntourage d ε) :=
  isEntourage_of_forall_refl fun x ↦ by simpa [hd.self x] using hε

/-- Point ball identity $B(x; [d]_{<\varepsilon}) = B^+_d(x, \varepsilon)$. -/
@[simp, grind =]
theorem entouragePointBall_premetricLtEntourage (d : X → X → ℝ) (ε : ℝ) (x : X) :
    entouragePointBall (premetricLtEntourage d ε) x = forwardOpenBall d x ε := by
  ext y; simp only [mem_entouragePointBall, mem_premetricLtEntourage, mem_forwardOpenBall]

/-- Point ball identity $B(x; [d]_{\le\varepsilon}) = \overline{B}^+_d(x, \varepsilon)$. -/
@[simp, grind =]
theorem entouragePointBall_premetricLeEntourage (d : X → X → ℝ) (ε : ℝ) (x : X) :
    entouragePointBall (premetricLeEntourage d ε) x = forwardClosedBall d x ε := by
  ext y; simp only [mem_entouragePointBall, mem_premetricLeEntourage, mem_forwardClosedBall]

/-- Set ball identity $B(A; [d]_{<\varepsilon}) = B_d(A; \varepsilon)$. -/
@[simp, grind =]
theorem entourageSetBall_premetricLtEntourage (d : X → X → ℝ) (ε : ℝ) (A : Set X) :
    entourageSetBall (premetricLtEntourage d ε) A = forwardSetBall d A ε := by
  ext y; simp only [mem_entourageSetBall, mem_premetricLtEntourage, mem_forwardSetBall]

/-- Monotonicity of $[d]_{<\varepsilon}$ in the threshold $\varepsilon_1 \le \varepsilon_2$. -/
theorem premetricLtEntourage_mono {d : X → X → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    premetricLtEntourage d ε₁ ⊆ premetricLtEntourage d ε₂ :=
  fun _ hp ↦ mem_premetricLtEntourage.mpr (lt_of_lt_of_le (mem_premetricLtEntourage.mp hp) hε)

/-- Monotonicity of $[d]_{\le\varepsilon}$ in the threshold $\varepsilon_1 \le \varepsilon_2$. -/
theorem premetricLeEntourage_mono {d : X → X → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    premetricLeEntourage d ε₁ ⊆ premetricLeEntourage d ε₂ :=
  fun _ hp ↦ mem_premetricLeEntourage.mpr (le_trans (mem_premetricLeEntourage.mp hp) hε)

/-- Inclusion $[d]_{<\varepsilon} \subseteq [d]_{\le\varepsilon}$ for any $d$ and $\varepsilon$. -/
theorem premetricLtEntourage_subset_premetricLeEntourage (d : X → X → ℝ) (ε : ℝ) :
    premetricLtEntourage d ε ⊆ premetricLeEntourage d ε :=
  fun _ hp ↦ mem_premetricLeEntourage.mpr (le_of_lt (mem_premetricLtEntourage.mp hp))

/-- Converse identity $([d]_{<\varepsilon})^{-1} = [d^*]_{<\varepsilon}$ for `dualPremetric`. -/
@[simp, grind =]
theorem entourageSymm_premetricLtEntourage (d : X → X → ℝ) (ε : ℝ) :
    entourageSymm (premetricLtEntourage d ε) = premetricLtEntourage (dualPremetric d) ε := by
  ext p; simp only [mem_entourageSymm, mem_premetricLtEntourage, dualPremetric_apply]

/-- Converse identity $([d]_{\le\varepsilon})^{-1} = [d^*]_{\le\varepsilon}$ for `dualPremetric`. -/
@[simp, grind =]
theorem entourageSymm_premetricLeEntourage (d : X → X → ℝ) (ε : ℝ) :
    entourageSymm (premetricLeEntourage d ε) = premetricLeEntourage (dualPremetric d) ε := by
  ext p; simp only [mem_entourageSymm, mem_premetricLeEntourage, dualPremetric_apply]

/-- Relational triangle inclusion $[d]_{<\varepsilon_1} \circ [d]_{<\varepsilon_2} \subseteq
[d]_{<\varepsilon_1 + \varepsilon_2}$ for a quasi-pseudometric $d$. -/
theorem entourageComp_premetricLtEntourage_subset {d : X → X → ℝ} (hd : IsQuasiPseudometric d)
    (ε₁ ε₂ : ℝ) :
    entourageComp (premetricLtEntourage d ε₁) (premetricLtEntourage d ε₂) ⊆
      premetricLtEntourage d (ε₁ + ε₂) := by
  rintro ⟨x, z⟩ hcomp; rcases mem_entourageComp.mp hcomp with ⟨y, hxy, hyz⟩
  rw [mem_premetricLtEntourage] at hxy hyz ⊢; linarith [hd.triangle x y z]

/-- Closed relational triangle inclusion $[d]_{\le\varepsilon_1} \circ [d]_{\le\varepsilon_2}
\subseteq [d]_{\le\varepsilon_1 + \varepsilon_2}$ for a quasi-pseudometric $d$. -/
theorem entourageComp_premetricLeEntourage_subset {d : X → X → ℝ} (hd : IsQuasiPseudometric d)
    (ε₁ ε₂ : ℝ) :
    entourageComp (premetricLeEntourage d ε₁) (premetricLeEntourage d ε₂) ⊆
      premetricLeEntourage d (ε₁ + ε₂) := by
  rintro ⟨x, z⟩ hcomp; rcases mem_entourageComp.mp hcomp with ⟨y, hxy, hyz⟩
  rw [mem_premetricLeEntourage] at hxy hyz ⊢; linarith [hd.triangle x y z]

end EntouragePowersAndPremetrics

section PreUniformityAndQuasiUniformityBases

variable {X Y : Type*}

/-- A family $\mathcal{B} \subseteq \mathcal{P}(X \times X)$ is a *pre-uniformity base* on $X$ if
it is nonempty, consists of entourages, and is downward directed under binary intersections. -/
def IsPreUniformityBase (ℬ : Set (Set (X × X))) : Prop :=
  ℬ.Nonempty ∧ (∀ B ∈ ℬ, IsEntourage B) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂

/-- Definitional characterization of `IsPreUniformityBase`. -/
@[grind =]
lemma isPreUniformityBase_iff {ℬ : Set (Set (X × X))} :
    IsPreUniformityBase ℬ ↔
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, IsEntourage B) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂ :=
  Iff.rfl

/-- Every pre-uniformity base is nonempty. -/
lemma IsPreUniformityBase.nonempty {ℬ : Set (Set (X × X))} (hℬ : IsPreUniformityBase ℬ) :
    ℬ.Nonempty := hℬ.1

/-- Every member of a pre-uniformity base is an entourage. -/
lemma IsPreUniformityBase.isEntourage {ℬ : Set (Set (X × X))} (hℬ : IsPreUniformityBase ℬ)
    {B : Set (X × X)} (hB : B ∈ ℬ) : IsEntourage B := hℬ.2.1 B hB

/-- Downward directedness of a pre-uniformity base under binary intersections. -/
lemma IsPreUniformityBase.exists_subset_inter {ℬ : Set (Set (X × X))} (hℬ : IsPreUniformityBase ℬ)
    {B₁ B₂ : Set (X × X)} (h₁ : B₁ ∈ ℬ) (h₂ : B₂ ∈ ℬ) : ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂ := hℬ.2.2 B₁ h₁ B₂ h₂

/-- The entourage family $\langle \mathcal{B} \rangle = \{U \subseteq X \times X \mid \exists B \in
\mathcal{B},\ B \subseteq U\}$ generated by $\mathcal{B}$. -/
def preUniformityOfBase (ℬ : Set (Set (X × X))) : Set (Set (X × X)) :=
  {U : Set (X × X) | ∃ B ∈ ℬ, B ⊆ U}

/-- Definitional unfolding of `preUniformityOfBase`. -/
lemma preUniformityOfBase_def (ℬ : Set (Set (X × X))) :
    preUniformityOfBase ℬ = {U : Set (X × X) | ∃ B ∈ ℬ, B ⊆ U} := rfl

/-- Membership in `preUniformityOfBase ℬ`: $U \in \langle \mathcal{B} \rangle \iff \exists B \in
\mathcal{B},\ B \subseteq U$. -/
@[grind =]
lemma mem_preUniformityOfBase_iff {ℬ : Set (Set (X × X))} {U : Set (X × X)} :
    U ∈ preUniformityOfBase ℬ ↔ ∃ B ∈ ℬ, B ⊆ U := Iff.rfl

/-- Every generating family $\mathcal{B}$ is contained in `preUniformityOfBase` $\mathcal{B}$. -/
theorem subset_preUniformityOfBase (ℬ : Set (Set (X × X))) : ℬ ⊆ preUniformityOfBase ℬ :=
  fun B hB ↦ ⟨B, hB, Set.Subset.rfl⟩

/-- When $\mathcal{B}$ is a pre-uniformity base on $X$, `preUniformityOfBase` $\mathcal{B}$
coincides with the underlying set family of `Filter.generate` $\mathcal{B}$. -/
theorem IsPreUniformityBase.preUniformityOfBase_eq_filterGenerate_sets
    {ℬ : Set (Set (X × X))} (hℬ : IsPreUniformityBase ℬ) :
    preUniformityOfBase ℬ = (Filter.generate ℬ).sets :=
  let FB : FilterBasis (X × X) := ⟨ℬ, hℬ.nonempty, fun h₁ h₂ ↦ hℬ.exists_subset_inter h₁ h₂⟩
  FB.generate ▸ Set.ext fun _ ↦ FB.mem_filter_iff.symm

/-- Membership in `Filter.generate` $\mathcal{B}$ for a pre-uniformity base $\mathcal{B}$ agrees
with membership in `preUniformityOfBase` $\mathcal{B}$. -/
lemma IsPreUniformityBase.mem_filterGenerate_iff {ℬ : Set (Set (X × X))}
    (hℬ : IsPreUniformityBase ℬ) {U : Set (X × X)} :
    U ∈ Filter.generate ℬ ↔ U ∈ preUniformityOfBase ℬ := by
  rw [← Filter.mem_sets, hℬ.preUniformityOfBase_eq_filterGenerate_sets]

/-- If $\mathcal{B}$ is a pre-uniformity base on $X$, `preUniformityOfBase` $\mathcal{B}$ is a
pre-uniformity on $X$. -/
theorem isPreUniformity_preUniformityOfBase {ℬ : Set (Set (X × X))} (hℬ : IsPreUniformityBase ℬ) :
    IsPreUniformity (preUniformityOfBase ℬ) := by
  refine isPreUniformity_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rcases hℬ.nonempty with ⟨B, hB⟩; exact ⟨B, hB, Set.subset_univ _⟩
  · rintro U ⟨B, hB, hBU⟩; exact (hℬ.isEntourage hB).mono hBU
  · rintro U₁ ⟨B₁, hB₁, hB₁U⟩ U₂ ⟨B₂, hB₂, hB₂U⟩
    rcases hℬ.exists_subset_inter hB₁ hB₂ with ⟨B₃, hB₃, hB₃₁₂⟩
    exact ⟨B₃, hB₃, hB₃₁₂.trans (Set.inter_subset_inter hB₁U hB₂U)⟩
  · rintro U ⟨B, hB, hBU⟩ V hUV; exact ⟨B, hB, hBU.trans hUV⟩

/-- If $\mathcal{B}$ is a pre-uniformity base satisfying composition-halving on $\mathcal{B}$,
`preUniformityOfBase` $\mathcal{B}$ is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_preUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : IsPreUniformityBase ℬ) (hcomp : ∀ B ∈ ℬ, ∃ C ∈ ℬ, entourageComp C C ⊆ B) :
    IsQuasiUniformity (preUniformityOfBase ℬ) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_preUniformityOfBase hℬ, ?_⟩
  rintro U ⟨B, hB, hBU⟩; rcases hcomp B hB with ⟨C, hC, hCB⟩
  exact ⟨C, subset_preUniformityOfBase ℬ hC, hCB.trans hBU⟩

/-- If $\mathcal{B}$ is a pre-uniformity base satisfying composition-halving and
converse-refinement, `preUniformityOfBase` $\mathcal{B}$ is a symmetric uniformity on $X$. -/
theorem isSymmetricUniformity_preUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : IsPreUniformityBase ℬ) (hcomp : ∀ B ∈ ℬ, ∃ C ∈ ℬ, entourageComp C C ⊆ B)
    (hsymm : ∀ B ∈ ℬ, ∃ C ∈ ℬ, entourageSymm C ⊆ B) :
    IsSymmetricUniformity (preUniformityOfBase ℬ) := by
  refine isSymmetricUniformity_iff.mpr ⟨isQuasiUniformity_preUniformityOfBase hℬ hcomp, ?_⟩
  rintro U ⟨B, hB, hBU⟩; rcases hsymm B hB with ⟨C, hC, hCB⟩
  exact ⟨C, subset_preUniformityOfBase ℬ hC, hCB.trans hBU⟩

/-- Filter-base characterization of a quasi-uniformity $\mathcal{U}$ on $X$. -/
theorem isQuasiUniformity_iff_entourage_axioms {𝒰 : Set (Set (X × X))} :
    IsQuasiUniformity 𝒰 ↔
      𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsEntourage U) ∧ (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∃ W ∈ 𝒰, W ⊆ U ∩ V) ∧
        (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U) ∧
        (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) := by
  constructor
  · intro h𝒰
    exact ⟨h𝒰.isPreUniformity.nonempty, fun _ hU ↦ h𝒰.isPreUniformity.isEntourage hU,
      fun U hU V hV ↦ ⟨U ∩ V, h𝒰.isPreUniformity.inter_mem hU hV, Set.Subset.rfl⟩,
      fun U hU ↦ h𝒰.exists_comp_subset hU,
      fun _ hU _ hUV ↦ h𝒰.isPreUniformity.mem_of_superset hU hUV⟩
  · rintro ⟨⟨U₀, hU₀⟩, hent, hinter, hcomp, hsup⟩
    refine isQuasiUniformity_iff.mpr
      ⟨isPreUniformity_iff.mpr ⟨hsup U₀ hU₀ Set.univ (Set.subset_univ U₀), hent, ?_, hsup⟩, hcomp⟩
    intro U hU V hV; rcases hinter U hU V hV with ⟨W, hW, hWUV⟩; exact hsup W hW (U ∩ V) hWUV

/-- A family $\mathcal{U}$ is a symmetric uniformity iff it is a quasi-uniformity with
$\mathcal{U}^{-1} = \mathcal{U}$. -/
theorem isSymmetricUniformity_iff_image_entourageSymm_eq {𝒰 : Set (Set (X × X))} :
    IsSymmetricUniformity 𝒰 ↔ IsQuasiUniformity 𝒰 ∧ entourageSymm '' 𝒰 = 𝒰 := by
  refine ⟨fun h𝒰 ↦ ⟨h𝒰.isQuasiUniformity, image_entourageSymm_eq_of_isSymmetricUniformity h𝒰⟩, ?_⟩
  rintro ⟨h𝒰, hsymm⟩
  exact isSymmetricUniformity_iff.mpr ⟨h𝒰, fun U hU ↦
    ⟨entourageSymm U, mem_image_entourageSymm_iff.mp (hsymm.symm ▸ hU), by rw [entourageSymm_symm]⟩⟩

/-- A subfamily $\mathcal{B} \subseteq \mathcal{U}$ is a *base* of $\mathcal{U}$ if every
$U \in \mathcal{U}$ contains some $B \in \mathcal{B}$. -/
def IsQuasiUniformityBase (𝒰 ℬ : Set (Set (X × X))) : Prop :=
  ℬ ⊆ 𝒰 ∧ ∀ U ∈ 𝒰, ∃ B ∈ ℬ, B ⊆ U

/-- Definitional characterization of `IsQuasiUniformityBase`. -/
@[grind =]
lemma isQuasiUniformityBase_iff {𝒰 ℬ : Set (Set (X × X))} :
    IsQuasiUniformityBase 𝒰 ℬ ↔ ℬ ⊆ 𝒰 ∧ ∀ U ∈ 𝒰, ∃ B ∈ ℬ, B ⊆ U := Iff.rfl

/-- Every base of $\mathcal{U}$ is a subfamily of $\mathcal{U}$. -/
lemma IsQuasiUniformityBase.subset {𝒰 ℬ : Set (Set (X × X))}
    (hℬ : IsQuasiUniformityBase 𝒰 ℬ) : ℬ ⊆ 𝒰 := hℬ.1

/-- Every $U \in \mathcal{U}$ contains a member of any base $\mathcal{B}$ of $\mathcal{U}$. -/
lemma IsQuasiUniformityBase.exists_subset {𝒰 ℬ : Set (Set (X × X))}
    (hℬ : IsQuasiUniformityBase 𝒰 ℬ) {U : Set (X × X)} (hU : U ∈ 𝒰) : ∃ B ∈ ℬ, B ⊆ U := hℬ.2 U hU

/-- Every entourage family $\mathcal{U}$ is a base of itself. -/
theorem isQuasiUniformityBase_self (𝒰 : Set (Set (X × X))) : IsQuasiUniformityBase 𝒰 𝒰 :=
  ⟨Set.Subset.rfl, fun U hU ↦ ⟨U, hU, Set.Subset.rfl⟩⟩

/-- Every family $\mathcal{B}$ of relations is a base of `preUniformityOfBase` $\mathcal{B}$. -/
theorem isQuasiUniformityBase_preUniformityOfBase (ℬ : Set (Set (X × X))) :
    IsQuasiUniformityBase (preUniformityOfBase ℬ) ℬ :=
  ⟨subset_preUniformityOfBase ℬ, fun _ hU ↦ mem_preUniformityOfBase_iff.mp hU⟩

/-- If $\mathcal{B}$ is a base of a pre-uniformity $\mathcal{U}$, `preUniformityOfBase`
$\mathcal{B}$ recovers $\mathcal{U}$. -/
theorem IsQuasiUniformityBase.preUniformityOfBase_eq {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (hℬ : IsQuasiUniformityBase 𝒰 ℬ) : preUniformityOfBase ℬ = 𝒰 := by
  ext U; rw [mem_preUniformityOfBase_iff]
  exact ⟨fun ⟨B, hB, hBU⟩ ↦ h𝒰.mem_of_superset (hℬ.subset hB) hBU, fun hU ↦ hℬ.exists_subset hU⟩

/-- Every base $\mathcal{B}$ of a pre-uniformity $\mathcal{U}$ on $X$ is a pre-uniformity base. -/
theorem IsQuasiUniformityBase.isPreUniformityBase {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (hℬ : IsQuasiUniformityBase 𝒰 ℬ) : IsPreUniformityBase ℬ := by
  refine isPreUniformityBase_iff.mpr ⟨?_, fun B hB ↦ h𝒰.isEntourage (hℬ.subset hB),
    fun B₁ hB₁ B₂ hB₂ ↦ hℬ.exists_subset (h𝒰.inter_mem (hℬ.subset hB₁) (hℬ.subset hB₂))⟩
  rcases hℬ.exists_subset h𝒰.univ_mem with ⟨B, hB, -⟩; exact ⟨B, hB⟩

/-- If $\mathcal{B}$ is a base of a pre-uniformity $\mathcal{U}$, `(Filter.generate ℬ).sets =
𝒰`. -/
theorem IsQuasiUniformityBase.filterGenerate_sets_eq {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (hℬ : IsQuasiUniformityBase 𝒰 ℬ) :
    (Filter.generate ℬ).sets = 𝒰 := by
  rw [← (hℬ.isPreUniformityBase h𝒰).preUniformityOfBase_eq_filterGenerate_sets,
    hℬ.preUniformityOfBase_eq h𝒰]

/-- Every base $\mathcal{B}$ of a quasi-uniformity $\mathcal{U}$ satisfies composition halving. -/
theorem IsQuasiUniformityBase.exists_comp_subset {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) (hℬ : IsQuasiUniformityBase 𝒰 ℬ) {B : Set (X × X)} (hB : B ∈ ℬ) :
    ∃ C ∈ ℬ, entourageComp C C ⊆ B := by
  rcases h𝒰.exists_comp_subset (hℬ.subset hB) with ⟨V, hV, hVB⟩
  rcases hℬ.exists_subset hV with ⟨C, hC, hCV⟩
  exact ⟨C, hC, Set.Subset.trans (entourageComp_mono hCV hCV) hVB⟩

/-- Transitivity of `IsQuasiUniformityBase`. -/
theorem IsQuasiUniformityBase.trans {𝒰 ℬ 𝒞 : Set (Set (X × X))}
    (hℬ : IsQuasiUniformityBase 𝒰 ℬ) (h𝒞 : IsQuasiUniformityBase ℬ 𝒞) :
    IsQuasiUniformityBase 𝒰 𝒞 := by
  refine ⟨h𝒞.subset.trans hℬ.subset, fun U hU ↦ ?_⟩
  rcases hℬ.exists_subset hU with ⟨B, hB, hBU⟩
  rcases h𝒞.exists_subset hB with ⟨C, hC, hCB⟩
  exact ⟨C, hC, hCB.trans hBU⟩

/-- Pulling back a base $\mathcal{B}$ of $\mathcal{V}$ along $f : X \to Y$ via `entouragePreimage`
produces a base of `comapPreUniformity` $f$ $\mathcal{V}$. -/
theorem IsQuasiUniformityBase.comap_image_entouragePreimage {𝒱 ℬ : Set (Set (Y × Y))}
    (hℬ : IsQuasiUniformityBase 𝒱 ℬ) (f : X → Y) :
    IsQuasiUniformityBase (comapPreUniformity f 𝒱) (entouragePreimage f '' ℬ) := by
  refine ⟨fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ mem_comapPreUniformity.mpr ⟨B, hℬ.subset hB, .rfl⟩,
    fun U hU ↦ ?_⟩
  rcases mem_comapPreUniformity.mp hU with ⟨V, hV, hVU⟩
  rcases hℬ.exists_subset hV with ⟨B, hB, hBV⟩
  exact ⟨entouragePreimage f B, Set.mem_image_of_mem _ hB, (entouragePreimage_mono f hBV).trans hVU⟩

/-- For any symmetric uniformity $\mathcal{U}$ on $X$, the symmetric entourages
$\{B \in \mathcal{U} \mid B^{-1} = B\}$ form a base of $\mathcal{U}$. -/
theorem isQuasiUniformityBase_symmSubfamily {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) :
    IsQuasiUniformityBase 𝒰 {B : Set (X × X) | B ∈ 𝒰 ∧ entourageSymm B = B} := by
  refine ⟨fun _ hB ↦ hB.1, fun U hU ↦ ⟨U ∩ entourageSymm U, ⟨h𝒰.isPreUniformity.inter_mem hU
    (entourageSymm_mem_of_isSymmetricUniformity h𝒰 hU), ?_⟩, Set.inter_subset_left⟩⟩
  rw [entourageSymm_inter, entourageSymm_symm, Set.inter_comm]

/-- Every pre-uniformity base $\mathcal{B}$ satisfying composition-halving is a base of a unique
quasi-uniformity on $X$, namely `preUniformityOfBase` $\mathcal{B}$. -/
theorem existsUnique_quasiUniformity_of_base {ℬ : Set (Set (X × X))}
    (hℬ : IsPreUniformityBase ℬ) (hcomp : ∀ B ∈ ℬ, ∃ C ∈ ℬ, entourageComp C C ⊆ B) :
    ∃! 𝒰 : Set (Set (X × X)), IsQuasiUniformity 𝒰 ∧ IsQuasiUniformityBase 𝒰 ℬ :=
  ⟨preUniformityOfBase ℬ,
    ⟨isQuasiUniformity_preUniformityOfBase hℬ hcomp, isQuasiUniformityBase_preUniformityOfBase ℬ⟩,
    fun _ ⟨h𝒰, hℬ𝒰⟩ ↦ (hℬ𝒰.preUniformityOfBase_eq h𝒰.isPreUniformity).symm⟩

/-- The finite-intersection closure $\mathcal{S}^{\cap < \omega} = \{\bigcap \mathcal{F} \mid
\mathcal{F} \subseteq \mathcal{S},\ \mathcal{F}\text{ finite}\}$ of a family $\mathcal{S}$. -/
def finiteInterFamily (𝒮 : Set (Set (X × X))) : Set (Set (X × X)) :=
  {B : Set (X × X) | ∃ F : Set (Set (X × X)), F ⊆ 𝒮 ∧ F.Finite ∧ B = ⋂₀ F}

/-- Definitional unfolding of `finiteInterFamily`. -/
lemma finiteInterFamily_def (𝒮 : Set (Set (X × X))) :
    finiteInterFamily 𝒮 =
      {B : Set (X × X) | ∃ F : Set (Set (X × X)), F ⊆ 𝒮 ∧ F.Finite ∧ B = ⋂₀ F} := rfl

/-- Membership in `finiteInterFamily 𝒮`: $B$ is a finite intersection of members of
$\mathcal{S}$. -/
@[grind =]
lemma mem_finiteInterFamily {𝒮 : Set (Set (X × X))} {B : Set (X × X)} :
    B ∈ finiteInterFamily 𝒮 ↔ ∃ F : Set (Set (X × X)), F ⊆ 𝒮 ∧ F.Finite ∧ B = ⋂₀ F := Iff.rfl

/-- Every family $\mathcal{S}$ is contained in `finiteInterFamily` $\mathcal{S}$. -/
theorem subset_finiteInterFamily (𝒮 : Set (Set (X × X))) : 𝒮 ⊆ finiteInterFamily 𝒮 :=
  fun S hS ↦ mem_finiteInterFamily.mpr
    ⟨{S}, Set.singleton_subset_iff.mpr hS, Set.finite_singleton S, (Set.sInter_singleton S).symm⟩

/-- The universal relation $X \times X = \bigcap \emptyset$ belongs to `finiteInterFamily`
$\mathcal{S}$. -/
theorem univ_mem_finiteInterFamily (𝒮 : Set (Set (X × X))) : Set.univ ∈ finiteInterFamily 𝒮 :=
  ⟨∅, Set.empty_subset 𝒮, Set.finite_empty, Set.sInter_empty.symm⟩

/-- Binary intersection closure of `finiteInterFamily` $\mathcal{S}$. -/
theorem inter_mem_finiteInterFamily {𝒮 : Set (Set (X × X))} {B₁ B₂ : Set (X × X)}
    (h₁ : B₁ ∈ finiteInterFamily 𝒮) (h₂ : B₂ ∈ finiteInterFamily 𝒮) :
    B₁ ∩ B₂ ∈ finiteInterFamily 𝒮 := by
  rcases h₁ with ⟨F₁, hF₁, hfin₁, rfl⟩; rcases h₂ with ⟨F₂, hF₂, hfin₂, rfl⟩
  exact ⟨F₁ ∪ F₂, Set.union_subset hF₁ hF₂, hfin₁.union hfin₂, (Set.sInter_union F₁ F₂).symm⟩

/-- If every member of $\mathcal{S}$ is an entourage on $X$, `finiteInterFamily` $\mathcal{S}$ is a
pre-uniformity base on $X$. -/
theorem isPreUniformityBase_finiteInterFamily {𝒮 : Set (Set (X × X))}
    (h𝒮 : ∀ S ∈ 𝒮, IsEntourage S) : IsPreUniformityBase (finiteInterFamily 𝒮) := by
  refine isPreUniformityBase_iff.mpr ⟨⟨Set.univ, univ_mem_finiteInterFamily 𝒮⟩, ?_,
    fun B₁ h₁ B₂ h₂ ↦ ⟨B₁ ∩ B₂, inter_mem_finiteInterFamily h₁ h₂, Set.Subset.rfl⟩⟩
  rintro _ ⟨F, hF𝒮, -, rfl⟩
  exact isEntourage_of_forall_refl fun x ↦ Set.mem_sInter.mpr fun S hSF ↦ (h𝒮 S (hF𝒮 hSF)).refl x

/-- For any $\mathcal{S} \subseteq \mathcal{P}(X \times X)$, `preUniformityOfBase
(finiteInterFamily 𝒮) = (Filter.generate 𝒮).sets`. -/
theorem preUniformityOfBase_finiteInterFamily_eq_filterGenerate_sets (𝒮 : Set (Set (X × X))) :
    preUniformityOfBase (finiteInterFamily 𝒮) = (Filter.generate 𝒮).sets := by
  ext U; rw [mem_preUniformityOfBase_iff, Filter.mem_sets, Filter.mem_generate_iff]
  exact ⟨fun ⟨_, ⟨F, hF𝒮, hFfin, rfl⟩, hFU⟩ ↦ ⟨F, hF𝒮, hFfin, hFU⟩,
    fun ⟨F, hF𝒮, hFfin, hFU⟩ ↦ ⟨⋂₀ F, ⟨F, hF𝒮, hFfin, rfl⟩, hFU⟩⟩

/-- If $\mathcal{U}$ is a pre-uniformity on $X$ and $\mathcal{S} \subseteq \mathcal{U}$, then
`finiteInterFamily` $\mathcal{S}$ is contained in $\mathcal{U}$. -/
theorem finiteInterFamily_subset_of_isPreUniformity {𝒰 𝒮 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒮 : 𝒮 ⊆ 𝒰) : finiteInterFamily 𝒮 ⊆ 𝒰 := by
  rintro B ⟨F, hF𝒮, hFfin, rfl⟩
  induction F, hFfin using Set.Finite.induction_on with
  | empty => simpa using h𝒰.univ_mem
  | @insert S G _ _ ih =>
    rw [Set.sInter_insert]
    exact h𝒰.inter_mem (h𝒮 (hF𝒮 (Set.mem_insert S G)))
      (ih (Set.Subset.trans (Set.subset_insert S G) hF𝒮))

/-- A family $\mathcal{S} \subseteq \mathcal{P}(X \times X)$ is a *subbase* of $\mathcal{U}$ if
`finiteInterFamily` $\mathcal{S}$ is a base of $\mathcal{U}$. -/
def IsQuasiUniformitySubbase (𝒰 𝒮 : Set (Set (X × X))) : Prop :=
  IsQuasiUniformityBase 𝒰 (finiteInterFamily 𝒮)

/-- Definitional characterization of `IsQuasiUniformitySubbase`. -/
@[simp, grind =]
lemma isQuasiUniformitySubbase_iff {𝒰 𝒮 : Set (Set (X × X))} :
    IsQuasiUniformitySubbase 𝒰 𝒮 ↔ IsQuasiUniformityBase 𝒰 (finiteInterFamily 𝒮) := Iff.rfl

/-- Every base $\mathcal{B}$ of a pre-uniformity $\mathcal{U}$ is a subbase of $\mathcal{U}$. -/
theorem IsQuasiUniformityBase.isQuasiUniformitySubbase {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (hℬ : IsQuasiUniformityBase 𝒰 ℬ) :
    IsQuasiUniformitySubbase 𝒰 ℬ := by
  refine isQuasiUniformitySubbase_iff.mpr
    ⟨finiteInterFamily_subset_of_isPreUniformity h𝒰 hℬ.subset, fun U hU ↦ ?_⟩
  rcases hℬ.exists_subset hU with ⟨B, hB, hBU⟩
  exact ⟨B, subset_finiteInterFamily ℬ hB, hBU⟩

/-- Every subbase $\mathcal{S}$ of $\mathcal{U}$ is a subfamily of $\mathcal{U}$. -/
theorem IsQuasiUniformitySubbase.subset {𝒰 𝒮 : Set (Set (X × X))}
    (h𝒮 : IsQuasiUniformitySubbase 𝒰 𝒮) : 𝒮 ⊆ 𝒰 :=
  (subset_finiteInterFamily 𝒮).trans (IsQuasiUniformityBase.subset h𝒮)

/-- If $\mathcal{S}$ is a subbase of a pre-uniformity $\mathcal{U}$, `preUniformityOfBase` applied
to `finiteInterFamily` $\mathcal{S}$ recovers $\mathcal{U}$. -/
theorem IsQuasiUniformitySubbase.preUniformityOfBase_eq {𝒰 𝒮 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒮 : IsQuasiUniformitySubbase 𝒰 𝒮) :
    preUniformityOfBase (finiteInterFamily 𝒮) = 𝒰 :=
  IsQuasiUniformityBase.preUniformityOfBase_eq h𝒰 h𝒮

/-- If $\mathcal{S}$ is a subbase of a pre-uniformity $\mathcal{U}$, `(Filter.generate 𝒮).sets =
𝒰`. -/
theorem IsQuasiUniformitySubbase.filterGenerate_sets_eq {𝒰 𝒮 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒮 : IsQuasiUniformitySubbase 𝒰 𝒮) :
    (Filter.generate 𝒮).sets = 𝒰 := by
  rw [← preUniformityOfBase_finiteInterFamily_eq_filterGenerate_sets, h𝒮.preUniformityOfBase_eq h𝒰]

end PreUniformityAndQuasiUniformityBases

section UniformCharacter

open Cardinal

universe u

variable {X : Type u}

/-- The *uniform character* (or *uniform weight*) $\chi(\mathcal{U})$ of $\mathcal{U} \subseteq
\mathcal{P}(X \times X)$, defined as the minimum cardinality $|\mathcal{B}|$ of a base
$\mathcal{B}$ of $\mathcal{U}$. -/
noncomputable def uniformCharacter (𝒰 : Set (Set (X × X))) : Cardinal.{u} :=
  sInf ((fun ℬ : Set (Set (X × X)) ↦ #ℬ) '' {ℬ | IsQuasiUniformityBase 𝒰 ℬ})

/-- Definitional unfolding of `uniformCharacter`. -/
lemma uniformCharacter_def (𝒰 : Set (Set (X × X))) :
    uniformCharacter 𝒰 =
      sInf ((fun ℬ : Set (Set (X × X)) ↦ #ℬ) '' {ℬ | IsQuasiUniformityBase 𝒰 ℬ}) := rfl

/-- The set of cardinalities of bases of $\mathcal{U}$ is bounded below in `Cardinal`. -/
theorem bddBelow_card_isQuasiUniformityBase (𝒰 : Set (Set (X × X))) :
    BddBelow ((fun ℬ : Set (Set (X × X)) ↦ #ℬ) '' {ℬ | IsQuasiUniformityBase 𝒰 ℬ}) :=
  OrderBot.bddBelow _

/-- The set of cardinalities of bases of $\mathcal{U}$ is nonempty, witnessed by $\mathcal{U}$. -/
theorem nonempty_card_isQuasiUniformityBase (𝒰 : Set (Set (X × X))) :
    ((fun ℬ : Set (Set (X × X)) ↦ #ℬ) '' {ℬ | IsQuasiUniformityBase 𝒰 ℬ}).Nonempty :=
  ⟨#𝒰, 𝒰, isQuasiUniformityBase_self 𝒰, rfl⟩

/-- Every base $\mathcal{B}$ of $\mathcal{U}$ satisfies $\chi(\mathcal{U}) \le |\mathcal{B}|$. -/
theorem uniformCharacter_le_card_of_isQuasiUniformityBase {𝒰 ℬ : Set (Set (X × X))}
    (hℬ : IsQuasiUniformityBase 𝒰 ℬ) : uniformCharacter 𝒰 ≤ #ℬ :=
  csInf_le (bddBelow_card_isQuasiUniformityBase 𝒰) ⟨ℬ, hℬ, rfl⟩

/-- The uniform character satisfies $\chi(\mathcal{U}) \le |\mathcal{U}|$. -/
theorem uniformCharacter_le_card_self (𝒰 : Set (Set (X × X))) : uniformCharacter 𝒰 ≤ #𝒰 :=
  uniformCharacter_le_card_of_isQuasiUniformityBase (isQuasiUniformityBase_self 𝒰)

/-- Every entourage family $\mathcal{U}$ admits a base $\mathcal{B}$ attaining
$|\mathcal{B}| = \chi(\mathcal{U})$. -/
theorem exists_isQuasiUniformityBase_card_eq_uniformCharacter (𝒰 : Set (Set (X × X))) :
    ∃ ℬ : Set (Set (X × X)), IsQuasiUniformityBase 𝒰 ℬ ∧ #ℬ = uniformCharacter 𝒰 := by
  rcases csInf_mem (nonempty_card_isQuasiUniformityBase 𝒰) with ⟨ℬ, hℬ, hcard⟩
  exact ⟨ℬ, hℬ, hcard⟩

/-- The uniform character of every pre-uniformity $\mathcal{U}$ satisfies $\chi(\mathcal{U}) >
0$. -/
theorem uniformCharacter_pos_of_isPreUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) : 0 < uniformCharacter 𝒰 := by
  rcases exists_isQuasiUniformityBase_card_eq_uniformCharacter 𝒰 with ⟨ℬ, hℬ, hcard⟩
  have hne : Nonempty ℬ := (hℬ.isPreUniformityBase h𝒰).nonempty.to_subtype
  rw [← hcard, pos_iff_ne_zero]
  exact Cardinal.mk_ne_zero ℬ

/-- Characterization $\chi(\mathcal{U}) \le \kappa \iff \exists \mathcal{B},\
\mathrm{IsQuasiUniformityBase}\;\mathcal{U}\;\mathcal{B} \wedge |\mathcal{B}| \le \kappa$. -/
theorem uniformCharacter_le_iff {𝒰 : Set (Set (X × X))} {κ : Cardinal.{u}} :
    uniformCharacter 𝒰 ≤ κ ↔
      ∃ ℬ : Set (Set (X × X)), IsQuasiUniformityBase 𝒰 ℬ ∧ #ℬ ≤ κ := by
  refine ⟨fun hle ↦ ?_, fun ⟨ℬ, hℬ, hcard⟩ ↦
    (uniformCharacter_le_card_of_isQuasiUniformityBase hℬ).trans hcard⟩
  rcases exists_isQuasiUniformityBase_card_eq_uniformCharacter 𝒰 with ⟨ℬ, hℬ, hcard⟩
  exact ⟨ℬ, hℬ, hcard.le.trans hle⟩

/-- Characterization $\kappa \le \chi(\mathcal{U}) \iff \forall \mathcal{B},\
\mathrm{IsQuasiUniformityBase}\;\mathcal{U}\;\mathcal{B} \implies \kappa \le |\mathcal{B}|$. -/
theorem le_uniformCharacter_iff {𝒰 : Set (Set (X × X))} {κ : Cardinal.{u}} :
    κ ≤ uniformCharacter 𝒰 ↔
      ∀ ℬ : Set (Set (X × X)), IsQuasiUniformityBase 𝒰 ℬ → κ ≤ #ℬ := by
  refine ⟨fun hle _ hℬ ↦ hle.trans (uniformCharacter_le_card_of_isQuasiUniformityBase hℬ),
    fun h ↦ ?_⟩
  rcases exists_isQuasiUniformityBase_card_eq_uniformCharacter 𝒰 with ⟨ℬ, hℬ, hcard⟩
  exact hcard ▸ h ℬ hℬ

/-- An entourage family $\mathcal{U}$ satisfies $\chi(\mathcal{U}) \le \aleph_0$ if and only if
$\mathcal{U}$ admits a countable base. -/
theorem uniformCharacter_le_aleph0_iff_exists_countable_base {𝒰 : Set (Set (X × X))} :
    uniformCharacter 𝒰 ≤ ℵ₀ ↔
      ∃ ℬ : Set (Set (X × X)), IsQuasiUniformityBase 𝒰 ℬ ∧ ℬ.Countable := by
  rw [uniformCharacter_le_iff]
  refine exists_congr fun ℬ ↦ and_congr_right fun _ ↦ ?_
  rw [Cardinal.mk_le_aleph0_iff, Set.countable_coe_iff]

end UniformCharacter

section UniformPremetrics

variable {X : Type*}

/-- A binary function $d : X \to X \to \mathbb{R}$ is a *$\mathcal{U}$-uniform premetric* on
$(X, \mathcal{U})$ if $d$ is a premetric and $[d]_{<\varepsilon} \in \mathcal{U}$ for all
$\varepsilon > 0$. -/
def IsQuasiUniformPremetric (𝒰 : Set (Set (X × X))) (d : X → X → ℝ) : Prop :=
  IsPremetric d ∧ ∀ ε : ℝ, 0 < ε → premetricLtEntourage d ε ∈ 𝒰

/-- Definitional characterization of `IsQuasiUniformPremetric`. -/
@[grind =]
lemma isQuasiUniformPremetric_iff {𝒰 : Set (Set (X × X))} {d : X → X → ℝ} :
    IsQuasiUniformPremetric 𝒰 d ↔
      IsPremetric d ∧ ∀ ε : ℝ, 0 < ε → premetricLtEntourage d ε ∈ 𝒰 := Iff.rfl

/-- Every $\mathcal{U}$-uniform premetric is a premetric. -/
lemma IsQuasiUniformPremetric.isPremetric {𝒰 : Set (Set (X × X))} {d : X → X → ℝ}
    (hd : IsQuasiUniformPremetric 𝒰 d) : IsPremetric d := hd.1

/-- For a $\mathcal{U}$-uniform premetric $d$, every strict $\varepsilon$-entourage
$[d]_{<\varepsilon}$ ($\varepsilon > 0$) belongs to $\mathcal{U}$. -/
lemma IsQuasiUniformPremetric.premetricLtEntourage_mem {𝒰 : Set (Set (X × X))} {d : X → X → ℝ}
    (hd : IsQuasiUniformPremetric 𝒰 d) {ε : ℝ} (hε : 0 < ε) : premetricLtEntourage d ε ∈ 𝒰 :=
  hd.2 ε hε

/-- Monotonicity of `IsQuasiUniformPremetric` under $\mathcal{U} \subseteq \mathcal{V}$. -/
theorem IsQuasiUniformPremetric.mono {𝒰 𝒱 : Set (Set (X × X))} (hsub : 𝒰 ⊆ 𝒱)
    {d : X → X → ℝ} (hd : IsQuasiUniformPremetric 𝒰 d) : IsQuasiUniformPremetric 𝒱 d :=
  ⟨hd.isPremetric, fun _ hε ↦ hsub (hd.premetricLtEntourage_mem hε)⟩

/-- If $\mathcal{U}$ is a pre-uniformity and $d$ is $\mathcal{U}$-uniform, then
$[d]_{\le\varepsilon} \in \mathcal{U}$ for every $\varepsilon > 0$. -/
theorem IsQuasiUniformPremetric.premetricLeEntourage_mem {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) {d : X → X → ℝ} (hd : IsQuasiUniformPremetric 𝒰 d) {ε : ℝ}
    (hε : 0 < ε) : premetricLeEntourage d ε ∈ 𝒰 :=
  h𝒰.mem_of_superset (hd.premetricLtEntourage_mem hε)
    (premetricLtEntourage_subset_premetricLeEntourage d ε)

variable (X) in
/-- On any pseudometric space $X$, `dist` is uniform with respect to `(uniformity X).sets`. -/
theorem isQuasiUniformPremetric_dist [PseudoMetricSpace X] :
    IsQuasiUniformPremetric (uniformity X).sets (dist : X → X → ℝ) :=
  isQuasiUniformPremetric_iff.mpr ⟨isPremetric_dist X, fun ε hε ↦
    Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} hxy ↦ mem_premetricLtEntourage.mpr hxy⟩⟩

/-- Every $\mathcal{U}$-uniform quasi-pseudometric $d$ on a quasi-uniform space $(X, \mathcal{U})$
has open forward balls in the induced topology $\tau(\mathcal{U})$. -/
theorem IsQuasiUniformPremetric.hasOpenBalls_inducedTopology {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) {d : X → X → ℝ} (hd_unif : IsQuasiUniformPremetric 𝒰 d)
    (hd_qp : IsQuasiPseudometric d) :
    @HasOpenBalls X (inducedTopology h𝒰.isPreUniformity) d := by
  refine (@hasOpenBalls_iff X (inducedTopology h𝒰.isPreUniformity) d).mpr fun x ε _ ↦ ?_
  rw [isOpen_inducedTopology_iff]
  intro y hy; rw [mem_forwardOpenBall] at hy
  refine ⟨premetricLtEntourage d (ε - d x y),
    hd_unif.premetricLtEntourage_mem (sub_pos.mpr hy), ?_⟩
  rw [entouragePointBall_premetricLtEntourage]
  intro z hz; rw [mem_forwardOpenBall] at hz ⊢; linarith [hd_qp.triangle x y z]

end UniformPremetrics

section NonVacuityAndSeparation

/-- Subtraction $(x, y) \mapsto x - y$ on $\mathbb{R}$ fails nonnegativity and is not a
premetric. -/
theorem not_isPremetric_sub_real : ¬ IsPremetric (fun x y : ℝ ↦ x - y) := by
  intro hd; have h01 := hd.nonneg 0 1; norm_num at h01

/-- Squared Euclidean distance $(x, y) \mapsto (x - y)^2$ on $\mathbb{R}$ is a premetric. -/
theorem isPremetric_sq_sub_real : IsPremetric (fun x y : ℝ ↦ (x - y) ^ 2) :=
  ⟨fun x y ↦ sq_nonneg (x - y), fun _ ↦ by ring⟩

/-- Squared Euclidean distance $(x, y) \mapsto (x - y)^2$ on $\mathbb{R}$ violates the triangle
inequality and is not a quasi-pseudometric. -/
theorem not_isQuasiPseudometric_sq_sub_real :
    ¬ IsQuasiPseudometric (fun x y : ℝ ↦ (x - y) ^ 2) := by
  intro hd; have htri := hd.triangle 0 1 2; norm_num at htri

/-- Strict separation between `IsPremetric` and `IsQuasiPseudometric` on $\mathbb{R}$. -/
theorem exists_isPremetric_and_not_isQuasiPseudometric_real :
    ∃ d : ℝ → ℝ → ℝ, IsPremetric d ∧ ¬ IsQuasiPseudometric d :=
  ⟨_, isPremetric_sq_sub_real, not_isQuasiPseudometric_sq_sub_real⟩

/-- Lawvere's asymmetric hemimetric $(x, y) \mapsto \max(y - x, 0)$ on $\mathbb{R}$ is a
quasi-pseudometric. -/
theorem isQuasiPseudometric_max_sub_zero_real :
    IsQuasiPseudometric (fun x y : ℝ ↦ max (y - x) 0) :=
  ⟨⟨fun x y ↦ le_max_right (y - x) 0, fun _ ↦ by simp⟩, fun x y z ↦
    max_le (by linarith [le_max_left (y - x) 0, le_max_left (z - y) 0])
      (by linarith [le_max_right (y - x) 0, le_max_right (z - y) 0])⟩

/-- Lawvere's asymmetric hemimetric $(x, y) \mapsto \max(y - x, 0)$ on $\mathbb{R}$ has
`dualPremetric` distinct from itself. -/
theorem dualPremetric_max_sub_zero_ne_self_real :
    dualPremetric (fun x y : ℝ ↦ max (y - x) 0) ≠ fun x y : ℝ ↦ max (y - x) 0 := by
  intro h; have h01 : max ((0 : ℝ) - 1) 0 = max ((1 : ℝ) - 0) 0 := congr_fun (congr_fun h 0) 1
  norm_num at h01

/-- On $\mathbb{R}$ with its Euclidean topology, `dist` has open forward balls. -/
theorem hasOpenBalls_dist_real : HasOpenBalls (dist : ℝ → ℝ → ℝ) :=
  hasOpenBalls_iff.mpr fun x ε _ ↦ (forwardOpenBall_dist x ε).symm ▸ Metric.isOpen_ball

/-- The step function taking value $1$ on $\{(x, y) \mid x \le 0 < y\}$ and $0$ elsewhere does not
have open forward balls in Euclidean $\mathbb{R}$. -/
theorem not_hasOpenBalls_step_real :
    ¬ HasOpenBalls (fun x y : ℝ ↦ if x ≤ 0 ∧ 0 < y then (1 : ℝ) else 0) := by
  intro hopen
  have hball := (hasOpenBalls_iff.mp hopen) 0 (1 / 2) (by norm_num)
  rcases Metric.isOpen_iff.mp hball 0 (by simp) with ⟨δ, hδ, hsub⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith
  have hlt := mem_forwardOpenBall.mp (hsub hmem)
  have hpos : (0 : ℝ) < δ / 2 := half_pos hδ
  simp [hpos] at hlt; linarith

/-- The countable family $\{[\mathrm{dist}]_{< 1/(n+1)} \mid n \in \mathbb{N}\}$ forms a base of
the standard metric uniformity on $\mathbb{R}$. -/
theorem isQuasiUniformityBase_range_invSucc_real :
    IsQuasiUniformityBase (uniformity ℝ).sets
      (Set.range fun n : ℕ ↦ premetricLtEntourage (dist : ℝ → ℝ → ℝ) (1 / ((n : ℝ) + 1))) := by
  refine ⟨fun _ ⟨n, hEq⟩ ↦ hEq ▸ (isQuasiUniformPremetric_dist ℝ).premetricLtEntourage_mem
    (by positivity), fun U hU ↦ ?_⟩
  rcases Metric.mem_uniformity_dist.mp hU with ⟨ε, hε, hεU⟩
  rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
  exact ⟨_, ⟨n, rfl⟩, (premetricLtEntourage_mono hn.le).trans
    fun _ hp ↦ hεU (mem_premetricLtEntourage.mp hp)⟩

/-- The countable family $\{[\mathrm{dist}]_{< 1/(n+1)} \mid n \in \mathbb{N}\}$ is a
pre-uniformity base on $\mathbb{R}$. -/
theorem isPreUniformityBase_range_invSucc_real :
    IsPreUniformityBase
      (Set.range fun n : ℕ ↦ premetricLtEntourage (dist : ℝ → ℝ → ℝ) (1 / ((n : ℝ) + 1))) :=
  isQuasiUniformityBase_range_invSucc_real.isPreUniformityBase (isPreUniformity_uniformity ℝ)

/-- The singleton $\{\emptyset\}$ is not a pre-uniformity base on $\mathbb{R}$. -/
theorem not_isPreUniformityBase_singleton_empty_real :
    ¬ IsPreUniformityBase ({(∅ : Set (ℝ × ℝ))} : Set (Set (ℝ × ℝ))) :=
  fun hℬ ↦ (hℬ.isEntourage (Set.mem_singleton _)).refl (0 : ℝ)

/-- The singleton closed unit-band family $\{[\mathrm{dist}]_{\le 1}\}$ is not a base of
`(uniformity ℝ).sets`. -/
theorem not_isQuasiUniformityBase_singleton_unitBand_real :
    ¬ IsQuasiUniformityBase (uniformity ℝ).sets
        ({premetricLeEntourage (dist : ℝ → ℝ → ℝ) 1} : Set (Set (ℝ × ℝ))) := by
  intro hbase
  rcases hbase.exists_subset
    ((isQuasiUniformPremetric_dist ℝ).premetricLtEntourage_mem (ε := 1 / 2) (by norm_num)) with
    ⟨B, hB, hsub⟩
  rw [Set.mem_singleton_iff] at hB; subst hB
  have hlt : ((0 : ℝ), (1 : ℝ)) ∈ premetricLtEntourage (dist : ℝ → ℝ → ℝ) (1 / 2) :=
    hsub (by rw [mem_premetricLeEntourage, Real.dist_eq]; norm_num)
  rw [mem_premetricLtEntourage, Real.dist_eq] at hlt; norm_num at hlt

/-- The countable family $\{[\mathrm{dist}]_{< 1/(n+1)} \mid n \in \mathbb{N}\}$ is a subbase of
`(uniformity ℝ).sets`. -/
theorem isQuasiUniformitySubbase_range_invSucc_real :
    IsQuasiUniformitySubbase (uniformity ℝ).sets
      (Set.range fun n : ℕ ↦ premetricLtEntourage (dist : ℝ → ℝ → ℝ) (1 / ((n : ℝ) + 1))) :=
  isQuasiUniformityBase_range_invSucc_real.isQuasiUniformitySubbase (isPreUniformity_uniformity ℝ)

/-- The singleton closed unit-band family $\{[\mathrm{dist}]_{\le 1}\}$ is not a subbase of
`(uniformity ℝ).sets`. -/
theorem not_isQuasiUniformitySubbase_singleton_unitBand_real :
    ¬ IsQuasiUniformitySubbase (uniformity ℝ).sets
        ({premetricLeEntourage (dist : ℝ → ℝ → ℝ) 1} : Set (Set (ℝ × ℝ))) := by
  rw [isQuasiUniformitySubbase_iff]; intro hsub
  apply not_isQuasiUniformityBase_singleton_unitBand_real
  refine ⟨Set.singleton_subset_iff.mpr ((isQuasiUniformPremetric_dist ℝ).premetricLeEntourage_mem
    (isPreUniformity_uniformity ℝ) zero_lt_one), fun U hU ↦ ?_⟩
  rcases hsub.exists_subset hU with ⟨B, hBf, hBU⟩
  rcases mem_finiteInterFamily.mp hBf with ⟨F, hF, -, rfl⟩
  exact ⟨_, Set.mem_singleton _, Set.Subset.trans
    (fun p hp ↦ Set.mem_sInter.mpr fun V hVF ↦ (Set.mem_singleton_iff.mp (hF hVF)) ▸ hp) hBU⟩

/-- The standard metric uniformity on $\mathbb{R}$ has countable uniform character:
$\chi(\mathcal{U}_{\mathbb{R}}) \le \aleph_0$. -/
theorem uniformCharacter_uniformity_real_le_aleph0 :
    uniformCharacter (uniformity ℝ).sets ≤ Cardinal.aleph0 :=
  uniformCharacter_le_aleph0_iff_exists_countable_base.mpr
    ⟨_, isQuasiUniformityBase_range_invSucc_real, Set.countable_range _⟩

/-- The smooth pseudometric $(x, y) \mapsto |x^2 - y^2|$ on $\mathbb{R}$ is not uniform with
respect to `(uniformity ℝ).sets`. -/
theorem not_isQuasiUniformPremetric_abs_sq_sub_real :
    ¬ IsQuasiUniformPremetric (uniformity ℝ).sets (fun x y : ℝ ↦ |x ^ 2 - y ^ 2|) := by
  intro hunif
  rcases Metric.mem_uniformity_dist.mp (hunif.premetricLtEntourage_mem zero_lt_one) with
    ⟨δ, hδ, hsub⟩
  have hdist : dist (1 / δ + δ / 2) (1 / δ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hlt : |(1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2| < 1 := mem_premetricLtEntourage.mp (hsub hdist)
  have hcalc : (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2 = 1 + δ ^ 2 / 4 := by field_simp; ring
  linarith [le_abs_self ((1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2), sq_nonneg δ]

end NonVacuityAndSeparation

end QuasiUniformity
