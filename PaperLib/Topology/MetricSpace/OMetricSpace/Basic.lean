module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.UniformSpace.Premetric

import Mathlib.Tactic

/-!
# $O$-Metric Spaces, Induced Topologies, Metrizability, and Separation

Under standard Lean axioms, this module develops the foundational theory of $O$-metric spaces
$(X, d)$ indexed by an interval $I \subseteq [0, \infty)$, base value $a \in I$, and binary
auxiliary control function $o : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$:

1. **Core $O$-metric predicates, balls, topology, and sequential notions**:
   `PaperLib.OMetric.IsOMetric`, `PaperLib.OMetric.IsUpward`, `PaperLib.OMetric.IsDownward`,
   `PaperLib.OMetric.IsUpwardOMetric`, `PaperLib.OMetric.IsDownwardOMetric`, open balls
   `PaperLib.OMetric.openBall`, ball-generated topology `PaperLib.OMetric.inducedTopology`,
   sequential $O$-convergence `PaperLib.OMetric.OConverges`, $O$-Cauchyness
   `PaperLib.OMetric.IsOCauchy`, and $O$-completeness `PaperLib.OMetric.IsOComplete`.
2. **Bridges and sequential continuity**: embeddings of standard `MetricSpace` distances and
   Bakhtin–Czerwik $b$-metrics (`BMetric.IsBMetric`) into upward $O$-metrics, agreement of the
   induced topologies, $O$-convergence, $O$-Cauchyness, and $O$-completeness, the general
   implication from $O$-convergence to topological convergence, sequential continuity
   (`PaperLib.OMetric.seqContinuous_iff_eps_delta`), and canonical upward and downward witnesses.
3. **Upward reduction, $(E_1)$-$(E_2)$ metrizability, $(C_1)$-$(C_2)$ separation, and
   uniqueness**: upward normalization via $d_\xi(x, y) = a + |d(x, y) - a|$, transformation to
   `QuasiUniformity.IsMetricDist` and `Metric.weakMetricTopology` under $(E_1)$-$(E_2)$,
   openness of balls, Hausdorffness, and convergence equivalence under $(C_1)$-$(C_2)$, uniqueness
   of $O$-limits and Cauchyness under continuity of $o$ at $(a, a)$, and non-vacuity/separation
   witnesses.

## Main definitions

- `PaperLib.OMetric.IsOMetric`, `PaperLib.OMetric.IsUpward`, `PaperLib.OMetric.IsDownward`,
  `PaperLib.OMetric.IsUpwardOMetric`, `PaperLib.OMetric.IsDownwardOMetric`.
- `PaperLib.OMetric.openBall`, `PaperLib.OMetric.inducedTopology`, `PaperLib.OMetric.OConverges`,
  `PaperLib.OMetric.IsOCauchy`, `PaperLib.OMetric.IsOComplete`.

## Main results

- `PaperLib.OMetric.isOMetric_dist`, `PaperLib.OMetric.isUpwardOMetric_dist`,
  `PaperLib.OMetric.inducedTopology_dist_eq`, `PaperLib.OMetric.oConverges_dist_iff`,
  `PaperLib.OMetric.isOCauchy_dist_iff`, `PaperLib.OMetric.isOComplete_dist_iff`.
- `PaperLib.OMetric.isOMetric_of_isBMetric`, `PaperLib.OMetric.inducedTopology_bMetric_eq`,
  `PaperLib.OMetric.oConverges_bMetric_iff`, `PaperLib.OMetric.isOCauchy_bMetric_iff`,
  `PaperLib.OMetric.isOComplete_bMetric_iff`.
- `PaperLib.OMetric.IsOMetric.tendsto_inducedTopology_of_oConverges`,
  `PaperLib.OMetric.exists_upward_isOMetric_inducedTopology_eq`,
  `PaperLib.OMetric.isUpwardOMetric_iff_isMetricDist_of_transform`,
  `PaperLib.OMetric.inducedTopology_eq_weakMetricTopology_of_transform`,
  `PaperLib.OMetric.tendsto_inducedTopology_iff_oConverges_of_transform`,
  `PaperLib.OMetric.IsUpwardOMetric.isOpen_openBall_of_C1_C2`,
  `PaperLib.OMetric.IsUpwardOMetric.t2Space_inducedTopology_of_C1_C2`,
  `PaperLib.OMetric.IsUpwardOMetric.tendsto_inducedTopology_iff_oConverges_of_C1_C2`,
  `PaperLib.OMetric.IsUpwardOMetric.oConverges_unique`,
  `PaperLib.OMetric.IsDownwardOMetric.oConverges_unique`,
  `PaperLib.OMetric.IsUpwardOMetric.isOCauchy_of_oConverges`,
  `PaperLib.OMetric.seqContinuous_iff_eps_delta`.
- `PaperLib.OMetric.isUpwardOMetric_real_log_abs`,
  `PaperLib.OMetric.isDownwardOMetric_int_exp_neg_abs`,
  `PaperLib.OMetric.isUpwardOMetric_real_exp_abs`.

## References

- W. A. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  `doi:10.1007/978-3-319-10927-5`.
- H. O. Olaoluwa, A. O. Ige, and J. O. Olaleru, *O-metrics: new metric-types, polygon inequalities
  and fixed point theorems*, Arabian Journal of Mathematics (2025),
  `doi:10.1007/s40065-025-00493-4`.
- S. Czerwik, *Nonlinear set-valued contraction mappings in b-metric spaces*, Atti del Seminario
  Matematico e Fisico dell'Università di Modena **46** (1998), 263–276.
- T. Van An, N. Van Dũng, Z. Kadelburg, and S. Radenović, *Various generalizations of metric spaces
  and fixed point theorems*, Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales.
  Serie A. Matemáticas **109** (2014), 175–198, `doi:10.1007/s13398-014-0173-7`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.OMetric

/-! ### Core $O$-Metric Predicates -/

section CoreDefinitions

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is an *$O$-metric* on $X$ with respect to an
interval $I \subseteq [0, \infty)$, base value $a \in I$, and control function $o$ if $a \ge 0$,
$a \in I$, $I$ is nonnegative and order-connected, $o$ is nonnegative on $I \times I$,
$d$ maps into $I$, $d(x, y) = a \iff x = y$, $d$ is symmetric, and
$d(x, z) \le o(d(x, y), d(y, z))$ for all $x, y, z \in X$. -/
@[expose]
def IsOMetric (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (d : X → X → ℝ) : Prop :=
  0 ≤ a ∧ a ∈ I ∧ (∀ t ∈ I, 0 ≤ t) ∧ I.OrdConnected ∧
    (∀ u ∈ I, ∀ v ∈ I, 0 ≤ o u v) ∧ (∀ x y, d x y ∈ I) ∧
    (∀ x y, d x y = a ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x z ≤ o (d x y) (d y z)

/-- Definitional unfolding of `PaperLib.OMetric.IsOMetric`. -/
lemma isOMetric_def (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (d : X → X → ℝ) :
    IsOMetric I a o d =
      (0 ≤ a ∧ a ∈ I ∧ (∀ t ∈ I, 0 ≤ t) ∧ I.OrdConnected ∧
        (∀ u ∈ I, ∀ v ∈ I, 0 ≤ o u v) ∧ (∀ x y, d x y ∈ I) ∧
        (∀ x y, d x y = a ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x z ≤ o (d x y) (d y z)) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsOMetric`. -/
@[grind =]
lemma isOMetric_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} :
    IsOMetric I a o d ↔
      0 ≤ a ∧ a ∈ I ∧ (∀ t ∈ I, 0 ≤ t) ∧ I.OrdConnected ∧
        (∀ u ∈ I, ∀ v ∈ I, 0 ≤ o u v) ∧ (∀ x y, d x y ∈ I) ∧
        (∀ x y, d x y = a ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x z ≤ o (d x y) (d y z) := Iff.rfl

/-- The base value $a$ of an $O$-metric is nonnegative. -/
lemma IsOMetric.a_nonneg {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) : 0 ≤ a := hd.1

/-- The base value $a$ of an $O$-metric belongs to the value interval $I$. -/
lemma IsOMetric.a_mem {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) : a ∈ I := hd.2.1

/-- Every element of the value interval $I$ of an $O$-metric is nonnegative. -/
lemma IsOMetric.mem_nonneg {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) {t : ℝ} (ht : t ∈ I) : 0 ≤ t := hd.2.2.1 t ht

/-- The value set $I$ of an $O$-metric is order-connected (an interval). -/
lemma IsOMetric.ordConnected {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) : I.OrdConnected := hd.2.2.2.1

/-- The control function $o$ is nonnegative on $I \times I$. -/
lemma IsOMetric.o_nonneg {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) : 0 ≤ o u v :=
  hd.2.2.2.2.1 u hu v hv

/-- Every pairwise distance $d(x, y)$ belongs to $I$. -/
lemma IsOMetric.dist_mem {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (x y : X) : d x y ∈ I := hd.2.2.2.2.2.1 x y

/-- Every pairwise distance $d(x, y)$ is nonnegative. -/
lemma IsOMetric.dist_nonneg {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (x y : X) : 0 ≤ d x y := hd.mem_nonneg (hd.dist_mem x y)

/-- Point separation for an $O$-metric: $d(x, y) = a \iff x = y$. -/
lemma IsOMetric.eq_a_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) {x y : X} : d x y = a ↔ x = y := hd.2.2.2.2.2.2.1 x y

/-- Self-distance equals the base value $a$ in an $O$-metric space. -/
lemma IsOMetric.self {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (x : X) : d x x = a := hd.eq_a_iff.mpr rfl

/-- Distinctness from the base value for distinct points in an $O$-metric space. -/
lemma IsOMetric.ne_a_of_ne {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) {x y : X} (hxy : x ≠ y) : d x y ≠ a :=
  mt hd.eq_a_iff.mp hxy

/-- Symmetry of an $O$-metric. -/
lemma IsOMetric.symm {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (x y : X) : d x y = d y x := hd.2.2.2.2.2.2.2.1 x y

/-- Generalized triangle inequality $d(x, z) \le o(d(x, y), d(y, z))$ of an $O$-metric. -/
lemma IsOMetric.triangle {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (x y z : X) : d x z ≤ o (d x y) (d y z) :=
  hd.2.2.2.2.2.2.2.2 x y z

/-- An interval $I$ is *upward* at $a$ if $I \subseteq [a, \infty)$. -/
@[expose]
def IsUpward (I : Set ℝ) (a : ℝ) : Prop := I ⊆ Set.Ici a

/-- Definitional unfolding of `PaperLib.OMetric.IsUpward`. -/
lemma isUpward_def (I : Set ℝ) (a : ℝ) : IsUpward I a = (I ⊆ Set.Ici a) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsUpward`. -/
@[simp, grind =]
lemma isUpward_iff {I : Set ℝ} {a : ℝ} : IsUpward I a ↔ I ⊆ Set.Ici a := Iff.rfl

/-- Every element of an upward interval at $a$ satisfies $a \le t$. -/
lemma IsUpward.le_of_mem {I : Set ℝ} {a : ℝ} (hI : IsUpward I a) {t : ℝ} (ht : t ∈ I) :
    a ≤ t := hI ht

/-- An interval $I$ is *downward* at $a$ if $I \subseteq (-\infty, a]$. -/
@[expose]
def IsDownward (I : Set ℝ) (a : ℝ) : Prop := I ⊆ Set.Iic a

/-- Definitional unfolding of `PaperLib.OMetric.IsDownward`. -/
lemma isDownward_def (I : Set ℝ) (a : ℝ) : IsDownward I a = (I ⊆ Set.Iic a) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsDownward`. -/
@[simp, grind =]
lemma isDownward_iff {I : Set ℝ} {a : ℝ} : IsDownward I a ↔ I ⊆ Set.Iic a := Iff.rfl

/-- Every element of a downward interval at $a$ satisfies $t \le a$. -/
lemma IsDownward.le_of_mem {I : Set ℝ} {a : ℝ} (hI : IsDownward I a) {t : ℝ} (ht : t ∈ I) :
    t ≤ a := hI ht

/-- An $O$-metric $d$ is *upward* if its value interval satisfies $I \subseteq [a, \infty)$. -/
@[expose]
def IsUpwardOMetric (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (d : X → X → ℝ) : Prop :=
  IsOMetric I a o d ∧ IsUpward I a

/-- Definitional unfolding of `PaperLib.OMetric.IsUpwardOMetric`. -/
lemma isUpwardOMetric_def (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (d : X → X → ℝ) :
    IsUpwardOMetric I a o d = (IsOMetric I a o d ∧ IsUpward I a) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsUpwardOMetric`. -/
@[simp, grind =]
lemma isUpwardOMetric_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} :
    IsUpwardOMetric I a o d ↔ IsOMetric I a o d ∧ IsUpward I a := Iff.rfl

/-- Underlying `PaperLib.OMetric.IsOMetric` of an upward $O$-metric. -/
lemma IsUpwardOMetric.isOMetric {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsUpwardOMetric I a o d) : IsOMetric I a o d := hd.1

/-- Upwardness of the value interval of an upward $O$-metric. -/
lemma IsUpwardOMetric.isUpward {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsUpwardOMetric I a o d) : IsUpward I a := hd.2

/-- In an upward $O$-metric space, every distance satisfies $a \le d(x, y)$. -/
lemma IsUpwardOMetric.a_le_dist {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsUpwardOMetric I a o d) (x y : X) : a ≤ d x y :=
  hd.isUpward.le_of_mem (hd.isOMetric.dist_mem x y)

/-- In an upward $O$-metric space, distinct points satisfy $a < d(x, y)$. -/
lemma IsUpwardOMetric.a_lt_dist_of_ne {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsUpwardOMetric I a o d) {x y : X} (hxy : x ≠ y) : a < d x y :=
  lt_of_le_of_ne (hd.a_le_dist x y) (hd.isOMetric.ne_a_of_ne hxy).symm

/-- An $O$-metric $d$ is *downward* if its value interval satisfies $I \subseteq (-\infty, a]$. -/
@[expose]
def IsDownwardOMetric (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (d : X → X → ℝ) : Prop :=
  IsOMetric I a o d ∧ IsDownward I a

/-- Definitional unfolding of `PaperLib.OMetric.IsDownwardOMetric`. -/
lemma isDownwardOMetric_def (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (d : X → X → ℝ) :
    IsDownwardOMetric I a o d = (IsOMetric I a o d ∧ IsDownward I a) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsDownwardOMetric`. -/
@[simp, grind =]
lemma isDownwardOMetric_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} :
    IsDownwardOMetric I a o d ↔ IsOMetric I a o d ∧ IsDownward I a := Iff.rfl

/-- Underlying `PaperLib.OMetric.IsOMetric` of a downward $O$-metric. -/
lemma IsDownwardOMetric.isOMetric {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsDownwardOMetric I a o d) : IsOMetric I a o d := hd.1

/-- Downwardness of the value interval of a downward $O$-metric. -/
lemma IsDownwardOMetric.isDownward {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsDownwardOMetric I a o d) : IsDownward I a := hd.2

/-- In a downward $O$-metric space, every distance satisfies $d(x, y) \le a$. -/
lemma IsDownwardOMetric.dist_le_a {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsDownwardOMetric I a o d) (x y : X) : d x y ≤ a :=
  hd.isDownward.le_of_mem (hd.isOMetric.dist_mem x y)

/-- In a downward $O$-metric space, distinct points satisfy $d(x, y) < a$. -/
lemma IsDownwardOMetric.dist_lt_a_of_ne {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsDownwardOMetric I a o d) {x y : X} (hxy : x ≠ y) : d x y < a :=
  lt_of_le_of_ne (hd.dist_le_a x y) (hd.isOMetric.ne_a_of_ne hxy)

end CoreDefinitions

/-! ### Open Balls, Induced Topology, Convergence, Cauchyness, and $O$-Completeness -/

section BallsTopologySequences

variable {X : Type*}

/-- The open $O$-ball $B_d(x, r) = \{y \in X \mid |d(x, y) - a| < r\}$. -/
@[expose]
def openBall (d : X → X → ℝ) (a : ℝ) (x : X) (r : ℝ) : Set X := {y | |d x y - a| < r}

/-- Definitional unfolding of `PaperLib.OMetric.openBall`. -/
lemma openBall_def (d : X → X → ℝ) (a : ℝ) (x : X) (r : ℝ) :
    openBall d a x r = {y | |d x y - a| < r} := rfl

/-- Membership criterion for `PaperLib.OMetric.openBall`. -/
@[simp, grind =]
lemma mem_openBall_iff {d : X → X → ℝ} {a : ℝ} {x y : X} {r : ℝ} :
    y ∈ openBall d a x r ↔ |d x y - a| < r := Iff.rfl

/-- Radius monotonicity for `PaperLib.OMetric.openBall`. -/
lemma openBall_subset_openBall {d : X → X → ℝ} {a : ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    openBall d a x r₁ ⊆ openBall d a x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hr

/-- Every center lies in its open $O$-ball of strictly positive radius. -/
lemma IsOMetric.mem_openBall_self {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (x : X) {r : ℝ} (hr : 0 < r) : x ∈ openBall d a x r := by
  simpa [hd.self x] using hr

/-- Simplified ball membership $y \in B_d(x, r) \iff d(x, y) < a + r$ for upward $O$-metrics. -/
lemma IsUpwardOMetric.mem_openBall_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsUpwardOMetric I a o d) {x y : X} {r : ℝ} :
    y ∈ openBall d a x r ↔ d x y < a + r := by
  rw [PaperLib.OMetric.mem_openBall_iff, abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist x y)),
    sub_lt_iff_lt_add']

/-- Simplified ball membership $y \in B_d(x, r) \iff a - r < d(x, y)$ for downward $O$-metrics. -/
lemma IsDownwardOMetric.mem_openBall_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsDownwardOMetric I a o d) {x y : X} {r : ℝ} :
    y ∈ openBall d a x r ↔ a - r < d x y := by
  rw [PaperLib.OMetric.mem_openBall_iff, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hd.dist_le_a x y)), sub_lt_iff_lt_add']
  constructor <;> intro h <;> linarith

/-- The topology $\tau_{d, a}$ induced by $O$-balls: a set $A \subseteq X$ is open iff every
$x \in A$ admits some $r > 0$ with $B_d(x, r) \subseteq A$. -/
@[expose, instance_reducible]
def inducedTopology (d : X → X → ℝ) (a : ℝ) : TopologicalSpace X where
  IsOpen A := ∀ x ∈ A, ∃ r > 0, openBall d a x r ⊆ A
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter := by
    intro A B hA hB x ⟨hxA, hxB⟩
    rcases hA x hxA with ⟨r₁, hr₁, hsub₁⟩
    rcases hB x hxB with ⟨r₂, hr₂, hsub₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, subset_inter
      ((openBall_subset_openBall (min_le_left _ _)).trans hsub₁)
      ((openBall_subset_openBall (min_le_right _ _)).trans hsub₂)⟩
  isOpen_sUnion := by
    intro S hS x ⟨A, hAS, hxA⟩
    rcases hS A hAS x hxA with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hAS)⟩

/-- Openness characterization in `PaperLib.OMetric.inducedTopology`. -/
lemma isOpen_inducedTopology_iff {d : X → X → ℝ} {a : ℝ} {A : Set X} :
    @IsOpen X (inducedTopology d a) A ↔ ∀ x ∈ A, ∃ r > 0, openBall d a x r ⊆ A := Iff.rfl

/-- Every neighborhood of $x$ in `PaperLib.OMetric.inducedTopology d a` contains an open $O$-ball
of positive radius around $x$. -/
theorem exists_openBall_subset_of_mem_nhds_inducedTopology {d : X → X → ℝ} {a : ℝ} {x : X}
    {U : Set X} (hU : U ∈ @nhds X (inducedTopology d a) x) :
    ∃ r > 0, openBall d a x r ⊆ U := by
  rcases (@mem_nhds_iff X (inducedTopology d a) x U).mp hU with ⟨V, hVU, hVopen, hxV⟩
  rcases isOpen_inducedTopology_iff.mp hVopen x hxV with ⟨r, hr, hball⟩
  exact ⟨r, hr, hball.trans hVU⟩

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ *$O$-converges* to $l \in X$ with respect to $(d, a)$ if
$d(x_n, l) \to a$ as $n \to \infty$. -/
@[expose]
def OConverges (d : X → X → ℝ) (a : ℝ) (x : ℕ → X) (l : X) : Prop :=
  Filter.Tendsto (fun n ↦ d (x n) l) Filter.atTop (nhds a)

/-- Definitional unfolding of `PaperLib.OMetric.OConverges`. -/
lemma oConverges_def (d : X → X → ℝ) (a : ℝ) (x : ℕ → X) (l : X) :
    OConverges d a x l = Filter.Tendsto (fun n ↦ d (x n) l) Filter.atTop (nhds a) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.OConverges`. -/
@[simp, grind =]
lemma oConverges_iff {d : X → X → ℝ} {a : ℝ} {x : ℕ → X} {l : X} :
    OConverges d a x l ↔ Filter.Tendsto (fun n ↦ d (x n) l) Filter.atTop (nhds a) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of $O$-convergence. -/
theorem oConverges_iff_eps {d : X → X → ℝ} {a : ℝ} {x : ℕ → X} {l : X} :
    OConverges d a x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |d (x n) l - a| < ε := by
  rw [oConverges_iff, Metric.tendsto_atTop]
  simp only [Real.dist_eq]

/-- Every constant sequence $O$-converges to its constant value in an $O$-metric space. -/
theorem IsOMetric.oConverges_const {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (c : X) : OConverges d a (fun _ ↦ c) c := by
  rw [oConverges_iff]
  simp [hd.self c]

/-- Shifting a sequence by $k$ steps preserves $O$-convergence. -/
theorem OConverges.shift {d : X → X → ℝ} {a : ℝ} {x : ℕ → X} {l : X}
    (hx : OConverges d a x l) (k : ℕ) : OConverges d a (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- Every subsequence along $\varphi : \mathbb{N} \to \mathbb{N}$ tending to $+\infty$ of an
$O$-convergent sequence $O$-converges to the same limit. -/
theorem OConverges.subseq {d : X → X → ℝ} {a : ℝ} {x : ℕ → X} {l : X}
    (hx : OConverges d a x l) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    OConverges d a (x ∘ φ) l :=
  hx.comp hφ

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *$O$-Cauchy* with respect to $(d, a)$ if
$d(x_m, x_n) \to a$ as $(m, n) \to \infty$ along `Filter.atTop` on
$\mathbb{N} \times \mathbb{N}$. -/
@[expose]
def IsOCauchy (d : X → X → ℝ) (a : ℝ) (x : ℕ → X) : Prop :=
  Filter.Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) Filter.atTop (nhds a)

/-- Definitional unfolding of `PaperLib.OMetric.IsOCauchy`. -/
lemma isOCauchy_def (d : X → X → ℝ) (a : ℝ) (x : ℕ → X) :
    IsOCauchy d a x =
      Filter.Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) Filter.atTop (nhds a) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsOCauchy`. -/
@[simp, grind =]
lemma isOCauchy_iff {d : X → X → ℝ} {a : ℝ} {x : ℕ → X} :
    IsOCauchy d a x ↔
      Filter.Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) Filter.atTop (nhds a) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of $O$-Cauchy sequences. -/
theorem isOCauchy_iff_eps {d : X → X → ℝ} {a : ℝ} {x : ℕ → X} :
    IsOCauchy d a x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |d (x m) (x n) - a| < ε := by
  rw [isOCauchy_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨max N.1 N.2, fun m hm n hn ↦ ?_⟩
    have hle : N ≤ (m, n) := ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
    simpa [Real.dist_eq] using hN (m, n) hle
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    simpa [Real.dist_eq] using hN p.1 hp.1 p.2 hp.2

/-- Every constant sequence is $O$-Cauchy in an $O$-metric space. -/
theorem IsOMetric.isOCauchy_const {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    (hd : IsOMetric I a o d) (c : X) : IsOCauchy d a (fun _ ↦ c) := by
  rw [isOCauchy_iff]
  simp [hd.self c]

/-- A pair $(d, a)$ on $X$ is *$O$-complete* if a sequence is $O$-Cauchy if and only if it
$O$-converges to some point of $X$. -/
@[expose]
def IsOComplete (d : X → X → ℝ) (a : ℝ) : Prop :=
  ∀ x : ℕ → X, IsOCauchy d a x ↔ ∃ l : X, OConverges d a x l

/-- Definitional unfolding of `PaperLib.OMetric.IsOComplete`. -/
lemma isOComplete_def (d : X → X → ℝ) (a : ℝ) :
    IsOComplete d a = (∀ x : ℕ → X, IsOCauchy d a x ↔ ∃ l : X, OConverges d a x l) := rfl

/-- Unfolding characterization of `PaperLib.OMetric.IsOComplete`. -/
@[grind =]
lemma isOComplete_iff {d : X → X → ℝ} {a : ℝ} :
    IsOComplete d a ↔ ∀ x : ℕ → X, IsOCauchy d a x ↔ ∃ l : X, OConverges d a x l := Iff.rfl

end BallsTopologySequences

/-! ### Bridges to `MetricSpace` and `BMetric` -/

section Bridges

variable {X : Type*}

/-- Every `MetricSpace` distance is an $O$-metric on $[0, \infty)$ with base value $0$ and
control $o(u, v) = u + v$. -/
theorem isOMetric_dist [MetricSpace X] :
    IsOMetric (Set.Ici 0) 0 (· + ·) (dist : X → X → ℝ) := by
  refine ⟨le_rfl, le_rfl, fun _ ht ↦ ht, Set.ordConnected_Ici, fun _ hu _ hv ↦ add_nonneg hu hv,
    fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ ?_⟩
  exact dist_triangle x y z

/-- Every `MetricSpace` distance is an upward $O$-metric on $[0, \infty)$ with $a = 0$ and
$o(u, v) = u + v$. -/
theorem isUpwardOMetric_dist [MetricSpace X] :
    IsUpwardOMetric (Set.Ici 0) 0 (· + ·) (dist : X → X → ℝ) :=
  ⟨isOMetric_dist, Subset.rfl⟩

/-- On a `MetricSpace`, `PaperLib.OMetric.inducedTopology dist 0` coincides with the metric
topology. -/
theorem inducedTopology_dist_eq [MetricSpace X] :
    inducedTopology (dist : X → X → ℝ) 0 = (inferInstance : TopologicalSpace X) := by
  ext A
  rw [isOpen_inducedTopology_iff, Metric.isOpen_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hball : openBall (dist : X → X → ℝ) 0 x r = Metric.ball x r := by
    ext y
    simp [PaperLib.OMetric.mem_openBall_iff, Metric.mem_ball, dist_comm,
      abs_of_nonneg dist_nonneg]
  rw [hball]

/-- On a `MetricSpace`, `PaperLib.OMetric.OConverges dist 0` agrees with topological filter
convergence. -/
theorem oConverges_dist_iff [MetricSpace X] {x : ℕ → X} {l : X} :
    OConverges (dist : X → X → ℝ) 0 x l ↔ Filter.Tendsto x Filter.atTop (nhds l) :=
  tendsto_iff_dist_tendsto_zero.symm

/-- On a `MetricSpace`, `PaperLib.OMetric.IsOCauchy dist 0` agrees with `CauchySeq`. -/
theorem isOCauchy_dist_iff [MetricSpace X] {x : ℕ → X} :
    IsOCauchy (dist : X → X → ℝ) 0 x ↔ CauchySeq x := by
  rw [isOCauchy_iff_eps, Metric.cauchySeq_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    forall₂_congr fun m _ ↦ forall₂_congr fun n _ ↦ ?_
  rw [sub_zero, abs_of_nonneg dist_nonneg]

/-- On a `MetricSpace`, `PaperLib.OMetric.IsOComplete dist 0` agrees with `CompleteSpace X`. -/
theorem isOComplete_dist_iff [MetricSpace X] :
    IsOComplete (dist : X → X → ℝ) 0 ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    rcases (h x).mp (isOCauchy_dist_iff.mpr hx) with ⟨l, hl⟩
    exact ⟨l, oConverges_dist_iff.mp hl⟩
  · intro h x
    have hcomp : CompleteSpace X := h
    constructor
    · intro hx
      rcases cauchySeq_tendsto_of_complete (isOCauchy_dist_iff.mp hx) with ⟨l, hl⟩
      exact ⟨l, oConverges_dist_iff.mpr hl⟩
    · rintro ⟨l, hl⟩
      exact isOCauchy_dist_iff.mpr (oConverges_dist_iff.mp hl).cauchySeq

/-- Every Bakhtin–Czerwik $b$-metric with constant $s$ is an upward $O$-metric on $[0, \infty)$
with base value $0$ and control $o(u, v) = s (u + v)$. -/
theorem isOMetric_of_isBMetric {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    IsUpwardOMetric (Set.Ici 0) 0 (fun u v ↦ s * (u + v)) d := by
  refine ⟨⟨le_rfl, le_rfl, fun _ ht ↦ ht, Set.ordConnected_Ici,
    fun u hu v hv ↦ mul_nonneg hd.s_nonneg (add_nonneg hu hv),
    hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm, fun x y z ↦ hd.triangle x z y⟩, Subset.rfl⟩

/-- For any $b$-metric $d$, `PaperLib.OMetric.inducedTopology d 0` coincides with
`BMetric.inducedTopology d`. -/
theorem inducedTopology_bMetric_eq {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    inducedTopology d 0 = BMetric.inducedTopology d := by
  ext A
  rw [isOpen_inducedTopology_iff, BMetric.isOpen_inducedTopology_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hball : openBall d 0 x r = BMetric.bBall d x r := by
    ext y
    simp [PaperLib.OMetric.mem_openBall_iff, BMetric.mem_bBall_iff,
      abs_of_nonneg (hd.nonneg x y)]
  rw [hball]

/-- For any function $d$, `PaperLib.OMetric.OConverges d 0` coincides with
`BMetric.ConvergesTo d`. -/
theorem oConverges_bMetric_iff {d : X → X → ℝ} {x : ℕ → X} {l : X} :
    OConverges d 0 x l ↔ BMetric.ConvergesTo d x l := Iff.rfl

/-- For any $b$-metric $d$, `PaperLib.OMetric.IsOCauchy d 0` coincides with
`BMetric.IsCauchySeq d`. -/
theorem isOCauchy_bMetric_iff {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {x : ℕ → X} :
    IsOCauchy d 0 x ↔ BMetric.IsCauchySeq d x := by
  rw [isOCauchy_iff_eps, BMetric.isCauchySeq_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    forall₂_congr fun m _ ↦ forall₂_congr fun n _ ↦ ?_
  rw [sub_zero, abs_of_nonneg (hd.nonneg _ _)]

/-- For any $b$-metric $d$, `PaperLib.OMetric.IsOComplete d 0` coincides with
`BMetric.IsComplete d`. -/
theorem isOComplete_bMetric_iff {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    IsOComplete d 0 ↔ BMetric.IsComplete d := by
  constructor
  · intro h x hx
    rcases (h x).mp ((isOCauchy_bMetric_iff hd).mpr hx) with ⟨l, hl⟩
    exact ⟨l, oConverges_bMetric_iff.mp hl⟩
  · intro h x
    constructor
    · intro hx
      rcases h x ((isOCauchy_bMetric_iff hd).mp hx) with ⟨l, hl⟩
      exact ⟨l, oConverges_bMetric_iff.mpr hl⟩
    · rintro ⟨l, hl⟩
      exact (isOCauchy_bMetric_iff hd).mpr
        (hd.isCauchySeq_of_convergesTo (oConverges_bMetric_iff.mp hl))

end Bridges

/-! ### Topological Convergence, Upward Reduction, and Sequential Continuity -/

section CoreSectionTwo

variable {X : Type*}

/-- Every $O$-convergent sequence in an $O$-metric space converges in the induced ball topology
`PaperLib.OMetric.inducedTopology d a`. -/
theorem IsOMetric.tendsto_inducedTopology_of_oConverges
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsOMetric I a o d)
    {x : ℕ → X} {l : X} (hx : OConverges d a x l) :
    Filter.Tendsto x Filter.atTop (@nhds X (inducedTopology d a) l) := by
  let : TopologicalSpace X := inducedTopology d a
  rw [tendsto_nhds]
  intro U hU hlU
  rcases isOpen_inducedTopology_iff.mp hU l hlU with ⟨r, hr, hball⟩
  rcases oConverges_iff_eps.mp hx r hr with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hball ?_⟩
  rw [mem_openBall_iff, hd.symm l (x n)]
  exact hN n hn

/-- Open balls of `d_ξ(x, y) = a + |d(x, y) - a|` agree identically with open balls of `d`. -/
private lemma openBall_upwardAbs (d : X → X → ℝ) (a : ℝ) (x : X) (r : ℝ) :
    openBall (fun u v ↦ a + |d u v - a|) a x r = openBall d a x r := by
  ext y
  simp [mem_openBall_iff]

/-- Every $O$-metric $(I, a, o, d)$ admits an upward $O$-metric on $[a, \infty)$ with the same
base value $a$, explicit distance $d_\xi(x, y) = a + |d(x, y) - a|$, and identical induced
topology. -/
theorem exists_upward_isOMetric_inducedTopology_eq
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsOMetric I a o d) :
    ∃ ξ : ℝ → ℝ → ℝ, ∃ d_ξ : X → X → ℝ,
      (∀ x y, d_ξ x y = a + |d x y - a|) ∧
      IsUpwardOMetric (Set.Ici a) a ξ d_ξ ∧
      inducedTopology d_ξ a = inducedTopology d a := by
  classical
  let tildeO : ℝ → ℝ → ℝ := fun u v ↦ if u ∈ I ∧ v ∈ I then o u v else 0
  let ξ : ℝ → ℝ → ℝ := fun u v ↦
    max (2 * a) (max (tildeO u v)
      (max (tildeO u (2 * a - v))
        (max (tildeO (2 * a - u) v) (tildeO (2 * a - u) (2 * a - v)))))
  let d_ξ : X → X → ℝ := fun x y ↦ a + |d x y - a|
  have hξ_nonneg : ∀ u v : ℝ, 0 ≤ ξ u v := fun u v ↦
    le_trans (by linarith [hd.a_nonneg]) (le_max_left _ _)
  have htilde_le : ∀ u v : ℝ, tildeO u v ≤ ξ u v := fun u v ↦
    (le_max_left _ _).trans (le_max_right _ _)
  have htilde_lr : ∀ u v : ℝ, tildeO u (2 * a - v) ≤ ξ u v := fun u v ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have htilde_rl : ∀ u v : ℝ, tildeO (2 * a - u) v ≤ ξ u v := fun u v ↦
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have htilde_rr : ∀ u v : ℝ, tildeO (2 * a - u) (2 * a - v) ≤ ξ u v := fun u v ↦
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have htri : ∀ x y z : X, d_ξ x z ≤ ξ (d_ξ x y) (d_ξ y z) := by
    intro x y z
    have hxy_mem : d x y ∈ I := hd.dist_mem x y
    have hyz_mem : d y z ∈ I := hd.dist_mem y z
    have ho_le : o (d x y) (d y z) ≤ ξ (d_ξ x y) (d_ξ y z) := by
      have hxy_case : d x y = d_ξ x y ∨ d x y = 2 * a - d_ξ x y := by
        rcases le_total a (d x y) with hle | hge
        · left; dsimp [d_ξ]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        · right; dsimp [d_ξ]; rw [abs_of_nonpos (sub_nonpos.mpr hge)]; ring
      have hyz_case : d y z = d_ξ y z ∨ d y z = 2 * a - d_ξ y z := by
        rcases le_total a (d y z) with hle | hge
        · left; dsimp [d_ξ]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        · right; dsimp [d_ξ]; rw [abs_of_nonpos (sub_nonpos.mpr hge)]; ring
      rcases hxy_case with hxy | hxy <;> rcases hyz_case with hyz | hyz
      · have h1 := htilde_le (d_ξ x y) (d_ξ y z)
        simpa [tildeO, ← hxy, ← hyz, hxy_mem, hyz_mem] using h1
      · have h1 := htilde_lr (d_ξ x y) (d_ξ y z)
        simpa [tildeO, ← hxy, ← hyz, hxy_mem, hyz_mem] using h1
      · have h1 := htilde_rl (d_ξ x y) (d_ξ y z)
        simpa [tildeO, ← hxy, ← hyz, hxy_mem, hyz_mem] using h1
      · have h1 := htilde_rr (d_ξ x y) (d_ξ y z)
        simpa [tildeO, ← hxy, ← hyz, hxy_mem, hyz_mem] using h1
    rcases le_total a (d x z) with hle | hge
    · have hdxz : d_ξ x z = d x z := by
        dsimp [d_ξ]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      rw [hdxz]
      exact (hd.triangle x y z).trans ho_le
    · have hdxz : d_ξ x z = 2 * a - d x z := by
        dsimp [d_ξ]; rw [abs_of_nonpos (sub_nonpos.mpr hge)]; ring
      rw [hdxz]
      have h2a : 2 * a - d x z ≤ 2 * a := by linarith [hd.dist_nonneg x z]
      exact h2a.trans (le_max_left _ _)
  have htop : inducedTopology d_ξ a = inducedTopology d a := by
    ext A
    simp only [isOpen_inducedTopology_iff]
    refine forall₂_congr fun x _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
    rw [openBall_upwardAbs]
  refine ⟨ξ, d_ξ, fun _ _ ↦ rfl, ⟨⟨hd.a_nonneg, le_rfl, fun _ ht ↦ hd.a_nonneg.trans ht,
    Set.ordConnected_Ici, fun u _ v _ ↦ hξ_nonneg u v,
    fun x y ↦ show a ≤ a + |d x y - a| by linarith [abs_nonneg (d x y - a)],
    fun x y ↦ ?_, fun x y ↦ ?_, htri⟩, Subset.rfl⟩, htop⟩
  · dsimp [d_ξ]
    rw [add_eq_left, abs_eq_zero, sub_eq_zero]
    exact hd.eq_a_iff
  · dsimp [d_ξ]
    rw [hd.symm x y]

/-- Sequential continuity at $x_0$ with respect to $O$-convergence is equivalent to the
$\varepsilon$-$\delta$ ball condition. -/
theorem seqContinuous_iff_eps_delta {X₁ X₂ : Type*}
    {d₁ : X₁ → X₁ → ℝ} {a : ℝ} {d₂ : X₂ → X₂ → ℝ} {b : ℝ}
    {f : X₁ → X₂} {x₀ : X₁} :
    (∀ x : ℕ → X₁, OConverges d₁ a x x₀ → OConverges d₂ b (f ∘ x) (f x₀)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X₁, |d₁ x x₀ - a| < δ → |d₂ (f x) (f x₀) - b| < ε := by
  constructor
  · intro hseq ε hε
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ x : X₁,
        |d₁ x x₀ - a| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |d₂ (f x) (f x₀) - b| :=
      fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose x hx1 hx2 using hex
    have hconv : OConverges d₁ a x x₀ := by
      rw [oConverges_iff_eps]
      intro δ hδ
      rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hmul := (div_lt_iff₀ hδ).mp (by linarith : 1 / δ < (n : ℝ) + 1)
        linarith
      exact (hx1 n).trans hlt
    rcases oConverges_iff_eps.mp (hseq x hconv) ε hε with ⟨N, hN⟩
    have hlt := hN N le_rfl
    dsimp only [Function.comp_apply] at hlt
    linarith [hx2 N]
  · intro heps x hx
    rw [oConverges_iff_eps] at hx ⊢
    intro ε hε
    rcases heps ε hε with ⟨δ, hδ, hmap⟩
    rcases hx δ hδ with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hmap (x n) (hN n hn)⟩

/-- Upward $O$-metric variant of `PaperLib.OMetric.seqContinuous_iff_eps_delta` without absolute
values. -/
theorem IsUpwardOMetric.seqContinuous_iff_eps_delta {X₁ X₂ : Type*}
    {I₁ : Set ℝ} {a : ℝ} {o₁ : ℝ → ℝ → ℝ} {d₁ : X₁ → X₁ → ℝ}
    {I₂ : Set ℝ} {b : ℝ} {o₂ : ℝ → ℝ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (hd₁ : IsUpwardOMetric I₁ a o₁ d₁) (hd₂ : IsUpwardOMetric I₂ b o₂ d₂)
    {f : X₁ → X₂} {x₀ : X₁} :
    (∀ x : ℕ → X₁, OConverges d₁ a x x₀ → OConverges d₂ b (f ∘ x) (f x₀)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X₁, d₁ x x₀ < a + δ → d₂ (f x) (f x₀) < b + ε := by
  rw [PaperLib.OMetric.seqContinuous_iff_eps_delta]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_
  have h1 : |d₁ x x₀ - a| < δ ↔ d₁ x x₀ < a + δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hd₁.a_le_dist x x₀)), sub_lt_iff_lt_add']
  have h2 : |d₂ (f x) (f x₀) - b| < ε ↔ d₂ (f x) (f x₀) < b + ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hd₂.a_le_dist (f x) (f x₀))), sub_lt_iff_lt_add']
  rw [h1, h2]

end CoreSectionTwo

/-! ### Metrizability via $(E_1)$-$(E_2)$, $(C_1)$-$(C_2)$ Separation, and Uniqueness -/

section MetrizabilityAndSeparation

variable {X : Type*}

/-- Forward $(E_1)$-$(E_2)$ metrizability bridge: pulling back an upward $O$-metric along a
strictly monotone additive transform $\lambda : [a, \infty) \to [0, \infty)$ with $\lambda(a) = 0$
yields a metric distance `QuasiUniformity.IsMetricDist`. -/
theorem IsUpwardOMetric.isMetricDist_comp
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {lam : ℝ → ℝ}
    (hd : IsUpwardOMetric I a o d)
    (hmono : StrictMonoOn lam (Set.Ici a)) (hla : lam a = 0)
    (hadd : ∀ u ∈ I, ∀ v ∈ I, lam (o u v) = lam u + lam v) :
    QuasiUniformity.IsMetricDist (fun x y ↦ lam (d x y)) := by
  refine ⟨⟨⟨⟨fun x y ↦ ?_, fun x ↦ by simp [hd.isOMetric.self x, hla]⟩,
    fun x y z ↦ ?_⟩, fun x y ↦ by dsimp only; rw [hd.isOMetric.symm x y]⟩, fun x y hxy ↦ ?_⟩
  · calc
      0 = lam a := hla.symm
      _ ≤ lam (d x y) := hmono.monotoneOn le_rfl (hd.a_le_dist x y) (hd.a_le_dist x y)
  · have hxz : a ≤ d x z := hd.a_le_dist x z
    have ho : a ≤ o (d x y) (d y z) := hxz.trans (hd.isOMetric.triangle x y z)
    calc
      lam (d x z) ≤ lam (o (d x y) (d y z)) :=
        hmono.monotoneOn hxz ho (hd.isOMetric.triangle x y z)
      _ = lam (d x y) + lam (d y z) :=
        hadd (d x y) (hd.isOMetric.dist_mem x y) (d y z) (hd.isOMetric.dist_mem y z)
  · have heq : lam (d x y) = lam a := hxy.trans hla.symm
    exact hd.isOMetric.eq_a_iff.mp (hmono.injOn (hd.a_le_dist x y) le_rfl heq)

/-- Backward $(E_1)$-$(E_2)$ metrizability bridge on a general upward interval $I$. -/
theorem IsUpwardOMetric.of_isMetricDist
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {lam : ℝ → ℝ}
    (ha : 0 ≤ a) (haI : a ∈ I) (hI_ord : I.OrdConnected) (hI_up : IsUpward I a)
    (hd_mem : ∀ x y, d x y ∈ I)
    (hmono : StrictMonoOn lam (Set.Ici a)) (hla : lam a = 0)
    (ho_ge : ∀ u ∈ I, ∀ v ∈ I, a ≤ o u v)
    (hadd : ∀ u ∈ I, ∀ v ∈ I, lam (o u v) = lam u + lam v)
    (hmet : QuasiUniformity.IsMetricDist (fun x y ↦ lam (d x y))) :
    IsUpwardOMetric I a o d := by
  refine ⟨⟨ha, haI, fun _ ht ↦ ha.trans (hI_up ht), hI_ord,
    fun u hu v hv ↦ ha.trans (ho_ge u hu v hv), hd_mem, fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩, hI_up⟩
  · constructor
    · intro hxy
      exact hmet.eq_of_eq_zero (by rw [hxy, hla])
    · rintro rfl
      have h0 : lam (d x x) = lam a :=
        (hmet.isPseudometric.isQuasiPseudometric.isPremetric.self x).trans hla.symm
      exact hmono.injOn (hI_up (hd_mem x x)) le_rfl h0
  · exact hmono.injOn (hI_up (hd_mem x y)) (hI_up (hd_mem y x)) (hmet.isPseudometric.symm x y)
  · have htri : lam (d x z) ≤ lam (o (d x y) (d y z)) := by
      rw [hadd (d x y) (hd_mem x y) (d y z) (hd_mem y z)]
      exact hmet.isPseudometric.isQuasiPseudometric.triangle x y z
    exact (hmono.le_iff_le (hI_up (hd_mem x z)) (ho_ge _ (hd_mem x y) _ (hd_mem y z))).mp htri

/-- Bidirectional $(E_1)$-$(E_2)$ characterization on $[a, \infty)$: under `0 ≤ a`, `a ≤ d`, and
$(E_1)$-$(E_2)$ for $\lambda$ on $[a, \infty)$, `IsUpwardOMetric (Set.Ici a) a o d` holds iff
$\lambda \circ d$ is a metric distance `QuasiUniformity.IsMetricDist`. -/
theorem isUpwardOMetric_iff_isMetricDist_of_transform
    {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {lam : ℝ → ℝ}
    (ha : 0 ≤ a) (hd_ge : ∀ x y, a ≤ d x y)
    (hmono : StrictMonoOn lam (Set.Ici a)) (hla : lam a = 0)
    (ho_ge : ∀ u ≥ a, ∀ v ≥ a, a ≤ o u v)
    (hadd : ∀ u ≥ a, ∀ v ≥ a, lam (o u v) = lam u + lam v) :
    IsUpwardOMetric (Set.Ici a) a o d ↔
      QuasiUniformity.IsMetricDist (fun x y ↦ lam (d x y)) :=
  ⟨fun hd ↦ hd.isMetricDist_comp hmono hla fun u hu v hv ↦ hadd u hu v hv,
    fun hmet ↦ IsUpwardOMetric.of_isMetricDist ha le_rfl Set.ordConnected_Ici Subset.rfl
      hd_ge hmono hla (fun u hu v hv ↦ ho_ge u hu v hv) (fun u hu v hv ↦ hadd u hu v hv) hmet⟩

/-- Under $(E_1)$ and right-continuity of $\lambda$ at $a$ from $[a, \infty)$,
`PaperLib.OMetric.inducedTopology d a` coincides with
`Metric.weakMetricTopology (fun x y ↦ lam (d x y))`. -/
theorem inducedTopology_eq_weakMetricTopology_of_transform
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {lam : ℝ → ℝ}
    (hd : IsUpwardOMetric I a o d)
    (hmono : StrictMonoOn lam (Set.Ici a)) (hla : lam a = 0)
    (hrc : Filter.Tendsto lam (nhdsWithin a (Set.Ici a)) (nhds 0)) :
    inducedTopology d a = Metric.weakMetricTopology (fun x y ↦ lam (d x y)) := by
  ext A
  rw [isOpen_inducedTopology_iff, Metric.isOpen_weakMetricTopology_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨r, hr, hsub⟩ ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · have hpos : 0 < lam (a + r) := by
      rw [← hla]
      exact hmono le_rfl (Set.mem_Ici.mpr (by linarith)) (by linarith)
    refine ⟨lam (a + r), hpos, fun y hy ↦ hsub ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hy
    rw [hd.mem_openBall_iff]
    exact (hmono.lt_iff_lt (hd.a_le_dist x y) (Set.mem_Ici.mpr (by linarith))).mp hy
  · have hmem : lam ⁻¹' Set.Iio ε ∈ nhdsWithin a (Set.Ici a) :=
      hrc (isOpen_Iio.mem_nhds hε)
    rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨r, hr, hrsub⟩
    refine ⟨r, hr, fun y hy ↦ hsub ?_⟩
    rw [hd.mem_openBall_iff] at hy
    have hy_ball : d x y ∈ Metric.ball a r ∩ Set.Ici a := by
      refine ⟨?_, hd.a_le_dist x y⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist x y))]
      linarith
    exact QuasiUniformity.mem_forwardOpenBall.mpr (hrsub hy_ball)

/-- Under $(E_1)$-$(E_2)$ and right-continuity of $\lambda$ at $a$, sequential convergence in
`PaperLib.OMetric.inducedTopology d a` is equivalent to `PaperLib.OMetric.OConverges d a`. -/
theorem tendsto_inducedTopology_iff_oConverges_of_transform
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {lam : ℝ → ℝ}
    (hd : IsUpwardOMetric I a o d)
    (hmono : StrictMonoOn lam (Set.Ici a)) (hla : lam a = 0)
    (hrc : Filter.Tendsto lam (nhdsWithin a (Set.Ici a)) (nhds 0))
    (hadd : ∀ u ∈ I, ∀ v ∈ I, lam (o u v) = lam u + lam v)
    {x : ℕ → X} {l : X} :
    Filter.Tendsto x Filter.atTop (@nhds X (inducedTopology d a) l) ↔ OConverges d a x l := by
  have hmet := hd.isMetricDist_comp hmono hla hadd
  rw [inducedTopology_eq_weakMetricTopology_of_transform hd hmono hla hrc,
    Metric.tendsto_nhds_weakMetricTopology_iff hmet.isPseudometric.isQuasiPseudometric]
  have hsymm : (fun n ↦ lam (d l (x n))) = (fun n ↦ lam (d (x n) l)) := by
    ext n; rw [hd.isOMetric.symm]
  rw [hsymm]
  constructor
  · intro ht
    rw [oConverges_iff_eps]
    intro ε hε
    have hlam : 0 < lam (a + ε) := by
      rw [← hla]; exact hmono le_rfl (Set.mem_Ici.mpr (by linarith)) (by linarith)
    rcases (Metric.tendsto_atTop.mp ht) (lam (a + ε)) hlam with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    have hnn := hmet.isPseudometric.isQuasiPseudometric.isPremetric.nonneg (x n) l
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    have hdn : d (x n) l < a + ε :=
      (hmono.lt_iff_lt (hd.a_le_dist (x n) l) (Set.mem_Ici.mpr (by linarith))).mp hlt
    rw [abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist (x n) l))]
    linarith
  · intro hx
    have hwithin : Filter.Tendsto (fun n ↦ d (x n) l) Filter.atTop (nhdsWithin a (Set.Ici a)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
        (Filter.Eventually.of_forall fun n ↦ hd.a_le_dist (x n) l)
    exact hrc.comp hwithin

/-- Under $(C_1)$-$(C_2)$, every open $O$-ball $B_d(x, r)$ in an upward $O$-metric space is open
in `PaperLib.OMetric.inducedTopology d a`. -/
theorem IsUpwardOMetric.isOpen_openBall_of_C1_C2
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hC1 : ∀ u r, a ≤ u → u < r → ∃ g > a, o u g ≤ r)
    (hC2 : ∀ u₁ u₂ v₁ v₂, a ≤ u₁ → u₁ ≤ u₂ → a ≤ v₁ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (x : X) (r : ℝ) :
    @IsOpen X (inducedTopology d a) (openBall d a x r) := by
  rw [isOpen_inducedTopology_iff]
  intro x₀ hx₀
  rw [hd.mem_openBall_iff] at hx₀
  let r' : ℝ := (d x x₀ + (a + r)) / 2
  have hr'₁ : d x x₀ < r' := by dsimp [r']; linarith
  have hr'₂ : r' < a + r := by dsimp [r']; linarith
  rcases hC1 (d x x₀) r' (hd.a_le_dist x x₀) hr'₁ with ⟨g, hg, hog⟩
  refine ⟨g - a, sub_pos.mpr hg, fun y hy ↦ ?_⟩
  rw [hd.mem_openBall_iff] at hy ⊢
  have hy_lt : d x₀ y < g := by linarith
  have hmono : o (d x x₀) (d x₀ y) ≤ o (d x x₀) g :=
    hC2 (d x x₀) (d x x₀) (d x₀ y) g (hd.a_le_dist x x₀) le_rfl (hd.a_le_dist x₀ y) hy_lt.le
  exact (hd.isOMetric.triangle x x₀ y).trans_lt ((hmono.trans hog).trans_lt hr'₂)

/-- Under $(C_1)$-$(C_2)$, every open $O$-ball $B_d(x, r)$ with $r > 0$ belongs to the
neighborhood filter of $x$ in `PaperLib.OMetric.inducedTopology d a`. -/
theorem IsUpwardOMetric.openBall_mem_nhds_of_C1_C2
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hC1 : ∀ u r, a ≤ u → u < r → ∃ g > a, o u g ≤ r)
    (hC2 : ∀ u₁ u₂ v₁ v₂, a ≤ u₁ → u₁ ≤ u₂ → a ≤ v₁ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (x : X) {r : ℝ} (hr : 0 < r) :
    openBall d a x r ∈ @nhds X (inducedTopology d a) x := by
  let : TopologicalSpace X := inducedTopology d a
  exact (hd.isOpen_openBall_of_C1_C2 hC1 hC2 x r).mem_nhds
    (hd.isOMetric.mem_openBall_self x hr)

/-- Under $(C_1)$-$(C_2)$, open $O$-balls of positive radius form a neighborhood basis at every
point in `PaperLib.OMetric.inducedTopology d a`. -/
theorem IsUpwardOMetric.nhds_inducedTopology_hasBasis_of_C1_C2
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hC1 : ∀ u r, a ≤ u → u < r → ∃ g > a, o u g ≤ r)
    (hC2 : ∀ u₁ u₂ v₁ v₂, a ≤ u₁ → u₁ ≤ u₂ → a ≤ v₁ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (x : X) :
    (@nhds X (inducedTopology d a) x).HasBasis (0 < ·) (openBall d a x) := by
  let : TopologicalSpace X := inducedTopology d a
  refine ⟨fun U ↦ ⟨fun hU ↦ exists_openBall_subset_of_mem_nhds_inducedTopology hU, ?_⟩⟩
  rintro ⟨r, hr, hsub⟩
  exact Filter.mem_of_superset (hd.openBall_mem_nhds_of_C1_C2 hC1 hC2 x hr) hsub

/-- Under $(C_1)$-$(C_2)$, `PaperLib.OMetric.inducedTopology d a` is Hausdorff ($T_2$). -/
theorem IsUpwardOMetric.t2Space_inducedTopology_of_C1_C2
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hC1 : ∀ u r, a ≤ u → u < r → ∃ g > a, o u g ≤ r)
    (hC2 : ∀ u₁ u₂ v₁ v₂, a ≤ u₁ → u₁ ≤ u₂ → a ≤ v₁ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂) :
    @T2Space X (inducedTopology d a) := by
  let : TopologicalSpace X := inducedTopology d a
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have hlt : a < d x y := hd.a_lt_dist_of_ne hxy
  let u : ℝ := (a + d x y) / 2
  let r' : ℝ := (u + d x y) / 2
  have hau : a < u := by dsimp [u]; linarith
  have hur' : u < r' := by dsimp [r', u]; linarith
  have hr'lt : r' < d x y := by dsimp [r', u]; linarith
  rcases hC1 u r' hau.le hur' with ⟨g, hg, hog⟩
  refine ⟨openBall d a x (u - a), openBall d a y (g - a),
    hd.isOpen_openBall_of_C1_C2 hC1 hC2 x (u - a),
    hd.isOpen_openBall_of_C1_C2 hC1 hC2 y (g - a),
    hd.isOMetric.mem_openBall_self x (sub_pos.mpr hau),
    hd.isOMetric.mem_openBall_self y (sub_pos.mpr hg), Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  rw [hd.mem_openBall_iff] at hzx hzy
  have hzx' : d x z < u := by linarith
  have hzy' : d z y < g := by rw [hd.isOMetric.symm z y]; linarith
  have hle : o (d x z) (d z y) ≤ o u g :=
    hC2 (d x z) u (d z y) g (hd.a_le_dist x z) hzx'.le (hd.a_le_dist z y) hzy'.le
  linarith [hd.isOMetric.triangle x z y]

/-- Under $(C_1)$-$(C_2)$, sequential convergence in `PaperLib.OMetric.inducedTopology d a`
coincides with `PaperLib.OMetric.OConverges d a`. -/
theorem IsUpwardOMetric.tendsto_inducedTopology_iff_oConverges_of_C1_C2
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hC1 : ∀ u r, a ≤ u → u < r → ∃ g > a, o u g ≤ r)
    (hC2 : ∀ u₁ u₂ v₁ v₂, a ≤ u₁ → u₁ ≤ u₂ → a ≤ v₁ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    {x : ℕ → X} {l : X} :
    Filter.Tendsto x Filter.atTop (@nhds X (inducedTopology d a) l) ↔ OConverges d a x l := by
  constructor
  · intro ht
    rw [oConverges_iff_eps]
    intro ε hε
    have hmem : x ⁻¹' openBall d a l ε ∈ Filter.atTop :=
      ht (hd.openBall_mem_nhds_of_C1_C2 hC1 hC2 l hε)
    rcases Filter.mem_atTop_sets.mp hmem with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hball : |d l (x n) - a| < ε := hN n hn
    rwa [hd.isOMetric.symm (x n) l]
  · exact hd.isOMetric.tendsto_inducedTopology_of_oConverges

/-- Uniqueness of $O$-limits in an upward $O$-metric space when $o$ is continuous within
$I \times I$ at $(a, a)$ with $o(a, a) = a$. -/
theorem IsUpwardOMetric.oConverges_unique
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a))
    (hoa : o a a = a)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : OConverges d a x l₁) (hl₂ : OConverges d a x l₂) :
    l₁ = l₂ := by
  have ht1 : Filter.Tendsto (fun n ↦ d l₁ (x n)) Filter.atTop (nhds a) := by
    simpa only [oConverges_iff, hd.isOMetric.symm l₁] using hl₁
  have hprod : Filter.Tendsto (fun n ↦ (d l₁ (x n), d (x n) l₂)) Filter.atTop
      (nhdsWithin (a, a) (I ×ˢ I)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht1.prodMk_nhds hl₂)
      (Filter.Eventually.of_forall fun n ↦
        ⟨hd.isOMetric.dist_mem l₁ (x n), hd.isOMetric.dist_mem (x n) l₂⟩)
  have hlim : Filter.Tendsto (fun n ↦ o (d l₁ (x n)) (d (x n) l₂)) Filter.atTop (nhds a) := by
    rw [← hoa]
    exact hcont.tendsto.comp hprod
  have hle : d l₁ l₂ ≤ a :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hd.isOMetric.triangle l₁ (x n) l₂)
  exact hd.isOMetric.eq_a_iff.mp (le_antisymm hle (hd.a_le_dist l₁ l₂))

/-- Every $O$-convergent sequence in an upward $O$-metric space is $O$-Cauchy when $o$ is
continuous within $I \times I$ at $(a, a)$ with $o(a, a) = a$. -/
theorem IsUpwardOMetric.isOCauchy_of_oConverges
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d)
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a))
    (hoa : o a a = a)
    {x : ℕ → X} {l : X} (hx : OConverges d a x l) : IsOCauchy d a x := by
  rw [isOCauchy_iff]
  have hfst : Filter.Tendsto (Prod.fst : ℕ × ℕ → ℕ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨(N, 0), fun _ hp ↦ hp.1⟩
  have hsnd : Filter.Tendsto (Prod.snd : ℕ × ℕ → ℕ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨(0, N), fun _ hp ↦ hp.2⟩
  have ht1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) l) Filter.atTop (nhds a) :=
    (oConverges_iff.mp hx).comp hfst
  have ht2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ d l (x p.2)) Filter.atTop (nhds a) := by
    have ht2' : Filter.Tendsto (fun p : ℕ × ℕ ↦ d (x p.2) l) Filter.atTop (nhds a) :=
      (oConverges_iff.mp hx).comp hsnd
    simpa only [hd.isOMetric.symm l] using ht2'
  have hprod : Filter.Tendsto (fun p : ℕ × ℕ ↦ (d (x p.1) l, d l (x p.2))) Filter.atTop
      (nhdsWithin (a, a) (I ×ˢ I)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht1.prodMk_nhds ht2)
      (Filter.Eventually.of_forall fun p ↦
        ⟨hd.isOMetric.dist_mem (x p.1) l, hd.isOMetric.dist_mem l (x p.2)⟩)
  have hlim :
      Filter.Tendsto (fun p : ℕ × ℕ ↦ o (d (x p.1) l) (d l (x p.2))) Filter.atTop (nhds a) := by
    rw [← hoa]
    exact hcont.tendsto.comp hprod
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun p ↦ hd.a_le_dist (x p.1) (x p.2))
    (fun p ↦ hd.isOMetric.triangle (x p.1) l (x p.2))

/-- Uniqueness of $O$-limits in a downward $O$-metric space under continuity at $a$ in either
coordinate of $o$, boundedness $o \le a$ at $a$, and characterization of $o = a$ at $a$. -/
theorem IsDownwardOMetric.oConverges_unique
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsDownwardOMetric I a o d)
    (huniq :
      (∀ u ∈ I, ContinuousWithinAt (fun v ↦ o u v) I a ∧ o u a ≤ a ∧ (o u a = a ↔ u = a)) ∨
      (∀ v ∈ I, ContinuousWithinAt (fun u ↦ o u v) I a ∧ o a v ≤ a ∧ (o a v = a ↔ v = a)))
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : OConverges d a x l₁) (hl₂ : OConverges d a x l₂) :
    l₁ = l₂ := by
  rcases huniq with h₂ | h₁
  · rcases h₂ (d l₁ l₂) (hd.isOMetric.dist_mem l₁ l₂) with ⟨hcont, hle, hiff⟩
    have ht1 : Filter.Tendsto (fun n ↦ d l₁ (x n)) Filter.atTop (nhds a) := by
      simpa only [oConverges_iff, hd.isOMetric.symm l₁] using hl₁
    have ht2 : Filter.Tendsto (fun n ↦ d l₂ (x n)) Filter.atTop (nhdsWithin a I) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [oConverges_iff, hd.isOMetric.symm l₂] using hl₂)
        (Filter.Eventually.of_forall fun n ↦ hd.isOMetric.dist_mem l₂ (x n))
    have hrhs :
        Filter.Tendsto (fun n ↦ o (d l₁ l₂) (d l₂ (x n))) Filter.atTop (nhds (o (d l₁ l₂) a)) :=
      hcont.tendsto.comp ht2
    have hge : a ≤ o (d l₁ l₂) a :=
      le_of_tendsto_of_tendsto' ht1 hrhs fun n ↦ hd.isOMetric.triangle l₁ l₂ (x n)
    exact hd.isOMetric.eq_a_iff.mp (hiff.mp (le_antisymm hle hge))
  · rcases h₁ (d l₁ l₂) (hd.isOMetric.dist_mem l₁ l₂) with ⟨hcont, hle, hiff⟩
    have ht1 : Filter.Tendsto (fun n ↦ d (x n) l₁) Filter.atTop (nhdsWithin a I) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (oConverges_iff.mp hl₁)
        (Filter.Eventually.of_forall fun n ↦ hd.isOMetric.dist_mem (x n) l₁)
    have hrhs :
        Filter.Tendsto (fun n ↦ o (d (x n) l₁) (d l₁ l₂)) Filter.atTop (nhds (o a (d l₁ l₂))) :=
      hcont.tendsto.comp ht1
    have hge : a ≤ o a (d l₁ l₂) :=
      le_of_tendsto_of_tendsto' (oConverges_iff.mp hl₂) hrhs fun n ↦
        hd.isOMetric.triangle (x n) l₁ l₂
    exact hd.isOMetric.eq_a_iff.mp (hiff.mp (le_antisymm hle hge))

/-- A downward $O$-metric whose control function $o$ is jointly nondecreasing on $I \times I$ and
characterizes $a$ via $o(u, a) = a \iff u = a$ (or $o(a, v) = a \iff v = a$) forces $X$ to be a
subsingleton, since $a = d(x, x) \le o(d(x, y), d(y, x)) \le o(a, a) = a$. -/
theorem IsDownwardOMetric.subsingleton_of_monotoneOn
    {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} (hd : IsDownwardOMetric I a o d)
    (hmono : MonotoneOn (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I))
    (huniq : (∀ u ∈ I, o u a = a ↔ u = a) ∨ (∀ u ∈ I, o a u = a ↔ u = a)) :
    Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  have hmem : d x y ∈ I := hd.isOMetric.dist_mem x y
  have hle : d x y ≤ a := hd.dist_le_a x y
  have haI : a ∈ I := hd.isOMetric.a_mem
  have htri : a ≤ o (d x y) (d x y) := by
    calc
      a = d x x := (hd.isOMetric.self x).symm
      _ ≤ o (d x y) (d y x) := hd.isOMetric.triangle x y x
      _ = o (d x y) (d x y) := by rw [hd.isOMetric.symm y x]
  rcases huniq with h₂ | h₁
  · have haa : o a a = a := (h₂ a haI).mpr rfl
    have h1 : o (d x y) (d x y) ≤ o (d x y) a := by
      change (fun p : ℝ × ℝ ↦ o p.1 p.2) (d x y, d x y) ≤
        (fun p : ℝ × ℝ ↦ o p.1 p.2) (d x y, a)
      exact hmono ⟨hmem, hmem⟩ ⟨hmem, haI⟩ ⟨le_rfl, hle⟩
    have h2 : o (d x y) a ≤ o a a := by
      change (fun p : ℝ × ℝ ↦ o p.1 p.2) (d x y, a) ≤ (fun p : ℝ × ℝ ↦ o p.1 p.2) (a, a)
      exact hmono ⟨hmem, haI⟩ ⟨haI, haI⟩ ⟨hle, le_rfl⟩
    exact hd.isOMetric.eq_a_iff.mp ((h₂ (d x y) hmem).mp (le_antisymm (h2.trans_eq haa)
      (htri.trans h1)))
  · have haa : o a a = a := (h₁ a haI).mpr rfl
    have h1 : o (d x y) (d x y) ≤ o a (d x y) := by
      change (fun p : ℝ × ℝ ↦ o p.1 p.2) (d x y, d x y) ≤
        (fun p : ℝ × ℝ ↦ o p.1 p.2) (a, d x y)
      exact hmono ⟨hmem, hmem⟩ ⟨haI, hmem⟩ ⟨hle, le_rfl⟩
    have h2 : o a (d x y) ≤ o a a := by
      change (fun p : ℝ × ℝ ↦ o p.1 p.2) (a, d x y) ≤ (fun p : ℝ × ℝ ↦ o p.1 p.2) (a, a)
      exact hmono ⟨haI, hmem⟩ ⟨haI, haI⟩ ⟨le_rfl, hle⟩
    exact hd.isOMetric.eq_a_iff.mp ((h₁ (d x y) hmem).mp (le_antisymm (h2.trans_eq haa)
      (htri.trans h1)))

end MetrizabilityAndSeparation

/-! ### Canonical Upward and Downward Witnesses -/

section Witnesses

/-- The logarithmic distance $d(x, y) = \ln(1 + |x - y|)$ on $\mathbb{R}$ is an upward $O$-metric
on $[0, \infty)$ with $a = 0$ and $o(u, v) = (u + 1)(v + 1)$. -/
theorem isUpwardOMetric_real_log_abs :
    IsUpwardOMetric (Set.Ici 0) 0 (fun u v ↦ (u + 1) * (v + 1))
      (fun x y : ℝ ↦ Real.log (1 + |x - y|)) := by
  refine ⟨⟨le_rfl, le_rfl, fun _ ht ↦ ht, Set.ordConnected_Ici,
    fun u hu v hv ↦ mul_nonneg (by linarith [Set.mem_Ici.mp hu]) (by linarith [Set.mem_Ici.mp hv]),
    fun x y ↦ Real.log_nonneg (by linarith [abs_nonneg (x - y)]),
    fun x y ↦ ?_, fun x y ↦ by dsimp only; rw [abs_sub_comm], fun x y z ↦ ?_⟩, Subset.rfl⟩
  · have hpos : 0 < 1 + |x - y| := by linarith [abs_nonneg (x - y)]
    rw [← Real.log_one, Real.log_injOn_pos.eq_iff hpos zero_lt_one]
    simp [sub_eq_zero]
  · have h1 : 0 < 1 + |x - z| := by linarith [abs_nonneg (x - z)]
    have h2 : 0 < 1 + |x - y| := by linarith [abs_nonneg (x - y)]
    have h3 : 0 < 1 + |y - z| := by linarith [abs_nonneg (y - z)]
    have hprod : 1 + |x - z| ≤ (1 + |x - y|) * (1 + |y - z|) := by
      have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
      have hmul : 0 ≤ |x - y| * |y - z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hlog : Real.log (1 + |x - z|) ≤ Real.log (1 + |x - y|) + Real.log (1 + |y - z|) := by
      calc
        Real.log (1 + |x - z|) ≤ Real.log ((1 + |x - y|) * (1 + |y - z|)) :=
          Real.log_le_log h1 hprod
        _ = Real.log (1 + |x - y|) + Real.log (1 + |y - z|) := Real.log_mul h2.ne' h3.ne'
    have hu : 0 ≤ Real.log (1 + |x - y|) := Real.log_nonneg (by linarith [abs_nonneg (x - y)])
    have hv : 0 ≤ Real.log (1 + |y - z|) := Real.log_nonneg (by linarith [abs_nonneg (y - z)])
    nlinarith

/-- The exponential similarity $d(i, j) = e^{-|i - j|}$ on $\mathbb{Z}$ is a downward $O$-metric
on $(0, 1]$ with $a = 1$ and $o(u, v) = u / v$. -/
theorem isDownwardOMetric_int_exp_neg_abs :
    IsDownwardOMetric (Set.Ioc 0 1) 1 (fun u v ↦ u / v)
      (fun i j : ℤ ↦ Real.exp (-|(i : ℝ) - (j : ℝ)|)) := by
  refine ⟨⟨zero_le_one, ⟨zero_lt_one, le_rfl⟩, fun _ ht ↦ ht.1.le, Set.ordConnected_Ioc,
    fun _ hu _ hv ↦ div_nonneg hu.1.le hv.1.le,
    fun i j ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩,
    fun i j ↦ ?_, fun i j ↦ by dsimp only; rw [abs_sub_comm], fun i j k ↦ ?_⟩,
    fun _ ht ↦ ht.2⟩
  · rw [Real.exp_eq_one_iff, neg_eq_zero, abs_eq_zero, sub_eq_zero, Int.cast_inj]
  · dsimp only
    rw [← Real.exp_sub, Real.exp_le_exp]
    linarith [abs_sub_le (i : ℝ) (k : ℝ) (j : ℝ), abs_sub_comm (j : ℝ) (k : ℝ)]

/-- The multiplicative exponential metric $d(x, y) = e^{|x - y|}$ on $\mathbb{R}$ is an upward
$O$-metric on $[1, \infty)$ with $a = 1$ and $o(u, v) = u v$, transformed by $\lambda = \ln$ to
the standard metric distance `dist`. -/
theorem isUpwardOMetric_real_exp_abs :
    IsUpwardOMetric (Set.Ici 1) 1 (· * ·) (fun x y : ℝ ↦ Real.exp |x - y|) := by
  have hmono : StrictMonoOn Real.log (Set.Ici (1 : ℝ)) := fun _ hx _ _ hxy ↦
    Real.log_lt_log (by linarith [Set.mem_Ici.mp hx]) hxy
  have hmet : QuasiUniformity.IsMetricDist (fun x y : ℝ ↦ Real.log (Real.exp |x - y|)) := by
    have heq : (fun x y : ℝ ↦ Real.log (Real.exp |x - y|)) = dist := by
      ext x y
      rw [Real.log_exp, Real.dist_eq]
    rw [heq]
    exact QuasiUniformity.isMetricDist_dist ℝ
  exact (isUpwardOMetric_iff_isMetricDist_of_transform zero_le_one
    (fun x y ↦ Real.one_le_exp (abs_nonneg (x - y))) hmono Real.log_one
    (fun _ hu _ hv ↦ one_le_mul_of_one_le_of_one_le hu hv)
    (fun u hu v hv ↦ Real.log_mul (by linarith) (by linarith))).mpr hmet

/-- Non-vacuity witness: the multiplicative control $(u, v) \mapsto u v$ on $[1, \infty)$
satisfies $(C_1)$, $(C_2)$, joint continuity at $(1, 1)$, and $1 \cdot 1 = 1$. -/
theorem mul_satisfies_C1_C2_U1_at_one :
    (∀ u r : ℝ, 1 ≤ u → u < r → ∃ g > 1, u * g ≤ r) ∧
      (∀ u₁ u₂ v₁ v₂ : ℝ, 1 ≤ u₁ → u₁ ≤ u₂ → 1 ≤ v₁ → v₁ ≤ v₂ → u₁ * v₁ ≤ u₂ * v₂) ∧
      ContinuousWithinAt (fun p : ℝ × ℝ ↦ p.1 * p.2) (Set.Ici 1 ×ˢ Set.Ici 1) (1, 1) ∧
      (1 : ℝ) * 1 = 1 := by
  refine ⟨fun u r hu hur ↦ ⟨r / u, (one_lt_div (by linarith)).mpr hur, ?_⟩,
    fun u₁ u₂ v₁ v₂ hu₁ hu hv₁ hv ↦ mul_le_mul hu hv (by linarith) (by linarith),
    (continuousAt_fst.mul continuousAt_snd).continuousWithinAt, one_mul 1⟩
  rw [mul_div_cancel₀ r (by linarith)]

/- The downward exponential similarity $d(x, y) = e^{-|x - y|}$ on $\mathbb{R}$ satisfies the
non-vacuous continuity hypotheses of `PaperLib.OMetric.IsDownwardOMetric.oConverges_unique` on
$(0, 1]$ at $a = 1$ with $o(u, v) = u / v$. -/
example :
    IsDownwardOMetric (Set.Ioc 0 1) 1 (fun u v ↦ u / v)
        (fun x y : ℝ ↦ Real.exp (-|x - y|)) ∧
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ContinuousWithinAt (fun v ↦ u / v) (Set.Ioc 0 1) 1 ∧
          u / 1 ≤ 1 ∧ (u / 1 = 1 ↔ u = 1) := by
  refine ⟨⟨⟨zero_le_one, ⟨zero_lt_one, le_rfl⟩, fun _ ht ↦ ht.1.le, Set.ordConnected_Ioc,
    fun _ hu _ hv ↦ div_nonneg hu.1.le hv.1.le,
    fun x y ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩,
    fun x y ↦ by rw [Real.exp_eq_one_iff, neg_eq_zero, abs_eq_zero, sub_eq_zero],
    fun x y ↦ by dsimp only; rw [abs_sub_comm], fun x y z ↦ by
      dsimp only
      rw [← Real.exp_sub, Real.exp_le_exp]
      linarith [abs_sub_le x z y, abs_sub_comm y z]⟩, fun _ ht ↦ ht.2⟩,
    fun u hu ↦ ⟨(continuousAt_const.div continuousAt_id one_ne_zero).continuousWithinAt,
      by simpa using hu.2, by simp⟩⟩

/-- Negative witness: on any nontrivial carrier, a constant function cannot be an $O$-metric. -/
theorem not_isOMetric_const {X : Type*} [Nontrivial X] (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ)
    (c : ℝ) : ¬ IsOMetric I a o (fun _ _ : X ↦ c) := by
  intro hd
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  have h1 : c = a := hd.self x
  exact hxy (hd.eq_a_iff.mp h1)

/-- Separation witness: the $b$-metric control $o(u, v) = 2(u + v)$ (valid on
$(\mathbb{R}, \mathrm{sqDist})$ via `PaperLib.OMetric.isOMetric_of_isBMetric`) fails condition
$(C_1)$ at $a = 0$. -/
theorem not_C1_two_mul_add :
    ¬ (∀ u r : ℝ, 0 ≤ u → u < r → ∃ g > 0, 2 * (u + g) ≤ r) := by
  intro hC1
  rcases hC1 1 (3 / 2) zero_le_one (by norm_num) with ⟨g, hg, hle⟩
  linarith

end Witnesses

end PaperLib.OMetric
