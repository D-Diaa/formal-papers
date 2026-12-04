module

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Instances
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.SequentialMaps
public import PaperLib.Topology.FixedPoint.AlmostContraction
public import PaperLib.Topology.FixedPoint.Nadler

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Single-Valued and Multivalued Contractions in Cone Metric Spaces

This module develops single-valued and multivalued contraction and Berinde weak-contraction
fixed-point theory on Huang–Zhang cone metric spaces, together with classical metric equivalences
over `(ℝ, Set.Ici 0)` and infinite-dimensional non-singleton benchmarks on `C([0, 1], ℝ)`:

1. **Single-valued and multivalued cone contraction classes (`PaperLib.ConeMetric`)**: cone
   $k$-contractions (`PaperLib.ConeMetric.IsConeContractionWith`,
   `PaperLib.ConeMetric.IsConeContraction`), Berinde cone $(\delta, L)$-weak contractions
   (`PaperLib.ConeMetric.IsConeWeakContractionWith`, `PaperLib.ConeMetric.IsConeWeakContraction`),
   sequential cone closedness (`PaperLib.ConeMetric.IsConeSeqClosed`,
   `PaperLib.ConeMetric.IsConeSeqClosedValued`), the Cho–Saadati–Wang cone Hausdorff upper-bound
   set `PaperLib.ConeMetric.hausdorffUpperSet`, and multivalued cone contractions and Berinde weak
   contractions (`PaperLib.ConeMetric.IsMultivaluedConeContractionWith`,
   `PaperLib.ConeMetric.IsMultivaluedConeContraction`,
   `PaperLib.ConeMetric.IsMultivaluedConeWeakContractionWith`,
   `PaperLib.ConeMetric.IsMultivaluedConeWeakContraction`).
2. **Huang–Zhang and Berinde single-valued fixed-point theorems**: cone sequential continuity and
   fixed-point uniqueness for cone $k$-contractions, Picard orbit convergence and fixed-point
   existence for Berinde cone weak contractions and cone contractions over solid cones (without
   normality), and quantitative norm error estimates
   $\frac{K \delta^n}{1 - \delta} \|d(x_0, T x_0)\|$ over solid normal cones.
3. **Cone Hausdorff algebra, cone selection principle, and classical metric bridges**: symmetry,
   reflexivity, upward absorption, triangle addition, and singleton embedding for
   `PaperLib.ConeMetric.hausdorffUpperSet`, the cone selection principle and closure
   characterization, and exact equivalences over `(ℝ, Set.Ici 0)` with `IsClosed`,
   `ContractingWith`, `IsAlmostContraction`, `Metric.hausdorffDist`, and
   `Metric.IsMultivaluedContractionWith`.
4. **Multivalued Berinde and Cho–Saadati–Wang fixed-point theorems and Banach benchmarks**:
   fixed-point existence for multivalued Berinde cone weak contractions and multivalued cone
   contractions over solid cones (without normality), singleton correspondence bridges from
   single-valued weak contractions, and infinite-dimensional non-singleton positive and negative
   shift benchmarks on `C(Set.Icc (0 : ℝ) 1, ℝ)`.

## Main definitions

- `PaperLib.ConeMetric.IsConeContractionWith`, `PaperLib.ConeMetric.IsConeContraction`,
  `PaperLib.ConeMetric.IsConeWeakContractionWith`, `PaperLib.ConeMetric.IsConeWeakContraction`:
  single-valued cone contractions and Berinde cone weak contractions.
- `PaperLib.ConeMetric.IsConeSeqClosed`, `PaperLib.ConeMetric.IsConeSeqClosedValued`,
  `PaperLib.ConeMetric.hausdorffUpperSet`,
  `PaperLib.ConeMetric.IsMultivaluedConeContractionWith`,
  `PaperLib.ConeMetric.IsMultivaluedConeContraction`,
  `PaperLib.ConeMetric.IsMultivaluedConeWeakContractionWith`,
  `PaperLib.ConeMetric.IsMultivaluedConeWeakContraction`: sequential cone closedness, cone
  Hausdorff upper bounds, and multivalued cone contractions and weak contractions.
- `PaperLib.ConeMetric.halfBandContinuousMap`, `PaperLib.ConeMetric.shiftBandContinuousMap`:
  non-singleton multivalued correspondences on `C(K, ℝ)`.

## Main results

- `PaperLib.ConeMetric.IsConeWeakContractionWith.exists_fixedPt_convergesTo_iterate`,
  `PaperLib.ConeMetric.IsConeWeakContractionWith.exists_fixedPt`,
  `PaperLib.ConeMetric.IsConeContractionWith.existsUnique_fixedPt_and_norm_le`,
  `PaperLib.ConeMetric.IsConeContractionWith.existsUnique_fixedPt`: Berinde cone weak contraction
  theorem and Huang–Zhang cone contraction principle with quantitative Picard error bounds.
- `PaperLib.ConeMetric.add_mem_hausdorffUpperSet_of_mem_closure`,
  `PaperLib.ConeMetric.mem_closure_hausdorffUpperSet_iff`,
  `PaperLib.ConeMetric.isConeContractionWith_dist_iff`,
  `PaperLib.ConeMetric.isConeWeakContractionWith_dist_iff`,
  `PaperLib.ConeMetric.isConeSeqClosed_dist_iff`,
  `PaperLib.ConeMetric.mem_closure_hausdorffUpperSet_dist_iff`,
  `PaperLib.ConeMetric.isMultivaluedConeContractionWith_dist_iff_of_isClosedBoundedValued`: cone
  selection principle and classical metric equivalences over `(ℝ, Set.Ici 0)`.
- `PaperLib.ConeMetric.IsMultivaluedConeWeakContractionWith.exists_fixedPt`,
  `PaperLib.ConeMetric.IsMultivaluedConeContractionWith.exists_fixedPt`,
  `PaperLib.ConeMetric.IsConeWeakContractionWith.isMultivaluedConeWeakContractionWith_singleton`,
  `PaperLib.ConeMetric.isMultivaluedConeContractionWith_halfBand_unitInterval`,
  `PaperLib.ConeMetric.not_isMultivaluedConeWeakContraction_shiftBand_unitInterval`: multivalued
  Berinde and Cho–Saadati–Wang cone fixed-point theorems and Banach-space benchmarks.

## References

- L.-G. Huang and X. Zhang, *Cone metric spaces and fixed point theorems of contractive mappings*,
  J. Math. Anal. Appl. **332** (2007), 1468–1476, doi:10.1016/j.jmaa.2005.03.087.
- Sh. Rezapour and R. Hamlbarani, *Some notes on the paper "Cone metric spaces and fixed point
  theorems of contractive mappings"*, J. Math. Anal. Appl. **345** (2008), 719–724,
  doi:10.1016/j.jmaa.2008.04.049.
- V. Berinde, *Approximating fixed points of weak contractions using the Picard iteration*,
  Nonlinear Anal. Forum **9** (2004), 43–53.
- T. Dinevari and M. Frigon, *Fixed point results for multivalued contractions on a cone metric
  space without the assumption of normality*, J. Math. Anal. Appl. **405** (2013), 507–517,
  doi:10.1016/j.jmaa.2013.04.014.
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace PaperLib.ConeMetric

/-! ### Single-Valued and Multivalued Cone Contraction Definitions -/

section SingleValuedDefs

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A self-mapping $T : X \to X$ on $(X, d)$ is a *cone $k$-contraction* with respect to
$P \subseteq E$ if $0 \le k < 1$ and $d(Tx, Ty) \le_P k \cdot d(x, y)$ for all $x, y \in X$. -/
@[expose]
def IsConeContractionWith (P : Set E) (d : X → X → E) (k : ℝ) (T : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y : X, coneLe P (d (T x) (T y)) (k • d x y)

lemma isConeContractionWith_def (P : Set E) (d : X → X → E) (k : ℝ) (T : X → X) :
    IsConeContractionWith P d k T =
      (0 ≤ k ∧ k < 1 ∧ ∀ x y : X, coneLe P (d (T x) (T y)) (k • d x y)) := rfl

@[grind =]
lemma isConeContractionWith_iff {P : Set E} {d : X → X → E} {k : ℝ} {T : X → X} :
    IsConeContractionWith P d k T ↔
      0 ≤ k ∧ k < 1 ∧ ∀ x y : X, coneLe P (d (T x) (T y)) (k • d x y) := Iff.rfl

/-- Nonnegativity of the contraction constant $k$ in `IsConeContractionWith`. -/
lemma IsConeContractionWith.nonneg {P : Set E} {d : X → X → E} {k : ℝ} {T : X → X}
    (hT : IsConeContractionWith P d k T) : 0 ≤ k := hT.1

/-- Strict bound $k < 1$ on the contraction constant in `IsConeContractionWith`. -/
lemma IsConeContractionWith.lt_one {P : Set E} {d : X → X → E} {k : ℝ} {T : X → X}
    (hT : IsConeContractionWith P d k T) : k < 1 := hT.2.1

/-- Cone Lipschitz inequality $d(Tx, Ty) \le_P k \cdot d(x, y)$ of a cone $k$-contraction. -/
lemma IsConeContractionWith.coneLe_smul {P : Set E} {d : X → X → E} {k : ℝ} {T : X → X}
    (hT : IsConeContractionWith P d k T) (x y : X) :
    coneLe P (d (T x) (T y)) (k • d x y) := hT.2.2 x y

/-- A self-mapping $T : X \to X$ on $(X, d)$ is a *cone contraction* if it is a cone
$k$-contraction for some constant $k \in [0, 1)$. -/
@[expose]
def IsConeContraction (P : Set E) (d : X → X → E) (T : X → X) : Prop :=
  ∃ k : ℝ, IsConeContractionWith P d k T

lemma isConeContraction_def (P : Set E) (d : X → X → E) (T : X → X) :
    IsConeContraction P d T = (∃ k : ℝ, IsConeContractionWith P d k T) := rfl

@[grind =]
lemma isConeContraction_iff {P : Set E} {d : X → X → E} {T : X → X} :
    IsConeContraction P d T ↔ ∃ k : ℝ, IsConeContractionWith P d k T := Iff.rfl

/-- Every cone $k$-contraction is a cone contraction. -/
lemma IsConeContractionWith.isConeContraction {P : Set E} {d : X → X → E} {k : ℝ} {T : X → X}
    (hT : IsConeContractionWith P d k T) : IsConeContraction P d T := ⟨k, hT⟩

/-- A self-mapping $T : X \to X$ on $(X, d)$ is a *Berinde cone $(\delta, L)$-weak contraction*
with respect to $P \subseteq E$ if $0 \le \delta < 1$, $L \ge 0$, and
$d(Tx, Ty) \le_P \delta \cdot d(x, y) + L \cdot d(y, Tx)$ for all $x, y \in X$. -/
@[expose]
def IsConeWeakContractionWith (P : Set E) (d : X → X → E) (δ L : ℝ) (T : X → X) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧ ∀ x y : X, coneLe P (d (T x) (T y)) (δ • d x y + L • d y (T x))

lemma isConeWeakContractionWith_def (P : Set E) (d : X → X → E) (δ L : ℝ) (T : X → X) :
    IsConeWeakContractionWith P d δ L T =
      (0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : X, coneLe P (d (T x) (T y)) (δ • d x y + L • d y (T x))) := rfl

@[grind =]
lemma isConeWeakContractionWith_iff {P : Set E} {d : X → X → E} {δ L : ℝ} {T : X → X} :
    IsConeWeakContractionWith P d δ L T ↔
      0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : X, coneLe P (d (T x) (T y)) (δ • d x y + L • d y (T x)) := Iff.rfl

/-- Nonnegativity $\delta \ge 0$ of the contraction factor in `IsConeWeakContractionWith`. -/
lemma IsConeWeakContractionWith.nonneg_delta {P : Set E} {d : X → X → E} {δ L : ℝ} {T : X → X}
    (hT : IsConeWeakContractionWith P d δ L T) : 0 ≤ δ := hT.1

/-- Strict bound $\delta < 1$ on the contraction factor in `IsConeWeakContractionWith`. -/
lemma IsConeWeakContractionWith.lt_one {P : Set E} {d : X → X → E} {δ L : ℝ} {T : X → X}
    (hT : IsConeWeakContractionWith P d δ L T) : δ < 1 := hT.2.1

/-- Nonnegativity $L \ge 0$ of the displacement factor in `IsConeWeakContractionWith`. -/
lemma IsConeWeakContractionWith.nonneg_L {P : Set E} {d : X → X → E} {δ L : ℝ} {T : X → X}
    (hT : IsConeWeakContractionWith P d δ L T) : 0 ≤ L := hT.2.2.1

/-- Berinde cone weak-contraction inequality $d(Tx, Ty) \le_P \delta d(x, y) + L d(y, Tx)$. -/
lemma IsConeWeakContractionWith.coneLe_add {P : Set E} {d : X → X → E} {δ L : ℝ} {T : X → X}
    (hT : IsConeWeakContractionWith P d δ L T) (x y : X) :
    coneLe P (d (T x) (T y)) (δ • d x y + L • d y (T x)) := hT.2.2.2 x y

/-- Every cone $k$-contraction is a Berinde cone $(k, 0)$-weak contraction. -/
theorem IsConeContractionWith.isConeWeakContractionWith {P : Set E} {d : X → X → E} {k : ℝ}
    {T : X → X} (hT : IsConeContractionWith P d k T) :
    IsConeWeakContractionWith P d k 0 T :=
  ⟨hT.nonneg, hT.lt_one, le_rfl, fun x y ↦ by simpa using hT.coneLe_smul x y⟩

/-- A self-mapping $T : X \to X$ on $(X, d)$ is a *Berinde cone weak contraction* if it is a
Berinde cone $(\delta, L)$-weak contraction for some $\delta \in [0, 1)$ and $L \ge 0$. -/
@[expose]
def IsConeWeakContraction (P : Set E) (d : X → X → E) (T : X → X) : Prop :=
  ∃ δ L : ℝ, IsConeWeakContractionWith P d δ L T

lemma isConeWeakContraction_def (P : Set E) (d : X → X → E) (T : X → X) :
    IsConeWeakContraction P d T = (∃ δ L : ℝ, IsConeWeakContractionWith P d δ L T) := rfl

@[grind =]
lemma isConeWeakContraction_iff {P : Set E} {d : X → X → E} {T : X → X} :
    IsConeWeakContraction P d T ↔ ∃ δ L : ℝ, IsConeWeakContractionWith P d δ L T := Iff.rfl

/-- Every Berinde cone $(\delta, L)$-weak contraction is a Berinde cone weak contraction. -/
lemma IsConeWeakContractionWith.isConeWeakContraction {P : Set E} {d : X → X → E} {δ L : ℝ}
    {T : X → X} (hT : IsConeWeakContractionWith P d δ L T) :
    IsConeWeakContraction P d T := ⟨δ, L, hT⟩

/-- Every cone contraction is a Berinde cone weak contraction. -/
theorem IsConeContraction.isConeWeakContraction {P : Set E} {d : X → X → E} {T : X → X}
    (hT : IsConeContraction P d T) : IsConeWeakContraction P d T :=
  let ⟨_, hk⟩ := hT; hk.isConeWeakContractionWith.isConeWeakContraction

end SingleValuedDefs

section SeqClosedAndHausdorffDefs

section SeqClosed

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E]

/-- A subset $A \subseteq X$ of a cone metric space $(X, d)$ over $P$ is *sequentially cone-closed*
if every sequence $(u_n)$ in $A$ that cone-converges to $x \in X$ satisfies $x \in A$. -/
@[expose]
def IsConeSeqClosed (P : Set E) (d : X → X → E) (A : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ A) → ∀ x : X, ConvergesTo P d u x → x ∈ A

lemma isConeSeqClosed_def (P : Set E) (d : X → X → E) (A : Set X) :
    IsConeSeqClosed P d A =
      (∀ u : ℕ → X, (∀ n : ℕ, u n ∈ A) → ∀ x : X, ConvergesTo P d u x → x ∈ A) := rfl

@[grind =]
lemma isConeSeqClosed_iff {P : Set E} {d : X → X → E} {A : Set X} :
    IsConeSeqClosed P d A ↔
      ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ A) → ∀ x : X, ConvergesTo P d u x → x ∈ A := Iff.rfl

/-- The empty set is sequentially cone-closed. -/
@[simp]
theorem isConeSeqClosed_empty (P : Set E) (d : X → X → E) :
    IsConeSeqClosed P d (∅ : Set X) :=
  fun _ hu _ _ ↦ (hu 0).elim

/-- The whole space `Set.univ` is sequentially cone-closed. -/
@[simp]
theorem isConeSeqClosed_univ (P : Set E) (d : X → X → E) :
    IsConeSeqClosed P d (Set.univ : Set X) :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two sequentially cone-closed sets is sequentially cone-closed. -/
theorem IsConeSeqClosed.inter {P : Set E} {d : X → X → E} {A B : Set X}
    (hA : IsConeSeqClosed P d A) (hB : IsConeSeqClosed P d B) :
    IsConeSeqClosed P d (A ∩ B) :=
  fun u hu x hux ↦ ⟨hA u (fun n ↦ (hu n).1) x hux, hB u (fun n ↦ (hu n).2) x hux⟩

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ has *nonempty sequentially cone-closed values*
if $T(x)$ is nonempty and sequentially cone-closed in $(X, d)$ for every $x \in X$. -/
@[expose]
def IsConeSeqClosedValued (P : Set E) (d : X → X → E) (T : X → Set X) : Prop :=
  ∀ x : X, (T x).Nonempty ∧ IsConeSeqClosed P d (T x)

lemma isConeSeqClosedValued_def (P : Set E) (d : X → X → E) (T : X → Set X) :
    IsConeSeqClosedValued P d T = (∀ x : X, (T x).Nonempty ∧ IsConeSeqClosed P d (T x)) := rfl

@[grind =]
lemma isConeSeqClosedValued_iff {P : Set E} {d : X → X → E} {T : X → Set X} :
    IsConeSeqClosedValued P d T ↔ ∀ x : X, (T x).Nonempty ∧ IsConeSeqClosed P d (T x) := Iff.rfl

/-- Every value of an `IsConeSeqClosedValued` correspondence is nonempty. -/
lemma IsConeSeqClosedValued.nonempty {P : Set E} {d : X → X → E} {T : X → Set X}
    (hT : IsConeSeqClosedValued P d T) (x : X) : (T x).Nonempty := (hT x).1

/-- Every value of an `IsConeSeqClosedValued` correspondence is sequentially cone-closed. -/
lemma IsConeSeqClosedValued.isConeSeqClosed {P : Set E} {d : X → X → E} {T : X → Set X}
    (hT : IsConeSeqClosedValued P d T) (x : X) : IsConeSeqClosed P d (T x) := (hT x).2

end SeqClosed

section HausdorffUpperSet

variable {X E : Type*} [Sub E]

/-- The Cho–Saadati–Wang *cone Hausdorff upper-bound set* $S_d(A, B) \subseteq P$ of two subsets
$A, B \subseteq X$, consisting of all $r \in P$ such that every $a \in A$ admits $b \in B$ with
$d(a, b) \le_P r$ and every $b \in B$ admits $a \in A$ with $d(b, a) \le_P r$. -/
@[expose]
def hausdorffUpperSet (P : Set E) (d : X → X → E) (A B : Set X) : Set E :=
  {r ∈ P | (∀ a ∈ A, ∃ b ∈ B, coneLe P (d a b) r) ∧ (∀ b ∈ B, ∃ a ∈ A, coneLe P (d b a) r)}

lemma hausdorffUpperSet_def (P : Set E) (d : X → X → E) (A B : Set X) :
    hausdorffUpperSet P d A B =
      {r ∈ P | (∀ a ∈ A, ∃ b ∈ B, coneLe P (d a b) r) ∧
        (∀ b ∈ B, ∃ a ∈ A, coneLe P (d b a) r)} := rfl

@[grind =]
lemma mem_hausdorffUpperSet_iff {P : Set E} {d : X → X → E} {A B : Set X} {r : E} :
    r ∈ hausdorffUpperSet P d A B ↔
      r ∈ P ∧ (∀ a ∈ A, ∃ b ∈ B, coneLe P (d a b) r) ∧
        (∀ b ∈ B, ∃ a ∈ A, coneLe P (d b a) r) := Iff.rfl

/-- Every cone Hausdorff upper-bound set is contained in the cone $P$. -/
theorem hausdorffUpperSet_subset_cone (P : Set E) (d : X → X → E) (A B : Set X) :
    hausdorffUpperSet P d A B ⊆ P :=
  fun _ hr ↦ hr.1

/-- Symmetry $S_d(A, B) = S_d(B, A)$ of the cone Hausdorff upper-bound set. -/
theorem hausdorffUpperSet_comm (P : Set E) (d : X → X → E) (A B : Set X) :
    hausdorffUpperSet P d A B = hausdorffUpperSet P d B A := by
  ext r
  simp only [mem_hausdorffUpperSet_iff, and_congr_right_iff]
  intro _
  exact and_comm

end HausdorffUpperSet

section MultivaluedDefs

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on $(X, d)$ is a *multivalued cone
$k$-contraction* if $T$ has nonempty sequentially cone-closed values, $0 \le k < 1$, and
$k \cdot d(x, y) + \varepsilon \in S_d(Tx, Ty)$ for all $x, y \in X$ and all
$\varepsilon \in \mathrm{int}(P)$. -/
@[expose]
def IsMultivaluedConeContractionWith (P : Set E) (d : X → X → E) (k : ℝ) (T : X → Set X) : Prop :=
  IsConeSeqClosedValued P d T ∧ 0 ≤ k ∧ k < 1 ∧
    ∀ x y : X, ∀ ε ∈ interior P, k • d x y + ε ∈ hausdorffUpperSet P d (T x) (T y)

lemma isMultivaluedConeContractionWith_def (P : Set E) (d : X → X → E) (k : ℝ) (T : X → Set X) :
    IsMultivaluedConeContractionWith P d k T =
      (IsConeSeqClosedValued P d T ∧ 0 ≤ k ∧ k < 1 ∧
        ∀ x y : X, ∀ ε ∈ interior P, k • d x y + ε ∈ hausdorffUpperSet P d (T x) (T y)) := rfl

@[grind =]
lemma isMultivaluedConeContractionWith_iff {P : Set E} {d : X → X → E} {k : ℝ} {T : X → Set X} :
    IsMultivaluedConeContractionWith P d k T ↔
      IsConeSeqClosedValued P d T ∧ 0 ≤ k ∧ k < 1 ∧
        ∀ x y : X, ∀ ε ∈ interior P, k • d x y + ε ∈ hausdorffUpperSet P d (T x) (T y) := Iff.rfl

/-- Every multivalued cone $k$-contraction has nonempty sequentially cone-closed values. -/
lemma IsMultivaluedConeContractionWith.isConeSeqClosedValued {P : Set E} {d : X → X → E} {k : ℝ}
    {T : X → Set X} (hT : IsMultivaluedConeContractionWith P d k T) :
    IsConeSeqClosedValued P d T := hT.1

/-- Nonnegativity $k \ge 0$ in `IsMultivaluedConeContractionWith`. -/
lemma IsMultivaluedConeContractionWith.nonneg {P : Set E} {d : X → X → E} {k : ℝ} {T : X → Set X}
    (hT : IsMultivaluedConeContractionWith P d k T) : 0 ≤ k := hT.2.1

/-- Strict bound $k < 1$ in `IsMultivaluedConeContractionWith`. -/
lemma IsMultivaluedConeContractionWith.lt_one {P : Set E} {d : X → X → E} {k : ℝ} {T : X → Set X}
    (hT : IsMultivaluedConeContractionWith P d k T) : k < 1 := hT.2.2.1

/-- Interior-perturbed cone Hausdorff bound $k d(x, y) + \varepsilon \in S_d(Tx, Ty)$. -/
lemma IsMultivaluedConeContractionWith.add_mem_hausdorffUpperSet {P : Set E} {d : X → X → E}
    {k : ℝ} {T : X → Set X} (hT : IsMultivaluedConeContractionWith P d k T) (x y : X) {ε : E}
    (hε : ε ∈ interior P) : k • d x y + ε ∈ hausdorffUpperSet P d (T x) (T y) :=
  hT.2.2.2 x y ε hε

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is a *multivalued cone contraction* if it is a
multivalued cone $k$-contraction for some constant $k \in [0, 1)$. -/
@[expose]
def IsMultivaluedConeContraction (P : Set E) (d : X → X → E) (T : X → Set X) : Prop :=
  ∃ k : ℝ, IsMultivaluedConeContractionWith P d k T

lemma isMultivaluedConeContraction_def (P : Set E) (d : X → X → E) (T : X → Set X) :
    IsMultivaluedConeContraction P d T =
      (∃ k : ℝ, IsMultivaluedConeContractionWith P d k T) := rfl

@[grind =]
lemma isMultivaluedConeContraction_iff {P : Set E} {d : X → X → E} {T : X → Set X} :
    IsMultivaluedConeContraction P d T ↔
      ∃ k : ℝ, IsMultivaluedConeContractionWith P d k T := Iff.rfl

/-- Every multivalued cone $k$-contraction is a multivalued cone contraction. -/
lemma IsMultivaluedConeContractionWith.isMultivaluedConeContraction {P : Set E} {d : X → X → E}
    {k : ℝ} {T : X → Set X} (hT : IsMultivaluedConeContractionWith P d k T) :
    IsMultivaluedConeContraction P d T := ⟨k, hT⟩

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on $(X, d)$ is a *multivalued Berinde cone
$(\delta, L)$-weak contraction* if $T$ has nonempty sequentially cone-closed values,
$0 \le \delta < 1$, $L \ge 0$, and $\delta d(x, y) + L d(x, z) + \varepsilon \in S_d(Tx, Ty)$ for
all $x, y \in X$, $z \in Ty$, and $\varepsilon \in \mathrm{int}(P)$. -/
@[expose]
def IsMultivaluedConeWeakContractionWith (P : Set E) (d : X → X → E) (δ L : ℝ)
    (T : X → Set X) : Prop :=
  IsConeSeqClosedValued P d T ∧ 0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧
    ∀ x y : X, ∀ z ∈ T y, ∀ ε ∈ interior P,
      δ • d x y + L • d x z + ε ∈ hausdorffUpperSet P d (T x) (T y)

lemma isMultivaluedConeWeakContractionWith_def (P : Set E) (d : X → X → E) (δ L : ℝ)
    (T : X → Set X) :
    IsMultivaluedConeWeakContractionWith P d δ L T =
      (IsConeSeqClosedValued P d T ∧ 0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : X, ∀ z ∈ T y, ∀ ε ∈ interior P,
          δ • d x y + L • d x z + ε ∈ hausdorffUpperSet P d (T x) (T y)) := rfl

@[grind =]
lemma isMultivaluedConeWeakContractionWith_iff {P : Set E} {d : X → X → E} {δ L : ℝ}
    {T : X → Set X} :
    IsMultivaluedConeWeakContractionWith P d δ L T ↔
      IsConeSeqClosedValued P d T ∧ 0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : X, ∀ z ∈ T y, ∀ ε ∈ interior P,
          δ • d x y + L • d x z + ε ∈ hausdorffUpperSet P d (T x) (T y) := Iff.rfl

/-- Every multivalued Berinde cone weak contraction has nonempty sequentially cone-closed
values. -/
lemma IsMultivaluedConeWeakContractionWith.isConeSeqClosedValued {P : Set E} {d : X → X → E}
    {δ L : ℝ} {T : X → Set X} (hT : IsMultivaluedConeWeakContractionWith P d δ L T) :
    IsConeSeqClosedValued P d T := hT.1

/-- Nonnegativity $\delta \ge 0$ in `IsMultivaluedConeWeakContractionWith`. -/
lemma IsMultivaluedConeWeakContractionWith.nonneg_delta {P : Set E} {d : X → X → E} {δ L : ℝ}
    {T : X → Set X} (hT : IsMultivaluedConeWeakContractionWith P d δ L T) : 0 ≤ δ := hT.2.1

/-- Strict bound $\delta < 1$ in `IsMultivaluedConeWeakContractionWith`. -/
lemma IsMultivaluedConeWeakContractionWith.lt_one {P : Set E} {d : X → X → E} {δ L : ℝ}
    {T : X → Set X} (hT : IsMultivaluedConeWeakContractionWith P d δ L T) : δ < 1 := hT.2.2.1

/-- Nonnegativity $L \ge 0$ in `IsMultivaluedConeWeakContractionWith`. -/
lemma IsMultivaluedConeWeakContractionWith.nonneg_L {P : Set E} {d : X → X → E} {δ L : ℝ}
    {T : X → Set X} (hT : IsMultivaluedConeWeakContractionWith P d δ L T) : 0 ≤ L := hT.2.2.2.1

/-- Multivalued Berinde cone upper-bound membership
$\delta d(x, y) + L d(x, z) + \varepsilon \in S_d(Tx, Ty)$. -/
lemma IsMultivaluedConeWeakContractionWith.add_mem_hausdorffUpperSet {P : Set E} {d : X → X → E}
    {δ L : ℝ} {T : X → Set X} (hT : IsMultivaluedConeWeakContractionWith P d δ L T) (x y : X)
    {z : X} (hz : z ∈ T y) {ε : E} (hε : ε ∈ interior P) :
    δ • d x y + L • d x z + ε ∈ hausdorffUpperSet P d (T x) (T y) :=
  hT.2.2.2.2 x y z hz ε hε

/-- Every multivalued cone $k$-contraction is a multivalued Berinde cone $(k, 0)$-weak
contraction. -/
theorem IsMultivaluedConeContractionWith.isMultivaluedConeWeakContractionWith {P : Set E}
    {d : X → X → E} {k : ℝ} {T : X → Set X} (hT : IsMultivaluedConeContractionWith P d k T) :
    IsMultivaluedConeWeakContractionWith P d k 0 T :=
  ⟨hT.isConeSeqClosedValued, hT.nonneg, hT.lt_one, le_rfl,
    fun x y _ _ ε hε ↦ by simpa using hT.add_mem_hausdorffUpperSet x y hε⟩

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is a *multivalued Berinde cone weak
contraction* if it satisfies `IsMultivaluedConeWeakContractionWith P d δ L T` for some
$\delta \in [0, 1)$ and $L \ge 0$. -/
@[expose]
def IsMultivaluedConeWeakContraction (P : Set E) (d : X → X → E) (T : X → Set X) : Prop :=
  ∃ δ L : ℝ, IsMultivaluedConeWeakContractionWith P d δ L T

lemma isMultivaluedConeWeakContraction_def (P : Set E) (d : X → X → E) (T : X → Set X) :
    IsMultivaluedConeWeakContraction P d T =
      (∃ δ L : ℝ, IsMultivaluedConeWeakContractionWith P d δ L T) := rfl

@[grind =]
lemma isMultivaluedConeWeakContraction_iff {P : Set E} {d : X → X → E} {T : X → Set X} :
    IsMultivaluedConeWeakContraction P d T ↔
      ∃ δ L : ℝ, IsMultivaluedConeWeakContractionWith P d δ L T := Iff.rfl

/-- Every `IsMultivaluedConeWeakContractionWith` is a multivalued Berinde cone weak contraction. -/
lemma IsMultivaluedConeWeakContractionWith.isMultivaluedConeWeakContraction {P : Set E}
    {d : X → X → E} {δ L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedConeWeakContractionWith P d δ L T) :
    IsMultivaluedConeWeakContraction P d T := ⟨δ, L, hT⟩

/-- Every multivalued cone contraction is a multivalued Berinde cone weak contraction. -/
theorem IsMultivaluedConeContraction.isMultivaluedConeWeakContraction {P : Set E} {d : X → X → E}
    {T : X → Set X} (hT : IsMultivaluedConeContraction P d T) :
    IsMultivaluedConeWeakContraction P d T :=
  let ⟨_, hk⟩ := hT; hk.isMultivaluedConeWeakContractionWith.isMultivaluedConeWeakContraction

end MultivaluedDefs

end SeqClosedAndHausdorffDefs

/-! ### Huang–Zhang Cone Contraction Principle and Berinde Cone Weak Contractions -/

section SingleValuedFixedPoint

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : X → X → E}

/-- Monotonicity of scalar multiplication along a cone vector: if $v \in P$ and $a \le b$, then
$a \cdot v \le_P b \cdot v$. -/
theorem IsCone.coneLe_smul_of_le (hP : IsCone P) {v : E} (hv : v ∈ P) {a b : ℝ} (hab : a ≤ b) :
    coneLe P (a • v) (b • v) := by
  rw [coneLe_iff, ← sub_smul]
  exact hP.smul_mem (sub_nonneg.mpr hab) hv

private lemma coneLe_dist_add_of_step_geom (hP : IsCone P) (hd : IsConeMetric P d) {q : ℝ}
    (hq₁ : q < 1) {g : E} {u : ℕ → X}
    (hstep : ∀ n : ℕ, coneLe P (d (u n) (u (n + 1))) ((q ^ n) • g)) (n p : ℕ) :
    coneLe P (d (u n) (u (n + p))) (((q ^ n - q ^ (n + p)) / (1 - q)) • g) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
  induction p with
  | zero =>
    simpa [hd.self (u n)] using hP.coneLe_refl (0 : E)
  | succ k ih =>
    have htri := hd.triangle (u n) (u (n + k + 1)) (u (n + k))
    have hadd := hP.coneLe_add_add ih (hstep (n + k))
    have hcoeff : (q ^ n - q ^ (n + k)) / (1 - q) + q ^ (n + k) =
        (q ^ n - q ^ (n + (k + 1))) / (1 - q) := by
      have hp : q ^ (n + (k + 1)) = q ^ (n + k) * q := by rw [← add_assoc, pow_succ]
      rw [hp]
      field_simp [h1q]
      ring
    rw [← add_smul, hcoeff] at hadd
    exact hP.coneLe_trans htri hadd

private lemma coneLe_dist_of_le_of_step_geom (hP : IsCone P) (hd : IsConeMetric P d) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) {g : E} (hg : g ∈ P) {u : ℕ → X}
    (hstep : ∀ n : ℕ, coneLe P (d (u n) (u (n + 1))) ((q ^ n) • g)) {n m : ℕ} (hnm : n ≤ m) :
    coneLe P (d (u n) (u m)) ((q ^ n / (1 - q)) • g) := by
  have h1 := coneLe_dist_add_of_step_geom hP hd hq₁ hstep n (m - n)
  rw [Nat.add_sub_of_le hnm] at h1
  have hle : (q ^ n - q ^ m) / (1 - q) ≤ q ^ n / (1 - q) :=
    div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq₀ m)) (sub_pos.mpr hq₁).le
  exact hP.coneLe_trans h1 (hP.coneLe_smul_of_le hg hle)

private lemma isCauchySeq_of_step_geom (hP : IsCone P) (hd : IsConeMetric P d) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) {g : E} (hg : g ∈ P) {u : ℕ → X}
    (hstep : ∀ n : ℕ, coneLe P (d (u n) (u (n + 1))) ((q ^ n) • g)) :
    IsCauchySeq P d u := by
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ (q ^ N / (1 - q)) • g) atTop (𝓝 (0 : E)) := by
    have hpow : Tendsto (fun N : ℕ ↦ q ^ N / (1 - q)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).div_const (1 - q)
    simpa using hpow.smul_const g
  obtain ⟨N, hN⟩ := eventually_coneLl_of_tendsto_zero hlim hε
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  have htail : coneLe P (d (u i) (u j)) ((q ^ N / (1 - q)) • g) := by
    rcases le_total i j with hij | hji
    · have hpow_le : q ^ i / (1 - q) ≤ q ^ N / (1 - q) :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁.le hi) h1q_pos.le
      exact hP.coneLe_trans (coneLe_dist_of_le_of_step_geom hP hd hq₀ hq₁ hg hstep hij)
        (hP.coneLe_smul_of_le hg hpow_le)
    · rw [hd.symm (u i) (u j)]
      have hpow_le : q ^ j / (1 - q) ≤ q ^ N / (1 - q) :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁.le hj) h1q_pos.le
      exact hP.coneLe_trans (coneLe_dist_of_le_of_step_geom hP hd hq₀ hq₁ hg hstep hji)
        (hP.coneLe_smul_of_le hg hpow_le)
  exact hP.coneLl_of_coneLe_of_coneLl htail (hN N le_rfl)

/-- Graphic step contraction $d(Tx, T^2 x) \le_P \delta \cdot d(x, Tx)$ of a Berinde cone weak
contraction. -/
theorem IsConeWeakContractionWith.step_coneLe (hd : IsConeMetric P d) {δ L : ℝ} {T : X → X}
    (hT : IsConeWeakContractionWith P d δ L T) (x : X) :
    coneLe P (d (T x) (T (T x))) (δ • d x (T x)) := by
  simpa [hd.self (T x)] using hT.coneLe_add x (T x)

/-- Iterated graphic contraction bound $d(T^n x_0, T^{n + 1} x_0) \le_P \delta^n d(x_0, T x_0)$
along a Picard orbit of a Berinde cone weak contraction. -/
theorem IsConeWeakContractionWith.iterate_step_coneLe (hP : IsCone P) (hd : IsConeMetric P d)
    {δ L : ℝ} {T : X → X} (hT : IsConeWeakContractionWith P d δ L T) (x₀ : X) (n : ℕ) :
    coneLe P (d (T^[n] x₀) (T^[n + 1] x₀)) ((δ ^ n) • d x₀ (T x₀)) := by
  induction n with
  | zero => simpa using hP.coneLe_refl (d x₀ (T x₀))
  | succ k ih =>
    have hstep : coneLe P (d (T^[k + 1] x₀) (T^[k + 2] x₀))
        (δ • d (T^[k] x₀) (T^[k + 1] x₀)) := by
      simpa only [iterate_succ_apply'] using hT.step_coneLe hd (T^[k] x₀)
    have hsmul : coneLe P (δ • d (T^[k] x₀) (T^[k + 1] x₀))
        ((δ ^ (k + 1)) • d x₀ (T x₀)) := by
      simpa only [smul_smul, ← pow_succ'] using hP.coneLe_smul hT.nonneg_delta ih
    exact hP.coneLe_trans hstep hsmul

/-- Every Picard orbit $(T^n x_0)_{n \in \mathbb{N}}$ of a Berinde cone weak contraction is a
Cauchy sequence in $(X, d)$. -/
theorem IsConeWeakContractionWith.isCauchySeq_iterate (hP : IsCone P) (hd : IsConeMetric P d)
    {δ L : ℝ} {T : X → X} (hT : IsConeWeakContractionWith P d δ L T) (x₀ : X) :
    IsCauchySeq P d (fun n ↦ T^[n] x₀) :=
  isCauchySeq_of_step_geom hP hd hT.nonneg_delta hT.lt_one (hd.mem_cone x₀ (T x₀))
    (hT.iterate_step_coneLe hP hd x₀)

private lemma coneLe_of_forall_add_one_div_smul (hP : IsCone P) {a b c₀ : E}
    (h : ∀ m : ℕ, coneLe P a (b + (1 / ((m : ℝ) + 1)) • c₀)) : coneLe P a b := by
  have htend : Tendsto (fun m : ℕ ↦ b + (1 / ((m : ℝ) + 1)) • c₀ - a) atTop (𝓝 (b - a)) := by
    have hnat : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hzero : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) • c₀) atTop (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hnat.smul_const c₀
    simpa using (tendsto_const_nhds.add hzero).sub tendsto_const_nhds
  exact hP.isClosed.mem_of_tendsto htend (Eventually.of_forall h)

/-- Over any solid cone, any cone limit of a Picard orbit of a Berinde cone weak contraction is a
fixed point of $T$. -/
theorem IsConeWeakContractionWith.isFixedPt_of_convergesTo_iterate (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) {δ L : ℝ} {T : X → X}
    (hT : IsConeWeakContractionWith P d δ L T) {x₀ xStar : X}
    (hx : ConvergesTo P d (fun n ↦ T^[n] x₀) xStar) : IsFixedPt T xStar := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  have hC_pos : 0 < δ + L + 1 := by linarith [hT.nonneg_delta, hT.nonneg_L]
  have hle_zero : coneLe P (d xStar (T xStar)) 0 := by
    refine coneLe_of_forall_add_one_div_smul hP (c₀ := c₀) fun m ↦ ?_
    let η : E := (1 / (((m : ℝ) + 1) * (δ + L + 1))) • c₀
    have hη : coneLl P 0 η :=
      coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc₀ (by positivity))
    obtain ⟨N, hN⟩ := convergesTo_iff_ge.mp hx η hη
    have hd0 : coneLe P (d (T^[N] x₀) xStar) η := coneLl_imp_coneLe (hN N le_rfl)
    have hd1 : coneLe P (d (T^[N + 1] x₀) xStar) η := coneLl_imp_coneLe (hN (N + 1) (Nat.le_succ N))
    have htri := hd.triangle xStar (T xStar) (T^[N + 1] x₀)
    rw [hd.symm xStar (T^[N + 1] x₀)] at htri
    have hw : coneLe P (d (T^[N + 1] x₀) (T xStar))
        (δ • d (T^[N] x₀) xStar + L • d (T^[N + 1] x₀) xStar) := by
      simpa only [iterate_succ_apply', hd.symm xStar] using hT.coneLe_add (T^[N] x₀) xStar
    have h1 := hP.coneLe_trans htri (hP.coneLe_add_add (hP.coneLe_refl _) hw)
    have h2 := hP.coneLe_add_add hd1
      (hP.coneLe_add_add (hP.coneLe_smul hT.nonneg_delta hd0) (hP.coneLe_smul hT.nonneg_L hd1))
    have heq : η + (δ • η + L • η) = (0 : E) + (1 / ((m : ℝ) + 1)) • c₀ := by
      dsimp only [η]
      have hsc : (1 + (δ + L)) * (1 / (((m : ℝ) + 1) * (δ + L + 1))) = 1 / ((m : ℝ) + 1) := by
        have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm_ne, hC_pos.ne']
        ring
      calc η + (δ • η + L • η)
          = (1 + (δ + L)) • η := by
              nth_rw 1 [← one_smul ℝ η]; simp only [← add_smul]
        _ = (0 : E) + (1 / ((m : ℝ) + 1)) • c₀ := by
              dsimp only [η]; rw [smul_smul, hsc, zero_add]
    exact hP.coneLe_trans h1 (heq ▸ h2)
  exact (hd.eq_zero_iff.mp (hP.coneLe_antisymm hle_zero (hd.coneLe_zero xStar (T xStar)))).symm

/-- Quantitative cone-order error bound $d(T^n x_0, x^*) \le_P \frac{\delta^n}{1 - \delta}
d(x_0, T x_0)$ toward the cone limit of a Picard orbit of a Berinde cone weak contraction over any
solid cone. -/
theorem IsConeWeakContractionWith.coneLe_dist_iterate_of_convergesTo (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) {δ L : ℝ}
    {T : X → X} (hT : IsConeWeakContractionWith P d δ L T) {x₀ xStar : X}
    (hx : ConvergesTo P d (fun n ↦ T^[n] x₀) xStar) (n : ℕ) :
    coneLe P (d (T^[n] x₀) xStar) ((δ ^ n / (1 - δ)) • d x₀ (T x₀)) := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  refine coneLe_of_forall_add_one_div_smul hP (c₀ := c₀) fun k ↦ ?_
  let ε : E := (1 / ((k : ℝ) + 1)) • c₀
  have hε : coneLl P 0 ε :=
    coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc₀ (by positivity))
  obtain ⟨N, hN⟩ := convergesTo_iff_ge.mp hx ε hε
  let m : ℕ := max n N
  have hnm : coneLe P (d (T^[n] x₀) (T^[m] x₀)) ((δ ^ n / (1 - δ)) • d x₀ (T x₀)) :=
    coneLe_dist_of_le_of_step_geom hP hd hT.nonneg_delta hT.lt_one (hd.mem_cone x₀ (T x₀))
      (hT.iterate_step_coneLe hP hd x₀) (le_max_left n N)
  have hmx : coneLe P (d (T^[m] x₀) xStar) ε := coneLl_imp_coneLe (hN m (le_max_right n N))
  exact hP.coneLe_trans (hd.triangle (T^[n] x₀) xStar (T^[m] x₀)) (hP.coneLe_add_add hnm hmx)

/-- Quantitative norm error bound
$\|d(T^n x_0, x^*)\| \le \frac{K \delta^n}{1 - \delta} \|d(x_0, T x_0)\|$ for a Berinde cone weak
contraction over a solid cone normal with constant $K$. -/
theorem IsConeWeakContractionWith.norm_dist_iterate_le_of_convergesTo (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {K : ℝ} (hK : IsNormalConeWith P K) (hd : IsConeMetric P d)
    {δ L : ℝ} {T : X → X} (hT : IsConeWeakContractionWith P d δ L T) {x₀ xStar : X}
    (hx : ConvergesTo P d (fun n ↦ T^[n] x₀) xStar) (n : ℕ) :
    ‖d (T^[n] x₀) xStar‖ ≤ K * δ ^ n / (1 - δ) * ‖d x₀ (T x₀)‖ := by
  have hcone := hT.coneLe_dist_iterate_of_convergesTo hP hsolid hd hx n
  have hle := hK.norm_le (hd.coneLe_zero (T^[n] x₀) xStar) hcone
  have hnonneg : 0 ≤ δ ^ n / (1 - δ) :=
    div_nonneg (pow_nonneg hT.nonneg_delta n) (sub_pos.mpr hT.lt_one).le
  rw [norm_smul, Real.norm_of_nonneg hnonneg] at hle
  calc ‖d (T^[n] x₀) xStar‖
      ≤ K * (δ ^ n / (1 - δ) * ‖d x₀ (T x₀)‖) := hle
    _ = K * δ ^ n / (1 - δ) * ‖d x₀ (T x₀)‖ := by ring

/-- **Single-Valued Berinde Cone Weak Contraction Theorem**: on a complete cone metric space over a
solid cone normal with constant $K > 0$, every Picard orbit $(T^n x_0)$ of a Berinde cone
$(\delta, L)$-weak contraction converges to a fixed point $x^*$ of $T$ with quantitative cone and
norm error estimates. -/
theorem IsConeWeakContractionWith.exists_fixedPt_convergesTo_iterate (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {K : ℝ} (hK : IsNormalConeWith P K) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {δ L : ℝ} {T : X → X} (hT : IsConeWeakContractionWith P d δ L T)
    (x₀ : X) :
    ∃ xStar : X, IsFixedPt T xStar ∧ ConvergesTo P d (fun n ↦ T^[n] x₀) xStar ∧
      (∀ n : ℕ, coneLe P (d (T^[n] x₀) xStar) ((δ ^ n / (1 - δ)) • d x₀ (T x₀))) ∧
      ∀ n : ℕ, ‖d (T^[n] x₀) xStar‖ ≤ K * δ ^ n / (1 - δ) * ‖d x₀ (T x₀)‖ := by
  obtain ⟨xStar, hxStar⟩ := hcomp (fun n ↦ T^[n] x₀) (hT.isCauchySeq_iterate hP hd x₀)
  exact ⟨xStar, hT.isFixedPt_of_convergesTo_iterate hP hsolid hd hxStar, hxStar,
    hT.coneLe_dist_iterate_of_convergesTo hP hsolid hd hxStar,
    hT.norm_dist_iterate_le_of_convergesTo hP hsolid hK hd hxStar⟩

/-- Every Berinde cone $(\delta, L)$-weak contraction on a nonempty complete cone metric space over
any solid cone admits at least one fixed point. -/
theorem IsConeWeakContractionWith.exists_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomp : IsComplete P d)
    {δ L : ℝ} {T : X → X} (hT : IsConeWeakContractionWith P d δ L T) :
    ∃ xStar : X, IsFixedPt T xStar := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨xStar, hxStar⟩ := hcomp (fun n ↦ T^[n] x₀) (hT.isCauchySeq_iterate hP hd x₀)
  exact ⟨xStar, hT.isFixedPt_of_convergesTo_iterate hP hsolid hd hxStar⟩

/-- Every Berinde cone weak contraction on a nonempty complete cone metric space over any solid
cone admits at least one fixed point. -/
theorem IsConeWeakContraction.exists_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomp : IsComplete P d)
    {T : X → X} (hT : IsConeWeakContraction P d T) :
    ∃ xStar : X, IsFixedPt T xStar :=
  let ⟨_, _, h⟩ := hT; h.exists_fixedPt hP hsolid hd hcomp

/-- Every cone $k$-contraction on a cone metric space over a cone $P$ is cone-sequentially
continuous. -/
theorem IsConeContractionWith.isConeSeqContinuous (hP : IsCone P) (hd : IsConeMetric P d)
    {k : ℝ} {T : X → X} (hT : IsConeContractionWith P d k T) :
    IsConeSeqContinuous P d T := by
  intro u x hu c hc
  rcases eq_or_lt_of_le hT.nonneg with rfl | hk_pos
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hle : coneLe P (d (T (u n)) (T x)) 0 := by simpa using hT.coneLe_smul (u n) x
    have heq : d (T (u n)) (T x) = 0 :=
      hP.coneLe_antisymm hle (hd.coneLe_zero (T (u n)) (T x))
    simpa only [heq] using hc
  · have hinv : coneLl P 0 (k⁻¹ • c) :=
      coneLl_zero_left.mpr
        (smul_mem_interior_of_pos hP (coneLl_zero_left.mp hc) (inv_pos.mpr hk_pos))
    obtain ⟨N, hN⟩ := hu (k⁻¹ • c) hinv
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsmul : coneLl P (k • d (u n) x) c := by
      simpa [smul_inv_smul₀ hk_pos.ne'] using hP.coneLl_smul_of_pos hk_pos (hN n hn)
    exact hP.coneLl_of_coneLe_of_coneLl (hT.coneLe_smul (u n) x) hsmul

/-- Uniqueness of fixed points for any cone $k$-contraction ($k < 1$) on a cone metric space over a
cone $P$. -/
theorem IsConeContractionWith.eq_of_isFixedPt (hP : IsCone P) (hd : IsConeMetric P d) {k : ℝ}
    {T : X → X} (hT : IsConeContractionWith P d k T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y := by
  have h1k : 0 < 1 - k := sub_pos.mpr hT.lt_one
  have hmem : (1 - k) • d x y ∈ P := hP.smul_mem h1k.le (hd.mem_cone x y)
  have hneg : -((1 - k) • d x y) ∈ P := by
    have hcontr : k • d x y - d x y ∈ P := by
      have h := hT.coneLe_smul x y
      rwa [hx.eq, hy.eq, coneLe_iff] at h
    have heq : -((1 - k) • d x y) = k • d x y - d x y := by
      rw [sub_smul, one_smul, neg_sub]
    rwa [heq]
  have hzero : (1 - k) • d x y = 0 := hP.eq_zero_of_neg_mem hmem hneg
  exact hd.eq_zero_iff.mp ((smul_eq_zero.mp hzero).resolve_left h1k.ne')

/-- **Huang–Zhang Cone Contraction Principle** (with quantitative norm error estimate): on a
nonempty complete cone metric space over a solid cone normal with constant $K > 0$, every cone
$k$-contraction admits a unique fixed point $x^* \in X$, and every Picard orbit $(T^n x_0)$
converges to $x^*$ with $\|d(T^n x_0, x^*)\| \le \frac{K k^n}{1 - k} \|d(x_0, T x_0)\|$. -/
theorem IsConeContractionWith.existsUnique_fixedPt_and_norm_le [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {K : ℝ} (hK : IsNormalConeWith P K) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {k : ℝ} {T : X → X} (hT : IsConeContractionWith P d k T) :
    ∃ xStar : X, IsFixedPt T xStar ∧ (∀ y : X, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : X, ConvergesTo P d (fun n ↦ T^[n] x₀) xStar ∧
        ∀ n : ℕ, ‖d (T^[n] x₀) xStar‖ ≤ K * k ^ n / (1 - k) * ‖d x₀ (T x₀)‖ := by
  have hw := hT.isConeWeakContractionWith
  obtain ⟨z₀⟩ := ‹Nonempty X›
  obtain ⟨xStar, hfp, -⟩ := hw.exists_fixedPt_convergesTo_iterate hP hsolid hK hd hcomp z₀
  refine ⟨xStar, hfp, fun y hy ↦ hT.eq_of_isFixedPt hP hd hy hfp, fun x₀ ↦ ?_⟩
  obtain ⟨yStar, hyfp, hyconv, -, hynorm⟩ :=
    hw.exists_fixedPt_convergesTo_iterate hP hsolid hK hd hcomp x₀
  have heq : yStar = xStar := hT.eq_of_isFixedPt hP hd hyfp hfp
  subst heq
  exact ⟨hyconv, hynorm⟩

/-- **Huang–Zhang / Rezapour–Hamlbarani Cone Contraction Principle** (`ExistsUnique` form): every
cone $k$-contraction on a nonempty complete cone metric space over any solid cone admits a unique
fixed point. -/
theorem IsConeContractionWith.existsUnique_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {k : ℝ} {T : X → X} (hT : IsConeContractionWith P d k T) :
    ∃! xStar : X, IsFixedPt T xStar := by
  obtain ⟨xStar, hfp⟩ := hT.isConeWeakContractionWith.exists_fixedPt hP hsolid hd hcomp
  exact ⟨xStar, hfp, fun y hy ↦ hT.eq_of_isFixedPt hP hd hy hfp⟩

/-- Every cone contraction on a nonempty complete cone metric space over any solid cone admits a
unique fixed point. -/
theorem IsConeContraction.existsUnique_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {T : X → X} (hT : IsConeContraction P d T) :
    ∃! xStar : X, IsFixedPt T xStar :=
  let ⟨_, hk⟩ := hT; hk.existsUnique_fixedPt hP hsolid hd hcomp

end SingleValuedFixedPoint

/-! ### Cone Hausdorff Upper Bounds, Cone Selection Principle, and Metric Specialization -/

section HausdorffAndSelection

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : X → X → E}

/-- For any cone $P$, the closure of $S_d(A, B)$ is contained in $P$. -/
theorem closure_hausdorffUpperSet_subset_cone (hP : IsCone P) (d : X → X → E) (A B : Set X) :
    closure (hausdorffUpperSet P d A B) ⊆ P :=
  hP.isClosed.closure_subset_iff.mpr (hausdorffUpperSet_subset_cone P d A B)

/-- Reflexivity $0 \in S_d(A, A)$ of the cone Hausdorff upper-bound set. -/
theorem zero_mem_hausdorffUpperSet_self (hP : IsCone P) (hd : IsConeMetric P d) (A : Set X) :
    (0 : E) ∈ hausdorffUpperSet P d A A :=
  ⟨hP.zero_mem, fun a ha ↦ ⟨a, ha, by simpa [hd.self a] using hP.coneLe_refl (0 : E)⟩,
    fun b hb ↦ ⟨b, hb, by simpa [hd.self b] using hP.coneLe_refl (0 : E)⟩⟩

/-- Upward cone absorption: if $r \in S_d(A, B)$ and $r \le_P r'$, then $r' \in S_d(A, B)$. -/
theorem mem_hausdorffUpperSet_of_coneLe (hP : IsCone P) {A B : Set X} {r r' : E}
    (hr : r ∈ hausdorffUpperSet P d A B) (hrr' : coneLe P r r') :
    r' ∈ hausdorffUpperSet P d A B := by
  refine ⟨coneLe_zero_left.mp (hP.coneLe_trans (coneLe_zero_left.mpr hr.1) hrr'),
    fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := hr.2.1 a ha
    exact ⟨b, hb, hP.coneLe_trans hab hrr'⟩
  · obtain ⟨a, ha, hba⟩ := hr.2.2 b hb
    exact ⟨a, ha, hP.coneLe_trans hba hrr'⟩

/-- Triangle addition for cone Hausdorff upper bounds: $r_1 \in S_d(A, B)$ and
$r_2 \in S_d(B, C)$ imply $r_1 + r_2 \in S_d(A, C)$. -/
theorem add_mem_hausdorffUpperSet (hP : IsCone P) (hd : IsConeMetric P d) {A B C : Set X}
    {r₁ r₂ : E} (hr₁ : r₁ ∈ hausdorffUpperSet P d A B) (hr₂ : r₂ ∈ hausdorffUpperSet P d B C) :
    r₁ + r₂ ∈ hausdorffUpperSet P d A C := by
  refine ⟨hP.add_mem hr₁.1 hr₂.1, fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := hr₁.2.1 a ha
    obtain ⟨c, hc, hbc⟩ := hr₂.2.1 b hb
    exact ⟨c, hc, hP.coneLe_trans (hd.triangle a c b) (hP.coneLe_add_add hab hbc)⟩
  · obtain ⟨b, hb, hcb⟩ := hr₂.2.2 c hc
    obtain ⟨a, ha, hba⟩ := hr₁.2.2 b hb
    have hsum : coneLe P (d c b + d b a) (r₁ + r₂) := by
      rw [add_comm r₁ r₂]
      exact hP.coneLe_add_add hcb hba
    exact ⟨a, ha, hP.coneLe_trans (hd.triangle c a b) hsum⟩

/-- Characterization of singleton cone Hausdorff upper bounds:
$r \in S_d(\{x\}, \{y\}) \iff d(x, y) \le_P r$. -/
theorem mem_hausdorffUpperSet_singleton_iff (hP : IsCone P) (hd : IsConeMetric P d) {x y : X}
    {r : E} :
    r ∈ hausdorffUpperSet P d {x} {y} ↔ coneLe P (d x y) r := by
  constructor
  · intro hr
    obtain ⟨b, hb, hab⟩ := hr.2.1 x rfl
    rwa [mem_singleton_iff.mp hb] at hab
  · intro hle
    have hrP : r ∈ P := coneLe_zero_left.mp (hP.coneLe_trans (hd.coneLe_zero x y) hle)
    refine ⟨hrP, fun a ha ↦ ⟨y, rfl, ?_⟩, fun b hb ↦ ⟨x, rfl, ?_⟩⟩
    · rwa [mem_singleton_iff.mp ha]
    · rw [mem_singleton_iff.mp hb, hd.symm y x]
      exact hle

/-- Singleton embedding $d(x, y) \in S_d(\{x\}, \{y\})$ into the cone Hausdorff upper-bound set. -/
theorem dist_mem_hausdorffUpperSet_singleton (hP : IsCone P) (hd : IsConeMetric P d) (x y : X) :
    d x y ∈ hausdorffUpperSet P d {x} {y} :=
  (mem_hausdorffUpperSet_singleton_iff hP hd).mpr (hP.coneLe_refl (d x y))

private lemma convergesTo_unique_of_isCone (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) {u : ℕ → X} {x y : X} (hx : ConvergesTo P d u x)
    (hy : ConvergesTo P d u y) : x = y := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  have hle_zero : coneLe P (d x y) 0 := by
    refine coneLe_of_forall_add_one_div_smul hP (c₀ := c₀) fun m ↦ ?_
    let ε : E := (1 / (2 * ((m : ℝ) + 1))) • c₀
    have hε : coneLl P 0 ε :=
      coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc₀ (by positivity))
    obtain ⟨N₁, hN₁⟩ := convergesTo_iff_ge.mp hx ε hε
    obtain ⟨N₂, hN₂⟩ := convergesTo_iff_ge.mp hy ε hε
    let n : ℕ := max N₁ N₂
    have h1 : coneLe P (d x (u n)) ε := by
      rw [hd.symm x (u n)]; exact coneLl_imp_coneLe (hN₁ n (le_max_left N₁ N₂))
    have h2 : coneLe P (d (u n) y) ε := coneLl_imp_coneLe (hN₂ n (le_max_right N₁ N₂))
    have hadd := hP.coneLe_add_add h1 h2
    have heq : ε + ε = (0 : E) + (1 / ((m : ℝ) + 1)) • c₀ := by
      dsimp only [ε]; rw [← two_smul ℝ, smul_smul, zero_add]; congr 1
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_ne]
    exact hP.coneLe_trans (hd.triangle x y (u n)) (heq ▸ hadd)
  exact hd.eq_zero_iff.mp (hP.coneLe_antisymm hle_zero (hd.coneLe_zero x y))

/-- Over any solid cone, every singleton subset $\{a\} \subseteq X$ is sequentially cone-closed. -/
theorem isConeSeqClosed_singleton (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) (a : X) :
    IsConeSeqClosed P d ({a} : Set X) := by
  intro u hu x hux
  have hu_eq : u = fun _ ↦ a := funext fun n ↦ mem_singleton_iff.mp (hu n)
  rw [hu_eq] at hux
  exact mem_singleton_iff.mpr
    (convergesTo_unique_of_isCone hP hsolid hd hux (convergesTo_const hd a))

/-- Over any solid cone, every singleton correspondence $x \mapsto \{f(x)\}$ has nonempty
sequentially cone-closed values. -/
theorem isConeSeqClosedValued_singleton (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) (f : X → X) :
    IsConeSeqClosedValued P d (fun x ↦ {f x}) :=
  fun x ↦ ⟨singleton_nonempty (f x), isConeSeqClosed_singleton hP hsolid hd (f x)⟩

/-- **Cone Selection Principle** (upper-set membership form): if $r \in \overline{S_d(A, B)}$ and
$\varepsilon \in \mathrm{int}(P)$, then $r + \varepsilon \in S_d(A, B)$. -/
theorem add_mem_hausdorffUpperSet_of_mem_closure (hP : IsCone P) {A B : Set X} {r ε : E}
    (hr : r ∈ closure (hausdorffUpperSet P d A B)) (hε : ε ∈ interior P) :
    r + ε ∈ hausdorffUpperSet P d A B := by
  obtain ⟨η, hη, hsub⟩ := exists_norm_lt_imp_sub_mem_interior (coneLl_zero_left.mpr hε)
  obtain ⟨s, hs, hdist⟩ := Metric.mem_closure_iff.mp hr η hη
  have hnorm : ‖s - r‖ < η := by rwa [dist_comm, dist_eq_norm] at hdist
  have hle : coneLe P s (r + ε) := by
    have hin : ε - (s - r) ∈ P := interior_subset (hsub (s - r) hnorm)
    have heq : r + ε - s = ε - (s - r) := by abel
    rw [coneLe_iff, heq]
    exact hin
  exact mem_hausdorffUpperSet_of_coneLe hP hs hle

/-- **Cone Selection Principle** (pointwise witness form): if $r \in \overline{S_d(A, B)}$ and
$\varepsilon \in \mathrm{int}(P)$, then every $a \in A$ admits $b \in B$ with
$d(a, b) \le_P r + \varepsilon$. -/
theorem exists_coneLe_add_of_mem_closure_hausdorffUpperSet (hP : IsCone P) {A B : Set X} {r ε : E}
    (hr : r ∈ closure (hausdorffUpperSet P d A B)) (hε : ε ∈ interior P) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, coneLe P (d a b) (r + ε) :=
  (add_mem_hausdorffUpperSet_of_mem_closure hP hr hε).2.1 a ha

/-- Over a solid cone, $r \in \overline{S_d(A, B)}$ holds if and only if
$r + \varepsilon \in S_d(A, B)$ for every $\varepsilon \in \mathrm{int}(P)$. -/
theorem mem_closure_hausdorffUpperSet_iff (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {A B : Set X} {r : E} :
    r ∈ closure (hausdorffUpperSet P d A B) ↔
      ∀ ε ∈ interior P, r + ε ∈ hausdorffUpperSet P d A B := by
  constructor
  · exact fun hr ε hε ↦ add_mem_hausdorffUpperSet_of_mem_closure hP hr hε
  · intro h
    obtain ⟨c₀, hc₀⟩ := hsolid
    have htend : Tendsto (fun n : ℕ ↦ r + (1 / ((n : ℝ) + 1)) • c₀) atTop (𝓝 r) := by
      have hnat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hzero : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • c₀) atTop (𝓝 (0 : E)) := by
        simpa only [zero_smul] using hnat.smul_const c₀
      simpa using tendsto_const_nhds.add hzero
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    exact h _ (smul_mem_interior_of_pos hP hc₀ (by positivity))

/-- Over a solid cone, `IsMultivaluedConeContractionWith P d k T` is equivalent to the closure
condition $k \cdot d(x, y) \in \overline{S_d(Tx, Ty)}$ for all $x, y \in X$. -/
theorem isMultivaluedConeContractionWith_iff_mem_closure (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {k : ℝ} {T : X → Set X} :
    IsMultivaluedConeContractionWith P d k T ↔
      IsConeSeqClosedValued P d T ∧ 0 ≤ k ∧ k < 1 ∧
        ∀ x y : X, k • d x y ∈ closure (hausdorffUpperSet P d (T x) (T y)) := by
  simp only [isMultivaluedConeContractionWith_iff, mem_closure_hausdorffUpperSet_iff hP hsolid]

end HausdorffAndSelection

section MetricContractionSpecialization

variable {X : Type*} [MetricSpace X]

/-- Over $(\mathbb{R}, [0, \infty))$, single-valued cone $k$-contractions coincide with classical
Banach $k$-contractions. -/
theorem isConeContractionWith_dist_iff {k : ℝ} {T : X → X} :
    IsConeContractionWith (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) k T ↔
      0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ k * dist x y := by
  simp only [isConeContractionWith_iff, coneLe_iff, Set.mem_Ici, smul_eq_mul, sub_nonneg]

/-- Over $(\mathbb{R}, [0, \infty))$, `IsConeContractionWith` for $k \in \mathbb{R}_{\ge 0}$
coincides with Mathlib's `ContractingWith k T`. -/
theorem isConeContractionWith_dist_iff_contractingWith {k : ℝ≥0} {T : X → X} :
    IsConeContractionWith (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) (k : ℝ) T ↔ ContractingWith k T := by
  rw [isConeContractionWith_dist_iff, ContractingWith, lipschitzWith_iff_dist_le_mul]
  exact ⟨fun ⟨_, hk, hlip⟩ ↦ ⟨NNReal.coe_lt_one.mp hk, hlip⟩,
    fun ⟨hk, hlip⟩ ↦ ⟨k.coe_nonneg, NNReal.coe_lt_one.mpr hk, hlip⟩⟩

/-- Over $(\mathbb{R}, [0, \infty))$, Berinde cone $(\delta, L)$-weak contractions coincide with
`IsAlmostContraction δ L T`. -/
theorem isConeWeakContractionWith_dist_iff {δ L : ℝ} {T : X → X} :
    IsConeWeakContractionWith (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) δ L T ↔
      IsAlmostContraction δ L T := by
  simp only [isConeWeakContractionWith_iff, isAlmostContraction_iff, coneLe_iff, Set.mem_Ici,
    smul_eq_mul, sub_nonneg]

/-- Over $(\mathbb{R}, [0, \infty))$, sequential cone closedness on a metric space coincides with
topological closedness `IsClosed`. -/
theorem isConeSeqClosed_dist_iff {A : Set X} :
    IsConeSeqClosed (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) A ↔ IsClosed A := by
  rw [← isSeqClosed_iff_isClosed, IsSeqClosed, isConeSeqClosed_iff]
  exact ⟨fun h u x hu hux ↦ h u hu x (convergesTo_dist_iff.mpr hux),
    fun h u hu x hux ↦ h hu (convergesTo_dist_iff.mp hux)⟩

/-- On a metric space viewed over $(\mathbb{R}, [0, \infty))$, for closed-bounded sets $A, B$ and
every $r \in \mathbb{R}$, $\mathrm{hausdorffDist}(A, B) \le r$ holds if and only if
$r + \varepsilon \in S_{\mathrm{dist}}(A, B)$ for all $\varepsilon > 0$. -/
theorem hausdorffDist_le_iff_forall_add_mem_hausdorffUpperSet {A B : Set X}
    (hA : Metric.IsClosedBounded A) (hB : Metric.IsClosedBounded B) {r : ℝ} :
    hausdorffDist A B ≤ r ↔
      ∀ ε : ℝ, 0 < ε →
        r + ε ∈ hausdorffUpperSet (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) A B := by
  constructor
  · intro hr ε hε
    have hr0 : 0 ≤ r := hausdorffDist_nonneg.trans hr
    have hlt : hausdorffDist A B < r + ε := by linarith
    refine ⟨Set.mem_Ici.mpr (by linarith), fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨b, hb, hab⟩ := hA.exists_dist_lt_of_hausdorffDist_lt hB ha hlt
      exact ⟨b, hb, Set.mem_Ici.mpr (sub_nonneg.mpr hab.le)⟩
    · rw [hausdorffDist_comm] at hlt
      obtain ⟨a, ha, hba⟩ := hB.exists_dist_lt_of_hausdorffDist_lt hA hb hlt
      exact ⟨a, ha, Set.mem_Ici.mpr (sub_nonneg.mpr hba.le)⟩
  · intro h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨hrε, hAB, hBA⟩ := h ε hε
    refine hausdorffDist_le_of_mem_dist (Set.mem_Ici.mp hrε) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · obtain ⟨b, hb, hab⟩ := hAB a ha
      exact ⟨b, hb, sub_nonneg.mp (Set.mem_Ici.mp hab)⟩
    · obtain ⟨a, ha, hba⟩ := hBA b hb
      exact ⟨a, ha, by simpa [dist_comm] using sub_nonneg.mp (Set.mem_Ici.mp hba)⟩

/-- On a metric space viewed over $(\mathbb{R}, [0, \infty))$, for closed-bounded sets $A, B$ and
every $r \in \mathbb{R}$, $r \in \overline{S_{\mathrm{dist}}(A, B)}$ holds if and only if
$\mathrm{hausdorffDist}(A, B) \le r$. -/
theorem mem_closure_hausdorffUpperSet_dist_iff {A B : Set X}
    (hA : Metric.IsClosedBounded A) (hB : Metric.IsClosedBounded B) {r : ℝ} :
    r ∈ closure (hausdorffUpperSet (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) A B) ↔
      hausdorffDist A B ≤ r := by
  have hsolid : (interior (Set.Ici (0 : ℝ))).Nonempty := by
    rw [interior_Ici_zero]
    exact ⟨1, zero_lt_one⟩
  rw [mem_closure_hausdorffUpperSet_iff isCone_Ici hsolid,
    hausdorffDist_le_iff_forall_add_mem_hausdorffUpperSet hA hB, interior_Ici_zero]
  rfl

/-- Over $(\mathbb{R}, [0, \infty))$, for a closed-bounded-valued correspondence $T$,
`IsMultivaluedConeContractionWith` coincides with `Metric.IsMultivaluedContractionWith`. -/
theorem isMultivaluedConeContractionWith_dist_iff_of_isClosedBoundedValued {k : ℝ}
    {T : X → Set X} (hCB : Metric.IsClosedBoundedValued T) :
    IsMultivaluedConeContractionWith (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) k T ↔
      Metric.IsMultivaluedContractionWith k T := by
  have hval : IsConeSeqClosedValued (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) T :=
    fun x ↦ ⟨(hCB x).nonempty, isConeSeqClosed_dist_iff.mpr (hCB x).isClosed⟩
  rw [isMultivaluedConeContractionWith_iff, Metric.isMultivaluedContractionWith_iff,
    interior_Ici_zero]
  refine ⟨fun ⟨_, hk0, hk1, hH⟩ ↦ ⟨hCB, hk0, hk1, fun x y ↦ ?_⟩,
    fun ⟨_, hk0, hk1, hH⟩ ↦ ⟨hval, hk0, hk1, fun x y ε hε ↦ ?_⟩⟩
  · refine (hausdorffDist_le_iff_forall_add_mem_hausdorffUpperSet (hCB x) (hCB y)).mpr ?_
    intro ε hε
    simpa only [smul_eq_mul] using hH x y ε hε
  · simpa only [smul_eq_mul] using
      (hausdorffDist_le_iff_forall_add_mem_hausdorffUpperSet (hCB x) (hCB y)).mp (hH x y) ε hε

/-- Over $(\mathbb{R}, [0, \infty))$, for a closed-bounded-valued correspondence $T$,
`IsMultivaluedConeContraction` coincides with `Metric.IsMultivaluedContraction`. -/
theorem isMultivaluedConeContraction_dist_iff_of_isClosedBoundedValued {T : X → Set X}
    (hCB : Metric.IsClosedBoundedValued T) :
    IsMultivaluedConeContraction (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) T ↔
      Metric.IsMultivaluedContraction T :=
  exists_congr fun _ ↦ isMultivaluedConeContractionWith_dist_iff_of_isClosedBoundedValued hCB

end MetricContractionSpecialization

/-! ### Multivalued Berinde and Cho–Saadati–Wang Cone Fixed-Point Theorems -/

section MultivaluedFixedPoint

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : X → X → E}

private lemma convergesTo_of_coneLe_one_div_smul (hP : IsCone P) {v : E} {C : ℝ}
    {y : ℕ → X} {xStar : X}
    (hy : ∀ m : ℕ, coneLe P (d (y m) xStar) ((C * (1 / ((m : ℝ) + 1))) • v)) :
    ConvergesTo P d y xStar := by
  intro c hc
  have hlim : Tendsto (fun m : ℕ ↦ (C * (1 / ((m : ℝ) + 1))) • v) atTop (𝓝 (0 : E)) := by
    have hsc : Tendsto (fun m : ℕ ↦ C * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    simpa only [zero_smul] using hsc.smul_const v
  obtain ⟨N, hN⟩ := eventually_coneLl_of_tendsto_zero hlim hc
  exact ⟨N, fun m hm ↦ hP.coneLl_of_coneLe_of_coneLl (hy m) (hN m hm.le)⟩

/-- **Multivalued Berinde Cone Fixed-Point Theorem** (explicit $(\delta, L)$ form): on a nonempty
complete cone metric space over any solid cone, every multivalued Berinde cone $(\delta, L)$-weak
contraction admits at least one fixed point $x^* \in T(x^*)$. -/
theorem IsMultivaluedConeWeakContractionWith.exists_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {δ L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedConeWeakContractionWith P d δ L T) :
    ∃ xStar : X, IsMultivaluedFixedPt T xStar := by
  classical
  obtain ⟨c₀, hc₀⟩ := hsolid
  have hc₀P : c₀ ∈ P := interior_subset hc₀
  let q : ℝ := (δ + 1) / 2
  have hδq : δ < q := by dsimp [q]; linarith [hT.lt_one]
  have hq₀ : 0 ≤ q := hT.nonneg_delta.trans hδq.le
  have hq_pos : 0 < q := hT.nonneg_delta.trans_lt hδq
  have hq₁ : q < 1 := by dsimp [q]; linarith [hT.lt_one]
  have hq_sub : 0 < q - δ := sub_pos.mpr hδq
  let x₀ : X := Classical.arbitrary X
  obtain ⟨x₁, hx₁⟩ := hT.isConeSeqClosedValued.nonempty x₀
  have hnext : ∀ (n : ℕ) (p : {p : X × X // p.2 ∈ T p.1}),
      ∃ z ∈ T p.1.2, coneLe P (d p.1.2 z) (δ • d p.1.1 p.1.2 + (q ^ (n + 1)) • c₀) := by
    intro n p
    have hε : (q ^ (n + 1)) • c₀ ∈ interior P :=
      smul_mem_interior_of_pos hP hc₀ (pow_pos hq_pos (n + 1))
    have hmem := hT.add_mem_hausdorffUpperSet p.1.2 p.1.1 p.2 hε
    rw [hd.symm p.1.2 p.1.1, hd.self p.1.2, smul_zero, add_zero] at hmem
    exact hmem.2.2 p.1.2 p.2
  let seq : ℕ → {p : X × X // p.2 ∈ T p.1} :=
    Nat.rec ⟨(x₀, x₁), hx₁⟩ fun n p ↦
      ⟨(p.1.2, (hnext n p).choose), (hnext n p).choose_spec.1⟩
  let x : ℕ → X := fun n ↦ (seq n).1.1
  have hx_mem : ∀ n : ℕ, x (n + 1) ∈ T (x n) := fun n ↦ (seq n).2
  have hstep : ∀ n : ℕ,
      coneLe P (d (x (n + 1)) (x (n + 2))) (δ • d (x n) (x (n + 1)) + (q ^ (n + 1)) • c₀) :=
    fun n ↦ (hnext n (seq n)).choose_spec.2
  let v₀ : E := d (x 0) (x 1)
  let c : ℝ := q / (q - δ)
  have hc_nonneg : 0 ≤ c := div_nonneg hq₀ hq_sub.le
  let g : E := v₀ + c • c₀
  have hg : g ∈ P := hP.add_mem (hd.mem_cone (x 0) (x 1)) (hP.smul_mem hc_nonneg hc₀P)
  have hgeom : ∀ n : ℕ, coneLe P (d (x n) (x (n + 1))) ((q ^ n) • g) := by
    intro n
    induction n with
    | zero =>
      change coneLe P v₀ ((1 : ℝ) • (v₀ + c • c₀))
      rw [one_smul, coneLe_iff, add_sub_cancel_left]
      exact hP.smul_mem hc_nonneg hc₀P
    | succ k ih =>
      have h1 := hstep k
      have h2 := hP.coneLe_add_add (hP.coneLe_smul hT.nonneg_delta ih)
        (hP.coneLe_refl ((q ^ (k + 1)) • c₀))
      have h3 : coneLe P (δ • ((q ^ k) • g) + (q ^ (k + 1)) • c₀) ((q ^ (k + 1)) • g) := by
        have hdiff : (q ^ (k + 1)) • g - (δ • ((q ^ k) • g) + (q ^ (k + 1)) • c₀) =
            ((q - δ) * q ^ k) • v₀ := by
          have hcq : (q - δ) * c = q := mul_div_cancel₀ q hq_sub.ne'
          dsimp only [g]
          simp only [smul_add, smul_smul, pow_succ']
          have hc_zero : q * q ^ k * c - (δ * (q ^ k * c) + q * q ^ k) = 0 := by
            calc q * q ^ k * c - (δ * (q ^ k * c) + q * q ^ k)
                = q ^ k * ((q - δ) * c - q) := by ring
              _ = 0 := by rw [hcq, sub_self, mul_zero]
          calc (q * q ^ k) • v₀ + (q * q ^ k * c) • c₀ -
                ((δ * q ^ k) • v₀ + (δ * (q ^ k * c)) • c₀ + (q * q ^ k) • c₀)
              = (q * q ^ k - δ * q ^ k) • v₀ +
                  (q * q ^ k * c - (δ * (q ^ k * c) + q * q ^ k)) • c₀ := by
                    simp only [sub_smul, add_smul]
                    abel
            _ = ((q - δ) * q ^ k) • v₀ := by
                  rw [hc_zero, zero_smul, add_zero]
                  congr 1
                  ring
        rw [coneLe_iff, hdiff]
        exact hP.smul_mem (mul_nonneg hq_sub.le (pow_nonneg hq₀ k)) (hd.mem_cone (x 0) (x 1))
      exact hP.coneLe_trans h1 (hP.coneLe_trans h2 h3)
  obtain ⟨xStar, hxStar⟩ := hcomp x (isCauchySeq_of_step_geom hP hd hq₀ hq₁ hg hgeom)
  have happrox : ∀ m : ℕ, ∃ y ∈ T xStar,
      coneLe P (d y xStar) (((δ + L + 2) * (1 / ((m : ℝ) + 1))) • c₀) := fun m ↦ by
    let ε : E := (1 / ((m : ℝ) + 1)) • c₀
    have hε : ε ∈ interior P := smul_mem_interior_of_pos hP hc₀ (by positivity)
    obtain ⟨N, hN⟩ := convergesTo_iff_ge.mp hxStar ε (coneLl_zero_left.mpr hε)
    have hmem := hT.add_mem_hausdorffUpperSet xStar (x N) (hx_mem N) hε
    rw [hd.symm xStar (x N), hd.symm xStar (x (N + 1))] at hmem
    obtain ⟨y, hy_mem, hdy⟩ := hmem.2.2 (x (N + 1)) (hx_mem N)
    have hd0 : coneLe P (d (x N) xStar) ε := coneLl_imp_coneLe (hN N le_rfl)
    have hd1 : coneLe P (d (x (N + 1)) xStar) ε := coneLl_imp_coneLe (hN (N + 1) (Nat.le_succ N))
    have htri := hd.triangle y xStar (x (N + 1))
    rw [hd.symm y (x (N + 1))] at htri
    have h1 := hP.coneLe_trans htri (hP.coneLe_add_add hdy (hP.coneLe_refl _))
    have h2 := hP.coneLe_add_add
      (hP.coneLe_add_add
        (hP.coneLe_add_add (hP.coneLe_smul hT.nonneg_delta hd0) (hP.coneLe_smul hT.nonneg_L hd1))
        (hP.coneLe_refl ε)) hd1
    have heq : δ • ε + L • ε + ε + ε = ((δ + L + 2) * (1 / ((m : ℝ) + 1))) • c₀ := by
      dsimp only [ε]
      simp only [smul_smul, ← add_smul]
      congr 1; ring
    exact ⟨y, hy_mem, hP.coneLe_trans h1 (heq ▸ h2)⟩
  let y : ℕ → X := fun m ↦ (happrox m).choose
  have hy_mem : ∀ m : ℕ, y m ∈ T xStar := fun m ↦ (happrox m).choose_spec.1
  have hy_conv : ConvergesTo P d y xStar :=
    convergesTo_of_coneLe_one_div_smul hP fun m ↦ (happrox m).choose_spec.2
  exact ⟨xStar, (hT.isConeSeqClosedValued.isConeSeqClosed xStar) y hy_mem xStar hy_conv⟩

/-- **Multivalued Berinde Cone Fixed-Point Theorem**: every multivalued Berinde cone weak
contraction on a nonempty complete cone metric space over any solid cone admits a fixed point. -/
theorem IsMultivaluedConeWeakContraction.exists_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {T : X → Set X} (hT : IsMultivaluedConeWeakContraction P d T) :
    ∃ xStar : X, IsMultivaluedFixedPt T xStar :=
  let ⟨_, _, h⟩ := hT; h.exists_fixedPt hP hsolid hd hcomp

/-- **Cho–Saadati–Wang Cone Nadler Fixed-Point Theorem** (explicit $k$ form): every multivalued cone
$k$-contraction on a nonempty complete cone metric space over any solid cone admits at least one
fixed point $x^* \in T(x^*)$. -/
theorem IsMultivaluedConeContractionWith.exists_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {k : ℝ} {T : X → Set X}
    (hT : IsMultivaluedConeContractionWith P d k T) :
    ∃ xStar : X, IsMultivaluedFixedPt T xStar :=
  hT.isMultivaluedConeWeakContractionWith.exists_fixedPt hP hsolid hd hcomp

/-- **Cho–Saadati–Wang Cone Nadler Fixed-Point Theorem**: every multivalued cone contraction on a
nonempty complete cone metric space over any solid cone admits at least one fixed point. -/
theorem IsMultivaluedConeContraction.exists_fixedPt [Nonempty X] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomp : IsComplete P d) {T : X → Set X} (hT : IsMultivaluedConeContraction P d T) :
    ∃ xStar : X, IsMultivaluedFixedPt T xStar :=
  let ⟨_, hk⟩ := hT; hk.exists_fixedPt hP hsolid hd hcomp

/-! ### Single-Valued to Multivalued Bridges and Infinite-Dimensional Benchmarks -/

/-- Over any solid cone, every single-valued Berinde cone $(\delta, L)$-weak contraction
$f : X \to X$ induces a multivalued Berinde cone $(\delta, L)$-weak contraction
$x \mapsto \{f(x)\}$. -/
theorem IsConeWeakContractionWith.isMultivaluedConeWeakContractionWith_singleton (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    {δ L : ℝ} {f : X → X} (hf : IsConeWeakContractionWith P d δ L f) :
    IsMultivaluedConeWeakContractionWith P d δ L (fun x ↦ {f x}) := by
  refine ⟨isConeSeqClosedValued_singleton hP hsolid hd f, hf.nonneg_delta, hf.lt_one,
    hf.nonneg_L, fun x y z hz ε hε ↦ ?_⟩
  rw [mem_singleton_iff.mp hz, mem_hausdorffUpperSet_singleton_iff hP hd]
  have hswap := hf.coneLe_add y x
  rw [hd.symm (f y) (f x), hd.symm y x] at hswap
  have hadd : coneLe P (δ • d x y + L • d x (f y)) (δ • d x y + L • d x (f y) + ε) := by
    rw [coneLe_iff, add_sub_cancel_left]
    exact interior_subset hε
  exact hP.coneLe_trans hswap hadd

/-- Over any solid cone, every single-valued Berinde cone weak contraction induces a multivalued
Berinde cone weak contraction via $x \mapsto \{f(x)\}$. -/
theorem IsConeWeakContraction.isMultivaluedConeWeakContraction_singleton (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) {f : X → X}
    (hf : IsConeWeakContraction P d f) :
    IsMultivaluedConeWeakContraction P d (fun x ↦ {f x}) :=
  let ⟨_, _, h⟩ := hf
  (h.isMultivaluedConeWeakContractionWith_singleton hP hsolid hd).isMultivaluedConeWeakContraction

/-- Over any solid cone, every single-valued cone $k$-contraction $f : X \to X$ induces a
multivalued cone $k$-contraction $x \mapsto \{f(x)\}$. -/
theorem IsConeContractionWith.isMultivaluedConeContractionWith_singleton (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) {k : ℝ}
    {f : X → X} (hf : IsConeContractionWith P d k f) :
    IsMultivaluedConeContractionWith P d k (fun x ↦ {f x}) := by
  refine ⟨isConeSeqClosedValued_singleton hP hsolid hd f, hf.nonneg, hf.lt_one,
    fun x y ε hε ↦ ?_⟩
  rw [mem_hausdorffUpperSet_singleton_iff hP hd]
  have hadd : coneLe P (k • d x y) (k • d x y + ε) := by
    rw [coneLe_iff, add_sub_cancel_left]
    exact interior_subset hε
  exact hP.coneLe_trans (hf.coneLe_smul x y) hadd

/-- Over any solid cone, every single-valued cone contraction induces a multivalued cone
contraction via $x \mapsto \{f(x)\}$. -/
theorem IsConeContraction.isMultivaluedConeContraction_singleton (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) {f : X → X}
    (hf : IsConeContraction P d f) :
    IsMultivaluedConeContraction P d (fun x ↦ {f x}) :=
  let ⟨_, hk⟩ := hf
  (hk.isMultivaluedConeContractionWith_singleton hP hsolid hd).isMultivaluedConeContraction

end MultivaluedFixedPoint

/-- `almostContractionTwoFixedMap` is a Berinde cone $(1/2, 2)$-weak contraction on
$(\mathbb{R}, \mathrm{dist})$ over $[0, \infty)$ admitting two distinct fixed points. -/
theorem isConeWeakContractionWith_almostContractionTwoFixedMap :
    IsConeWeakContractionWith (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) (1 / 2) 2
      almostContractionTwoFixedMap :=
  isConeWeakContractionWith_dist_iff.mpr isAlmostContraction_almostContractionTwoFixedMap

/-- `almostContractionTwoFixedMap` is not a cone contraction for any constant $k$, separating
`IsConeWeakContraction` from `IsConeContraction`. -/
theorem not_isConeContraction_almostContractionTwoFixedMap :
    ¬ IsConeContraction (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) almostContractionTwoFixedMap := by
  rintro ⟨k, hk⟩
  exact zero_ne_one (hk.eq_of_isFixedPt isCone_Ici isConeMetric_dist
    isFixedPt_almostContractionTwoFixedMap_zero isFixedPt_almostContractionTwoFixedMap_one)

section ContinuousMapBenchmarks

/-- Non-singleton multivalued band correspondence
$T(f) = \{g \in C(K, \mathbb{R}) : \forall t \in K,\; \frac{1}{2} f(t) \le g(t) \le \frac{1}{2}
f(t) + 1\}$ on $C(K, \mathbb{R})$. -/
@[expose]
def halfBandContinuousMap {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) : Set C(K, ℝ) :=
  {g | ∀ t : K, (1 / 2 : ℝ) * f t ≤ g t ∧ g t ≤ (1 / 2 : ℝ) * f t + 1}

lemma halfBandContinuousMap_def {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) :
    halfBandContinuousMap f =
      {g | ∀ t : K, (1 / 2 : ℝ) * f t ≤ g t ∧ g t ≤ (1 / 2 : ℝ) * f t + 1} := rfl

@[grind =]
lemma mem_halfBandContinuousMap_iff {K : Type*} [TopologicalSpace K] {f g : C(K, ℝ)} :
    g ∈ halfBandContinuousMap f ↔
      ∀ t : K, (1 / 2 : ℝ) * f t ≤ g t ∧ g t ≤ (1 / 2 : ℝ) * f t + 1 := Iff.rfl

/-- Fixed-point-free multivalued shift correspondence
$S(f) = \{g \in C(K, \mathbb{R}) : \forall t \in K,\; f(t) + 1 \le g(t) \le f(t) + 2\}$ on
$C(K, \mathbb{R})$. -/
@[expose]
def shiftBandContinuousMap {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) : Set C(K, ℝ) :=
  {g | ∀ t : K, f t + 1 ≤ g t ∧ g t ≤ f t + 2}

lemma shiftBandContinuousMap_def {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) :
    shiftBandContinuousMap f = {g | ∀ t : K, f t + 1 ≤ g t ∧ g t ≤ f t + 2} := rfl

@[grind =]
lemma mem_shiftBandContinuousMap_iff {K : Type*} [TopologicalSpace K] {f g : C(K, ℝ)} :
    g ∈ shiftBandContinuousMap f ↔ ∀ t : K, f t + 1 ≤ g t ∧ g t ≤ f t + 2 := Iff.rfl

section CompactBenchmarks

variable {K : Type*} [TopologicalSpace K]

/-- On any nonempty space $K$, every value `halfBandContinuousMap f` contains at least two distinct
functions (hence is genuinely non-singleton). -/
theorem exists_ne_mem_halfBandContinuousMap [Nonempty K] (f : C(K, ℝ)) :
    ∃ g₁ ∈ halfBandContinuousMap f, ∃ g₂ ∈ halfBandContinuousMap f, g₁ ≠ g₂ := by
  let g₁ : C(K, ℝ) := (1 / 2 : ℝ) • f
  let g₂ : C(K, ℝ) := (1 / 2 : ℝ) • f + ContinuousMap.const K 1
  refine ⟨g₁, fun t ↦ ?_, g₂, fun t ↦ ?_, fun h ↦ ?_⟩
  · simp [g₁]
  · simp [g₂]
  · obtain ⟨t₀⟩ := ‹Nonempty K›
    have ht := DFunLike.congr_fun h t₀
    simp [g₁, g₂] at ht

/-- On a nonempty compact space $K$, `halfBandContinuousMap` has nonempty sequentially cone-closed
values in $(C(K, \mathbb{R}), d_{C(K)})$ over `posConeContinuousMap K`. -/
theorem isConeSeqClosedValued_halfBandContinuousMap [CompactSpace K] [Nonempty K] :
    IsConeSeqClosedValued (posConeContinuousMap K) absSubContinuousMap
      (halfBandContinuousMap (K := K)) := by
  intro f
  refine ⟨⟨(1 / 2 : ℝ) • f, fun t ↦ by simp⟩, fun u hu g hug t ↦ ?_⟩
  have heval : Continuous (fun h : C(K, ℝ) ↦ h t) :=
    (LipschitzWith.mk_one fun _ _ ↦ ContinuousMap.dist_apply_le_dist t).continuous
  have htend : Tendsto (fun n : ℕ ↦ u n t) atTop (𝓝 (g t)) :=
    (heval.tendsto g).comp (convergesTo_absSubContinuousMap_iff.mp hug)
  exact ⟨ge_of_tendsto' htend fun n ↦ (hu n t).1, le_of_tendsto' htend fun n ↦ (hu n t).2⟩

/-- On a nonempty compact space $K$, `halfBandContinuousMap` is a multivalued cone
$(1/2)$-contraction on $(C(K, \mathbb{R}), d_{C(K)})$ over `posConeContinuousMap K`. -/
theorem isMultivaluedConeContractionWith_halfBandContinuousMap [CompactSpace K] [Nonempty K] :
    IsMultivaluedConeContractionWith (posConeContinuousMap K) absSubContinuousMap (1 / 2)
      (halfBandContinuousMap (K := K)) := by
  refine ⟨isConeSeqClosedValued_halfBandContinuousMap, by norm_num, by norm_num,
    fun f₁ f₂ ε hε ↦ ?_⟩
  have hexact : (1 / 2 : ℝ) • absSubContinuousMap f₁ f₂ ∈
      hausdorffUpperSet (posConeContinuousMap K) absSubContinuousMap
        (halfBandContinuousMap f₁) (halfBandContinuousMap f₂) := by
    refine ⟨isCone_posConeContinuousMap.smul_mem (by norm_num)
      (isConeMetric_absSubContinuousMap.mem_cone f₁ f₂), fun g₁ hg₁ ↦ ?_, fun g₂ hg₂ ↦ ?_⟩
    · let g₂ : C(K, ℝ) := g₁ + (1 / 2 : ℝ) • (f₂ - f₁)
      refine ⟨g₂, fun t ↦ ?_, coneLe_posConeContinuousMap_iff.mpr fun t ↦ ?_⟩
      · have h₁ := hg₁ t
        simp only [g₂, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          smul_eq_mul]
        exact ⟨by linarith, by linarith⟩
      · simp only [g₂, absSubContinuousMap_apply, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
        have heq : g₁ t - (g₁ t + 1 / 2 * (f₂ t - f₁ t)) = -(1 / 2 * (f₂ t - f₁ t)) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_sub_comm (f₂ t) (f₁ t)]
    · let g₁ : C(K, ℝ) := g₂ + (1 / 2 : ℝ) • (f₁ - f₂)
      refine ⟨g₁, fun t ↦ ?_, coneLe_posConeContinuousMap_iff.mpr fun t ↦ ?_⟩
      · have h₂ := hg₂ t
        simp only [g₁, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          smul_eq_mul]
        exact ⟨by linarith, by linarith⟩
      · simp only [g₁, absSubContinuousMap_apply, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
        have heq : g₂ t - (g₂ t + 1 / 2 * (f₁ t - f₂ t)) = -(1 / 2 * (f₁ t - f₂ t)) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hle : coneLe (posConeContinuousMap K) ((1 / 2 : ℝ) • absSubContinuousMap f₁ f₂)
      ((1 / 2 : ℝ) • absSubContinuousMap f₁ f₂ + ε) := by
    rw [coneLe_iff, add_sub_cancel_left]
    exact interior_subset hε
  exact mem_hausdorffUpperSet_of_coneLe isCone_posConeContinuousMap hexact hle

/-- The zero function is a multivalued fixed point of `halfBandContinuousMap`. -/
theorem isMultivaluedFixedPt_halfBandContinuousMap_zero :
    IsMultivaluedFixedPt (halfBandContinuousMap (K := K)) 0 :=
  fun _ ↦ by simp

/-- The constant-two function is a multivalued fixed point of `halfBandContinuousMap`. -/
theorem isMultivaluedFixedPt_halfBandContinuousMap_two :
    IsMultivaluedFixedPt (halfBandContinuousMap (K := K)) (ContinuousMap.const K 2) :=
  fun _ ↦ by norm_num

/-- On a nonempty compact space $K$, `shiftBandContinuousMap` has nonempty sequentially cone-closed
values in $(C(K, \mathbb{R}), d_{C(K)})$ over `posConeContinuousMap K`. -/
theorem isConeSeqClosedValued_shiftBandContinuousMap [CompactSpace K] [Nonempty K] :
    IsConeSeqClosedValued (posConeContinuousMap K) absSubContinuousMap
      (shiftBandContinuousMap (K := K)) := by
  intro f
  refine ⟨⟨f + ContinuousMap.const K 1, fun t ↦ by simp⟩, fun u hu g hug t ↦ ?_⟩
  have heval : Continuous (fun h : C(K, ℝ) ↦ h t) :=
    (LipschitzWith.mk_one fun _ _ ↦ ContinuousMap.dist_apply_le_dist t).continuous
  have htend : Tendsto (fun n : ℕ ↦ u n t) atTop (𝓝 (g t)) :=
    (heval.tendsto g).comp (convergesTo_absSubContinuousMap_iff.mp hug)
  exact ⟨ge_of_tendsto' htend fun n ↦ (hu n t).1, le_of_tendsto' htend fun n ↦ (hu n t).2⟩

/-- On any nonempty space $K$, `shiftBandContinuousMap` admits no multivalued fixed point. -/
theorem not_exists_isMultivaluedFixedPt_shiftBandContinuousMap [Nonempty K] :
    ¬ ∃ f : C(K, ℝ), IsMultivaluedFixedPt (shiftBandContinuousMap (K := K)) f := by
  rintro ⟨f, hf⟩
  obtain ⟨t₀⟩ := ‹Nonempty K›
  linarith [(hf t₀).1]

/-- On a nonempty compact space $K$, `shiftBandContinuousMap` is not a multivalued Berinde cone weak
contraction for any parameters $(\delta, L)$. -/
theorem not_isMultivaluedConeWeakContraction_shiftBandContinuousMap [CompactSpace K] [Nonempty K] :
    ¬ IsMultivaluedConeWeakContraction (posConeContinuousMap K) absSubContinuousMap
      (shiftBandContinuousMap (K := K)) := by
  intro hS
  exact not_exists_isMultivaluedFixedPt_shiftBandContinuousMap
    (hS.exists_fixedPt isCone_posConeContinuousMap interior_posConeContinuousMap_nonempty
      isConeMetric_absSubContinuousMap isComplete_absSubContinuousMap)

end CompactBenchmarks

/-- Infinite-dimensional non-singleton multivalued cone $(1/2)$-contraction benchmark on the Banach
space $C([0, 1], \mathbb{R})$. -/
theorem isMultivaluedConeContractionWith_halfBand_unitInterval :
    IsMultivaluedConeContractionWith (posConeContinuousMap (Set.Icc (0 : ℝ) 1))
      absSubContinuousMap (1 / 2) (halfBandContinuousMap (K := Set.Icc (0 : ℝ) 1)) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  exact isMultivaluedConeContractionWith_halfBandContinuousMap

/-- Infinite-dimensional fixed-point-free negative benchmark on $C([0, 1], \mathbb{R})$ refuting
`IsMultivaluedConeWeakContraction`. -/
theorem not_isMultivaluedConeWeakContraction_shiftBand_unitInterval :
    ¬ IsMultivaluedConeWeakContraction (posConeContinuousMap (Set.Icc (0 : ℝ) 1))
      absSubContinuousMap (shiftBandContinuousMap (K := Set.Icc (0 : ℝ) 1)) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  exact not_isMultivaluedConeWeakContraction_shiftBandContinuousMap

end ContinuousMapBenchmarks

end PaperLib.ConeMetric
