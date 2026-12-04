module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Opens

/-!
# Bounded Open Sets, Compact Containment, and Inner Regular Envelopes

This module develops the distributive lattice $\mathcal{A}_0(G)$ of bounded open subsets of a
topological space $G$ equipped with a bornology, the compact containment relation $B \Subset A$,
metric $\delta$-shrinkages and canonical inner exhaustions on pseudometric spaces, structural
predicates on set functions $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ (increasing, inner regular,
subadditive, superadditive, and measure representations), and the inner regular envelope
$\alpha_-(A) := \sup_{B \Subset A} \alpha(B)$.

## Main declarations

- `PaperLib.MeasureTheory.BoundedOpenSet`: the distributive lattice $\mathcal{A}_0(G)$ of bounded
  open subsets of $G$, ordered by set inclusion via `SetLike`.
- `PaperLib.MeasureTheory.BoundedOpenSet.toOpens`,
  `PaperLib.MeasureTheory.BoundedOpenSet.sdiffClosed`: coercion to `TopologicalSpace.Opens G`
  and relative complement $A \setminus F$ by a closed set $F$.
- `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained`: compact containment $B \Subset A$,
  meaning that $\overline{B}$ is compact and $\overline{B} \subseteq A$.
- `PaperLib.MeasureTheory.BoundedOpenSet.shrinkage`,
  `PaperLib.MeasureTheory.BoundedOpenSet.exhaustion`: metric $\delta$-shrinkage
  $\{x \in A : \delta < \mathrm{dist}(x, A^c)\}$ and canonical inner exhaustion
  $A_k := A_{((k+1)^{-1})}$.
- `PaperLib.MeasureTheory.BoundedOpenSet.exists_isCompactlyContained_between`,
  `PaperLib.MeasureTheory.BoundedOpenSet.exists_isCompactlyContained_of_sup`: compact interpolation
  and compact union splitting on proper pseudometric spaces.
- `PaperLib.MeasureTheory.IsIncreasing`, `PaperLib.MeasureTheory.IsInnerRegular`,
  `PaperLib.MeasureTheory.IsSubadditive`, `PaperLib.MeasureTheory.IsSuperadditive`,
  `PaperLib.MeasureTheory.IsMeasure`: structural predicates on set functions
  $\alpha : \mathcal{A}_0(G) \to [0, \infty]$.
- `PaperLib.MeasureTheory.setInnerRegularEnvelope`: the inner regular envelope $\alpha_-$ of
  $\alpha$, with preservation of superadditivity, subadditivity, inner regularity, and idempotence.

## Source correspondence

- Subsection (`\label{subsec:bounded-open-sets}`):
  - Definition (`\label{def:hfmp-bounded-open-sets-and-set-functions}`):
    `PaperLib.MeasureTheory.BoundedOpenSet`, `PaperLib.MeasureTheory.BoundedOpenSet.toOpens`,
    `PaperLib.MeasureTheory.BoundedOpenSet.sdiffClosed`,
    `PaperLib.MeasureTheory.BoundedOpenSet.ball`,
    `PaperLib.MeasureTheory.BoundedOpenSet.shrinkage`,
    `PaperLib.MeasureTheory.BoundedOpenSet.exhaustion`,
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained`,
    `PaperLib.MeasureTheory.BoundedOpenSet.exists_isCompactlyContained`,
    `PaperLib.MeasureTheory.BoundedOpenSet.exists_not_isCompactlyContained`,
    `PaperLib.MeasureTheory.IsIncreasing`, `PaperLib.MeasureTheory.exists_isIncreasing`,
    `PaperLib.MeasureTheory.exists_not_isIncreasing`, `PaperLib.MeasureTheory.IsInnerRegular`,
    `PaperLib.MeasureTheory.exists_isInnerRegular`,
    `PaperLib.MeasureTheory.exists_not_isInnerRegular`,
    `PaperLib.MeasureTheory.setInnerRegularEnvelope`, `PaperLib.MeasureTheory.IsSubadditive`,
    `PaperLib.MeasureTheory.exists_isSubadditive`,
    `PaperLib.MeasureTheory.exists_not_isSubadditive`,
    `PaperLib.MeasureTheory.IsSuperadditive`, `PaperLib.MeasureTheory.exists_isSuperadditive`,
    `PaperLib.MeasureTheory.exists_not_isSuperadditive`, `PaperLib.MeasureTheory.IsMeasure`,
    `PaperLib.MeasureTheory.exists_isMeasure`, `PaperLib.MeasureTheory.exists_not_isMeasure`
  - Lemma (`\label{lem:compact-containment-lattice-properties}`):
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained.le`,
    `PaperLib.MeasureTheory.BoundedOpenSet.isCompactlyContained_bot`,
    `PaperLib.MeasureTheory.BoundedOpenSet.isCompactlyContained_bot_right_iff`,
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained.mono_left`,
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained.mono_right`,
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained.sup`,
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained.sup_sup`,
    `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained.inf_inf`
  - Lemma (`\label{lem:hfmp-compact-interpolation-and-splitting}`):
    `PaperLib.MeasureTheory.IsInnerRegular.isIncreasing`,
    `PaperLib.MeasureTheory.isIncreasing_setInnerRegularEnvelope`,
    `PaperLib.MeasureTheory.setInnerRegularEnvelope_le_of_isIncreasing`,
    `PaperLib.MeasureTheory.setInnerRegularEnvelope_bot`,
    `PaperLib.MeasureTheory.setInnerRegularEnvelope_eq_self_iff_isInnerRegular`,
    `PaperLib.MeasureTheory.IsSuperadditive.setInnerRegularEnvelope`,
    `PaperLib.MeasureTheory.IsSubadditive.finset_le`,
    `PaperLib.MeasureTheory.BoundedOpenSet.isCompactlyContained_iff_closure_subset`,
    `PaperLib.MeasureTheory.BoundedOpenSet.monotone_exhaustion`,
    `PaperLib.MeasureTheory.BoundedOpenSet.isCompactlyContained_exhaustion_succ`,
    `PaperLib.MeasureTheory.BoundedOpenSet.isCompactlyContained_exhaustion`,
    `PaperLib.MeasureTheory.BoundedOpenSet.iUnion_exhaustion_eq`,
    `PaperLib.MeasureTheory.BoundedOpenSet.exists_subset_exhaustion_of_isCompact`,
    `PaperLib.MeasureTheory.BoundedOpenSet.exists_isCompactlyContained_between`,
    `PaperLib.MeasureTheory.isInnerRegular_setInnerRegularEnvelope`,
    `PaperLib.MeasureTheory.setInnerRegularEnvelope_idem`,
    `PaperLib.MeasureTheory.BoundedOpenSet.exists_isCompactlyContained_of_sup`,
    `PaperLib.MeasureTheory.IsSubadditive.setInnerRegularEnvelope`
- Subsection (`\label{subsec:degiorgi-letta-criterion}`):
  - Theorem (`\label{thm:hfmp-degiorgi-letta-criterion}`, forward measure properties):
    `PaperLib.MeasureTheory.IsMeasure.apply_bot_eq_zero`,
    `PaperLib.MeasureTheory.IsMeasure.isIncreasing`,
    `PaperLib.MeasureTheory.IsMeasure.isSubadditive`,
    `PaperLib.MeasureTheory.IsMeasure.isSuperadditive`,
    `PaperLib.MeasureTheory.IsMeasure.isInnerRegular`
-/

public section

open MeasureTheory

namespace PaperLib.MeasureTheory

section BoundedOpenSet

open Set Bornology

/-- The family $\mathcal{A}_0(G)$ of all bounded open subsets of a topological space $G$ equipped
with a bornology. -/
structure BoundedOpenSet (G : Type*) [TopologicalSpace G] [Bornology G] where
  /-- The underlying subset of $G$ of a bounded open set. -/
  carrier : Set G
  /-- The underlying subset is open in $G$. -/
  is_open' : IsOpen carrier
  /-- The underlying subset is bounded in $G$. -/
  is_bounded' : IsBounded carrier

namespace BoundedOpenSet

/-- Two bounded open sets are equal if their underlying subsets of $G$ coincide. -/
@[ext (iff := false)]
protected theorem ext {G : Type*} {t : TopologicalSpace G} {b : Bornology G}
    {x y : @BoundedOpenSet G t b} (h : x.carrier = y.carrier) : x = y := by
  cases x; cases y; congr

/-- Two bounded open sets are equal if and only if their underlying subsets of $G$ coincide. -/
protected theorem ext_iff {G : Type*} {t : TopologicalSpace G} {b : Bornology G}
    {x y : @BoundedOpenSet G t b} : x = y ↔ x.carrier = y.carrier :=
  ⟨congrArg carrier, BoundedOpenSet.ext⟩

variable {G : Type*} [TopologicalSpace G] [Bornology G]

/-- `PaperLib.MeasureTheory.BoundedOpenSet` is a `SetLike` subobject of $G$. -/
instance instSetLike : SetLike (BoundedOpenSet G) G where
  coe := BoundedOpenSet.carrier
  coe_injective := fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ ↦ by congr

/-- `PaperLib.MeasureTheory.BoundedOpenSet` is partially ordered by set inclusion via
`SetLike`. -/
instance instPartialOrder : PartialOrder (BoundedOpenSet G) := .ofSetLike (BoundedOpenSet G)

/-- The `carrier` field of a bounded open set coincides with its `SetLike` coercion to `Set G`. -/
@[simp, grind =] lemma carrier_eq_coe (A : BoundedOpenSet G) : A.carrier = (A : Set G) := rfl

/-- Coercing a constructed `BoundedOpenSet` to `Set G` recovers its underlying set. -/
@[simp, grind =]
lemma coe_mk (s : Set G) (ho : IsOpen s) (hb : IsBounded s) :
    ((⟨s, ho, hb⟩ : BoundedOpenSet G) : Set G) = s := rfl

/-- Membership in a constructed `BoundedOpenSet` is membership in its underlying set. -/
@[simp, grind =]
lemma mem_mk {x : G} {s : Set G} {ho : IsOpen s} {hb : IsBounded s} :
    x ∈ (⟨s, ho, hb⟩ : BoundedOpenSet G) ↔ x ∈ s := Iff.rfl

/-- Coercion from `PaperLib.MeasureTheory.BoundedOpenSet` to subsets of $G$ is injective. -/
lemma coe_injective : Function.Injective (fun A : BoundedOpenSet G ↦ (A : Set G)) :=
  SetLike.coe_injective

/-- Two bounded open sets have equal underlying sets if and only if they are equal. -/
@[grind =] lemma coe_inj {A B : BoundedOpenSet G} : (A : Set G) = B ↔ A = B := SetLike.coe_set_eq

/-- Every element of `PaperLib.MeasureTheory.BoundedOpenSet` is an open subset of $G$. -/
lemma isOpen (A : BoundedOpenSet G) : IsOpen (A : Set G) := A.is_open'

/-- Every element of `PaperLib.MeasureTheory.BoundedOpenSet` is a bounded subset of $G$. -/
lemma isBounded (A : BoundedOpenSet G) : IsBounded (A : Set G) := A.is_bounded'

/-- Every element of `PaperLib.MeasureTheory.BoundedOpenSet` in a Borel space is measurable. -/
lemma measurableSet [MeasurableSpace G] [BorelSpace G] (A : BoundedOpenSet G) :
    MeasurableSet (A : Set G) := A.isOpen.measurableSet

/-- `PaperLib.MeasureTheory.BoundedOpenSet` forms a distributive lattice under union and
intersection, ordered by set inclusion. -/
instance instDistribLattice : DistribLattice (BoundedOpenSet G) where
  sup A B := ⟨(A : Set G) ∪ B, A.isOpen.union B.isOpen, A.isBounded.union B.isBounded⟩
  inf A B := ⟨(A : Set G) ∩ B, A.isOpen.inter B.isOpen, A.isBounded.subset inter_subset_left⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  le_sup_inf A B C := (union_inter_distrib_left (A : Set G) B C).ge

/-- The underlying set of the supremum $A \sqcup B$ is the union $A \cup B$. -/
@[simp, grind =]
lemma coe_sup (A B : BoundedOpenSet G) :
    ((A ⊔ B : BoundedOpenSet G) : Set G) = (A : Set G) ∪ B := rfl

/-- Membership in $A \sqcup B$ is equivalent to membership in $A$ or $B$. -/
@[simp, grind =]
lemma mem_sup {x : G} {A B : BoundedOpenSet G} : x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

/-- The underlying set of the infimum $A \sqcap B$ is the intersection $A \cap B$. -/
@[simp, grind =]
lemma coe_inf (A B : BoundedOpenSet G) :
    ((A ⊓ B : BoundedOpenSet G) : Set G) = (A : Set G) ∩ B := rfl

/-- Membership in $A \sqcap B$ is equivalent to membership in both $A$ and $B$. -/
@[simp, grind =]
lemma mem_inf {x : G} {A B : BoundedOpenSet G} : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

/-- The partial order $A \le B$ on `PaperLib.MeasureTheory.BoundedOpenSet` is set inclusion
$A \subseteq B$. -/
@[grind =] lemma le_def {A B : BoundedOpenSet G} : A ≤ B ↔ (A : Set G) ⊆ B := Iff.rfl

/-- Inclusion of underlying sets `(A : Set G) ⊆ B` is equivalent to $A \le B$. -/
@[grind =] lemma coe_subset_coe {A B : BoundedOpenSet G} : (A : Set G) ⊆ B ↔ A ≤ B := Iff.rfl

/-- The empty set $\emptyset \in \mathcal{A}_0(G)$ is the least element of
`PaperLib.MeasureTheory.BoundedOpenSet`. -/
instance instOrderBot : OrderBot (BoundedOpenSet G) where
  bot := ⟨∅, isOpen_empty, isBounded_empty⟩
  bot_le _ := empty_subset _

/-- The underlying set of $\bot : \mathcal{A}_0(G)$ is the empty set $\emptyset$. -/
@[simp, grind =] lemma coe_bot : ((⊥ : BoundedOpenSet G) : Set G) = ∅ := rfl

/-- No point of $G$ belongs to the empty bounded open set $\bot$. -/
@[simp] lemma notMem_bot (x : G) : x ∉ (⊥ : BoundedOpenSet G) := id

/-- `PaperLib.MeasureTheory.BoundedOpenSet` is inhabited by $\bot = \emptyset$. -/
instance instInhabited : Inhabited (BoundedOpenSet G) := ⟨⊥⟩

/-- The underlying set of a finite supremum `s.sup f` in `PaperLib.MeasureTheory.BoundedOpenSet` is
the indexed union $\bigcup_{i \in s} f(i)$. -/
@[simp, grind =]
lemma coe_finsetSup {ι : Type*} (s : Finset ι) (f : ι → BoundedOpenSet G) :
    ((s.sup f : BoundedOpenSet G) : Set G) = ⋃ i ∈ s, (f i : Set G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [ih]

/-- View a bounded open set $A \in \mathcal{A}_0(G)$ as an element of `TopologicalSpace.Opens G`
by forgetting boundedness. -/
def toOpens (A : BoundedOpenSet G) : TopologicalSpace.Opens G := ⟨(A : Set G), A.isOpen⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.BoundedOpenSet.toOpens`. -/
lemma toOpens_def (A : BoundedOpenSet G) : A.toOpens = ⟨(A : Set G), A.isOpen⟩ := by
  rw [toOpens]

/-- The underlying set of `A.toOpens` coincides with the underlying set of `A`. -/
@[simp, grind =] lemma coe_toOpens (A : BoundedOpenSet G) : (A.toOpens : Set G) = (A : Set G) := by
  rw [toOpens]; rfl

/-- Membership in `A.toOpens` is equivalent to membership in `A`. -/
@[simp, grind =]
lemma mem_toOpens {x : G} {A : BoundedOpenSet G} : x ∈ A.toOpens ↔ x ∈ A := by
  rw [toOpens]; rfl

/-- Removing a closed set $F$ from a bounded open set $A$ yields the bounded open set
$A \setminus F \in \mathcal{A}_0(G)$. -/
def sdiffClosed (A : BoundedOpenSet G) (F : Set G) (hF : IsClosed F) : BoundedOpenSet G :=
  ⟨(A : Set G) \ F, A.isOpen.sdiff hF, A.isBounded.subset sdiff_subset⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.BoundedOpenSet.sdiffClosed`. -/
lemma sdiffClosed_def (A : BoundedOpenSet G) (F : Set G) (hF : IsClosed F) :
    A.sdiffClosed F hF = ⟨(A : Set G) \ F, A.isOpen.sdiff hF, A.isBounded.subset sdiff_subset⟩ := by
  rw [sdiffClosed]

/-- The underlying set of `A.sdiffClosed F hF` is the set difference $A \setminus F$. -/
@[simp, grind =]
lemma coe_sdiffClosed (A : BoundedOpenSet G) (F : Set G) (hF : IsClosed F) :
    (A.sdiffClosed F hF : Set G) = (A : Set G) \ F := by
  rw [sdiffClosed]; rfl

/-- Membership in `A.sdiffClosed F hF` is equivalent to membership in $A$ and non-membership in
$F$. -/
@[simp, grind =]
lemma mem_sdiffClosed {x : G} {A : BoundedOpenSet G} {F : Set G} {hF : IsClosed F} :
    x ∈ A.sdiffClosed F hF ↔ x ∈ A ∧ x ∉ F := by
  rw [sdiffClosed]; rfl

/-- A bounded open set $B \in \mathcal{A}_0(G)$ is compactly contained in $A \in \mathcal{A}_0(G)$
($B \Subset A$) if its closure $\overline{B}$ is compact and $\overline{B} \subseteq A$. -/
@[expose] def IsCompactlyContained (B A : BoundedOpenSet G) : Prop :=
  IsCompact (closure (B : Set G)) ∧ closure (B : Set G) ⊆ A

/-- Defining characterization of `PaperLib.MeasureTheory.BoundedOpenSet.IsCompactlyContained`. -/
@[grind =]
lemma isCompactlyContained_iff {B A : BoundedOpenSet G} :
    B.IsCompactlyContained A ↔ IsCompact (closure (B : Set G)) ∧ closure (B : Set G) ⊆ A :=
  Iff.rfl

/-- If $B \Subset A$, then the closure $\overline{B}$ is compact. -/
lemma IsCompactlyContained.isCompact_closure {B A : BoundedOpenSet G}
    (h : B.IsCompactlyContained A) : IsCompact (closure (B : Set G)) := h.1

/-- If $B \Subset A$, then the closure $\overline{B}$ is contained in $A$. -/
lemma IsCompactlyContained.closure_subset {B A : BoundedOpenSet G}
    (h : B.IsCompactlyContained A) : closure (B : Set G) ⊆ A := h.2

/-- Compact containment $B \Subset A$ implies inclusion $B \le A$. -/
lemma IsCompactlyContained.le {B A : BoundedOpenSet G}
    (h : B.IsCompactlyContained A) : B ≤ A := subset_closure.trans h.2

/-- The empty bounded open set $\bot$ is compactly contained in every $A \in \mathcal{A}_0(G)$. -/
lemma isCompactlyContained_bot (A : BoundedOpenSet G) :
    (⊥ : BoundedOpenSet G).IsCompactlyContained A := by simp [isCompactlyContained_iff]

/-- A bounded open set $B \in \mathcal{A}_0(G)$ is compactly contained in $\bot$ if and only if
$B = \bot$. -/
@[simp, grind =]
lemma isCompactlyContained_bot_right_iff {B : BoundedOpenSet G} :
    B.IsCompactlyContained ⊥ ↔ B = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp h.le, by rintro rfl; exact isCompactlyContained_bot ⊥⟩

/-- Compact containment $B \Subset A$ is monotone in the right argument $A$. -/
lemma IsCompactlyContained.mono_right {B A A' : BoundedOpenSet G}
    (h : B.IsCompactlyContained A) (hAA' : A ≤ A') : B.IsCompactlyContained A' :=
  ⟨h.1, h.2.trans hAA'⟩

/-- Compact containment $B \Subset A$ is antitone in the left argument $B$. -/
lemma IsCompactlyContained.mono_left {B' B A : BoundedOpenSet G}
    (hBB' : B' ≤ B) (h : B.IsCompactlyContained A) : B'.IsCompactlyContained A :=
  ⟨h.1.of_isClosed_subset isClosed_closure (closure_mono hBB'), (closure_mono hBB').trans h.2⟩

/-- If $B_1 \Subset A$ and $B_2 \Subset A$, then $B_1 \sqcup B_2 \Subset A$. -/
lemma IsCompactlyContained.sup {B₁ B₂ A : BoundedOpenSet G}
    (h₁ : B₁.IsCompactlyContained A) (h₂ : B₂.IsCompactlyContained A) :
    (B₁ ⊔ B₂).IsCompactlyContained A := by
  rw [isCompactlyContained_iff, coe_sup, closure_union]
  exact ⟨h₁.1.union h₂.1, union_subset h₁.2 h₂.2⟩

/-- If $B_1 \Subset A_1$ and $B_2 \Subset A_2$, then $B_1 \sqcup B_2 \Subset A_1 \sqcup A_2$. -/
lemma IsCompactlyContained.sup_sup {B₁ B₂ A₁ A₂ : BoundedOpenSet G}
    (h₁ : B₁.IsCompactlyContained A₁) (h₂ : B₂.IsCompactlyContained A₂) :
    (B₁ ⊔ B₂).IsCompactlyContained (A₁ ⊔ A₂) :=
  (h₁.mono_right le_sup_left).sup (h₂.mono_right le_sup_right)

/-- If $B_1 \Subset A_1$ and $B_2 \Subset A_2$, then $B_1 \sqcap B_2 \Subset A_1 \sqcap A_2$. -/
lemma IsCompactlyContained.inf_inf {B₁ B₂ A₁ A₂ : BoundedOpenSet G}
    (h₁ : B₁.IsCompactlyContained A₁) (h₂ : B₂.IsCompactlyContained A₂) :
    (B₁ ⊓ B₂).IsCompactlyContained (A₁ ⊓ A₂) :=
  ⟨(h₁.mono_left inf_le_left).isCompact_closure,
    subset_inter ((closure_mono inf_le_left).trans h₁.closure_subset)
      ((closure_mono inf_le_right).trans h₂.closure_subset)⟩

end BoundedOpenSet

end BoundedOpenSet

section MetricBoundedOpenSet

namespace BoundedOpenSet

open Set
open scoped ENNReal

variable {G : Type*} [PseudoMetricSpace G]

/-- An open metric ball `Metric.ball` as an element of `PaperLib.MeasureTheory.BoundedOpenSet`. -/
def ball (x : G) (r : ℝ) : BoundedOpenSet G :=
  ⟨Metric.ball x r, Metric.isOpen_ball, Metric.isBounded_ball⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.BoundedOpenSet.ball`. -/
lemma ball_def (x : G) (r : ℝ) :
    ball x r = ⟨Metric.ball x r, Metric.isOpen_ball, Metric.isBounded_ball⟩ := by
  rw [ball]

/-- The underlying set of `BoundedOpenSet.ball x r` is the open metric ball `Metric.ball x r`. -/
@[simp, grind =] lemma coe_ball (x : G) (r : ℝ) : (ball x r : Set G) = Metric.ball x r := by
  rw [ball]; rfl

/-- A point $x$ belongs to `BoundedOpenSet.ball c r` if and only if $\mathrm{dist}(x, c) < r$. -/
@[simp, grind =]
lemma mem_ball {x c : G} {r : ℝ} : x ∈ ball c r ↔ dist x c < r := by
  rw [ball]; exact Metric.mem_ball

/-- In a proper pseudometric space, $B \Subset A$ in $\mathcal{A}_0(G)$ holds if and only if
$\overline{B} \subseteq A$, since the closure of any bounded set is automatically compact. -/
lemma isCompactlyContained_iff_closure_subset [ProperSpace G] {B A : BoundedOpenSet G} :
    B.IsCompactlyContained A ↔ closure (B : Set G) ⊆ A :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨B.isBounded.isCompact_closure, h⟩⟩

/-- There exist distinct nonempty bounded open sets $B, A \in \mathcal{A}_0(\mathbb{R})$ with
$B \Subset A$. -/
lemma exists_isCompactlyContained :
    ∃ B A : BoundedOpenSet ℝ, B ≠ A ∧ B.IsCompactlyContained A := by
  refine ⟨ball 0 1, ball 0 2, fun h ↦ ?_, isCompactlyContained_iff_closure_subset.mpr ?_⟩
  · have hmem : (1 : ℝ) ∈ ball (0 : ℝ) 2 := by simp [Real.dist_eq]
    rw [← h] at hmem
    simp [Real.dist_eq] at hmem
  · exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num))

/-- There exist bounded open sets $B, A \in \mathcal{A}_0(\mathbb{R})$ such that $B$ is not
compactly contained in $A$. -/
lemma exists_not_isCompactlyContained :
    ∃ B A : BoundedOpenSet ℝ, ¬ B.IsCompactlyContained A :=
  ⟨ball 0 1, ⊥, fun h ↦ h.le (by simp : (0 : ℝ) ∈ ball 0 1)⟩

/-- The metric $\delta$-shrinkage of $A \in \mathcal{A}_0(G)$ with respect to `Metric.infEDist`,
defined as $\{x \in A : \delta < \mathrm{dist}(x, A^c)\}$. -/
def shrinkage (A : BoundedOpenSet G) (δ : ℝ≥0∞) : BoundedOpenSet G :=
  ⟨{x : G | x ∈ (A : Set G) ∧ δ < Metric.infEDist x (A : Set G)ᶜ},
    A.isOpen.inter (isOpen_lt continuous_const Metric.continuous_infEDist),
    A.isBounded.subset fun _ hx ↦ hx.1⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.BoundedOpenSet.shrinkage`. -/
lemma shrinkage_def (A : BoundedOpenSet G) (δ : ℝ≥0∞) :
    A.shrinkage δ =
      ⟨{x : G | x ∈ (A : Set G) ∧ δ < Metric.infEDist x (A : Set G)ᶜ},
        A.isOpen.inter (isOpen_lt continuous_const Metric.continuous_infEDist),
        A.isBounded.subset fun _ hx ↦ hx.1⟩ := by
  rw [shrinkage]

/-- The underlying set of `A.shrinkage δ` is $\{x \in A : \delta < \mathrm{infEDist}(x, A^c)\}$. -/
@[simp, grind =]
lemma coe_shrinkage (A : BoundedOpenSet G) (δ : ℝ≥0∞) :
    (A.shrinkage δ : Set G) =
      {x : G | x ∈ (A : Set G) ∧ δ < Metric.infEDist x (A : Set G)ᶜ} := by
  rw [shrinkage]; rfl

/-- Membership characterization for `PaperLib.MeasureTheory.BoundedOpenSet.shrinkage`. -/
@[simp, grind =]
lemma mem_shrinkage {x : G} {A : BoundedOpenSet G} {δ : ℝ≥0∞} :
    x ∈ A.shrinkage δ ↔ x ∈ A ∧ δ < Metric.infEDist x (A : Set G)ᶜ := by
  rw [shrinkage]; rfl

private lemma le_infEDist_compl_of_mem_closure_shrinkage {A : BoundedOpenSet G} {δ : ℝ≥0∞} {x : G}
    (hx : x ∈ closure (A.shrinkage δ : Set G)) :
    δ ≤ Metric.infEDist x (A : Set G)ᶜ :=
  closure_minimal (fun _ hy ↦ (mem_shrinkage.mp hy).2.le)
    (isClosed_le continuous_const Metric.continuous_infEDist) hx

/-- For $\delta > 0$, the closure of the $\delta$-shrinkage of $A$ is contained in $A$. -/
lemma closure_shrinkage_subset_self {A : BoundedOpenSet G} {δ : ℝ≥0∞} (hδ : 0 < δ) :
    closure (A.shrinkage δ : Set G) ⊆ A := fun _ hx ↦
  not_not.mp fun h ↦ (hδ.trans_le (le_infEDist_compl_of_mem_closure_shrinkage hx)).ne'
    (Metric.infEDist_zero_of_mem h)

/-- For $\delta_2 < \delta_1$, the closure of the $\delta_1$-shrinkage of $A$ is contained in the
$\delta_2$-shrinkage of $A$. -/
lemma closure_shrinkage_subset {A : BoundedOpenSet G} {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₂ < δ₁) :
    closure (A.shrinkage δ₁ : Set G) ⊆ A.shrinkage δ₂ := fun _ hx ↦
  ⟨closure_shrinkage_subset_self (zero_le.trans_lt hδ) hx,
    hδ.trans_le (le_infEDist_compl_of_mem_closure_shrinkage hx)⟩

/-- The canonical inner exhaustion $A_k \in \mathcal{A}_0(G)$ of $A \in \mathcal{A}_0(G)$, defined
by $\{x \in A : (k + 1)^{-1} < \mathrm{dist}(x, A^c)\}$. -/
noncomputable def exhaustion (A : BoundedOpenSet G) (k : ℕ) : BoundedOpenSet G :=
  A.shrinkage (ENNReal.ofReal (1 / ((k : ℝ) + 1)))

/-- Definitional unfolding of `PaperLib.MeasureTheory.BoundedOpenSet.exhaustion`. -/
lemma exhaustion_def (A : BoundedOpenSet G) :
    A.exhaustion = fun k : ℕ ↦ A.shrinkage (ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
  funext k; rw [exhaustion]

/-- Evaluation of `PaperLib.MeasureTheory.BoundedOpenSet.exhaustion` at index $k \in \mathbb{N}$.
-/
@[simp, grind =]
lemma exhaustion_apply (A : BoundedOpenSet G) (k : ℕ) :
    A.exhaustion k = A.shrinkage (ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
  rw [exhaustion]

/-- The canonical inner exhaustion sequence $k \mapsto A_k$ is monotone under inclusion. -/
lemma monotone_exhaustion (A : BoundedOpenSet G) : Monotone A.exhaustion :=
  fun _ _ hjk _ hx ↦ ⟨hx.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal <|
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)) hx.2⟩

/-- Each stage $A_k$ of the canonical inner exhaustion is compactly contained in $A_{k + 1}$. -/
lemma isCompactlyContained_exhaustion_succ [ProperSpace G] (A : BoundedOpenSet G) (k : ℕ) :
    (A.exhaustion k).IsCompactlyContained (A.exhaustion (k + 1)) := by
  rw [isCompactlyContained_iff_closure_subset]
  apply closure_shrinkage_subset
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right (lt_add_one k) 1)

/-- Each stage $A_k$ of the canonical inner exhaustion is compactly contained in $A$. -/
lemma isCompactlyContained_exhaustion [ProperSpace G] (A : BoundedOpenSet G) (k : ℕ) :
    (A.exhaustion k).IsCompactlyContained A :=
  isCompactlyContained_iff_closure_subset.mpr
    (closure_shrinkage_subset_self (ENNReal.ofReal_pos.mpr (by positivity)))

/-- For every $A \in \mathcal{A}_0(G)$, the union $\bigcup_{k \in \mathbb{N}} A_k$ of its canonical
inner exhaustion equals $A$. -/
lemma iUnion_exhaustion_eq (A : BoundedOpenSet G) :
    (⋃ k : ℕ, (A.exhaustion k : Set G)) = A := by
  refine Subset.antisymm (iUnion_subset fun _ _ hx ↦ hx.1) fun x hx ↦ ?_
  have hx_notMem : x ∉ closure (A : Set G)ᶜ := by
    rw [A.isOpen.isClosed_compl.closure_eq]
    exact not_not.mpr hx
  obtain ⟨ε, hε_pos, hε_lt⟩ := Metric.exists_real_pos_lt_infEDist_of_notMem_closure hx_notMem
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε_pos
  exact mem_iUnion.mpr ⟨k, hx, ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr hk).trans hε_lt⟩

/-- Every compact subset $K \subseteq A$ is contained in some stage $A_k$ of the canonical inner
exhaustion of $A$. -/
lemma exists_subset_exhaustion_of_isCompact {A : BoundedOpenSet G} {K : Set G}
    (hK : IsCompact K) (hKA : K ⊆ A) : ∃ k : ℕ, K ⊆ A.exhaustion k :=
  hK.elim_directed_cover (fun k ↦ (A.exhaustion k : Set G))
    (fun k ↦ (A.exhaustion k).isOpen) (hKA.trans_eq A.iUnion_exhaustion_eq.symm)
    (Monotone.directed_le fun _ _ hjk ↦ A.monotone_exhaustion hjk)

/-- Compact interpolation in $\mathcal{A}_0(G)$: whenever $B \Subset A$ in a proper pseudometric
space, there exists $C \in \mathcal{A}_0(G)$ such that $B \Subset C$ and $C \Subset A$. -/
lemma exists_isCompactlyContained_between [ProperSpace G] {B A : BoundedOpenSet G}
    (hBA : B.IsCompactlyContained A) :
    ∃ C : BoundedOpenSet G, B.IsCompactlyContained C ∧ C.IsCompactlyContained A := by
  obtain ⟨k, hk⟩ := exists_subset_exhaustion_of_isCompact hBA.1 hBA.2
  exact ⟨A.exhaustion k, ⟨hBA.1, hk⟩, A.isCompactlyContained_exhaustion k⟩

/-- Compact union splitting in $\mathcal{A}_0(G)$: whenever $B \Subset A_1 \sqcup A_2$ in a proper
pseudometric space, there exist $B_1, B_2 \in \mathcal{A}_0(G)$ such that $B_1 \Subset A_1$,
$B_2 \Subset A_2$, and $B \le B_1 \sqcup B_2$. -/
lemma exists_isCompactlyContained_of_sup [ProperSpace G] {B A₁ A₂ : BoundedOpenSet G}
    (hB : B.IsCompactlyContained (A₁ ⊔ A₂)) :
    ∃ B₁ B₂ : BoundedOpenSet G,
      B₁.IsCompactlyContained A₁ ∧ B₂.IsCompactlyContained A₂ ∧ B ≤ B₁ ⊔ B₂ := by
  have hcov :
      closure (B : Set G) ⊆
        ⋃ k : ℕ, ((A₁.exhaustion k ⊔ A₂.exhaustion k : BoundedOpenSet G) : Set G) := by
    calc closure (B : Set G)
      _ ⊆ (A₁ : Set G) ∪ A₂ := hB.2
      _ = (⋃ k : ℕ, (A₁.exhaustion k : Set G)) ∪ (⋃ k : ℕ, (A₂.exhaustion k : Set G)) := by
          rw [iUnion_exhaustion_eq, iUnion_exhaustion_eq]
      _ = ⋃ k : ℕ, ((A₁.exhaustion k ⊔ A₂.exhaustion k : BoundedOpenSet G) : Set G) :=
          (iUnion_union_distrib _ _).symm
  have hdir : Directed (· ⊆ ·)
      (fun k : ℕ ↦ ((A₁.exhaustion k ⊔ A₂.exhaustion k : BoundedOpenSet G) : Set G)) :=
    Monotone.directed_le fun _ _ hjk ↦
      union_subset_union (A₁.monotone_exhaustion hjk) (A₂.monotone_exhaustion hjk)
  obtain ⟨k, hk⟩ := hB.1.elim_directed_cover
    (fun k : ℕ ↦ ((A₁.exhaustion k ⊔ A₂.exhaustion k : BoundedOpenSet G) : Set G))
    (fun k ↦ (A₁.exhaustion k ⊔ A₂.exhaustion k).isOpen) hcov hdir
  exact ⟨A₁.exhaustion k, A₂.exhaustion k, A₁.isCompactlyContained_exhaustion k,
    A₂.isCompactlyContained_exhaustion k, subset_closure.trans hk⟩

end BoundedOpenSet

end MetricBoundedOpenSet

section SetFunctionPredicates

open Set
open scoped ENNReal

variable {G : Type*} [TopologicalSpace G] [Bornology G]

/-- A set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is increasing if
$\alpha(A) \le \alpha(B)$ whenever $A \subseteq B$ in $\mathcal{A}_0(G)$. -/
@[expose] def IsIncreasing (α : BoundedOpenSet G → ℝ≥0∞) : Prop :=
  ∀ ⦃A B : BoundedOpenSet G⦄, A ≤ B → α A ≤ α B

/-- Defining characterization of `PaperLib.MeasureTheory.IsIncreasing`. -/
@[grind =]
lemma isIncreasing_iff {α : BoundedOpenSet G → ℝ≥0∞} :
    IsIncreasing α ↔ ∀ ⦃A B : BoundedOpenSet G⦄, A ≤ B → α A ≤ α B := Iff.rfl

/-- An increasing set function preserves the inclusion order on bounded open sets. -/
lemma IsIncreasing.mono {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsIncreasing α)
    {A B : BoundedOpenSet G} (hAB : A ≤ B) : α A ≤ α B := hα hAB

/-- There exists an increasing set function on $\mathcal{A}_0(\mathbb{R})$ that assigns non-zero
mass to the unit ball around $0$. -/
lemma exists_isIncreasing :
    ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, α (BoundedOpenSet.ball 0 1) ≠ 0 ∧ IsIncreasing α :=
  ⟨fun A ↦ Measure.dirac 0 (A : Set ℝ), by simp, fun _ _ hAB ↦ measure_mono hAB⟩

/-- There exists a set function on $\mathcal{A}_0(\mathbb{R})$ that is not increasing. -/
lemma exists_not_isIncreasing : ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, ¬ IsIncreasing α := by
  classical
  refine ⟨fun A ↦ if (0 : ℝ) ∈ A then 0 else 1, fun h ↦ ?_⟩
  simpa using h (bot_le : (⊥ : BoundedOpenSet ℝ) ≤ BoundedOpenSet.ball 0 1)

/-- A set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is inner regular if
$\alpha(A) = \sup\{\alpha(B) : B \in \mathcal{A}_0(G),\, B \Subset A\}$ for every
$A \in \mathcal{A}_0(G)$. -/
@[expose] def IsInnerRegular (α : BoundedOpenSet G → ℝ≥0∞) : Prop :=
  ∀ A : BoundedOpenSet G, α A = ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B

/-- Defining characterization of `PaperLib.MeasureTheory.IsInnerRegular`. -/
@[grind =]
lemma isInnerRegular_iff {α : BoundedOpenSet G → ℝ≥0∞} :
    IsInnerRegular α ↔
      ∀ A : BoundedOpenSet G,
        α A = ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B := Iff.rfl

/-- An inner regular set function equals the supremum of its values over compactly contained
subsets. -/
lemma IsInnerRegular.apply_eq {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsInnerRegular α)
    (A : BoundedOpenSet G) :
    α A = ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B := hα A

/-- Every inner regular set function on $\mathcal{A}_0(G)$ is increasing. -/
lemma IsInnerRegular.isIncreasing {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsInnerRegular α) :
    IsIncreasing α := by
  intro A B hAB
  rw [hα A, hα B]
  exact iSup₂_mono' fun C hCA ↦ ⟨C, hCA.mono_right hAB, le_rfl⟩

/-- There exists a set function on $\mathcal{A}_0(\mathbb{R})$ that is not inner regular. -/
lemma exists_not_isInnerRegular : ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, ¬ IsInnerRegular α :=
  exists_not_isIncreasing.imp fun _ hα h ↦ hα h.isIncreasing

/-- The inner regular envelope $\alpha_- : \mathcal{A}_0(G) \to [0, \infty]$ of a set function
$\alpha$, defined by $\alpha_-(A) := \sup\{\alpha(B) : B \in \mathcal{A}_0(G),\, B \Subset A\}$. -/
noncomputable def setInnerRegularEnvelope (α : BoundedOpenSet G → ℝ≥0∞)
    (A : BoundedOpenSet G) : ℝ≥0∞ :=
  ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B

/-- Definitional unfolding of `PaperLib.MeasureTheory.setInnerRegularEnvelope`. -/
lemma setInnerRegularEnvelope_def (α : BoundedOpenSet G → ℝ≥0∞) :
    setInnerRegularEnvelope α =
      fun A ↦ ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B := by
  funext A; rw [setInnerRegularEnvelope]

/-- Evaluation of `PaperLib.MeasureTheory.setInnerRegularEnvelope` on a bounded open set $A$. -/
@[grind =]
lemma setInnerRegularEnvelope_apply (α : BoundedOpenSet G → ℝ≥0∞) (A : BoundedOpenSet G) :
    setInnerRegularEnvelope α A =
      ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B := by
  rw [setInnerRegularEnvelope]

/-- Evaluating the inner regular envelope $\alpha_-$ at $\bot = \emptyset$ recovers
$\alpha(\bot)$. -/
@[simp, grind =]
lemma setInnerRegularEnvelope_bot (α : BoundedOpenSet G → ℝ≥0∞) :
    setInnerRegularEnvelope α ⊥ = α ⊥ :=
  le_antisymm
    (iSup₂_le fun B hB ↦ by rw [BoundedOpenSet.isCompactlyContained_bot_right_iff.mp hB])
    (le_iSup₂_of_le ⊥ (BoundedOpenSet.isCompactlyContained_bot ⊥) le_rfl)

/-- Whenever $B \Subset A$, the value $\alpha(B)$ is bounded above by $\alpha_-(A)$. -/
lemma le_setInnerRegularEnvelope_of_isCompactlyContained {α : BoundedOpenSet G → ℝ≥0∞}
    {B A : BoundedOpenSet G} (hBA : B.IsCompactlyContained A) :
    α B ≤ setInnerRegularEnvelope α A :=
  le_iSup₂_of_le B hBA le_rfl

/-- For an increasing set function $\alpha$, its inner regular envelope satisfies
$\alpha_-(A) \le \alpha(A)$ for every $A \in \mathcal{A}_0(G)$. -/
lemma setInnerRegularEnvelope_le_of_isIncreasing {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsIncreasing α) (A : BoundedOpenSet G) :
    setInnerRegularEnvelope α A ≤ α A :=
  iSup₂_le fun _ hBA ↦ hα hBA.le

/-- The inner regular envelope operator is monotone with respect to the pointwise order on set
functions. -/
lemma setInnerRegularEnvelope_mono {α₁ α₂ : BoundedOpenSet G → ℝ≥0∞} (h : α₁ ≤ α₂) :
    setInnerRegularEnvelope α₁ ≤ setInnerRegularEnvelope α₂ :=
  fun _ ↦ iSup₂_mono fun B _ ↦ h B

/-- For every set function $\alpha$, its inner regular envelope $\alpha_-$ is increasing. -/
lemma isIncreasing_setInnerRegularEnvelope (α : BoundedOpenSet G → ℝ≥0∞) :
    IsIncreasing (setInnerRegularEnvelope α) :=
  fun _ _ hA ↦ iSup₂_mono' fun B hBA₁ ↦ ⟨B, hBA₁.mono_right hA, le_rfl⟩

/-- A set function $\alpha$ coincides with its inner regular envelope $\alpha_-$ if and only if
$\alpha$ is inner regular. -/
lemma setInnerRegularEnvelope_eq_self_iff_isInnerRegular {α : BoundedOpenSet G → ℝ≥0∞} :
    setInnerRegularEnvelope α = α ↔ IsInnerRegular α :=
  ⟨fun h A ↦ (congr_fun h A).symm, fun h ↦ funext fun A ↦ (h A).symm⟩

/-- A set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is subadditive if
$\alpha(A) \le \alpha(A_1) + \alpha(A_2)$ for all $A, A_1, A_2 \in \mathcal{A}_0(G)$ with
$A \subseteq A_1 \cup A_2$. -/
@[expose] def IsSubadditive (α : BoundedOpenSet G → ℝ≥0∞) : Prop :=
  ∀ ⦃A A₁ A₂ : BoundedOpenSet G⦄, A ≤ A₁ ⊔ A₂ → α A ≤ α A₁ + α A₂

/-- Defining characterization of `PaperLib.MeasureTheory.IsSubadditive`. -/
@[grind =]
lemma isSubadditive_iff {α : BoundedOpenSet G → ℝ≥0∞} :
    IsSubadditive α ↔ ∀ ⦃A A₁ A₂ : BoundedOpenSet G⦄, A ≤ A₁ ⊔ A₂ → α A ≤ α A₁ + α A₂ := Iff.rfl

/-- A subadditive set function satisfies $\alpha(A) \le \alpha(A_1) + \alpha(A_2)$ whenever
$A \le A_1 \sqcup A_2$. -/
lemma IsSubadditive.le_add {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsSubadditive α)
    {A A₁ A₂ : BoundedOpenSet G} (h : A ≤ A₁ ⊔ A₂) : α A ≤ α A₁ + α A₂ := hα h

/-- Finite subadditivity of a subadditive set function $\alpha$ satisfying $\alpha(\emptyset) = 0$:
if $A \in \mathcal{A}_0(G)$ is covered by a finite family $\{S_i\}_{i \in I}$ in
$\mathcal{A}_0(G)$, then $\alpha(A) \le \sum_{i \in I} \alpha(S_i)$. -/
lemma IsSubadditive.finset_le {ι : Type*} {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsSubadditive α) (hbot : α ⊥ = 0) (I : Finset ι) (S : ι → BoundedOpenSet G)
    {A : BoundedOpenSet G} (hA : (A : Set G) ⊆ ⋃ i ∈ I, (S i : Set G)) :
    α A ≤ ∑ i ∈ I, α (S i) := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, subset_empty_iff] at hA
    have hAbot : A = ⊥ := SetLike.ext' hA
    simp [hAbot, hbot]
  | insert a s ha ih =>
    have hA_sup : A ≤ S a ⊔ s.sup S := by
      rw [Finset.set_biUnion_insert] at hA
      rwa [BoundedOpenSet.le_def, BoundedOpenSet.coe_sup, BoundedOpenSet.coe_finsetSup]
    calc α A
      _ ≤ α (S a) + α (s.sup S) := hα hA_sup
      _ ≤ α (S a) + ∑ i ∈ s, α (S i) :=
          add_le_add le_rfl (ih (by rw [BoundedOpenSet.coe_finsetSup]))
      _ = ∑ i ∈ insert a s, α (S i) := by rw [Finset.sum_insert ha]

/-- There exists a subadditive set function on $\mathcal{A}_0(\mathbb{R})$ that assigns non-zero
mass to the unit ball around $0$. -/
lemma exists_isSubadditive :
    ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, α (BoundedOpenSet.ball 0 1) ≠ 0 ∧ IsSubadditive α :=
  ⟨fun A ↦ Measure.dirac 0 (A : Set ℝ), by simp,
    fun _ _ _ hA ↦ (measure_mono hA).trans (measure_union_le _ _)⟩

/-- There exists a set function on $\mathcal{A}_0(\mathbb{R})$ that is not subadditive. -/
lemma exists_not_isSubadditive : ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, ¬ IsSubadditive α := by
  classical
  refine ⟨fun A ↦ if (0 : ℝ) ∈ A ∧ (2 : ℝ) ∈ A then 1 else 0, fun h ↦ ?_⟩
  have hle := @h (BoundedOpenSet.ball 0 1 ⊔ BoundedOpenSet.ball 2 1)
    (BoundedOpenSet.ball 0 1) (BoundedOpenSet.ball 2 1) le_rfl
  simp only [BoundedOpenSet.mem_sup, BoundedOpenSet.mem_ball, Real.dist_eq] at hle
  norm_num at hle

/-- A set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is superadditive if
$\alpha(A_1) + \alpha(A_2) \le \alpha(A)$ for all $A, A_1, A_2 \in \mathcal{A}_0(G)$ with
$A_1 \cup A_2 \subseteq A$ and $A_1 \cap A_2 = \emptyset$. -/
@[expose] def IsSuperadditive (α : BoundedOpenSet G → ℝ≥0∞) : Prop :=
  ∀ ⦃A A₁ A₂ : BoundedOpenSet G⦄,
    A₁ ⊔ A₂ ≤ A → Disjoint (A₁ : Set G) (A₂ : Set G) → α A₁ + α A₂ ≤ α A

/-- Defining characterization of `PaperLib.MeasureTheory.IsSuperadditive`. -/
@[grind =]
lemma isSuperadditive_iff {α : BoundedOpenSet G → ℝ≥0∞} :
    IsSuperadditive α ↔
      ∀ ⦃A A₁ A₂ : BoundedOpenSet G⦄,
        A₁ ⊔ A₂ ≤ A → Disjoint (A₁ : Set G) (A₂ : Set G) → α A₁ + α A₂ ≤ α A := Iff.rfl

/-- A superadditive set function satisfies $\alpha(A_1) + \alpha(A_2) \le \alpha(A)$ whenever
$A_1 \sqcup A_2 \le A$ and $A_1, A_2$ are disjoint. -/
lemma IsSuperadditive.add_le {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsSuperadditive α)
    {A A₁ A₂ : BoundedOpenSet G} (hsub : A₁ ⊔ A₂ ≤ A)
    (hdisj : Disjoint (A₁ : Set G) (A₂ : Set G)) :
    α A₁ + α A₂ ≤ α A := hα hsub hdisj

/-- If $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is superadditive on $\mathcal{A}_0(G)$, then its
inner regular envelope $\alpha_-$ is also superadditive on $\mathcal{A}_0(G)$. -/
lemma IsSuperadditive.setInnerRegularEnvelope {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsSuperadditive α) :
    IsSuperadditive (PaperLib.MeasureTheory.setInnerRegularEnvelope α) := by
  intro A A₁ A₂ hsub hdisj
  have : Nonempty {B : BoundedOpenSet G // B.IsCompactlyContained A₁} :=
    ⟨⟨⊥, BoundedOpenSet.isCompactlyContained_bot A₁⟩⟩
  have : Nonempty {B : BoundedOpenSet G // B.IsCompactlyContained A₂} :=
    ⟨⟨⊥, BoundedOpenSet.isCompactlyContained_bot A₂⟩⟩
  have h_eq (C : BoundedOpenSet G) :
      PaperLib.MeasureTheory.setInnerRegularEnvelope α C =
        ⨆ B : {B : BoundedOpenSet G // B.IsCompactlyContained C}, α B.1 :=
    le_antisymm
      (iSup₂_le fun B hB ↦ le_iSup (fun x : {B // B.IsCompactlyContained C} ↦ α x.1) ⟨B, hB⟩)
      (iSup_le fun B ↦ le_iSup₂_of_le B.1 B.2 le_rfl)
  rw [h_eq A₁, h_eq A₂, ENNReal.iSup_add]
  refine iSup_le fun B₁ ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun B₂ ↦ ?_
  have hdisj' : Disjoint (B₁.1 : Set G) (B₂.1 : Set G) := hdisj.mono B₁.2.le B₂.2.le
  have hcc : (B₁.1 ⊔ B₂.1).IsCompactlyContained A := (B₁.2.sup_sup B₂.2).mono_right hsub
  exact (hα le_rfl hdisj').trans (le_setInnerRegularEnvelope_of_isCompactlyContained hcc)

/-- There exists a superadditive set function on $\mathcal{A}_0(\mathbb{R})$ that assigns non-zero
mass to the unit ball around $0$. -/
lemma exists_isSuperadditive :
    ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, α (BoundedOpenSet.ball 0 1) ≠ 0 ∧ IsSuperadditive α :=
  ⟨fun A ↦ Measure.dirac 0 (A : Set ℝ), by simp,
    fun _ _ A₂ hA hdisj ↦ (measure_union hdisj A₂.measurableSet).symm.trans_le (measure_mono hA)⟩

/-- There exists a set function on $\mathcal{A}_0(\mathbb{R})$ that is not superadditive. -/
lemma exists_not_isSuperadditive : ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, ¬ IsSuperadditive α := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hle := h (by simp : (⊥ : BoundedOpenSet ℝ) ⊔ ⊥ ≤ ⊥)
    (by simp : Disjoint ((⊥ : BoundedOpenSet ℝ) : Set ℝ) (⊥ : BoundedOpenSet ℝ))
  norm_num at hle

/-- A set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is a measure on $\mathcal{A}_0(G)$
if there exists a measure $\mu$ on $G$ such that $\alpha(A) = \mu(A)$ for every
$A \in \mathcal{A}_0(G)$. -/
@[expose] def IsMeasure [MeasurableSpace G] (α : BoundedOpenSet G → ℝ≥0∞) : Prop :=
  ∃ μ : Measure G, ∀ A : BoundedOpenSet G, α A = μ (A : Set G)

/-- Defining characterization of `PaperLib.MeasureTheory.IsMeasure`. -/
@[simp, grind =]
lemma isMeasure_iff_exists [MeasurableSpace G] {α : BoundedOpenSet G → ℝ≥0∞} :
    IsMeasure α ↔ ∃ μ : Measure G, ∀ A : BoundedOpenSet G, α A = μ (A : Set G) := Iff.rfl

/-- Chosen measure $\mu$ on $G$ representing a set function $\alpha$ satisfying
`PaperLib.MeasureTheory.IsMeasure`. -/
noncomputable def IsMeasure.measure [MeasurableSpace G] {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsMeasure α) : Measure G := hα.choose

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsMeasure.measure`. -/
lemma IsMeasure.measure_def [MeasurableSpace G] {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsMeasure α) : hα.measure = hα.choose := by
  rw [IsMeasure.measure]

/-- Evaluating the chosen representing measure `hα.measure` on a bounded open set $A$ recovers
$\alpha(A)$. -/
@[simp, grind =]
lemma IsMeasure.measure_coe [MeasurableSpace G] {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsMeasure α) (A : BoundedOpenSet G) :
    hα.measure (A : Set G) = α A := (hα.choose_spec A).symm

/-- For any measure $\mu$ on $G$, its restriction $A \mapsto \mu(A)$ to $\mathcal{A}_0(G)$
satisfies `PaperLib.MeasureTheory.IsMeasure`. -/
lemma isMeasure_measure_coe [MeasurableSpace G] (μ : Measure G) :
    IsMeasure (fun A : BoundedOpenSet G ↦ μ (A : Set G)) := ⟨μ, fun _ ↦ rfl⟩

/-- Every set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ that is a measure on
$\mathcal{A}_0(G)$ satisfies $\alpha(\emptyset) = 0$. -/
lemma IsMeasure.apply_bot_eq_zero [MeasurableSpace G]
    {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsMeasure α) : α ⊥ = 0 := by
  rw [← hα.measure_coe ⊥]; simp

/-- Every set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ that is a measure on
$\mathcal{A}_0(G)$ is increasing. -/
lemma IsMeasure.isIncreasing [MeasurableSpace G]
    {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsMeasure α) : IsIncreasing α := by
  intro A B hAB
  rw [← hα.measure_coe A, ← hα.measure_coe B]
  exact measure_mono hAB

/-- Every set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ that is a measure on
$\mathcal{A}_0(G)$ is subadditive. -/
lemma IsMeasure.isSubadditive [MeasurableSpace G]
    {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsMeasure α) : IsSubadditive α := by
  intro A A₁ A₂ hA
  rw [← hα.measure_coe A, ← hα.measure_coe A₁, ← hα.measure_coe A₂]
  exact (measure_mono hA).trans (measure_union_le (A₁ : Set G) (A₂ : Set G))

/-- Every set function $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ on a Borel space $G$ that is a
measure on $\mathcal{A}_0(G)$ is superadditive on disjoint bounded open sets. -/
lemma IsMeasure.isSuperadditive [MeasurableSpace G] [BorelSpace G]
    {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsMeasure α) : IsSuperadditive α := by
  intro A A₁ A₂ hA hdisj
  rw [← hα.measure_coe A, ← hα.measure_coe A₁, ← hα.measure_coe A₂,
    ← measure_union hdisj A₂.measurableSet]
  exact measure_mono hA

/-- There exists a set function on $\mathcal{A}_0(\mathbb{R})$ that assigns non-zero mass to the
unit ball around $0$ and is a measure on $\mathcal{A}_0(\mathbb{R})$. -/
lemma exists_isMeasure :
    ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, α (BoundedOpenSet.ball 0 1) ≠ 0 ∧ IsMeasure α :=
  ⟨fun A ↦ Measure.dirac 0 (A : Set ℝ), by simp, isMeasure_measure_coe (Measure.dirac 0)⟩

/-- There exists a set function on $\mathcal{A}_0(\mathbb{R})$ that is not a measure. -/
lemma exists_not_isMeasure : ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, ¬ IsMeasure α :=
  ⟨fun _ ↦ 1, fun ⟨_, hμ⟩ ↦ by simpa using hμ ⊥⟩

end SetFunctionPredicates

section MetricSetFunctionPredicates

open scoped ENNReal

variable {G : Type*} [PseudoMetricSpace G] [ProperSpace G]

/-- On a proper pseudometric space $G$, the inner regular envelope $\alpha_-$ of any set function
$\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is inner regular. -/
lemma isInnerRegular_setInnerRegularEnvelope (α : BoundedOpenSet G → ℝ≥0∞) :
    IsInnerRegular (setInnerRegularEnvelope α) := by
  intro A
  refine le_antisymm (iSup₂_le fun C hCA ↦ ?_)
    (setInnerRegularEnvelope_le_of_isIncreasing (isIncreasing_setInnerRegularEnvelope α) A)
  obtain ⟨B, hCB, hBA⟩ := BoundedOpenSet.exists_isCompactlyContained_between hCA
  exact (le_setInnerRegularEnvelope_of_isCompactlyContained hCB).trans
    (le_iSup₂_of_le B hBA le_rfl)

/-- On a proper pseudometric space $G$, the inner regular envelope operator is idempotent:
$(\alpha_-)_- = \alpha_-$. -/
@[simp, grind =]
lemma setInnerRegularEnvelope_idem (α : BoundedOpenSet G → ℝ≥0∞) :
    setInnerRegularEnvelope (setInnerRegularEnvelope α) = setInnerRegularEnvelope α :=
  setInnerRegularEnvelope_eq_self_iff_isInnerRegular.mpr
    (isInnerRegular_setInnerRegularEnvelope α)

/-- On a proper pseudometric space $G$, if $\alpha : \mathcal{A}_0(G) \to [0, \infty]$ is
subadditive, then its inner regular envelope $\alpha_-$ is also subadditive. -/
lemma IsSubadditive.setInnerRegularEnvelope {α : BoundedOpenSet G → ℝ≥0∞}
    (hα : IsSubadditive α) :
    IsSubadditive (PaperLib.MeasureTheory.setInnerRegularEnvelope α) := by
  intro A A₁ A₂ hA
  refine iSup₂_le fun B hBA ↦ ?_
  obtain ⟨B₁, B₂, hB₁, hB₂, hB_sub⟩ :=
    BoundedOpenSet.exists_isCompactlyContained_of_sup (hBA.mono_right hA)
  exact (hα hB_sub).trans
    (add_le_add (le_setInnerRegularEnvelope_of_isCompactlyContained hB₁)
      (le_setInnerRegularEnvelope_of_isCompactlyContained hB₂))

/-- On a proper pseudometric space $G$, every set function
$\alpha : \mathcal{A}_0(G) \to [0, \infty]$ that is a measure on $\mathcal{A}_0(G)$ is inner
regular. -/
lemma IsMeasure.isInnerRegular [MeasurableSpace G]
    {α : BoundedOpenSet G → ℝ≥0∞} (hα : IsMeasure α) : IsInnerRegular α := by
  obtain ⟨μ, hμ⟩ := hα
  intro A
  refine le_antisymm ?_
    (iSup₂_le fun B hBA ↦ (hμ B).trans_le ((measure_mono hBA.le).trans_eq (hμ A).symm))
  have hmono : Monotone (fun k : ℕ ↦ (A.exhaustion k : Set G)) :=
    fun _ _ hjk ↦ A.monotone_exhaustion hjk
  calc α A
    _ = μ (A : Set G) := hμ A
    _ = μ (⋃ k : ℕ, (A.exhaustion k : Set G)) := by rw [A.iUnion_exhaustion_eq]
    _ = ⨆ k : ℕ, μ (A.exhaustion k : Set G) := hmono.measure_iUnion
    _ = ⨆ k : ℕ, α (A.exhaustion k) := by simp_rw [← hμ]
    _ ≤ ⨆ (B : BoundedOpenSet G) (_ : B.IsCompactlyContained A), α B :=
        iSup_le fun k ↦ le_iSup₂_of_le (A.exhaustion k) (A.isCompactlyContained_exhaustion k) le_rfl

/-- There exists an inner regular set function on $\mathcal{A}_0(\mathbb{R})$ that assigns non-zero
mass to the unit ball around $0$. -/
lemma exists_isInnerRegular :
    ∃ α : BoundedOpenSet ℝ → ℝ≥0∞, α (BoundedOpenSet.ball 0 1) ≠ 0 ∧ IsInnerRegular α :=
  ⟨fun A ↦ Measure.dirac 0 (A : Set ℝ), by simp,
    (isMeasure_measure_coe (Measure.dirac 0)).isInnerRegular⟩

end MetricSetFunctionPredicates

end PaperLib.MeasureTheory
