module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations of Formal Explainability

Foundational definitions and elementary identities of formal explainability for classifiers
$f : (\prod_{i \in I} X_i) \to Y$ over indexed feature spaces: feature-subset splicing, agreement,
and restriction; deterministic sufficient reasons, contrastive reasons, and feature redundancy;
product, uniform, and empirical probability weight vectors (`QueryComplexity.IsProbVec`);
finite-domain conditional and interventional value functions with duality, unit-interval bounds,
full-support exact-sufficiency characterizations, and product-distribution equivalence; empirical
dataset value functions over arbitrary (possibly infinite) ambient spaces with finite-domain
bridges; and a worked example on two-variable Boolean conjunction.

## Main declarations

- `PaperLib.FormalExplainability.splice`, `PaperLib.FormalExplainability.AgreesOn`,
  `PaperLib.FormalExplainability.restrict`
- `PaperLib.FormalExplainability.IsLocalSufficientReason`,
  `PaperLib.FormalExplainability.IsGlobalSufficientReason`,
  `PaperLib.FormalExplainability.IsLocalContrastiveReason`,
  `PaperLib.FormalExplainability.IsGlobalContrastiveReason`,
  `PaperLib.FormalExplainability.IsRedundantFeature`,
  `PaperLib.FormalExplainability.IsRedundantOnDataset`
- `PaperLib.FormalExplainability.prodProbVec`, `PaperLib.FormalExplainability.unifProbVec`,
  `PaperLib.FormalExplainability.empProbVec`
- `PaperLib.FormalExplainability.cylProb`, `PaperLib.FormalExplainability.classCylProb`,
  `PaperLib.FormalExplainability.condClassProb`, `PaperLib.FormalExplainability.localSuffVal`,
  `PaperLib.FormalExplainability.globalSuffVal`, `PaperLib.FormalExplainability.localConVal`,
  `PaperLib.FormalExplainability.globalConVal`, `PaperLib.FormalExplainability.localSuffValInterv`,
  `PaperLib.FormalExplainability.localConValInterv`,
  `PaperLib.FormalExplainability.globalSuffValInterv`,
  `PaperLib.FormalExplainability.globalConValInterv`
- `PaperLib.FormalExplainability.empLocalSuffVal`, `PaperLib.FormalExplainability.empGlobalSuffVal`,
  `PaperLib.FormalExplainability.empLocalConVal`, `PaperLib.FormalExplainability.empGlobalConVal`,
  `PaperLib.FormalExplainability.empLocalSuffValInterv`,
  `PaperLib.FormalExplainability.empGlobalSuffValInterv`,
  `PaperLib.FormalExplainability.empLocalConValInterv`,
  `PaperLib.FormalExplainability.empGlobalConValInterv`
-/

public section

namespace PaperLib.FormalExplainability

/-! ### 1. Splicing, agreement, and restriction -/

section Splicing

variable {I : Type*} {X : I → Type*}

/-- Splice two feature vectors `x` and `z` along a finite feature subset `S`, taking coordinates
in `S` from `x` and coordinates outside `S` from `z`. -/
def splice [DecidableEq I] (S : Finset I) (x z : ∀ i, X i) : ∀ i, X i :=
  fun i ↦ if i ∈ S then x i else z i

lemma splice_def [DecidableEq I] (S : Finset I) (x z : ∀ i, X i) :
    splice S x z = fun i ↦ if i ∈ S then x i else z i := by rfl

@[simp] lemma splice_apply [DecidableEq I] (S : Finset I) (x z : ∀ i, X i) (i : I) :
    splice S x z i = if i ∈ S then x i else z i := by rfl

/-- On coordinates $i \in S$, splicing `x` into `z` returns `x i`. -/
lemma splice_apply_of_mem [DecidableEq I] {S : Finset I} (x z : ∀ i, X i) {i : I}
    (hi : i ∈ S) : splice S x z i = x i := by simp [hi]

/-- On coordinates $i \notin S$, splicing `x` into `z` returns `z i`. -/
lemma splice_apply_of_notMem [DecidableEq I] {S : Finset I} (x z : ∀ i, X i) {i : I}
    (hi : i ∉ S) : splice S x z i = z i := by simp [hi]

@[simp] lemma splice_empty [DecidableEq I] (x z : ∀ i, X i) : splice (∅ : Finset I) x z = z := by
  funext i; simp

@[simp] lemma splice_univ [Fintype I] [DecidableEq I] (x z : ∀ i, X i) :
    splice (Finset.univ : Finset I) x z = x := by
  funext i; simp

@[simp] lemma splice_self [DecidableEq I] (S : Finset I) (x : ∀ i, X i) : splice S x x = x := by
  funext i; simp

/-- Splicing along the complement $S^{\mathrm{c}}$ swaps the roles of the two vectors. -/
lemma splice_compl [Fintype I] [DecidableEq I] (S : Finset I) (x z : ∀ i, X i) :
    splice Sᶜ x z = splice S z x := by
  funext i; by_cases hi : i ∈ S <;> simp [hi]

@[simp] lemma splice_splice_left [DecidableEq I] (S : Finset I) (x y z : ∀ i, X i) :
    splice S (splice S x y) z = splice S x z := by
  funext i; by_cases hi : i ∈ S <;> simp [hi]

@[simp] lemma splice_splice_right [DecidableEq I] (S : Finset I) (x y z : ∀ i, X i) :
    splice S x (splice S y z) = splice S x z := by
  funext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Left absorption of nested splicing when $S \subseteq T$. -/
lemma splice_splice_left_of_subset [DecidableEq I] {S T : Finset I} (hST : S ⊆ T)
    (x y z : ∀ i, X i) : splice S (splice T x y) z = splice S x z := by
  funext i; by_cases hi : i ∈ S
  · simp [hi, hST hi]
  · simp [hi]

/-- Right absorption of nested splicing when $T \subseteq S$. -/
lemma splice_splice_right_of_subset [DecidableEq I] {S T : Finset I} (hTS : T ⊆ S)
    (x y z : ∀ i, X i) : splice S x (splice T y z) = splice S x z := by
  funext i; by_cases hi : i ∈ S
  · simp [hi]
  · have hni : i ∉ T := fun h ↦ hi (hTS h)
    simp [hi, hni]

/-- Splicing along a union $S \cup T$ decomposes as two successive splices. -/
lemma splice_union [DecidableEq I] (S T : Finset I) (x z : ∀ i, X i) :
    splice (S ∪ T) x z = splice S x (splice T x z) := by
  funext i; by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]

/-- Two feature vectors agree on a finite feature subset `S` if their coordinates in `S` match. -/
def AgreesOn (S : Finset I) (x z : ∀ i, X i) : Prop :=
  ∀ i ∈ S, x i = z i

lemma agreesOn_def (S : Finset I) (x z : ∀ i, X i) :
    AgreesOn S x z = (∀ i ∈ S, x i = z i) := by rfl

lemma agreesOn_iff {S : Finset I} {x z : ∀ i, X i} :
    AgreesOn S x z ↔ ∀ i ∈ S, x i = z i := by rfl

/-- Decidability of subset agreement when each feature domain has decidable equality. -/
instance instDecidableAgreesOn [∀ i, DecidableEq (X i)] (S : Finset I) (x z : ∀ i, X i) :
    Decidable (AgreesOn S x z) :=
  decidable_of_iff (∀ i ∈ S, x i = z i) agreesOn_iff.symm

/-- Reflexivity of `PaperLib.FormalExplainability.AgreesOn`. -/
lemma agreesOn_refl (S : Finset I) (x : ∀ i, X i) : AgreesOn S x x :=
  agreesOn_iff.mpr fun _ _ ↦ rfl

/-- Symmetry of `PaperLib.FormalExplainability.AgreesOn`. -/
lemma AgreesOn.symm {S : Finset I} {x z : ∀ i, X i} (h : AgreesOn S x z) : AgreesOn S z x :=
  agreesOn_iff.mpr fun i hi ↦ (agreesOn_iff.mp h i hi).symm

/-- Transitivity of `PaperLib.FormalExplainability.AgreesOn`. -/
lemma AgreesOn.trans {S : Finset I} {x y z : ∀ i, X i}
    (h1 : AgreesOn S x y) (h2 : AgreesOn S y z) : AgreesOn S x z :=
  agreesOn_iff.mpr fun i hi ↦ (agreesOn_iff.mp h1 i hi).trans (agreesOn_iff.mp h2 i hi)

@[simp] lemma agreesOn_empty (x z : ∀ i, X i) : AgreesOn (∅ : Finset I) x z :=
  agreesOn_iff.mpr fun _ hi ↦ by simp at hi

/-- Agreement on all features is equivalent to equality of feature vectors. -/
lemma agreesOn_univ_iff [Fintype I] {x z : ∀ i, X i} :
    AgreesOn (Finset.univ : Finset I) x z ↔ x = z :=
  ⟨fun h ↦ funext fun i ↦ agreesOn_iff.mp h i (Finset.mem_univ i),
    fun h ↦ h ▸ agreesOn_refl _ _⟩

/-- Agreement is downward monotone in the feature subset. -/
lemma AgreesOn.mono {S T : Finset I} {x z : ∀ i, X i} (h : AgreesOn T x z) (hST : S ⊆ T) :
    AgreesOn S x z :=
  agreesOn_iff.mpr fun i hi ↦ agreesOn_iff.mp h i (hST hi)

/-- Splicing `x` into `z` along `S` agrees with `x` on `S`. -/
lemma agreesOn_splice_left [DecidableEq I] (S : Finset I) (x z : ∀ i, X i) :
    AgreesOn S (splice S x z) x :=
  agreesOn_iff.mpr fun _ hi ↦ splice_apply_of_mem x z hi

/-- Splicing `x` into `z` along `S` agrees with `z` on the complement $S^{\mathrm{c}}$. -/
lemma agreesOn_splice_right [Fintype I] [DecidableEq I] (S : Finset I) (x z : ∀ i, X i) :
    AgreesOn Sᶜ (splice S x z) z :=
  agreesOn_iff.mpr fun _ hi ↦ splice_apply_of_notMem x z (Finset.mem_compl.mp hi)

/-- A vector agrees with `x` on `S` if and only if splicing `x` into it along `S` leaves it
unchanged. -/
lemma agreesOn_iff_splice_eq [DecidableEq I] {S : Finset I} {x z : ∀ i, X i} :
    AgreesOn S z x ↔ splice S x z = z := by
  constructor
  · intro h; funext i; by_cases hi : i ∈ S
    · simp [hi, (agreesOn_iff.mp h i hi).symm]
    · simp [hi]
  · intro h; refine agreesOn_iff.mpr fun i hi ↦ ?_
    have h' := congrFun h i; simp [hi] at h'; exact h'.symm

/-- Restrict a feature vector `x` to the coordinates in a finite feature subset `S`. -/
def restrict (S : Finset I) (x : ∀ i, X i) : (i : S) → X i.1 := fun i ↦ x i.1

lemma restrict_def (S : Finset I) (x : ∀ i, X i) : restrict S x = fun (i : S) ↦ x i.1 := by rfl

@[simp] lemma restrict_apply (S : Finset I) (x : ∀ i, X i) (i : S) : restrict S x i = x i.1 := by
  rfl

/-- Two feature vectors have the same restriction to `S` if and only if they agree on `S`. -/
lemma restrict_eq_iff_agreesOn {S : Finset I} {x z : ∀ i, X i} :
    restrict S x = restrict S z ↔ AgreesOn S x z :=
  ⟨fun h ↦ agreesOn_iff.mpr fun i hi ↦ congrFun h ⟨i, hi⟩,
    fun h ↦ funext fun ⟨i, hi⟩ ↦ agreesOn_iff.mp h i hi⟩

end Splicing

/-! ### 2. Non-probabilistic sufficient & contrastive reasons and redundancy -/

section DeterministicReasons

variable {I : Type*} {X : I → Type*} {Y : Type*}

/-- A feature subset `S` is a local sufficient reason for `f` at `x` if fixing the coordinates in
`S` to `x` forces `f` to output `f x` regardless of the remaining coordinates. -/
def IsLocalSufficientReason [DecidableEq I] (f : (∀ i, X i) → Y) (x : ∀ i, X i)
    (S : Finset I) : Prop :=
  ∀ z, f (splice S x z) = f x

lemma isLocalSufficientReason_def [DecidableEq I] (f : (∀ i, X i) → Y) (x : ∀ i, X i)
    (S : Finset I) : IsLocalSufficientReason f x S = (∀ z, f (splice S x z) = f x) := by rfl

lemma isLocalSufficientReason_iff [DecidableEq I] {f : (∀ i, X i) → Y} {x : ∀ i, X i}
    {S : Finset I} : IsLocalSufficientReason f x S ↔ ∀ z, f (splice S x z) = f x := by rfl

/-- Agreement formulation of `PaperLib.FormalExplainability.IsLocalSufficientReason`. -/
lemma isLocalSufficientReason_iff_agreesOn [DecidableEq I] {f : (∀ i, X i) → Y}
    {x : ∀ i, X i} {S : Finset I} :
    IsLocalSufficientReason f x S ↔ ∀ z, AgreesOn S z x → f z = f x := by
  rw [isLocalSufficientReason_iff]
  exact ⟨fun h z hz ↦ agreesOn_iff_splice_eq.mp hz ▸ h z,
    fun h z ↦ h (splice S x z) (agreesOn_splice_left S x z)⟩

/-- Local sufficient reasons are upward monotone in the feature subset. -/
lemma IsLocalSufficientReason.mono [DecidableEq I] {f : (∀ i, X i) → Y} {x : ∀ i, X i}
    {S T : Finset I} (h : IsLocalSufficientReason f x S) (hST : S ⊆ T) :
    IsLocalSufficientReason f x T := by
  rw [isLocalSufficientReason_iff_agreesOn] at h ⊢
  exact fun z hz ↦ h z (hz.mono hST)

/-- The set of all features is always a local sufficient reason. -/
lemma isLocalSufficientReason_univ [Fintype I] [DecidableEq I] (f : (∀ i, X i) → Y)
    (x : ∀ i, X i) : IsLocalSufficientReason f x Finset.univ := by
  simp [isLocalSufficientReason_iff]

/-- A feature subset `S` is a global sufficient reason for `f` if fixing the coordinates in `S` to
any input `x` determines `f x` regardless of the remaining coordinates. -/
def IsGlobalSufficientReason [DecidableEq I] (f : (∀ i, X i) → Y) (S : Finset I) : Prop :=
  ∀ x z, f (splice S x z) = f x

lemma isGlobalSufficientReason_def [DecidableEq I] (f : (∀ i, X i) → Y) (S : Finset I) :
    IsGlobalSufficientReason f S = (∀ x z, f (splice S x z) = f x) := by rfl

lemma isGlobalSufficientReason_iff [DecidableEq I] {f : (∀ i, X i) → Y} {S : Finset I} :
    IsGlobalSufficientReason f S ↔ ∀ x z, f (splice S x z) = f x := by rfl

/-- A feature subset is a global sufficient reason iff it is a local sufficient reason at every
input. -/
lemma isGlobalSufficientReason_iff_forall_local [DecidableEq I] {f : (∀ i, X i) → Y}
    {S : Finset I} :
    IsGlobalSufficientReason f S ↔ ∀ x, IsLocalSufficientReason f x S := by
  simp [isGlobalSufficientReason_iff, isLocalSufficientReason_iff]

/-- Global sufficient reasons are upward monotone in the feature subset. -/
lemma IsGlobalSufficientReason.mono [DecidableEq I] {f : (∀ i, X i) → Y} {S T : Finset I}
    (h : IsGlobalSufficientReason f S) (hST : S ⊆ T) : IsGlobalSufficientReason f T :=
  isGlobalSufficientReason_iff_forall_local.mpr fun x ↦
    (isGlobalSufficientReason_iff_forall_local.mp h x).mono hST

/-- The set of all features is always a global sufficient reason. -/
lemma isGlobalSufficientReason_univ [Fintype I] [DecidableEq I] (f : (∀ i, X i) → Y) :
    IsGlobalSufficientReason f Finset.univ :=
  isGlobalSufficientReason_iff_forall_local.mpr fun x ↦ isLocalSufficientReason_univ f x

/-- A feature subset `S` is a local contrastive reason for `f` at `x` if changing only the
coordinates in `S` can alter the prediction `f x`. -/
def IsLocalContrastiveReason [DecidableEq I] (f : (∀ i, X i) → Y) (x : ∀ i, X i)
    (S : Finset I) : Prop :=
  ∃ z, f (splice S z x) ≠ f x

lemma isLocalContrastiveReason_def [DecidableEq I] (f : (∀ i, X i) → Y) (x : ∀ i, X i)
    (S : Finset I) : IsLocalContrastiveReason f x S = (∃ z, f (splice S z x) ≠ f x) := by rfl

lemma isLocalContrastiveReason_iff [DecidableEq I] {f : (∀ i, X i) → Y} {x : ∀ i, X i}
    {S : Finset I} : IsLocalContrastiveReason f x S ↔ ∃ z, f (splice S z x) ≠ f x := by rfl

/-- Local contrastive reasons are upward monotone in the feature subset. -/
lemma IsLocalContrastiveReason.mono [DecidableEq I] {f : (∀ i, X i) → Y} {x : ∀ i, X i}
    {S T : Finset I} (h : IsLocalContrastiveReason f x S) (hST : S ⊆ T) :
    IsLocalContrastiveReason f x T := by
  rw [isLocalContrastiveReason_iff] at h ⊢
  rcases h with ⟨z, hz⟩
  refine ⟨splice S z x, ?_⟩
  have hEq : splice T (splice S z x) x = splice S z x := by
    funext i; by_cases hiS : i ∈ S
    · simp [hiS, hST hiS]
    · by_cases hiT : i ∈ T <;> simp [hiS, hiT]
  rwa [hEq]

/-- The empty feature subset is never a local contrastive reason. -/
lemma not_isLocalContrastiveReason_empty [DecidableEq I] (f : (∀ i, X i) → Y)
    (x : ∀ i, X i) : ¬ IsLocalContrastiveReason f x ∅ := by
  simp [isLocalContrastiveReason_iff]

/-- Duality between local contrastive reasons and local sufficient reasons on the complement. -/
lemma isLocalContrastiveReason_iff_not_isLocalSufficientReason_compl [Fintype I] [DecidableEq I]
    {f : (∀ i, X i) → Y} {x : ∀ i, X i} {S : Finset I} :
    IsLocalContrastiveReason f x S ↔ ¬ IsLocalSufficientReason f x Sᶜ := by
  simp [isLocalContrastiveReason_iff, isLocalSufficientReason_iff, splice_compl]

/-- A feature subset `S` is a global contrastive reason for `f` if it is a local contrastive reason
at every input `x`. -/
def IsGlobalContrastiveReason [DecidableEq I] (f : (∀ i, X i) → Y) (S : Finset I) : Prop :=
  ∀ x, ∃ z, f (splice S z x) ≠ f x

lemma isGlobalContrastiveReason_def [DecidableEq I] (f : (∀ i, X i) → Y) (S : Finset I) :
    IsGlobalContrastiveReason f S = (∀ x, ∃ z, f (splice S z x) ≠ f x) := by rfl

lemma isGlobalContrastiveReason_iff [DecidableEq I] {f : (∀ i, X i) → Y} {S : Finset I} :
    IsGlobalContrastiveReason f S ↔ ∀ x, ∃ z, f (splice S z x) ≠ f x := by rfl

/-- A feature subset is a global contrastive reason iff it is a local contrastive reason at every
input. -/
lemma isGlobalContrastiveReason_iff_forall_local [DecidableEq I] {f : (∀ i, X i) → Y}
    {S : Finset I} :
    IsGlobalContrastiveReason f S ↔ ∀ x, IsLocalContrastiveReason f x S := by
  simp [isGlobalContrastiveReason_iff, isLocalContrastiveReason_iff]

/-- Global contrastive reasons are upward monotone in the feature subset. -/
lemma IsGlobalContrastiveReason.mono [DecidableEq I] {f : (∀ i, X i) → Y} {S T : Finset I}
    (h : IsGlobalContrastiveReason f S) (hST : S ⊆ T) : IsGlobalContrastiveReason f T :=
  isGlobalContrastiveReason_iff_forall_local.mpr fun x ↦
    (isGlobalContrastiveReason_iff_forall_local.mp h x).mono hST

/-- On a nonempty feature space, the empty subset is never a global contrastive reason. -/
lemma not_isGlobalContrastiveReason_empty [DecidableEq I] [Nonempty (∀ i, X i)]
    (f : (∀ i, X i) → Y) : ¬ IsGlobalContrastiveReason f ∅ := by
  intro h; obtain ⟨x⟩ := ‹Nonempty (∀ i, X i)›
  exact not_isLocalContrastiveReason_empty f x
    (isGlobalContrastiveReason_iff_forall_local.mp h x)

/-- A feature `i` is redundant for `f` if modifying coordinate `i` alone never changes `f`. -/
def IsRedundantFeature [DecidableEq I] (f : (∀ i, X i) → Y) (i : I) : Prop :=
  ∀ x z, f (splice {i} z x) = f x

lemma isRedundantFeature_def [DecidableEq I] (f : (∀ i, X i) → Y) (i : I) :
    IsRedundantFeature f i = (∀ x z, f (splice {i} z x) = f x) := by rfl

lemma isRedundantFeature_iff [DecidableEq I] {f : (∀ i, X i) → Y} {i : I} :
    IsRedundantFeature f i ↔ ∀ x z, f (splice {i} z x) = f x := by rfl

/-- A feature `i` is redundant iff its complement `{i}ᶜ` is a global sufficient reason. -/
lemma isRedundantFeature_iff_isGlobalSufficientReason_compl [Fintype I] [DecidableEq I]
    {f : (∀ i, X i) → Y} {i : I} :
    IsRedundantFeature f i ↔ IsGlobalSufficientReason f ({i}ᶜ) := by
  simp [isRedundantFeature_iff, isGlobalSufficientReason_iff, splice_compl]

/-- A feature `i` is redundant for `f` on a finite dataset `D` if replacing coordinate `i` of any
dataset point `D a` with that of any dataset point `D b` preserves `f (D a)`. -/
def IsRedundantOnDataset [DecidableEq I] {m : ℕ} (f : (∀ i, X i) → Y)
    (D : Fin m → ∀ i, X i) (i : I) : Prop :=
  ∀ a b : Fin m, f (splice {i} (D b) (D a)) = f (D a)

lemma isRedundantOnDataset_def [DecidableEq I] {m : ℕ} (f : (∀ i, X i) → Y)
    (D : Fin m → ∀ i, X i) (i : I) :
    IsRedundantOnDataset f D i = (∀ a b : Fin m, f (splice {i} (D b) (D a)) = f (D a)) := by rfl

lemma isRedundantOnDataset_iff [DecidableEq I] {m : ℕ} {f : (∀ i, X i) → Y}
    {D : Fin m → ∀ i, X i} {i : I} :
    IsRedundantOnDataset f D i ↔ ∀ a b : Fin m, f (splice {i} (D b) (D a)) = f (D a) := by rfl

/-- Every globally redundant feature is redundant on every dataset. -/
lemma IsRedundantFeature.isRedundantOnDataset [DecidableEq I] {m : ℕ} {f : (∀ i, X i) → Y}
    {i : I} (h : IsRedundantFeature f i) (D : Fin m → ∀ i, X i) :
    IsRedundantOnDataset f D i :=
  isRedundantOnDataset_iff.mpr fun a b ↦ isRedundantFeature_iff.mp h (D a) (D b)

end DeterministicReasons

/-! ### 3. Product, uniform, and empirical probability distributions -/

noncomputable section ProbabilityDistributions

variable {I : Type*} {X : I → Type*}

/-- Product probability weight vector on $\prod_{i \in I} X_i$ induced by marginal weights
$p_i : X_i \to \mathbb{R}$. -/
def prodProbVec [Fintype I] (p : (i : I) → X i → ℝ) (x : ∀ i, X i) : ℝ :=
  ∏ i : I, p i (x i)

lemma prodProbVec_def [Fintype I] (p : (i : I) → X i → ℝ) :
    prodProbVec p = fun x ↦ ∏ i : I, p i (x i) := by rfl

@[simp] lemma prodProbVec_apply [Fintype I] (p : (i : I) → X i → ℝ) (x : ∀ i, X i) :
    prodProbVec p x = ∏ i : I, p i (x i) := by rfl

/-- A product of probability weight vectors on finite domains is a probability weight vector. -/
lemma isProbVec_prodProbVec [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    {p : (i : I) → X i → ℝ} (hp : ∀ i, QueryComplexity.IsProbVec (p i)) :
    QueryComplexity.IsProbVec (prodProbVec p) := by
  rw [QueryComplexity.isProbVec_iff]
  refine ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ (hp i).nonneg (x i), ?_⟩
  simp only [prodProbVec_apply]
  rw [← Fintype.prod_sum p]
  exact Finset.prod_eq_one fun i _ ↦ (hp i).sum_eq_one

/-- Uniform probability weight vector on a finite product feature space $\prod_{i \in I} X_i$. -/
def unifProbVec [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] (_ : ∀ i, X i) : ℝ :=
  (Fintype.card (∀ i, X i) : ℝ)⁻¹

lemma unifProbVec_def [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] :
    (unifProbVec (X := X)) = fun _ ↦ (Fintype.card (∀ i, X i) : ℝ)⁻¹ := by rfl

@[simp] lemma unifProbVec_apply [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (x : ∀ i, X i) : unifProbVec x = (Fintype.card (∀ i, X i) : ℝ)⁻¹ := by rfl

/-- The uniform distribution on a finite product space is the product of marginal uniform
distributions. -/
lemma unifProbVec_eq_prodProbVec [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] :
    (unifProbVec (X := X)) = prodProbVec (fun i _ ↦ (Fintype.card (X i) : ℝ)⁻¹) := by
  funext x; simp [Fintype.card_pi, Finset.prod_inv_distrib]

/-- On a finite product of nonempty feature domains, the uniform distribution is a probability
weight vector. -/
lemma isProbVec_unifProbVec [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] : QueryComplexity.IsProbVec (unifProbVec (X := X)) := by
  rw [unifProbVec_def]
  exact QueryComplexity.isProbVec_unif

/-- Empirical probability weight vector induced by a finite dataset $D : \mathrm{Fin}\,m \to
\prod_{i \in I} X_i$ (intended for $m > 0$; when $m = 0$, Lean's real-division totalization
$0 / 0 = 0$ yields the zero function). -/
def empProbVec [DecidableEq (∀ i, X i)] {m : ℕ} (D : Fin m → ∀ i, X i) (x : ∀ i, X i) : ℝ :=
  ((Finset.univ.filter fun j : Fin m ↦ D j = x).card : ℝ) / (m : ℝ)

lemma empProbVec_def [DecidableEq (∀ i, X i)] {m : ℕ} (D : Fin m → ∀ i, X i) :
    empProbVec D = fun x ↦ ((Finset.univ.filter fun j : Fin m ↦ D j = x).card : ℝ) / (m : ℝ) := by
  rfl

@[simp] lemma empProbVec_apply [DecidableEq (∀ i, X i)] {m : ℕ} (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) :
    empProbVec D x = ((Finset.univ.filter fun j : Fin m ↦ D j = x).card : ℝ) / (m : ℝ) := by rfl

/-- Expectation of any real-valued function against `empProbVec D` equals its empirical average
over a nonempty dataset `D` ($m > 0$). -/
lemma sum_empProbVec_mul [Fintype (∀ i, X i)] [DecidableEq (∀ i, X i)] {m : ℕ}
    (hm : 0 < m) (D : Fin m → ∀ i, X i) (g : (∀ i, X i) → ℝ) :
    ∑ x, empProbVec D x * g x = (∑ j : Fin m, g (D j)) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [eq_div_iff hm0, Finset.sum_mul]
  have h1 : ∀ x : ∀ i, X i,
      empProbVec D x * g x * (m : ℝ) = ∑ j with D j = x, g (D j) := fun x ↦ by
    rw [empProbVec_apply, div_mul_eq_mul_div, div_mul_cancel₀ _ hm0,
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1]
  exact Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) D (fun j ↦ g (D j))

/-- The empirical probability weight vector of a nonempty dataset on a finite feature space is a
probability weight vector. -/
lemma isProbVec_empProbVec [Fintype (∀ i, X i)] [DecidableEq (∀ i, X i)] {m : ℕ}
    (hm : 0 < m) (D : Fin m → ∀ i, X i) :
    QueryComplexity.IsProbVec (empProbVec D) := by
  rw [QueryComplexity.isProbVec_iff]
  refine ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hsum := sum_empProbVec_mul hm D (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))]

end ProbabilityDistributions

/-! ### 4. Finite-domain conditional and interventional value functions -/

noncomputable section FiniteConditionalValues

variable {I : Type*} {X : I → Type*} {Y : Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Cylinder probability $\mu(\{z \mid z_S = x_S\})$ of agreeing with `x` on feature subset `S`. -/
def cylProb (μ : (∀ i, X i) → ℝ) (S : Finset I) (x : ∀ i, X i) : ℝ :=
  ∑ z with AgreesOn S z x, μ z

lemma cylProb_def (μ : (∀ i, X i) → ℝ) (S : Finset I) :
    cylProb μ S = fun x ↦ ∑ z with AgreesOn S z x, μ z := by rfl

lemma cylProb_apply (μ : (∀ i, X i) → ℝ) (S : Finset I) (x : ∀ i, X i) :
    cylProb μ S x = ∑ z with AgreesOn S z x, μ z := by rfl

/-- Under a nonnegative weight vector, the cylinder probability at `x` is at least `μ x`. -/
lemma le_cylProb_of_nonneg {μ : (∀ i, X i) → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (S : Finset I) (x : ∀ i, X i) : μ x ≤ cylProb μ S x := by
  rw [cylProb_apply]
  exact Finset.single_le_sum (fun z _ ↦ hμ z)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, agreesOn_refl S x⟩)

/-- Under a nonnegative weight vector, cylinder probabilities are nonnegative. -/
lemma cylProb_nonneg {μ : (∀ i, X i) → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (S : Finset I) (x : ∀ i, X i) : 0 ≤ cylProb μ S x :=
  (hμ x).trans (le_cylProb_of_nonneg hμ S x)

section WithDecidableY

variable [DecidableEq Y]

/-- Joint probability $\mu(\{z \mid z_S = x_S \land f(z) = y\})$. -/
def classCylProb (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) (y : Y) : ℝ :=
  ∑ z with AgreesOn S z x ∧ f z = y, μ z

lemma classCylProb_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) :
    classCylProb f μ S x = fun y ↦ ∑ z with AgreesOn S z x ∧ f z = y, μ z := by rfl

lemma classCylProb_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) (y : Y) :
    classCylProb f μ S x y = ∑ z with AgreesOn S z x ∧ f z = y, μ z := by rfl

/-- Conditional class probability $\Pr_\mu[f(Z) = y \mid Z_S = x_S]$ on a finite feature space.
On zero-measure cylinders (`cylProb μ S x = 0`), Lean's real-division totalization $a / 0 = 0$
yields $0$. -/
def condClassProb (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) (y : Y) : ℝ :=
  classCylProb f μ S x y / cylProb μ S x

lemma condClassProb_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) :
    condClassProb f μ S x = fun y ↦ classCylProb f μ S x y / cylProb μ S x := by rfl

lemma condClassProb_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) (y : Y) :
    condClassProb f μ S x y = classCylProb f μ S x y / cylProb μ S x := by rfl

/-- Local conditional sufficient value $\Pr_\mu[f(Z) = f(x) \mid Z_S = x_S]$. On zero-measure
cylinders (`cylProb μ S x = 0`), Lean's real-division totalization $0 / 0 = 0$ yields $0$. -/
def localSuffVal (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i) (S : Finset I) : ℝ :=
  condClassProb f μ S x (f x)

lemma localSuffVal_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    localSuffVal f μ x = fun S ↦ condClassProb f μ S x (f x) := by rfl

lemma localSuffVal_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i)
    (S : Finset I) : localSuffVal f μ x S = condClassProb f μ S x (f x) := by rfl

/-- Global conditional sufficient value $\mathbb{E}_{X \sim \mu}[\mathrm{localSuffVal}(f, \mu, X,
S)]$. -/
def globalSuffVal (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) : ℝ :=
  ∑ x, μ x * localSuffVal f μ x S

lemma globalSuffVal_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) :
    globalSuffVal f μ = fun S ↦ ∑ x, μ x * localSuffVal f μ x S := by rfl

lemma globalSuffVal_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) :
    globalSuffVal f μ S = ∑ x, μ x * localSuffVal f μ x S := by rfl

/-- Local conditional contrastive value $\Pr_\mu[f(Z) \neq f(x) \mid Z_{S^{\mathrm{c}}} =
x_{S^{\mathrm{c}}}]$. On zero-measure cylinders (`cylProb μ Sᶜ x = 0`), Lean's real-division
totalization $0 / 0 = 0$ yields $0$. -/
def localConVal (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i) (S : Finset I) : ℝ :=
  (∑ z with AgreesOn Sᶜ z x ∧ f z ≠ f x, μ z) / cylProb μ Sᶜ x

lemma localConVal_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    localConVal f μ x =
      fun S ↦ (∑ z with AgreesOn Sᶜ z x ∧ f z ≠ f x, μ z) / cylProb μ Sᶜ x := by rfl

lemma localConVal_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i)
    (S : Finset I) :
    localConVal f μ x S =
      (∑ z with AgreesOn Sᶜ z x ∧ f z ≠ f x, μ z) / cylProb μ Sᶜ x := by rfl

/-- Global conditional contrastive value $\mathbb{E}_{X \sim \mu}[\mathrm{localConVal}(f, \mu, X,
S)]$. -/
def globalConVal (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) : ℝ :=
  ∑ x, μ x * localConVal f μ x S

lemma globalConVal_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) :
    globalConVal f μ = fun S ↦ ∑ x, μ x * localConVal f μ x S := by rfl

lemma globalConVal_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) :
    globalConVal f μ S = ∑ x, μ x * localConVal f μ x S := by rfl

private lemma cylProb_eq_classCylProb_add_ne (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (S : Finset I) (x : ∀ i, X i) :
    cylProb μ S x =
      classCylProb f μ S x (f x) + ∑ z with AgreesOn S z x ∧ f z ≠ f x, μ z := by
  rw [cylProb_apply, classCylProb_apply]
  have h1 : (Finset.univ.filter fun z ↦ AgreesOn S z x ∧ f z = f x) =
      (Finset.univ.filter fun z ↦ AgreesOn S z x).filter (fun z ↦ f z = f x) := by ext z; simp
  have h2 : (Finset.univ.filter fun z ↦ AgreesOn S z x ∧ f z ≠ f x) =
      (Finset.univ.filter fun z ↦ AgreesOn S z x).filter (fun z ↦ ¬ f z = f x) := by ext z; simp
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]

/-- Local duality between conditional contrastive and sufficient values whenever the complement
cylinder has nonzero weight. -/
lemma localConVal_eq_one_sub_localSuffVal_compl (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) (S : Finset I) (hc : cylProb μ Sᶜ x ≠ 0) :
    localConVal f μ x S = 1 - localSuffVal f μ x Sᶜ := by
  rw [localConVal_apply, localSuffVal_apply, condClassProb_apply]
  have hsplit := cylProb_eq_classCylProb_add_ne f μ Sᶜ x
  field_simp [hc]; linarith

/-- Global duality between conditional contrastive and sufficient values for any probability weight
vector. -/
theorem globalConVal_eq_one_sub_globalSuffVal_compl (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (S : Finset I) :
    globalConVal f μ S = 1 - globalSuffVal f μ Sᶜ := by
  rw [globalConVal_apply, globalSuffVal_apply, ← hμ.sum_eq_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hc : cylProb μ Sᶜ x = 0
  · have hx0 : μ x = 0 :=
      le_antisymm (hc ▸ le_cylProb_of_nonneg hμ.nonneg Sᶜ x) (hμ.nonneg x)
    rw [hx0]; simp
  · rw [localConVal_eq_one_sub_localSuffVal_compl f μ x S hc]; ring

/-- Local conditional sufficient value is nonnegative under any probability weight vector
(including zero-measure cylinders, where Lean's $0 / 0 = 0$ totalization yields $0$). -/
lemma localSuffVal_nonneg (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (x : ∀ i, X i) (S : Finset I) :
    0 ≤ localSuffVal f μ x S := by
  rw [localSuffVal_apply, condClassProb_apply, classCylProb_apply]
  exact div_nonneg (Finset.sum_nonneg fun z _ ↦ hμ.nonneg z) (cylProb_nonneg hμ.nonneg S x)

/-- Local conditional sufficient value is at most $1$ under any probability weight vector
(including zero-measure cylinders, where Lean's $0 / 0 = 0$ totalization yields $0 \le 1$). -/
lemma localSuffVal_le_one (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (x : ∀ i, X i) (S : Finset I) :
    localSuffVal f μ x S ≤ 1 := by
  rw [localSuffVal_apply, condClassProb_apply]
  by_cases hc : cylProb μ S x = 0
  · simp [hc]
  · have hpos : 0 < cylProb μ S x := lt_of_le_of_ne (cylProb_nonneg hμ.nonneg S x) (Ne.symm hc)
    rw [div_le_one hpos, cylProb_eq_classCylProb_add_ne f μ S x]
    linarith [Finset.sum_nonneg (s := Finset.univ.filter fun z ↦ AgreesOn S z x ∧ f z ≠ f x)
      fun z _ ↦ hμ.nonneg z]

/-- Global conditional sufficient value is nonnegative under any probability weight vector. -/
lemma globalSuffVal_nonneg (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (S : Finset I) : 0 ≤ globalSuffVal f μ S := by
  rw [globalSuffVal_apply]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (localSuffVal_nonneg f hμ x S)

/-- Global conditional sufficient value is at most $1$ under any probability weight vector. -/
lemma globalSuffVal_le_one (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (S : Finset I) : globalSuffVal f μ S ≤ 1 := by
  rw [globalSuffVal_apply, ← hμ.sum_eq_one]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc μ x * localSuffVal f μ x S ≤ μ x * 1 :=
        mul_le_mul_of_nonneg_left (localSuffVal_le_one f hμ x S) (hμ.nonneg x)
    _ = μ x := mul_one _

/-- Local conditional contrastive value is nonnegative under any probability weight vector
(including zero-measure cylinders, where Lean's $0 / 0 = 0$ totalization yields $0$). -/
lemma localConVal_nonneg (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (x : ∀ i, X i) (S : Finset I) :
    0 ≤ localConVal f μ x S := by
  rw [localConVal_apply]
  exact div_nonneg (Finset.sum_nonneg fun z _ ↦ hμ.nonneg z) (cylProb_nonneg hμ.nonneg Sᶜ x)

/-- Local conditional contrastive value is at most $1$ under any probability weight vector
(including zero-measure cylinders, where Lean's $0 / 0 = 0$ totalization yields $0 \le 1$). -/
lemma localConVal_le_one (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (x : ∀ i, X i) (S : Finset I) :
    localConVal f μ x S ≤ 1 := by
  by_cases hc : cylProb μ Sᶜ x = 0
  · simp [localConVal_apply, hc]
  · rw [localConVal_eq_one_sub_localSuffVal_compl f μ x S hc]
    linarith [localSuffVal_nonneg f hμ x Sᶜ]

/-- Global conditional contrastive value is nonnegative under any probability weight vector. -/
lemma globalConVal_nonneg (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (S : Finset I) : 0 ≤ globalConVal f μ S := by
  rw [globalConVal_eq_one_sub_globalSuffVal_compl f hμ S]
  linarith [globalSuffVal_le_one f hμ Sᶜ]

/-- Global conditional contrastive value is at most $1$ under any probability weight vector. -/
lemma globalConVal_le_one (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (S : Finset I) : globalConVal f μ S ≤ 1 := by
  rw [globalConVal_eq_one_sub_globalSuffVal_compl f hμ S]
  linarith [globalSuffVal_nonneg f hμ Sᶜ]

/-- The global conditional sufficient value of the full feature set equals $1$. -/
lemma globalSuffVal_univ (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) : globalSuffVal f μ Finset.univ = 1 := by
  rw [globalSuffVal_apply, ← hμ.sum_eq_one]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcyl : cylProb μ Finset.univ x = μ x := by
    rw [cylProb_apply, Finset.sum_filter]; simp [agreesOn_univ_iff]
  have hclass : classCylProb f μ Finset.univ x (f x) = μ x := by
    rw [classCylProb_apply]
    have hfilt : (Finset.univ.filter fun z ↦ AgreesOn Finset.univ z x ∧ f z = f x) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        agreesOn_univ_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, congrArg f h⟩⟩
    rw [hfilt, Finset.sum_singleton]
  rw [localSuffVal_apply, condClassProb_apply, hcyl, hclass]
  by_cases hx : μ x = 0
  · rw [hx]; simp
  · rw [div_self hx, mul_one]

/-- The global conditional contrastive value of the empty feature set equals $0$. -/
lemma globalConVal_empty (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) : globalConVal f μ ∅ = 0 := by
  rw [globalConVal_eq_one_sub_globalSuffVal_compl f hμ ∅, Finset.compl_empty,
    globalSuffVal_univ f hμ, sub_self]

/-- Under a strictly positive distribution, local conditional sufficient value equals $1$ at `x`
if and only if `S` is a deterministic local sufficient reason at `x`. -/
theorem localSuffVal_eq_one_iff (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hpos : ∀ z, 0 < μ z) (x : ∀ i, X i) (S : Finset I) :
    localSuffVal f μ x S = 1 ↔ IsLocalSufficientReason f x S := by
  have hnonneg : ∀ z, 0 ≤ μ z := fun z ↦ le_of_lt (hpos z)
  have hcyl_pos : 0 < cylProb μ S x := lt_of_lt_of_le (hpos x) (le_cylProb_of_nonneg hnonneg S x)
  rw [localSuffVal_apply, condClassProb_apply, div_eq_one_iff_eq (ne_of_gt hcyl_pos),
    cylProb_eq_classCylProb_add_ne f μ S x, left_eq_add,
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ hnonneg z), isLocalSufficientReason_iff_agreesOn]
  refine ⟨fun h z hz ↦ by
      by_contra hne
      exact ne_of_gt (hpos z) (h z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hne⟩)),
    fun h z hz ↦ by
      rcases Finset.mem_filter.mp hz with ⟨_, hA, hne⟩
      exact False.elim (hne (h z hA))⟩

/-- Under a strictly positive probability weight vector, global conditional sufficient value
equals $1$ if and only if `S` is a deterministic global sufficient reason. -/
theorem globalSuffVal_eq_one_iff (f : (∀ i, X i) → Y) {μ : (∀ i, X i) → ℝ}
    (hμ : QueryComplexity.IsProbVec μ) (hpos : ∀ z, 0 < μ z) (S : Finset I) :
    globalSuffVal f μ S = 1 ↔ IsGlobalSufficientReason f S := by
  have hdiff : 1 - globalSuffVal f μ S = ∑ x, μ x * (1 - localSuffVal f μ x S) := by
    calc 1 - globalSuffVal f μ S
        = (∑ x, μ x) - ∑ x, μ x * localSuffVal f μ x S := by
          rw [hμ.sum_eq_one, globalSuffVal_apply]
      _ = ∑ x, (μ x - μ x * localSuffVal f μ x S) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ x, μ x * (1 - localSuffVal f μ x S) := Finset.sum_congr rfl fun x _ ↦ by ring
  have hterm : ∀ x, 0 ≤ μ x * (1 - localSuffVal f μ x S) := fun x ↦
    mul_nonneg (hμ.nonneg x) (sub_nonneg.mpr (localSuffVal_le_one f hμ x S))
  rw [isGlobalSufficientReason_iff_forall_local]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hterm z).mp (by linarith) x
      (Finset.mem_univ x)
    rcases mul_eq_zero.mp hx0 with hμx | h1
    · exact False.elim (ne_of_gt (hpos x) hμx)
    · exact (localSuffVal_eq_one_iff f hpos x S).mp (by linarith)
  · have hsum0 : ∑ x, μ x * (1 - localSuffVal f μ x S) = 0 := Finset.sum_eq_zero fun x _ ↦ by
      rw [(localSuffVal_eq_one_iff f hpos x S).mpr (h x), sub_self, mul_zero]
    linarith

end WithDecidableY

end FiniteConditionalValues

noncomputable section FiniteInterventionalValues

variable {I : Type*} {X : I → Type*} {Y : Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]

section IntervDefs

variable [DecidableEq Y]

/-- Local interventional sufficient value $\Pr_{Z \sim \mu}[f(\mathrm{splice}(S, x, Z)) = f(x)]$.
-/
def localSuffValInterv (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) (S : Finset I) : ℝ :=
  ∑ z with f (splice S x z) = f x, μ z

lemma localSuffValInterv_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    localSuffValInterv f μ x = fun S ↦ ∑ z with f (splice S x z) = f x, μ z := by rfl

lemma localSuffValInterv_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) (S : Finset I) :
    localSuffValInterv f μ x S = ∑ z with f (splice S x z) = f x, μ z := by rfl

/-- Local interventional contrastive value $\Pr_{Z \sim \mu}[f(\mathrm{splice}(S, Z, x)) \neq
f(x)]$. -/
def localConValInterv (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) (S : Finset I) : ℝ :=
  ∑ z with f (splice S z x) ≠ f x, μ z

lemma localConValInterv_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    localConValInterv f μ x = fun S ↦ ∑ z with f (splice S z x) ≠ f x, μ z := by rfl

lemma localConValInterv_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) (S : Finset I) :
    localConValInterv f μ x S = ∑ z with f (splice S z x) ≠ f x, μ z := by rfl

/-- Global interventional sufficient value $\mathbb{E}_{X \sim \mu}[\mathrm{localSuffValInterv}(f,
\mu, X, S)]$. -/
def globalSuffValInterv (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) : ℝ :=
  ∑ x, μ x * localSuffValInterv f μ x S

lemma globalSuffValInterv_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) :
    globalSuffValInterv f μ = fun S ↦ ∑ x, μ x * localSuffValInterv f μ x S := by rfl

lemma globalSuffValInterv_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) :
    globalSuffValInterv f μ S = ∑ x, μ x * localSuffValInterv f μ x S := by rfl

/-- Global interventional contrastive value $\mathbb{E}_{X \sim \mu}[\mathrm{localConValInterv}(f,
\mu, X, S)]$. -/
def globalConValInterv (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) : ℝ :=
  ∑ x, μ x * localConValInterv f μ x S

lemma globalConValInterv_def (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) :
    globalConValInterv f μ = fun S ↦ ∑ x, μ x * localConValInterv f μ x S := by rfl

lemma globalConValInterv_apply (f : (∀ i, X i) → Y) (μ : (∀ i, X i) → ℝ) (S : Finset I) :
    globalConValInterv f μ S = ∑ x, μ x * localConValInterv f μ x S := by rfl

/-- Local duality between interventional contrastive and sufficient values for any probability
weight vector. -/
lemma localConValInterv_eq_one_sub_localSuffValInterv_compl (f : (∀ i, X i) → Y)
    {μ : (∀ i, X i) → ℝ} (hμ : QueryComplexity.IsProbVec μ) (x : ∀ i, X i) (S : Finset I) :
    localConValInterv f μ x S = 1 - localSuffValInterv f μ x Sᶜ := by
  rw [localConValInterv_apply, localSuffValInterv_apply]
  have hsum : (∑ z with f (splice Sᶜ x z) = f x, μ z) +
      (∑ z with ¬ f (splice Sᶜ x z) = f x, μ z) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hμ.sum_eq_one]
  have hfilt : (Finset.univ.filter fun z ↦ f (splice S z x) ≠ f x) =
      (Finset.univ.filter fun z ↦ ¬ f (splice Sᶜ x z) = f x) := by ext z; simp [splice_compl]
  rw [hfilt]; linarith

/-- Global duality between interventional contrastive and sufficient values for any probability
weight vector. -/
lemma globalConValInterv_eq_one_sub_globalSuffValInterv_compl (f : (∀ i, X i) → Y)
    {μ : (∀ i, X i) → ℝ} (hμ : QueryComplexity.IsProbVec μ) (S : Finset I) :
    globalConValInterv f μ S = 1 - globalSuffValInterv f μ Sᶜ := by
  rw [globalConValInterv_apply, globalSuffValInterv_apply, ← hμ.sum_eq_one,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [localConValInterv_eq_one_sub_localSuffValInterv_compl f hμ x S]; ring

end IntervDefs

private def piSplitEquiv (S : Finset I) :
    (∀ i, X i) ≃ ((i : {i : I // i ∈ S}) → X i.1) × ((i : {i : I // i ∉ S}) → X i.1) where
  toFun z := (fun i ↦ z i.1, fun i ↦ z i.1)
  invFun uv i := if h : i ∈ S then uv.1 ⟨i, h⟩ else uv.2 ⟨i, h⟩
  left_inv z := funext fun i ↦ by dsimp; split_ifs <;> rfl
  right_inv uv := Prod.ext (funext fun ⟨i, h⟩ ↦ by simp [h]) (funext fun ⟨i, h⟩ ↦ by simp [h])

omit [Fintype I] [∀ i, Fintype (X i)] in
private lemma piSplitEquiv_symm_apply (S : Finset I)
    (u : (i : {i : I // i ∈ S}) → X i.1) (v : (i : {i : I // i ∉ S}) → X i.1) (i : I) :
    (piSplitEquiv S).symm (u, v) i = if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩ := by rfl

omit [∀ i, Fintype (X i)] in
private lemma prodProbVec_piSplitEquiv_symm (p : (i : I) → X i → ℝ) (S : Finset I)
    (u : (i : {i : I // i ∈ S}) → X i.1) (v : (i : {i : I // i ∉ S}) → X i.1) :
    prodProbVec p ((piSplitEquiv S).symm (u, v)) =
      (∏ i : {i : I // i ∈ S}, p i.1 (u i)) * (∏ i : {i : I // i ∉ S}, p i.1 (v i)) := by
  rw [prodProbVec_apply, ← Finset.prod_mul_prod_compl S]
  congr 1
  · rw [← Finset.prod_coe_sort S (fun i ↦ p i (((piSplitEquiv S).symm (u, v)) i))]
    exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [piSplitEquiv_symm_apply, hi]
  · rw [Finset.prod_subtype Sᶜ (fun _ ↦ Finset.mem_compl)
      (fun i ↦ p i (((piSplitEquiv S).symm (u, v)) i))]
    exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [piSplitEquiv_symm_apply, hi]

private lemma sum_agreesOn_prodProbVec [∀ i, DecidableEq (X i)] {p : (i : I) → X i → ℝ}
    (hp : ∀ i, QueryComplexity.IsProbVec (p i)) (S : Finset I) (x : ∀ i, X i)
    (h : (∀ i, X i) → ℝ) :
    ∑ z with AgreesOn S z x, h z * prodProbVec p z =
      (∏ i ∈ S, p i (x i)) * ∑ z, h (splice S x z) * prodProbVec p z := by
  let e := piSplitEquiv (X := X) S
  let xS : (i : {i : I // i ∈ S}) → X i.1 := fun i ↦ x i.1
  have hsumU : ∑ u : (i : {i : I // i ∈ S}) → X i.1, ∏ i, p i.1 (u i) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : I // i ∈ S}) (a : X i.1) ↦ p i.1 a)]
    exact Finset.prod_eq_one fun i _ ↦ (hp i.1).sum_eq_one
  have hprodS : (∏ i ∈ S, p i (x i)) = ∏ i : {i : I // i ∈ S}, p i.1 (xS i) :=
    (Finset.prod_coe_sort S (fun i ↦ p i (x i))).symm
  have hLHS : ∑ z with AgreesOn S z x, h z * prodProbVec p z =
      (∏ i : {i : I // i ∈ S}, p i.1 (xS i)) *
        ∑ v : (i : {i : I // i ∉ S}) → X i.1, h (e.symm (xS, v)) * ∏ i, p i.1 (v i) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ u : (i : {i : I // i ∈ S}) → X i.1,
        (∑ v : (i : {i : I // i ∉ S}) → X i.1,
          if AgreesOn S (e.symm (u, v)) x then h (e.symm (u, v)) * prodProbVec p (e.symm (u, v))
          else 0) =
        if u = xS then (∏ i : {i : I // i ∈ S}, p i.1 (xS i)) *
            ∑ v : (i : {i : I // i ∉ S}) → X i.1, h (e.symm (xS, v)) * ∏ i, p i.1 (v i)
        else 0 := by
      intro u
      have hag : ∀ v : (i : {i : I // i ∉ S}) → X i.1, AgreesOn S (e.symm (u, v)) x ↔ u = xS :=
        fun v ↦ ⟨fun ha ↦ funext fun ⟨i, hi⟩ ↦ by
            have hi' := agreesOn_iff.mp ha i hi
            simpa [e, piSplitEquiv_symm_apply, hi] using hi',
          fun hu ↦ agreesOn_iff.mpr fun i hi ↦ by
            simp [e, hu, piSplitEquiv_symm_apply, hi, xS]⟩
      by_cases hu : u = xS
      · subst hu
        simp only [hag, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [prodProbVec_piSplitEquiv_symm]; ring
      · simp [hag, hu]
    simp_rw [hinner]; simp
  have hRHS : ∑ z, h (splice S x z) * prodProbVec p z =
      ∑ v : (i : {i : I // i ∉ S}) → X i.1, h (e.symm (xS, v)) * ∏ i, p i.1 (v i) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsp : ∀ u v, splice S x (e.symm (u, v)) = e.symm (xS, v) := fun u v ↦ funext fun i ↦ by
      by_cases hi : i ∈ S <;> simp [e, piSplitEquiv_symm_apply, hi, xS]
    have hprod_e : ∀ u v, prodProbVec p (e.symm (u, v)) =
        (∏ i : {i : I // i ∈ S}, p i.1 (u i)) * (∏ i : {i : I // i ∉ S}, p i.1 (v i)) :=
      fun u v ↦ prodProbVec_piSplitEquiv_symm p S u v
    simp_rw [hsp, hprod_e]
    have hfact : ∀ u : (i : {i : I // i ∈ S}) → X i.1,
        (∑ v : (i : {i : I // i ∉ S}) → X i.1,
          h (e.symm (xS, v)) * ((∏ i, p i.1 (u i)) * ∏ i, p i.1 (v i))) =
        (∏ i, p i.1 (u i)) *
          ∑ v : (i : {i : I // i ∉ S}) → X i.1, h (e.symm (xS, v)) * ∏ i, p i.1 (v i) := by
      intro u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [hfact, ← Finset.sum_mul, hsumU, one_mul]
  rw [hLHS, hRHS, hprodS]

/-- Cylinder probability under a product distribution factors as the marginal product over `S`. -/
theorem cylProb_prodProbVec [∀ i, DecidableEq (X i)] {p : (i : I) → X i → ℝ}
    (hp : ∀ i, QueryComplexity.IsProbVec (p i)) (S : Finset I) (x : ∀ i, X i) :
    cylProb (prodProbVec p) S x = ∏ i ∈ S, p i (x i) := by
  have h := sum_agreesOn_prodProbVec hp S x (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h
  rw [cylProb_apply, h, (isProbVec_prodProbVec hp).sum_eq_one, mul_one]

/-- Under a product distribution, local conditional and interventional sufficient values coincide
whenever the cylinder at `x` has nonzero probability. -/
theorem localSuffVal_prodProbVec_eq_interv [∀ i, DecidableEq (X i)] [DecidableEq Y]
    (f : (∀ i, X i) → Y) {p : (i : I) → X i → ℝ} (hp : ∀ i, QueryComplexity.IsProbVec (p i))
    (x : ∀ i, X i) (S : Finset I) (hc : cylProb (prodProbVec p) S x ≠ 0) :
    localSuffVal f (prodProbVec p) x S = localSuffValInterv f (prodProbVec p) x S := by
  have h := sum_agreesOn_prodProbVec hp S x (fun z ↦ if f z = f x then (1 : ℝ) else 0)
  have hLHS : (∑ z with AgreesOn S z x,
      (if f z = f x then (1 : ℝ) else 0) * prodProbVec p z) =
      classCylProb f (prodProbVec p) S x (f x) := by
    rw [classCylProb_apply, Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hA : AgreesOn S z x <;> by_cases hf : f z = f x <;> simp [hA, hf]
  have hRHS : (∑ z, (if f (splice S x z) = f x then (1 : ℝ) else 0) * prodProbVec p z) =
      localSuffValInterv f (prodProbVec p) x S := by
    rw [localSuffValInterv_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hf : f (splice S x z) = f x <;> simp [hf]
  rw [hLHS, hRHS, ← cylProb_prodProbVec hp S x] at h
  rw [localSuffVal_apply, condClassProb_apply, h, mul_div_cancel_left₀ _ hc]

/-- Under any product distribution, global conditional and interventional sufficient values
coincide unconditionally. -/
theorem globalSuffVal_prodProbVec_eq_interv [∀ i, DecidableEq (X i)] [DecidableEq Y]
    (f : (∀ i, X i) → Y) {p : (i : I) → X i → ℝ} (hp : ∀ i, QueryComplexity.IsProbVec (p i))
    (S : Finset I) :
    globalSuffVal f (prodProbVec p) S = globalSuffValInterv f (prodProbVec p) S := by
  have hμ := isProbVec_prodProbVec hp
  rw [globalSuffVal_apply, globalSuffValInterv_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hc : cylProb (prodProbVec p) S x = 0
  · have hx0 : prodProbVec p x = 0 :=
      le_antisymm (hc ▸ le_cylProb_of_nonneg hμ.nonneg S x) (hμ.nonneg x)
    rw [hx0]; simp
  · rw [localSuffVal_prodProbVec_eq_interv f hp x S hc]

/-- Under any product distribution, global conditional and interventional contrastive values
coincide unconditionally. -/
theorem globalConVal_prodProbVec_eq_interv [∀ i, DecidableEq (X i)] [DecidableEq Y]
    (f : (∀ i, X i) → Y) {p : (i : I) → X i → ℝ} (hp : ∀ i, QueryComplexity.IsProbVec (p i))
    (S : Finset I) :
    globalConVal f (prodProbVec p) S = globalConValInterv f (prodProbVec p) S := by
  have hμ := isProbVec_prodProbVec hp
  rw [globalConVal_eq_one_sub_globalSuffVal_compl f hμ S,
    globalConValInterv_eq_one_sub_globalSuffValInterv_compl f hμ S,
    globalSuffVal_prodProbVec_eq_interv f hp Sᶜ]

end FiniteInterventionalValues

/-! ### 5. Empirical dataset value functions and finite-domain bridges -/

noncomputable section EmpiricalValueFunctions

variable {I : Type*} {X : I → Type*} {Y : Type*} [DecidableEq Y]

section EmpSuff

variable [∀ i, DecidableEq (X i)]

/-- Empirical local conditional sufficient value on a finite dataset `D` over an arbitrary
(possibly infinite) feature space. When no dataset point agrees with `x` on `S` (in particular
when $m = 0$), Lean's real-division totalization $0 / 0 = 0$ yields $0$. -/
def empLocalSuffVal {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) : ℝ :=
  ((Finset.univ.filter fun j : Fin m ↦ AgreesOn S (D j) x ∧ f (D j) = f x).card : ℝ) /
    ((Finset.univ.filter fun j : Fin m ↦ AgreesOn S (D j) x).card : ℝ)

lemma empLocalSuffVal_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) (x : ∀ i, X i) :
    empLocalSuffVal f D x = fun S ↦
      ((Finset.univ.filter fun j : Fin m ↦ AgreesOn S (D j) x ∧ f (D j) = f x).card : ℝ) /
        ((Finset.univ.filter fun j : Fin m ↦ AgreesOn S (D j) x).card : ℝ) := by rfl

lemma empLocalSuffVal_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) :
    empLocalSuffVal f D x S =
      ((Finset.univ.filter fun j : Fin m ↦ AgreesOn S (D j) x ∧ f (D j) = f x).card : ℝ) /
        ((Finset.univ.filter fun j : Fin m ↦ AgreesOn S (D j) x).card : ℝ) := by rfl

/-- Empirical global conditional sufficient value on a finite dataset `D` (intended for $m > 0$;
when $m = 0$, Lean's $0 / 0 = 0$ totalization yields $0$). -/
def empGlobalSuffVal {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) (S : Finset I) : ℝ :=
  (∑ j : Fin m, empLocalSuffVal f D (D j) S) / (m : ℝ)

lemma empGlobalSuffVal_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) :
    empGlobalSuffVal f D = fun S ↦ (∑ j : Fin m, empLocalSuffVal f D (D j) S) / (m : ℝ) := by rfl

lemma empGlobalSuffVal_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) :
    empGlobalSuffVal f D S = (∑ j : Fin m, empLocalSuffVal f D (D j) S) / (m : ℝ) := by rfl

end EmpSuff

section EmpCon

variable [Fintype I] [DecidableEq I] [∀ i, DecidableEq (X i)]

/-- Empirical local conditional contrastive value on a finite dataset `D`. When no dataset point
agrees with `x` on $S^{\mathrm{c}}$ (in particular when $m = 0$), Lean's real-division totalization
$0 / 0 = 0$ yields $0$. -/
def empLocalConVal {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) : ℝ :=
  ((Finset.univ.filter fun j : Fin m ↦ AgreesOn Sᶜ (D j) x ∧ f (D j) ≠ f x).card : ℝ) /
    ((Finset.univ.filter fun j : Fin m ↦ AgreesOn Sᶜ (D j) x).card : ℝ)

lemma empLocalConVal_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) (x : ∀ i, X i) :
    empLocalConVal f D x = fun S ↦
      ((Finset.univ.filter fun j : Fin m ↦ AgreesOn Sᶜ (D j) x ∧ f (D j) ≠ f x).card : ℝ) /
        ((Finset.univ.filter fun j : Fin m ↦ AgreesOn Sᶜ (D j) x).card : ℝ) := by rfl

lemma empLocalConVal_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) :
    empLocalConVal f D x S =
      ((Finset.univ.filter fun j : Fin m ↦ AgreesOn Sᶜ (D j) x ∧ f (D j) ≠ f x).card : ℝ) /
        ((Finset.univ.filter fun j : Fin m ↦ AgreesOn Sᶜ (D j) x).card : ℝ) := by rfl

/-- Empirical global conditional contrastive value on a finite dataset `D` (intended for $m > 0$;
when $m = 0$, Lean's $0 / 0 = 0$ totalization yields $0$). -/
def empGlobalConVal {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) (S : Finset I) : ℝ :=
  (∑ j : Fin m, empLocalConVal f D (D j) S) / (m : ℝ)

lemma empGlobalConVal_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) :
    empGlobalConVal f D = fun S ↦ (∑ j : Fin m, empLocalConVal f D (D j) S) / (m : ℝ) := by rfl

lemma empGlobalConVal_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) (S : Finset I) :
    empGlobalConVal f D S = (∑ j : Fin m, empLocalConVal f D (D j) S) / (m : ℝ) := by rfl

/-- Global empirical duality between conditional contrastive and sufficient values on any nonempty
dataset, over arbitrary (possibly infinite) feature spaces. -/
theorem empGlobalConVal_eq_one_sub_empGlobalSuffVal_compl {m : ℕ} (hm : 0 < m)
    (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) (S : Finset I) :
    empGlobalConVal f D S = 1 - empGlobalSuffVal f D Sᶜ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [empGlobalConVal_apply, empGlobalSuffVal_apply]
  have hpoint : ∀ j : Fin m, empLocalConVal f D (D j) S = 1 - empLocalSuffVal f D (D j) Sᶜ := by
    intro j
    rw [empLocalConVal_apply, empLocalSuffVal_apply]
    set A := Finset.univ.filter fun k : Fin m ↦ AgreesOn Sᶜ (D k) (D j)
    have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, agreesOn_refl Sᶜ (D j)⟩⟩)
    have hEq : (Finset.univ.filter fun k : Fin m ↦ AgreesOn Sᶜ (D k) (D j) ∧ f (D k) = f (D j)) =
        A.filter (fun k ↦ f (D k) = f (D j)) := by ext k; simp [A]
    have hNe : (Finset.univ.filter fun k : Fin m ↦ AgreesOn Sᶜ (D k) (D j) ∧ f (D k) ≠ f (D j)) =
        A.filter (fun k ↦ ¬ f (D k) = f (D j)) := by ext k; simp [A]
    have hcard : ((A.filter (fun k ↦ f (D k) = f (D j))).card : ℝ) +
        ((A.filter (fun k ↦ ¬ f (D k) = f (D j))).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun k ↦ f (D k) = f (D j))
    rw [hEq, hNe]; field_simp [hApos]; linarith
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_div, div_self hm0]

end EmpCon

section EmpInterv

variable [DecidableEq I]

/-- Empirical local interventional sufficient value on a finite dataset `D` (intended for $m > 0$;
when $m = 0$, Lean's $0 / 0 = 0$ totalization yields $0$). -/
def empLocalSuffValInterv {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) : ℝ :=
  ((Finset.univ.filter fun j : Fin m ↦ f (splice S x (D j)) = f x).card : ℝ) / (m : ℝ)

lemma empLocalSuffValInterv_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) : empLocalSuffValInterv f D x = fun S ↦
      ((Finset.univ.filter fun j : Fin m ↦ f (splice S x (D j)) = f x).card : ℝ) / (m : ℝ) := by
  rfl

lemma empLocalSuffValInterv_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) : empLocalSuffValInterv f D x S =
      ((Finset.univ.filter fun j : Fin m ↦ f (splice S x (D j)) = f x).card : ℝ) / (m : ℝ) := by
  rfl

/-- Empirical global interventional sufficient value on a finite dataset `D` (intended for $m > 0$;
when $m = 0$, Lean's $0 / 0 = 0$ totalization yields $0$). -/
def empGlobalSuffValInterv {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) : ℝ :=
  (∑ j : Fin m, empLocalSuffValInterv f D (D j) S) / (m : ℝ)

lemma empGlobalSuffValInterv_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) :
    empGlobalSuffValInterv f D =
      fun S ↦ (∑ j : Fin m, empLocalSuffValInterv f D (D j) S) / (m : ℝ) := by rfl

lemma empGlobalSuffValInterv_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) : empGlobalSuffValInterv f D S =
      (∑ j : Fin m, empLocalSuffValInterv f D (D j) S) / (m : ℝ) := by rfl

/-- Empirical local interventional contrastive value on a finite dataset `D` (intended for $m > 0$;
when $m = 0$, Lean's $0 / 0 = 0$ totalization yields $0$). -/
def empLocalConValInterv {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) : ℝ :=
  ((Finset.univ.filter fun j : Fin m ↦ f (splice S (D j) x) ≠ f x).card : ℝ) / (m : ℝ)

lemma empLocalConValInterv_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) : empLocalConValInterv f D x = fun S ↦
      ((Finset.univ.filter fun j : Fin m ↦ f (splice S (D j) x) ≠ f x).card : ℝ) / (m : ℝ) := by
  rfl

lemma empLocalConValInterv_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) : empLocalConValInterv f D x S =
      ((Finset.univ.filter fun j : Fin m ↦ f (splice S (D j) x) ≠ f x).card : ℝ) / (m : ℝ) := by
  rfl

/-- Empirical global interventional contrastive value on a finite dataset `D` (intended for
$m > 0$; when $m = 0$, Lean's $0 / 0 = 0$ totalization yields $0$). -/
def empGlobalConValInterv {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) : ℝ :=
  (∑ j : Fin m, empLocalConValInterv f D (D j) S) / (m : ℝ)

lemma empGlobalConValInterv_def {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i) :
    empGlobalConValInterv f D =
      fun S ↦ (∑ j : Fin m, empLocalConValInterv f D (D j) S) / (m : ℝ) := by rfl

lemma empGlobalConValInterv_apply {m : ℕ} (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) : empGlobalConValInterv f D S =
      (∑ j : Fin m, empLocalConValInterv f D (D j) S) / (m : ℝ) := by rfl

end EmpInterv

section EmpBridges

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private lemma sum_filter_empProbVec {m : ℕ} (hm : 0 < m) (D : Fin m → ∀ i, X i)
    (P : (∀ i, X i) → Prop) [DecidablePred P] :
    ∑ z with P z, empProbVec D z =
      ((Finset.univ.filter fun j : Fin m ↦ P (D j)).card : ℝ) / (m : ℝ) := by
  have h := sum_empProbVec_mul hm D (fun z ↦ if P z then (1 : ℝ) else 0)
  have hLHS : (∑ x, empProbVec D x * if P x then (1 : ℝ) else 0) =
      ∑ z with P z, empProbVec D z := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx]
  have hRHS : (∑ j : Fin m, if P (D j) then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun j : Fin m ↦ P (D j)).card : ℝ) := by simp [Finset.sum_boole]
  rw [hLHS, hRHS] at h; exact h

/-- On a finite feature space, `localSuffVal` under `empProbVec D` equals `empLocalSuffVal`. -/
theorem localSuffVal_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) :
    localSuffVal f (empProbVec D) x S = empLocalSuffVal f D x S := by
  rw [localSuffVal_apply, condClassProb_apply, classCylProb_apply, cylProb_apply,
    empLocalSuffVal_apply, sum_filter_empProbVec hm D (fun z ↦ AgreesOn S z x ∧ f z = f x),
    sum_filter_empProbVec hm D (fun z ↦ AgreesOn S z x)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  exact div_div_div_cancel_right₀ hm0 _ _

/-- On a finite feature space, `globalSuffVal` under `empProbVec D` equals `empGlobalSuffVal`. -/
theorem globalSuffVal_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) : globalSuffVal f (empProbVec D) S = empGlobalSuffVal f D S := by
  rw [globalSuffVal_apply, empGlobalSuffVal_apply]
  simp_rw [localSuffVal_empProbVec hm f D _ S]
  exact sum_empProbVec_mul hm D (fun x ↦ empLocalSuffVal f D x S)

/-- On a finite feature space, `localConVal` under `empProbVec D` equals `empLocalConVal`. -/
theorem localConVal_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (x : ∀ i, X i) (S : Finset I) :
    localConVal f (empProbVec D) x S = empLocalConVal f D x S := by
  rw [localConVal_apply, cylProb_apply, empLocalConVal_apply,
    sum_filter_empProbVec hm D (fun z ↦ AgreesOn Sᶜ z x ∧ f z ≠ f x),
    sum_filter_empProbVec hm D (fun z ↦ AgreesOn Sᶜ z x)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  exact div_div_div_cancel_right₀ hm0 _ _

/-- On a finite feature space, `globalConVal` under `empProbVec D` equals `empGlobalConVal`. -/
theorem globalConVal_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y) (D : Fin m → ∀ i, X i)
    (S : Finset I) : globalConVal f (empProbVec D) S = empGlobalConVal f D S := by
  rw [globalConVal_apply, empGlobalConVal_apply]
  simp_rw [localConVal_empProbVec hm f D _ S]
  exact sum_empProbVec_mul hm D (fun x ↦ empLocalConVal f D x S)

/-- On a finite feature space, `localSuffValInterv` under `empProbVec D` equals
`empLocalSuffValInterv` for any nonempty dataset ($m > 0$). -/
theorem localSuffValInterv_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y)
    (D : Fin m → ∀ i, X i) (x : ∀ i, X i) (S : Finset I) :
    localSuffValInterv f (empProbVec D) x S = empLocalSuffValInterv f D x S := by
  rw [localSuffValInterv_apply, empLocalSuffValInterv_apply]
  exact sum_filter_empProbVec hm D (fun z ↦ f (splice S x z) = f x)

/-- On a finite feature space, `localConValInterv` under `empProbVec D` equals
`empLocalConValInterv` for any nonempty dataset ($m > 0$). -/
theorem localConValInterv_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y)
    (D : Fin m → ∀ i, X i) (x : ∀ i, X i) (S : Finset I) :
    localConValInterv f (empProbVec D) x S = empLocalConValInterv f D x S := by
  rw [localConValInterv_apply, empLocalConValInterv_apply]
  exact sum_filter_empProbVec hm D (fun z ↦ f (splice S z x) ≠ f x)

/-- On a finite feature space, `globalSuffValInterv` under `empProbVec D` equals
`empGlobalSuffValInterv` for any nonempty dataset ($m > 0$). -/
theorem globalSuffValInterv_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y)
    (D : Fin m → ∀ i, X i) (S : Finset I) :
    globalSuffValInterv f (empProbVec D) S = empGlobalSuffValInterv f D S := by
  rw [globalSuffValInterv_apply, empGlobalSuffValInterv_apply]
  simp_rw [localSuffValInterv_empProbVec hm f D _ S]
  exact sum_empProbVec_mul hm D (fun x ↦ empLocalSuffValInterv f D x S)

/-- On a finite feature space, `globalConValInterv` under `empProbVec D` equals
`empGlobalConValInterv` for any nonempty dataset ($m > 0$). -/
theorem globalConValInterv_empProbVec {m : ℕ} (hm : 0 < m) (f : (∀ i, X i) → Y)
    (D : Fin m → ∀ i, X i) (S : Finset I) :
    globalConValInterv f (empProbVec D) S = empGlobalConValInterv f D S := by
  rw [globalConValInterv_apply, empGlobalConValInterv_apply]
  simp_rw [localConValInterv_empProbVec hm f D _ S]
  exact sum_empProbVec_mul hm D (fun x ↦ empLocalConValInterv f D x S)

end EmpBridges

end EmpiricalValueFunctions

/-! ### 6. Concrete non-vacuity witness -/

section ConcreteWitness

private def boolAnd (x : Fin 2 → Bool) : Bool := x 0 && x 1

private lemma boolAnd_cylProb_singleton_zero (x : Fin 2 → Bool) :
    cylProb (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) {0} x = 1 / 2 := by
  rw [unifProbVec_eq_prodProbVec,
    cylProb_prodProbVec (fun _ ↦ QueryComplexity.isProbVec_unif) {0} x]
  norm_num

private lemma boolAnd_localSuffVal_eval (x : Fin 2 → Bool) :
    localSuffVal boolAnd (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) x {0} =
      if x 0 then 1 / 2 else 1 := by
  have hcard : ∀ y : Fin 2 → Bool,
      (Finset.univ.filter fun z : Fin 2 → Bool ↦
        AgreesOn {0} z y ∧ boolAnd z = boolAnd y).card = if y 0 then 1 else 2 := by decide
  rw [localSuffVal_apply, condClassProb_apply, boolAnd_cylProb_singleton_zero, classCylProb_apply]
  simp_rw [unifProbVec_apply, Finset.sum_const, nsmul_eq_mul, hcard x, Fintype.card_pi]
  cases x 0 <;> norm_num

/-- Non-vacuity witness: for the two-variable Boolean conjunction under the uniform distribution,
fixing feature $0$ at the all-true input gives local sufficient value $1/2$. -/
theorem boolAnd_localSuffVal :
    localSuffVal (fun x : Fin 2 → Bool ↦ x 0 && x 1)
      (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) (fun _ ↦ true) {0} = 1 / 2 := by
  change localSuffVal boolAnd (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) (fun _ ↦ true) {0} = 1 / 2
  simpa using boolAnd_localSuffVal_eval (fun _ ↦ true)

/-- Non-vacuity witness: for the two-variable Boolean conjunction under the uniform distribution,
the global sufficient value of feature $0$ equals $3/4$. -/
theorem boolAnd_globalSuffVal :
    globalSuffVal (fun x : Fin 2 → Bool ↦ x 0 && x 1)
      (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) {0} = 3 / 4 := by
  change globalSuffVal boolAnd (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) {0} = 3 / 4
  rw [globalSuffVal_apply]
  simp_rw [boolAnd_localSuffVal_eval, unifProbVec_apply, ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by simp [Fintype.card_pi]
  have hsum : (∑ x : Fin 2 → Bool, if x 0 = true then (1 / 2 : ℝ) else 1) = 3 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin 2 → Bool ↦ x 0 = true)]
    have hT : (∑ x : Fin 2 → Bool with x 0 = true, if x 0 = true then (1 / 2 : ℝ) else 1) =
        ((Finset.univ.filter fun x : Fin 2 → Bool ↦ x 0 = true).card : ℝ) * (1 / 2) := by
      rw [Finset.sum_congr (g := fun _ ↦ (1 / 2 : ℝ)) rfl
        fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
    have hF : (∑ x : Fin 2 → Bool with ¬ x 0 = true, if x 0 = true then (1 / 2 : ℝ) else 1) =
        ((Finset.univ.filter fun x : Fin 2 → Bool ↦ ¬ x 0 = true).card : ℝ) * 1 := by
      rw [Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl
        fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
    have hcT : (Finset.univ.filter fun x : Fin 2 → Bool ↦ x 0 = true).card = 2 := by decide
    have hcF : (Finset.univ.filter fun x : Fin 2 → Bool ↦ ¬ x 0 = true).card = 2 := by decide
    rw [hT, hF, hcT, hcF]; norm_num
  rw [hcard, hsum]; norm_num

/-- Non-vacuity witness: for the two-variable Boolean conjunction under the uniform distribution,
the global contrastive value of feature $1$ equals $1/4$. -/
theorem boolAnd_globalConVal :
    globalConVal (fun x : Fin 2 → Bool ↦ x 0 && x 1)
      (unifProbVec (X := fun _ : Fin 2 ↦ Bool)) {1} = 1 / 4 := by
  have hcompl : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [globalConVal_eq_one_sub_globalSuffVal_compl _ isProbVec_unifProbVec {1}, hcompl,
    boolAnd_globalSuffVal]
  norm_num

end ConcreteWitness

end PaperLib.FormalExplainability
