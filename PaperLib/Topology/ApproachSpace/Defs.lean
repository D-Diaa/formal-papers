module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Approach Spaces, Contractions, Lowen's Space `ℙ`, and Topological Embedding `ω`

This module introduces Lowen's axiomatic distance-based notion of an approach space
(`Topology.ApproachSpace`), contraction maps between approach spaces
(`ApproachSpace.IsContraction`), the canonical non-symmetric Sierpiński-type approach space `ℙ` on
$[0, \infty]$ (`ApproachSpace.sierpinski`), the induced subspace approach structure
(`ApproachSpace.subspace`), and the full and faithful embedding of topological spaces into
approach spaces (`ApproachSpace.omega`).

## Main declarations

- `Topology.ApproachSpace`: axiomatic approach space structure on a type $X$ via point-to-set
  distances $\delta : X \times \mathcal{P}(X) \to [0, \infty]$.
- `ApproachSpace.appDist_mono`, `ApproachSpace.appDist_eq_zero_of_mem`,
  `ApproachSpace.appDist_biUnion_finset`: monotonicity, membership vanishing, and finite-union
  calculus for `Topology.ApproachSpace.appDist`.
- `ApproachSpace.IsContraction`: contraction maps between approach spaces, closed under identity
  and composition, with `IsContraction[d₁, d₂]` notation.
- `ApproachSpace.sierpinski`: Lowen's approach space $\mathbb{P}$ on $\mathbb{R}_{\ge 0}^\infty$
  defined by $\delta_{\mathbb{P}}(x, A) = x - \sup A$ for nonempty $A$ and $\infty$ for
  $A = \varnothing$.
- `ApproachSpace.subspace`, `ApproachSpace.isContraction_subtype_val`: subspace approach structure
  on $A \subseteq X$ and contraction property of `Subtype.val`.
- `ApproachSpace.omega`, `ApproachSpace.isContraction_omega_iff_continuous`: topologically generated
  approach space $\omega(X)$ and equivalence between contractions $\omega(X) \to \omega(Y)$ and
  continuous maps $X \to Y$.
- `ApproachSpace.sierpinski_appDist_two_singleton_one`, `ApproachSpace.omega_appDist_real_Ioi`,
  `ApproachSpace.not_isContraction_sierpinski_example`: concrete evaluation, topological closure,
  and non-contraction separation witnesses.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Topology

universe u

/-- An *approach space* (in the sense of Lowen) is a type $X$ equipped with a point-to-set distance
$\delta : X \times \mathcal{P}(X) \to [0, \infty]$ satisfying:
1. $\delta(x, \{x\}) = 0$,
2. $\delta(x, \varnothing) = \infty$,
3. $\delta(x, A \cup B) = \min(\delta(x, A), \delta(x, B))$,
4. $\delta(x, A) \le \sup_{b \in B} \delta(b, A) + \delta(x, B)$. -/
@[ext]
class ApproachSpace (X : Type u) where
  /-- The point-to-set distance $\delta(x, A) \in [0, \infty]$. -/
  appDist : X → Set X → ℝ≥0∞
  /-- Self-distance to a singleton vanishes: $\delta(x, \{x\}) = 0$. -/
  appDist_singleton : ∀ x : X, appDist x {x} = 0
  /-- Distance to the empty set is $\infty$. -/
  appDist_empty : ∀ x : X, appDist x ∅ = ⊤
  /-- Distance to a binary union is the minimum of the distances. -/
  appDist_union : ∀ (x : X) (A B : Set X), appDist x (A ∪ B) = min (appDist x A) (appDist x B)
  /-- Approach-space triangle inequality:
  $\delta(x, A) \le \sup_{b \in B} \delta(b, A) + \delta(x, B)$. -/
  appDist_triangle : ∀ (x : X) (A B : Set X),
    appDist x A ≤ (⨆ b ∈ B, appDist b A) + appDist x B

attribute [simp] ApproachSpace.appDist_singleton ApproachSpace.appDist_empty
  ApproachSpace.appDist_union

namespace ApproachSpace

/-- Pointwise extensionality characterization of `Topology.ApproachSpace` structures on `X`. -/
lemma ext_iff_appDist {X : Type*} {d₁ d₂ : ApproachSpace X} :
    d₁ = d₂ ↔ ∀ (x : X) (A : Set X), d₁.appDist x A = d₂.appDist x A := by
  constructor
  · rintro rfl _ _
    rfl
  · intro h
    ext x A
    exact h x A

section AppDistAPI

variable {X : Type*} [ApproachSpace X]

/-- Set-antitonicity of `Topology.ApproachSpace.appDist`: if $A \subseteq B$, then
$\delta(x, B) \le \delta(x, A)$. -/
@[gcongr]
lemma appDist_mono {x : X} {A B : Set X} (h : A ⊆ B) : appDist x B ≤ appDist x A := by
  rw [← Set.union_eq_self_of_subset_left h, appDist_union]
  exact min_le_left _ _

/-- If $x \in A$, then $\delta(x, A) = 0$. -/
lemma appDist_eq_zero_of_mem {x : X} {A : Set X} (hx : x ∈ A) : appDist x A = 0 :=
  le_antisymm ((appDist_mono (Set.singleton_subset_iff.mpr hx)).trans_eq (appDist_singleton x))
    zero_le

/-- Distance to a set $A$ is bounded above by the distance to any singleton $\{y\}$ with
$y \in A$. -/
lemma appDist_le_of_mem {x y : X} {A : Set X} (hy : y ∈ A) : appDist x A ≤ appDist x {y} :=
  appDist_mono (Set.singleton_subset_iff.mpr hy)

/-- Distance to a set $A$ is bounded above by the infimum of distances to its singleton
subsets. -/
lemma appDist_le_iInf_singleton (x : X) (A : Set X) :
    appDist x A ≤ ⨅ y ∈ A, appDist x {y} :=
  le_iInf₂ fun _ hy ↦ appDist_le_of_mem hy

/-- Distance to the whole space vanishes at every point. -/
@[simp]
lemma appDist_univ (x : X) : appDist x Set.univ = 0 :=
  appDist_eq_zero_of_mem (Set.mem_univ x)

/-- Distance from $x$ to a set containing $x$ via `insert` vanishes. -/
@[simp]
lemma appDist_insert_self (x : X) (A : Set X) : appDist x (insert x A) = 0 :=
  appDist_eq_zero_of_mem (Set.mem_insert x A)

/-- Distance to `insert y A` is the minimum of `appDist x {y}` and `appDist x A`. -/
lemma appDist_insert (x y : X) (A : Set X) :
    appDist x (insert y A) = min (appDist x {y}) (appDist x A) := by
  rw [Set.insert_eq, appDist_union]

/-- Pointwise triangle inequality: $\delta(x, A) \le \delta(b, A) + \delta(x, \{b\})$. -/
lemma appDist_triangle_singleton (x b : X) (A : Set X) :
    appDist x A ≤ appDist b A + appDist x {b} := by
  simpa using appDist_triangle x A {b}

/-- Singleton triangle inequality: $\delta(x, \{z\}) \le \delta(y, \{z\}) + \delta(x, \{y\})$. -/
lemma appDist_singleton_triangle (x y z : X) :
    appDist x {z} ≤ appDist y {z} + appDist x {y} :=
  appDist_triangle_singleton x y {z}

/-- If every $b \in B$ satisfies $\delta(b, A) \le c$, then $\delta(x, A) \le c + \delta(x, B)$. -/
lemma appDist_le_add_of_forall_mem {x : X} {A B : Set X} {c : ℝ≥0∞}
    (hc : ∀ b ∈ B, appDist b A ≤ c) :
    appDist x A ≤ c + appDist x B := by
  refine (appDist_triangle x A B).trans ?_
  gcongr
  exact iSup₂_le hc

/-- Distance to a finite indexed union indexed by a `Finset` equals the infimum of the distances
to the pieces. -/
lemma appDist_biUnion_finset {ι : Type*} (x : X) (s : Finset ι) (F : ι → Set X) :
    appDist x (⋃ i ∈ s, F i) = ⨅ i ∈ s, appDist x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.iInf_insert, appDist_union, ih]

/-- `Finset.inf` formulation of `ApproachSpace.appDist_biUnion_finset`. -/
lemma appDist_biUnion_finset_eq_inf {ι : Type*} (x : X) (s : Finset ι) (F : ι → Set X) :
    appDist x (⋃ i ∈ s, F i) = s.inf fun i ↦ appDist x (F i) := by
  rw [appDist_biUnion_finset, Finset.inf_eq_iInf]

/-- Distance to a finite union indexed by a `Finite` type equals the infimum of the distances. -/
lemma appDist_iUnion_of_finite {ι : Type*} [Finite ι] (x : X) (F : ι → Set X) :
    appDist x (⋃ i, F i) = ⨅ i, appDist x (F i) := by
  cases nonempty_fintype ι
  simpa using appDist_biUnion_finset x Finset.univ F

/-- Distance to a union indexed by a finite set equals the infimum of the distances. -/
lemma appDist_biUnion_finite {ι : Type*} (x : X) {I : Set ι} (hI : I.Finite) (F : ι → Set X) :
    appDist x (⋃ i ∈ I, F i) = ⨅ i ∈ I, appDist x (F i) := by
  simpa only [Set.Finite.mem_toFinset] using appDist_biUnion_finset x hI.toFinset F

/-- Distance to a finite `sUnion` equals the infimum of the distances to its members. -/
lemma appDist_sUnion_finite (x : X) {S : Set (Set X)} (hS : S.Finite) :
    appDist x (⋃₀ S) = ⨅ A ∈ S, appDist x A := by
  rw [Set.sUnion_eq_biUnion]
  exact appDist_biUnion_finite x hS id

end AppDistAPI

section Contractions

/-- A map $f : X \to Y$ between approach spaces is a *contraction* if
$\delta_Y(f(x), f(A)) \le \delta_X(x, A)$ for all $x \in X$ and $A \subseteq X$. -/
def IsContraction {X Y : Type*} [δX : ApproachSpace X] [δY : ApproachSpace Y]
    (f : X → Y) : Prop :=
  ∀ (x : X) (A : Set X), δY.appDist (f x) (f '' A) ≤ δX.appDist x A

/-- Scoped notation `IsContraction[d₁, d₂] f` for `ApproachSpace.IsContraction` with explicit
approach space structures `d₁` and `d₂`. -/
scoped notation "IsContraction[" d₁ ", " d₂ "]" => @ApproachSpace.IsContraction _ _ d₁ d₂

/-- Definitional unfolding of `ApproachSpace.IsContraction`. -/
lemma isContraction_def {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    (f : X → Y) :
    IsContraction[δX, δY] f =
      ∀ (x : X) (A : Set X), δY.appDist (f x) (f '' A) ≤ δX.appDist x A :=
  rfl

/-- Unfolding characterization of `ApproachSpace.IsContraction`. -/
@[grind =]
lemma isContraction_iff {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    {f : X → Y} :
    IsContraction[δX, δY] f ↔
      ∀ (x : X) (A : Set X), δY.appDist (f x) (f '' A) ≤ δX.appDist x A :=
  Iff.rfl

/-- Contraction image inequality: if $f$ is a contraction, then
$\delta_Y(f(x), f(A)) \le \delta_X(x, A)$. -/
lemma IsContraction.appDist_image_le {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    {f : X → Y} (hf : IsContraction[δX, δY] f) (x : X) (A : Set X) :
    δY.appDist (f x) (f '' A) ≤ δX.appDist x A :=
  hf x A

/-- Preimage inequality for contractions: if $f$ is a contraction, then
$\delta_Y(f(x), B) \le \delta_X(x, f^{-1}(B))$. -/
lemma IsContraction.appDist_le_preimage {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    {f : X → Y} (hf : IsContraction[δX, δY] f) (x : X) (B : Set Y) :
    δY.appDist (f x) B ≤ δX.appDist x (f ⁻¹' B) :=
  (@appDist_mono Y δY (f x) (f '' (f ⁻¹' B)) B
    (Set.image_preimage_subset f B)).trans (hf x (f ⁻¹' B))

/-- Preimage characterization of contractions: $f$ is a contraction if and only if
$\delta_Y(f(x), B) \le \delta_X(x, f^{-1}(B))$ for all $x \in X$ and $B \subseteq Y$. -/
lemma isContraction_iff_preimage {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    {f : X → Y} :
    IsContraction[δX, δY] f ↔
      ∀ (x : X) (B : Set Y), δY.appDist (f x) B ≤ δX.appDist x (f ⁻¹' B) := by
  constructor
  · exact fun hf ↦ hf.appDist_le_preimage
  · intro hf x A
    exact (hf x (f '' A)).trans
      (@appDist_mono X δX x A (f ⁻¹' (f '' A)) (Set.subset_preimage_image f A))

/-- The identity map on any approach space is a contraction. -/
lemma IsContraction.id {X : Type*} {δ : ApproachSpace X} :
    IsContraction[δ, δ] (id : X → X) := by
  intro x A
  simp

/-- The composition of two contractions between approach spaces is a contraction. -/
lemma IsContraction.comp {X Y Z : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    {δZ : ApproachSpace Z} {g : Y → Z} {f : X → Y}
    (hg : IsContraction[δY, δZ] g) (hf : IsContraction[δX, δY] f) :
    IsContraction[δX, δZ] (g ∘ f) := by
  intro x A
  rw [Function.comp_apply, Set.image_comp]
  exact (hg (f x) (f '' A)).trans (hf x A)

/-- Every constant map between approach spaces is a contraction. -/
lemma isContraction_const {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y} (y : Y) :
    IsContraction[δX, δY] (fun _ : X ↦ y) := by
  intro x A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [Set.Nonempty.image_const hA, δY.appDist_singleton]
    exact zero_le

/-- Every map from a subsingleton approach space is a contraction. -/
lemma isContraction_of_subsingleton {X Y : Type*} {δX : ApproachSpace X} {δY : ApproachSpace Y}
    [Subsingleton X] (f : X → Y) :
    IsContraction[δX, δY] f := by
  intro x A
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · obtain rfl : a = x := Subsingleton.elim a x
    rw [@appDist_eq_zero_of_mem X δX a A ha,
      @appDist_eq_zero_of_mem Y δY (f a) (f '' A) (Set.mem_image_of_mem f ha)]

end Contractions

section Sierpinski

/-- Lowen's Sierpiński-type approach space $\mathbb{P}$ on $\mathbb{R}_{\ge 0}^\infty$:
$\delta_{\mathbb{P}}(x, A) = x - \sup A$ when $A \neq \varnothing$, and $\infty$ when
$A = \varnothing$. -/
@[instance_reducible]
noncomputable def sierpinski : ApproachSpace ℝ≥0∞ where
  appDist x A := @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _) (x - sSup A) ⊤
  appDist_singleton x := by
    rw [ite_eq_left (Set.singleton_nonempty x), sSup_singleton, tsub_self]
  appDist_empty x := ite_eq_right Set.not_nonempty_empty
  appDist_union x A B := by
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · have hAB : (A ∪ B).Nonempty := hA.inl
      rw [ite_eq_left hAB, ite_eq_left hA, ite_eq_left hB, sSup_union]
      rcases le_total (sSup A) (sSup B) with h | h
      · rw [sup_eq_right.mpr h, min_eq_right (tsub_le_tsub_left h x)]
      · rw [sup_eq_left.mpr h, min_eq_left (tsub_le_tsub_left h x)]
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      subst hB
      rw [Set.union_empty, ite_eq_left hA, ite_eq_right Set.not_nonempty_empty, min_top_right]
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      subst hA
      rw [Set.empty_union, ite_eq_left hB, ite_eq_right Set.not_nonempty_empty, min_top_left]
    · rw [Set.not_nonempty_iff_eq_empty] at hA hB
      subst hA hB
      rw [Set.empty_union, ite_eq_right Set.not_nonempty_empty, min_self]
  appDist_triangle x A B := by
    by_cases hB : B.Nonempty
    · by_cases hA : A.Nonempty
      · rw [ite_eq_left hA, ite_eq_left hB]
        have hsup : sSup B - sSup A ≤
            ⨆ b ∈ B, @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _) (b - sSup A) ⊤ := by
          rw [tsub_le_iff_right]
          refine sSup_le fun b hb ↦ ?_
          calc
            b ≤ (b - sSup A) + sSup A := le_tsub_add
            _ ≤ (⨆ b ∈ B, @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _)
                (b - sSup A) ⊤) + sSup A := by
              gcongr
              refine le_iSup_of_le b (le_iSup_of_le hb ?_)
              rw [ite_eq_left hA]
        have htri : x - sSup A ≤ (sSup B - sSup A) + (x - sSup B) := by
          rw [tsub_le_iff_right]
          calc
            x ≤ (x - sSup B) + sSup B := le_tsub_add
            _ ≤ (x - sSup B) + ((sSup B - sSup A) + sSup A) := add_le_add_right le_tsub_add _
            _ = (sSup B - sSup A) + (x - sSup B) + sSup A := by ac_rfl
        exact htri.trans (by gcongr)
      · rw [Set.not_nonempty_iff_eq_empty] at hA
        subst hA
        obtain ⟨b₀, hb₀⟩ := hB
        have htop :
            (⊤ : ℝ≥0∞) ≤
              ⨆ b ∈ B, @ite ℝ≥0∞ (∅ : Set ℝ≥0∞).Nonempty (Classical.propDecidable _)
                (b - sSup ∅) ⊤ := by
          refine le_iSup_of_le b₀ (le_iSup_of_le hb₀ ?_)
          rw [ite_eq_right Set.not_nonempty_empty]
        have htop' :
            (⨆ b ∈ B, @ite ℝ≥0∞ (∅ : Set ℝ≥0∞).Nonempty (Classical.propDecidable _)
              (b - sSup ∅) ⊤) = ⊤ := top_le_iff.mp htop
        rw [ite_eq_right Set.not_nonempty_empty, htop', top_add]
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      subst hB
      rw [ite_eq_right Set.not_nonempty_empty, add_top]
      exact le_top

/-- Definitional unfolding of `ApproachSpace.sierpinski`'s distance function. -/
lemma sierpinski_appDist_def (x : ℝ≥0∞) (A : Set ℝ≥0∞) :
    sierpinski.appDist x A = @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _) (x - sSup A) ⊤ :=
  rfl

/-- Evaluation of `ApproachSpace.sierpinski` on a nonempty subset of $\mathbb{R}_{\ge 0}^\infty$. -/
@[simp]
lemma sierpinski_appDist_of_nonempty (x : ℝ≥0∞) {A : Set ℝ≥0∞} (hA : A.Nonempty) :
    sierpinski.appDist x A = x - sSup A :=
  ite_eq_left hA

/- `@[simp]` is omitted on `sierpinski_appDist_empty` because `ApproachSpace.appDist_empty`
already simplifies `sierpinski.appDist x ∅` to `⊤` (`simpNF`). -/
/-- Evaluation of `ApproachSpace.sierpinski` on the empty set. -/
lemma sierpinski_appDist_empty (x : ℝ≥0∞) :
    sierpinski.appDist x ∅ = ⊤ :=
  ite_eq_right Set.not_nonempty_empty

/-- Evaluation of `ApproachSpace.sierpinski` on a singleton $\{y\}$. -/
lemma sierpinski_appDist_singleton (x y : ℝ≥0∞) :
    sierpinski.appDist x {y} = x - y := by
  rw [sierpinski_appDist_of_nonempty x (Set.singleton_nonempty y), sSup_singleton]

/-- Upper bound characterization for `ApproachSpace.sierpinski` on nonempty sets. -/
lemma sierpinski_appDist_le_iff {x r : ℝ≥0∞} {A : Set ℝ≥0∞} (hA : A.Nonempty) :
    sierpinski.appDist x A ≤ r ↔ x ≤ r + sSup A := by
  rw [sierpinski_appDist_of_nonempty x hA, tsub_le_iff_right]

/-- Zero-distance characterization for `ApproachSpace.sierpinski` on nonempty sets. -/
lemma sierpinski_appDist_eq_zero_iff {x : ℝ≥0∞} {A : Set ℝ≥0∞} (hA : A.Nonempty) :
    sierpinski.appDist x A = 0 ↔ x ≤ sSup A := by
  rw [sierpinski_appDist_of_nonempty x hA, tsub_eq_zero_iff_le]

/-- When $\sup A = \infty$ for a nonempty set $A \subseteq \mathbb{R}_{\ge 0}^\infty$, the
distance in `ApproachSpace.sierpinski` vanishes at every $x$. -/
lemma sierpinski_appDist_of_sSup_eq_top (x : ℝ≥0∞) {A : Set ℝ≥0∞} (hA : A.Nonempty)
    (hs : sSup A = ⊤) :
    sierpinski.appDist x A = 0 := by
  rw [sierpinski_appDist_of_nonempty x hA, hs]
  exact tsub_eq_zero_of_le le_top

/-- Characterization of contractions into `ApproachSpace.sierpinski`:
a map $f : X \to \mathbb{R}_{\ge 0}^\infty$ is a contraction into $\mathbb{P}$ if and only if
$f(x) \le \delta(x, A) + \sup_{a \in A} f(a)$ for all $x \in X$ and nonempty $A \subseteq X$. -/
lemma isContraction_sierpinski_iff {X : Type*} {δ : ApproachSpace X} {f : X → ℝ≥0∞} :
    IsContraction[δ, sierpinski] f ↔
      ∀ (x : X) (A : Set X), A.Nonempty → f x ≤ δ.appDist x A + sSup (f '' A) := by
  rw [isContraction_iff]
  constructor
  · intro hf x A hA
    exact (sierpinski_appDist_le_iff (hA.image f)).mp (hf x A)
  · intro hf x A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · exact (sierpinski_appDist_le_iff (hA.image f)).mpr (hf x A hA)

/-- Translation $x \mapsto x + c$ is a contraction on `ApproachSpace.sierpinski`. -/
lemma isContraction_sierpinski_add (c : ℝ≥0∞) :
    IsContraction[sierpinski, sierpinski] (fun x : ℝ≥0∞ ↦ x + c) := by
  rw [isContraction_sierpinski_iff]
  intro x A hA
  rw [sierpinski_appDist_of_nonempty x hA]
  calc
    x + c ≤ ((x - sSup A) + sSup A) + c := add_le_add_left le_tsub_add c
    _ = (x - sSup A) + (sSup A + c) := add_assoc _ _ _
    _ = (x - sSup A) + ⨆ a ∈ A, a + c := by rw [ENNReal.sSup_add hA]
    _ = (x - sSup A) + sSup ((fun a ↦ a + c) '' A) := by rw [sSup_image]

/-- Truncated subtraction $x \mapsto x - c$ is a contraction on `ApproachSpace.sierpinski`. -/
lemma isContraction_sierpinski_sub (c : ℝ≥0∞) :
    IsContraction[sierpinski, sierpinski] (fun x : ℝ≥0∞ ↦ x - c) := by
  rw [isContraction_sierpinski_iff]
  intro x A hA
  rw [sierpinski_appDist_of_nonempty x hA]
  have hsup : sSup A ≤ sSup ((fun a ↦ a - c) '' A) + c := by
    refine sSup_le fun a ha ↦ ?_
    exact le_tsub_add.trans
      (add_le_add_left (le_sSup (Set.mem_image_of_mem (fun a ↦ a - c) ha)) c)
  rw [tsub_le_iff_right]
  calc
    x ≤ (x - sSup A) + sSup A := le_tsub_add
    _ ≤ (x - sSup A) + (sSup ((fun a ↦ a - c) '' A) + c) := add_le_add_right hsup _
    _ = (x - sSup A) + sSup ((fun a ↦ a - c) '' A) + c := (add_assoc _ _ _).symm

end Sierpinski

section Subspace

/-- Subspace approach structure on a subset $A \subseteq X$, given by
$\delta_A(x, B) = \delta(x, \iota(B))$ along the subtype coercion $\iota : A \to X$. -/
@[instance_reducible]
def subspace {X : Type*} (δ : ApproachSpace X) (A : Set X) : ApproachSpace A where
  appDist x B := δ.appDist x.1 (Subtype.val '' B)
  appDist_singleton x := by
    rw [Set.image_singleton, δ.appDist_singleton]
  appDist_empty x := by
    rw [Set.image_empty, δ.appDist_empty]
  appDist_union x B₁ B₂ := by
    rw [Set.image_union, δ.appDist_union]
  appDist_triangle x B₁ B₂ := by
    have hsup :
        (⨆ y ∈ Subtype.val '' B₂, δ.appDist y (Subtype.val '' B₁)) ≤
          ⨆ b ∈ B₂, δ.appDist b.1 (Subtype.val '' B₁) :=
      iSup₂_le fun y ⟨b, hb, hby⟩ ↦ by subst hby; exact le_iSup_of_le b (le_iSup_of_le hb le_rfl)
    exact (δ.appDist_triangle x.1 (Subtype.val '' B₁) (Subtype.val '' B₂)).trans (by gcongr)

/-- Evaluation of the distance in `ApproachSpace.subspace`. -/
@[simp]
lemma subspace_appDist {X : Type*} (δ : ApproachSpace X) (A : Set X) (x : A) (B : Set A) :
    (subspace δ A).appDist x B = δ.appDist x.1 (Subtype.val '' B) :=
  rfl

/-- The subtype inclusion `Subtype.val : A → X` is a contraction from `subspace δ A` to `δ`. -/
lemma isContraction_subtype_val {X : Type*} (δ : ApproachSpace X) (A : Set X) :
    IsContraction[subspace δ A, δ] (Subtype.val : A → X) := by
  intro x B
  simp

/-- Universal property of `ApproachSpace.subspace`: a map into $A$ is a contraction into
`subspace δ A` if and only if its composition with `Subtype.val` is a contraction into `δ`. -/
lemma isContraction_subspace_iff {X Y : Type*} {δY : ApproachSpace Y} {δX : ApproachSpace X}
    {A : Set X} {f : Y → A} :
    IsContraction[δY, subspace δX A] f ↔ IsContraction[δY, δX] (Subtype.val ∘ f) := by
  simp only [isContraction_iff, subspace_appDist, Function.comp_apply, Set.image_image]

end Subspace

section Omega

/-- Topologically generated approach space $\omega(X)$ associated to a topological space $X$:
$\delta_{\omega(X)}(x, A) = 0$ if $x \in \overline{A}$ and $\infty$ otherwise. -/
@[instance_reducible]
noncomputable def omega (X : Type*) [TopologicalSpace X] : ApproachSpace X where
  appDist x A := @ite ℝ≥0∞ (x ∈ closure A) (Classical.propDecidable _) 0 ⊤
  appDist_singleton x := ite_eq_left (subset_closure (Set.mem_singleton x))
  appDist_empty x := by
    rw [closure_empty]
    exact ite_eq_right (Set.notMem_empty x)
  appDist_union x A B := by
    rw [closure_union]
    by_cases hxA : x ∈ closure A <;> by_cases hxB : x ∈ closure B
    · rw [ite_eq_left (Set.mem_union_left _ hxA),
        ite_eq_left hxA, ite_eq_left hxB, min_self]
    · rw [ite_eq_left (Set.mem_union_left _ hxA),
        ite_eq_left hxA, ite_eq_right hxB, min_top_right]
    · rw [ite_eq_left (Set.mem_union_right _ hxB),
        ite_eq_right hxA, ite_eq_left hxB, min_top_left]
    · have hxAB : x ∉ closure A ∪ closure B := by
        rintro (h | h)
        · exact hxA h
        · exact hxB h
      rw [ite_eq_right hxAB, ite_eq_right hxA, ite_eq_right hxB, min_self]
  appDist_triangle x A B := by
    by_cases hxA : x ∈ closure A
    · rw [ite_eq_left hxA]
      exact zero_le
    · rw [ite_eq_right hxA]
      by_cases hxB : x ∈ closure B
      · have hnot : ¬ B ⊆ closure A := by
          intro hsub
          exact hxA ((closure_minimal hsub isClosed_closure) hxB)
        rw [Set.not_subset] at hnot
        obtain ⟨b, hbB, hbA⟩ := hnot
        have htop :
            (⊤ : ℝ≥0∞) ≤
              ⨆ b ∈ B, @ite ℝ≥0∞ (b ∈ closure A) (Classical.propDecidable _) 0 ⊤ := by
          refine le_iSup_of_le b (le_iSup_of_le hbB ?_)
          rw [ite_eq_right hbA]
        have htop' :
            (⨆ b ∈ B, @ite ℝ≥0∞ (b ∈ closure A) (Classical.propDecidable _) 0 ⊤) = ⊤ :=
          top_le_iff.mp htop
        rw [htop', top_add]
      · rw [ite_eq_right hxB, add_top]

/-- Definitional unfolding of `ApproachSpace.omega`'s distance function. -/
lemma omega_appDist_def {X : Type*} [TopologicalSpace X] (x : X) (A : Set X) :
    (omega X).appDist x A = @ite ℝ≥0∞ (x ∈ closure A) (Classical.propDecidable _) 0 ⊤ :=
  rfl

/-- Evaluation of `ApproachSpace.omega` when $x \in \overline{A}$. -/
@[simp]
lemma omega_appDist_of_mem {X : Type*} [TopologicalSpace X] {x : X} {A : Set X}
    (hx : x ∈ closure A) :
    (omega X).appDist x A = 0 :=
  ite_eq_left hx

/-- Evaluation of `ApproachSpace.omega` when $x \notin \overline{A}$. -/
@[simp]
lemma omega_appDist_of_notMem {X : Type*} [TopologicalSpace X] {x : X} {A : Set X}
    (hx : x ∉ closure A) :
    (omega X).appDist x A = ⊤ :=
  ite_eq_right hx

/-- In $\omega(X)$, $\delta(x, A) = 0$ if and only if $x \in \overline{A}$. -/
@[simp]
lemma omega_appDist_eq_zero_iff {X : Type*} [TopologicalSpace X] {x : X} {A : Set X} :
    (omega X).appDist x A = 0 ↔ x ∈ closure A := by
  by_cases hx : x ∈ closure A
  · simp [hx]
  · simp [hx]

/-- In $\omega(X)$, $\delta(x, A) = \infty$ if and only if $x \notin \overline{A}$. -/
@[simp]
lemma omega_appDist_eq_top_iff {X : Type*} [TopologicalSpace X] {x : X} {A : Set X} :
    (omega X).appDist x A = ⊤ ↔ x ∉ closure A := by
  by_cases hx : x ∈ closure A
  · simp [hx]
  · simp [hx]

/-- A map $f : X \to Y$ between topological spaces is a contraction $\omega(X) \to \omega(Y)$ if
and only if $f$ is continuous. -/
theorem isContraction_omega_iff_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsContraction[omega X, omega Y] f ↔ Continuous f := by
  rw [continuous_iff_image_closure_subset_closure_image, isContraction_iff]
  constructor
  · intro hf A y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hle := hf x A
    rw [omega_appDist_of_mem hx, le_zero_iff, omega_appDist_eq_zero_iff] at hle
    exact hle
  · intro hf x A
    by_cases hx : x ∈ closure A
    · rw [omega_appDist_of_mem hx, omega_appDist_of_mem (hf A (Set.mem_image_of_mem f hx))]
    · rw [omega_appDist_of_notMem hx]
      exact le_top

end Omega

section Witnesses

/-- Concrete evaluation witness on `ApproachSpace.sierpinski`:
$\delta_{\mathbb{P}}(2, \{1\}) = 1$. -/
theorem sierpinski_appDist_two_singleton_one : sierpinski.appDist 2 {1} = 1 := by
  rw [sierpinski_appDist_singleton]
  exact ENNReal.sub_eq_of_eq_add (by simp) (by norm_num)

/-- Asymmetry witness on `ApproachSpace.sierpinski`: $\delta_{\mathbb{P}}(1, \{2\}) = 0$. -/
theorem sierpinski_appDist_one_singleton_two : sierpinski.appDist 1 {2} = 0 := by
  rw [sierpinski_appDist_singleton]
  exact tsub_eq_zero_of_le (by norm_num)

/-- Infinite-supremum witness on `ApproachSpace.sierpinski`:
$\delta_{\mathbb{P}}(x, [0, \infty)) = 0$ for every $x \in \mathbb{R}_{\ge 0}^\infty$. -/
theorem sierpinski_appDist_Iio_top (x : ℝ≥0∞) :
    sierpinski.appDist x (Set.Iio (⊤ : ℝ≥0∞)) = 0 := by
  refine sierpinski_appDist_of_sSup_eq_top x ⟨0, ENNReal.zero_lt_top⟩ ?_
  refine le_antisymm le_top (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  exact hcd.trans_le (le_sSup hd)

/-- Topological closure witness on $\omega(\mathbb{R})$:
$\delta_{\omega(\mathbb{R})}(0, (0, \infty)) = 0$ even though $0 \notin (0, \infty)$. -/
theorem omega_appDist_real_Ioi :
    (omega ℝ).appDist (0 : ℝ) (Set.Ioi (0 : ℝ)) = 0 := by
  refine omega_appDist_of_mem ?_
  rw [closure_Ioi]
  exact Set.mem_Ici.mpr le_rfl

/-- Non-membership closure witness on $\omega(\mathbb{R})$:
$\delta_{\omega(\mathbb{R})}(-1, (0, \infty)) = \infty$. -/
theorem omega_appDist_neg_one_real_Ioi :
    (omega ℝ).appDist (-1 : ℝ) (Set.Ioi (0 : ℝ)) = ⊤ := by
  refine omega_appDist_of_notMem ?_
  rw [closure_Ioi]
  norm_num

/-- Separation witness on `ApproachSpace.sierpinski`: multiplication by $2$ is not a contraction
from $\mathbb{P}$ to $\mathbb{P}$. -/
theorem not_isContraction_sierpinski_example :
    ¬ IsContraction[sierpinski, sierpinski] (fun x : ℝ≥0∞ ↦ 2 * x) := by
  intro h
  have hle := h 2 {1}
  rw [Set.image_singleton, sierpinski_appDist_two_singleton_one, sierpinski_appDist_singleton]
    at hle
  have h42 : (2 : ℝ≥0∞) * 2 - 2 * 1 = 2 :=
    ENNReal.sub_eq_of_eq_add (by simp) (by norm_num)
  rw [h42] at hle
  norm_num at hle

end Witnesses

end ApproachSpace

end Topology
