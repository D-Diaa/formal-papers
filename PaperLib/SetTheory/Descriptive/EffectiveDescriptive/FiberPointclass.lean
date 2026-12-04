module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Coanalytic
public import PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Pointclass
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Slice-Induced Fiber Pointclasses, Concrete $\Sigma$-Pointclasses, and Type-$1$ Counterexamples

This module unites the finite boldface Borel hierarchy (`PaperLib.Descriptive.IsBoldfaceSigma0`),
boldface
analytic sets (`MeasureTheory.AnalyticSet`), lightface projective sets (`IsLightfacePi11`,
`IsLightfaceSigma11`, `IsLightfaceDelta11`), and slice-induced fiber pointclasses
(`PaperLib.Descriptive.fiberPointclass`) under Moschovakis's $\Sigma$-pointclass framework
(`PaperLib.Descriptive.IsSigmaPointclass`), and proves that Moschovakis's Graph Theorem fails when
the
countable type-$0$ codomain $\mathbb{N}$ is replaced by uncountable type-$1$ sequence spaces
(`ℕ → α` for `[Nontrivial α]`, specialized to Cantor space `ℕ → Bool` and Baire space `ℕ → ℕ`).
Basic prefix cylinders $N_s$ are modeled directly via `TauCeti`'s canonical `PiNat.wordCylinder`
(`TauCeti.Topology.Instances.CantorSpace`).

## Main declarations

- `PaperLib.Descriptive.fiberPointclass`, `PaperLib.Descriptive.fiberPointclass_def`,
  `PaperLib.Descriptive.mem_fiberPointclass_iff`, and closure under `∅`, `univ`, `∩`, `∪`, countable
  `⋃`,
  existential number projection, and `Function.graph` (`graph_mem_fiberPointclass_iff`,
  `graph_id_mem_fiberPointclass_iff`, `graph_mem_fiberPointclass_of_isGammaSubstitutive`).
- `PaperLib.Descriptive.countableOrUnivPointclass`,
  `PaperLib.Descriptive.countableOrUnivPointclass_def`,
  `PaperLib.Descriptive.mem_countableOrUnivPointclass_iff`, and closure under `∅`, `univ`,
  singletons,
  `∩`, `∪`, and countable `⋃`.
- `PaperLib.Descriptive.isSigmaPointclass_boldfaceSigma0_succ`,
  `PaperLib.Descriptive.isGammaRecursive_boldfaceSigma0_succ_of_continuous`: boldface Borel
  $\boldsymbol{\Sigma}^0_{n+1}$ as a Moschovakis $\Sigma$-pointclass.
- `PaperLib.Descriptive.isSigmaPointclass_analyticSet`,
  `PaperLib.Descriptive.isGammaRecursive_analyticSet_of_measurable`: boldface analytic sets
  (`MeasureTheory.AnalyticSet`) as a $\Sigma$-pointclass on Polish spaces.
- `PaperLib.Descriptive.isSigmaPointclass_lightfacePi11`,
  `PaperLib.Descriptive.isSigmaPointclass_lightfaceSigma11`,
  `PaperLib.Descriptive.isSigmaPointclass_lightfaceDelta11`,
  `PaperLib.Descriptive.isGammaRecursive_lightfaceDelta11_of_computable`: lightface projective
  $\Sigma$-pointclasses on primcodable spaces.
- `PaperLib.Descriptive.isSigmaPointclass_fiber`,
  `PaperLib.Descriptive.isGammaRecursive_fiber_iff_graph_mem`,
  `PaperLib.Descriptive.isGammaSubstitutive_fiber_iff_graph_mem`,
  `PaperLib.Descriptive.isGammaSubstitutive_fiber_iff_isGammaRecursive`,
  `PaperLib.Descriptive.isSigmaPointclass_countableOrUniv`, and positive type-$0$ witness
  `PaperLib.Descriptive.isGammaRecursive_id_countableOrUniv_nat`.
- `PaperLib.Descriptive.not_countable_nat_fun`, `PaperLib.Descriptive.not_countable_wordCylinder`,
  `PaperLib.Descriptive.wordCylinder_eq_univ_iff`,
  `PaperLib.Descriptive.wordCylinder_ne_univ_of_length_pos`,
  `PaperLib.Descriptive.wordCylinder_mem_countableOrUnivPointclass_iff`,
  `PaperLib.Descriptive.wordCylinder_notMem_countableOrUnivPointclass`,
  `PaperLib.Descriptive.not_isGammaSubstitutive_id_fiberPointclass_countableOrUniv`,
  `PaperLib.Descriptive.not_closed_exists_proj_fiberPointclass_countableOrUniv`,
  `PaperLib.Descriptive.not_iff_graph_mem_isGammaSubstitutive_nat_fun`,
  `PaperLib.Descriptive.not_isGammaRecursive_indicator_wordCylinder`, and concrete specializations
  for
  Cantor space (`*_cantorSpace`) and Baire space (`*_baireSpace`).
-/

public section

namespace PaperLib.Descriptive

/-! ### 1. Slice-Induced Fiber Pointclasses -/

section FiberPointclass

variable {X : Type*}

/-- The slice-induced fiber pointclass $\Phi(\Gamma_1, Y)$ on $X \times Y$: a relation
$R \subseteq X \times Y$ belongs to `fiberPointclass Γ₁ Y` when every vertical slice
$\{x \in X \mid (x, y) \in R\}$ ($y \in Y$) belongs to $\Gamma_1$. -/
@[expose] def fiberPointclass (Γ₁ : Set (Set X)) (Y : Type*) : Set (Set (X × Y)) :=
  {R : Set (X × Y) | ∀ y : Y, {x : X | (x, y) ∈ R} ∈ Γ₁}

/-- Definitional unfolding of `fiberPointclass`. -/
lemma fiberPointclass_def (Γ₁ : Set (Set X)) (Y : Type*) :
    fiberPointclass Γ₁ Y = {R : Set (X × Y) | ∀ y : Y, {x : X | (x, y) ∈ R} ∈ Γ₁} :=
  rfl

/-- Membership characterization for `fiberPointclass`. -/
@[grind =]
lemma mem_fiberPointclass_iff {Γ₁ : Set (Set X)} {Y : Type*} {R : Set (X × Y)} :
    R ∈ fiberPointclass Γ₁ Y ↔ ∀ y : Y, {x : X | (x, y) ∈ R} ∈ Γ₁ :=
  Iff.rfl

/-- Monotonicity of `fiberPointclass` in the base pointclass $\Gamma_1$. -/
theorem fiberPointclass_mono {Γ₁ Γ₁' : Set (Set X)} (hsub : Γ₁ ⊆ Γ₁') (Y : Type*) :
    fiberPointclass Γ₁ Y ⊆ fiberPointclass Γ₁' Y :=
  fun _ hR y ↦ hsub (hR y)

section Closure

variable {Γ₁ : Set (Set X)} {Y : Type*}

/-- If $\emptyset \in \Gamma_1$, then $\emptyset \in \Phi(\Gamma_1, Y)$. -/
theorem empty_mem_fiberPointclass (hempty : ∅ ∈ Γ₁) :
    (∅ : Set (X × Y)) ∈ fiberPointclass Γ₁ Y :=
  fun _ ↦ by simpa only [Set.mem_empty_iff_false, Set.ofPred_false] using hempty

/-- If $X \in \Gamma_1$, then $X \times Y \in \Phi(\Gamma_1, Y)$. -/
theorem univ_mem_fiberPointclass (huniv : Set.univ ∈ Γ₁) :
    (Set.univ : Set (X × Y)) ∈ fiberPointclass Γ₁ Y :=
  fun _ ↦ by simpa only [Set.mem_univ, Set.ofPred_true] using huniv

/-- Horizontal cylinders $\{(x, y) \mid x \in A\}$ of $A \in \Gamma_1$ lie in
`fiberPointclass Γ₁ Y`. -/
theorem fst_preimage_mem_fiberPointclass {A : Set X} (hA : A ∈ Γ₁) :
    {p : X × Y | p.1 ∈ A} ∈ fiberPointclass Γ₁ Y :=
  fun _ ↦ hA

/-- If $\emptyset, X \in \Gamma_1$, then the vertical cylinder $\{(x, y) \mid y \in E\}$ of any
$E \subseteq Y$ lies in `fiberPointclass Γ₁ Y`. -/
theorem snd_preimage_mem_fiberPointclass (hempty : ∅ ∈ Γ₁) (huniv : Set.univ ∈ Γ₁) (E : Set Y) :
    {p : X × Y | p.2 ∈ E} ∈ fiberPointclass Γ₁ Y := by
  intro y
  by_cases hy : y ∈ E
  · exact (show {x : X | (x, y) ∈ {p : X × Y | p.2 ∈ E}} = Set.univ by ext x; simp [hy]).symm ▸
      huniv
  · exact (show {x : X | (x, y) ∈ {p : X × Y | p.2 ∈ E}} = ∅ by ext x; simp [hy]).symm ▸ hempty

/-- If $\Gamma_1$ is closed under binary intersection, then so is `fiberPointclass Γ₁ Y`. -/
theorem inter_mem_fiberPointclass (hinter : ∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∩ B ∈ Γ₁)
    {R S : Set (X × Y)} (hR : R ∈ fiberPointclass Γ₁ Y) (hS : S ∈ fiberPointclass Γ₁ Y) :
    R ∩ S ∈ fiberPointclass Γ₁ Y :=
  fun y ↦ hinter _ (hR y) _ (hS y)

/-- If $\Gamma_1$ is closed under binary union, then so is `fiberPointclass Γ₁ Y`. -/
theorem union_mem_fiberPointclass (hunion : ∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∪ B ∈ Γ₁)
    {R S : Set (X × Y)} (hR : R ∈ fiberPointclass Γ₁ Y) (hS : S ∈ fiberPointclass Γ₁ Y) :
    R ∪ S ∈ fiberPointclass Γ₁ Y :=
  fun y ↦ hunion _ (hR y) _ (hS y)

/-- If $\Gamma_1$ is closed under $\iota$-indexed unions, then so is `fiberPointclass Γ₁ Y`. -/
theorem iUnion_mem_fiberPointclass {ι : Sort*}
    (hiUnion : ∀ F : ι → Set X, (∀ i : ι, F i ∈ Γ₁) → (⋃ i : ι, F i) ∈ Γ₁)
    {R : ι → Set (X × Y)} (hR : ∀ i : ι, R i ∈ fiberPointclass Γ₁ Y) :
    (⋃ i : ι, R i) ∈ fiberPointclass Γ₁ Y := fun y ↦ by
  have hEq : {x : X | (x, y) ∈ ⋃ i : ι, R i} = ⋃ i : ι, {x : X | (x, y) ∈ R i} := by ext x; simp
  exact hEq ▸ hiUnion (fun i ↦ {x : X | (x, y) ∈ R i}) (fun i ↦ hR i y)

/-- If $\Gamma_1$ is closed under $\mathbb{N}$-indexed unions, then so is
`fiberPointclass Γ₁ Y`. -/
theorem iUnion_nat_mem_fiberPointclass
    (hiUnion : ∀ F : ℕ → Set X, (∀ m : ℕ, F m ∈ Γ₁) → (⋃ m : ℕ, F m) ∈ Γ₁)
    {R : ℕ → Set (X × Y)} (hR : ∀ m : ℕ, R m ∈ fiberPointclass Γ₁ Y) :
    (⋃ m : ℕ, R m) ∈ fiberPointclass Γ₁ Y :=
  iUnion_mem_fiberPointclass hiUnion hR

/-- If $\emptyset \in \Gamma_1$ and $\Gamma_1$ is closed under $\mathbb{N}$-indexed unions, then
`fiberPointclass Γ₁ Y` is closed under countable indexed unions over any `[Countable ι]`. -/
theorem iUnion_countable_mem_fiberPointclass {ι : Sort*} [Countable ι] (hempty : ∅ ∈ Γ₁)
    (hiUnion : ∀ F : ℕ → Set X, (∀ m : ℕ, F m ∈ Γ₁) → (⋃ m : ℕ, F m) ∈ Γ₁)
    {R : ι → Set (X × Y)} (hR : ∀ i : ι, R i ∈ fiberPointclass Γ₁ Y) :
    (⋃ i : ι, R i) ∈ fiberPointclass Γ₁ Y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemp : (⋃ i : ι, R i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx ↦ let ⟨i, _⟩ := Set.mem_iUnion.mp hx; hι.false i
    exact hemp.symm ▸ empty_mem_fiberPointclass hempty
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have hcomp : (⋃ i : ι, R i) = ⋃ m : ℕ, R (g m) := by
      ext p; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨g m, hm⟩⟩
      obtain ⟨m, rfl⟩ := hg i; exact ⟨m, hi⟩
    rw [hcomp]
    exact iUnion_nat_mem_fiberPointclass hiUnion fun m ↦ hR (g m)

/-- If $\Gamma_1$ is closed under $\mathbb{N}$-indexed unions, then `fiberPointclass Γ₁ Y` is
closed under existential number projection from `fiberPointclass Γ₁ (Y × ℕ)`. -/
theorem exists_nat_mem_fiberPointclass
    (hiUnion : ∀ F : ℕ → Set X, (∀ m : ℕ, F m ∈ Γ₁) → (⋃ m : ℕ, F m) ∈ Γ₁)
    {R : Set (X × (Y × ℕ))} (hR : R ∈ fiberPointclass Γ₁ (Y × ℕ)) :
    {p : X × Y | ∃ m : ℕ, (p.1, (p.2, m)) ∈ R} ∈ fiberPointclass Γ₁ Y := fun y ↦ by
  have hEq : {x : X | (x, y) ∈ {p : X × Y | ∃ m : ℕ, (p.1, (p.2, m)) ∈ R}} =
      ⋃ m : ℕ, {x : X | (x, (y, m)) ∈ R} := by ext x; simp
  exact hEq ▸ hiUnion (fun m ↦ {x : X | (x, (y, m)) ∈ R}) (fun m ↦ hR (y, m))

/-- `Function.graph g` lies in `fiberPointclass Γ₁ Y` iff every fiber $g^{-1}(\{y\})$ lies in
$\Gamma_1$. -/
theorem graph_mem_fiberPointclass_iff {g : X → Y} :
    Function.graph g ∈ fiberPointclass Γ₁ Y ↔ ∀ y : Y, g ⁻¹' {y} ∈ Γ₁ := by
  refine forall_congr' fun y ↦ ?_
  have hEq : {x : X | (x, y) ∈ Function.graph g} = g ⁻¹' {y} := by
    ext x; simp [Function.mem_graph]
  rw [hEq]

/-- For any codomain $Y$, if $\emptyset, X \in \Gamma_1$ and $g : X \to Y$ is
$\Gamma$-substitutive on `(Γ₁, fiberPointclass Γ₁ Y)`, then `Function.graph g` belongs to
`fiberPointclass Γ₁ Y`. -/
theorem graph_mem_fiberPointclass_of_isGammaSubstitutive (hempty : ∅ ∈ Γ₁)
    (huniv : Set.univ ∈ Γ₁) {g : X → Y} (hg : IsGammaSubstitutive Γ₁ (fiberPointclass Γ₁ Y) g) :
    Function.graph g ∈ fiberPointclass Γ₁ Y := fun y ↦ by
  have hsub := isGammaSubstitutive_iff.mp hg _
    (snd_preimage_mem_fiberPointclass hempty huniv ({y} : Set Y))
  have hEq : {x : X | (x, g x) ∈ {p : X × Y | p.2 ∈ ({y} : Set Y)}} =
      {x : X | (x, y) ∈ Function.graph g} := by ext x; simp [Function.mem_graph]
  rwa [hEq] at hsub

end Closure

/-- If $\Gamma_1$ is closed under $\mathbb{N}$-indexed unions, existential projection
$\exists m \in \mathbb{N}$ maps every relation in `fiberPointclass Γ₁ ℕ` into $\Gamma_1$. -/
theorem exists_nat_mem_one_of_fiberPointclass {Γ₁ : Set (Set X)}
    (hiUnion : ∀ F : ℕ → Set X, (∀ m : ℕ, F m ∈ Γ₁) → (⋃ m : ℕ, F m) ∈ Γ₁)
    {R : Set (X × ℕ)} (hR : R ∈ fiberPointclass Γ₁ ℕ) :
    {x : X | ∃ m : ℕ, (x, m) ∈ R} ∈ Γ₁ := by
  have hEq : {x : X | ∃ m : ℕ, (x, m) ∈ R} =
      ⋃ m : ℕ, {x : X | (x, m) ∈ R} := by ext x; simp
  exact hEq ▸ hiUnion (fun m ↦ {x : X | (x, m) ∈ R}) (fun m ↦ hR m)

/-- `Function.graph id` lies in `fiberPointclass Γ₁ Y` iff every singleton $\{y\}$ lies in
$\Gamma_1$. -/
theorem graph_id_mem_fiberPointclass_iff {Y : Type*} {Γ₁ : Set (Set Y)} :
    Function.graph (id : Y → Y) ∈ fiberPointclass Γ₁ Y ↔ ∀ y : Y, ({y} : Set Y) ∈ Γ₁ := by
  simp [mem_fiberPointclass_iff]

end FiberPointclass

/-! ### 2. The Countable-or-Co-Empty Pointclass -/

section CountableOrUnivPointclass

/-- The countable-or-co-empty pointclass $\Gamma_{\mathrm{ct}}(X)$ on a type $X$, consisting of all
subsets $A \subseteq X$ that are either countable or equal to the whole space $X$. -/
@[expose] def countableOrUnivPointclass (X : Type*) : Set (Set X) :=
  {A : Set X | A.Countable ∨ A = Set.univ}

/-- Definitional unfolding of `countableOrUnivPointclass`. -/
lemma countableOrUnivPointclass_def (X : Type*) :
    countableOrUnivPointclass X = {A : Set X | A.Countable ∨ A = Set.univ} :=
  rfl

/-- Membership characterization for `countableOrUnivPointclass`. -/
@[simp, grind =]
lemma mem_countableOrUnivPointclass_iff {X : Type*} {A : Set X} :
    A ∈ countableOrUnivPointclass X ↔ A.Countable ∨ A = Set.univ :=
  Iff.rfl

/-- Every countable subset belongs to `countableOrUnivPointclass X`. -/
theorem mem_countableOrUnivPointclass_of_countable {X : Type*} {A : Set X} (hA : A.Countable) :
    A ∈ countableOrUnivPointclass X :=
  Or.inl hA

/-- The empty set belongs to `countableOrUnivPointclass X`. -/
theorem empty_mem_countableOrUnivPointclass (X : Type*) :
    (∅ : Set X) ∈ countableOrUnivPointclass X :=
  Or.inl Set.countable_empty

/-- The universal set belongs to `countableOrUnivPointclass X`. -/
theorem univ_mem_countableOrUnivPointclass (X : Type*) :
    (Set.univ : Set X) ∈ countableOrUnivPointclass X :=
  Or.inr rfl

/-- Every singleton belongs to `countableOrUnivPointclass X`. -/
theorem singleton_mem_countableOrUnivPointclass {X : Type*} (x : X) :
    ({x} : Set X) ∈ countableOrUnivPointclass X :=
  Or.inl (Set.countable_singleton x)

/-- `countableOrUnivPointclass X` is closed under binary intersection. -/
theorem inter_mem_countableOrUnivPointclass {X : Type*} {A B : Set X}
    (hA : A ∈ countableOrUnivPointclass X) (hB : B ∈ countableOrUnivPointclass X) :
    A ∩ B ∈ countableOrUnivPointclass X := by
  rcases hA with hAc | rfl
  · exact Or.inl (hAc.mono Set.inter_subset_left)
  · simpa only [Set.univ_inter] using hB

/-- `countableOrUnivPointclass X` is closed under binary union. -/
theorem union_mem_countableOrUnivPointclass {X : Type*} {A B : Set X}
    (hA : A ∈ countableOrUnivPointclass X) (hB : B ∈ countableOrUnivPointclass X) :
    A ∪ B ∈ countableOrUnivPointclass X := by
  rcases hA with hAc | rfl
  · rcases hB with hBc | rfl
    · exact Or.inl (hAc.union hBc)
    · exact Or.inr (Set.union_univ A)
  · exact Or.inr (Set.univ_union B)

/-- `countableOrUnivPointclass X` is closed under countable indexed unions. -/
theorem iUnion_mem_countableOrUnivPointclass {ι : Sort*} [Countable ι] {X : Type*}
    {F : ι → Set X} (hF : ∀ i : ι, F i ∈ countableOrUnivPointclass X) :
    (⋃ i : ι, F i) ∈ countableOrUnivPointclass X := by
  by_cases h : ∃ i : ι, F i = Set.univ
  · rcases h with ⟨i, hi⟩
    exact Or.inr (Set.eq_univ_iff_forall.mpr fun x ↦
      Set.mem_iUnion.mpr ⟨i, hi.symm ▸ Set.mem_univ x⟩)
  · push Not at h
    exact Or.inl (Set.countable_iUnion fun i ↦ (hF i).resolve_right (h i))

/-- `countableOrUnivPointclass X` is closed under $\mathbb{N}$-indexed unions. -/
theorem iUnion_nat_mem_countableOrUnivPointclass {X : Type*} {F : ℕ → Set X}
    (hF : ∀ m : ℕ, F m ∈ countableOrUnivPointclass X) :
    (⋃ m : ℕ, F m) ∈ countableOrUnivPointclass X :=
  iUnion_mem_countableOrUnivPointclass hF

/-- On any countable type $X$, `countableOrUnivPointclass X` is the entire powerset. -/
theorem countableOrUnivPointclass_eq_univ_of_countable (X : Type*) [Countable X] :
    countableOrUnivPointclass X = Set.univ := by
  ext A; simp [Set.to_countable A]

/-- Non-vacuity witness: `countableOrUnivPointclass X` is nonempty on every type $X$. -/
theorem exists_mem_countableOrUnivPointclass (X : Type*) :
    ∃ A : Set X, A ∈ countableOrUnivPointclass X :=
  ⟨∅, empty_mem_countableOrUnivPointclass X⟩

end CountableOrUnivPointclass

/-! ### 3. Concrete Topological, Projective, and Fiber $\Sigma$-Pointclasses -/

private lemma union_mem_of_iUnion_nat {X : Type*} {Γ₁ : Set (Set X)}
    (hiUnion : ∀ F : ℕ → Set X, (∀ m : ℕ, F m ∈ Γ₁) → (⋃ m : ℕ, F m) ∈ Γ₁)
    {A B : Set X} (hA : A ∈ Γ₁) (hB : B ∈ Γ₁) : A ∪ B ∈ Γ₁ := by
  have hEq : A ∪ B = ⋃ m : ℕ, Nat.casesOn m A (fun _ ↦ B) := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hxA ↦ ⟨0, hxA⟩) (fun hxB ↦ ⟨1, hxB⟩),
      fun ⟨m, hm⟩ ↦ by cases m with | zero => exact Or.inl hm | succ _ => exact Or.inr hm⟩
  exact hEq ▸ hiUnion (fun m ↦ Nat.casesOn m A (fun _ ↦ B))
    (fun m ↦ by cases m with | zero => exact hA | succ _ => exact hB)

private lemma isClopen_graph_of_continuous {X : Type*} [TopologicalSpace X] {f : X → ℕ}
    (hf : Continuous f) : IsClopen (Function.graph f) := by
  have hEq : Function.graph f =
      (fun p : X × ℕ ↦ (f p.1, p.2)) ⁻¹' {q : ℕ × ℕ | q.1 = q.2} := by
    ext ⟨x, k⟩; simp [Function.mem_graph]
  exact hEq ▸ (isClopen_discrete _).preimage ((hf.comp continuous_fst).prodMk continuous_snd)

private lemma analyticSet_inter {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (hA : MeasureTheory.AnalyticSet A) (hB : MeasureTheory.AnalyticSet B) :
    MeasureTheory.AnalyticSet (A ∩ B) := by
  have hEq : A ∩ B = ⋂ b : Bool, cond b A B := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Bool.forall_bool,
      Bool.cond_false, Bool.cond_true]
    exact and_comm
  exact hEq ▸ MeasureTheory.AnalyticSet.iInter fun b ↦ by cases b <;> assumption

private lemma analyticSet_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : MeasureTheory.AnalyticSet A) (hB : MeasureTheory.AnalyticSet B) :
    MeasureTheory.AnalyticSet (A ∪ B) := by
  have hEq : A ∪ B = ⋃ b : Bool, cond b A B := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true]
    exact or_comm
  exact hEq ▸ MeasureTheory.AnalyticSet.iUnion fun b ↦ by cases b <;> assumption

section ConcreteSigmaPointclasses

/-! #### 3.1 Finite Boldface Borel $\boldsymbol{\Sigma}^0_{n+1}$ -/

/-- On any topological space $X$ (with discrete $\mathbb{N}$) and for every $n \in \mathbb{N}$,
$(\boldsymbol{\Sigma}^0_{n+1}(X), \boldsymbol{\Sigma}^0_{n+1}(X \times \mathbb{N}))$ is a
Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_boldfaceSigma0_succ (X : Type*) [TopologicalSpace X] (n : ℕ) :
    IsSigmaPointclass
      {A : Set X | IsBoldfaceSigma0 (n + 1) A}
      {R : Set (X × ℕ) | IsBoldfaceSigma0 (n + 1) R} := by
  refine isSigmaPointclass_iff.mpr ⟨IsBoldfaceSigma0.empty, IsBoldfaceSigma0.univ,
    fun E _ ↦ isBoldfaceSigma0_of_isClopen ((isClopen_discrete E).preimage continuous_snd) (n + 1),
    fun _ hR _ ↦ hR.preimage (continuous_id.prodMk continuous_const),
    fun _ hA ↦ hA.preimage continuous_fst,
    fun _ hA _ hB ↦ hA.inter hB, fun _ hA _ hB ↦ hA.union hB,
    fun _ hR _ hS ↦ hR.inter hS, fun _ hR _ hS ↦ hR.union hS, ?_, ?_⟩
  · intro R hR
    have hEq : {x : X | ∃ m : ℕ, (x, m) ∈ R} = ⋃ m : ℕ, (fun x : X ↦ (x, m)) ⁻¹' R := by
      ext x; simp
    rw [Set.mem_ofPred_eq, hEq]
    exact IsBoldfaceSigma0.iUnion_nat fun _ ↦ hR.preimage (continuous_id.prodMk continuous_const)
  · intro R hR E _
    have hEq :
        {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E} =
          ⋃ m : ℕ, ((fun p : X × ℕ ↦ (p.1, m)) ⁻¹' R) ∩
            (Prod.snd ⁻¹' {k : ℕ | (m, k) ∈ E}) := by ext ⟨x, k⟩; simp
    rw [Set.mem_ofPred_eq, hEq]
    refine IsBoldfaceSigma0.iUnion_nat fun m ↦
      (hR.preimage (continuous_fst.prodMk continuous_const)).inter ?_
    exact isBoldfaceSigma0_of_isClopen
      ((isClopen_discrete {k : ℕ | (m, k) ∈ E}).preimage continuous_snd) _

/-- Every continuous map $f : X \to \mathbb{N}$ on a topological space $X$ is $\Gamma$-recursive
with respect to $\boldsymbol{\Sigma}^0_{n+1}$. -/
theorem isGammaRecursive_boldfaceSigma0_succ_of_continuous {X : Type*} [TopologicalSpace X]
    (n : ℕ) {f : X → ℕ} (hf : Continuous f) :
    IsGammaRecursive
      {A : Set X | IsBoldfaceSigma0 (n + 1) A}
      {R : Set (X × ℕ) | IsBoldfaceSigma0 (n + 1) R} f :=
  isGammaRecursive_of_graph_mem (isSigmaPointclass_boldfaceSigma0_succ X n)
    (isBoldfaceSigma0_of_isClopen (isClopen_graph_of_continuous hf) (n + 1))

/-! #### 3.2 Boldface Analytic $\boldsymbol{\Sigma}^1_1$ (`MeasureTheory.AnalyticSet`) -/

/-- On any Polish space $X$, the boldface analytic pair
$(\boldsymbol{\Sigma}^1_1(X), \boldsymbol{\Sigma}^1_1(X \times \mathbb{N}))$
(`MeasureTheory.AnalyticSet`) is a Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_analyticSet (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    IsSigmaPointclass
      {A : Set X | MeasureTheory.AnalyticSet A}
      {R : Set (X × ℕ) | MeasureTheory.AnalyticSet R} := by
  refine isSigmaPointclass_iff.mpr ⟨MeasureTheory.analyticSet_empty, isClosed_univ.analyticSet,
    fun E _ ↦ ((isClosed_discrete E).preimage continuous_snd).analyticSet,
    fun _ hR _ ↦ hR.preimage (continuous_id.prodMk continuous_const),
    fun _ hA ↦ hA.preimage continuous_fst,
    fun _ hA _ hB ↦ analyticSet_inter hA hB, fun _ hA _ hB ↦ analyticSet_union hA hB,
    fun _ hR _ hS ↦ analyticSet_inter hR hS, fun _ hR _ hS ↦ analyticSet_union hR hS, ?_, ?_⟩
  · intro R hR
    have hEq : {x : X | ∃ m : ℕ, (x, m) ∈ R} = Prod.fst '' R := by ext x; simp
    rw [Set.mem_ofPred_eq, hEq]
    exact hR.image_of_continuous continuous_fst
  · intro R hR E _
    have hEq :
        {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E} =
          ⋃ m : ℕ, ((fun p : X × ℕ ↦ (p.1, m)) ⁻¹' R) ∩
            (Prod.snd ⁻¹' {k : ℕ | (m, k) ∈ E}) := by ext ⟨x, k⟩; simp
    rw [Set.mem_ofPred_eq, hEq]
    refine MeasureTheory.AnalyticSet.iUnion fun m ↦
      analyticSet_inter (hR.preimage (continuous_fst.prodMk continuous_const)) ?_
    exact ((isClosed_discrete {k : ℕ | (m, k) ∈ E}).preimage continuous_snd).analyticSet

/-- Every Borel measurable map $f : X \to \mathbb{N}$ on a Polish space $X$ is $\Gamma$-recursive
with respect to boldface analytic sets (`MeasureTheory.AnalyticSet`). -/
theorem isGammaRecursive_analyticSet_of_measurable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℕ} (hf : Measurable f) :
    IsGammaRecursive
      {A : Set X | MeasureTheory.AnalyticSet A}
      {R : Set (X × ℕ) | MeasureTheory.AnalyticSet R} f := by
  refine isGammaRecursive_of_graph_mem (isSigmaPointclass_analyticSet X) ?_
  have hEq : Function.graph f =
      ⋃ k : ℕ, (Prod.fst ⁻¹' (f ⁻¹' {k})) ∩ (Prod.snd ⁻¹' ({k} : Set ℕ)) := by
    ext ⟨x, n⟩; simp [Function.mem_graph, eq_comm]
  rw [Set.mem_ofPred_eq, hEq]
  refine MeasureTheory.AnalyticSet.iUnion fun k ↦ analyticSet_inter ?_ ?_
  · exact (hf (MeasurableSet.singleton k)).analyticSet.preimage continuous_fst
  · exact ((isClosed_discrete ({k} : Set ℕ)).preimage continuous_snd).analyticSet

/-! #### 3.3 Lightface Projective $\Pi^1_1$, $\Sigma^1_1$, and $\Delta^1_1$ -/

section LightfaceProjective


/-- On any primitive-codable space $X$, $(\Pi^1_1(X), \Pi^1_1(X \times \mathbb{N}))$ is a
Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_lightfacePi11 (X : Type*) [Primcodable X] :
    IsSigmaPointclass {A : Set X | IsLightfacePi11 A} {R : Set (X × ℕ) | IsLightfacePi11 R} := by
  refine isSigmaPointclass_iff.mpr ⟨isLightfacePi11_empty, isLightfacePi11_univ,
    fun _ hE ↦ (IsLightfacePi11.of_computablePred hE).preimage_of_computable Computable.snd,
    fun _ hR k ↦ hR.preimage_of_computable (Computable.id.pair (Computable.const k)),
    fun _ hA ↦ hA.preimage_of_computable Computable.fst,
    fun _ hA _ hB ↦ hA.inter hB, fun _ hA _ hB ↦ hA.union hB,
    fun _ hR _ hS ↦ hR.inter hS, fun _ hR _ hS ↦ hR.union hS,
    fun _ hR ↦ hR.exists_nat, fun _ hR _ hE ↦ ?_⟩
  have h1 := hR.preimage_of_computable (X := (X × ℕ) × ℕ)
    ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have h2 := (IsLightfacePi11.of_computablePred hE).preimage_of_computable (X := (X × ℕ) × ℕ)
    (Computable.snd.pair (Computable.snd.comp Computable.fst))
  exact (h1.inter h2).exists_nat

/-- On any primitive-codable space $X$, $(\Sigma^1_1(X), \Sigma^1_1(X \times \mathbb{N}))$ is a
Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_lightfaceSigma11 (X : Type*) [Primcodable X] :
    IsSigmaPointclass
      {A : Set X | IsLightfaceSigma11 A} {R : Set (X × ℕ) | IsLightfaceSigma11 R} := by
  refine isSigmaPointclass_iff.mpr ⟨isLightfaceSigma11_empty, isLightfaceSigma11_univ,
    fun _ hE ↦ (IsLightfaceSigma11.of_computablePred hE).preimage_of_computable Computable.snd,
    fun _ hR k ↦ hR.preimage_of_computable (Computable.id.pair (Computable.const k)),
    fun _ hA ↦ hA.preimage_of_computable Computable.fst,
    fun _ hA _ hB ↦ hA.inter hB, fun _ hA _ hB ↦ hA.union hB,
    fun _ hR _ hS ↦ hR.inter hS, fun _ hR _ hS ↦ hR.union hS,
    fun _ hR ↦ hR.exists_nat, fun _ hR _ hE ↦ ?_⟩
  have h1 := hR.preimage_of_computable (X := (X × ℕ) × ℕ)
    ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have h2 := (IsLightfaceSigma11.of_computablePred hE).preimage_of_computable (X := (X × ℕ) × ℕ)
    (Computable.snd.pair (Computable.snd.comp Computable.fst))
  exact (h1.inter h2).exists_nat

/-- On any primitive-codable space $X$, $(\Delta^1_1(X), \Delta^1_1(X \times \mathbb{N}))$ is a
Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_lightfaceDelta11 (X : Type*) [Primcodable X] :
    IsSigmaPointclass
      {A : Set X | IsLightfaceDelta11 A} {R : Set (X × ℕ) | IsLightfaceDelta11 R} := by
  have h1 : {A : Set X | IsLightfaceDelta11 A} =
      {A : Set X | IsLightfacePi11 A} ∩ {A : Set X | IsLightfaceSigma11 A} := by
    ext A; exact isLightfaceDelta11_iff
  have h2 : {R : Set (X × ℕ) | IsLightfaceDelta11 R} =
      {R : Set (X × ℕ) | IsLightfacePi11 R} ∩ {R : Set (X × ℕ) | IsLightfaceSigma11 R} := by
    ext R; exact isLightfaceDelta11_iff
  rw [h1, h2]
  exact (isSigmaPointclass_lightfacePi11 X).inter (isSigmaPointclass_lightfaceSigma11 X)

/-- Every computable $f : X \to \mathbb{N}$ is $\Gamma$-recursive for lightface $\Delta^1_1$. -/
theorem isGammaRecursive_lightfaceDelta11_of_computable {X : Type*} [Primcodable X] {f : X → ℕ}
    (hf : Computable f) :
    IsGammaRecursive
      {A : Set X | IsLightfaceDelta11 A} {R : Set (X × ℕ) | IsLightfaceDelta11 R} f :=
  isGammaRecursive_of_graph_mem (isSigmaPointclass_lightfaceDelta11 X)
    (IsLightfaceDelta11.of_computablePred (computablePred_graph_of_computable hf))

end LightfaceProjective

/-! #### 3.4 Slice-Induced Fiber $\Sigma$-Pointclasses -/

section FiberSigma

variable {X : Type*} {Γ₁ : Set (Set X)}
  (hempty : ∅ ∈ Γ₁) (huniv : Set.univ ∈ Γ₁)
  (hinter : ∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∩ B ∈ Γ₁)
  (hiUnion : ∀ F : ℕ → Set X, (∀ m : ℕ, F m ∈ Γ₁) → (⋃ m : ℕ, F m) ∈ Γ₁)

include hempty huniv hinter hiUnion

/-- If $\Gamma_1 \subseteq \mathcal{P}(X)$ contains $\emptyset$ and $X$ and is closed under binary
intersections and $\mathbb{N}$-indexed unions, then $(\Gamma_1, \Phi(\Gamma_1, \mathbb{N}))$ is a
Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_fiber :
    IsSigmaPointclass Γ₁ (fiberPointclass Γ₁ ℕ) := by
  have hunion : ∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∪ B ∈ Γ₁ :=
    fun _ hA _ hB ↦ union_mem_of_iUnion_nat hiUnion hA hB
  refine isSigmaPointclass_iff.mpr ⟨hempty, huniv,
    fun E _ ↦ snd_preimage_mem_fiberPointclass hempty huniv E,
    fun _ hR k ↦ hR k, fun _ hA ↦ fst_preimage_mem_fiberPointclass hA,
    hinter, hunion,
    fun _ hR _ hS ↦ inter_mem_fiberPointclass hinter hR hS,
    fun _ hR _ hS ↦ union_mem_fiberPointclass hunion hR hS,
    fun _ hR ↦ exists_nat_mem_one_of_fiberPointclass hiUnion hR, ?_⟩
  intro R hR E _ k
  classical
  let S : ℕ → Set X := fun m ↦ if (m, k) ∈ E then {x : X | (x, m) ∈ R} else ∅
  have hEq : {x : X | (x, k) ∈ {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E}} =
      ⋃ m : ℕ, S m := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    refine exists_congr fun m ↦ ?_
    by_cases hmk : (m, k) ∈ E <;> simp [hmk]
  rw [hEq]
  refine hiUnion S fun m ↦ ?_
  dsimp only [S]; split_ifs
  · exact hR m
  · exact hempty

/-- Under the closure hypotheses of `isSigmaPointclass_fiber`, $f : X \to \mathbb{N}$ is
$\Gamma$-recursive on $(\Gamma_1, \Phi(\Gamma_1, \mathbb{N}))$ iff `Function.graph f` belongs to
$\Phi(\Gamma_1, \mathbb{N})$. -/
theorem isGammaRecursive_fiber_iff_graph_mem {f : X → ℕ} :
    IsGammaRecursive Γ₁ (fiberPointclass Γ₁ ℕ) f ↔ Function.graph f ∈ fiberPointclass Γ₁ ℕ :=
  isGammaRecursive_iff_graph_mem (isSigmaPointclass_fiber hempty huniv hinter hiUnion)

/-- Under the closure hypotheses of `isSigmaPointclass_fiber`, $f : X \to \mathbb{N}$ is
$\Gamma$-substitutive on $(\Gamma_1, \Phi(\Gamma_1, \mathbb{N}))$ iff `Function.graph f` belongs
to $\Phi(\Gamma_1, \mathbb{N})$. -/
theorem isGammaSubstitutive_fiber_iff_graph_mem {f : X → ℕ} :
    IsGammaSubstitutive Γ₁ (fiberPointclass Γ₁ ℕ) f ↔ Function.graph f ∈ fiberPointclass Γ₁ ℕ :=
  ⟨graph_mem_fiberPointclass_of_isGammaSubstitutive hempty huniv, fun hgraph ↦
    (isGammaRecursive_of_graph_mem (isSigmaPointclass_fiber hempty huniv hinter hiUnion)
      hgraph).isGammaSubstitutive⟩

/-- Under the closure hypotheses of `isSigmaPointclass_fiber`, $\Gamma$-substitutivity and
$\Gamma$-recursiveness coincide for maps $f : X \to \mathbb{N}$. -/
theorem isGammaSubstitutive_fiber_iff_isGammaRecursive {f : X → ℕ} :
    IsGammaSubstitutive Γ₁ (fiberPointclass Γ₁ ℕ) f ↔
      IsGammaRecursive Γ₁ (fiberPointclass Γ₁ ℕ) f :=
  (isGammaSubstitutive_fiber_iff_graph_mem hempty huniv hinter hiUnion).trans
    (isGammaRecursive_fiber_iff_graph_mem hempty huniv hinter hiUnion).symm

end FiberSigma

/-- For any type $X$, $(\Gamma_{\mathrm{ct}}(X), \Phi(\Gamma_{\mathrm{ct}}(X), \mathbb{N}))$ is
a Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_countableOrUniv (X : Type*) :
    IsSigmaPointclass (countableOrUnivPointclass X)
      (fiberPointclass (countableOrUnivPointclass X) ℕ) :=
  isSigmaPointclass_fiber (empty_mem_countableOrUnivPointclass X)
    (univ_mem_countableOrUnivPointclass X)
    (fun _ hA _ hB ↦ inter_mem_countableOrUnivPointclass hA hB)
    (fun _ hF ↦ iUnion_nat_mem_countableOrUnivPointclass hF)

/-- For any type $X$ and $f : X \to \mathbb{N}$, $f$ is $\Gamma$-recursive on
$(\Gamma_{\mathrm{ct}}(X), \Phi(\Gamma_{\mathrm{ct}}(X), \mathbb{N}))$ iff `Function.graph f`
lies in $\Phi(\Gamma_{\mathrm{ct}}(X), \mathbb{N})$. -/
theorem isGammaRecursive_countableOrUniv_iff_graph_mem {X : Type*} {f : X → ℕ} :
    IsGammaRecursive (countableOrUnivPointclass X)
        (fiberPointclass (countableOrUnivPointclass X) ℕ) f ↔
      Function.graph f ∈ fiberPointclass (countableOrUnivPointclass X) ℕ :=
  isGammaRecursive_iff_graph_mem (isSigmaPointclass_countableOrUniv X)

/-- For any type $X$ and $f : X \to \mathbb{N}$, $f$ is $\Gamma$-substitutive on
$(\Gamma_{\mathrm{ct}}(X), \Phi(\Gamma_{\mathrm{ct}}(X), \mathbb{N}))$ iff `Function.graph f`
lies in $\Phi(\Gamma_{\mathrm{ct}}(X), \mathbb{N})$. -/
theorem isGammaSubstitutive_countableOrUniv_iff_graph_mem {X : Type*} {f : X → ℕ} :
    IsGammaSubstitutive (countableOrUnivPointclass X)
        (fiberPointclass (countableOrUnivPointclass X) ℕ) f ↔
      Function.graph f ∈ fiberPointclass (countableOrUnivPointclass X) ℕ :=
  isGammaSubstitutive_fiber_iff_graph_mem (empty_mem_countableOrUnivPointclass X)
    (univ_mem_countableOrUnivPointclass X)
    (fun _ hA _ hB ↦ inter_mem_countableOrUnivPointclass hA hB)
    (fun _ hF ↦ iUnion_nat_mem_countableOrUnivPointclass hF)

/-- For any type $X$ and $f : X \to \mathbb{N}$, $\Gamma$-substitutivity and
$\Gamma$-recursiveness coincide for
$(\Gamma_{\mathrm{ct}}(X), \Phi(\Gamma_{\mathrm{ct}}(X), \mathbb{N}))$. -/
theorem isGammaSubstitutive_countableOrUniv_iff_isGammaRecursive {X : Type*} {f : X → ℕ} :
    IsGammaSubstitutive (countableOrUnivPointclass X)
        (fiberPointclass (countableOrUnivPointclass X) ℕ) f ↔
      IsGammaRecursive (countableOrUnivPointclass X)
        (fiberPointclass (countableOrUnivPointclass X) ℕ) f :=
  isGammaSubstitutive_countableOrUniv_iff_graph_mem.trans
    isGammaRecursive_countableOrUniv_iff_graph_mem.symm

/-- $\Phi(\Gamma_{\mathrm{ct}}(X), Y)$ is closed under binary intersection. -/
theorem inter_mem_fiberPointclass_countableOrUniv {X Y : Type*} {R S : Set (X × Y)}
    (hR : R ∈ fiberPointclass (countableOrUnivPointclass X) Y)
    (hS : S ∈ fiberPointclass (countableOrUnivPointclass X) Y) :
    R ∩ S ∈ fiberPointclass (countableOrUnivPointclass X) Y :=
  inter_mem_fiberPointclass (fun _ hA _ hB ↦ inter_mem_countableOrUnivPointclass hA hB) hR hS

/-- $\Phi(\Gamma_{\mathrm{ct}}(X), Y)$ is closed under binary union. -/
theorem union_mem_fiberPointclass_countableOrUniv {X Y : Type*} {R S : Set (X × Y)}
    (hR : R ∈ fiberPointclass (countableOrUnivPointclass X) Y)
    (hS : S ∈ fiberPointclass (countableOrUnivPointclass X) Y) :
    R ∪ S ∈ fiberPointclass (countableOrUnivPointclass X) Y :=
  union_mem_fiberPointclass (fun _ hA _ hB ↦ union_mem_countableOrUnivPointclass hA hB) hR hS

/-- $\Phi(\Gamma_{\mathrm{ct}}(X), Y)$ is closed under countable indexed unions. -/
theorem iUnion_mem_fiberPointclass_countableOrUniv {ι : Sort*} [Countable ι] {X Y : Type*}
    {R : ι → Set (X × Y)}
    (hR : ∀ i : ι, R i ∈ fiberPointclass (countableOrUnivPointclass X) Y) :
    (⋃ i : ι, R i) ∈ fiberPointclass (countableOrUnivPointclass X) Y :=
  iUnion_mem_fiberPointclass (fun _ hF ↦ iUnion_mem_countableOrUnivPointclass hF) hR

/-- $\Phi(\Gamma_{\mathrm{ct}}(X), Y)$ is closed under existential number quantification. -/
theorem exists_nat_mem_fiberPointclass_countableOrUniv {X Y : Type*} {R : Set (X × (Y × ℕ))}
    (hR : R ∈ fiberPointclass (countableOrUnivPointclass X) (Y × ℕ)) :
    {p : X × Y | ∃ m : ℕ, (p.1, (p.2, m)) ∈ R} ∈
      fiberPointclass (countableOrUnivPointclass X) Y :=
  exists_nat_mem_fiberPointclass (fun _ hF ↦ iUnion_nat_mem_countableOrUnivPointclass hF) hR

/-- Positive type-$0$ witness: `id : ℕ → ℕ` is $\Gamma$-recursive on
$(\Gamma_{\mathrm{ct}}(\mathbb{N}), \Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}), \mathbb{N}))$. -/
theorem isGammaRecursive_id_countableOrUniv_nat :
    IsGammaRecursive (countableOrUnivPointclass ℕ)
      (fiberPointclass (countableOrUnivPointclass ℕ) ℕ) (id : ℕ → ℕ) :=
  isGammaRecursive_countableOrUniv_iff_graph_mem.mpr
    (graph_id_mem_fiberPointclass_iff.mpr fun n ↦ singleton_mem_countableOrUnivPointclass n)

/-- Positive type-$0$ witness: `id : ℕ → ℕ` is $\Gamma$-substitutive on
$(\Gamma_{\mathrm{ct}}(\mathbb{N}), \Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}), \mathbb{N}))$. -/
theorem isGammaSubstitutive_id_countableOrUniv_nat :
    IsGammaSubstitutive (countableOrUnivPointclass ℕ)
      (fiberPointclass (countableOrUnivPointclass ℕ) ℕ) (id : ℕ → ℕ) :=
  isGammaRecursive_id_countableOrUniv_nat.isGammaSubstitutive

end ConcreteSigmaPointclasses

/-! ### 4. Type-$1$ Cantor and Baire Space Counterexamples -/

section Type1Counterexamples

/-- For any nontrivial alphabet $\alpha$, $\mathbb{N} \to \alpha$ is uncountable by Cantor
diagonalization. -/
theorem not_countable_nat_fun (α : Type*) [Nontrivial α] : ¬ Countable (ℕ → α) := by
  classical
  intro hcnt
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → α)
  let z : ℕ → α := fun n ↦ if f n n = a then b else a
  obtain ⟨n, hn⟩ := hf z
  have hnn : f n n = z n := congrFun hn n
  by_cases h : f n n = a
  · have hz : z n = b := by simp [z, h]
    exact hab (h.symm.trans (hnn.trans hz))
  · have hz : z n = a := by simp [z, h]
    exact h (hnn.trans hz)

/-- Over any nontrivial alphabet $\alpha$, every basic prefix cylinder `PiNat.wordCylinder s` is
uncountable (via the injective shift-prepending map `PiNat.prependWord s`). -/
theorem not_countable_wordCylinder {α : Type*} [Nontrivial α] (s : List α) :
    ¬ (PiNat.wordCylinder s).Countable := by
  intro hcnt
  have : Countable (PiNat.wordCylinder s) := hcnt.to_subtype
  have hinj : Function.Injective
      (fun x : ℕ → α ↦ (⟨PiNat.prependWord s x, PiNat.prependWord_mem_wordCylinder s x⟩ :
        PiNat.wordCylinder s)) :=
    fun _ _ h ↦ PiNat.prependWord_injective s (congrArg Subtype.val h)
  exact not_countable_nat_fun α hinj.countable

/-- Over any nontrivial alphabet $\alpha$, `PiNat.wordCylinder s = Set.univ` iff $s = []$. -/
theorem wordCylinder_eq_univ_iff {α : Type*} [Nontrivial α] {s : List α} :
    PiNat.wordCylinder s = Set.univ ↔ s = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ PiNat.wordCylinder_nil⟩
  have hsub : PiNat.wordCylinder ([] : List α) ⊆ PiNat.wordCylinder s := by
    rw [PiNat.wordCylinder_nil, h]
  exact List.prefix_nil.mp (PiNat.wordCylinder_subset_wordCylinder_iff.mp hsub)

/-- Over any nontrivial alphabet $\alpha$, `PiNat.wordCylinder s` is proper when $|s| \ge 1$. -/
theorem wordCylinder_ne_univ_of_length_pos {α : Type*} [Nontrivial α] {s : List α}
    (hs : 1 ≤ s.length) : PiNat.wordCylinder s ≠ Set.univ := fun h ↦ by
  have hs0 : s = [] := wordCylinder_eq_univ_iff.mp h
  subst hs0; exact Nat.not_succ_le_zero 0 hs

/-- Over any nontrivial alphabet $\alpha$, `PiNat.wordCylinder s` belongs to
$\Gamma_{\mathrm{ct}}(\mathbb{N} \to \alpha)$ iff $s = []$. -/
theorem wordCylinder_mem_countableOrUnivPointclass_iff {α : Type*} [Nontrivial α] {s : List α} :
    PiNat.wordCylinder s ∈ countableOrUnivPointclass (ℕ → α) ↔ s = [] := by
  rw [mem_countableOrUnivPointclass_iff, wordCylinder_eq_univ_iff]
  exact ⟨fun h ↦ h.resolve_left (not_countable_wordCylinder s), Or.inr⟩

/-- Over any nontrivial alphabet $\alpha$, `PiNat.wordCylinder s` fails to belong to
$\Gamma_{\mathrm{ct}}(\mathbb{N} \to \alpha)$ whenever $|s| \ge 1$. -/
theorem wordCylinder_notMem_countableOrUnivPointclass {α : Type*} [Nontrivial α] {s : List α}
    (hs : 1 ≤ s.length) : PiNat.wordCylinder s ∉ countableOrUnivPointclass (ℕ → α) := by
  rw [wordCylinder_mem_countableOrUnivPointclass_iff]
  intro h; subst h; exact Nat.not_succ_le_zero 0 hs

/-- Non-tautology witness: on $\mathbb{N} \to \alpha$ (`[Nontrivial α]`), there exists a subset
outside `countableOrUnivPointclass (ℕ → α)`. -/
theorem exists_notMem_countableOrUnivPointclass_nat_fun (α : Type*) [Nontrivial α] :
    ∃ A : Set (ℕ → α), A ∉ countableOrUnivPointclass (ℕ → α) := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨PiNat.wordCylinder [a], wordCylinder_notMem_countableOrUnivPointclass (le_refl 1)⟩

/-- On any type $Y$, `Function.graph id` belongs to $\Phi(\Gamma_{\mathrm{ct}}(Y), Y)$. -/
theorem graph_id_mem_fiberPointclass_countableOrUniv (Y : Type*) :
    Function.graph (id : Y → Y) ∈ fiberPointclass (countableOrUnivPointclass Y) Y :=
  graph_id_mem_fiberPointclass_iff.mpr fun y ↦ singleton_mem_countableOrUnivPointclass y

/-- For any $E \subseteq Y$, $\{(x, y) \mid y \in E\} \in \Phi(\Gamma_{\mathrm{ct}}(X), Y)$. -/
theorem snd_preimage_mem_fiberPointclass_countableOrUniv (X Y : Type*) (E : Set Y) :
    {p : X × Y | p.2 ∈ E} ∈ fiberPointclass (countableOrUnivPointclass X) Y :=
  snd_preimage_mem_fiberPointclass (empty_mem_countableOrUnivPointclass X)
    (univ_mem_countableOrUnivPointclass X) E

/-- For any $E \subseteq Y$, $\{(x, y) \mid y \in E\} \cap \mathrm{Graph}(\mathrm{id}_Y) \in
\Phi(\Gamma_{\mathrm{ct}}(Y), Y)$. -/
theorem inter_snd_preimage_graph_id_mem_fiberPointclass_countableOrUniv (Y : Type*) (E : Set Y) :
    {p : Y × Y | p.2 ∈ E} ∩ Function.graph (id : Y → Y) ∈
      fiberPointclass (countableOrUnivPointclass Y) Y :=
  inter_mem_fiberPointclass_countableOrUniv
    (snd_preimage_mem_fiberPointclass_countableOrUniv Y Y E)
    (graph_id_mem_fiberPointclass_countableOrUniv Y)

/-- Existential projection along $y \in Y$ of
$\{(x, y) \mid y \in E\} \cap \mathrm{Graph}(\mathrm{id}_Y)$ recovers $E$. -/
theorem exists_proj_inter_snd_preimage_graph_id (Y : Type*) (E : Set Y) :
    {x : Y | ∃ y : Y,
      (x, y) ∈ {p : Y × Y | p.2 ∈ E} ∩ Function.graph (id : Y → Y)} = E := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Function.mem_graph, id_eq]
  exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy.symm ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- For any nontrivial alphabet $\alpha$, `id` on $Y = (\mathbb{N} \to \alpha)$ is not
$\Gamma$-substitutive on $(\Gamma_{\mathrm{ct}}(Y), \Phi(\Gamma_{\mathrm{ct}}(Y), Y))$. -/
theorem not_isGammaSubstitutive_id_fiberPointclass_countableOrUniv (α : Type*) [Nontrivial α] :
    ¬ IsGammaSubstitutive (countableOrUnivPointclass (ℕ → α))
        (fiberPointclass (countableOrUnivPointclass (ℕ → α)) (ℕ → α))
        (id : (ℕ → α) → (ℕ → α)) := by
  intro hsub
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let C : Set ((ℕ → α) × (ℕ → α)) := {p | p.2 ∈ PiNat.wordCylinder [a]}
  have hmem := isGammaSubstitutive_iff.mp hsub C
    (snd_preimage_mem_fiberPointclass_countableOrUniv (ℕ → α) (ℕ → α) _)
  have hEq : {x : ℕ → α | (x, id x) ∈ C} = PiNat.wordCylinder [a] := by ext x; simp [C]
  exact wordCylinder_notMem_countableOrUnivPointclass (le_refl 1) (hEq ▸ hmem)

/-- Failure of uncountable projection closure on $\mathbb{N} \to \alpha$ (`[Nontrivial α]`):
$\Phi(\Gamma_{\mathrm{ct}}(Y), Y)$ is not closed under $\exists y \in Y$ into
$\Gamma_{\mathrm{ct}}(Y)$. -/
theorem not_closed_exists_proj_fiberPointclass_countableOrUniv (α : Type*) [Nontrivial α] :
    ¬ (∀ R ∈ fiberPointclass (countableOrUnivPointclass (ℕ → α)) (ℕ → α),
        {x : ℕ → α | ∃ y : ℕ → α, (x, y) ∈ R} ∈ countableOrUnivPointclass (ℕ → α)) := by
  intro hproj
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  have hmem := hproj _
    (inter_snd_preimage_graph_id_mem_fiberPointclass_countableOrUniv (ℕ → α)
      (PiNat.wordCylinder [a]))
  rw [exists_proj_inter_snd_preimage_graph_id] at hmem
  exact wordCylinder_notMem_countableOrUnivPointclass (le_refl 1) hmem

/-- Failure of the Graph Theorem equivalence on $\mathbb{N} \to \alpha$ (`[Nontrivial α]`): graph
membership in $\Phi(\Gamma_{\mathrm{ct}}(Y), Y)$ does not imply $\Gamma$-substitutivity. -/
theorem not_iff_graph_mem_isGammaSubstitutive_nat_fun (α : Type*) [Nontrivial α] :
    ¬ (∀ g : (ℕ → α) → (ℕ → α),
        Function.graph g ∈ fiberPointclass (countableOrUnivPointclass (ℕ → α)) (ℕ → α) ↔
        IsGammaSubstitutive (countableOrUnivPointclass (ℕ → α))
          (fiberPointclass (countableOrUnivPointclass (ℕ → α)) (ℕ → α)) g) := fun hiff ↦
  not_isGammaSubstitutive_id_fiberPointclass_countableOrUniv α
    ((hiff id).mp (graph_id_mem_fiberPointclass_countableOrUniv (ℕ → α)))

/-- For any nontrivial $\alpha$ and $|s| \ge 1$, `(PiNat.wordCylinder s).indicator 1` is not
$\Gamma$-recursive on $(\Gamma_{\mathrm{ct}}(\mathbb{N} \to \alpha),
\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N} \to \alpha), \mathbb{N}))$. -/
theorem not_isGammaRecursive_indicator_wordCylinder {α : Type*} [Nontrivial α] {s : List α}
    (hs : 1 ≤ s.length) :
    ¬ IsGammaRecursive (countableOrUnivPointclass (ℕ → α))
        (fiberPointclass (countableOrUnivPointclass (ℕ → α)) ℕ)
        ((PiNat.wordCylinder s).indicator (1 : (ℕ → α) → ℕ)) := by
  intro hrec
  have hfib := hrec.fiber_mem_one (isSigmaPointclass_countableOrUniv (ℕ → α)) 1
  have hEq : {y : ℕ → α | (PiNat.wordCylinder s).indicator (1 : (ℕ → α) → ℕ) y = 1} =
      PiNat.wordCylinder s := by
    ext y; by_cases hy : y ∈ PiNat.wordCylinder s <;> simp [hy]
  exact wordCylinder_notMem_countableOrUnivPointclass hs (hEq ▸ hfib)

/-- For any nontrivial $\alpha$ and $|s| \ge 1$, `(PiNat.wordCylinder s).indicator 1` is not
$\Gamma$-substitutive on $(\Gamma_{\mathrm{ct}}(\mathbb{N} \to \alpha),
\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N} \to \alpha), \mathbb{N}))$. -/
theorem not_isGammaSubstitutive_indicator_wordCylinder {α : Type*} [Nontrivial α] {s : List α}
    (hs : 1 ≤ s.length) :
    ¬ IsGammaSubstitutive (countableOrUnivPointclass (ℕ → α))
        (fiberPointclass (countableOrUnivPointclass (ℕ → α)) ℕ)
        ((PiNat.wordCylinder s).indicator (1 : (ℕ → α) → ℕ)) :=
  fun hsub ↦ not_isGammaRecursive_indicator_wordCylinder hs
    (isGammaSubstitutive_countableOrUniv_iff_isGammaRecursive.mp hsub)

/-! #### 4.1 Cantor Space (`ℕ → Bool`) Specializations -/

/-- Cantor space `ℕ → Bool` is uncountable. -/
theorem not_countable_cantorSpace : ¬ Countable (ℕ → Bool) := not_countable_nat_fun Bool

/-- Every basic prefix cylinder `PiNat.wordCylinder s` in Cantor space is uncountable. -/
theorem not_countable_wordCylinder_cantorSpace (s : List Bool) :
    ¬ (PiNat.wordCylinder s).Countable := not_countable_wordCylinder s

/-- Every basic prefix cylinder in Cantor space of length $|s| \ge 1$ is proper. -/
theorem wordCylinder_ne_univ_cantorSpace {s : List Bool} (hs : 1 ≤ s.length) :
    PiNat.wordCylinder s ≠ Set.univ := wordCylinder_ne_univ_of_length_pos hs

/-- Every basic prefix cylinder in Cantor space of length $|s| \ge 1$ lies outside
`countableOrUnivPointclass (ℕ → Bool)`. -/
theorem wordCylinder_notMem_countableOrUnivPointclass_cantorSpace {s : List Bool}
    (hs : 1 ≤ s.length) : PiNat.wordCylinder s ∉ countableOrUnivPointclass (ℕ → Bool) :=
  wordCylinder_notMem_countableOrUnivPointclass hs

/-- The identity graph on Cantor space lies in $\Phi(\Gamma_{\mathrm{ct}}(2^\omega),
2^\omega)$. -/
theorem graph_id_mem_fiberPointclass_cantorSpace :
    Function.graph (id : (ℕ → Bool) → (ℕ → Bool)) ∈
      fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool) :=
  graph_id_mem_fiberPointclass_countableOrUniv (ℕ → Bool)

/-- The cylinder pullback $C_0 = \{(x, y) \mid y \in N_{[\mathrm{true}]}\}$ on Cantor space lies
in $\Phi(\Gamma_{\mathrm{ct}}(2^\omega), 2^\omega)$. -/
theorem cylinderPullback_mem_fiberPointclass_cantorSpace :
    {p : (ℕ → Bool) × (ℕ → Bool) | p.2 ∈ PiNat.wordCylinder [true]} ∈
      fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool) :=
  snd_preimage_mem_fiberPointclass_countableOrUniv (ℕ → Bool) (ℕ → Bool) _

/-- `id` on Cantor space is not $\Gamma$-substitutive on
$(\Gamma_{\mathrm{ct}}(2^\omega), \Phi(\Gamma_{\mathrm{ct}}(2^\omega), 2^\omega))$. -/
theorem not_isGammaSubstitutive_id_cantorSpace :
    ¬ IsGammaSubstitutive (countableOrUnivPointclass (ℕ → Bool))
        (fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool))
        (id : (ℕ → Bool) → (ℕ → Bool)) :=
  not_isGammaSubstitutive_id_fiberPointclass_countableOrUniv Bool

/-- The indicator of `PiNat.wordCylinder [true]` on Cantor space is not $\Gamma$-recursive on
$(\Gamma_{\mathrm{ct}}(2^\omega), \Phi(\Gamma_{\mathrm{ct}}(2^\omega), \mathbb{N}))$. -/
theorem not_isGammaRecursive_indicator_cantorSpace :
    ¬ IsGammaRecursive (countableOrUnivPointclass (ℕ → Bool))
        (fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) ℕ)
        ((PiNat.wordCylinder [true]).indicator (1 : (ℕ → Bool) → ℕ)) :=
  not_isGammaRecursive_indicator_wordCylinder (le_refl 1)

/-- Separation witness on Cantor space: `id` has graph in
$\Phi(\Gamma_{\mathrm{ct}}(2^\omega), 2^\omega)$ yet is not $\Gamma$-substitutive. -/
theorem exists_graph_mem_and_not_isGammaSubstitutive_cantorSpace :
    ∃ g : (ℕ → Bool) → (ℕ → Bool),
      Function.graph g ∈ fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool) ∧
      ¬ IsGammaSubstitutive (countableOrUnivPointclass (ℕ → Bool))
          (fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool)) g :=
  ⟨id, graph_id_mem_fiberPointclass_cantorSpace, not_isGammaSubstitutive_id_cantorSpace⟩

/-- Refutation of the type-$1$ Graph Theorem equivalence on Cantor space `ℕ → Bool`. -/
theorem not_iff_graph_mem_isGammaSubstitutive_cantorSpace :
    ¬ (∀ g : (ℕ → Bool) → (ℕ → Bool),
        Function.graph g ∈ fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool) ↔
        IsGammaSubstitutive (countableOrUnivPointclass (ℕ → Bool))
          (fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool)) g) :=
  not_iff_graph_mem_isGammaSubstitutive_nat_fun Bool

/-- On Cantor space, $\Phi(\Gamma_{\mathrm{ct}}(2^\omega), 2^\omega)$ fails closure under
$\exists y \in 2^\omega$. -/
theorem not_closed_exists_proj_fiberPointclass_cantorSpace :
    ¬ (∀ R ∈ fiberPointclass (countableOrUnivPointclass (ℕ → Bool)) (ℕ → Bool),
        {x : ℕ → Bool | ∃ y : ℕ → Bool, (x, y) ∈ R} ∈ countableOrUnivPointclass (ℕ → Bool)) :=
  not_closed_exists_proj_fiberPointclass_countableOrUniv Bool

/-! #### 4.2 Baire Space (`ℕ → ℕ`) Specializations -/

/-- Baire space `ℕ → ℕ` is uncountable. -/
theorem not_countable_baireSpace : ¬ Countable (ℕ → ℕ) := not_countable_nat_fun ℕ

/-- Every basic prefix cylinder `PiNat.wordCylinder s` in Baire space is uncountable. -/
theorem not_countable_wordCylinder_baireSpace (s : List ℕ) :
    ¬ (PiNat.wordCylinder s).Countable := not_countable_wordCylinder s

/-- Every basic prefix cylinder in Baire space of length $|s| \ge 1$ is proper. -/
theorem wordCylinder_ne_univ_baireSpace {s : List ℕ} (hs : 1 ≤ s.length) :
    PiNat.wordCylinder s ≠ Set.univ := wordCylinder_ne_univ_of_length_pos hs

/-- Every basic prefix cylinder in Baire space of length $|s| \ge 1$ lies outside
`countableOrUnivPointclass (ℕ → ℕ)`. -/
theorem wordCylinder_notMem_countableOrUnivPointclass_baireSpace {s : List ℕ}
    (hs : 1 ≤ s.length) : PiNat.wordCylinder s ∉ countableOrUnivPointclass (ℕ → ℕ) :=
  wordCylinder_notMem_countableOrUnivPointclass hs

/-- The identity graph on Baire space lies in
$\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}), \mathbb{N}^{\mathbb{N}})$. -/
theorem graph_id_mem_fiberPointclass_baireSpace :
    Function.graph (id : (ℕ → ℕ) → (ℕ → ℕ)) ∈
      fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ) :=
  graph_id_mem_fiberPointclass_countableOrUniv (ℕ → ℕ)

/-- The cylinder pullback $C_0 = \{(x, y) \mid y \in N_{[1]}\}$ on Baire space lies in
$\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}), \mathbb{N}^{\mathbb{N}})$. -/
theorem cylinderPullback_mem_fiberPointclass_baireSpace :
    {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 ∈ PiNat.wordCylinder [1]} ∈
      fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ) :=
  snd_preimage_mem_fiberPointclass_countableOrUniv (ℕ → ℕ) (ℕ → ℕ) _

/-- `id` on Baire space is not $\Gamma$-substitutive on
$(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}),
\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}), \mathbb{N}^{\mathbb{N}}))$. -/
theorem not_isGammaSubstitutive_id_baireSpace :
    ¬ IsGammaSubstitutive (countableOrUnivPointclass (ℕ → ℕ))
        (fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ))
        (id : (ℕ → ℕ) → (ℕ → ℕ)) :=
  not_isGammaSubstitutive_id_fiberPointclass_countableOrUniv ℕ

/-- The indicator of `PiNat.wordCylinder [1]` on Baire space is not $\Gamma$-recursive on
$(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}),
\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}), \mathbb{N}))$. -/
theorem not_isGammaRecursive_indicator_baireSpace :
    ¬ IsGammaRecursive (countableOrUnivPointclass (ℕ → ℕ))
        (fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) ℕ)
        ((PiNat.wordCylinder [1]).indicator (1 : (ℕ → ℕ) → ℕ)) :=
  not_isGammaRecursive_indicator_wordCylinder (le_refl 1)

/-- Separation witness on Baire space: `id` has graph in
$\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}), \mathbb{N}^{\mathbb{N}})$ yet is not
$\Gamma$-substitutive. -/
theorem exists_graph_mem_and_not_isGammaSubstitutive_baireSpace :
    ∃ g : (ℕ → ℕ) → (ℕ → ℕ),
      Function.graph g ∈ fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ) ∧
      ¬ IsGammaSubstitutive (countableOrUnivPointclass (ℕ → ℕ))
          (fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ)) g :=
  ⟨id, graph_id_mem_fiberPointclass_baireSpace, not_isGammaSubstitutive_id_baireSpace⟩

/-- Refutation of the type-$1$ Graph Theorem equivalence on Baire space `ℕ → ℕ`. -/
theorem not_iff_graph_mem_isGammaSubstitutive_baireSpace :
    ¬ (∀ g : (ℕ → ℕ) → (ℕ → ℕ),
        Function.graph g ∈ fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ) ↔
        IsGammaSubstitutive (countableOrUnivPointclass (ℕ → ℕ))
          (fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ)) g) :=
  not_iff_graph_mem_isGammaSubstitutive_nat_fun ℕ

/-- On Baire space, $\Phi(\Gamma_{\mathrm{ct}}(\mathbb{N}^{\mathbb{N}}),
\mathbb{N}^{\mathbb{N}})$ fails closure under $\exists y \in \mathbb{N}^{\mathbb{N}}$. -/
theorem not_closed_exists_proj_fiberPointclass_baireSpace :
    ¬ (∀ R ∈ fiberPointclass (countableOrUnivPointclass (ℕ → ℕ)) (ℕ → ℕ),
        {x : ℕ → ℕ | ∃ y : ℕ → ℕ, (x, y) ∈ R} ∈ countableOrUnivPointclass (ℕ → ℕ)) :=
  not_closed_exists_proj_fiberPointclass_countableOrUniv ℕ

end Type1Counterexamples

end PaperLib.Descriptive
