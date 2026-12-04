module

public import PaperLib.SetTheory.Descriptive.ShiftGraph

/-!
# Better-Binary-Relations and Better-Quasi-Orders

This module develops Shelah's better-binary-relations (`Descriptive.IsBetterBinaryRelation`,
`Descriptive.IsBetterBinaryRelationSet`) and Nash-Williams' better-quasi-orders
(`Descriptive.IsBetterQuasiOrder`) via discrete-continuous (locally constant) maps
$\varphi : [\omega]^\infty \to A$ on the Ramsey space `Descriptive.InfSubNat`:
1. Continuous homomorphism duality on discrete spaces
   (`Descriptive.isBetterBinaryRelation_iff_not_hasContinuousHom_compl`) characterizing
   better-binary-relations by the absence of continuous digraph homomorphisms from the shift
   digraph $\mathcal{D}_{\mathsf{S}}$ to the complement digraph $(A, P^{\complement})$.
2. Simpson's Borel-array and Borel-homomorphism equivalences on countable spaces with measurable
   singletons (`Descriptive.isBetterBinaryRelation_iff_forall_measurable`,
   `Descriptive.isBetterBinaryRelation_iff_not_hasBorelHom_compl`,
   `Descriptive.isBetterQuasiOrder_iff_forall_measurable`), derived via Mathias–Simpson automatic
   continuity on Ramsey cubes.
3. Reflexivity, monotonicity, pullback functoriality, well-quasi-order implication
   (`Descriptive.IsBetterBinaryRelation.exists_lt`), better-quasi-order status of finite sets with
   equality (`Descriptive.isBetterQuasiOrder_eq_of_finite`,
   `Descriptive.isBetterQuasiOrder_eq_bool`) and $(\mathbb{N}, \le)$
   (`Descriptive.isBetterQuasiOrder_le_nat`), and failure of the better-quasi-order property for
   $(\mathbb{Z}, \le)$ (`Descriptive.not_isBetterQuasiOrder_le_int`).

## Main declarations

- `Descriptive.IsBetterBinaryRelation`, `Descriptive.IsBetterBinaryRelationSet`,
  `Descriptive.IsBetterQuasiOrder`: better-binary-relations (Shelah 1982) and better-quasi-orders
  (Nash-Williams 1965).
- `Descriptive.isBetterBinaryRelation_iff_continuous`,
  `Descriptive.isBetterBinaryRelation_iff_not_hasContinuousHom_compl`,
  `Descriptive.isBetterBinaryRelation_iff_forall_measurable`,
  `Descriptive.isBetterBinaryRelation_iff_not_hasBorelHom_compl`,
  `Descriptive.isBetterQuasiOrder_iff_forall_measurable`: discrete-continuous, shift-homomorphism,
  and Simpson Borel-array characterizations.
- `Descriptive.IsBetterBinaryRelation.exists_lt`, `Descriptive.IsBetterQuasiOrder.exists_lt`,
  `Descriptive.isBetterQuasiOrder_eq_of_finite`, `Descriptive.isBetterQuasiOrder_eq_bool`,
  `Descriptive.isBetterQuasiOrder_le_nat`, `Descriptive.not_isBetterQuasiOrder_le_int`:
  well-quasi-order
  consequence, finite discrete equality and $(\mathbb{N}, \le)$ as better-quasi-orders, and
  $(\mathbb{Z}, \le)$ as a quasi-order that is not a better-quasi-order.
-/

@[expose] public section

namespace Descriptive

section BetterQuasiOrder

/-- A binary relation $P : A \to A \to \mathrm{Prop}$ on a set $A$ is a **better-binary-relation**
(Shelah 1982) if for every map $\varphi : [\omega]^\infty \to A$ with Cantor-open singleton fibers
$\varphi^{-1}(\{a\})$, there exists $X \in [\omega]^\infty$ such that
$P(\varphi(X), \varphi(\mathsf{S}(X)))$. -/
def IsBetterBinaryRelation {A : Type*} (P : A → A → Prop) : Prop :=
  ∀ φ : InfSubNat → A, (∀ a : A, IsOpen (φ ⁻¹' {a})) →
    ∃ X : InfSubNat, P (φ X) (φ (shiftMap X))

/-- Definitional equality unfolding `IsBetterBinaryRelation`. -/
lemma isBetterBinaryRelation_def {A : Type*} (P : A → A → Prop) :
    IsBetterBinaryRelation P =
      ∀ φ : InfSubNat → A, (∀ a : A, IsOpen (φ ⁻¹' {a})) →
        ∃ X : InfSubNat, P (φ X) (φ (shiftMap X)) := rfl

/-- Unfolding characterization of `IsBetterBinaryRelation`. -/
@[simp, grind =]
lemma isBetterBinaryRelation_iff {A : Type*} {P : A → A → Prop} :
    IsBetterBinaryRelation P ↔
      ∀ φ : InfSubNat → A, (∀ a : A, IsOpen (φ ⁻¹' {a})) →
        ∃ X : InfSubNat, P (φ X) (φ (shiftMap X)) := Iff.rfl

/-- Set-based formulation of a better-binary-relation $P \subseteq A \times A$ on a set $A$: for
every map $\varphi : [\omega]^\infty \to A$ with open singleton fibers, there exists
$X \in [\omega]^\infty$ such that $(\varphi(X), \varphi(\mathsf{S}(X))) \in P$. -/
def IsBetterBinaryRelationSet {A : Type*} (P : Set (A × A)) : Prop :=
  IsBetterBinaryRelation (fun a b ↦ (a, b) ∈ P)

/-- Definitional equality unfolding `IsBetterBinaryRelationSet`. -/
lemma isBetterBinaryRelationSet_def {A : Type*} (P : Set (A × A)) :
    IsBetterBinaryRelationSet P = IsBetterBinaryRelation (fun a b ↦ (a, b) ∈ P) := rfl

/-- Unfolding characterization of `IsBetterBinaryRelationSet`. -/
@[simp, grind =]
lemma isBetterBinaryRelationSet_iff {A : Type*} {P : Set (A × A)} :
    IsBetterBinaryRelationSet P ↔
      ∀ φ : InfSubNat → A, (∀ a : A, IsOpen (φ ⁻¹' {a})) →
        ∃ X : InfSubNat, (φ X, φ (shiftMap X)) ∈ P := Iff.rfl

/-- A binary relation $P : A \to A \to \mathrm{Prop}$ on a set $A$ is a **better-quasi-order**
(Nash-Williams 1965) if it is a transitive better-binary-relation. -/
def IsBetterQuasiOrder {A : Type*} (P : A → A → Prop) : Prop :=
  IsBetterBinaryRelation P ∧ IsTrans A P

/-- Definitional equality unfolding `IsBetterQuasiOrder`. -/
lemma isBetterQuasiOrder_def {A : Type*} (P : A → A → Prop) :
    IsBetterQuasiOrder P = (IsBetterBinaryRelation P ∧ IsTrans A P) := rfl

/-- Unfolding characterization of `IsBetterQuasiOrder`. -/
@[simp, grind =]
lemma isBetterQuasiOrder_iff {A : Type*} {P : A → A → Prop} :
    IsBetterQuasiOrder P ↔ IsBetterBinaryRelation P ∧ IsTrans A P := Iff.rfl

/-- When $A$ carries a discrete topology, `IsBetterBinaryRelation P` holds if and only if every
continuous map $\varphi : [\omega]^\infty \to A$ admits $X \in [\omega]^\infty$ with
$P(\varphi(X), \varphi(\mathsf{S}(X)))$. -/
theorem isBetterBinaryRelation_iff_continuous {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (P : A → A → Prop) :
    IsBetterBinaryRelation P ↔
      ∀ φ : InfSubNat → A, Continuous φ → ∃ X : InfSubNat, P (φ X) (φ (shiftMap X)) := by
  have hcont : ∀ φ : InfSubNat → A, Continuous φ ↔ ∀ a : A, IsOpen (φ ⁻¹' {a}) := fun φ ↦
    ⟨fun h a ↦ (isOpen_discrete ({a} : Set A)).preimage h, fun h ↦
      continuous_def.mpr fun s _ ↦ by
        have hs : φ ⁻¹' s = ⋃ a ∈ s, φ ⁻¹' {a} := by ext; simp
        rw [hs]
        exact isOpen_biUnion fun a _ ↦ h a⟩
  simp only [isBetterBinaryRelation_iff, hcont]

/-- Continuous homomorphism duality on a discrete space $A$: $P : A \to A \to \mathrm{Prop}$ is a
better-binary-relation if and only if there is no continuous homomorphism from the shift digraph
$\mathcal{D}_{\mathsf{S}}$ to the complement digraph $(A, P^{\complement})$. -/
theorem isBetterBinaryRelation_iff_not_hasContinuousHom_compl
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] (P : A → A → Prop) :
    IsBetterBinaryRelation P ↔
      ¬ shiftDigraphInf.HasContinuousHom ⟨{p : A × A | ¬ P p.1 p.2}⟩ := by
  rw [isBetterBinaryRelation_iff_continuous, RelDigraph.hasContinuousHom_iff]
  simp only [RelDigraph.isHom_iff, RelDigraph.adj_mk, Set.mem_ofPred_eq]
  push Not
  constructor
  · intro h φ hφ
    obtain ⟨X, hX⟩ := h φ hφ
    exact ⟨X, shiftMap X, adj_shiftDigraphInf_iff.mpr rfl, hX⟩
  · intro h φ hφ
    obtain ⟨X, Y, hXY, hP⟩ := h φ hφ
    rw [adj_shiftDigraphInf_iff] at hXY
    subst hXY
    exact ⟨X, hP⟩

/-- Set-based homomorphism characterization on a discrete space $A$: $P \subseteq A \times A$ is a
better-binary-relation if and only if there is no continuous homomorphism from
$\mathcal{D}_{\mathsf{S}}$ to $(A, P^{\complement})$. -/
theorem isBetterBinaryRelationSet_iff_not_hasContinuousHom_compl
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] (P : Set (A × A)) :
    IsBetterBinaryRelationSet P ↔ ¬ shiftDigraphInf.HasContinuousHom ⟨Pᶜ⟩ :=
  isBetterBinaryRelation_iff_not_hasContinuousHom_compl (fun a b ↦ (a, b) ∈ P)

/-- Simpson's Borel-array lifting for countable sets: if $P$ is a better-binary-relation on a
countable measurable space $A$ with measurable singletons, then every Borel measurable map
$\psi : [\omega]^\infty \to A$ admits $Y \in [\omega]^\infty$ with
$P(\psi(Y), \psi(\mathsf{S}(Y)))$. -/
theorem IsBetterBinaryRelation.exists_of_measurable {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {P : A → A → Prop} (hP : IsBetterBinaryRelation P)
    {ψ : InfSubNat → A} (hψ : Measurable ψ) : ∃ Y : InfSubNat, P (ψ Y) (ψ (shiftMap Y)) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  have : OpensMeasurableSpace A :=
    ⟨fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)⟩
  obtain ⟨W, -, hcont⟩ := hψ.exists_continuous_comp_infSubCubeHomeomorph InfSubNat.univ
  obtain ⟨X, hX⟩ := isBetterBinaryRelation_iff.mp hP (fun X ↦ ψ (infSubCubeHomeomorph W X))
    (fun a ↦ (isOpen_discrete ({a} : Set A)).preimage hcont)
  refine ⟨infSubCubeHomeomorph W X, ?_⟩
  rwa [shiftMap_coe_infSubCubeHomeomorph]

/-- On a countable Borel space $A$ with measurable singletons, $P$ is a better-binary-relation if
and only if every Borel measurable map $\psi : [\omega]^\infty \to A$ admits
$Y \in [\omega]^\infty$ with $P(\psi(Y), \psi(\mathsf{S}(Y)))$. -/
theorem isBetterBinaryRelation_iff_forall_measurable {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (P : A → A → Prop) :
    IsBetterBinaryRelation P ↔
      ∀ ψ : InfSubNat → A, Measurable ψ → ∃ Y : InfSubNat, P (ψ Y) (ψ (shiftMap Y)) := by
  refine ⟨fun hP ψ hψ ↦ hP.exists_of_measurable hψ, fun h ↦ isBetterBinaryRelation_iff.mpr ?_⟩
  intro φ hφ
  exact h φ (measurable_to_countable' fun a ↦ (hφ a).measurableSet)

/-- Borel homomorphism duality on a countable measurable space $A$ with measurable singletons: $P$
is a better-binary-relation if and only if there is no Borel homomorphism from `shiftDigraphInf` to
$(A, P^{\complement})$. -/
theorem isBetterBinaryRelation_iff_not_hasBorelHom_compl {A : Type*} [Countable A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (P : A → A → Prop) :
    IsBetterBinaryRelation P ↔
      ¬ shiftDigraphInf.HasBorelHom ⟨{p : A × A | ¬ P p.1 p.2}⟩ := by
  rw [isBetterBinaryRelation_iff_forall_measurable, RelDigraph.hasBorelHom_iff]
  simp only [RelDigraph.isHom_iff, RelDigraph.adj_mk, Set.mem_ofPred_eq]
  push Not
  constructor
  · intro h ψ hψ
    obtain ⟨Y, hY⟩ := h ψ hψ
    exact ⟨Y, shiftMap Y, adj_shiftDigraphInf_iff.mpr rfl, hY⟩
  · intro h ψ hψ
    obtain ⟨X, Y, hXY, hP⟩ := h ψ hψ
    rw [adj_shiftDigraphInf_iff] at hXY
    subst hXY
    exact ⟨X, hP⟩

/-- Borel-array characterization of `IsBetterQuasiOrder` on a countable measurable space $A$ with
measurable singletons. -/
theorem isBetterQuasiOrder_iff_forall_measurable {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (P : A → A → Prop) :
    IsBetterQuasiOrder P ↔
      (∀ ψ : InfSubNat → A, Measurable ψ → ∃ Y : InfSubNat, P (ψ Y) (ψ (shiftMap Y))) ∧
        IsTrans A P := by
  rw [isBetterQuasiOrder_iff, isBetterBinaryRelation_iff_forall_measurable]

/-- Monotonicity of `IsBetterBinaryRelation`: enlarging the relation preserves
better-binary-relations. -/
theorem IsBetterBinaryRelation.mono {A : Type*} {P Q : A → A → Prop}
    (hPQ : ∀ ⦃a b : A⦄, P a b → Q a b) (hP : IsBetterBinaryRelation P) :
    IsBetterBinaryRelation Q := by
  rw [isBetterBinaryRelation_iff] at hP ⊢
  intro φ hφ
  obtain ⟨X, hX⟩ := hP φ hφ
  exact ⟨X, hPQ hX⟩

/-- Pullback of `IsBetterBinaryRelation` along an arbitrary map `f : A → B`. -/
theorem IsBetterBinaryRelation.comap {A B : Type*} {Q : B → B → Prop}
    (hQ : IsBetterBinaryRelation Q) (f : A → B) :
    IsBetterBinaryRelation (fun a₁ a₂ ↦ Q (f a₁) (f a₂)) := by
  rw [isBetterBinaryRelation_iff] at hQ ⊢
  intro φ hφ
  refine hQ (fun X ↦ f (φ X)) fun b ↦ ?_
  have hpre : (fun X : InfSubNat ↦ f (φ X)) ⁻¹' {b} = ⋃ a ∈ f ⁻¹' {b}, φ ⁻¹' {a} := by
    ext X
    simp
  rw [hpre]
  exact isOpen_biUnion fun a _ ↦ hφ a

/-- Every better-binary-relation on a set $A$ is reflexive. -/
theorem IsBetterBinaryRelation.refl {A : Type*} {P : A → A → Prop}
    (hP : IsBetterBinaryRelation P) (a : A) : P a a := by
  obtain ⟨_, hX⟩ := isBetterBinaryRelation_iff.mp hP (fun _ ↦ a) fun b ↦ by
    by_cases h : a = b
    · subst h
      simp
    · have hEq : (fun _ : InfSubNat ↦ a) ⁻¹' {b} = ∅ := by ext; simp [h]
      rw [hEq]
      exact isOpen_empty
  exact hX

/-- Every better-binary-relation on $A$ satisfies `Std.Refl`. -/
theorem IsBetterBinaryRelation.isRefl {A : Type*} {P : A → A → Prop}
    (hP : IsBetterBinaryRelation P) : Std.Refl P := ⟨hP.refl⟩

/-- Every better-quasi-order is reflexive. -/
theorem IsBetterQuasiOrder.refl {A : Type*} {P : A → A → Prop}
    (hP : IsBetterQuasiOrder P) (a : A) : P a a := hP.1.refl a

/-- Every better-quasi-order satisfies `Std.Refl`. -/
theorem IsBetterQuasiOrder.isRefl {A : Type*} {P : A → A → Prop}
    (hP : IsBetterQuasiOrder P) : Std.Refl P := hP.1.isRefl

/-- Every better-quasi-order satisfies `IsTrans`. -/
theorem IsBetterQuasiOrder.isTrans {A : Type*} {P : A → A → Prop}
    (hP : IsBetterQuasiOrder P) : IsTrans A P := hP.2

/-- Every better-binary-relation has no infinite bad `ℕ`-sequences: for every `f : ℕ → A`, there
exist `i < j` with `P (f i) (f j)`. -/
theorem IsBetterBinaryRelation.exists_lt {A : Type*} {P : A → A → Prop}
    (hP : IsBetterBinaryRelation P) (f : ℕ → A) :
    ∃ i j : ℕ, i < j ∧ P (f i) (f j) := by
  have hpull : IsBetterBinaryRelation (fun m n : ℕ ↦ P (f m) (f n)) := hP.comap f
  obtain ⟨X, hX⟩ := isBetterBinaryRelation_iff.mp hpull InfSubNat.min fun n ↦
    (isOpen_discrete ({n} : Set ℕ)).preimage InfSubNat.continuous_min
  exact ⟨X.min, (shiftMap X).min, min_lt_min_shiftMap X, hX⟩

/-- Every better-quasi-order is a well-quasi-order: every sequence `f : ℕ → A` admits `i < j` with
`P (f i) (f j)`. -/
theorem IsBetterQuasiOrder.exists_lt {A : Type*} {P : A → A → Prop}
    (hP : IsBetterQuasiOrder P) (f : ℕ → A) :
    ∃ i j : ℕ, i < j ∧ P (f i) (f j) :=
  hP.1.exists_lt f

/-- On any finite set $A$, the equality relation $(A, =)$ is a better-binary-relation. -/
theorem isBetterBinaryRelation_eq_of_finite {A : Type*} [Finite A] :
    IsBetterBinaryRelation ((· = ·) : A → A → Prop) := by
  rw [isBetterBinaryRelation_iff]
  intro φ hφ
  by_contra! hne
  exact not_isColoring_shiftGraphInf_of_forall_isRamseySet
    (fun a ↦ (hφ a).isCompletelyRamsey.isRamseySet)
    (isColoring_shiftGraphInf_iff.mpr <| RelDigraph.isColoring_iff.mpr fun X Y h ↦ by
      rw [adj_shiftDigraphInf_iff] at h
      subst h
      exact hne X)

/-- On any finite set $A$, the equality relation $(A, =)$ is a better-quasi-order. -/
theorem isBetterQuasiOrder_eq_of_finite {A : Type*} [Finite A] :
    IsBetterQuasiOrder ((· = ·) : A → A → Prop) :=
  ⟨isBetterBinaryRelation_eq_of_finite, inferInstance⟩

/-- On the two-element type `Bool`, the equality relation $(\mathrm{Bool}, =)$ is a
better-quasi-order. -/
theorem isBetterQuasiOrder_eq_bool :
    IsBetterQuasiOrder ((· = ·) : Bool → Bool → Prop) := isBetterQuasiOrder_eq_of_finite

/-- The strict order `<` on `ℕ` is not a better-binary-relation. -/
lemma not_isBetterBinaryRelation_lt_nat : ¬ IsBetterBinaryRelation ((· < ·) : ℕ → ℕ → Prop) :=
  fun h ↦ (Nat.lt_irrefl 0) (h.refl 0)

/-- The strict order `<` on `ℕ` is not a better-quasi-order. -/
lemma not_isBetterQuasiOrder_lt_nat : ¬ IsBetterQuasiOrder ((· < ·) : ℕ → ℕ → Prop) :=
  fun h ↦ not_isBetterBinaryRelation_lt_nat h.1

/-- The empty relation `∅` on `ℕ` is not a better-binary-relation. -/
lemma not_isBetterBinaryRelationSet_empty_nat : ¬ IsBetterBinaryRelationSet (∅ : Set (ℕ × ℕ)) :=
  fun h ↦ h.refl 0

/-- Nash-Williams' base theorem: $(\mathbb{N}, \le)$ is a better-binary-relation. -/
theorem isBetterBinaryRelation_le_nat : IsBetterBinaryRelation ((· ≤ ·) : ℕ → ℕ → Prop) := by
  rw [isBetterBinaryRelation_iff]
  intro φ _
  by_contra! h
  have hdesc : ∀ n : ℕ, φ ((shiftMap^[n]) InfSubNat.univ) + n ≤ φ InfSubNat.univ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : φ ((shiftMap^[n + 1]) InfSubNat.univ) < φ ((shiftMap^[n]) InfSubNat.univ) := by
        rw [Function.iterate_succ_apply']
        exact h ((shiftMap^[n]) InfSubNat.univ)
      omega
  have hbad := hdesc (φ InfSubNat.univ + 1)
  omega

/-- Nash-Williams' base theorem for $\mathbb{N}$: $(\mathbb{N}, \le)$ is a better-quasi-order. -/
theorem isBetterQuasiOrder_le_nat : IsBetterQuasiOrder ((· ≤ ·) : ℕ → ℕ → Prop) :=
  ⟨isBetterBinaryRelation_le_nat, inferInstance⟩

/-- The weak order relation `{(m, n) : ℕ × ℕ | m ≤ n}` satisfies `IsBetterBinaryRelationSet`. -/
lemma isBetterBinaryRelationSet_le_nat : IsBetterBinaryRelationSet {p : ℕ × ℕ | p.1 ≤ p.2} :=
  isBetterBinaryRelation_le_nat

/-- The linear order $(\mathbb{Z}, \le)$ is not a better-binary-relation, witnessed by the
strictly descending sequence $n \mapsto -(n : \mathbb{Z})$. -/
theorem not_isBetterBinaryRelation_le_int : ¬ IsBetterBinaryRelation ((· ≤ ·) : ℤ → ℤ → Prop) := by
  intro h
  obtain ⟨i, j, hij, hle⟩ := h.exists_lt fun n : ℕ ↦ -(n : ℤ)
  have hji : j ≤ i := by simpa only [neg_le_neg_iff, Nat.cast_le] using hle
  exact hij.not_ge hji

/-- Although $(\mathbb{Z}, \le)$ is reflexive and transitive, it is not a better-quasi-order. -/
theorem not_isBetterQuasiOrder_le_int : ¬ IsBetterQuasiOrder ((· ≤ ·) : ℤ → ℤ → Prop) :=
  fun h ↦ not_isBetterBinaryRelation_le_int h.1

/-- Non-vacuity witness for `IsBetterQuasiOrder` on a `[Nontrivial]` carrier. -/
lemma exists_nontrivial_isBetterQuasiOrder :
    ∃ (A : Type) (_ : Nontrivial A) (P : A → A → Prop), IsBetterQuasiOrder P :=
  ⟨ℕ, inferInstance, (· ≤ ·), isBetterQuasiOrder_le_nat⟩

/-- Non-tautology witness for `IsBetterQuasiOrder` on a `[Nontrivial]` carrier with a reflexive and
transitive relation. -/
lemma exists_nontrivial_not_isBetterQuasiOrder :
    ∃ (A : Type) (_ : Nontrivial A) (P : A → A → Prop) (_ : Std.Refl P) (_ : IsTrans A P),
      ¬ IsBetterQuasiOrder P :=
  ⟨ℤ, inferInstance, (· ≤ ·), inferInstance, inferInstance, not_isBetterQuasiOrder_le_int⟩

end BetterQuasiOrder

end Descriptive
