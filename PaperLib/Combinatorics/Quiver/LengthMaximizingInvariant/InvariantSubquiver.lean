module

public import PaperLib.Combinatorics.Quiver.LengthMaximizingInvariant.MaximizingPotential

/-!
# Step Simulations, Forward Invariants, and Length-Maximizing Subquivers

This module develops forward step-invariant predicates, relational step simulations and
bisimulations, the exchange-simulation criterion for length-maximizing wide subquivers, and the
tight wide subquiver associated to a vertex potential:

- **Step-invariant predicates and wide-subquiver inclusion** (`PaperLib.Quiver.IsStepInvariant`,
  `PaperLib.WideSubquiver.inclusion`, `PaperLib.WideSubquiver.IsStepInvariant`): forward
  persistence along arrows, directed paths, visited path vertices, reachability, and nonnegative
  `PaperLib.Quiver.maxPathLength`; complete-lattice closure (`⊥`, `⊤`, `⊓`, `⊔`, `⨅`, `⨆`);
  sublevel invariance of unit-step decreasing invariants
  (`PaperLib.Quiver.IsStepDecreasing.isStepInvariant_le`); and monotonicity of
  `PaperLib.Quiver.maxPathLengthFrom` and `PaperLib.Quiver.maxPathLength` along wide-subquiver
  inclusion.
- **Step simulations and bisimulations** (`PaperLib.Quiver.IsStepSimulation`,
  `PaperLib.Quiver.IsStepBisimulation`): relational lifting of arrows and arbitrary finite paths
  with exact length preservation (`PaperLib.Quiver.IsStepSimulation.exists_path_of_path`), closure
  under identity and relational composition (`Relation.Comp`), prefunctor graph simulations, and
  monotonicity/equality of `PaperLib.Quiver.maxPathLengthFrom`
  (`PaperLib.Quiver.IsStepSimulation.maxPathLengthFrom_le`,
  `PaperLib.Quiver.IsStepBisimulation.maxPathLengthFrom_eq`).
- **Exchange-simulation optimality on invariant regions**
  (`PaperLib.WideSubquiver.IsLengthMaximizingOn`,
  `PaperLib.WideSubquiver.isStepSimulation_of_exchange`,
  `PaperLib.WideSubquiver.isLengthMaximizingOn_of_exchange`,
  `PaperLib.WideSubquiver.exists_invariant_path_length_eq_of_exchange`): local one-step exchange
  from an `H`-invariant region `P` into `H` up to a transitive step simulation `R` induces a
  simulation from the ambient quiver into `H`, forces `H` to preserve
  `PaperLib.Quiver.maxPathLengthFrom` on `P`, and produces optimal `P`-invariant trajectories in
  `H` terminating at common sinks when finite.
- **Tight wide subquivers and separation witnesses** (`PaperLib.Quiver.tightSubquiver`): exact
  grading on `PaperLib.Quiver.tightSubquiver Φ` (`PaperLib.Quiver.isExactGrading_tightSubquiver`),
  path-length and extremal bounds, uniqueness of `Φ` as a length-maximizing invariant on
  `PaperLib.Quiver.tightSubquiver Φ`
  (`PaperLib.Quiver.IsLengthMaximizingInvariant.tightSubquiver`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.existsUnique_tightSubquiver`), global
  length-maximality
  (`PaperLib.Quiver.IsLengthMaximizingInvariant.isLengthMaximizingOn_tightSubquiver`,
  `PaperLib.Quiver.isLengthMaximizingOn_tightSubquiver`), and finite `[Nontrivial]` separation
  witnesses.

## Main declarations

- `PaperLib.Quiver.IsStepInvariant`, `PaperLib.Quiver.IsStepInvariant.of_path`,
  `PaperLib.Quiver.IsStepInvariant.mem_vertices`,
  `PaperLib.Quiver.isStepInvariant_iff_forall_path`: forward step-invariant predicates and path
  persistence.
- `PaperLib.WideSubquiver.inclusion`, `PaperLib.WideSubquiver.maxPathLengthFrom_le`,
  `PaperLib.WideSubquiver.maxPathLength_le`, `PaperLib.WideSubquiver.IsStepInvariant`: canonical
  inclusion prefunctor and relative step invariance on wide subquivers.
- `PaperLib.Quiver.IsStepSimulation`, `PaperLib.Quiver.IsStepSimulation.exists_path_of_path`,
  `PaperLib.Quiver.IsStepSimulation.maxPathLengthFrom_le`, `PaperLib.Quiver.IsStepBisimulation`,
  `PaperLib.Quiver.IsStepBisimulation.maxPathLengthFrom_eq`: step simulations, bisimulations,
  equal-length path lifting, and extremal path-length transport.
- `PaperLib.WideSubquiver.IsLengthMaximizingOn`,
  `PaperLib.WideSubquiver.isStepSimulation_of_exchange`,
  `PaperLib.WideSubquiver.isLengthMaximizingOn_of_exchange`,
  `PaperLib.WideSubquiver.exists_invariant_path_length_eq_of_exchange`: length-maximizing wide
  subquivers and the exchange-simulation optimality criterion.
- `PaperLib.Quiver.tightSubquiver`, `PaperLib.Quiver.isExactGrading_tightSubquiver`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.tightSubquiver`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.isLengthMaximizingInvariant_tightSubquiver_iff`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.existsUnique_tightSubquiver`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.maxPathLengthFrom_tightSubquiver_eq`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.isLengthMaximizingOn_tightSubquiver`,
  `PaperLib.Quiver.isLengthMaximizingOn_tightSubquiver`: tight wide subquiver of a vertex function,
  exact grading, unique length-maximizing invariant restriction, and global length-maximality.
- `PaperLib.Quiver.exists_nontrivial_isStepInvariant_and_not_isStepInvariant`,
  `PaperLib.WideSubquiver.exists_nontrivial_isStepInvariant_and_not_isStepInvariant`,
  `PaperLib.Quiver.exists_nontrivial_isStepSimulation_and_not_isStepSimulation`,
  `PaperLib.Quiver.exists_nontrivial_isStepBisimulation_and_not_isStepBisimulation`,
  `PaperLib.WideSubquiver.exists_nontrivial_proper_isLengthMaximizingOn`,
  `PaperLib.WideSubquiver.exists_nontrivial_not_isLengthMaximizingOn`,
  `PaperLib.Quiver.exists_nontrivial_tightSubquiver_not_isLengthMaximizingOn`: nontrivial finite
  separation witnesses for step-invariant predicates, step simulations, bisimulations, and
  length-maximizing wide subquivers.
-/

public section

namespace PaperLib.Quiver

open _root_.Quiver

universe u u₁ u₂ u₃ v v₁ v₂ v₃

section StepInvariant

variable {V : Type u} [Quiver.{v} V]

/-- A vertex predicate $P : V \to \mathrm{Prop}$ is forward step-invariant on $V$ if $P(a)$ and an
arrow $a \longrightarrow b$ imply $P(b)$. -/
def IsStepInvariant (P : V → Prop) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → P a → P b

/-- Definitional equality for `PaperLib.Quiver.IsStepInvariant`. -/
lemma isStepInvariant_def (P : V → Prop) :
    IsStepInvariant P = ∀ ⦃a b : V⦄, (a ⟶ b) → P a → P b := by
  rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsStepInvariant`. -/
@[grind =]
lemma isStepInvariant_iff {P : V → Prop} :
    IsStepInvariant P ↔ ∀ ⦃a b : V⦄, (a ⟶ b) → P a → P b := by
  rfl

/-- Applying a forward step-invariant predicate along a single arrow $e : a \longrightarrow b$. -/
lemma IsStepInvariant.apply_hom {P : V → Prop} (hP : IsStepInvariant P) {a b : V}
    (e : a ⟶ b) (ha : P a) : P b :=
  hP e ha

/-- Forward step-invariant predicates persist along arbitrary directed paths. -/
theorem IsStepInvariant.of_path {P : V → Prop} (hP : IsStepInvariant P) {a b : V}
    (p : Path a b) (ha : P a) : P b := by
  induction p with
  | nil => exact ha
  | cons _ e ih => exact hP e ih

/-- If $P$ is forward step-invariant and $P(a)$ holds, then every vertex visited along a directed
path $p : \mathrm{Path}\, a\, b$ satisfies $P$. -/
theorem IsStepInvariant.mem_vertices {P : V → Prop} (hP : IsStepInvariant P) {a b : V}
    (p : Path a b) (ha : P a) {w : V} (hw : w ∈ p.vertices) : P w := by
  obtain ⟨p₁, -, -⟩ := p.exists_eq_comp_of_mem_vertices hw
  exact hP.of_path p₁ ha

/-- Forward step-invariant predicates persist under directed reachability `Quiver.Reachable`. -/
theorem IsStepInvariant.of_reachable {P : V → Prop} (hP : IsStepInvariant P) {a b : V}
    (hab : Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hab
  exact hP.of_path p ha

/-- Forward step-invariant predicates persist whenever $0 \le \mathrm{maxPathLength}(a, b)$ in
$\mathrm{WithBot}\, \mathbb{N}_\infty$. -/
theorem IsStepInvariant.of_zero_le_maxPathLength {P : V → Prop} (hP : IsStepInvariant P)
    {a b : V} (hab : 0 ≤ maxPathLength a b) (ha : P a) : P b :=
  hP.of_reachable (zero_le_maxPathLength_iff.mp hab) ha

/-- A predicate $P : V \to \mathrm{Prop}$ is forward step-invariant if and only if $P$ persists
along all directed paths. -/
theorem isStepInvariant_iff_forall_path {P : V → Prop} :
    IsStepInvariant P ↔ ∀ ⦃a b : V⦄, Path a b → P a → P b :=
  ⟨fun hP ↦ by intro a b p ha; exact hP.of_path p ha,
    fun h ↦ by intro a b e ha; exact h e.toPath ha⟩

/-- A predicate $P : V \to \mathrm{Prop}$ is forward step-invariant if and only if $P(a)$ and
$0 \le \mathrm{maxPathLength}(a, b)$ imply $P(b)$ for all $a, b \in V$. -/
theorem isStepInvariant_iff_forall_zero_le_maxPathLength {P : V → Prop} :
    IsStepInvariant P ↔ ∀ ⦃a b : V⦄, 0 ≤ maxPathLength a b → P a → P b :=
  ⟨fun hP ↦ by intro a b hab ha; exact hP.of_zero_le_maxPathLength hab ha,
    fun h ↦ by intro a b e ha; exact h (zero_le_maxPathLength_iff.mpr ⟨e.toPath⟩) ha⟩

variable (V) in
/-- The universally true predicate `Function.const V True` is forward step-invariant. -/
theorem isStepInvariant_true : IsStepInvariant (Function.const V True) := by
  intro a b _ ha
  exact ha

variable (V) in
/-- The top element `⊤ : V → Prop` is forward step-invariant. -/
theorem isStepInvariant_top : IsStepInvariant (⊤ : V → Prop) := by
  intro a b _ ha
  exact ha

variable (V) in
/-- The identically false predicate `Function.const V False` is forward step-invariant. -/
theorem isStepInvariant_false : IsStepInvariant (Function.const V False) := by
  intro a b _ ha
  exact ha.elim

variable (V) in
/-- The bottom element `⊥ : V → Prop` is forward step-invariant. -/
theorem isStepInvariant_bot : IsStepInvariant (⊥ : V → Prop) := by
  intro a b _ ha
  exact ha.elim

/-- Pointwise conjunction of forward step-invariant predicates is forward step-invariant. -/
theorem IsStepInvariant.and {P₁ P₂ : V → Prop}
    (h₁ : IsStepInvariant P₁) (h₂ : IsStepInvariant P₂) :
    IsStepInvariant (fun x ↦ P₁ x ∧ P₂ x) := by
  intro a b e ⟨ha₁, ha₂⟩
  exact ⟨h₁ e ha₁, h₂ e ha₂⟩

/-- Lattice infimum `P₁ ⊓ P₂` of forward step-invariant predicates is forward step-invariant. -/
theorem IsStepInvariant.inf {P₁ P₂ : V → Prop}
    (h₁ : IsStepInvariant P₁) (h₂ : IsStepInvariant P₂) :
    IsStepInvariant (P₁ ⊓ P₂) :=
  h₁.and h₂

/-- Pointwise disjunction of forward step-invariant predicates is forward step-invariant. -/
theorem IsStepInvariant.or {P₁ P₂ : V → Prop}
    (h₁ : IsStepInvariant P₁) (h₂ : IsStepInvariant P₂) :
    IsStepInvariant (fun x ↦ P₁ x ∨ P₂ x) := by
  intro a b e ha
  exact ha.elim (fun ha₁ ↦ Or.inl (h₁ e ha₁)) (fun ha₂ ↦ Or.inr (h₂ e ha₂))

/-- Lattice supremum `P₁ ⊔ P₂` of forward step-invariant predicates is forward step-invariant. -/
theorem IsStepInvariant.sup {P₁ P₂ : V → Prop}
    (h₁ : IsStepInvariant P₁) (h₂ : IsStepInvariant P₂) :
    IsStepInvariant (P₁ ⊔ P₂) :=
  h₁.or h₂

/-- Arbitrary indexed infimum `⨅ i, P i` of forward step-invariant predicates is forward
step-invariant. -/
theorem isStepInvariant_iInf {ι : Sort*} {P : ι → V → Prop}
    (hP : ∀ i : ι, IsStepInvariant (P i)) :
    IsStepInvariant (⨅ i : ι, P i) := by
  intro a b e ha
  simp only [iInf_apply, iInf_Prop_eq] at ha ⊢
  intro i
  exact hP i e (ha i)

/-- Arbitrary indexed supremum `⨆ i, P i` of forward step-invariant predicates is forward
step-invariant. -/
theorem isStepInvariant_iSup {ι : Sort*} {P : ι → V → Prop}
    (hP : ∀ i : ι, IsStepInvariant (P i)) :
    IsStepInvariant (⨆ i : ι, P i) := by
  intro a b e ha
  simp only [iSup_apply, iSup_Prop_eq] at ha ⊢
  obtain ⟨i, hi⟩ := ha
  exact ⟨i, hP i e hi⟩

/-- Every sublevel set $\{x \in V \mid \Phi(x) \le k\}$ of a unit-step decreasing invariant
$\Phi : V \to \mathbb{N}$ is forward step-invariant. -/
theorem IsStepDecreasing.isStepInvariant_le {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) (k : ℕ) :
    IsStepInvariant (fun x : V ↦ Φ x ≤ k) := by
  intro a b e ha
  exact (Nat.le_of_lt (hΦ.lt e)).trans ha

end StepInvariant

end PaperLib.Quiver

namespace PaperLib.WideSubquiver

open _root_.Quiver _root_.WideSubquiver PaperLib.Quiver

universe u v

section InclusionAndInvariance

variable {V : Type u} [Quiver.{v} V]

/-- The canonical inclusion prefunctor `H ⥤q V` from a wide subquiver `H` into the ambient quiver
`V`, acting as the identity on vertices and forgetting subset membership on arrows. -/
@[expose]
def inclusion (H : WideSubquiver V) : H ⥤q V where
  obj x := x
  map f := f.1

/-- The wide-subquiver inclusion prefunctor `PaperLib.WideSubquiver.inclusion H` acts as the
identity on vertices. -/
@[simp, grind =]
lemma inclusion_obj (H : WideSubquiver V) (x : H) : (inclusion H).obj x = x := by
  rfl

/-- The wide-subquiver inclusion prefunctor `PaperLib.WideSubquiver.inclusion H` forgets membership
on arrows. -/
@[simp, grind =]
lemma inclusion_map (H : WideSubquiver V) {a b : H} (f : a ⟶ b) : (inclusion H).map f = f.1 := by
  rfl

/-- Restricting arrows to a wide subquiver `H` can only decrease
`PaperLib.Quiver.maxPathLengthFrom`. -/
theorem maxPathLengthFrom_le (H : WideSubquiver V) (a : V) :
    PaperLib.Quiver.maxPathLengthFrom (V := H) a ≤ PaperLib.Quiver.maxPathLengthFrom (V := V) a :=
  PaperLib.Quiver.maxPathLengthFrom_le_map (inclusion H) a

/-- Restricting arrows to a wide subquiver `H` can only decrease `PaperLib.Quiver.maxPathLength`
between any pair of vertices. -/
theorem maxPathLength_le (H : WideSubquiver V) (a b : V) :
    PaperLib.Quiver.maxPathLength (V := H) a b ≤ PaperLib.Quiver.maxPathLength (V := V) a b :=
  PaperLib.Quiver.maxPathLength_le_map (inclusion H) a b

/-- A vertex predicate $P : V \to \mathrm{Prop}$ is step-invariant with respect to a wide subquiver
$H$ if $P(a)$ and $e \in H(a, b)$ imply $P(b)$. -/
def IsStepInvariant (H : WideSubquiver V) (P : V → Prop) : Prop :=
  ∀ ⦃a b : V⦄ ⦃e : a ⟶ b⦄, e ∈ H a b → P a → P b

/-- Definitional equality for `PaperLib.WideSubquiver.IsStepInvariant`. -/
lemma isStepInvariant_def (H : WideSubquiver V) (P : V → Prop) :
    IsStepInvariant H P = ∀ ⦃a b : V⦄ ⦃e : a ⟶ b⦄, e ∈ H a b → P a → P b := by
  rfl

/-- Unfolding equivalence characterizing `PaperLib.WideSubquiver.IsStepInvariant`. -/
@[grind =]
lemma isStepInvariant_iff {H : WideSubquiver V} {P : V → Prop} :
    IsStepInvariant H P ↔ ∀ ⦃a b : V⦄ ⦃e : a ⟶ b⦄, e ∈ H a b → P a → P b := by
  rfl

/-- `H`-invariance of $P$ on $V$ is equivalent to `PaperLib.Quiver.IsStepInvariant` on $H$ viewed as
a quiver in its own right. -/
theorem isStepInvariant_iff_quiver {H : WideSubquiver V} {P : V → Prop} :
    IsStepInvariant H P ↔ PaperLib.Quiver.IsStepInvariant (V := H) (fun x : H ↦ P x) :=
  ⟨fun hP ↦ by intro a b e ha; exact hP e.2 ha,
    fun hP ↦ by intro a b e he ha; exact hP ⟨e, he⟩ ha⟩

/-- An `H`-invariant predicate persists along arbitrary directed paths in `H`. -/
theorem IsStepInvariant.of_path {H : WideSubquiver V} {P : V → Prop} (hP : IsStepInvariant H P)
    {a b : H} (p : @Quiver.Path H _ a b) (ha : P a) : P b :=
  (isStepInvariant_iff_quiver.mp hP).of_path p ha

/-- Along any directed path in `H` starting at a vertex satisfying `P`, an `H`-invariant predicate
`P` holds at every visited vertex in `p.vertices`. -/
theorem IsStepInvariant.mem_vertices {H : WideSubquiver V} {P : V → Prop}
    (hP : IsStepInvariant H P) {a b : H} (p : @Quiver.Path H _ a b) (ha : P a)
    {w : H} (hw : w ∈ p.vertices) : P w :=
  (isStepInvariant_iff_quiver.mp hP).mem_vertices p ha hw

end InclusionAndInvariance

end PaperLib.WideSubquiver

namespace PaperLib.Quiver

open _root_.Quiver

universe u u₁ u₂ u₃ v v₁ v₂ v₃

/-- Every predicate that is forward step-invariant on the ambient quiver $V$ is step-invariant on
any wide subquiver $H$ of $V$. -/
theorem IsStepInvariant.wideSubquiver {V : Type u} [Quiver.{v} V] {P : V → Prop}
    (hP : IsStepInvariant P) (H : WideSubquiver V) :
    PaperLib.WideSubquiver.IsStepInvariant H P := by
  intro a b e _ ha
  exact hP e ha

section Simulation

/-- A binary relation $R : U \to V \to \mathrm{Prop}$ between quivers is a step simulation if every
outgoing arrow $u \longrightarrow u'$ from a pair $(u, v)$ satisfying $R(u, v)$ lifts to some
outgoing arrow $v \longrightarrow v'$ with $R(u', v')$. -/
def IsStepSimulation {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    (R : U → V → Prop) : Prop :=
  ∀ ⦃u u' : U⦄ ⦃v : V⦄, R u v → (u ⟶ u') → ∃ v' : V, Nonempty (v ⟶ v') ∧ R u' v'

/-- Definitional equality for `PaperLib.Quiver.IsStepSimulation`. -/
lemma isStepSimulation_def {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    (R : U → V → Prop) :
    IsStepSimulation R =
      ∀ ⦃u u' : U⦄ ⦃v : V⦄, R u v → (u ⟶ u') → ∃ v' : V, Nonempty (v ⟶ v') ∧ R u' v' := by
  rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsStepSimulation`. -/
@[grind =]
lemma isStepSimulation_iff {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {R : U → V → Prop} :
    IsStepSimulation R ↔
      ∀ ⦃u u' : U⦄ ⦃v : V⦄, R u v → (u ⟶ u') → ∃ v' : V, Nonempty (v ⟶ v') ∧ R u' v' := by
  rfl

/-- The equality relation `@Eq V` on any quiver $V$ is a step simulation. -/
theorem isStepSimulation_eq (V : Type u) [Quiver.{v} V] :
    IsStepSimulation (@Eq V) := by
  rintro u u' v rfl e
  exact ⟨u', ⟨e⟩, rfl⟩

/-- Relational composition `Relation.Comp R S` of step simulations $R : U \to V \to \mathrm{Prop}$
and $S : V \to W \to \mathrm{Prop}$ is a step simulation. -/
theorem IsStepSimulation.comp {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {W : Type u₃} [Quiver.{v₃} W] {R : U → V → Prop} {S : V → W → Prop}
    (hR : IsStepSimulation R) (hS : IsStepSimulation S) :
    IsStepSimulation (Relation.Comp R S) := by
  rintro u u' w ⟨v, hruv, hsvw⟩ e₁
  obtain ⟨v', ⟨e₂⟩, hru'v'⟩ := hR hruv e₁
  obtain ⟨w', he₃, hsv'w'⟩ := hS hsvw e₂
  exact ⟨w', he₃, v', hru'v', hsv'w'⟩

/-- The graph `(u, v) ↦ F.obj u = v` of any quiver prefunctor `F : U ⥤q V` is a step simulation. -/
theorem isStepSimulation_graph_prefunctor {U : Type u₁} [Quiver.{v₁} U]
    {V : Type u₂} [Quiver.{v₂} V] (F : U ⥤q V) :
    IsStepSimulation (fun (u : U) (v : V) ↦ F.obj u = v) := by
  rintro u u' v rfl e
  exact ⟨F.obj u', ⟨F.map e⟩, rfl⟩

/-- Equal-length path lifting: if $R$ is a step simulation and $R(u, v)$ holds, every directed path
$p : \mathrm{Path}\, u\, u'$ lifts to a directed path $q : \mathrm{Path}\, v\, v'$ of the same
length with $R(u', v')$. -/
theorem IsStepSimulation.exists_path_of_path {U : Type u₁} [Quiver.{v₁} U]
    {V : Type u₂} [Quiver.{v₂} V] {R : U → V → Prop} (hR : IsStepSimulation R)
    {u : U} {v : V} (huv : R u v) {u' : U} (p : Path u u') :
    ∃ (v' : V) (q : Path v v'), q.length = p.length ∧ R u' v' := by
  induction p with
  | nil => exact ⟨v, Path.nil, rfl, huv⟩
  | @cons u₁ u₂ p₀ e ih =>
    obtain ⟨v₁, q₀, hlen, hru₁v₁⟩ := ih
    obtain ⟨v₂, ⟨e'⟩, hru₂v₂⟩ := hR hru₁v₁ e
    refine ⟨v₂, q₀.cons e', ?_, hru₂v₂⟩
    rw [Path.length_cons, hlen, Path.length_cons]

/-- Extremal path-length monotonicity: if $R$ is a step simulation and $R(u, v)$ holds, then
$\mathrm{maxPathLengthFrom}(u) \le \mathrm{maxPathLengthFrom}(v)$ in $\mathbb{N}_\infty$. -/
theorem IsStepSimulation.maxPathLengthFrom_le {U : Type u₁} [Quiver.{v₁} U]
    {V : Type u₂} [Quiver.{v₂} V] {R : U → V → Prop} (hR : IsStepSimulation R)
    {u : U} {v : V} (huv : R u v) :
    maxPathLengthFrom u ≤ maxPathLengthFrom v := by
  rw [maxPathLengthFrom_le_iff]
  intro u' p
  obtain ⟨v', q, hlen, -⟩ := hR.exists_path_of_path huv p
  rw [← hlen]
  exact length_le_maxPathLengthFrom q

/-- A binary relation $R : U \to V \to \mathrm{Prop}$ between quivers is a step bisimulation if
both $R$ and its converse `Function.swap R` are step simulations. -/
def IsStepBisimulation {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    (R : U → V → Prop) : Prop :=
  IsStepSimulation R ∧ IsStepSimulation (Function.swap R)

/-- Definitional equality for `PaperLib.Quiver.IsStepBisimulation`. -/
lemma isStepBisimulation_def {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    (R : U → V → Prop) :
    IsStepBisimulation R = (IsStepSimulation R ∧ IsStepSimulation (Function.swap R)) := by
  rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsStepBisimulation`. -/
@[simp, grind =]
lemma isStepBisimulation_iff {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {R : U → V → Prop} :
    IsStepBisimulation R ↔ IsStepSimulation R ∧ IsStepSimulation (Function.swap R) := by
  rfl

/-- Forward step-simulation half of a step bisimulation. -/
lemma IsStepBisimulation.left {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {R : U → V → Prop} (hR : IsStepBisimulation R) : IsStepSimulation R := hR.1

/-- Converse step-simulation half of a step bisimulation. -/
lemma IsStepBisimulation.right {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {R : U → V → Prop} (hR : IsStepBisimulation R) : IsStepSimulation (Function.swap R) := hR.2

/-- Symmetry of step bisimulations under `Function.swap`. -/
theorem IsStepBisimulation.symm {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {R : U → V → Prop} (hR : IsStepBisimulation R) :
    IsStepBisimulation (Function.swap R) :=
  ⟨hR.2, hR.1⟩

/-- The equality relation `@Eq V` on any quiver $V$ is a step bisimulation. -/
theorem isStepBisimulation_eq (V : Type u) [Quiver.{v} V] :
    IsStepBisimulation (@Eq V) := by
  refine ⟨isStepSimulation_eq V, ?_⟩
  rintro u u' v (rfl : v = u) e
  exact ⟨u', ⟨e⟩, rfl⟩

/-- Relational composition `Relation.Comp R S` of step bisimulations is a step bisimulation. -/
theorem IsStepBisimulation.comp {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
    {W : Type u₃} [Quiver.{v₃} W] {R : U → V → Prop} {S : V → W → Prop}
    (hR : IsStepBisimulation R) (hS : IsStepBisimulation S) :
    IsStepBisimulation (Relation.Comp R S) := by
  refine ⟨hR.1.comp hS.1, ?_⟩
  have hswap : Function.swap (Relation.Comp R S) =
      Relation.Comp (Function.swap S) (Function.swap R) := Relation.flip_comp
  rw [hswap]
  exact hS.2.comp hR.2

/-- Step bisimulations preserve `PaperLib.Quiver.maxPathLengthFrom`: if $R$ is a step bisimulation
and $R(u, v)$ holds, then $\mathrm{maxPathLengthFrom}(u) = \mathrm{maxPathLengthFrom}(v)$. -/
theorem IsStepBisimulation.maxPathLengthFrom_eq {U : Type u₁} [Quiver.{v₁} U]
    {V : Type u₂} [Quiver.{v₂} V] {R : U → V → Prop} (hR : IsStepBisimulation R)
    {u : U} {v : V} (huv : R u v) :
    maxPathLengthFrom u = maxPathLengthFrom v :=
  le_antisymm (hR.1.maxPathLengthFrom_le huv) (hR.2.maxPathLengthFrom_le huv)

end Simulation

end PaperLib.Quiver

namespace PaperLib.WideSubquiver

open _root_.Quiver _root_.WideSubquiver PaperLib.Quiver

universe u v

section ExchangeOptimality

variable {V : Type u} [Quiver.{v} V]

/-- A wide subquiver $H$ of $V$ is length-maximizing on a region $P : V \to \mathrm{Prop}$ if every
vertex $a$ satisfying $P(a)$ achieves the same `PaperLib.Quiver.maxPathLengthFrom` in $H$ as in
$V$. -/
def IsLengthMaximizingOn (H : WideSubquiver V) (P : V → Prop) : Prop :=
  ∀ a : V, P a →
    PaperLib.Quiver.maxPathLengthFrom (V := H) a = PaperLib.Quiver.maxPathLengthFrom (V := V) a

/-- Definitional equality for `PaperLib.WideSubquiver.IsLengthMaximizingOn`. -/
lemma isLengthMaximizingOn_def (H : WideSubquiver V) (P : V → Prop) :
    IsLengthMaximizingOn H P =
      (∀ a : V, P a →
        PaperLib.Quiver.maxPathLengthFrom (V := H) a =
          PaperLib.Quiver.maxPathLengthFrom (V := V) a) := by
  rfl

/-- Unfolding equivalence characterizing `PaperLib.WideSubquiver.IsLengthMaximizingOn`. -/
@[grind =]
lemma isLengthMaximizingOn_iff {H : WideSubquiver V} {P : V → Prop} :
    IsLengthMaximizingOn H P ↔
      ∀ a : V, P a →
        PaperLib.Quiver.maxPathLengthFrom (V := H) a =
          PaperLib.Quiver.maxPathLengthFrom (V := V) a := by
  rfl

/-- Antitone-in-region monotonicity: if $H$ is length-maximizing on $P$ and $P' \le P$, then $H$ is
length-maximizing on $P'$. -/
theorem IsLengthMaximizingOn.mono {H : WideSubquiver V} {P P' : V → Prop}
    (hH : IsLengthMaximizingOn H P) (hPP' : ∀ a : V, P' a → P a) :
    IsLengthMaximizingOn H P' :=
  fun a ha ↦ hH a (hPP' a ha)

/-- The full wide subquiver `⊤ : WideSubquiver V` is length-maximizing on every predicate `P`. -/
theorem isLengthMaximizingOn_top (P : V → Prop) :
    IsLengthMaximizingOn (⊤ : WideSubquiver V) P := by
  intro a _
  let liftTop : V ⥤q (⊤ : WideSubquiver V) :=
    { obj := fun x ↦ x
      map := fun f ↦ ⟨f, Set.mem_univ f⟩ }
  exact le_antisymm (maxPathLengthFrom_le (⊤ : WideSubquiver V) a)
    (PaperLib.Quiver.maxPathLengthFrom_le_map liftTop a)

/-- Exchange-to-simulation lifting: if $P$ is $H$-invariant, $R$ is a transitive step simulation on
$V$, and every $V$-arrow out of $P$ exchanges into an $H$-arrow whose target dominates the original
target under $R$, then $(u, v) \mapsto P(v) \land R(u, v)$ is a step simulation from $V$ to $H$. -/
theorem isStepSimulation_of_exchange {H : WideSubquiver V} {P : V → Prop} {R : V → V → Prop}
    (hP : IsStepInvariant H P) (hR : PaperLib.Quiver.IsStepSimulation R) [IsTrans V R]
    (hexch : ∀ ⦃a b : V⦄, P a → (a ⟶ b) → ∃ (b' : V) (e' : a ⟶ b'), e' ∈ H a b' ∧ R b b') :
    PaperLib.Quiver.IsStepSimulation (fun (u : V) (v : H) ↦ P v ∧ R u v) := by
  rintro u u' v ⟨hpv, hruv⟩ e
  obtain ⟨w, ⟨e₁⟩, hru'w⟩ := hR hruv e
  obtain ⟨v', e', he', hrwv'⟩ := hexch hpv e₁
  exact ⟨v', ⟨⟨e', he'⟩⟩, hP he' hpv, IsTrans.trans u' w v' hru'w hrwv'⟩

/-- Exchange-simulation optimality criterion: if $P$ is $H$-invariant, $R$ is a transitive step
simulation on $V$ that is reflexive on $P$, and every $V$-arrow out of $P$ exchanges into an
$H$-arrow up to $R$, then $H$ is length-maximizing on $P$. -/
theorem isLengthMaximizingOn_of_exchange {H : WideSubquiver V} {P : V → Prop} {R : V → V → Prop}
    (hP : IsStepInvariant H P) (hR : PaperLib.Quiver.IsStepSimulation R) [IsTrans V R]
    (hrefl : ∀ a : V, P a → R a a)
    (hexch : ∀ ⦃a b : V⦄, P a → (a ⟶ b) → ∃ (b' : V) (e' : a ⟶ b'), e' ∈ H a b' ∧ R b b') :
    IsLengthMaximizingOn H P := by
  have hsim := isStepSimulation_of_exchange hP hR hexch
  intro a ha
  exact le_antisymm (maxPathLengthFrom_le H a)
    (hsim.maxPathLengthFrom_le (v := (a : H)) ⟨ha, hrefl a ha⟩)

/-- Optimal invariant trajectory realization under one-step exchange: if $P(a)$ holds and
$\mathrm{maxPathLengthFrom}(a) \neq \top$ in $V$, then there exist a vertex $b$ and a path $p$ from
$a$ to $b$ in $H$ of length $\mathrm{maxPathLengthFrom}(a)$ such that $b$ is a sink in both $H$ and
$V$ and every vertex visited along $p$ satisfies $P$. -/
theorem exists_invariant_path_length_eq_of_exchange {H : WideSubquiver V} {P : V → Prop}
    {R : V → V → Prop} (hP : IsStepInvariant H P) (hR : PaperLib.Quiver.IsStepSimulation R)
    [IsTrans V R] (hrefl : ∀ a : V, P a → R a a)
    (hexch : ∀ ⦃a b : V⦄, P a → (a ⟶ b) → ∃ (b' : V) (e' : a ⟶ b'), e' ∈ H a b' ∧ R b b')
    {a : V} (ha : P a) (hfin : PaperLib.Quiver.maxPathLengthFrom (V := V) a ≠ ⊤) :
    ∃ (b : H) (p : @Quiver.Path H _ a b),
      (p.length : ℕ∞) = PaperLib.Quiver.maxPathLengthFrom (V := V) a ∧
        TauCeti.Quiver.IsSink (V := H) b ∧
        TauCeti.Quiver.IsSink (V := V) ((inclusion H).obj b) ∧
        ∀ w ∈ p.vertices, P w := by
  have hmax : PaperLib.Quiver.maxPathLengthFrom (V := H) a =
      PaperLib.Quiver.maxPathLengthFrom (V := V) a :=
    isLengthMaximizingOn_of_exchange hP hR hrefl hexch a ha
  have hfinH : PaperLib.Quiver.maxPathLengthFrom (V := H) (a : H) ≠ ⊤ := hmax.symm ▸ hfin
  obtain ⟨b, p, hp_len, hsinkH⟩ :=
    PaperLib.Quiver.exists_path_length_eq_and_isSink_of_ne_top (V := H) hfinH
  have hmem : ∀ w ∈ p.vertices, P w := fun w hw ↦ hP.mem_vertices p ha hw
  have hpb : P ((inclusion H).obj b) := hP.of_path p ha
  have hsinkV : TauCeti.Quiver.IsSink (V := V) ((inclusion H).obj b) := by
    refine (TauCeti.Quiver.isSink_iff (V := V) ((inclusion H).obj b)).mpr ?_
    intro c
    refine ⟨fun e ↦ ?_⟩
    obtain ⟨c', e', he', -⟩ := hexch hpb e
    exact (hsinkH.isEmpty_hom c').elim ⟨e', he'⟩
  exact ⟨b, p, hp_len.trans hmax, hsinkH, hsinkV, hmem⟩

/-- Identity-dominance specialization (`R = Eq`) of exchange optimality: if $P$ is $H$-invariant
and every $V$-arrow $a \longrightarrow b$ with $P(a)$ admits a parallel arrow in $H(a, b)$, then
$H$ is length-maximizing on $P$. -/
theorem isLengthMaximizingOn_of_exists_hom {H : WideSubquiver V} {P : V → Prop}
    (hP : IsStepInvariant H P)
    (hpar : ∀ ⦃a b : V⦄, P a → (a ⟶ b) → ∃ e' : a ⟶ b, e' ∈ H a b) :
    IsLengthMaximizingOn H P :=
  isLengthMaximizingOn_of_exchange (R := @Eq V) hP (PaperLib.Quiver.isStepSimulation_eq V)
    (by intro x _; rfl)
    (by intro x b hx e; obtain ⟨e', he'⟩ := hpar hx e; exact ⟨b, e', he', rfl⟩)

/-- Identity-dominance specialization (`R = Eq`) of optimal invariant trajectory realization. -/
theorem exists_invariant_path_length_eq_of_exists_hom {H : WideSubquiver V} {P : V → Prop}
    (hP : IsStepInvariant H P)
    (hpar : ∀ ⦃a b : V⦄, P a → (a ⟶ b) → ∃ e' : a ⟶ b, e' ∈ H a b)
    {a : V} (ha : P a) (hfin : PaperLib.Quiver.maxPathLengthFrom (V := V) a ≠ ⊤) :
    ∃ (b : H) (p : @Quiver.Path H _ a b),
      (p.length : ℕ∞) = PaperLib.Quiver.maxPathLengthFrom (V := V) a ∧
        TauCeti.Quiver.IsSink (V := H) b ∧
        TauCeti.Quiver.IsSink (V := V) ((inclusion H).obj b) ∧
        ∀ w ∈ p.vertices, P w :=
  exists_invariant_path_length_eq_of_exchange (R := @Eq V) hP
    (PaperLib.Quiver.isStepSimulation_eq V) (by intro x _; rfl)
    (by intro x b hx e; obtain ⟨e', he'⟩ := hpar hx e; exact ⟨b, e', he', rfl⟩) ha hfin

end ExchangeOptimality

end PaperLib.WideSubquiver

namespace PaperLib.Quiver

open _root_.Quiver

universe u v

section TightSubquiver

variable {V : Type u} [Quiver.{v} V]

/-- The $\Phi$-tight wide subquiver of $V$ associated to a function $\Phi : V \to \mathbb{N}$,
retaining precisely those arrows $e : a \longrightarrow b$ satisfying $\Phi(b) + 1 = \Phi(a)$. -/
def tightSubquiver (Φ : V → ℕ) : WideSubquiver V :=
  fun a b ↦ Set.ofPred (Function.const (a ⟶ b) (Φ b + 1 = Φ a))

/-- Definitional equality for `PaperLib.Quiver.tightSubquiver`. -/
lemma tightSubquiver_def (Φ : V → ℕ) :
    tightSubquiver Φ = fun a b ↦ Set.ofPred (Function.const (a ⟶ b) (Φ b + 1 = Φ a)) := by
  rfl

/-- Membership characterization for `PaperLib.Quiver.tightSubquiver`. -/
@[simp, grind =]
lemma mem_tightSubquiver_iff {Φ : V → ℕ} {a b : V} {e : a ⟶ b} :
    e ∈ tightSubquiver Φ a b ↔ Φ b + 1 = Φ a := by
  rfl

/-- Any function $\Phi : V \to \mathbb{N}$ restricts to an exact arrow grading on
`PaperLib.Quiver.tightSubquiver Φ`. -/
theorem isExactGrading_tightSubquiver (Φ : V → ℕ) :
    IsExactGrading (V := tightSubquiver Φ) Φ :=
  isExactGrading_iff.mpr fun _ _ e ↦ e.2

/-- Any function $\Phi : V \to \mathbb{N}$ is unit-step decreasing on
`PaperLib.Quiver.tightSubquiver Φ`. -/
theorem isStepDecreasing_tightSubquiver (Φ : V → ℕ) :
    IsStepDecreasing (V := tightSubquiver Φ) Φ :=
  (isExactGrading_tightSubquiver Φ).isStepDecreasing

/-- For every function $\Phi : V \to \mathbb{N}$, the wide subquiver
`PaperLib.Quiver.tightSubquiver Φ` is directed-acyclic (`TauCeti.Quiver.IsAcyclic`). -/
theorem isAcyclic_tightSubquiver (Φ : V → ℕ) :
    TauCeti.Quiver.IsAcyclic (tightSubquiver Φ) :=
  (isStepDecreasing_tightSubquiver Φ).isAcyclic

/-- For every function $\Phi : V \to \mathbb{N}$, the reverse arrow relation on
`PaperLib.Quiver.tightSubquiver Φ` is well-founded. -/
theorem wellFounded_hom_tightSubquiver (Φ : V → ℕ) :
    WellFounded (fun b a : tightSubquiver Φ ↦ Nonempty (a ⟶ b)) :=
  (isStepDecreasing_tightSubquiver Φ).wellFounded_hom

/-- Every directed path $p$ in `PaperLib.Quiver.tightSubquiver Φ` satisfies
$\Phi(b) + \mathrm{length}(p) = \Phi(a)$. -/
theorem tightSubquiver_path_add_length_eq {Φ : V → ℕ} {a b : tightSubquiver Φ}
    (p : Path a b) : Φ b + p.length = Φ a :=
  isTightPath_iff.mp ((isExactGrading_tightSubquiver Φ).isTightPath p)

/-- Any two directed paths in `PaperLib.Quiver.tightSubquiver Φ` sharing the same endpoints have
equal length. -/
theorem tightSubquiver_length_eq_length {Φ : V → ℕ} {a b : tightSubquiver Φ}
    (p q : Path a b) : p.length = q.length :=
  (isExactGrading_tightSubquiver Φ).length_eq_length p q

/-- For any function $\Phi : V \to \mathbb{N}$ and vertex $a \in V$, the maximum outgoing path
length from $a$ in `PaperLib.Quiver.tightSubquiver Φ` is bounded above by
$(\Phi(a) : \mathbb{N}_\infty)$. -/
theorem maxPathLengthFrom_tightSubquiver_le (Φ : V → ℕ) (a : V) :
    maxPathLengthFrom (V := tightSubquiver Φ) a ≤ (Φ a : ℕ∞) :=
  (isStepDecreasing_tightSubquiver Φ).maxPathLengthFrom_le (a : tightSubquiver Φ)

private lemma isLengthMaximizingInvariant_tightSubquiver_of_hasTightStep {Φ : V → ℕ}
    (htight : ∀ a : V, Φ a ≠ 0 → ∃ b : V, HasTightStep Φ a b) :
    IsLengthMaximizingInvariant (V := tightSubquiver Φ) Φ :=
  isLengthMaximizingInvariant_iff.mpr ⟨isStepDecreasing_tightSubquiver Φ, fun a ha ↦ by
    obtain ⟨b, hb⟩ := htight a ha
    obtain ⟨⟨e⟩, he⟩ := hasTightStep_iff.mp hb
    let bH : tightSubquiver Φ := b
    exact ⟨bH, hasTightStep_iff.mpr ⟨⟨⟨e, mem_tightSubquiver_iff.mpr he⟩⟩, he⟩⟩⟩

/-- If every vertex $a$ with $\Phi(a) \neq 0$ admits an outgoing $\Phi$-tight step in $V$, then
$\mathrm{maxPathLengthFrom}(a) = (\Phi(a) : \mathbb{N}_\infty)$ in
`PaperLib.Quiver.tightSubquiver Φ` for every $a \in V$. -/
theorem maxPathLengthFrom_tightSubquiver_eq {Φ : V → ℕ}
    (htight : ∀ a : V, Φ a ≠ 0 → ∃ b : V, HasTightStep Φ a b) (a : V) :
    maxPathLengthFrom (V := tightSubquiver Φ) a = (Φ a : ℕ∞) :=
  ((isLengthMaximizingInvariant_tightSubquiver_of_hasTightStep htight).coe_eq_maxPathLengthFrom
    (a : tightSubquiver Φ)).symm

/-- If $\Phi : V \to \mathbb{N}$ is a length-maximizing invariant on $V$, then $\Phi$ restricts to a
length-maximizing invariant on the tight wide subquiver `PaperLib.Quiver.tightSubquiver Φ`. -/
theorem IsLengthMaximizingInvariant.tightSubquiver {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) :
    IsLengthMaximizingInvariant (V := PaperLib.Quiver.tightSubquiver Φ) Φ :=
  isLengthMaximizingInvariant_tightSubquiver_of_hasTightStep fun a ha ↦
    hΦ.exists_hasTightStep_of_ne_zero (a := a) ha

/-- If $\Phi : V \to \mathbb{N}$ is a length-maximizing invariant on $V$, then a function
$\Psi : \mathrm{tightSubquiver}\, \Phi \to \mathbb{N}$ is a length-maximizing invariant on
`PaperLib.Quiver.tightSubquiver Φ` if and only if $\Psi = \Phi$. -/
theorem IsLengthMaximizingInvariant.isLengthMaximizingInvariant_tightSubquiver_iff {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) {Ψ : PaperLib.Quiver.tightSubquiver Φ → ℕ} :
    IsLengthMaximizingInvariant (V := PaperLib.Quiver.tightSubquiver Φ) Ψ ↔ Ψ = Φ :=
  ⟨fun hΨ ↦ hΨ.eq_of_isLengthMaximizingInvariant hΦ.tightSubquiver,
    fun h ↦ h ▸ hΦ.tightSubquiver⟩

/-- If $\Phi : V \to \mathbb{N}$ is a length-maximizing invariant on $V$, then $\Phi$ is the unique
length-maximizing invariant on `PaperLib.Quiver.tightSubquiver Φ`. -/
theorem IsLengthMaximizingInvariant.existsUnique_tightSubquiver {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) :
    ∃! Ψ : PaperLib.Quiver.tightSubquiver Φ → ℕ,
      IsLengthMaximizingInvariant (V := PaperLib.Quiver.tightSubquiver Φ) Ψ :=
  ⟨Φ, hΦ.tightSubquiver, fun Ψ hΨ ↦
    hΨ.eq_of_isLengthMaximizingInvariant (Φ₁ := Ψ) hΦ.tightSubquiver⟩

/-- If $\Phi : V \to \mathbb{N}$ is a length-maximizing invariant on $V$, then the maximum outgoing
path length from any vertex $a \in V$ in `PaperLib.Quiver.tightSubquiver Φ` equals
$(\Phi(a) : \mathbb{N}_\infty)$. -/
theorem IsLengthMaximizingInvariant.maxPathLengthFrom_tightSubquiver_eq {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) (a : V) :
    maxPathLengthFrom (V := PaperLib.Quiver.tightSubquiver Φ) a = (Φ a : ℕ∞) :=
  (hΦ.tightSubquiver.coe_eq_maxPathLengthFrom (a : PaperLib.Quiver.tightSubquiver Φ)).symm

/-- Global length-maximality of the tight wide subquiver of a length-maximizing invariant: if
$\Phi : V \to \mathbb{N}$ is a length-maximizing invariant on $V$, then
`PaperLib.Quiver.tightSubquiver Φ` is globally length-maximizing on `Function.const V True`. -/
theorem IsLengthMaximizingInvariant.isLengthMaximizingOn_tightSubquiver {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) :
    PaperLib.WideSubquiver.IsLengthMaximizingOn (PaperLib.Quiver.tightSubquiver Φ)
      (Function.const V True) := by
  intro a _
  exact (hΦ.maxPathLengthFrom_tightSubquiver_eq a).trans (hΦ.coe_eq_maxPathLengthFrom a)

/-- Global length-maximality of the tight wide subquiver: if $\Phi : V \to \mathbb{N}$ is unit-step
decreasing on $V$ and every vertex $a$ with $\Phi(a) \neq 0$ admits an outgoing $\Phi$-tight step,
then `PaperLib.Quiver.tightSubquiver Φ` is globally length-maximizing on
`Function.const V True`. -/
theorem isLengthMaximizingOn_tightSubquiver {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    (htight : ∀ a : V, Φ a ≠ 0 → ∃ b : V, HasTightStep Φ a b) :
    PaperLib.WideSubquiver.IsLengthMaximizingOn (tightSubquiver Φ) (Function.const V True) :=
  (isLengthMaximizingInvariant_iff.mpr ⟨hΦ, htight⟩).isLengthMaximizingOn_tightSubquiver

end TightSubquiver

end PaperLib.Quiver

section SeparationWitnesses

/-- Finite three-vertex quiver `Fin 3` with arrows $2 \to 1 \to 0$ and shortcut $2 \to 0$, placed in
`Type` so `WideSubquiver` applies directly. -/
private structure ShortcutQuiver3 where
  val : Fin 3
  deriving DecidableEq

private instance instQuiverShortcutQuiver3 : Quiver.{0} ShortcutQuiver3 where
  Hom a b := PLift (b.val < a.val)

private instance instNontrivialShortcutQuiver3 : Nontrivial ShortcutQuiver3 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private instance instFiniteShortcutQuiver3 : Finite ShortcutQuiver3 :=
  Finite.of_injective ShortcutQuiver3.val fun a b h ↦ by cases a; cases b; cases h; rfl

private def sq3Phi (x : ShortcutQuiver3) : ℕ := x.val.1

private lemma isStepDecreasing_sq3Phi : PaperLib.Quiver.IsStepDecreasing sq3Phi :=
  PaperLib.Quiver.isStepDecreasing_iff.mpr fun _ _ e ↦ e.down

private lemma hasTightStep_sq3Phi (a : ShortcutQuiver3) (ha : sq3Phi a ≠ 0) :
    ∃ b : ShortcutQuiver3, PaperLib.Quiver.HasTightStep sq3Phi a b := by
  rcases a with ⟨⟨v, hv⟩⟩
  match v with
  | 0 => exact absurd rfl ha
  | 1 =>
    exact ⟨⟨0⟩, PaperLib.Quiver.hasTightStep_iff.mpr ⟨⟨⟨Nat.zero_lt_one⟩⟩, rfl⟩⟩
  | 2 =>
    exact ⟨⟨1⟩, PaperLib.Quiver.hasTightStep_iff.mpr ⟨⟨⟨Nat.lt_succ_self 1⟩⟩, rfl⟩⟩

private lemma isLengthMaximizingInvariant_sq3Phi :
    PaperLib.Quiver.IsLengthMaximizingInvariant sq3Phi :=
  PaperLib.Quiver.isLengthMaximizingInvariant_iff.mpr
    ⟨isStepDecreasing_sq3Phi, hasTightStep_sq3Phi⟩

private noncomputable def shortcutOnlySubquiver : WideSubquiver ShortcutQuiver3 :=
  fun a b ↦ Set.ofPred (Function.const (a ⟶ b) (a = ⟨2⟩ ∧ b = ⟨0⟩))

private lemma isSink_zero_shortcutOnly :
    TauCeti.Quiver.IsSink (V := shortcutOnlySubquiver)
      ((⟨0⟩ : ShortcutQuiver3) : shortcutOnlySubquiver) :=
  (TauCeti.Quiver.isSink_iff (V := shortcutOnlySubquiver)
    ((⟨0⟩ : ShortcutQuiver3) : shortcutOnlySubquiver)).mpr fun b ↦
      ⟨fun e ↦ by cases e.2.1⟩

private lemma maxPathLengthFrom_two_shortcutQuiver3 :
    PaperLib.Quiver.maxPathLengthFrom (V := ShortcutQuiver3) ⟨2⟩ = 2 :=
  (isLengthMaximizingInvariant_sq3Phi.coe_eq_maxPathLengthFrom ⟨2⟩).symm

namespace PaperLib.WideSubquiver

open _root_.Quiver _root_.WideSubquiver

/-- Nontrivial finite separation witness for `PaperLib.WideSubquiver.IsStepInvariant`: on `Fin 3`
($2 \to 1 \to 0$ with shortcut $2 \to 0$) and the shortcut-only wide subquiver $H$, the proper
nonempty predicate `x = 2 ∨ x = 0` is $H$-invariant without being ambient step-invariant, whereas
the nonempty predicate `x = 2` fails $H$-invariance. -/
theorem exists_nontrivial_isStepInvariant_and_not_isStepInvariant :
    ∃ (V : Type) (inst : Quiver.{0} V) (H : @WideSubquiver V inst) (P₁ P₂ : V → Prop),
      Nontrivial V ∧ Finite V ∧
        (∃ a : V, P₁ a) ∧ (∃ b : V, ¬ P₁ b) ∧
        @IsStepInvariant V inst H P₁ ∧ ¬ @PaperLib.Quiver.IsStepInvariant V inst P₁ ∧
        (∃ a : V, P₂ a) ∧ ¬ @IsStepInvariant V inst H P₂ := by
  refine ⟨ShortcutQuiver3, inferInstance, shortcutOnlySubquiver,
    fun x ↦ x = ⟨2⟩ ∨ x = ⟨0⟩, fun x ↦ x = ⟨2⟩, inferInstance, inferInstance,
    ⟨⟨2⟩, Or.inl rfl⟩, ⟨⟨1⟩, by decide⟩, ?_, ?_, ⟨⟨2⟩, rfl⟩, ?_⟩
  · rintro a b e ⟨-, rfl⟩ -
    exact Or.inr rfl
  · intro hP
    let e21 : (⟨2⟩ : ShortcutQuiver3) ⟶ ⟨1⟩ := ⟨Nat.lt_succ_self 1⟩
    rcases hP e21 (Or.inl rfl) with h | h <;> cases h
  · intro hP
    let e20 : (⟨2⟩ : ShortcutQuiver3) ⟶ ⟨0⟩ := ⟨Nat.zero_lt_two⟩
    have h0 : (⟨0⟩ : ShortcutQuiver3) = ⟨2⟩ := hP (e := e20) ⟨rfl, rfl⟩ rfl
    cases h0

/-- Nontrivial proper length-maximizing wide subquiver witness: on `Fin 3` with arrows
$2 \to 1 \to 0$ and shortcut $2 \to 0$, `PaperLib.Quiver.tightSubquiver` drops the shortcut arrow
(`H ≠ ⊤`), yet satisfies `PaperLib.WideSubquiver.IsLengthMaximizingOn H (Function.const V True)`
with positive maximum outgoing path length. -/
theorem exists_nontrivial_proper_isLengthMaximizingOn :
    ∃ (V : Type) (inst : Quiver.{0} V) (H : @WideSubquiver V inst),
      Nontrivial V ∧ Finite V ∧ H ≠ ⊤ ∧
        @IsLengthMaximizingOn V inst H (Function.const V True) ∧
        ∃ a : V, 0 < @PaperLib.Quiver.maxPathLengthFrom V inst a := by
  refine ⟨ShortcutQuiver3, inferInstance, PaperLib.Quiver.tightSubquiver sq3Phi,
    inferInstance, inferInstance, ?_,
    isLengthMaximizingInvariant_sq3Phi.isLengthMaximizingOn_tightSubquiver,
    ⟨2⟩, ?_⟩
  · intro htop
    let e20 : (⟨2⟩ : ShortcutQuiver3) ⟶ ⟨0⟩ := ⟨Nat.zero_lt_two⟩
    have hmem : e20 ∈ PaperLib.Quiver.tightSubquiver sq3Phi ⟨2⟩ ⟨0⟩ := by
      rw [htop]
      trivial
    rw [PaperLib.Quiver.mem_tightSubquiver_iff] at hmem
    cases hmem
  · rw [maxPathLengthFrom_two_shortcutQuiver3]
    decide

/-- Nontrivial non-length-maximizing wide subquiver witness: on `Fin 3` with arrows
$2 \to 1 \to 0$ and shortcut $2 \to 0$, the wide subquiver keeping only the shortcut arrow
$2 \to 0$ is nonempty (`H ≠ ⊥`), length-maximizing on the step-invariant sink predicate
`fun x ↦ x = 0`, yet fails global length-maximality
`PaperLib.WideSubquiver.IsLengthMaximizingOn H (Function.const V True)`. -/
theorem exists_nontrivial_not_isLengthMaximizingOn :
    ∃ (V : Type) (inst : Quiver.{0} V) (H : @WideSubquiver V inst) (P : V → Prop),
      Nontrivial V ∧ Finite V ∧ H ≠ ⊥ ∧
        @PaperLib.Quiver.IsStepInvariant V inst P ∧
        @IsLengthMaximizingOn V inst H P ∧
        ¬ @IsLengthMaximizingOn V inst H (Function.const V True) := by
  refine ⟨ShortcutQuiver3, inferInstance, shortcutOnlySubquiver, fun x ↦ x = ⟨0⟩,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hbot
    let e20 : (⟨2⟩ : ShortcutQuiver3) ⟶ ⟨0⟩ := ⟨Nat.zero_lt_two⟩
    have hmem : e20 ∈ shortcutOnlySubquiver ⟨2⟩ ⟨0⟩ := ⟨rfl, rfl⟩
    rw [hbot] at hmem
    exact hmem
  · rintro a b e rfl
    exact absurd e.down (Nat.not_lt_zero b.val.1)
  · rintro a rfl
    have hsinkV : TauCeti.Quiver.IsSink (V := ShortcutQuiver3) ⟨0⟩ :=
      isStepDecreasing_sq3Phi.isSink_of_eq_zero rfl
    rw [PaperLib.Quiver.maxPathLengthFrom_eq_zero_of_isSink (V := shortcutOnlySubquiver)
        isSink_zero_shortcutOnly,
      PaperLib.Quiver.maxPathLengthFrom_eq_zero_of_isSink (V := ShortcutQuiver3) hsinkV]
  · intro hglob
    have h2 := hglob ⟨2⟩ trivial
    let twoH : shortcutOnlySubquiver := (⟨2⟩ : ShortcutQuiver3)
    have hpath_le : ∀ (b : shortcutOnlySubquiver) (p : Quiver.Path twoH b),
        p.length ≤ 1 := by
      intro b p
      cases p with
      | nil => exact Nat.zero_le 1
      | cons q f =>
        cases q with
        | nil => exact le_rfl
        | cons r g =>
          have htarget : (inclusion shortcutOnlySubquiver).obj _ = ⟨0⟩ := g.2.2
          exact False.elim (by cases f.2.1.symm.trans htarget)
    have hle1 : PaperLib.Quiver.maxPathLengthFrom (V := shortcutOnlySubquiver) ⟨2⟩ ≤ 1 := by
      refine (PaperLib.Quiver.maxPathLengthFrom_le_iff (V := shortcutOnlySubquiver)
        (a := ((⟨2⟩ : ShortcutQuiver3) : shortcutOnlySubquiver))).mpr ?_
      intro b p
      exact Nat.cast_le.mpr (hpath_le b p)
    rw [h2, maxPathLengthFrom_two_shortcutQuiver3] at hle1
    exact absurd hle1 (by decide)

end PaperLib.WideSubquiver

namespace PaperLib.Quiver

open _root_.Quiver

private def slackPhi (x : ShortcutQuiver3) : ℕ :=
  match x.val.1 with
  | 0 => 0
  | 1 => 1
  | _ => 3

private lemma isStepDecreasing_slackPhi : IsStepDecreasing slackPhi := by
  rw [isStepDecreasing_iff]
  rintro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ⟨hab⟩
  have hab' : b < a := hab
  match a, b with
  | 0, b => exact absurd hab' (Nat.not_lt_zero b)
  | 1, 0 => exact le_rfl
  | 1, b + 1 => omega
  | 2, 0 => exact Nat.le_succ_of_le (Nat.le_succ 1)
  | 2, 1 => exact Nat.le_succ 2
  | 2, b + 2 => omega
  | a + 3, b => omega

/-- Sharpness of the tight-step availability hypothesis in
`PaperLib.Quiver.isLengthMaximizingOn_tightSubquiver`: on `Fin 3` ($2 \to 1 \to 0$ and $2 \to 0$),
the step-decreasing potential $\Psi(2) = 3, \Psi(1) = 1, \Psi(0) = 0$ has `tightSubquiver Ψ`
length-maximizing on $\{0, 1\}$, yet `tightSubquiver Ψ` fails global length-maximality at $2$. -/
theorem exists_nontrivial_tightSubquiver_not_isLengthMaximizingOn :
    ∃ (V : Type) (inst : Quiver.{0} V) (Ψ : V → ℕ) (P : V → Prop),
      Nontrivial V ∧ Finite V ∧ @IsStepDecreasing V inst Ψ ∧
        (∃ a : V, P a ∧ 0 < @maxPathLengthFrom V inst a) ∧
        @PaperLib.WideSubquiver.IsLengthMaximizingOn V inst (@tightSubquiver V inst Ψ) P ∧
        ¬ @PaperLib.WideSubquiver.IsLengthMaximizingOn V inst (@tightSubquiver V inst Ψ)
          (Function.const V True) := by
  refine ⟨ShortcutQuiver3, inferInstance, slackPhi, fun x ↦ x.val.1 ≤ 1,
    inferInstance, inferInstance, isStepDecreasing_slackPhi, ?_, ?_, ?_⟩
  · refine ⟨⟨1⟩, by decide, ?_⟩
    rw [← isLengthMaximizingInvariant_sq3Phi.coe_eq_maxPathLengthFrom ⟨1⟩]
    decide
  · intro a ha
    rcases a with ⟨⟨v, hv⟩⟩
    have hv_le : v ≤ 1 := ha
    match v with
    | 0 =>
      have ha0 : (⟨⟨0, hv⟩⟩ : ShortcutQuiver3) = ⟨0⟩ := rfl
      rw [ha0]
      have hsinkV : TauCeti.Quiver.IsSink (V := ShortcutQuiver3) ⟨0⟩ :=
        isStepDecreasing_slackPhi.isSink_of_eq_zero rfl
      have hsinkH : TauCeti.Quiver.IsSink (V := tightSubquiver slackPhi)
          ((⟨0⟩ : ShortcutQuiver3) : tightSubquiver slackPhi) :=
        (isStepDecreasing_tightSubquiver slackPhi).isSink_of_eq_zero rfl
      rw [maxPathLengthFrom_eq_zero_of_isSink (V := tightSubquiver slackPhi) hsinkH,
        maxPathLengthFrom_eq_zero_of_isSink (V := ShortcutQuiver3) hsinkV]
    | 1 =>
      have ha1 : (⟨⟨1, hv⟩⟩ : ShortcutQuiver3) = ⟨1⟩ := rfl
      rw [ha1]
      have hleH := maxPathLengthFrom_tightSubquiver_le slackPhi ⟨1⟩
      have hgeH : (1 : ℕ∞) ≤ maxPathLengthFrom (V := tightSubquiver slackPhi) ⟨1⟩ := by
        let oneH : tightSubquiver slackPhi := (⟨1⟩ : ShortcutQuiver3)
        let zeroH : tightSubquiver slackPhi := (⟨0⟩ : ShortcutQuiver3)
        let e10 : oneH ⟶ zeroH := ⟨⟨Nat.zero_lt_one⟩, rfl⟩
        have hlen := length_le_maxPathLengthFrom e10.toPath
        rwa [Path.length_toPath, Nat.cast_one] at hlen
      have hV := isLengthMaximizingInvariant_sq3Phi.coe_eq_maxPathLengthFrom ⟨1⟩
      exact (le_antisymm hleH hgeH).trans hV
    | v + 2 => omega
  · intro hglob
    have h2 := hglob ⟨2⟩ trivial
    have hsink2 : TauCeti.Quiver.IsSink (V := tightSubquiver slackPhi)
        ((⟨2⟩ : ShortcutQuiver3) : tightSubquiver slackPhi) := by
      refine (TauCeti.Quiver.isSink_iff (V := tightSubquiver slackPhi)
        ((⟨2⟩ : ShortcutQuiver3) : tightSubquiver slackPhi)).mpr ?_
      rintro ⟨⟨b, hb⟩⟩
      refine ⟨fun ⟨⟨hab⟩, htight⟩ ↦ ?_⟩
      have hab' : b < 2 := hab
      match b with
      | 0 => cases htight
      | 1 => cases htight
      | b + 2 => omega
    rw [maxPathLengthFrom_eq_zero_of_isSink (V := tightSubquiver slackPhi) hsink2,
      maxPathLengthFrom_two_shortcutQuiver3] at h2
    cases h2

/-- Nontrivial finite separation witness for `PaperLib.Quiver.IsStepInvariant`: on `Fin 3`
($2 \to 1 \to 0$ with shortcut $2 \to 0$), the proper nonempty sublevel predicate `x ≤ 1` is
forward step-invariant whereas the nonempty predicate `x = 2` is not. -/
theorem exists_nontrivial_isStepInvariant_and_not_isStepInvariant :
    ∃ (V : Type) (inst : Quiver.{0} V) (P₁ P₂ : V → Prop),
      Nontrivial V ∧ Finite V ∧
        (∃ a : V, P₁ a) ∧ (∃ b : V, ¬ P₁ b) ∧ @IsStepInvariant V inst P₁ ∧
        (∃ a : V, P₂ a) ∧ ¬ @IsStepInvariant V inst P₂ := by
  refine ⟨ShortcutQuiver3, inferInstance, fun x ↦ x.val.1 ≤ 1, fun x ↦ x = ⟨2⟩,
    inferInstance, inferInstance, ⟨⟨0⟩, by decide⟩, ⟨⟨2⟩, by decide⟩,
    isStepDecreasing_sq3Phi.isStepInvariant_le 1, ⟨⟨2⟩, rfl⟩, ?_⟩
  intro hP
  let e21 : (⟨2⟩ : ShortcutQuiver3) ⟶ ⟨1⟩ := ⟨Nat.lt_succ_self 1⟩
  have h1 : (⟨1⟩ : ShortcutQuiver3) = ⟨2⟩ := hP e21 rfl
  cases h1

/-- Finite three-vertex fork quiver on `Fin 3` with arrows $0 \to 2$ and $1 \to 2$. -/
private structure ForkQuiver3 where
  val : Fin 3
  deriving DecidableEq

private instance instQuiverForkQuiver3 : Quiver.{0} ForkQuiver3 where
  Hom a b := PLift (a.val.1 < 2 ∧ b.val.1 = 2)

private instance instNontrivialForkQuiver3 : Nontrivial ForkQuiver3 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private instance instFiniteForkQuiver3 : Finite ForkQuiver3 :=
  Finite.of_injective ForkQuiver3.val fun a b h ↦ by cases a; cases b; cases h; rfl

/-- Nontrivial finite separation witness for `PaperLib.Quiver.IsStepSimulation`: on `Fin 3`
($2 \to 1 \to 0$ with shortcut $2 \to 0$), the non-diagonal relation $u \le v$ is a step simulation
(not a bisimulation), whereas its converse $v \le u$ is nonempty yet fails to be a step
simulation. -/
theorem exists_nontrivial_isStepSimulation_and_not_isStepSimulation :
    ∃ (V : Type) (inst : Quiver.{0} V) (R₁ R₂ : V → V → Prop),
      Nontrivial V ∧ Finite V ∧
        (∃ a b : V, Nonempty (@_root_.Quiver.Hom V inst a b)) ∧
        (∃ u v : V, u ≠ v ∧ R₁ u v) ∧ @IsStepSimulation V inst V inst R₁ ∧
        (∃ u v : V, R₂ u v) ∧ ¬ @IsStepSimulation V inst V inst R₂ := by
  let R₁ : ShortcutQuiver3 → ShortcutQuiver3 → Prop := fun u v ↦ sq3Phi u ≤ sq3Phi v
  let R₂ : ShortcutQuiver3 → ShortcutQuiver3 → Prop := fun u v ↦ sq3Phi v ≤ sq3Phi u
  let e10 : (⟨1⟩ : ShortcutQuiver3) ⟶ ⟨0⟩ := ⟨Nat.zero_lt_one⟩
  refine ⟨ShortcutQuiver3, inferInstance, R₁, R₂, inferInstance, inferInstance,
    ⟨⟨1⟩, ⟨0⟩, ⟨e10⟩⟩, ⟨⟨0⟩, ⟨1⟩, by decide, Nat.zero_le 1⟩, ?_,
    ⟨⟨1⟩, ⟨0⟩, Nat.zero_le 1⟩, ?_⟩
  · intro u u' v huv e
    have he : u'.val.1 < u.val.1 := e.down
    have hlt : u'.val < v.val := Nat.lt_of_lt_of_le he huv
    exact ⟨u', ⟨⟨hlt⟩⟩, le_rfl⟩
  · intro hsim
    obtain ⟨v', ⟨e'⟩, -⟩ := hsim (u := ⟨1⟩) (u' := ⟨0⟩) (v := ⟨0⟩) (Nat.zero_le 1) e10
    exact Nat.not_lt_zero v'.val.1 e'.down

/-- Nontrivial finite separation witness for `PaperLib.Quiver.IsStepBisimulation`: on the `Fin 3`
fork quiver ($0 \to 2$ and $1 \to 2$), the non-diagonal, non-universal equivalence `u = 2 ↔ v = 2`
is a step bisimulation, whereas the order relation $v \le u$ is a step simulation that fails to be
a step bisimulation. -/
theorem exists_nontrivial_isStepBisimulation_and_not_isStepBisimulation :
    ∃ (V : Type) (inst : Quiver.{0} V) (R₁ R₂ : V → V → Prop),
      Nontrivial V ∧ Finite V ∧
        (∃ a b : V, Nonempty (@_root_.Quiver.Hom V inst a b)) ∧
        (∃ u v : V, u ≠ v ∧ R₁ u v) ∧ (∃ u v : V, ¬ R₁ u v) ∧
        @IsStepBisimulation V inst V inst R₁ ∧
        @IsStepSimulation V inst V inst R₂ ∧ ¬ @IsStepBisimulation V inst V inst R₂ := by
  let R₁ : ForkQuiver3 → ForkQuiver3 → Prop := fun u v ↦ u.val.1 = 2 ↔ v.val.1 = 2
  let R₂ : ForkQuiver3 → ForkQuiver3 → Prop := fun u v ↦ v.val.1 ≤ u.val.1
  let e02 : (⟨0⟩ : ForkQuiver3) ⟶ ⟨2⟩ := ⟨⟨by decide, rfl⟩⟩
  have hsim₁ : IsStepSimulation R₁ := by
    intro u u' v huv e
    have hu : u.val.1 < 2 := e.down.1
    have hu' : u'.val.1 = 2 := e.down.2
    have hv : v.val.1 < 2 := by
      have hv_lt : v.val.1 < 3 := v.val.isLt
      have hv_ne : v.val.1 ≠ 2 := fun hv2 ↦ Nat.ne_of_lt hu (huv.mpr hv2)
      omega
    exact ⟨⟨2⟩, ⟨⟨⟨hv, rfl⟩⟩⟩, ⟨fun _ ↦ rfl, fun _ ↦ hu'⟩⟩
  have hbisim₁ : IsStepBisimulation R₁ := by
    refine ⟨hsim₁, ?_⟩
    have hswap : Function.swap R₁ = R₁ := funext fun u ↦ funext fun v ↦ propext Iff.comm
    rwa [hswap]
  have hsim₂ : IsStepSimulation R₂ := by
    intro u u' v huv e
    have hv : v.val.1 < 2 := Nat.lt_of_le_of_lt huv e.down.1
    exact ⟨⟨2⟩, ⟨⟨⟨hv, rfl⟩⟩⟩, Nat.le_of_eq e.down.2.symm⟩
  refine ⟨ForkQuiver3, inferInstance, R₁, R₂, inferInstance, inferInstance,
    ⟨⟨0⟩, ⟨2⟩, ⟨e02⟩⟩, ⟨⟨0⟩, ⟨1⟩, by decide, by decide⟩, ⟨⟨0⟩, ⟨2⟩, by decide⟩,
    hbisim₁, hsim₂, ?_⟩
  intro hbisim₂
  obtain ⟨v', ⟨e'⟩, -⟩ :=
    hbisim₂.right (u := ⟨0⟩) (u' := ⟨2⟩) (v := ⟨2⟩) (Nat.zero_le 2) e02
  exact Nat.lt_irrefl 2 e'.down.1

end PaperLib.Quiver

end SeparationWitnesses
