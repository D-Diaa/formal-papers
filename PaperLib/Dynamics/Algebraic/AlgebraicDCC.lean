module

public import PaperLib.Dynamics.Algebraic.Expansive
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Instances.ZMod

/-!
# Algebraic Descending Chain Condition and Group-Affine Maps

Reusable theory of $\Gamma$-invariant closed subgroups, the algebraic descending chain condition
(a.d.c.c.), group-affine self-maps of compact topological groups, automatic equivariance of linear
parts, and surjectivity of injective equivariant affine maps under a.d.c.c.

## Main declarations

- `Dynamics.IsInvariantClosedSubgroup`, `Dynamics.IsInvariantClosedAddSubgroup`,
  `Dynamics.HasAlgebraicDCC`, `Dynamics.HasAddAlgebraicDCC`, `Dynamics.monoidHomIterate`,
  `Dynamics.addMonoidHomIterate`, `Dynamics.HasAlgebraicDCC.surjective_of_injective_endomorphism`,
  `Dynamics.HasAddAlgebraicDCC.surjective_of_injective_endomorphism`: $\Gamma$-invariant closed
  subgroups, a.d.c.c., isomorphism transfer, and surjectivity of injective equivariant
  endomorphisms.
- `Dynamics.IsGroupAffineMap`, `Dynamics.IsAddGroupAffineMap`, `Dynamics.injective_mul_right_iff`,
  `Dynamics.injective_add_right_iff`, `Dynamics.surjective_mul_right_iff`,
  `Dynamics.surjective_add_right_iff`, `Dynamics.isEquivariant_of_groupAffine`,
  `Dynamics.isEquivariant_of_addGroupAffine`,
  `Dynamics.HasAlgebraicDCC.surjective_affine_of_injective`,
  `Dynamics.HasAddAlgebraicDCC.surjective_affine_of_injective`: group-affine maps, automatic
  $\Gamma$-equivariance of linear parts, and surjectivity of injective equivariant affine maps.
- Positive and negative witnesses for `HasAlgebraicDCC`, `HasAddAlgebraicDCC`, `IsGroupAffineMap`,
  `IsAddGroupAffineMap`, and `HasFiniteTopologicalEntropy`.
-/

@[expose] public section

open Filter Function Set UniformSpace
open scoped ENNReal Pointwise Topology Uniformity

namespace Dynamics

section TopologicalDCC

variable (Γ : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SMul Γ X] [SMul Γ Y]

/-- A subset $s \subseteq X$ is *$\Gamma$-invariant and closed* if $s$ is closed and
$\gamma \cdot s \subseteq s$ for every $\gamma \in \Gamma$. -/
def IsInvariantClosed (s : Set X) : Prop :=
  IsClosed s ∧ ∀ γ : Γ, γ • s ⊆ s

variable {Γ}

@[simp]
lemma isInvariantClosed_iff {s : Set X} :
    IsInvariantClosed Γ s ↔ IsClosed s ∧ ∀ γ : Γ, γ • s ⊆ s := Iff.rfl

lemma IsInvariantClosed.isClosed {s : Set X} (h : IsInvariantClosed Γ s) : IsClosed s := h.1

lemma IsInvariantClosed.smul_subset {s : Set X} (h : IsInvariantClosed Γ s) (γ : Γ) :
    γ • s ⊆ s := h.2 γ

lemma IsInvariantClosed.smul_mem {s : Set X} (h : IsInvariantClosed Γ s) (γ : Γ) {x : X}
    (hx : x ∈ s) : γ • x ∈ s := h.2 γ ⟨x, hx, rfl⟩

lemma isInvariantClosed_iff_forall_smul_mem {s : Set X} :
    IsInvariantClosed Γ s ↔ IsClosed s ∧ ∀ (γ : Γ), ∀ x ∈ s, γ • x ∈ s :=
  ⟨fun h ↦ ⟨h.1, fun γ _ hx ↦ h.smul_mem γ hx⟩,
    fun ⟨hc, hinv⟩ ↦ ⟨hc, fun γ _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hinv γ x hx⟩⟩

variable (Γ X) in
/-- `Set.univ` is $\Gamma$-invariant and closed. -/
lemma isInvariantClosed_univ : IsInvariantClosed Γ (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ ↦ trivial⟩

variable (Γ X) in
/-- The empty set is $\Gamma$-invariant and closed. -/
lemma isInvariantClosed_empty : IsInvariantClosed Γ (∅ : Set X) :=
  ⟨isClosed_empty, fun _ _ ⟨_, hx, _⟩ ↦ False.elim hx⟩

/-- On a compact space mapping into a Hausdorff space, the image of a $\Gamma$-invariant closed
subset under a continuous $\Gamma$-equivariant map is $\Gamma$-invariant and closed. -/
lemma IsInvariantClosed.image_of_continuous_equivariant [CompactSpace X] [T2Space Y] {s : Set X}
    (hs : IsInvariantClosed Γ s) {τ : X → Y} (hcont : Continuous τ)
    (hequiv : IsEquivariant Γ τ) : IsInvariantClosed Γ (τ '' s) := by
  refine isInvariantClosed_iff_forall_smul_mem.mpr
    ⟨(hs.isClosed.isCompact.image hcont).isClosed, ?_⟩
  rintro γ _ ⟨x, hx, rfl⟩
  exact ⟨γ • x, hs.smul_mem γ hx, hequiv γ x⟩

/-- On a compact Hausdorff space, the range of every iterate $\tau^{[n]}$ of a continuous
$\Gamma$-equivariant self-map is $\Gamma$-invariant and closed. -/
lemma IsInvariantClosed.range_iterate [CompactSpace X] [T2Space X] {τ : X → X}
    (hcont : Continuous τ) (hequiv : IsEquivariant Γ τ) (n : ℕ) :
    IsInvariantClosed Γ (Set.range (τ^[n])) := by
  rw [← image_univ]
  exact (isInvariantClosed_univ Γ X).image_of_continuous_equivariant
    (hcont.iterate n) (hequiv.iterate n)

variable (Γ X)

/-- A dynamical system $(X, \Gamma)$ satisfies the *descending chain condition* (*d.c.c.*) if every
antitone sequence of $\Gamma$-invariant closed subsets eventually stabilizes. -/
def HasDCC : Prop :=
  ∀ s : ℕ → Set X, Antitone s → (∀ n, IsInvariantClosed Γ (s n)) →
    ∃ k, ∀ n ≥ k, s n = s k

variable {Γ X}

@[simp]
lemma hasDCC_iff :
    HasDCC Γ X ↔
      ∀ s : ℕ → Set X, Antitone s → (∀ n, IsInvariantClosed Γ (s n)) →
        ∃ k, ∀ n ≥ k, s n = s k :=
  Iff.rfl

/-- Equivalent formulation of `Dynamics.HasDCC` restricting to chains with $s_0 = X$. -/
lemma hasDCC_iff_of_zero_eq_univ :
    HasDCC Γ X ↔
      ∀ s : ℕ → Set X, s 0 = Set.univ → Antitone s → (∀ n, IsInvariantClosed Γ (s n)) →
        ∃ k, ∀ n ≥ k, s n = s k := by
  refine ⟨fun h s _ hant hs ↦ h s hant hs, fun h s hant hs ↦ ?_⟩
  let s' : ℕ → Set X := fun | 0 => Set.univ | n + 1 => s n
  have hs'ant : Antitone s' := antitone_nat_of_succ_le fun
    | 0 => subset_univ (s 0)
    | n + 1 => hant (Nat.le_succ n)
  have hs'inv : ∀ n, IsInvariantClosed Γ (s' n) := fun
    | 0 => isInvariantClosed_univ Γ X
    | n + 1 => hs n
  obtain ⟨k, hk⟩ := h s' rfl hs'ant hs'inv
  exact ⟨k, fun n hn ↦ by
    simpa [s'] using (hk (n + 1) (by omega)).trans (hk (k + 1) (by omega)).symm⟩

/-- Every compact Hausdorff dynamical system $(X, \Gamma)$ satisfying the d.c.c. is surjunctive. -/
theorem IsSurjunctive.of_hasDCC [CompactSpace X] [T2Space X] (h : HasDCC Γ X) :
    IsSurjunctive Γ X := by
  intro τ hcont hequiv hinj
  let F : ℕ → Set X := fun n ↦ Set.range (τ^[n])
  have hant : Antitone F := antitone_nat_of_succ_le fun n ↦ by
    change Set.range (τ^[n + 1]) ⊆ Set.range (τ^[n])
    rw [Function.iterate_succ]
    exact range_comp_subset_range τ (τ^[n])
  obtain ⟨k, hk⟩ := h F hant (IsInvariantClosed.range_iterate hcont hequiv)
  have hstab : Set.range (τ^[k + 1]) = Set.range (τ^[k]) := hk (k + 1) (Nat.le_succ k)
  intro x
  have hx : τ^[k] x ∈ Set.range (τ^[k + 1]) := hstab ▸ mem_range_self x
  rcases hx with ⟨y, hy⟩
  rw [Function.iterate_succ, Function.comp_apply] at hy
  exact ⟨y, hinj.iterate k hy⟩

private lemma exists_stabilize_of_antitone_of_finite {α : Type*} {S : Set (Set α)} (hS : S.Finite)
    {s : ℕ → Set α} (hs : ∀ n, s n ∈ S) (hant : Antitone s) :
    ∃ k : ℕ, ∀ n ≥ k, s n = s k := by
  have hfin : Finite S := hS.to_subtype
  let G : ℕ → S := fun n ↦ ⟨s n, hs n⟩
  obtain ⟨_, ⟨⟨k, rfl⟩, hmin⟩⟩ :=
    WellFoundedLT.exists_minimal inferInstance (Set.range G) (Set.range_nonempty G)
  exact ⟨k, fun n hn ↦
    congrArg Subtype.val (le_antisymm (hant hn) (hmin (mem_range_self n) (hant hn)))⟩

/-- If $X$ has only finitely many closed $\Gamma$-invariant subsets, $(X, \Gamma)$ satisfies the
d.c.c. -/
theorem HasDCC.of_finite_invariantClosed (h : {s : Set X | IsInvariantClosed Γ s}.Finite) :
    HasDCC Γ X :=
  fun _ hant hs ↦ exists_stabilize_of_antitone_of_finite h hs hant

/-- If every proper closed $\Gamma$-invariant subset of $X$ is finite, $(X, \Gamma)$ satisfies the
d.c.c. -/
theorem HasDCC.of_proper_invariantClosed_finite
    (h : ∀ s : Set X, IsInvariantClosed Γ s → s ≠ Set.univ → s.Finite) : HasDCC Γ X := by
  intro s hant hs
  by_cases hall : ∀ n, s n = Set.univ
  · exact ⟨0, fun n _ ↦ (hall n).trans (hall 0).symm⟩
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hpow : {t : Set X | t ⊆ s k₀}.Finite := (h (s k₀) (hs k₀) hk₀).finite_subsets
    let s' : ℕ → Set X := fun n ↦ s (k₀ + n)
    obtain ⟨k₁, hk₁⟩ := exists_stabilize_of_antitone_of_finite hpow
      (fun n ↦ hant (Nat.le_add_right k₀ n))
      (fun _ _ hmn ↦ hant (Nat.add_le_add_left hmn k₀))
    refine ⟨k₀ + k₁, fun n hn ↦ ?_⟩
    have hi_eq : k₀ + (n - k₀) = n := by omega
    simpa [s', hi_eq] using hk₁ (n - k₀) (by omega)

/-- If every closed $\Gamma$-invariant subset of $X$ is finite, $(X, \Gamma)$ satisfies the
d.c.c. -/
theorem HasDCC.of_invariantClosed_finite
    (h : ∀ s : Set X, IsInvariantClosed Γ s → s.Finite) : HasDCC Γ X :=
  HasDCC.of_proper_invariantClosed_finite fun s hs _ ↦ h s hs

variable (Γ X) in
/-- Every dynamical system on a finite phase space $X$ satisfies the d.c.c. -/
lemma HasDCC.of_finite [Finite X] : HasDCC Γ X :=
  HasDCC.of_invariantClosed_finite fun s _ ↦ s.toFinite

/-- Hereditariness of the d.c.c.: if $(X, \Gamma)$ satisfies the d.c.c. and $s \subseteq X$ is a
closed subset with a $\Gamma$-action making $s \hookrightarrow X$ $\Gamma$-equivariant, then
$(s, \Gamma)$ satisfies the d.c.c. -/
theorem HasDCC.subtype {s : Set X} [SMul Γ s] (hs : IsClosed s)
    (hequiv : IsEquivariant Γ (Subtype.val : s → X)) (h : HasDCC Γ X) : HasDCC Γ s := by
  intro F hant hF
  let F' : ℕ → Set X := fun n ↦ (Subtype.val : s → X) '' F n
  have hF' : ∀ n, IsInvariantClosed Γ (F' n) := fun n ↦ by
    refine isInvariantClosed_iff_forall_smul_mem.mpr
      ⟨hs.isClosedEmbedding_subtypeVal.isClosedMap (F n) (hF n).isClosed, ?_⟩
    rintro γ _ ⟨y, hy, rfl⟩
    exact ⟨γ • y, (hF n).smul_mem γ hy, hequiv γ y⟩
  obtain ⟨k, hk⟩ := h F' (fun _ _ hmn ↦ image_mono (hant hmn)) hF'
  exact ⟨k, fun n hn ↦ Subtype.val_injective.image_injective (hk n hn)⟩

end TopologicalDCC

section AlgebraicDCC
variable (Γ : Type*) {X Y : Type*} [TopologicalSpace X] [Group X] [SMul Γ X]

/-- A subgroup $H \le X$ is *$\Gamma$-invariant and closed* if $H$ is closed and
$\gamma \cdot x \in H$ for all $\gamma \in \Gamma$ and $x \in H$. -/
@[to_additive (dont_translate := Γ)
  /-- An additive subgroup $H \le X$ is *$\Gamma$-invariant and closed* if $H$ is closed and
  $\gamma \cdot x \in H$ for all $\gamma \in \Gamma$ and $x \in H$. -/]
def IsInvariantClosedSubgroup (H : Subgroup X) : Prop :=
  IsClosed (H : Set X) ∧ ∀ γ : Γ, ∀ x ∈ H, γ • x ∈ H

variable {Γ}

@[to_additive (dont_translate := Γ) (attr := simp)]
lemma isInvariantClosedSubgroup_iff {H : Subgroup X} :
    IsInvariantClosedSubgroup Γ H ↔ IsClosed (H : Set X) ∧ ∀ γ : Γ, ∀ x ∈ H, γ • x ∈ H := Iff.rfl

@[to_additive (dont_translate := Γ)]
lemma IsInvariantClosedSubgroup.isClosed {H : Subgroup X}
    (h : IsInvariantClosedSubgroup Γ H) : IsClosed (H : Set X) := h.1

@[to_additive (dont_translate := Γ)]
lemma IsInvariantClosedSubgroup.smul_mem {H : Subgroup X}
    (h : IsInvariantClosedSubgroup Γ H) (γ : Γ) {x : X} (hx : x ∈ H) : γ • x ∈ H := h.2 γ x hx

variable (Γ X) in
/-- The whole group $\top \le X$ is a $\Gamma$-invariant closed subgroup. -/
@[to_additive (dont_translate := Γ)
  /-- The whole additive group $\top \le X$ is a $\Gamma$-invariant closed additive subgroup. -/]
lemma isInvariantClosedSubgroup_top : IsInvariantClosedSubgroup Γ (⊤ : Subgroup X) :=
  ⟨by simpa only [Subgroup.coe_top] using isClosed_univ, fun _ _ _ ↦ trivial⟩

/-- Every $\Gamma$-invariant closed subgroup is a $\Gamma$-invariant closed subset. -/
@[to_additive (dont_translate := Γ)
  /-- Every $\Gamma$-invariant closed additive subgroup is a $\Gamma$-invariant closed subset. -/]
lemma IsInvariantClosedSubgroup.toIsInvariantClosed {H : Subgroup X}
    (h : IsInvariantClosedSubgroup Γ H) : IsInvariantClosed Γ (H : Set X) :=
  isInvariantClosed_iff_forall_smul_mem.mpr ⟨h.1, h.2⟩

@[to_additive (dont_translate := Γ)]
lemma isInvariantClosedSubgroup_iff_isInvariantClosed {H : Subgroup X} :
    IsInvariantClosedSubgroup Γ H ↔ IsInvariantClosed Γ (H : Set X) :=
  ⟨IsInvariantClosedSubgroup.toIsInvariantClosed, fun h ↦
    ⟨h.isClosed, fun γ _ hx ↦ h.smul_mem γ hx⟩⟩

/-- On a compact space mapping into a Hausdorff group, the range of a continuous
$\Gamma$-equivariant group homomorphism is a $\Gamma$-invariant closed subgroup. -/
@[to_additive (dont_translate := Γ)
  /-- On a compact space mapping into a Hausdorff additive group, the range of a continuous
  $\Gamma$-equivariant additive group homomorphism is a $\Gamma$-invariant closed additive
  subgroup. -/]
lemma IsInvariantClosedSubgroup.range_of_continuous_equivariant [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [Group Y] [SMul Γ Y] (α : X →ₜ* Y)
    (hequiv : IsEquivariant Γ α) : IsInvariantClosedSubgroup Γ α.toMonoidHom.range :=
  ⟨by rw [MonoidHom.coe_range]; exact (isCompact_range (map_continuous α)).isClosed,
    fun γ _ ⟨x, hx⟩ ↦ ⟨γ • x, hx ▸ hequiv γ x⟩⟩

variable (Γ X) in
/-- $(X, \Gamma)$ satisfies the *algebraic descending chain condition* (*a.d.c.c.*) if every
antitone sequence of $\Gamma$-invariant closed subgroups stabilizes. -/
@[to_additive (dont_translate := Γ) HasAddAlgebraicDCC
  /-- $(X, \Gamma)$ satisfies the *additive algebraic descending chain condition* (*a.d.c.c.*) if
  every antitone sequence of $\Gamma$-invariant closed additive subgroups stabilizes. -/]
def HasAlgebraicDCC : Prop :=
  ∀ H : ℕ → Subgroup X, Antitone H → (∀ n, IsInvariantClosedSubgroup Γ (H n)) →
    ∃ k, ∀ n ≥ k, H n = H k

@[to_additive (dont_translate := Γ) (attr := simp) hasAddAlgebraicDCC_iff]
lemma hasAlgebraicDCC_iff :
    HasAlgebraicDCC Γ X ↔
      ∀ H : ℕ → Subgroup X, Antitone H → (∀ n, IsInvariantClosedSubgroup Γ (H n)) →
        ∃ k, ∀ n ≥ k, H n = H k := Iff.rfl

/-- Equivalent formulation of `Dynamics.HasAlgebraicDCC` restricting to chains with $H_0 = \top$. -/
@[to_additive (dont_translate := Γ) hasAddAlgebraicDCC_iff_of_zero_eq_top
  /-- Equivalent formulation of `Dynamics.HasAddAlgebraicDCC` restricting to chains with
  $H_0 = \top$. -/]
lemma hasAlgebraicDCC_iff_of_zero_eq_top :
    HasAlgebraicDCC Γ X ↔
      ∀ H : ℕ → Subgroup X, H 0 = ⊤ → Antitone H → (∀ n, IsInvariantClosedSubgroup Γ (H n)) →
        ∃ k, ∀ n ≥ k, H n = H k := by
  refine ⟨fun h H _ hant hH ↦ h H hant hH, fun h H hant hH ↦ ?_⟩
  let H' : ℕ → Subgroup X := fun | 0 => ⊤ | n + 1 => H n
  obtain ⟨k, hk⟩ := h H' rfl
    (antitone_nat_of_succ_le fun | 0 => le_top | n + 1 => hant (Nat.le_succ n))
    (fun | 0 => isInvariantClosedSubgroup_top Γ X | n + 1 => hH n)
  exact ⟨k, fun n hn ↦ by
    simpa [H'] using (hk (n + 1) (by omega)).trans (hk (k + 1) (by omega)).symm⟩

/-- Every dynamical system satisfying the topological d.c.c. satisfies the algebraic d.c.c. -/
@[to_additive (dont_translate := Γ) HasDCC.hasAddAlgebraicDCC
  /-- Every dynamical system satisfying the topological d.c.c. satisfies the additive algebraic
  d.c.c. -/]
lemma HasDCC.hasAlgebraicDCC (h : HasDCC Γ X) : HasAlgebraicDCC Γ X := fun H hant hH ↦
  let ⟨k, hk⟩ := h (fun n ↦ (H n : Set X)) (fun _ _ hmn ↦ hant hmn)
    (fun n ↦ (hH n).toIsInvariantClosed)
  ⟨k, fun n hn ↦ SetLike.coe_injective (hk n hn)⟩

variable (Γ X) in
/-- Every algebraic dynamical system on a finite group satisfies the a.d.c.c. -/
@[to_additive (dont_translate := Γ)
  /-- Every additive algebraic dynamical system on a finite group satisfies the a.d.c.c. -/]
lemma HasAlgebraicDCC.of_finite [Finite X] : HasAlgebraicDCC Γ X :=
  (HasDCC.of_finite Γ X).hasAlgebraicDCC

/-- The algebraic d.c.c. transfers along $\Gamma$-equivariant topological group isomorphisms. -/
@[to_additive (dont_translate := Γ)
  /-- The additive algebraic d.c.c. transfers along $\Gamma$-equivariant topological additive group
  isomorphisms. -/]
lemma HasAlgebraicDCC.of_equivariant_continuousMulEquiv [TopologicalSpace Y] [Group Y] [SMul Γ Y]
    (e : X ≃ₜ* Y) (he : IsEquivariant Γ e) (h : HasAlgebraicDCC Γ X) : HasAlgebraicDCC Γ Y := by
  intro H hant hH
  let H' : ℕ → Subgroup X := fun n ↦ (H n).comap e.toMonoidHom
  obtain ⟨k, hk⟩ := h H' (fun _ _ hmn _ hx ↦ hant hmn hx) fun n ↦
    ⟨(hH n).isClosed.preimage e.continuous, fun γ x hx ↦ by
      change e (γ • x) ∈ H n; rw [he γ x]; exact (hH n).smul_mem γ hx⟩
  refine ⟨k, fun n hn ↦ Subgroup.ext fun y ↦ ?_⟩
  have hmem : e.symm y ∈ H' n ↔ e.symm y ∈ H' k := by rw [hk n hn]
  change e (e.symm y) ∈ H n ↔ e (e.symm y) ∈ H k at hmem; rwa [e.apply_symm_apply] at hmem

/-- The $n$-fold iterate of a continuous group endomorphism $\alpha : A \to A$. -/
@[to_additive
  /-- The $n$-fold iterate of a continuous additive group endomorphism $\alpha : A \to A$. -/]
def monoidHomIterate {A : Type*} [TopologicalSpace A] [Monoid A] (α : A →ₜ* A) (n : ℕ) :
    A →ₜ* A :=
  Nat.rec (ContinuousMonoidHom.id A) (fun _ ih ↦ ih.comp α) n

@[to_additive (attr := simp)]
lemma monoidHomIterate_zero {A : Type*} [TopologicalSpace A] [Monoid A] (α : A →ₜ* A) :
    monoidHomIterate α 0 = ContinuousMonoidHom.id A := rfl

@[to_additive (attr := simp)]
lemma monoidHomIterate_succ {A : Type*} [TopologicalSpace A] [Monoid A] (α : A →ₜ* A) (n : ℕ) :
    monoidHomIterate α (n + 1) = (monoidHomIterate α n).comp α := rfl

@[to_additive (attr := simp)]
lemma coe_monoidHomIterate {A : Type*} [TopologicalSpace A] [Monoid A] (α : A →ₜ* A) (n : ℕ) :
    ⇑(monoidHomIterate α n) = α^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [monoidHomIterate_succ, ContinuousMonoidHom.coe_comp, ih, Function.iterate_succ]

/-- Under a.d.c.c. on a compact Hausdorff group, every injective continuous $\Gamma$-equivariant
group endomorphism is surjective. -/
@[to_additive (dont_translate := Γ)
  /-- Under additive a.d.c.c. on a compact Hausdorff group, every injective continuous
  $\Gamma$-equivariant additive group endomorphism is surjective. -/]
theorem HasAlgebraicDCC.surjective_of_injective_endomorphism [CompactSpace X] [T2Space X]
    (hdcc : HasAlgebraicDCC Γ X) {α : X →ₜ* X} (hequiv : IsEquivariant Γ α)
    (hinj : Function.Injective α) : Function.Surjective α := by
  let H : ℕ → Subgroup X := fun n ↦ (monoidHomIterate α n).toMonoidHom.range
  obtain ⟨k, hk⟩ := hdcc H (antitone_nat_of_succ_le fun _ _ ⟨x, hx⟩ ↦ ⟨α x, hx⟩) fun n ↦
    IsInvariantClosedSubgroup.range_of_continuous_equivariant (monoidHomIterate α n)
      (by rw [coe_monoidHomIterate]; exact hequiv.iterate n)
  intro x
  obtain ⟨y, hy⟩ : monoidHomIterate α k x ∈ H (k + 1) :=
    (hk (k + 1) (Nat.le_succ k)).symm ▸ ⟨x, rfl⟩
  change (monoidHomIterate α (k + 1)) y = (monoidHomIterate α k) x at hy
  rw [coe_monoidHomIterate, coe_monoidHomIterate, Function.iterate_succ, Function.comp_apply] at hy
  exact ⟨y, hinj.iterate k hy⟩

end AlgebraicDCC

section InvariantClosedBot

/-- The trivial subgroup $\bot \le X$ is $\Gamma$-invariant and closed on a $T_1$ group. -/
lemma isInvariantClosedSubgroup_bot (Γ X : Type*) [Monoid Γ] [TopologicalSpace X] [T1Space X]
    [Group X] [MulDistribMulAction Γ X] : IsInvariantClosedSubgroup Γ (⊥ : Subgroup X) :=
  ⟨by simpa only [Subgroup.coe_bot] using isClosed_singleton (x := (1 : X)),
    fun γ x hx ↦ by rw [Subgroup.mem_bot.mp hx, smul_one]; exact Subgroup.one_mem _⟩

/-- The trivial additive subgroup $\bot \le A$ is $\Gamma$-invariant and closed on a $T_1$ group. -/
lemma isInvariantClosedAddSubgroup_bot (Γ A : Type*) [Monoid Γ] [TopologicalSpace A] [T1Space A]
    [AddGroup A] [DistribMulAction Γ A] : IsInvariantClosedAddSubgroup Γ (⊥ : AddSubgroup A) :=
  ⟨by simpa only [AddSubgroup.coe_bot] using isClosed_singleton (x := (0 : A)),
    fun γ x hx ↦ by rw [AddSubgroup.mem_bot.mp hx, smul_zero]; exact AddSubgroup.zero_mem _⟩

end InvariantClosedBot

section AffineMaps
variable {Γ X : Type*}

/-- A map $\tau : X \to X$ is *group-affine* if $\tau(x) = \alpha(x) b$ for a continuous
endomorphism $\alpha : X \to X$ and $b \in X$. -/
@[to_additive
  /-- A map $\tau : X \to X$ is *affine* if $\tau(x) = \alpha(x) + b$ for a continuous additive
  endomorphism $\alpha : X \to X$ and $b \in X$. -/]
def IsGroupAffineMap [TopologicalSpace X] [Group X] (τ : X → X) : Prop :=
  ∃ (α : X →ₜ* X) (b : X), ∀ x, τ x = α x * b

@[to_additive (attr := simp)]
lemma isGroupAffineMap_iff [TopologicalSpace X] [Group X] {τ : X → X} :
    IsGroupAffineMap τ ↔ ∃ (α : X →ₜ* X) (b : X), ∀ x, τ x = α x * b := Iff.rfl

/-- Every group-affine map on a topological group is continuous. -/
@[to_additive /-- Every affine map on a topological additive group is continuous. -/]
lemma IsGroupAffineMap.continuous [TopologicalSpace X] [Group X] [IsTopologicalGroup X]
    {τ : X → X} (h : IsGroupAffineMap τ) : Continuous τ := by
  rcases h with ⟨α, b, hτ⟩
  rw [show τ = fun x ↦ α x * b from funext hτ]; exact α.continuous.mul continuous_const

/-- Right-multiplying a map into a group by a constant preserves injectivity. -/
@[to_additive /-- Adding a constant on the right preserves injectivity. -/]
lemma injective_mul_right_iff {α β : Type*} [Group β] (f : α → β) (b : β) :
    Function.Injective (fun x ↦ f x * b) ↔ Function.Injective f :=
  ⟨fun h _ _ hxy ↦ h (by simp only [hxy]), fun h _ _ hxy ↦ h (mul_right_cancel hxy)⟩

/-- Right-multiplying a map into a group by a constant preserves surjectivity. -/
@[to_additive /-- Adding a constant on the right preserves surjectivity. -/]
lemma surjective_mul_right_iff {α β : Type*} [Group β] (f : α → β) (b : β) :
    Function.Surjective (fun x ↦ f x * b) ↔ Function.Surjective f :=
  ⟨fun h y ↦ let ⟨x, hx⟩ := h (y * b); ⟨x, mul_right_cancel hx⟩,
    fun h y ↦ let ⟨x, hx⟩ := h (y * b⁻¹); ⟨x, by simp only [hx, inv_mul_cancel_right]⟩⟩

/-- If $\tau(x) = \alpha(x) b$ is $\Gamma$-equivariant under an action by group endomorphisms,
then $b$ is $\Gamma$-fixed and $\alpha$ is $\Gamma$-equivariant. -/
theorem isEquivariant_of_groupAffine [Monoid Γ] [TopologicalSpace X] [Group X]
    [MulDistribMulAction Γ X] {τ : X → X} {α : X →ₜ* X} {b : X}
    (hτ : ∀ x, τ x = α x * b) (hequiv : IsEquivariant Γ τ) :
    (∀ γ : Γ, γ • b = b) ∧ IsEquivariant Γ α := by
  have hb : ∀ γ : Γ, γ • b = b := fun γ ↦ by
    have h1 := hequiv γ 1; rw [smul_one, hτ 1, map_one, one_mul] at h1; exact h1.symm
  refine ⟨hb, fun γ x ↦ mul_right_cancel (b := b) ?_⟩
  calc α (γ • x) * b = τ (γ • x) := (hτ _).symm
    _ = γ • (α x * b) := by rw [hequiv γ x, hτ x]
    _ = γ • α x * b := by rw [smul_mul', hb γ]

/-- If $\tau(x) = \alpha(x) + b$ is $\Gamma$-equivariant under an action by additive group
endomorphisms, then $b$ is $\Gamma$-fixed and $\alpha$ is $\Gamma$-equivariant. -/
theorem isEquivariant_of_addGroupAffine [Monoid Γ] [TopologicalSpace X] [AddGroup X]
    [DistribMulAction Γ X] {τ : X → X} {α : X →ₜ+ X} {b : X}
    (hτ : ∀ x, τ x = α x + b) (hequiv : IsEquivariant Γ τ) :
    (∀ γ : Γ, γ • b = b) ∧ IsEquivariant Γ α := by
  have hb : ∀ γ : Γ, γ • b = b := fun γ ↦ by
    have h0 := hequiv γ 0; rw [smul_zero, hτ 0, map_zero, zero_add] at h0; exact h0.symm
  refine ⟨hb, fun γ x ↦ add_right_cancel (b := b) ?_⟩
  calc α (γ • x) + b = τ (γ • x) := (hτ _).symm
    _ = γ • (α x + b) := by rw [hequiv γ x, hτ x]
    _ = γ • α x + b := by rw [smul_add, hb γ]

/-- On a compact Hausdorff algebraic system satisfying a.d.c.c., every injective
$\Gamma$-equivariant group-affine map is surjective. -/
theorem HasAlgebraicDCC.surjective_affine_of_injective [Monoid Γ] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Group X] [MulDistribMulAction Γ X]
    (hdcc : HasAlgebraicDCC Γ X) {τ : X → X} (haff : IsGroupAffineMap τ)
    (hequiv : IsEquivariant Γ τ) (hinj : Function.Injective τ) : Function.Surjective τ := by
  rcases haff with ⟨α, b, hτ⟩
  exact (funext hτ).symm ▸ (surjective_mul_right_iff α b).mpr
    (hdcc.surjective_of_injective_endomorphism (isEquivariant_of_groupAffine hτ hequiv).2
      ((injective_mul_right_iff α b).mp (funext hτ ▸ hinj)))

/-- On a compact Hausdorff additive algebraic system satisfying a.d.c.c., every injective
$\Gamma$-equivariant affine map is surjective. -/
theorem HasAddAlgebraicDCC.surjective_affine_of_injective [Monoid Γ] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [AddGroup X] [DistribMulAction Γ X]
    (hdcc : HasAddAlgebraicDCC Γ X) {τ : X → X} (haff : IsAddGroupAffineMap τ)
    (hequiv : IsEquivariant Γ τ) (hinj : Function.Injective τ) : Function.Surjective τ := by
  rcases haff with ⟨α, b, hτ⟩
  exact (funext hτ).symm ▸ (surjective_add_right_iff α b).mpr
    (hdcc.surjective_of_injective_endomorphism (isEquivariant_of_addGroupAffine hτ hequiv).2
      ((injective_add_right_iff α b).mp (funext hτ ▸ hinj)))

end AffineMaps

section NonVacuityWitnesses

@[instance_reducible]
private def trivialMulDistribMulAction (Γ X : Type*) [Monoid Γ] [Monoid X] :
    MulDistribMulAction Γ X where
  smul _ x := x; one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_one _ := rfl; smul_mul _ _ _ := rfl

@[instance_reducible]
private def trivialDistribMulAction (Γ X : Type*) [Monoid Γ] [AddMonoid X] :
    DistribMulAction Γ X where
  smul _ x := x; one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_zero _ := rfl; smul_add _ _ _ := rfl

@[to_additive (dont_translate := Γ) not_hasAddAlgebraicDCC_nat_pi]
private lemma not_hasAlgebraicDCC_nat_pi (Γ G : Type*) [TopologicalSpace G] [T1Space G]
    [Group G] [Nontrivial G] [SMul Γ (ℕ → G)] (htriv : ∀ (γ : Γ) (x : ℕ → G), γ • x = x) :
    ¬ HasAlgebraicDCC Γ (ℕ → G) := by
  classical
  intro hdcc
  let H : ℕ → Subgroup (ℕ → G) := fun n ↦
    { carrier := {x : ℕ → G | ∀ i < n, x i = 1}
      mul_mem' := fun hx hy i hi ↦ by simp only [Pi.mul_apply, hx i hi, hy i hi, mul_one]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun hx i hi ↦ by simp only [Pi.inv_apply, hx i hi, inv_one] }
  have hinv : ∀ n, IsInvariantClosedSubgroup Γ (H n) := fun n ↦
    ⟨by
      rw [show (H n : Set (ℕ → G)) = ⋂ (i : ℕ) (_ : i < n), (fun x : ℕ → G ↦ x i) ⁻¹' {1} by
        ext x; simp [H]]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_singleton.preimage (continuous_apply i),
      fun γ x hx ↦ by rw [htriv γ x]; exact hx⟩
  obtain ⟨k, hk⟩ := hdcc H (fun _ _ hmn _ hx i hi ↦ hx i (lt_of_lt_of_le hi hmn)) hinv
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let x : ℕ → G := fun i ↦ if i = k then g else 1
  have hxsucc : x ∈ H (k + 1) :=
    (hk (k + 1) (Nat.le_succ k)).symm ▸ fun i hi ↦ by simp [x, ne_of_lt hi]
  exact hg (by simpa [x] using hxsucc k (Nat.lt_succ_self k))

@[to_additive]
private lemma not_isGroupAffineMap_of_three_pts {G : Type*} [TopologicalSpace G] [Group G]
    {a : G} (ha1 : a ≠ 1) (ha2 : a * a ≠ 1) (ha12 : a ≠ a * a) :
    ∃ τ : G → G, ¬ IsGroupAffineMap τ := by
  classical
  refine ⟨fun x ↦ if x = a * a then a else 1, fun ⟨α, b, hτ⟩ ↦ ?_⟩
  have hb : b = 1 := by
    have h0 := hτ 1; rw [map_one, one_mul] at h0; simpa only [ite_eq_right ha2.symm] using h0.symm
  have h1 : α a = 1 := by
    have h1' := hτ a; rw [hb, mul_one] at h1'; simpa only [ite_eq_right ha12] using h1'.symm
  have h2 := hτ (a * a); dsimp only at h2
  rw [ite_eq_left rfl, map_mul, h1, hb, mul_one, mul_one] at h2; exact ha1 h2

private lemma nontrivial_unitAddCircle : Nontrivial UnitAddCircle :=
  ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ by
    have h1 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 0 := by rw [← h, norm_zero]
    have h2 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = (1 : ℝ) / 2 := by
      simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
    linarith⟩

/-- Positive witness for `HasAlgebraicDCC` on a nontrivial compact Hausdorff group. -/
lemma exists_hasAlgebraicDCC_nontrivial :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Group X) (_ : Nontrivial X) (_ : MulDistribMulAction Γ X), HasAlgebraicDCC Γ X :=
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let act := trivialMulDistribMulAction (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    act, @HasAlgebraicDCC.of_finite _ _ _ _ act.toSMul _⟩

/-- Negative witness for `HasAlgebraicDCC` on a nontrivial compact Hausdorff group. -/
lemma exists_not_hasAlgebraicDCC :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Group X) (_ : Nontrivial X) (_ : MulDistribMulAction Γ X), ¬ HasAlgebraicDCC Γ X :=
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let act := trivialMulDistribMulAction (Multiplicative (ZMod 3)) (ℕ → Multiplicative (ZMod 2))
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    act, @not_hasAlgebraicDCC_nat_pi _ _ _ _ _ _ act.toSMul fun _ _ ↦ rfl⟩

/-- Positive witness for `HasAddAlgebraicDCC` on a nontrivial compact Hausdorff additive group. -/
lemma exists_hasAddAlgebraicDCC_nontrivial :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : AddGroup X) (_ : Nontrivial X) (_ : DistribMulAction Γ X), HasAddAlgebraicDCC Γ X :=
  let _ : TopologicalSpace (ZMod 2) := ⊥; let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let act := trivialDistribMulAction (Multiplicative (ZMod 3)) (ZMod 2)
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    act, @HasAddAlgebraicDCC.of_finite _ _ _ _ act.toSMul _⟩

/-- Negative witness for `HasAddAlgebraicDCC` on a nontrivial compact Hausdorff additive group. -/
lemma exists_not_hasAddAlgebraicDCC :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : AddGroup X) (_ : Nontrivial X) (_ : DistribMulAction Γ X), ¬ HasAddAlgebraicDCC Γ X :=
  let _ : TopologicalSpace (ZMod 2) := ⊥; let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let act := trivialDistribMulAction (Multiplicative (ZMod 3)) (ℕ → ZMod 2)
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    act, @not_hasAddAlgebraicDCC_nat_pi _ _ _ _ _ _ act.toSMul fun _ _ ↦ rfl⟩

/-- Positive witness for `IsGroupAffineMap` on a nontrivial compact Hausdorff group. -/
lemma exists_isGroupAffineMap_nontrivial :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Group X) (_ : Nontrivial X) (τ : X → X), IsGroupAffineMap τ :=
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, id, ContinuousMonoidHom.id _, 1, fun _ ↦ (mul_one _).symm⟩

/-- Negative witness for `IsGroupAffineMap` on a nontrivial compact Hausdorff group. -/
lemma exists_not_isGroupAffineMap :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Group X) (_ : Nontrivial X) (τ : X → X), ¬ IsGroupAffineMap τ :=
  let _ : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  let ⟨τ, hτ⟩ := not_isGroupAffineMap_of_three_pts (a := Multiplicative.ofAdd (1 : ZMod 3))
    (by decide) (by decide) (by decide)
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, τ, hτ⟩

/-- Positive witness for `IsAddGroupAffineMap` on a nontrivial compact Hausdorff additive group. -/
lemma exists_isAddGroupAffineMap_nontrivial :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : AddGroup X) (_ : Nontrivial X) (τ : X → X), IsAddGroupAffineMap τ :=
  let _ : TopologicalSpace (ZMod 2) := ⊥; let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, id,
    ContinuousAddMonoidHom.id _, 0, fun _ ↦ (add_zero _).symm⟩

/-- Negative witness for `IsAddGroupAffineMap` on a nontrivial compact Hausdorff additive group. -/
lemma exists_not_isAddGroupAffineMap :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : AddGroup X) (_ : Nontrivial X) (τ : X → X), ¬ IsAddGroupAffineMap τ :=
  let _ : TopologicalSpace (ZMod 3) := ⊥; let _ : DiscreteTopology (ZMod 3) := ⟨rfl⟩
  let ⟨τ, hτ⟩ := not_isAddGroupAffineMap_of_three_pts (a := (1 : ZMod 3))
    (by decide) (by decide) (by decide)
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, τ, hτ⟩

/-- Positive witness for `HasFiniteTopologicalEntropy` on a nontrivial compact Hausdorff space. -/
lemma exists_hasFiniteTopologicalEntropy_nontrivial :
    ∃ (X : Type) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (_ : MulAction (Multiplicative (Fin 1 → ℤ)) X), HasFiniteTopologicalEntropy 1 X :=
  let _ : UniformSpace (ZMod 2) := ⊥; let _ : DiscreteTopology (ZMod 2) := discreteTopology_bot _
  let act := (trivialDistribMulAction (Multiplicative (Fin 1 → ℤ)) (ZMod 2)).toMulAction
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, act,
    @HasFiniteTopologicalEntropy.of_finite 1 (ZMod 2) _ act.toSMul _⟩

/-- Negative witness for `HasFiniteTopologicalEntropy` on a nontrivial compact Hausdorff space
(the $\mathbb{Z}$-shift over $\mathbb{T}$). -/
lemma exists_not_hasFiniteTopologicalEntropy :
    ∃ (X : Type) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (_ : MulAction (Multiplicative (Fin 1 → ℤ)) X), ¬ HasFiniteTopologicalEntropy 1 X :=
  let _ : Nontrivial UnitAddCircle := nontrivial_unitAddCircle
  ⟨ShiftSpace (Multiplicative (Fin 1 → ℤ)) UnitAddCircle, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    not_hasFiniteTopologicalEntropy_shiftSpace_unitAddCircle 1⟩

end NonVacuityWitnesses

end Dynamics
