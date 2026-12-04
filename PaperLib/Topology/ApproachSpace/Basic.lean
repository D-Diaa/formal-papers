module

public import Mathlib.Order.Ideal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Lowen's Approach Spaces via Local Systems

This module develops Lowen's approach spaces via local systems of ideals in $[0, \infty]^X$
(`X → ℝ≥0∞`), including the saturation operator (`ApproachSpace.saturate`), the `ApproachSpace`
typeclass axioms (A1)–(A3), local bases (`ApproachSpace.IsLocalBasis`), construction of an approach
space from a local basis (`ApproachSpace.ofLocalBasis`), characterization of generating local bases
(`ApproachSpace.HasLocalBasis`), contractions (`ApproachSpace.IsContraction`) and bundled
contraction maps (`ApproachSpace.Contraction`), the approach space induced by a
`PseudoEMetricSpace` (`ApproachSpace.ofPseudoEMetricSpace`), and concrete positive and negative
witnesses on $\mathbb{R}$.

## Main declarations

- `ApproachSpace.saturate`, `ApproachSpace.mem_saturate_iff`, `ApproachSpace.subset_saturate`,
  `ApproachSpace.saturate_mono`, `ApproachSpace.saturate_saturate`: saturation of a subset of
  $X \to [0, \infty]$.
- `ApproachSpace`, `ApproachSpace.ext`, `ApproachSpace.mem_localIdeal_iff`,
  `ApproachSpace.saturate_localIdeal`, `ApproachSpace.zero_mem_localIdeal`,
  `ApproachSpace.sup_mem_localIdeal`, `ApproachSpace.mem_of_le_localIdeal`: axiomatic approach
  spaces via local systems of ideals in `Order.Ideal (X → ℝ≥0∞)`.
- `ApproachSpace.IsLocalBasis`, `ApproachSpace.isLocalBasis_iff`, `ApproachSpace.ofLocalBasis`,
  `ApproachSpace.mem_ofLocalBasis_iff`, `ApproachSpace.subset_ofLocalBasis`,
  `ApproachSpace.saturate_ofLocalBasis`, `ApproachSpace.HasLocalBasis`,
  `ApproachSpace.hasLocalBasis_ofLocalBasis`, `ApproachSpace.eq_ofLocalBasis_of_hasLocalBasis`:
  local bases, generated approach spaces, and uniqueness of generated local systems.
- `ApproachSpace.IsContraction`, `ApproachSpace.isContraction_iff`,
  `ApproachSpace.IsContraction.id`, `ApproachSpace.IsContraction.comp`,
  `ApproachSpace.isContraction_const`, `ApproachSpace.isContraction_iff_localBasis`,
  `ApproachSpace.Contraction`: contractions between approach spaces and their bundled maps.
- `ApproachSpace.isLocalBasis_edist`, `ApproachSpace.ofPseudoEMetricSpace`,
  `ApproachSpace.mem_ofPseudoEMetricSpace_iff`,
  `ApproachSpace.isContraction_ofPseudoEMetricSpace_iff`,
  `ApproachSpace.ofPseudoEMetricSpaceReal`,
  `ApproachSpace.isContraction_add_one_real`,
  `ApproachSpace.not_isContraction_two_mul_real`,
  `ApproachSpace.not_isLocalBasis_const_one_real`: pseudo-extended metric approach spaces and
  non-degenerate witnesses on $\mathbb{R}$.
-/

@[expose] public section

open scoped ENNReal NNReal

section ApproachSpaceBasic

universe u v w

private lemma add_inf_le_inf_add (a b e : ℝ≥0∞) : (a + e) ⊓ b ≤ (a ⊓ b) + e := by
  rcases le_total a b with hab | hba
  · rw [inf_of_le_left hab]
    exact inf_le_left
  · rw [inf_of_le_right hba]
    exact inf_le_right.trans le_self_add

private lemma eq_zero_of_forall_pos_nnreal_le {a : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ (ε : ℝ≥0∞)) : a = 0 := by
  by_contra ha
  cases a with
  | top =>
    have h1 : (⊤ : ℝ≥0∞) ≤ (1 : ℝ≥0) := h 1 zero_lt_one
    simp at h1
  | coe r =>
    have hr : 0 < r := pos_iff_ne_zero.mpr (by simpa using ha)
    have hhalf := h (r / 2) (half_pos hr)
    rw [ENNReal.coe_le_coe] at hhalf
    exact (half_lt_self hr).not_ge hhalf

namespace ApproachSpace

/-- The saturation of a subset $B \subseteq [0, \infty]^X$ consists of all functions $\varphi : X
\to [0, \infty]$ that can be approximated arbitrarily closely on every truncated level $\omega <
\infty$ by elements $\psi \in B$ up to additive error $\varepsilon > 0$. -/
def saturate {X : Type*} (B : Set (X → ℝ≥0∞)) : Set (X → ℝ≥0∞) :=
  {φ | ∀ ε : ℝ≥0, 0 < ε → ∀ ω : ℝ≥0, ∃ ψ ∈ B, ∀ y, φ y ⊓ (ω : ℝ≥0∞) ≤ ψ y + (ε : ℝ≥0∞)}

/-- Unfolding equation for `ApproachSpace.saturate`. -/
lemma saturate_def {X : Type*} (B : Set (X → ℝ≥0∞)) :
    saturate B =
      {φ | ∀ ε : ℝ≥0, 0 < ε → ∀ ω : ℝ≥0,
        ∃ ψ ∈ B, ∀ y, φ y ⊓ (ω : ℝ≥0∞) ≤ ψ y + (ε : ℝ≥0∞)} :=
  rfl

/-- Membership characterization for `ApproachSpace.saturate`. -/
@[simp, grind =]
lemma mem_saturate_iff {X : Type*} {B : Set (X → ℝ≥0∞)} {φ : X → ℝ≥0∞} :
    φ ∈ saturate B ↔
      ∀ ε : ℝ≥0, 0 < ε → ∀ ω : ℝ≥0, ∃ ψ ∈ B, ∀ y, φ y ⊓ (ω : ℝ≥0∞) ≤ ψ y + (ε : ℝ≥0∞) :=
  Iff.rfl

/-- Every element of a subset $B \subseteq [0, \infty]^X$ belongs to `ApproachSpace.saturate` of
$B$. -/
lemma mem_saturate_of_mem {X : Type*} {B : Set (X → ℝ≥0∞)} {φ : X → ℝ≥0∞} (hφ : φ ∈ B) :
    φ ∈ saturate B := by
  intro ε _ ω
  exact ⟨φ, hφ, fun y ↦ inf_le_left.trans le_self_add⟩

/-- Any subset $B \subseteq [0, \infty]^X$ is contained in its saturation `ApproachSpace.saturate`
of $B$. -/
lemma subset_saturate {X : Type*} (B : Set (X → ℝ≥0∞)) : B ⊆ saturate B :=
  fun _ hφ ↦ mem_saturate_of_mem hφ

/-- Monotonicity of `ApproachSpace.saturate` under subset inclusion. -/
lemma saturate_mono {X : Type*} {B₁ B₂ : Set (X → ℝ≥0∞)} (h : B₁ ⊆ B₂) :
    saturate B₁ ⊆ saturate B₂ := by
  intro φ hφ ε hε ω
  obtain ⟨ψ, hψ, hle⟩ := hφ ε hε ω
  exact ⟨ψ, h hψ, hle⟩

/-- Idempotence of `ApproachSpace.saturate`: saturating `ApproachSpace.saturate` of $B$ returns
`ApproachSpace.saturate` of $B$. -/
@[simp]
lemma saturate_saturate {X : Type*} (B : Set (X → ℝ≥0∞)) :
    saturate (saturate B) = saturate B := by
  refine Set.Subset.antisymm ?_ (subset_saturate (saturate B))
  intro φ hφ ε hε ω
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨θ, hθ, hφθ⟩ := hφ (ε / 2) hε2 ω
  obtain ⟨ψ, hψ, hθψ⟩ := hθ (ε / 2) hε2 ω
  refine ⟨ψ, hψ, fun y ↦ ?_⟩
  have h1 : φ y ⊓ (ω : ℝ≥0∞) ≤ (θ y + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) ⊓ (ω : ℝ≥0∞) :=
    le_inf (hφθ y) inf_le_right
  have h2 : (θ y + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) ⊓ (ω : ℝ≥0∞) ≤
      (θ y ⊓ (ω : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
    add_inf_le_inf_add (θ y) (ω : ℝ≥0∞) ((ε / 2 : ℝ≥0) : ℝ≥0∞)
  have h3 : (θ y ⊓ (ω : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤
      (ψ y + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
    add_le_add (hθψ y) le_rfl
  have h4 : (ψ y + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) = ψ y + (ε : ℝ≥0∞) := by
    rw [add_assoc, ← ENNReal.coe_add, add_halves]
  exact h1.trans (h2.trans (h3.trans_eq h4))

end ApproachSpace

/-- An *approach space* (in the sense of Lowen, presented via local systems) is a type $X$
equipped with an ideal `localIdeal` in $[0, \infty]^X$ (`Order.Ideal (X → ℝ≥0∞)`) at each point
$x \in X$ satisfying:
1. (A1) every $\varphi \in \mathrm{localIdeal}(x)$ satisfies $\varphi(x) = 0$;
2. (A2) $\mathrm{localIdeal}(x)$ is closed under `ApproachSpace.saturate`;
3. (A3) for every $\varphi \in \mathrm{localIdeal}(x)$, $\varepsilon > 0$, and $\omega < \infty$,
   there exists a family $(\psi_z)_{z \in X}$ with $\psi_z \in \mathrm{localIdeal}(z)$ such that
   $\varphi(z) \wedge \omega \le \psi_x(y) + \psi_y(z) + \varepsilon$ for all $y, z \in X$. -/
class ApproachSpace (X : Type u) where
  /-- The local ideal of distances in $[0, \infty]^X$ at each point of $X$. -/
  localIdeal : X → Order.Ideal (X → ℝ≥0∞)
  /-- Axiom (A1): every local distance at $x$ vanishes at $x$. -/
  self_eq_zero : ∀ {x : X} {φ : X → ℝ≥0∞}, φ ∈ localIdeal x → φ x = 0
  /-- Axiom (A2): each local ideal is closed under saturation. -/
  saturated : ∀ {x : X} {φ : X → ℝ≥0∞},
    φ ∈ ApproachSpace.saturate (localIdeal x : Set (X → ℝ≥0∞)) → φ ∈ localIdeal x
  /-- Axiom (A3): mixed triangle condition for local distances. -/
  triangle : ∀ {x : X} {φ : X → ℝ≥0∞}, φ ∈ localIdeal x →
    ∀ ε : ℝ≥0, 0 < ε → ∀ ω : ℝ≥0,
    ∃ ψ : (z : X) → X → ℝ≥0∞, (∀ z, ψ z ∈ localIdeal z) ∧
      ∀ y z, φ z ⊓ (ω : ℝ≥0∞) ≤ ψ x y + ψ y z + (ε : ℝ≥0∞)

namespace ApproachSpace

/-- Two `ApproachSpace` structures on $X$ are equal if they have the same local ideals at every
point. -/
@[ext]
lemma ext {X : Type u} {A₁ A₂ : ApproachSpace X}
    (h : ∀ (x : X) (φ : X → ℝ≥0∞),
      φ ∈ @localIdeal X A₁ x ↔ φ ∈ @localIdeal X A₂ x) :
    A₁ = A₂ := by
  cases A₁
  cases A₂
  congr
  funext x
  exact Order.Ideal.ext (Set.ext (h x))

section BasicProperties

variable {X : Type u} [ApproachSpace X]

/-- Membership in `ApproachSpace.localIdeal` at $x$ is equivalent to membership in its
saturation `ApproachSpace.saturate`. -/
lemma mem_localIdeal_iff (x : X) (φ : X → ℝ≥0∞) :
    φ ∈ localIdeal x ↔ φ ∈ saturate (localIdeal x : Set (X → ℝ≥0∞)) :=
  ⟨fun h ↦ mem_saturate_of_mem h, saturated⟩

/-- Every local ideal of an approach space is a fixed point of `ApproachSpace.saturate`. -/
@[simp]
lemma saturate_localIdeal (x : X) :
    saturate (localIdeal x : Set (X → ℝ≥0∞)) = localIdeal x :=
  Set.ext fun _ ↦ ⟨saturated, fun h ↦ mem_saturate_of_mem h⟩

/-- The zero function belongs to `ApproachSpace.localIdeal` at every point $x \in X$. -/
@[simp]
lemma zero_mem_localIdeal (x : X) : (0 : X → ℝ≥0∞) ∈ localIdeal x := by
  change (⊥ : X → ℝ≥0∞) ∈ localIdeal x
  exact Order.Ideal.bot_mem (localIdeal x)

/-- Local ideals are closed under pointwise binary supremum. -/
lemma sup_mem_localIdeal {x : X} {φ ψ : X → ℝ≥0∞}
    (hφ : φ ∈ localIdeal x) (hψ : ψ ∈ localIdeal x) :
    φ ⊔ ψ ∈ localIdeal x :=
  Order.Ideal.sup_mem hφ hψ

/-- Local ideals are downward closed under pointwise inequality. -/
lemma mem_of_le_localIdeal {x : X} {φ ψ : X → ℝ≥0∞}
    (hle : φ ≤ ψ) (hψ : ψ ∈ localIdeal x) :
    φ ∈ localIdeal x :=
  (localIdeal x).lower hle hψ

end BasicProperties

section LocalBasis

/-- A family $B : X \to \mathcal{P}([0, \infty]^X)$ is a *local basis* on $X$ if each $B(x)$ is an
ideal basis (nonempty and upward directed) satisfying (A1) and (A3). -/
def IsLocalBasis {X : Type*} (B : X → Set (X → ℝ≥0∞)) : Prop :=
  ∀ x : X,
    (B x).Nonempty ∧
      DirectedOn (· ≤ ·) (B x) ∧
      (∀ φ ∈ B x, φ x = 0) ∧
      (∀ φ ∈ B x, ∀ ε : ℝ≥0, 0 < ε → ∀ ω : ℝ≥0,
        ∃ ψ : (z : X) → X → ℝ≥0∞, (∀ z, ψ z ∈ B z) ∧
          ∀ y z, φ z ⊓ (ω : ℝ≥0∞) ≤ ψ x y + ψ y z + (ε : ℝ≥0∞))

/-- Characterization of `ApproachSpace.IsLocalBasis`. -/
@[simp, grind =]
lemma isLocalBasis_iff {X : Type*} (B : X → Set (X → ℝ≥0∞)) :
    IsLocalBasis B ↔
      ∀ x : X,
        (B x).Nonempty ∧
          DirectedOn (· ≤ ·) (B x) ∧
          (∀ φ ∈ B x, φ x = 0) ∧
          (∀ φ ∈ B x, ∀ ε : ℝ≥0, 0 < ε → ∀ ω : ℝ≥0,
            ∃ ψ : (z : X) → X → ℝ≥0∞, (∀ z, ψ z ∈ B z) ∧
              ∀ y z, φ z ⊓ (ω : ℝ≥0∞) ≤ ψ x y + ψ y z + (ε : ℝ≥0∞)) :=
  Iff.rfl

/-- The `ApproachSpace` structure generated by a local basis $B$ (`ApproachSpace.IsLocalBasis`),
whose local ideal at each point $x \in X$ has carrier `ApproachSpace.saturate` of $B(x)$. -/
@[instance_reducible]
def ofLocalBasis {X : Type u} (B : X → Set (X → ℝ≥0∞)) (hB : IsLocalBasis B) :
    ApproachSpace X where
  localIdeal x :=
    { carrier := saturate (B x)
      lower' := fun {φ₁ φ₂} hle hφ₂ ε hε ω ↦ by
        obtain ⟨ψ, hψ, hbound⟩ := hφ₂ ε hε ω
        exact ⟨ψ, hψ, fun y ↦ (inf_le_inf_right _ (hle y)).trans (hbound y)⟩
      nonempty' := by
        obtain ⟨φ, hφ⟩ := (hB x).1
        exact ⟨φ, mem_saturate_of_mem hφ⟩
      directed' := fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
        refine ⟨φ₁ ⊔ φ₂, fun ε hε ω ↦ ?_, le_sup_left, le_sup_right⟩
        obtain ⟨ψ₁, hψ₁, hbound₁⟩ := hφ₁ ε hε ω
        obtain ⟨ψ₂, hψ₂, hbound₂⟩ := hφ₂ ε hε ω
        obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := (hB x).2.1 ψ₁ hψ₁ ψ₂ hψ₂
        refine ⟨ψ, hψ, fun y ↦ ?_⟩
        rcases le_total (φ₁ y) (φ₂ y) with h₁₂ | h₂₁
        · rw [Pi.sup_apply, sup_of_le_right h₁₂]
          exact (hbound₂ y).trans (add_le_add (hψ₂ y) le_rfl)
        · rw [Pi.sup_apply, sup_of_le_left h₂₁]
          exact (hbound₁ y).trans (add_le_add (hψ₁ y) le_rfl) }
  self_eq_zero {x φ} hφ := by
    have hlt1 : φ x < 1 := by
      by_contra hge
      rw [not_lt] at hge
      obtain ⟨ψ, hψ, hbound⟩ := hφ (1 / 2) (by norm_num) 1
      have h := hbound x
      rw [(hB x).2.2.1 ψ hψ, zero_add, ENNReal.coe_one, inf_of_le_right hge,
        ← ENNReal.coe_one, ENNReal.coe_le_coe] at h
      have hreal : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast h
      norm_num at hreal
    refine eq_zero_of_forall_pos_nnreal_le fun ε hε ↦ ?_
    obtain ⟨ψ, hψ, hbound⟩ := hφ ε hε 1
    have h := hbound x
    rwa [(hB x).2.2.1 ψ hψ, zero_add, ENNReal.coe_one, inf_of_le_left hlt1.le] at h
  saturated {x φ} hφ := by
    change φ ∈ saturate (B x)
    rw [← saturate_saturate (B x)]
    exact hφ
  triangle {x φ} hφ ε hε ω := by
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨φ₀, hφ₀, hφφ₀⟩ := hφ (ε / 2) hε2 ω
    obtain ⟨ψ, hψB, hψtri⟩ := (hB x).2.2.2 φ₀ hφ₀ (ε / 2) hε2 ω
    refine ⟨ψ, fun z ↦ mem_saturate_of_mem (hψB z), fun y z ↦ ?_⟩
    have h1 : φ z ⊓ (ω : ℝ≥0∞) ≤ (φ₀ z + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) ⊓ (ω : ℝ≥0∞) :=
      le_inf (hφφ₀ z) inf_le_right
    have h2 : (φ₀ z + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) ⊓ (ω : ℝ≥0∞) ≤
        (φ₀ z ⊓ (ω : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
      add_inf_le_inf_add (φ₀ z) (ω : ℝ≥0∞) ((ε / 2 : ℝ≥0) : ℝ≥0∞)
    have h3 : (φ₀ z ⊓ (ω : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤
        (ψ x y + ψ y z + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
      add_le_add (hψtri y z) le_rfl
    have h4 : (ψ x y + ψ y z + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) =
        ψ x y + ψ y z + (ε : ℝ≥0∞) := by
      rw [add_assoc (ψ x y + ψ y z), ← ENNReal.coe_add, add_halves]
    exact h1.trans (h2.trans (h3.trans_eq h4))

/- `grind norm` registers this unfolding in `grind`'s normalizer (`grind =` erases the
class-typed argument `ofLocalBasis B hB` to `_` during E-matching pattern extraction). -/
/-- Membership in the local ideal of `ApproachSpace.ofLocalBasis` is membership in
`ApproachSpace.saturate` of the generating basis. -/
@[simp, grind norm]
lemma mem_ofLocalBasis_iff {X : Type u} (B : X → Set (X → ℝ≥0∞)) (hB : IsLocalBasis B)
    (x : X) (φ : X → ℝ≥0∞) :
    φ ∈ (@localIdeal X (ofLocalBasis B hB) x) ↔ φ ∈ saturate (B x) :=
  Iff.rfl

/-- Each basis set $B(x)$ is contained in the local ideal of `ApproachSpace.ofLocalBasis` at
$x$. -/
lemma subset_ofLocalBasis {X : Type u} (B : X → Set (X → ℝ≥0∞)) (hB : IsLocalBasis B) (x : X) :
    B x ⊆ (@localIdeal X (ofLocalBasis B hB) x : Set (X → ℝ≥0∞)) :=
  subset_saturate (B x)

/-- The local ideal set of `ApproachSpace.ofLocalBasis` at $x$ equals
`ApproachSpace.saturate` of $B(x)$. -/
lemma saturate_ofLocalBasis {X : Type u} (B : X → Set (X → ℝ≥0∞)) (hB : IsLocalBasis B)
    (x : X) :
    (@localIdeal X (ofLocalBasis B hB) x : Set (X → ℝ≥0∞)) = saturate (B x) :=
  rfl

/-- Saturating the local ideal of `ApproachSpace.ofLocalBasis` at $x$ yields
`ApproachSpace.saturate` of $B(x)$. -/
lemma saturate_localIdeal_ofLocalBasis {X : Type u} (B : X → Set (X → ℝ≥0∞))
    (hB : IsLocalBasis B) (x : X) :
    saturate (@localIdeal X (ofLocalBasis B hB) x : Set (X → ℝ≥0∞)) = saturate (B x) :=
  saturate_saturate (B x)

/-- Predicate asserting that $B : X \to \mathcal{P}([0, \infty]^X)$ is a local basis generating
an existing `ApproachSpace` structure on $X$. -/
def HasLocalBasis {X : Type*} [ApproachSpace X] (B : X → Set (X → ℝ≥0∞)) : Prop :=
  IsLocalBasis B ∧ ∀ x, (localIdeal x : Set (X → ℝ≥0∞)) = saturate (B x)

/-- Characterization of `ApproachSpace.HasLocalBasis`. -/
@[grind =]
lemma hasLocalBasis_iff {X : Type*} [ApproachSpace X] (B : X → Set (X → ℝ≥0∞)) :
    HasLocalBasis B ↔ IsLocalBasis B ∧ ∀ x, (localIdeal x : Set (X → ℝ≥0∞)) = saturate (B x) :=
  Iff.rfl

/-- A local basis $B$ generates the approach space `ApproachSpace.ofLocalBasis` associated with
$B$. -/
lemma hasLocalBasis_ofLocalBasis {X : Type u} (B : X → Set (X → ℝ≥0∞)) (hB : IsLocalBasis B) :
    @HasLocalBasis X (ofLocalBasis B hB) B :=
  ⟨hB, saturate_ofLocalBasis B hB⟩

/-- Uniqueness of the approach space generated by a local basis: if $A$ satisfies
`ApproachSpace.HasLocalBasis` for $B$, then $A$ equals `ApproachSpace.ofLocalBasis` of $B$. -/
lemma eq_ofLocalBasis_of_hasLocalBasis {X : Type u} [A : ApproachSpace X]
    {B : X → Set (X → ℝ≥0∞)} (hB : HasLocalBasis B) :
    A = ofLocalBasis B hB.1 := by
  refine ext fun x φ ↦ ?_
  rw [mem_ofLocalBasis_iff, ← SetLike.mem_coe, hB.2 x]

end LocalBasis

section Contractions

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ApproachSpace X] [ApproachSpace Y] [ApproachSpace Z]

/-- A map $f : X \to Y$ between approach spaces is a *contraction* if pulling back every local
distance $\varphi' \in \mathrm{localIdeal}(f(x))$ along $f$ yields a local distance
$\varphi' \circ f \in \mathrm{localIdeal}(x)$ for every $x \in X$. -/
def IsContraction (f : X → Y) : Prop :=
  ∀ x : X, ∀ φ' ∈ localIdeal (f x), (φ' ∘ f) ∈ localIdeal x

/-- Characterization of `ApproachSpace.IsContraction`. -/
@[grind =]
lemma isContraction_iff (f : X → Y) :
    IsContraction f ↔ ∀ x : X, ∀ φ' ∈ localIdeal (f x), (φ' ∘ f) ∈ localIdeal x :=
  Iff.rfl

/-- The identity map on any approach space satisfies `ApproachSpace.IsContraction`. -/
lemma IsContraction.id : IsContraction (id : X → X) :=
  fun _ _ h ↦ h

/-- The composition of contractions between approach spaces is a contraction. -/
lemma IsContraction.comp {g : Y → Z} {f : X → Y}
    (hg : IsContraction g) (hf : IsContraction f) : IsContraction (g ∘ f) :=
  fun x φ' hφ' ↦ hf x (φ' ∘ g) (hg (f x) φ' hφ')

/-- Every constant map between approach spaces satisfies `ApproachSpace.IsContraction`. -/
lemma isContraction_const (y : Y) : IsContraction (fun _ : X ↦ y) := by
  intro x φ' hφ'
  have hzero : φ' ∘ (fun _ : X ↦ y) = 0 := by
    funext _
    exact self_eq_zero (x := y) hφ'
  rw [hzero]
  exact zero_mem_localIdeal x

/-- To verify `ApproachSpace.IsContraction` for a map $f : X \to Y$, it suffices to check pullback
on a local basis `ApproachSpace.HasLocalBasis` in the codomain $Y$. -/
lemma isContraction_iff_localBasis {B' : Y → Set (Y → ℝ≥0∞)} (hB' : HasLocalBasis B')
    (f : X → Y) :
    IsContraction f ↔ ∀ x : X, ∀ φ' ∈ B' (f x), (φ' ∘ f) ∈ localIdeal x := by
  refine ⟨fun hf x φ' hφ' ↦ hf x φ' ?_, fun hf x φ' hφ' ↦ ?_⟩
  · rw [← SetLike.mem_coe, hB'.2 (f x)]
    exact mem_saturate_of_mem hφ'
  · refine saturated ?_
    have hsat : φ' ∈ saturate (B' (f x)) := by
      rw [← hB'.2 (f x)]
      exact hφ'
    intro ε hε ω
    obtain ⟨ψ', hψ', hbound⟩ := hsat ε hε ω
    exact ⟨ψ' ∘ f, hf x ψ' hψ', fun y ↦ hbound (f y)⟩

end Contractions

section BundledContraction

/-- Bundled contraction map between approach spaces $X$ and $Y$. -/
@[ext]
structure Contraction (X : Type u) (Y : Type v) [ApproachSpace X] [ApproachSpace Y] where
  /-- The underlying function of a contraction between approach spaces. -/
  toFun : X → Y
  /-- Proof that the underlying function satisfies `ApproachSpace.IsContraction`. -/
  isContraction' : IsContraction toFun

namespace Contraction

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ApproachSpace X] [ApproachSpace Y] [ApproachSpace Z]

/-- Coercion of a bundled `ApproachSpace.Contraction` to its underlying function. -/
instance instFunLike : FunLike (Contraction X Y) X Y where
  coe := Contraction.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The `toFun` field of a bundled contraction coincides with its function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (f : Contraction X Y) : f.toFun = ⇑f :=
  rfl

/-- Function coercion of a `Contraction` built with `Contraction.mk`. -/
@[simp, grind =]
lemma coe_mk (f : X → Y) (hf : IsContraction f) :
    ⇑(⟨f, hf⟩ : Contraction X Y) = f :=
  rfl

/-- Pointwise evaluation of a `Contraction` built with `Contraction.mk`. -/
lemma mk_apply (f : X → Y) (hf : IsContraction f) (x : X) :
    (⟨f, hf⟩ : Contraction X Y) x = f x :=
  rfl

/-- The underlying function of a bundled `ApproachSpace.Contraction` satisfies
`ApproachSpace.IsContraction`. -/
lemma isContraction (f : Contraction X Y) : IsContraction ⇑f :=
  f.isContraction'

variable (X) in
/-- The identity bundled contraction on an approach space $X$. -/
def id : Contraction X X :=
  ⟨_root_.id, IsContraction.id⟩

/-- Unfolding equation for `ApproachSpace.Contraction.id`. -/
lemma id_def : Contraction.id X = ⟨_root_.id, IsContraction.id⟩ :=
  rfl

/-- Function coercion of `ApproachSpace.Contraction.id`. -/
@[simp, grind =]
lemma coe_id : ⇑(Contraction.id X) = _root_.id :=
  rfl

/-- Pointwise evaluation of `ApproachSpace.Contraction.id`. -/
@[simp]
lemma id_apply (x : X) : Contraction.id X x = x :=
  rfl

/-- Composition of bundled contractions between approach spaces. -/
def comp (g : Contraction Y Z) (f : Contraction X Y) : Contraction X Z :=
  ⟨g.toFun ∘ f.toFun, g.isContraction'.comp f.isContraction'⟩

/-- Unfolding equation for `ApproachSpace.Contraction.comp`. -/
lemma comp_def (g : Contraction Y Z) (f : Contraction X Y) :
    g.comp f = ⟨g.toFun ∘ f.toFun, g.isContraction'.comp f.isContraction'⟩ :=
  rfl

/-- Function coercion of `ApproachSpace.Contraction.comp`. -/
@[simp, grind =]
lemma coe_comp (g : Contraction Y Z) (f : Contraction X Y) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f :=
  rfl

/-- Pointwise evaluation of `ApproachSpace.Contraction.comp`. -/
@[simp]
lemma comp_apply (g : Contraction Y Z) (f : Contraction X Y) (x : X) :
    g.comp f x = g (f x) :=
  rfl

/-- Right identity law for `ApproachSpace.Contraction.comp`. -/
@[simp, grind =]
lemma comp_id (f : Contraction X Y) : f.comp (Contraction.id X) = f :=
  rfl

/-- Left identity law for `ApproachSpace.Contraction.comp`. -/
@[simp, grind =]
lemma id_comp (f : Contraction X Y) : (Contraction.id Y).comp f = f :=
  rfl

/-- Composition of bundled contractions is associative. -/
lemma comp_assoc {W : Type*} [ApproachSpace W]
    (h : Contraction Z W) (g : Contraction Y Z) (f : Contraction X Y) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

end Contraction

end BundledContraction

section PseudoEMetric

/-- For any `PseudoEMetricSpace` $X$, the singleton family $x \mapsto \{\mathrm{edist}(x, -)\}$
forms a local basis in the sense of `ApproachSpace.IsLocalBasis`. -/
lemma isLocalBasis_edist (X : Type u) [PseudoEMetricSpace X] :
    IsLocalBasis (fun x : X ↦ ({edist x} : Set (X → ℝ≥0∞))) := by
  intro x
  refine ⟨⟨edist x, Set.mem_singleton _⟩, ?_, ?_, ?_⟩
  · intro φ₁ hφ₁ φ₂ hφ₂
    rw [Set.mem_singleton_iff] at hφ₁ hφ₂
    subst hφ₁ hφ₂
    exact ⟨edist x, Set.mem_singleton _, le_rfl, le_rfl⟩
  · intro φ hφ
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact edist_self x
  · intro φ hφ ε _ ω
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    refine ⟨fun z ↦ edist z, fun z ↦ Set.mem_singleton _, fun y z ↦ ?_⟩
    exact inf_le_left.trans ((edist_triangle x y z).trans le_self_add)

/-- Canonical `ApproachSpace` structure induced by a `PseudoEMetricSpace` $X$, generated by the
local basis $x \mapsto \{\mathrm{edist}(x, -)\}$. -/
@[instance_reducible]
def ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] : ApproachSpace X :=
  ofLocalBasis (fun x : X ↦ ({edist x} : Set (X → ℝ≥0∞))) (isLocalBasis_edist X)

/-- The singleton family $x \mapsto \{\mathrm{edist}(x, -)\}$ satisfies
`ApproachSpace.HasLocalBasis` for `ApproachSpace.ofPseudoEMetricSpace`. -/
lemma hasLocalBasis_ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    @HasLocalBasis X (ofPseudoEMetricSpace X)
      (fun x : X ↦ ({edist x} : Set (X → ℝ≥0∞))) :=
  hasLocalBasis_ofLocalBasis _ (isLocalBasis_edist X)

/- `grind norm` registers this unfolding in `grind`'s normalizer (`grind =` erases the
class-typed argument `ofPseudoEMetricSpace X` to `_` during E-matching pattern extraction). -/
/-- A function $\varphi : X \to [0, \infty]$ belongs to the local ideal of
`ApproachSpace.ofPseudoEMetricSpace` at $x$ if and only if $\varphi \le \mathrm{edist}(x, -)$. -/
@[grind norm]
lemma mem_ofPseudoEMetricSpace_iff {X : Type u} [PseudoEMetricSpace X]
    (x : X) (φ : X → ℝ≥0∞) :
    φ ∈ (@localIdeal X (ofPseudoEMetricSpace X) x) ↔ φ ≤ edist x := by
  rw [ofPseudoEMetricSpace, mem_ofLocalBasis_iff, mem_saturate_iff]
  constructor
  · intro h y
    by_cases htop : edist x y = ⊤
    · simp [htop]
    · lift edist x y to ℝ≥0 using htop with d hd
      by_contra hgt
      rw [not_le] at hgt
      cases hφ : φ y with
      | top =>
        obtain ⟨ψ, hψ, hbound⟩ := h 1 zero_lt_one (d + 2)
        rw [Set.mem_singleton_iff] at hψ
        subst hψ
        have hb := hbound y
        rw [hφ, top_inf_eq, ← hd, ← ENNReal.coe_add, ENNReal.coe_le_coe] at hb
        have hlt : d + 1 < d + 2 := add_lt_add_right (by norm_num) d
        exact hlt.not_ge hb
      | coe r =>
        rw [hφ, ENNReal.coe_lt_coe] at hgt
        have hpos : 0 < (r - d) / 2 := half_pos (tsub_pos_of_lt hgt)
        obtain ⟨ψ, hψ, hbound⟩ := h ((r - d) / 2) hpos r
        rw [Set.mem_singleton_iff] at hψ
        subst hψ
        have hb := hbound y
        rw [hφ, inf_idem, ← hd, ← ENNReal.coe_add, ENNReal.coe_le_coe] at hb
        have hlt : d + (r - d) / 2 < r := by
          calc d + (r - d) / 2
              < d + (r - d) := add_lt_add_right (half_lt_self (tsub_pos_of_lt hgt)) d
            _ = r := add_tsub_cancel_of_le hgt.le
        exact hlt.not_ge hb
  · intro h ε _ ω
    exact ⟨edist x, Set.mem_singleton _, fun y ↦ inf_le_left.trans ((h y).trans le_self_add)⟩

/-- A map between `PseudoEMetricSpace`s is a contraction for `ApproachSpace.ofPseudoEMetricSpace`
if and only if it is non-expansive ($\mathrm{edist}(f(x), f(y)) \le \mathrm{edist}(x, y)$). -/
lemma isContraction_ofPseudoEMetricSpace_iff {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) :
    @IsContraction X Y (ofPseudoEMetricSpace X) (ofPseudoEMetricSpace Y) f ↔
      ∀ x y : X, edist (f x) (f y) ≤ edist x y := by
  rw [@isContraction_iff_localBasis X Y (ofPseudoEMetricSpace X) (ofPseudoEMetricSpace Y)
    _ (hasLocalBasis_ofPseudoEMetricSpace Y) f]
  constructor
  · intro hf x y
    have hmem := hf x (edist (f x)) (Set.mem_singleton _)
    rw [mem_ofPseudoEMetricSpace_iff] at hmem
    exact hmem y
  · intro h x φ' hφ'
    rw [Set.mem_singleton_iff] at hφ'
    subst hφ'
    rw [mem_ofPseudoEMetricSpace_iff]
    exact fun y ↦ h x y

/-- Canonical `ApproachSpace` structure on $\mathbb{R}$ induced by its Euclidean metric. -/
@[instance_reducible]
noncomputable def ofPseudoEMetricSpaceReal : ApproachSpace ℝ :=
  ofPseudoEMetricSpace ℝ

/-- On $\mathbb{R}$ equipped with `ApproachSpace.ofPseudoEMetricSpaceReal`, $\mathrm{edist}(0, -)$
belongs to the local ideal at $0$. -/
theorem edist_zero_mem_ofPseudoEMetricSpaceReal :
    edist (0 : ℝ) ∈ (@localIdeal ℝ ofPseudoEMetricSpaceReal 0) :=
  (mem_ofPseudoEMetricSpace_iff (0 : ℝ) (edist (0 : ℝ))).mpr le_rfl

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ is a contraction with respect to
`ApproachSpace.ofPseudoEMetricSpaceReal`. -/
theorem isContraction_add_one_real :
    @IsContraction ℝ ℝ ofPseudoEMetricSpaceReal ofPseudoEMetricSpaceReal
      (fun x : ℝ ↦ x + 1) := by
  rw [ofPseudoEMetricSpaceReal, isContraction_ofPseudoEMetricSpace_iff]
  intro x y
  simp [edist_dist, Real.dist_eq]

/-- The dilation $x \mapsto 2x$ on $\mathbb{R}$ fails to be a contraction with respect to
`ApproachSpace.ofPseudoEMetricSpaceReal`. -/
theorem not_isContraction_two_mul_real :
    ¬ @IsContraction ℝ ℝ ofPseudoEMetricSpaceReal ofPseudoEMetricSpaceReal
      (fun x : ℝ ↦ 2 * x) := by
  rw [ofPseudoEMetricSpaceReal, isContraction_ofPseudoEMetricSpace_iff]
  intro h
  have h01 := h 0 1
  simp only [mul_zero, mul_one, edist_dist, Real.dist_eq, zero_sub, abs_neg] at h01
  norm_num at h01

/-- Negative witness for (A1): the constant function $1$ on $\mathbb{R}$ does not vanish at $0$, so
$x \mapsto \{\mathrm{const}\, 1\}$ is not a `ApproachSpace.IsLocalBasis`. -/
theorem not_isLocalBasis_const_one_real :
    ¬ IsLocalBasis
      (fun _ : ℝ ↦ ({fun _ : ℝ ↦ (1 : ℝ≥0∞)} : Set (ℝ → ℝ≥0∞))) := by
  intro hB
  have h1 := (hB 0).2.2.1 (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (Set.mem_singleton _)
  simp at h1

/-- The constant function $1$ does not belong to the local ideal at $0$ in
`ApproachSpace.ofPseudoEMetricSpaceReal`. -/
theorem notMem_ofPseudoEMetricSpaceReal_const_one :
    (fun _ : ℝ ↦ (1 : ℝ≥0∞)) ∉ (@localIdeal ℝ ofPseudoEMetricSpaceReal 0) := by
  rw [ofPseudoEMetricSpaceReal, mem_ofPseudoEMetricSpace_iff]
  intro hle
  have h0 := hle 0
  simp at h0

end PseudoEMetric

end ApproachSpace

end ApproachSpaceBasic
