/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Dualization of Split Short Exact Sequences

This module develops the algebraic theory of split short exact sequences of modules and their
contravariant dualization under $\mathrm{Hom}_R(-, R)$:
- over any semiring $R$, the `Prop`-valued mixin classes `PaperLib.Module.Dual.IsSplitShortExact`
  and `PaperLib.Module.Dual.IsOrthogonalSplitShortExact` for diagrams
  $0 \to K \xrightarrow{\iota} A \xrightarrow{\pi} Q \to 0$ equipped with a retraction
  $\tau : A \to K$ and a section $\sigma : Q \to A$, automatic orthogonality $\tau(\sigma(q)) = 0$
  whenever $K$ or $A$ satisfies additive cancellation (`IsCancelAdd`, and hence over any ring $R$),
  and non-degenerate `[Nontrivial R]` positive and negative witnesses on $R \times R$;
- over any commutative semiring $R$, contravariant dualization of sections, retractions, and split
  decompositions yielding full short exactness of
  $0 \to Q^\vee \xrightarrow{\pi^\vee} A^\vee \xrightarrow{\iota^\vee} K^\vee \to 0$, preservation
  of orthogonal split short exactness under `Module.Dual.transpose`, and the explicit $R$-linear
  biproduct isomorphism `PaperLib.Module.Dual.splitDualProdEquiv`
  ($A^\vee \simeq_R Q^\vee \times K^\vee$, specialized over a commutative ring to
  `PaperLib.Module.Dual.splitDualProdEquivOfRing` without an explicit orthogonality hypothesis);
- over any commutative semiring $R$, specialization at $K = R$ via generator evaluation
  $\mathrm{ev}_{\iota(1)} : A^\vee \to R$, exactness of
  $Q^\vee \xrightarrow{\pi^\vee} A^\vee \xrightarrow{\mathrm{ev}_{\iota(1)}} R$, the base-semiring
  dual biproduct isomorphism `PaperLib.Module.Dual.splitRingDualProdEquiv`
  ($A^\vee \simeq_R Q^\vee \times R$), and concrete range and evaluation witnesses on $R \times R$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Module.Dual.IsSplitShortExact`: mixin predicate on $(\iota, \pi, \tau, \sigma)$ over a
  semiring $R$ asserting $\tau \circ \iota = \mathrm{id}_K$, $\pi \circ \sigma = \mathrm{id}_Q$,
  $\pi(\iota(k)) = 0$, and $\iota(\tau(a)) + \sigma(\pi(a)) = a$.
- `PaperLib.Module.Dual.IsOrthogonalSplitShortExact`: refinement of
  `PaperLib.Module.Dual.IsSplitShortExact` adding the cross-vanishing law $\tau(\sigma(q)) = 0$,
  automatic under `[IsCancelAdd K]` or `[IsCancelAdd A]` via
  `PaperLib.Module.Dual.IsSplitShortExact.toIsOrthogonalSplitShortExact`.
- `PaperLib.Module.Dual.splitDualProdEquiv`, `PaperLib.Module.Dual.splitDualProdEquivOfRing`,
  `PaperLib.Module.Dual.splitRingDualProdEquiv`: explicit $R$-linear dual biproduct equivalences
  $A^\vee \simeq_R Q^\vee \times K^\vee$ and $A^\vee \simeq_R Q^\vee \times R$.

## Main results

- `PaperLib.Module.Dual.dual_injective_of_section`,
  `PaperLib.Module.Dual.transpose_surjective_of_retraction`,
  `PaperLib.Module.Dual.transpose_comp_section_add_transpose_comp_retraction`,
  `PaperLib.Module.Dual.mem_range_transpose_iff_of_split`,
  `PaperLib.Module.Dual.exact_transpose_transpose_of_split`,
  `PaperLib.Module.Dual.IsSplitShortExact.exact_transpose`: exactness and operator decomposition
  of the dual sequence
  $0 \to Q^\vee \xrightarrow{\pi^\vee} A^\vee \xrightarrow{\iota^\vee} K^\vee \to 0$.
- `PaperLib.Module.Dual.IsOrthogonalSplitShortExact.transpose`: preservation of orthogonal split
  short exactness under transposition.
- `PaperLib.Module.Dual.dual_surjective_of_retraction`, `PaperLib.Module.Dual.dual_exact_of_split`,
  `PaperLib.Module.Dual.exact_transpose_of_split`: generator evaluation exactness for split
  extensions $0 \to R \xrightarrow{\iota} A \xrightarrow{\pi} Q \to 0$.

## References

- N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189, Springer,
  New York, 1999, DOI `10.1007/978-1-4612-0525-8`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer, New York, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib.Module.Dual

section SemiringSplitShortExact

variable {R K A Q : Type*} [Semiring R] [AddCommMonoid K] [Module R K]
  [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]

/-- Over a semiring $R$, a quadruple of $R$-linear maps
$(\iota : K \to A,\, \pi : A \to Q,\, \tau : A \to K,\, \sigma : Q \to A)$ forms a split short
exact sequence (`PaperLib.Module.Dual.IsSplitShortExact`) if $\tau \circ \iota = \mathrm{id}_K$,
$\pi \circ \sigma = \mathrm{id}_Q$, $\pi(\iota(k)) = 0$ for all $k \in K$, and
$\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$. -/
class IsSplitShortExact (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) : Prop where
  /-- The retraction $\tau$ is a left inverse to the inclusion $\iota$:
  $\tau \circ \iota = \mathrm{id}_K$. -/
  retraction_comp_inclusion : τ ∘ₗ ι = LinearMap.id
  /-- The section $\sigma$ is a right inverse to the projection $\pi$:
  $\pi \circ \sigma = \mathrm{id}_Q$. -/
  projection_comp_section : π ∘ₗ σ = LinearMap.id
  /-- The composite $\pi \circ \iota$ vanishes on every $k \in K$. -/
  projection_comp_inclusion : ∀ k : K, π (ι k) = 0
  /-- Every element $a \in A$ decomposes as $\iota(\tau(a)) + \sigma(\pi(a)) = a$. -/
  inclusion_retraction_add_section_projection : ∀ a : A, ι (τ a) + σ (π a) = a

/-- Logical characterization of `PaperLib.Module.Dual.IsSplitShortExact` in terms of its four
defining identities over a semiring $R$. -/
@[grind =]
theorem isSplitShortExact_iff {ι : K →ₗ[R] A} {π : A →ₗ[R] Q}
    {τ : A →ₗ[R] K} {σ : Q →ₗ[R] A} :
    IsSplitShortExact ι π τ σ ↔
      τ ∘ₗ ι = LinearMap.id ∧ π ∘ₗ σ = LinearMap.id ∧
        (∀ k : K, π (ι k) = 0) ∧ ∀ a : A, ι (τ a) + σ (π a) = a :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Pointwise left-inverse identity $\tau(\iota(k)) = k$ for a split short exact sequence over a
semiring $R$. -/
theorem IsSplitShortExact.retraction_inclusion (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) [IsSplitShortExact ι π τ σ] (k : K) :
    τ (ι k) = k :=
  LinearMap.congr_fun (retraction_comp_inclusion (π := π) (σ := σ)) k

/-- Pointwise right-inverse identity $\pi(\sigma(q)) = q$ for a split short exact sequence over a
semiring $R$. -/
theorem IsSplitShortExact.projection_section (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) [IsSplitShortExact ι π τ σ] (q : Q) :
    π (σ q) = q :=
  LinearMap.congr_fun (projection_comp_section (ι := ι) (τ := τ)) q

/-- Operator-level vanishing $\pi \circ \iota = 0$ for a split short exact sequence over a
semiring $R$. -/
theorem IsSplitShortExact.projection_comp_inclusion_eq_zero (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) [IsSplitShortExact ι π τ σ] :
    π ∘ₗ ι = 0 :=
  LinearMap.ext (projection_comp_inclusion (τ := τ) (σ := σ))

/-- Operator-level resolution of the identity $\iota \circ \tau + \sigma \circ \pi = \mathrm{id}_A$
for a split short exact sequence over a semiring $R$. -/
theorem IsSplitShortExact.inclusion_comp_retraction_add_section_comp_projection
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] :
    ι ∘ₗ τ + σ ∘ₗ π = LinearMap.id :=
  LinearMap.ext (inclusion_retraction_add_section_projection (ι := ι) (π := π) (τ := τ) (σ := σ))

/-- In any split short exact sequence over a semiring $R$, the inclusion $\iota : K \to A$ is
injective. -/
theorem IsSplitShortExact.inclusion_injective (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) [IsSplitShortExact ι π τ σ] :
    Function.Injective ι :=
  Function.LeftInverse.injective (retraction_inclusion ι π τ σ)

/-- In any split short exact sequence over a semiring $R$, the projection $\pi : A \to Q$ is
surjective. -/
theorem IsSplitShortExact.projection_surjective (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) [IsSplitShortExact ι π τ σ] :
    Function.Surjective π :=
  Function.RightInverse.surjective (projection_section ι π τ σ)

/-- In any split short exact sequence over a semiring $R$, the pair $(\iota, \pi)$ is exact at $A$
in the sense of `Function.Exact`. -/
theorem IsSplitShortExact.exact (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) [IsSplitShortExact ι π τ σ] :
    Function.Exact ι π := by
  intro a
  refine ⟨fun ha ↦ ⟨τ a, ?_⟩, ?_⟩
  · have hdecomp :=
      inclusion_retraction_add_section_projection (ι := ι) (π := π) (τ := τ) (σ := σ) a
    simpa [ha] using hdecomp
  · rintro ⟨k, rfl⟩
    exact projection_comp_inclusion (τ := τ) (σ := σ) k

/-- Over a semiring $R$, a quadruple $(\iota, \pi, \tau, \sigma)$ of $R$-linear maps forms an
orthogonal split short exact sequence (`PaperLib.Module.Dual.IsOrthogonalSplitShortExact`, or split
biproduct datum) if it satisfies `PaperLib.Module.Dual.IsSplitShortExact` and the retraction
annihilates the section: $\tau(\sigma(q)) = 0$ for all $q \in Q$. -/
class IsOrthogonalSplitShortExact (ι : K →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A) : Prop extends IsSplitShortExact ι π τ σ where
  /-- Cross-orthogonality between retraction and section: $\tau(\sigma(q)) = 0$ for every
  $q \in Q$. -/
  retraction_comp_section : ∀ q : Q, τ (σ q) = 0

/-- Logical characterization of `PaperLib.Module.Dual.IsOrthogonalSplitShortExact` in terms of its
five defining identities over a semiring $R$. -/
@[grind =]
theorem isOrthogonalSplitShortExact_iff {ι : K →ₗ[R] A} {π : A →ₗ[R] Q}
    {τ : A →ₗ[R] K} {σ : Q →ₗ[R] A} :
    IsOrthogonalSplitShortExact ι π τ σ ↔
      τ ∘ₗ ι = LinearMap.id ∧ π ∘ₗ σ = LinearMap.id ∧
        (∀ k : K, π (ι k) = 0) ∧ (∀ a : A, ι (τ a) + σ (π a) = a) ∧
          ∀ q : Q, τ (σ q) = 0 :=
  ⟨fun h ↦ ⟨h.1.1, h.1.2, h.1.3, h.1.4, h.2⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦
      { toIsSplitShortExact := ⟨h1, h2, h3, h4⟩, retraction_comp_section := h5 }⟩

/-- Characterization of `PaperLib.Module.Dual.IsOrthogonalSplitShortExact` as the conjunction of
`PaperLib.Module.Dual.IsSplitShortExact` and $\forall q \in Q,\; \tau(\sigma(q)) = 0$. -/
theorem isOrthogonalSplitShortExact_iff_isSplitShortExact {ι : K →ₗ[R] A} {π : A →ₗ[R] Q}
    {τ : A →ₗ[R] K} {σ : Q →ₗ[R] A} :
    IsOrthogonalSplitShortExact ι π τ σ ↔
      IsSplitShortExact ι π τ σ ∧ ∀ q : Q, τ (σ q) = 0 :=
  ⟨fun h ↦ ⟨h.toIsSplitShortExact, h.retraction_comp_section⟩,
    fun ⟨h1, h2⟩ ↦ { toIsSplitShortExact := h1, retraction_comp_section := h2 }⟩

/-- Operator-level vanishing $\tau \circ \sigma = 0$ for an orthogonal split short exact sequence
over a semiring $R$. -/
theorem IsOrthogonalSplitShortExact.retraction_comp_section_eq_zero
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    τ ∘ₗ σ = 0 :=
  LinearMap.ext (retraction_comp_section (ι := ι) (π := π))

end SemiringSplitShortExact

section CancelAddOrthogonality

/-- Over a semiring $R$, if $(\iota, \pi, \tau, \sigma)$ satisfies
`PaperLib.Module.Dual.IsSplitShortExact` and the kernel module $K$ satisfies additive cancellation
(`IsCancelAdd K`), then $\tau(\sigma(q)) = 0$ holds automatically for every $q \in Q$. -/
theorem IsSplitShortExact.retraction_section_eq_zero_of_isCancelAdd
    {R K A Q : Type*} [Semiring R]
    [AddCommMonoid K] [IsCancelAdd K] [Module R K]
    [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] (q : Q) :
    τ (σ q) = 0 := by
  have hdecomp : ι (τ (σ q)) + σ q = σ q := by
    simpa [projection_section ι π τ σ q] using
      inclusion_retraction_add_section_projection (ι := ι) (π := π) (τ := τ) (σ := σ) (σ q)
  have hτ : τ (σ q) + τ (σ q) = 0 + τ (σ q) := by
    calc τ (σ q) + τ (σ q)
        = τ (ι (τ (σ q))) + τ (σ q) := by rw [retraction_inclusion ι π τ σ]
      _ = τ (ι (τ (σ q)) + σ q) := (map_add τ _ _).symm
      _ = τ (σ q) := congrArg τ hdecomp
      _ = 0 + τ (σ q) := (zero_add _).symm
  exact add_right_cancel hτ

/-- Over a semiring $R$, if $(\iota, \pi, \tau, \sigma)$ satisfies
`PaperLib.Module.Dual.IsSplitShortExact` and the middle module $A$ satisfies additive cancellation
(`IsCancelAdd A`), then $\tau(\sigma(q)) = 0$ holds automatically for every $q \in Q$. -/
theorem IsSplitShortExact.retraction_section_eq_zero_of_isCancelAdd_mid
    {R K A Q : Type*} [Semiring R]
    [AddCommMonoid K] [Module R K]
    [AddCommMonoid A] [IsCancelAdd A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] (q : Q) :
    τ (σ q) = 0 := by
  have hdecomp : ι (τ (σ q)) + σ q = 0 + σ q := by
    rw [zero_add]
    simpa [projection_section ι π τ σ q] using
      inclusion_retraction_add_section_projection (ι := ι) (π := π) (τ := τ) (σ := σ) (σ q)
  have hι : ι (τ (σ q)) = 0 := add_right_cancel hdecomp
  calc τ (σ q)
      = τ (ι (τ (σ q))) := (retraction_inclusion ι π τ σ (τ (σ q))).symm
    _ = τ 0 := congrArg τ hι
    _ = 0 := map_zero τ

/-- Over a semiring $R$, if $(\iota, \pi, \tau, \sigma)$ satisfies
`PaperLib.Module.Dual.IsSplitShortExact` and either $K$ or $A$ satisfies additive cancellation
(`IsCancelAdd K ∨ IsCancelAdd A`), then $\tau(\sigma(q)) = 0$ for every $q \in Q$. -/
theorem IsSplitShortExact.retraction_section_eq_zero_of_isCancelAdd_or
    {R K A Q : Type*} [Semiring R]
    [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] (hcancel : IsCancelAdd K ∨ IsCancelAdd A) (q : Q) :
    τ (σ q) = 0 := by
  rcases hcancel with hK | hA
  · exact @retraction_section_eq_zero_of_isCancelAdd R K A Q _ _ hK _ _ _ _ _ ι π τ σ _ q
  · exact @retraction_section_eq_zero_of_isCancelAdd_mid R K A Q _ _ _ _ hA _ _ _ ι π τ σ _ q

/-- Over a semiring $R$, any `PaperLib.Module.Dual.IsSplitShortExact` sequence whose kernel $K$
satisfies `IsCancelAdd K` automatically upgrades to
`PaperLib.Module.Dual.IsOrthogonalSplitShortExact`. -/
theorem IsSplitShortExact.toIsOrthogonalSplitShortExact
    {R K A Q : Type*} [Semiring R]
    [AddCommMonoid K] [IsCancelAdd K] [Module R K]
    [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    {ι : K →ₗ[R] A} {π : A →ₗ[R] Q} {τ : A →ₗ[R] K} {σ : Q →ₗ[R] A}
    [h : IsSplitShortExact ι π τ σ] :
    IsOrthogonalSplitShortExact ι π τ σ :=
  { h with retraction_comp_section := retraction_section_eq_zero_of_isCancelAdd ι π τ σ }

/-- Over a semiring $R$, any `PaperLib.Module.Dual.IsSplitShortExact` sequence whose middle module
$A$ satisfies `IsCancelAdd A` automatically upgrades to
`PaperLib.Module.Dual.IsOrthogonalSplitShortExact`. -/
theorem IsSplitShortExact.toIsOrthogonalSplitShortExact_of_isCancelAdd_mid
    {R K A Q : Type*} [Semiring R]
    [AddCommMonoid K] [Module R K]
    [AddCommMonoid A] [IsCancelAdd A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    {ι : K →ₗ[R] A} {π : A →ₗ[R] Q} {τ : A →ₗ[R] K} {σ : Q →ₗ[R] A}
    [h : IsSplitShortExact ι π τ σ] :
    IsOrthogonalSplitShortExact ι π τ σ :=
  { h with retraction_comp_section := retraction_section_eq_zero_of_isCancelAdd_mid ι π τ σ }

end CancelAddOrthogonality

section RingOrthogonality

variable {R K A Q : Type*} [Ring R] [AddCommGroup K] [Module R K]
  [AddCommGroup A] [Module R A] [AddCommGroup Q] [Module R Q]

/-- Over a ring $R$, every split short exact sequence of $R$-modules automatically satisfies
$\tau(\sigma(q)) = 0$ for all $q \in Q$. -/
theorem IsSplitShortExact.retraction_section_eq_zero_of_ring
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] (q : Q) :
    τ (σ q) = 0 :=
  retraction_section_eq_zero_of_isCancelAdd ι π τ σ q

/-- Over a ring $R$, every `PaperLib.Module.Dual.IsSplitShortExact` sequence of $R$-modules is
automatically an orthogonal split short exact sequence
(`PaperLib.Module.Dual.IsOrthogonalSplitShortExact`). -/
theorem IsSplitShortExact.toIsOrthogonalSplitShortExact_of_ring
    {ι : K →ₗ[R] A} {π : A →ₗ[R] Q} {τ : A →ₗ[R] K} {σ : Q →ₗ[R] A}
    [h : IsSplitShortExact ι π τ σ] :
    IsOrthogonalSplitShortExact ι π τ σ :=
  h.toIsOrthogonalSplitShortExact

end RingOrthogonality

section SemiringProdWitnesses

/-- Over any semiring $R$, the canonical product maps
$(\mathrm{inl}, \mathrm{snd}, \mathrm{fst}, \mathrm{inr})$ on $K \times Q$ form an orthogonal split
short exact sequence. -/
instance instIsOrthogonalSplitShortExactInlSndFstInr
    (R K Q : Type*) [Semiring R] [AddCommMonoid K] [Module R K]
    [AddCommMonoid Q] [Module R Q] :
    IsOrthogonalSplitShortExact
      (LinearMap.inl R K Q) (LinearMap.snd R K Q)
      (LinearMap.fst R K Q) (LinearMap.inr R K Q) where
  retraction_comp_inclusion := LinearMap.fst_comp_inl R K Q
  projection_comp_section := LinearMap.snd_comp_inr R K Q
  projection_comp_inclusion _ := rfl
  inclusion_retraction_add_section_projection p := Prod.ext (add_zero p.1) (zero_add p.2)
  retraction_comp_section _ := rfl

/-- Over any semiring $R$, $(\mathrm{inl}, \mathrm{snd}, \mathrm{fst}, \mathrm{inr})$ on
$R \times R$ satisfies `PaperLib.Module.Dual.IsOrthogonalSplitShortExact`. -/
theorem isOrthogonalSplitShortExact_inl_snd_fst_inr (R : Type*) [Semiring R] :
    IsOrthogonalSplitShortExact
      (LinearMap.inl R R R) (LinearMap.snd R R R)
      (LinearMap.fst R R R) (LinearMap.inr R R R) :=
  inferInstance

/-- Over any semiring $R$, $(\mathrm{inl}, \mathrm{snd}, \mathrm{fst}, \mathrm{inr})$ on
$R \times R$ satisfies `PaperLib.Module.Dual.IsSplitShortExact`. -/
theorem isSplitShortExact_inl_snd_fst_inr (R : Type*) [Semiring R] :
    IsSplitShortExact
      (LinearMap.inl R R R) (LinearMap.snd R R R)
      (LinearMap.fst R R R) (LinearMap.inr R R R) :=
  inferInstance

private lemma inl_ne_zero_of_nontrivial (R : Type*) [Semiring R] [Nontrivial R] :
    LinearMap.inl R R R ≠ 0 := by
  intro h
  have h1 : (LinearMap.inl R R R) (1 : R) = 0 := LinearMap.congr_fun h 1
  exact one_ne_zero (congrArg Prod.fst h1)

private lemma snd_ne_zero_of_nontrivial (R : Type*) [Semiring R] [Nontrivial R] :
    LinearMap.snd R R R ≠ 0 := by
  intro h
  have h1 : (LinearMap.snd R R R) ((0 : R), (1 : R)) = 0 := LinearMap.congr_fun h (0, 1)
  exact one_ne_zero h1

/-- Over a nontrivial semiring $R$, equipping $\mathrm{inl} : R \to R \times R$ and
$\mathrm{snd} : R \times R \to R$ with zero retraction and zero section does not satisfy
`PaperLib.Module.Dual.IsSplitShortExact`. -/
theorem not_isSplitShortExact_inl_snd_zero_zero (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ IsSplitShortExact (LinearMap.inl R R R) (LinearMap.snd R R R) 0 0 := by
  intro h
  have h1 : ((0 : R × R →ₗ[R] R) ∘ₗ LinearMap.inl R R R) 1 = (LinearMap.id : R →ₗ[R] R) 1 :=
    LinearMap.congr_fun h.retraction_comp_inclusion 1
  exact zero_ne_one h1

/-- Over a nontrivial semiring $R$, equipping $\mathrm{inl} : R \to R \times R$ and
$\mathrm{snd} : R \times R \to R$ with zero retraction and zero section does not satisfy
`PaperLib.Module.Dual.IsOrthogonalSplitShortExact`. -/
theorem not_isOrthogonalSplitShortExact_inl_snd_zero_zero
    (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ IsOrthogonalSplitShortExact (LinearMap.inl R R R) (LinearMap.snd R R R) 0 0 :=
  fun h ↦ not_isSplitShortExact_inl_snd_zero_zero R h.toIsSplitShortExact

/-- Non-vacuity witness: over any nontrivial semiring $R$, there exist nonzero $R$-linear maps
$\iota : R \to R \times R$ and $\pi : R \times R \to R$ together with $\tau$ and $\sigma$
satisfying `PaperLib.Module.Dual.IsSplitShortExact`. -/
theorem exists_isSplitShortExact (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (ι : R →ₗ[R] R × R) (π : R × R →ₗ[R] R)
      (τ : R × R →ₗ[R] R) (σ : R →ₗ[R] R × R),
      ι ≠ 0 ∧ π ≠ 0 ∧ IsSplitShortExact ι π τ σ :=
  ⟨LinearMap.inl R R R, LinearMap.snd R R R, LinearMap.fst R R R, LinearMap.inr R R R,
    inl_ne_zero_of_nontrivial R, snd_ne_zero_of_nontrivial R, isSplitShortExact_inl_snd_fst_inr R⟩

/-- Non-tautology witness: over any nontrivial semiring $R$, there exist nonzero $R$-linear maps
$\iota : R \to R \times R$ and $\pi : R \times R \to R$ together with $\tau$ and $\sigma$
violating `PaperLib.Module.Dual.IsSplitShortExact`. -/
theorem exists_not_isSplitShortExact (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (ι : R →ₗ[R] R × R) (π : R × R →ₗ[R] R)
      (τ : R × R →ₗ[R] R) (σ : R →ₗ[R] R × R),
      ι ≠ 0 ∧ π ≠ 0 ∧ ¬ IsSplitShortExact ι π τ σ :=
  ⟨LinearMap.inl R R R, LinearMap.snd R R R, 0, 0,
    inl_ne_zero_of_nontrivial R, snd_ne_zero_of_nontrivial R,
    not_isSplitShortExact_inl_snd_zero_zero R⟩

/-- Non-vacuity witness: over any nontrivial semiring $R$, there exist nonzero $R$-linear maps
$\iota : R \to R \times R$ and $\pi : R \times R \to R$ together with $\tau$ and $\sigma$
satisfying `PaperLib.Module.Dual.IsOrthogonalSplitShortExact`. -/
theorem exists_isOrthogonalSplitShortExact (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (ι : R →ₗ[R] R × R) (π : R × R →ₗ[R] R)
      (τ : R × R →ₗ[R] R) (σ : R →ₗ[R] R × R),
      ι ≠ 0 ∧ π ≠ 0 ∧ IsOrthogonalSplitShortExact ι π τ σ :=
  ⟨LinearMap.inl R R R, LinearMap.snd R R R, LinearMap.fst R R R, LinearMap.inr R R R,
    inl_ne_zero_of_nontrivial R, snd_ne_zero_of_nontrivial R,
    isOrthogonalSplitShortExact_inl_snd_fst_inr R⟩

/-- Non-tautology witness: over any nontrivial semiring $R$, there exist nonzero $R$-linear maps
$\iota : R \to R \times R$ and $\pi : R \times R \to R$ together with $\tau$ and $\sigma$
violating `PaperLib.Module.Dual.IsOrthogonalSplitShortExact`. -/
theorem exists_not_isOrthogonalSplitShortExact (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (ι : R →ₗ[R] R × R) (π : R × R →ₗ[R] R)
      (τ : R × R →ₗ[R] R) (σ : R →ₗ[R] R × R),
      ι ≠ 0 ∧ π ≠ 0 ∧ ¬ IsOrthogonalSplitShortExact ι π τ σ :=
  ⟨LinearMap.inl R R R, LinearMap.snd R R R, 0, 0,
    inl_ne_zero_of_nontrivial R, snd_ne_zero_of_nontrivial R,
    not_isOrthogonalSplitShortExact_inl_snd_zero_zero R⟩

end SemiringProdWitnesses

section CommSemiringDualSplitExact

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring $R$, if $\pi : A \to Q$ admits an $R$-linear section
$\sigma : Q \to A$ with $\pi \circ \sigma = \mathrm{id}_Q$, then
$\sigma^\vee \circ \pi^\vee = \mathrm{id}_{Q^\vee}$. -/
theorem transpose_comp_transpose_of_section
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (π : A →ₗ[R] Q) (σ : Q →ₗ[R] A) (hπσ : π.comp σ = LinearMap.id) :
    (Module.Dual.transpose (R := R) σ).comp (Module.Dual.transpose (R := R) π) = LinearMap.id := by
  rw [← Module.Dual.transpose_comp, hπσ]
  ext
  rfl

/-- Over a commutative semiring $R$, if $\pi : A \to Q$ admits an $R$-linear section
$\sigma : Q \to A$ with $\pi \circ \sigma = \mathrm{id}_Q$, then the transpose map
$\pi^\vee : \mathrm{Hom}_R(Q, R) \to \mathrm{Hom}_R(A, R)$ is injective. -/
theorem dual_injective_of_section
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (π : A →ₗ[R] Q) (σ : Q →ₗ[R] A) (hπσ : π.comp σ = LinearMap.id) :
    Function.Injective (Module.Dual.transpose (R := R) π) :=
  Function.LeftInverse.injective (g := Module.Dual.transpose (R := R) σ)
    (LinearMap.congr_fun (transpose_comp_transpose_of_section π σ hπσ))

/-- Over a commutative semiring $R$, if $\iota : K \to A$ admits an $R$-linear retraction
$\tau : A \to K$ with $\tau \circ \iota = \mathrm{id}_K$, then
$\iota^\vee \circ \tau^\vee = \mathrm{id}_{K^\vee}$. -/
theorem transpose_comp_transpose_of_retraction
    {K A : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    (ι : K →ₗ[R] A) (τ : A →ₗ[R] K) (hτι : τ.comp ι = LinearMap.id) :
    (Module.Dual.transpose (R := R) ι).comp (Module.Dual.transpose (R := R) τ) = LinearMap.id := by
  rw [← Module.Dual.transpose_comp, hτι]
  ext
  rfl

/-- Over a commutative semiring $R$, if $\iota : K \to A$ admits an $R$-linear retraction
$\tau : A \to K$ with $\tau \circ \iota = \mathrm{id}_K$, then the transpose map
$\iota^\vee : \mathrm{Hom}_R(A, R) \to \mathrm{Hom}_R(K, R)$ is surjective. -/
theorem transpose_surjective_of_retraction
    {K A : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    (ι : K →ₗ[R] A) (τ : A →ₗ[R] K) (hτι : τ.comp ι = LinearMap.id) :
    Function.Surjective (Module.Dual.transpose (R := R) ι) :=
  Function.RightInverse.surjective (g := Module.Dual.transpose (R := R) τ)
    (LinearMap.congr_fun (transpose_comp_transpose_of_retraction ι τ hτι))

/-- Over a commutative semiring $R$, if $\pi(\iota(k)) = 0$ for every $k \in K$, then the composite
transpose $\iota^\vee \circ \pi^\vee : Q^\vee \to K^\vee$ is zero. -/
theorem transpose_comp_transpose_eq_zero
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (hπι : ∀ k : K, π (ι k) = 0) :
    (Module.Dual.transpose (R := R) ι).comp (Module.Dual.transpose (R := R) π) = 0 := by
  ext ψ k
  simp [Module.Dual.transpose_apply, hπι k]

/-- Over a commutative semiring $R$, if $\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$,
then every linear form $\varphi \in A^\vee$ decomposes as
$\pi^\vee(\sigma^\vee(\varphi)) + \tau^\vee(\iota^\vee(\varphi)) = \varphi$. -/
theorem transpose_section_add_transpose_retraction
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) (φ : Module.Dual R A) :
    Module.Dual.transpose (R := R) π (Module.Dual.transpose (R := R) σ φ) +
      Module.Dual.transpose (R := R) τ (Module.Dual.transpose (R := R) ι φ) = φ := by
  ext a
  calc (Module.Dual.transpose (R := R) π (Module.Dual.transpose (R := R) σ φ) +
          Module.Dual.transpose (R := R) τ (Module.Dual.transpose (R := R) ι φ)) a
      = φ (σ (π a)) + φ (ι (τ a)) := rfl
    _ = φ (ι (τ a)) + φ (σ (π a)) := add_comm _ _
    _ = φ (ι (τ a) + σ (π a)) := (map_add φ _ _).symm
    _ = φ a := congrArg φ (hsplit a)

/-- Operator-level dual decomposition
$\pi^\vee \circ \sigma^\vee + \tau^\vee \circ \iota^\vee = \mathrm{id}_{A^\vee}$ over a commutative
semiring $R$ when $\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$. -/
theorem transpose_comp_section_add_transpose_comp_retraction
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) :
    (Module.Dual.transpose (R := R) π).comp (Module.Dual.transpose (R := R) σ) +
      (Module.Dual.transpose (R := R) τ).comp (Module.Dual.transpose (R := R) ι) = LinearMap.id :=
  LinearMap.ext (transpose_section_add_transpose_retraction ι π τ σ hsplit)

/-- Over a commutative semiring $R$, if $\pi(\iota(k)) = 0$ for all $k \in K$ and
$\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$, then a linear form $\varphi \in A^\vee$
lies in the range of $\pi^\vee : Q^\vee \to A^\vee$ if and only if $\iota^\vee(\varphi) = 0$. -/
theorem mem_range_transpose_iff_of_split
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    (hπι : ∀ k : K, π (ι k) = 0)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) (φ : Module.Dual R A) :
    φ ∈ LinearMap.range (Module.Dual.transpose (R := R) π) ↔
      Module.Dual.transpose (R := R) ι φ = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact LinearMap.congr_fun (transpose_comp_transpose_eq_zero ι π hπι) ψ
  · intro hφ
    refine ⟨Module.Dual.transpose (R := R) σ φ, ?_⟩
    have hdecomp := transpose_section_add_transpose_retraction ι π τ σ hsplit φ
    simpa [hφ] using hdecomp

/-- Over a commutative semiring $R$, if $\pi(\iota(k)) = 0$ for all $k \in K$ and
$\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$, then
$\mathrm{im}(\pi^\vee) = \ker(\iota^\vee)$ as submodules of $A^\vee$. -/
theorem range_transpose_eq_ker_transpose_of_split
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    (hπι : ∀ k : K, π (ι k) = 0)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) :
    LinearMap.range (Module.Dual.transpose (R := R) π) =
      LinearMap.ker (Module.Dual.transpose (R := R) ι) := by
  ext φ
  exact mem_range_transpose_iff_of_split ι π τ σ hπι hsplit φ

/-- Over a commutative semiring $R$, if $\pi(\iota(k)) = 0$ for all $k \in K$ and
$\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$, then the transpose maps
$\pi^\vee : Q^\vee \to A^\vee$ and $\iota^\vee : A^\vee \to K^\vee$ form an exact pair in the
sense of `Function.Exact`. -/
theorem exact_transpose_transpose_of_split
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    (hπι : ∀ k : K, π (ι k) = 0)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) :
    Function.Exact (Module.Dual.transpose (R := R) π)
      (Module.Dual.transpose (R := R) ι) :=
  fun φ ↦ (mem_range_transpose_iff_of_split ι π τ σ hπι hsplit φ).symm

/-- Over a commutative semiring $R$, dualizing any `PaperLib.Module.Dual.IsSplitShortExact` sequence
$(\iota, \pi, \tau, \sigma)$ yields a split short exact sequence
$(\pi^\vee, \iota^\vee, \sigma^\vee, \tau^\vee)$ of dual $R$-modules. -/
theorem IsSplitShortExact.transpose
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] :
    IsSplitShortExact
      (Module.Dual.transpose (R := R) π) (Module.Dual.transpose (R := R) ι)
      (Module.Dual.transpose (R := R) σ) (Module.Dual.transpose (R := R) τ) where
  retraction_comp_inclusion :=
    transpose_comp_transpose_of_section π σ (projection_comp_section (ι := ι) (τ := τ))
  projection_comp_section :=
    transpose_comp_transpose_of_retraction ι τ (retraction_comp_inclusion (π := π) (σ := σ))
  projection_comp_inclusion ψ :=
    LinearMap.congr_fun
      (transpose_comp_transpose_eq_zero ι π (projection_comp_inclusion (τ := τ) (σ := σ))) ψ
  inclusion_retraction_add_section_projection :=
    transpose_section_add_transpose_retraction ι π τ σ
      (inclusion_retraction_add_section_projection (ι := ι) (π := π) (τ := τ) (σ := σ))

/-- Over a commutative semiring $R$, for any `PaperLib.Module.Dual.IsSplitShortExact` datum
$(\iota, \pi, \tau, \sigma)$, the dual sequence
$0 \to Q^\vee \xrightarrow{\pi^\vee} A^\vee \xrightarrow{\iota^\vee} K^\vee \to 0$ is exact at
every term: $\pi^\vee$ is injective, $(\pi^\vee, \iota^\vee)$ is exact at $A^\vee$, and
$\iota^\vee$ is surjective. -/
theorem IsSplitShortExact.exact_transpose
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] :
    Function.Injective (Module.Dual.transpose (R := R) π) ∧
      Function.Exact (Module.Dual.transpose (R := R) π) (Module.Dual.transpose (R := R) ι) ∧
      Function.Surjective (Module.Dual.transpose (R := R) ι) :=
  ⟨dual_injective_of_section π σ (projection_comp_section (ι := ι) (τ := τ)),
    exact_transpose_transpose_of_split ι π τ σ
      (projection_comp_inclusion (τ := τ) (σ := σ))
      (inclusion_retraction_add_section_projection (ι := ι) (π := π) (τ := τ) (σ := σ)),
    transpose_surjective_of_retraction ι τ (retraction_comp_inclusion (π := π) (σ := σ))⟩

/-- Over a commutative semiring $R$, dualizing any
`PaperLib.Module.Dual.IsOrthogonalSplitShortExact` sequence $(\iota, \pi, \tau, \sigma)$ yields an
orthogonal split short exact sequence $(\pi^\vee, \iota^\vee, \sigma^\vee, \tau^\vee)$ of dual
$R$-modules. -/
theorem IsOrthogonalSplitShortExact.transpose
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    IsOrthogonalSplitShortExact
      (Module.Dual.transpose (R := R) π) (Module.Dual.transpose (R := R) ι)
      (Module.Dual.transpose (R := R) σ) (Module.Dual.transpose (R := R) τ) where
  toIsSplitShortExact := IsSplitShortExact.transpose ι π τ σ
  retraction_comp_section χ :=
    LinearMap.congr_fun
      (transpose_comp_transpose_eq_zero σ τ (retraction_comp_section (ι := ι) (π := π))) χ

/-- Over a commutative semiring $R$, for an orthogonal split short exact sequence
$(\iota, \pi, \tau, \sigma)$, the forward product map $(\sigma^\vee, \iota^\vee)$ is a left inverse
of the coproduct map $\pi^\vee + \tau^\vee$ on $Q^\vee \times K^\vee$. -/
theorem transpose_prod_comp_coprod_eq_id
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    ((Module.Dual.transpose (R := R) σ).prod (Module.Dual.transpose (R := R) ι)).comp
        ((Module.Dual.transpose (R := R) π).coprod (Module.Dual.transpose (R := R) τ)) =
      LinearMap.id := by
  have hd := IsOrthogonalSplitShortExact.transpose ι π τ σ
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · have h1 :
        Module.Dual.transpose (R := R) σ (Module.Dual.transpose (R := R) π p.1) = p.1 :=
      LinearMap.congr_fun hd.retraction_comp_inclusion p.1
    calc Module.Dual.transpose (R := R) σ
            (Module.Dual.transpose (R := R) π p.1 + Module.Dual.transpose (R := R) τ p.2)
        = Module.Dual.transpose (R := R) σ (Module.Dual.transpose (R := R) π p.1) +
            Module.Dual.transpose (R := R) σ (Module.Dual.transpose (R := R) τ p.2) :=
          map_add _ _ _
      _ = p.1 + 0 := by rw [h1, hd.retraction_comp_section p.2]
      _ = p.1 := add_zero p.1
  · have h2 :
        Module.Dual.transpose (R := R) ι (Module.Dual.transpose (R := R) τ p.2) = p.2 :=
      LinearMap.congr_fun hd.projection_comp_section p.2
    calc Module.Dual.transpose (R := R) ι
            (Module.Dual.transpose (R := R) π p.1 + Module.Dual.transpose (R := R) τ p.2)
        = Module.Dual.transpose (R := R) ι (Module.Dual.transpose (R := R) π p.1) +
            Module.Dual.transpose (R := R) ι (Module.Dual.transpose (R := R) τ p.2) :=
          map_add _ _ _
      _ = 0 + p.2 := by rw [hd.projection_comp_inclusion p.1, h2]
      _ = p.2 := zero_add p.2

/-- Over a commutative semiring $R$, for a split short exact sequence $(\iota, \pi, \tau, \sigma)$,
the coproduct map $\pi^\vee + \tau^\vee$ is a left inverse of the forward product map
$(\sigma^\vee, \iota^\vee)$ on $A^\vee$. -/
theorem transpose_coprod_comp_prod_eq_id
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] :
    ((Module.Dual.transpose (R := R) π).coprod (Module.Dual.transpose (R := R) τ)).comp
        ((Module.Dual.transpose (R := R) σ).prod (Module.Dual.transpose (R := R) ι)) =
      LinearMap.id :=
  LinearMap.ext
    (transpose_section_add_transpose_retraction ι π τ σ
      (IsSplitShortExact.inclusion_retraction_add_section_projection
        (ι := ι) (π := π) (τ := τ) (σ := σ)))

/-- Over a commutative semiring $R$, an orthogonal split short exact sequence
$0 \to K \xrightarrow{\iota} A \xrightarrow{\pi} Q \to 0$ with retraction $\tau$ and section
$\sigma$ induces the canonical $R$-linear dual biproduct equivalence
$A^\vee \simeq_R Q^\vee \times K^\vee$ sending $\varphi \mapsto (\sigma^\vee(\varphi),
\iota^\vee(\varphi))$ with inverse $(\psi, \chi) \mapsto \pi^\vee(\psi) + \tau^\vee(\chi)$. -/
@[expose] def splitDualProdEquiv
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    Module.Dual R A ≃ₗ[R] Module.Dual R Q × Module.Dual R K :=
  LinearEquiv.ofLinearMap
    ((Module.Dual.transpose (R := R) σ).prod (Module.Dual.transpose (R := R) ι))
    ((Module.Dual.transpose (R := R) π).coprod (Module.Dual.transpose (R := R) τ))
    (transpose_prod_comp_coprod_eq_id ι π τ σ)
    (transpose_coprod_comp_prod_eq_id ι π τ σ)

/-- Definitional unfolding of `PaperLib.Module.Dual.splitDualProdEquiv` via
`LinearEquiv.ofLinearMap`, `LinearMap.prod`, and `LinearMap.coprod`. -/
theorem splitDualProdEquiv_def
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    splitDualProdEquiv ι π τ σ =
      LinearEquiv.ofLinearMap
        ((Module.Dual.transpose (R := R) σ).prod (Module.Dual.transpose (R := R) ι))
        ((Module.Dual.transpose (R := R) π).coprod (Module.Dual.transpose (R := R) τ))
        (transpose_prod_comp_coprod_eq_id ι π τ σ)
        (transpose_coprod_comp_prod_eq_id ι π τ σ) :=
  rfl

/-- Evaluating `PaperLib.Module.Dual.splitDualProdEquiv` at $\varphi \in A^\vee$ yields
$(\sigma^\vee(\varphi), \iota^\vee(\varphi))$. -/
@[simp, grind =]
theorem splitDualProdEquiv_apply
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] (φ : Module.Dual R A) :
    splitDualProdEquiv ι π τ σ φ =
      (Module.Dual.transpose (R := R) σ φ, Module.Dual.transpose (R := R) ι φ) :=
  rfl

/-- Evaluating the inverse of `PaperLib.Module.Dual.splitDualProdEquiv` at $p \in Q^\vee \times
K^\vee$ yields $\pi^\vee(p_1) + \tau^\vee(p_2)$. -/
@[simp, grind =]
theorem splitDualProdEquiv_symm_apply
    {K A Q : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid A] [Module R A]
    [AddCommMonoid Q] [Module R Q]
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ]
    (p : Module.Dual R Q × Module.Dual R K) :
    (splitDualProdEquiv ι π τ σ).symm p =
      Module.Dual.transpose (R := R) π p.1 + Module.Dual.transpose (R := R) τ p.2 :=
  rfl

end CommSemiringDualSplitExact

section CommRingDualSplitExact

variable {R K A Q : Type*} [CommRing R] [AddCommGroup K] [Module R K]
  [AddCommGroup A] [Module R A] [AddCommGroup Q] [Module R Q]

/-- Over a commutative ring $R$, any `PaperLib.Module.Dual.IsSplitShortExact` sequence
$0 \to K \xrightarrow{\iota} A \xrightarrow{\pi} Q \to 0$ with retraction $\tau$ and section
$\sigma$ induces the $R$-linear dual biproduct equivalence
$A^\vee \simeq_R Q^\vee \times K^\vee$ without requiring an explicit orthogonality hypothesis. -/
@[expose] def splitDualProdEquivOfRing
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [h : IsSplitShortExact ι π τ σ] :
    Module.Dual R A ≃ₗ[R] Module.Dual R Q × Module.Dual R K :=
  @splitDualProdEquiv R _ K A Q _ _ _ _ _ _ ι π τ σ h.toIsOrthogonalSplitShortExact

/-- Definitional unfolding of `PaperLib.Module.Dual.splitDualProdEquivOfRing` via
`PaperLib.Module.Dual.splitDualProdEquiv` and
`PaperLib.Module.Dual.IsSplitShortExact.toIsOrthogonalSplitShortExact`. -/
theorem splitDualProdEquivOfRing_def
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [h : IsSplitShortExact ι π τ σ] :
    splitDualProdEquivOfRing ι π τ σ =
      @splitDualProdEquiv R _ K A Q _ _ _ _ _ _ ι π τ σ h.toIsOrthogonalSplitShortExact :=
  rfl

/-- Evaluating `PaperLib.Module.Dual.splitDualProdEquivOfRing` at $\varphi \in A^\vee$ yields
$(\sigma^\vee(\varphi), \iota^\vee(\varphi))$. -/
@[simp, grind =]
theorem splitDualProdEquivOfRing_apply
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ] (φ : Module.Dual R A) :
    splitDualProdEquivOfRing ι π τ σ φ =
      (Module.Dual.transpose (R := R) σ φ, Module.Dual.transpose (R := R) ι φ) :=
  rfl

/-- Evaluating the inverse of `PaperLib.Module.Dual.splitDualProdEquivOfRing` at
$p \in Q^\vee \times K^\vee$ yields $\pi^\vee(p_1) + \tau^\vee(p_2)$. -/
@[simp, grind =]
theorem splitDualProdEquivOfRing_symm_apply
    (ι : K →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] K) (σ : Q →ₗ[R] A)
    [IsSplitShortExact ι π τ σ]
    (p : Module.Dual R Q × Module.Dual R K) :
    (splitDualProdEquivOfRing ι π τ σ).symm p =
      Module.Dual.transpose (R := R) π p.1 + Module.Dual.transpose (R := R) τ p.2 :=
  rfl

end CommRingDualSplitExact

section CommSemiringBaseExtension

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring $R$, if $\iota : R \to A$ and $\tau : A \to R$ satisfy
$\tau \circ \iota = \mathrm{id}_R$, then evaluating $r \cdot \tau \in A^\vee$ at the generator
$\iota(1)$ yields $r$ for every $r \in R$. -/
theorem eval_smul_retraction_apply
    {A : Type*} [AddCommMonoid A] [Module R A]
    (ι : R →ₗ[R] A) (τ : A →ₗ[R] R)
    (hτι : τ.comp ι = LinearMap.id) (r : R) :
    Module.Dual.eval R A (ι 1) (r • τ) = r := by
  have h1 : τ (ι 1) = 1 := LinearMap.congr_fun hτι 1
  simp [Module.Dual.eval_apply, h1]

/-- Over a commutative semiring $R$, if $\iota : R \to A$ admits an $R$-linear retraction
$\tau : A \to R$ with $\tau \circ \iota = \mathrm{id}_R$, then the generator evaluation map
$\mathrm{ev}_{\iota(1)} : \mathrm{Hom}_R(A, R) \to R$, $\varphi \mapsto \varphi(\iota(1))$, is
surjective. -/
theorem dual_surjective_of_retraction
    {A : Type*} [AddCommMonoid A] [Module R A]
    (ι : R →ₗ[R] A) (τ : A →ₗ[R] R)
    (hτι : τ.comp ι = LinearMap.id) :
    Function.Surjective (Module.Dual.eval R A (ι 1)) :=
  fun r ↦ ⟨r • τ, eval_smul_retraction_apply ι τ hτι r⟩

/-- Over a commutative semiring $R$, if $\iota : R \to A$, $\pi : A \to Q$, $\tau : A \to R$, and
$\sigma : Q \to A$ satisfy $\pi(\iota(1)) = 0$ and $\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all
$a \in A$, then $\varphi \in A^\vee$ lies in the range of $\pi^\vee : Q^\vee \to A^\vee$ if and
only if $\varphi(\iota(1)) = 0$. -/
theorem dual_exact_of_split
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    (hπ_ι : π (ι 1) = 0)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) (φ : Module.Dual R A) :
    φ ∈ LinearMap.range (Module.Dual.transpose (R := R) π) ↔ φ (ι 1) = 0 := by
  have hπι : ∀ r : R, π (ι r) = 0 := fun r ↦ by
    have hr : ι r = r • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hr, map_smul, hπ_ι, smul_zero]
  rw [mem_range_transpose_iff_of_split ι π τ σ hπι hsplit φ]
  refine ⟨fun h ↦ LinearMap.congr_fun h 1, fun h ↦ LinearMap.ext fun r ↦ ?_⟩
  have hr : ι r = r • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  simp [Module.Dual.transpose_apply, hr, h]

/-- Over a commutative semiring $R$, if $\pi(\iota(1)) = 0$ and
$\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$, then
$\mathrm{im}(\pi^\vee) = \ker(\mathrm{ev}_{\iota(1)})$ as submodules of $A^\vee$. -/
theorem range_transpose_eq_ker_eval_of_split
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    (hπ_ι : π (ι 1) = 0)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) :
    LinearMap.range (Module.Dual.transpose (R := R) π) =
      LinearMap.ker (Module.Dual.eval R A (ι 1)) := by
  ext φ
  exact dual_exact_of_split ι π τ σ hπ_ι hsplit φ

/-- Over a commutative semiring $R$, if $\pi(\iota(1)) = 0$ and
$\iota(\tau(a)) + \sigma(\pi(a)) = a$ for all $a \in A$, then the transpose
$\pi^\vee : Q^\vee \to A^\vee$ and the generator evaluation map
$\mathrm{ev}_{\iota(1)} : A^\vee \to R$ form an exact pair in the sense of `Function.Exact`. -/
theorem exact_transpose_of_split
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q)
    (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    (hπ_ι : π (ι 1) = 0)
    (hsplit : ∀ a : A, ι (τ a) + σ (π a) = a) :
    Function.Exact (Module.Dual.transpose (R := R) π)
      (Module.Dual.eval R A (ι 1)) :=
  fun φ ↦ (dual_exact_of_split ι π τ σ hπ_ι hsplit φ).symm

/-- Over a commutative semiring $R$, an orthogonal split short exact extension
$0 \to R \xrightarrow{\iota} A \xrightarrow{\pi} Q \to 0$ by the base semiring induces the
$R$-linear dual biproduct equivalence $A^\vee \simeq_R Q^\vee \times R$ sending
$\varphi \mapsto (\sigma^\vee(\varphi), \varphi(\iota(1)))$ with inverse
$(\psi, r) \mapsto \pi^\vee(\psi) + r \cdot \tau$. -/
@[expose] def splitRingDualProdEquiv
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    Module.Dual R A ≃ₗ[R] Module.Dual R Q × R :=
  (splitDualProdEquiv ι π τ σ).trans
    ((LinearEquiv.refl R (Module.Dual R Q)).prodCongr (LinearMap.ringLmapEquivSelf R R R))

/-- Definitional unfolding of `PaperLib.Module.Dual.splitRingDualProdEquiv` as the composition of
`PaperLib.Module.Dual.splitDualProdEquiv` with `LinearMap.ringLmapEquivSelf` on the second factor.
-/
theorem splitRingDualProdEquiv_def
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] :
    splitRingDualProdEquiv ι π τ σ =
      (splitDualProdEquiv ι π τ σ).trans
        ((LinearEquiv.refl R (Module.Dual R Q)).prodCongr (LinearMap.ringLmapEquivSelf R R R)) :=
  rfl

/-- Evaluating `PaperLib.Module.Dual.splitRingDualProdEquiv` at $\varphi \in A^\vee$ yields
$(\sigma^\vee(\varphi), \varphi(\iota(1)))$. -/
@[simp, grind =]
theorem splitRingDualProdEquiv_apply
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ] (φ : Module.Dual R A) :
    splitRingDualProdEquiv ι π τ σ φ =
      (Module.Dual.transpose (R := R) σ φ, φ (ι 1)) :=
  rfl

/-- Evaluating the inverse of `PaperLib.Module.Dual.splitRingDualProdEquiv` at $p \in Q^\vee \times
R$ yields $\pi^\vee(p_1) + p_2 \cdot \tau$. -/
@[simp, grind =]
theorem splitRingDualProdEquiv_symm_apply
    {A Q : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid Q] [Module R Q]
    (ι : R →ₗ[R] A) (π : A →ₗ[R] Q) (τ : A →ₗ[R] R) (σ : Q →ₗ[R] A)
    [IsOrthogonalSplitShortExact ι π τ σ]
    (p : Module.Dual R Q × R) :
    (splitRingDualProdEquiv ι π τ σ).symm p =
      Module.Dual.transpose (R := R) π p.1 + p.2 • τ := by
  ext a
  simp [splitRingDualProdEquiv_def, Module.Dual.transpose_apply, mul_comm]

end CommSemiringBaseExtension

section CommSemiringProdEvalWitnesses

/-- Over any commutative semiring $R$, the second projection $\mathrm{snd} \in (R \times R)^\vee$
lies in the range of the transpose of $\mathrm{snd} : R \times R \to R$. -/
theorem snd_mem_range_transpose_snd (R : Type*) [CommSemiring R] :
    LinearMap.snd R R R ∈
      LinearMap.range (Module.Dual.transpose (R := R) (LinearMap.snd R R R)) :=
  ⟨LinearMap.id, rfl⟩

/-- Over any commutative semiring $R$, evaluating $\mathrm{snd} \in (R \times R)^\vee$ at
$\mathrm{inl}(1) = (1, 0)$ yields $0$. -/
@[simp, grind =]
theorem eval_inl_one_snd (R : Type*) [CommSemiring R] :
    Module.Dual.eval R (R × R) (LinearMap.inl R R R 1) (LinearMap.snd R R R) = 0 :=
  rfl

/-- Over any commutative semiring $R$, evaluating $\mathrm{fst} \in (R \times R)^\vee$ at
$\mathrm{inl}(1) = (1, 0)$ yields $1$. -/
@[simp, grind =]
theorem eval_inl_one_fst (R : Type*) [CommSemiring R] :
    Module.Dual.eval R (R × R) (LinearMap.inl R R R 1) (LinearMap.fst R R R) = 1 :=
  rfl

/-- Over any nontrivial commutative semiring $R$, evaluating $\mathrm{fst} \in (R \times R)^\vee$
at $\mathrm{inl}(1) = (1, 0)$ is nonzero. -/
theorem eval_inl_one_fst_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    Module.Dual.eval R (R × R) (LinearMap.inl R R R 1) (LinearMap.fst R R R) ≠ 0 := by
  rw [eval_inl_one_fst]
  exact one_ne_zero

/-- Over any nontrivial commutative semiring $R$, the first projection
$\mathrm{fst} \in (R \times R)^\vee$ does not lie in the range of the transpose of
$\mathrm{snd} : R \times R \to R$. -/
theorem fst_notMem_range_transpose_snd (R : Type*) [CommSemiring R] [Nontrivial R] :
    LinearMap.fst R R R ∉
      LinearMap.range (Module.Dual.transpose (R := R) (LinearMap.snd R R R)) := by
  rw [dual_exact_of_split (LinearMap.inl R R R) (LinearMap.snd R R R)
    (LinearMap.fst R R R) (LinearMap.inr R R R) rfl
    (fun p ↦ Prod.ext (add_zero p.1) (zero_add p.2))]
  exact eval_inl_one_fst_ne_zero R

end CommSemiringProdEvalWitnesses

end PaperLib.Module.Dual
