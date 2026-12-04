module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Subdirect
public import Mathlib.Algebra.Free
public import Mathlib.GroupTheory.Congruence.Basic

/-!
# Retract Ideal Extensions, Subdirect Products, and Subdirect Irreducibility of Semigroups

This module develops the square ideal $S^2$, set-level retract ideals (bridged to bundled
`Semigroup.TwoSidedIdeal` retracts from `PaperLib.GroupTheory.Semigroup.ReesMatrix`), retract
ideal extensions by null semigroups, indexed and binary subdirect products of semigroups (bridged
to `Subsemigroup.IsSubdirectProduct` from `PaperLib.GroupTheory.Semigroup.Subdirect`),
Petrich's congruence-intersection representation theorem, identity preservation along subdirect
products, monolith congruences, subdirect irreducibility, and the complete characterizations of
subdirectly irreducible null and left-zero semigroups.

## Main declarations

- `Semigroup.sqSubsemigroup`, `Semigroup.coe_sqSubsemigroup_eq_setMulPow`,
  `Semigroup.isTwoSidedIdeal_sqSubsemigroup`, `Semigroup.isIdealExtensionByNull_sqSubsemigroup`,
  `Semigroup.IsIdealExtensionByNull.sqSubsemigroup_subset`,
  `Semigroup.eq_sqSubsemigroup_of_isIdealExtensionByNull_of_isBand`: the square ideal $S^2$ and
  uniqueness of band ideal extensions by null semigroups.
- `Semigroup.IsTwoSidedIdeal.toSubsemigroup`, `Semigroup.IsRetractIdealSet`,
  `Semigroup.isRetractIdealSet_iff_exists_mulHom_subsemigroup`,
  `Semigroup.isRetractIdealSet_iff_isRetractIdeal`,
  `Semigroup.TwoSidedIdeal.isRetractIdeal_iff_isRetractIdealSet`,
  `Semigroup.IsRetractIdealExtensionByNull`,
  `Semigroup.IsTwoSidedIdeal.ker_inf_reesCon_eq_bot`: retract ideals, retract homomorphisms, and
  trivial intersection of the retraction kernel with the Rees congruence.
- `Semigroup.IsSubdirectProduct`, `Semigroup.IsBinarySubdirectProduct`,
  `Semigroup.isBinarySubdirectProduct_iff_exists_subsemigroup`,
  `Semigroup.isBinarySubdirectProduct_iff_exists_subsemigroup_isSubdirectProduct`,
  `Semigroup.isSubdirectProduct_quotient_of_iInf_eq_bot`,
  `Semigroup.isBinarySubdirectProduct_quotient_of_inf_eq_bot`,
  `Semigroup.IsRetractIdealExtensionByNull.isBinarySubdirectProduct`,
  `Semigroup.IsSubdirectProduct.forall_freeSemigroup_eq_iff`,
  `Semigroup.IsSubdirectProduct.forall_of_mem`, `Semigroup.IsBinarySubdirectProduct.mul_eq`:
  subdirect product decompositions, Petrich's theorem, and identity preservation.
- `Con.IsMonolith`, `Semigroup.IsSubdirectlyIrreducible`,
  `Semigroup.isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith`,
  `Semigroup.IsSubdirectlyIrreducible.exists_bijective_proj`,
  `Semigroup.IsSubdirectlyIrreducible.exists_mulEquiv_of_isSubdirectProduct`,
  `Semigroup.IsSubdirectlyIrreducible.mulEquiv_of_isBinarySubdirectProduct`,
  `MulEquiv.conOrderIso`, `MulEquiv.isSubdirectlyIrreducible_iff`: monolith congruences and
  Birkhoff's monolith characterization of subdirect irreducibility for semigroups.
- `Semigroup.IsNullSemigroup.isSubdirectlyIrreducible_iff`,
  `Semigroup.IsNullSemigroup.isSubdirectlyIrreducible_iff_nat_card_le_two`,
  `Semigroup.IsNullSemigroup.finite_of_isSubdirectlyIrreducible`,
  `Semigroup.IsNullSemigroup.nat_card_eq_two_of_isSubdirectlyIrreducible`,
  `Semigroup.IsLeftZeroSemigroup.isSubdirectlyIrreducible_iff`,
  `Semigroup.IsLeftZeroSemigroup.isSubdirectlyIrreducible_iff_nat_card_le_two`,
  `Semigroup.IsLeftZeroSemigroup.finite_of_isSubdirectlyIrreducible`,
  `Semigroup.IsLeftZeroSemigroup.nat_card_eq_two_of_isSubdirectlyIrreducible`: characterizations of
  subdirectly irreducible null and left-zero semigroups together with concrete witnesses.
-/

@[expose] public section

universe u v w

namespace Semigroup

/-! ### 1. The Square Ideal $S^2$ and Band Ideal Extensions -/

section SquareIdeal

/-- The square subsemigroup $S^2 = \{a b \mid a, b \in S\}$ of a semigroup $S$. -/
def sqSubsemigroup (S : Type*) [Semigroup S] : Subsemigroup S where
  carrier := {y | ∃ a b : S, a * b = y}
  mul_mem' := fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ ↦ ⟨a, b * (c * d), by rw [← mul_assoc, ha, hc]⟩

/-- Definitional unfolding of the carrier of `Semigroup.sqSubsemigroup`. -/
lemma sqSubsemigroup_def (S : Type*) [Semigroup S] :
    (sqSubsemigroup S : Set S) = {y | ∃ a b : S, a * b = y} := rfl

/-- Membership characterization for `Semigroup.sqSubsemigroup`. -/
@[simp, grind =] theorem mem_sqSubsemigroup_iff {S : Type*} [Semigroup S] {y : S} :
    y ∈ sqSubsemigroup S ↔ ∃ a b : S, a * b = y := Iff.rfl

/-- Every binary product $a b$ belongs to `Semigroup.sqSubsemigroup S`. -/
theorem mul_mem_sqSubsemigroup {S : Type*} [Semigroup S] (a b : S) :
    a * b ∈ sqSubsemigroup S := ⟨a, b, rfl⟩

/-- The underlying set of `Semigroup.sqSubsemigroup S` coincides with `setMulPow Set.univ 2`. -/
theorem coe_sqSubsemigroup_eq_setMulPow (S : Type*) [Semigroup S] :
    (sqSubsemigroup S : Set S) = setMulPow (Set.univ : Set S) 2 := by
  have h2 : (2 : ℕ+) = 1 + 1 := rfl
  ext y
  rw [SetLike.mem_coe, mem_sqSubsemigroup_iff, h2, mem_setMulPow_succ_iff, setMulPow_one]
  simp

/-- The square subsemigroup $S^2$ is a two-sided ideal of $S$. -/
theorem isTwoSidedIdeal_sqSubsemigroup (S : Type*) [Semigroup S] :
    IsTwoSidedIdeal (sqSubsemigroup S : Set S) :=
  (coe_sqSubsemigroup_eq_setMulPow S).symm ▸ isTwoSidedIdeal_setMulPow_univ 2

/-- For a nonempty semigroup $S$, the square subsemigroup $S^2$ is nonempty. -/
theorem sqSubsemigroup_nonempty (S : Type*) [Semigroup S] [Nonempty S] :
    (sqSubsemigroup S : Set S).Nonempty :=
  let ⟨x⟩ := ‹Nonempty S›
  ⟨x * x, mul_mem_sqSubsemigroup x x⟩

/-- Any nonempty semigroup $S$ is an ideal extension of $S^2$ by a null semigroup. -/
theorem isIdealExtensionByNull_sqSubsemigroup (S : Type*) [Semigroup S] [Nonempty S] :
    IsIdealExtensionByNull S (sqSubsemigroup S : Set S) :=
  (isIdealExtensionByNull_iff_of_nonempty (sqSubsemigroup_nonempty S)).mpr
    ⟨isTwoSidedIdeal_sqSubsemigroup S, fun a b ↦ mul_mem_sqSubsemigroup a b⟩

/-- Every nonempty ideal $I$ yielding a null Rees quotient contains $S^2$. -/
theorem IsIdealExtensionByNull.sqSubsemigroup_subset {S : Type*} [Semigroup S] {I : Set S}
    (hne : I.Nonempty) (hS : IsIdealExtensionByNull S I) : (sqSubsemigroup S : Set S) ⊆ I := by
  rintro _ ⟨a, b, rfl⟩
  exact ((isIdealExtensionByNull_iff_of_nonempty hne).mp hS).2 a b

/-- Any subset $I \subseteq S$ whose elements are all idempotent is contained in $S^2$. -/
theorem subset_sqSubsemigroup_of_isBand {S : Type*} [Semigroup S] {I : Set S}
    (hI : ∀ x ∈ I, x * x = x) : I ⊆ (sqSubsemigroup S : Set S) :=
  fun x hx ↦ ⟨x, x, hI x hx⟩

/-- If $S$ is an ideal extension of a nonempty band ideal $I$ by a null semigroup, then
$I = S^2$. -/
theorem eq_sqSubsemigroup_of_isIdealExtensionByNull_of_isBand {S : Type*} [Semigroup S]
    {I : Set S} (hne : I.Nonempty) (hband : ∀ x ∈ I, x * x = x)
    (hS : IsIdealExtensionByNull S I) : I = (sqSubsemigroup S : Set S) :=
  Set.Subset.antisymm (subset_sqSubsemigroup_of_isBand hband) (hS.sqSubsemigroup_subset hne)

end SquareIdeal

/-! ### 2. Retract Ideals and Retract Ideal Extensions -/

section RetractIdeals

/-- A two-sided ideal $I \subseteq S$ viewed as a bundled subsemigroup of $S$. -/
def IsTwoSidedIdeal.toSubsemigroup {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) : Subsemigroup S where
  carrier := I
  mul_mem' ha _ := hI.mul_right ha _

/-- Coercion of `IsTwoSidedIdeal.toSubsemigroup` recovers the underlying set $I$. -/
@[simp, grind =] theorem IsTwoSidedIdeal.coe_toSubsemigroup {S : Type*} [Semigroup S]
    {I : Set S} (hI : IsTwoSidedIdeal I) : (hI.toSubsemigroup : Set S) = I := rfl

/-- Membership characterization for `IsTwoSidedIdeal.toSubsemigroup`. -/
@[simp, grind =] theorem IsTwoSidedIdeal.mem_toSubsemigroup {S : Type*} [Semigroup S]
    {I : Set S} (hI : IsTwoSidedIdeal I) {x : S} : x ∈ hI.toSubsemigroup ↔ x ∈ I := Iff.rfl

/-- A subset $I \subseteq S$ is a *retract ideal* if $I$ is a two-sided ideal and there exists an
idempotent endomorphism $\varphi : S \to_{\mathrm{n}*} S$ with image in $I$ fixing $I$
pointwise. -/
def IsRetractIdealSet {S : Type*} [Semigroup S] (I : Set S) : Prop :=
  IsTwoSidedIdeal I ∧ ∃ φ : S →ₙ* S, (∀ s : S, φ s ∈ I) ∧ (∀ a ∈ I, φ a = a)

/-- Definitional unfolding of `Semigroup.IsRetractIdealSet`. -/
lemma isRetractIdealSet_def {S : Type*} [Semigroup S] (I : Set S) :
    IsRetractIdealSet I =
      (IsTwoSidedIdeal I ∧ ∃ φ : S →ₙ* S, (∀ s : S, φ s ∈ I) ∧ (∀ a ∈ I, φ a = a)) := rfl

/-- Characterization of `Semigroup.IsRetractIdealSet`. -/
@[simp, grind =] theorem isRetractIdealSet_iff {S : Type*} [Semigroup S] {I : Set S} :
    IsRetractIdealSet I ↔
      IsTwoSidedIdeal I ∧ ∃ φ : S →ₙ* S, (∀ s : S, φ s ∈ I) ∧ (∀ a ∈ I, φ a = a) := Iff.rfl

/-- A subsemigroup $I \le S$ satisfies `Semigroup.IsRetractIdealSet` if and only if $I$ is a
two-sided ideal admitting a semigroup retraction $\psi : S \to_{\mathrm{n}*} I$ fixing every
element of $I$. -/
theorem isRetractIdealSet_iff_exists_mulHom_subsemigroup {S : Type*} [Semigroup S]
    (I : Subsemigroup S) :
    IsRetractIdealSet (I : Set S) ↔
      IsTwoSidedIdeal (I : Set S) ∧ ∃ ψ : S →ₙ* I, ∀ a : I, ψ (a : S) = a := by
  refine ⟨fun ⟨hI, φ, hmem, hfix⟩ ↦
    ⟨hI, φ.codRestrict I hmem, fun a ↦ Subtype.ext (hfix a.1 a.2)⟩, ?_⟩
  rintro ⟨hI, ψ, hfix⟩
  exact ⟨hI, (MulMemClass.subtype I).comp ψ, fun s ↦ (ψ s).2,
    fun a ha ↦ congrArg Subtype.val (hfix ⟨a, ha⟩)⟩

/-- A subset $I \subseteq S$ satisfies `Semigroup.IsRetractIdealSet` if and only if $I$ is a
two-sided ideal whose bundled `Semigroup.TwoSidedIdeal.ofSet I hI` satisfies the bundled
`Semigroup.IsRetractIdeal` predicate. -/
theorem isRetractIdealSet_iff_isRetractIdeal {S : Type*} [Semigroup S] {I : Set S} :
    IsRetractIdealSet I ↔
      ∃ hI : IsTwoSidedIdeal I, IsRetractIdeal (TwoSidedIdeal.ofSet I hI) := by
  refine ⟨fun ⟨hI, φ, hmem, hfix⟩ ↦
    ⟨hI, ⟨fun s ↦ ⟨φ s, hmem s⟩, fun a b ↦ Subtype.ext (map_mul φ a b)⟩,
      fun a ↦ Subtype.ext (hfix a.1 a.2)⟩, ?_⟩
  rintro ⟨hI, ψ, hfix⟩
  exact ⟨hI, ⟨fun s ↦ (ψ s).1, fun a b ↦ congrArg Subtype.val (map_mul ψ a b)⟩,
    fun s ↦ (ψ s).2, fun a ha ↦ congrArg Subtype.val (hfix ⟨a, ha⟩)⟩

/-- A bundled two-sided ideal $I$ satisfies `Semigroup.IsRetractIdeal` if and only if its
underlying set satisfies `Semigroup.IsRetractIdealSet`. -/
theorem TwoSidedIdeal.isRetractIdeal_iff_isRetractIdealSet {S : Type*} [Semigroup S]
    (I : TwoSidedIdeal S) : IsRetractIdeal I ↔ IsRetractIdealSet (I : Set S) := by
  refine ⟨fun ⟨ψ, hfix⟩ ↦
    ⟨I.isTwoSidedIdeal, ⟨fun s ↦ (ψ s).1, fun a b ↦ congrArg Subtype.val (map_mul ψ a b)⟩,
      fun s ↦ (ψ s).2, fun a ha ↦ congrArg Subtype.val (hfix ⟨a, ha⟩)⟩, ?_⟩
  rintro ⟨_, φ, hmem, hfix⟩
  exact ⟨⟨fun s ↦ ⟨φ s, hmem s⟩, fun a b ↦ Subtype.ext (map_mul φ a b)⟩,
    fun a ↦ Subtype.ext (hfix a.1 a.2)⟩

/-- A semigroup $S$ is a *retract ideal extension* of $I$ by a null semigroup if $I$ is a retract
ideal whose Rees quotient $S / I$ is a null semigroup. -/
def IsRetractIdealExtensionByNull (S : Type*) [Semigroup S] (I : Set S) : Prop :=
  IsIdealExtensionByNull S I ∧ IsRetractIdealSet I

/-- Definitional unfolding of `Semigroup.IsRetractIdealExtensionByNull`. -/
lemma isRetractIdealExtensionByNull_def (S : Type*) [Semigroup S] (I : Set S) :
    IsRetractIdealExtensionByNull S I = (IsIdealExtensionByNull S I ∧ IsRetractIdealSet I) := rfl

/-- Characterization of `Semigroup.IsRetractIdealExtensionByNull`. -/
@[simp, grind =] theorem isRetractIdealExtensionByNull_iff {S : Type*} [Semigroup S]
    {I : Set S} :
    IsRetractIdealExtensionByNull S I ↔ IsIdealExtensionByNull S I ∧ IsRetractIdealSet I := Iff.rfl

/-- For any retract homomorphism $\varphi : S \to_{\mathrm{n}*} S$ fixing a two-sided ideal $I$,
the intersection of $\ker \varphi$ and the Rees congruence $\equiv_I$ is equality $\bot$. -/
theorem IsTwoSidedIdeal.ker_inf_reesCon_eq_bot {S : Type*} [Semigroup S]
    {I : Set S} (hI : IsTwoSidedIdeal I) (φ : S →ₙ* S) (hfix : ∀ a ∈ I, φ a = a) :
    Con.ker φ ⊓ reesCon hI = ⊥ := by
  refine le_antisymm (fun x y ⟨hker, hrees⟩ ↦ ?_) bot_le
  rcases reesCon_iff.mp hrees with rfl | ⟨hx, hy⟩
  · rfl
  · exact (hfix x hx).symm.trans ((Con.ker_rel φ).mp hker |>.trans (hfix y hy))

/-- Subsemigroup-valued retract homomorphisms $\psi : S \to_{\mathrm{n}*} J$ fixing a two-sided
ideal $J$ also satisfy $\ker \psi \sqcap \equiv_J = \bot$. -/
theorem IsTwoSidedIdeal.ker_inf_reesCon_eq_bot_subsemigroup {S : Type*}
    [Semigroup S] {J : Subsemigroup S} (hJ : IsTwoSidedIdeal (J : Set S)) (ψ : S →ₙ* J)
    (hfix : ∀ a : J, ψ (a : S) = a) : Con.ker ψ ⊓ reesCon hJ = ⊥ := by
  refine le_antisymm (fun x y ⟨hker, hrees⟩ ↦ ?_) bot_le
  rcases reesCon_iff.mp hrees with rfl | ⟨hx, hy⟩
  · rfl
  · exact (congrArg Subtype.val (hfix ⟨x, hx⟩)).symm.trans
      ((congrArg Subtype.val ((Con.ker_rel ψ).mp hker)).trans
        (congrArg Subtype.val (hfix ⟨y, hy⟩)))

end RetractIdeals

/-! ### 3. Subdirect Products, Petrich's Theorem, and Identity Preservation -/

section SubdirectProducts

private lemma con_iInf_iff {S : Type*} [Mul S] {ι : Sort*} (c : ι → Con S) {x y : S} :
    (⨅ i, c i) x y ↔ ∀ i, c i x y := by
  simp only [Con.coe_iInf, iInf_apply, iInf_Prop_eq]

/-- A semigroup $S$ is a *subdirect product* of a family $(T_i)_{i \in \iota}$ of semigroups if
there exists an injective homomorphism $e : S \to_{\mathrm{n}*} \prod_{i \in \iota} T_i$ whose
coordinate projections are all surjective. -/
def IsSubdirectProduct (S : Type u) [Semigroup S] {ι : Type w} (T : ι → Type v)
    [∀ i, Semigroup (T i)] : Prop :=
  ∃ e : S →ₙ* ∀ i, T i, Function.Injective e ∧ ∀ i : ι, Function.Surjective (fun s ↦ e s i)

/-- Definitional unfolding of `Semigroup.IsSubdirectProduct`. -/
lemma isSubdirectProduct_def (S : Type u) [Semigroup S] {ι : Type w} (T : ι → Type v)
    [∀ i, Semigroup (T i)] :
    IsSubdirectProduct S T =
      (∃ e : S →ₙ* ∀ i, T i,
        Function.Injective e ∧ ∀ i : ι, Function.Surjective (fun s ↦ e s i)) := rfl

/-- Characterization of `Semigroup.IsSubdirectProduct`. -/
@[grind =] theorem isSubdirectProduct_iff {S : Type u} [Semigroup S] {ι : Type w}
    {T : ι → Type v} [∀ i, Semigroup (T i)] :
    IsSubdirectProduct S T ↔
      ∃ e : S →ₙ* ∀ i, T i,
        Function.Injective e ∧ ∀ i : ι, Function.Surjective (fun s ↦ e s i) := Iff.rfl

/-- A semigroup $S$ is a *binary subdirect product* of $T_1$ and $T_2$ if there exists an
injective homomorphism $e : S \to_{\mathrm{n}*} T_1 \times T_2$ with surjective projections onto
both factors. -/
def IsBinarySubdirectProduct (S : Type u) (T₁ : Type v) (T₂ : Type w) [Semigroup S]
    [Semigroup T₁] [Semigroup T₂] : Prop :=
  ∃ e : S →ₙ* T₁ × T₂, Function.Injective e ∧
    Function.Surjective (fun s ↦ (e s).1) ∧ Function.Surjective (fun s ↦ (e s).2)

/-- Definitional unfolding of `Semigroup.IsBinarySubdirectProduct`. -/
lemma isBinarySubdirectProduct_def (S : Type u) (T₁ : Type v) (T₂ : Type w) [Semigroup S]
    [Semigroup T₁] [Semigroup T₂] :
    IsBinarySubdirectProduct S T₁ T₂ =
      (∃ e : S →ₙ* T₁ × T₂, Function.Injective e ∧
        Function.Surjective (fun s ↦ (e s).1) ∧ Function.Surjective (fun s ↦ (e s).2)) := rfl

/-- Characterization of `Semigroup.IsBinarySubdirectProduct`. -/
@[grind =] theorem isBinarySubdirectProduct_iff {S : Type u} {T₁ : Type v} {T₂ : Type w}
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] :
    IsBinarySubdirectProduct S T₁ T₂ ↔
      ∃ e : S →ₙ* T₁ × T₂, Function.Injective e ∧
        Function.Surjective (fun s ↦ (e s).1) ∧ Function.Surjective (fun s ↦ (e s).2) := Iff.rfl

/-- A semigroup $S$ is a binary subdirect product of $T_1$ and $T_2$ if and only if $S$ is
isomorphic to a subsemigroup $K \le T_1 \times T_2$ whose coordinate projections are surjective. -/
theorem isBinarySubdirectProduct_iff_exists_subsemigroup (S : Type u) (T₁ : Type v) (T₂ : Type w)
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] :
    IsBinarySubdirectProduct S T₁ T₂ ↔
      ∃ K : Subsemigroup (T₁ × T₂), Nonempty (S ≃* K) ∧
        Function.Surjective (fun p : K ↦ p.1.1) ∧ Function.Surjective (fun p : K ↦ p.1.2) := by
  refine ⟨fun ⟨e, hinj, hs1, hs2⟩ ↦ ?_, fun ⟨K, ⟨φ⟩, hs1, hs2⟩ ↦ ?_⟩
  · refine ⟨e.srange, ⟨MulEquiv.ofBijective e.srangeRestrict
      ⟨fun x y h ↦ hinj (congrArg Subtype.val h), e.srangeRestrict_surjective⟩⟩, ?_, ?_⟩
    · intro t₁; obtain ⟨s, hs⟩ := hs1 t₁; exact ⟨e.srangeRestrict s, hs⟩
    · intro t₂; obtain ⟨s, hs⟩ := hs2 t₂; exact ⟨e.srangeRestrict s, hs⟩
  · refine ⟨(MulMemClass.subtype K).comp (φ : S →ₙ* K),
      fun x y h ↦ φ.injective (Subtype.ext h), ?_, ?_⟩
    · intro t₁; obtain ⟨p, hp⟩ := hs1 t₁; exact ⟨φ.symm p, by simp [hp]⟩
    · intro t₂; obtain ⟨p, hp⟩ := hs2 t₂; exact ⟨φ.symm p, by simp [hp]⟩

/-- A semigroup $S$ is a binary subdirect product of $T_1$ and $T_2$ if and only if $S$ is
isomorphic to a subsemigroup $K \le T_1 \times T_2$ satisfying `Subsemigroup.IsSubdirectProduct K`.
-/
theorem isBinarySubdirectProduct_iff_exists_subsemigroup_isSubdirectProduct (S : Type u)
    (T₁ : Type v) (T₂ : Type w) [Semigroup S] [Semigroup T₁] [Semigroup T₂] :
    IsBinarySubdirectProduct S T₁ T₂ ↔
      ∃ K : Subsemigroup (T₁ × T₂), Nonempty (S ≃* K) ∧ K.IsSubdirectProduct := by
  rw [isBinarySubdirectProduct_iff_exists_subsemigroup]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  exact (Subsemigroup.isSubdirectProduct_iff_surjective (U := K)).symm

/-- Semigroup family indexing `T₁` at `true` and `T₂` at `false` via `cond`. -/
@[instance_reducible] def boolCondSemigroup (T₁ T₂ : Type v) [Semigroup T₁] [Semigroup T₂] :
    ∀ b : Bool, Semigroup (cond b T₁ T₂)
  | true => ‹Semigroup T₁›
  | false => ‹Semigroup T₂›

/-- A binary subdirect product over $T_1, T_2 : \mathrm{Type}\;v$ induces a `Bool`-indexed
subdirect product. -/
theorem IsBinarySubdirectProduct.toIsSubdirectProduct_bool {S : Type u} {T₁ T₂ : Type v}
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂) :
    @IsSubdirectProduct S _ Bool (fun b ↦ cond b T₁ T₂) (boolCondSemigroup T₁ T₂) := by
  obtain ⟨e, hinj, hs1, hs2⟩ := h
  let e' : @MulHom S (∀ b : Bool, cond b T₁ T₂) _
      (@Pi.instMul Bool (fun b ↦ cond b T₁ T₂) fun b ↦ (boolCondSemigroup T₁ T₂ b).toMul) :=
    @MulHom.mk S (∀ b : Bool, cond b T₁ T₂) _
      (@Pi.instMul Bool (fun b ↦ cond b T₁ T₂) fun b ↦ (boolCondSemigroup T₁ T₂ b).toMul)
      (fun s b ↦ match b with | true => (e s).1 | false => (e s).2)
      (fun x y ↦ funext fun b ↦ match b with
        | true => congrArg Prod.fst (map_mul e x y)
        | false => congrArg Prod.snd (map_mul e x y))
  refine ⟨e', fun x y hxy ↦ hinj (Prod.ext (congrFun hxy true) (congrFun hxy false)),
    fun b ↦ match b with | true => hs1 | false => hs2⟩

/-- The infimum of the coordinate projection kernels of an injective product homomorphism equals
equality $\bot$. -/
theorem iInf_ker_eq_bot_of_injective_pi {S : Type u} [Semigroup S] {ι : Type w} {T : ι → Type v}
    [∀ i, Semigroup (T i)] (e : S →ₙ* ∀ i, T i) (hinj : Function.Injective e) :
    (⨅ i, Con.ker ((Pi.evalMulHom T i).comp e)) = ⊥ :=
  le_antisymm (fun _ _ hxy ↦ hinj (funext fun i ↦ (con_iInf_iff _).mp hxy i)) bot_le

/-- **Petrich [I.3.6] (indexed form)**: if congruences $(c_i)_{i \in \iota}$ on $S$ satisfy
$\bigwedge_{i \in \iota} c_i = \bot$, then $S$ is a subdirect product of $(S / c_i)_{i \in \iota}$.
-/
theorem isSubdirectProduct_quotient_of_iInf_eq_bot {S : Type u} [Semigroup S] {ι : Type w}
    {c : ι → Con S} (hbot : (⨅ i, c i) = ⊥) :
    IsSubdirectProduct S (fun i ↦ (c i).Quotient) := by
  refine ⟨MulHom.pi (fun i ↦ (c i).mkMulHom), fun x y hxy ↦ ?_,
    fun i ↦ Quotient.mk''_surjective⟩
  have hrel : (⨅ i, c i) x y := (con_iInf_iff c).mpr fun i ↦ (c i).eq.mp (congrFun hxy i)
  rw [hbot] at hrel
  exact hrel

/-- **Petrich [I.3.6] (binary form)**: if congruences $c, d$ on $S$ satisfy $c \sqcap d = \bot$,
then $S$ is a binary subdirect product of $S / c$ and $S / d$. -/
theorem isBinarySubdirectProduct_quotient_of_inf_eq_bot {S : Type u} [Semigroup S] {c d : Con S}
    (hbot : c ⊓ d = ⊥) : IsBinarySubdirectProduct S c.Quotient d.Quotient := by
  refine ⟨c.mkMulHom.prod d.mkMulHom, fun x y hxy ↦ ?_,
    Quotient.mk''_surjective, Quotient.mk''_surjective⟩
  have hrel : (c ⊓ d) x y :=
    ⟨c.eq.mp (congrArg Prod.fst hxy), d.eq.mp (congrArg Prod.snd hxy)⟩
  rw [hbot] at hrel
  exact hrel

/-- If $S$ is a retract ideal extension of a subsemigroup ideal $J$ by a null semigroup, then $S$
is a binary subdirect product of $J$ and the null Rees quotient $S / J$. -/
theorem IsRetractIdealExtensionByNull.isBinarySubdirectProduct {S : Type*} [Semigroup S]
    {I : Set S} (hS : IsRetractIdealExtensionByNull S I) (J : Subsemigroup S)
    (hJ : (J : Set S) = I) :
    IsBinarySubdirectProduct S J (ReesQuotient hS.1.1) := by
  obtain ⟨hI, φ, hmem, hfix⟩ := hS.2
  let ψ : S →ₙ* J := φ.codRestrict J (fun s ↦ SetLike.mem_coe.mp (hJ.symm ▸ hmem s))
  refine ⟨ψ.prod (reesMk hS.1.1), fun x y hxy ↦ ?_, fun a ↦ ?_, reesMk_surjective hS.1.1⟩
  · have hker : Con.ker φ x y := congrArg Subtype.val (congrArg Prod.fst hxy)
    have hrees : reesCon hS.1.1 x y := (reesCon hS.1.1).eq.mp (congrArg Prod.snd hxy)
    have hbot := hS.1.1.ker_inf_reesCon_eq_bot φ hfix
    have hinf : (Con.ker φ ⊓ reesCon hS.1.1) x y := ⟨hker, hrees⟩
    rw [hbot] at hinf
    exact hinf
  · exact ⟨a.1, Subtype.ext (hfix a.1 (hJ ▸ a.2))⟩

/-- Bundled version of `IsRetractIdealExtensionByNull.isBinarySubdirectProduct` using
`IsTwoSidedIdeal.toSubsemigroup`. -/
theorem IsRetractIdealExtensionByNull.isBinarySubdirectProduct_toSubsemigroup {S : Type*}
    [Semigroup S] {I : Set S} (hS : IsRetractIdealExtensionByNull S I) :
    IsBinarySubdirectProduct S hS.1.1.toSubsemigroup (ReesQuotient hS.1.1) :=
  hS.isBinarySubdirectProduct hS.1.1.toSubsemigroup rfl

section IdentityPreservation

private lemma map_freeSemigroup_lift {α S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (ρ : α → S) (w : FreeSemigroup α) :
    f (FreeSemigroup.lift ρ w) = FreeSemigroup.lift (f ∘ ρ) w :=
  DFunLike.congr_fun
    (FreeSemigroup.hom_ext rfl : f.comp (FreeSemigroup.lift ρ) = FreeSemigroup.lift (f ∘ ρ)) w

/-- Coordinatewise predicates holding on every member of a subdirect subsemigroup
$K \le \prod_{i \in \iota} T_i$ hold everywhere in every factor $T_i$. -/
theorem IsSubdirectProduct.forall_of_mem {ι : Type w} {T : ι → Type v} [∀ i, Semigroup (T i)]
    {K : Subsemigroup (∀ i, T i)} (hs : ∀ i : ι, Function.Surjective (fun p : K ↦ p.1 i))
    (P : ∀ i, T i → Prop) : (∀ p ∈ K, ∀ i, P i (p i)) ↔ ∀ i t, P i t := by
  refine ⟨fun h i t ↦ ?_, fun h p _ i ↦ h i (p i)⟩
  obtain ⟨⟨p, hp⟩, rfl⟩ := hs i t
  exact h p hp i

/-- Product equality in a binary subdirect embedding reduces to coordinatewise multiplication
equalities. -/
theorem IsBinarySubdirectProduct.mul_eq {S : Type u} {T₁ : Type v} {T₂ : Type w} [Semigroup S]
    [Semigroup T₁] [Semigroup T₂] {e : S →ₙ* T₁ × T₂} (hinj : Function.Injective e)
    (x y z : S) :
    x * y = z ↔ (e x).1 * (e y).1 = (e z).1 ∧ (e x).2 * (e y).2 = (e z).2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ hinj (Prod.ext ?_ ?_)⟩
  · subst h; exact ⟨congrArg Prod.fst (map_mul e x y).symm, congrArg Prod.snd (map_mul e x y).symm⟩
  · exact (congrArg Prod.fst (map_mul e x y)).trans h1
  · exact (congrArg Prod.snd (map_mul e x y)).trans h2

/-- A subdirect product satisfies a semigroup word identity $u = v$ in `FreeSemigroup α` if and
only if every factor satisfies $u = v$. -/
theorem IsSubdirectProduct.forall_freeSemigroup_eq_iff {α : Type*} {S : Type u} [Semigroup S]
    {ι : Type w} {T : ι → Type v} [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T)
    (u v : FreeSemigroup α) :
    (∀ ρ : α → S, FreeSemigroup.lift ρ u = FreeSemigroup.lift ρ v) ↔
      ∀ i : ι, ∀ τ : α → T i, FreeSemigroup.lift τ u = FreeSemigroup.lift τ v := by
  classical
  obtain ⟨e, hinj, hsurj⟩ := h
  refine ⟨fun hS i τ ↦ ?_, fun hT ρ ↦ hinj (funext fun i ↦ ?_)⟩
  · let ρ : α → S := fun a ↦ (hsurj i (τ a)).choose
    have hρ : ((Pi.evalMulHom T i).comp e) ∘ ρ = τ :=
      funext fun a ↦ (hsurj i (τ a)).choose_spec
    have heq := congrArg ((Pi.evalMulHom T i).comp e) (hS ρ)
    rwa [map_freeSemigroup_lift, map_freeSemigroup_lift, hρ] at heq
  · have h1 := map_freeSemigroup_lift ((Pi.evalMulHom T i).comp e) ρ u
    have h2 := map_freeSemigroup_lift ((Pi.evalMulHom T i).comp e) ρ v
    exact h1.trans ((hT i _).trans h2.symm)

/-- A binary subdirect product satisfies a semigroup word identity $u = v$ in `FreeSemigroup α` if
and only if both factors satisfy $u = v$. -/
theorem IsBinarySubdirectProduct.forall_freeSemigroup_eq_iff {α : Type*} {S : Type u}
    {T₁ : Type v} {T₂ : Type w} [Semigroup S] [Semigroup T₁] [Semigroup T₂]
    (h : IsBinarySubdirectProduct S T₁ T₂) (u v : FreeSemigroup α) :
    (∀ ρ : α → S, FreeSemigroup.lift ρ u = FreeSemigroup.lift ρ v) ↔
      (∀ τ₁ : α → T₁, FreeSemigroup.lift τ₁ u = FreeSemigroup.lift τ₁ v) ∧
        (∀ τ₂ : α → T₂, FreeSemigroup.lift τ₂ u = FreeSemigroup.lift τ₂ v) := by
  classical
  obtain ⟨e, hinj, hs1, hs2⟩ := h
  refine ⟨fun hS ↦ ⟨fun τ₁ ↦ ?_, fun τ₂ ↦ ?_⟩, fun ⟨h1, h2⟩ ρ ↦ hinj (Prod.ext ?_ ?_)⟩
  · let ρ : α → S := fun a ↦ (hs1 (τ₁ a)).choose
    have hρ : ((MulHom.fst T₁ T₂).comp e) ∘ ρ = τ₁ := funext fun a ↦ (hs1 (τ₁ a)).choose_spec
    have heq := congrArg ((MulHom.fst T₁ T₂).comp e) (hS ρ)
    rwa [map_freeSemigroup_lift, map_freeSemigroup_lift, hρ] at heq
  · let ρ : α → S := fun a ↦ (hs2 (τ₂ a)).choose
    have hρ : ((MulHom.snd T₁ T₂).comp e) ∘ ρ = τ₂ := funext fun a ↦ (hs2 (τ₂ a)).choose_spec
    have heq := congrArg ((MulHom.snd T₁ T₂).comp e) (hS ρ)
    rwa [map_freeSemigroup_lift, map_freeSemigroup_lift, hρ] at heq
  · exact (map_freeSemigroup_lift ((MulHom.fst T₁ T₂).comp e) ρ u).trans
      ((h1 _).trans (map_freeSemigroup_lift ((MulHom.fst T₁ T₂).comp e) ρ v).symm)
  · exact (map_freeSemigroup_lift ((MulHom.snd T₁ T₂).comp e) ρ u).trans
      ((h2 _).trans (map_freeSemigroup_lift ((MulHom.snd T₁ T₂).comp e) ρ v).symm)

/-- A subdirect product is a band if and only if every factor is a band. -/
theorem IsSubdirectProduct.isBand_iff {S : Type u} [Semigroup S] {ι : Type w} {T : ι → Type v}
    [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) :
    IsBand S ↔ ∀ i : ι, IsBand (T i) := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of () * FreeSemigroup.of ()) (FreeSemigroup.of ())
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  simp only [Semigroup.isBand_iff]
  exact ⟨fun hS i x ↦ heq.mp (fun ρ ↦ hS (ρ ())) i (fun _ ↦ x),
    fun hT x ↦ heq.mpr (fun i τ ↦ hT i (τ ())) (fun _ ↦ x)⟩

/-- A binary subdirect product is a band if and only if both factors are bands. -/
theorem IsBinarySubdirectProduct.isBand_iff {S : Type u} {T₁ : Type v} {T₂ : Type w} [Semigroup S]
    [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂) :
    IsBand S ↔ IsBand T₁ ∧ IsBand T₂ := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of () * FreeSemigroup.of ()) (FreeSemigroup.of ())
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  simp only [Semigroup.isBand_iff]
  exact ⟨fun hS ↦ let hr := heq.mp (fun ρ ↦ hS (ρ ()))
      ⟨fun x ↦ hr.1 (fun _ ↦ x), fun x ↦ hr.2 (fun _ ↦ x)⟩,
    fun ⟨h1, h2⟩ x ↦ heq.mpr ⟨fun τ ↦ h1 (τ ()), fun τ ↦ h2 (τ ())⟩ (fun _ ↦ x)⟩

/-- A subdirect product is a left-zero semigroup if and only if every factor is left-zero. -/
theorem IsSubdirectProduct.isLeftZeroSemigroup_iff {S : Type u} [Semigroup S] {ι : Type w}
    {T : ι → Type v} [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) :
    IsLeftZeroSemigroup S ↔ ∀ i : ι, IsLeftZeroSemigroup (T i) := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of true * FreeSemigroup.of false) (FreeSemigroup.of true)
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  simp only [Semigroup.isLeftZeroSemigroup_iff]
  exact ⟨fun hS i x y ↦ heq.mp (fun ρ ↦ hS (ρ true) (ρ false)) i (fun b ↦ cond b x y),
    fun hT x y ↦ heq.mpr (fun i τ ↦ hT i (τ true) (τ false)) (fun b ↦ cond b x y)⟩

/-- A binary subdirect product is a left-zero semigroup if and only if both factors are
left-zero. -/
theorem IsBinarySubdirectProduct.isLeftZeroSemigroup_iff {S : Type u} {T₁ : Type v} {T₂ : Type w}
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂) :
    IsLeftZeroSemigroup S ↔ IsLeftZeroSemigroup T₁ ∧ IsLeftZeroSemigroup T₂ := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of true * FreeSemigroup.of false) (FreeSemigroup.of true)
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  simp only [Semigroup.isLeftZeroSemigroup_iff]
  exact ⟨fun hS ↦ let hr := heq.mp (fun ρ ↦ hS (ρ true) (ρ false))
      ⟨fun x y ↦ hr.1 (fun b ↦ cond b x y), fun x y ↦ hr.2 (fun b ↦ cond b x y)⟩,
    fun ⟨h1, h2⟩ x y ↦ heq.mpr
      ⟨fun τ ↦ h1 (τ true) (τ false), fun τ ↦ h2 (τ true) (τ false)⟩ (fun b ↦ cond b x y)⟩

/-- A subdirect product is a right-zero semigroup if and only if every factor is right-zero. -/
theorem IsSubdirectProduct.isRightZeroSemigroup_iff {S : Type u} [Semigroup S] {ι : Type w}
    {T : ι → Type v} [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) :
    IsRightZeroSemigroup S ↔ ∀ i : ι, IsRightZeroSemigroup (T i) := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of true * FreeSemigroup.of false) (FreeSemigroup.of false)
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  simp only [Semigroup.isRightZeroSemigroup_iff]
  exact ⟨fun hS i x y ↦ heq.mp (fun ρ ↦ hS (ρ true) (ρ false)) i (fun b ↦ cond b x y),
    fun hT x y ↦ heq.mpr (fun i τ ↦ hT i (τ true) (τ false)) (fun b ↦ cond b x y)⟩

/-- A subdirect product is a rectangular band if and only if every factor is a rectangular
band. -/
theorem IsSubdirectProduct.isRectangularBand_iff {S : Type u} [Semigroup S] {ι : Type w}
    {T : ι → Type v} [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) :
    IsRectangularBand S ↔ ∀ i : ι, IsRectangularBand (T i) := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of true * FreeSemigroup.of false * FreeSemigroup.of true)
    (FreeSemigroup.of true)
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  simp only [Semigroup.isRectangularBand_iff]
  exact ⟨fun hS i x y ↦ heq.mp (fun ρ ↦ hS (ρ true) (ρ false)) i (fun b ↦ cond b x y),
    fun hT x y ↦ heq.mpr (fun i τ ↦ hT i (τ true) (τ false)) (fun b ↦ cond b x y)⟩

/-- A subdirect product is commutative if and only if every factor is commutative. -/
theorem IsSubdirectProduct.comm_iff {S : Type u} [Semigroup S] {ι : Type w} {T : ι → Type v}
    [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) :
    (∀ x y : S, x * y = y * x) ↔ ∀ i : ι, ∀ x y : T i, x * y = y * x := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of true * FreeSemigroup.of false)
    (FreeSemigroup.of false * FreeSemigroup.of true)
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  exact ⟨fun hS i x y ↦ heq.mp (fun ρ ↦ hS (ρ true) (ρ false)) i (fun b ↦ cond b x y),
    fun hT x y ↦ heq.mpr (fun i τ ↦ hT i (τ true) (τ false)) (fun b ↦ cond b x y)⟩

/-- A binary subdirect product is commutative if and only if both factors are commutative. -/
theorem IsBinarySubdirectProduct.comm_iff {S : Type u} {T₁ : Type v} {T₂ : Type w} [Semigroup S]
    [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂) :
    (∀ x y : S, x * y = y * x) ↔ (∀ x y : T₁, x * y = y * x) ∧ (∀ x y : T₂, x * y = y * x) := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of true * FreeSemigroup.of false)
    (FreeSemigroup.of false * FreeSemigroup.of true)
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  exact ⟨fun hS ↦ let hr := heq.mp (fun ρ ↦ hS (ρ true) (ρ false))
      ⟨fun x y ↦ hr.1 (fun b ↦ cond b x y), fun x y ↦ hr.2 (fun b ↦ cond b x y)⟩,
    fun ⟨h1, h2⟩ x y ↦ heq.mpr
      ⟨fun τ ↦ h1 (τ true) (τ false), fun τ ↦ h2 (τ true) (τ false)⟩ (fun b ↦ cond b x y)⟩

/-- A nonempty semigroup is null if and only if all binary products are equal. -/
theorem isNullSemigroup_iff_mul_eq_mul {S : Type*} [Semigroup S] [Nonempty S] :
    IsNullSemigroup S ↔ ∀ w x y z : S, w * x = y * z := by
  rw [Semigroup.isNullSemigroup_iff]
  refine ⟨fun ⟨c, hc⟩ w x y z ↦ (hc w x).trans (hc y z).symm, fun h ↦ ?_⟩
  let a := Classical.arbitrary S
  exact ⟨a * a, fun x y ↦ h x y a a⟩

/-- A nonempty subdirect product is a null semigroup if and only if every factor is null. -/
theorem IsSubdirectProduct.isNullSemigroup_iff {S : Type u} [Semigroup S] [Nonempty S]
    {ι : Type w} {T : ι → Type v} [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) :
    IsNullSemigroup S ↔ ∀ i : ι, IsNullSemigroup (T i) := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of (true, true) * FreeSemigroup.of (true, false))
    (FreeSemigroup.of (false, true) * FreeSemigroup.of (false, false))
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  obtain ⟨e, -, -⟩ := h
  have inst : ∀ i : ι, Nonempty (T i) := fun i ↦ ⟨e (Classical.arbitrary S) i⟩
  rw [isNullSemigroup_iff_mul_eq_mul]
  constructor
  · intro hS i
    rw [isNullSemigroup_iff_mul_eq_mul]
    intro w x y z
    exact heq.mp (fun ρ ↦ hS (ρ (true, true)) (ρ (true, false)) (ρ (false, true))
      (ρ (false, false))) i fun p ↦ cond p.1 (cond p.2 w x) (cond p.2 y z)
  · intro hT w x y z
    have hT' : ∀ i : ι, ∀ τ : Bool × Bool → T i,
        τ (true, true) * τ (true, false) = τ (false, true) * τ (false, false) := fun i τ ↦
      (isNullSemigroup_iff_mul_eq_mul.mp (hT i)) _ _ _ _
    exact heq.mpr hT' fun p ↦ cond p.1 (cond p.2 w x) (cond p.2 y z)

/-- A nonempty binary subdirect product is null if and only if both factors are null. -/
theorem IsBinarySubdirectProduct.isNullSemigroup_iff {S : Type u} {T₁ : Type v} {T₂ : Type w}
    [Semigroup S] [Nonempty S] [Semigroup T₁] [Semigroup T₂]
    (h : IsBinarySubdirectProduct S T₁ T₂) :
    IsNullSemigroup S ↔ IsNullSemigroup T₁ ∧ IsNullSemigroup T₂ := by
  have heq := h.forall_freeSemigroup_eq_iff
    (FreeSemigroup.of (true, true) * FreeSemigroup.of (true, false))
    (FreeSemigroup.of (false, true) * FreeSemigroup.of (false, false))
  simp only [map_mul, FreeSemigroup.lift_of] at heq
  obtain ⟨e, -, -, -⟩ := h
  have inst1 : Nonempty T₁ := ⟨(e (Classical.arbitrary S)).1⟩
  have inst2 : Nonempty T₂ := ⟨(e (Classical.arbitrary S)).2⟩
  rw [isNullSemigroup_iff_mul_eq_mul, isNullSemigroup_iff_mul_eq_mul,
    isNullSemigroup_iff_mul_eq_mul]
  refine ⟨fun hS ↦ ?_, fun ⟨h1, h2⟩ w x y z ↦ heq.mpr ⟨fun _ ↦ h1 _ _ _ _, fun _ ↦ h2 _ _ _ _⟩
    fun p ↦ cond p.1 (cond p.2 w x) (cond p.2 y z)⟩
  have hres := heq.mp (fun ρ ↦ hS (ρ (true, true)) (ρ (true, false)) (ρ (false, true))
    (ρ (false, false)))
  exact ⟨fun w x y z ↦ hres.1 fun p ↦ cond p.1 (cond p.2 w x) (cond p.2 y z),
    fun w x y z ↦ hres.2 fun p ↦ cond p.1 (cond p.2 w x) (cond p.2 y z)⟩

end IdentityPreservation

end SubdirectProducts

end Semigroup

/-! ### 4. Monolith Congruences and Subdirectly Irreducible Semigroups -/

namespace Con

section Monolith

variable {S : Type*} [Mul S]

/-- A congruence $\mu$ on $S$ is a *monolith* if $\mu \neq \bot$ and $\mu \le c$ for every
non-equality congruence $c \neq \bot$. -/
def IsMonolith (μ : Con S) : Prop := μ ≠ ⊥ ∧ ∀ c : Con S, c ≠ ⊥ → μ ≤ c

/-- Definitional unfolding of `Con.IsMonolith`. -/
lemma isMonolith_def (μ : Con S) :
    μ.IsMonolith = (μ ≠ ⊥ ∧ ∀ c : Con S, c ≠ ⊥ → μ ≤ c) := rfl

/-- Characterization of `Con.IsMonolith`. -/
@[grind =] theorem isMonolith_iff {μ : Con S} :
    μ.IsMonolith ↔ μ ≠ ⊥ ∧ ∀ c : Con S, c ≠ ⊥ → μ ≤ c := Iff.rfl

/-- A monolith congruence is distinct from $\bot$. -/
theorem IsMonolith.ne_bot {μ : Con S} (hμ : μ.IsMonolith) : μ ≠ ⊥ := hμ.1

/-- A monolith congruence lies below every non-equality congruence on $S$. -/
theorem IsMonolith.le_of_ne_bot {μ c : Con S} (hμ : μ.IsMonolith) (hc : c ≠ ⊥) : μ ≤ c :=
  hμ.2 c hc

/-- A monolith congruence is unique whenever it exists. -/
theorem IsMonolith.unique {μ₁ μ₂ : Con S} (h₁ : μ₁.IsMonolith) (h₂ : μ₂.IsMonolith) : μ₁ = μ₂ :=
  le_antisymm (h₁.le_of_ne_bot h₂.ne_bot) (h₂.le_of_ne_bot h₁.ne_bot)

/-- Every monolith congruence equals the infimum of all congruences $c \neq \bot$. -/
theorem IsMonolith.eq_sInf {μ : Con S} (hμ : μ.IsMonolith) :
    μ = sInf {c : Con S | c ≠ ⊥} :=
  le_antisymm (le_sInf fun _ hc ↦ hμ.le_of_ne_bot hc) (sInf_le hμ.ne_bot)

/-- Any magma possessing a monolith congruence is nontrivial. -/
theorem IsMonolith.nontrivial {μ : Con S} (hμ : μ.IsMonolith) : Nontrivial S := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hμ.ne_bot (Con.ext fun x y ↦ ⟨fun _ ↦ Subsingleton.elim x y, fun hxy ↦ hxy ▸ μ.refl x⟩)

end Monolith

end Con

namespace Semigroup

section SubdirectIrreducibility

private lemma con_ker_eq_bot_iff_injective {S : Type*} {T : Type*} [Mul S] [Mul T]
    (f : S →ₙ* T) : Con.ker f = ⊥ ↔ Function.Injective f :=
  ⟨fun h _ _ hxy ↦ h.le (show Con.ker f _ _ from hxy),
    fun h ↦ le_antisymm (fun _ _ hxy ↦ h hxy) bot_le⟩

private lemma con_bot_ne_top {S : Type*} [Mul S] [Nontrivial S] : (⊥ : Con S) ≠ ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  intro h
  have htop : (⊤ : Con S) a b := trivial
  rw [← h] at htop
  exact hab htop

/-- A semigroup $S$ is *subdirectly irreducible* if in every indexed subdirect product realization
$e : S \to_{\mathrm{n}*} \prod_{i \in \iota} T_i$ ($\iota$ nonempty, $T_i : \mathrm{Type}\;u$),
at least one coordinate projection $s \mapsto e(s)_j$ is bijective. -/
def IsSubdirectlyIrreducible (S : Type u) [Semigroup S] : Prop :=
  ∀ {ι : Type u} [Nonempty ι] {T : ι → Type u} [∀ i, Semigroup (T i)]
    (e : S →ₙ* ∀ i, T i), Function.Injective e →
    (∀ i : ι, Function.Surjective (fun s ↦ e s i)) →
    ∃ j : ι, Function.Bijective (fun s ↦ e s j)

/-- Definitional unfolding of `Semigroup.IsSubdirectlyIrreducible`. -/
lemma isSubdirectlyIrreducible_def (S : Type u) [Semigroup S] :
    IsSubdirectlyIrreducible S =
      (∀ {ι : Type u} [Nonempty ι] {T : ι → Type u} [∀ i, Semigroup (T i)]
        (e : S →ₙ* ∀ i, T i), Function.Injective e →
        (∀ i : ι, Function.Surjective (fun s ↦ e s i)) →
        ∃ j : ι, Function.Bijective (fun s ↦ e s j)) := rfl

/-- Characterization of `Semigroup.IsSubdirectlyIrreducible`. -/
@[grind =] theorem isSubdirectlyIrreducible_iff {S : Type u} [Semigroup S] :
    IsSubdirectlyIrreducible S ↔
      ∀ {ι : Type u} [Nonempty ι] {T : ι → Type u} [∀ i, Semigroup (T i)]
        (e : S →ₙ* ∀ i, T i), Function.Injective e →
        (∀ i : ι, Function.Surjective (fun s ↦ e s i)) →
        ∃ j : ι, Function.Bijective (fun s ↦ e s j) := Iff.rfl

private lemma exists_bijective_proj_of_subsingleton_or_monolith {S : Type u} [Semigroup S]
    (h : Subsingleton S ∨ ∃ μ : Con S, Con.IsMonolith μ)
    {ι : Type w} [Nonempty ι] {T : ι → Type v} [∀ i, Semigroup (T i)]
    (e : S →ₙ* ∀ i, T i) (hinj : Function.Injective e)
    (hsurj : ∀ i : ι, Function.Surjective (fun s ↦ e s i)) :
    ∃ j : ι, Function.Bijective (fun s ↦ e s j) := by
  rcases h with hsub | ⟨μ, hμ_ne, hμ_le⟩
  · let j := Classical.arbitrary ι
    exact ⟨j, ⟨fun _ _ _ ↦ Subsingleton.elim _ _, hsurj j⟩⟩
  · have hinf := iInf_ker_eq_bot_of_injective_pi e hinj
    by_contra hnone
    push Not at hnone
    have hne : ∀ i : ι, Con.ker ((Pi.evalMulHom T i).comp e) ≠ ⊥ := by
      intro i hi
      exact hnone i ⟨(con_ker_eq_bot_iff_injective ((Pi.evalMulHom T i).comp e)).mp hi, hsurj i⟩
    have hle : μ ≤ ⨅ i, Con.ker ((Pi.evalMulHom T i).comp e) :=
      le_iInf fun i ↦ hμ_le _ (hne i)
    rw [hinf] at hle
    exact hμ_ne (le_bot_iff.mp hle)

/-- **Birkhoff's monolith characterization for semigroups**: a semigroup $S$ is subdirectly
irreducible if and only if $S$ is subsingleton or possesses a monolith congruence. -/
theorem isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith {S : Type u} [Semigroup S] :
    IsSubdirectlyIrreducible S ↔ Subsingleton S ∨ ∃ μ : Con S, Con.IsMonolith μ := by
  refine ⟨fun hS ↦ ?_, fun h {ι} _ {T} _ e hinj hsurj ↦
    exists_bijective_proj_of_subsingleton_or_monolith h e hinj hsurj⟩
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Or.inl hsub
  · refine Or.inr ?_
    let ι : Type u := {c : Con S // c ≠ ⊥}
    have hι : Nonempty ι := ⟨⟨⊤, (con_bot_ne_top).symm⟩⟩
    let μ : Con S := ⨅ c : ι, c.1
    refine ⟨μ, fun hμ_bot ↦ ?_, fun c hc ↦ iInf_le (fun x : ι ↦ x.1) ⟨c, hc⟩⟩
    let e : S →ₙ* ∀ c : ι, c.1.Quotient := MulHom.pi fun c ↦ c.1.mkMulHom
    have hsurj : ∀ c : ι, Function.Surjective (fun s ↦ e s c) := fun c ↦ Quotient.mk''_surjective
    have hinj : Function.Injective e := fun x y hxy ↦ by
      have hrel : μ x y := (con_iInf_iff (fun c : ι ↦ c.1)).mpr fun c ↦ c.1.eq.mp (congrFun hxy c)
      rw [hμ_bot] at hrel
      exact hrel
    obtain ⟨j, hbij⟩ := hS e hinj hsurj
    have hj_bot : j.1 = ⊥ := by
      rw [← Con.ker_mkMulHom_eq j.1, con_ker_eq_bot_iff_injective]
      exact hbij.1
    exact j.2 hj_bot

/-- Universe-polymorphic subdirect projection property: if $S$ is subdirectly irreducible, then any
subdirect product realization over an arbitrary nonempty index type has a bijective projection. -/
theorem IsSubdirectlyIrreducible.exists_bijective_proj {S : Type u} [Semigroup S]
    (hS : IsSubdirectlyIrreducible S) {ι : Type w} [Nonempty ι] {T : ι → Type v}
    [∀ i, Semigroup (T i)] (e : S →ₙ* ∀ i, T i) (hinj : Function.Injective e)
    (hsurj : ∀ i : ι, Function.Surjective (fun s ↦ e s i)) :
    ∃ j : ι, Function.Bijective (fun s ↦ e s j) :=
  exists_bijective_proj_of_subsingleton_or_monolith
    (isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith.mp hS) e hinj hsurj

/-- If $S$ is subdirectly irreducible and $S$ is a subdirect product of $(T_i)_{i \in \iota}$
over a nonempty index type $\iota$, then $S \simeq* T_j$ for some $j \in \iota$. -/
theorem IsSubdirectlyIrreducible.exists_mulEquiv_of_isSubdirectProduct {S : Type u} [Semigroup S]
    (hS : IsSubdirectlyIrreducible S) {ι : Type w} [Nonempty ι] {T : ι → Type v}
    [∀ i, Semigroup (T i)] (hprod : IsSubdirectProduct S T) :
    ∃ j : ι, Nonempty (S ≃* T j) := by
  obtain ⟨e, hinj, hsurj⟩ := hprod
  obtain ⟨j, hbij⟩ := hS.exists_bijective_proj e hinj hsurj
  exact ⟨j, ⟨MulEquiv.ofBijective ((Pi.evalMulHom T j).comp e) hbij⟩⟩

/-- If $S$ is subdirectly irreducible and a binary subdirect product of $T_1$ and $T_2$, then
$S \simeq* T_1$ or $S \simeq* T_2$. -/
theorem IsSubdirectlyIrreducible.mulEquiv_of_isBinarySubdirectProduct {S : Type u}
    {T₁ : Type v} {T₂ : Type w} [Semigroup S] [Semigroup T₁] [Semigroup T₂]
    (hS : IsSubdirectlyIrreducible S) (hprod : IsBinarySubdirectProduct S T₁ T₂) :
    Nonempty (S ≃* T₁) ∨ Nonempty (S ≃* T₂) := by
  obtain ⟨e, hinj, hs1, hs2⟩ := hprod
  let p₁ : S →ₙ* T₁ := (MulHom.fst T₁ T₂).comp e
  let p₂ : S →ₙ* T₂ := (MulHom.snd T₁ T₂).comp e
  rcases isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith.mp hS with
    hsub | ⟨μ, hμ_ne, hμ_le⟩
  · exact Or.inl ⟨MulEquiv.ofBijective p₁ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, hs1⟩⟩
  · have hinf : Con.ker p₁ ⊓ Con.ker p₂ = ⊥ :=
      le_antisymm (fun x y ⟨h1, h2⟩ ↦ hinj (Prod.ext h1 h2)) bot_le
    by_cases h1 : Con.ker p₁ = ⊥
    · exact Or.inl ⟨MulEquiv.ofBijective p₁ ⟨(con_ker_eq_bot_iff_injective p₁).mp h1, hs1⟩⟩
    · by_cases h2 : Con.ker p₂ = ⊥
      · exact Or.inr ⟨MulEquiv.ofBijective p₂ ⟨(con_ker_eq_bot_iff_injective p₂).mp h2, hs2⟩⟩
      · have hbot : μ ≤ ⊥ := hinf ▸ le_inf (hμ_le _ h1) (hμ_le _ h2)
        exact absurd (le_bot_iff.mp hbot) hμ_ne

/-- Every subsingleton semigroup is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_of_subsingleton (S : Type u) [Semigroup S] [Subsingleton S] :
    IsSubdirectlyIrreducible S :=
  isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith.mpr (Or.inl ‹Subsingleton S›)

/-- Every semigroup having at most two elements is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_of_forall_eq_or_eq (S : Type u) [Semigroup S]
    (h : Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b) :
    IsSubdirectlyIrreducible S := by
  rw [isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith]
  rcases h with hsub | ⟨a, b, hab, hcov⟩
  · exact Or.inl hsub
  · refine Or.inr ⟨⊤, ?_, fun c hc x y _ ↦ ?_⟩
    · intro htop
      have hbot : (⊥ : Con S) a b := by rw [← htop]; trivial
      exact hab hbot
    · have hcab : c a b := by
        by_contra hnot
        apply hc
        refine le_antisymm (fun u v huv ↦ ?_) bot_le
        rcases hcov u with rfl | rfl <;> rcases hcov v with rfl | rfl
        · rfl
        · exact (hnot huv).elim
        · exact (hnot (c.symm huv)).elim
        · rfl
      rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
      · exact c.refl _
      · exact hcab
      · exact c.symm hcab
      · exact c.refl _

end SubdirectIrreducibility

end Semigroup

namespace MulEquiv

/-- Order isomorphism `Con S ≃o Con T` induced by a multiplicative equivalence `e : S ≃* T`. -/
def conOrderIso {S : Type u} {T : Type v} [Mul S] [Mul T] (e : S ≃* T) : Con S ≃o Con T where
  toFun c := c.comap e.symm (map_mul e.symm)
  invFun d := d.comap e (map_mul e)
  left_inv c := Con.ext fun x y ↦ by simp
  right_inv d := Con.ext fun x y ↦ by simp
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h hxy⟩
    have h₁ : c₁.comap e.symm (map_mul e.symm) (e x) (e y) := by simp [hxy]
    simpa using h h₁

/-- Forward evaluation of `MulEquiv.conOrderIso`. -/
@[simp] theorem conOrderIso_apply {S : Type u} {T : Type v} [Mul S] [Mul T] (e : S ≃* T)
    (c : Con S) : e.conOrderIso c = c.comap e.symm (map_mul e.symm) := rfl

/-- Inverse evaluation of `MulEquiv.conOrderIso`. -/
@[simp] theorem conOrderIso_symm_apply {S : Type u} {T : Type v} [Mul S] [Mul T] (e : S ≃* T)
    (d : Con T) : e.conOrderIso.symm d = d.comap e (map_mul e) := rfl

private lemma isMonolith_conOrderIso_map {S : Type u} {T : Type v} [Mul S] [Mul T] (e : S ≃* T)
    {μ : Con S} (hμ : μ.IsMonolith) : (e.conOrderIso μ).IsMonolith := by
  have hbot := e.conOrderIso.map_bot
  refine ⟨fun h ↦ hμ.ne_bot (e.conOrderIso.injective (h.trans hbot.symm)), fun d hd ↦ ?_⟩
  have hsymm : e.conOrderIso.symm d ≠ ⊥ := by
    intro h
    exact hd (e.conOrderIso.symm.injective (h.trans e.conOrderIso.symm.map_bot.symm))
  exact (e.conOrderIso.apply_symm_apply d) ▸ (e.conOrderIso.map_rel_iff).mpr
    (hμ.le_of_ne_bot hsymm)

/-- Multiplicative equivalences preserve and reflect subdirect irreducibility. -/
theorem isSubdirectlyIrreducible_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) :
    Semigroup.IsSubdirectlyIrreducible S ↔ Semigroup.IsSubdirectlyIrreducible T := by
  simp only [Semigroup.isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith]
  refine or_congr e.toEquiv.subsingleton_congr ⟨fun ⟨μ, hμ⟩ ↦ ⟨e.conOrderIso μ, ?_⟩,
    fun ⟨ν, hν⟩ ↦ ⟨e.conOrderIso.symm ν, ?_⟩⟩
  · exact isMonolith_conOrderIso_map e hμ
  · exact isMonolith_conOrderIso_map e.symm hν

end MulEquiv

/-! ### 5. Subdirectly Irreducible Null and Left-Zero Semigroups, and Witnesses -/

namespace Semigroup

section NullAndLeftZeroIrreducibility

private def pairCongrRel {S : Type*} (a b x y : S) : Prop :=
  x = y ∨ ((x = a ∨ x = b) ∧ (y = a ∨ y = b))

private lemma pairCongrRel_equivalence {S : Type*} (a b : S) :
    Equivalence (pairCongrRel a b) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun e ↦ Or.inl e.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
  trans h₁ h₂ := h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _⟩ ↦
    h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩

private def nullPairCon {S : Type*} [Semigroup S] (hS : IsNullSemigroup S) (a b : S) : Con S where
  toSetoid := ⟨pairCongrRel a b, pairCongrRel_equivalence a b⟩
  mul' := fun _ _ ↦ Or.inl (let ⟨_, hz⟩ := hS; (hz _ _).trans (hz _ _).symm)

private def leftZeroPairCon {S : Type*} [Semigroup S] (hS : IsLeftZeroSemigroup S)
    (a b : S) : Con S where
  toSetoid := ⟨pairCongrRel a b, pairCongrRel_equivalence a b⟩
  mul' := fun h₁ _ ↦ by rw [hS, hS]; exact h₁

private lemma subsingleton_or_pair_of_pairCon {S : Type*} [Semigroup S]
    (hpair : ∀ a b : S, ∃ c : Con S, ∀ x y : S, c x y ↔ pairCongrRel a b x y)
    (hSI : IsSubdirectlyIrreducible S) :
    Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Or.inl hsub
  · refine Or.inr ?_
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    obtain ⟨μ, hμ_ne, hμ_le⟩ :=
      (isSubdirectlyIrreducible_iff_subsingleton_or_exists_monolith.mp hSI).resolve_left
        (not_subsingleton S)
    refine ⟨a, b, hab, fun c ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hca, hcb⟩
    obtain ⟨c₁, hc₁⟩ := hpair a b
    obtain ⟨c₂, hc₂⟩ := hpair a c
    have hc₁_ne : c₁ ≠ ⊥ := fun h ↦ by
      have hrel : c₁ a b := (hc₁ a b).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
      rw [h] at hrel
      exact hab hrel
    have hc₂_ne : c₂ ≠ ⊥ := fun h ↦ by
      have hrel : c₂ a c := (hc₂ a c).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
      rw [h] at hrel
      exact hca hrel.symm
    have hinf : c₁ ⊓ c₂ = ⊥ := by
      refine le_antisymm (fun x y ⟨hx₁, hx₂⟩ ↦ ?_) bot_le
      rcases (hc₁ x y).mp hx₁ with rfl | ⟨hxab, hyab⟩
      · rfl
      · rcases (hc₂ x y).mp hx₂ with rfl | ⟨hxac, hyac⟩
        · rfl
        · have hxa : x = a := hxab.elim id fun hxb ↦
            hxac.elim id fun hxc ↦ (hcb (hxc.symm.trans hxb)).elim
          have hya : y = a := hyab.elim id fun hyb ↦
            hyac.elim id fun hyc ↦ (hcb (hyc.symm.trans hyb)).elim
          exact hxa.trans hya.symm
    have hbot : μ ≤ ⊥ := hinf ▸ le_inf (hμ_le _ hc₁_ne) (hμ_le _ hc₂_ne)
    exact hμ_ne (le_bot_iff.mp hbot)

private lemma finite_of_subsingleton_or_pair {S : Type*}
    (h : Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b) : Finite S := by
  rcases h with hsub | ⟨a, b, -, hcov⟩
  · exact Finite.of_subsingleton
  · exact Finite.of_surjective (fun t : Bool ↦ if t then a else b) fun x ↦
      (hcov x).elim (fun hx ↦ ⟨true, hx.symm⟩) fun hx ↦ ⟨false, hx.symm⟩

private lemma nat_card_le_two_of_subsingleton_or_pair {S : Type*}
    (h : Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b) : Nat.card S ≤ 2 := by
  rcases h with hsub | ⟨a, b, -, hcov⟩
  · rcases isEmpty_or_nonempty S with hem | hne <;> simp
  · have hle := Nat.card_le_card_of_surjective (fun t : Bool ↦ if t then a else b) fun x ↦
      (hcov x).elim (fun hx ↦ ⟨true, hx.symm⟩) fun hx ↦ ⟨false, hx.symm⟩
    simpa using hle

private lemma subsingleton_or_pair_of_nat_card_le_two {S : Type*} [Finite S]
    (hle : Nat.card S ≤ 2) :
    Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Or.inl hsub
  · obtain ⟨a, b, hab⟩ := exists_pair_ne S
    refine Or.inr ⟨a, b, hab, fun c ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hca, hcb⟩
    let f : Fin 3 → S
      | 0 => a
      | 1 => b
      | 2 => c
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij
      · rfl
      · exact absurd hij hab
      · exact absurd hij hca.symm
      · exact absurd hij hab.symm
      · rfl
      · exact absurd hij hcb.symm
      · exact absurd hij hca
      · exact absurd hij hcb
      · rfl
    have hcard := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_fin] at hcard
    omega

/-- A null semigroup is subdirectly irreducible if and only if it has at most two elements. -/
theorem IsNullSemigroup.isSubdirectlyIrreducible_iff {S : Type*} [Semigroup S]
    (hS : IsNullSemigroup S) :
    IsSubdirectlyIrreducible S ↔ Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b :=
  ⟨subsingleton_or_pair_of_pairCon fun a b ↦ ⟨nullPairCon hS a b, fun _ _ ↦ Iff.rfl⟩,
    isSubdirectlyIrreducible_of_forall_eq_or_eq S⟩

/-- Every subdirectly irreducible null semigroup is finite. -/
theorem IsNullSemigroup.finite_of_isSubdirectlyIrreducible {S : Type*} [Semigroup S]
    (hS : IsNullSemigroup S) (hSI : IsSubdirectlyIrreducible S) : Finite S :=
  finite_of_subsingleton_or_pair ((IsNullSemigroup.isSubdirectlyIrreducible_iff hS).mp hSI)

/-- A finite null semigroup is subdirectly irreducible if and only if `Nat.card S ≤ 2`. -/
theorem IsNullSemigroup.isSubdirectlyIrreducible_iff_nat_card_le_two {S : Type*} [Semigroup S]
    [Finite S] (hS : IsNullSemigroup S) : IsSubdirectlyIrreducible S ↔ Nat.card S ≤ 2 :=
  (IsNullSemigroup.isSubdirectlyIrreducible_iff hS).trans
    ⟨nat_card_le_two_of_subsingleton_or_pair, subsingleton_or_pair_of_nat_card_le_two⟩

/-- Every nontrivial subdirectly irreducible null semigroup has cardinality `2`. -/
theorem IsNullSemigroup.nat_card_eq_two_of_isSubdirectlyIrreducible {S : Type*} [Semigroup S]
    [Nontrivial S] (hS : IsNullSemigroup S) (hSI : IsSubdirectlyIrreducible S) :
    Nat.card S = 2 := by
  have := hS.finite_of_isSubdirectlyIrreducible hSI
  have hle := (hS.isSubdirectlyIrreducible_iff_nat_card_le_two).mp hSI
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hne1 : Nat.card S ≠ 1 := fun h1 ↦
    (not_subsingleton S) (Nat.card_eq_one_iff_unique.mp h1).1
  omega

/-- A left-zero semigroup is subdirectly irreducible if and only if it has at most two elements. -/
theorem IsLeftZeroSemigroup.isSubdirectlyIrreducible_iff {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) :
    IsSubdirectlyIrreducible S ↔ Subsingleton S ∨ ∃ a b : S, a ≠ b ∧ ∀ x : S, x = a ∨ x = b :=
  ⟨subsingleton_or_pair_of_pairCon fun a b ↦ ⟨leftZeroPairCon hS a b, fun _ _ ↦ Iff.rfl⟩,
    isSubdirectlyIrreducible_of_forall_eq_or_eq S⟩

/-- Every subdirectly irreducible left-zero semigroup is finite. -/
theorem IsLeftZeroSemigroup.finite_of_isSubdirectlyIrreducible {S : Type*} [Semigroup S]
    (hS : IsLeftZeroSemigroup S) (hSI : IsSubdirectlyIrreducible S) : Finite S :=
  finite_of_subsingleton_or_pair ((IsLeftZeroSemigroup.isSubdirectlyIrreducible_iff hS).mp hSI)

/-- A finite left-zero semigroup is subdirectly irreducible if and only if `Nat.card S ≤ 2`. -/
theorem IsLeftZeroSemigroup.isSubdirectlyIrreducible_iff_nat_card_le_two {S : Type*} [Semigroup S]
    [Finite S] (hS : IsLeftZeroSemigroup S) : IsSubdirectlyIrreducible S ↔ Nat.card S ≤ 2 :=
  (IsLeftZeroSemigroup.isSubdirectlyIrreducible_iff hS).trans
    ⟨nat_card_le_two_of_subsingleton_or_pair, subsingleton_or_pair_of_nat_card_le_two⟩

/-- Every nontrivial subdirectly irreducible left-zero semigroup has cardinality `2`. -/
theorem IsLeftZeroSemigroup.nat_card_eq_two_of_isSubdirectlyIrreducible {S : Type*} [Semigroup S]
    [Nontrivial S] (hS : IsLeftZeroSemigroup S) (hSI : IsSubdirectlyIrreducible S) :
    Nat.card S = 2 := by
  have := hS.finite_of_isSubdirectlyIrreducible hSI
  have hle := (hS.isSubdirectlyIrreducible_iff_nat_card_le_two).mp hSI
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hne1 : Nat.card S ≠ 1 := fun h1 ↦
    (not_subsingleton S) (Nat.card_eq_one_iff_unique.mp h1).1
  omega

end NullAndLeftZeroIrreducibility

section Witnesses

/-- The $2$-element null semigroup `Semigroup.FinMonogenic 2 1` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_finMonogenic_two_one :
    IsSubdirectlyIrreducible (FinMonogenic 2 1) := by
  rw [isNullSemigroup_finMonogenic_two_one.isSubdirectlyIrreducible_iff_nat_card_le_two]
  rw [Nat.card_eq_fintype_card, card_finMonogenic]
  decide

/-- The $2$-element left-zero semigroup `Semigroup.LeftZeroSemigroup Bool` is subdirectly
irreducible. -/
theorem isSubdirectlyIrreducible_leftZeroSemigroup_bool :
    IsSubdirectlyIrreducible (LeftZeroSemigroup Bool) := by
  rw [(LeftZeroSemigroup.isLeftZeroSemigroup Bool).isSubdirectlyIrreducible_iff_nat_card_le_two]
  rw [Nat.card_congr (LeftZeroSemigroup.equiv Bool)]
  simp

/-- The $3$-element left-zero semigroup `Semigroup.LeftZeroSemigroup (Fin 3)` is not subdirectly
irreducible. -/
theorem not_isSubdirectlyIrreducible_leftZeroSemigroup_fin_three :
    ¬ IsSubdirectlyIrreducible (LeftZeroSemigroup (Fin 3)) := by
  rw [(LeftZeroSemigroup.isLeftZeroSemigroup (Fin 3)).isSubdirectlyIrreducible_iff_nat_card_le_two]
  rw [Nat.card_congr (LeftZeroSemigroup.equiv (Fin 3)), Nat.card_fin]
  decide

/-- Positive and negative `[Nontrivial]` witnesses separating subdirectly irreducible $2$-element
null and left-zero semigroups from $3$-element reducible null and left-zero semigroups, plus a
non-band, non-null $3$-element retract ideal extension realizing a binary subdirect product. -/
theorem exists_nontrivial_subdirect_witnesses :
    (IsNullSemigroup (FinMonogenic 2 1) ∧ Nontrivial (FinMonogenic 2 1) ∧
        Nat.card (FinMonogenic 2 1) = 2 ∧ IsSubdirectlyIrreducible (FinMonogenic 2 1)) ∧
      (∃ (S : Type) (_ : Semigroup S), IsNullSemigroup S ∧ Nontrivial S ∧
        Nat.card S = 3 ∧ ¬ IsSubdirectlyIrreducible S) ∧
      (IsLeftZeroSemigroup (LeftZeroSemigroup Bool) ∧ Nontrivial (LeftZeroSemigroup Bool) ∧
        Nat.card (LeftZeroSemigroup Bool) = 2 ∧
        IsSubdirectlyIrreducible (LeftZeroSemigroup Bool)) ∧
      (IsLeftZeroSemigroup (LeftZeroSemigroup (Fin 3)) ∧
        Nontrivial (LeftZeroSemigroup (Fin 3)) ∧
        Nat.card (LeftZeroSemigroup (Fin 3)) = 3 ∧
        ¬ IsSubdirectlyIrreducible (LeftZeroSemigroup (Fin 3))) ∧
      (∃ (S : Type) (_ : Semigroup S) (I : Set S) (hR : IsRetractIdealExtensionByNull S I),
        Nontrivial S ∧ ¬ IsBand S ∧ ¬ IsNullSemigroup S ∧
          IsBinarySubdirectProduct S hR.1.1.toSubsemigroup (ReesQuotient hR.1.1)) := by
  let null3 : Semigroup (Option Bool) := { mul := fun _ _ ↦ none, mul_assoc := fun _ _ _ ↦ rfl }
  let r3 : Bool ⊕ Unit → Bool ⊕ Unit
    | .inl b => .inl b
    | .inr _ => .inl false
  let ext3 : Semigroup (Bool ⊕ Unit) :=
    { mul := fun a _ ↦ r3 a, mul_assoc := fun a _ _ ↦ by cases a <;> rfl }
  let φ3 : @MulHom (Bool ⊕ Unit) (Bool ⊕ Unit) ext3.toMul ext3.toMul :=
    { toFun := r3, map_mul' := fun a _ ↦ by cases a <;> rfl }
  let I3 : Set (Bool ⊕ Unit) := {a | a.isLeft}
  have hr3_mem : ∀ s : Bool ⊕ Unit, r3 s ∈ I3 := fun s ↦ by cases s <;> rfl
  have hI3_ideal : @IsTwoSidedIdeal (Bool ⊕ Unit) ext3 I3 :=
    ⟨fun s _ _ ↦ hr3_mem s, fun x _ _ ↦ hr3_mem x⟩
  have hI3_ret : @IsRetractIdealSet (Bool ⊕ Unit) ext3 I3 :=
    ⟨hI3_ideal, φ3, hr3_mem, fun a ha ↦
      match a with | .inl _ => rfl | .inr _ => by simp [I3] at ha⟩
  have hI3_ext : @IsIdealExtensionByNull (Bool ⊕ Unit) ext3 I3 :=
    ⟨hI3_ideal, @reesZero (Bool ⊕ Unit) ext3 I3 hI3_ideal ⟨.inl false, rfl⟩, fun p q ↦ by
      refine p.inductionOn fun x ↦ q.inductionOn fun y ↦ ?_
      change (@reesMk (Bool ⊕ Unit) ext3 I3 hI3_ideal) (r3 x) = _
      exact @reesMk_eq_reesZero_of_mem (Bool ⊕ Unit) ext3 I3 hI3_ideal ⟨.inl false, rfl⟩
        (r3 x) (hr3_mem x)⟩
  refine ⟨⟨isNullSemigroup_finMonogenic_two_one, nontrivial_finMonogenic_two_one,
      by rw [Nat.card_eq_fintype_card, card_finMonogenic]; rfl,
      isSubdirectlyIrreducible_finMonogenic_two_one⟩,
    ⟨Option Bool, null3, ⟨none, fun _ _ ↦ rfl⟩, inferInstance,
      by rw [Nat.card_eq_fintype_card]; rfl, fun hSI ↦ ?_⟩,
    ⟨LeftZeroSemigroup.isLeftZeroSemigroup Bool, inferInstance,
      by rw [Nat.card_congr (LeftZeroSemigroup.equiv Bool)]; simp,
      isSubdirectlyIrreducible_leftZeroSemigroup_bool⟩,
    ⟨LeftZeroSemigroup.isLeftZeroSemigroup (Fin 3), inferInstance,
      by rw [Nat.card_congr (LeftZeroSemigroup.equiv (Fin 3)), Nat.card_fin],
      not_isSubdirectlyIrreducible_leftZeroSemigroup_fin_three⟩,
    ⟨Bool ⊕ Unit, ext3, I3, ⟨hI3_ext, hI3_ret⟩, inferInstance, fun hband ↦ ?_, fun ⟨z, hz⟩ ↦ ?_,
      @IsRetractIdealExtensionByNull.isBinarySubdirectProduct_toSubsemigroup (Bool ⊕ Unit) ext3 I3
        ⟨hI3_ext, hI3_ret⟩⟩⟩
  · have hle := (@IsNullSemigroup.isSubdirectlyIrreducible_iff_nat_card_le_two (Option Bool) null3
      inferInstance ⟨none, fun _ _ ↦ rfl⟩).mp hSI
    rw [Nat.card_eq_fintype_card] at hle
    exact absurd hle (by decide)
  · have hnot := @hband (.inr ())
    change Sum.inl false = Sum.inr () at hnot
    exact absurd hnot (by decide)
  · have h01 : r3 (.inl true) = r3 (.inl false) :=
      (@hz (.inl true) (.inl true)).trans (@hz (.inl false) (.inl false)).symm
    exact absurd h01 (by decide)

end Witnesses

end Semigroup
