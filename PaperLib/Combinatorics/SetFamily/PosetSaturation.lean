module

public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic

/-!
# Weak and Induced Poset Saturation in the Boolean Lattice

This module develops the extremal theory of weak, induced, and family poset saturation in the
Boolean lattice $\mathcal{B}_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$, concrete subset-poset
realizations of finite posets and their dual and top-extension constructions, exact small-poset
evaluations, and the three canonical open conjectures of induced poset saturation together with
their unconditional equivalences, base cases, and mutual incompatibility under standard Lean axioms.

## Main declarations

- `Finset.IsPosetSaturated`, `Finset.IsInducedPosetSaturated`,
  `Finset.isInducedPosetSaturated_iff_orderEmbedding`, `Finset.isPosetSaturated_compls_iff`,
  `Finset.isInducedPosetSaturated_compls_iff`, `Finset.exists_isPosetSaturated_superset`,
  `Finset.exists_isInducedPosetSaturated_superset`: weak and induced poset saturation APIs.
- `Finset.posetSatSet`, `Finset.posetSat`, `Finset.posetSatStarSet`, `Finset.posetSatStar`,
  `Finset.posetSatSet_nonempty_iff`, `Finset.posetSatStarSet_nonempty_iff`,
  `Finset.exists_isPosetSaturated_card_eq`, `Finset.exists_isInducedPosetSaturated_card_eq`,
  `Finset.posetSat_orderDual`, `Finset.posetSatStar_orderDual`,
  `Finset.posetSatStar_eq_two_pow_iff`, `Finset.min_two_pow_card_pred_le_posetSatStar`: minimum
  saturation numbers $\mathrm{sat}(n, P)$ and $\mathrm{sat}^*(n, P)$.
- `Finset.IsInducedFamilySaturated`, `Finset.posetFamilySatStarSet`, `Finset.posetFamilySatStar`,
  `Finset.posetFamilySatStar_unique`, `Finset.posetFamilySatStar_of_isEmpty`: induced saturation
  for indexed poset families.
- `Order.principalDownsetEmbedding`, `Order.principalDownsetPoset`,
  `Order.principalDownsetPosetIso`, `Finset.complsOrderIso`, `Finset.dotSubsetPoset`,
  `Finset.dotSubsetPosetOrderIso`, `Finset.posetSatStar_of_unique`,
  `Finset.posetSatStar_fin_two`, `Finset.posetSatStar_antichainPoset_two`,
  `Finset.posetSatStar_fanPoset_two_le`: subset-poset realizations and benchmark evaluations.
- `Finset.PosetLinearDichotomyConjectureFor`, `Finset.PosetLinearDichotomyConjecture`,
  `Finset.DiamondInducedSaturationConjecture`, `Finset.PosetTopExtensionBoundedConjectureFor`,
  `Finset.PosetTopExtensionBoundedConjecture`,
  `Finset.posetLinearDichotomyConjecture_iff_subsetPoset`,
  `Finset.posetTopExtensionBoundedConjecture_iff_dotSubsetPoset`,
  `Finset.diamondInducedSaturationConjecture_iff_finsetFinTwo`,
  `Finset.isBigO_const_one_posetSatStar_iff`,
  `Finset.not_and_posetLinearDichotomy_diamondInducedSaturation`: canonical open conjectures and
  unconditional relations.
-/

@[expose] public section

universe u v

open Filter
open scoped Asymptotics Finset FinsetFamily

/-! ### 1. Weak and Induced Poset Saturation Predicates -/

namespace Finset

section SaturationPredicates

private lemma exists_maximal_superset {n : ℕ} (Q : Finset (Finset (Fin n)) → Prop)
    {ℱ₀ : Finset (Finset (Fin n))} (h₀ : Q ℱ₀) :
    ∃ ℱ : Finset (Finset (Fin n)),
      ℱ₀ ⊆ ℱ ∧ Q ℱ ∧ ∀ S : Finset (Fin n), S ∉ ℱ → ¬ Q (insert S ℱ) := by
  classical
  obtain ⟨ℱ, hℱ, hmax⟩ := exists_max_image (univ.filter fun ℱ ↦ ℱ₀ ⊆ ℱ ∧ Q ℱ) Finset.card
    ⟨ℱ₀, mem_filter.mpr ⟨mem_univ _, Subset.rfl, h₀⟩⟩
  obtain ⟨hsub, hQ⟩ := (mem_filter.mp hℱ).2
  refine ⟨ℱ, hsub, hQ, fun S hS hQS ↦ ?_⟩
  have hle := hmax (insert S ℱ)
    (mem_filter.mpr ⟨mem_univ _, hsub.trans (subset_insert S ℱ), hQS⟩)
  rw [card_insert_of_notMem hS] at hle
  omega

private lemma compls_insert_eq {n : ℕ} (S : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    (insert S ℱ).compls = insert Sᶜ ℱ.compls := by
  ext T
  simp only [mem_compls, mem_insert]
  exact ⟨fun h ↦ h.imp (fun hTS ↦ compl_inj_iff.mp (by simpa using hTS)) id,
    fun h ↦ h.imp (fun hTS ↦ by rw [hTS, compl_compl]) id⟩

private lemma isWeakSubposet_compls_iff {P : Type*} [Preorder P] {n : ℕ}
    (𝒢 : Finset (Finset (Fin n))) :
    Order.IsWeakSubposet Pᵒᵈ ↥𝒢.compls ↔ Order.IsWeakSubposet P ↥𝒢 := by
  have hfree := isPosetFree_compls_iff (P := P) 𝒢.compls
  rw [compls_compls] at hfree
  simpa only [Set.isPosetFree_def, not_iff_not, coe_sort_coe] using hfree.symm

/-- A set family $\mathcal{F} \subseteq \mathcal{P}([n])$ is weakly $P$-saturated if $\mathcal{F}$
is $P$-free in the weak subposet sense and adjoining any subset $S \notin \mathcal{F}$ creates a
weak copy of $P$ in $\mathcal{F} \cup \{S\}$. -/
def IsPosetSaturated (P : Type*) [Preorder P] {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  (ℱ : Set (Finset (Fin n))).IsPosetFree P ∧
    ∀ S : Finset (Fin n), S ∉ ℱ → Order.IsWeakSubposet P ↥(insert S ℱ)

/-- Definitional unfolding of `Finset.IsPosetSaturated`. -/
theorem isPosetSaturated_def (P : Type*) [Preorder P] {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ℱ.IsPosetSaturated P =
      ((ℱ : Set (Finset (Fin n))).IsPosetFree P ∧
        ∀ S : Finset (Fin n), S ∉ ℱ → Order.IsWeakSubposet P ↥(insert S ℱ)) := rfl

lemma isPosetSaturated_iff {P : Type*} [Preorder P] {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsPosetSaturated P ↔
      (ℱ : Set (Finset (Fin n))).IsPosetFree P ∧
        ∀ S : Finset (Fin n), S ∉ ℱ → Order.IsWeakSubposet P ↥(insert S ℱ) := Iff.rfl

/-- Every weakly $P$-saturated family is $P$-free. -/
theorem IsPosetSaturated.isPosetFree {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (h : ℱ.IsPosetSaturated P) :
    (ℱ : Set (Finset (Fin n))).IsPosetFree P := h.1

/-- Adjoining any $S \notin \mathcal{F}$ to a weakly $P$-saturated family $\mathcal{F}$ creates a
weak copy of $P$. -/
theorem IsPosetSaturated.weakSubposet_insert {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (h : ℱ.IsPosetSaturated P) {S : Finset (Fin n)} (hS : S ∉ ℱ) :
    Order.IsWeakSubposet P ↥(insert S ℱ) := h.2 S hS

/-- Invariance of `Finset.IsPosetSaturated` under order isomorphism of the forbidden poset. -/
theorem isPosetSaturated_congr {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂)
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsPosetSaturated P₁ ↔ ℱ.IsPosetSaturated P₂ := by
  simp only [isPosetSaturated_iff, Set.isPosetFree_congr_poset e,
    Order.isWeakSubposet_congr e (OrderIso.refl _)]

/-- Complementation duality for weak poset saturation: $\mathcal{F}^{\mathrm{c}}$ is weakly
$P^{\mathrm{op}}$-saturated if and only if $\mathcal{F}$ is weakly $P$-saturated. -/
theorem isPosetSaturated_compls_iff {P : Type*} [Preorder P] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) :
    ℱ.compls.IsPosetSaturated Pᵒᵈ ↔ ℱ.IsPosetSaturated P := by
  constructor
  · rintro ⟨hfree, hins⟩
    have hfree' : (ℱ : Set (Finset (Fin n))).IsPosetFree P := by
      have h := (isPosetFree_compls_iff (P := P) ℱ.compls).mpr hfree
      rwa [compls_compls] at h
    refine ⟨hfree', fun S hS ↦ ?_⟩
    have hSc : Sᶜ ∉ ℱ.compls := by simpa [mem_compls] using hS
    have hw := hins Sᶜ hSc
    rw [← compls_insert_eq] at hw
    exact (isWeakSubposet_compls_iff (insert S ℱ)).mp hw
  · rintro ⟨hfree, hins⟩
    have hfree' : (ℱ.compls : Set (Finset (Fin n))).IsPosetFree Pᵒᵈ := by
      rw [← compls_compls ℱ] at hfree
      exact (isPosetFree_compls_iff (P := P) ℱ.compls).mp hfree
    refine ⟨hfree', fun S hS ↦ ?_⟩
    have hSc : Sᶜ ∉ ℱ := by rwa [mem_compls] at hS
    have hw := (isWeakSubposet_compls_iff (insert Sᶜ ℱ)).mpr (hins Sᶜ hSc)
    rwa [compls_insert_eq, compl_compl] at hw

/-- Greedy maximal extension for weak poset saturation: every $P$-free family
$\mathcal{F}_0 \subseteq \mathcal{P}([n])$ extends to a weakly $P$-saturated family
$\mathcal{F} \supseteq \mathcal{F}_0$. -/
theorem exists_isPosetSaturated_superset {P : Type*} [Preorder P] {n : ℕ}
    {ℱ₀ : Finset (Finset (Fin n))} (h₀ : (ℱ₀ : Set (Finset (Fin n))).IsPosetFree P) :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ₀ ⊆ ℱ ∧ ℱ.IsPosetSaturated P := by
  obtain ⟨ℱ, hsub, hfree, hmax⟩ :=
    exists_maximal_superset (fun 𝒢 : Finset (Finset (Fin n)) ↦
      (𝒢 : Set (Finset (Fin n))).IsPosetFree P) h₀
  exact ⟨ℱ, hsub, hfree, fun S hS ↦ not_not.mp (hmax S hS)⟩

/-- A set family $\mathcal{F} \subseteq \mathcal{P}([n])$ is induced $P$-saturated if $\mathcal{F}$
is induced $P$-free (`IsPosetPatternFree P ↥ℱ`) and adjoining any subset $S \notin \mathcal{F}$
creates an induced copy of $P$ in $\mathcal{F} \cup \{S\}$. -/
def IsInducedPosetSaturated (P : Type*) [Preorder P] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) : Prop :=
  IsPosetPatternFree P ↥ℱ ∧ ∀ S : Finset (Fin n), S ∉ ℱ → HasPosetPattern P ↥(insert S ℱ)

/-- Definitional unfolding of `Finset.IsInducedPosetSaturated`. -/
theorem isInducedPosetSaturated_def (P : Type*) [Preorder P] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) :
    ℱ.IsInducedPosetSaturated P =
      (IsPosetPatternFree P ↥ℱ ∧
        ∀ S : Finset (Fin n), S ∉ ℱ → HasPosetPattern P ↥(insert S ℱ)) := rfl

lemma isInducedPosetSaturated_iff {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsInducedPosetSaturated P ↔
      IsPosetPatternFree P ↥ℱ ∧
        ∀ S : Finset (Fin n), S ∉ ℱ → HasPosetPattern P ↥(insert S ℱ) := Iff.rfl

/-- Every induced $P$-saturated family is induced $P$-free. -/
theorem IsInducedPosetSaturated.isPosetPatternFree {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (h : ℱ.IsInducedPosetSaturated P) :
    IsPosetPatternFree P ↥ℱ := h.1

/-- Adjoining any $S \notin \mathcal{F}$ to an induced $P$-saturated family $\mathcal{F}$ creates
an induced copy of $P$. -/
theorem IsInducedPosetSaturated.hasPosetPattern_insert {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (h : ℱ.IsInducedPosetSaturated P) {S : Finset (Fin n)}
    (hS : S ∉ ℱ) : HasPosetPattern P ↥(insert S ℱ) := h.2 S hS

private lemma hasPosetPattern_coe_iff_exists_orderEmbedding {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} :
    HasPosetPattern P ↥ℱ ↔ ∃ φ : P ↪o Finset (Fin n), ∀ x, φ x ∈ ℱ := by
  rw [hasPosetPattern_iff_nonempty_orderEmbedding]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans (OrderEmbedding.subtype (· ∈ ℱ)), fun x ↦ (ψ x).2⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨⟨⟨fun x ↦ ⟨φ x, hφ x⟩, fun _ _ h ↦ φ.injective (congrArg Subtype.val h)⟩,
      fun {_ _} ↦ φ.map_rel_iff⟩⟩⟩

/-- An induced $P$-saturated family $\mathcal{F}$ admits no ambient order embedding
$\varphi : P \hookrightarrow_o \mathcal{P}([n])$ whose image lies inside $\mathcal{F}$. -/
theorem IsInducedPosetSaturated.not_exists_orderEmbedding_mem {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (h : ℱ.IsInducedPosetSaturated P) :
    ¬ ∃ φ : P ↪o Finset (Fin n), ∀ x, φ x ∈ ℱ :=
  fun hex ↦ h.isPosetPatternFree (hasPosetPattern_coe_iff_exists_orderEmbedding.mpr hex)

/-- For an induced $P$-saturated family $\mathcal{F}$ and $S \notin \mathcal{F}$, there exists an
order embedding $\varphi : P \hookrightarrow_o \mathcal{P}([n])$ into $\mathcal{F} \cup \{S\}$
whose image genuinely uses $S$. -/
theorem IsInducedPosetSaturated.exists_orderEmbedding_insert {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (h : ℱ.IsInducedPosetSaturated P) {S : Finset (Fin n)}
    (hS : S ∉ ℱ) :
    ∃ φ : P ↪o Finset (Fin n), (∀ x, φ x ∈ insert S ℱ) ∧ ∃ x, φ x = S := by
  obtain ⟨φ, hφ⟩ :=
    hasPosetPattern_coe_iff_exists_orderEmbedding.mp (h.hasPosetPattern_insert hS)
  refine ⟨φ, hφ, ?_⟩
  by_contra hno
  push Not at hno
  exact h.not_exists_orderEmbedding_mem
    ⟨φ, fun x ↦ (mem_insert.mp (hφ x)).resolve_left (hno x)⟩

/-- Ambient order-embedding characterization of `Finset.IsInducedPosetSaturated`. -/
theorem isInducedPosetSaturated_iff_orderEmbedding {P : Type*} [Preorder P] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsInducedPosetSaturated P ↔
      (¬ ∃ φ : P ↪o Finset (Fin n), ∀ x, φ x ∈ ℱ) ∧
        ∀ S : Finset (Fin n), S ∉ ℱ →
          ∃ φ : P ↪o Finset (Fin n), (∀ x, φ x ∈ insert S ℱ) ∧ ∃ x, φ x = S := by
  refine ⟨fun h ↦ ⟨h.not_exists_orderEmbedding_mem, fun _ hS ↦ h.exists_orderEmbedding_insert hS⟩,
    fun ⟨hfree, hins⟩ ↦ ⟨fun hp ↦ hfree (hasPosetPattern_coe_iff_exists_orderEmbedding.mp hp),
      fun S hS ↦ ?_⟩⟩
  obtain ⟨φ, hφ, -⟩ := hins S hS
  exact hasPosetPattern_coe_iff_exists_orderEmbedding.mpr ⟨φ, hφ⟩

/-- Invariance of `Finset.IsInducedPosetSaturated` under order isomorphism of the forbidden
poset. -/
theorem isInducedPosetSaturated_congr {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂)
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsInducedPosetSaturated P₁ ↔ ℱ.IsInducedPosetSaturated P₂ := by
  simp only [isInducedPosetSaturated_iff, e.isPosetPatternFree_left_iff,
    e.hasPosetPattern_left_iff]

private lemma exists_orderEmbedding_compls_iff {P : Type*} [Preorder P] {n : ℕ}
    (𝒢 : Finset (Finset (Fin n))) :
    (∃ φ : Pᵒᵈ ↪o Finset (Fin n), ∀ x, φ x ∈ 𝒢.compls) ↔
      ∃ ψ : P ↪o Finset (Fin n), ∀ x, ψ x ∈ 𝒢 := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨⟨fun x ↦ (φ (OrderDual.toDual x))ᶜ,
      fun _ _ h ↦ OrderDual.toDual.injective (φ.injective (compl_inj_iff.mp h))⟩, ?_⟩,
      fun x ↦ mem_compls.mp (hφ (OrderDual.toDual x))⟩
    intro x y
    change (φ (OrderDual.toDual x))ᶜ ≤ (φ (OrderDual.toDual y))ᶜ ↔ x ≤ y
    rw [compl_le_compl_iff_le, φ.le_iff_le, OrderDual.toDual_le_toDual]
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨⟨fun x ↦ (ψ (OrderDual.ofDual x))ᶜ,
      fun _ _ h ↦ OrderDual.ofDual.injective (ψ.injective (compl_inj_iff.mp h))⟩, ?_⟩,
      fun x ↦ mem_compls.mpr ?_⟩
    · intro x y
      change (ψ (OrderDual.ofDual x))ᶜ ≤ (ψ (OrderDual.ofDual y))ᶜ ↔ x ≤ y
      rw [compl_le_compl_iff_le, ψ.le_iff_le, OrderDual.ofDual_le_ofDual]
    · change ((ψ (OrderDual.ofDual x))ᶜ)ᶜ ∈ 𝒢
      rw [compl_compl]
      exact hψ (OrderDual.ofDual x)

/-- Complementation duality for induced poset saturation: $\mathcal{F}^{\mathrm{c}}$ is induced
$P^{\mathrm{op}}$-saturated if and only if $\mathcal{F}$ is induced $P$-saturated. -/
theorem isInducedPosetSaturated_compls_iff {P : Type*} [Preorder P] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) :
    ℱ.compls.IsInducedPosetSaturated Pᵒᵈ ↔ ℱ.IsInducedPosetSaturated P := by
  simp only [isInducedPosetSaturated_iff, isPosetPatternFree_iff,
    hasPosetPattern_coe_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨hfree, hins⟩
    refine ⟨fun h ↦ hfree ((exists_orderEmbedding_compls_iff ℱ).mpr h), fun S hS ↦ ?_⟩
    have hSc : Sᶜ ∉ ℱ.compls := by simpa [mem_compls] using hS
    have hw := hins Sᶜ hSc
    rw [← compls_insert_eq] at hw
    exact (exists_orderEmbedding_compls_iff (insert S ℱ)).mp hw
  · rintro ⟨hfree, hins⟩
    refine ⟨fun h ↦ hfree ((exists_orderEmbedding_compls_iff ℱ).mp h), fun S hS ↦ ?_⟩
    have hSc : Sᶜ ∉ ℱ := by rwa [mem_compls] at hS
    have hw := (exists_orderEmbedding_compls_iff (insert Sᶜ ℱ)).mpr (hins Sᶜ hSc)
    simpa [compls_insert_eq] using hw

/-- The full Boolean lattice `Finset.univ` is induced $P$-saturated if and only if
`Finset (Fin n)` is induced $P$-free. -/
theorem isInducedPosetSaturated_univ_iff {P : Type*} [Preorder P] {n : ℕ} :
    (univ : Finset (Finset (Fin n))).IsInducedPosetSaturated P ↔
      IsPosetPatternFree P (Finset (Fin n)) := by
  let e : ↥(univ : Finset (Finset (Fin n))) ≃o Finset (Fin n) :=
    { toFun := Subtype.val
      invFun := fun S ↦ ⟨S, mem_univ S⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [isInducedPosetSaturated_iff, e.isPosetPatternFree_iff]
  simp

/-- Greedy maximal extension for induced poset saturation: every induced $P$-free family
$\mathcal{F}_0 \subseteq \mathcal{P}([n])$ extends to an induced $P$-saturated family
$\mathcal{F} \supseteq \mathcal{F}_0$. -/
theorem exists_isInducedPosetSaturated_superset {P : Type*} [Preorder P] {n : ℕ}
    {ℱ₀ : Finset (Finset (Fin n))} (h₀ : IsPosetPatternFree P ↥ℱ₀) :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ₀ ⊆ ℱ ∧ ℱ.IsInducedPosetSaturated P := by
  obtain ⟨ℱ, hsub, hfree, hmax⟩ :=
    exists_maximal_superset (fun 𝒢 ↦ IsPosetPatternFree P ↥𝒢) h₀
  exact ⟨ℱ, hsub, hfree, fun S hS ↦ not_not.mp (hmax S hS)⟩

end SaturationPredicates

/-! ### 2. Extremal Saturation Numbers `posetSat` and `posetSatStar` -/

section SaturationNumbers

/-- The set of cardinalities of weakly $P$-saturated families in $\mathcal{P}([n])$. -/
def posetSatSet (n : ℕ) (P : Type*) [Preorder P] : Set ℕ :=
  {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsPosetSaturated P ∧ #ℱ = m}

/-- Definitional unfolding of `Finset.posetSatSet`. -/
theorem posetSatSet_def (n : ℕ) (P : Type*) [Preorder P] :
    posetSatSet n P =
      {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsPosetSaturated P ∧ #ℱ = m} := rfl

lemma mem_posetSatSet_iff {n : ℕ} {P : Type*} [Preorder P] {m : ℕ} :
    m ∈ posetSatSet n P ↔ ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsPosetSaturated P ∧ #ℱ = m := Iff.rfl

/-- The minimum weak poset saturation number $\mathrm{sat}(n, P)$: the minimum cardinality of a
weakly $P$-saturated family in $\mathcal{P}([n])$. -/
noncomputable def posetSat (n : ℕ) (P : Type*) [Preorder P] : ℕ :=
  sInf (posetSatSet n P)

/-- Definitional unfolding of `Finset.posetSat`. -/
theorem posetSat_def (n : ℕ) (P : Type*) [Preorder P] :
    posetSat n P = sInf (posetSatSet n P) := rfl

/-- The set of cardinalities of induced $P$-saturated families in $\mathcal{P}([n])$. -/
def posetSatStarSet (n : ℕ) (P : Type*) [Preorder P] : Set ℕ :=
  {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedPosetSaturated P ∧ #ℱ = m}

/-- Definitional unfolding of `Finset.posetSatStarSet`. -/
theorem posetSatStarSet_def (n : ℕ) (P : Type*) [Preorder P] :
    posetSatStarSet n P =
      {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedPosetSaturated P ∧ #ℱ = m} := rfl

lemma mem_posetSatStarSet_iff {n : ℕ} {P : Type*} [Preorder P] {m : ℕ} :
    m ∈ posetSatStarSet n P ↔
      ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedPosetSaturated P ∧ #ℱ = m := Iff.rfl

/-- The minimum induced poset saturation number $\mathrm{sat}^*(n, P)$: the minimum cardinality of
an induced $P$-saturated family in $\mathcal{P}([n])$. -/
noncomputable def posetSatStar (n : ℕ) (P : Type*) [Preorder P] : ℕ :=
  sInf (posetSatStarSet n P)

/-- Definitional unfolding of `Finset.posetSatStar`. -/
theorem posetSatStar_def (n : ℕ) (P : Type*) [Preorder P] :
    posetSatStar n P = sInf (posetSatStarSet n P) := rfl

/-- The set `Finset.posetSatSet n P` is nonempty if and only if $P$ is nonempty. -/
theorem posetSatSet_nonempty_iff {n : ℕ} {P : Type*} [Preorder P] :
    (posetSatSet n P).Nonempty ↔ Nonempty P := by
  constructor
  · rintro ⟨_, ℱ, hℱ, _⟩
    by_contra hemp
    have : IsEmpty P := not_nonempty_iff.mp hemp
    exact Set.not_isPosetFree_of_isEmpty P (ℱ : Set (Finset (Fin n))) hℱ.isPosetFree
  · intro _
    have h₀ : ((∅ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsPosetFree P := by simp
    obtain ⟨ℱ, _, hℱ⟩ := exists_isPosetSaturated_superset h₀
    exact ⟨#ℱ, ℱ, hℱ, rfl⟩

/-- The set `Finset.posetSatStarSet n P` is nonempty if and only if $P$ is nonempty. -/
theorem posetSatStarSet_nonempty_iff {n : ℕ} {P : Type*} [Preorder P] :
    (posetSatStarSet n P).Nonempty ↔ Nonempty P := by
  constructor
  · rintro ⟨_, ℱ, hℱ, _⟩
    by_contra hemp
    have : IsEmpty P := not_nonempty_iff.mp hemp
    let emb : P ↪o ↥ℱ := ⟨⟨isEmptyElim, fun a ↦ isEmptyElim a⟩, fun {a} ↦ isEmptyElim a⟩
    exact hℱ.isPosetPatternFree (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨emb⟩)
  · intro ⟨x₀⟩
    have h₀ : IsPosetPatternFree P ↥(∅ : Finset (Finset (Fin n))) := by
      rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
      exact ⟨fun φ ↦ notMem_empty (φ x₀).1 (φ x₀).2⟩
    obtain ⟨ℱ, _, hℱ⟩ := exists_isInducedPosetSaturated_superset h₀
    exact ⟨#ℱ, ℱ, hℱ, rfl⟩

/-- When $P$ is empty, no family is weakly $P$-saturated and `posetSatSet n P = ∅`. -/
theorem posetSatSet_eq_empty_of_isEmpty (n : ℕ) (P : Type*) [Preorder P] [IsEmpty P] :
    posetSatSet n P = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt posetSatSet_nonempty_iff.mp (not_nonempty_iff.mpr ‹_›))

/-- When $P$ is empty, no family is induced $P$-saturated and `posetSatStarSet n P = ∅`. -/
theorem posetSatStarSet_eq_empty_of_isEmpty (n : ℕ) (P : Type*) [Preorder P] [IsEmpty P] :
    posetSatStarSet n P = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt posetSatStarSet_nonempty_iff.mp (not_nonempty_iff.mpr ‹_›))

/-- Attainment of $\mathrm{sat}(n, P)$: when $P$ is nonempty, there exists a weakly $P$-saturated
family in $\mathcal{P}([n])$ of cardinality `posetSat n P`. -/
theorem exists_isPosetSaturated_card_eq (n : ℕ) (P : Type*) [Preorder P] [Nonempty P] :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsPosetSaturated P ∧ #ℱ = posetSat n P :=
  Nat.sInf_mem (posetSatSet_nonempty_iff.mpr ‹Nonempty P›)

/-- Attainment of $\mathrm{sat}^*(n, P)$: when $P$ is nonempty, there exists an induced
$P$-saturated family in $\mathcal{P}([n])$ of cardinality `posetSatStar n P`. -/
theorem exists_isInducedPosetSaturated_card_eq (n : ℕ) (P : Type*) [Preorder P] [Nonempty P] :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedPosetSaturated P ∧ #ℱ = posetSatStar n P :=
  Nat.sInf_mem (posetSatStarSet_nonempty_iff.mpr ‹Nonempty P›)

/-- Every weakly $P$-saturated family in $\mathcal{P}([n])$ has cardinality at least
$\mathrm{sat}(n, P)$. -/
theorem posetSat_le_of_isPosetSaturated {n : ℕ} {P : Type*} [Preorder P]
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsPosetSaturated P) :
    posetSat n P ≤ #ℱ :=
  Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Every induced $P$-saturated family in $\mathcal{P}([n])$ has cardinality at least
$\mathrm{sat}^*(n, P)$. -/
theorem posetSatStar_le_of_isInducedPosetSaturated {n : ℕ} {P : Type*} [Preorder P]
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsInducedPosetSaturated P) :
    posetSatStar n P ≤ #ℱ :=
  Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Lower-bound threshold characterization for $\mathrm{sat}(n, P)$ when $P$ is nonempty. -/
theorem le_posetSat_iff {n m : ℕ} {P : Type*} [Preorder P] [Nonempty P] :
    m ≤ posetSat n P ↔ ∀ ℱ : Finset (Finset (Fin n)), ℱ.IsPosetSaturated P → m ≤ #ℱ := by
  refine ⟨fun hm _ hℱ ↦ hm.trans (posetSat_le_of_isPosetSaturated hℱ), fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isPosetSaturated_card_eq n P
  exact hcard ▸ h ℱ hℱ

/-- Lower-bound threshold characterization for $\mathrm{sat}^*(n, P)$ when $P$ is nonempty. -/
theorem le_posetSatStar_iff {n m : ℕ} {P : Type*} [Preorder P] [Nonempty P] :
    m ≤ posetSatStar n P ↔
      ∀ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedPosetSaturated P → m ≤ #ℱ := by
  refine ⟨fun hm _ hℱ ↦ hm.trans (posetSatStar_le_of_isInducedPosetSaturated hℱ), fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedPosetSaturated_card_eq n P
  exact hcard ▸ h ℱ hℱ

/-- Invariance of $\mathrm{sat}(n, P)$ under order isomorphism of $P$. -/
theorem posetSat_congr (n : ℕ) {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂) :
    posetSat n P₁ = posetSat n P₂ := by
  simp only [posetSat, posetSatSet, isPosetSaturated_congr e]

/-- Invariance of $\mathrm{sat}^*(n, P)$ under order isomorphism of $P$. -/
theorem posetSatStar_congr (n : ℕ) {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂) :
    posetSatStar n P₁ = posetSatStar n P₂ := by
  simp only [posetSatStar, posetSatStarSet, isInducedPosetSaturated_congr e]

/-- Order-duality invariance of $\mathrm{sat}(n, P)$:
$\mathrm{sat}(n, P^{\mathrm{op}}) = \mathrm{sat}(n, P)$. -/
theorem posetSat_orderDual (n : ℕ) (P : Type*) [Preorder P] :
    posetSat n Pᵒᵈ = posetSat n P := by
  rw [posetSat, posetSat]; congr 1; ext m; simp only [mem_posetSatSet_iff]
  refine ⟨fun ⟨ℱ, hℱ, hcard⟩ ↦ ⟨ℱ.compls, ?_, by simpa using hcard⟩,
    fun ⟨ℱ, hℱ, hcard⟩ ↦ ⟨ℱ.compls, (isPosetSaturated_compls_iff ℱ).mpr hℱ, by simpa using hcard⟩⟩
  rwa [← isPosetSaturated_compls_iff, compls_compls]

/-- Order-duality invariance of $\mathrm{sat}^*(n, P)$:
$\mathrm{sat}^*(n, P^{\mathrm{op}}) = \mathrm{sat}^*(n, P)$. -/
theorem posetSatStar_orderDual (n : ℕ) (P : Type*) [Preorder P] :
    posetSatStar n Pᵒᵈ = posetSatStar n P := by
  rw [posetSatStar, posetSatStar]; congr 1; ext m; simp only [mem_posetSatStarSet_iff]
  refine ⟨fun ⟨ℱ, hℱ, hcard⟩ ↦ ⟨ℱ.compls, ?_, by simpa using hcard⟩,
    fun ⟨ℱ, hℱ, hcard⟩ ↦
      ⟨ℱ.compls, (isInducedPosetSaturated_compls_iff ℱ).mpr hℱ, by simpa using hcard⟩⟩
  rwa [← isInducedPosetSaturated_compls_iff, compls_compls]

/-- Universal upper bound $\mathrm{sat}(n, P) \le 2^n$. -/
theorem posetSat_le_two_pow (n : ℕ) (P : Type*) [Preorder P] :
    posetSat n P ≤ 2 ^ n := by
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [posetSat, posetSatSet_eq_empty_of_isEmpty, Nat.sInf_empty]; exact Nat.zero_le _
  · obtain ⟨ℱ, _, hcard⟩ := exists_isPosetSaturated_card_eq n P
    exact hcard ▸ (card_le_univ ℱ).trans_eq (by simp)

/-- Universal upper bound $\mathrm{sat}^*(n, P) \le 2^n$. -/
theorem posetSatStar_le_two_pow (n : ℕ) (P : Type*) [Preorder P] :
    posetSatStar n P ≤ 2 ^ n := by
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [posetSatStar, posetSatStarSet_eq_empty_of_isEmpty, Nat.sInf_empty]; exact Nat.zero_le _
  · obtain ⟨ℱ, _, hcard⟩ := exists_isInducedPosetSaturated_card_eq n P
    exact hcard ▸ (card_le_univ ℱ).trans_eq (by simp)

/-- Small-cube collapse characterization: for nonempty $P$, $\mathrm{sat}^*(n, P) = 2^n$ if and
only if the full Boolean cube `Finset (Fin n)` is induced $P$-free. -/
theorem posetSatStar_eq_two_pow_iff {n : ℕ} {P : Type*} [Preorder P] [Nonempty P] :
    posetSatStar n P = 2 ^ n ↔ IsPosetPatternFree P (Finset (Fin n)) := by
  constructor
  · intro heq
    obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedPosetSaturated_card_eq n P
    have huniv : ℱ = univ := eq_univ_of_card ℱ (by simpa [heq] using hcard)
    exact isInducedPosetSaturated_univ_iff.mp (huniv ▸ hℱ)
  · intro hfree
    refine le_antisymm (posetSatStar_le_two_pow n P) (le_posetSatStar_iff.mpr fun ℱ hℱ ↦ ?_)
    have huniv : ℱ = univ := by
      by_contra hne
      obtain ⟨S, -, hS⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_ne (card_le_univ ℱ) fun hc ↦ hne (eq_univ_of_card ℱ hc))
      exact hfree ((hℱ.hasPosetPattern_insert hS).of_orderEmbedding
        (OrderEmbedding.subtype (· ∈ insert S ℱ)))
    subst huniv; simp

/-- Whenever $2^n < |P|$ for a finite nonempty preorder $P$, $\mathrm{sat}^*(n, P) = 2^n$. -/
theorem posetSatStar_eq_two_pow_of_two_pow_lt_card {n : ℕ} {P : Type*} [Preorder P] [Fintype P]
    [Nonempty P] (h : 2 ^ n < Fintype.card P) : posetSatStar n P = 2 ^ n := by
  rw [posetSatStar_eq_two_pow_iff, isPosetPatternFree_iff_isEmpty_orderEmbedding]
  refine ⟨fun φ ↦ ?_⟩
  have hle := Fintype.card_le_of_injective φ φ.injective
  simp only [Fintype.card_finset, Fintype.card_fin] at hle; omega

/-- Every proper induced $P$-saturated family $\mathcal{F} \subsetneq \mathcal{P}([n])$ satisfies
$|P| \le |\mathcal{F}| + 1$. -/
theorem card_le_succ_card_of_isInducedPosetSaturated_ne_univ {P : Type*} [Preorder P] [Fintype P]
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsInducedPosetSaturated P)
    (hne : ℱ ≠ univ) : Fintype.card P ≤ #ℱ + 1 := by
  obtain ⟨S, -, hS⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_ne (card_le_univ ℱ) fun hc ↦ hne (eq_univ_of_card ℱ hc))
  obtain ⟨ψ⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp (hℱ.hasPosetPattern_insert hS)
  have hle := Fintype.card_le_of_injective ψ ψ.injective
  rwa [Fintype.card_coe, card_insert_of_notMem hS] at hle

/-- General cardinality lower bound $\min(2^n, |P| - 1) \le \mathrm{sat}^*(n, P)$ for every finite
nonempty preorder $P$. -/
theorem min_two_pow_card_pred_le_posetSatStar (n : ℕ) (P : Type*) [Preorder P] [Fintype P]
    [Nonempty P] : min (2 ^ n) (Fintype.card P - 1) ≤ posetSatStar n P := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedPosetSaturated_card_eq n P
  rw [← hcard]
  by_cases huniv : ℱ = univ
  · subst huniv; simp
  · have hle := card_le_succ_card_of_isInducedPosetSaturated_ne_univ hℱ huniv
    exact (min_le_right (2 ^ n) (Fintype.card P - 1)).trans (by omega)

end SaturationNumbers

/-! ### 3. Induced Saturation for Indexed Families of Posets -/

section FamilySaturation

/-- A set family $\mathcal{F} \subseteq \mathcal{P}([n])$ is induced $\mathcal{P}$-saturated for an
indexed family of preorders `P : ι → Type*` if $\mathcal{F}$ avoids every `P k` as an induced
subposet and adjoining any $S \notin \mathcal{F}$ creates an induced copy of `P k` for some
`k : ι`. -/
def IsInducedFamilySaturated {ι : Type*} (P : ι → Type*) [∀ k, Preorder (P k)] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) : Prop :=
  (∀ k, IsPosetPatternFree (P k) ↥ℱ) ∧
    ∀ S : Finset (Fin n), S ∉ ℱ → ∃ k, HasPosetPattern (P k) ↥(insert S ℱ)

/-- Definitional unfolding of `Finset.IsInducedFamilySaturated`. -/
theorem isInducedFamilySaturated_def {ι : Type*} (P : ι → Type*) [∀ k, Preorder (P k)] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) :
    ℱ.IsInducedFamilySaturated P =
      ((∀ k, IsPosetPatternFree (P k) ↥ℱ) ∧
        ∀ S : Finset (Fin n), S ∉ ℱ → ∃ k, HasPosetPattern (P k) ↥(insert S ℱ)) := rfl

lemma isInducedFamilySaturated_iff {ι : Type*} {P : ι → Type*} [∀ k, Preorder (P k)] {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsInducedFamilySaturated P ↔
      (∀ k, IsPosetPatternFree (P k) ↥ℱ) ∧
        ∀ S : Finset (Fin n), S ∉ ℱ → ∃ k, HasPosetPattern (P k) ↥(insert S ℱ) := Iff.rfl

/-- Ambient order-embedding characterization of `Finset.IsInducedFamilySaturated`. -/
theorem isInducedFamilySaturated_iff_orderEmbedding {ι : Type*} {P : ι → Type*}
    [∀ k, Preorder (P k)] {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ.IsInducedFamilySaturated P ↔
      (∀ k, ¬ ∃ φ : P k ↪o Finset (Fin n), ∀ x, φ x ∈ ℱ) ∧
        ∀ S : Finset (Fin n), S ∉ ℱ →
          ∃ (k : ι) (φ : P k ↪o Finset (Fin n)), (∀ x, φ x ∈ insert S ℱ) ∧ ∃ x, φ x = S := by
  constructor
  · rintro ⟨hfree, hins⟩
    refine ⟨fun k hex ↦ hfree k (hasPosetPattern_coe_iff_exists_orderEmbedding.mpr hex),
      fun S hS ↦ ?_⟩
    obtain ⟨k, hk⟩ := hins S hS
    obtain ⟨φ, hφ⟩ := hasPosetPattern_coe_iff_exists_orderEmbedding.mp hk
    refine ⟨k, φ, hφ, ?_⟩
    by_contra hno; push Not at hno
    exact hfree k (hasPosetPattern_coe_iff_exists_orderEmbedding.mpr
      ⟨φ, fun x ↦ (mem_insert.mp (hφ x)).resolve_left (hno x)⟩)
  · rintro ⟨hfree, hins⟩
    refine ⟨fun k hp ↦ hfree k (hasPosetPattern_coe_iff_exists_orderEmbedding.mp hp),
      fun S hS ↦ ?_⟩
    obtain ⟨k, φ, hφ, -⟩ := hins S hS
    exact ⟨k, hasPosetPattern_coe_iff_exists_orderEmbedding.mpr ⟨φ, hφ⟩⟩

/-- Greedy maximal extension for induced family saturation: every family $\mathcal{F}_0$ avoiding
each `P k` as an induced subposet extends to an induced $\mathcal{P}$-saturated family
$\mathcal{F} \supseteq \mathcal{F}_0$. -/
theorem exists_isInducedFamilySaturated_superset {ι : Type*} {P : ι → Type*}
    [∀ k, Preorder (P k)] {n : ℕ} {ℱ₀ : Finset (Finset (Fin n))}
    (h₀ : ∀ k, IsPosetPatternFree (P k) ↥ℱ₀) :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ₀ ⊆ ℱ ∧ ℱ.IsInducedFamilySaturated P := by
  obtain ⟨ℱ, hsub, hfree, hmax⟩ :=
    exists_maximal_superset (fun 𝒢 ↦ ∀ k, IsPosetPatternFree (P k) ↥𝒢) h₀
  refine ⟨ℱ, hsub, hfree, fun S hS ↦ ?_⟩
  have h := hmax S hS; push Not at h
  exact h.imp fun _ hk ↦ not_not.mp hk

/-- The set of cardinalities of induced $\mathcal{P}$-saturated families in $\mathcal{P}([n])$. -/
def posetFamilySatStarSet (n : ℕ) {ι : Type*} (P : ι → Type*) [∀ k, Preorder (P k)] : Set ℕ :=
  {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedFamilySaturated P ∧ #ℱ = m}

/-- Definitional unfolding of `Finset.posetFamilySatStarSet`. -/
theorem posetFamilySatStarSet_def (n : ℕ) {ι : Type*} (P : ι → Type*) [∀ k, Preorder (P k)] :
    posetFamilySatStarSet n P =
      {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedFamilySaturated P ∧ #ℱ = m} := rfl

lemma mem_posetFamilySatStarSet_iff {n : ℕ} {ι : Type*} {P : ι → Type*} [∀ k, Preorder (P k)]
    {m : ℕ} :
    m ∈ posetFamilySatStarSet n P ↔
      ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedFamilySaturated P ∧ #ℱ = m := Iff.rfl

/-- The minimum induced family saturation number $\mathrm{sat}^*(n, \mathcal{P})$ for an indexed
family of preorders `P : ι → Type*`. -/
noncomputable def posetFamilySatStar (n : ℕ) {ι : Type*} (P : ι → Type*)
    [∀ k, Preorder (P k)] : ℕ :=
  sInf (posetFamilySatStarSet n P)

/-- Definitional unfolding of `Finset.posetFamilySatStar`. -/
theorem posetFamilySatStar_def (n : ℕ) {ι : Type*} (P : ι → Type*) [∀ k, Preorder (P k)] :
    posetFamilySatStar n P = sInf (posetFamilySatStarSet n P) := rfl

/-- Whenever every member `P k` of the family is nonempty, `posetFamilySatStarSet n P` is
nonempty. -/
theorem posetFamilySatStarSet_nonempty (n : ℕ) {ι : Type*} (P : ι → Type*)
    [∀ k, Preorder (P k)] [hP : ∀ k, Nonempty (P k)] :
    (posetFamilySatStarSet n P).Nonempty := by
  have h₀ : ∀ k, IsPosetPatternFree (P k) ↥(∅ : Finset (Finset (Fin n))) := fun k ↦ by
    obtain ⟨x₀⟩ := hP k
    rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
    exact ⟨fun φ ↦ notMem_empty (φ x₀).1 (φ x₀).2⟩
  obtain ⟨ℱ, _, hℱ⟩ := exists_isInducedFamilySaturated_superset h₀
  exact ⟨#ℱ, ℱ, hℱ, rfl⟩

/-- Attainment of $\mathrm{sat}^*(n, \mathcal{P})$ when every `P k` is nonempty. -/
theorem exists_isInducedFamilySaturated_card_eq (n : ℕ) {ι : Type*} (P : ι → Type*)
    [∀ k, Preorder (P k)] [∀ k, Nonempty (P k)] :
    ∃ ℱ : Finset (Finset (Fin n)),
      ℱ.IsInducedFamilySaturated P ∧ #ℱ = posetFamilySatStar n P :=
  Nat.sInf_mem (posetFamilySatStarSet_nonempty n P)

/-- Every induced $\mathcal{P}$-saturated family has cardinality at least
$\mathrm{sat}^*(n, \mathcal{P})$. -/
theorem posetFamilySatStar_le_of_isInducedFamilySaturated {n : ℕ} {ι : Type*} {P : ι → Type*}
    [∀ k, Preorder (P k)] {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsInducedFamilySaturated P) :
    posetFamilySatStar n P ≤ #ℱ :=
  Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Lower-bound threshold characterization for $\mathrm{sat}^*(n, \mathcal{P})$ when every `P k`
is nonempty. -/
theorem le_posetFamilySatStar_iff {n m : ℕ} {ι : Type*} {P : ι → Type*}
    [∀ k, Preorder (P k)] [∀ k, Nonempty (P k)] :
    m ≤ posetFamilySatStar n P ↔
      ∀ ℱ : Finset (Finset (Fin n)), ℱ.IsInducedFamilySaturated P → m ≤ #ℱ := by
  refine ⟨fun hm _ hℱ ↦ hm.trans (posetFamilySatStar_le_of_isInducedFamilySaturated hℱ),
    fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isInducedFamilySaturated_card_eq n P
  exact hcard ▸ h ℱ hℱ

/-- Over a singleton index type `[Unique ι]`, family saturation reduces to single-poset induced
saturation at `P default`. -/
theorem posetFamilySatStar_unique (n : ℕ) {ι : Type*} [Unique ι] (P : ι → Type*)
    [∀ k, Preorder (P k)] :
    posetFamilySatStar n P = posetSatStar n (P default) := by
  rw [posetFamilySatStar, posetSatStar]; congr 1; ext m
  simp only [mem_posetFamilySatStarSet_iff, mem_posetSatStarSet_iff, isInducedFamilySaturated_iff,
    isInducedPosetSaturated_iff, Unique.forall_iff, Unique.exists_iff]

/-- Over an empty index type `[IsEmpty ι]`, `Finset.univ` is the unique induced
$\mathcal{P}$-saturated family and $\mathrm{sat}^*(n, \mathcal{P}) = 2^n$. -/
theorem posetFamilySatStar_of_isEmpty (n : ℕ) {ι : Type*} [IsEmpty ι] (P : ι → Type*)
    [∀ k, Preorder (P k)] :
    posetFamilySatStar n P = 2 ^ n := by
  have huniv : (univ : Finset (Finset (Fin n))).IsInducedFamilySaturated P :=
    ⟨fun k ↦ isEmptyElim k, fun S hS ↦ (hS (mem_univ S)).elim⟩
  have hset : posetFamilySatStarSet n P = {2 ^ n} := by
    ext m; simp only [mem_posetFamilySatStarSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨ℱ, hℱ, hcard⟩ ↦ ?_, fun hm ↦ ⟨univ, huniv, by simp [hm]⟩⟩
    have heq : ℱ = univ := by
      ext S; simp only [mem_univ, iff_true]
      by_contra hS; obtain ⟨k, -⟩ := hℱ.2 S hS; exact isEmptyElim k
    subst heq; simpa using hcard.symm
  rw [posetFamilySatStar, hset, csInf_singleton]

end FamilySaturation

end Finset

/-! ### 4. Subset-Poset Realizations and Small Benchmark Posets -/

namespace Order

section SubsetPosetRealization

/-- Canonical principal-downset order embedding of a finite poset $P$ into the Boolean lattice
`Finset (Fin (Fintype.card P))`, sending each $x \in P$ to the encoded principal ideal
$\{y \in P \mid y \le x\}$. -/
noncomputable def principalDownsetEmbedding (P : Type*) [PartialOrder P] [Fintype P] :
    P ↪o Finset (Fin (Fintype.card P)) :=
  (principalIdealEmbedding P).trans
    (finsetOrderIsoOfEquiv (Fintype.equivFin P)).toOrderEmbedding

/-- Definitional unfolding of `Order.principalDownsetEmbedding`. -/
theorem principalDownsetEmbedding_def (P : Type*) [PartialOrder P] [Fintype P] :
    principalDownsetEmbedding P =
      (principalIdealEmbedding P).trans
        (finsetOrderIsoOfEquiv (Fintype.equivFin P)).toOrderEmbedding := rfl

/-- Concrete subset poset in `Finset (Fin (Fintype.card P))` realizing a finite poset $P$ as the
image of `Order.principalDownsetEmbedding P`. -/
noncomputable def principalDownsetPoset (P : Type*) [PartialOrder P] [Fintype P] :
    Finset (Finset (Fin (Fintype.card P))) :=
  Finset.univ.map (principalDownsetEmbedding P).toEmbedding

/-- Definitional unfolding of `Order.principalDownsetPoset`. -/
theorem principalDownsetPoset_def (P : Type*) [PartialOrder P] [Fintype P] :
    principalDownsetPoset P = Finset.univ.map (principalDownsetEmbedding P).toEmbedding := rfl

@[simp, grind =]
lemma mem_principalDownsetPoset_iff {P : Type*} [PartialOrder P] [Fintype P]
    {A : Finset (Fin (Fintype.card P))} :
    A ∈ principalDownsetPoset P ↔ ∃ x : P, principalDownsetEmbedding P x = A := by
  simp [principalDownsetPoset]

/-- The subset poset `Order.principalDownsetPoset P` has cardinality `Fintype.card P`. -/
@[simp]
theorem card_principalDownsetPoset (P : Type*) [PartialOrder P] [Fintype P] :
    #(principalDownsetPoset P) = Fintype.card P := by
  simp [principalDownsetPoset]

/-- Canonical order isomorphism $P \simeq_o \widehat{P}$ between any finite poset $P$ and its
principal-downset subset poset `Order.principalDownsetPoset P`. -/
noncomputable def principalDownsetPosetIso (P : Type*) [PartialOrder P] [Fintype P] :
    P ≃o ↥(principalDownsetPoset P) where
  toFun x := ⟨principalDownsetEmbedding P x, mem_principalDownsetPoset_iff.mpr ⟨x, rfl⟩⟩
  invFun A := (mem_principalDownsetPoset_iff.mp A.2).choose
  left_inv x :=
    (principalDownsetEmbedding P).injective
      (mem_principalDownsetPoset_iff.mp
        (mem_principalDownsetPoset_iff.mpr ⟨x, rfl⟩)).choose_spec
  right_inv A := Subtype.ext (mem_principalDownsetPoset_iff.mp A.2).choose_spec
  map_rel_iff' := (principalDownsetEmbedding P).map_rel_iff

@[simp, grind =]
lemma principalDownsetPosetIso_apply_coe {P : Type*} [PartialOrder P] [Fintype P] (x : P) :
    ((principalDownsetPosetIso P x : ↥(principalDownsetPoset P)) :
      Finset (Fin (Fintype.card P))) = principalDownsetEmbedding P x := rfl

end SubsetPosetRealization

end Order

namespace Finset

section SubsetPosetConstructions

/-- Canonical order isomorphism identifying the complemented subset poset
$\overline{P} = P^{\mathrm{c}} \subseteq \mathcal{P}([p])$ with the order dual $P^{\mathrm{op}}$. -/
def complsOrderIso {p : ℕ} (P : Finset (Finset (Fin p))) : ↥P.compls ≃o (↥P)ᵒᵈ where
  toFun A := OrderDual.toDual ⟨A.1ᶜ, mem_compls.mp A.2⟩
  invFun B := ⟨(OrderDual.ofDual B).1ᶜ, mem_compls.mpr (by simp [(OrderDual.ofDual B).2])⟩
  left_inv A := Subtype.ext (compl_compl A.1)
  right_inv B := OrderDual.toDual.injective (Subtype.ext (compl_compl (OrderDual.ofDual B).1))
  map_rel_iff' {A₁ A₂} := by
    change OrderDual.toDual (⟨A₁.1ᶜ, mem_compls.mp A₁.2⟩ : ↥P) ≤
        OrderDual.toDual (⟨A₂.1ᶜ, mem_compls.mp A₂.2⟩ : ↥P) ↔ A₁ ≤ A₂
    rw [OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
    exact compl_le_compl_iff_le

@[simp, grind =]
lemma complsOrderIso_apply {p : ℕ} (P : Finset (Finset (Fin p))) (A : ↥P.compls) :
    complsOrderIso P A = OrderDual.toDual ⟨A.1ᶜ, mem_compls.mp A.2⟩ := rfl

@[simp, grind =]
lemma complsOrderIso_symm_apply_coe {p : ℕ} (P : Finset (Finset (Fin p))) (B : (↥P)ᵒᵈ) :
    ((complsOrderIso P).symm B : Finset (Fin p)) = (OrderDual.ofDual B).1ᶜ := rfl

/-- Top-extension subset poset $\dot{P} := P \cup \{[p + 1]\} \subseteq \mathcal{P}([p + 1])$,
embedding each $A \in P$ along `Fin.castSuccEmb` and adjoining `Finset.univ`. -/
def dotSubsetPoset {p : ℕ} (P : Finset (Finset (Fin p))) : Finset (Finset (Fin (p + 1))) :=
  insert univ (P.image (Finset.map Fin.castSuccEmb))

/-- Definitional unfolding of `Finset.dotSubsetPoset`. -/
theorem dotSubsetPoset_def {p : ℕ} (P : Finset (Finset (Fin p))) :
    dotSubsetPoset P = insert univ (P.image (Finset.map Fin.castSuccEmb)) := rfl

@[simp, grind =]
lemma mem_dotSubsetPoset_iff {p : ℕ} {P : Finset (Finset (Fin p))}
    {S : Finset (Fin (p + 1))} :
    S ∈ dotSubsetPoset P ↔ S = univ ∨ ∃ A ∈ P, A.map Fin.castSuccEmb = S := by
  simp [dotSubsetPoset]

private lemma last_notMem_map_castSuccEmb {p : ℕ} (A : Finset (Fin p)) :
    Fin.last p ∉ A.map Fin.castSuccEmb := by
  simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  exact fun x _ ↦ Fin.castSucc_ne_last x

private lemma filter_castSucc_map_castSuccEmb {p : ℕ} (A : Finset (Fin p)) :
    (univ.filter fun i : Fin p ↦ i.castSucc ∈ A.map Fin.castSuccEmb) = A := by
  ext i; simp

/-- Canonical order isomorphism identifying the top-extension subset poset $\dot{P}$ with
`WithTop ↥P`. -/
def dotSubsetPosetOrderIso {p : ℕ} (P : Finset (Finset (Fin p))) :
    ↥(dotSubsetPoset P) ≃o WithTop ↥P :=
  ({ toFun := fun
      | ⊤ => ⟨univ, mem_dotSubsetPoset_iff.mpr (Or.inl rfl)⟩
      | (A : ↥P) => ⟨A.1.map Fin.castSuccEmb, mem_dotSubsetPoset_iff.mpr (Or.inr ⟨A.1, A.2, rfl⟩)⟩
     invFun := fun S ↦
       if hlast : Fin.last p ∈ S.1 then ⊤
       else ↑(⟨univ.filter fun i : Fin p ↦ i.castSucc ∈ S.1, by
         rcases mem_dotSubsetPoset_iff.mp S.2 with hS | ⟨A, hA, hAS⟩
         · exact (hlast (hS ▸ mem_univ (Fin.last p))).elim
         · rwa [← hAS, filter_castSucc_map_castSuccEmb]⟩ : ↥P)
     left_inv := fun x ↦ by
       cases x with
       | top => simp
       | coe A =>
         simp only [last_notMem_map_castSuccEmb A.1, ↓reduceDIte, WithTop.coe_inj]
         exact Subtype.ext (filter_castSucc_map_castSuccEmb A.1)
     right_inv := fun S ↦ by
       apply Subtype.ext
       rcases mem_dotSubsetPoset_iff.mp S.2 with hS | ⟨A, -, hAS⟩
       · simp [hS]
       · have hlast : Fin.last p ∉ S.1 := hAS ▸ last_notMem_map_castSuccEmb A
         simp only [hlast, ↓reduceDIte]
         rw [← hAS, filter_castSucc_map_castSuccEmb]
     map_rel_iff' := fun {x y} ↦ by
       cases x with
       | top =>
         cases y with
         | top => simp
         | coe B =>
           refine iff_of_false (fun hle ↦ ?_) (by simp)
           exact last_notMem_map_castSuccEmb B.1 (Subtype.coe_le_coe.mpr hle (mem_univ _))
       | coe A =>
         cases y with
         | top => exact iff_of_true (Subtype.coe_le_coe.mp (subset_univ _)) le_top
         | coe B =>
           change (A.1.map Fin.castSuccEmb ⊆ B.1.map Fin.castSuccEmb) ↔ (A : WithTop ↥P) ≤ B
           rw [map_subset_map, WithTop.coe_le_coe, Subtype.coe_le_coe] } :
    WithTop ↥P ≃o ↥(dotSubsetPoset P)).symm

@[simp, grind =]
lemma dotSubsetPosetOrderIso_symm_top_coe {p : ℕ} (P : Finset (Finset (Fin p))) :
    ((dotSubsetPosetOrderIso P).symm ⊤ : Finset (Fin (p + 1))) = univ := rfl

@[simp, grind =]
lemma dotSubsetPosetOrderIso_symm_coe_coe {p : ℕ} (P : Finset (Finset (Fin p))) (A : ↥P) :
    ((dotSubsetPosetOrderIso P).symm (A : WithTop ↥P) : Finset (Fin (p + 1))) =
      A.1.map Fin.castSuccEmb := rfl

end SubsetPosetConstructions

section SmallPosetEvaluations

/-- Exact evaluation for a singleton poset: $\mathrm{sat}^*(n, \mathbf{1}) = 0$ for every
$n \in \mathbb{N}$. -/
theorem posetSatStar_of_unique (n : ℕ) (P : Type*) [PartialOrder P] [Unique P] :
    posetSatStar n P = 0 := by
  have hemp : (∅ : Finset (Finset (Fin n))).IsInducedPosetSaturated P := by
    refine ⟨?_, fun S _ ↦ ?_⟩
    · rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
      exact ⟨fun φ ↦ notMem_empty (φ default).1 (φ default).2⟩
    · refine hasPosetPattern_iff_nonempty_orderEmbedding.mpr
        ⟨OrderEmbedding.ofMapLEIff (fun _ ↦ ⟨S, by simp⟩) fun x y ↦ ?_⟩
      exact iff_of_true le_rfl (Subsingleton.elim x y ▸ le_rfl)
  exact Nat.eq_zero_of_le_zero (posetSatStar_le_of_isInducedPosetSaturated hemp)

/-- Exact evaluation for the $2$-element chain `Fin 2`:
$\mathrm{sat}^*(n, \mathrm{Fin}\,2) = 1$ for every $n \in \mathbb{N}$. -/
theorem posetSatStar_fin_two (n : ℕ) : posetSatStar n (Fin 2) = 1 := by
  refine le_antisymm ?_ ?_
  · have hsat : ({∅} : Finset (Finset (Fin n))).IsInducedPosetSaturated (Fin 2) := by
      refine ⟨?_, fun S hS ↦ ?_⟩
      · rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
        exact ⟨fun φ ↦ by have hle := Fintype.card_le_of_injective φ φ.injective; simp at hle⟩
      · have hne : S ≠ ∅ := by simpa using hS
        have hsub : (∅ : Finset (Fin n)) ⊂ S := empty_ssubset.mpr (nonempty_iff_ne_empty.mpr hne)
        refine hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨OrderEmbedding.ofMapLEIff
          (fun i : Fin 2 ↦ if i = 0 then ⟨∅, by simp⟩ else ⟨S, by simp⟩) fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j
        · simp
        · exact iff_of_true hsub.subset (by decide)
        · exact iff_of_false (fun h ↦ hne (subset_empty.mp h)) (by decide)
        · simp
    simpa using posetSatStar_le_of_isInducedPosetSaturated hsat
  · have hmin := min_two_pow_card_pred_le_posetSatStar n (Fin 2)
    simpa [Nat.min_eq_right (Nat.one_le_pow n 2 (by decide))] using hmin

private def prefixSet {n : ℕ} (k : Fin (n + 1)) : Finset (Fin n) :=
  (univ : Finset (Fin k.val)).map (Fin.castLEEmb (Nat.lt_succ_iff.mp k.isLt))

private lemma mem_prefixSet_iff {n : ℕ} {k : Fin (n + 1)} {i : Fin n} :
    i ∈ prefixSet k ↔ i.val < k.val := by
  simp only [prefixSet, mem_map, mem_univ, Fin.castLEEmb_apply, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩⟩

private lemma card_prefixSet {n : ℕ} (k : Fin (n + 1)) : #(prefixSet k) = k.val := by
  simp [prefixSet]

private lemma prefixSet_mono {n : ℕ} {k₁ k₂ : Fin (n + 1)} (h : k₁ ≤ k₂) :
    prefixSet k₁ ⊆ prefixSet k₂ :=
  fun _ hi ↦ mem_prefixSet_iff.mpr (lt_of_lt_of_le (mem_prefixSet_iff.mp hi) h)

private def prefixChain (n : ℕ) : Finset (Finset (Fin n)) := univ.image prefixSet

private lemma card_prefixChain (n : ℕ) : #(prefixChain n) = n + 1 := by
  rw [prefixChain, card_image_of_injective _ fun k₁ k₂ h ↦
    Fin.ext (by simpa [card_prefixSet] using congrArg Finset.card h)]; simp

private lemma isChain_prefixChain (n : ℕ) :
    IsChain (· ≤ ·) (prefixChain n : Set (Finset (Fin n))) := by
  intro A hA B hB _
  simp only [mem_coe, prefixChain, mem_image, mem_univ, true_and] at hA hB
  obtain ⟨k₁, rfl⟩ := hA; obtain ⟨k₂, rfl⟩ := hB
  exact (le_total k₁ k₂).imp prefixSet_mono prefixSet_mono

private lemma isPosetPatternFree_antichainPoset_two_iff_isChain {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} :
    IsPosetPatternFree (PaperLib.Order.AntichainPoset (Fin 2)) ↥ℱ ↔
      IsChain (· ≤ ·) (ℱ : Set (Finset (Fin n))) := by
  rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]; constructor
  · intro ⟨hemp⟩ x hx y hy _; by_contra hinc; push Not at hinc
    exact hemp (OrderEmbedding.ofMapLEIff
      (fun a ↦ if a.toDiscrete = 0 then ⟨x, hx⟩ else ⟨y, hy⟩) fun ⟨i⟩ ⟨j⟩ ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [PaperLib.Order.AntichainPoset.ext_iff, hinc.1, hinc.2])
  · intro hchain; refine ⟨fun φ ↦ ?_⟩
    let a₀ : PaperLib.Order.AntichainPoset (Fin 2) := ⟨0⟩
    let a₁ : PaperLib.Order.AntichainPoset (Fin 2) := ⟨1⟩
    have hne : (φ a₀ : Finset (Fin n)) ≠ (φ a₁ : Finset (Fin n)) := fun h ↦
      (by decide : a₀ ≠ a₁) (φ.injective (Subtype.ext h))
    rcases hchain (φ a₀).2 (φ a₁).2 hne with hle | hle
    · exact (by decide : ¬ a₀ ≤ a₁) (φ.le_iff_le.mp hle)
    · exact (by decide : ¬ a₁ ≤ a₀) (φ.le_iff_le.mp hle)

private lemma exists_card_eq_of_maximal_chain {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hchain : IsChain (· ≤ ·) (ℱ : Set (Finset (Fin n))))
    (hmax : ∀ S : Finset (Fin n), S ∉ ℱ →
      ¬ IsChain (· ≤ ·) ((insert S ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) :
    ∀ k ≤ n, ∃ A ∈ ℱ, #A = k := by
  have mem_of_chain : ∀ S : Finset (Fin n),
      IsChain (· ≤ ·) ((insert S ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) → S ∈ ℱ :=
    fun S hc ↦ by_contra fun hS ↦ hmax S hS hc
  intro k hk; induction k with
  | zero =>
    refine ⟨∅, mem_of_chain ∅ fun A hA B hB _ ↦ ?_, card_empty⟩
    rw [coe_insert, Set.mem_insert_iff] at hA hB
    rcases hA with rfl | hA
    · exact Or.inl (empty_subset B)
    · rcases hB with rfl | hB <;> [exact Or.inr (empty_subset A); exact hchain.total hA hB]
  | succ m ih =>
    obtain ⟨A, hA, hcardA⟩ := ih (Nat.le_of_succ_le hk)
    let U : Finset (Finset (Fin n)) := ℱ.filter fun C ↦ A ⊂ C
    by_cases hU : U.Nonempty
    · obtain ⟨C, hCmem, hCmin⟩ := exists_min_image U Finset.card hU
      obtain ⟨hCℱ, hAC⟩ := mem_filter.mp hCmem
      have hcardC_gt : m < #C := hcardA ▸ card_lt_card hAC
      by_cases hCeq : #C = m + 1
      · exact ⟨C, hCℱ, hCeq⟩
      · have hdiff_pos : 0 < #(C \ A) := by
          rw [card_sdiff_of_subset hAC.subset, hcardA]; omega
        obtain ⟨x, hx⟩ := card_pos.mp hdiff_pos
        obtain ⟨hxC, hxA⟩ := mem_sdiff.mp hx
        let S : Finset (Fin n) := insert x A
        have hAS : A ⊂ S := ssubset_insert hxA
        have hSC : S ⊆ C := insert_subset hxC hAC.subset
        have hSℱ : S ∈ ℱ := mem_of_chain S fun X hX Y hY hXY ↦ by
          have hrel : ∀ B ∈ (ℱ : Set (Finset (Fin n))), S ⊆ B ∨ B ⊆ S := fun B hB ↦ by
            rcases hchain.total hA hB with hAB | hBA
            · rcases eq_or_ssubset_of_subset hAB with rfl | hss
              · exact Or.inr hAS.subset
              · have hCB_card : #C ≤ #B := hCmin B (mem_filter.mpr ⟨hB, hss⟩)
                rcases hchain.total hCℱ hB with hCB | hBC
                · exact Or.inl (hSC.trans hCB)
                · exact Or.inl (eq_of_subset_of_card_le hBC hCB_card ▸ hSC)
            · exact Or.inr (hBA.trans hAS.subset)
          rw [coe_insert, Set.mem_insert_iff] at hX hY
          rcases hX with rfl | hX <;> rcases hY with rfl | hY
          · exact (hXY rfl).elim
          · exact hrel Y hY
          · exact (hrel X hX).symm
          · exact hchain hX hY hXY
        exact ⟨S, hSℱ, by rw [card_insert_of_notMem hxA, hcardA]⟩
    · have hlt_univ : #A < #(univ : Finset (Fin n)) := by simpa [hcardA] using hk
      obtain ⟨x, -, hxA⟩ := exists_mem_notMem_of_card_lt_card hlt_univ
      let S : Finset (Fin n) := insert x A
      have hSℱ : S ∈ ℱ := mem_of_chain S fun X hX Y hY hXY ↦ by
        have hrel : ∀ B ∈ (ℱ : Set (Finset (Fin n))), B ⊆ S := fun B hB ↦ by
          rcases hchain.total hB hA with hBA | hAB
          · exact hBA.trans (subset_insert x A)
          · rcases eq_or_ssubset_of_subset hAB with rfl | hss
            · exact subset_insert x A
            · exact (hU ⟨B, mem_filter.mpr ⟨hB, hss⟩⟩).elim
        rw [coe_insert, Set.mem_insert_iff] at hX hY
        rcases hX with rfl | hX <;> rcases hY with rfl | hY
        · exact (hXY rfl).elim
        · exact Or.inr (hrel Y hY)
        · exact Or.inl (hrel X hX)
        · exact hchain hX hY hXY
      exact ⟨S, hSℱ, by rw [card_insert_of_notMem hxA, hcardA]⟩

private lemma isInducedPosetSaturated_antichainPoset_two_prefixChain (n : ℕ) :
    (prefixChain n).IsInducedPosetSaturated (PaperLib.Order.AntichainPoset (Fin 2)) := by
  rw [isInducedPosetSaturated_iff, isPosetPatternFree_antichainPoset_two_iff_isChain]
  refine ⟨isChain_prefixChain n, fun S hS ↦ ?_⟩
  by_contra hfree
  have hchain := isPosetPatternFree_antichainPoset_two_iff_isChain.mp hfree
  let k : Fin (n + 1) := ⟨#S, Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩
  have hk_mem : prefixSet k ∈ prefixChain n := mem_image_of_mem prefixSet (mem_univ k)
  have hne : S ≠ prefixSet k := fun h ↦ hS (h ▸ hk_mem)
  have hcard : #S = #(prefixSet k) := (card_prefixSet k).symm
  rcases hchain (mem_insert_self S _) (mem_insert_of_mem hk_mem) hne with hle | hle
  · exact hne (eq_of_subset_of_card_le hle hcard.ge)
  · exact hne (eq_of_subset_of_card_le hle hcard.le).symm

/-- Exact evaluation for the $2$-element antichain `PaperLib.Order.AntichainPoset (Fin 2)`:
$\mathrm{sat}^*(n, A_2) = n + 1$ for every $n \in \mathbb{N}$. -/
theorem posetSatStar_antichainPoset_two (n : ℕ) :
    posetSatStar n (PaperLib.Order.AntichainPoset (Fin 2)) = n + 1 := by
  refine le_antisymm ?_ (le_posetSatStar_iff.mpr fun ℱ hℱ ↦ ?_)
  · exact (posetSatStar_le_of_isInducedPosetSaturated
      (isInducedPosetSaturated_antichainPoset_two_prefixChain n)).trans_eq (card_prefixChain n)
  · have hchain : IsChain (· ≤ ·) (ℱ : Set (Finset (Fin n))) :=
      isPosetPatternFree_antichainPoset_two_iff_isChain.mp hℱ.isPosetPatternFree
    have hmax : ∀ S : Finset (Fin n), S ∉ ℱ →
        ¬ IsChain (· ≤ ·) ((insert S ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
      fun S hS hc ↦ (isPosetPatternFree_antichainPoset_two_iff_isChain.mpr hc)
        (hℱ.hasPosetPattern_insert hS)
    have hsurj : range (n + 1) ⊆ ℱ.image Finset.card := fun k hk ↦ by
      obtain ⟨A, hA, rfl⟩ :=
        exists_card_eq_of_maximal_chain hchain hmax k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      exact mem_image_of_mem Finset.card hA
    calc n + 1
        = #(range (n + 1)) := (card_range (n + 1)).symm
      _ ≤ #(ℱ.image Finset.card) := card_le_card hsurj
      _ ≤ #ℱ := card_image_le

/-- Upper bound for the $3$-element fork (fan) poset `Order.FanPoset 2`:
$\mathrm{sat}^*(n, F_2) \le n + 1$ for every $n \in \mathbb{N}$, witnessed by the prefix chain in
$\mathcal{P}([n])$. -/
theorem posetSatStar_fanPoset_two_le (n : ℕ) :
    posetSatStar n (Order.FanPoset 2) ≤ n + 1 := by
  have hsat : (prefixChain n).IsInducedPosetSaturated (Order.FanPoset 2) := by
    refine ⟨?_, fun S hS ↦ ?_⟩
    · rw [isPosetPatternFree_iff, Order.FanPoset.hasPosetPattern_iff]
      rintro ⟨_, A, hcard, hanti, -⟩
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #A)
      have huv_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      rcases isChain_prefixChain n u.2 v.2 huv_val with hle | hle
      · exact hanti hu hv huv hle
      · exact hanti hv hu huv.symm hle
    · let k : Fin (n + 1) := ⟨#S, Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩
      have hk_mem : prefixSet k ∈ prefixChain n := mem_image_of_mem prefixSet (mem_univ k)
      have hne : S ≠ prefixSet k := fun h ↦ hS (h ▸ hk_mem)
      have hcard : #S = #(prefixSet k) := (card_prefixSet k).symm
      have htop_eq : prefixSet (Fin.last n) = univ :=
        eq_univ_of_card _ (by simp [card_prefixSet])
      have huniv_mem : (univ : Finset (Fin n)) ∈ prefixChain n :=
        htop_eq ▸ mem_image_of_mem prefixSet (mem_univ (Fin.last n))
      have hn_lt : #S < n := by
        refine lt_of_le_of_ne (by simpa using card_le_univ S) fun heq ↦ hS ?_
        have hSuniv : S = univ := eq_univ_of_card S (by simpa using heq)
        exact hSuniv ▸ huniv_mem
      let sSub : ↥(insert S (prefixChain n)) := ⟨S, mem_insert_self S _⟩
      let pSub : ↥(insert S (prefixChain n)) := ⟨prefixSet k, mem_insert_of_mem hk_mem⟩
      let tSub : ↥(insert S (prefixChain n)) := ⟨univ, mem_insert_of_mem huniv_mem⟩
      have hsp_ne : sSub ≠ pSub := fun h ↦ hne (congrArg Subtype.val h)
      rw [Order.FanPoset.hasPosetPattern_iff]
      refine ⟨tSub, {sSub, pSub}, card_pair hsp_ne, ?_, ?_⟩
      · intro u hu v hv huv hle
        simp only [mem_coe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hne (eq_of_subset_of_card_le hle hcard.ge)
        · exact hne (eq_of_subset_of_card_le hle hcard.le).symm
        · exact huv rfl
      · intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · rw [← Subtype.coe_lt_coe]
          exact ssubset_iff_subset_ne.mpr ⟨subset_univ S, fun h ↦ by
            have h' : S = univ := h
            have hc : #S = n := by rw [h']; simp
            exact hn_lt.ne hc⟩
        · rw [← Subtype.coe_lt_coe]
          exact ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h ↦ by
            have h' : prefixSet k = univ := h
            have hc : #S = n := by rw [hcard, h']; simp
            exact hn_lt.ne hc⟩
  exact (posetSatStar_le_of_isInducedPosetSaturated hsat).trans_eq (card_prefixChain n)

end SmallPosetEvaluations

/-! ### 5. Canonical Open Conjectures and Unconditional Relations -/

section OpenConjectures

/-- Per-poset Keszegh–Lemons–Martin–Pálvölgyi–Patkós linear dichotomy property (Keszegh, Lemons,
Martin, Pálvölgyi, and Patkós, *J. Combin. Theory Ser. A* **184** (2021), 105497): for a poset $P$,
either $\mathrm{sat}^*(n, P)$ is uniformly bounded in $n$ or $\mathrm{sat}^*(n, P) \ge n + 1$ for
all $n \in \mathbb{N}$. -/
def PosetLinearDichotomyConjectureFor (P : Type*) [PartialOrder P] : Prop :=
  (∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K) ∨ ∀ n : ℕ, n + 1 ≤ posetSatStar n P

/-- Definitional unfolding of `Finset.PosetLinearDichotomyConjectureFor`. -/
theorem posetLinearDichotomyConjectureFor_def (P : Type*) [PartialOrder P] :
    PosetLinearDichotomyConjectureFor P =
      ((∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K) ∨ ∀ n : ℕ, n + 1 ≤ posetSatStar n P) := rfl

@[simp, grind =]
lemma posetLinearDichotomyConjectureFor_iff (P : Type*) [PartialOrder P] :
    PosetLinearDichotomyConjectureFor P ↔
      (∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K) ∨ ∀ n : ℕ, n + 1 ≤ posetSatStar n P := Iff.rfl

/-- Global Keszegh–Lemons–Martin–Pálvölgyi–Patkós linear dichotomy conjecture (Keszegh, Lemons,
Martin, Pálvölgyi, and Patkós, *J. Combin. Theory Ser. A* **184** (2021), 105497): every finite
nonempty poset satisfies `Finset.PosetLinearDichotomyConjectureFor`. -/
def PosetLinearDichotomyConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P], PosetLinearDichotomyConjectureFor P

/-- Definitional unfolding of `Finset.PosetLinearDichotomyConjecture`. -/
theorem posetLinearDichotomyConjecture_def :
    PosetLinearDichotomyConjecture =
      ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P],
        PosetLinearDichotomyConjectureFor P := rfl

@[simp, grind =]
lemma posetLinearDichotomyConjecture_iff :
    PosetLinearDichotomyConjecture ↔
      ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P],
        PosetLinearDichotomyConjectureFor P := Iff.rfl

/-- Ivan's diamond induced saturation conjecture (M.-R. Ivan, *Contemporary Mathematics* **3**
(2022), 81–87): $\mathrm{sat}^*(n, \Diamond) = \Theta(\sqrt{n})$ as $n \to \infty$ for
`Order.DiamondPoset 2`. -/
def DiamondInducedSaturationConjecture : Prop :=
  (fun n : ℕ ↦ (posetSatStar n (Order.DiamondPoset 2) : ℝ)) =Θ[Filter.atTop]
    (fun n : ℕ ↦ Real.sqrt (n : ℝ))

/-- Definitional unfolding of `Finset.DiamondInducedSaturationConjecture`. -/
theorem diamondInducedSaturationConjecture_def :
    DiamondInducedSaturationConjecture =
      ((fun n : ℕ ↦ (posetSatStar n (Order.DiamondPoset 2) : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ))) := rfl

@[simp, grind =]
lemma diamondInducedSaturationConjecture_iff :
    DiamondInducedSaturationConjecture ↔
      (fun n : ℕ ↦ (posetSatStar n (Order.DiamondPoset 2) : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := Iff.rfl

/-- Per-poset Keszegh–Lemons–Martin–Pálvölgyi–Patkós top-extension boundedness property (Keszegh,
Lemons, Martin, Pálvölgyi, and Patkós, *J. Combin. Theory Ser. A* **184** (2021), 105497): for a
poset $P$, $\mathrm{sat}^*(n, P)$ is uniformly bounded in $n$ if and only if
$\mathrm{sat}^*(n, P^\top)$ is uniformly bounded in $n$. -/
def PosetTopExtensionBoundedConjectureFor (P : Type*) [PartialOrder P] : Prop :=
  (∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K) ↔
    (∃ K : ℕ, ∀ n : ℕ, posetSatStar n (WithTop P) ≤ K)

/-- Definitional unfolding of `Finset.PosetTopExtensionBoundedConjectureFor`. -/
theorem posetTopExtensionBoundedConjectureFor_def (P : Type*) [PartialOrder P] :
    PosetTopExtensionBoundedConjectureFor P =
      ((∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K) ↔
        (∃ K : ℕ, ∀ n : ℕ, posetSatStar n (WithTop P) ≤ K)) := rfl

@[simp, grind =]
lemma posetTopExtensionBoundedConjectureFor_iff (P : Type*) [PartialOrder P] :
    PosetTopExtensionBoundedConjectureFor P ↔
      ((∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K) ↔
        (∃ K : ℕ, ∀ n : ℕ, posetSatStar n (WithTop P) ≤ K)) := Iff.rfl

/-- Global Keszegh–Lemons–Martin–Pálvölgyi–Patkós top-extension boundedness conjecture (Keszegh,
Lemons, Martin, Pálvölgyi, and Patkós, *J. Combin. Theory Ser. A* **184** (2021), 105497): every
finite nonempty poset satisfies `Finset.PosetTopExtensionBoundedConjectureFor`. -/
def PosetTopExtensionBoundedConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P], PosetTopExtensionBoundedConjectureFor P

/-- Definitional unfolding of `Finset.PosetTopExtensionBoundedConjecture`. -/
theorem posetTopExtensionBoundedConjecture_def :
    PosetTopExtensionBoundedConjecture =
      ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P],
        PosetTopExtensionBoundedConjectureFor P := rfl

@[simp, grind =]
lemma posetTopExtensionBoundedConjecture_iff :
    PosetTopExtensionBoundedConjecture ↔
      ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P],
        PosetTopExtensionBoundedConjectureFor P := Iff.rfl

private def withTopOrderIso {P₁ : Type u} {P₂ : Type v} [Preorder P₁] [Preorder P₂]
    (e : P₁ ≃o P₂) : WithTop P₁ ≃o WithTop P₂ where
  toFun | ⊤ => ⊤ | (a : P₁) => ↑(e a)
  invFun | ⊤ => ⊤ | (b : P₂) => ↑(e.symm b)
  left_inv x := by cases x with | top => rfl | coe a => simp
  right_inv y := by cases y with | top => rfl | coe b => simp
  map_rel_iff' {x y} := by
    cases x with
    | top => cases y with | top => simp | coe b => simp
    | coe a => cases y with | top => simp | coe b => simp [e.le_iff_le]

/-- Order-isomorphism invariance of `Finset.PosetLinearDichotomyConjectureFor`. -/
theorem posetLinearDichotomyConjectureFor_congr {P₁ : Type u} {P₂ : Type v}
    [PartialOrder P₁] [PartialOrder P₂] (e : P₁ ≃o P₂) :
    PosetLinearDichotomyConjectureFor P₁ ↔ PosetLinearDichotomyConjectureFor P₂ := by
  simp only [posetLinearDichotomyConjectureFor_iff, posetSatStar_congr _ e]

/-- Order-isomorphism invariance of `Finset.PosetTopExtensionBoundedConjectureFor`. -/
theorem posetTopExtensionBoundedConjectureFor_congr {P₁ : Type u} {P₂ : Type v}
    [PartialOrder P₁] [PartialOrder P₂] (e : P₁ ≃o P₂) :
    PosetTopExtensionBoundedConjectureFor P₁ ↔ PosetTopExtensionBoundedConjectureFor P₂ := by
  simp only [posetTopExtensionBoundedConjectureFor_iff, posetSatStar_congr _ e,
    posetSatStar_congr _ (withTopOrderIso e)]

/-- Universe-polymorphic transfer for `Finset.PosetLinearDichotomyConjecture` to any finite
nonempty poset `P : Type u`. -/
theorem PosetLinearDichotomyConjecture.for_poset (h : PosetLinearDichotomyConjecture)
    (P : Type u) [PartialOrder P] [Finite P] [Nonempty P] :
    PosetLinearDichotomyConjectureFor P := by
  let _ : Fintype P := Fintype.ofFinite P
  let x₀ : P := Classical.arbitrary P
  have : Nonempty ↥(Order.principalDownsetPoset P) :=
    ⟨Order.principalDownsetPosetIso P x₀⟩
  exact (posetLinearDichotomyConjectureFor_congr (Order.principalDownsetPosetIso P)).mpr
    (h ↥(Order.principalDownsetPoset P))

/-- Universe-polymorphic transfer for `Finset.PosetTopExtensionBoundedConjecture` to any finite
nonempty poset `P : Type u`. -/
theorem PosetTopExtensionBoundedConjecture.for_poset (h : PosetTopExtensionBoundedConjecture)
    (P : Type u) [PartialOrder P] [Finite P] [Nonempty P] :
    PosetTopExtensionBoundedConjectureFor P := by
  let _ : Fintype P := Fintype.ofFinite P
  let x₀ : P := Classical.arbitrary P
  have : Nonempty ↥(Order.principalDownsetPoset P) :=
    ⟨Order.principalDownsetPosetIso P x₀⟩
  exact (posetTopExtensionBoundedConjectureFor_congr (Order.principalDownsetPosetIso P)).mpr
    (h ↥(Order.principalDownsetPoset P))

/-- Subset-poset equivalence for `Finset.PosetLinearDichotomyConjecture`: quantifying over all
finite nonempty posets is equivalent to quantifying over all nonempty subset posets
$P \subseteq \mathcal{P}([p])$. -/
theorem posetLinearDichotomyConjecture_iff_subsetPoset :
    PosetLinearDichotomyConjecture ↔
      ∀ (p : ℕ) (P : Finset (Finset (Fin p))), P.Nonempty →
        (∃ K : ℕ, ∀ n : ℕ, posetSatStar n ↥P ≤ K) ∨ ∀ n : ℕ, n + 1 ≤ posetSatStar n ↥P := by
  constructor
  · intro h p P hP
    have : Nonempty ↥P := hP.coe_sort
    exact h ↥P
  · intro h Q _ _ _
    let x₀ : Q := Classical.arbitrary Q
    have hPne : (Order.principalDownsetPoset Q).Nonempty :=
      ⟨Order.principalDownsetEmbedding Q x₀,
        Order.mem_principalDownsetPoset_iff.mpr ⟨x₀, rfl⟩⟩
    have : Nonempty ↥(Order.principalDownsetPoset Q) := hPne.coe_sort
    exact (posetLinearDichotomyConjectureFor_congr (Order.principalDownsetPosetIso Q)).mpr
      (h (Fintype.card Q) (Order.principalDownsetPoset Q) hPne)

/-- Concrete $\dot{P}$ subset-poset equivalence for `Finset.PosetTopExtensionBoundedConjecture`. -/
theorem posetTopExtensionBoundedConjecture_iff_dotSubsetPoset :
    PosetTopExtensionBoundedConjecture ↔
      ∀ (p : ℕ) (P : Finset (Finset (Fin p))), P.Nonempty →
        ((∃ K : ℕ, ∀ n : ℕ, posetSatStar n ↥P ≤ K) ↔
          (∃ K : ℕ, ∀ n : ℕ, posetSatStar n ↥(dotSubsetPoset P) ≤ K)) := by
  constructor
  · intro h p P hP
    have : Nonempty ↥P := hP.coe_sort
    simpa only [posetTopExtensionBoundedConjectureFor_iff,
      posetSatStar_congr _ (dotSubsetPosetOrderIso P)] using h ↥P
  · intro h Q _ _ _
    let x₀ : Q := Classical.arbitrary Q
    let P := Order.principalDownsetPoset Q
    have hPne : P.Nonempty :=
      ⟨Order.principalDownsetEmbedding Q x₀,
        Order.mem_principalDownsetPoset_iff.mpr ⟨x₀, rfl⟩⟩
    have : Nonempty ↥P := hPne.coe_sort
    have hdot := h (Fintype.card Q) P hPne
    rw [posetTopExtensionBoundedConjectureFor_congr (Order.principalDownsetPosetIso Q),
      posetTopExtensionBoundedConjectureFor_iff]
    simpa only [posetSatStar_congr _ (dotSubsetPosetOrderIso P)] using hdot

/-- Equivalence of `Finset.DiamondInducedSaturationConjecture` with $\Theta(\sqrt{n})$ growth of
$\mathrm{sat}^*(n, \mathrm{Finset}\,(\mathrm{Fin}\,2))$. -/
theorem diamondInducedSaturationConjecture_iff_finsetFinTwo :
    DiamondInducedSaturationConjecture ↔
      (fun n : ℕ ↦ (posetSatStar n (Finset (Fin 2)) : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  simp only [diamondInducedSaturationConjecture_iff,
    posetSatStar_congr _ Order.DiamondPoset.orderIsoFinsetFinTwo]

/-- Asymptotic $O(1)$ characterization for $\mathrm{sat}^*(n, P)$:
$(\mathrm{sat}^*(n, P) : \mathbb{R}) = O(1)$ as $n \to \infty$ if and only if there exists
$K \in \mathbb{N}$ such that $\mathrm{sat}^*(n, P) \le K$ for all $n \in \mathbb{N}$. -/
theorem isBigO_const_one_posetSatStar_iff (P : Type*) [Preorder P] :
    (fun n : ℕ ↦ (posetSatStar n P : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ K : ℕ, ∀ n : ℕ, posetSatStar n P ≤ K := by
  constructor
  · intro hO
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    let K : ℕ := max (Nat.ceil c) ((range N).sup fun m ↦ posetSatStar m P)
    refine ⟨K, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hle := hN n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hle
      have hceil : posetSatStar n P ≤ Nat.ceil c := by exact_mod_cast hle.trans (Nat.le_ceil c)
      exact hceil.trans (le_max_left _ _)
    · have hmem : n ∈ range N := mem_range.mpr (Nat.lt_of_not_ge hn)
      exact (le_sup (f := fun m ↦ posetSatStar m P) hmem).trans (le_max_right _ _)
  · rintro ⟨K, hK⟩
    refine Asymptotics.isBigO_iff.mpr ⟨(K : ℝ), Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
    exact Nat.cast_le.mpr (hK n)

/-- Mutual incompatibility of the Keszegh–Lemons–Martin–Pálvölgyi–Patkós linear dichotomy
conjecture and Ivan's diamond induced saturation conjecture. -/
theorem not_and_posetLinearDichotomy_diamondInducedSaturation :
    ¬ (PosetLinearDichotomyConjecture ∧ DiamondInducedSaturationConjecture) := by
  rintro ⟨hDich, hDiam⟩
  have : Nonempty (Order.DiamondPoset 2) := ⟨.bot⟩
  rcases hDich (Order.DiamondPoset 2) with ⟨K, hK⟩ | hlin
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hDiam.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let m : ℕ := max N (Nat.ceil (max C 0 * (K : ℝ)) + 1)
    have hm_pos : 1 ≤ m := le_trans (Nat.succ_pos _) (le_max_right _ _)
    have hNm : N ≤ m * m :=
      (le_max_left _ _).trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero (by omega)))
    have hbound := hN (m * m) hNm
    have hsqrt : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      hsqrt] at hbound
    have hfK : (posetSatStar (m * m) (Order.DiamondPoset 2) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (hK (m * m))
    have hCK : C * (posetSatStar (m * m) (Order.DiamondPoset 2) : ℝ) ≤ max C 0 * (K : ℝ) :=
      calc C * (posetSatStar (m * m) (Order.DiamondPoset 2) : ℝ)
          ≤ max C 0 * (posetSatStar (m * m) (Order.DiamondPoset 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)
        _ ≤ max C 0 * (K : ℝ) := mul_le_mul_of_nonneg_left hfK (le_max_right C 0)
    have h1 : max C 0 * (K : ℝ) ≤ (Nat.ceil (max C 0 * (K : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (max C 0 * (K : ℝ)) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hDiam.1
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let m : ℕ := max N (Nat.ceil (max C 0) + 1)
    have hm_pos : 1 ≤ m := le_trans (Nat.succ_pos _) (le_max_right _ _)
    have hNm : N ≤ m * m :=
      (le_max_left _ _).trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero (by omega)))
    have hbound := hN (m * m) hNm
    have hsqrt : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hsqrt] at hbound
    have hlow : ((m * m + 1 : ℕ) : ℝ) ≤ (posetSatStar (m * m) (Order.DiamondPoset 2) : ℝ) :=
      Nat.cast_le.mpr (hlin (m * m))
    have hlt_m : max C 0 < (m : ℝ) := by
      have h1 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      push_cast at h2; linarith
    have hCm : C * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
      calc C * (m : ℝ)
          ≤ max C 0 * (m : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hlt_m.le (Nat.cast_nonneg m)
    push_cast at hlow; linarith

/-- Unconditional verification of `Finset.PosetLinearDichotomyConjectureFor` for every singleton
poset ($K = 0$). -/
theorem posetLinearDichotomyConjectureFor_of_unique (P : Type*) [PartialOrder P] [Unique P] :
    PosetLinearDichotomyConjectureFor P :=
  Or.inl ⟨0, fun n ↦ (posetSatStar_of_unique n P).le⟩

/-- Unconditional verification of `Finset.PosetLinearDichotomyConjectureFor` for the $2$-element
chain `Fin 2` ($K = 1$). -/
theorem posetLinearDichotomyConjectureFor_fin_two :
    PosetLinearDichotomyConjectureFor (Fin 2) :=
  Or.inl ⟨1, fun n ↦ (posetSatStar_fin_two n).le⟩

/-- Unconditional verification of `Finset.PosetLinearDichotomyConjectureFor` for the $2$-element
antichain `PaperLib.Order.AntichainPoset (Fin 2)` (via the linear lower-bound branch
$\ge n + 1$). -/
theorem posetLinearDichotomyConjectureFor_antichainPoset_two :
    PosetLinearDichotomyConjectureFor (PaperLib.Order.AntichainPoset (Fin 2)) :=
  Or.inr fun n ↦ (posetSatStar_antichainPoset_two n).ge

/-- Unconditional verification of `Finset.PosetTopExtensionBoundedConjectureFor` for every
singleton poset, since $\mathbf{1}^\top \simeq_o \mathrm{Fin}\,2$. -/
theorem posetTopExtensionBoundedConjectureFor_of_unique (P : Type*) [PartialOrder P] [Unique P] :
    PosetTopExtensionBoundedConjectureFor P := by
  let e : WithTop P ≃o Fin 2 :=
    { toFun := fun | ⊤ => 1 | (_ : P) => 0
      invFun := fun i ↦ if i = 0 then (default : P) else ⊤
      left_inv := fun x ↦ by
        cases x with | top => rfl | coe a => simp [Subsingleton.elim (default : P) a]
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        cases x with
        | top =>
          cases y with
          | top => simp
          | coe _ => exact iff_of_false (by decide : ¬ (1 : Fin 2) ≤ 0) (by simp)
        | coe a =>
          cases y with
          | top => exact iff_of_true (by decide : (0 : Fin 2) ≤ 1) le_top
          | coe b =>
            exact iff_of_true le_rfl (WithTop.coe_le_coe.mpr (Subsingleton.elim a b ▸ le_rfl)) }
  rw [posetTopExtensionBoundedConjectureFor_iff]
  exact iff_of_true ⟨0, fun n ↦ (posetSatStar_of_unique n P).le⟩
    ⟨1, fun n ↦ by rw [posetSatStar_congr n e, posetSatStar_fin_two]⟩

end OpenConjectures

end Finset
