module

public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
import PaperLib.GroupTheory.Torsion.PrimaryDecomposition

/-!
# Coset Helly Dimension of Groups and Exact Rank Formula for Finite Abelian Groups

This module develops left cosets as subsets (`Group.IsCoset`, `AddGroup.IsCoset`), the $d$-Helly
property for finite families of cosets (`Group.HasCosetHellyBound`, `AddGroup.HasCosetHellyBound`),
the coset Helly dimension $\kappa(G)$ (`Group.cosetHellyDim`, `AddGroup.cosetHellyDim`), functorial
monotonicity along subgroups and surjective homomorphisms, the coprime direct-product maximum law,
and the Domokos--Szabó theorem $\kappa(G) = 1 + \mathrm{rk}(G)$ for every finite abelian group $G$.

## Main declarations

- `Group.IsCoset`, `AddGroup.IsCoset`: left cosets $g H = \{x \in G \mid g^{-1} x \in H\}$ and
  $x + H = \{y \in G \mid -x + y \in H\}$, `Pointwise` characterization, nonempty intersection
  closure, and homomorphism image/preimage functoriality.
- `Group.HasCosetHellyBound`, `AddGroup.HasCosetHellyBound`: $d$-Helly property for cosets, with
  `Fintype` and contrapositive characterizations (`hasCosetHellyBound_iff_fintype`,
  `hasCosetHellyBound_iff_nonempty_iInter`).
- `Group.cosetHellyDim`, `AddGroup.cosetHellyDim`: coset Helly dimension $\kappa(G)$, guarded
  `sInf` API, isomorphism invariance, subgroup and surjective-quotient monotonicity, and coprime
  product maximum law (`cosetHellyDim_prod_of_coprime`).
- `AddCommGroup.hasCosetHellyBound_one_add_rank`, `AddCommGroup.cosetHellyDim_eq_one_add_rank`,
  `CommGroup.hasCosetHellyBound_one_add_rank`, `CommGroup.cosetHellyDim_eq_one_add_rank`: exact
  formula $\kappa(G) = 1 + \mathrm{rk}(G)$ for finite abelian groups.
- `AddCommGroup.cosetHellyDim_le_two_iff_isAddCyclic`,
  `CommGroup.cosetHellyDim_le_two_iff_isCyclic`, `AddCommGroup.cosetHellyDim_zmod_six`,
  `AddCommGroup.cosetHellyDim_zmod_two_prod_zmod_six`: cyclic criterion and concrete evaluations.
-/

public section

open scoped Pointwise

/-! ### 1. Left cosets, intersections, and functorial transport -/

namespace Group

section IsCoset

variable {G Q : Type*} [Group G] [Group Q]

/-- A subset $C \subseteq G$ is a left coset in $G$ if $C = \{x \in G \mid g^{-1} x \in H\}$ for
some $g \in G$ and $H \le G$. -/
@[to_additive /-- A subset $C \subseteq G$ is an additive left coset if
$C = \{y \in G \mid -x + y \in H\}$ for some $x \in G$ and $H \le G$. -/]
def IsCoset (C : Set G) : Prop := ∃ (g : G) (H : Subgroup G), C = {x : G | g⁻¹ * x ∈ H}

/-- Definitional unfolding of `Group.IsCoset`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsCoset`. -/]
theorem isCoset_def (C : Set G) :
    IsCoset C = ∃ (g : G) (H : Subgroup G), C = {x : G | g⁻¹ * x ∈ H} := by rfl

/-- Existential characterization of `Group.IsCoset`. -/
@[to_additive /-- Existential characterization of `AddGroup.IsCoset`. -/]
theorem isCoset_iff {C : Set G} :
    IsCoset C ↔ ∃ (g : G) (H : Subgroup G), C = {x : G | g⁻¹ * x ∈ H} := by rw [isCoset_def]

@[to_additive]
private lemma coset_eq_of_mem {g z : G} {H : Subgroup G} (hz : g⁻¹ * z ∈ H) :
    {x : G | g⁻¹ * x ∈ H} = {x : G | z⁻¹ * x ∈ H} := by
  ext x; change g⁻¹ * x ∈ H ↔ z⁻¹ * x ∈ H
  rw [(by group : g⁻¹ * x = (g⁻¹ * z) * (z⁻¹ * x)), H.mul_mem_cancel_left hz]

/-- Characterization of `Group.IsCoset` via pointwise left cosets `g • (H : Set G)`. -/
@[to_additive /-- Characterization of `AddGroup.IsCoset` via `x +ᵥ (H : Set G)`. -/]
theorem isCoset_iff_exists_smul {C : Set G} :
    IsCoset C ↔ ∃ (g : G) (H : Subgroup G), C = g • (H : Set G) := by
  rw [isCoset_iff]
  refine ⟨fun ⟨g, H, hC⟩ ↦ ⟨g, H, ?_⟩, fun ⟨g, H, hC⟩ ↦ ⟨g, H, ?_⟩⟩ <;>
    { subst hC; ext x; simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] }

/-- Every pointwise left coset `g • (H : Set G)` satisfies `Group.IsCoset`. -/
@[to_additive (attr := simp) /-- Every `x +ᵥ (H : Set G)` satisfies `AddGroup.IsCoset`. -/]
theorem isCoset_smul (g : G) (H : Subgroup G) : IsCoset (g • (H : Set G)) :=
  isCoset_iff_exists_smul.mpr ⟨g, H, rfl⟩

/-- Every subgroup `(H : Set G)` is a left coset in $G$. -/
@[to_additive (attr := simp) /-- Every additive subgroup `(H : Set G)` is a left coset in $G$. -/]
theorem isCoset_coe (H : Subgroup G) : IsCoset (H : Set G) :=
  isCoset_iff.mpr ⟨1, H, by ext x; simp⟩

/-- The whole group `Set.univ` is a left coset. -/
@[to_additive (attr := simp) /-- The whole additive group `Set.univ` is a left coset. -/]
theorem isCoset_univ : IsCoset (Set.univ : Set G) := isCoset_iff.mpr ⟨1, ⊤, by ext x; simp⟩

/-- Every singleton `{g}` is a left coset (of `⊥`). -/
@[to_additive (attr := simp) /-- Every singleton `{x}` is an additive left coset (of `⊥`). -/]
theorem isCoset_singleton (g : G) : IsCoset ({g} : Set G) :=
  isCoset_iff.mpr ⟨g, ⊥, by ext x; simp [inv_mul_eq_one, eq_comm]⟩

/-- Every left coset is nonempty. -/
@[to_additive /-- Every additive left coset is nonempty. -/]
theorem IsCoset.nonempty {C : Set G} (hC : IsCoset C) : C.Nonempty := by
  rcases isCoset_iff.mp hC with ⟨g, H, rfl⟩; exact ⟨g, by simp [H.one_mem]⟩

/-- The empty set is never a left coset. -/
@[to_additive (attr := simp) /-- The empty set is never an additive left coset. -/]
theorem not_isCoset_empty : ¬ IsCoset (∅ : Set G) := fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Left translation preserves `Group.IsCoset`. -/
@[to_additive /-- Left translation preserves `AddGroup.IsCoset`. -/]
theorem IsCoset.smul {C : Set G} (hC : IsCoset C) (a : G) : IsCoset (a • C) := by
  rcases isCoset_iff_exists_smul.mp hC with ⟨g, H, rfl⟩
  rw [smul_smul]; exact isCoset_smul (a * g) H

/-- Any nonempty binary intersection of left cosets is a left coset. -/
@[to_additive /-- Any nonempty binary intersection of additive left cosets is a left coset. -/]
theorem IsCoset.inter_of_nonempty {C₁ C₂ : Set G} (h₁ : IsCoset C₁) (h₂ : IsCoset C₂)
    (hne : (C₁ ∩ C₂).Nonempty) : IsCoset (C₁ ∩ C₂) := by
  rcases hne with ⟨z, hz₁, hz₂⟩
  rcases isCoset_iff.mp h₁ with ⟨_, H₁, rfl⟩; rcases isCoset_iff.mp h₂ with ⟨_, H₂, rfl⟩
  rw [coset_eq_of_mem hz₁, coset_eq_of_mem hz₂]; exact isCoset_iff.mpr ⟨z, H₁ ⊓ H₂, rfl⟩

/-- Any nonempty finite intersection of left cosets is a left coset. -/
@[to_additive /-- Any nonempty finite intersection of additive left cosets is a left coset. -/]
theorem IsCoset.biInter_of_nonempty {ι : Type*} (s : Finset ι) {C : ι → Set G}
    (hC : ∀ i ∈ s, IsCoset (C i)) (hne : (⋂ i ∈ s, C i).Nonempty) : IsCoset (⋂ i ∈ s, C i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hins : (⋂ i ∈ Finset.cons a t hat, C i) = C a ∩ ⋂ i ∈ t, C i := by ext x; simp
    rw [hins] at hne ⊢; simp only [Finset.mem_cons, forall_eq_or_imp] at hC
    exact (hC.1).inter_of_nonempty (ih hC.2 (hne.mono Set.inter_subset_right)) hne

/-- Pushing forward a left coset along any group homomorphism yields a left coset. -/
@[to_additive /-- Pushing forward an additive left coset along any homomorphism yields a coset. -/]
theorem IsCoset.image_hom (f : G →* Q) {C : Set G} (hC : IsCoset C) : IsCoset (f '' C) := by
  rcases isCoset_iff.mp hC with ⟨g, H, rfl⟩; refine isCoset_iff.mpr ⟨f g, H.map f, ?_⟩
  ext q; simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨g⁻¹ * x, hx, by rw [← hfx, map_mul, map_inv]⟩,
    fun ⟨h, hh, hfh⟩ ↦ ⟨g * h, by simpa using hh, by rw [map_mul, hfh, mul_inv_cancel_left]⟩⟩

/-- Pulling back a left coset along a homomorphism yields a coset when the preimage is nonempty. -/
@[to_additive /-- Pulling back an additive left coset yields a coset when nonempty. -/]
theorem IsCoset.preimage_hom (f : G →* Q) {C : Set Q} (hC : IsCoset C)
    (hne : (f ⁻¹' C).Nonempty) : IsCoset (f ⁻¹' C) := by
  rcases hne with ⟨x₀, hx₀⟩; rcases isCoset_iff.mp hC with ⟨_, K, rfl⟩; rw [coset_eq_of_mem hx₀]
  exact isCoset_iff.mpr ⟨x₀, K.comap f, by ext x; simp [Subgroup.mem_comap, map_mul, map_inv]⟩

/-- Pulling back a left coset along a surjective group homomorphism yields a left coset. -/
@[to_additive /-- Pulling back an additive left coset along a surjective homomorphism. -/]
theorem IsCoset.preimage_of_surjective {f : G →* Q} (hf : Function.Surjective f) {C : Set Q}
    (hC : IsCoset C) : IsCoset (f ⁻¹' C) := by
  obtain ⟨q, hq⟩ := hC.nonempty; obtain ⟨x₀, rfl⟩ := hf q; exact hC.preimage_hom f ⟨x₀, hq⟩

/-- Along a surjective `f : G →* Q`, `C ⊆ Q` is a left coset iff `f ⁻¹' C` is a left coset. -/
@[to_additive /-- Along a surjective `f : G →+ Q`, `C ⊆ Q` is a left coset iff `f ⁻¹' C` is. -/]
theorem isCoset_preimage_iff_of_surjective {f : G →* Q} (hf : Function.Surjective f)
    {C : Set Q} : IsCoset (f ⁻¹' C) ↔ IsCoset C :=
  ⟨fun h ↦ hf.image_preimage C ▸ h.image_hom f, IsCoset.preimage_of_surjective hf⟩

/-- The Cartesian product of two left cosets is a left coset in the product group. -/
@[to_additive /-- The Cartesian product of two additive left cosets is a left coset. -/]
theorem IsCoset.prod {A B : Type*} [Group A] [Group B] {C₁ : Set A} {C₂ : Set B}
    (h₁ : IsCoset C₁) (h₂ : IsCoset C₂) : IsCoset (C₁ ×ˢ C₂) := by
  rcases isCoset_iff.mp h₁ with ⟨a, H₁, rfl⟩; rcases isCoset_iff.mp h₂ with ⟨b, H₂, rfl⟩
  exact isCoset_iff.mpr ⟨(a, b), H₁.prod H₂, by ext ⟨x, y⟩; simp [Subgroup.mem_prod]⟩

end IsCoset

/-! ### 2. Coset Helly bounds and coset Helly dimension -/

section HellyBound

/-- A group $G$ satisfies the *$d$-Helly property for cosets* (`Group.HasCosetHellyBound G d`) if
$d \ge 1$ and every finite family of left cosets in $G$ with empty intersection admits a
$\le d$-element subfamily with empty intersection. -/
@[to_additive /-- An additive group $G$ satisfies the *$d$-Helly property for cosets* if $d \ge 1$
and every finite coset family with empty intersection admits a $\le d$-element empty subfamily. -/]
def HasCosetHellyBound (G : Type*) [Group G] (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ (n : ℕ) (C : Fin n → Set G), (∀ i, IsCoset (C i)) →
    (⋂ i, C i) = ∅ → ∃ s : Finset (Fin n), s.card ≤ d ∧ (⋂ i ∈ s, C i) = ∅

/-- Definitional unfolding of `Group.HasCosetHellyBound`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.HasCosetHellyBound`. -/]
theorem hasCosetHellyBound_def (G : Type*) [Group G] (d : ℕ) :
    HasCosetHellyBound G d = (1 ≤ d ∧ ∀ (n : ℕ) (C : Fin n → Set G), (∀ i, IsCoset (C i)) →
      (⋂ i, C i) = ∅ → ∃ s : Finset (Fin n), s.card ≤ d ∧ (⋂ i ∈ s, C i) = ∅) := by rfl

/-- Logical characterization of `Group.HasCosetHellyBound`. -/
@[to_additive /-- Logical characterization of `AddGroup.HasCosetHellyBound`. -/]
theorem hasCosetHellyBound_iff {G : Type*} [Group G] {d : ℕ} :
    HasCosetHellyBound G d ↔ 1 ≤ d ∧ ∀ (n : ℕ) (C : Fin n → Set G), (∀ i, IsCoset (C i)) →
      (⋂ i, C i) = ∅ → ∃ s : Finset (Fin n), s.card ≤ d ∧ (⋂ i ∈ s, C i) = ∅ := by
  rw [hasCosetHellyBound_def]

/-- Every valid coset Helly bound satisfies $1 \le d$. -/
@[to_additive HasCosetHellyBound.one_le /-- Every additive coset Helly bound has $1 \le d$. -/]
theorem HasCosetHellyBound.one_le {G : Type*} [Group G] {d : ℕ}
    (h : HasCosetHellyBound G d) : 1 ≤ d := (hasCosetHellyBound_iff.mp h).1

/-- No group satisfies `HasCosetHellyBound G 0`. -/
@[to_additive (attr := simp) /-- No additive group satisfies `HasCosetHellyBound G 0`. -/]
theorem not_hasCosetHellyBound_zero (G : Type*) [Group G] : ¬ HasCosetHellyBound G 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- Upward monotonicity of `Group.HasCosetHellyBound` in the Helly bound $d$. -/
@[to_additive /-- Upward monotonicity of `AddGroup.HasCosetHellyBound` in $d$. -/]
theorem HasCosetHellyBound.mono {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (h : HasCosetHellyBound G d₁) (hle : d₁ ≤ d₂) : HasCosetHellyBound G d₂ := by
  rcases hasCosetHellyBound_iff.mp h with ⟨hd₁, hfin⟩
  exact hasCosetHellyBound_iff.mpr ⟨hd₁.trans hle, fun n C hC hempty ↦
    let ⟨s, hs, hse⟩ := hfin n C hC hempty; ⟨s, hs.trans hle, hse⟩⟩

private lemma exists_finset_biInter_empty_of_equiv {α β X : Type*} (e : α ≃ β) {d : ℕ}
    {C : β → Set X} (hempty : (⋂ i, C i) = ∅)
    (hα : (⋂ j, C (e j)) = ∅ → ∃ s₀ : Finset α, s₀.card ≤ d ∧ (⋂ j ∈ s₀, C (e j)) = ∅) :
    ∃ s : Finset β, s.card ≤ d ∧ (⋂ i ∈ s, C i) = ∅ := by
  obtain ⟨s₀, hs₀, hse₀⟩ := hα (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.notMem_empty x (hempty ▸ Set.mem_iInter.mpr fun i ↦ by
      simpa using Set.mem_iInter.mp hx (e.symm i)))
  exact ⟨s₀.map e.toEmbedding, by simpa using hs₀, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.notMem_empty x (hse₀ ▸ Set.mem_iInter₂.mpr fun j hj ↦
      (Set.mem_iInter₂.mp hx) (e j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩))⟩

/-- Equivalence of `Group.HasCosetHellyBound G d` with the `Fintype`-indexed formulation. -/
@[to_additive /-- Equivalence of `AddGroup.HasCosetHellyBound G d` with the `Fintype` form. -/]
theorem hasCosetHellyBound_iff_fintype.{u, v} {G : Type u} [Group G] {d : ℕ} :
    HasCosetHellyBound G d ↔
      1 ≤ d ∧ ∀ {ι : Type v} [Fintype ι] (C : ι → Set G), (∀ i, IsCoset (C i)) →
        (⋂ i, C i) = ∅ → ∃ s : Finset ι, s.card ≤ d ∧ (⋂ i ∈ s, C i) = ∅ := by
  rw [hasCosetHellyBound_iff]
  exact ⟨fun ⟨hd, hfin⟩ ↦ ⟨hd, fun {ι} _ _ hC hempty ↦
      exists_finset_biInter_empty_of_equiv (Fintype.equivFin ι).symm hempty
        (hfin _ _ fun _ ↦ hC _)⟩,
    fun ⟨hd, hfintype⟩ ↦ ⟨hd, fun _ _ hC hempty ↦
      exists_finset_biInter_empty_of_equiv Equiv.ulift.{v} hempty (hfintype _ fun _ ↦ hC _)⟩⟩

/-- Contrapositive nonempty-intersection characterization of `Group.HasCosetHellyBound G d`. -/
@[to_additive /-- Contrapositive nonempty-intersection form of `AddGroup.HasCosetHellyBound`. -/]
theorem hasCosetHellyBound_iff_nonempty_iInter.{u, v} {G : Type u} [Group G] {d : ℕ} :
    HasCosetHellyBound G d ↔
      1 ≤ d ∧ ∀ {ι : Type v} [Fintype ι] (C : ι → Set G), (∀ i, IsCoset (C i)) →
        (∀ s : Finset ι, s.card ≤ d → (⋂ i ∈ s, C i).Nonempty) → (⋂ i, C i).Nonempty := by
  rw [hasCosetHellyBound_iff_fintype.{u, v}]
  refine and_congr_right fun _ ↦ forall_congr' fun ι ↦ forall_congr' fun _ ↦
    forall_congr' fun C ↦ imp_congr_right fun _ ↦ ⟨fun h hs ↦ ?_, fun h hempty ↦ ?_⟩
  · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨s, hscard, hse⟩ := h hempty; exact Set.not_nonempty_empty (hse ▸ hs s hscard)
  · by_contra hno; push Not at hno; exact Set.not_nonempty_empty (hempty ▸ h hno)

/-- Elimination rule: if every $\le d$-element subfamily of a finite coset family meets, the whole
family meets. -/
@[to_additive /-- Elimination rule for `AddGroup.HasCosetHellyBound` on finite index types. -/]
theorem HasCosetHellyBound.nonempty_iInter {G : Type*} [Group G] {d : ℕ}
    (hd : HasCosetHellyBound G d) {ι : Type*} [Finite ι] {C : ι → Set G}
    (hC : ∀ i, IsCoset (C i)) (hs : ∀ s : Finset ι, s.card ≤ d → (⋂ i ∈ s, C i).Nonempty) :
    (⋂ i, C i).Nonempty := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (hasCosetHellyBound_iff_nonempty_iInter.mp hd).2 C hC hs

/-- Every subsingleton group satisfies the $1$-Helly property for cosets. -/
@[to_additive hasCosetHellyBound_one_of_subsingleton
  /-- Every subsingleton additive group satisfies the $1$-Helly property for cosets. -/]
theorem hasCosetHellyBound_one_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    HasCosetHellyBound G 1 := by
  refine hasCosetHellyBound_iff.mpr ⟨le_rfl, fun n C hC hempty ↦ ?_⟩
  have huniv : ∀ i, C i = Set.univ := fun i ↦ by
    obtain ⟨x, hx⟩ := (hC i).nonempty; ext y; simpa [Subsingleton.elim y x] using hx
  exact (Set.notMem_empty (1 : G) (hempty ▸ Set.mem_iInter.mpr fun i ↦ by simp [huniv i])).elim

/-- Every finite group $G$ satisfies the $|G|$-Helly property for cosets. -/
@[to_additive /-- Every finite additive group $G$ satisfies the $|G|$-Helly property for cosets. -/]
theorem hasCosetHellyBound_card (G : Type*) [Group G] [Finite G] :
    HasCosetHellyBound G (Nat.card G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine hasCosetHellyBound_iff.mpr ⟨Nat.card_pos, fun n C _ hempty ↦ ?_⟩
  have hex : ∀ x : G, ∃ i : Fin n, x ∉ C i := fun x ↦
    not_forall.mp (Set.mem_iInter.not.mp (hempty ▸ Set.notMem_empty x))
  choose f hf using hex
  refine ⟨Finset.univ.image f,
    Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Nat.card_eq_fintype_card]),
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hf x <|
      (Set.mem_iInter₂.mp hx) (f x) (Finset.mem_image_of_mem f (Finset.mem_univ x))⟩

/-- Every finite group $G$ satisfies the $(1 + |G|)$-Helly property for cosets. -/
@[to_additive hasCosetHellyBound_one_add_card
  /-- Every finite additive group $G$ satisfies the $(1 + |G|)$-Helly property for cosets. -/]
theorem hasCosetHellyBound_one_add_card (G : Type*) [Group G] [Finite G] :
    HasCosetHellyBound G (1 + Nat.card G) :=
  (hasCosetHellyBound_card G).mono (Nat.le_add_left _ _)

/-! ### 3. Coset Helly dimension and functoriality -/

/-- The *coset Helly dimension* $\kappa(G)$ of a group $G$. -/
@[to_additive /-- The *coset Helly dimension* $\kappa(G)$ of an additive group $G$. -/]
noncomputable def cosetHellyDim (G : Type*) [Group G] : ℕ := sInf {d : ℕ | HasCosetHellyBound G d}

/-- Definitional unfolding of `Group.cosetHellyDim`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.cosetHellyDim`. -/]
theorem cosetHellyDim_def (G : Type*) [Group G] :
    cosetHellyDim G = sInf {d : ℕ | HasCosetHellyBound G d} := by rfl

/-- The set of valid coset Helly bounds of $G$ is bounded below (by $1$). -/
@[to_additive /-- The set of valid coset Helly bounds of an additive group is bounded below. -/]
theorem bddBelow_hasCosetHellyBound (G : Type*) [Group G] :
    BddBelow {d : ℕ | HasCosetHellyBound G d} := ⟨1, fun _ hd ↦ hd.one_le⟩

/-- For any finite group $G$, the set of valid coset Helly bounds is nonempty. -/
@[to_additive /-- For any finite additive group $G$, the set of coset Helly bounds is nonempty. -/]
theorem nonempty_hasCosetHellyBound_of_finite (G : Type*) [Group G] [Finite G] :
    {d : ℕ | HasCosetHellyBound G d}.Nonempty := ⟨Nat.card G, hasCosetHellyBound_card G⟩

/-- When $G$ admits a finite Helly bound, `cosetHellyDim G` satisfies `HasCosetHellyBound`. -/
@[to_additive /-- When $G$ admits a finite Helly bound, `cosetHellyDim G` satisfies it. -/]
theorem hasCosetHellyBound_cosetHellyDim_of_exists {G : Type*} [Group G]
    (h : ∃ d, HasCosetHellyBound G d) : HasCosetHellyBound G (cosetHellyDim G) := by
  rcases h with ⟨d, hd⟩; rw [cosetHellyDim_def]
  exact Nat.sInf_mem (s := {k : ℕ | HasCosetHellyBound G k}) ⟨d, hd⟩

/-- Every finite group $G$ satisfies `Group.HasCosetHellyBound G (Group.cosetHellyDim G)`. -/
@[to_additive /-- Every finite additive group satisfies its own `cosetHellyDim` bound. -/]
theorem hasCosetHellyBound_cosetHellyDim (G : Type*) [Group G] [Finite G] :
    HasCosetHellyBound G (cosetHellyDim G) :=
  hasCosetHellyBound_cosetHellyDim_of_exists (nonempty_hasCosetHellyBound_of_finite G)

/-- Any valid coset Helly bound $d$ of $G$ upper-bounds `Group.cosetHellyDim G`. -/
@[to_additive /-- Any valid coset Helly bound $d$ upper-bounds `AddGroup.cosetHellyDim G`. -/]
theorem cosetHellyDim_le_of_hasCosetHellyBound {G : Type*} [Group G] {d : ℕ}
    (hd : HasCosetHellyBound G d) : cosetHellyDim G ≤ d := by
  rw [cosetHellyDim_def]; exact Nat.sInf_le hd

/-- Guarded `sInf` order characterization of `Group.cosetHellyDim G`. -/
@[to_additive /-- Guarded `sInf` order characterization of `AddGroup.cosetHellyDim G`. -/]
theorem cosetHellyDim_le_iff_of_exists {G : Type*} [Group G]
    (h : ∃ k, HasCosetHellyBound G k) {d : ℕ} :
    cosetHellyDim G ≤ d ↔ HasCosetHellyBound G d :=
  ⟨(hasCosetHellyBound_cosetHellyDim_of_exists h).mono, cosetHellyDim_le_of_hasCosetHellyBound⟩

/-- Order characterization `cosetHellyDim G ≤ d ↔ HasCosetHellyBound G d` for finite groups. -/
@[to_additive /-- Order characterization `cosetHellyDim G ≤ d ↔ HasCosetHellyBound G d`. -/]
theorem cosetHellyDim_le_iff {G : Type*} [Group G] [Finite G] {d : ℕ} :
    cosetHellyDim G ≤ d ↔ HasCosetHellyBound G d :=
  cosetHellyDim_le_iff_of_exists (nonempty_hasCosetHellyBound_of_finite G)

/-- If $G$ admits a finite coset Helly bound, then $1 \le \kappa(G)$. -/
@[to_additive one_le_cosetHellyDim_of_exists /-- Under a finite bound, $1 \le \kappa(G)$. -/]
theorem one_le_cosetHellyDim_of_exists {G : Type*} [Group G]
    (h : ∃ d, HasCosetHellyBound G d) : 1 ≤ cosetHellyDim G :=
  (hasCosetHellyBound_cosetHellyDim_of_exists h).one_le

/-- For every finite group $G$, $1 \le \kappa(G)$. -/
@[to_additive one_le_cosetHellyDim /-- For every finite additive group $G$, $1 \le \kappa(G)$. -/]
theorem one_le_cosetHellyDim (G : Type*) [Group G] [Finite G] : 1 ≤ cosetHellyDim G :=
  (hasCosetHellyBound_cosetHellyDim G).one_le

/-- For every finite group $G$, $\kappa(G) \le |G|$. -/
@[to_additive /-- For every finite additive group $G$, $\kappa(G) \le |G|$. -/]
theorem cosetHellyDim_le_card (G : Type*) [Group G] [Finite G] : cosetHellyDim G ≤ Nat.card G :=
  cosetHellyDim_le_of_hasCosetHellyBound (hasCosetHellyBound_card G)

/-- Every subsingleton group has coset Helly dimension $1$. -/
@[to_additive (attr := simp) /-- Every subsingleton additive group has $\kappa(G) = 1$. -/]
theorem cosetHellyDim_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    cosetHellyDim G = 1 :=
  le_antisymm (cosetHellyDim_le_of_hasCosetHellyBound (hasCosetHellyBound_one_of_subsingleton G))
    (one_le_cosetHellyDim G)

/-- Coset Helly bounds pull back along injective group homomorphisms. -/
@[to_additive /-- Coset Helly bounds pull back along injective additive group homomorphisms. -/]
theorem HasCosetHellyBound.of_injective {H G : Type*} [Group H] [Group G] {f : H →* G}
    (hf : Function.Injective f) {d : ℕ} (hd : HasCosetHellyBound G d) :
    HasCosetHellyBound H d := by
  rcases hasCosetHellyBound_iff.mp hd with ⟨hd1, hG⟩
  refine hasCosetHellyBound_iff.mpr ⟨hd1, fun n C hC hempty ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Set.notMem_empty (1 : H) (hempty ▸ Set.mem_iInter.mpr fun i ↦ i.elim0)).elim
  · have hempty' : (⋂ i, f '' C i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
      rcases Set.mem_iInter.mp hg ⟨0, hn⟩ with ⟨x, -, rfl⟩
      have hx : x ∈ ⋂ i, C i := Set.mem_iInter.mpr fun i ↦ by
        rcases Set.mem_iInter.mp hg i with ⟨y, hy, hyx⟩; exact hf hyx ▸ hy
      exact Set.notMem_empty x (hempty ▸ hx)
    obtain ⟨s, hs, hse⟩ := hG n (fun i ↦ f '' C i) (fun i ↦ (hC i).image_hom f) hempty'
    exact ⟨s, hs, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Set.notMem_empty (f x)
      (hse ▸ Set.mem_iInter₂.mpr fun i hi ↦ ⟨x, (Set.mem_iInter₂.mp hx) i hi, rfl⟩)⟩

/-- Every subgroup $H \le G$ inherits any coset Helly bound of $G$. -/
@[to_additive /-- Every additive subgroup $H \le G$ inherits any coset Helly bound of $G$. -/]
theorem HasCosetHellyBound.subgroup {G : Type*} [Group G] (H : Subgroup G) {d : ℕ}
    (hd : HasCosetHellyBound G d) : HasCosetHellyBound H d :=
  hd.of_injective H.subtype_injective

/-- Coset Helly bounds push forward along surjective group homomorphisms. -/
@[to_additive /-- Coset Helly bounds push forward along surjective additive group homomorphisms. -/]
theorem HasCosetHellyBound.of_surjective {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {d : ℕ} (hd : HasCosetHellyBound G d) :
    HasCosetHellyBound Q d := by
  rcases hasCosetHellyBound_iff.mp hd with ⟨hd1, hG⟩
  refine hasCosetHellyBound_iff.mpr ⟨hd1, fun n C hC hempty ↦ ?_⟩
  have hempty' : (⋂ i, f ⁻¹' C i) = ∅ := by rw [← Set.preimage_iInter, hempty, Set.preimage_empty]
  obtain ⟨s, hs, hse⟩ := hG n (fun i ↦ f ⁻¹' C i)
    (fun i ↦ (hC i).preimage_of_surjective hf) hempty'
  refine ⟨s, hs, Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf q
  exact Set.notMem_empty g (hse ▸ Set.mem_iInter₂.mpr fun i hi ↦ (Set.mem_iInter₂.mp hq) i hi)

/-- Subgroup monotonicity of `Group.cosetHellyDim` when $G$ admits a finite Helly bound. -/
@[to_additive /-- Additive subgroup monotonicity of `AddGroup.cosetHellyDim` under existence. -/]
theorem cosetHellyDim_subgroup_le_of_exists {G : Type*} [Group G] (H : Subgroup G)
    (h : ∃ d, HasCosetHellyBound G d) : cosetHellyDim H ≤ cosetHellyDim G :=
  cosetHellyDim_le_of_hasCosetHellyBound ((hasCosetHellyBound_cosetHellyDim_of_exists h).subgroup H)

/-- Subgroup monotonicity of `Group.cosetHellyDim` for finite groups: $\kappa(H) \le \kappa(G)$. -/
@[to_additive /-- Subgroup monotonicity of `AddGroup.cosetHellyDim` for finite additive groups. -/]
theorem cosetHellyDim_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    cosetHellyDim H ≤ cosetHellyDim G :=
  cosetHellyDim_subgroup_le_of_exists H (nonempty_hasCosetHellyBound_of_finite G)

/-- Surjective quotient monotonicity of `Group.cosetHellyDim` under existence of a finite bound. -/
@[to_additive /-- Surjective quotient monotonicity of `AddGroup.cosetHellyDim` under existence. -/]
theorem cosetHellyDim_le_of_surjective_of_exists {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) (h : ∃ d, HasCosetHellyBound G d) :
    cosetHellyDim Q ≤ cosetHellyDim G :=
  cosetHellyDim_le_of_hasCosetHellyBound
    ((hasCosetHellyBound_cosetHellyDim_of_exists h).of_surjective hf)

/-- Surjective quotient monotonicity of `Group.cosetHellyDim` for finite groups. -/
@[to_additive /-- Surjective quotient monotonicity of `AddGroup.cosetHellyDim`. -/]
theorem cosetHellyDim_le_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) : cosetHellyDim Q ≤ cosetHellyDim G :=
  cosetHellyDim_le_of_surjective_of_exists hf (nonempty_hasCosetHellyBound_of_finite G)

end HellyBound

end Group

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

/-- Group isomorphisms preserve `Group.HasCosetHellyBound` for every $d \in \mathbb{N}$. -/
@[to_additive /-- Additive group isomorphisms preserve `AddGroup.HasCosetHellyBound`. -/]
theorem hasCosetHellyBound_iff (e : G ≃* H) {d : ℕ} :
    Group.HasCosetHellyBound G d ↔ Group.HasCosetHellyBound H d :=
  ⟨fun h ↦ h.of_surjective (f := e.toMonoidHom) e.surjective,
    fun h ↦ h.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Group isomorphisms preserve coset Helly dimension: $\kappa(G) = \kappa(H)$. -/
@[to_additive /-- Additive group isomorphisms preserve coset Helly dimension. -/]
theorem cosetHellyDim_eq (e : G ≃* H) : Group.cosetHellyDim G = Group.cosetHellyDim H := by
  simp only [Group.cosetHellyDim_def, e.hasCosetHellyBound_iff]

end MulEquiv

/-! ### 4. Coprime direct-product maximum law -/

namespace Group

section CoprimeProducts

@[to_additive]
private lemma areCoprimeMulTorsion_of_coprime_card {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    AreCoprimeMulTorsion A B :=
  ⟨isMulTorsion_of_finite, isMulTorsion_of_finite, fun a b ↦
    (hcop.coprime_dvd_left (orderOf_dvd_natCard a)).coprime_dvd_right (orderOf_dvd_natCard b)⟩

@[to_additive]
private lemma coset_eq_prod_of_coprime {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) {C : Set (A × B)} (hC : IsCoset C) :
    C = (Prod.fst '' C) ×ˢ (Prod.snd '' C) := by
  rcases isCoset_iff.mp hC with ⟨⟨a, b⟩, L, rfl⟩
  let L₁ : Subgroup A := L.map (MonoidHom.fst A B)
  let L₂ : Subgroup B := L.map (MonoidHom.snd A B)
  have hL : L = L₁.prod L₂ := (areCoprimeMulTorsion_of_coprime_card hcop).eq_prod_map L
  ext ⟨x, y⟩; rw [Set.mem_ofPred_eq, hL, Subgroup.mem_prod]
  simp only [Prod.inv_mk, Prod.mk_mul_mk, Set.mem_prod, Set.mem_image, Set.mem_ofPred_eq,
    Subgroup.mem_prod, Prod.exists]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨⟨x, b, ⟨hx, by simp⟩, rfl⟩, ⟨a, y, ⟨by simp, hy⟩, rfl⟩⟩,
    fun ⟨⟨_, _, ⟨hx, _⟩, rfl⟩, ⟨_, _, ⟨_, hy⟩, rfl⟩⟩ ↦ ⟨hx, hy⟩⟩

/-- For any finite groups $A$ and $B$, $\max(\kappa(A), \kappa(B)) \le \kappa(A \times B)$. -/
@[to_additive /-- For finite additive groups, $\max(\kappa(A), \kappa(B)) \le \kappa(A \times B)$.
-/]
theorem max_cosetHellyDim_le_prod (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    max (cosetHellyDim A) (cosetHellyDim B) ≤ cosetHellyDim (A × B) :=
  max_le (cosetHellyDim_le_of_surjective (f := MonoidHom.fst A B) fun a ↦ ⟨(a, 1), rfl⟩)
    (cosetHellyDim_le_of_surjective (f := MonoidHom.snd A B) fun b ↦ ⟨(1, b), rfl⟩)

/-- Coprime finite direct products preserve any coset Helly bound $d$. -/
@[to_additive /-- Coprime finite additive direct products preserve any coset Helly bound $d$. -/]
theorem HasCosetHellyBound.prod_of_coprime {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) {d : ℕ}
    (hA : HasCosetHellyBound A d) (hB : HasCosetHellyBound B d) :
    HasCosetHellyBound (A × B) d := by
  rw [hasCosetHellyBound_iff_nonempty_iInter.{_, 0}]
  refine ⟨hA.one_le, fun {ι} _ C hC hs ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hA.nonempty_iInter (fun i ↦ (hC i).image_hom (.fst A B)) fun s hsc ↦ by
    obtain ⟨⟨a, b⟩, hab⟩ := hs s hsc
    exact ⟨a, Set.mem_iInter₂.mpr fun i hi ↦ ⟨(a, b), (Set.mem_iInter₂.mp hab) i hi, rfl⟩⟩
  obtain ⟨b₀, hb₀⟩ := hB.nonempty_iInter (fun i ↦ (hC i).image_hom (.snd A B)) fun s hsc ↦ by
    obtain ⟨⟨a, b⟩, hab⟩ := hs s hsc
    exact ⟨b, Set.mem_iInter₂.mpr fun i hi ↦ ⟨(a, b), (Set.mem_iInter₂.mp hab) i hi, rfl⟩⟩
  refine ⟨(a₀, b₀), Set.mem_iInter.mpr fun i ↦ ?_⟩
  rw [coset_eq_prod_of_coprime hcop (hC i)]
  exact ⟨Set.mem_iInter.mp ha₀ i, Set.mem_iInter.mp hb₀ i⟩

/-- **Coprime direct-product maximum law**: for finite groups $A$ and $B$ with coprime orders,
$\kappa(A \times B) = \max(\kappa(A), \kappa(B))$. -/
@[to_additive /-- **Coprime direct-product maximum law** for finite additive groups. -/]
theorem cosetHellyDim_prod_of_coprime {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    cosetHellyDim (A × B) = max (cosetHellyDim A) (cosetHellyDim B) :=
  le_antisymm (cosetHellyDim_le_of_hasCosetHellyBound <|
    HasCosetHellyBound.prod_of_coprime hcop
      ((hasCosetHellyBound_cosetHellyDim A).mono (le_max_left _ _))
      ((hasCosetHellyBound_cosetHellyDim B).mono (le_max_right _ _)))
    (max_cosetHellyDim_le_prod A B)

@[to_additive]
private def piFinsetConsMulEquiv {ι : Type*} [DecidableEq ι] (A : ι → Type*) [∀ i, Group (A i)]
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : s.cons a ha, A i) ≃* A a × ∀ i : s, A i where
  toFun f := (f ⟨a, Finset.mem_cons_self a s⟩, fun j ↦ f ⟨j.1, Finset.mem_cons.mpr (Or.inr j.2)⟩)
  invFun p i := if hia : i.1 = a then cast (congrArg A hia.symm) p.1
    else p.2 ⟨i.1, (Finset.mem_cons.mp i.2).resolve_left hia⟩
  left_inv f := by funext ⟨i, _⟩; dsimp only; split_ifs with hia <;> [subst hia; skip] <;> rfl
  right_inv p := Prod.ext (by simp)
    (funext fun ⟨j, hj⟩ ↦ by have hja : j ≠ a := fun h ↦ ha (h ▸ hj); simp [hja])
  map_mul' _ _ := Prod.ext rfl (funext fun _ ↦ rfl)

/-- Finite indexed product of pairwise-coprime finite groups preserves any Helly bound $d \ge 1$. -/
@[to_additive /-- Pairwise-coprime finite additive products preserve any Helly bound $d \ge 1$. -/]
theorem HasCosetHellyBound.pi_of_pairwise_coprime {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (A i)) (Nat.card (A j)))
    {d : ℕ} (hd : 1 ≤ d) (hA : ∀ i, HasCosetHellyBound (A i) d) :
    HasCosetHellyBound (∀ i, A i) d := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices hfin : ∀ s : Finset ι, HasCosetHellyBound (∀ i : s, A i) d by
    let e : (∀ i : Finset.univ, A i) ≃* ∀ i, A i :=
      { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩, invFun := fun f i ↦ f i.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    exact e.hasCosetHellyBound_iff.mp (hfin Finset.univ)
  intro s; induction s using Finset.cons_induction with
  | empty => exact (hasCosetHellyBound_one_of_subsingleton _).mono hd
  | cons a t hat ih =>
    have hcop_prod : Nat.Coprime (Nat.card (A a)) (Nat.card (∀ j : t, A j)) := by
      rw [Nat.card_pi]; exact Nat.Coprime.prod_right fun j _ ↦ hcop (by rintro rfl; exact hat j.2)
    exact (piFinsetConsMulEquiv A hat).symm.hasCosetHellyBound_iff.mp
      (HasCosetHellyBound.prod_of_coprime hcop_prod (hA a) ih)

end CoprimeProducts

end Group

/-! ### 5. Exact coset Helly dimension of finite abelian groups (Domokos--Szabó) -/

namespace AddCommGroup

section MainTheorem

private lemma rank_eq_pRank_of_card_eq_prime_pow {P : Type*} [AddCommGroup P] [Finite P]
    {p k : ℕ} (hp : p.Prime) (hcard : Nat.card P = p ^ k) :
    AddGroup.rank P = pRank P p := by
  set d := invariantFactors P
  have hd := isInvariantFactorChain_invariantFactors P
  have hprod : d.prod = p ^ k := (prod_invariantFactors P).trans hcard
  have hdvd_p : ∀ i : Fin d.length, Nat.gcd p d[i] = p := fun i ↦ by
    have hmem : d[i] ∈ d := List.getElem_mem i.2
    have h1 : 1 < d[i] := hd.one_lt hmem
    rcases (Nat.dvd_prime_pow hp).mp (hprod ▸ List.dvd_prod hmem) with ⟨j, -, hdj⟩
    have hj : 1 ≤ j := by
      rcases j with _ | j
      · rw [pow_zero] at hdj; omega
      · omega
    exact Nat.gcd_eq_left (hdj ▸ dvd_pow_self p (by omega))
  have hgprod := prod_gcd_invariantFactors_eq_card_ker_nsmul P hp.pos
  have hker : (nsmulAddMonoidHom (α := P) p).ker = AddSubgroup.torsionBy P (p : ℤ) := by ext x; simp
  rw [Finset.prod_congr rfl fun i _ ↦ hdvd_p i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hker, card_torsionBy_prime_eq_pow_pRank hp] at hgprod
  exact (rank_eq_length_invariantFactors P).trans (Nat.pow_right_injective hp.two_le hgprod)

private lemma pRank_lt_of_not_torsionBy_le {P : Type*} [AddCommGroup P] [Finite P]
    {p : ℕ} (hp : p.Prime) {K : AddSubgroup P}
    (hnot : ¬ AddSubgroup.torsionBy P (p : ℤ) ≤ K) :
    pRank K p < pRank P p := by
  let S := AddSubgroup.torsionBy P (p : ℤ)
  let L : AddSubgroup S := K.addSubgroupOf S
  have hL_ne_top : L ≠ ⊤ := fun htop ↦ hnot fun x hx ↦
    (show (⟨x, hx⟩ : S) ∈ L from htop ▸ AddSubgroup.mem_top _)
  have eKL : AddSubgroup.torsionBy K (p : ℤ) ≃ L :=
    { toFun := fun x ↦ ⟨⟨x.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr <|
          congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩, x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, AddSubgroup.torsionBy.nsmul_iff.mpr <|
          Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.1.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard_lt : Nat.card (AddSubgroup.torsionBy K (p : ℤ)) < Nat.card S := by
    rw [Nat.card_congr eKL]
    exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_addSubgroup_dvd_card L))
      fun heq ↦ hL_ne_top (AddSubgroup.eq_top_of_card_eq L heq)
  rw [card_torsionBy_prime_eq_pow_pRank hp, card_torsionBy_prime_eq_pow_pRank hp] at hcard_lt
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcard_lt

private theorem hasCosetHellyBound_pgroup_aux {p : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (P : Type*) [AddCommGroup P] [Finite P],
      Nat.card P = m → (∃ k : ℕ, m = p ^ k) →
        AddGroup.HasCosetHellyBound P (1 + AddGroup.rank P) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P _ _ hcard ⟨k, hmpk⟩
    by_cases hm1 : m ≤ 1
    · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp
        (le_antisymm (hcard ▸ hm1) Nat.card_pos)).1
      exact (AddGroup.hasCosetHellyBound_one_of_subsingleton P).mono (Nat.le_add_right 1 _)
    · push Not at hm1
      set r := AddGroup.rank P
      let S := AddSubgroup.torsionBy P (p : ℤ)
      have hk_pos : 1 ≤ k := by
        rcases k with _ | k
        · simp [pow_zero] at hmpk; omega
        · omega
      have hS_gt1 : 1 < Nat.card S := by
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p
          (by rw [hcard, hmpk]; exact dvd_pow_self p (by omega))
        have hx0 : x ≠ 0 := by rintro rfl; simp [hp.ne_one.symm] at hx
        have hxS : x ∈ S := AddSubgroup.torsionBy.nsmul_iff.mpr (hx ▸ addOrderOf_nsmul_eq_zero x)
        have : Nontrivial S := ⟨⟨0, S.zero_mem⟩, ⟨x, hxS⟩,
          fun h ↦ hx0 (congrArg Subtype.val h).symm⟩
        exact Finite.one_lt_card
      have hr_eq : r = pRank P p := rank_eq_pRank_of_card_eq_prime_pow hp (hcard.trans hmpk)
      have hr_pos : 1 ≤ r := by
        rw [hr_eq]; have hScard := card_torsionBy_prime_eq_pow_pRank (G := P) hp
        rcases eq_or_ne (pRank P p) 0 with h0 | hne
        · exfalso; rw [h0, pow_zero] at hScard; change Nat.card S = 1 at hScard; omega
        · omega
      rw [AddGroup.hasCosetHellyBound_iff_nonempty_iInter.{_, 0}]
      refine ⟨by omega, fun {ι} _ C hC hs ↦ ?_⟩
      classical
      by_cases hι : IsEmpty ι
      · exact ⟨0, Set.mem_iInter.mpr fun i ↦ (hι.false i).elim⟩
      · choose x H hCH using fun i : ι ↦ AddGroup.isCoset_iff.mp (hC i)
        by_cases hall : ∀ i : ι, S ≤ H i
        · let π := QuotientAddGroup.mk' S
          have hπ_surj : Function.Surjective π := QuotientAddGroup.mk'_surjective S
          have hlag : Nat.card (P ⧸ S) * Nat.card S = m := by
            rw [← hcard, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S]
          have hQ_lt : Nat.card (P ⧸ S) < m := by nlinarith [Nat.card_pos (α := P ⧸ S)]
          have hQ_pk : ∃ k', Nat.card (P ⧸ S) = p ^ k' := by
            rcases (Nat.dvd_prime_pow hp).mp ⟨Nat.card S, by linarith⟩ with ⟨k', -, hk'⟩
            exact ⟨k', hk'⟩
          have hQ_helly : AddGroup.HasCosetHellyBound (P ⧸ S) (1 + r) :=
            (ih (Nat.card (P ⧸ S)) hQ_lt (P ⧸ S) rfl hQ_pk).mono
              (Nat.add_le_add_left (AddGroup.rank_le_of_surjective π hπ_surj) 1)
          obtain ⟨q₀, hq₀⟩ := hQ_helly.nonempty_iInter (C := fun i ↦ π '' C i)
            (fun i ↦ (hC i).image_hom π) fun s hsc ↦ by
              obtain ⟨y, hy⟩ := hs s hsc
              exact ⟨π y, Set.mem_iInter₂.mpr fun i hi ↦ ⟨y, (Set.mem_iInter₂.mp hy) i hi, rfl⟩⟩
          obtain ⟨y₀, rfl⟩ := hπ_surj q₀
          refine ⟨y₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
          rcases Set.mem_iInter.mp hq₀ i with ⟨z, hz, hπz⟩
          have hdiff : -z + y₀ ∈ S := by
            rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
              QuotientAddGroup.eq] at hπz
          rw [hCH i] at hz ⊢; simpa [add_assoc] using (H i).add_mem hz (hall i hdiff)
        · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
          let K := H i₀
          have hK_ne_top : H i₀ ≠ ⊤ := fun htop ↦ hi₀ (htop ▸ le_top)
          have hK_dvd : Nat.card K ∣ m := hcard ▸ AddSubgroup.card_addSubgroup_dvd_card K
          have hK_lt : Nat.card K < m :=
            lt_of_le_of_ne (Nat.le_of_dvd (by omega) hK_dvd) fun heq ↦
              hK_ne_top (AddSubgroup.eq_top_of_card_eq K (heq.trans hcard.symm))
          have hK_pk : ∃ k', Nat.card K = p ^ k' := by
            rcases (Nat.dvd_prime_pow hp).mp (hmpk ▸ hK_dvd) with ⟨k', -, hk'⟩; exact ⟨k', hk'⟩
          have hrK_lt : AddGroup.rank K < r := by
            rw [rank_eq_pRank_of_card_eq_prime_pow hp hK_pk.choose_spec, hr_eq]
            exact pRank_lt_of_not_torsionBy_le hp hi₀
          have hK_helly : AddGroup.HasCosetHellyBound K r :=
            (ih (Nat.card K) hK_lt K rfl hK_pk).mono (by omega)
          let J := {i : ι // i ≠ i₀}
          let D : J → Set K := fun j ↦ K.subtype ⁻¹' ((-x i₀) +ᵥ C j.1)
          have hD_coset : ∀ j : J, AddGroup.IsCoset (D j) := fun j ↦ by
            obtain ⟨y, hy⟩ := hs {j.1, i₀} (by have hc := Finset.card_pair j.2; omega)
            have hyj : y ∈ C j.1 := (Set.mem_iInter₂.mp hy) j.1 (Finset.mem_insert_self _ _)
            have hy0 : y ∈ C i₀ :=
              (Set.mem_iInter₂.mp hy) i₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rw [hCH i₀] at hy0
            exact ((hC j.1).vadd (-x i₀)).preimage_hom K.subtype ⟨⟨-x i₀ + y, hy0⟩, ⟨y, hyj, rfl⟩⟩
          obtain ⟨k₀, hk₀⟩ := hK_helly.nonempty_iInter hD_coset fun t htc ↦ by
            let s : Finset ι := insert i₀ (t.map ⟨Subtype.val, Subtype.val_injective⟩)
            obtain ⟨y, hy⟩ := hs s ((Finset.card_insert_le i₀ _).trans
              (by rw [Finset.card_map]; omega))
            have hy0 : y ∈ C i₀ := (Set.mem_iInter₂.mp hy) i₀ (Finset.mem_insert_self _ _)
            rw [hCH i₀] at hy0
            refine ⟨⟨-x i₀ + y, hy0⟩, Set.mem_iInter₂.mpr fun j hj ↦ ⟨y, ?_, rfl⟩⟩
            exact (Set.mem_iInter₂.mp hy) j.1
              (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
          refine ⟨x i₀ + k₀.1, Set.mem_iInter.mpr fun i ↦ ?_⟩
          by_cases hii₀ : i = i₀
          · subst hii₀; rw [hCH i]; simp
          · rcases Set.mem_iInter.mp hk₀ ⟨i, hii₀⟩ with ⟨z, hz, hzx⟩
            have h1 := congrArg (x i₀ + ·) hzx
            exact (by simpa using h1.symm : x i₀ + k₀.1 = z) ▸ hz

/-- **Domokos--Szabó upper bound**: every finite additive abelian group $G$ satisfies the
$(1 + \mathrm{rk}(G))$-Helly property for cosets. -/
theorem hasCosetHellyBound_one_add_rank (G : Type*) [AddCommGroup G] [Finite G] :
    AddGroup.HasCosetHellyBound G (1 + AddGroup.rank G) := by
  have hcomp : ∀ p : (Nat.card G).primeFactors,
      AddGroup.HasCosetHellyBound (primaryComponent G p.1) (1 + AddGroup.rank G) := fun p ↦ by
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hcard := TauCeti.AddCommGroup.natCard_primaryComponent G hp
    exact (hasCosetHellyBound_pgroup_aux hp _ (primaryComponent G p.1) rfl ⟨_, hcard⟩).mono
      (Nat.add_le_add_left (AddGroup.rank_addSubgroup_le (primaryComponent G p.1)) 1)
  have hcop : Pairwise fun p q : (Nat.card G).primeFactors ↦
      Nat.Coprime (Nat.card (primaryComponent G p.1)) (Nat.card (primaryComponent G q.1)) := by
    intro p q hpq
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    rw [TauCeti.AddCommGroup.natCard_primaryComponent G hp,
      TauCeti.AddCommGroup.natCard_primaryComponent G hq]
    exact ((Nat.coprime_primes hp hq).mpr (Subtype.coe_ne_coe.mpr hpq)).pow _ _
  have hpi := AddGroup.HasCosetHellyBound.pi_of_pairwise_coprime
    (fun p : (Nat.card G).primeFactors ↦ primaryComponent G p.1) hcop (Nat.le_add_right 1 _) hcomp
  exact (TauCeti.AddCommGroup.primaryDecomposition G).hasCosetHellyBound_iff.mp hpi

private lemma one_add_le_cosetHellyDim_pi_zmod_prime {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    1 + r ≤ AddGroup.cosetHellyDim (Fin r → ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt; push Not at hlt
  have hhelly : AddGroup.HasCosetHellyBound (Fin r → ZMod p) r :=
    (AddGroup.hasCosetHellyBound_cosetHellyDim (Fin r → ZMod p)).mono (by omega)
  let σ : (Fin r → ZMod p) →+ ZMod p :=
    { toFun := fun v ↦ ∑ k : Fin r, v k, map_zero' := by simp,
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] }
  let e₀ : Fin r → ZMod p := Pi.single ⟨0, hr⟩ 1
  let C : Fin (r + 1) → Set (Fin r → ZMod p) :=
    Fin.lastCases (e₀ +ᵥ (σ.ker : Set (Fin r → ZMod p)))
      fun i ↦ ((Pi.evalAddMonoidHom (fun _ : Fin r ↦ ZMod p) i).ker : Set (Fin r → ZMod p))
  have hC : ∀ j, AddGroup.IsCoset (C j) := fun j ↦
    Fin.lastCases (by simp [C]) (fun _ ↦ by simp [C]) j
  have hmem_last : ∀ v : Fin r → ZMod p, v ∈ C (Fin.last r) ↔ ∑ k : Fin r, v k = 1 := fun v ↦ by
    simp only [C, Fin.lastCases_last, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_neg, σ, e₀, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    have he₀ : ∑ k : Fin r, Pi.single (M := fun _ : Fin r ↦ ZMod p) ⟨0, hr⟩ (1 : ZMod p) k = 1 :=
      by simp
    rw [he₀, neg_add_eq_zero, eq_comm]
  have hmem_cast : ∀ (i : Fin r) (v : Fin r → ZMod p), v ∈ C i.castSucc ↔ v i = 0 :=
    fun i v ↦ by simp [C]
  have hs : ∀ s : Finset (Fin (r + 1)), s.card ≤ r → (⋂ j ∈ s, C j).Nonempty := fun s hsc ↦ by
    have hs_ne : s ≠ Finset.univ := fun hu ↦ by
      rw [hu, Finset.card_univ, Fintype.card_fin] at hsc; omega
    have hex : ∃ j₀ : Fin (r + 1), j₀ ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_of_forall hall)
    rcases hex with ⟨j₀, hj₀⟩
    refine Fin.lastCases (motive := fun j₀ ↦ j₀ ∉ s → (⋂ j ∈ s, C j).Nonempty) ?_ ?_ j₀ hj₀
    · intro hlast; refine ⟨0, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      refine Fin.lastCases (fun hj' ↦ (hlast hj').elim) (fun i _ ↦ ?_) j hj
      rw [hmem_cast]; rfl
    · intro i₀ hi₀; let w : Fin r → ZMod p := Pi.single i₀ 1
      refine ⟨w, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      refine Fin.lastCases (fun _ ↦ by rw [hmem_last]; simp [w]) (fun i hi ↦ ?_) j hj
      rw [hmem_cast]; simp [w, Pi.single_eq_of_ne (fun h : i = i₀ ↦ hi₀ (h ▸ hi))]
  obtain ⟨v, hv⟩ := hhelly.nonempty_iInter hC hs
  have hv0 : ∀ i : Fin r, v i = 0 := fun i ↦
    (hmem_cast i v).mp (Set.mem_iInter.mp hv i.castSucc)
  have hv1 : ∑ k : Fin r, v k = 1 := (hmem_last v).mp (Set.mem_iInter.mp hv (Fin.last r))
  simp only [hv0, Finset.sum_const_zero] at hv1
  exact zero_ne_one hv1

/-- **Exact Coset Helly Dimension of Finite Abelian Groups (Domokos--Szabó)**: for every finite
additive abelian group $G$, $\kappa(G) = 1 + \mathrm{rk}(G)$. -/
theorem cosetHellyDim_eq_one_add_rank (G : Type*) [AddCommGroup G] [Finite G] :
    AddGroup.cosetHellyDim G = 1 + AddGroup.rank G := by
  refine le_antisymm
    (AddGroup.cosetHellyDim_le_of_hasCosetHellyBound (hasCosetHellyBound_one_add_rank G)) ?_
  set r := AddGroup.rank G
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · rw [hr0, add_zero]; exact AddGroup.one_le_cosetHellyDim G
  · obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
    set d := invariantFactors G
    have hd := isInvariantFactorChain_invariantFactors G
    have hr_len : d.length = r := (rank_eq_length_invariantFactors G).symm
    have hd_pos : 0 < d.length := hr_len ▸ hr_pos
    let p := Nat.minFac d[0]
    have hp : p.Prime := Nat.minFac_prime (ne_of_gt (hd.one_lt (List.getElem_mem hd_pos)))
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp_dvd : ∀ i : Fin d.length, p ∣ d[i] := fun i ↦ dvd_trans (Nat.minFac_dvd d[0])
      (hd.dvd_of_le (i := ⟨0, hd_pos⟩) (j := i) (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    let π : (∀ i : Fin d.length, ZMod d[i]) →+ (Fin d.length → ZMod p) :=
      { toFun := fun f i ↦ ZMod.castHom (hp_dvd i) (ZMod p) (f i)
        map_zero' := funext fun i ↦ map_zero (ZMod.castHom (hp_dvd i) (ZMod p))
        map_add' := fun f g ↦ funext fun i ↦ map_add _ (f i) (g i) }
    have hπ_surj : Function.Surjective π := fun v ↦
      ⟨fun i ↦ (ZMod.castHom_surjective (hp_dvd i) (v i)).choose,
        funext fun i ↦ (ZMod.castHom_surjective (hp_dvd i) (v i)).choose_spec⟩
    have hlow := (one_add_le_cosetHellyDim_pi_zmod_prime hp hd_pos).trans
      (AddGroup.cosetHellyDim_le_of_surjective (f := π.comp e.toAddMonoidHom)
        (hπ_surj.comp e.surjective))
    rwa [hr_len] at hlow

end MainTheorem

end AddCommGroup

/-! ### 6. Multiplicative counterparts, cyclic characterization, and concrete examples -/

namespace CommGroup

private lemma isCoset_additive_iff {G : Type*} [Group G] {C : Set G} :
    Group.IsCoset C ↔ AddGroup.IsCoset (Additive.toMul ⁻¹' C) := by
  rw [Group.isCoset_iff, AddGroup.isCoset_iff]
  refine ⟨fun ⟨g, H, hC⟩ ↦ ⟨Additive.ofMul g, Subgroup.toAddSubgroup H, ?_⟩,
    fun ⟨x, H, hC⟩ ↦ ⟨Additive.toMul x, Subgroup.toAddSubgroup.symm H, ?_⟩⟩
  · subst hC; ext x; rfl
  · ext g; exact Set.ext_iff.mp hC (Additive.ofMul g)

private lemma hasCosetHellyBound_additive_iff (G : Type*) [Group G] {d : ℕ} :
    Group.HasCosetHellyBound G d ↔ AddGroup.HasCosetHellyBound (Additive G) d := by
  rw [Group.hasCosetHellyBound_iff, AddGroup.hasCosetHellyBound_iff]
  refine ⟨fun ⟨hd, hG⟩ ↦ ⟨hd, fun n C hC hempty ↦ ?_⟩,
    fun ⟨hd, hA⟩ ↦ ⟨hd, fun n C hC hempty ↦ ?_⟩⟩
  · obtain ⟨s, hs, hse⟩ := hG n (fun i ↦ Additive.ofMul ⁻¹' C i)
      (fun i ↦ isCoset_additive_iff.mpr (hC i))
      (by rw [← Set.preimage_iInter, hempty, Set.preimage_empty])
    exact ⟨s, hs, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Set.notMem_empty (Additive.toMul x)
      (hse ▸ Set.mem_iInter₂.mpr fun i hi ↦ (Set.mem_iInter₂.mp hx) i hi)⟩
  · obtain ⟨s, hs, hse⟩ := hA n (fun i ↦ Additive.toMul ⁻¹' C i)
      (fun i ↦ isCoset_additive_iff.mp (hC i))
      (by rw [← Set.preimage_iInter, hempty, Set.preimage_empty])
    exact ⟨s, hs, Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ Set.notMem_empty (Additive.ofMul g)
      (hse ▸ Set.mem_iInter₂.mpr fun i hi ↦ (Set.mem_iInter₂.mp hg) i hi)⟩

private lemma cosetHellyDim_additive_eq (G : Type*) [Group G] :
    AddGroup.cosetHellyDim (Additive G) = Group.cosetHellyDim G := by
  simp only [Group.cosetHellyDim_def, AddGroup.cosetHellyDim_def, hasCosetHellyBound_additive_iff G]

/-- **Domokos--Szabó upper bound (multiplicative)**: every finite commutative group $G$ satisfies
the $(1 + \mathrm{rk}(G))$-Helly property for cosets. -/
theorem hasCosetHellyBound_one_add_rank (G : Type*) [CommGroup G] [Finite G] :
    Group.HasCosetHellyBound G (1 + Group.rank G) := by
  have hrk : AddGroup.rank (Additive G) = Group.rank G := by
    rw [AddCommGroup.rank_eq_length_invariantFactors, rank_eq_length_invariantFactors,
      invariantFactors_def]
  rw [hasCosetHellyBound_additive_iff, ← hrk]
  exact AddCommGroup.hasCosetHellyBound_one_add_rank (Additive G)

/-- **Exact Coset Helly Dimension of Finite Abelian Groups (multiplicative)**: for every finite
commutative group $G$, $\kappa(G) = 1 + \mathrm{rk}(G)$. -/
theorem cosetHellyDim_eq_one_add_rank (G : Type*) [CommGroup G] [Finite G] :
    Group.cosetHellyDim G = 1 + Group.rank G := by
  rw [← cosetHellyDim_additive_eq, AddCommGroup.cosetHellyDim_eq_one_add_rank,
    AddCommGroup.rank_eq_length_invariantFactors, rank_eq_length_invariantFactors,
    invariantFactors_def]

/-- A finite multiplicative abelian group $G$ is cyclic if and only if $\kappa(G) \le 2$. -/
theorem cosetHellyDim_le_two_iff_isCyclic {G : Type*} [CommGroup G] [Finite G] :
    Group.cosetHellyDim G ≤ 2 ↔ IsCyclic G := by
  rw [cosetHellyDim_eq_one_add_rank G, rank_eq_length_invariantFactors G,
    isCyclic_iff_length_invariantFactors_le_one]; omega

end CommGroup

namespace AddCommGroup

/-- A finite additive abelian group $G$ is cyclic if and only if $\kappa(G) \le 2$. -/
theorem cosetHellyDim_le_two_iff_isAddCyclic {G : Type*} [AddCommGroup G] [Finite G] :
    AddGroup.cosetHellyDim G ≤ 2 ↔ IsAddCyclic G := by
  rw [cosetHellyDim_eq_one_add_rank G, rank_eq_length_invariantFactors G,
    isAddCyclic_iff_length_invariantFactors_le_one]; omega

end AddCommGroup

attribute [to_additive existing AddCommGroup.hasCosetHellyBound_one_add_rank]
  CommGroup.hasCosetHellyBound_one_add_rank
attribute [to_additive existing AddCommGroup.cosetHellyDim_eq_one_add_rank]
  CommGroup.cosetHellyDim_eq_one_add_rank
attribute [to_additive existing] CommGroup.cosetHellyDim_le_two_iff_isCyclic

/-- Every nontrivial finite cyclic group $G$ has coset Helly dimension $2$. -/
theorem IsCyclic.cosetHellyDim_eq_two (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]
    [Nontrivial G] : Group.cosetHellyDim G = 2 := by
  rw [CommGroup.cosetHellyDim_eq_one_add_rank G, CommGroup.rank_eq_length_invariantFactors G,
    CommGroup.invariantFactors_eq_singleton_card_of_isCyclic, List.length_singleton]

/-- Every nontrivial finite additive cyclic group $G$ has coset Helly dimension $2$. -/
theorem IsAddCyclic.cosetHellyDim_eq_two (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G]
    [Nontrivial G] : AddGroup.cosetHellyDim G = 2 := by
  rw [AddCommGroup.cosetHellyDim_eq_one_add_rank G, AddCommGroup.rank_eq_length_invariantFactors G,
    AddCommGroup.invariantFactors_eq_singleton_card_of_isAddCyclic, List.length_singleton]

attribute [to_additive existing] IsCyclic.cosetHellyDim_eq_two

namespace AddCommGroup

section Examples

/-- In $\mathbb{Z}/3\mathbb{Z}$, `{0}` is a coset while `{0, 1}` is a nonempty non-coset. -/
theorem exists_nontrivial_isCoset_and_not_isCoset :
    Nontrivial (ZMod 3) ∧ AddGroup.IsCoset ({0} : Set (ZMod 3)) ∧
      ({0, 1} : Set (ZMod 3)).Nonempty ∧ ¬ AddGroup.IsCoset ({0, 1} : Set (ZMod 3)) := by
  refine ⟨inferInstance, AddGroup.isCoset_singleton 0, ⟨0, by simp⟩, fun h ↦ ?_⟩
  rcases AddGroup.isCoset_iff.mp h with ⟨x, H, hH⟩
  have h0 : -x + 0 ∈ H := by
    have hmem : (0 : ZMod 3) ∈ ({0, 1} : Set (ZMod 3)) := by simp
    rwa [hH] at hmem
  have h1 : -x + 1 ∈ H := by
    have hmem : (1 : ZMod 3) ∈ ({0, 1} : Set (ZMod 3)) := by simp
    rwa [hH] at hmem
  have h1H : (1 : ZMod 3) ∈ H := by simpa using H.add_mem (by simpa using H.neg_mem h0 : x ∈ H) h1
  have h2mem : (2 : ZMod 3) ∈ ({0, 1} : Set (ZMod 3)) := by
    rw [hH]; change -x + 2 ∈ H
    exact (by ring : (-x + 1) + 1 = -x + (2 : ZMod 3)) ▸ H.add_mem h1 h1H
  revert h2mem; decide

/-- Concrete evaluation $\kappa(\mathbb{Z}/6\mathbb{Z}) = 2$. -/
theorem cosetHellyDim_zmod_six : AddGroup.cosetHellyDim (ZMod 6) = 2 := by
  rw [cosetHellyDim_eq_one_add_rank, rank_eq_length_invariantFactors, invariantFactors_zmod_six]
  rfl

/-- Concrete evaluation $\kappa(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}) = 3$. -/
theorem cosetHellyDim_zmod_two_prod_zmod_six :
    AddGroup.cosetHellyDim (ZMod 2 × ZMod 6) = 3 := by
  rw [cosetHellyDim_eq_one_add_rank, rank_eq_length_invariantFactors,
    invariantFactors_zmod_two_prod_zmod_six]; rfl

/-- The nontrivial group $\mathbb{Z}/6\mathbb{Z}$ satisfies the $2$-Helly property for cosets. -/
theorem hasCosetHellyBound_zmod_six_two :
    Nontrivial (ZMod 6) ∧ AddGroup.HasCosetHellyBound (ZMod 6) 2 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  exact ⟨inferInstance, AddGroup.cosetHellyDim_le_iff.mp (le_of_eq cosetHellyDim_zmod_six)⟩

/-- The nontrivial group $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ does not satisfy
the $2$-Helly property for cosets. -/
theorem not_hasCosetHellyBound_zmod_two_prod_zmod_six_two :
    Nontrivial (ZMod 2 × ZMod 6) ∧ ¬ AddGroup.HasCosetHellyBound (ZMod 2 × ZMod 6) 2 :=
  ⟨inferInstance, fun h ↦ by
    have hle := AddGroup.cosetHellyDim_le_of_hasCosetHellyBound h
    rw [cosetHellyDim_zmod_two_prod_zmod_six] at hle; omega⟩

end Examples

end AddCommGroup

end
