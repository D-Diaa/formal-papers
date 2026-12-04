module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Separating Hash Families and Perfect Hash Families

Foundational definitions, structural properties, and classical extremal bounds for separating hash
families (SHFs) and perfect hash families (PHFs) over arbitrary row index types and alphabets.

A hash family of length `N` over an alphabet `α` with pairwise distinct columns is modeled
canonically as a finite set `F : Finset (ι → α)` of columns (codewords). We also establish
equivalences with injective column-indexed families `f : X → ι → α`.

## Main definitions

* `PaperLib.HashFamily.RowSeparates`: row `i` separates a tuple `C` of column sets when distinct
  parts take disjoint symbol sets in row `i`.
* `PaperLib.HashFamily.IsSeparatingHashFamily`: separating hash family of weight type `w`.
* `PaperLib.HashFamily.IsPerfectHashFamily`: `t`-perfect hash family (`t`-PHF).
* `PaperLib.HashFamily.maxSeparatingSize`, `PaperLib.HashFamily.maxPerfectSize`: extremal maximum
  universe sizes `C(N, q, w)` and `p_t(N, q)`.

## Main results

* `PaperLib.HashFamily.isSeparatingHashFamily_const_one_iff`: equivalence between `{1, …, 1}`-SHFs
  and `t`-PHFs.
* `PaperLib.HashFamily.IsPerfectHashFamily.isSeparatingHashFamily`: every `u`-PHF is an SHF of any
  type summing to `u`.
* `PaperLib.HashFamily.maxSeparatingSize_le_pred_mul_pow` and
  `PaperLib.HashFamily.maxSeparatingSize_le_besz`: the peeling upper bound and the
  Blackburn--Etzion--Stinson--Zaverucha (BESZ) upper bound.
* `PaperLib.HashFamily.blackburn_lower_bound`: Blackburn's probabilistic lower bound on
  `p_u(N, q)`.
* `PaperLib.HashFamily.classical_bounds`: combined lower and upper bounds on `C(N, q, w)` for
  sufficiently large `q`.

## References

* D. R. Stinson, R. Wei, and K. Chen, *On generalized separating hash families*, J. Combin. Theory
  Ser. A **115** (2008), 105–120, doi:10.1016/j.jcta.2007.04.005.
* S. R. Blackburn, T. Etzion, D. R. Stinson, and G. M. Zaverucha, *A bound on the size of
  separating hash families*, J. Combin. Theory Ser. A **115** (2008), 1246–1256,
  doi:10.1016/j.jcta.2008.01.009.
* M. L. Fredman, J. Komlós, and E. Szemerédi, *Storing a sparse table with O(1) worst case access
  time*, J. ACM **31** (1984), 538–544, doi:10.1145/828.1884.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008, doi:10.1002/9780470277331.
-/

public section

open Finset Function

namespace PaperLib.HashFamily

/-! ### Row separation, separating hash families, and perfect hash families -/

section CoreDefs

variable {ι α κ : Type*}

/-- Row `i` separates a tuple `C` of column sets if elements from distinct parts never agree in
row `i`. -/
def RowSeparates (i : ι) (C : κ → Finset (ι → α)) : Prop :=
  ∀ ⦃a b : κ⦄, a ≠ b → ∀ c₁ ∈ C a, ∀ c₂ ∈ C b, c₁ i ≠ c₂ i

/-- Unfolding lemma for `PaperLib.HashFamily.RowSeparates`. -/
theorem rowSeparates_def (i : ι) (C : κ → Finset (ι → α)) :
    RowSeparates i C ↔ ∀ ⦃a b : κ⦄, a ≠ b → ∀ c₁ ∈ C a, ∀ c₂ ∈ C b, c₁ i ≠ c₂ i :=
  Iff.rfl

/-- `RowSeparates i C` holds iff the image symbol sets `(fun c ↦ c i) '' C k` are pairwise
disjoint. -/
theorem rowSeparates_iff_pairwise_disjoint_setImage (i : ι) (C : κ → Finset (ι → α)) :
    RowSeparates i C ↔
      Pairwise (Disjoint on fun k ↦ (fun c : ι → α ↦ c i) '' (C k : Set (ι → α))) := by
  refine ⟨fun h a b hab ↦ Set.disjoint_left.mpr ?_, fun h a b hab c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
  · rintro _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, hc⟩; exact h hab c₁ hc₁ c₂ hc₂ hc.symm
  · exact Set.disjoint_left.mp (h hab) ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, hEq.symm⟩

/-- `RowSeparates i C` holds iff the `Finset` images `(C k).image (fun c ↦ c i)` are pairwise
disjoint. -/
theorem rowSeparates_iff_pairwise_disjoint_image [DecidableEq α] (i : ι)
    (C : κ → Finset (ι → α)) :
    RowSeparates i C ↔ Pairwise (Disjoint on fun k ↦ (C k).image (fun c ↦ c i)) := by
  refine ⟨fun h a b hab ↦ Finset.disjoint_left.mpr ?_, fun h a b hab c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
  · intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨c₂, hc₂, hc⟩
    exact h hab c₁ hc₁ c₂ hc₂ hc.symm
  · exact Finset.disjoint_left.mp (h hab) (Finset.mem_image_of_mem _ hc₁)
      (Finset.mem_image.mpr ⟨c₂, hc₂, hEq.symm⟩)

/-- A finite set `F` of columns is a separating hash family of weight type `w` if every pairwise
disjoint tuple of subsets `C k ⊆ F` with `#(C k) = w k` is separated by some row. -/
def IsSeparatingHashFamily (F : Finset (ι → α)) (w : κ → ℕ) : Prop :=
  ∀ C : κ → Finset (ι → α), (∀ k, C k ⊆ F) → (∀ k, (C k).card = w k) →
    Pairwise (Disjoint on C) → ∃ i : ι, RowSeparates i C

/-- Unfolding lemma for `PaperLib.HashFamily.IsSeparatingHashFamily`. -/
theorem isSeparatingHashFamily_def (F : Finset (ι → α)) (w : κ → ℕ) :
    IsSeparatingHashFamily F w ↔
      ∀ C : κ → Finset (ι → α), (∀ k, C k ⊆ F) → (∀ k, (C k).card = w k) →
        Pairwise (Disjoint on C) → ∃ i : ι, RowSeparates i C :=
  Iff.rfl

/-- Being a separating hash family is downward closed under taking subfamilies. -/
theorem IsSeparatingHashFamily.mono {F F' : Finset (ι → α)} {w : κ → ℕ}
    (hF : IsSeparatingHashFamily F w) (hsub : F' ⊆ F) :
    IsSeparatingHashFamily F' w :=
  fun C hC hcard hdisj ↦ hF C (fun k ↦ (hC k).trans hsub) hcard hdisj

/-- The empty hash family is separating whenever at least one weight is positive or the row index
type is nonempty. -/
theorem isSeparatingHashFamily_empty {w : κ → ℕ} (h : (∃ k, 0 < w k) ∨ Nonempty ι) :
    IsSeparatingHashFamily (∅ : Finset (ι → α)) w := by
  intro C hC hcard _
  rcases h with ⟨k, hk⟩ | hni
  · have hCk : C k = ∅ := Finset.subset_empty.mp (hC k)
    have := hcard k; rw [hCk, Finset.card_empty] at this; omega
  · rcases hni with ⟨i⟩
    exact ⟨i, fun a _ _ c₁ hc₁ _ _ _ ↦ False.elim (Finset.notMem_empty c₁ (hC a hc₁))⟩

/-- A finite set `F` of columns is a `t`-perfect hash family (`t`-PHF) if every `t`-element subset
of `F` has a row where its `t` entries are pairwise distinct. -/
def IsPerfectHashFamily (F : Finset (ι → α)) (t : ℕ) : Prop :=
  ∀ S ⊆ F, S.card = t → ∃ i : ι, Set.InjOn (fun c ↦ c i) (S : Set (ι → α))

/-- Unfolding lemma for `PaperLib.HashFamily.IsPerfectHashFamily`. -/
theorem isPerfectHashFamily_def (F : Finset (ι → α)) (t : ℕ) :
    IsPerfectHashFamily F t ↔
      ∀ S ⊆ F, S.card = t → ∃ i : ι, Set.InjOn (fun c ↦ c i) (S : Set (ι → α)) :=
  Iff.rfl

/-- Being a `t`-perfect hash family is downward closed under taking subfamilies. -/
theorem IsPerfectHashFamily.mono {F F' : Finset (ι → α)} {t : ℕ}
    (hF : IsPerfectHashFamily F t) (hsub : F' ⊆ F) :
    IsPerfectHashFamily F' t :=
  fun S hS hcard ↦ hF S (hS.trans hsub) hcard

/-- The empty hash family is a `t`-PHF whenever `0 < t` or the row index type is nonempty. -/
theorem isPerfectHashFamily_empty {t : ℕ} (h : 0 < t ∨ Nonempty ι) :
    IsPerfectHashFamily (∅ : Finset (ι → α)) t := by
  intro S hS hcard
  rcases h with ht | hni
  · rw [Finset.subset_empty.mp hS, Finset.card_empty] at hcard; omega
  · rcases hni with ⟨i⟩
    exact ⟨i, fun c₁ hc₁ _ _ _ ↦ False.elim (Finset.notMem_empty c₁ (hS hc₁))⟩

/-- A separating hash family of all-ones type `{1, …, 1}` of length `t` is equivalent to a
`t`-perfect hash family. -/
@[simp, grind =]
theorem isSeparatingHashFamily_const_one_iff (F : Finset (ι → α)) (t : ℕ) :
    IsSeparatingHashFamily F (fun _ : Fin t ↦ 1) ↔ IsPerfectHashFamily F t := by
  classical
  constructor
  · intro hF S hS hcard
    let e : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcard)).symm
    let C : Fin t → Finset (ι → α) := fun k ↦ {(e k : ι → α)}
    have hCdisj : Pairwise (Disjoint on C) := fun a b hab ↦ by
      rw [Function.onFun, Finset.disjoint_singleton]
      exact fun hEq ↦ hab (e.injective (Subtype.ext hEq))
    obtain ⟨i, hi⟩ := hF C (fun k ↦ Finset.singleton_subset_iff.mpr (hS (e k).2))
      (fun k ↦ Finset.card_singleton _) hCdisj
    refine ⟨i, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
    by_contra hne
    have hab : e.symm ⟨c₁, hc₁⟩ ≠ e.symm ⟨c₂, hc₂⟩ := fun h ↦
      hne (by simpa using congrArg Subtype.val (congrArg e h))
    exact hi hab c₁ (by simp [C]) c₂ (by simp [C]) hEq
  · intro hF C hC hcard hdisj
    choose x hx using fun k ↦ Finset.card_eq_one.mp (hcard k)
    have hx_inj : Function.Injective x := fun a b hEq ↦ by
      by_contra hab
      have hdis := hdisj hab
      rw [Function.onFun, hx a, hx b, Finset.disjoint_singleton] at hdis
      exact hdis hEq
    let S : Finset (ι → α) := Finset.univ.image x
    have hSsub : S ⊆ F := fun c hc ↦ by
      rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
      exact hC k (by simp [hx k])
    have hScard : S.card = t := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi⟩ := hF S hSsub hScard
    refine ⟨i, fun a b hab c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
    rw [hx a, Finset.mem_singleton] at hc₁; rw [hx b, Finset.mem_singleton] at hc₂
    subst hc₁; subst hc₂
    exact hab (hx_inj (hi (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hEq))

/-- Every `u`-perfect hash family is a separating hash family of any finite type whose weights sum
to `u`. -/
theorem IsPerfectHashFamily.isSeparatingHashFamily [Fintype κ] {F : Finset (ι → α)} {u : ℕ}
    {w : κ → ℕ} (hF : IsPerfectHashFamily F u) (hw : ∑ k, w k = u) :
    IsSeparatingHashFamily F w := by
  classical
  intro C hC hcard hdisj
  let S : Finset (ι → α) := Finset.univ.biUnion C
  have hSsub : S ⊆ F := fun c hc ↦ by
    rcases Finset.mem_biUnion.mp hc with ⟨k, _, hck⟩; exact hC k hck
  have hScard : S.card = u := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]; simp [hcard, hw]
  obtain ⟨i, hi⟩ := hF S hSsub hScard
  refine ⟨i, fun a b hab c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
  have hEqc : c₁ = c₂ := hi (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hc₁⟩)
    (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hc₂⟩) hEq
  subst hEqc; exact Finset.disjoint_left.mp (hdisj hab) hc₁ hc₂

/-- Equivalence between `IsSeparatingHashFamily` on the image of an injective column-indexed family
`f : X → ι → α` and the indexed formulation on `s : Finset X`. -/
theorem isSeparatingHashFamily_image_iff {X : Type*} [DecidableEq (ι → α)]
    {s : Finset X} {f : X → ι → α} (hf : Set.InjOn f (s : Set X)) (w : κ → ℕ) :
    IsSeparatingHashFamily (s.image f) w ↔
      ∀ D : κ → Finset X, (∀ k, D k ⊆ s) → (∀ k, (D k).card = w k) →
        Pairwise (Disjoint on D) →
        ∃ i : ι, ∀ ⦃a b : κ⦄, a ≠ b → ∀ x₁ ∈ D a, ∀ x₂ ∈ D b, f x₁ i ≠ f x₂ i := by
  classical
  constructor
  · intro hF D hD hcard hdisj
    have hCdisj : Pairwise (Disjoint on fun k ↦ (D k).image f) := fun a b hab ↦
      Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
        rcases Finset.mem_image.mp hc₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hc₂ with ⟨x₂, hx₂, hEq⟩
        exact Finset.disjoint_left.mp (hdisj hab) hx₁ ((hf (hD b hx₂) (hD a hx₁) hEq) ▸ hx₂)
    obtain ⟨i, hi⟩ := hF (fun k ↦ (D k).image f) (fun k ↦ Finset.image_subset_image (hD k))
      (fun k ↦ by rw [Finset.card_image_of_injOn (hf.mono (by exact_mod_cast hD k)), hcard k])
      hCdisj
    exact ⟨i, fun a b hab x₁ hx₁ x₂ hx₂ ↦
      hi hab (f x₁) (Finset.mem_image_of_mem f hx₁) (f x₂) (Finset.mem_image_of_mem f hx₂)⟩
  · intro hD C hC hcard hdisj
    let D : κ → Finset X := fun k ↦ s.filter (fun x ↦ f x ∈ C k)
    have hDimg : ∀ k, (D k).image f = C k := fun k ↦ by
      ext c; simp only [D, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hfx⟩, h⟩ ↦ h ▸ hfx, fun hc ↦ by
        rcases Finset.mem_image.mp (hC k hc) with ⟨x, hxs, rfl⟩; exact ⟨x, ⟨hxs, hc⟩, rfl⟩⟩
    have hDsub : ∀ k, D k ⊆ s := fun k ↦ Finset.filter_subset _ _
    have hDcard : ∀ k, (D k).card = w k := fun k ↦ by
      have h1 := Finset.card_image_of_injOn (hf.mono (by exact_mod_cast hDsub k))
      rw [hDimg k] at h1; rw [← h1, hcard k]
    have hDdisj : Pairwise (Disjoint on D) := fun a b hab ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Finset.disjoint_left.mp (hdisj hab)
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    obtain ⟨i, hi⟩ := hD D hDsub hDcard hDdisj
    refine ⟨i, fun a b hab c₁ hc₁ c₂ hc₂ ↦ ?_⟩
    rw [← hDimg a] at hc₁; rw [← hDimg b] at hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨x₂, hx₂, rfl⟩
    exact hi hab x₁ hx₁ x₂ hx₂

/-- Equivalence between `IsPerfectHashFamily` on the image of an injective column-indexed family
`f : X → ι → α` and the indexed formulation on `s : Finset X`. -/
theorem isPerfectHashFamily_image_iff {X : Type*} [DecidableEq (ι → α)]
    {s : Finset X} {f : X → ι → α} (hf : Set.InjOn f (s : Set X)) (t : ℕ) :
    IsPerfectHashFamily (s.image f) t ↔
      ∀ S ⊆ s, S.card = t → ∃ i : ι, Set.InjOn (fun x ↦ f x i) (S : Set X) := by
  classical
  constructor
  · intro hF S hS hcard
    have himgCard : (S.image f).card = t := by
      rw [Finset.card_image_of_injOn (hf.mono (by exact_mod_cast hS)), hcard]
    obtain ⟨i, hi⟩ := hF (S.image f) (Finset.image_subset_image hS) himgCard
    exact ⟨i, fun x₁ hx₁ x₂ hx₂ hEq ↦ hf (hS hx₁) (hS hx₂)
      (hi (Finset.mem_image_of_mem f hx₁) (Finset.mem_image_of_mem f hx₂) hEq)⟩
  · intro hS T hT hcard
    let S : Finset X := s.filter (fun x ↦ f x ∈ T)
    have hSimg : S.image f = T := by
      ext c; simp only [S, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hfx⟩, h⟩ ↦ h ▸ hfx, fun hc ↦ by
        rcases Finset.mem_image.mp (hT hc) with ⟨x, hxs, rfl⟩; exact ⟨x, ⟨hxs, hc⟩, rfl⟩⟩
    have hSsub : S ⊆ s := Finset.filter_subset _ _
    have hScard : S.card = t := by
      have h1 := Finset.card_image_of_injOn (hf.mono (by exact_mod_cast hSsub))
      rw [hSimg] at h1; rw [← h1, hcard]
    obtain ⟨i, hi⟩ := hS S hSsub hScard
    refine ⟨i, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
    rw [Finset.mem_coe, ← hSimg] at hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨x₂, hx₂, rfl⟩
    exact congrArg f (hi hx₁ hx₂ hEq)

end CoreDefs

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness on a nontrivial domain: the three constant words in `Fin 2 → Fin 3` form a
`3`-perfect hash family. -/
theorem exists_isPerfectHashFamily_nontrivial :
    ∃ F : Finset (Fin 2 → Fin 3), 2 ≤ F.card ∧ IsPerfectHashFamily F 3 := by
  let F : Finset (Fin 2 → Fin 3) := Finset.univ.image (fun a : Fin 3 ↦ fun _ : Fin 2 ↦ a)
  refine ⟨F, ?_, fun S hS _ ↦ ⟨0, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩⟩
  · rw [Finset.card_image_of_injective _ (fun a b h ↦ congrFun h 0), Finset.card_univ,
      Fintype.card_fin]
    omega
  · rcases Finset.mem_image.mp (hS hc₁) with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp (hS hc₂) with ⟨a₂, _, rfl⟩
    have ha : a₁ = a₂ := hEq; subst ha; rfl

/-- Negative witness on a nontrivial domain: all four words in `Fin 2 → Fin 2` do not form a
`3`-perfect hash family. -/
theorem exists_not_isPerfectHashFamily_nontrivial :
    ∃ F : Finset (Fin 2 → Fin 2), 2 ≤ F.card ∧ ¬ IsPerfectHashFamily F 3 := by
  refine ⟨Finset.univ, by decide, fun hF ↦ ?_⟩
  let S : Finset (Fin 2 → Fin 2) := {fun _ ↦ 0, fun _ ↦ 1, fun i ↦ if i = 0 then 0 else 1}
  have hScard : S.card = 3 := by decide
  obtain ⟨i, hi⟩ := hF S (Finset.subset_univ S) hScard
  have hle : S.card ≤ Fintype.card (Fin 2) := by
    calc S.card = (S.image (fun c ↦ c i)).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin 2) := Finset.card_univ
  rw [hScard, Fintype.card_fin] at hle; omega

/-- Positive witness on a nontrivial domain for `IsSeparatingHashFamily` of type `{1, 2}`. -/
theorem exists_isSeparatingHashFamily_nontrivial :
    ∃ F : Finset (Fin 2 → Fin 3), 2 ≤ F.card ∧ IsSeparatingHashFamily F ![1, 2] := by
  obtain ⟨F, hcard, hphf⟩ := exists_isPerfectHashFamily_nontrivial
  exact ⟨F, hcard, hphf.isSeparatingHashFamily (by decide)⟩

/-- Negative witness on a nontrivial domain for `IsSeparatingHashFamily` of type `{1, 2}`. -/
theorem exists_not_isSeparatingHashFamily_nontrivial :
    ∃ F : Finset (Fin 2 → Fin 2), 2 ≤ F.card ∧ ¬ IsSeparatingHashFamily F ![1, 2] := by
  refine ⟨Finset.univ, by decide, fun hF ↦ ?_⟩
  let c00 : Fin 2 → Fin 2 := fun _ ↦ 0
  let c01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let c10 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  let C : Fin 2 → Finset (Fin 2 → Fin 2) := ![{c00}, {c01, c10}]
  have hCcard : ∀ k, (C k).card = ![1, 2] k := fun k ↦ by
    fin_cases k
    · change ({c00} : Finset _).card = 1; rfl
    · change ({c01, c10} : Finset _).card = 2; decide
  have hCdisj : Pairwise (Disjoint on C) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · change Disjoint ({c00} : Finset _) {c01, c10}; decide
    · change Disjoint ({c01, c10} : Finset _) {c00}; decide
    · exact absurd rfl hab
  obtain ⟨i, hi⟩ := hF C (fun _ ↦ Finset.subset_univ _) hCcard hCdisj
  fin_cases i
  · exact hi (by decide : (0 : Fin 2) ≠ 1) c00 (by simp [C]) c01 (by simp [C]) (by decide)
  · exact hi (by decide : (0 : Fin 2) ≠ 1) c00 (by simp [C]) c10 (by simp [C]) (by decide)

end Witnesses

/-! ### Extremal maximum universe sizes -/

section ExtremalSizes

/-- The largest number of pairwise distinct columns in a separating hash family of length `N` over
an alphabet of size `q` with weight type `w`. -/
noncomputable def maxSeparatingSize (N q : ℕ) {s : ℕ} (w : Fin s → ℕ) : ℕ :=
  sSup {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsSeparatingHashFamily F w}

/-- Unfolding lemma for `PaperLib.HashFamily.maxSeparatingSize`. -/
theorem maxSeparatingSize_def (N q : ℕ) {s : ℕ} (w : Fin s → ℕ) :
    maxSeparatingSize N q w =
      sSup {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsSeparatingHashFamily F w} := by
  rfl

/-- Realizable universe sizes for a separating hash family are bounded above by `q ^ N`. -/
theorem bddAbove_separatingSize (N q : ℕ) {s : ℕ} (w : Fin s → ℕ) :
    BddAbove {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsSeparatingHashFamily F w} := by
  refine ⟨q ^ N, ?_⟩
  rintro n ⟨F, rfl, _⟩
  exact (Finset.card_le_card (Finset.subset_univ F)).trans (by simp)

/-- Realizable universe sizes for a separating hash family form a nonempty set whenever some weight
is positive or `0 < N`. -/
theorem nonempty_separatingSize (N q : ℕ) {s : ℕ} {w : Fin s → ℕ}
    (h : (∃ k, 0 < w k) ∨ 0 < N) :
    {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsSeparatingHashFamily F w}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, isSeparatingHashFamily_empty (h.imp id (fun hN ↦ ⟨⟨0, hN⟩⟩))⟩

/-- Every separating hash family of length `N` over `Fin q` has cardinality at most
`maxSeparatingSize N q w`. -/
theorem card_le_maxSeparatingSize {N q s : ℕ} {w : Fin s → ℕ}
    {F : Finset (Fin N → Fin q)} (hF : IsSeparatingHashFamily F w) :
    F.card ≤ maxSeparatingSize N q w :=
  le_csSup (bddAbove_separatingSize N q w) ⟨F, rfl, hF⟩

/-- The maximum universe size `maxSeparatingSize N q w` is attained by an actual separating hash
family whenever some weight is positive or `0 < N`. -/
theorem exists_card_eq_maxSeparatingSize (N q : ℕ) {s : ℕ} {w : Fin s → ℕ}
    (h : (∃ k, 0 < w k) ∨ 0 < N) :
    ∃ F : Finset (Fin N → Fin q), F.card = maxSeparatingSize N q w ∧
      IsSeparatingHashFamily F w :=
  Nat.sSup_mem (nonempty_separatingSize N q h) (bddAbove_separatingSize N q w)

/-- Characterization of lower bounds on `maxSeparatingSize N q w`. -/
theorem le_maxSeparatingSize_iff {N q s n : ℕ} {w : Fin s → ℕ}
    (h : (∃ k, 0 < w k) ∨ 0 < N) :
    n ≤ maxSeparatingSize N q w ↔
      ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsSeparatingHashFamily F w := by
  refine ⟨fun hn ↦ ?_, fun ⟨F, hcard, hF⟩ ↦ hcard ▸ card_le_maxSeparatingSize hF⟩
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_maxSeparatingSize N q h
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hn)
  exact ⟨F', hF'card, hF.mono hF'sub⟩

/-- Trivial upper bound `maxSeparatingSize N q w ≤ q ^ N`. -/
theorem maxSeparatingSize_le_pow (N q : ℕ) {s : ℕ} (w : Fin s → ℕ) :
    maxSeparatingSize N q w ≤ q ^ N := by
  by_cases hne :
      {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsSeparatingHashFamily F w}.Nonempty
  · exact csSup_le hne (fun n ⟨F, hcard, _⟩ ↦
      hcard ▸ (Finset.card_le_card (Finset.subset_univ F)).trans (by simp))
  · rw [maxSeparatingSize_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- The largest number of pairwise distinct columns in a `t`-perfect hash family of length `N` over
an alphabet of size `q`. -/
noncomputable def maxPerfectSize (N q t : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F t}

/-- Unfolding lemma for `PaperLib.HashFamily.maxPerfectSize`. -/
theorem maxPerfectSize_def (N q t : ℕ) :
    maxPerfectSize N q t =
      sSup {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F t} := by
  rfl

/-- Realizable universe sizes for a `t`-PHF are bounded above by `q ^ N`. -/
theorem bddAbove_perfectSize (N q t : ℕ) :
    BddAbove {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F t} := by
  refine ⟨q ^ N, ?_⟩
  rintro n ⟨F, rfl, _⟩
  exact (Finset.card_le_card (Finset.subset_univ F)).trans (by simp)

/-- Realizable universe sizes for a `t`-PHF form a nonempty set whenever `0 < t` or `0 < N`. -/
theorem nonempty_perfectSize (N q t : ℕ) (h : 0 < t ∨ 0 < N) :
    {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F t}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, isPerfectHashFamily_empty (h.imp id (fun hN ↦ ⟨⟨0, hN⟩⟩))⟩

/-- Every `t`-PHF of length `N` over `Fin q` has cardinality at most `maxPerfectSize N q t`. -/
theorem card_le_maxPerfectSize {N q t : ℕ} {F : Finset (Fin N → Fin q)}
    (hF : IsPerfectHashFamily F t) :
    F.card ≤ maxPerfectSize N q t :=
  le_csSup (bddAbove_perfectSize N q t) ⟨F, rfl, hF⟩

/-- The maximum universe size `maxPerfectSize N q t` is attained whenever `0 < t` or `0 < N`. -/
theorem exists_card_eq_maxPerfectSize (N q t : ℕ) (h : 0 < t ∨ 0 < N) :
    ∃ F : Finset (Fin N → Fin q), F.card = maxPerfectSize N q t ∧ IsPerfectHashFamily F t :=
  Nat.sSup_mem (nonempty_perfectSize N q t h) (bddAbove_perfectSize N q t)

/-- Characterization of lower bounds on `maxPerfectSize N q t`. -/
theorem le_maxPerfectSize_iff {N q t n : ℕ} (h : 0 < t ∨ 0 < N) :
    n ≤ maxPerfectSize N q t ↔
      ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F t := by
  refine ⟨fun hn ↦ ?_, fun ⟨F, hcard, hF⟩ ↦ hcard ▸ card_le_maxPerfectSize hF⟩
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_maxPerfectSize N q t h
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hn)
  exact ⟨F', hF'card, hF.mono hF'sub⟩

/-- Trivial upper bound `maxPerfectSize N q t ≤ q ^ N`. -/
theorem maxPerfectSize_le_pow (N q t : ℕ) :
    maxPerfectSize N q t ≤ q ^ N := by
  by_cases hne :
      {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F t}.Nonempty
  · exact csSup_le hne (fun n ⟨F, hcard, _⟩ ↦
      hcard ▸ (Finset.card_le_card (Finset.subset_univ F)).trans (by simp))
  · rw [maxPerfectSize_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- For all-ones type `{1, …, 1}` of length `t`, `maxSeparatingSize` equals `maxPerfectSize`. -/
@[simp, grind =]
theorem maxSeparatingSize_const_one_eq_maxPerfectSize (N q t : ℕ) :
    maxSeparatingSize N q (fun _ : Fin t ↦ 1) = maxPerfectSize N q t := by
  simp only [maxSeparatingSize_def, maxPerfectSize_def, isSeparatingHashFamily_const_one_iff]

/-- The maximum size of a `u`-PHF is at most the maximum size of an SHF of any type summing to
`u`. -/
theorem maxPerfectSize_le_maxSeparatingSize (N q : ℕ) {s u : ℕ} {w : Fin s → ℕ}
    (hw : ∑ k, w k = u) :
    maxPerfectSize N q u ≤ maxSeparatingSize N q w := by
  by_cases hne :
      {n : ℕ | ∃ F : Finset (Fin N → Fin q), F.card = n ∧ IsPerfectHashFamily F u}.Nonempty
  · refine csSup_le_csSup (bddAbove_separatingSize N q w) hne ?_
    rintro n ⟨F, rfl, hF⟩; exact ⟨F, rfl, hF.isSeparatingHashFamily hw⟩
  · rw [maxPerfectSize_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

end ExtremalSizes

/-! ### Monotonicity and elementary special cases -/

section MonoAndSpecial

private def extendWord {N₁ N₂ : ℕ} {α : Type*} (a₀ : α) (c : Fin N₁ → α) : Fin N₂ → α :=
  fun i ↦ if h : i.val < N₁ then c ⟨i.val, h⟩ else a₀

private lemma extendWord_injective {N₁ N₂ : ℕ} {α : Type*} (hN : N₁ ≤ N₂) (a₀ : α) :
    Function.Injective (extendWord (N₁ := N₁) (N₂ := N₂) a₀) := fun c₁ c₂ hEq ↦ by
  funext i; simpa [extendWord, i.isLt] using congrFun hEq (Fin.castLE hN i)

private lemma isSeparatingHashFamily_extendWord {N₁ N₂ s : ℕ} {α : Type*} [DecidableEq α]
    (hN : N₁ ≤ N₂) (a₀ : α) {F : Finset (Fin N₁ → α)} {w : Fin s → ℕ}
    (hF : IsSeparatingHashFamily F w) :
    IsSeparatingHashFamily (F.image (extendWord (N₂ := N₂) a₀)) w := by
  rw [isSeparatingHashFamily_image_iff (extendWord_injective hN a₀).injOn]
  intro D hD hcard hdisj
  obtain ⟨i, hi⟩ := hF D hD hcard hdisj
  exact ⟨Fin.castLE hN i, fun a b hab x₁ hx₁ x₂ hx₂ ↦ by
    simpa [extendWord, i.isLt] using hi hab x₁ hx₁ x₂ hx₂⟩

/-- Monotonicity of `maxSeparatingSize` in the length `N`, whenever `1 ≤ N₁` or `1 ≤ q`. -/
theorem maxSeparatingSize_mono_length {N₁ N₂ q s : ℕ} {w : Fin s → ℕ}
    (hN : N₁ ≤ N₂) (h : 1 ≤ N₁ ∨ 1 ≤ q) :
    maxSeparatingSize N₁ q w ≤ maxSeparatingSize N₂ q w := by
  by_cases hq : 1 ≤ q
  · by_cases hne :
        {n : ℕ | ∃ F : Finset (Fin N₁ → Fin q), F.card = n ∧ IsSeparatingHashFamily F w}.Nonempty
    · refine csSup_le_csSup (bddAbove_separatingSize N₂ q w) hne ?_
      rintro n ⟨F, rfl, hF⟩
      let a₀ : Fin q := ⟨0, hq⟩
      exact ⟨F.image (extendWord (N₂ := N₂) a₀),
        Finset.card_image_of_injective F (extendWord_injective hN a₀),
        isSeparatingHashFamily_extendWord hN a₀ hF⟩
    · rw [maxSeparatingSize_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le _
  · have hq0 : q = 0 := by omega
    have hN₁ : 1 ≤ N₁ := h.resolve_right hq
    subst hq0
    have hle : maxSeparatingSize N₁ 0 w ≤ 0 ^ N₁ := maxSeparatingSize_le_pow N₁ 0 w
    rw [Nat.zero_pow (by omega)] at hle; omega

/-- Monotonicity of `maxPerfectSize` in the length `N`, whenever `1 ≤ N₁` or `1 ≤ q`. -/
theorem maxPerfectSize_mono_length {N₁ N₂ q t : ℕ} (hN : N₁ ≤ N₂) (h : 1 ≤ N₁ ∨ 1 ≤ q) :
    maxPerfectSize N₁ q t ≤ maxPerfectSize N₂ q t := by
  rw [← maxSeparatingSize_const_one_eq_maxPerfectSize,
    ← maxSeparatingSize_const_one_eq_maxPerfectSize]
  exact maxSeparatingSize_mono_length hN h

/-- Monotonicity of `maxSeparatingSize` in the alphabet size `q`. -/
theorem maxSeparatingSize_mono_alphabet {N q₁ q₂ s : ℕ} {w : Fin s → ℕ} (hq : q₁ ≤ q₂) :
    maxSeparatingSize N q₁ w ≤ maxSeparatingSize N q₂ w := by
  by_cases hne :
      {n : ℕ | ∃ F : Finset (Fin N → Fin q₁), F.card = n ∧ IsSeparatingHashFamily F w}.Nonempty
  · refine csSup_le_csSup (bddAbove_separatingSize N q₂ w) hne ?_
    rintro n ⟨F, rfl, hF⟩
    let emb : (Fin N → Fin q₁) → (Fin N → Fin q₂) := fun c i ↦ Fin.castLE hq (c i)
    have hemb : Function.Injective emb := fun c₁ c₂ hEq ↦ by
      funext i; exact Fin.castLE_injective hq (congrFun hEq i)
    refine ⟨F.image emb, Finset.card_image_of_injective F hemb, ?_⟩
    rw [isSeparatingHashFamily_image_iff hemb.injOn]
    intro D hD hcard hdisj
    obtain ⟨i, hi⟩ := hF D hD hcard hdisj
    exact ⟨i, fun a b hab x₁ hx₁ x₂ hx₂ hEq ↦ hi hab x₁ hx₁ x₂ hx₂ (Fin.castLE_injective hq hEq)⟩
  · rw [maxSeparatingSize_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- Monotonicity of `maxPerfectSize` in the alphabet size `q`. -/
theorem maxPerfectSize_mono_alphabet {N q₁ q₂ t : ℕ} (hq : q₁ ≤ q₂) :
    maxPerfectSize N q₁ t ≤ maxPerfectSize N q₂ t := by
  rw [← maxSeparatingSize_const_one_eq_maxPerfectSize,
    ← maxSeparatingSize_const_one_eq_maxPerfectSize]
  exact maxSeparatingSize_mono_alphabet hq

/-- All distinct words of length `N` over a finite alphabet form a `2`-perfect hash family. -/
theorem isPerfectHashFamily_univ_two {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] :
    IsPerfectHashFamily (Finset.univ : Finset (ι → α)) 2 := by
  classical
  intro S _ hcard
  obtain ⟨c₁, c₂, hne, hSeq⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨i, fun x hx y hy hEq ↦ ?_⟩
  rw [hSeq] at hx hy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd hEq hi
  · exact absurd hEq.symm hi
  · rfl

/-- The maximum universe size of a `2`-PHF of length `N` over `Fin q` is `q ^ N`. -/
@[simp, grind =]
theorem maxPerfectSize_two (N q : ℕ) : maxPerfectSize N q 2 = q ^ N := by
  refine le_antisymm (maxPerfectSize_le_pow N q 2) ?_
  simpa using card_le_maxPerfectSize (isPerfectHashFamily_univ_two (ι := Fin N) (α := Fin q))

/-- For `1 ≤ N`, the `q` constant words in `Fin N → Fin q` form a `t`-PHF for every `t`. -/
theorem isPerfectHashFamily_constWords {N q : ℕ} (hN : 1 ≤ N) (t : ℕ) :
    IsPerfectHashFamily (Finset.univ.image (fun a : Fin q ↦ fun _ : Fin N ↦ a)) t := by
  intro S hS _
  refine ⟨⟨0, hN⟩, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
  rcases Finset.mem_image.mp (hS hc₁) with ⟨a₁, _, rfl⟩
  rcases Finset.mem_image.mp (hS hc₂) with ⟨a₂, _, rfl⟩
  have ha : a₁ = a₂ := hEq; subst ha; rfl

/-- For `1 ≤ N`, the constant words witness `q ≤ maxPerfectSize N q t` for every `t`. -/
theorem alphabet_le_maxPerfectSize {N q : ℕ} (hN : 1 ≤ N) (t : ℕ) :
    q ≤ maxPerfectSize N q t := by
  have h := card_le_maxPerfectSize (isPerfectHashFamily_constWords (q := q) hN t)
  rwa [Finset.card_image_of_injective _ (fun a b hab ↦ congrFun hab ⟨0, hN⟩), Finset.card_univ,
    Fintype.card_fin] at h

end MonoAndSpecial

/-! ### Peeling upper bound and BESZ bound -/

section PeelingUpperBound

private lemma ceil_div_eq_nat_div {N u : ℕ} (hN : 1 ≤ N) (hu : 2 ≤ u) :
    Nat.ceil ((N : ℝ) / ((u : ℝ) - 1)) = (N + u - 2) / (u - 1) := by
  set m : ℕ := u - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_cast : (m : ℝ) = (u : ℝ) - 1 := by
    have : (m : ℝ) + 1 = (u : ℝ) := by exact_mod_cast (by omega : m + 1 = u)
    linarith
  have hdiv : (N + u - 2) / m = (N - 1) / m + 1 := by
    have h1 : N + u - 2 = (N - 1) + m := by omega
    rw [h1, Nat.add_div_right _ (by omega)]
  have hpos_k : 1 ≤ (N + u - 2) / m := by rw [hdiv]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hmod := Nat.div_add_mod (N - 1) m
  have hlt := Nat.mod_lt (N - 1) (by omega : 0 < m)
  have hN_eq : N = m * ((N - 1) / m) + ((N - 1) % m) + 1 := by omega
  have hN_real :
      (N : ℝ) = (m : ℝ) * (((N - 1) / m : ℕ) : ℝ) + (((N - 1) % m : ℕ) : ℝ) + 1 := by
    exact_mod_cast hN_eq
  rw [← hm_cast, Nat.ceil_eq_iff (by omega)]
  constructor
  · rw [Nat.cast_sub hpos_k, Nat.cast_one, lt_div_iff₀ hm_pos, hdiv]
    push_cast
    have hrem_nonneg : (0 : ℝ) ≤ (((N - 1) % m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [div_le_iff₀ hm_pos, hdiv]
    push_cast
    have hrem_le : (((N - 1) % m : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (by omega : (N - 1) % m + 1 ≤ m)
    linarith

private lemma card_mod_block_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (j : Fin m) :
    #(Finset.univ.filter (fun i : Fin N ↦ i.val % m = j.val)) ≤ (N + m - 1) / m := by
  let B := Finset.univ.filter (fun i : Fin N ↦ i.val % m = j.val)
  let k := (N + m - 1) / m
  have hdiv_lt : ∀ i : Fin N, i.val / m < k := fun i ↦ by
    have hmul : m * (i.val / m) ≤ N - 1 := (Nat.mul_div_le i.val m).trans (by omega)
    have hle : (i.val / m + 1) * m ≤ N + m - 1 := by
      rw [mul_comm, Nat.mul_succ]; omega
    have hsucc : i.val / m + 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hle
    omega
  let f : Fin N → Fin k := fun i ↦ ⟨i.val / m, hdiv_lt i⟩
  have hf_inj : Set.InjOn f (B : Set (Fin N)) := fun i₁ hi₁ i₂ hi₂ hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
    have hq : i₁.val / m = i₂.val / m := congrArg Fin.val hEq
    have hr : i₁.val % m = i₂.val % m := hi₁.2.trans hi₂.2.symm
    ext
    have h1 := Nat.div_add_mod i₁.val m
    have h2 := Nat.div_add_mod i₂.val m
    rw [← h1, ← h2, hq, hr]
  calc B.card = (B.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

private lemma peel_blocks {N q m k : ℕ} (hq : 1 ≤ q)
    (B : Fin m → Finset (Fin N)) (hB : ∀ j, (B j).card ≤ k)
    (F : Finset (Fin N → Fin q)) :
    ∀ r (hr : r ≤ m),
      ∃ (D : Fin r → Finset (Fin N → Fin q)) (A : Finset (Fin N → Fin q)),
        A ⊆ F ∧ (∀ j, D j ⊆ F) ∧ Pairwise (Disjoint on D) ∧
        (∀ j, Disjoint (D j) A) ∧
        F.card ≤ A.card + r * q ^ k ∧
        ∀ (j : Fin r), ∀ a ∈ A, ∃ d ∈ D j,
          ∀ i ∈ B ⟨j.val, lt_of_lt_of_le j.isLt hr⟩, d i = a i := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨Fin.elim0, F, Subset.rfl, fun j ↦ j.elim0, fun a ↦ a.elim0,
      fun j ↦ j.elim0, by simp, fun j ↦ j.elim0⟩
  | succ r ih =>
    intro hr
    obtain ⟨D, A, hAF, hDF, hDdisj, hDA, hcard, hrep⟩ := ih (Nat.le_of_succ_le hr)
    let j₀ : Fin m := ⟨r, hr⟩
    let res : (Fin N → Fin q) → (B j₀ → Fin q) := fun c i ↦ c i.1
    let img : Finset (B j₀ → Fin q) := A.image res
    have himg_card : img.card ≤ q ^ k := by
      calc img.card ≤ (Finset.univ : Finset (B j₀ → Fin q)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = q ^ (B j₀).card := by simp
        _ ≤ q ^ k := Nat.pow_le_pow_right hq (hB j₀)
    let pickRep : {g // g ∈ img} → (Fin N → Fin q) :=
      fun g ↦ Classical.choose (Finset.mem_image.mp g.2)
    have hpick_mem : ∀ g, pickRep g ∈ A :=
      fun g ↦ (Classical.choose_spec (Finset.mem_image.mp g.2)).1
    have hpick_res : ∀ g, res (pickRep g) = g.1 :=
      fun g ↦ (Classical.choose_spec (Finset.mem_image.mp g.2)).2
    let Dnew : Finset (Fin N → Fin q) := img.attach.image pickRep
    have hDnew_sub : Dnew ⊆ A := fun c hc ↦ by
      rcases Finset.mem_image.mp hc with ⟨g, _, rfl⟩; exact hpick_mem g
    have hDnew_card : Dnew.card ≤ q ^ k :=
      (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans himg_card
    let Anew : Finset (Fin N → Fin q) := A \ Dnew
    let D' : Fin (r + 1) → Finset (Fin N → Fin q) :=
      fun j ↦ if hj : j.val < r then D ⟨j.val, hj⟩ else Dnew
    refine ⟨D', Anew, Finset.sdiff_subset.trans hAF, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp only [D']; split_ifs with hj
      · exact hDF ⟨j.val, hj⟩
      · exact hDnew_sub.trans hAF
    · intro a b hab; dsimp only [Function.onFun, D']; split_ifs with ha hb hb
      · exact hDdisj (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))
      · exact (hDA ⟨a.val, ha⟩).mono_right hDnew_sub
      · exact (hDA ⟨b.val, hb⟩).symm.mono_left hDnew_sub
      · exact absurd (Fin.ext (by omega)) hab
    · intro j; dsimp only [D']; split_ifs with hj
      · exact (hDA ⟨j.val, hj⟩).mono_right Finset.sdiff_subset
      · exact Finset.disjoint_sdiff
    · have hAcard : A.card = Anew.card + Dnew.card :=
        (Finset.card_sdiff_add_card_eq_card hDnew_sub).symm
      calc F.card ≤ A.card + r * q ^ k := hcard
        _ = Anew.card + Dnew.card + r * q ^ k := by rw [hAcard]
        _ ≤ Anew.card + q ^ k + r * q ^ k := by omega
        _ = Anew.card + (r + 1) * q ^ k := by ring
    · intro j a ha
      have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
      dsimp only [D']; split_ifs with hj
      · exact hrep ⟨j.val, hj⟩ a haA
      · let g : {g // g ∈ img} := ⟨res a, Finset.mem_image_of_mem res haA⟩
        refine ⟨pickRep g, Finset.mem_image_of_mem pickRep (Finset.mem_attach _ g), fun i hi ↦ ?_⟩
        have hjval : j.val = r := by
          have hj_lt : j.val < r + 1 := j.isLt
          have hj_nlt : ¬ j.val < r := hj
          omega
        have hjEq : (⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : Fin m) = j₀ := Fin.ext hjval
        have hi₀ : i ∈ B j₀ := hjEq ▸ hi
        exact congrFun (hpick_res g) ⟨i, hi₀⟩

private lemma two_le_sum_weights {s : ℕ} {w : Fin s → ℕ} (hs : 2 ≤ s) (hw : ∀ k, 1 ≤ w k) :
    2 ≤ ∑ k, w k := by
  have hsum := Finset.sum_le_sum_of_subset (f := w)
    (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin s)))
  have hne : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  rw [Finset.sum_pair hne] at hsum
  have h0 := hw ⟨0, by omega⟩; have h1 := hw ⟨1, by omega⟩; omega

/-- Sharp peeling upper bound on the maximum universe size of a separating hash family:
for `N ≥ 1`, `s ≥ 2`, `∀ k, 1 ≤ w k`, and `u = ∑ k, w k`,
`maxSeparatingSize N q w ≤ (u - 1) * q ^ ((N + u - 2) / (u - 1))`. -/
theorem maxSeparatingSize_le_pred_mul_pow {N q s : ℕ} {w : Fin s → ℕ}
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hw : ∀ k, 1 ≤ w k) :
    maxSeparatingSize N q w ≤
      ((∑ k, w k) - 1) * q ^ ((N + (∑ k, w k) - 2) / ((∑ k, w k) - 1)) := by
  classical
  set u := ∑ k, w k
  have hu2 : 2 ≤ u := two_le_sum_weights hs hw
  set m := u - 1
  have hm : 1 ≤ m := by omega
  set k := (N + m - 1) / m
  have hk_eq : (N + u - 2) / (u - 1) = k := by congr 1; omega
  rw [hk_eq]
  obtain ⟨F, hFcard, hF⟩ := exists_card_eq_maxSeparatingSize N q (w := w) (Or.inr hN)
  rw [← hFcard]
  by_contra hgt; push Not at hgt
  have hq : 1 ≤ q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    subst hqeq
    have hF0 : F.card ≤ 0 := by
      have h := Finset.card_le_card (Finset.subset_univ F)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.zero_pow (by omega : 0 < N)] at h
      exact h
    omega
  let B : Fin m → Finset (Fin N) := fun j ↦ Finset.univ.filter (fun i : Fin N ↦ i.val % m = j.val)
  have hB : ∀ j, (B j).card ≤ k := fun j ↦ card_mod_block_le hN hm j
  obtain ⟨D, A, hAF, hDF, hDdisj, hDA, hcard_le, hrep⟩ :=
    peel_blocks hq B hB F (m - 1) (Nat.sub_le m 1)
  have hA_gt : q ^ k < A.card := by
    have hm_split : m = (m - 1) + 1 := by omega
    have hmul : m * q ^ k = (m - 1) * q ^ k + q ^ k := by
      conv_lhs => rw [hm_split, add_mul, one_mul]
    have hF_gt : (m - 1) * q ^ k + q ^ k < F.card := by
      rw [← hmul]; exact hgt
    have hlt : (m - 1) * q ^ k + q ^ k < (m - 1) * q ^ k + A.card :=
      hF_gt.trans_le (by rw [add_comm]; exact hcard_le)
    exact Nat.lt_of_add_lt_add_left hlt
  let jLast : Fin m := ⟨m - 1, by omega⟩
  have hcard_lt : Fintype.card (B jLast → Fin q) < Fintype.card A := by
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hq (hB jLast)) hA_gt
  obtain ⟨⟨c₁, hc₁A⟩, ⟨c₂, hc₂A⟩, hc_ne_sub, hc_res⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun (c : A) (i : B jLast) ↦ c.1 i.1) hcard_lt
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hc_ne_sub (Subtype.ext h)
  have hc_agree : ∀ i ∈ B jLast, c₁ i = c₂ i := fun i hi ↦ congrFun hc_res ⟨i, hi⟩
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  let rem : Fin s → ℕ := fun a ↦ if a = i0 then w a - 1 else if a = i1 then w a - 1 else w a
  have hsum_rem : ∑ a : Fin s, rem a = m - 1 := by
    have hadd : (∑ a : Fin s, rem a) + 2 = ∑ a : Fin s, w a := by
      calc (∑ a : Fin s, rem a) + 2
          = (∑ a : Fin s, rem a) + (∑ a : Fin s, if a = i0 then 1 else 0) +
              (∑ a : Fin s, if a = i1 then 1 else 0) := by simp
        _ = ∑ a : Fin s, (rem a + (if a = i0 then 1 else 0) + (if a = i1 then 1 else 0)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ a : Fin s, w a := Finset.sum_congr rfl (fun a _ ↦ by
              have hwa := hw a; dsimp only [rem]; split_ifs with h0 h1
              · exact absurd (h0.symm.trans h1) hi01
              · omega
              · omega
              · omega)
    omega
  let e : (Σ a : Fin s, Fin (rem a)) ≃ Fin (m - 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum_rem])
  choose d₁ hd₁_mem hd₁_eq using fun j : Fin (m - 1) ↦ hrep j c₁ hc₁A
  choose d₂ hd₂_mem hd₂_eq using fun j : Fin (m - 1) ↦ hrep j c₂ hc₂A
  let pick : (Σ a : Fin s, Fin (rem a)) → (Fin N → Fin q) :=
    fun x ↦ if x.1 = i0 then d₂ (e x) else d₁ (e x)
  have hpick_mem : ∀ x, pick x ∈ D (e x) := fun x ↦ by
    dsimp only [pick]; split_ifs; exacts [hd₂_mem (e x), hd₁_mem (e x)]
  have hpick_inj : Function.Injective pick := fun x y hEq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hDdisj (fun h ↦ hne (e.injective h)))
      (hpick_mem x) (hEq ▸ hpick_mem y)
  have hpick_not_A : ∀ x, pick x ∉ A :=
    fun x hA ↦ Finset.disjoint_left.mp (hDA (e x)) (hpick_mem x) hA
  let C : Fin s → Finset (Fin N → Fin q) := fun a ↦
    (Finset.univ.image (fun r : Fin (rem a) ↦ pick ⟨a, r⟩)) ∪
      (if a = i0 then {c₁} else if a = i1 then {c₂} else ∅)
  have hCsub : ∀ a, C a ⊆ F := fun a c hc ↦ by
    rcases Finset.mem_union.mp hc with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩; exact hDF (e ⟨a, r⟩) (hpick_mem ⟨a, r⟩)
    · split_ifs at h2
      · exact Finset.mem_singleton.mp h2 ▸ hAF hc₁A
      · exact Finset.mem_singleton.mp h2 ▸ hAF hc₂A
      · exact False.elim (Finset.notMem_empty _ h2)
  have hCcard : ∀ a, (C a).card = w a := fun a ↦ by
    have himg_card : (Finset.univ.image (fun r : Fin (rem a) ↦ pick ⟨a, r⟩)).card = rem a := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦
        eq_of_heq (Sigma.ext_iff.mp (hpick_inj h)).2)]; simp
    have hdis : Disjoint (Finset.univ.image (fun r : Fin (rem a) ↦ pick ⟨a, r⟩))
        (if a = i0 then {c₁} else if a = i1 then {c₂} else ∅) :=
      Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
        rcases Finset.mem_image.mp hc₁ with ⟨r, _, rfl⟩
        split_ifs at hc₂
        · exact hpick_not_A ⟨a, r⟩ (Finset.mem_singleton.mp hc₂ ▸ hc₁A)
        · exact hpick_not_A ⟨a, r⟩ (Finset.mem_singleton.mp hc₂ ▸ hc₂A)
        · exact Finset.notMem_empty _ hc₂
    rw [Finset.card_union_of_disjoint hdis, himg_card]
    have hwa := hw a; dsimp only [rem]; split_ifs <;> simp <;> omega
  have hCdisj : Pairwise (Disjoint on C) := fun a b hab ↦
    Finset.disjoint_left.mpr fun c hca hcb ↦ by
      rcases Finset.mem_union.mp hca with h1a | h2a <;>
        rcases Finset.mem_union.mp hcb with h1b | h2b
      · rcases Finset.mem_image.mp h1a with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h1b with ⟨r₂, _, hEq⟩
        exact hab (congrArg Sigma.fst (hpick_inj hEq)).symm
      · rcases Finset.mem_image.mp h1a with ⟨r₁, _, rfl⟩
        split_ifs at h2b
        · exact hpick_not_A _ (Finset.mem_singleton.mp h2b ▸ hc₁A)
        · exact hpick_not_A _ (Finset.mem_singleton.mp h2b ▸ hc₂A)
        · exact Finset.notMem_empty _ h2b
      · rcases Finset.mem_image.mp h1b with ⟨r₂, _, rfl⟩
        split_ifs at h2a
        · exact hpick_not_A _ (Finset.mem_singleton.mp h2a ▸ hc₁A)
        · exact hpick_not_A _ (Finset.mem_singleton.mp h2a ▸ hc₂A)
        · exact Finset.notMem_empty _ h2a
      · by_cases ha0 : a = i0
        · simp only [ha0, ↓reduceIte] at h2a
          by_cases hb0 : b = i0
          · exact hab (ha0.trans hb0.symm)
          · simp only [hb0, ↓reduceIte] at h2b
            by_cases hb1 : b = i1
            · simp only [hb1, ↓reduceIte] at h2b
              exact hc_ne ((Finset.mem_singleton.mp h2a).symm.trans (Finset.mem_singleton.mp h2b))
            · simp only [hb1, ↓reduceIte] at h2b; exact Finset.notMem_empty _ h2b
        · simp only [ha0, ↓reduceIte] at h2a
          by_cases ha1 : a = i1
          · simp only [ha1, ↓reduceIte] at h2a
            by_cases hb0 : b = i0
            · simp only [hb0, ↓reduceIte] at h2b
              exact hc_ne ((Finset.mem_singleton.mp h2b).symm.trans (Finset.mem_singleton.mp h2a))
            · simp only [hb0, ↓reduceIte] at h2b
              by_cases hb1 : b = i1
              · exact hab (ha1.trans hb1.symm)
              · simp only [hb1, ↓reduceIte] at h2b; exact Finset.notMem_empty _ h2b
          · simp only [ha1, ↓reduceIte] at h2a; exact Finset.notMem_empty _ h2a
  obtain ⟨i, hi⟩ := hF C hCsub hCcard hCdisj
  have hmod_lt : i.val % m < m := Nat.mod_lt i.val (by omega)
  have hc₁_mem : c₁ ∈ C i0 := by simp [C]
  have hc₂_mem : c₂ ∈ C i1 := by simp [C, hi01.symm]
  by_cases hlast : i.val % m = m - 1
  · exact hi hi01 c₁ hc₁_mem c₂ hc₂_mem
      (hc_agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlast⟩))
  · let j : Fin (m - 1) := ⟨i.val % m, by omega⟩
    let x := e.symm j
    have hex : e x = j := e.apply_symm_apply j
    have hiB : i ∈ B ⟨j.val, by omega⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hx_mem : pick x ∈ C x.1 :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x.2))
    by_cases hx0 : x.1 = i0
    · have hpx : pick x = d₂ j := by simp [pick, hx0, hex]
      exact hi hi01 (d₂ j) (hpx ▸ hx0 ▸ hx_mem) c₂ hc₂_mem (hd₂_eq j i hiB)
    · have hpx : pick x = d₁ j := by simp [pick, hx0, hex]
      exact hi hx0 (d₁ j) (hpx ▸ hx_mem) c₁ hc₁_mem (hd₁_eq j i hiB)

/-- Blackburn--Etzion--Stinson--Zaverucha (BESZ) upper bound on `maxSeparatingSize N q w`:
for `N ≥ 1`, `s ≥ 2`, `∀ k, 1 ≤ w k`, and `u = ∑ k, w k`,
`C(N, q, w) ≤ (w₀ w₁ + u - w₀ - w₁) q ^ ⌈N / (u - 1)⌉`. -/
theorem maxSeparatingSize_le_besz {N q s : ℕ} {w : Fin s → ℕ}
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hw : ∀ k, 1 ≤ w k) :
    (maxSeparatingSize N q w : ℝ) ≤
      ((w ⟨0, by omega⟩ : ℝ) * (w ⟨1, by omega⟩ : ℝ) + ((∑ k, w k : ℕ) : ℝ) -
        (w ⟨0, by omega⟩ : ℝ) - (w ⟨1, by omega⟩ : ℝ)) *
        (q : ℝ) ^ (Nat.ceil ((N : ℝ) / (((∑ k, w k : ℕ) : ℝ) - 1))) := by
  set u := ∑ k, w k
  have hu2 : 2 ≤ u := two_le_sum_weights hs hw
  have hpeelR : (maxSeparatingSize N q w : ℝ) ≤
      (((u - 1 : ℕ) : ℝ)) * (q : ℝ) ^ ((N + u - 2) / (u - 1)) := by
    exact_mod_cast maxSeparatingSize_le_pred_mul_pow (q := q) hN hs hw
  rw [ceil_div_eq_nat_div hN hu2]
  have hcoeff : ((u - 1 : ℕ) : ℝ) ≤
      (w ⟨0, by omega⟩ : ℝ) * (w ⟨1, by omega⟩ : ℝ) + (u : ℝ) -
        (w ⟨0, by omega⟩ : ℝ) - (w ⟨1, by omega⟩ : ℝ) := by
    have h0 : (1 : ℝ) ≤ (w ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hw ⟨0, by omega⟩
    have h1 : (1 : ℝ) ≤ (w ⟨1, by omega⟩ : ℝ) := by exact_mod_cast hw ⟨1, by omega⟩
    have hu1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
      have : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by exact_mod_cast (by omega : u - 1 + 1 = u)
      linarith
    rw [hu1]; nlinarith
  exact hpeelR.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end PeelingUpperBound

/-! ### Blackburn probabilistic lower bound and classical bounds -/

section BlackburnLowerBound

private lemma card_filter_eq_at_pair {M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin M} (hab : a ≠ b) :
    #(Finset.univ.filter (fun g : Fin M → α ↦ g a = g b)) = (Fintype.card α) ^ (M - 1) := by
  classical
  let e : {g : Fin M → α // g a = g b} ≃ ({x : Fin M // x ≠ a} → α) :=
    { toFun := fun g x ↦ g.1 x.1
      invFun := fun h ↦
        ⟨fun x ↦ if hx : x = a then h ⟨b, hab.symm⟩ else h ⟨x, hx⟩, by simp [hab.symm]⟩
      left_inv := fun ⟨g, hgab⟩ ↦ by
        ext x; by_cases hx : x = a
        · subst hx; simpa using hgab.symm
        · simp [hx]
      right_inv := fun h ↦ by ext ⟨x, hx⟩; simp [hx] }
  have h1 : #(Finset.univ.filter (fun g : Fin M → α ↦ g a = g b)) =
      Fintype.card {g : Fin M → α // g a = g b} := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun]
  have hcard_ne : Fintype.card {x : Fin M // x ≠ a} = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hcard_ne]

private lemma card_orderedPairs_eq_choose {M : ℕ} (S : Finset (Fin M)) :
    #((S ×ˢ S).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)) = Nat.choose S.card 2 := by
  classical
  let P := (S ×ˢ S).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)
  let φ : Fin M × Fin M → Finset (Fin M) := fun p ↦ {p.1, p.2}
  have himg : P.image φ = S.powersetCard 2 := by
    ext T
    simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powersetCard, φ]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (ne_of_lt hlt)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rintro ⟨hTsub, hTcard⟩
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hTcard
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), ⟨⟨hTsub (by simp), hTsub (by simp)⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), ⟨⟨hTsub (by simp), hTsub (by simp)⟩, hgt⟩, Finset.pair_comm b a⟩
  have hinj : Set.InjOn φ (P : Set (Fin M × Fin M)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have h₁lt : a₁ < b₁ := h₁.2
    have h₂lt : a₂ < b₂ := h₂.2
    have hset : ({a₁, b₁} : Finset (Fin M)) = {a₂, b₂} := hEq
    have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin M)) := hset ▸ Finset.mem_insert_self a₁ {b₁}
    have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin M)) := hset ▸ Finset.mem_insert_of_mem (by simp)
    have ha₂ : a₂ ∈ ({a₁, b₁} : Finset (Fin M)) := hset.symm ▸ Finset.mem_insert_self a₂ {b₂}
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂
    rcases ha₁ with rfl | rfl
    · rcases hb₁ with h | rfl
      · exact absurd h (ne_of_gt h₁lt)
      · rfl
    · rcases ha₂ with h | h
      · exact absurd h (ne_of_lt h₂lt)
      · omega
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard]

private lemma card_filter_not_injOn_le {M q : ℕ} (S : Finset (Fin M)) :
    #(Finset.univ.filter (fun g : Fin M → Fin q ↦ ¬ Set.InjOn g (S : Set (Fin M)))) ≤
      Nat.choose S.card 2 * q ^ (M - 1) := by
  classical
  let P := (S ×ˢ S).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)
  have hsub : Finset.univ.filter (fun g : Fin M → Fin q ↦ ¬ Set.InjOn g (S : Set (Fin M))) ⊆
      P.biUnion (fun p ↦ Finset.univ.filter (fun g : Fin M → Fin q ↦ g p.1 = g p.2)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    simp only [Set.InjOn, not_forall] at hg
    rcases hg.2 with ⟨a, ha, b, hb, hEq, hne⟩
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, hEq⟩⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, hEq.symm⟩⟩
  calc #(Finset.univ.filter (fun g : Fin M → Fin q ↦ ¬ Set.InjOn g (S : Set (Fin M))))
      ≤ #(P.biUnion (fun p ↦ Finset.univ.filter (fun g : Fin M → Fin q ↦ g p.1 = g p.2))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, #(Finset.univ.filter (fun g : Fin M → Fin q ↦ g p.1 = g p.2)) :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ P, q ^ (M - 1) := Finset.sum_congr rfl fun p hp ↦ by
        rw [card_filter_eq_at_pair (ne_of_lt (Finset.mem_filter.mp hp).2), Fintype.card_fin]
    _ = Nat.choose S.card 2 * q ^ (M - 1) := by
        rw [Finset.sum_const, smul_eq_mul, card_orderedPairs_eq_choose]

private lemma card_filter_all_rows_not_injOn_le {M N q : ℕ} (S : Finset (Fin M)) :
    #(Finset.univ.filter (fun f : Fin M → Fin N → Fin q ↦
        ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M)))) ≤
      (Nat.choose S.card 2) ^ N * q ^ (N * (M - 1)) := by
  classical
  let BadRow := Finset.univ.filter (fun g : Fin M → Fin q ↦ ¬ Set.InjOn g (S : Set (Fin M)))
  let e : {f : Fin M → Fin N → Fin q //
        ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M))} ≃
      (Fin N → BadRow) :=
    { toFun := fun f i ↦ ⟨fun a ↦ f.1 a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2 i⟩⟩
      invFun := fun h ↦ ⟨fun a i ↦ (h i).1 a, fun i ↦ (Finset.mem_filter.mp (h i).2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : #(Finset.univ.filter (fun f : Fin M → Fin N → Fin q ↦
        ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M)))) =
      Fintype.card {f : Fin M → Fin N → Fin q //
        ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M))} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc BadRow.card ^ N
      ≤ (Nat.choose S.card 2 * q ^ (M - 1)) ^ N :=
        Nat.pow_le_pow_left (card_filter_not_injOn_le S) N
    _ = (Nat.choose S.card 2) ^ N * q ^ (N * (M - 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (M - 1) N]

/-- Blackburn's probabilistic lower bound on the maximum universe size of a `u`-perfect hash
family: for fixed `N ≥ 1` and `u ≥ 2`, for all sufficiently large `q`,
`(1 / (2u)) (q / C(u, 2))^(N / (u - 1)) ≤ p_u(N, q)`. -/
theorem blackburn_lower_bound {N u : ℕ} (hN : 1 ≤ N) (hu : 2 ≤ u) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀,
      ((1 : ℝ) / (2 * (u : ℝ))) *
        ((q : ℝ) / (Nat.choose u 2 : ℝ)) ^ ((N : ℝ) / ((u : ℝ) - 1)) ≤
        (maxPerfectSize N q u : ℝ) := by
  classical
  by_cases hu2 : u = 2
  · subst hu2
    refine ⟨1, fun q _ ↦ ?_⟩
    rw [maxPerfectSize_two]
    have hc : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    have hexp : (N : ℝ) / (((2 : ℕ) : ℝ) - 1) = (N : ℝ) := by norm_num
    rw [hc, div_one, hexp, Real.rpow_natCast]
    have hqpow : (0 : ℝ) ≤ (q : ℝ) ^ N := by positivity
    push_cast; linarith
  · have hu3 : 3 ≤ u := by omega
    let c : ℕ := Nat.choose u 2
    have hc_ge3 : 3 ≤ c := by
      have h3 : Nat.choose 3 2 ≤ Nat.choose u 2 := Nat.choose_le_choose 2 hu3
      have h3v : Nat.choose 3 2 = 3 := by decide
      omega
    refine ⟨max 16 (c * (2 * u) ^ (u - 1)), fun q hq ↦ ?_⟩
    have hq16 : 16 ≤ q := le_trans (le_max_left _ _) hq
    have hq_big : c * (2 * u) ^ (u - 1) ≤ q := le_trans (le_max_right _ _) hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have hu1_pos : (0 : ℝ) < (u : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
      linarith
    have hqc_pos : (0 : ℝ) < (q : ℝ) / (c : ℝ) := div_pos hq_pos hc_pos
    set x : ℝ := ((q : ℝ) / (c : ℝ)) ^ ((N : ℝ) / ((u : ℝ) - 1))
    have hx_ge : 2 * (u : ℝ) ≤ x := by
      have hqc_ge : ((2 * u : ℕ) : ℝ) ^ (u - 1) ≤ (q : ℝ) / (c : ℝ) := by
        rw [le_div_iff₀ hc_pos]
        exact_mod_cast (by rwa [mul_comm] : (2 * u) ^ (u - 1) * c ≤ q)
      have hqc_ge1 : (1 : ℝ) ≤ (q : ℝ) / (c : ℝ) :=
        (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * u) : (1 : ℝ) ≤ ((2 * u : ℕ) : ℝ))).trans
          hqc_ge
      have hexp_ge : (1 : ℝ) / ((u : ℝ) - 1) ≤ (N : ℝ) / ((u : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hN) hu1_pos.le
      calc 2 * (u : ℝ)
          = ((2 * u : ℕ) : ℝ) := by push_cast; ring
        _ = (((2 * u : ℕ) : ℝ) ^ ((u : ℝ) - 1)) ^ ((1 : ℝ) / ((u : ℝ) - 1)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hu1_pos.ne', Real.rpow_one]
        _ = (((2 * u : ℕ) : ℝ) ^ (u - 1)) ^ ((1 : ℝ) / ((u : ℝ) - 1)) := by
            congr 1; rw [← Real.rpow_natCast]; congr 1
            have : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by exact_mod_cast (by omega : u - 1 + 1 = u)
            linarith
        _ ≤ ((q : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / ((u : ℝ) - 1)) :=
            Real.rpow_le_rpow (by positivity) hqc_ge (by positivity)
        _ ≤ x := Real.rpow_le_rpow_of_exponent_le hqc_ge1 hexp_ge
    let K : ℕ := Nat.ceil ((1 / (2 * (u : ℝ))) * x)
    let M : ℕ := 2 * K
    have hK_ge_real : (1 / (2 * (u : ℝ))) * x ≤ (K : ℝ) := Nat.le_ceil _
    have h1_le : (1 : ℝ) ≤ (1 / (2 * (u : ℝ))) * x := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hx_ge
    have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun hK0 ↦ by
      rw [hK0, Nat.cast_zero] at hK_ge_real; linarith
    have hM_le_real : (M : ℝ) ≤ (2 / (u : ℝ)) * x := by
      have hK_lt : (K : ℝ) < (1 / (2 * (u : ℝ))) * x + 1 := Nat.ceil_lt_add_one (by positivity)
      have hM_eq : (M : ℝ) = 2 * (K : ℝ) := by push_cast [M]; ring
      have h4_eq : 2 * ((1 / (2 * (u : ℝ))) * x + (1 / (2 * (u : ℝ))) * x) = (2 / (u : ℝ)) * x := by
        field_simp; ring
      linarith
    have hM_le_x : (M : ℝ) ≤ x := by
      have h2u : (2 : ℝ) / (u : ℝ) ≤ 1 :=
        (div_le_one hu_pos).mpr (by exact_mod_cast (by omega : 2 ≤ u))
      calc (M : ℝ) ≤ (2 / (u : ℝ)) * x := hM_le_real
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right h2u (by positivity)
        _ = x := one_mul x
    let P_all : Finset (Fin M × Fin M) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)
    let badPairs : (Fin M → Fin N → Fin q) → Finset (Fin M × Fin M) :=
      fun f ↦ P_all.filter (fun p ↦ f p.1 = f p.2)
    let badTuples : (Fin M → Fin N → Fin q) → Finset (Finset (Fin M)) :=
      fun f ↦ ((Finset.univ : Finset (Fin M)).powersetCard u).filter
        (fun S ↦ ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M)))
    have hsum_pairs : ∑ f : Fin M → Fin N → Fin q, (badPairs f).card ≤
        M ^ 2 * q ^ (N * (M - 1)) := by
      have hswap : ∑ f : Fin M → Fin N → Fin q, (badPairs f).card =
          ∑ p ∈ P_all, #(Finset.univ.filter (fun f : Fin M → Fin N → Fin q ↦ f p.1 = f p.2)) := by
        simp only [badPairs, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap, Finset.sum_congr rfl fun p hp ↦ by
        rw [card_filter_eq_at_pair (ne_of_lt (Finset.mem_filter.mp hp).2), Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul], Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp [sq]))
    have hsum_tuples : ∑ f : Fin M → Fin N → Fin q, (badTuples f).card ≤
        Nat.choose M u * c ^ N * q ^ (N * (M - 1)) := by
      have hswap : ∑ f : Fin M → Fin N → Fin q, (badTuples f).card =
          ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard u,
            #(Finset.univ.filter (fun f : Fin M → Fin N → Fin q ↦
              ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M)))) := by
        simp only [badTuples, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard u,
              #(Finset.univ.filter (fun f : Fin M → Fin N → Fin q ↦
                ∀ i : Fin N, ¬ Set.InjOn (fun a ↦ f a i) (S : Set (Fin M))))
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin M)).powersetCard u,
              (c ^ N * q ^ (N * (M - 1))) := Finset.sum_le_sum fun S hS ↦ by
            have h := card_filter_all_rows_not_injOn_le (N := N) (q := q) S
            rwa [(Finset.mem_powersetCard.mp hS).2] at h
        _ = Nat.choose M u * c ^ N * q ^ (N * (M - 1)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]; ring
    have hNM_eq : N * M = N * (M - 1) + N := by
      have : M = (M - 1) + 1 := by omega
      calc N * M = N * ((M - 1) + 1) := by rw [← this]
        _ = N * (M - 1) + N := by ring
    have hterm1 : (M : ℝ) ^ 2 ≤ ((M : ℝ) / 4) * (q : ℝ) ^ N := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hx_le_q : x ≤ (q : ℝ) ^ ((N : ℝ) / 2) := by
        have hqc_le : (q : ℝ) / (c : ℝ) ≤ (q : ℝ) :=
          div_le_self hq_pos.le (by exact_mod_cast (by omega : 1 ≤ c))
        have hexp_le : (N : ℝ) / ((u : ℝ) - 1) ≤ (N : ℝ) / 2 := by
          have hu2_real : (2 : ℝ) ≤ (u : ℝ) - 1 := by
            have hu3_real : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
            linarith
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) hu2_real
        exact (Real.rpow_le_rpow (by positivity) hqc_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le)
      have h4_le_q : (4 : ℝ) ≤ (q : ℝ) ^ ((N : ℝ) / 2) := by
        have h4 : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
          have : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by positivity)]; norm_num
        calc (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := h4
          _ ≤ (q : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq16) (by positivity)
          _ ≤ (q : ℝ) ^ ((N : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hq1
                (div_le_div_of_nonneg_right (by exact_mod_cast hN) (by positivity))
      have h4M_le : 4 * (M : ℝ) ≤ (q : ℝ) ^ N := by
        calc 4 * (M : ℝ) ≤ (q : ℝ) ^ ((N : ℝ) / 2) * (q : ℝ) ^ ((N : ℝ) / 2) :=
              mul_le_mul h4_le_q (hM_le_x.trans hx_le_q) (Nat.cast_nonneg M) (by positivity)
          _ = (q : ℝ) ^ (((N : ℝ) / 2) + ((N : ℝ) / 2)) := (Real.rpow_add hq_pos _ _).symm
          _ = (q : ℝ) ^ N := by rw [show ((N : ℝ) / 2) + ((N : ℝ) / 2) = (N : ℝ) by ring,
              Real.rpow_natCast]
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hterm2 : (Nat.choose M u : ℝ) * (c : ℝ) ^ N ≤ ((M : ℝ) / 4) * (q : ℝ) ^ N := by
      have hchoose_le : (Nat.choose M u : ℝ) ≤ (M : ℝ) ^ u / (Nat.factorial u : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos u)]
        have hnat : Nat.choose M u * Nat.factorial u ≤ M ^ u := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow M u
        exact_mod_cast hnat
      have hfact_ge6 : (6 : ℝ) ≤ (Nat.factorial u : ℝ) := by
        have h6 : Nat.factorial 3 ≤ Nat.factorial u := Nat.factorial_le hu3
        have h3f : Nat.factorial 3 = 6 := by decide
        exact_mod_cast (h3f ▸ h6)
      have h2u_le1 : ((2 : ℝ) / (u : ℝ)) ^ (u - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hu_pos).mpr (by exact_mod_cast (by omega : 2 ≤ u)))
      have hx_pow : x ^ (u - 1) * (c : ℝ) ^ N = (q : ℝ) ^ N := by
        have hu1_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
          have : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by exact_mod_cast (by omega : u - 1 + 1 = u)
          linarith
        have hxp : x ^ (u - 1) = ((q : ℝ) / (c : ℝ)) ^ N := by
          rw [← Real.rpow_natCast, hu1_cast, ← Real.rpow_mul hqc_pos.le,
            div_mul_cancel₀ _ hu1_pos.ne', Real.rpow_natCast]
        rw [hxp, div_pow, div_mul_cancel₀ _ (pow_ne_zero N hc_pos.ne')]
      have hM_pow : (M : ℝ) ^ u = (M : ℝ) * (M : ℝ) ^ (u - 1) := by
        cases u with | zero => omega | succ u' => simp [pow_succ']
      calc (Nat.choose M u : ℝ) * (c : ℝ) ^ N
          ≤ ((M : ℝ) ^ u / (Nat.factorial u : ℝ)) * (c : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ = (M : ℝ) * ((M : ℝ) ^ (u - 1) * (c : ℝ) ^ N) / (Nat.factorial u : ℝ) := by
            rw [hM_pow]; ring
        _ ≤ (M : ℝ) * (((2 / (u : ℝ)) * x) ^ (u - 1) * (c : ℝ) ^ N) / (Nat.factorial u : ℝ) := by
            gcongr
        _ = (M : ℝ) * (((2 / (u : ℝ)) ^ (u - 1) * (q : ℝ) ^ N)) / (Nat.factorial u : ℝ) := by
            rw [mul_pow, mul_assoc, hx_pow]
        _ ≤ (M : ℝ) * (1 * (q : ℝ) ^ N) / 6 :=
            (div_le_div_of_nonneg_right (by gcongr) (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hfact_ge6)
        _ ≤ ((M : ℝ) / 4) * (q : ℝ) ^ N := by
            have : (0 : ℝ) ≤ (M : ℝ) * (q : ℝ) ^ N := by positivity
            linarith
    have htotal_nat :
        ∑ f : Fin M → Fin N → Fin q, ((badPairs f).card + (badTuples f).card) ≤
          K * q ^ (N * M) := by
      refine Nat.cast_le (α := ℝ).mp ?_
      have hsum_nat :
          ∑ f : Fin M → Fin N → Fin q, ((badPairs f).card + (badTuples f).card) ≤
            (M ^ 2 + Nat.choose M u * c ^ N) * q ^ (N * (M - 1)) := by
        rw [Finset.sum_add_distrib, add_mul]; exact Nat.add_le_add hsum_pairs hsum_tuples
      have hsum_real :
          ((∑ f : Fin M → Fin N → Fin q, ((badPairs f).card + (badTuples f).card) : ℕ) : ℝ) ≤
            ((M : ℝ) ^ 2 + (Nat.choose M u : ℝ) * (c : ℝ) ^ N) * (q : ℝ) ^ (N * (M - 1)) := by
        exact_mod_cast hsum_nat
      have hK_eq : (K : ℝ) = (M : ℝ) / 2 := by push_cast [M]; ring
      calc ((∑ f : Fin M → Fin N → Fin q, ((badPairs f).card + (badTuples f).card) : ℕ) : ℝ)
          ≤ ((M : ℝ) ^ 2 + (Nat.choose M u : ℝ) * (c : ℝ) ^ N) * (q : ℝ) ^ (N * (M - 1)) :=
            hsum_real
        _ ≤ (((M : ℝ) / 4) * (q : ℝ) ^ N + ((M : ℝ) / 4) * (q : ℝ) ^ N) *
              (q : ℝ) ^ (N * (M - 1)) :=
            mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (by positivity)
        _ = (K : ℝ) * ((q : ℝ) ^ (N * (M - 1)) * (q : ℝ) ^ N) := by rw [hK_eq]; ring
        _ = ((K * q ^ (N * M) : ℕ) : ℝ) := by rw [← pow_add, ← hNM_eq]; push_cast; ring
    have hex_f : ∃ f : Fin M → Fin N → Fin q, (badPairs f).card + (badTuples f).card ≤ K := by
      by_contra hall; push Not at hall
      have hge : ∑ _f : Fin M → Fin N → Fin q, (K + 1) ≤
          ∑ f : Fin M → Fin N → Fin q, ((badPairs f).card + (badTuples f).card) :=
        Finset.sum_le_sum (fun f _ ↦ hall f)
      have hcard_fn : (Finset.univ : Finset (Fin M → Fin N → Fin q)).card = q ^ (N * M) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      rw [Finset.sum_const, hcard_fn, smul_eq_mul, mul_comm] at hge
      have hqNM_pos : 0 < q ^ (N * M) := pow_pos (by omega) _
      have : (K + 1) * q ^ (N * M) ≤ K * q ^ (N * M) := hge.trans htotal_nat
      nlinarith
    obtain ⟨f, hf_bad⟩ := hex_f
    have hS_ne : ∀ S ∈ badTuples f, S.Nonempty := fun S hS ↦
      Finset.card_pos.mp
        (by have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2; omega)
    let badIdx : Finset (Fin M) :=
      (badPairs f).image Prod.fst ∪
        (badTuples f).attach.image (fun S ↦ Classical.choose (hS_ne S.1 S.2))
    have hbadIdx_card : badIdx.card ≤ K := by
      calc badIdx.card
          ≤ ((badPairs f).image Prod.fst).card +
              ((badTuples f).attach.image (fun S ↦ Classical.choose (hS_ne S.1 S.2))).card :=
            Finset.card_union_le _ _
        _ ≤ (badPairs f).card + (badTuples f).attach.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (badPairs f).card + (badTuples f).card := by rw [Finset.card_attach]
        _ ≤ K := hf_bad
    let I : Finset (Fin M) := Finset.univ \ badIdx
    have hI_card : K ≤ I.card := by
      have h1 : I.card = M - badIdx.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hf_inj : Set.InjOn f (I : Set (Fin M)) := fun a ha b hb hEq ↦ by
      by_contra hne
      have ha_not : a ∉ badIdx := (Finset.mem_sdiff.mp ha).2
      have hb_not : b ∉ badIdx := (Finset.mem_sdiff.mp hb).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (a, b) ∈ badPairs f :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hlt⟩, hEq⟩
        exact ha_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), hp, rfl⟩))
      · have hp : (b, a) ∈ badPairs f :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hgt⟩, hEq.symm⟩
        exact hb_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b, a), hp, rfl⟩))
    have hphf : IsPerfectHashFamily (I.image f) u := by
      rw [isPerfectHashFamily_image_iff hf_inj]
      intro S hSI hScard
      by_contra hno; push Not at hno
      have hSbad : S ∈ badTuples f :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hno⟩
      exact (Finset.mem_sdiff.mp (hSI (Classical.choose_spec (hS_ne S hSbad)))).2
        (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨S, hSbad⟩, Finset.mem_attach _ _, rfl⟩))
    have hle_max : K ≤ maxPerfectSize N q u := by
      calc K ≤ I.card := hI_card
        _ = (I.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ maxPerfectSize N q u := card_le_maxPerfectSize hphf
    exact hK_ge_real.trans (by exact_mod_cast hle_max)

/-- Classical bounds for separating hash families: for fixed `N ≥ 1`, `s ≥ 2`, and positive
weights `w : Fin s → ℕ` with `u = ∑ k, w k`, for all sufficiently large `q`,
`(1 / (2u)) (q / C(u, 2))^(N / (u - 1)) ≤ C(N, q, w) ≤ (w₀ w₁ + u - w₀ - w₁) q^⌈N / (u - 1)⌉`. -/
theorem classical_bounds {N s : ℕ} {w : Fin s → ℕ}
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hw : ∀ k, 1 ≤ w k) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀,
      ((1 : ℝ) / (2 * ((∑ k, w k : ℕ) : ℝ))) *
        ((q : ℝ) / (Nat.choose (∑ k, w k) 2 : ℝ)) ^
          ((N : ℝ) / (((∑ k, w k : ℕ) : ℝ) - 1)) ≤
        (maxSeparatingSize N q w : ℝ) ∧
      (maxSeparatingSize N q w : ℝ) ≤
        ((w ⟨0, by omega⟩ : ℝ) * (w ⟨1, by omega⟩ : ℝ) + ((∑ k, w k : ℕ) : ℝ) -
          (w ⟨0, by omega⟩ : ℝ) - (w ⟨1, by omega⟩ : ℝ)) *
          (q : ℝ) ^ (Nat.ceil ((N : ℝ) / (((∑ k, w k : ℕ) : ℝ) - 1))) := by
  obtain ⟨q₀, hq₀⟩ := blackburn_lower_bound hN (two_le_sum_weights hs hw)
  refine ⟨q₀, fun q hq ↦ ⟨?_, maxSeparatingSize_le_besz hN hs hw⟩⟩
  exact (hq₀ q hq).trans (by exact_mod_cast maxPerfectSize_le_maxSeparatingSize N q (w := w) rfl)

end BlackburnLowerBound

end PaperLib.HashFamily
