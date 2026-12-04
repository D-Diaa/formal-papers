/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Symmetric-Difference Alternating Decomposition and Canonical Cycle Paths

Formalizes the symmetric-difference structure of bipartite matchings, bijection representations
of perfect matchings, cycle unwinding in `MatchingState E`, canonical simple paths
`perfectCanonicalPath` between perfect matchings, and alternating augmenting walks
`alternatingAugmentingWalk` from near-perfect to perfect matchings, under standard Lean axioms.

## Main definitions

* `perfectEquiv`, `matchingOfEquiv`: bijection correspondence for perfect bipartite matchings.
* `matchingDiffPerm`, `orderedCycles`, `cycleUnwindState`, `perfectCanonicalPath`: deterministic
  cycle-unwinding decomposition and canonical paths in `MatchingState E`.
* `alternatingAugmentingWalk`: alternating augmenting walk from a near-perfect to a perfect state.

## Main results

* `isPerfectMatching_card`, `isNearPerfectMatching_card`, `isPerfectMatching_symmDiff_left_card`
* `perfectCanonicalPath_head?`, `perfectCanonicalPath_getLast?`, `perfectCanonicalPath_nodup`,
  `perfectCanonicalPath_adj`, `perfectCanonicalPath_length_le`, `alternatingAugmentingWalk_adj`

## References

* M. Jerrum, A. Sinclair, and E. Vigoda, *A polynomial-time approximation algorithm for the
  permanent of a matrix with nonnegative entries*, J. ACM **51** (2004), no. 4, 671–697,
  DOI `10.1145/1008731.1008738`, Section 3.
* M. Jerrum and A. Sinclair, *Approximating the permanent*, SIAM J. Comput. **18** (1989),
  no. 6, 1149–1178.
-/

public section

namespace PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingDecomposition

open scoped Finset
open PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain

section MatchingCardAndSymmDiff

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Every perfect matching `M` satisfies `M.card = Fintype.card U` and `M.card = Fintype.card V`.
-/
theorem isPerfectMatching_card {E M : Finset (U × V)} (hP : IsPerfectMatching E M) :
    M.card = Fintype.card U ∧ M.card = Fintype.card V :=
  ⟨by simpa [hP.2.1] using (Finset.card_image_of_injOn fun _ h₁ _ h₂ => hP.1.2.1 _ h₁ _ h₂).symm,
   by simpa [hP.2.2] using (Finset.card_image_of_injOn fun _ h₁ _ h₂ => hP.1.2.2 _ h₁ _ h₂).symm⟩

/-- Every near-perfect matching `M` with holes `(u, v)` satisfies
`M.card = Fintype.card U - 1` and `M.card = Fintype.card V - 1`. -/
theorem isNearPerfectMatching_card {E M : Finset (U × V)} {u : U} {v : V}
    (hN : IsNearPerfectMatching E M u v) :
    M.card = Fintype.card U - 1 ∧ M.card = Fintype.card V - 1 :=
  ⟨by simpa [hN.2.1, Finset.card_erase_of_mem (Finset.mem_univ u)] using
      (Finset.card_image_of_injOn fun _ h₁ _ h₂ => hN.1.2.1 _ h₁ _ h₂).symm,
   by simpa [hN.2.2, Finset.card_erase_of_mem (Finset.mem_univ v)] using
      (Finset.card_image_of_injOn fun _ h₁ _ h₂ => hN.1.2.2 _ h₁ _ h₂).symm⟩

/-- The unmatched hole pair `(u, v)` of a near-perfect matching is uniquely determined. -/
theorem isNearPerfectMatching_unique_holes {E M : Finset (U × V)} {u₁ u₂ : U} {v₁ v₂ : V}
    (h₁ : IsNearPerfectMatching E M u₁ v₁) (h₂ : IsNearPerfectMatching E M u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨by_contra fun h => (Finset.mem_erase.mp
      ((h₁.2.1.symm.trans h₂.2.1) ▸ Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).1 rfl,
   by_contra fun h => (Finset.mem_erase.mp
      ((h₁.2.2.symm.trans h₂.2.2) ▸ Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).1 rfl⟩

/-- No matching can be simultaneously perfect and near-perfect. -/
theorem not_isNearPerfectMatching_of_isPerfectMatching {E M : Finset (U × V)}
    (hP : IsPerfectMatching E M) (u : U) (v : V) : ¬ IsNearPerfectMatching E M u v :=
  fun hN => (Finset.mem_erase.mp (hN.2.1 ▸ hP.2.1 ▸ Finset.mem_univ u)).1 rfl

omit [Fintype U] [Fintype V] in
private lemma isMatching_symmDiff_filter_card_le {M₁ M₂ : Finset (U × V)}
    {α : Type*} [DecidableEq α] (proj : U × V → α)
    (hp₁ : ∀ a ∈ M₁, ∀ b ∈ M₁, proj a = proj b → a = b)
    (hp₂ : ∀ a ∈ M₂, ∀ b ∈ M₂, proj a = proj b → a = b) (x : α) :
    ((symmDiff M₁ M₂).filter (fun e => proj e = x)).card ≤ 2 := by
  have hsub : (symmDiff M₁ M₂).filter (fun e => proj e = x) ⊆
      M₁.filter (fun e => proj e = x) ∪ M₂.filter (fun e => proj e = x) := fun e he => by
    rcases Finset.mem_filter.mp he with ⟨hsym, hx⟩
    exact (Finset.mem_symmDiff.mp hsym).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, hx⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1, hx⟩))
  have h1 : (M₁.filter (fun e => proj e = x)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hp₁ a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have h2 : (M₂.filter (fun e => proj e = x)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hp₂ a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add h1 h2))

omit [Fintype U] [Fintype V] in
/-- In the symmetric difference of two matchings, every left vertex `u` has degree at most `2`. -/
theorem isMatching_symmDiff_left_card_le {E M₁ M₂ : Finset (U × V)}
    (hM₁ : IsMatching E M₁) (hM₂ : IsMatching E M₂) (u : U) :
    ((symmDiff M₁ M₂).filter (fun e => e.1 = u)).card ≤ 2 :=
  isMatching_symmDiff_filter_card_le Prod.fst hM₁.2.1 hM₂.2.1 u

omit [Fintype U] [Fintype V] in
/-- In the symmetric difference of two matchings, every right vertex `v` has degree at most `2`. -/
theorem isMatching_symmDiff_right_card_le {E M₁ M₂ : Finset (U × V)}
    (hM₁ : IsMatching E M₁) (hM₂ : IsMatching E M₂) (v : V) :
    ((symmDiff M₁ M₂).filter (fun e => e.2 = v)).card ≤ 2 :=
  isMatching_symmDiff_filter_card_le Prod.snd hM₁.2.2 hM₂.2.2 v

omit [Fintype U] [Fintype V] in
private lemma isPerfectMatching_symmDiff_filter_card {M₁ M₂ : Finset (U × V)}
    {α : Type*} [Fintype α] [DecidableEq α] (proj : U × V → α)
    (hp₁ : ∀ a ∈ M₁, ∀ b ∈ M₁, proj a = proj b → a = b)
    (hp₂ : ∀ a ∈ M₂, ∀ b ∈ M₂, proj a = proj b → a = b)
    (him₁ : M₁.image proj = Finset.univ) (him₂ : M₂.image proj = Finset.univ) (x : α) :
    ((symmDiff M₁ M₂).filter (fun e => proj e = x)).card = 0 ∨
      ((symmDiff M₁ M₂).filter (fun e => proj e = x)).card = 2 := by
  obtain ⟨e₁, he₁, hpx₁⟩ := Finset.mem_image.mp (him₁ ▸ Finset.mem_univ x)
  obtain ⟨e₂, he₂, hpx₂⟩ := Finset.mem_image.mp (him₂ ▸ Finset.mem_univ x)
  by_cases heq : e₁ = e₂
  · left; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e he hpx; rcases Finset.mem_symmDiff.mp he with ⟨hm₁, hm₂⟩ | ⟨hm₂, hm₁⟩
    · rw [hp₁ e hm₁ e₁ he₁ (hpx.trans hpx₁.symm), heq] at hm₂; exact hm₂ he₂
    · rw [hp₂ e hm₂ e₂ he₂ (hpx.trans hpx₂.symm), ← heq] at hm₁; exact hm₁ he₁
  · right; have hfilt : (symmDiff M₁ M₂).filter (fun e => proj e = x) = {e₁, e₂} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨h, hx⟩ => h.elim (fun ⟨hm, _⟩ => Or.inl (hp₁ e hm e₁ he₁ (hx.trans hpx₁.symm)))
          (fun ⟨hm, _⟩ => Or.inr (hp₂ e hm e₂ he₂ (hx.trans hpx₂.symm))),
        fun h => h.elim
          (fun h => h ▸ ⟨Or.inl ⟨he₁, fun hm => heq (hp₂ _ hm _ he₂ (hpx₁.trans hpx₂.symm))⟩,
            hpx₁⟩)
          (fun h => h ▸ ⟨Or.inr ⟨he₂, fun hm => heq (hp₁ _ he₁ _ hm (hpx₁.trans hpx₂.symm))⟩,
            hpx₂⟩)⟩
    rw [hfilt, Finset.card_pair heq]

/-- In `symmDiff` of two perfect matchings, every left vertex has degree `0` or `2`. -/
theorem isPerfectMatching_symmDiff_left_card {E M₁ M₂ : Finset (U × V)}
    (hP₁ : IsPerfectMatching E M₁) (hP₂ : IsPerfectMatching E M₂) (u : U) :
    ((symmDiff M₁ M₂).filter (fun e => e.1 = u)).card = 0 ∨
      ((symmDiff M₁ M₂).filter (fun e => e.1 = u)).card = 2 := by
  obtain ⟨⟨_, hL₁, _⟩, hI₁, _⟩ := hP₁; obtain ⟨⟨_, hL₂, _⟩, hI₂, _⟩ := hP₂
  exact isPerfectMatching_symmDiff_filter_card Prod.fst hL₁ hL₂ hI₁ hI₂ u

/-- In `symmDiff` of two perfect matchings, every right vertex has degree `0` or `2`. -/
theorem isPerfectMatching_symmDiff_right_card {E M₁ M₂ : Finset (U × V)}
    (hP₁ : IsPerfectMatching E M₁) (hP₂ : IsPerfectMatching E M₂) (v : V) :
    ((symmDiff M₁ M₂).filter (fun e => e.2 = v)).card = 0 ∨
      ((symmDiff M₁ M₂).filter (fun e => e.2 = v)).card = 2 := by
  obtain ⟨⟨_, _, hR₁⟩, _, hJ₁⟩ := hP₁; obtain ⟨⟨_, _, hR₂⟩, _, hJ₂⟩ := hP₂
  exact isPerfectMatching_symmDiff_filter_card Prod.snd hR₁ hR₂ hJ₁ hJ₂ v

/-- Equivalence `U ≃ V` induced by a perfect matching `M`. -/
@[expose] noncomputable def perfectEquiv {E M : Finset (U × V)} (hP : IsPerfectMatching E M) :
    U ≃ V := by
  classical
  have hL : ∀ u : U, ∃ v : V, (u, v) ∈ M := fun u => by
    obtain ⟨e, he, hf⟩ := Finset.mem_image.mp (hP.2.1 ▸ Finset.mem_univ u)
    exact ⟨e.2, by rw [show (u, e.2) = e from Prod.ext hf.symm rfl]; exact he⟩
  have hR : ∀ v : V, ∃ u : U, (u, v) ∈ M := fun v => by
    obtain ⟨e, he, hs⟩ := Finset.mem_image.mp (hP.2.2 ▸ Finset.mem_univ v)
    exact ⟨e.1, by rw [show (e.1, v) = e from Prod.ext rfl hs.symm]; exact he⟩
  exact
    { toFun := fun u => (hL u).choose, invFun := fun v => (hR v).choose
      left_inv := fun u =>
        congrArg Prod.fst (hP.1.2.2 _ (hR (hL u).choose).choose_spec _ (hL u).choose_spec rfl)
      right_inv := fun v =>
        congrArg Prod.snd (hP.1.2.1 _ (hL (hR v).choose).choose_spec _ (hR v).choose_spec rfl) }

/-- Edge characterization for `perfectEquiv`: `(u, v) ∈ M ↔ perfectEquiv hP u = v`. -/
theorem mem_iff_perfectEquiv {E M : Finset (U × V)} (hP : IsPerfectMatching E M) (u : U) (v : V) :
    (u, v) ∈ M ↔ perfectEquiv hP u = v := by
  classical
  have hex : ∀ u', ∃ v', (u', v') ∈ M := fun u' => by
    obtain ⟨e, he, hf⟩ := Finset.mem_image.mp (hP.2.1 ▸ Finset.mem_univ u')
    exact ⟨e.2, by rw [show (u', e.2) = e from Prod.ext hf.symm rfl]; exact he⟩
  exact ⟨fun huv => congrArg Prod.snd (hP.1.2.1 _ (hex u).choose_spec _ huv rfl),
    fun hv => hv ▸ (hex u).choose_spec⟩

/-- Applying `perfectEquiv` to `u` yields the unique `M`-partner of `u`. -/
theorem perfectEquiv_apply {E M : Finset (U × V)} (hP : IsPerfectMatching E M) {u : U} {v : V}
    (huv : (u, v) ∈ M) : perfectEquiv hP u = v := (mem_iff_perfectEquiv hP u v).mp huv

/-- The perfect matching `{(u, σ u) | u : U}` associated with a bijection `σ : U ≃ V`. -/
@[expose] def matchingOfEquiv (σ : U ≃ V) : Finset (U × V) := Finset.univ.image fun u => (u, σ u)

omit [Fintype V] in
/-- Edge membership characterization `(u, v) ∈ matchingOfEquiv σ ↔ σ u = v`. -/
@[simp, grind =] theorem mem_matchingOfEquiv_iff (σ : U ≃ V) (u : U) (v : V) :
    (u, v) ∈ matchingOfEquiv σ ↔ σ u = v := by simp [matchingOfEquiv]

/-- `matchingOfEquiv σ` is a perfect matching in `E` whenever `(u, σ u) ∈ E` for all `u`. -/
theorem isPerfectMatching_matchingOfEquiv {E : Finset (U × V)} (σ : U ≃ V)
    (hE : ∀ u : U, (u, σ u) ∈ E) : IsPerfectMatching E (matchingOfEquiv σ) := by
  refine ⟨⟨fun e he => ?_, fun _ h₁ _ h₂ hf => ?_, fun _ h₁ _ h₂ hs => ?_⟩, ?_, ?_⟩
  · rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact hE u
  · rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨u₂, _, rfl⟩; exact congrArg (fun x => (x, σ x)) hf
  · rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨u₂, _, rfl⟩; rw [σ.injective hs]
  · ext u; simp [matchingOfEquiv]
  · ext v; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_image.mpr
      ⟨(σ.symm v, v), Finset.mem_image.mpr ⟨σ.symm v, Finset.mem_univ _, by simp⟩, rfl⟩⟩

end MatchingCardAndSymmDiff

section CanonicalOrder

/-- Canonical finite enumeration of `U` used to order alternating cycles deterministically. -/
@[expose] noncomputable def canonicalOrderU (U : Type*) [Fintype U] : U ≃ Fin (Fintype.card U) :=
  Fintype.equivFin U

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Canonical minimum element `u₀ ∈ S` of a nonempty finset `S : Finset U` with respect to
`canonicalOrderU U`. -/
@[expose] noncomputable def canonicalFinsetMin {S : Finset U} (hS : S.Nonempty) : U :=
  let ord := canonicalOrderU U; let k := (S.image (fun u => (ord u).1)).min' (hS.image _)
  ord.symm ⟨k, by
    have hk_mem : k ∈ S.image (fun u => (ord u).1) := Finset.min'_mem _ (hS.image _)
    rcases Finset.mem_image.mp hk_mem with ⟨u, _, hu⟩; exact hu ▸ (ord u).2⟩

omit [DecidableEq U] in
/-- `canonicalFinsetMin hS` belongs to `S`. -/
lemma canonicalFinsetMin_mem {S : Finset U} (hS : S.Nonempty) : canonicalFinsetMin hS ∈ S := by
  have hk_mem := Finset.min'_mem _ (hS.image fun u => (canonicalOrderU U u).1)
  rcases Finset.mem_image.mp hk_mem with ⟨u, huS, hu_eq⟩
  have heq : canonicalFinsetMin hS = u := (canonicalOrderU U).injective <| by
    dsimp only [canonicalFinsetMin]; rw [Equiv.apply_symm_apply]; exact Fin.ext hu_eq.symm
  exact heq ▸ huS

omit [DecidableEq U] in
/-- `canonicalFinsetMin hS` precedes every element of `S` under `canonicalOrderU U`. -/
lemma canonicalFinsetMin_le {S : Finset U} (hS : S.Nonempty) {u : U} (hu : u ∈ S) :
    (canonicalOrderU U (canonicalFinsetMin hS)).1 ≤ (canonicalOrderU U u).1 := by
  dsimp only [canonicalFinsetMin]; rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)

end CanonicalOrder

section CycleUnwinding

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Symmetric-difference permutation `σ_I ≫ σ_F⁻¹ : Equiv.Perm U` of two perfect matchings. -/
@[expose] noncomputable def matchingDiffPerm {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) : Equiv.Perm U :=
  (perfectEquiv hI).trans (perfectEquiv hF).symm

/-- Pointwise evaluation `matchingDiffPerm hI hF u = (perfectEquiv hF).symm (perfectEquiv hI u)`. -/
theorem matchingDiffPerm_apply {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (u : U) :
    matchingDiffPerm hI hF u = (perfectEquiv hF).symm (perfectEquiv hI u) := rfl

/-- Characterization of fixed points of `matchingDiffPerm`: `π u = u ↔ σ_I u = σ_F u`. -/
theorem matchingDiffPerm_eq_self_iff {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (u : U) :
    matchingDiffPerm hI hF u = u ↔ perfectEquiv hI u = perfectEquiv hF u := by
  simp [matchingDiffPerm, Equiv.symm_apply_eq]

private lemma cycle_pow_injOn {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    (hc : c.IsCycle) {u₀ : α} (hu₀ : u₀ ∈ c.support) :
    Set.InjOn (fun i : ℕ => (c ^ i) u₀) (Finset.range c.support.card) := by
  intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_range] at hi hj
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
  have hdiff : (c ^ (j - i)) u₀ = u₀ := by
    have hmul : (c ^ (j - i)) ((c ^ i) u₀) = (c ^ j) u₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
    have hcomm : (c ^ (j - i)) ((c ^ j) u₀) = (c ^ j) ((c ^ (j - i)) u₀) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [show (c ^ i) u₀ = (c ^ j) u₀ from hij] at hmul
    exact (c ^ j).injective (hcomm.symm.trans hmul)
  by_contra hne; have hlt : j - i < orderOf c := by rw [hc.orderOf]; omega
  exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr
    (hc.pow_eq_one_iff.mpr ⟨u₀, Equiv.Perm.mem_support.mp hu₀, hdiff⟩))) (not_le_of_gt hlt)

private lemma cycle_pow_mem_support {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    {u₀ : α} (hu₀ : u₀ ∈ c.support) (i : ℕ) : (c ^ i) u₀ ∈ c.support := by
  induction i with
  | zero => simpa using hu₀
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact c.apply_mem_support.mpr ih

private lemma cycle_image_range_eq_support {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {u₀ : α} (hu₀ : u₀ ∈ c.support) :
    (Finset.range c.support.card).image (fun i => (c ^ i) u₀) = c.support := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact cycle_pow_mem_support hu₀ i
  · rw [Finset.card_image_of_injOn (cycle_pow_injOn hc hu₀), Finset.card_range]

private lemma cycle_pow_card_eq {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    (hc : c.IsCycle) (u : α) : (c ^ c.support.card) u = u := by
  have h1 : c ^ c.support.card = 1 := by rw [← hc.orderOf]; exact pow_orderOf_eq_one c
  rw [h1, Equiv.Perm.coe_one, id]

/-- Closed-form edge finset of `cycleUnwindState`: outside `c.support`, edges come from `F` on
`done` and from `I` on `(done ∪ c.support)ᶜ`; on `c.support`, `s` steps of unwinding replace
`I`-edges `(u_i, v_i)` by `F`-edges `(c u_i, v_i)` starting at `u₀`. -/
@[expose] noncomputable def cycleUnwindFinset {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    (done : Finset U) (c : Equiv.Perm U) (u₀ : U) (s : ℕ) : Finset (U × V) :=
  let σI := perfectEquiv hI; let σF := perfectEquiv hF; let k := c.support.card
  let outer := (Finset.univ.filter (fun u => u ∉ c.support)).image
    (fun u => (u, if u ∈ done then σF u else σI u))
  let inner := if s = 0 then (Finset.range k).image (fun i => ((c ^ i) u₀, σI ((c ^ i) u₀)))
    else ((Finset.range (s - 1)).image (fun i => (c ((c ^ i) u₀), σI ((c ^ i) u₀)))) ∪
      ((Finset.Ico s k).image (fun i => ((c ^ i) u₀, σI ((c ^ i) u₀))))
  outer ∪ inner

private lemma cycle_edge_mem_F {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset) {u : U} (hu : u ∈ c.support) :
    (c u, perfectEquiv hI u) ∈ F := by
  have hpi : (perfectEquiv hF).symm (perfectEquiv hI u) = c u :=
    ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu).symm
  exact (mem_iff_perfectEquiv hF (c u) (perfectEquiv hI u)).mpr
    (by rw [← hpi, Equiv.apply_symm_apply])

private lemma cycleUnwindFinset_zero_eq {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {done : Finset U} {c : Equiv.Perm U}
    (hc : c.IsCycle) (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support) :
    cycleUnwindFinset hI hF done c u₀ 0 = Finset.univ.image
      (fun u => (u, if u ∈ done then perfectEquiv hF u else perfectEquiv hI u)) := by
  ext ⟨u, v⟩; simp only [cycleUnwindFinset, ↓reduceIte, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  refine ⟨fun h => h.elim (fun ⟨u', _, h'⟩ => ⟨u', h'⟩) (fun ⟨i, _, h'⟩ => ⟨(c ^ i) u₀,
      by simpa [Finset.disjoint_right.mp hdisj (cycle_pow_mem_support hu₀ i)] using h'⟩),
    fun ⟨u', h⟩ => if hu' : u' ∈ c.support then
      let ⟨i, hi, heq⟩ := Finset.mem_image.mp ((cycle_image_range_eq_support hc hu₀).symm ▸ hu')
      Or.inr ⟨i, Finset.mem_range.mp hi,
        by simpa [Finset.disjoint_right.mp hdisj hu', heq] using h⟩
    else Or.inl ⟨u', hu', h⟩⟩

/-- Flipping `I` to `F` on a `π`-invariant vertex set `done` yields a perfect matching in `E`. -/
lemma isPerfectMatching_atDone_image {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {done : Finset U}
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) :
    IsPerfectMatching E (Finset.univ.image
      (fun u => (u, if u ∈ done then perfectEquiv hF u else perfectEquiv hI u))) := by
  classical
  let σI := perfectEquiv hI; let σF := perfectEquiv hF
  refine isPerfectMatching_matchingOfEquiv
    { toFun := fun u => if u ∈ done then σF u else σI u
      invFun := fun v => if σF.symm v ∈ done then σF.symm v else σI.symm v
      left_inv := fun u => by
        by_cases hu : u ∈ done
        · simp [hu]
        · have : σF.symm (σI u) ∉ done := fun h => hu ((hdone u).mpr h); simp [hu, this]
      right_inv := fun v => by
        by_cases hv : σF.symm v ∈ done
        · simp [hv]
        · have : σI.symm v ∉ done := fun h => hv <| by
            simpa [σI, σF, matchingDiffPerm] using (hdone (σI.symm v)).mp h
          simp [hv, this] }
    fun u => by change (u, if u ∈ done then σF u else σI u) ∈ E; split_ifs
      <;> [exact hF.1.1 ((mem_iff_perfectEquiv hF u _).mpr rfl);
           exact hI.1.1 ((mem_iff_perfectEquiv hI u _).mpr rfl)]

private lemma cycleUnwindFinset_zero_isPerfect {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {done : Finset U}
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset) (hdisj : Disjoint done c.support)
    {u₀ : U} (hu₀ : u₀ ∈ c.support) : IsPerfectMatching E (cycleUnwindFinset hI hF done c u₀ 0) :=
  (cycleUnwindFinset_zero_eq hI hF (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 hdisj hu₀) ▸
    isPerfectMatching_atDone_image hI hF hdone

/-- Single-step difference equations for `cycleUnwindFinset` at entry (`0 → 1`) and shifts
(`s → s + 1`). -/
lemma cycleUnwindFinset_step_diff {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {done : Finset U}
    {c : Equiv.Perm U} (hc : c.IsCycle) {u₀ : U} (hu₀ : u₀ ∈ c.support) :
    cycleUnwindFinset hI hF done c u₀ 1 =
      (cycleUnwindFinset hI hF done c u₀ 0).erase (u₀, perfectEquiv hI u₀) ∧
    (u₀, perfectEquiv hI u₀) ∈ cycleUnwindFinset hI hF done c u₀ 0 ∧
    (∀ {s : ℕ}, 1 ≤ s → s < c.support.card →
      cycleUnwindFinset hI hF done c u₀ (s + 1) =
        insert ((c ^ s) u₀, perfectEquiv hI ((c ^ (s - 1)) u₀))
          ((cycleUnwindFinset hI hF done c u₀ s).erase
            ((c ^ s) u₀, perfectEquiv hI ((c ^ s) u₀))) ∧
      ((c ^ s) u₀, perfectEquiv hI ((c ^ s) u₀)) ∈ cycleUnwindFinset hI hF done c u₀ s ∧
      ((c ^ s) u₀, perfectEquiv hI ((c ^ (s - 1)) u₀)) ∉
        cycleUnwindFinset hI hF done c u₀ s) := by
  let σI := perfectEquiv hI; let k := c.support.card; have hk2 : 2 ≤ k := hc.two_le_card_support
  have hpow : ∀ i : ℕ, c ((c ^ i) u₀) = (c ^ (i + 1)) u₀ := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have h1 : cycleUnwindFinset hI hF done c u₀ 1 =
      (cycleUnwindFinset hI hF done c u₀ 0).erase (u₀, σI u₀) := by
    ext ⟨u, v⟩; simp only [cycleUnwindFinset, one_ne_zero, ↓reduceIte, Nat.sub_self,
      Finset.range_zero, Finset.image_empty, Finset.empty_union, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Finset.mem_erase, Finset.mem_range, Prod.mk.injEq, ne_eq]; constructor
    · rintro (⟨u', hu', h1, h2⟩ | ⟨i, ⟨_, hik⟩, h1, h2⟩)
      · exact ⟨fun h => hu' (h1 ▸ h.1 ▸ hu₀), Or.inl ⟨u', hu', h1, h2⟩⟩
      · refine ⟨fun h => ?_, Or.inr ⟨i, hik, h1, h2⟩⟩
        have hEq : (fun j : ℕ => (c ^ j) u₀) i = (fun j : ℕ => (c ^ j) u₀) 0 := h1.trans h.1
        have := cycle_pow_injOn hc hu₀ (Finset.mem_range.mpr hik)
          (Finset.mem_range.mpr (by omega)) hEq; omega
    · rintro ⟨hne, ⟨u', hu', h1, h2⟩ | ⟨i, hik, h1, h2⟩⟩
      · exact Or.inl ⟨u', hu', h1, h2⟩
      · by_cases hi0 : i = 0
        · subst hi0; exact absurd ⟨h1.symm, h2.symm⟩ hne
        · exact Or.inr ⟨i, ⟨by omega, hik⟩, h1, h2⟩
  have hmem0 : (u₀, σI u₀) ∈ cycleUnwindFinset hI hF done c u₀ 0 := by
    simp only [cycleUnwindFinset, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨0, by omega, rfl⟩
  refine ⟨h1, hmem0, fun {s} hs1 hsk => ?_⟩
  have hmem_s : ((c ^ s) u₀, σI ((c ^ s) u₀)) ∈ cycleUnwindFinset hI hF done c u₀ s := by
    simp only [cycleUnwindFinset, show s ≠ 0 by omega, ↓reduceIte, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨s, Finset.mem_Ico.mpr ⟨le_rfl, hsk⟩, rfl⟩))
  have hnot_s : ((c ^ s) u₀, σI ((c ^ (s - 1)) u₀)) ∉ cycleUnwindFinset hI hF done c u₀ s := by
    simp only [cycleUnwindFinset, show s ≠ 0 by omega, ↓reduceIte, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_Ico, Prod.mk.injEq]
    rintro (⟨u', hu', hu_eq, _⟩ | ⟨i, hi, hu_eq, _⟩ | ⟨i, ⟨_, hik⟩, _, hv_eq⟩)
    · exact hu' (hu_eq ▸ cycle_pow_mem_support hu₀ s)
    · rw [hpow] at hu_eq; have := cycle_pow_injOn hc hu₀ (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr hsk) hu_eq; omega
    · have := cycle_pow_injOn hc hu₀ (Finset.mem_range.mpr hik)
        (Finset.mem_range.mpr (by omega)) (σI.injective hv_eq); omega
  refine ⟨?_, hmem_s, hnot_s⟩; ext ⟨u, v⟩
  simp only [cycleUnwindFinset, show s + 1 ≠ 0 by omega, show s ≠ 0 by omega, ↓reduceIte,
    Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_Ico, Prod.mk.injEq,
    ne_eq]; constructor
  · rintro (⟨u', hu', hx1, hx2⟩ | ⟨i, hi, hx1, hx2⟩ | ⟨i, ⟨hsi, hik⟩, hx1, hx2⟩)
    · exact Or.inr
        ⟨fun h => hu' (hx1 ▸ h.1 ▸ cycle_pow_mem_support hu₀ s), Or.inl ⟨u', hu', hx1, hx2⟩⟩
    · by_cases his : i = s - 1
      · subst his; left; rw [hpow, Nat.sub_add_cancel hs1] at hx1; exact ⟨hx1.symm, hx2.symm⟩
      · refine Or.inr ⟨fun h' => ?_, Or.inr (Or.inl ⟨i, by omega, hx1, hx2⟩)⟩
        rw [hpow] at hx1; have := cycle_pow_injOn hc hu₀ (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr hsk) (hx1.trans h'.1); omega
    · refine Or.inr ⟨fun h' => ?_, Or.inr (Or.inr ⟨i, ⟨by omega, hik⟩, hx1, hx2⟩)⟩
      have := cycle_pow_injOn hc hu₀ (Finset.mem_range.mpr hik)
        (Finset.mem_range.mpr hsk) (hx1.trans h'.1); omega
  · rintro (⟨rfl, rfl⟩ | ⟨hne, ⟨u', hu', hx1, hx2⟩ | ⟨i, hi, hx1, hx2⟩ |
        ⟨i, ⟨hsi, hik⟩, hx1, hx2⟩⟩)
    · exact Or.inr (Or.inl ⟨s - 1, by omega, by rw [hpow, Nat.sub_add_cancel hs1], rfl⟩)
    · exact Or.inl ⟨u', hu', hx1, hx2⟩
    · exact Or.inr (Or.inl ⟨i, by omega, hx1, hx2⟩)
    · by_cases his : i = s
      · subst his; exact absurd ⟨hx1.symm, hx2.symm⟩ hne
      · exact Or.inr (Or.inr ⟨i, ⟨by omega, hik⟩, hx1, hx2⟩)

omit [Fintype U] [Fintype V] in
private lemma image_erase_fst {E M : Finset (U × V)} (hM : IsMatching E M) {e : U × V}
    (he : e ∈ M) : (M.erase e).image Prod.fst = (M.image Prod.fst).erase e.1 := by
  ext x; simp only [Finset.mem_image, Finset.mem_erase]
  exact ⟨fun ⟨a, ⟨hn, ha⟩, hx⟩ => ⟨fun h => hn (hM.2.1 _ ha _ he (hx.trans h)), a, ha, hx⟩,
    fun ⟨hn, a, ha, hx⟩ => ⟨a, ⟨fun h => hn (hx ▸ congrArg Prod.fst h), ha⟩, hx⟩⟩

omit [Fintype U] [Fintype V] in
private lemma image_erase_snd {E M : Finset (U × V)} (hM : IsMatching E M) {e : U × V}
    (he : e ∈ M) : (M.erase e).image Prod.snd = (M.image Prod.snd).erase e.2 := by
  ext y; simp only [Finset.mem_image, Finset.mem_erase]
  exact ⟨fun ⟨a, ⟨hn, ha⟩, hy⟩ => ⟨fun h => hn (hM.2.2 _ ha _ he (hy.trans h)), a, ha, hy⟩,
    fun ⟨hn, a, ha, hy⟩ => ⟨a, ⟨fun h => hn (hy ▸ congrArg Prod.snd h), ha⟩, hy⟩⟩

omit [Fintype U] [Fintype V] in
private lemma isMatching_insert_erase {E M : Finset (U × V)} (hM : IsMatching E M)
    {eOut eIn : U × V} (hE : eIn ∈ E) (h1 : ∀ e ∈ M.erase eOut, e.1 ≠ eIn.1)
    (h2 : ∀ e ∈ M.erase eOut, e.2 ≠ eIn.2) : IsMatching E (insert eIn (M.erase eOut)) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨hE, (Finset.erase_subset _ _).trans hM.1⟩, ?_, ?_⟩
  · intro a ha b hb hf; rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · exact absurd hf.symm (h1 _ hb')
    · exact absurd hf (h1 _ ha')
    · exact hM.2.1 _ (Finset.mem_of_mem_erase ha') _ (Finset.mem_of_mem_erase hb') hf
  · intro a ha b hb hs; rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · exact absurd hs.symm (h2 _ hb')
    · exact absurd hs (h2 _ ha')
    · exact hM.2.2 _ (Finset.mem_of_mem_erase ha') _ (Finset.mem_of_mem_erase hb') hs

private lemma isNearPerfectMatching_shift_right {E N : Finset (U × V)} {u₀ : U} {v₀ v₁ : V}
    (hN : IsNearPerfectMatching E N u₀ v₀) {u : U}
    (hmem : (u, v₁) ∈ N) (hE : (u, v₀) ∈ E) (hv : v₀ ≠ v₁) :
    IsNearPerfectMatching E (insert (u, v₀) (N.erase (u, v₁))) u₀ v₁ := by
  have hu_ne : u ≠ u₀ := fun h =>
    (Finset.mem_erase.mp (hN.2.1 ▸ Finset.mem_image.mpr ⟨_, hmem, rfl⟩)).1 h
  refine ⟨isMatching_insert_erase hN.1 hE
    (fun e he hf => (Finset.mem_erase.mp he).1 (hN.1.2.1 _ (Finset.mem_of_mem_erase he) _ hmem hf))
    (fun e he hs => (Finset.mem_erase.mp
      (hN.2.2 ▸ Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_erase he, hs⟩)).1 rfl), ?_, ?_⟩
  · rw [Finset.image_insert, image_erase_fst hN.1 hmem, hN.2.1]
    exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩)
  · rw [Finset.image_insert, image_erase_snd hN.1 hmem, hN.2.2]
    ext y; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.elim (· ▸ hv) And.left,
      fun hy => if h : y = v₀ then Or.inl h else Or.inr ⟨hy, h⟩⟩

private lemma isNearPerfectMatching_shift_left {E N : Finset (U × V)} {u₀ u₁ : U} {v₀ : V}
    (hN : IsNearPerfectMatching E N u₀ v₀) {v : V}
    (hmem : (u₁, v) ∈ N) (hE : (u₀, v) ∈ E) (hu : u₀ ≠ u₁) :
    IsNearPerfectMatching E (insert (u₀, v) (N.erase (u₁, v))) u₁ v₀ := by
  have hv_ne : v ≠ v₀ := fun h =>
    (Finset.mem_erase.mp (hN.2.2 ▸ Finset.mem_image.mpr ⟨_, hmem, rfl⟩)).1 h
  refine ⟨isMatching_insert_erase hN.1 hE
    (fun e he hf => (Finset.mem_erase.mp
      (hN.2.1 ▸ Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_erase he, hf⟩)).1 rfl)
    (fun e he hs => (Finset.mem_erase.mp he).1 (hN.1.2.2 _ (Finset.mem_of_mem_erase he) _ hmem hs)),
    ?_, ?_⟩
  · rw [Finset.image_insert, image_erase_fst hN.1 hmem, hN.2.1]
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.elim (· ▸ hu) And.left,
      fun hx => if h : x = u₀ then Or.inl h else Or.inr ⟨hx, h⟩⟩
  · rw [Finset.image_insert, image_erase_snd hN.1 hmem, hN.2.2]
    exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩)

private lemma cycleUnwindFinset_step_isNearPerfect {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {done : Finset U}
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset) (hdisj : Disjoint done c.support)
    {u₀ : U} (hu₀ : u₀ ∈ c.support) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ c.support.card) :
    IsNearPerfectMatching E (cycleUnwindFinset hI hF done c u₀ s)
      u₀ (perfectEquiv hI ((c ^ (s - 1)) u₀)) := by
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨h1, hmem0, hstep⟩ := cycleUnwindFinset_step_diff hI hF (done := done) hc_cyc hu₀
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rw [h1]; exact isNearPerfectMatching_erase_of_isPerfectMatching
        (cycleUnwindFinset_zero_isPerfect hI hF hdone hc hdisj hu₀) hmem0
    · obtain ⟨heq, hmem_s, _⟩ := hstep hs_pos hsk; rw [heq]; simp only [Nat.add_sub_cancel]
      have ih' := ih hs_pos (Nat.le_of_lt hsk)
      have hpow : c ((c ^ (s - 1)) u₀) = (c ^ s) u₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs_pos]
      have hE := hF.1.1 (hpow ▸ cycle_edge_mem_F hI hF hc (cycle_pow_mem_support hu₀ (s - 1)))
      have hv_ne : perfectEquiv hI ((c ^ (s - 1)) u₀) ≠ perfectEquiv hI ((c ^ s) u₀) := fun h => by
        have := cycle_pow_injOn hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr hsk) ((perfectEquiv hI).injective h); omega
      exact isNearPerfectMatching_shift_right ih' hmem_s hE hv_ne

/-- Closed-form `MatchingState E` for stage `s` (`0 ≤ s ≤ c.support.card`) along cycle `c`. -/
@[expose] noncomputable def cycleUnwindState {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    {s : ℕ} (hs : s ≤ c.support.card) : MatchingState E :=
  ⟨cycleUnwindFinset hI hF done c u₀ s, by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact Or.inl (cycleUnwindFinset_zero_isPerfect hI hF hdone hc hdisj hu₀)
    · exact Or.inr ⟨u₀, perfectEquiv hI ((c ^ (s - 1)) u₀),
        cycleUnwindFinset_step_isNearPerfect hI hF hdone hc hdisj hu₀ hs_pos hs⟩⟩

/-- Every `cycleUnwindState` is a valid matching state in `Ω(E)`. -/
theorem cycleUnwindState_isMatchingState {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    {s : ℕ} (hs : s ≤ c.support.card) :
    IsMatchingState E (cycleUnwindState hI hF hdone hc hdisj hu₀ hs).1 :=
  (cycleUnwindState hI hF hdone hc hdisj hu₀ hs).2

/-- At stage `1 ≤ s ≤ c.support.card`, `cycleUnwindState` is near-perfect with holes
`(u₀, σ_I (c^(s - 1) u₀))`. -/
theorem cycleUnwindState_holes {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ c.support.card) :
    IsNearPerfectMatching E (cycleUnwindState hI hF hdone hc hdisj hu₀ hs).1
      u₀ (perfectEquiv hI ((c ^ (s - 1)) u₀)) :=
  cycleUnwindFinset_step_isNearPerfect hI hF hdone hc hdisj hu₀ hs1 hs

/-- Closing the active cycle `c` at `s = k` fills the hole `(u₀, σ_I (c^(k-1) u₀))` to reach
the next finished-cycle perfect matching `done ∪ c.support`. -/
lemma cycleUnwindFinset_close_diff {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support) :
    let σI := perfectEquiv hI; let σF := perfectEquiv hF; let k := c.support.card
    Finset.univ.image (fun u => (u, if u ∈ done ∪ c.support then σF u else σI u)) =
      insert (u₀, σI ((c ^ (k - 1)) u₀)) (cycleUnwindFinset hI hF done c u₀ k) ∧
    (u₀, σI ((c ^ (k - 1)) u₀)) ∉ cycleUnwindFinset hI hF done c u₀ k := by
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  let σI := perfectEquiv hI; let σF := perfectEquiv hF; let k := c.support.card
  have hk1 : 1 ≤ k := by have := hc_cyc.two_le_card_support; omega
  have hpi : ∀ x ∈ c.support, σF (c x) = σI x := fun x hx =>
    (mem_iff_perfectEquiv hF (c x) (σI x)).mp (cycle_edge_mem_F hI hF hc hx)
  have hpow : ∀ i : ℕ, c ((c ^ i) u₀) = (c ^ (i + 1)) u₀ :=
    fun i => by rw [pow_succ', Equiv.Perm.mul_apply]
  have hlast : σF u₀ = σI ((c ^ (k - 1)) u₀) := by
    have hlc : c ((c ^ (k - 1)) u₀) = u₀ := by
      rw [hpow, Nat.sub_add_cancel hk1]; exact cycle_pow_card_eq hc_cyc u₀
    conv_lhs => rw [← hlc]; exact hpi _ (cycle_pow_mem_support hu₀ (k - 1))
  have hnot : (u₀, σI ((c ^ (k - 1)) u₀)) ∉ cycleUnwindFinset hI hF done c u₀ k := fun hm =>
    (Finset.mem_erase.mp ((cycleUnwindFinset_step_isNearPerfect hI hF hdone hc hdisj hu₀ hk1
      le_rfl).2.1 ▸ Finset.mem_image.mpr ⟨_, hm, rfl⟩)).1 rfl
  refine ⟨?_, hnot⟩; ext ⟨u, v⟩; dsimp only [cycleUnwindFinset]
  rw [ite_eq_right (fun h => absurd h (by omega))]
  simp only [Finset.Ico_self, Finset.image_empty, Finset.union_empty, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u', h1, h2⟩
    by_cases huc : u' ∈ c.support
    · rcases Finset.mem_image.mp ((cycle_image_range_eq_support hc_cyc hu₀).symm ▸ huc) with
        ⟨i, hi, rfl⟩
      have hi_lt := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst hi0; left
        exact ⟨h1.symm, (by simpa [hu₀] using h2 : σF ((c ^ 0) u₀) = v).symm.trans hlast⟩
      · refine Or.inr (Or.inr
          ⟨i - 1, by omega, by rw [hpow, Nat.sub_add_cancel (by omega)]; exact h1, ?_⟩)
        rw [← (by simpa [cycle_pow_mem_support hu₀ i] using h2 : σF ((c ^ i) u₀) = v)]
        exact (hpi _ (cycle_pow_mem_support hu₀ (i - 1))).symm.trans
          (by rw [hpow, Nat.sub_add_cancel (by omega)])
    · right; left; simp only [huc, or_false] at h2; exact ⟨u', huc, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨i, _, h1, h2⟩)
    · exact ⟨u₀, h1.symm, by simp only [hu₀, or_true, ↓reduceIte, h2]; exact hlast⟩
    · exact ⟨u', h1, by simp only [hu', or_false, h2]⟩
    · refine ⟨c ((c ^ i) u₀), h1, ?_⟩
      simp only [c.apply_mem_support.mpr (cycle_pow_mem_support hu₀ i), or_true, ↓reduceIte, ← h2]
      exact hpi _ (cycle_pow_mem_support hu₀ i)

/-- Ordered list of nontrivial cycles of `π : Equiv.Perm U`, sorted by their minimum support
element under `canonicalOrderU U`. -/
@[expose] noncomputable def orderedCycles (π : Equiv.Perm U) : List (Equiv.Perm U) :=
  let ord := canonicalOrderU U
  let indices : Finset ℕ := π.cycleFactorsFinset.attach.image fun ⟨_, hc⟩ =>
    (ord (canonicalFinsetMin (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support)).1
  (indices.sort (· ≤ ·)).map fun idx =>
    if h : idx < Fintype.card U then π.cycleOf (ord.symm ⟨idx, h⟩) else 1

private lemma cycleOf_eq_of_mem_cycleFactorsFinset {π c : Equiv.Perm U}
    (hc : c ∈ π.cycleFactorsFinset) {u : U} (hu : u ∈ c.support) : π.cycleOf u = c := by
  have hu_pi := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu; by_contra hne
  exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp
    (π.cycleFactorsFinset_pairwise_disjoint
      (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hu_pi) hc hne))
    ((Equiv.Perm.mem_support_cycleOf_iff).mpr ⟨Equiv.Perm.SameCycle.refl _ _, hu_pi⟩) hu

/-- Membership in `orderedCycles π` coincides with membership in `π.cycleFactorsFinset`. -/
lemma mem_orderedCycles_iff (π c : Equiv.Perm U) :
    c ∈ orderedCycles π ↔ c ∈ π.cycleFactorsFinset := by
  classical
  dsimp only [orderedCycles]; set ord := canonicalOrderU U; constructor
  · intro hc; rcases List.mem_map.mp hc with ⟨idx, hidx, rfl⟩
    rcases Finset.mem_image.mp ((Finset.mem_sort _).mp hidx) with ⟨⟨c', hc'⟩, _, he⟩
    have hlt : idx < Fintype.card U := he ▸ (ord _).2
    rw [dite_eq_left_of_eq_true (eq_true hlt),
      show ord.symm ⟨idx, hlt⟩ = canonicalFinsetMin
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support from
        ord.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext he.symm),
      cycleOf_eq_of_mem_cycleFactorsFinset hc' (canonicalFinsetMin_mem _)]
    exact hc'
  · intro hc
    let u₀ := canonicalFinsetMin (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    refine List.mem_map.mpr ⟨(ord u₀).1, Finset.mem_sort _ |>.mpr
      (Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true (ord u₀).2),
      show ord.symm ⟨(ord u₀).1, (ord u₀).2⟩ = u₀ from ord.injective (by simp),
      cycleOf_eq_of_mem_cycleFactorsFinset hc (canonicalFinsetMin_mem _)]

/-- Cycles in `orderedCycles π` appear in strictly increasing `canonicalFinsetMin` order. -/
theorem orderedCycles_sorted (π : Equiv.Perm U) :
    (orderedCycles π).Pairwise (fun c₁ c₂ =>
      ∃ h₁ : c₁.support.Nonempty, ∃ h₂ : c₂.support.Nonempty,
        (canonicalOrderU U (canonicalFinsetMin h₁)).1 <
          (canonicalOrderU U (canonicalFinsetMin h₂)).1) := by
  dsimp only [orderedCycles]; set ord := canonicalOrderU U
  set indices : Finset ℕ := π.cycleFactorsFinset.attach.image fun ⟨_, hc⟩ =>
    (ord (canonicalFinsetMin (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support)).1
  have hpw : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → (∀ x ∈ l, x ∈ indices) →
      l.Pairwise (fun a b => a < b ∧ a ∈ indices ∧ b ∈ indices) := by
    intro l hs hn hm; induction l with | nil => simp | cons a t ih =>
      rw [List.pairwise_cons] at hs ⊢; rw [List.nodup_cons] at hn
      exact ⟨fun b hb => ⟨Nat.lt_of_le_of_ne (hs.1 b hb) (fun h => hn.1 (h ▸ hb)),
        hm a List.mem_cons_self, hm b (List.mem_cons_of_mem _ hb)⟩,
        ih hs.2 hn.2 (fun x hx => hm x (List.mem_cons_of_mem _ hx))⟩
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} ⟨hab, ha, hb⟩ => ?_) (hpw (indices.pairwise_sort (· ≤ ·))
    (indices.sort_nodup (· ≤ ·)) (fun _ hx => (Finset.mem_sort _).mp hx))
  rcases Finset.mem_image.mp ha with ⟨⟨c₁, hc₁⟩, _, h₁⟩
  rcases Finset.mem_image.mp hb with ⟨⟨c₂, hc₂⟩, _, h₂⟩; dsimp only at h₁ h₂
  have hlt₁ : a < Fintype.card U := h₁ ▸ (ord _).2
  have hlt₂ : b < Fintype.card U := h₂ ▸ (ord _).2
  have hs₁ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.nonempty_support
  have hs₂ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.nonempty_support
  rw [dite_eq_left_of_eq_true (eq_true hlt₁), dite_eq_left_of_eq_true (eq_true hlt₂),
    show ord.symm ⟨a, hlt₁⟩ = canonicalFinsetMin hs₁ from
      ord.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext h₁.symm),
    show ord.symm ⟨b, hlt₂⟩ = canonicalFinsetMin hs₂ from
      ord.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext h₂.symm),
    cycleOf_eq_of_mem_cycleFactorsFinset hc₁ (canonicalFinsetMin_mem hs₁),
    cycleOf_eq_of_mem_cycleFactorsFinset hc₂ (canonicalFinsetMin_mem hs₂)]
  exact ⟨hs₁, hs₂, by rw [h₁, h₂]; exact hab⟩

/-- `orderedCycles π` has no duplicate cycles. -/
lemma orderedCycles_nodup (π : Equiv.Perm U) : (orderedCycles π).Nodup :=
  List.nodup_iff_pairwise_ne.mpr <| List.Pairwise.imp
    (fun ⟨_, _, hlt⟩ heq => by subst heq; exact Nat.lt_irrefl _ hlt) (orderedCycles_sorted π)

/-- Distinct cycles in `orderedCycles π` have pairwise disjoint supports. -/
lemma orderedCycles_pairwise_disjoint (π : Equiv.Perm U) :
    (orderedCycles π).Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support) :=
  List.Pairwise.imp_of_mem (fun hc₁ hc₂ hne => Equiv.Perm.disjoint_iff_disjoint_support.mp
    (π.cycleFactorsFinset_pairwise_disjoint ((mem_orderedCycles_iff _ _).mp hc₁)
      ((mem_orderedCycles_iff _ _).mp hc₂) hne)) (orderedCycles_nodup π)

/-- Perfect matching obtained after flipping all vertices in a `π`-invariant set `done`. -/
@[expose] noncomputable def perfectAtDone {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    (done : Finset U) (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) :
    MatchingState E :=
  ⟨Finset.univ.image (fun u => (u, if u ∈ done then perfectEquiv hF u else perfectEquiv hI u)),
    Or.inl (isPerfectMatching_atDone_image hI hF hdone)⟩

/-- Underlying edge finset of `perfectAtDone hI hF done hdone`. -/
lemma perfectAtDone_val {E I F : Finset (U × V)} (hI : IsPerfectMatching E I)
    (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) : (perfectAtDone hI hF done hdone).1 =
    Finset.univ.image (fun u => (u, if u ∈ done then perfectEquiv hF u else perfectEquiv hI u)) :=
  rfl

/-- `perfectAtDone hI hF done hdone` is always a perfect matching in `E`. -/
lemma isPerfectMatching_perfectAtDone {E I F : Finset (U × V)} (hI : IsPerfectMatching E I)
    (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) :
    IsPerfectMatching E (perfectAtDone hI hF done hdone).1 :=
  isPerfectMatching_atDone_image hI hF hdone

private lemma perfectAtDone_empty {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    (hdone : ∀ u, u ∈ (∅ : Finset U) ↔ matchingDiffPerm hI hF u ∈ (∅ : Finset U)) :
    (perfectAtDone hI hF ∅ hdone).1 = I := by
  rw [perfectAtDone_val]; ext ⟨u, v⟩
  simp only [Finset.notMem_empty, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun ⟨u', hu', hv'⟩ => hu' ▸ hv' ▸ (mem_iff_perfectEquiv hI u' _).mpr rfl,
    fun huv => ⟨u, rfl, perfectEquiv_apply hI huv⟩⟩

private lemma perfectAtDone_support {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    (hdone : ∀ u, u ∈ (matchingDiffPerm hI hF).support ↔
      matchingDiffPerm hI hF u ∈ (matchingDiffPerm hI hF).support) :
    (perfectAtDone hI hF (matchingDiffPerm hI hF).support hdone).1 = F := by
  rw [perfectAtDone_val]; ext ⟨u, v⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]; refine ⟨?_, ?_⟩
  · rintro ⟨u', rfl, hv⟩; by_cases hu' : u' ∈ (matchingDiffPerm hI hF).support
    · simp only [hu', ↓reduceIte] at hv; exact hv ▸ (mem_iff_perfectEquiv hF u' _).mpr rfl
    · simp only [hu', ↓reduceIte] at hv
      rw [← hv, (matchingDiffPerm_eq_self_iff hI hF u').mp (Equiv.Perm.notMem_support.mp hu')]
      exact (mem_iff_perfectEquiv hF u' _).mpr rfl
  · intro huv; refine ⟨u, rfl, ?_⟩; have hFv := perfectEquiv_apply hF huv
    by_cases hu : u ∈ (matchingDiffPerm hI hF).support
    · simp [hu, hFv]
    · simp only [hu, ↓reduceIte]
      exact ((matchingDiffPerm_eq_self_iff hI hF u).mp (Equiv.Perm.notMem_support.mp hu)).trans hFv

private lemma isInvariant_of_mem_cycleFactors {π c : Equiv.Perm U}
    (hc : c ∈ π.cycleFactorsFinset) : ∀ u, u ∈ c.support ↔ π u ∈ c.support := fun u => ⟨
  fun hu => (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu ▸ c.apply_mem_support.mpr hu,
  fun hpi => by
    have hx : c⁻¹ (π u) ∈ c.support :=
      Equiv.Perm.support_inv c ▸ c⁻¹.apply_mem_support.mpr (by rwa [Equiv.Perm.support_inv])
    have hmem := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 _ hx
    rw [show c (c⁻¹ (π u)) = π u by simp] at hmem; exact (π.injective hmem) ▸ hx⟩

private lemma cycleUnwind_cons_inv {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} {rest : List (Equiv.Perm U)}
    (hL : ∀ c' ∈ c :: rest, c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : (c :: rest).Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c' ∈ c :: rest, Disjoint done c'.support) :
    (∀ u, u ∈ done ∪ c.support ↔ matchingDiffPerm hI hF u ∈ done ∪ c.support) ∧
    (∀ c' ∈ rest, c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset) ∧
    (∀ c' ∈ rest, Disjoint (done ∪ c.support) c'.support) :=
  ⟨fun u => Finset.mem_union.trans ((or_congr (hdone u)
      (isInvariant_of_mem_cycleFactors (hL c List.mem_cons_self) u)).trans Finset.mem_union.symm),
    fun c' hc' => hL c' (List.mem_cons_of_mem _ hc'),
    fun c' hc' => Finset.disjoint_union_left.mpr
      ⟨hdone_disj c' (List.mem_cons_of_mem _ hc'), (List.pairwise_cons.mp hL_disj).1 c' hc'⟩⟩

private noncomputable def cycleStageList {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    (done : Finset U) (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    (c : Equiv.Perm U) (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) : List (MatchingState E) :=
  let hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  List.ofFn fun i : Fin (c.support.card + 1) =>
    cycleUnwindState hI hF hdone hc hdisj (canonicalFinsetMin_mem hc_cyc.nonempty_support)
      (Nat.le_of_lt_succ i.2)

/-- Stage `0` of `cycleUnwindState` equals the pre-cycle perfect matching `perfectAtDone`. -/
theorem cycleUnwindState_zero {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support) :
    cycleUnwindState hI hF hdone hc hdisj hu₀ (Nat.zero_le _) = perfectAtDone hI hF done hdone :=
  Subtype.ext (cycleUnwindFinset_zero_eq hI hF (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    hdisj hu₀)

private lemma matchingAdj_of_erase {E : Finset (U × V)} {x y : MatchingState E} {e : U × V}
    (hmem : e ∈ x.1) (hy : y.1 = x.1.erase e) : matchingAdj E x y := by
  refine ⟨fun h => Finset.notMem_erase e x.1 (hy ▸ h ▸ hmem), Or.inr (Or.inl
    ⟨⟨hy ▸ Finset.erase_subset _ _, fun hs => Finset.notMem_erase _ _ (hy ▸ hs hmem)⟩, ?_⟩)⟩
  rw [hy, Finset.card_eq_one]; refine ⟨e, ?_⟩; ext a
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨ha, hn⟩ => by_contra fun h => hn ⟨h, ha⟩,
    fun h => by subst h; exact ⟨hmem, fun ⟨hn, _⟩ => hn rfl⟩⟩

private lemma matchingAdj_of_insert {E : Finset (U × V)} {x y : MatchingState E} {e : U × V}
    (hnot : e ∉ x.1) (hy : y.1 = insert e x.1) : matchingAdj E x y := by
  refine ⟨fun h => hnot (h ▸ hy ▸ Finset.mem_insert_self _ _), Or.inl
    ⟨⟨fun _ ha => hy ▸ Finset.mem_insert_of_mem ha, fun hs =>
      hnot (hs (hy ▸ Finset.mem_insert_self _ _))⟩, ?_⟩⟩
  rw [hy, Finset.card_eq_one]; refine ⟨e, ?_⟩; ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨ha, hn⟩ => ha.elim id (fun h => absurd h hn),
    fun h => by subst h; exact ⟨Or.inl rfl, hnot⟩⟩

private lemma matchingAdj_of_insert_erase {E : Finset (U × V)} {x y : MatchingState E}
    {eOut eIn : U × V} (hmem : eOut ∈ x.1) (hnot : eIn ∉ x.1) (hne_e : eOut ≠ eIn)
    (hy : y.1 = insert eIn (x.1.erase eOut)) (hshare : eOut.1 = eIn.1 ∨ eOut.2 = eIn.2) :
    matchingAdj E x y := by
  have hnot' : eOut ∉ y.1 := fun h =>
    ((hy ▸ Finset.mem_insert).mp h).elim hne_e (fun h => (Finset.mem_erase.mp h).1 rfl)
  refine ⟨fun h => hnot' (h ▸ hmem), Or.inr (Or.inr ⟨?_, ?_, eOut,
    Finset.mem_sdiff.mpr ⟨hmem, hnot'⟩, eIn,
    Finset.mem_sdiff.mpr ⟨hy ▸ Finset.mem_insert_self _ _, hnot⟩, hshare⟩)⟩
  · rw [hy, Finset.card_eq_one]; refine ⟨eOut, ?_⟩; ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨ha, hn⟩ => by_contra fun h => hn (Or.inr ⟨h, ha⟩),
      fun h => by subst h; exact ⟨hmem, fun h' => h'.elim hne_e (fun h' => h'.1 rfl)⟩⟩
  · rw [hy, Finset.card_eq_one]; refine ⟨eIn, ?_⟩; ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨ha, hn⟩ => ha.elim id (fun h => absurd h.2 hn),
      fun h => by subst h; exact ⟨Or.inl rfl, hnot⟩⟩

/-- Consecutive stages `s` and `s + 1` of `cycleUnwindState` are adjacent in `MatchingState E`. -/
theorem cycleUnwindState_succ_matchingAdj {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    {s : ℕ} (hs : s < c.support.card) :
    matchingAdj E (cycleUnwindState hI hF hdone hc hdisj hu₀ (Nat.le_of_lt hs))
      (cycleUnwindState hI hF hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)) := by
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨h1, hmem0, hstep_all⟩ := cycleUnwindFinset_step_diff hI hF (done := done) hc_cyc hu₀
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact matchingAdj_of_erase hmem0 h1
  · obtain ⟨hstep, hmem_s, hnot_s⟩ := hstep_all hs_pos hs
    have hne_e : ((c ^ s) u₀, perfectEquiv hI ((c ^ s) u₀)) ≠
        ((c ^ s) u₀, perfectEquiv hI ((c ^ (s - 1)) u₀)) := fun h => by
      have := cycle_pow_injOn hc_cyc hu₀ (Finset.mem_range.mpr hs)
        (Finset.mem_range.mpr (by omega)) ((perfectEquiv hI).injective (congrArg Prod.snd h))
      omega
    exact matchingAdj_of_insert_erase hmem_s hnot_s hne_e hstep (Or.inl rfl)

private lemma cycleUnwindState_close_matchingAdj {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) {done : Finset U} {c : Equiv.Perm U}
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    (hdone' : ∀ u, u ∈ done ∪ c.support ↔ matchingDiffPerm hI hF u ∈ done ∪ c.support)
    (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support) :
    matchingAdj E (cycleUnwindState hI hF hdone hc hdisj hu₀ le_rfl)
      (perfectAtDone hI hF (done ∪ c.support) hdone') := by
  obtain ⟨hclos, hnot⟩ := cycleUnwindFinset_close_diff hI hF hdone hc hdisj hu₀
  exact matchingAdj_of_insert hnot
    (by change (perfectAtDone _ _ _ _).1 = insert _ (cycleUnwindFinset _ _ _ _ _ _)
        rw [perfectAtDone_val, hclos])

private noncomputable def cycleListUnwind {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) (L : List (Equiv.Perm U))
    (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support) : List (MatchingState E) := match L with
  | [] => [perfectAtDone hI hF done hdone]
  | c :: rest =>
    have inv := cycleUnwind_cons_inv hI hF hdone hL hL_disj hdone_disj
    cycleStageList hI hF done hdone c (hL c List.mem_cons_self) (hdone_disj c List.mem_cons_self)
      ++ cycleListUnwind hI hF (done ∪ c.support) inv.1 rest inv.2.1 hL_disj.tail inv.2.2

private lemma cycleListUnwind_head? {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) (L : List (Equiv.Perm U))
    (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support) :
    (cycleListUnwind hI hF done hdone L hL hL_disj hdone_disj).head? =
      some (perfectAtDone hI hF done hdone) := by
  cases L with | nil => rfl | cons c rest =>
    dsimp only [cycleListUnwind, cycleStageList]
    rw [List.head?_append_of_ne_nil _ (by simp), List.ofFn_succ, List.head?_cons]
    exact congrArg some (cycleUnwindState_zero hI hF hdone _ _ _)

private lemma cycleListUnwind_getLast? {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) (L : List (Equiv.Perm U))
    (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support) :
    ∃ hdoneF, (cycleListUnwind hI hF done hdone L hL hL_disj hdone_disj).getLast? =
      some (perfectAtDone hI hF (done ∪ L.foldr (fun c s => c.support ∪ s) ∅) hdoneF) := by
  induction L generalizing done with
  | nil => exact ⟨by simpa using hdone, by simp [cycleListUnwind]⟩
  | cons c rest ih =>
    have inv := cycleUnwind_cons_inv hI hF hdone hL hL_disj hdone_disj
    obtain ⟨hdoneF, hlast⟩ := ih (done ∪ c.support) inv.1 inv.2.1 hL_disj.tail inv.2.2
    have hne : cycleListUnwind hI hF (done ∪ c.support) inv.1 rest inv.2.1 hL_disj.tail inv.2.2 ≠
        [] := fun h => by rw [h] at hlast; simp at hlast
    have hunion : (done ∪ c.support) ∪ rest.foldr (fun c' s => c'.support ∪ s) ∅ =
        done ∪ (c :: rest).foldr (fun c' s => c'.support ∪ s) ∅ := by simp [Finset.union_assoc]
    refine ⟨fun u => hunion ▸ hdoneF u, ?_⟩; dsimp only [cycleListUnwind]
    rw [List.getLast?_append_of_ne_nil _ hne, hlast]; congr 1
    exact Subtype.ext (by simp [perfectAtDone_val, hunion])

private lemma cycleListUnwind_length {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) (L : List (Equiv.Perm U))
    (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support) :
    (cycleListUnwind hI hF done hdone L hL hL_disj hdone_disj).length =
      1 + (L.map (fun c => c.support.card + 1)).sum := by
  induction L generalizing done with | nil => simp [cycleListUnwind] | cons c rest ih =>
    have inv := cycleUnwind_cons_inv hI hF hdone hL hL_disj hdone_disj
    dsimp only [cycleListUnwind, cycleStageList]
    rw [List.length_append, List.length_ofFn,
      ih (done ∪ c.support) inv.1 inv.2.1 (List.pairwise_cons.mp hL_disj).2 inv.2.2]
    simp only [List.map_cons, List.sum_cons]; omega

private lemma pathEdges_append {S : Type*} (l₁ l₂ : List S) (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) :
    pathEdges (l₁ ++ l₂) = pathEdges l₁ ++ [(l₁.getLast hne₁, l₂.head hne₂)] ++ pathEdges l₂ := by
  induction l₁ with
  | nil => contradiction
  | cons a t ih => cases t with
    | nil => cases l₂ with | nil => contradiction | cons b t₂ =>
      rw [show pathEdges [a] = [] from rfl,
        show pathEdges ([a] ++ b :: t₂) = [(a, b)] ++ pathEdges (b :: t₂) from rfl]; simp
    | cons b t₁ =>
      have ih' := ih (List.cons_ne_nil b t₁)
      rw [List.cons_append, List.cons_append, show pathEdges (a :: b :: (t₁ ++ l₂)) =
          (a, b) :: pathEdges (b :: (t₁ ++ l₂)) from rfl,
        show pathEdges (a :: b :: t₁) = (a, b) :: pathEdges (b :: t₁) from rfl,
        ← List.cons_append, ih']; simp

private lemma mem_pathEdges_iff {α : Type*} (l : List α) (e : α × α) :
    e ∈ pathEdges l ↔ ∃ i : ℕ, ∃ hi : i + 1 < l.length, e = (l[i], l[i + 1]) := by
  induction l with
  | nil => rw [show pathEdges ([] : List α) = [] from rfl]; simp
  | cons a t ih => cases t with
    | nil => rw [show pathEdges [a] = [] from rfl]; simp
    | cons b t₁ =>
      rw [show pathEdges (a :: b :: t₁) = (a, b) :: pathEdges (b :: t₁) from rfl, List.mem_cons]
      rw [ih]; constructor
      · rintro (rfl | ⟨i, hi, rfl⟩) <;> [exact ⟨0, by simp, rfl⟩;
          exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩]
      · rintro ⟨i, hi, rfl⟩; cases i with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, by simpa using Nat.lt_of_succ_lt_succ hi, rfl⟩

private lemma mem_pathEdges_ofFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) {e : α × α}
    (he : e ∈ pathEdges (List.ofFn f)) : ∃ i : Fin n, e = (f i.castSucc, f i.succ) := by
  rw [mem_pathEdges_iff] at he; rcases he with ⟨i, hi, rfl⟩; rw [List.length_ofFn] at hi
  exact ⟨⟨i, by omega⟩, by simp only [List.getElem_ofFn]; rfl⟩

private lemma list_ofFn_getLast {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (h : List.ofFn f ≠ []) :
    (List.ofFn f).getLast h = f (Fin.last n) := by
  rw [List.getLast_eq_getElem]; simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
  rfl

private lemma mem_cycleListUnwind_cases {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) (L : List (Equiv.Perm U))
    (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support)
    {x : MatchingState E} (hx : x ∈ cycleListUnwind hI hF done hdone L hL hL_disj hdone_disj) :
    (∃ done' hdone', done ⊆ done' ∧ x = perfectAtDone hI hF done' hdone') ∨
    (∃ c ∈ L, ∃ hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset, ∃ v,
      IsNearPerfectMatching E x.1 (canonicalFinsetMin
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support) v) := by
  induction L generalizing done with
  | nil => simp only [cycleListUnwind, List.mem_singleton] at hx
           exact Or.inl ⟨done, hdone, Finset.Subset.refl _, hx⟩
  | cons c rest ih =>
    have inv := cycleUnwind_cons_inv hI hF hdone hL hL_disj hdone_disj
    have hc := hL c List.mem_cons_self; have hdisj_c := hdone_disj c List.mem_cons_self
    rcases List.mem_append.mp hx with hx_s | hx_t
    · rcases List.mem_ofFn.mp hx_s with ⟨i, rfl⟩
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · refine Or.inl ⟨done, hdone, Finset.Subset.refl _, ?_⟩
        have : i = 0 := Fin.ext hi0; subst this
        exact cycleUnwindState_zero hI hF hdone hc hdisj_c _
      · exact Or.inr ⟨c, List.mem_cons_self, hc, _,
          cycleUnwindState_holes hI hF hdone hc hdisj_c _ hipos (Nat.le_of_lt_succ i.2)⟩
    · rcases ih (done ∪ c.support) inv.1 inv.2.1 hL_disj.tail inv.2.2 hx_t with
        ⟨done', hdone'', hsub, rfl⟩ | ⟨c', hc', hc'', v, hN⟩
      · exact Or.inl ⟨done', hdone'', Finset.subset_union_left.trans hsub, rfl⟩
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hc'', v, hN⟩

private lemma cycleListUnwind_nodup {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) (done : Finset U)
    (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done) (L : List (Equiv.Perm U))
    (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support) :
    (cycleListUnwind hI hF done hdone L hL hL_disj hdone_disj).Nodup := by
  induction L generalizing done with
  | nil => simp [cycleListUnwind]
  | cons c rest ih =>
    have inv := cycleUnwind_cons_inv hI hF hdone hL hL_disj hdone_disj
    have hc := hL c List.mem_cons_self
    have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    let u₀ := canonicalFinsetMin hc_cyc.nonempty_support
    have hu₀ : u₀ ∈ c.support := canonicalFinsetMin_mem hc_cyc.nonempty_support
    have hdisj_c := hdone_disj c List.mem_cons_self
    dsimp only [cycleListUnwind]; rw [List.nodup_append]
    refine ⟨?_, ih (done ∪ c.support) inv.1 inv.2.1 hL_disj.tail inv.2.2, ?_⟩
    · dsimp only [cycleStageList]; rw [List.nodup_ofFn]; intro i j hij; dsimp only at hij
      wlog hij_le : i.1 ≤ j.1 generalizing i j
      · exact (this hij.symm (le_of_not_ge hij_le)).symm
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · by_cases hj0 : j.1 = 0
        · exact Fin.ext (hi0.trans hj0.symm)
        · exfalso; have hzi : i = 0 := Fin.ext hi0; subst hzi
          have hP : IsPerfectMatching E (cycleUnwindState hI hF hdone hc hdisj_c hu₀
              (Nat.le_of_lt_succ (0 : Fin (c.support.card + 1)).2)).1 :=
            cycleUnwindFinset_zero_isPerfect hI hF hdone hc hdisj_c hu₀
          have hN := cycleUnwindState_holes hI hF hdone hc hdisj_c hu₀ (by omega)
            (Nat.le_of_lt_succ j.2)
          rw [hij] at hP; exact not_isNearPerfectMatching_of_isPerfectMatching hP _ _ hN
      · have hNi := cycleUnwindState_holes hI hF hdone hc hdisj_c hu₀ hipos (Nat.le_of_lt_succ i.2)
        have hNj := cycleUnwindState_holes hI hF hdone hc hdisj_c hu₀ (by omega)
          (Nat.le_of_lt_succ j.2); rw [hij] at hNi
        have := cycle_pow_injOn hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega))
          ((perfectEquiv hI).injective (isNearPerfectMatching_unique_holes hNi hNj).2)
        exact Fin.ext (by omega)
    · intro x hx_s y hy_t hxy; subst hxy; dsimp only [cycleStageList] at hx_s
      rcases List.mem_ofFn.mp hx_s with ⟨i, rfl⟩
      rcases mem_cycleListUnwind_cases hI hF (done ∪ c.support) inv.1 rest inv.2.1 hL_disj.tail
        inv.2.2 hy_t with ⟨done', hdone'', hsub, heq_p⟩ | ⟨c', hc', _, _, hNc'⟩
      · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hz : cycleUnwindState hI hF hdone hc hdisj_c hu₀ (Nat.le_of_lt_succ i.2) =
              perfectAtDone hI hF done hdone := by
            have : i = 0 := Fin.ext hi0; subst this
            exact cycleUnwindState_zero hI hF hdone hc hdisj_c hu₀
          rw [hz] at heq_p
          have he₁ : (u₀, perfectEquiv hI u₀) ∈ (perfectAtDone hI hF done hdone).1 := by
            rw [perfectAtDone_val]; exact Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _,
              by simp [Finset.disjoint_right.mp hdisj_c hu₀]⟩
          rw [heq_p, perfectAtDone_val] at he₁
          rcases Finset.mem_image.mp he₁ with ⟨u', _, hu'_eq⟩
          obtain ⟨rfl, hv_eq⟩ := (Prod.mk.injEq ..).mp hu'_eq
          simp only [hsub (Finset.mem_union_right _ hu₀), ↓reduceIte] at hv_eq
          have hpi : matchingDiffPerm hI hF u₀ = c u₀ :=
            ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u₀ hu₀).symm
          exact Equiv.Perm.mem_support.mp hu₀
            (hpi ▸ (matchingDiffPerm_eq_self_iff hI hF u₀).mpr hv_eq.symm)
        · exact not_isNearPerfectMatching_of_isPerfectMatching
            (isPerfectMatching_perfectAtDone hI hF done' hdone'') _ _
            (heq_p ▸ cycleUnwindState_holes hI hF hdone hc hdisj_c hu₀ hipos
              (Nat.le_of_lt_succ i.2))
      · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hP := cycleUnwindFinset_zero_isPerfect hI hF hdone hc hdisj_c hu₀
          have hval : (cycleUnwindState hI hF hdone hc hdisj_c hu₀
              (Nat.le_of_lt_succ i.2)).1 = cycleUnwindFinset hI hF done c u₀ 0 := by
            change cycleUnwindFinset hI hF done c u₀ i.1 = _; rw [hi0]
          exact not_isNearPerfectMatching_of_isPerfectMatching hP _ _ (hval ▸ hNc')
        · exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hL_disj).1 c' hc') hu₀
            ((isNearPerfectMatching_unique_holes (cycleUnwindState_holes hI hF hdone hc hdisj_c hu₀
              hipos (Nat.le_of_lt_succ i.2)) hNc').1 ▸ canonicalFinsetMin_mem _)

private lemma mem_pathEdges_cycleListUnwind {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    (done : Finset U) (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
    (L : List (Equiv.Perm U)) (hL : ∀ c ∈ L, c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
    (hL_sorted : L.Pairwise (fun c₁ c₂ =>
      ∃ h₁ : c₁.support.Nonempty, ∃ h₂ : c₂.support.Nonempty,
        (canonicalOrderU U (canonicalFinsetMin h₁)).1 <
          (canonicalOrderU U (canonicalFinsetMin h₂)).1))
    (hL_disj : L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support))
    (hdone_disj : ∀ c ∈ L, Disjoint done c.support)
    (hcover : ∀ c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset, c' ∈ L ∨ c'.support ⊆ done)
    (hlt : ∀ c ∈ L, ∀ c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset, c' ∉ L →
      ∃ hc : c.support.Nonempty, ∃ hc' : c'.support.Nonempty,
        (canonicalOrderU U (canonicalFinsetMin hc')).1 <
          (canonicalOrderU U (canonicalFinsetMin hc)).1)
    {M M' : MatchingState E}
    (he : (M, M') ∈ pathEdges (cycleListUnwind hI hF done hdone L hL hL_disj hdone_disj)) :
    ∃ (doneA : Finset U) (hdoneA : ∀ u, u ∈ doneA ↔ matchingDiffPerm hI hF u ∈ doneA)
      (c : Equiv.Perm U) (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
      (hdisj : Disjoint doneA c.support),
      let hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      let u₀ := canonicalFinsetMin hc_cyc.nonempty_support
      let hu₀ := canonicalFinsetMin_mem hc_cyc.nonempty_support
      (∀ c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset, ∀ hc' : c'.support.Nonempty,
        ((canonicalOrderU U (canonicalFinsetMin hc')).1 < (canonicalOrderU U u₀).1 →
          c'.support ⊆ doneA) ∧
        ((canonicalOrderU U u₀).1 < (canonicalOrderU U (canonicalFinsetMin hc')).1 →
          Disjoint (doneA ∪ c.support) c'.support)) ∧
      ((∃ s : ℕ, ∃ hs : s < c.support.card,
          M = cycleUnwindState hI hF hdoneA hc hdisj hu₀ (Nat.le_of_lt hs) ∧
          M' = cycleUnwindState hI hF hdoneA hc hdisj hu₀ (Nat.succ_le_of_lt hs)) ∨
       (∃ hdone' : ∀ u, u ∈ doneA ∪ c.support ↔ matchingDiffPerm hI hF u ∈ doneA ∪ c.support,
          M = cycleUnwindState hI hF hdoneA hc hdisj hu₀ le_rfl ∧
          M' = perfectAtDone hI hF (doneA ∪ c.support) hdone')) := by
  induction L generalizing done with
  | nil =>
    rw [show cycleListUnwind hI hF done hdone [] hL hL_disj hdone_disj =
      [perfectAtDone hI hF done hdone] from rfl,
      show pathEdges [perfectAtDone hI hF done hdone] = [] from rfl] at he; simp at he
  | cons c rest ih =>
    have inv := cycleUnwind_cons_inv hI hF hdone hL hL_disj hdone_disj
    have hc := hL c List.mem_cons_self
    have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hdisj_c := hdone_disj c List.mem_cons_self
    let stages := cycleStageList hI hF done hdone c hc hdisj_c
    let tail := cycleListUnwind hI hF (done ∪ c.support) inv.1 rest inv.2.1 hL_disj.tail inv.2.2
    have hne_s : stages ≠ [] := by dsimp [stages, cycleStageList]; simp
    have hne_t : tail ≠ [] := fun h => by
      have hh := cycleListUnwind_head? hI hF (done ∪ c.support) inv.1 rest inv.2.1 hL_disj.tail
        inv.2.2; change tail.head? = _ at hh; rw [h] at hh; simp at hh
    change (M, M') ∈ pathEdges (stages ++ tail) at he
    rw [pathEdges_append stages tail hne_s hne_t] at he
    simp only [List.mem_append, List.mem_singleton] at he
    have hord : ∀ c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset, ∀ hc' : c'.support.Nonempty,
        ((canonicalOrderU U (canonicalFinsetMin hc')).1 <
            (canonicalOrderU U (canonicalFinsetMin hc_cyc.nonempty_support)).1 →
          c'.support ⊆ done) ∧
        ((canonicalOrderU U (canonicalFinsetMin hc_cyc.nonempty_support)).1 <
            (canonicalOrderU U (canonicalFinsetMin hc')).1 →
          Disjoint (done ∪ c.support) c'.support) := fun c' hc'_mem hc' =>
      ⟨fun hlt_c => (hcover c' hc'_mem).elim (fun hmem => False.elim <|
          (List.mem_cons.mp hmem).elim (fun h => by subst h; exact Nat.lt_irrefl _ hlt_c)
            (fun hr => by
              obtain ⟨_, _, hgt⟩ := (List.pairwise_cons.mp hL_sorted).1 c' hr; omega)) id,
        fun hgt_c => by
          have hr : c' ∈ rest := (List.mem_cons.mp (by_contra fun hn => by
            obtain ⟨_, _, hlt'⟩ := hlt c List.mem_cons_self c' hc'_mem hn; omega)).resolve_left
            (fun h => by subst h; exact Nat.lt_irrefl _ hgt_c)
          exact Finset.disjoint_union_left.mpr
            ⟨hdone_disj c' (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hL_disj).1 c' hr⟩⟩
    rcases he with (he_s | he_mid) | he_t
    · obtain ⟨i, hi⟩ := mem_pathEdges_ofFn _ he_s; obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp hi
      exact ⟨done, hdone, c, hc, hdisj_c, hord, Or.inl ⟨i.1, i.2, rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp he_mid
      have ht_head : tail.head hne_t = perfectAtDone hI hF (done ∪ c.support) inv.1 := by
        have hh := cycleListUnwind_head? hI hF (done ∪ c.support) inv.1 rest inv.2.1 hL_disj.tail
          inv.2.2; change tail.head? = _ at hh; rw [List.head?_eq_some_head hne_t] at hh
        exact Option.some.inj hh
      exact ⟨done, hdone, c, hc, hdisj_c, hord, Or.inr ⟨inv.1, list_ofFn_getLast _ hne_s, ht_head⟩⟩
    · refine ih (done ∪ c.support) inv.1 inv.2.1 hL_sorted.tail hL_disj.tail inv.2.2
        (fun c' hc' => (hcover c' hc').elim (fun h => (List.mem_cons.mp h).elim
          (· ▸ Or.inr Finset.subset_union_right) Or.inl)
          (fun hs => Or.inr (hs.trans Finset.subset_union_left)))
        (fun c'' hc'' c' hc' hnot => by
          by_cases hcc : c' = c
          · subst hcc; obtain ⟨h₁, h₂, hlt₁⟩ := (List.pairwise_cons.mp hL_sorted).1 c'' hc''
            exact ⟨h₂, h₁, hlt₁⟩
          · obtain ⟨_, h₂, hlt₁⟩ := hlt c List.mem_cons_self c' hc'
              (fun h => hcc ((List.mem_cons.mp h).resolve_right hnot))
            obtain ⟨_, h₃, hlt₂⟩ := (List.pairwise_cons.mp hL_sorted).1 c'' hc''
            exact ⟨h₃, h₂, Nat.lt_trans hlt₁ hlt₂⟩) he_t

/-- Canonical vertex-simple path between two perfect matchings `I` and `F` in `MatchingState E`,
unwinding the cycles of `matchingDiffPerm hI hF` in deterministic `orderedCycles` order. -/
noncomputable def perfectCanonicalPath {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) : List (MatchingState E) :=
  cycleListUnwind hI hF ∅ (fun _ => by simp) (orderedCycles (matchingDiffPerm hI hF))
    (fun c hc => (mem_orderedCycles_iff _ c).mp hc) (orderedCycles_pairwise_disjoint _)
    (fun _ _ => Finset.disjoint_empty_left _)

/-- Every directed edge along `perfectCanonicalPath hI hF` lies inside a unique active cycle
`c` with sorted finished prefix `done` and is either a stage-`s → s+1` transition or a
stage-`k` cycle closure. -/
theorem mem_pathEdges_perfectCanonicalPath {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F)
    {M M' : MatchingState E} (he : (M, M') ∈ pathEdges (perfectCanonicalPath hI hF)) :
    ∃ (done : Finset U) (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI hF u ∈ done)
      (c : Equiv.Perm U) (hc : c ∈ (matchingDiffPerm hI hF).cycleFactorsFinset)
      (hdisj : Disjoint done c.support),
      let hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      let u₀ := canonicalFinsetMin hc_cyc.nonempty_support
      let hu₀ := canonicalFinsetMin_mem hc_cyc.nonempty_support
      (∀ c' ∈ (matchingDiffPerm hI hF).cycleFactorsFinset, ∀ hc' : c'.support.Nonempty,
        ((canonicalOrderU U (canonicalFinsetMin hc')).1 < (canonicalOrderU U u₀).1 →
          c'.support ⊆ done) ∧
        ((canonicalOrderU U u₀).1 < (canonicalOrderU U (canonicalFinsetMin hc')).1 →
          Disjoint (done ∪ c.support) c'.support)) ∧
      ((∃ s : ℕ, ∃ hs : s < c.support.card,
          M = cycleUnwindState hI hF hdone hc hdisj hu₀ (Nat.le_of_lt hs) ∧
          M' = cycleUnwindState hI hF hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)) ∨
       (∃ hdone' : ∀ u, u ∈ done ∪ c.support ↔ matchingDiffPerm hI hF u ∈ done ∪ c.support,
          M = cycleUnwindState hI hF hdone hc hdisj hu₀ le_rfl ∧
          M' = perfectAtDone hI hF (done ∪ c.support) hdone')) :=
  mem_pathEdges_cycleListUnwind hI hF ∅ (fun _ => by simp) (orderedCycles (matchingDiffPerm hI hF))
    (fun c hc => (mem_orderedCycles_iff _ c).mp hc) (orderedCycles_sorted _)
    (orderedCycles_pairwise_disjoint _) (fun _ _ => Finset.disjoint_empty_left _)
    (fun c' hc' => Or.inl ((mem_orderedCycles_iff _ c').mpr hc'))
    (fun _ _ c' hc' hnot => absurd ((mem_orderedCycles_iff _ c').mpr hc') hnot) he

/-- `perfectCanonicalPath hI hF` starts at `I`. -/
theorem perfectCanonicalPath_head? {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) :
    (perfectCanonicalPath hI hF).head? = some ⟨I, Or.inl hI⟩ := by
  dsimp only [perfectCanonicalPath]; rw [cycleListUnwind_head?]
  exact congrArg some (Subtype.ext (perfectAtDone_empty hI hF _))

private lemma mem_foldr_support {L : List (Equiv.Perm U)} {u : U} :
    u ∈ L.foldr (fun (c : Equiv.Perm U) s => c.support ∪ s) ∅ ↔ ∃ c ∈ L, u ∈ c.support := by
  induction L with | nil => simp | cons a t ih => simp [ih]

private lemma orderedCycles_foldr_support {π : Equiv.Perm U} :
    (orderedCycles π).foldr (fun c s => c.support ∪ s) ∅ = π.support := by
  ext u; rw [mem_foldr_support]
  exact ⟨fun ⟨c, hc, hu⟩ => Equiv.Perm.mem_cycleFactorsFinset_support_le
      ((mem_orderedCycles_iff π c).mp hc) hu,
    fun hu => ⟨π.cycleOf u, (mem_orderedCycles_iff π _).mpr
      (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hu),
      (Equiv.Perm.mem_support_cycleOf_iff).mpr ⟨Equiv.Perm.SameCycle.refl _ _, hu⟩⟩⟩

/-- `perfectCanonicalPath hI hF` ends at `F`. -/
theorem perfectCanonicalPath_getLast? {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) :
    (perfectCanonicalPath hI hF).getLast? = some ⟨F, Or.inl hF⟩ := by
  dsimp only [perfectCanonicalPath]
  obtain ⟨hdoneF, hlast⟩ := cycleListUnwind_getLast? hI hF ∅ (fun _ => by simp)
    (orderedCycles (matchingDiffPerm hI hF)) (fun c hc => (mem_orderedCycles_iff _ c).mp hc)
    (orderedCycles_pairwise_disjoint _) (fun _ _ => Finset.disjoint_empty_left _)
  rw [hlast]; refine congrArg some (Subtype.ext ?_)
  have hunion : (∅ : Finset U) ∪ (orderedCycles (matchingDiffPerm hI hF)).foldr
      (fun c s => c.support ∪ s) ∅ = (matchingDiffPerm hI hF).support := by
    rw [Finset.empty_union, orderedCycles_foldr_support]
  have hval : (perfectAtDone hI hF ((∅ : Finset U) ∪ (orderedCycles (matchingDiffPerm hI hF)).foldr
      (fun c s => c.support ∪ s) ∅) hdoneF).1 =
      (perfectAtDone hI hF (matchingDiffPerm hI hF).support (fun u => hunion ▸ hdoneF u)).1 := by
    simp only [perfectAtDone_val, hunion]
  rw [hval]; exact perfectAtDone_support hI hF _

/-- `perfectCanonicalPath hI hF` is vertex-simple (duplicate-free). -/
theorem perfectCanonicalPath_nodup {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) :
    (perfectCanonicalPath hI hF).Nodup := cycleListUnwind_nodup hI hF _ _ _ _ _ _

/-- Every consecutive transition along `perfectCanonicalPath hI hF` is a `matchingAdj` move. -/
theorem perfectCanonicalPath_adj {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) :
    ∀ e ∈ pathEdges (perfectCanonicalPath hI hF), matchingAdj E e.1 e.2 := by
  rintro ⟨M, M'⟩ he
  obtain ⟨_, hdone, c, hc, hdisj, _, ⟨s, hs, rfl, rfl⟩ | ⟨hdone', rfl, rfl⟩⟩ :=
    mem_pathEdges_perfectCanonicalPath hI hF he
  · exact cycleUnwindState_succ_matchingAdj hI hF hdone hc hdisj (canonicalFinsetMin_mem _) hs
  · exact cycleUnwindState_close_matchingAdj hI hF hdone hdone' hc hdisj (canonicalFinsetMin_mem _)

/-- The edge length of `perfectCanonicalPath hI hF` is at most `2 * Fintype.card U`. -/
theorem perfectCanonicalPath_length_le {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) :
    (pathEdges (perfectCanonicalPath hI hF)).length ≤ 2 * Fintype.card U := by
  have hlen : (pathEdges (perfectCanonicalPath hI hF)).length =
      (perfectCanonicalPath hI hF).length - 1 := by
    change ((perfectCanonicalPath hI hF).zip (perfectCanonicalPath hI hF).tail).length = _
    simp [List.length_zip]
  rw [hlen]; dsimp only [perfectCanonicalPath]; rw [cycleListUnwind_length, Nat.add_sub_cancel_left]
  set π := matchingDiffPerm hI hF
  have hsum : ∀ (L : List (Equiv.Perm U)), (∀ c ∈ L, 2 ≤ c.support.card) →
      (L.map (fun c => c.support.card + 1)).sum ≤ 2 * (L.map (fun c => c.support.card)).sum := by
    intro L hL; induction L with | nil => simp | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have := hL a List.mem_cons_self
      have := ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)); omega
  have hbi : ∀ (L : List (Equiv.Perm U)),
      L.Pairwise (fun c₁ c₂ => Disjoint c₁.support c₂.support) →
      (L.map (fun (c : Equiv.Perm U) => c.support.card)).sum ≤
        (L.foldr (fun (c : Equiv.Perm U) s => c.support ∪ s) ∅).card := by
    intro L hLd; induction L with | nil => simp | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have had : Disjoint a.support (t.foldr (fun (c : Equiv.Perm U) s => c.support ∪ s) ∅) :=
        Finset.disjoint_right.mpr fun u hu => let ⟨c, hc, huc⟩ := mem_foldr_support.mp hu
          Finset.disjoint_right.mp ((List.pairwise_cons.mp hLd).1 c hc) huc
      rw [List.foldr_cons, Finset.card_union_of_disjoint had]
      exact Nat.add_le_add_left (ih hLd.tail) _
  have hsum' := hsum (orderedCycles π) fun c hc =>
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
      ((mem_orderedCycles_iff π c).mp hc)).1.two_le_card_support
  have hcard : ((orderedCycles π).map (fun c => c.support.card)).sum ≤ Fintype.card U :=
    (hbi _ (orderedCycles_pairwise_disjoint π)).trans
      (by rw [orderedCycles_foldr_support]; exact Finset.card_le_univ _)
  omega

end CycleUnwinding

section AlternatingAugmentingWalk

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private lemma altWalkNext_exists {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) {u : U}
    (hv : perfectEquiv hMstar u ≠ v₀) : ∃ u' : U, (u', perfectEquiv hMstar u) ∈ M :=
  let ⟨e, he, hev⟩ := Finset.mem_image.mp (hM.2.2 ▸ Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩)
  ⟨e.1, hev ▸ he⟩

private noncomputable def altWalkNext {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) (u : U) : U :=
  if hv : perfectEquiv hMstar u = v₀ then u else Classical.choose (altWalkNext_exists hM hMstar hv)

private lemma altWalkNext_mem {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) {u : U}
    (hv : perfectEquiv hMstar u ≠ v₀) : (altWalkNext hM hMstar u, perfectEquiv hMstar u) ∈ M := by
  dsimp only [altWalkNext]; split_ifs with hv'
  · exact absurd hv' hv
  · exact Classical.choose_spec (altWalkNext_exists hM hMstar hv')

private noncomputable def altWalkSeq {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) : ℕ → U
  | 0 => u₀ | i + 1 => altWalkNext hM hMstar (altWalkSeq hM hMstar i)

private lemma altWalkSeq_injOn {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) {r : ℕ}
    (hr : ∀ j < r, perfectEquiv hMstar (altWalkSeq hM hMstar j) ≠ v₀) :
    ∀ a ≤ r, ∀ b ≤ r, altWalkSeq hM hMstar a = altWalkSeq hM hMstar b → a = b := by
  intro a ha; induction a with
  | zero => intro b hb heq; cases b with
    | zero => rfl
    | succ b' =>
      have hm := altWalkNext_mem hM hMstar (hr b' (by omega))
      change (altWalkSeq hM hMstar (b' + 1), _) ∈ M at hm; rw [← heq] at hm
      exact absurd rfl (Finset.mem_erase.mp (hM.2.1 ▸ Finset.mem_image.mpr ⟨_, hm, rfl⟩)).1
  | succ a' ih => intro b hb heq; cases b with
    | zero =>
      have hm := altWalkNext_mem hM hMstar (hr a' (by omega))
      change (altWalkSeq hM hMstar (a' + 1), _) ∈ M at hm; rw [heq] at hm
      exact absurd rfl (Finset.mem_erase.mp (hM.2.1 ▸ Finset.mem_image.mpr ⟨_, hm, rfl⟩)).1
    | succ b' =>
      have h1 := altWalkNext_mem hM hMstar (hr a' (by omega))
      have h2 := altWalkNext_mem hM hMstar (hr b' (by omega))
      rw [ih (by omega) b' (by omega)
        ((perfectEquiv hMstar).injective (congrArg Prod.snd (hM.1.2.1 _ h1 _ h2 heq)))]

private lemma altWalkSeq_terminates {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) :
    ∃ t : ℕ, perfectEquiv hMstar (altWalkSeq hM hMstar t) = v₀ := by
  by_contra hn; push Not at hn
  have hinj : Set.InjOn (altWalkSeq hM hMstar) (Finset.range (Fintype.card U + 1)) :=
    fun a ha b hb => altWalkSeq_injOn hM hMstar (fun j _ => hn j) a
      (Nat.le_of_lt (Finset.mem_range.mp ha)) b (Nat.le_of_lt (Finset.mem_range.mp hb))
  have h1 := Finset.card_image_of_injOn hinj
  have h2 := Finset.card_le_univ ((Finset.range (Fintype.card U + 1)).image (altWalkSeq hM hMstar))
  rw [Finset.card_range] at *; omega

private noncomputable def altWalkFinset {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar)
    (t : ℕ) : ℕ → Finset (U × V)
  | 0 => M
  | s + 1 => let N := altWalkFinset hM hMstar t s
    if s < t then let v := perfectEquiv hMstar (altWalkSeq hM hMstar s)
      insert (altWalkSeq hM hMstar s, v) (N.erase (altWalkSeq hM hMstar (s + 1), v))
    else insert (altWalkSeq hM hMstar t, v₀) N

private lemma altWalkFinset_inv {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) (t : ℕ)
    (ht_lt : ∀ j < t, perfectEquiv hMstar (altWalkSeq hM hMstar j) ≠ v₀) {s : ℕ} (hs : s ≤ t) :
    IsNearPerfectMatching (M ∪ Mstar) (altWalkFinset hM hMstar t s) (altWalkSeq hM hMstar s) v₀ ∧
    ∀ j, s ≤ j → j < t →
      (altWalkSeq hM hMstar (j + 1), perfectEquiv hMstar (altWalkSeq hM hMstar j)) ∈
        altWalkFinset hM hMstar t s := by
  induction s with
  | zero => exact ⟨⟨⟨Finset.subset_union_left, hM.1.2.1, hM.1.2.2⟩, hM.2.1, hM.2.2⟩,
      fun j _ hj => altWalkNext_mem hM hMstar (ht_lt j hj)⟩
  | succ s ih =>
    obtain ⟨hN, hrem⟩ := ih (Nat.le_of_lt hs)
    dsimp only [altWalkFinset]; simp only [show s < t from hs, ↓reduceIte]
    have hu_ne : altWalkSeq hM hMstar s ≠ altWalkSeq hM hMstar (s + 1) := fun h => by
      have := altWalkSeq_injOn hM hMstar ht_lt s (Nat.le_of_lt hs) (s + 1) hs h; omega
    refine ⟨isNearPerfectMatching_shift_left hN (hrem s le_rfl hs)
      (Finset.mem_union_right _ ((mem_iff_perfectEquiv hMstar _ _).mpr rfl)) hu_ne,
      fun j hjs hj => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq => by
        have := altWalkSeq_injOn hM hMstar ht_lt j (Nat.le_of_lt hj) s (Nat.le_of_lt hs)
          ((perfectEquiv hMstar).injective (congrArg Prod.snd heq)); omega, hrem j (by omega) hj⟩)⟩

private noncomputable def altWalkLen {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) : ℕ :=
  @Nat.find _ (Classical.decPred _) (altWalkSeq_terminates hM hMstar)

private noncomputable def altWalkElem {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar)
    (i : Fin (altWalkLen hM hMstar + 2)) : MatchingState E :=
  ⟨altWalkFinset hM hMstar (altWalkLen hM hMstar) i.1, by
    let t := altWalkLen hM hMstar
    have ht_lt : ∀ j < t, _ := fun _ hj =>
      @Nat.find_min _ (Classical.decPred _) (altWalkSeq_terminates hM hMstar) _ hj
    have hsub : M ∪ Mstar ⊆ E := Finset.union_subset hM.1.1 hMstar.1.1
    by_cases hi : i.1 ≤ t
    · have hN := (altWalkFinset_inv hM hMstar t ht_lt hi).1
      exact Or.inr ⟨altWalkSeq hM hMstar i.1, v₀,
        ⟨⟨hN.1.1.trans hsub, hN.1.2.1, hN.1.2.2⟩, hN.2.1, hN.2.2⟩⟩
    · have hi_eq : i.1 = t + 1 := by have := i.2; omega
      have hP := isPerfectMatching_insert_of_isNearPerfectMatching
        (altWalkFinset_inv hM hMstar t ht_lt le_rfl).1
        (Finset.mem_union_right _ ((mem_iff_perfectEquiv hMstar _ _).mpr
          (@Nat.find_spec _ (Classical.decPred _) (altWalkSeq_terminates hM hMstar))))
      have hval : altWalkFinset hM hMstar t i.1 =
          insert (altWalkSeq hM hMstar t, v₀) (altWalkFinset hM hMstar t t) := by
        rw [hi_eq]; simp [altWalkFinset]
      exact Or.inl (hval ▸ ⟨⟨hP.1.1.trans hsub, hP.1.2.1, hP.1.2.2⟩, hP.2.1, hP.2.2⟩)⟩

/-- Alternating augmenting walk in `MatchingState E` from a near-perfect matching `M` with holes
`(u₀, v₀)` to a perfect matching inside `M ∪ Mstar`. -/
noncomputable def alternatingAugmentingWalk {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) :
    List (MatchingState E) := List.ofFn (altWalkElem hM hMstar)

/-- `alternatingAugmentingWalk hM hMstar` starts at `M`, ends at a perfect matching in
`M ∪ Mstar`, visits no state twice, uses only edges of `M ∪ Mstar`, and makes only valid
`matchingAdj E` transitions. -/
theorem alternatingAugmentingWalk_adj {E M Mstar : Finset (U × V)} {u₀ : U} {v₀ : V}
    (hM : IsNearPerfectMatching E M u₀ v₀) (hMstar : IsPerfectMatching E Mstar) :
    let γ := alternatingAugmentingWalk hM hMstar
    γ.head? = some ⟨M, Or.inr ⟨u₀, v₀, hM⟩⟩ ∧
    (∃ M', γ.getLast? = some M' ∧ IsPerfectMatching (M ∪ Mstar) M'.1) ∧
    γ.Nodup ∧ (∀ x ∈ γ, x.1 ⊆ M ∪ Mstar) ∧ ∀ e ∈ pathEdges γ, matchingAdj E e.1 e.2 := by
  dsimp only [alternatingAugmentingWalk]; set t := altWalkLen hM hMstar
  have ht_lt : ∀ j < t, _ := fun _ hj =>
    @Nat.find_min _ (Classical.decPred _) (altWalkSeq_terminates hM hMstar) _ hj
  have hNt := (altWalkFinset_inv hM hMstar t ht_lt le_rfl).1
  have hPt := isPerfectMatching_insert_of_isNearPerfectMatching hNt
    (Finset.mem_union_right _ ((mem_iff_perfectEquiv hMstar _ _).mpr
      (@Nat.find_spec _ (Classical.decPred _) (altWalkSeq_terminates hM hMstar))))
  have hlast : (altWalkElem hM hMstar (Fin.last (t + 1))).1 =
      insert (altWalkSeq hM hMstar t, v₀) (altWalkFinset hM hMstar t t) := by
    change altWalkFinset hM hMstar t (t + 1) = _; simp [altWalkFinset]
  refine ⟨by rw [List.ofFn_succ, List.head?_cons]; rfl,
    ⟨_, List.getLast?_eq_some_getLast (by simp), by rw [list_ofFn_getLast, hlast]; exact hPt⟩,
    ?_, ?_, ?_⟩
  · rw [List.nodup_ofFn]; intro i j hij; wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have hval := congrArg Subtype.val hij; dsimp only [altWalkElem] at hval
    by_cases hj : j.1 ≤ t
    · have hNi := (altWalkFinset_inv hM hMstar t ht_lt (hle.trans hj)).1; rw [hval] at hNi
      exact Fin.ext (altWalkSeq_injOn hM hMstar ht_lt i.1 (hle.trans hj) j.1 hj
        (isNearPerfectMatching_unique_holes hNi (altWalkFinset_inv hM hMstar t ht_lt hj).1).1)
    · have hj_eq : j.1 = t + 1 := by have := j.2; omega
      by_cases hi : i.1 ≤ t
      · exfalso; have hNi := (altWalkFinset_inv hM hMstar t ht_lt hi).1
        have hPj : IsPerfectMatching (M ∪ Mstar) (altWalkFinset hM hMstar t j.1) := by
          rw [hj_eq]; simpa [altWalkFinset] using hPt
        rw [hval] at hNi; exact not_isNearPerfectMatching_of_isPerfectMatching hPj _ _ hNi
      · exact Fin.ext (by have := i.2; omega)
  · intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    by_cases hi : i.1 ≤ t
    · exact (altWalkFinset_inv hM hMstar t ht_lt hi).1.1.1
    · have hi_eq : i.1 = t + 1 := by have := i.2; omega
      change altWalkFinset hM hMstar t i.1 ⊆ M ∪ Mstar
      rw [hi_eq]; simpa [altWalkFinset] using hPt.1.1
  · intro e he; obtain ⟨i, hi⟩ := mem_pathEdges_ofFn _ he; rw [hi]
    have hi_le : i.1 ≤ t := by have := i.2; omega
    by_cases hi1 : i.1 + 1 ≤ t
    · have hN := (altWalkFinset_inv hM hMstar t ht_lt hi_le).1
      have hnot : (altWalkSeq hM hMstar i.1, perfectEquiv hMstar (altWalkSeq hM hMstar i.1)) ∉
          altWalkFinset hM hMstar t i.1 := fun h =>
        (Finset.mem_erase.mp (hN.2.1 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
      have hne_e : (altWalkSeq hM hMstar (i.1 + 1),
            perfectEquiv hMstar (altWalkSeq hM hMstar i.1)) ≠
          (altWalkSeq hM hMstar i.1, perfectEquiv hMstar (altWalkSeq hM hMstar i.1)) := fun h => by
        have := altWalkSeq_injOn hM hMstar ht_lt (i.1 + 1) hi1 i.1 hi_le (congrArg Prod.fst h)
        omega
      refine matchingAdj_of_insert_erase ((altWalkFinset_inv hM hMstar t ht_lt hi_le).2 i.1 le_rfl
        (by omega)) hnot hne_e ?_ (Or.inr rfl)
      change altWalkFinset hM hMstar t (i.succ : ℕ) =
        insert _ ((altWalkFinset hM hMstar t (i.castSucc : ℕ)).erase _)
      rw [Fin.val_succ, Fin.val_castSucc]; simp [altWalkFinset, show i.1 < t by omega]
    · have hit : i.1 = t := by omega
      have hnot : (altWalkSeq hM hMstar t, v₀) ∉ altWalkFinset hM hMstar t t := fun h =>
        (Finset.mem_erase.mp (hNt.2.1 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
      refine matchingAdj_of_insert (by
        change _ ∉ altWalkFinset hM hMstar t (i.castSucc : ℕ)
        rw [Fin.val_castSucc, hit]; exact hnot) ?_
      change altWalkFinset hM hMstar t (i.succ : ℕ) =
        insert _ (altWalkFinset hM hMstar t (i.castSucc : ℕ))
      rw [Fin.val_succ, Fin.val_castSucc, hit]; simp [altWalkFinset]
end AlternatingAugmentingWalk
end PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingDecomposition
