module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Free Associative Word Algebras, Right Permutation Actions, and One-Line Embedding

This module develops the homogeneous degree structure and right symmetric-group action on free
associative algebras of words `MonoidAlgebra R (FreeMonoid α)` under standard Lean axioms:

1. **Word generators and homogeneous word submodules**:
   - letter generators `DescentAlgebra.wordGen` in `MonoidAlgebra R (FreeMonoid (Fin n))`;
   - degree-`k` homogeneous submodules `DescentAlgebra.homogeneousWordSubmodule` of
     `MonoidAlgebra R (FreeMonoid α)` spanned by words of length `k`, characterized by support
     word length.
2. **Right permutation actions on words and word anagrams**:
   - the length-`k` right action `DescentAlgebra.permActWordLen` of `Equiv.Perm (Fin k)` on
     `FreeMonoid α` permuting positions of length-`k` words and fixing words of other lengths,
     together with its degree-`n` specialization `DescentAlgebra.permActWord`;
   - the word anagram relation `DescentAlgebra.AreWordAnagrams` and its equivalence with lying in
     the same `Equiv.Perm (Fin u.toList.length)`-orbit;
   - the linear right action `DescentAlgebra.rightActPerm` and bilinear group-algebra right action
     `DescentAlgebra.rightAct` on `MonoidAlgebra R (FreeMonoid (Fin n))`.
3. **One-line notation embedding**:
   - the one-line word `DescentAlgebra.permWord` of `σ : Equiv.Perm (Fin n)` and its linear
     extension `DescentAlgebra.olnEmbed`, proving injectivity and right
     `MonoidAlgebra R (Equiv.Perm (Fin n))`-equivariance (`DescentAlgebra.rightAct_olnEmbed`).

## Main declarations

- `DescentAlgebra.wordGen`, `DescentAlgebra.homogeneousWordSubmodule`,
  `DescentAlgebra.mem_homogeneousWordSubmodule_iff`.
- `DescentAlgebra.permActWordLen`, `DescentAlgebra.AreWordAnagrams`,
  `DescentAlgebra.areWordAnagrams_iff_exists_permActWordLen`, `DescentAlgebra.permActWord`.
- `DescentAlgebra.rightActPerm`, `DescentAlgebra.rightAct`, `DescentAlgebra.rightAct_mul`.
- `DescentAlgebra.permWord`, `DescentAlgebra.olnEmbed`, `DescentAlgebra.olnEmbed_injective`,
  `DescentAlgebra.rightAct_olnEmbed`.
-/

public section

namespace DescentAlgebra

open Finset

/-! ### Word generators and homogeneous submodules -/

section HomogeneousWords

/-- Computable scoped `DecidableEq` instance on `FreeMonoid α` induced by `FreeMonoid.ext_iff`. -/
scoped instance instDecidableEqFreeMonoid {α : Type*} [DecidableEq α] :
    DecidableEq (FreeMonoid α) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm

/-- The generator $\underline{i}$ of the free algebra `MonoidAlgebra R (FreeMonoid (Fin n))`
corresponding to `i : Fin n`. -/
noncomputable def wordGen (R : Type*) [Semiring R] {n : ℕ} (i : Fin n) :
    MonoidAlgebra R (FreeMonoid (Fin n)) :=
  MonoidAlgebra.single (FreeMonoid.of i) 1

/-- Explicit formula for `wordGen`. -/
theorem wordGen_def (R : Type*) [Semiring R] {n : ℕ} (i : Fin n) :
    wordGen R i = MonoidAlgebra.single (FreeMonoid.of i) 1 := by rfl

/-- The degree-`k` homogeneous submodule of `MonoidAlgebra R (FreeMonoid α)`, spanned over `R`
by the basis monomials `MonoidAlgebra.single w 1` of words `w : FreeMonoid α` of length `k`. -/
noncomputable def homogeneousWordSubmodule (R : Type*) [Semiring R] (α : Type*) (k : ℕ) :
    Submodule R (MonoidAlgebra R (FreeMonoid α)) :=
  Submodule.span R
    ((fun w : FreeMonoid α ↦ MonoidAlgebra.single w (1 : R)) '' { w | w.toList.length = k })

/-- Defining span presentation of `homogeneousWordSubmodule`. -/
theorem homogeneousWordSubmodule_def (R : Type*) [Semiring R] (α : Type*) (k : ℕ) :
    homogeneousWordSubmodule R α k =
      Submodule.span R
        ((fun w : FreeMonoid α ↦ MonoidAlgebra.single w (1 : R)) ''
          { w | w.toList.length = k }) := by rfl

/-- Membership in `homogeneousWordSubmodule R α k` holds if and only if every word in the support
of `f` has length `k`. -/
theorem mem_homogeneousWordSubmodule_iff {R : Type*} [Semiring R] {α : Type*} {k : ℕ}
    {f : MonoidAlgebra R (FreeMonoid α)} :
    f ∈ homogeneousWordSubmodule R α k ↔ ∀ w ∈ f.coeff.support, w.toList.length = k := by
  classical
  constructor
  · intro hf
    let S : Submodule R (MonoidAlgebra R (FreeMonoid α)) :=
      { carrier := { g | ∀ w ∈ g.coeff.support, w.toList.length = k }
        zero_mem' := by simp
        add_mem' := fun {g₁ g₂} hg₁ hg₂ w hw ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw₁ | hw₂
          · exact hg₁ w hw₁
          · exact hg₂ w hw₂
        smul_mem' := fun r {g} hg w hw ↦ hg w (Finsupp.support_smul hw) }
    have hle : homogeneousWordSubmodule R α k ≤ S := by
      rw [homogeneousWordSubmodule_def, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩ u hu
      rw [MonoidAlgebra.coeff_single] at hu
      have huw : u = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      simpa [huw] using hw
    exact hle hf
  · intro hf
    rw [← f.sum_coeff_single, Finsupp.sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hsm : MonoidAlgebra.single w (f.coeff w) =
        f.coeff w • MonoidAlgebra.single w (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsm]
    refine Submodule.smul_mem _ (f.coeff w) (Submodule.subset_span ?_)
    exact ⟨w, hf w hw, rfl⟩

/-- Any monomial `MonoidAlgebra.single w r` supported on a word `w` of length `k` lies in
`homogeneousWordSubmodule R α k`. -/
theorem single_mem_homogeneousWordSubmodule_of_length (R : Type*) [Semiring R] {α : Type*}
    {k : ℕ} {w : FreeMonoid α} (hw : w.toList.length = k) (r : R) :
    MonoidAlgebra.single w r ∈ homogeneousWordSubmodule R α k := by
  classical
  rw [mem_homogeneousWordSubmodule_iff]
  intro u hu
  rw [MonoidAlgebra.coeff_single] at hu
  have huw : u = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  rwa [huw]

/-- Each letter generator `wordGen R i` is homogeneous of degree `1`. -/
theorem wordGen_mem_homogeneousWordSubmodule (R : Type*) [Semiring R] {n : ℕ} (i : Fin n) :
    wordGen R i ∈ homogeneousWordSubmodule R (Fin n) 1 := by
  rw [wordGen_def]
  exact single_mem_homogeneousWordSubmodule_of_length R (by simp) 1

end HomogeneousWords

/-! ### Right permutation action on words and word anagrams -/

section WordActionAndAnagrams

/-- Right action of `σ : Equiv.Perm (Fin k)` on `FreeMonoid α`:
on length-`k` words, `(w₀ ⋯ w_{k-1}) · σ = w_{σ 0} ⋯ w_{σ (k-1)}`; words of length `≠ k` are
fixed. -/
def permActWordLen {α : Type*} {k : ℕ} (w : FreeMonoid α) (σ : Equiv.Perm (Fin k)) :
    FreeMonoid α :=
  if h : w.toList.length = k then
    FreeMonoid.ofList (List.ofFn fun i : Fin k ↦ w.toList.get ((σ i).cast h.symm))
  else w

/-- Defining formula for `permActWordLen`. -/
theorem permActWordLen_def {α : Type*} {k : ℕ} (w : FreeMonoid α) (σ : Equiv.Perm (Fin k)) :
    permActWordLen w σ =
      if h : w.toList.length = k then
        FreeMonoid.ofList (List.ofFn fun i : Fin k ↦ w.toList.get ((σ i).cast h.symm))
      else w := by rfl

/-- Formula for `permActWordLen` on a word of length `k`. -/
theorem permActWordLen_of_length {α : Type*} {k : ℕ} {w : FreeMonoid α}
    (h : w.toList.length = k) (σ : Equiv.Perm (Fin k)) :
    permActWordLen w σ =
      FreeMonoid.ofList (List.ofFn fun i : Fin k ↦ w.toList.get ((σ i).cast h.symm)) := by
  rw [permActWordLen_def]
  split_ifs
  rfl

/-- Words of length different from `k` are fixed by `permActWordLen`. -/
theorem permActWordLen_of_ne_length {α : Type*} {k : ℕ} {w : FreeMonoid α}
    (h : w.toList.length ≠ k) (σ : Equiv.Perm (Fin k)) :
    permActWordLen w σ = w := by
  rw [permActWordLen_def]
  split_ifs with hk
  · exact absurd hk h
  · rfl

/-- Acting by a permutation preserves word length. -/
@[simp, grind =]
theorem length_permActWordLen {α : Type*} {k : ℕ} (w : FreeMonoid α)
    (σ : Equiv.Perm (Fin k)) :
    (permActWordLen w σ).toList.length = w.toList.length := by
  by_cases h : w.toList.length = k
  · rw [permActWordLen_of_length h, FreeMonoid.toList_ofList, List.length_ofFn, h]
  · rw [permActWordLen_of_ne_length h]

/-- The identity permutation acts trivially under `permActWordLen`. -/
@[simp]
theorem permActWordLen_one {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    permActWordLen w (1 : Equiv.Perm (Fin k)) = w := by
  by_cases h : w.toList.length = k
  · rw [permActWordLen_of_length h]
    apply FreeMonoid.toListEquiv.injective
    change List.ofFn (fun i : Fin k ↦ w.toList.get (((1 : Equiv.Perm (Fin k)) i).cast h.symm)) =
      w.toList
    refine List.ext_get (by simp [h]) fun i hi₁ hi₂ ↦ ?_
    simp
  · rw [permActWordLen_of_ne_length h]

/-- Right-action associativity `(w · σ) · τ = w · (σ * τ)` for `permActWordLen`. -/
theorem permActWordLen_mul {α : Type*} {k : ℕ} (w : FreeMonoid α)
    (σ τ : Equiv.Perm (Fin k)) :
    permActWordLen (permActWordLen w σ) τ = permActWordLen w (σ * τ) := by
  by_cases h : w.toList.length = k
  · have hσ : (permActWordLen w σ).toList.length = k := by simp [h]
    rw [permActWordLen_of_length hσ]
    apply FreeMonoid.toListEquiv.injective
    change List.ofFn (fun i : Fin k ↦ (permActWordLen w σ).toList.get ((τ i).cast hσ.symm)) =
      (permActWordLen w (σ * τ)).toList
    refine List.ext_get (by simp [h]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
    have h1 : (permActWordLen w σ).toList[(τ ⟨i, by simpa using hi₁⟩ : ℕ)]'(by simp [hσ]) =
        w.toList[(σ (τ ⟨i, by simpa using hi₁⟩) : ℕ)]'(by omega) := by
      simp [permActWordLen_of_length h]
    have h2 : (permActWordLen w (σ * τ)).toList[i]'hi₂ =
        w.toList[(σ (τ ⟨i, by simpa using hi₁⟩) : ℕ)]'(by omega) := by
      simp [permActWordLen_of_length h, Equiv.Perm.mul_apply]
    exact h1.trans h2.symm
  · have hσ : (permActWordLen w σ).toList.length ≠ k := by simp [h]
    rw [permActWordLen_of_ne_length hσ, permActWordLen_of_ne_length h,
      permActWordLen_of_ne_length h]

/-- Acting on a word by `permActWordLen` permutes its underlying list of letters. -/
theorem toList_permActWordLen_perm {α : Type*} {k : ℕ} (w : FreeMonoid α)
    (σ : Equiv.Perm (Fin k)) :
    (permActWordLen w σ).toList.Perm w.toList := by
  by_cases h : w.toList.length = k
  · rw [permActWordLen_of_length h, FreeMonoid.toList_ofList]
    have hw : w.toList = List.ofFn (fun j : Fin k ↦ w.toList.get (j.cast h.symm)) := by
      refine List.ext_get (by simp [h]) fun i hi₁ hi₂ ↦ ?_
      simp
    conv_rhs => rw [hw]
    rw [← Multiset.coe_eq_coe]
    have hmap : ∀ f : Fin k → α, (List.ofFn f : Multiset α) = Finset.univ.val.map f := fun f ↦ by
      rw [List.ofFn_eq_map]
      rfl
    rw [hmap, hmap]
    have huniv : (Finset.univ : Finset (Fin k)).map σ.toEmbedding = Finset.univ :=
      Finset.map_univ_equiv σ
    conv_rhs => rw [← huniv, Finset.map_val, Multiset.map_map]
    rfl
  · rw [permActWordLen_of_ne_length h]

private lemma exists_perm_get_of_list_perm {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ (h : l₁.length = l₂.length) (σ : Equiv.Perm (Fin l₁.length)),
      ∀ i : Fin l₁.length, l₂.get (i.cast h) = l₁.get (σ i) := by
  induction hp with
  | nil =>
    exact ⟨rfl, 1, fun i ↦ Fin.elim0 i⟩
  | @cons x t₁ t₂ _ ih =>
    obtain ⟨h, σ, hget⟩ := ih
    let e : Equiv.Perm (Fin (t₁.length + 1)) :=
      { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
        invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    refine ⟨congrArg (· + 1) h, e, fun i ↦ ?_⟩
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact hget j
  | swap x y l =>
    let i₀ : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i₁ : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let e : Equiv.Perm (Fin (y :: x :: l).length) := Equiv.swap i₀ i₁
    refine ⟨rfl, e, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · have hne0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i₀ := by
        simp [i₀, Fin.ext_iff]
      have hne1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i₁ := by
        simp [i₁, Fin.ext_iff]
      simp [e, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, σ₁, hg₁⟩ := ih₁
    obtain ⟨h₂, σ₂, hg₂⟩ := ih₂
    let σ : Equiv.Perm (Fin l₁.length) :=
      ((finCongr h₁).trans (σ₂.trans (finCongr h₁.symm))).trans σ₁
    refine ⟨h₁.trans h₂, σ, fun i ↦ ?_⟩
    have step2 := hg₂ (i.cast h₁)
    have step1 := hg₁ ((σ₂ (i.cast h₁)).cast h₁.symm)
    simpa [σ] using step2.trans step1

/-- Two words `u v : FreeMonoid α` are **anagrams** if their underlying lists are permutations of
each other (`u.toList.Perm v.toList`). -/
def AreWordAnagrams {α : Type*} (u v : FreeMonoid α) : Prop :=
  u.toList.Perm v.toList

/-- Unfolding characterization of `AreWordAnagrams`. -/
theorem areWordAnagrams_def {α : Type*} (u v : FreeMonoid α) :
    AreWordAnagrams u v ↔ u.toList.Perm v.toList := by rfl

/-- Every word is an anagram of itself. -/
@[refl]
theorem areWordAnagrams_refl {α : Type*} (u : FreeMonoid α) : AreWordAnagrams u u := by
  exact List.Perm.refl _

/-- Symmetry of the word anagram relation. -/
theorem AreWordAnagrams.symm {α : Type*} {u v : FreeMonoid α} (h : AreWordAnagrams u v) :
    AreWordAnagrams v u := by
  exact List.Perm.symm h

/-- Transitivity of the word anagram relation. -/
theorem AreWordAnagrams.trans {α : Type*} {u v w : FreeMonoid α}
    (h₁ : AreWordAnagrams u v) (h₂ : AreWordAnagrams v w) : AreWordAnagrams u w := by
  exact List.Perm.trans h₁ h₂

/-- Anagram words have equal length. -/
theorem AreWordAnagrams.length_eq {α : Type*} {u v : FreeMonoid α} (h : AreWordAnagrams u v) :
    u.toList.length = v.toList.length := by
  exact List.Perm.length_eq h

/-- Acting on `u` by any permutation produces an anagram of `u`. -/
theorem areWordAnagrams_permActWordLen {α : Type*} {k : ℕ} (u : FreeMonoid α)
    (σ : Equiv.Perm (Fin k)) :
    AreWordAnagrams u (permActWordLen u σ) := by
  exact (toList_permActWordLen_perm u σ).symm

/-- Two words `u` and `v` are anagrams if and only if `v` lies in the right
`Equiv.Perm (Fin u.toList.length)`-orbit of `u`. -/
theorem areWordAnagrams_iff_exists_permActWordLen {α : Type*} (u v : FreeMonoid α) :
    AreWordAnagrams u v ↔
      ∃ σ : Equiv.Perm (Fin u.toList.length), permActWordLen u σ = v := by
  constructor
  · intro hp
    obtain ⟨hlen, σ, hget⟩ := exists_perm_get_of_list_perm hp
    refine ⟨σ, ?_⟩
    rw [permActWordLen_of_length rfl]
    apply FreeMonoid.toListEquiv.injective
    change List.ofFn (fun i : Fin u.toList.length ↦ u.toList.get (σ i)) = v.toList
    refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    have hi_u : i < u.toList.length := by simpa using hi₁
    simpa using (hget ⟨i, hi_u⟩).symm
  · rintro ⟨σ, rfl⟩
    exact areWordAnagrams_permActWordLen u σ

/-- Right action of `σ : Equiv.Perm (Fin n)` on `FreeMonoid (Fin n)`:
specialization of `permActWordLen` to `α = Fin n` and `k = n`. -/
def permActWord {n : ℕ} (w : FreeMonoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    FreeMonoid (Fin n) :=
  permActWordLen w σ

/-- `permActWord` agrees definitionally with `permActWordLen`. -/
theorem permActWord_def {n : ℕ} (w : FreeMonoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    permActWord w σ = permActWordLen w σ := by rfl

/-- Formula for `permActWord` on a length-`n` word. -/
theorem permActWord_of_length {n : ℕ} {w : FreeMonoid (Fin n)} (h : w.toList.length = n)
    (σ : Equiv.Perm (Fin n)) :
    permActWord w σ =
      FreeMonoid.ofList (List.ofFn fun i : Fin n ↦ w.toList.get ((σ i).cast h.symm)) := by
  exact permActWordLen_of_length h σ

/-- Formula for `permActWord` on words of length `≠ n`. -/
theorem permActWord_of_ne_length {n : ℕ} {w : FreeMonoid (Fin n)} (h : w.toList.length ≠ n)
    (σ : Equiv.Perm (Fin n)) :
    permActWord w σ = w := by
  exact permActWordLen_of_ne_length h σ

/-- `permActWord` preserves word length. -/
@[simp, grind =]
theorem length_permActWord {n : ℕ} (w : FreeMonoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (permActWord w σ).toList.length = w.toList.length := by
  exact length_permActWordLen w σ

/-- Identity action law for `permActWord`. -/
@[simp]
theorem permActWord_one {n : ℕ} (w : FreeMonoid (Fin n)) :
    permActWord w 1 = w := by
  exact permActWordLen_one n w

/-- Right-action associativity for `permActWord`. -/
theorem permActWord_mul {n : ℕ} (w : FreeMonoid (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    permActWord (permActWord w σ) τ = permActWord w (σ * τ) := by
  exact permActWordLen_mul w σ τ

end WordActionAndAnagrams

/-! ### Linear and group-algebra right symmetric-group actions -/

section AlgebraRightAction

/-- Linear extension of the right action of `σ : Equiv.Perm (Fin n)` on degree-`n` words
to `MonoidAlgebra R (FreeMonoid (Fin n))` (annihilating words of length `≠ n`). -/
noncomputable def rightActPerm (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MonoidAlgebra R (FreeMonoid (Fin n)) →ₗ[R] MonoidAlgebra R (FreeMonoid (Fin n)) where
  toFun f := f.coeff.sum fun w r ↦
    if w.toList.length = n then MonoidAlgebra.single (permActWord w σ) r else 0
  map_add' f g := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro w
      split_ifs <;> simp
    · intro w r₁ r₂
      split_ifs <;> simp [MonoidAlgebra.single_add]
  map_smul' r f := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by split_ifs <;> simp),
      RingHom.id_apply, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only
    split_ifs
    · rw [MonoidAlgebra.smul_single]
    · rw [smul_zero]

/-- Explicit coefficient-sum formula for `rightActPerm`. -/
theorem rightActPerm_apply (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra R (FreeMonoid (Fin n))) :
    rightActPerm R σ f = f.coeff.sum fun w r ↦
      if w.toList.length = n then MonoidAlgebra.single (permActWord w σ) r else 0 := by rfl

/-- Action of `rightActPerm` on a single monomial. -/
@[simp]
theorem rightActPerm_single (R : Type*) [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (w : FreeMonoid (Fin n)) (r : R) :
    rightActPerm R σ (MonoidAlgebra.single w r) =
      if w.toList.length = n then MonoidAlgebra.single (permActWord w σ) r else 0 := by
  change (Finsupp.single w r).sum
    (fun w r ↦ if w.toList.length = n then MonoidAlgebra.single (permActWord w σ) r else 0) = _
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

/-- Action of `rightActPerm` on a degree-`n` monomial. -/
theorem rightActPerm_single_of_length (R : Type*) [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {w : FreeMonoid (Fin n)} (hw : w.toList.length = n) (r : R) :
    rightActPerm R σ (MonoidAlgebra.single w r) = MonoidAlgebra.single (permActWord w σ) r := by
  rw [rightActPerm_single, ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]

/-- `rightActPerm` annihilates monomials of length `≠ n`. -/
theorem rightActPerm_single_of_ne_length (R : Type*) [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {w : FreeMonoid (Fin n)} (hw : w.toList.length ≠ n) (r : R) :
    rightActPerm R σ (MonoidAlgebra.single w r) = 0 := by
  rw [rightActPerm_single, ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]

/-- The image of `rightActPerm R σ` always lies in the degree-`n` homogeneous submodule. -/
theorem rightActPerm_mem_homogeneousWordSubmodule (R : Type*) [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : MonoidAlgebra R (FreeMonoid (Fin n))) :
    rightActPerm R σ f ∈ homogeneousWordSubmodule R (Fin n) n := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | single w r =>
    by_cases hw : w.toList.length = n
    · rw [rightActPerm_single_of_length R σ hw]
      exact single_mem_homogeneousWordSubmodule_of_length R (by simp [hw]) r
    · rw [rightActPerm_single_of_ne_length R σ hw]
      exact Submodule.zero_mem _

/-- On degree-`n` homogeneous elements, `rightActPerm R 1` acts as the identity. -/
theorem rightActPerm_one_of_homogeneous (R : Type*) [Semiring R] {n : ℕ}
    {f : MonoidAlgebra R (FreeMonoid (Fin n))}
    (hf : ∀ w ∈ f.coeff.support, w.toList.length = n) :
    rightActPerm R 1 f = f := by
  conv_lhs => rw [← f.sum_coeff_single, Finsupp.sum, map_sum]
  conv_rhs => rw [← f.sum_coeff_single, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [rightActPerm_single_of_length R 1 (hf w hw), permActWord_one]

/-- Right-action composition law for `rightActPerm`. -/
theorem rightActPerm_mul (R : Type*) [Semiring R] {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra R (FreeMonoid (Fin n))) :
    rightActPerm R τ (rightActPerm R σ f) = rightActPerm R (σ * τ) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    by_cases hw : w.toList.length = n
    · have hσ : (permActWord w σ).toList.length = n := by simp [hw]
      rw [rightActPerm_single_of_length R σ hw, rightActPerm_single_of_length R τ hσ,
        rightActPerm_single_of_length R (σ * τ) hw, permActWord_mul]
    · rw [rightActPerm_single_of_ne_length R σ hw, map_zero,
        rightActPerm_single_of_ne_length R (σ * τ) hw]

/-- Bilinear extension of the right symmetric-group action from `Equiv.Perm (Fin n)` to
the group algebra `MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
noncomputable def rightAct (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    MonoidAlgebra R (FreeMonoid (Fin n)) :=
  a.coeff.sum fun σ r ↦ r • rightActPerm R σ f

/-- Explicit formula for `rightAct`. -/
theorem rightAct_def (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R f a = a.coeff.sum fun σ r ↦ r • rightActPerm R σ f := by rfl

/-- Zero on the left is annihilated by `rightAct`. -/
@[simp]
theorem rightAct_zero_left (R : Type*) [Semiring R] {n : ℕ}
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R 0 a = 0 := by
  simp [rightAct_def]

/-- Zero on the right annihilates under `rightAct`. -/
@[simp]
theorem rightAct_zero_right (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n))) :
    rightAct R f 0 = 0 := by
  simp [rightAct_def]

/-- Left additivity of `rightAct`. -/
theorem rightAct_add_left (R : Type*) [Semiring R] {n : ℕ}
    (f g : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R (f + g) a = rightAct R f a + rightAct R g a := by
  simp only [rightAct_def, map_add, smul_add, Finsupp.sum_add]

/-- Right additivity of `rightAct`. -/
theorem rightAct_add_right (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R f (a + b) = rightAct R f a + rightAct R f b := by
  rw [rightAct_def, MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · simp [rightAct_def]
  · intro _; simp
  · intro _ _ _; simp [add_smul]

/-- Left finite-sum linearity of `rightAct`. -/
theorem rightAct_sum_left (R : Type*) [Semiring R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R (∑ i ∈ s, f i) a = ∑ i ∈ s, rightAct R (f i) a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, rightAct_add_left, ih, Finset.sum_insert hi]

/-- Right finite-sum linearity of `rightAct`. -/
theorem rightAct_sum_right (R : Type*) [Semiring R] {n : ℕ} {ι : Type*}
    (f : MonoidAlgebra R (FreeMonoid (Fin n))) (s : Finset ι)
    (g : ι → MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R f (∑ i ∈ s, g i) = ∑ i ∈ s, rightAct R f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, rightAct_add_right, ih, Finset.sum_insert hi]

/-- Left scalar linearity of `rightAct`. -/
theorem rightAct_smul_left (R : Type*) [CommSemiring R] {n : ℕ} (r : R)
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R (r • f) a = r • rightAct R f a := by
  simp only [rightAct_def, LinearMap.map_smul, smul_comm _ r, Finsupp.smul_sum]

/-- Right scalar linearity of `rightAct`. -/
theorem rightAct_smul_right (R : Type*) [CommSemiring R] {n : ℕ} (r : R)
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R f (r • a) = r • rightAct R f a := by
  rw [rightAct_def, MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp),
    rightAct_def, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only
  rw [smul_eq_mul, mul_smul]

/-- Action of a basis element `MonoidAlgebra.single σ r` under `rightAct`. -/
@[simp]
theorem rightAct_single (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n))) (σ : Equiv.Perm (Fin n)) (r : R) :
    rightAct R f (MonoidAlgebra.single σ r) = r • rightActPerm R σ f := by
  rw [rightAct_def, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_smul R (rightActPerm R σ f))]

/-- Action of `MonoidAlgebra.single σ 1` under `rightAct`. -/
theorem rightAct_single_one (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n))) (σ : Equiv.Perm (Fin n)) :
    rightAct R f (MonoidAlgebra.single σ 1) = rightActPerm R σ f := by
  rw [rightAct_single, one_smul]

/-- Every output of `rightAct` belongs to the degree-`n` homogeneous submodule. -/
theorem rightAct_mem_homogeneousWordSubmodule (R : Type*) [Semiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R f a ∈ homogeneousWordSubmodule R (Fin n) n := by
  rw [rightAct_def, Finsupp.sum]
  exact Submodule.sum_mem _ fun σ _ ↦
    Submodule.smul_mem _ _ (rightActPerm_mem_homogeneousWordSubmodule R σ f)

/-- Unitality of `rightAct` on degree-`n` homogeneous elements. -/
theorem rightAct_one_of_homogeneous (R : Type*) [Semiring R] {n : ℕ}
    {f : MonoidAlgebra R (FreeMonoid (Fin n))}
    (hf : ∀ w ∈ f.coeff.support, w.toList.length = n) :
    rightAct R f 1 = f := by
  rw [MonoidAlgebra.one_def, rightAct_single_one, rightActPerm_one_of_homogeneous R hf]

/-- Right module-associativity `(f · a) · b = f · (a * b)` of `rightAct`. -/
theorem rightAct_mul (R : Type*) [CommSemiring R] {n : ℕ}
    (f : MonoidAlgebra R (FreeMonoid (Fin n)))
    (a b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R (rightAct R f a) b = rightAct R f (a * b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [rightAct_add_right, rightAct_add_left, h₁, h₂, add_mul]
  | single σ r₁ =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      rw [rightAct_add_right, h₁, h₂, mul_add, rightAct_add_right]
    | single τ r₂ =>
      rw [MonoidAlgebra.single_mul_single, rightAct_single, rightAct_single, rightAct_single,
        LinearMap.map_smul, rightActPerm_mul, smul_smul, mul_comm r₂ r₁]

end AlgebraRightAction

/-! ### One-line notation embedding -/

section OneLineEmbedding

/-- The length-`n` word `w = σ(0) σ(1) ⋯ σ(n - 1)` encoding `σ : Equiv.Perm (Fin n)` in
one-line notation. -/
def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList (List.ofFn σ)

/-- Explicit formula for `permWord`. -/
theorem permWord_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWord σ = FreeMonoid.ofList (List.ofFn σ) := by rfl

/-- Underlying list of `permWord σ`. -/
@[simp, grind =]
theorem toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permWord σ).toList = List.ofFn σ := by
  rw [permWord_def, FreeMonoid.toList_ofList]

/-- Length of `permWord σ` is `n`. -/
theorem length_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permWord σ).toList.length = n := by
  simp

/-- Indexing into `(permWord σ).toList` evaluates `σ` at the corresponding position. -/
theorem getElem_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i < (permWord σ).toList.length) :
    (permWord σ).toList[i]'hi = σ ⟨i, by simpa using hi⟩ := by
  simp

/-- One-line word encoding of permutations is injective. -/
theorem permWord_injective {n : ℕ} : Function.Injective (permWord (n := n)) := by
  intro σ τ h
  have hl : List.ofFn σ = List.ofFn τ := by
    rw [← toList_permWord, ← toList_permWord, h]
  exact Equiv.ext (congrFun (List.ofFn_inj.mp hl))

/-- Injectivity iff for `permWord`. -/
@[simp]
theorem permWord_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    permWord σ = permWord τ ↔ σ = τ :=
  permWord_injective.eq_iff

/-- Right action on `permWord σ` corresponds to group multiplication `σ * τ`. -/
@[simp]
theorem permActWord_permWord {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permActWord (permWord σ) τ = permWord (σ * τ) := by
  rw [permActWord_of_length (length_permWord σ)]
  apply FreeMonoid.toListEquiv.injective
  change List.ofFn (fun i : Fin n ↦ (permWord σ).toList.get ((τ i).cast _)) =
    (permWord (σ * τ)).toList
  refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- The one-line notation embedding `R[S_n] →ₗ[R] R⟨0, …, n - 1⟩` sending `σ` to
`permWord σ`. -/
noncomputable def olnEmbed (R : Type*) [Semiring R] (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) →ₗ[R] MonoidAlgebra R (FreeMonoid (Fin n)) :=
  MonoidAlgebra.mapDomainLinearMap R R permWord

/-- Explicit definition of `olnEmbed` via `MonoidAlgebra.mapDomainLinearMap`. -/
theorem olnEmbed_def (R : Type*) [Semiring R] (n : ℕ) :
    olnEmbed R n = MonoidAlgebra.mapDomainLinearMap R R permWord := by rfl

/-- Evaluation of `olnEmbed` on a single permutation monomial. -/
@[simp]
theorem olnEmbed_single (R : Type*) [Semiring R] (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : R) :
    olnEmbed R n (MonoidAlgebra.single σ r) = MonoidAlgebra.single (permWord σ) r := by
  rw [olnEmbed_def]
  exact MonoidAlgebra.mapDomainLinearMap_single (R := R) (S := R) permWord r σ

/-- The one-line notation embedding `olnEmbed R n` is injective. -/
theorem olnEmbed_injective (R : Type*) [Semiring R] (n : ℕ) :
    Function.Injective (olnEmbed R n) := by
  intro a b h
  ext σ
  have h1 : (olnEmbed R n a).coeff (permWord σ) = (olnEmbed R n b).coeff (permWord σ) := by
    rw [h]
  change (Finsupp.mapDomain permWord a.coeff) (permWord σ) =
      (Finsupp.mapDomain permWord b.coeff) (permWord σ) at h1
  rwa [Finsupp.mapDomain_apply_of_injective permWord_injective,
    Finsupp.mapDomain_apply_of_injective permWord_injective] at h1

/-- Extracting the coefficient of `permWord σ` in `olnEmbed R n a` recovers `a.coeff σ`. -/
@[simp]
theorem coeff_olnEmbed_permWord (R : Type*) [Semiring R] {n : ℕ}
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (olnEmbed R n a).coeff (permWord σ) = a.coeff σ := by
  change (Finsupp.mapDomain permWord a.coeff) (permWord σ) = a.coeff σ
  exact Finsupp.mapDomain_apply_of_injective permWord_injective _ _

/-- Every image under `olnEmbed R n` lies in the degree-`n` homogeneous submodule. -/
theorem olnEmbed_mem_homogeneousWordSubmodule (R : Type*) [Semiring R] {n : ℕ}
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    olnEmbed R n a ∈ homogeneousWordSubmodule R (Fin n) n := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | single σ r =>
    rw [olnEmbed_single]
    exact single_mem_homogeneousWordSubmodule_of_length R (length_permWord σ) r

/-- Right `R[S_n]`-equivariance of the one-line notation embedding:
`olnEmbed R n a · b = olnEmbed R n (a * b)`. -/
theorem rightAct_olnEmbed (R : Type*) [CommSemiring R] {n : ℕ}
    (a b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    rightAct R (olnEmbed R n a) b = olnEmbed R n (a * b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [map_add, rightAct_add_left, h₁, h₂, add_mul]
  | single σ r₁ =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      rw [rightAct_add_right, h₁, h₂, mul_add, map_add]
    | single τ r₂ =>
      rw [olnEmbed_single, rightAct_single, rightActPerm_single_of_length R τ (length_permWord σ),
        permActWord_permWord, MonoidAlgebra.single_mul_single, olnEmbed_single,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_comm r₂ r₁]

end OneLineEmbedding

end DescentAlgebra
