module

public import PaperLib.Combinatorics.BooleanFunction.MultivaluedCanalizing
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# Multivalued Segments, Nested Canalizing Functions, and $\mathbb{Z}/k\mathbb{Z}$ Lifts

Develops classical multivalued canalizing functions, initial and final segments on
$\mathrm{Fin}\,k$, uniform- and mixed-arity multivalued nested canalizing (NC) functions, the
1-variable fiber bound `PaperLib.MultivaluedFunction.IsMixedNC.card_image_fiber_le_two`, and
canonical lifts from $(\mathbb{Z}/k\mathbb{Z})^n$ via `ZMod.finEquiv`.

## Main definitions

- `PaperLib.MultivaluedFunction.IsCanalizingAt`, `PaperLib.MultivaluedFunction.IsCanalizing`:
  classical multivalued canalizing predicates on `(Fin n → Fin k) → Fin k`.
- `PaperLib.MultivaluedFunction.IsSegment`: nonempty proper initial or final segments of `Fin k`.
- `PaperLib.MultivaluedFunction.IsMultivaluedNCWith`,
  `PaperLib.MultivaluedFunction.IsMultivaluedNC`, `PaperLib.MultivaluedFunction.IsMixedNCWith`,
  `PaperLib.MultivaluedFunction.IsMixedNC`: uniform- and mixed-arity multivalued NC predicates.
- `PaperLib.MultivaluedFunction.liftZModFun`, `PaperLib.MultivaluedFunction.zmodFunToFin`:
  canonical lifts from `Fin n → ZMod k` via `ZMod.finEquiv`.

## Main results

- `PaperLib.MultivaluedFunction.isSegment_iff`, `PaperLib.MultivaluedFunction.card_isSegment_lt`,
  `PaperLib.MultivaluedFunction.two_le_of_isSegment`,
  `PaperLib.MultivaluedFunction.isSegment_compl_nonempty`: characterizations and cardinality bounds
  for initial and final segments.
- `PaperLib.MultivaluedFunction.IsMultivaluedNC.isMixedNC`,
  `PaperLib.MultivaluedFunction.IsMixedNC.two_le_arity`,
  `PaperLib.MultivaluedFunction.IsMixedNC.two_le_codomain`: equivalence of uniform and mixed-arity
  NC predicates and arity lower bounds.
- `PaperLib.MultivaluedFunction.IsMixedNC.card_image_fiber_le_two`: fixing all coordinates except
  one, any mixed-arity NC function takes at most two values.

## References

- S. Kauffman, C. Peterson, B. Samuelsson, and C. Troein, *Genetic networks with canalyzing Boolean
  rules are always stable*, Proceedings of the National Academy of Sciences (2004),
  DOI: 10.1073/pnas.0407783101.
- D. Murrugarra and R. Laubenbacher, *The number of multistate nested canalyzing functions*,
  Physica D: Nonlinear Phenomena (2012), DOI: 10.1016/j.physd.2012.02.011.
- C. Kadelka, Y. Li, J. Kuipers, J. O. Adeyeye, and R. Laubenbacher, *Multistate nested canalizing
  functions and their networks*, Theoretical Computer Science (2017),
  DOI: 10.1016/j.tcs.2017.01.031.
-/

public section

namespace PaperLib.MultivaluedFunction

/-! ### Classical Canalizing, Segments, and Mixed/Uniform NC Functions -/

section MultivaluedNC

/-- A function `f : (Fin n → Fin k) → Fin k` is canalizing at `(i, a, b)` if `x i = a` forces
`f x = b` and some input with `x i ≠ a` yields `f x ≠ b`. -/
def IsCanalizingAt {n k : ℕ} (f : (Fin n → Fin k) → Fin k)
    (i : Fin n) (a b : Fin k) : Prop :=
  (∀ x : Fin n → Fin k, x i = a → f x = b) ∧
  (∃ x : Fin n → Fin k, x i ≠ a ∧ f x ≠ b)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsCanalizingAt`. -/
lemma isCanalizingAt_def {n k : ℕ} (f : (Fin n → Fin k) → Fin k)
    (i : Fin n) (a b : Fin k) :
    IsCanalizingAt f i a b ↔
      (∀ x : Fin n → Fin k, x i = a → f x = b) ∧
      (∃ x : Fin n → Fin k, x i ≠ a ∧ f x ≠ b) :=
  Iff.rfl

/-- A function `f : (Fin n → Fin k) → Fin k` is canalizing if it is canalizing at some
`(i, a, b)`. -/
def IsCanalizing {n k : ℕ} (f : (Fin n → Fin k) → Fin k) : Prop :=
  ∃ i a b, IsCanalizingAt f i a b

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsCanalizing`. -/
lemma isCanalizing_def {n k : ℕ} (f : (Fin n → Fin k) → Fin k) :
    IsCanalizing f ↔ ∃ i a b, IsCanalizingAt f i a b :=
  Iff.rfl

/-- Characterization of `IsCanalizing`. -/
lemma isCanalizing_iff {n k : ℕ} (f : (Fin n → Fin k) → Fin k) :
    IsCanalizing f ↔ ∃ i a b, (∀ x, x i = a → f x = b) ∧ (∃ x, x i ≠ a ∧ f x ≠ b) :=
  Iff.rfl

/-- A nonempty proper initial or final segment of `Fin k`. -/
def IsSegment {k : ℕ} (A : Finset (Fin k)) : Prop :=
  A.Nonempty ∧ A ≠ Finset.univ ∧
    ((∃ i : Fin k, A = Finset.univ.filter (· ≤ i)) ∨
     (∃ i : Fin k, A = Finset.univ.filter (i ≤ ·)))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsSegment`. -/
lemma isSegment_def {k : ℕ} (A : Finset (Fin k)) :
    IsSegment A ↔ A.Nonempty ∧ A ≠ Finset.univ ∧
      ((∃ i : Fin k, A = Finset.univ.filter (· ≤ i)) ∨
       (∃ i : Fin k, A = Finset.univ.filter (i ≤ ·))) :=
  Iff.rfl

/-- Characterization of `IsSegment` in terms of `Finset.Iic` and `Finset.Ici`. -/
lemma isSegment_iff {k : ℕ} (A : Finset (Fin k)) :
    IsSegment A ↔ A.Nonempty ∧ A ≠ Finset.univ ∧
      ((∃ i : Fin k, A = Finset.Iic i) ∨ (∃ i : Fin k, A = Finset.Ici i)) := by
  have h1 : ∀ i : Fin k, Finset.univ.filter (· ≤ i) = Finset.Iic i := fun i ↦ by
    ext x
    simp
  have h2 : ∀ i : Fin k, Finset.univ.filter (i ≤ ·) = Finset.Ici i := fun i ↦ by
    ext x
    simp
  simp [IsSegment, h1, h2]

/-- A segment of `Fin k` has cardinality strictly less than `k`. -/
lemma card_isSegment_lt {k : ℕ} {A : Finset (Fin k)} (hA : IsSegment A) :
    A.card < k := by
  simpa using Finset.card_lt_card (A.ssubset_univ_iff.mpr hA.2.1)

/-- The existence of a segment in `Fin k` forces `2 ≤ k`. -/
lemma two_le_of_isSegment {k : ℕ} {A : Finset (Fin k)} (hA : IsSegment A) :
    2 ≤ k := by
  have h1 : 1 ≤ A.card := hA.1.card_pos
  have hlt := card_isSegment_lt hA
  omega

/-- The complement of a segment in `Fin k` is nonempty. -/
lemma isSegment_compl_nonempty {k : ℕ} {A : Finset (Fin k)} (hA : IsSegment A) :
    ∃ y : Fin k, y ∉ A := by
  by_contra hall
  push Not at hall
  exact hA.2.1 (Finset.eq_univ_iff_forall.mpr hall)

/-- Mixed-arity nested canalizing certificate on `f : ((i : Fin n) → Fin (k i)) → Fin m`. -/
def IsMixedNCWith {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m)
    (σ : Equiv.Perm (Fin n)) (A : (r : Fin n) → Finset (Fin (k (σ r))))
    (c : Fin (n + 1) → Fin m) : Prop :=
  (∀ r : Fin n, IsSegment (A r)) ∧
  c ⟨n - 1, by omega⟩ ≠ c ⟨n, by omega⟩ ∧
  (∀ x : (i : Fin n) → Fin (k i),
    (∀ r : Fin n, (∀ j : Fin n, j < r → x (σ j) ∉ A j) →
      x (σ r) ∈ A r → f x = c r.castSucc) ∧
    ((∀ j : Fin n, x (σ j) ∉ A j) → f x = c ⟨n, by omega⟩))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsMixedNCWith`. -/
lemma isMixedNCWith_def {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m)
    (σ : Equiv.Perm (Fin n)) (A : (r : Fin n) → Finset (Fin (k (σ r))))
    (c : Fin (n + 1) → Fin m) :
    IsMixedNCWith hn f σ A c ↔
      (∀ r : Fin n, IsSegment (A r)) ∧
      c ⟨n - 1, by omega⟩ ≠ c ⟨n, by omega⟩ ∧
      (∀ x : (i : Fin n) → Fin (k i),
        (∀ r : Fin n, (∀ j : Fin n, j < r → x (σ j) ∉ A j) →
          x (σ r) ∈ A r → f x = c r.castSucc) ∧
        ((∀ j : Fin n, x (σ j) ∉ A j) → f x = c ⟨n, by omega⟩)) :=
  Iff.rfl

/-- A mixed-arity function `f : ((i : Fin n) → Fin (k i)) → Fin m` is nested canalizing (NC). -/
def IsMixedNC {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) : Prop :=
  ∃ σ A c, IsMixedNCWith hn f σ A c

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsMixedNC`. -/
lemma isMixedNC_def {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) :
    IsMixedNC hn f ↔ ∃ σ A c, IsMixedNCWith hn f σ A c :=
  Iff.rfl

/-- Characterization of `IsMixedNC`. -/
lemma isMixedNC_iff {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) :
    IsMixedNC hn f ↔ ∃ σ A c, IsMixedNCWith hn f σ A c :=
  Iff.rfl

/-- Uniform-arity nested canalizing certificate on `f : (Fin n → Fin k) → Fin k`. -/
def IsMultivaluedNCWith {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k)
    (σ : Equiv.Perm (Fin n)) (A : Fin n → Finset (Fin k)) (c : Fin (n + 1) → Fin k) : Prop :=
  (∀ j : Fin n, IsSegment (A j)) ∧
  c ⟨n - 1, by omega⟩ ≠ c ⟨n, by omega⟩ ∧
  (∀ x : Fin n → Fin k,
    (∀ r : Fin n, (∀ j : Fin n, j < r → x (σ j) ∉ A j) →
      x (σ r) ∈ A r → f x = c r.castSucc) ∧
    ((∀ j : Fin n, x (σ j) ∉ A j) → f x = c ⟨n, by omega⟩))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsMultivaluedNCWith`. -/
lemma isMultivaluedNCWith_def {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k)
    (σ : Equiv.Perm (Fin n)) (A : Fin n → Finset (Fin k)) (c : Fin (n + 1) → Fin k) :
    IsMultivaluedNCWith hn f σ A c ↔ IsMixedNCWith hn f σ A c :=
  Iff.rfl

/-- A uniform-arity multivalued function `f : (Fin n → Fin k) → Fin k` is nested canalizing
(NC). -/
def IsMultivaluedNC {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k) : Prop :=
  ∃ σ A c, IsMultivaluedNCWith hn f σ A c

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsMultivaluedNC`. -/
lemma isMultivaluedNC_def {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k) :
    IsMultivaluedNC hn f ↔ ∃ σ A c, IsMultivaluedNCWith hn f σ A c :=
  Iff.rfl

/-- Characterization of `IsMultivaluedNC`. -/
lemma isMultivaluedNC_iff {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k) :
    IsMultivaluedNC hn f ↔ ∃ σ A c, IsMultivaluedNCWith hn f σ A c :=
  Iff.rfl

/-- Uniform-arity NC specializes mixed-arity NC. -/
lemma IsMultivaluedNC.isMixedNC {n k : ℕ} {hn : 0 < n} {f : (Fin n → Fin k) → Fin k}
    (h : IsMultivaluedNC hn f) :
    IsMixedNC hn f :=
  h

/-- Equivalence between `IsMultivaluedNC` and `IsMixedNC` on uniform-arity functions. -/
lemma isMultivaluedNC_iff_isMixedNC {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k) :
    IsMultivaluedNC hn f ↔ IsMixedNC hn f :=
  Iff.rfl

/-- Every coordinate arity of a mixed-arity NC function is at least $2$. -/
lemma IsMixedNC.two_le_arity {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} (hnc : IsMixedNC hn f) (i : Fin n) :
    2 ≤ k i := by
  obtain ⟨σ, A, _, hseg, _, _⟩ := hnc
  have h2 := two_le_of_isSegment (hseg (σ.symm i))
  simpa using h2

/-- The codomain size of a mixed-arity NC function is at least $2$. -/
lemma IsMixedNC.two_le_codomain {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} (hnc : IsMixedNC hn f) :
    2 ≤ m := by
  obtain ⟨_, _, c, _, hne, _⟩ := hnc
  by_contra hm
  have hm1 : m ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
  · exact Fin.elim0 (c ⟨n, by omega⟩)
  · exact hne (Subsingleton.elim _ _)

/-- Fixing all coordinates except `i₀`, the 1-variable fiber of a mixed-arity NC function takes at
most $2$ values. -/
theorem IsMixedNC.card_image_fiber_le_two {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} (hnc : IsMixedNC hn f)
    (v : (i : Fin n) → Fin (k i)) (i₀ : Fin n) :
    (Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x))).card ≤ 2 := by
  classical
  obtain ⟨σ, A, c, _, _, heval⟩ := hnc
  let r₀ := σ.symm i₀
  have hr₀ : σ r₀ = i₀ := σ.apply_symm_apply i₀
  let preHits : Finset (Fin n) := Finset.univ.filter (fun r ↦ r < r₀ ∧ v (σ r) ∈ A r)
  by_cases hpre : preHits.Nonempty
  · let r₁ := preHits.min' hpre
    have hr₁_mem : r₁ ∈ preHits := Finset.min'_mem _ hpre
    have hr₁_lt : r₁ < r₀ := (Finset.mem_filter.mp hr₁_mem).2.1
    have hr₁_hit : v (σ r₁) ∈ A r₁ := (Finset.mem_filter.mp hr₁_mem).2.2
    have hconst : ∀ x : Fin (k i₀), f (Function.update v i₀ x) = c r₁.castSucc := by
      intro x
      refine (heval (Function.update v i₀ x)).1 r₁ (fun j hj hmiss ↦ ?_) ?_
      · have hj_lt : j < r₀ := lt_trans hj hr₁_lt
        have hσj : σ j ≠ i₀ := fun h ↦ absurd (σ.injective (h.trans hr₀.symm)) hj_lt.ne
        rw [Function.update_of_ne hσj] at hmiss
        have hj_not : j ∉ preHits := fun hmem ↦
          not_lt_of_ge (Finset.min'_le _ _ hmem) hj
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, hmiss⟩)
      · have hσr₁ : σ r₁ ≠ i₀ := fun h ↦ absurd (σ.injective (h.trans hr₀.symm)) hr₁_lt.ne
        simpa [Function.update_of_ne hσr₁] using hr₁_hit
    have himg :
        Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x)) ⊆
          {c r₁.castSucc} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      simp [hconst x]
    exact (Finset.card_le_card himg).trans (by simp)
  · have hno_pre : ∀ r : Fin n, r < r₀ → v (σ r) ∉ A r := by
      intro r hr hmem
      exact hpre ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hmem⟩⟩
    let postHits : Finset (Fin n) := Finset.univ.filter (fun r ↦ r₀ < r ∧ v (σ r) ∈ A r)
    let d : Fin m := if hpost : postHits.Nonempty then c (postHits.min' hpost).castSucc
      else c ⟨n, by omega⟩
    have hpair : ∀ x : Fin (k i₀),
        f (Function.update v i₀ x) = c r₀.castSucc ∨ f (Function.update v i₀ x) = d := by
      intro x
      have hupd_pre : ∀ r : Fin n, r < r₀ → Function.update v i₀ x (σ r) ∉ A r := by
        intro r hr
        have hσr : σ r ≠ i₀ := fun h ↦ absurd (σ.injective (h.trans hr₀.symm)) hr.ne
        rw [Function.update_of_ne hσr]
        exact hno_pre r hr
      by_cases hxA : Function.update v i₀ x (σ r₀) ∈ A r₀
      · exact Or.inl ((heval (Function.update v i₀ x)).1 r₀ hupd_pre hxA)
      · refine Or.inr ?_
        by_cases hpost : postHits.Nonempty
        · let r₂ := postHits.min' hpost
          have hd : d = c r₂.castSucc := by simp [d, hpost, r₂]
          have hr₂_mem : r₂ ∈ postHits := Finset.min'_mem _ hpost
          have hr₂_gt : r₀ < r₂ := (Finset.mem_filter.mp hr₂_mem).2.1
          have hr₂_hit : v (σ r₂) ∈ A r₂ := (Finset.mem_filter.mp hr₂_mem).2.2
          rw [hd]
          refine (heval (Function.update v i₀ x)).1 r₂ (fun j hj hmiss ↦ ?_) ?_
          · rcases lt_trichotomy j r₀ with hjlt | rfl | hjgt
            · exact hupd_pre j hjlt hmiss
            · exact hxA hmiss
            · have hσj : σ j ≠ i₀ := fun h ↦ absurd (σ.injective (h.trans hr₀.symm)) hjgt.ne'
              rw [Function.update_of_ne hσj] at hmiss
              have hj_not : j ∉ postHits := fun hmem ↦
                not_lt_of_ge (Finset.min'_le _ _ hmem) hj
              exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgt, hmiss⟩)
          · have hσr₂ : σ r₂ ≠ i₀ := fun h ↦ absurd (σ.injective (h.trans hr₀.symm)) hr₂_gt.ne'
            simpa [Function.update_of_ne hσr₂] using hr₂_hit
        · have hd : d = c ⟨n, by omega⟩ := by simp [d, hpost]
          rw [hd]
          refine (heval (Function.update v i₀ x)).2 fun j hmiss ↦ ?_
          rcases lt_trichotomy j r₀ with hjlt | rfl | hjgt
          · exact hupd_pre j hjlt hmiss
          · exact hxA hmiss
          · have hσj : σ j ≠ i₀ := fun h ↦ absurd (σ.injective (h.trans hr₀.symm)) hjgt.ne'
            rw [Function.update_of_ne hσj] at hmiss
            exact hpost ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgt, hmiss⟩⟩
    have himg :
        Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x)) ⊆
          {c r₀.castSucc, d} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      rcases hpair x with hp | hp <;> simp [hp]
    exact (Finset.card_le_card himg).trans Finset.card_le_two

/-- Canonical lift of `f : (Fin n → ZMod k) → β` to `Domain (fun _ ↦ intRange k) → β` via
`ZMod.finEquiv`. -/
def liftZModFun {n k : ℕ} [NeZero k] {β : Type*} (f : (Fin n → ZMod k) → β) :
    Domain (fun _ : Fin n ↦ intRange k) → β :=
  liftFun (fun x : Fin n → Fin k ↦ f (fun i ↦ ZMod.finEquiv k (x i)))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.liftZModFun`. -/
lemma liftZModFun_def {n k : ℕ} [NeZero k] {β : Type*} (f : (Fin n → ZMod k) → β) :
    liftZModFun f = liftFun (fun x : Fin n → Fin k ↦ f (fun i ↦ ZMod.finEquiv k (x i))) := by
  rw [liftZModFun]

/-- Evaluating `liftZModFun f` at `x` applies `f` via `ZMod.finEquiv` and
`finEquivIntRange.symm`. -/
@[simp, grind =]
lemma liftZModFun_apply {n k : ℕ} [NeZero k] {β : Type*} (f : (Fin n → ZMod k) → β)
    (x : Domain (fun _ : Fin n ↦ intRange k)) :
    liftZModFun f x = f (fun i ↦ ZMod.finEquiv k (finEquivIntRange.symm (x i))) := by
  rw [liftZModFun, liftFun_apply]

/-- Transport of `(Fin n → ZMod k) → ZMod k` to `(Fin n → Fin k) → Fin k` along `ZMod.finEquiv`. -/
def zmodFunToFin {n k : ℕ} [NeZero k] (f : (Fin n → ZMod k) → ZMod k) :
    (Fin n → Fin k) → Fin k :=
  fun x ↦ (ZMod.finEquiv k).symm (f (fun i ↦ ZMod.finEquiv k (x i)))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.zmodFunToFin`. -/
lemma zmodFunToFin_def {n k : ℕ} [NeZero k] (f : (Fin n → ZMod k) → ZMod k) :
    zmodFunToFin f = fun x ↦ (ZMod.finEquiv k).symm (f (fun i ↦ ZMod.finEquiv k (x i))) := by
  funext x
  rw [zmodFunToFin]

/-- Evaluating `zmodFunToFin f` at `x`. -/
@[simp, grind =]
lemma zmodFunToFin_apply {n k : ℕ} [NeZero k] (f : (Fin n → ZMod k) → ZMod k)
    (x : Fin n → Fin k) :
    zmodFunToFin f x = (ZMod.finEquiv k).symm (f (fun i ↦ ZMod.finEquiv k (x i))) := by
  rw [zmodFunToFin]

end MultivaluedNC

end PaperLib.MultivaluedFunction
