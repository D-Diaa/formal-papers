module

public import PaperLib.Algebra.Universal.Clone.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Functional Completeness, Gate-Count Depth, and Sheffer Operations

This module develops the universal-algebraic theory of functional completeness and
single-generator (Sheffer) clones on arbitrary finite and infinite carriers. Building on
`PaperLib.Clone`, `PaperLib.Clone.CloneGen`, and `PaperLib.Clone.closure`, we refine clone
generation by explicit composition gate count (`PaperLib.Clone.CloneGenCount`), define functional
completeness (`PaperLib.Clone.IsFunctionallyComplete`) and Sheffer operations
(`PaperLib.Clone.IsShefferOp`), prove the Sierpiński–Löwenheim binary completeness theorem on
infinite sets (`PaperLib.Clone.cloneGenCount_binary_of_infinite`,
`PaperLib.Clone.isFunctionallyComplete_binary_of_infinite`), characterize unary completeness by
subsingletonity (`PaperLib.Clone.not_isFunctionallyComplete_unary`,
`PaperLib.Clone.isFunctionallyComplete_unary_iff`), formalize Post's many-valued connectives and
Webb's binary Sheffer stroke on `Fin (k + 1)` (`PaperLib.Clone.webbStroke`,
`PaperLib.Clone.isShefferOp_webbStroke`), and deduce that binary operations are functionally
complete on every carrier (`PaperLib.Clone.exists_binary_isShefferOp`,
`PaperLib.Clone.isFunctionallyComplete_binary`).

## Main declarations

- `PaperLib.Clone.CloneGenCount`, `PaperLib.Clone.cloneGenCount_zero_iff`,
  `PaperLib.Clone.cloneGenCount_succ_iff`, `PaperLib.Clone.CloneGenCount.relabel`,
  `PaperLib.Clone.CloneGenCount.comp_exists`, `PaperLib.Clone.cloneGen_iff_exists_cloneGenCount`.
- `PaperLib.Clone.IsFunctionallyComplete`,
  `PaperLib.Clone.IsFunctionallyComplete.exists_pos_cloneGenCount`,
  `PaperLib.Clone.singletonFamily`, `PaperLib.Clone.IsShefferOp`,
  `PaperLib.Clone.IsShefferOp.equiv`, `PaperLib.Clone.binaryOps`, `PaperLib.Clone.unaryOps`.
- `PaperLib.Clone.exists_pair_equiv_of_infinite`, `PaperLib.Clone.leftNestPair`,
  `PaperLib.Clone.leftNestPairEquiv`, `PaperLib.Clone.cloneGenCount_leftNestPair`,
  `PaperLib.Clone.cloneGenCount_binary_of_infinite`,
  `PaperLib.Clone.isFunctionallyComplete_binary_of_infinite`.
- `PaperLib.Clone.exists_unary_factor_of_cloneGen_unary`,
  `PaperLib.Clone.not_isFunctionallyComplete_unary`,
  `PaperLib.Clone.isFunctionallyComplete_unary_iff`.
- `PaperLib.Clone.postMin`, `PaperLib.Clone.postMax`, `PaperLib.Clone.postDiamNeg`,
  `PaperLib.Clone.postShift`, `PaperLib.Clone.postIsolator`, `PaperLib.Clone.postMonomial`,
  `PaperLib.Clone.postSystem`, `PaperLib.Clone.webbStroke`,
  `PaperLib.Clone.isFunctionallyComplete_postSystem`, `PaperLib.Clone.isShefferOp_webbStroke`,
  `PaperLib.Clone.exists_binary_isShefferOp`, `PaperLib.Clone.isFunctionallyComplete_binary`.
-/

public section

namespace PaperLib

universe u v

namespace Clone

section GateCount

variable {A : Type u}

/-- Inductive refinement of `Clone.CloneGen` tracking the total number of generator composition
nodes (`gates`) in a formula tree over an operation family `G`. Coordinate projections use `0`
gates, and applying an `m`-ary generator (`0 < m`) to subtrees of gate counts `cs i` uses
`1 + ∑ i, cs i` gates. -/
inductive CloneGenCount {A : Type u} (G : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    ∀ {n : ℕ}, ℕ → ((Fin n → A) → A) → Prop
  /-- Coordinate projections require `0` generator gates. -/
  | proj {n : ℕ} (i : Fin n) : CloneGenCount G 0 (fun x : Fin n → A ↦ x i)
  /-- Composing a positive-arity generator in `G m` with `m` subtrees adds `1` to the sum of
  subtree gate counts. -/
  | comp {m n : ℕ} (hm : 0 < m) {f : (Fin m → A) → A} (hf : f ∈ G m)
      {cs : Fin m → ℕ} {g : Fin m → (Fin n → A) → A}
      (hg : ∀ i, CloneGenCount G (cs i) (g i)) :
      CloneGenCount G (1 + ∑ i : Fin m, cs i) (fun x ↦ f (fun i ↦ g i x))

/-- Every operation derivable with any gate count has strictly positive arity. -/
theorem CloneGenCount.pos {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n c : ℕ}
    {f : (Fin n → A) → A} (hf : CloneGenCount G c f) : 0 < n := by
  induction hf with
  | proj i => exact Fin.pos i
  | comp hm _ _ ih => exact ih ⟨0, hm⟩

/-- Every positive-arity generator in `G n` has gate count `1`. -/
theorem CloneGenCount.mem {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n : ℕ} (hn : 0 < n)
    {f : (Fin n → A) → A} (hf : f ∈ G n) : CloneGenCount G 1 f := by
  simpa using CloneGenCount.comp hn hf (fun i : Fin n ↦ CloneGenCount.proj i)

/-- An operation has gate count `0` over `G` if and only if it is a coordinate projection. -/
@[grind =]
theorem cloneGenCount_zero_iff {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n : ℕ}
    {f : (Fin n → A) → A} :
    CloneGenCount G 0 f ↔ ∃ i : Fin n, f = fun x ↦ x i := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · generalize hc : (0 : ℕ) = c at h
    cases h with
    | proj i => exact ⟨i, rfl⟩
    | comp => omega
  · rintro ⟨i, rfl⟩
    exact CloneGenCount.proj i

/-- Characterization of positive gate count `c + 1` as a single root generator applied to subtrees
whose gate counts sum to `c`. -/
theorem cloneGenCount_succ_iff {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n c : ℕ}
    {f : (Fin n → A) → A} :
    CloneGenCount G (c + 1) f ↔
      ∃ m > 0, ∃ h ∈ G m, ∃ (cs : Fin m → ℕ) (g : Fin m → (Fin n → A) → A),
        (∑ i : Fin m, cs i = c) ∧ (∀ i, CloneGenCount G (cs i) (g i)) ∧
          f = fun x ↦ h (fun i ↦ g i x) := by
  refine ⟨fun hk ↦ ?_, ?_⟩
  · generalize heq : c + 1 = k at hk
    cases hk with
    | proj => omega
    | comp hm hh hg =>
      exact ⟨_, hm, _, hh, _, _, by omega, hg, rfl⟩
  · rintro ⟨m, hm, h, hh, cs, g, hsum, hg, rfl⟩
    have hcomp := CloneGenCount.comp hm hh hg
    rwa [show 1 + ∑ i : Fin m, cs i = c + 1 by omega] at hcomp

/-- Monotonicity of gate-counted generation under pointwise inclusion on positive arities. -/
theorem CloneGenCount.mono {G₁ G₂ : ∀ n : ℕ, Set ((Fin n → A) → A)}
    (hG : ∀ n, 0 < n → G₁ n ⊆ G₂ n) {n c : ℕ} {f : (Fin n → A) → A}
    (hf : CloneGenCount G₁ c f) : CloneGenCount G₂ c f := by
  induction hf with
  | proj i => exact CloneGenCount.proj i
  | comp hm hh _ ih => exact CloneGenCount.comp hm (hG _ hm hh) ih

/-- Taking a minor (variable relabeling) preserves the gate count of any generated operation. -/
theorem CloneGenCount.relabel {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {m n c : ℕ}
    {g : (Fin m → A) → A} (hg : CloneGenCount G c g) (σ : Fin m → Fin n) :
    CloneGenCount G c (minorOp g σ) := by
  induction hg with
  | proj i => exact CloneGenCount.proj (σ i)
  | comp hk hf _ ih => exact CloneGenCount.comp hk hf (fun i ↦ ih i σ)

/-- Superposition of gate-counted operations yields a gate-counted operation. -/
theorem CloneGenCount.comp_exists {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {m n cg : ℕ}
    {f : (Fin m → A) → A} (hf : CloneGenCount G cg f) {cs : Fin m → ℕ}
    {g : Fin m → (Fin n → A) → A} (hg : ∀ i, CloneGenCount G (cs i) (g i)) :
    ∃ c : ℕ, CloneGenCount G c (fun x ↦ f (fun i ↦ g i x)) := by
  induction hf with
  | proj i => exact ⟨cs i, hg i⟩
  | comp hk hh _ ih =>
    choose csub hcsub using fun j ↦ ih j hg
    exact ⟨1 + ∑ j, csub j, CloneGenCount.comp hk hh hcsub⟩

/-- Forgetting the gate count recovers `Clone.CloneGen`. -/
theorem CloneGenCount.cloneGen {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n c : ℕ}
    {f : (Fin n → A) → A} (hf : CloneGenCount G c f) : CloneGen G f := by
  induction hf with
  | proj i => exact CloneGen.proj i
  | comp hm hh _ ih => exact CloneGen.comp hm hh ih

/-- An operation belongs to `Clone.CloneGen G` if and only if it admits a finite gate count over
`G`. -/
theorem cloneGen_iff_exists_cloneGenCount {G : ∀ n : ℕ, Set ((Fin n → A) → A)} {n : ℕ}
    {f : (Fin n → A) → A} :
    CloneGen G f ↔ ∃ c : ℕ, CloneGenCount G c f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hc⟩ ↦ hc.cloneGen⟩
  induction hf with
  | proj i => exact ⟨0, CloneGenCount.proj i⟩
  | comp hm hh _ ih =>
    choose cs hcs using ih
    exact ⟨1 + ∑ i, cs i, CloneGenCount.comp hm hh hcs⟩

end GateCount

section CompletenessAndSheffer

variable {A : Type u} {B : Type v}

/-- An operation family `G` on `A` is functionally complete if the clone it generates is the full
clone `⊤` of all positive-arity operations on `A`. -/
def IsFunctionallyComplete {A : Type u} (G : ∀ n : ℕ, Set ((Fin n → A) → A)) : Prop :=
  closure G = ⊤

/-- Definitional unfolding of `Clone.IsFunctionallyComplete`. -/
lemma isFunctionallyComplete_def (G : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    IsFunctionallyComplete G = (closure G = ⊤) := by rfl

/-- An operation family `G` is functionally complete if and only if every positive-arity operation
on `A` is generated by `G`. -/
@[grind =]
theorem isFunctionallyComplete_iff {G : ∀ n : ℕ, Set ((Fin n → A) → A)} :
    IsFunctionallyComplete G ↔ ∀ ⦃n : ℕ⦄, 0 < n → ∀ f : (Fin n → A) → A, CloneGen G f := by
  rw [isFunctionallyComplete_def, eq_top_iff, le_iff]
  refine ⟨fun h n hn f ↦ mem_closure_ops_iff.mp (h n (mem_top_ops_iff.mpr hn)),
    fun h n f hf ↦ mem_closure_ops_iff.mpr (h (mem_top_ops_iff.mp hf) f)⟩

/-- Monotonicity of functional completeness under pointwise inclusion on positive arities. -/
theorem IsFunctionallyComplete.mono {G₁ G₂ : ∀ n : ℕ, Set ((Fin n → A) → A)}
    (h₁ : IsFunctionallyComplete G₁) (hsub : ∀ n, 0 < n → G₁ n ⊆ G₂ n) :
    IsFunctionallyComplete G₂ := by
  rw [isFunctionallyComplete_def, eq_top_iff] at h₁ ⊢
  exact h₁.trans (closure_mono hsub)

/-- Over a functionally complete family on a nontrivial carrier, every positive-arity operation
admits a derivation with strictly positive gate count (`1 ≤ c`), including coordinate projections.
-/
theorem IsFunctionallyComplete.exists_pos_cloneGenCount [Nontrivial A]
    {G : ∀ n : ℕ, Set ((Fin n → A) → A)} (hG : IsFunctionallyComplete G) {n : ℕ} (hn : 0 < n)
    (f : (Fin n → A) → A) : ∃ c : ℕ, 1 ≤ c ∧ CloneGenCount G c f := by
  classical
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  let τ : (Fin 1 → A) → A := fun x ↦ if x 0 = a then b else if x 0 = b then a else x 0
  have hτ_inv : ∀ d : A, τ (fun _ ↦ τ (fun _ ↦ d)) = d := fun d ↦ by
    by_cases hda : d = a
    · subst hda; simp [τ, hab.symm]
    · by_cases hdb : d = b
      · subst hdb; simp [τ]
      · simp [τ, hda, hdb]
  obtain ⟨cτ, hcτ⟩ :=
    cloneGen_iff_exists_cloneGenCount.mp (isFunctionallyComplete_iff.mp hG Nat.one_pos τ)
  have hcτ_pos : 1 ≤ cτ := by
    by_contra h0
    have hzero : cτ = 0 := by omega
    rw [hzero, cloneGenCount_zero_iff] at hcτ
    rcases hcτ with ⟨i, hi⟩
    have hval := congrFun hi (fun _ ↦ a)
    simp only [τ, ↓reduceIte] at hval
    exact hab hval.symm
  obtain ⟨cf, hcf⟩ := cloneGen_iff_exists_cloneGenCount.mp
    (isFunctionallyComplete_iff.mp hG hn (fun x ↦ τ (fun _ ↦ f x)))
  obtain ⟨c', rfl⟩ : ∃ c', cτ = c' + 1 := ⟨cτ - 1, by omega⟩
  rcases cloneGenCount_succ_iff.mp hcτ with ⟨k, hk, h, hh, _, sub, _, hsub, hτ_eq⟩
  choose csub hcsub using fun j ↦
    (hsub j).comp_exists (cs := fun _ : Fin 1 ↦ cf) (fun _ ↦ hcf)
  have hcomp := CloneGenCount.comp hk hh hcsub
  have heq : (fun x : Fin n → A ↦ h (fun j ↦ sub j (fun _ ↦ τ (fun _ ↦ f x)))) = f :=
    funext fun x ↦ by
      have h1 := congrFun hτ_eq (fun _ ↦ τ (fun _ ↦ f x))
      exact h1.symm.trans (hτ_inv (f x))
  exact ⟨1 + ∑ j, csub j, by omega, heq ▸ hcomp⟩

private lemma map_closure_image (e : A ≃ B) (G : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    map e (closure G) =
      closure
        (fun n ↦ (fun (f : (Fin n → A) → A) (y : Fin n → B) ↦ e (f (e.symm ∘ y))) '' G n) := by
  let G' : ∀ n : ℕ, Set ((Fin n → B) → B) :=
    fun n ↦ (fun (f : (Fin n → A) → A) (y : Fin n → B) ↦ e (f (e.symm ∘ y))) '' G n
  apply le_antisymm
  · rw [← (map e).le_symm_apply, map_symm, closure_le_iff]
    intro n hn f hf
    rw [mem_map_ops_iff]
    exact subset_closure_ops G' hn ⟨f, hf, rfl⟩
  · rw [closure_le_iff]
    rintro n hn _ ⟨f, hf, rfl⟩
    rw [mem_map_ops_iff]
    have heq : (fun x : Fin n → A ↦ e.symm (e (f (e.symm ∘ (e ∘ x))))) = f :=
      funext fun x ↦ by
        have hx : e.symm ∘ (e ∘ x) = x := funext fun i ↦ by simp
        simp [hx]
    rw [heq]
    exact subset_closure_ops G hn hf

/-- Functional completeness is invariant under conjugating a generator family along a carrier
bijection `e : A ≃ B`. -/
theorem isFunctionallyComplete_equiv_iff (e : A ≃ B) (G : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    IsFunctionallyComplete
        (fun n ↦ (fun (f : (Fin n → A) → A) (y : Fin n → B) ↦ e (f (e.symm ∘ y))) '' G n) ↔
      IsFunctionallyComplete G := by
  rw [isFunctionallyComplete_def, isFunctionallyComplete_def, ← map_closure_image]
  exact ⟨fun h ↦ (map e).injective (h.trans (OrderIso.map_top (map e)).symm),
    fun h ↦ by rw [h, OrderIso.map_top]⟩

/-- Transporting a functionally complete family along a carrier equivalence `e : A ≃ B` yields a
functionally complete family on `B`. -/
theorem IsFunctionallyComplete.equiv {G : ∀ n : ℕ, Set ((Fin n → A) → A)}
    (hG : IsFunctionallyComplete G) (e : A ≃ B) :
    IsFunctionallyComplete
      (fun n ↦ (fun (f : (Fin n → A) → A) (y : Fin n → B) ↦ e (f (e.symm ∘ y))) '' G n) :=
  (isFunctionallyComplete_equiv_iff e G).mpr hG

/-- The graded operation family containing a single `m`-ary operation `f` at arity `m` and empty
at all other arities. -/
def singletonFamily {A : Type u} {m : ℕ} (f : (Fin m → A) → A) :
    ∀ n : ℕ, Set ((Fin n → A) → A) :=
  fun n ↦ if h : n = m then {h ▸ f} else ∅

/-- Definitional unfolding of `Clone.singletonFamily`. -/
lemma singletonFamily_def {m : ℕ} (f : (Fin m → A) → A) (n : ℕ) :
    singletonFamily f n = if h : n = m then {h ▸ f} else ∅ := by rfl

/-- An operation `f` belongs to its own `singletonFamily` at arity `m`. -/
@[grind ←]
theorem mem_singletonFamily_self {m : ℕ} (f : (Fin m → A) → A) :
    f ∈ singletonFamily f m := by
  simp [singletonFamily_def]

/-- Membership characterization for `Clone.singletonFamily`. -/
@[grind =]
theorem mem_singletonFamily_iff {m n : ℕ} {f : (Fin m → A) → A} {g : (Fin n → A) → A} :
    g ∈ singletonFamily f n ↔ ∃ h : n = m, g = h ▸ f := by
  rw [singletonFamily_def]
  split_ifs with h
  · subst h
    simp
  · exact ⟨False.elim, fun ⟨heq, _⟩ ↦ h heq⟩

/-- A positive-arity operation `f : (Fin m → A) → A` is a Sheffer operation (single generator /
Sheffer stroke) on `A` if `f` alone generates all positive-arity operations on `A`. -/
def IsShefferOp {A : Type u} {m : ℕ} (f : (Fin m → A) → A) : Prop :=
  0 < m ∧ IsFunctionallyComplete (singletonFamily f)

/-- Definitional unfolding of `Clone.IsShefferOp`. -/
lemma isShefferOp_def {m : ℕ} (f : (Fin m → A) → A) :
    IsShefferOp f = (0 < m ∧ IsFunctionallyComplete (singletonFamily f)) := by rfl

/-- Characterization of `Clone.IsShefferOp` in terms of positive arity and generation of all
positive-arity operations. -/
@[grind =]
theorem isShefferOp_iff {m : ℕ} {f : (Fin m → A) → A} :
    IsShefferOp f ↔
      0 < m ∧ ∀ ⦃n : ℕ⦄, 0 < n → ∀ g : (Fin n → A) → A, CloneGen (singletonFamily f) g := by
  rw [isShefferOp_def, isFunctionallyComplete_iff]

/-- Every Sheffer operation has strictly positive arity. -/
theorem IsShefferOp.pos {m : ℕ} {f : (Fin m → A) → A} (hf : IsShefferOp f) : 0 < m :=
  (isShefferOp_def f ▸ hf).1

/-- Conjugating a Sheffer operation on `A` along a bijection `e : A ≃ B` produces a Sheffer
operation on `B`. -/
theorem IsShefferOp.equiv {m : ℕ} {f : (Fin m → A) → A} (hf : IsShefferOp f) (e : A ≃ B) :
    IsShefferOp (fun y : Fin m → B ↦ e (f (e.symm ∘ y))) := by
  rw [isShefferOp_def] at hf ⊢
  refine ⟨hf.1, ?_⟩
  have heq :
      (fun n ↦
        (fun (h : (Fin n → A) → A) (y : Fin n → B) ↦ e (h (e.symm ∘ y))) ''
          singletonFamily f n) =
        singletonFamily (fun y : Fin m → B ↦ e (f (e.symm ∘ y))) := by
    ext n g
    by_cases hnm : n = m
    · subst hnm
      simp [singletonFamily_def]
    · simp [singletonFamily_def, hnm]
  exact heq ▸ hf.2.equiv e

/-- The graded operation family consisting of all binary operations on `A` (at arity `2`). -/
def binaryOps (A : Type u) : ∀ n : ℕ, Set ((Fin n → A) → A) :=
  fun n ↦ if n = 2 then Set.univ else ∅

/-- Definitional unfolding of `Clone.binaryOps`. -/
lemma binaryOps_def (A : Type u) (n : ℕ) :
    binaryOps A n = if n = 2 then Set.univ else ∅ := by rfl

/-- Membership in `Clone.binaryOps A n` holds if and only if `n = 2`. -/
@[simp, grind =]
theorem mem_binaryOps_iff {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ binaryOps A n ↔ n = 2 := by
  rw [binaryOps_def]
  split_ifs with h <;> simp [h]

/-- The graded operation family consisting of all unary operations on `A` (at arity `1`). -/
def unaryOps (A : Type u) : ∀ n : ℕ, Set ((Fin n → A) → A) :=
  fun n ↦ if n = 1 then Set.univ else ∅

/-- Definitional unfolding of `Clone.unaryOps`. -/
lemma unaryOps_def (A : Type u) (n : ℕ) :
    unaryOps A n = if n = 1 then Set.univ else ∅ := by rfl

/-- Membership in `Clone.unaryOps A n` holds if and only if `n = 1`. -/
@[simp, grind =]
theorem mem_unaryOps_iff {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ unaryOps A n ↔ n = 1 := by
  rw [unaryOps_def]
  split_ifs with h <;> simp [h]

end CompletenessAndSheffer

section InfiniteBinary

variable {A : Type u}

/-- Every infinite type `A` admits a bijection `A × A ≃ A` (`#A * #A = #A`). -/
theorem exists_pair_equiv_of_infinite [Infinite A] : Nonempty (A × A ≃ A) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk A)

/-- Left-nested iterated pairing encoding an `n`-tuple (`1 ≤ n`) into a single element of `A`
using a binary pairing map `p : A × A → A`. -/
def leftNestPair (p : A × A → A) : ∀ {n : ℕ}, 1 ≤ n → (Fin n → A) → A
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _ => fun x ↦ x 0
  | m + 2, _ => fun x ↦
      p (leftNestPair p (Nat.succ_pos m) (x ∘ Fin.castSucc), x (Fin.last (m + 1)))

/-- Base case `n = 1` of `Clone.leftNestPair`. -/
@[simp, grind =]
theorem leftNestPair_one (p : A × A → A) (hn : 1 ≤ 1) (x : Fin 1 → A) :
    leftNestPair p hn x = x 0 := by rfl

/-- Step equation at arity `m + 2` for `Clone.leftNestPair`. -/
@[simp, grind =]
theorem leftNestPair_succ_succ (p : A × A → A) (m : ℕ) (hn : 1 ≤ m + 2)
    (x : Fin (m + 2) → A) :
    leftNestPair p hn x =
      p (leftNestPair p (Nat.succ_pos m) (x ∘ Fin.castSucc), x (Fin.last (m + 1))) := by rfl

/-- Uniform step equation for `Clone.leftNestPair` at arity `m + 1` whenever `1 ≤ m`. -/
theorem leftNestPair_succ (p : A × A → A) {m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ m + 1)
    (x : Fin (m + 1) → A) :
    leftNestPair p hn x = p (leftNestPair p hm (x ∘ Fin.castSucc), x (Fin.last m)) := by
  cases m with
  | zero => omega
  | succ k => rfl

/-- Inverse decoder for `Clone.leftNestPair` associated with an unpairing map `q : A → A × A`. -/
def leftNestPairInv (q : A → A × A) : ∀ {n : ℕ}, 1 ≤ n → A → (Fin n → A)
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _ => fun a _ ↦ a
  | m + 2, _ => fun a ↦ Fin.snoc (leftNestPairInv q (Nat.succ_pos m) (q a).1) (q a).2

private lemma leftNestPairInv_left_inv (p : A × A ≃ A) :
    ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → A),
      leftNestPairInv p.symm hn (leftNestPair p hn x) = x
  | 0, hn, _ => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _, x => funext fun i ↦ congrArg x (Subsingleton.elim 0 i)
  | m + 2, _, x => by
    simp only [leftNestPair, leftNestPairInv, Equiv.symm_apply_apply,
      leftNestPairInv_left_inv p (Nat.succ_pos m) (x ∘ Fin.castSucc)]
    exact Fin.snoc_init_self x

private lemma leftNestPairInv_right_inv (p : A × A ≃ A) :
    ∀ {n : ℕ} (hn : 1 ≤ n) (a : A),
      leftNestPair p hn (leftNestPairInv p.symm hn a) = a
  | 0, hn, _ => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _, _ => rfl
  | m + 2, _, a => by
    simp only [leftNestPair, leftNestPairInv]
    have hinit :
        Fin.snoc (leftNestPairInv p.symm (Nat.succ_pos m) (p.symm a).1) (p.symm a).2 ∘
          Fin.castSucc = leftNestPairInv p.symm (Nat.succ_pos m) (p.symm a).1 :=
      funext fun i ↦ Fin.snoc_castSucc _ _ i
    rw [hinit, Fin.snoc_last, leftNestPairInv_right_inv p (Nat.succ_pos m), Prod.mk.eta,
      Equiv.apply_symm_apply]

/-- Equivalence `(Fin n → A) ≃ A` (`1 ≤ n`) induced by left-nested iteration of a pairing
bijection `p : A × A ≃ A`. -/
def leftNestPairEquiv (p : A × A ≃ A) {n : ℕ} (hn : 1 ≤ n) : (Fin n → A) ≃ A where
  toFun := leftNestPair p hn
  invFun := leftNestPairInv p.symm hn
  left_inv := leftNestPairInv_left_inv p hn
  right_inv := leftNestPairInv_right_inv p hn

/-- Definitional unfolding of the forward map of `Clone.leftNestPairEquiv`. -/
lemma leftNestPairEquiv_def (p : A × A ≃ A) {n : ℕ} (hn : 1 ≤ n) :
    ⇑(leftNestPairEquiv p hn) = leftNestPair p hn := by rfl

/-- Evaluation of `Clone.leftNestPairEquiv` in the forward direction. -/
@[simp, grind =]
theorem leftNestPairEquiv_apply (p : A × A ≃ A) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → A) :
    leftNestPairEquiv p hn x = leftNestPair p hn x := by rfl

/-- Evaluation of `(Clone.leftNestPairEquiv p hn).symm`. -/
@[simp, grind =]
theorem leftNestPairEquiv_symm_apply (p : A × A ≃ A) {n : ℕ} (hn : 1 ≤ n) (a : A) :
    (leftNestPairEquiv p hn).symm a = leftNestPairInv p.symm hn a := by rfl

/-- Left-nested pairing of `n` inputs (`1 ≤ n`) requires exactly `n - 1` binary gates. -/
theorem cloneGenCount_leftNestPair (p : A × A → A) :
    ∀ {n : ℕ} (hn : 1 ≤ n), CloneGenCount (binaryOps A) (n - 1) (leftNestPair p hn)
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _ => CloneGenCount.proj 0
  | m + 2, _ => by
    let pairOp : (Fin 2 → A) → A := fun y ↦ p (y 0, y 1)
    let cs : Fin 2 → ℕ := ![m, 0]
    let g : Fin 2 → (Fin (m + 2) → A) → A :=
      ![minorOp (leftNestPair p (Nat.succ_pos m)) Fin.castSucc, fun x ↦ x (Fin.last (m + 1))]
    have hg : ∀ i : Fin 2, CloneGenCount (binaryOps A) (cs i) (g i) := fun i ↦ by
      fin_cases i
      · exact (cloneGenCount_leftNestPair p (Nat.succ_pos m)).relabel Fin.castSucc
      · exact CloneGenCount.proj (Fin.last (m + 1))
    have hcomp := CloneGenCount.comp (by decide : 0 < 2) (mem_binaryOps_iff.mpr rfl)
      (f := pairOp) hg
    have hsum : 1 + ∑ i : Fin 2, cs i = (m + 2) - 1 := by
      simp [Fin.sum_univ_two, cs]
      omega
    rwa [hsum] at hcomp

/-- Every unary operation on `A` can be realized using `1` binary gate by ignoring its second
coordinate. -/
theorem cloneGenCount_binary_one (f : (Fin 1 → A) → A) :
    CloneGenCount (binaryOps A) 1 f := by
  let B : (Fin 2 → A) → A := fun y ↦ f (fun _ ↦ y 0)
  have hcomp := CloneGenCount.comp (by decide : 0 < 2) (mem_binaryOps_iff.mpr rfl)
    (f := B) (cs := fun _ ↦ 0) (g := fun _ x ↦ x 0)
    (fun _ : Fin 2 ↦ CloneGenCount.proj (0 : Fin 1))
  have heq : (fun x : Fin 1 → A ↦ B (fun _ ↦ x 0)) = f :=
    funext fun x ↦ congrArg f (funext fun i ↦ congrArg x (Subsingleton.elim 0 i))
  simpa [heq] using hcomp

/-- Sierpiński–Löwenheim gate-count theorem: on an infinite carrier `A`, every `n`-ary operation
(`2 ≤ n`) can be expressed as a composition of exactly `n` binary operations (`n - 1` pairing
gates followed by `1` decoding gate). -/
theorem cloneGenCount_binary_of_infinite [Infinite A] {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → A) → A) : CloneGenCount (binaryOps A) n f := by
  rcases exists_pair_equiv_of_infinite (A := A) with ⟨p⟩
  have hn1 : 1 ≤ n := by omega
  let e := leftNestPairEquiv p hn1
  let B : (Fin 2 → A) → A := fun y ↦ f (e.symm (y 0))
  let cs : Fin 2 → ℕ := ![n - 1, 0]
  let g : Fin 2 → (Fin n → A) → A := ![leftNestPair p hn1, fun x ↦ x ⟨0, hn1⟩]
  have hg : ∀ i : Fin 2, CloneGenCount (binaryOps A) (cs i) (g i) := fun i ↦ by
    fin_cases i
    · exact cloneGenCount_leftNestPair p hn1
    · exact CloneGenCount.proj ⟨0, hn1⟩
  have hcomp := CloneGenCount.comp (by decide : 0 < 2) (mem_binaryOps_iff.mpr rfl)
    (f := B) hg
  have hsum : 1 + ∑ i : Fin 2, cs i = n := by
    simp [Fin.sum_univ_two, cs]
    omega
  have heq : (fun x : Fin n → A ↦ B (fun i ↦ g i x)) = f :=
    funext fun x ↦ by
      change f (e.symm (e x)) = f x
      rw [Equiv.symm_apply_apply]
  rwa [hsum, heq] at hcomp

/-- On any infinite carrier `A`, the family of all binary operations is functionally complete. -/
theorem isFunctionallyComplete_binary_of_infinite [Infinite A] :
    IsFunctionallyComplete (binaryOps A) := by
  rw [isFunctionallyComplete_iff]
  intro n hn f
  by_cases hn1 : n = 1
  · subst hn1
    exact (cloneGenCount_binary_one f).cloneGen
  · exact (cloneGenCount_binary_of_infinite (by omega) f).cloneGen

end InfiniteBinary

section UnaryCompleteness

variable {A : Type u}

/-- Every operation generated solely by unary operations factors through a single coordinate
projection. -/
theorem exists_unary_factor_of_cloneGen_unary {n : ℕ} {f : (Fin n → A) → A}
    (hf : CloneGen (unaryOps A) f) : ∃ (u : A → A) (i : Fin n), f = fun x ↦ u (x i) := by
  induction hf with
  | proj i => exact ⟨id, i, rfl⟩
  | @comp m _ _ op hmem g _ ih =>
    have hm : m = 1 := mem_unaryOps_iff.mp hmem
    subst hm
    rcases ih 0 with ⟨u₀, i, hi⟩
    refine ⟨fun a ↦ op (fun _ ↦ u₀ a), i, funext fun x ↦ congrArg op (funext fun j ↦ ?_)⟩
    rw [Subsingleton.elim j 0, hi]

/-- On a nontrivial carrier (`|A| ≥ 2`), unary operations are never functionally complete. -/
theorem not_isFunctionallyComplete_unary [Nontrivial A] :
    ¬ IsFunctionallyComplete (unaryOps A) := by
  classical
  intro h
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  let f : (Fin 2 → A) → A := fun x ↦ if x 0 = a ∧ x 1 = a then a else b
  obtain ⟨u, i, hi⟩ := exists_unary_factor_of_cloneGen_unary
    (isFunctionallyComplete_iff.mp h (by decide : 0 < 2) f)
  fin_cases i
  · have h1 := congrFun hi ![a, a]
    have h2 := congrFun hi ![a, b]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, and_self,
      ↓reduceIte, hab.symm, and_false] at h1 h2
    exact hab (h1.trans h2.symm)
  · have h1 := congrFun hi ![a, a]
    have h2 := congrFun hi ![b, a]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, and_self,
      ↓reduceIte, hab.symm, false_and] at h1 h2
    exact hab (h1.trans h2.symm)

/-- On a subsingleton carrier (`Empty` or `Unit`), even the empty generator family is functionally
complete because projections already exhaust all positive-arity operations. -/
theorem isFunctionallyComplete_empty_of_subsingleton [Subsingleton A] :
    IsFunctionallyComplete (fun n : ℕ ↦ (∅ : Set ((Fin n → A) → A))) :=
  Subsingleton.elim _ ⊤

/-- The family of unary operations on `A` is functionally complete if and only if `A` is a
subsingleton. -/
theorem isFunctionallyComplete_unary_iff :
    IsFunctionallyComplete (unaryOps A) ↔ Subsingleton A :=
  ⟨fun h ↦ by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact not_isFunctionallyComplete_unary h,
    fun _ ↦ isFunctionallyComplete_empty_of_subsingleton.mono fun _ _ ↦ Set.empty_subset _⟩

end UnaryCompleteness

section PostAndWebb

/-- Post's binary Łukasiewicz–Post conjunction (minimum) on `Fin (k + 1)`. -/
def postMin (k : ℕ) : (Fin 2 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ min (x 0) (x 1)

/-- Definitional unfolding of `Clone.postMin`. -/
lemma postMin_def (k : ℕ) : postMin k = fun x ↦ min (x 0) (x 1) := by rfl

/-- Evaluation of `Clone.postMin`. -/
@[simp, grind =]
theorem postMin_apply (k : ℕ) (x : Fin 2 → Fin (k + 1)) :
    postMin k x = min (x 0) (x 1) := by rfl

/-- Post's binary disjunction (maximum) on `Fin (k + 1)`. -/
def postMax (k : ℕ) : (Fin 2 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ max (x 0) (x 1)

/-- Definitional unfolding of `Clone.postMax`. -/
lemma postMax_def (k : ℕ) : postMax k = fun x ↦ max (x 0) (x 1) := by rfl

/-- Evaluation of `Clone.postMax`. -/
@[simp, grind =]
theorem postMax_apply (k : ℕ) (x : Fin 2 → Fin (k + 1)) :
    postMax k x = max (x 0) (x 1) := by rfl

/-- Post's involutive Łukasiewicz negation (`x ↦ k - x`) on `Fin (k + 1)`. -/
def postDiamNeg (k : ℕ) : (Fin 1 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ ⟨k - (x 0).1, by omega⟩

/-- Definitional unfolding of `Clone.postDiamNeg`. -/
lemma postDiamNeg_def (k : ℕ) :
    postDiamNeg k = fun x ↦ ⟨k - (x 0).1, by omega⟩ := by rfl

/-- Evaluation of `Clone.postDiamNeg`. -/
@[simp, grind =]
theorem postDiamNeg_apply (k : ℕ) (x : Fin 1 → Fin (k + 1)) :
    postDiamNeg k x = ⟨k - (x 0).1, by omega⟩ := by rfl

/-- `Clone.postDiamNeg` is involutive on `Fin (k + 1)`. -/
theorem postDiamNeg_involutive (k : ℕ) (x : Fin 1 → Fin (k + 1)) :
    postDiamNeg k (fun _ ↦ postDiamNeg k x) = x 0 := by
  ext
  simp only [postDiamNeg_apply]
  have hx := (x 0).isLt
  omega

/-- De Morgan duality expressing `Clone.postMin` via `Clone.postMax` and `Clone.postDiamNeg`. -/
theorem postMin_eq_postDiamNeg_postMax (k : ℕ) (x : Fin 2 → Fin (k + 1)) :
    postMin k x =
      postDiamNeg k (fun _ ↦ postMax k (fun i ↦ postDiamNeg k (fun _ ↦ x i))) := by
  ext
  simp only [postMin_apply, postMax_apply, postDiamNeg_apply, Fin.val_min, Fin.val_max]
  have h0 := (x 0).isLt
  have h1 := (x 1).isLt
  omega

/-- Post's unary cyclic negation (shift modulo `k + 1`) sending `x ↦ (x + 1) mod (k + 1)` on
`Fin (k + 1)`. -/
def postShift (k : ℕ) : (Fin 1 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ ⟨((x 0).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

/-- Definitional unfolding of `Clone.postShift`. -/
lemma postShift_def (k : ℕ) :
    postShift k = fun x ↦ ⟨((x 0).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by rfl

/-- Evaluation of `Clone.postShift`. -/
@[simp, grind =]
theorem postShift_apply (k : ℕ) (x : Fin 1 → Fin (k + 1)) :
    postShift k x = ⟨((x 0).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by rfl

/-- Unary characteristic isolator `Jᵢ` on `Fin (k + 1)` taking value `k` at `i` and `0` elsewhere.
-/
def postIsolator (k : ℕ) (i : Fin (k + 1)) : (Fin 1 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ if x 0 = i then ⟨k, Nat.lt_succ_self k⟩ else 0

/-- Definitional unfolding of `Clone.postIsolator`. -/
lemma postIsolator_def (k : ℕ) (i : Fin (k + 1)) :
    postIsolator k i = fun x ↦ if x 0 = i then ⟨k, Nat.lt_succ_self k⟩ else 0 := by rfl

/-- Evaluation of `Clone.postIsolator`. -/
@[simp, grind =]
theorem postIsolator_apply (k : ℕ) (i : Fin (k + 1)) (x : Fin 1 → Fin (k + 1)) :
    postIsolator k i x = if x 0 = i then ⟨k, Nat.lt_succ_self k⟩ else 0 := by rfl

/-- Many-valued minterm (Lagrange Kronecker delta monomial) centered at `α : Fin n → Fin (k + 1)`,
taking value `k` at `α` and `0` elsewhere. -/
def postMonomial (k : ℕ) {n : ℕ} (α : Fin n → Fin (k + 1)) :
    (Fin n → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ if x = α then ⟨k, Nat.lt_succ_self k⟩ else 0

/-- Definitional unfolding of `Clone.postMonomial`. -/
lemma postMonomial_def (k : ℕ) {n : ℕ} (α : Fin n → Fin (k + 1)) :
    postMonomial k α = fun x ↦ if x = α then ⟨k, Nat.lt_succ_self k⟩ else 0 := by rfl

/-- Evaluation of `Clone.postMonomial`. -/
@[simp, grind =]
theorem postMonomial_apply (k : ℕ) {n : ℕ} (α x : Fin n → Fin (k + 1)) :
    postMonomial k α x = if x = α then ⟨k, Nat.lt_succ_self k⟩ else 0 := by rfl

/-- For positive arity `1 ≤ n`, `Clone.postMonomial k α` equals the coordinatewise minimum of
unary isolators `Clone.postIsolator k (α j)`. -/
theorem postMonomial_eq_inf_postIsolator (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α x : Fin n → Fin (k + 1)) :
    postMonomial k α x =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ postIsolator k (α j) (fun _ ↦ x j)) := by
  by_cases hxa : x = α
  · subst hxa
    simp only [postMonomial_apply, ↓reduceIte, postIsolator_apply]
    exact (Finset.inf'_const _ _).symm
  · have ⟨j₀, hj₀⟩ : ∃ j : Fin n, x j ≠ α j := Function.ne_iff.mp hxa
    rw [postMonomial_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hxa h)]
    apply le_antisymm (Fin.zero_le _)
    have hle := Finset.inf'_le (f := fun j : Fin n ↦ postIsolator k (α j) (fun _ ↦ x j))
      (Finset.mem_univ j₀)
    simpa [postIsolator_apply, hj₀] using hle

/-- Post's generating system `{postShift k, postMin k, postMax k}` on `Fin (k + 1)`. -/
def postSystem (k : ℕ) : ∀ n : ℕ, Set ((Fin n → Fin (k + 1)) → Fin (k + 1))
  | 1 => {postShift k}
  | 2 => {postMin k, postMax k}
  | _ => ∅

/-- Definitional unfolding of `Clone.postSystem` at arity `1`. -/
@[simp]
theorem postSystem_one (k : ℕ) : postSystem k 1 = {postShift k} := by rfl

/-- Definitional unfolding of `Clone.postSystem` at arity `2`. -/
@[simp]
theorem postSystem_two (k : ℕ) : postSystem k 2 = {postMin k, postMax k} := by rfl

/-- Webb's binary Sheffer stroke `(x₀, x₁) ↦ (max x₀ x₁ + 1) mod (k + 1)` on `Fin (k + 1)`. -/
def webbStroke (k : ℕ) : (Fin 2 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ postShift k (fun _ ↦ max (x 0) (x 1))

/-- Definitional unfolding of `Clone.webbStroke`. -/
lemma webbStroke_def (k : ℕ) :
    webbStroke k = fun x ↦ postShift k (fun _ ↦ max (x 0) (x 1)) := by rfl

/-- Evaluation of `Clone.webbStroke`. -/
@[simp, grind =]
theorem webbStroke_apply (k : ℕ) (x : Fin 2 → Fin (k + 1)) :
    webbStroke k x = postShift k (fun _ ↦ max (x 0) (x 1)) := by rfl

private def shiftIterOp (k r : ℕ) : (Fin 1 → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ ⟨((x 0).1 + r) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

private lemma shiftIterOp_mem {k : ℕ} {C : Clone (Fin (k + 1))}
    (hshift : postShift k ∈ C.ops 1) : ∀ r : ℕ, shiftIterOp k r ∈ C.ops 1
  | 0 => by
    have heq : shiftIterOp k 0 = fun x : Fin 1 → Fin (k + 1) ↦ x 0 :=
      funext fun x ↦ Fin.ext (by simp [shiftIterOp, Nat.mod_eq_of_lt (x 0).isLt])
    exact heq ▸ C.proj_mem 0
  | r + 1 => by
    have heq : shiftIterOp k (r + 1) = fun x ↦ postShift k (fun _ ↦ shiftIterOp k r x) :=
      funext fun x ↦ Fin.ext (by
        simp only [shiftIterOp, postShift_apply, Nat.mod_add_mod, Nat.add_assoc])
    exact heq ▸ C.comp_mem hshift (fun _ ↦ shiftIterOp_mem hshift r)

private lemma sup'_mem_ops {k : ℕ} {C : Clone (Fin (k + 1))} (hmax : postMax k ∈ C.ops 2)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {n : ℕ}
    {g : ι → (Fin n → Fin (k + 1)) → Fin (k + 1)} (hg : ∀ i ∈ s, g i ∈ C.ops n) :
    (fun x ↦ s.sup' hs (fun i ↦ g i x)) ∈ C.ops n := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : g a ∈ C.ops n := hg a (Finset.mem_cons_self a t)
    have ht_mem : (fun x ↦ t.sup' ht (fun i ↦ g i x)) ∈ C.ops n :=
      ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
    have hcomp := C.comp_mem hmax (g := ![g a, fun x ↦ t.sup' ht (fun i ↦ g i x)]) fun j ↦ by
      fin_cases j
      · exact ha
      · exact ht_mem
    have heq :
        (fun x ↦ postMax k (fun j ↦ (![g a, fun x ↦ t.sup' ht (fun i ↦ g i x)] :
            Fin 2 → (Fin n → Fin (k + 1)) → Fin (k + 1)) j x)) =
          fun x ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ g i x) :=
      funext fun x ↦ (Finset.sup'_cons ht (f := fun i ↦ g i x)).symm
    exact heq ▸ hcomp

private lemma inf'_mem_ops {k : ℕ} {C : Clone (Fin (k + 1))} (hmin : postMin k ∈ C.ops 2)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {n : ℕ}
    {g : ι → (Fin n → Fin (k + 1)) → Fin (k + 1)} (hg : ∀ i ∈ s, g i ∈ C.ops n) :
    (fun x ↦ s.inf' hs (fun i ↦ g i x)) ∈ C.ops n := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : g a ∈ C.ops n := hg a (Finset.mem_cons_self a t)
    have ht_mem : (fun x ↦ t.inf' ht (fun i ↦ g i x)) ∈ C.ops n :=
      ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
    have hcomp := C.comp_mem hmin (g := ![g a, fun x ↦ t.inf' ht (fun i ↦ g i x)]) fun j ↦ by
      fin_cases j
      · exact ha
      · exact ht_mem
    have heq :
        (fun x ↦ postMin k (fun j ↦ (![g a, fun x ↦ t.inf' ht (fun i ↦ g i x)] :
            Fin 2 → (Fin n → Fin (k + 1)) → Fin (k + 1)) j x)) =
          fun x ↦ (t.cons a hat).inf' (Finset.cons_nonempty hat) (fun i ↦ g i x) :=
      funext fun x ↦ (Finset.inf'_cons ht (f := fun i ↦ g i x)).symm
    exact heq ▸ hcomp

private lemma isConstantive_of_postShift_postMax {k : ℕ} {C : Clone (Fin (k + 1))}
    (hshift : postShift k ∈ C.ops 1) (hmax : postMax k ∈ C.ops 2) : C.IsConstantive := by
  let topOp : (Fin 1 → Fin (k + 1)) → Fin (k + 1) :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (k + 1) ↦ shiftIterOp k j.1 x)
  have htop_mem : topOp ∈ C.ops 1 :=
    sup'_mem_ops hmax Finset.univ_nonempty fun j _ ↦ shiftIterOp_mem hshift j.1
  have htop_eq : ∀ x : Fin 1 → Fin (k + 1), topOp x = ⟨k, Nat.lt_succ_self k⟩ := fun x ↦ by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact Fin.mk_le_mk.mpr (Nat.le_of_lt_succ (shiftIterOp k j.1 x).2)
    · let j₀ : Fin (k + 1) := ⟨k - (x 0).1, by omega⟩
      have hval : shiftIterOp k j₀.1 x = ⟨k, Nat.lt_succ_self k⟩ := by
        ext
        have hx := (x 0).isLt
        have hadd : (x 0).1 + (k - (x 0).1) = k := by omega
        simp [shiftIterOp, j₀, hadd, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
      exact hval ▸ Finset.le_sup' (f := fun j : Fin (k + 1) ↦ shiftIterOp k j.1 x)
        (Finset.mem_univ j₀)
  have hzero_mem : (fun _ : Fin 1 → Fin (k + 1) ↦ (0 : Fin (k + 1))) ∈ C.ops 1 := by
    have hcomp := C.comp_mem hshift (fun _ ↦ htop_mem)
    have heq : (fun x : Fin 1 → Fin (k + 1) ↦ postShift k (fun _ ↦ topOp x)) = fun _ ↦ 0 :=
      funext fun x ↦ Fin.ext (by simp [htop_eq x, postShift_apply])
    exact heq ▸ hcomp
  intro c
  have hcomp := C.comp_mem (shiftIterOp_mem hshift c.1) (fun _ ↦ hzero_mem)
  have heq :
      (fun x : Fin 1 → Fin (k + 1) ↦ shiftIterOp k c.1 (fun _ ↦ (0 : Fin (k + 1)))) =
        fun _ ↦ c :=
    funext fun _ ↦ Fin.ext (by simp [shiftIterOp, Nat.mod_eq_of_lt c.isLt])
  exact heq ▸ hcomp

private lemma postIsolator_mem_of_postShift_postMax {k : ℕ} (hk : 1 ≤ k)
    {C : Clone (Fin (k + 1))} (hshift : postShift k ∈ C.ops 1) (hmax : postMax k ∈ C.ops 2)
    (i : Fin (k + 1)) : postIsolator k i ∈ C.ops 1 := by
  let s : Finset (Fin (k + 1)) := Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 ≠ k - i.1
  let j₁ : Fin (k + 1) :=
    if hik : i.1 = k then ⟨k, Nat.lt_succ_self k⟩ else ⟨k - 1 - i.1, by omega⟩
  have hj₁_mem : j₁ ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, j₁]
    have hi := i.isLt
    split_ifs with hik <;> simp only <;> omega
  have hj₁_val : shiftIterOp k j₁.1 (fun _ ↦ i) = ⟨k - 1, by omega⟩ := by
    ext
    simp only [shiftIterOp, j₁]
    have hi := i.isLt
    split_ifs with hik
    · have hkk : i.1 + k = (k - 1) + (k + 1) := by omega
      rw [hkk, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hsum : i.1 + (k - 1 - i.1) = k - 1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
  have hs_ne : s.Nonempty := ⟨j₁, hj₁_mem⟩
  let M : (Fin 1 → Fin (k + 1)) → Fin (k + 1) :=
    fun x ↦ s.sup' hs_ne (fun j ↦ shiftIterOp k j.1 x)
  have hM_mem : M ∈ C.ops 1 :=
    sup'_mem_ops hmax hs_ne fun j _ ↦ shiftIterOp_mem hshift j.1
  have hcomp := C.comp_mem hshift (fun _ ↦ hM_mem)
  have heq : (fun x ↦ postShift k (fun _ ↦ M x)) = postIsolator k i := by
    funext x
    by_cases hxi : x 0 = i
    · have hx_fn : x = fun _ ↦ i := funext fun r ↦ by rw [Subsingleton.elim r 0, hxi]
      have hM_eq : M x = ⟨k - 1, by omega⟩ := by
        rw [hx_fn]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun j hj ↦ Fin.mk_le_mk.mpr ?_
          have hj_ne : j.1 ≠ k - i.1 := (Finset.mem_filter.mp hj).2
          have hlt : (i.1 + j.1) % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
          have hnotk : ((i.1 + j.1) % (k + 1)) ≠ k := by
            intro hmod
            have hi := i.isLt
            have hj_lt := j.isLt
            by_cases hsum : i.1 + j.1 < k + 1
            · rw [Nat.mod_eq_of_lt hsum] at hmod
              omega
            · have hsub : (i.1 + j.1) % (k + 1) = i.1 + j.1 - (k + 1) := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          change (i.1 + j.1) % (k + 1) ≤ k - 1
          omega
        · exact hj₁_val ▸ Finset.le_sup' (f := fun j ↦ shiftIterOp k j.1 (fun _ ↦ i)) hj₁_mem
      ext
      simp only [postIsolator_apply, hxi, ↓reduceIte, postShift_apply, hM_eq]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
    · have hval_ne : (x 0).1 ≠ i.1 := fun hv ↦ hxi (Fin.ext hv)
      let j₀ : Fin (k + 1) := ⟨k - (x 0).1, by omega⟩
      have hj₀_mem : j₀ ∈ s := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, j₀]
        have hx := (x 0).isLt
        have hi := i.isLt
        omega
      have hj₀_val : shiftIterOp k j₀.1 x = ⟨k, Nat.lt_succ_self k⟩ := by
        ext
        have hx := (x 0).isLt
        have hsum : (x 0).1 + (k - (x 0).1) = k := by omega
        simp [shiftIterOp, j₀, hsum, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
      have hM_eq : M x = ⟨k, Nat.lt_succ_self k⟩ :=
        le_antisymm
          (Finset.sup'_le _ _ fun j _ ↦ Fin.mk_le_mk.mpr
            (Nat.le_of_lt_succ (shiftIterOp k j.1 x).2))
          (hj₀_val ▸ Finset.le_sup' (f := fun j ↦ shiftIterOp k j.1 x) hj₀_mem)
      ext
      simp [postIsolator_apply, hxi, postShift_apply, hM_eq]
  exact heq ▸ hcomp

private def scaleMaxOp {k n : ℕ} (c : Fin (k + 1))
    (z : (Fin n → Fin (k + 1)) → Fin (k + 1)) : (Fin n → Fin (k + 1)) → Fin (k + 1) :=
  fun x ↦ shiftIterOp k (c.1 + 1)
    (fun _ ↦ postMax k (fun j ↦ (![z, fun _ ↦ ⟨k - c.1, by omega⟩] :
      Fin 2 → (Fin n → Fin (k + 1)) → Fin (k + 1)) j x))

private lemma scaleMaxOp_mem {k n : ℕ} {C : Clone (Fin (k + 1))} (hn : 0 < n)
    (hshift : postShift k ∈ C.ops 1) (hmax : postMax k ∈ C.ops 2)
    (c : Fin (k + 1)) {z : (Fin n → Fin (k + 1)) → Fin (k + 1)} (hz : z ∈ C.ops n) :
    scaleMaxOp c z ∈ C.ops n := by
  have hconst := (isConstantive_of_postShift_postMax hshift hmax).const_mem hn
    ⟨k - c.1, by omega⟩
  have hmax_mem := C.comp_mem hmax (g := ![z, fun _ ↦ ⟨k - c.1, by omega⟩]) fun j ↦ by
    fin_cases j
    · exact hz
    · exact hconst
  exact C.comp_mem (n := 1) (k := n) (shiftIterOp_mem hshift (c.1 + 1)) (fun _ ↦ hmax_mem)

private lemma scaleMaxOp_of_eq_top {k n : ℕ} (c : Fin (k + 1))
    {z : (Fin n → Fin (k + 1)) → Fin (k + 1)} {x : Fin n → Fin (k + 1)}
    (hz : z x = ⟨k, Nat.lt_succ_self k⟩) : scaleMaxOp c z x = c := by
  ext
  have hmax_eq : max (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ⟨k - c.1, by omega⟩ =
      ⟨k, Nat.lt_succ_self k⟩ :=
    max_eq_left (Fin.mk_le_mk.mpr (by omega))
  simp only [scaleMaxOp, shiftIterOp, postMax_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hz, hmax_eq]
  have hsum : k + (c.1 + 1) = c.1 + (k + 1) := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]

private lemma scaleMaxOp_of_eq_zero {k n : ℕ} (c : Fin (k + 1))
    {z : (Fin n → Fin (k + 1)) → Fin (k + 1)} {x : Fin n → Fin (k + 1)}
    (hz : z x = 0) : scaleMaxOp c z x = 0 := by
  ext
  have hmax_eq : max (0 : Fin (k + 1)) ⟨k - c.1, by omega⟩ = ⟨k - c.1, by omega⟩ :=
    max_eq_right (Fin.zero_le _)
  simp only [scaleMaxOp, shiftIterOp, postMax_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hz, hmax_eq]
  have hc := c.isLt
  have hsum : k - c.1 + (c.1 + 1) = k + 1 := by omega
  simp [hsum]

private lemma eq_top_of_postShift_postMax {k : ℕ} {C : Clone (Fin (k + 1))}
    (hshift : postShift k ∈ C.ops 1) (hmax : postMax k ∈ C.ops 2) : C = ⊤ := by
  cases k with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
    exact Subsingleton.elim C ⊤
  | succ k' =>
    have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
    have hiso : ∀ i : Fin (k' + 2), postIsolator (k' + 1) i ∈ C.ops 1 :=
      postIsolator_mem_of_postShift_postMax hk hshift hmax
    have hdiam : postDiamNeg (k' + 1) ∈ C.ops 1 := by
      have hmem := sup'_mem_ops hmax (s := (Finset.univ : Finset (Fin (k' + 2))))
        Finset.univ_nonempty (n := 1)
        (g := fun i ↦ scaleMaxOp ⟨(k' + 1) - i.1, by omega⟩ (postIsolator (k' + 1) i))
        (fun i _ ↦ scaleMaxOp_mem Nat.one_pos hshift hmax _ (hiso i))
      have heq :
          (fun x : Fin 1 → Fin (k' + 2) ↦
            Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (k' + 2) ↦
                scaleMaxOp ⟨(k' + 1) - i.1, by omega⟩ (postIsolator (k' + 1) i) x)) =
            postDiamNeg (k' + 1) := by
        funext x
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          by_cases hxi : x 0 = i
          · subst hxi
            rw [scaleMaxOp_of_eq_top _ (by simp [postIsolator_apply])]
            rfl
          · rw [scaleMaxOp_of_eq_zero _ (by simp [postIsolator_apply, hxi])]
            exact Fin.zero_le _
        · have hval :
              scaleMaxOp ⟨(k' + 1) - (x 0).1, by omega⟩ (postIsolator (k' + 1) (x 0)) x =
                postDiamNeg (k' + 1) x :=
            scaleMaxOp_of_eq_top _ (by simp [postIsolator_apply])
          exact hval ▸ Finset.le_sup'
            (f := fun i : Fin (k' + 2) ↦
              scaleMaxOp ⟨(k' + 1) - i.1, by omega⟩ (postIsolator (k' + 1) i) x)
            (Finset.mem_univ (x 0))
      exact heq ▸ hmem
    have hmin : postMin (k' + 1) ∈ C.ops 2 := by
      have hsub : ∀ j : Fin 2,
          (fun x : Fin 2 → Fin (k' + 2) ↦ postDiamNeg (k' + 1) (fun _ ↦ x j)) ∈ C.ops 2 :=
        fun j ↦ C.minorOp_mem hdiam (fun _ ↦ j)
      have hcomp := C.comp_mem hdiam (fun _ : Fin 1 ↦ C.comp_mem hmax hsub)
      have heq :
          (fun x : Fin 2 → Fin (k' + 2) ↦
            postDiamNeg (k' + 1) (fun _ ↦ postMax (k' + 1)
              (fun j ↦ postDiamNeg (k' + 1) (fun _ ↦ x j)))) =
            postMin (k' + 1) :=
        funext fun x ↦ (postMin_eq_postDiamNeg_postMax (k' + 1) x).symm
      exact heq ▸ hcomp
    rw [eq_top_iff, le_iff]
    intro n f hf
    have hn : 0 < n := mem_top_ops_iff.mp hf
    have hmono : ∀ α : Fin n → Fin (k' + 2), postMonomial (k' + 1) α ∈ C.ops n := fun α ↦ by
      have hmem := inf'_mem_ops hmin (s := (Finset.univ : Finset (Fin n)))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (n := n)
        (g := fun j x ↦ postIsolator (k' + 1) (α j) (fun _ ↦ x j))
        (fun j _ ↦ C.minorOp_mem (hiso (α j)) (fun _ ↦ j))
      have heq :
          (fun x : Fin n → Fin (k' + 2) ↦
            Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (fun j : Fin n ↦ postIsolator (k' + 1) (α j) (fun _ ↦ x j))) =
            postMonomial (k' + 1) α :=
        funext fun x ↦ (postMonomial_eq_inf_postIsolator (k' + 1) hn α x).symm
      exact heq ▸ hmem
    have hcdnf := sup'_mem_ops hmax (s := (Finset.univ : Finset (Fin n → Fin (k' + 2))))
      Finset.univ_nonempty (n := n)
      (g := fun α ↦ scaleMaxOp (f α) (postMonomial (k' + 1) α))
      (fun α _ ↦ scaleMaxOp_mem hn hshift hmax (f α) (hmono α))
    have heq :
        (fun x : Fin n → Fin (k' + 2) ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun α : Fin n → Fin (k' + 2) ↦ scaleMaxOp (f α) (postMonomial (k' + 1) α) x)) =
          f := by
      funext x
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun α _ ↦ ?_
        by_cases hxa : x = α
        · subst hxa
          rw [scaleMaxOp_of_eq_top _ (by simp [postMonomial_apply])]
        · rw [scaleMaxOp_of_eq_zero _ (by simp [postMonomial_apply, hxa])]
          exact Fin.zero_le _
      · have hval : scaleMaxOp (f x) (postMonomial (k' + 1) x) x = f x :=
          scaleMaxOp_of_eq_top _ (by simp [postMonomial_apply])
        exact hval ▸ Finset.le_sup'
          (f := fun α : Fin n → Fin (k' + 2) ↦ scaleMaxOp (f α) (postMonomial (k' + 1) α) x)
          (Finset.mem_univ x)
    exact heq ▸ hcdnf

/-- Post's many-valued completeness theorem: `{postShift k, postMin k, postMax k}` is functionally
complete on `Fin (k + 1)` for every `k : ℕ`. -/
theorem isFunctionallyComplete_postSystem (k : ℕ) :
    IsFunctionallyComplete (postSystem k) := by
  rw [isFunctionallyComplete_def]
  exact eq_top_of_postShift_postMax
    (subset_closure_ops (postSystem k) Nat.one_pos (by simp))
    (subset_closure_ops (postSystem k) (by decide : 0 < 2) (by simp))

/-- Webb's Sheffer stroke theorem: the single binary operation `Clone.webbStroke k` is a Sheffer
operation on `Fin (k + 1)` for every `k : ℕ`. -/
theorem isShefferOp_webbStroke (k : ℕ) : IsShefferOp (webbStroke k) := by
  rw [isShefferOp_def, isFunctionallyComplete_def]
  refine ⟨by decide, ?_⟩
  let C := closure (singletonFamily (webbStroke k))
  have hwebb : webbStroke k ∈ C.ops 2 :=
    subset_closure_ops _ (by decide : 0 < 2) (mem_singletonFamily_self _)
  have hshift : postShift k ∈ C.ops 1 := by
    have hdiag := C.minorOp_mem hwebb (fun _ : Fin 2 ↦ (0 : Fin 1))
    have heq : minorOp (webbStroke k) (fun _ : Fin 2 ↦ (0 : Fin 1)) = postShift k :=
      funext fun x ↦ by
        have hx : (fun _ : Fin 1 ↦ x 0) = x :=
          funext fun j ↦ congrArg x (Subsingleton.elim 0 j)
        simp [minorOp_apply, webbStroke_apply, hx]
    exact heq ▸ hdiag
  have hmax : postMax k ∈ C.ops 2 := by
    have hcomp := C.comp_mem (shiftIterOp_mem hshift k) (fun _ ↦ hwebb)
    have heq : (fun x : Fin 2 → Fin (k + 1) ↦ shiftIterOp k k (fun _ ↦ webbStroke k x)) =
        postMax k :=
      funext fun x ↦ Fin.ext (by
        simp only [shiftIterOp, webbStroke_apply, postShift_apply, postMax_apply, Nat.mod_add_mod]
        have hm := (max (x 0) (x 1)).isLt
        have hadd : (max (x 0) (x 1)).1 + 1 + k = (max (x 0) (x 1)).1 + (k + 1) := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hm])
    exact heq ▸ hcomp
  exact eq_top_of_postShift_postMax hshift hmax

/-- Every finite nonempty type admits a binary Sheffer operation. -/
theorem exists_binary_isShefferOp {A : Type u} [Finite A] [Nonempty A] :
    ∃ f : (Fin 2 → A) → A, IsShefferOp f := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have hm : m ≠ 0 := by
    rintro rfl
    obtain ⟨a⟩ := ‹Nonempty A›
    exact Fin.elim0 (e a)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact ⟨_, (isShefferOp_webbStroke k).equiv e.symm⟩

/-- On every finite carrier `A`, the family of all binary operations is functionally complete. -/
theorem isFunctionallyComplete_binary_of_finite {A : Type u} [Finite A] :
    IsFunctionallyComplete (binaryOps A) := by
  by_cases hne : Nonempty A
  · obtain ⟨f, hf⟩ := exists_binary_isShefferOp (A := A)
    rw [isShefferOp_def] at hf
    exact hf.2.mono fun n _ g hg ↦ by
      rcases mem_singletonFamily_iff.mp hg with ⟨rfl, _⟩
      exact mem_binaryOps_iff.mpr rfl
  · have : IsEmpty A := not_nonempty_iff.mp hne
    exact isFunctionallyComplete_empty_of_subsingleton.mono fun _ _ ↦ Set.empty_subset _

/-- Binary operations are functionally complete on every carrier type `A` (finite, infinite,
subsingleton, or empty). -/
theorem isFunctionallyComplete_binary (A : Type u) :
    IsFunctionallyComplete (binaryOps A) := by
  rcases finite_or_infinite A with _ | _
  · exact isFunctionallyComplete_binary_of_finite
  · exact isFunctionallyComplete_binary_of_infinite

end PostAndWebb

end Clone

end PaperLib
