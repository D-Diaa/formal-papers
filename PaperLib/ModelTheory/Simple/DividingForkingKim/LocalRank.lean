module

public import PaperLib.ModelTheory.NIP.VCDimensionAlternation.SauerShelah
public import PaperLib.ModelTheory.Simple.DividingForkingKim.DividingForking

import PaperLib.ModelTheory.Classification.Stability
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax

/-!
# Local Dividing Depth `D(x = x, φ, k)`, Compactness, and Stability Implies Simplicity

Formalizes Shelah's local dividing rank `D(X, φ, k)` and theory-level dividing depth
`D(x = x, φ, k)`, proves the compactness equivalence between bounded local `D`-rank and absence
of the `k`-tree property, connects dividing chains in strongly homogeneous models to local
`D`-rank, and derives that every stable formula/theory is both NIP and simple under standard
Lean axioms.

## Main declarations

- `PaperLib.ModelTheory.TypesNIPSimple.HasLocalDRankAtLeast`,
  `PaperLib.ModelTheory.TypesNIPSimple.localDRank`,
  `PaperLib.ModelTheory.TypesNIPSimple.theoryLocalDRank`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasLocalDRankAtLeast.union_split`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasLocalDRankAtLeast.biUnion_finset_split`.
- `PaperLib.ModelTheory.TypesNIPSimple.HasDividingChain.hasLocalDRankAtLeast`,
  `exists_hasLocalDRankAtLeast_iff_forall_hasTreePropertyWitness` (in
  `PaperLib.ModelTheory.TypesNIPSimple`),
  `PaperLib.ModelTheory.TypesNIPSimple.not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top`,
  `PaperLib.ModelTheory.TypesNIPSimple.HasDividingChain.not_of_theoryLocalDRank_lt`.
- `PaperLib.ModelTheory.TypesNIPSimple.IsStableFormula.isSimpleFormula`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsStableTheory.isSimpleTheory`,
  `PaperLib.ModelTheory.TypesNIPSimple.stableTheory_implies_nip_simple`.
-/

public section

universe u v u₁ u₂ w

open ModelTheory.TypesNIPSimple

namespace PaperLib.ModelTheory.TypesNIPSimple

open FirstOrder FirstOrder.Language

section LocalDRankAndStability

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Shelah's local dividing rank `D(X, φ, k) ≥ h`: `X` is nonempty at `h = 0`, and at `h + 1`
there exist `2 ≤ k` and a `k`-inconsistent `ℕ`-sequence `b` whose `φ`-fibers intersect `X` in
sets of rank `≥ h`. -/
def HasLocalDRankAtLeast (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k : ℕ) :
    Set (α → M) → ℕ → Prop
  | X, 0 => X.Nonempty
  | X, h + 1 => 2 ≤ k ∧ ∃ b : ℕ → β → M, φ.IsKInconsistentIn M k b ∧
      ∀ i : ℕ, HasLocalDRankAtLeast M φ k (X ∩ {a | φ.Realize (Sum.elim a (b i))}) h

/-- Definitional equality for `HasLocalDRankAtLeast`. -/
theorem hasLocalDRankAtLeast_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k : ℕ)
    (X : Set (α → M)) (h : ℕ) : HasLocalDRankAtLeast M φ k X h = match h with
    | 0 => X.Nonempty
    | h' + 1 => 2 ≤ k ∧ ∃ b : ℕ → β → M, φ.IsKInconsistentIn M k b ∧
        ∀ i : ℕ, HasLocalDRankAtLeast M φ k (X ∩ {a | φ.Realize (Sum.elim a (b i))}) h' := by
  cases h <;> rfl

/-- Base case `HasLocalDRankAtLeast M φ k X 0 ↔ X.Nonempty`. -/
@[simp, grind =] theorem hasLocalDRankAtLeast_zero {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k : ℕ} {X : Set (α → M)} :
    HasLocalDRankAtLeast M φ k X 0 ↔ X.Nonempty := by rfl

/-- Inductive step unfolding for `HasLocalDRankAtLeast`. -/
@[simp, grind =] theorem hasLocalDRankAtLeast_succ {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k : ℕ} {X : Set (α → M)} {h : ℕ} :
    HasLocalDRankAtLeast M φ k X (h + 1) ↔
      2 ≤ k ∧ ∃ b : ℕ → β → M, φ.IsKInconsistentIn M k b ∧
        ∀ i : ℕ, HasLocalDRankAtLeast M φ k (X ∩ {a | φ.Realize (Sum.elim a (b i))}) h := by rfl

/-- Any set with `HasLocalDRankAtLeast M φ k X h` is nonempty. -/
theorem HasLocalDRankAtLeast.nonempty {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} {X : Set (α → M)} : ∀ {h : ℕ}, HasLocalDRankAtLeast M φ k X h → X.Nonempty
  | 0, hX => hX
  | _ + 1, ⟨_, _, _, hsub⟩ =>
    let ⟨a, ha⟩ := (hsub 0).nonempty
    ⟨a, ha.1⟩

/-- Upward set monotonicity of `HasLocalDRankAtLeast`. -/
theorem HasLocalDRankAtLeast.mono_set {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} : ∀ {h : ℕ} {X Y : Set (α → M)}, X ⊆ Y →
    HasLocalDRankAtLeast M φ k X h → HasLocalDRankAtLeast M φ k Y h
  | 0, _, _, hXY, ⟨a, ha⟩ => ⟨a, hXY ha⟩
  | _ + 1, _, _, hXY, ⟨hk, b, hinc, hsub⟩ =>
    ⟨hk, b, hinc, fun i ↦ (hsub i).mono_set (Set.inter_subset_inter_left _ hXY)⟩

/-- Downward height monotonicity of `HasLocalDRankAtLeast`. -/
theorem HasLocalDRankAtLeast.mono_height {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} {X : Set (α → M)} {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (hr : HasLocalDRankAtLeast M φ k X h₂) : HasLocalDRankAtLeast M φ k X h₁ := by
  induction hh generalizing X with
  | refl => exact hr
  | @step _ _ ih =>
    rcases hr with ⟨_, _, _, hsub⟩
    exact ih ((hsub 0).mono_set Set.inter_subset_left)

/-- Semantic equivalence preserves `HasLocalDRankAtLeast`. -/
theorem hasLocalDRankAtLeast_congr {M : Type w} [L.Structure M] {φ ψ : L.Formula (α ⊕ β)}
    (h : ∀ v : α ⊕ β → M, φ.Realize v ↔ ψ.Realize v) {k : ℕ} :
    ∀ {h₀ : ℕ} {X : Set (α → M)},
      HasLocalDRankAtLeast M φ k X h₀ ↔ HasLocalDRankAtLeast M ψ k X h₀
  | 0, _ => Iff.rfl
  | _ + 1, X => by
    simp only [hasLocalDRankAtLeast_succ]
    refine and_congr_right fun _ ↦ exists_congr fun b ↦
      and_congr (isKInconsistentIn_congr h) ?_
    refine forall_congr' fun i ↦ ?_
    have heq : (X ∩ {a | φ.Realize (Sum.elim a (b i))}) =
        (X ∩ {a | ψ.Realize (Sum.elim a (b i))}) := by
      ext a; simp [h _]
    rw [heq]; exact hasLocalDRankAtLeast_congr h

/-- **Union-Splitting Lemma for Local `D`-Rank**: if `D(X₁ ∪ X₂, φ, k) ≥ h`, then either
`D(X₁, φ, k) ≥ h` or `D(X₂, φ, k) ≥ h`. -/
theorem HasLocalDRankAtLeast.union_split {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} : ∀ {h : ℕ} {X₁ X₂ : Set (α → M)},
    HasLocalDRankAtLeast M φ k (X₁ ∪ X₂) h →
      HasLocalDRankAtLeast M φ k X₁ h ∨ HasLocalDRankAtLeast M φ k X₂ h
  | 0, _, _, ⟨a, ha⟩ => ha.elim (fun h₁ ↦ Or.inl ⟨a, h₁⟩) fun h₂ ↦ Or.inr ⟨a, h₂⟩
  | h + 1, X₁, X₂, ⟨hk, b, hinc, hsub⟩ => by
    have hsplit : ∀ i : ℕ, HasLocalDRankAtLeast M φ k (X₁ ∩ {a | φ.Realize (Sum.elim a (b i))}) h ∨
        HasLocalDRankAtLeast M φ k (X₂ ∩ {a | φ.Realize (Sum.elim a (b i))}) h := fun i ↦
      HasLocalDRankAtLeast.union_split (by rw [← Set.union_inter_distrib_right]; exact hsub i)
    let S₁ : Set ℕ := {i | HasLocalDRankAtLeast M φ k (X₁ ∩ {a | φ.Realize (Sum.elim a (b i))}) h}
    let S₂ : Set ℕ := {i | HasLocalDRankAtLeast M φ k (X₂ ∩ {a | φ.Realize (Sum.elim a (b i))}) h}
    have huniv : S₁ ∪ S₂ = Set.univ := Set.eq_univ_iff_forall.mpr hsplit
    have hinf : S₁.Infinite ∨ S₂.Infinite := by
      by_contra hnot; push Not at hnot
      exact Set.infinite_univ (huniv ▸ hnot.1.union hnot.2)
    rcases hinf with hS₁ | hS₂
    · exact Or.inl ⟨hk, b ∘ Nat.nth (· ∈ S₁),
        isKInconsistentIn_comp_inj hinc (Nat.nth_strictMono hS₁).injective,
        fun i ↦ Nat.nth_mem_of_infinite hS₁ i⟩
    · exact Or.inr ⟨hk, b ∘ Nat.nth (· ∈ S₂),
        isKInconsistentIn_comp_inj hinc (Nat.nth_strictMono hS₂).injective,
        fun i ↦ Nat.nth_mem_of_infinite hS₂ i⟩

/-- Finite indexed union-splitting for `HasLocalDRankAtLeast`. -/
theorem HasLocalDRankAtLeast.biUnion_finset_split {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h : ℕ} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → Set (α → M)} (hr : HasLocalDRankAtLeast M φ k (⋃ i ∈ s, F i) h) :
    ∃ i ∈ s, HasLocalDRankAtLeast M φ k (F i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert j t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨j, Finset.mem_singleton_self j, by simpa using hr⟩
    · have hun : (⋃ i ∈ insert j t, F i) = F j ∪ ⋃ i ∈ t, F i := by ext a; simp
      rw [hun] at hr
      rcases hr.union_split with hj | ht'
      · exact ⟨j, Finset.mem_insert_self j t, hj⟩
      · obtain ⟨i, hi, hFi⟩ := ih ht ht'
        exact ⟨i, Finset.mem_insert_of_mem hi, hFi⟩

/-- Model-level local `D`-rank `D(X, φ, k)` taking values in `ℕ∞`. -/
noncomputable def localDRank (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k : ℕ)
    (X : Set (α → M)) : ℕ∞ :=
  ⨆ (h : ℕ) (_ : HasLocalDRankAtLeast M φ k X h), (h : ℕ∞)

/-- Definitional equality for `localDRank`. -/
theorem localDRank_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k : ℕ)
    (X : Set (α → M)) :
    localDRank M φ k X = ⨆ (h : ℕ) (_ : HasLocalDRankAtLeast M φ k X h), (h : ℕ∞) := by rfl

/-- Theory-level local dividing depth `D(x = x, φ, k)` in `ℕ∞`. -/
noncomputable def theoryLocalDRank (T : L.Theory) (φ : L.Formula (α ⊕ β)) (k : ℕ) : ℕ∞ :=
  ⨆ (h : ℕ) (_ : ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
    (_ : M ⊨ T), HasLocalDRankAtLeast M φ k Set.univ h), (h : ℕ∞)

/-- Definitional equality for `theoryLocalDRank`. -/
theorem theoryLocalDRank_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) (k : ℕ) :
    theoryLocalDRank T φ k =
      ⨆ (h : ℕ) (_ : ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
        (_ : M ⊨ T), HasLocalDRankAtLeast M φ k Set.univ h), (h : ℕ∞) := by rfl

/-- Witnessing `HasLocalDRankAtLeast` of height `h` in a model of `T` yields
`h ≤ theoryLocalDRank T φ k`. -/
theorem coe_le_theoryLocalDRank {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k h : ℕ}
    {M : Type (max u v u₁ u₂)} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hr : HasLocalDRankAtLeast M φ k Set.univ h) : (h : ℕ∞) ≤ theoryLocalDRank T φ k :=
  le_iSup₂_of_le h ⟨M, inferInstance, inferInstance, inferInstance, hr⟩ le_rfl

/-- `theoryLocalDRank T φ k ≤ d` iff no nonempty canonical-universe model of `T` has local
`D`-rank at least `d + 1`. -/
theorem theoryLocalDRank_le_coe_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k d : ℕ} :
    theoryLocalDRank T φ k ≤ (d : ℕ∞) ↔
      ¬ ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
        HasLocalDRankAtLeast M φ k Set.univ (d + 1) := by
  refine ⟨fun hle ⟨M, hS, hN, hM, hr⟩ ↦ ?_, fun hno ↦ iSup₂_le fun n hn ↦ ?_⟩
  · let _ : L.Structure M := hS; have _ : Nonempty M := hN; have _ : M ⊨ T := hM
    exact Nat.not_succ_le_self d (Nat.cast_le.mp ((coe_le_theoryLocalDRank hr).trans hle))
  · by_contra hlt
    have hge : d + 1 ≤ n := by
      have : ¬ n ≤ d := fun h ↦ hlt (Nat.cast_le.mpr h)
      omega
    rcases hn with ⟨M, hS, hN, hM, hr⟩
    let _ : L.Structure M := hS
    exact hno ⟨M, hS, hN, hM, hr.mono_height hge⟩

private lemma hasDividingChainOver_hasLocalDRankAtLeast {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) (hHom : L.IsStronglyHomogeneous M κ)
    [Finite β] {φ : L.Formula (α ⊕ β)} {k : ℕ} :
    ∀ {h : ℕ} {A : Set M} {X : Set (α → M)}, Cardinal.mk A < κ →
      (∀ σ : M ≃[L] M, (∀ a ∈ A, σ a = a) → ∀ x ∈ X, σ ∘ x ∈ X) →
      (∃ (a : α → M) (b : Fin h → β → M), a ∈ X ∧
        (∀ r : Fin h, φ.Realize (Sum.elim a (b r))) ∧
        ∀ r : Fin h, φ.KDividesOver M
          (A ∪ {m : M | ∃ i : Fin r.val, ∃ y : β, b ⟨i.val, i.isLt.trans r.isLt⟩ y = m})
          k (b r)) →
      2 ≤ k → HasLocalDRankAtLeast M φ k X h
  | 0, _, _, _, _, ⟨a, _, haX, _, _⟩, _ => ⟨a, haX⟩
  | _ + 1, A, X, hA, hXinv, ⟨a, b, haX, hreal, hdiv⟩, hk => by
    refine ⟨hk, ?_⟩
    have hdiv0 := hdiv 0
    have hA0 : (A ∪ {m : M | ∃ i : Fin (0 : Fin (_ + 1)).val, ∃ y : β,
        b ⟨i.val, i.isLt.trans (0 : Fin (_ + 1)).isLt⟩ y = m}) = A := by
      ext m; simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.val_zero, or_iff_left_iff_imp]
      rintro ⟨i, _⟩; exact i.elim0
    rw [hA0] at hdiv0
    rcases Formula.kDividesOver_iff.mp hdiv0 with ⟨_, seq, hseq_tp, hseq_inc⟩
    refine ⟨seq, hseq_inc, fun i ↦ ?_⟩
    have htp : L.SameTupleTypeOver A (b 0) (seq i) := fun ψ ↦ (hseq_tp i ψ).symm
    obtain ⟨σ, hσ_fix, hσ_eq⟩ := (sameTupleTypeOver_iff_exists_equiv_of_finite hκ hHom hA).mp htp
    let A' : Set M := A ∪ Set.range (seq i)
    have hA' : Cardinal.mk A' < κ := by
      have hfin : Finite (Set.range (seq i)) := Finite.of_surjective
        (fun y : β ↦ (⟨seq i y, y, rfl⟩ : Set.range (seq i))) fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩
      exact (Cardinal.mk_union_le A _).trans_lt
        (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite _).trans_le hκ))
    have hX'inv : ∀ τ : M ≃[L] M, (∀ a ∈ A', τ a = a) →
        ∀ x ∈ X ∩ {a | φ.Realize (Sum.elim a (seq i))},
          τ ∘ x ∈ X ∩ {a | φ.Realize (Sum.elim a (seq i))} := fun τ hτ x ⟨hxX, hxφ⟩ ↦ by
      refine ⟨hXinv τ (fun a ha ↦ hτ a (Set.mem_union_left _ ha)) x hxX, ?_⟩
      have hτseq : τ ∘ seq i = seq i := funext fun y ↦ hτ (seq i y) (Set.mem_union_right _ ⟨y, rfl⟩)
      have hsum : Sum.elim (τ ∘ x) (seq i) = τ ∘ Sum.elim x (seq i) := by
        ext (u | v); · rfl
        exact (congrFun hτseq v).symm
      change φ.Realize (Sum.elim (τ ∘ x) (seq i))
      rw [hsum, StrongHomClass.realize_formula]; exact hxφ
    refine hasDividingChainOver_hasLocalDRankAtLeast hκ hHom hA' hX'inv
      ⟨σ ∘ a, fun r ↦ σ ∘ b r.succ, ⟨hXinv σ hσ_fix a haX, ?_⟩, fun r ↦ ?_, fun r ↦ ?_⟩ hk
    · have hsum : Sum.elim (σ ∘ a) (seq i) = σ ∘ Sum.elim a (b 0) := by
        ext (u | v); · rfl
        exact (congrFun hσ_eq v).symm
      change φ.Realize (Sum.elim (σ ∘ a) (seq i))
      rw [hsum, StrongHomClass.realize_formula]; exact hreal 0
    · have hsum : Sum.elim (σ ∘ a) (σ ∘ b r.succ) = σ ∘ Sum.elim a (b r.succ) := by
        ext (_ | _) <;> rfl
      rw [hsum, StrongHomClass.realize_formula]; exact hreal r.succ
    · have him : σ '' (A ∪ {m : M | ∃ j : Fin r.succ.val, ∃ y : β,
          b ⟨j.val, j.isLt.trans r.succ.isLt⟩ y = m}) =
          A' ∪ {m : M | ∃ j : Fin r.val, ∃ y : β,
            (σ ∘ b ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans r.isLt)⟩) y = m} := by
        ext m; simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, A']
        constructor
        · rintro ⟨m₀, hm₀ | ⟨j, y, rfl⟩, rfl⟩
          · exact Or.inl (Or.inl (by rw [hσ_fix m₀ hm₀]; exact hm₀))
          · refine j.cases ?_ (fun j' ↦ Or.inr ⟨j', y, rfl⟩)
            exact Or.inl (Or.inr ⟨y, (congrFun hσ_eq y).symm⟩)
        · rintro ((hm | ⟨y, rfl⟩) | ⟨j, y, rfl⟩)
          · exact ⟨m, Or.inl hm, hσ_fix m hm⟩
          · exact ⟨b 0 y, Or.inr ⟨⟨0, Nat.succ_pos _⟩, y, rfl⟩, congrFun hσ_eq y⟩
          · exact ⟨b ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans r.isLt)⟩ y,
              Or.inr ⟨j.succ, y, rfl⟩, rfl⟩
      have hd := (Formula.KDividesOver.congr_equiv σ (φ := φ)
        (A := A ∪ {m : M | ∃ j : Fin r.succ.val, ∃ y : β,
          b ⟨j.val, j.isLt.trans r.succ.isLt⟩ y = m}) (k := k) (b := b r.succ)).mpr (hdiv r.succ)
      rwa [him] at hd

/-- In a strongly `κ`-homogeneous structure (`ℵ₀ ≤ κ`, `[Finite β]`), every `k`-dividing chain
of length `h` witnesses `HasLocalDRankAtLeast M φ k Set.univ h`. -/
theorem HasDividingChain.hasLocalDRankAtLeast {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) (hHom : L.IsStronglyHomogeneous M κ)
    [Finite β] {φ : L.Formula (α ⊕ β)} {k h : ℕ} (hc : HasDividingChain M φ k h) :
    HasLocalDRankAtLeast M φ k Set.univ h := by
  rcases hasDividingChainOver_iff.mp (hasDividingChain_iff.mp hc) with ⟨hk, a, b, hreal, hdiv⟩
  exact hasDividingChainOver_hasLocalDRankAtLeast hκ hHom
    (by rw [Cardinal.mk_eq_zero]; exact Cardinal.aleph0_pos.trans_le hκ)
    (fun _ _ _ _ ↦ Set.mem_univ _) ⟨a, b, Set.mem_univ _, hreal, hdiv⟩ hk

/-- From `HasLocalDRankAtLeast M φ k X h` we extract a `Fin m`-branching tree of height `h`
with leaves in `X` and `k`-inconsistent siblings. -/
theorem hasLocalDRankAtLeast_imp_tree {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} : ∀ {h : ℕ} {X : Set (α → M)}, HasLocalDRankAtLeast M φ k X h → ∀ m : ℕ,
    ∃ b : ∀ r : Fin h, (Fin r.val → Fin m) → Fin m → β → M,
      (∀ η : Fin h → Fin m, ∃ a ∈ X, ∀ r : Fin h,
        φ.Realize (Sum.elim a (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) ∧
      ∀ (r : Fin h) (s : Fin r.val → Fin m) (J : Finset (Fin m)),
        J.card = k → ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b r s j))
  | 0, _, ⟨a, ha⟩, _ => ⟨fun r ↦ r.elim0, fun _ ↦ ⟨a, ha, fun r ↦ r.elim0⟩, fun r ↦ r.elim0⟩
  | h + 1, X, ⟨_, b₀, hinc, hsub⟩, m => by
    classical
    have sub_tree (j : Fin m) := hasLocalDRankAtLeast_imp_tree (hsub j.val) m
    choose bTail hbrTail hincTail using sub_tree
    let bTree : ∀ r : Fin (h + 1), (Fin r.val → Fin m) → Fin m → β → M := fun ⟨r, hr⟩ ↦
      match r, hr with
      | 0, _ => fun _ j ↦ b₀ j.val
      | r' + 1, hr' => fun s j ↦
        bTail (s ⟨0, Nat.succ_pos _⟩) ⟨r', Nat.lt_of_succ_lt_succ hr'⟩ (fun i ↦ s i.succ) j
    refine ⟨bTree, fun η ↦ ?_, fun ⟨r, hr⟩ s J hJ ⟨a, ha⟩ ↦ ?_⟩
    · obtain ⟨a, haMem, haBr⟩ := hbrTail (η 0) (fun r ↦ η r.succ)
      refine ⟨a, haMem.1, fun ⟨r, hr⟩ ↦ ?_⟩
      cases r with
      | zero => exact haMem.2
      | succ r' => exact haBr ⟨r', Nat.lt_of_succ_lt_succ hr⟩
    · cases r with
      | zero =>
        refine Formula.isKInconsistentIn_iff.mp hinc (J.image Fin.val)
          (by rw [Finset.card_image_of_injective _ Fin.val_injective, hJ]) ⟨a, fun i hi ↦ ?_⟩
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        exact ha j hj
      | succ r' =>
        exact hincTail (s ⟨0, Nat.succ_pos _⟩) ⟨r', Nat.lt_of_succ_lt_succ hr⟩
          (fun i ↦ s i.succ) J hJ ⟨a, ha⟩

/-- Every `HasLocalDRankAtLeast M φ k Set.univ h` gives `HasTreePropertyWitness M φ k h m`
for every branching factor `m : ℕ`. -/
theorem HasLocalDRankAtLeast.hasTreePropertyWitness {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k h : ℕ} (hr : HasLocalDRankAtLeast M φ k Set.univ h) (m : ℕ) :
    HasTreePropertyWitness M φ k h m := by
  obtain ⟨b, hbr, hinc⟩ := hasLocalDRankAtLeast_imp_tree hr m
  exact hasTreePropertyWitness_iff.mpr ⟨b, fun η ↦ let ⟨a, _, ha⟩ := hbr η; ⟨a, ha⟩, hinc⟩

private lemma hasLocalDRankAtLeast_of_nat_tree {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k : ℕ} (hk : 2 ≤ k) :
    ∀ {h : ℕ} {X : Set (α → M)}
      (b : ∀ r : Fin h, (Fin r.val → ℕ) → ℕ → β → M)
      (a : (Fin h → ℕ) → α → M),
      (∀ η, a η ∈ X) →
      (∀ η (r : Fin h), φ.Realize (Sum.elim (a η)
        (b r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)))) →
      (∀ r s (J : Finset ℕ), J.card = k →
        ¬ ∃ x : α → M, ∀ j ∈ J, φ.Realize (Sum.elim x (b r s j))) →
      HasLocalDRankAtLeast M φ k X h
  | 0, _, _, a, haX, _, _ => ⟨a finZeroElim, haX finZeroElim⟩
  | _ + 1, X, b, a, haX, hbr, hinc => by
    refine ⟨hk, b 0 finZeroElim, Formula.isKInconsistentIn_iff.mpr (hinc 0 finZeroElim), fun i ↦ ?_⟩
    refine hasLocalDRankAtLeast_of_nat_tree hk
      (fun r s ↦ b r.succ (Fin.cons (α := fun _ ↦ ℕ) i s))
      (fun η ↦ a (Fin.cons (α := fun _ ↦ ℕ) i η))
      (fun η ↦ ⟨haX _, ?_⟩) (fun η r ↦ ?_) (fun r s ↦ hinc r.succ _)
    · have h0 : (fun j : Fin (0 : Fin (_ + 1)).val ↦
          Fin.cons (α := fun _ ↦ ℕ) i η ⟨j.val, j.isLt.trans (0 : Fin (_ + 1)).isLt⟩) =
          finZeroElim := funext fun j ↦ j.elim0
      exact Eq.mp (congrArg (fun f ↦
        φ.Realize (Sum.elim (a (Fin.cons (α := fun _ ↦ ℕ) i η)) (b 0 f i))) h0)
        (hbr (Fin.cons (α := fun _ ↦ ℕ) i η) 0)
    · have hc : (fun j : Fin r.succ.val ↦
          Fin.cons (α := fun _ ↦ ℕ) i η ⟨j.val, j.isLt.trans r.succ.isLt⟩) =
          Fin.cons (α := fun _ ↦ ℕ) i (fun j : Fin r.val ↦ η ⟨j.val, j.isLt.trans r.isLt⟩) :=
        funext (Fin.cases rfl fun _ ↦ rfl)
      exact Eq.mp (congrArg (fun f ↦
        φ.Realize (Sum.elim (a (Fin.cons (α := fun _ ↦ ℕ) i η)) (b r.succ f (η r)))) hc)
        (hbr (Fin.cons (α := fun _ ↦ ℕ) i η) r.succ)

private lemma realize_subst_con' {L : Language.{u, v}} {γ C : Type*} {K : Type*}
    {sK : L.Structure K} [sC : L[[C]].Structure K]
    [@LHom.IsExpansionOn _ _ (L.lhomWithConstants C) K sK sC]
    (ψ : L.Formula γ) (f : γ → C) :
    K ⊨ ((L.lhomWithConstants C).onFormula ψ).subst (fun z ↦ (L.con (f z)).term) ↔
      @Formula.Realize L K sK γ ψ (fun z ↦ (L.con (f z) : K)) := by
  let _ : L.Structure K := sK
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
    LHom.realize_onBoundedFormula]
  exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψ v default) (funext fun _ ↦ by simp))

private lemma realize_tree_incSent' {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    [DecidableEq α] [DecidableEq β] {ι : Type*}
    {K : Type*} {sK : L.Structure K} [Nonempty K] (φ : L.Formula (α ⊕ β))
    (sα : Finset α) (resMap : φ.freeVarFinset → ↥sα ⊕ β)
    (hresMap : ∀ z : φ.freeVarFinset,
      (∀ x, z.1 = Sum.inl x → ∃ hx : x ∈ sα, resMap z = Sum.inl ⟨x, hx⟩) ∧
      (∀ y, z.1 = Sum.inr y → resMap z = Sum.inr y))
    {C : Type*} [sC : L[[C]].Structure K]
    [@LHom.IsExpansionOn _ _ (L.lhomWithConstants C) K sK sC]
    (bFun : ι → β → C) (J : Finset ι) :
    K ⊨ ∼((Formula.iInf fun j : J ↦ ((L.lhomWithConstants C).onFormula
        (φ.restrictFreeVar resMap)).subst
        (Sum.elim (Term.var ∘ Sum.inr) fun y ↦ (L.con (bFun j.1 y)).term)).iExs ↥sα) ↔
      ¬ ∃ a : α → K, ∀ j ∈ J,
        @Formula.Realize L K sK _ φ (Sum.elim a (fun y ↦ (L.con (bFun j y) : K))) := by
  let _ : L.Structure K := sK
  let φ_res : L.Formula (↥sα ⊕ β) := φ.restrictFreeVar resMap
  have hres₁ : ∀ (a₀ : ↥sα → K) (b₀ : β → K),
      φ_res.Realize (Sum.elim a₀ b₀) ↔
        φ.Realize (Sum.elim (fun x ↦ if hx : x ∈ sα then a₀ ⟨x, hx⟩ else Classical.arbitrary K)
          b₀) := fun a₀ b₀ ↦ by
    refine BoundedFormula.realize_restrictFreeVar (φ := φ) (f := resMap) _ fun z ↦ ?_
    cases hz : z.1 with
    | inl x =>
      obtain ⟨hx, hzx⟩ := (hresMap z).1 x hz
      rw [hzx]; simp [hx]
    | inr y =>
      rw [(hresMap z).2 y hz]; rfl
  have hres₂ : ∀ (a : α → K) (b₀ : β → K),
      φ_res.Realize (Sum.elim (fun x : ↥sα ↦ a x.1) b₀) ↔ φ.Realize (Sum.elim a b₀) :=
    fun a b₀ ↦ by
      refine BoundedFormula.realize_restrictFreeVar (φ := φ) (f := resMap) _ fun z ↦ ?_
      cases hz : z.1 with
      | inl x =>
        obtain ⟨_, hzx⟩ := (hresMap z).1 x hz
        rw [hzx]; rfl
      | inr y =>
        rw [(hresMap z).2 y hz]; rfl
  have hterm : ∀ (a₀ : ↥sα → K) (j : ι),
      (fun a ↦ Term.realize (Sum.elim (default : Empty → K) a₀)
        (Sum.elim (Term.var ∘ Sum.inr) (fun y ↦ (L.con (bFun j y)).term) a)) =
      Sum.elim a₀ (fun y ↦ (L.con (bFun j y) : K)) := fun a₀ j ↦ by
    ext (x | y) <;> simp
  rw [Sentence.Realize, Formula.realize_not, Formula.realize_iExs]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨a₀, ha₀⟩
    refine ⟨fun x ↦ if hx : x ∈ sα then a₀ ⟨x, hx⟩ else Classical.arbitrary K, fun j hj ↦ ?_⟩
    rw [← hres₁ a₀]
    have hj' := (Formula.realize_iInf.mp ha₀) ⟨j, hj⟩
    simp only [Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
      LHom.realize_onBoundedFormula, hterm] at hj'
    exact hj'
  · rintro ⟨a, ha⟩
    refine ⟨fun x : ↥sα ↦ a x.1, Formula.realize_iInf.mpr fun ⟨j, hj⟩ ↦ ?_⟩
    simp only [Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
      LHom.realize_onBoundedFormula, hterm]
    exact (hres₂ a (fun y ↦ (L.con (bFun j y) : K))).mpr (ha j hj)

/-- **Compactness Equivalence for Local `D`-Rank and Tree Witnesses**: for `2 ≤ k` and any
height `h : ℕ`, there exists a nonempty model of `T` with local `D`-rank `≥ h` iff there exists
a nonempty model of `T` with `HasTreePropertyWitness M φ k h m` for every branching `m : ℕ`. -/
theorem exists_hasLocalDRankAtLeast_iff_forall_hasTreePropertyWitness {T : L.Theory}
    {φ : L.Formula (α ⊕ β)} {k h : ℕ} (hk : 2 ≤ k) :
    (∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      HasLocalDRankAtLeast M φ k Set.univ h) ↔
    (∀ m : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      HasTreePropertyWitness M φ k h m) := by
  refine ⟨fun ⟨M, hS, hN, hM, hr⟩ m ↦ ⟨M, hS, hN, hM, hr.hasTreePropertyWitness m⟩, fun hw ↦ ?_⟩
  classical
  let sα : Finset α := φ.freeVarFinset.biUnion fun z ↦ match z with
    | Sum.inl x => {x}
    | Sum.inr _ => ∅
  have mem_sα {x : α} (hx : Sum.inl x ∈ φ.freeVarFinset) : x ∈ sα :=
    Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩
  let resMap : φ.freeVarFinset → ↥sα ⊕ β := fun ⟨z, hz⟩ ↦ match z, hz with
    | Sum.inl x, hx => Sum.inl ⟨x, mem_sα hx⟩
    | Sum.inr y, _ => Sum.inr y
  have hresMap : ∀ z : φ.freeVarFinset,
      (∀ x, z.1 = Sum.inl x → ∃ hx : x ∈ sα, resMap z = Sum.inl ⟨x, hx⟩) ∧
      (∀ y, z.1 = Sum.inr y → resMap z = Sum.inr y) := fun ⟨z, hz⟩ ↦ by
    cases z with
    | inl x =>
      exact ⟨fun x' hx' ↦ by cases Sum.inl.inj hx'; exact ⟨mem_sα hz, rfl⟩,
        fun _ hy ↦ absurd hy (by simp)⟩
    | inr y =>
      exact ⟨fun _ hx ↦ absurd hx (by simp), fun y' hy' ↦ by cases Sum.inr.inj hy'; rfl⟩
  let φ_res : L.Formula (↥sα ⊕ β) := φ.restrictFreeVar resMap
  let Const : Type (max u₁ u₂) :=
    (Σ r : Fin h, (Fin r.val → ℕ) × ℕ × β) ⊕ ((Fin h → ℕ) × α)
  let bC : ∀ r : Fin h, (Fin r.val → ℕ) → ℕ → β → Const := fun r s j y ↦ Sum.inl ⟨r, s, j, y⟩
  let aC : (Fin h → ℕ) → α → Const := fun η x ↦ Sum.inr (η, x)
  let brSent : (Fin h → ℕ) × Fin h → L[[Const]].Sentence := fun ⟨η, r⟩ ↦
    ((L.lhomWithConstants Const).onFormula φ).subst (fun z ↦
      (L.con (Sum.elim (aC η) (bC r (fun i ↦ η ⟨i.val, i.isLt.trans r.isLt⟩) (η r)) z)).term)
  let IncIdx := Σ r : Fin h, (Fin r.val → ℕ) × {J : Finset ℕ // J.card = k}
  let incSent : IncIdx → L[[Const]].Sentence := fun ⟨r, s, J⟩ ↦
    ∼((Formula.iInf fun j : J.1 ↦ ((L.lhomWithConstants Const).onFormula φ_res).subst
      (Sum.elim (Term.var ∘ Sum.inr) fun y ↦ (L.con (bC r s j.1 y)).term)).iExs ↥sα)
  let T' : L[[Const]].Theory :=
    (L.lhomWithConstants Const).onTheory T ∪ Set.range brSent ∪ Set.range incSent
  have hsat : T'.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Δ hΔ
    let brBound (σ : L[[Const]].Sentence) : ℕ :=
      if hσ : σ ∈ Set.range brSent then Finset.univ.sup (Classical.choose hσ).1 + 1 else 0
    let incBound (σ : L[[Const]].Sentence) : ℕ :=
      if hσ : σ ∈ Set.range incSent then
        max (Finset.univ.sup (Classical.choose hσ).2.1) ((Classical.choose hσ).2.2.1.sup id) + 1
      else 0
    let m : ℕ := max (Δ.sup brBound) (Δ.sup incBound) + 1
    obtain ⟨M, hStr, hNe, hMod, hwM⟩ := hw m
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    obtain ⟨bM, hbrM, hincM⟩ := hasTreePropertyWitness_iff.mp hwM
    choose aBrM haBrM using hbrM
    let valConst : Const → M := fun c ↦ match c with
      | Sum.inl ⟨r, s, j, y⟩ =>
        if h : (∀ i, s i < m) ∧ j < m then bM r (fun i ↦ ⟨s i, h.1 i⟩) ⟨j, h.2⟩ y
        else Classical.arbitrary M
      | Sum.inr (η, x) =>
        aBrM (fun r ↦ if hr : η r < m then ⟨η r, hr⟩ else ⟨0, Nat.succ_pos _⟩) x
    let _ : (constantsOn Const).Structure M := constantsOn.structure valConst
    have _ : M ⊨ (Δ : L[[Const]].Theory) := by
      rw [Theory.model_iff]; intro σ hσ
      rcases hΔ (Finset.mem_coe.mpr hσ) with (hT | hbr) | hinc
      · exact ((LHom.onTheory_model _ T).mpr hMod).realize_of_mem _ hT
      · have hsup : brBound σ ≤ Δ.sup brBound := Finset.le_sup hσ
        have hlt : ∀ r' : Fin h, (Classical.choose hbr).1 r' < m := fun r' ↦ by
          have h1 : (Classical.choose hbr).1 r' ≤ Finset.univ.sup (Classical.choose hbr).1 :=
            Finset.le_sup (Finset.mem_univ r')
          have h2 : brBound σ = Finset.univ.sup (Classical.choose hbr).1 + 1 := dite_eq_left hbr
          have h3 : Δ.sup brBound ≤ max (Δ.sup brBound) (Δ.sup incBound) := le_max_left _ _
          omega
        let η' : Fin h → Fin m := fun r' ↦ ⟨(Classical.choose hbr).1 r', hlt r'⟩
        rw [← Classical.choose_spec hbr, realize_subst_con' φ]
        have heq : (fun z ↦ (L.con (Sum.elim (aC (Classical.choose hbr).1)
            (bC (Classical.choose hbr).2 (fun i ↦ (Classical.choose hbr).1
              ⟨i.val, i.isLt.trans (Classical.choose hbr).2.isLt⟩)
              ((Classical.choose hbr).1 (Classical.choose hbr).2)) z) : M)) =
            Sum.elim (aBrM η') (bM (Classical.choose hbr).2
              (fun i ↦ η' ⟨i.val, i.isLt.trans (Classical.choose hbr).2.isLt⟩)
              (η' (Classical.choose hbr).2)) := by
          ext (x | y)
          · change valConst (aC _ x) = _; dsimp only [aC, valConst]
            exact congrArg (fun f ↦ aBrM f x) (funext fun r' ↦ dite_eq_left (hlt r'))
          · change valConst (bC _ _ _ y) = _; dsimp only [bC, valConst]
            rw [dite_eq_left ⟨fun _ ↦ hlt _, hlt _⟩]; rfl
        rw [heq]
        exact haBrM η' (Classical.choose hbr).2
      · have hsup : incBound σ ≤ Δ.sup incBound := Finset.le_sup hσ
        have hinc_eq : incBound σ = max (Finset.univ.sup (Classical.choose hinc).2.1)
            ((Classical.choose hinc).2.2.1.sup id) + 1 := dite_eq_left hinc
        have h3 : Δ.sup incBound ≤ max (Δ.sup brBound) (Δ.sup incBound) := le_max_right _ _
        have hs_lt : ∀ i, (Classical.choose hinc).2.1 i < m := fun i ↦ by
          have h1 : (Classical.choose hinc).2.1 i ≤ Finset.univ.sup (Classical.choose hinc).2.1 :=
            Finset.le_sup (Finset.mem_univ i)
          have := le_max_left (Finset.univ.sup (Classical.choose hinc).2.1)
            ((Classical.choose hinc).2.2.1.sup id)
          omega
        have hj_lt : ∀ j ∈ (Classical.choose hinc).2.2.1, j < m := fun j hj ↦ by
          have h1 : j ≤ (Classical.choose hinc).2.2.1.sup id := Finset.le_sup (f := id) hj
          have := le_max_right (Finset.univ.sup (Classical.choose hinc).2.1)
            ((Classical.choose hinc).2.2.1.sup id)
          omega
        rw [← Classical.choose_spec hinc,
          realize_tree_incSent' φ sα resMap hresMap
            (bC (Classical.choose hinc).1 (Classical.choose hinc).2.1)
            (Classical.choose hinc).2.2.1]
        rintro ⟨a, ha⟩
        let J' : Finset (Fin m) := (Classical.choose hinc).2.2.1.attach.image
          fun j ↦ ⟨j.1, hj_lt j.1 j.2⟩
        have hJ' : J'.card = k := by
          rw [Finset.card_image_of_injective _ (fun _ _ heq ↦
              Subtype.ext (congrArg Fin.val heq)), Finset.card_attach]
          exact (Classical.choose hinc).2.2.2
        refine hincM (Classical.choose hinc).1
          (fun i ↦ ⟨(Classical.choose hinc).2.1 i, hs_lt i⟩) J' hJ' ⟨a, fun j' hj' ↦ ?_⟩
        rcases Finset.mem_image.mp hj' with ⟨⟨j, hj⟩, _, rfl⟩
        have hcon : (fun y ↦ (L.con (bC (Classical.choose hinc).1
            (Classical.choose hinc).2.1 j y) : M)) =
            bM (Classical.choose hinc).1 (fun i ↦ ⟨(Classical.choose hinc).2.1 i, hs_lt i⟩)
              ⟨j, hj_lt j hj⟩ := funext fun y ↦ by
          change valConst (bC _ _ _ y) = _; dsimp only [bC, valConst]
          exact dite_eq_left ⟨hs_lt, hj_lt j hj⟩
        exact hcon ▸ ha j hj
    exact Theory.Model.isSatisfiable (T := (Δ : L[[Const]].Theory)) M
  obtain ⟨N⟩ := hsat
  let _ : L.Structure N := (L.lhomWithConstants Const).reduct N
  have hTN : (N : Type (max u v u₁ u₂)) ⊨ T :=
    (LHom.onTheory_model _ T).mp
      (N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range brSent :=
    N.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range incSent :=
    N.is_model.mono Set.subset_union_right
  refine ⟨N, inferInstance, inferInstance, hTN,
    hasLocalDRankAtLeast_of_nat_tree hk (fun r s j y ↦ (L.con (bC r s j y) : N))
      (fun η x ↦ (L.con (aC η x) : N)) (fun _ ↦ Set.mem_univ _) (fun η r ↦ ?_)
      (fun r s J hJ ↦ ?_)⟩
  · have hs := Theory.realize_sentence_of_mem (M := N) (Set.range brSent) ⟨(η, r), rfl⟩
    rw [realize_subst_con' φ] at hs
    exact Eq.mpr (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)) hs
  · exact (realize_tree_incSent' φ sα resMap hresMap (bC r s) J).mp
      (Theory.realize_sentence_of_mem (M := N) (Set.range incSent) ⟨⟨r, s, ⟨J, hJ⟩⟩, rfl⟩)

/-- **Local `D`-Rank Characterization of `¬ TP`**: for `2 ≤ k`, `φ` lacks the `k`-tree property
relative to `T` iff its theory-level local `D`-rank `theoryLocalDRank T φ k` is finite (`< ⊤`). -/
theorem not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasTreePropertyAt T φ k ↔ theoryLocalDRank T φ k < ⊤ := by
  constructor
  · intro hno
    rw [hasTreePropertyAt_iff] at hno; push Not at hno
    obtain ⟨h, m, hm⟩ := hno hk
    have hle : theoryLocalDRank T φ k ≤ (h : ℕ∞) := by
      rw [theoryLocalDRank_le_coe_iff,
        exists_hasLocalDRankAtLeast_iff_forall_hasTreePropertyWitness hk]
      intro hall
      obtain ⟨M, hS, hN, hM, hw⟩ := hall m
      let _ : L.Structure M := hS; have _ : Nonempty M := hN
      exact hm M hS hN hM (hw.mono_height (Nat.le_succ h))
    exact hle.trans_lt (ENat.natCast_lt_top h)
  · intro hlt htp
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hlt)
    have hle : theoryLocalDRank T φ k ≤ (d : ℕ∞) := hd ▸ le_rfl
    rw [theoryLocalDRank_le_coe_iff,
      exists_hasLocalDRankAtLeast_iff_forall_hasTreePropertyWitness hk] at hle
    exact hle fun m ↦ (hasTreePropertyAt_iff.mp htp).2 (d + 1) m

private lemma hasLocalTwoRankAtLeast_of_hasLocalDRankAtLeast {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k : ℕ} {h : ℕ} {X : Set (α → M)}
    (hr : HasLocalDRankAtLeast M φ k X h) : Formula.HasLocalTwoRankAtLeast φ M X h := by
  induction h generalizing X with
  | zero => exact (Formula.hasLocalTwoRankAtLeast_zero _ _ _).mpr hr.nonempty
  | succ h ih =>
    classical
    rcases hr with ⟨hk, b, hinc, hsub⟩
    have hcov : X ∩ {a | φ.Realize (Sum.elim a (b 0))} =
        ⋃ i ∈ Finset.Ico 1 k,
          ((X ∩ {a | φ.Realize (Sum.elim a (b 0))}) ∩ {a | ¬ φ.Realize (Sum.elim a (b i))}) := by
      ext a; constructor
      · rintro ⟨haX, ha0⟩
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop, not_exists, not_and] at hnot
        refine Formula.isKInconsistentIn_iff.mp hinc (Finset.range k) (Finset.card_range k)
          ⟨a, fun i hi ↦ ?_⟩
        rw [Finset.mem_range] at hi
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact ha0
        · by_contra hneg
          exact hnot i ⟨hi_pos, hi⟩ ⟨⟨haX, ha0⟩, hneg⟩
      · intro ha
        simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at ha
        rcases ha with ⟨_, _, ha', _⟩
        exact ha'
    have hr0 := hsub 0
    rw [hcov] at hr0
    obtain ⟨i, _, hi⟩ := hr0.biUnion_finset_split ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hk⟩⟩
    rw [Formula.hasLocalTwoRankAtLeast_succ]
    exact ⟨b i, ih (hsub i),
      ih (hi.mono_set (Set.inter_subset_inter_left _ Set.inter_subset_left))⟩

/-- **Stability Implies Simplicity (Formula Level)**: every stable formula in `T` is simple in
`T`. -/
theorem IsStableFormula.isSimpleFormula {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (hstab : IsStableFormula T φ) : IsSimpleFormula T φ := by
  rw [isSimpleFormula_iff, hasTreeProperty_iff]
  rintro ⟨k, htp⟩
  obtain ⟨hk, htpw⟩ := hasTreePropertyAt_iff.mp htp
  have htwo : ∀ h : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M)
      (_ : M ⊨ T), φ.HasBinaryPhiTree M h := fun h ↦ by
    obtain ⟨M, hS, hN, hM, hr⟩ :=
      (exists_hasLocalDRankAtLeast_iff_forall_hasTreePropertyWitness hk).mpr (htpw h)
    let _ : L.Structure M := hS
    exact ⟨M, hS, hN, hM, (Formula.hasLocalTwoRankAtLeast_iff_hasBinaryPhiTreeIn.mp
      (hasLocalTwoRankAtLeast_of_hasLocalDRankAtLeast hr))⟩
  have hop : HasOrderProperty T φ := by
    rw [hasOrderProperty_iff]
    intro n
    obtain ⟨M, hS, hN, hM, hat⟩ :=
      (Theory.hasOrderProperty_iff_forall_nat.mp
        (Theory.hasOrderProperty_of_forall_hasBinaryPhiTree htwo)) n
    let _ : L.Structure M := hS
    exact ⟨M, hS, hN, hM, hasOrderPropertyAt_iff.mpr hat⟩
  exact (isStableFormula_iff.mp hstab) hop

/-- **Stability Implies Simplicity (Theory Level)**: every stable theory is simple. -/
theorem IsStableTheory.isSimpleTheory {T : L.Theory} (hstab : IsStableTheory T) :
    IsSimpleTheory T :=
  isSimpleTheory_iff.mpr fun m n φ ↦
    IsStableFormula.isSimpleFormula (isStableTheory_iff.mp hstab m n φ)

/-- **Stable Theories are NIP and Simple**: every stable theory has both NIP and simplicity. -/
theorem stableTheory_implies_nip_simple {T : L.Theory} (hstab : IsStableTheory T) :
    IsNIPTheory T ∧ IsSimpleTheory T :=
  ⟨isNIPTheory_of_isStable hstab, IsStableTheory.isSimpleTheory hstab⟩

/-- In any strongly `κ`-homogeneous model (`ℵ₀ ≤ κ`, `[Finite β]`) of `T`, bounded
`theoryLocalDRank T φ k` bounds the length of all `k`-dividing chains for `φ`. -/
theorem HasDividingChain.not_of_theoryLocalDRank_lt {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    (hHom : L.IsStronglyHomogeneous M κ) [Finite β] {φ : L.Formula (α ⊕ β)} {k h : ℕ}
    (hlt : theoryLocalDRank T φ k < (h : ℕ∞)) : ¬ HasDividingChain M φ k h := by
  intro hc
  have hk : 2 ≤ k := (hasDividingChainOver_iff.mp (hasDividingChain_iff.mp hc)).1
  have hrank : HasLocalDRankAtLeast M φ k Set.univ h := hc.hasLocalDRankAtLeast hκ hHom
  have hall : ∀ m : ℕ, ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N)
      (_ : N ⊨ T), HasTreePropertyWitness N φ k h m :=
    fun m ↦ (hrank.hasTreePropertyWitness m).transfer
  obtain ⟨N, hS, hN, hM, hNrank⟩ :=
    (exists_hasLocalDRankAtLeast_iff_forall_hasTreePropertyWitness hk).mpr hall
  let _ : L.Structure N := hS; have _ : Nonempty N := hN; have _ : N ⊨ T := hM
  exact not_lt_of_ge (coe_le_theoryLocalDRank hNrank) hlt

end LocalDRankAndStability

end PaperLib.ModelTheory.TypesNIPSimple
