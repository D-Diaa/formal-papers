module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Cayley Tree Combinatorics for the Free Group $\mathbb{F}_2$

Under standard Lean axioms, combinatorial tools on `FreeGroup Bool`:
- An explicit injective embedding `FreeGroup α →* FreeGroup Bool` for every countable `α`.
- Reduced word length `wordLen`, finiteness of balls, and the geodesic edge set `geodesicEdges`
  satisfying the 1-cocycle symmetric-difference identity.
- The boundary ray step map `stepRay` and the exact tree-ray Schur identity for spheres
  $\mathbf{1}_{|x^{-1} y| = n}$.
-/

@[expose] public section

open scoped BigOperators

namespace VonNeumannAlgebra

namespace FreeTree

/-! ### Section 0: Small `FreeGroup.IsReduced` Helpers -/

private lemma isReduced_append_iff {α : Type*} {L₁ L₂ : List (α × Bool)} :
    FreeGroup.IsReduced (L₁ ++ L₂) ↔
      FreeGroup.IsReduced L₁ ∧ FreeGroup.IsReduced L₂ ∧
        ∀ x ∈ L₁.getLast?, ∀ y ∈ L₂.head?, x.1 = y.1 → x.2 = y.2 :=
  List.isChain_append

private lemma isReduced_of_append_left {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₁ :=
  (isReduced_append_iff.mp h).1

private lemma isReduced_of_append_right {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₂ :=
  (isReduced_append_iff.mp h).2.1

private lemma isReduced_append {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hjoin : ∀ a b, L₁.getLast? = some (a, b) → L₂.head? ≠ some (a, !b)) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  refine isReduced_append_iff.mpr ⟨h₁, h₂, ?_⟩
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy rfl
  simp only [Option.mem_def] at hx hy
  have hne := hjoin a b hx
  rw [hy] at hne
  cases b <;> cases d <;> simp_all

private lemma isReduced_replicate {α : Type*} (n : ℕ) (x : α × Bool) :
    FreeGroup.IsReduced (List.replicate n x) := by
  classical
  rw [FreeGroup.isReduced_iff_reduce_eq]
  exact FreeGroup.reduce_replicate n x

private lemma reduce_append_of_isReduced {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁)
    (h₂ : FreeGroup.IsReduced L₂)
    (hjoin : ∀ a b, L₁.getLast? = some (a, b) → L₂.head? ≠ some (a, !b)) :
    FreeGroup.reduce (L₁ ++ L₂) = L₁ ++ L₂ :=
  (isReduced_append h₁ h₂ hjoin).reduce_eq

/-! ### Section 1: Embedding `FreeGroup α` into `FreeGroup Bool` -/

/-- The $n$-th free generator $a^{n+1} b a^{-(n+1)} \in \mathbb{F}_2$. -/
def freeGen (n : ℕ) : FreeGroup Bool :=
  FreeGroup.of true ^ (n + 1) * FreeGroup.of false * FreeGroup.of true ^ (-(n + 1 : ℤ))

private lemma toWord_of_neg_zpow (a : Bool) (n : ℕ) :
    (FreeGroup.of a ^ (-(n + 1 : ℤ)) : FreeGroup Bool).toWord =
      List.replicate (n + 1) (a, false) := by
  rw [FreeGroup.toWord_of_zpow]
  have h1 : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
  have h2 : decide ((0 : ℤ) ≤ -(n + 1 : ℤ)) = false := by simp; omega
  rw [h1, h2]

private lemma toWord_freeGen_pow (n : ℕ) (s : Bool) :
    (if s then freeGen n else (freeGen n)⁻¹).toWord =
      List.replicate (n + 1) (true, true) ++ (false, s) ::
        List.replicate (n + 1) (true, false) := by
  have h1 : (FreeGroup.of true ^ (n + 1) : FreeGroup Bool).toWord =
      List.replicate (n + 1) (true, true) := FreeGroup.toWord_of_pow true (n + 1)
  have h2 : (FreeGroup.of true ^ (-(n + 1 : ℤ)) : FreeGroup Bool).toWord =
      List.replicate (n + 1) (true, false) := toWord_of_neg_zpow true n
  have hred : ∀ b : Bool, FreeGroup.IsReduced
      (List.replicate (n + 1) (true, true) ++ (false, b) ::
        List.replicate (n + 1) (true, false)) := by
    intro b
    have htail : FreeGroup.IsReduced ((false, b) :: List.replicate (n + 1) (true, false)) := by
      have : (false, b) :: List.replicate (n + 1) (true, false) =
          [(false, b)] ++ List.replicate (n + 1) (true, false) := rfl
      rw [this]
      refine isReduced_append FreeGroup.IsReduced.singleton (isReduced_replicate _ _) ?_
      intro a c hac
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hac
      rcases hac with ⟨rfl, rfl⟩
      simp [List.replicate_succ]
    refine isReduced_append (isReduced_replicate _ _) htail ?_
    intro a c hac
    have hmem := (List.mem_replicate.mp (List.mem_of_getLast? hac)).2
    have ha : a = true := congrArg Prod.fst hmem
    simp [ha]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, freeGen, mul_inv_rev, zpow_neg, inv_inv]
    have hinv : (FreeGroup.of true ^ (n + 1) : FreeGroup Bool)⁻¹ =
        FreeGroup.of true ^ (-(n + 1 : ℤ)) := by rw [zpow_neg]; norm_cast
    have hpos : (FreeGroup.of true ^ (n + 1 : ℤ) : FreeGroup Bool) =
        FreeGroup.of true ^ (n + 1) := by norm_cast
    rw [hinv, hpos]
    have hmk : FreeGroup.of true ^ (n + 1) *
        ((FreeGroup.of false)⁻¹ * FreeGroup.of true ^ (-(n + 1 : ℤ))) =
        FreeGroup.mk (List.replicate (n + 1) (true, true) ++
          (false, false) :: List.replicate (n + 1) (true, false)) := by
      rw [← FreeGroup.mk_toWord (x := FreeGroup.of true ^ (n + 1)),
        ← FreeGroup.mk_toWord (x := (FreeGroup.of false)⁻¹),
        ← FreeGroup.mk_toWord (x := FreeGroup.of true ^ (-(n + 1 : ℤ))), h1, h2]
      have hf : ((FreeGroup.of false)⁻¹ : FreeGroup Bool).toWord = [(false, false)] := by
        rw [FreeGroup.toWord_inv, FreeGroup.toWord_of]; rfl
      rw [hf, FreeGroup.mul_mk, FreeGroup.mul_mk]; rfl
    rw [hmk, FreeGroup.toWord_mk, (hred false).reduce_eq]
  · simp only [↓reduceIte, freeGen]
    have hmk : FreeGroup.of true ^ (n + 1) * FreeGroup.of false *
        FreeGroup.of true ^ (-(n + 1 : ℤ)) =
        FreeGroup.mk (List.replicate (n + 1) (true, true) ++
          (false, true) :: List.replicate (n + 1) (true, false)) := by
      rw [← FreeGroup.mk_toWord (x := FreeGroup.of true ^ (n + 1)),
        ← FreeGroup.mk_toWord (x := FreeGroup.of false),
        ← FreeGroup.mk_toWord (x := FreeGroup.of true ^ (-(n + 1 : ℤ))), h1, h2,
        FreeGroup.toWord_of, FreeGroup.mul_mk, FreeGroup.mul_mk, List.append_assoc]; rfl
    rw [hmk, FreeGroup.toWord_mk, (hred true).reduce_eq]

/-- Every countable free group embeds injectively into `FreeGroup Bool`. -/
theorem exists_injective_hom_freeGroupBool (α : Type*) [Countable α] :
    ∃ ι : FreeGroup α →* FreeGroup Bool, Function.Injective ι := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  let ι : FreeGroup α →* FreeGroup Bool := FreeGroup.lift fun x ↦ freeGen (e x)
  have hword : ∀ L : List (α × Bool), FreeGroup.IsReduced L →
      ∀ x s rest, L = (x, s) :: rest →
      ∃ tail : List (Bool × Bool),
        (ι (FreeGroup.mk L)).toWord =
          List.replicate (e x + 1) (true, true) ++ (false, s) :: tail := by
    intro L
    induction L with
    | nil => intro _ _ _ _ h; cases h
    | cons hd tl ih =>
      intro hred x s rest heq
      cases heq
      cases tl with
      | nil =>
        refine ⟨List.replicate (e x + 1) (true, false), ?_⟩
        have hval : ι (FreeGroup.mk [(x, s)]) =
            if s then freeGen (e x) else (freeGen (e x))⁻¹ := by
          cases s
          · change ι ((FreeGroup.of x)⁻¹) = (freeGen (e x))⁻¹
            rw [map_inv, FreeGroup.lift_apply_of]
          · change ι (FreeGroup.of x) = freeGen (e x)
            rw [FreeGroup.lift_apply_of]
        rw [hval, toWord_freeGen_pow]
      | cons hd₂ tl₂ =>
        rcases hd₂ with ⟨y, t⟩
        have hcons := FreeGroup.isReduced_cons_cons.mp hred
        have htl_red : FreeGroup.IsReduced ((y, t) :: tl₂) := hcons.2
        have hneq : (y, t) ≠ (x, !s) := by
          intro hc
          rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
          have := hcons.1 rfl
          cases s <;> simp at this
        obtain ⟨tail', htail'⟩ := ih htl_red y t tl₂ rfl
        have hsplit : ι (FreeGroup.mk ((x, s) :: (y, t) :: tl₂)) =
            ι (FreeGroup.mk [(x, s)]) * ι (FreeGroup.mk ((y, t) :: tl₂)) := by
          rw [← map_mul]; rfl
        have hfirst : (ι (FreeGroup.mk [(x, s)])).toWord =
            List.replicate (e x + 1) (true, true) ++ (false, s) ::
              List.replicate (e x + 1) (true, false) := by
          have hval : ι (FreeGroup.mk [(x, s)]) =
              if s then freeGen (e x) else (freeGen (e x))⁻¹ := by
            cases s
            · change ι ((FreeGroup.of x)⁻¹) = (freeGen (e x))⁻¹
              rw [map_inv, FreeGroup.lift_apply_of]
            · change ι (FreeGroup.of x) = freeGen (e x)
              rw [FreeGroup.lift_apply_of]
          rw [hval, toWord_freeGen_pow]
        let A := FreeGroup.of true ^ (e x + 1) * FreeGroup.mk [(false, s)]
        let M := FreeGroup.of true ^ ((e y : ℤ) - (e x : ℤ))
        let B := FreeGroup.mk ((false, t) :: tail')
        have hA_word : A.toWord = List.replicate (e x + 1) (true, true) ++ [(false, s)] := by
          rw [FreeGroup.toWord_mul, FreeGroup.toWord_of_pow,
            show (FreeGroup.mk [(false, s)]).toWord = [(false, s)] from rfl]
          exact reduce_append_of_isReduced (isReduced_replicate _ _) FreeGroup.IsReduced.singleton
            fun a b hab ↦ by
              have hmem := (List.mem_replicate.mp (List.mem_of_getLast? hab)).2
              have ha : a = true := congrArg Prod.fst hmem
              simp [ha]
        have hA_red :
            FreeGroup.IsReduced (List.replicate (e x + 1) (true, true) ++ [(false, s)]) := by
          rw [← hA_word]; exact FreeGroup.isReduced_toWord
        have hB_red : FreeGroup.IsReduced ((false, t) :: tail') :=
          isReduced_of_append_right (by rw [← htail']; exact FreeGroup.isReduced_toWord)
        have hprod : ι (FreeGroup.mk ((x, s) :: (y, t) :: tl₂)) = A * M * B := by
          rw [hsplit]
          have h1 : ι (FreeGroup.mk [(x, s)]) = A * FreeGroup.of true ^ (-(e x + 1 : ℤ)) := by
            rw [← FreeGroup.mk_toWord (x := ι (FreeGroup.mk [(x, s)])), hfirst]
            have : FreeGroup.mk (List.replicate (e x + 1) (true, true) ++
                (false, s) :: List.replicate (e x + 1) (true, false)) =
                FreeGroup.mk (List.replicate (e x + 1) (true, true) ++ [(false, s)]) *
                FreeGroup.mk (List.replicate (e x + 1) (true, false)) := by
              rw [FreeGroup.mul_mk]; simp
            rw [this, ← hA_word, FreeGroup.mk_toWord, ← toWord_of_neg_zpow true (e x),
              FreeGroup.mk_toWord]
          have h2 : ι (FreeGroup.mk ((y, t) :: tl₂)) =
              FreeGroup.of true ^ ((e y + 1 : ℤ)) * B := by
            rw [← FreeGroup.mk_toWord (x := ι (FreeGroup.mk ((y, t) :: tl₂))), htail']
            have hpow : (FreeGroup.of true ^ ((e y + 1 : ℤ)) : FreeGroup Bool).toWord =
                List.replicate (e y + 1) (true, true) := by
              have : (FreeGroup.of true ^ ((e y + 1 : ℤ)) : FreeGroup Bool) =
                  FreeGroup.of true ^ (e y + 1) := by norm_cast
              rw [this, FreeGroup.toWord_of_pow]
            rw [← hpow, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
          rw [h1, h2]
          have hexp : (FreeGroup.of true ^ (-(e x + 1 : ℤ)) : FreeGroup Bool) *
              FreeGroup.of true ^ ((e y + 1 : ℤ)) = M := by
            rw [← zpow_add]; congr 1; omega
          calc A * FreeGroup.of true ^ (-(e x + 1 : ℤ)) *
                (FreeGroup.of true ^ (e y + 1 : ℤ) * B)
              = A * (FreeGroup.of true ^ (-(e x + 1 : ℤ)) *
                  FreeGroup.of true ^ (e y + 1 : ℤ)) * B := by group
            _ = A * M * B := by rw [hexp]
        rw [hprod]
        by_cases hxy : e y = e x
        · have hx_eq : x = y := he hxy.symm
          have hst : s = t := by cases s <;> cases t <;> simp_all
          have hM1 : M = 1 := by simp [M, hxy]
          rw [hM1, mul_one, FreeGroup.toWord_mul, hA_word, FreeGroup.toWord_mk, hB_red.reduce_eq]
          have hred_all := reduce_append_of_isReduced hA_red hB_red (by
            intro a b hab
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hab
            rcases hab with ⟨rfl, rfl⟩
            simp [hst])
          rw [hred_all, List.append_assoc]
          exact ⟨(false, t) :: tail', rfl⟩
        · have hM_ne : (e y : ℤ) - (e x : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
          have hM_word : M.toWord = List.replicate ((e y : ℤ) - (e x : ℤ)).natAbs
              (true, decide (0 ≤ (e y : ℤ) - (e x : ℤ))) := FreeGroup.toWord_of_zpow _ _
          have hM_nonempty : M.toWord ≠ [] := by
            rw [hM_word]; simp [Int.natAbs_eq_zero, hM_ne]
          have hM_fst : ∀ p ∈ M.toWord, p.1 = true := by
            intro p hp; rw [hM_word] at hp; exact congrArg Prod.fst (List.mem_replicate.mp hp).2
          have hMB : (M * B).toWord = M.toWord ++ (false, t) :: tail' := by
            rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, hB_red.reduce_eq]
            exact reduce_append_of_isReduced FreeGroup.isReduced_toWord hB_red (by
              intro a b hab
              have ha := hM_fst (a, b) (List.mem_of_getLast? hab)
              simp at ha; simp [ha])
          rw [mul_assoc, FreeGroup.toWord_mul, hA_word, hMB]
          have hMB_red : FreeGroup.IsReduced (M.toWord ++ (false, t) :: tail') := by
            rw [← hMB]; exact FreeGroup.isReduced_toWord
          have hred_all := reduce_append_of_isReduced hA_red hMB_red (by
            intro a b hab
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hab
            rcases hab with ⟨rfl, rfl⟩
            cases hmw : M.toWord with
            | nil => exact (hM_nonempty hmw).elim
            | cons z zs =>
              rcases z with ⟨za, zb⟩
              have hz : za = true := hM_fst (za, zb) (by rw [hmw]; exact List.mem_cons_self)
              simp [hz])
          rw [hred_all, List.append_assoc]
          exact ⟨M.toWord ++ (false, t) :: tail', rfl⟩
  refine ⟨ι, (injective_iff_map_eq_one ι).mpr fun g hg ↦ ?_⟩
  cases h : g.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp h
  | cons hd tl =>
    rcases hd with ⟨x, s⟩
    have hg_eq : g = FreeGroup.mk ((x, s) :: tl) := by rw [← h, FreeGroup.mk_toWord]
    have hred : FreeGroup.IsReduced ((x, s) :: tl) := by
      rw [← h]; exact FreeGroup.isReduced_toWord
    obtain ⟨tail, htail⟩ := hword ((x, s) :: tl) hred x s tl rfl
    rw [← hg_eq, hg, FreeGroup.toWord_one] at htail
    have hlen := congrArg List.length htail
    simp at hlen

/-! ### Section 2: Word Length and Geodesic Edge Cocycle on `FreeGroup Bool` -/

/-- Reduced word length on `FreeGroup Bool`. -/
def wordLen (g : FreeGroup Bool) : ℕ := g.toWord.length

theorem wordLen_def (g : FreeGroup Bool) : wordLen g = g.toWord.length := rfl

@[simp] theorem wordLen_one : wordLen 1 = 0 := by simp [wordLen]

theorem wordLen_eq_zero_iff {g : FreeGroup Bool} : wordLen g = 0 ↔ g = 1 := by
  simp [wordLen, FreeGroup.toWord_eq_nil_iff]

@[simp] theorem wordLen_inv (g : FreeGroup Bool) : wordLen g⁻¹ = wordLen g := by
  simp [wordLen, FreeGroup.toWord_inv, FreeGroup.invRev]

theorem wordLen_mul_le (g h : FreeGroup Bool) : wordLen (g * h) ≤ wordLen g + wordLen h :=
  FreeGroup.norm_mul_le g h

theorem wordLen_mul_letter (g : FreeGroup Bool) (l : Bool × Bool) :
    wordLen (g * FreeGroup.mk [l]) =
      if g.toWord.getLast? = some (l.1, !l.2) then wordLen g - 1 else wordLen g + 1 := by
  rcases l with ⟨a, b⟩
  simp only [wordLen, FreeGroup.toWord_mul_mk_eq]
  split_ifs <;> simp

/-- Balls of bounded word length in `FreeGroup Bool` are finite. -/
theorem finite_wordLen_le (N : ℕ) : {g : FreeGroup Bool | wordLen g ≤ N}.Finite := by
  let S : Set (List (Bool × Bool)) := {L | L.length ≤ N}
  have hS : S.Finite := by
    have hsub : S ⊆ ⋃ k ∈ Finset.range (N + 1),
        ((Finset.univ.image fun f : Fin k → Bool × Bool ↦ List.ofFn f : Finset _) :
          Set (List (Bool × Bool))) := by
      intro L hL
      refine Set.mem_iUnion₂.mpr ⟨L.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hL), ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i ↦ L.get i, Finset.mem_univ _,
        List.ofFn_get L⟩)
    exact ((Finset.finite_toSet _).biUnion fun _ _ ↦ Finset.finite_toSet _).subset hsub
  exact hS.preimage FreeGroup.toWord_injective.injOn

/-- Edges traversed starting from `x` along a list of generator letters `L`. -/
def pathEdges : FreeGroup Bool → List (Bool × Bool) → Finset (Sym2 (FreeGroup Bool))
  | _, [] => ∅
  | x, l :: L => insert s(x, x * FreeGroup.mk [l]) (pathEdges (x * FreeGroup.mk [l]) L)

/-- The finite set of undirected Cayley tree edges on the geodesic from `1` to `g`. -/
def geodesicEdges (g : FreeGroup Bool) : Finset (Sym2 (FreeGroup Bool)) :=
  pathEdges 1 g.toWord

@[simp] theorem geodesicEdges_one : geodesicEdges 1 = ∅ := by
  simp [geodesicEdges, pathEdges]

private lemma pathEdges_map (g x : FreeGroup Bool) (L : List (Bool × Bool)) :
    (pathEdges x L).map ⟨Sym2.map (g * ·), Sym2.map.injective (mul_right_injective g)⟩ =
      pathEdges (g * x) L := by
  induction L generalizing x with
  | nil => simp [pathEdges]
  | cons l L ih =>
    simp only [pathEdges, Finset.map_insert, Function.Embedding.coeFn_mk, Sym2.map_mk,
      mul_assoc, ih]

private lemma pathEdges_append (x : FreeGroup Bool) (L₁ L₂ : List (Bool × Bool)) :
    pathEdges x (L₁ ++ L₂) = pathEdges x L₁ ∪ pathEdges (x * FreeGroup.mk L₁) L₂ := by
  induction L₁ generalizing x with
  | nil =>
    change pathEdges x L₂ = ∅ ∪ pathEdges (x * 1) L₂
    simp
  | cons l L₁ ih =>
    simp only [List.cons_append, pathEdges, ih, Finset.insert_union]
    congr 2; rw [mul_assoc]; rfl

private lemma toWord_mul_letter_of_isReduced {x : FreeGroup Bool} {l : Bool × Bool}
    {L : List (Bool × Bool)} (hred : FreeGroup.IsReduced (x.toWord ++ l :: L)) :
    (x * FreeGroup.mk [l]).toWord = x.toWord ++ [l] := by
  rcases l with ⟨a, b⟩
  rw [FreeGroup.toWord_mul_mk_eq]
  have hjoin := (isReduced_append_iff.mp hred).2.2
  split_ifs with hlast
  · exfalso
    have hcontra := hjoin (a, !b) (Option.mem_def.mpr hlast) (a, b) (by simp) rfl
    cases b <;> simp at hcontra
  · simp

private lemma mem_pathEdges_wordLen_le {x : FreeGroup Bool} {L : List (Bool × Bool)}
    (hred : FreeGroup.IsReduced (x.toWord ++ L)) {e : Sym2 (FreeGroup Bool)}
    (he : e ∈ pathEdges x L) :
    ∃ u v, e = s(u, v) ∧ wordLen u < wordLen v ∧
      wordLen x < wordLen v ∧ wordLen v ≤ wordLen x + L.length := by
  induction L generalizing x with
  | nil => simp [pathEdges] at he
  | cons l L ih =>
    have hstep_w : (x * FreeGroup.mk [l]).toWord = x.toWord ++ [l] :=
      toWord_mul_letter_of_isReduced hred
    have hwl : wordLen (x * FreeGroup.mk [l]) = wordLen x + 1 := by
      simp [wordLen, hstep_w]
    rw [pathEdges, Finset.mem_insert] at he
    rcases he with rfl | he'
    · exact ⟨x, x * FreeGroup.mk [l], rfl, by omega, by omega, by simp [hwl]⟩
    · have hred' : FreeGroup.IsReduced ((x * FreeGroup.mk [l]).toWord ++ L) := by
        rw [hstep_w, List.append_assoc]; simpa using hred
      obtain ⟨u, v, huv, hlt, hgt, hle⟩ := ih hred' he'
      exact ⟨u, v, huv, hlt, by omega, by simp; omega⟩

theorem card_geodesicEdges (g : FreeGroup Bool) : (geodesicEdges g).card = wordLen g := by
  have haux : ∀ (x : FreeGroup Bool) (L : List (Bool × Bool)),
      FreeGroup.IsReduced (x.toWord ++ L) → (pathEdges x L).card = L.length := by
    intro x L
    induction L generalizing x with
    | nil => intro _; simp [pathEdges]
    | cons l L ih =>
      intro hred
      have hstep_w := toWord_mul_letter_of_isReduced hred
      have hwl : wordLen (x * FreeGroup.mk [l]) = wordLen x + 1 := by simp [wordLen, hstep_w]
      have hred' : FreeGroup.IsReduced ((x * FreeGroup.mk [l]).toWord ++ L) := by
        rw [hstep_w, List.append_assoc]; simpa using hred
      have hnotmem : s(x, x * FreeGroup.mk [l]) ∉ pathEdges (x * FreeGroup.mk [l]) L := by
        intro hmem
        obtain ⟨u, v, heq, hlt, hgt, _⟩ := mem_pathEdges_wordLen_le hred' hmem
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [pathEdges, Finset.card_insert_of_notMem hnotmem, ih _ hred']; simp
  exact haux 1 g.toWord (by simpa using FreeGroup.isReduced_toWord)

private lemma geodesicEdges_mul_letter (g : FreeGroup Bool) (l : Bool × Bool) :
    geodesicEdges (g * FreeGroup.mk [l]) =
      symmDiff (geodesicEdges g) {s(g, g * FreeGroup.mk [l])} := by
  rcases l with ⟨a, b⟩
  have hmul := FreeGroup.toWord_mul_mk_eq a b g
  split_ifs at hmul with hlast
  · cases hrev : g.toWord.reverse with
    | nil =>
      have : g.toWord = [] := List.reverse_eq_nil_iff.mp hrev
      rw [this] at hlast; simp at hlast
    | cons r rs =>
      have hg : g.toWord = rs.reverse ++ [r] := by
        have := congrArg List.reverse hrev; simpa using this
      have hr : r = (a, !b) := by
        rw [hg, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlast
        exact hlast
      have hdrop : g.toWord.dropLast = rs.reverse := by rw [hg]; simp
      have hgl : g * FreeGroup.mk [(a, b)] = FreeGroup.mk rs.reverse := by
        rw [← FreeGroup.toWord_inj, hmul, hdrop, FreeGroup.toWord_mk]
        have h1 : FreeGroup.IsReduced rs.reverse := by
          rw [← hdrop, ← hmul]; exact FreeGroup.isReduced_toWord
        exact h1.reduce_eq.symm
      have hge_g : geodesicEdges g =
          insert s(g * FreeGroup.mk [(a, b)], g) (geodesicEdges (g * FreeGroup.mk [(a, b)])) := by
        rw [geodesicEdges, hg, pathEdges_append, one_mul, ← hgl, pathEdges, pathEdges,
          Finset.union_comm, Finset.insert_union, Finset.empty_union]
        have hback : g * FreeGroup.mk [(a, b)] * FreeGroup.mk [r] = g := by
          rw [mul_assoc, FreeGroup.mul_mk, hr, List.singleton_append]
          have : FreeGroup.mk [(a, b), (a, !b)] = 1 := by
            rw [← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mk]
            simp [FreeGroup.reduce]
          rw [this, mul_one]
        rw [hback, geodesicEdges, hmul, hdrop]
      have hnotmem : s(g, g * FreeGroup.mk [(a, b)]) ∉
          geodesicEdges (g * FreeGroup.mk [(a, b)]) := by
        intro hmem
        have hred' : FreeGroup.IsReduced
            ((1 : FreeGroup Bool).toWord ++ (g * FreeGroup.mk [(a, b)]).toWord) := by
          simpa using FreeGroup.isReduced_toWord
        obtain ⟨u, v, heq, hlt, _, hle⟩ := mem_pathEdges_wordLen_le hred' hmem
        have hlen_lt : wordLen (g * FreeGroup.mk [(a, b)]) < wordLen g := by
          rw [wordLen_mul_letter]
          simp only [hlast, ↓reduceIte]
          have : 0 < wordLen g := by rw [wordLen, hg]; simp
          omega
        have hle' : wordLen v ≤ wordLen (g * FreeGroup.mk [(a, b)]) := by
          simpa [wordLen] using hle
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [hge_g, Sym2.eq_swap (a := g * FreeGroup.mk [(a, b)]) (b := g)]
      ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases he : e = s(g, g * FreeGroup.mk [(a, b)])
      · subst he; simp [hnotmem]
      · simp [he]
  · have hnotmem : s(g, g * FreeGroup.mk [(a, b)]) ∉ geodesicEdges g := by
      intro hmem
      have hred_g : FreeGroup.IsReduced ((1 : FreeGroup Bool).toWord ++ g.toWord) := by
        simpa using FreeGroup.isReduced_toWord
      obtain ⟨u, v, heq, hlt, _, hle⟩ := mem_pathEdges_wordLen_le hred_g hmem
      have hlen_gt : wordLen (g * FreeGroup.mk [(a, b)]) = wordLen g + 1 := by
        rw [wordLen_mul_letter]; simp [hlast]
      have hle' : wordLen v ≤ wordLen g := by simpa [wordLen] using hle
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hge_gl : geodesicEdges (g * FreeGroup.mk [(a, b)]) =
        insert s(g, g * FreeGroup.mk [(a, b)]) (geodesicEdges g) := by
      rw [geodesicEdges, hmul, List.concat_eq_append, pathEdges_append, one_mul,
        FreeGroup.mk_toWord, pathEdges, pathEdges, Finset.union_comm, Finset.insert_union,
        Finset.empty_union]
      rfl
    rw [hge_gl]
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases he : e = s(g, g * FreeGroup.mk [(a, b)])
    · subst he; simp [hnotmem]
    · simp [he]

/-- **Cayley tree 1-cocycle identity:** $S(g h) = S(g) \triangle (g \cdot S(h))$. -/
theorem geodesicEdges_mul (g h : FreeGroup Bool) :
    geodesicEdges (g * h) =
      symmDiff (geodesicEdges g)
        ((geodesicEdges h).map
          ⟨Sym2.map (g * ·), Sym2.map.injective (mul_right_injective g)⟩) := by
  have haux : ∀ L : List (Bool × Bool), FreeGroup.IsReduced L →
      geodesicEdges (g * FreeGroup.mk L) =
        symmDiff (geodesicEdges g) (pathEdges g L) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      change geodesicEdges (g * 1) = symmDiff (geodesicEdges g) ∅
      rw [mul_one]; ext e; simp [Finset.mem_symmDiff]
    | append_singleton L l ih =>
      intro hred
      have hL : FreeGroup.IsReduced L := isReduced_of_append_left hred
      have hmul : g * FreeGroup.mk (L ++ [l]) = (g * FreeGroup.mk L) * FreeGroup.mk [l] := by
        rw [mul_assoc]; rfl
      rw [hmul, geodesicEdges_mul_letter, ih hL, pathEdges_append, pathEdges, pathEdges,
        Finset.union_comm, Finset.insert_union, Finset.empty_union]
      have hnotmem : s(g * FreeGroup.mk L, g * FreeGroup.mk L * FreeGroup.mk [l]) ∉
          pathEdges g L := by
        intro hmem
        have hmem' : s(g * FreeGroup.mk L, g * FreeGroup.mk L * FreeGroup.mk [l]) ∈
            (pathEdges 1 L).map
              ⟨Sym2.map (g * ·), Sym2.map.injective (mul_right_injective g)⟩ := by
          rw [pathEdges_map, mul_one]; exact hmem
        rw [Finset.mem_map] at hmem'
        obtain ⟨e, he, heq⟩ := hmem'
        have hred' : FreeGroup.IsReduced ((1 : FreeGroup Bool).toWord ++ L) := by simpa using hL
        obtain ⟨u, v, rfl, hlt, _, hle⟩ := mem_pathEdges_wordLen_le hred' he
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hu_le : wordLen u ≤ L.length := by simp at hle; omega
        have hv_le : wordLen v ≤ L.length := by simp at hle; omega
        have hstep_len : wordLen (FreeGroup.mk L * FreeGroup.mk [l]) = L.length + 1 := by
          have : FreeGroup.mk L * FreeGroup.mk [l] = FreeGroup.mk (L ++ [l]) := rfl
          rw [this, wordLen, FreeGroup.toWord_mk, hred.reduce_eq]; simp
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv_eq : v = FreeGroup.mk L * FreeGroup.mk [l] := by
            rw [mul_assoc] at h2; exact mul_left_cancel h2
          rw [hv_eq, hstep_len] at hv_le; omega
        · have hu_eq : u = FreeGroup.mk L * FreeGroup.mk [l] := by
            rw [mul_assoc] at h1; exact mul_left_cancel h1
          rw [hu_eq, hstep_len] at hu_le; omega
      have hsym : symmDiff (pathEdges g L)
            {s(g * FreeGroup.mk L, g * FreeGroup.mk L * FreeGroup.mk [l])} =
          insert s(g * FreeGroup.mk L, g * FreeGroup.mk L * FreeGroup.mk [l]) (pathEdges g L) := by
        ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases he : e = s(g * FreeGroup.mk L, g * FreeGroup.mk L * FreeGroup.mk [l])
        · subst he; simp [hnotmem]
        · simp [he]
      rw [← hsym, symmDiff_assoc]
  have h1 := haux h.toWord FreeGroup.isReduced_toWord
  rw [FreeGroup.mk_toWord] at h1
  rw [h1]
  congr 1
  rw [geodesicEdges, pathEdges_map, mul_one]

/-! ### Section 3: Boundary Ray Step Map and Exact Sphere Schur Identity -/

/-- Whether a reduced word in `FreeGroup Bool` lies on the positive ray $\{a^m : m \ge 0\}$. -/
def isOnRay (x : FreeGroup Bool) : Bool :=
  x.toWord.all (· == (true, true))

/-- Step one edge from `x` toward the boundary point $a^\infty$ in the Cayley tree. -/
def stepRay (x : FreeGroup Bool) : FreeGroup Bool :=
  if isOnRay x then x * FreeGroup.of true else FreeGroup.mk x.toWord.dropLast

/-- The $k$-th step along the geodesic ray from `x` to $a^\infty$. -/
def rayIter (k : ℕ) (x : FreeGroup Bool) : FreeGroup Bool :=
  stepRay^[k] x

/-- Split a word into its maximal leading run of `(true, true)` and the remaining suffix. -/
private def raySplit (L : List (Bool × Bool)) : ℕ × List (Bool × Bool) :=
  match L with
  | (true, true) :: rest =>
    let p := raySplit rest
    (p.1 + 1, p.2)
  | _ => (0, L)

private lemma raySplit_spec (L : List (Bool × Bool)) :
    L = List.replicate (raySplit L).1 (true, true) ++ (raySplit L).2 ∧
      (raySplit L).2.head? ≠ some (true, true) := by
  induction L with
  | nil => simp [raySplit]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    cases a <;> cases b
    · simp [raySplit]
    · simp [raySplit]
    · simp [raySplit]
    · exact ⟨by simpa [raySplit, List.replicate_succ] using congrArg ((true, true) :: ·) ih.1,
        by simpa [raySplit] using ih.2⟩

private lemma raySplit_unique {m : ℕ} {s : List (Bool × Bool)}
    (hs : s.head? ≠ some (true, true)) :
    raySplit (List.replicate m (true, true) ++ s) = (m, s) := by
  induction m with
  | zero =>
    cases s with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨a, b⟩
      cases a <;> cases b <;> simp [raySplit] at hs ⊢
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, raySplit, ih]

private lemma raySplit_replicate (m : ℕ) :
    raySplit (List.replicate m (true, true)) = (m, []) := by
  simpa using raySplit_unique (m := m) (s := []) (by simp)

private lemma take_head_ne_tt {s : List (Bool × Bool)} {k : ℕ}
    (hs : s.head? ≠ some (true, true)) :
    (s.take k).head? ≠ some (true, true) := by
  cases k with
  | zero => simp
  | succ m =>
    cases s with
    | nil => simp
    | cons hd tl => simpa using hs

private lemma toWord_stepRay (x : FreeGroup Bool) :
    (stepRay x).toWord =
      if (raySplit x.toWord).2 = [] then
        List.replicate ((raySplit x.toWord).1 + 1) (true, true)
      else
        List.replicate (raySplit x.toWord).1 (true, true) ++ (raySplit x.toWord).2.dropLast := by
  have hsp := raySplit_spec x.toWord
  have hray : isOnRay x = decide ((raySplit x.toWord).2 = []) := by
    rw [isOnRay]
    conv_lhs => rw [hsp.1]
    rw [List.all_append, List.all_replicate]
    cases hs : (raySplit x.toWord).2 with
    | nil => simp
    | cons hd tl =>
      have hne : hd ≠ (true, true) := by
        have := hsp.2; rw [hs] at this; simpa using this
      simp [hne]
  rw [stepRay, hray]
  by_cases hs : (raySplit x.toWord).2 = []
  · simp only [hs, decide_true, ↓reduceIte]
    set m := (raySplit x.toWord).1
    have hxw : x.toWord = List.replicate m (true, true) := by
      have h1 := hsp.1; rw [hs, List.append_nil] at h1; exact h1
    have hx : x = FreeGroup.of true ^ m := by
      rw [← FreeGroup.toWord_inj, hxw, FreeGroup.toWord_of_pow]
    rw [hx, ← pow_succ, FreeGroup.toWord_of_pow]
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdrop : x.toWord.dropLast =
        List.replicate (raySplit x.toWord).1 (true, true) ++ (raySplit x.toWord).2.dropLast := by
      conv_lhs => rw [hsp.1]
      exact List.dropLast_append_of_ne_nil hs
    have hred_drop : FreeGroup.IsReduced x.toWord.dropLast := by
      have hne : x.toWord ≠ [] := by
        intro h0; rw [h0] at hs; simp [raySplit] at hs
      have hsplit : x.toWord = x.toWord.dropLast ++ [x.toWord.getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      exact isReduced_of_append_left (by rw [← hsplit]; exact FreeGroup.isReduced_toWord)
    rw [FreeGroup.toWord_mk, hred_drop.reduce_eq, hdrop]

private lemma toWord_rayIter (k : ℕ) (x : FreeGroup Bool) :
    (rayIter k x).toWord =
      if k ≤ (raySplit x.toWord).2.length then
        List.replicate (raySplit x.toWord).1 (true, true) ++
          (raySplit x.toWord).2.take ((raySplit x.toWord).2.length - k)
      else
        List.replicate ((raySplit x.toWord).1 + (k - (raySplit x.toWord).2.length))
          (true, true) := by
  induction k with
  | zero =>
    simp only [rayIter, Function.iterate_zero, id_eq, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      List.take_length]
    exact (raySplit_spec x.toWord).1
  | succ k ih =>
    rw [rayIter, Function.iterate_succ_apply', ← rayIter, toWord_stepRay]
    have hsp_x := raySplit_spec x.toWord
    by_cases hk : k < (raySplit x.toWord).2.length
    · have hk_le : k ≤ (raySplit x.toWord).2.length := hk.le
      have hk1_le : k + 1 ≤ (raySplit x.toWord).2.length := hk
      simp only [hk_le, ↓reduceIte] at ih
      have htake_ne : (raySplit x.toWord).2.take ((raySplit x.toWord).2.length - k) ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at hlen
        omega
      have hrs : raySplit (rayIter k x).toWord =
          ((raySplit x.toWord).1,
            (raySplit x.toWord).2.take ((raySplit x.toWord).2.length - k)) := by
        rw [ih]; exact raySplit_unique (take_head_ne_tt hsp_x.2)
      simp only [hrs, htake_ne, hk1_le, ↓reduceIte]
      congr 1
      rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (Nat.sub_le _ _),
        List.take_take, Nat.min_eq_left (by omega)]
      congr 1
    · by_cases heq : k = (raySplit x.toWord).2.length
      · simp only [heq, le_refl, ↓reduceIte, Nat.sub_self, List.take_zero, List.append_nil] at ih
        have hrs : raySplit (rayIter k x).toWord = ((raySplit x.toWord).1, []) := by
          rw [heq, ih]; exact raySplit_replicate _
        have hnot : ¬ k + 1 ≤ (raySplit x.toWord).2.length := by omega
        simp only [hrs, ↓reduceIte, hnot]
        congr 1; omega
      · have hnot1 : ¬ k ≤ (raySplit x.toWord).2.length := by omega
        have hnot2 : ¬ k + 1 ≤ (raySplit x.toWord).2.length := by omega
        simp only [hnot1, ↓reduceIte] at ih
        have hrs : raySplit (rayIter k x).toWord =
            ((raySplit x.toWord).1 + (k - (raySplit x.toWord).2.length), []) := by
          rw [ih]; exact raySplit_replicate _
        simp only [hrs, ↓reduceIte, hnot2]
        congr 1; omega

/-- Longest common prefix of two lists. -/
private def lcp : List (Bool × Bool) → List (Bool × Bool) → List (Bool × Bool)
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []
  | _, _ => []

private lemma lcp_spec (L₁ L₂ : List (Bool × Bool)) :
    ∃ u v, L₁ = lcp L₁ L₂ ++ u ∧ L₂ = lcp L₁ L₂ ++ v ∧
      (u = [] ∨ v = [] ∨ u.head? ≠ v.head?) := by
  induction L₁ generalizing L₂ with
  | nil => exact ⟨[], L₂, by simp [lcp], by simp [lcp], Or.inl rfl⟩
  | cons a as ih =>
    cases L₂ with
    | nil => exact ⟨a :: as, [], by simp [lcp], by simp [lcp], Or.inr (Or.inl rfl)⟩
    | cons b bs =>
      simp only [lcp]
      split_ifs with hab
      · subst hab
        obtain ⟨u, v, h1, h2, h3⟩ := ih bs
        exact ⟨u, v, by simpa using h1, by simpa using h2, h3⟩
      · exact ⟨a :: as, b :: bs, rfl, rfl, Or.inr (Or.inr (by simp [hab]))⟩

private lemma wordLen_inv_mul_eq_lcp (x y : FreeGroup Bool) :
    wordLen (x⁻¹ * y) =
      (x.toWord.length - (lcp x.toWord y.toWord).length) +
        (y.toWord.length - (lcp x.toWord y.toWord).length) := by
  set p := lcp x.toWord y.toWord
  obtain ⟨u, v, hx, hy, huv⟩ := lcp_spec x.toWord y.toWord
  have h1 : x = FreeGroup.mk p * FreeGroup.mk u := by
    rw [← FreeGroup.mk_toWord (x := x), hx, FreeGroup.mul_mk]
  have h2 : y = FreeGroup.mk p * FreeGroup.mk v := by
    rw [← FreeGroup.mk_toWord (x := y), hy, FreeGroup.mul_mk]
  have hinv_mul : x⁻¹ * y = (FreeGroup.mk u)⁻¹ * FreeGroup.mk v := by
    rw [h1, h2]; group
  have hu_red : FreeGroup.IsReduced u :=
    isReduced_of_append_right (by rw [← hx]; exact FreeGroup.isReduced_toWord)
  have hv_red : FreeGroup.IsReduced v :=
    isReduced_of_append_right (by rw [← hy]; exact FreeGroup.isReduced_toWord)
  have hu_inv : ((FreeGroup.mk u)⁻¹).toWord = FreeGroup.invRev u := by
    rw [FreeGroup.toWord_inv, FreeGroup.toWord_mk, hu_red.reduce_eq]
  have hjoin : ∀ a b, (FreeGroup.invRev u).getLast? = some (a, b) →
      v.head? ≠ some (a, !b) := by
    intro a b hab
    cases u with
    | nil => simp [FreeGroup.invRev] at hab
    | cons u0 us =>
      rcases u0 with ⟨u0a, u0b⟩
      simp only [FreeGroup.invRev, List.map_cons, List.reverse_cons,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      simp only [Bool.not_not]
      rcases huv with h0 | h0 | hne
      · simp at h0
      · simp [h0]
      · simpa using hne.symm
  have hword : (x⁻¹ * y).toWord = FreeGroup.invRev u ++ v := by
    rw [hinv_mul, FreeGroup.toWord_mul, hu_inv, FreeGroup.toWord_mk, hv_red.reduce_eq]
    exact reduce_append_of_isReduced (by rw [← hu_inv]; exact FreeGroup.isReduced_toWord)
      hv_red hjoin
  have hlen_x : x.toWord.length = p.length + u.length := by
    rw [hx, List.length_append]
  have hlen_y : y.toWord.length = p.length + v.length := by
    rw [hy, List.length_append]
  rw [wordLen, hword, List.length_append, FreeGroup.invRev, List.length_reverse, List.length_map]
  omega

/-- **Tree-ray meeting characterization:** for any $x, y \in \mathbb{F}_2$, there exist
$a, b \in \mathbb{N}$ with $a + b = |x^{-1} y|$ such that the rays from $x$ and $y$ to $a^\infty$
meet precisely at $(a + j, b + j)$ for $j \ge 0$. -/
theorem exists_rayIter_meet (x y : FreeGroup Bool) :
    ∃ a b : ℕ, a + b = wordLen (x⁻¹ * y) ∧
      ∀ k l : ℕ, rayIter k x = rayIter l y ↔ ∃ j : ℕ, k = a + j ∧ l = b + j := by
  obtain ⟨u, v, hx, hy, huv⟩ := lcp_spec x.toWord y.toWord
  have hdist : wordLen (x⁻¹ * y) = u.length + v.length := by
    rw [wordLen_inv_mul_eq_lcp]
    have h1 : x.toWord.length = (lcp x.toWord y.toWord).length + u.length := by
      conv_lhs => rw [hx]
      rw [List.length_append]
    have h2 : y.toWord.length = (lcp x.toWord y.toWord).length + v.length := by
      conv_lhs => rw [hy]
      rw [List.length_append]
    omega
  have hsp_p := raySplit_spec (lcp x.toWord y.toWord)
  by_cases hp : (raySplit (lcp x.toWord y.toWord)).2 = []
  · -- Case 1: lcp x.toWord y.toWord is all (true, true)
    have hp_eq : lcp x.toWord y.toWord =
        List.replicate (raySplit (lcp x.toWord y.toWord)).1 (true, true) := by
      have h1 := hsp_p.1; rw [hp, List.append_nil] at h1; exact h1
    set m := (raySplit (lcp x.toWord y.toWord)).1
    have hsp_u := raySplit_spec u
    have hsp_v := raySplit_spec v
    have hrx : raySplit x.toWord = (m + (raySplit u).1, (raySplit u).2) := by
      have : x.toWord = List.replicate (m + (raySplit u).1) (true, true) ++ (raySplit u).2 := by
        conv_lhs => rw [hx, hp_eq, hsp_u.1]
        rw [← List.append_assoc, ← List.replicate_add]
      rw [this]; exact raySplit_unique hsp_u.2
    have hry : raySplit y.toWord = (m + (raySplit v).1, (raySplit v).2) := by
      have : y.toWord = List.replicate (m + (raySplit v).1) (true, true) ++ (raySplit v).2 := by
        conv_lhs => rw [hy, hp_eq, hsp_v.1]
        rw [← List.append_assoc, ← List.replicate_add]
      rw [this]; exact raySplit_unique hsp_v.2
    have hzero : (raySplit u).1 = 0 ∨ (raySplit v).1 = 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hu0, hv0⟩
      have hu_hd : u.head? = some (true, true) := by
        rw [hsp_u.1]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hu0
        rw [hk, List.replicate_succ, List.cons_append, List.head?_cons]
      have hv_hd : v.head? = some (true, true) := by
        rw [hsp_v.1]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv0
        rw [hk, List.replicate_succ, List.cons_append, List.head?_cons]
      rcases huv with h0 | h0 | hne
      · rw [h0] at hu_hd; simp at hu_hd
      · rw [h0] at hv_hd; simp at hv_hd
      · exact hne (hu_hd.trans hv_hd.symm)
    have hlen_u : u.length = (raySplit u).1 + (raySplit u).2.length := by
      have := congrArg List.length hsp_u.1; simpa using this
    have hlen_v : v.length = (raySplit v).1 + (raySplit v).2.length := by
      have := congrArg List.length hsp_v.1; simpa using this
    refine ⟨(raySplit u).2.length + (raySplit v).1, (raySplit v).2.length + (raySplit u).1,
      by omega, fun k l ↦ ?_⟩
    rw [← FreeGroup.toWord_inj, toWord_rayIter, toWord_rayIter, hrx, hry]
    dsimp only
    constructor
    · intro heq
      split_ifs at heq with hk hl hl
      · have hsp1 := raySplit_unique (m := m + (raySplit u).1)
          (take_head_ne_tt (k := (raySplit u).2.length - k) hsp_u.2)
        have hsp2 := raySplit_unique (m := m + (raySplit v).1)
          (take_head_ne_tt (k := (raySplit v).2.length - l) hsp_v.2)
        rw [heq] at hsp1
        have hpair := Prod.mk.inj (hsp1.symm.trans hsp2)
        have hr1 : (raySplit u).1 = (raySplit v).1 := by omega
        have h0u : (raySplit u).1 = 0 := by omega
        have h0v : (raySplit v).1 = 0 := by omega
        have htk : (raySplit u).2.take ((raySplit u).2.length - k) = [] := by
          by_contra h1
          have hu_eq : u = (raySplit u).2 := by simpa [h0u] using hsp_u.1
          have hv_eq : v = (raySplit v).2 := by simpa [h0v] using hsp_v.1
          have h2 : (raySplit v).2.take ((raySplit v).2.length - l) ≠ [] := by
            rw [← hpair.2]; exact h1
          have hne_u : (raySplit u).2.length - k ≠ 0 := fun h0 ↦ h1 (by simp [h0])
          have hne_v : (raySplit v).2.length - l ≠ 0 := fun h0 ↦ h2 (by simp [h0])
          obtain ⟨q₁, hq₁⟩ := Nat.exists_eq_succ_of_ne_zero hne_u
          obtain ⟨q₂, hq₂⟩ := Nat.exists_eq_succ_of_ne_zero hne_v
          have hhd_eq : u.head? = v.head? := by
            rw [hu_eq, hv_eq]
            cases hsu : (raySplit u).2 with
            | nil => simp [hsu] at h1
            | cons a as =>
              cases hsv : (raySplit v).2 with
              | nil => simp [hsv] at h2
              | cons b bs =>
                have h := hpair.2
                rw [hq₁, hq₂, hsu, hsv, List.take_succ_cons, List.take_succ_cons] at h
                simp [(List.cons.inj h).1]
          rcases huv with h0 | h0 | hne
          · rw [hu_eq] at h0; simp [h0] at h1
          · rw [hv_eq] at h0; simp [h0] at h2
          · exact hne hhd_eq
        have hlen1 := congrArg List.length htk
        have hlen2 := congrArg List.length (hpair.2.symm.trans htk)
        simp only [List.length_take, List.length_nil] at hlen1 hlen2
        exact ⟨0, by omega, by omega⟩
      · have hsp1 := raySplit_unique (m := m + (raySplit u).1)
          (take_head_ne_tt (k := (raySplit u).2.length - k) hsp_u.2)
        rw [heq, raySplit_replicate] at hsp1
        have hpair := Prod.mk.inj hsp1
        have hlen1 := congrArg List.length hpair.2.symm
        simp only [List.length_take, List.length_nil] at hlen1
        exact ⟨0, by omega, by omega⟩
      · have hsp2 := raySplit_unique (m := m + (raySplit v).1)
          (take_head_ne_tt (k := (raySplit v).2.length - l) hsp_v.2)
        rw [← heq, raySplit_replicate] at hsp2
        have hpair := Prod.mk.inj hsp2
        have hlen2 := congrArg List.length hpair.2.symm
        simp only [List.length_take, List.length_nil] at hlen2
        exact ⟨0, by omega, by omega⟩
      · have hlen_eq := congrArg List.length heq; simp at hlen_eq
        refine ⟨k - ((raySplit u).2.length + (raySplit v).1), ?_, ?_⟩ <;> omega
    · rintro ⟨j, rfl, rfl⟩
      split_ifs with h1 h2 h2
      · have hzero_u : (raySplit u).1 = 0 := by omega
        have hzero_v : (raySplit v).1 = 0 := by omega
        have hj : j = 0 := by omega
        simp [hzero_u, hzero_v, hj]
      · have hzero_v : (raySplit v).1 = 0 := by omega
        have hj : j = 0 := by omega
        have hsub : (raySplit u).2.length - ((raySplit u).2.length + 0 + 0) = 0 := by omega
        simp only [hzero_v, hj, hsub, List.take_zero, List.append_nil]
        congr 1; omega
      · have hzero_u : (raySplit u).1 = 0 := by omega
        have hj : j = 0 := by omega
        have hsub : (raySplit v).2.length - ((raySplit v).2.length + 0 + 0) = 0 := by omega
        simp only [hzero_u, hj, hsub, List.take_zero, List.append_nil]
        congr 1; omega
      · congr 1; omega
  · -- Case 2: lcp has a non-(true, true) letter
    set m := (raySplit (lcp x.toWord y.toWord)).1
    set s := (raySplit (lcp x.toWord y.toWord)).2
    have hs_ne : s ≠ [] := hp
    have hs_hd : s.head? ≠ some (true, true) := hsp_p.2
    have hsu_hd : (s ++ u).head? ≠ some (true, true) := by
      cases hs : s with
      | nil => exact (hs_ne hs).elim
      | cons hd tl => rw [hs] at hs_hd; simpa using hs_hd
    have hsv_hd : (s ++ v).head? ≠ some (true, true) := by
      cases hs : s with
      | nil => exact (hs_ne hs).elim
      | cons hd tl => rw [hs] at hs_hd; simpa using hs_hd
    have hrx : raySplit x.toWord = (m, s ++ u) := by
      have : x.toWord = List.replicate m (true, true) ++ (s ++ u) := by
        rw [hx, hsp_p.1, List.append_assoc]
      rw [this]; exact raySplit_unique hsu_hd
    have hry : raySplit y.toWord = (m, s ++ v) := by
      have : y.toWord = List.replicate m (true, true) ++ (s ++ v) := by
        rw [hy, hsp_p.1, List.append_assoc]
      rw [this]; exact raySplit_unique hsv_hd
    refine ⟨u.length, v.length, by omega, fun k l ↦ ?_⟩
    rw [← FreeGroup.toWord_inj, toWord_rayIter, toWord_rayIter, hrx, hry]
    dsimp only
    rw [List.length_append, List.length_append]
    constructor
    · intro heq
      split_ifs at heq with hk hl hl
      · have htk := List.append_cancel_left heq
        have hlen := congrArg List.length htk
        simp only [List.length_take, List.length_append] at hlen
        have hlen' : s.length + u.length - k = s.length + v.length - l := by omega
        by_cases hku : k < u.length
        · exfalso
          have hlv : l < v.length := by omega
          have h1 : (s ++ u).take (s.length + u.length - k) = s ++ u.take (u.length - k) := by
            rw [List.take_append, List.take_of_length_le (by omega),
              Nat.add_sub_assoc hku.le, Nat.add_sub_cancel_left]
          have h2 : (s ++ v).take (s.length + v.length - l) = s ++ v.take (v.length - l) := by
            rw [List.take_append, List.take_of_length_le (by omega),
              Nat.add_sub_assoc hlv.le, Nat.add_sub_cancel_left]
          rw [h1, h2] at htk
          have huv_tk := List.append_cancel_left htk
          have hne_u : u.length - k ≠ 0 := by omega
          have hne_v : v.length - l ≠ 0 := by omega
          obtain ⟨q₁, hq₁⟩ := Nat.exists_eq_succ_of_ne_zero hne_u
          obtain ⟨q₂, hq₂⟩ := Nat.exists_eq_succ_of_ne_zero hne_v
          cases u with
          | nil => simp at hku
          | cons a as =>
            cases v with
            | nil => simp at hlv
            | cons b bs =>
              rw [hq₁, hq₂, List.take_succ_cons, List.take_succ_cons] at huv_tk
              have hab := (List.cons.inj huv_tk).1
              rcases huv with h0 | h0 | hne
              · simp at h0
              · simp at h0
              · exact hne (by simp [hab])
        · exact ⟨k - u.length, by omega, by omega⟩
      · exfalso
        have hsp1 := raySplit_unique (m := m)
          (take_head_ne_tt (k := s.length + u.length - k) hsu_hd)
        rw [heq, raySplit_replicate] at hsp1
        have hm := (Prod.mk.inj hsp1).1; omega
      · exfalso
        have hsp2 := raySplit_unique (m := m)
          (take_head_ne_tt (k := s.length + v.length - l) hsv_hd)
        rw [← heq, raySplit_replicate] at hsp2
        have hm := (Prod.mk.inj hsp2).1; omega
      · have hlen := congrArg List.length heq; simp at hlen
        exact ⟨k - u.length, by omega, by omega⟩
    · rintro ⟨j, rfl, rfl⟩
      split_ifs with h1 h2 h2
      · congr 1
        have hle1 : s.length + u.length - (u.length + j) ≤ s.length := by omega
        have hle2 : s.length + v.length - (v.length + j) ≤ s.length := by omega
        rw [List.take_append_of_le_length hle1, List.take_append_of_le_length hle2]
        congr 1; omega
      · omega
      · omega
      · congr 1; omega

/-- **Exact tree-ray Schur multiplier identity for spheres:** for every $n \ge 1$ and every
$x, y \in \mathbb{F}_2$,
$$\mathbf{1}_{|x^{-1} y| = n} =
  \sum_{k=0}^n \mathbf{1}_{p_k(x) = p_{n-k}(y)} -
  \sum_{k=1}^{n-1} \mathbf{1}_{p_{k-1}(x) = p_{n-k-1}(y)}.$$ -/
theorem sphere_indicator_eq_rayIter_sum (n : ℕ) (x y : FreeGroup Bool) :
    (if wordLen (x⁻¹ * y) = n then (1 : ℂ) else 0) =
      (∑ k ∈ Finset.range (n + 1), if rayIter k x = rayIter (n - k) y then (1 : ℂ) else 0) -
      (∑ k ∈ Finset.Ico 1 n,
        if rayIter (k - 1) x = rayIter (n - k - 1) y then (1 : ℂ) else 0) := by
  obtain ⟨a, b, hab, hmeet⟩ := exists_rayIter_meet x y
  have hsum1 : (∑ k ∈ Finset.range (n + 1),
      if rayIter k x = rayIter (n - k) y then (1 : ℂ) else 0) =
      if a + b ≤ n ∧ (n - (a + b)) % 2 = 0 then (1 : ℂ) else 0 := by
    by_cases hcond : a + b ≤ n ∧ (n - (a + b)) % 2 = 0
    · simp only [hcond]
      let k₀ := a + (n - (a + b)) / 2
      have hk₀ : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single k₀]
      · have hyes : rayIter k₀ x = rayIter (n - k₀) y :=
          (hmeet k₀ (n - k₀)).mpr ⟨(n - (a + b)) / 2, rfl, by omega⟩
        simp [hyes]
      · intro k hk hne
        have hno : rayIter k x ≠ rayIter (n - k) y := fun h ↦ by
          obtain ⟨j, hj1, hj2⟩ := (hmeet k (n - k)).mp h
          have hk_lt := Finset.mem_range.mp hk
          exact hne (by omega)
        simp [hno]
      · intro h; exact (h hk₀).elim
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      have hno : rayIter k x ≠ rayIter (n - k) y := fun h ↦ by
        obtain ⟨j, hj1, hj2⟩ := (hmeet k (n - k)).mp h
        have hk_lt := Finset.mem_range.mp hk
        exact hcond ⟨by omega, by omega⟩
      simp [hno]
  have hsum2 : (∑ k ∈ Finset.Ico 1 n,
      if rayIter (k - 1) x = rayIter (n - k - 1) y then (1 : ℂ) else 0) =
      if a + b + 2 ≤ n ∧ (n - (a + b)) % 2 = 0 then (1 : ℂ) else 0 := by
    by_cases hcond : a + b + 2 ≤ n ∧ (n - (a + b)) % 2 = 0
    · simp only [hcond]
      let k₀ := a + (n - (a + b)) / 2
      have hk₀ : k₀ ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hyes : rayIter (k₀ - 1) x = rayIter (n - k₀ - 1) y :=
          (hmeet (k₀ - 1) (n - k₀ - 1)).mpr ⟨(n - (a + b)) / 2 - 1, by omega, by omega⟩
        simp [hyes]
      · intro k hk hne
        have hno : rayIter (k - 1) x ≠ rayIter (n - k - 1) y := fun h ↦ by
          obtain ⟨j, hj1, hj2⟩ := (hmeet (k - 1) (n - k - 1)).mp h
          have hk_ico := Finset.mem_Ico.mp hk
          exact hne (by omega)
        simp [hno]
      · intro h; exact (h hk₀).elim
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      have hno : rayIter (k - 1) x ≠ rayIter (n - k - 1) y := fun h ↦ by
        obtain ⟨j, hj1, hj2⟩ := (hmeet (k - 1) (n - k - 1)).mp h
        have hk_ico := Finset.mem_Ico.mp hk
        exact hcond ⟨by omega, by omega⟩
      simp [hno]
  rw [hsum1, hsum2, ← hab]
  split_ifs <;> first | (exfalso; omega) | ring

end FreeTree

end VonNeumannAlgebra
