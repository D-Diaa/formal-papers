module

public import Mathlib.Tactic
public import Mathlib.Data.List.Dedup
public import PaperLib.Computability.ProofComplexity.BussSubstitutionFregeCore1

@[expose] public section

namespace PaperLib.Computability.ProofComplexity.BussSubstitutionFrege

/-!
# Equivalence of Substitution Frege and 0/1-Substitution Frege

This module formalizes classical propositional formulas over `ℕ` variables with connectives
`⊥`, `→`, `¬`, `∧`, `∨`, together with three Hilbert-style propositional proof systems:
1. `FregeProof`: a standard Frege (Hilbert) system with Modus Ponens.
2. `SF01Proof`: `0/1`-Substitution Frege, extending Frege with simultaneous substitution
   restricted to truth constants `⊥` and `⊤` (leaving unmapped variables fixed).
3. `SFProof`: Substitution Frege, extending Frege with arbitrary simultaneous formula
   substitution.

We prove soundness for all three systems, the trivial linear embedding of `SF01Proof` into
`SFProof`, and the polynomial simulation of `SFProof` by `SF01Proof`: every Substitution Frege
proof of size `s` can be transformed into a `0/1`-Substitution Frege proof of the same formula
with `O(s²)` lines and `O(s³)` total symbol size.
-/

/-! ## Section 1: Propositional Formulas, Semantics, Size, Variables, and Substitution -/

lemma substCongDeriv_maxFormulaSize_le (C : Formula) (x : ℕ) (E₁ E₂ : Formula) :
    (substCongDeriv C x E₁ E₂).maxFormulaSize ≤
      1200 * (E₁.size + E₂.size + (C.substOne x E₁).size + (C.substOne x E₂).size) := by
  have hcast : ∀ {Γ φ ψ} (d : HilbertDeriv Γ φ) (h : φ = ψ),
      (d.castFormula h).maxFormulaSize = d.maxFormulaSize := by
    intro Γ φ ψ d h
    subst h
    rfl
  have hUnary : ∀ {P A B : Formula} (dCong : HilbertDeriv [] (A.imp B))
      (dA : HilbertDeriv [] (P.imp A)) (M : ℕ),
      dCong.maxFormulaSize ≤ M → dA.maxFormulaSize ≤ M →
      3 * P.size + 2 * A.size + 2 * B.size + 10 ≤ M →
      (liftUnary dCong dA).maxFormulaSize ≤ M := by
    intro P A B dCong dA M h1 h2 h3
    simp only [liftUnary, HilbertDeriv.maxFormulaSize, Formula.size]
    repeat' apply max_le
    all_goals omega
  have hBinary : ∀ {P A B R : Formula} (dCong : HilbertDeriv [] (A.imp (B.imp R)))
      (dA : HilbertDeriv [] (P.imp A)) (dB : HilbertDeriv [] (P.imp B)) (M : ℕ),
      dCong.maxFormulaSize ≤ M → dA.maxFormulaSize ≤ M → dB.maxFormulaSize ≤ M →
      3 * P.size + 2 * A.size + 2 * B.size + 2 * R.size + 20 ≤ M →
      (liftBinary dCong dA dB).maxFormulaSize ≤ M := by
    intro P A B R dCong dA dB M h1 h2 h3 h4
    simp only [liftBinary, liftUnary, HilbertDeriv.maxFormulaSize, Formula.size]
    repeat' apply max_le
    all_goals omega
  have hE1 := E₁.size_pos
  have hE2 := E₂.size_pos
  induction C with
  | var y =>
    simp only [substCongDeriv]
    split_ifs with h
    · rw [hcast]
      simp only [HilbertDeriv.idDeriv, HilbertDeriv.maxFormulaSize, Formula.size, Formula.iff,
        Formula.substOne, Formula.subst, Formula.singleSubst, h, ↓reduceIte]
      repeat' apply max_le
      all_goals omega
    · rw [hcast]
      simp only [iffReflDeriv, HilbertDeriv.idDeriv, HilbertDeriv.maxFormulaSize, Formula.size,
        Formula.iff, Formula.substOne, Formula.subst, Formula.singleSubst, h, ↓reduceIte]
      repeat' apply max_le
      all_goals omega
  | bot =>
    simp only [substCongDeriv, iffReflDeriv, HilbertDeriv.idDeriv, HilbertDeriv.maxFormulaSize,
      Formula.size, Formula.iff, Formula.substOne, Formula.subst]
    repeat' apply max_le
    all_goals omega
  | neg C₁ ih₁ =>
    simp only [substCongDeriv]
    apply hUnary
    · have hc := (congNegDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)).2
      simp only [Formula.substOne, Formula.subst, Formula.size] at hc ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ⊢
      omega
    · simp only [Formula.iff, Formula.substOne, Formula.subst, Formula.size]
      omega
  | imp C₁ C₂ ih₁ ih₂ =>
    simp only [substCongDeriv]
    apply hBinary
    · have hc := (congImpDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)
        (C₂.substOne x E₁) (C₂.substOne x E₂)).2
      simp only [Formula.substOne, Formula.subst, Formula.size] at hc ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₂ ⊢
      omega
    · simp only [Formula.iff, Formula.substOne, Formula.subst, Formula.size]
      omega
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [substCongDeriv]
    apply hBinary
    · have hc := (congAndDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)
        (C₂.substOne x E₁) (C₂.substOne x E₂)).2
      simp only [Formula.substOne, Formula.subst, Formula.size] at hc ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₂ ⊢
      omega
    · simp only [Formula.iff, Formula.substOne, Formula.subst, Formula.size]
      omega
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [substCongDeriv]
    apply hBinary
    · have hc := (congOrDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)
        (C₂.substOne x E₁) (C₂.substOne x E₂)).2
      simp only [Formula.substOne, Formula.subst, Formula.size] at hc ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ⊢
      omega
    · simp only [Formula.substOne, Formula.subst, Formula.size] at ih₂ ⊢
      omega
    · simp only [Formula.iff, Formula.substOne, Formula.subst, Formula.size]
      omega

/-! ## Section 5: Simulating Single-Variable and Simultaneous Substitutions in `SF01` -/

/-- Extension deriving `C[x ↦ D]` from `C` using only Frege rules and `0/1`-substitutions. -/
def singleSubstExt (C : Formula) (x : ℕ) (D : Formula) : List Formula :=
  if x ∈ C.vars then
    let X₀ := C.substOne x .bot
    let X₁ := C.substOne x Formula.top
    let Y := C.substOne x D
    let cBot := (Formula.bot.iff D).imp (X₀.iff Y)
    let cTop := (Formula.top.iff D).imp (X₁.iff Y)
    [X₀, X₁]
      ++ (substCongDeriv C x .bot D).toLines
      ++ (substCongDeriv C x Formula.top D).toLines
      ++ (caseSplitDeriv D X₀ X₁ Y).toLines
      ++ [X₁.imp (cBot.imp (cTop.imp Y)), cBot.imp (cTop.imp Y), cTop.imp Y, Y]
  else
    []

lemma singleSubstExt_valid {base : List Formula} {C : Formula} {x : ℕ} {D : Formula}
    (hC : C ∈ base) : IsValidExtension .const01 base (singleSubstExt C x D) := by
  unfold singleSubstExt
  split_ifs with hx
  · dsimp only
    set X₀ := C.substOne x .bot
    set X₁ := C.substOne x Formula.top
    set Y := C.substOne x D
    set cBot := (Formula.bot.iff D).imp (X₀.iff Y)
    set cTop := (Formula.top.iff D).imp (X₁.iff Y)
    have step_mono : ∀ {m₁ m₂ prev₁ prev₂ ψ},
        (∀ σ, SubstAllowed m₁ σ → SubstAllowed m₂ σ) →
        (∀ φ ∈ prev₁, φ ∈ prev₂) →
        ValidStep m₁ prev₁ ψ → ValidStep m₂ prev₂ ψ := by
      intro m₁ m₂ prev₁ prev₂ ψ hm hsub h
      cases h with
      | ax ha => exact .ax ha
      | mp h1 h2 => exact .mp (hsub _ h1) (hsub _ h2)
      | subst h1 ha => exact .subst (hsub _ h1) (hm _ ha)
    have ext_append : ∀ {b e₁ e₂},
        IsValidExtension .const01 b e₁ →
        IsValidExtension .const01 (b ++ e₁) e₂ →
        IsValidExtension .const01 b (e₁ ++ e₂) := by
      intro b e₁ e₂ h₁ h₂ k hk
      rw [List.length_append] at hk
      by_cases hk1 : k < e₁.length
      · rw [List.take_append_of_le_length (Nat.le_of_lt hk1),
          List.getElem_append_left hk1]
        exact h₁ k hk1
      · have hk2 : k - e₁.length < e₂.length := by omega
        rw [List.take_append, List.take_of_length_le (by omega),
          ← List.append_assoc, List.getElem_append_right (by omega)]
        exact h₂ (k - e₁.length) hk2
    have ext_of_deriv : ∀ {b π}, IsValidDeriv .none π → IsValidExtension .const01 b π := by
      intro b π hπ k hk
      exact step_mono (m₁ := .none) (fun _ h => False.elim h)
        (fun _ h => List.mem_append_right b h) (hπ k hk)
    have ext_single : ∀ {b ψ}, ValidStep .const01 b ψ → IsValidExtension .const01 b [ψ] := by
      intro b ψ hψ k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simpa using hψ
    have ext_cons : ∀ {b ψ rest},
        ValidStep .const01 b ψ →
        IsValidExtension .const01 (b ++ [ψ]) rest →
        IsValidExtension .const01 b (ψ :: rest) :=
      fun hψ hrest => ext_append (e₁ := [_]) (ext_single hψ) hrest
    have mem_toLines : ∀ {φ} (d : HilbertDeriv [] φ), φ ∈ d.toLines := by
      intro φ d
      cases d with
      | hyp h => cases h
      | ax _ => simp [HilbertDeriv.toLines]
      | mp _ _ => simp [HilbertDeriv.toLines]
    have hBot : cBot ∈ (substCongDeriv C x .bot D).toLines :=
      mem_toLines (substCongDeriv C x .bot D)
    have hTop : cTop ∈ (substCongDeriv C x Formula.top D).toLines :=
      mem_toLines (substCongDeriv C x Formula.top D)
    have hCase : X₀.imp (X₁.imp (cBot.imp (cTop.imp Y))) ∈
        (caseSplitDeriv D X₀ X₁ Y).toLines :=
      mem_toLines (caseSplitDeriv D X₀ X₁ Y)
    refine ext_append (ext_append (ext_append (ext_append ?_ ?_) ?_) ?_) ?_
    · exact ext_cons (.subst hC (isSubst01_single_bot x))
        (ext_single (.subst (List.mem_append_left _ hC) (isSubst01_single_top x)))
    · exact ext_of_deriv (substCongDeriv C x .bot D).toLines_isValidDeriv
    · exact ext_of_deriv (substCongDeriv C x Formula.top D).toLines_isValidDeriv
    · exact ext_of_deriv (caseSplitDeriv D X₀ X₁ Y).toLines_isValidDeriv
    · refine ext_cons ?_ (ext_cons ?_ (ext_cons ?_ (ext_single ?_)))
      · exact .mp (φ := X₀) (by simp [X₀]) (by simp [X₀, X₁, Y, cBot, cTop, hCase])
      · exact .mp (φ := X₁) (by simp [X₁]) (by simp [X₁])
      · exact .mp (φ := cBot) (by simp [hBot]) (by simp [X₀, Y, cBot])
      · exact .mp (φ := cTop) (by simp [hTop]) (by simp [X₁, Y, cTop])
  · intro k hk
    simp at hk

lemma mem_append_singleSubstExt {base : List Formula} {C : Formula} {x : ℕ} {D : Formula}
    (hC : C ∈ base) : C.substOne x D ∈ base ++ singleSubstExt C x D := by
  by_cases hx : x ∈ C.vars
  · simp [singleSubstExt, hx]
  · simp [singleSubstExt, hx, Formula.substOne_of_not_mem hx, hC]

lemma singleSubstExt_length_le (C : Formula) (x : ℕ) (D : Formula) :
    (singleSubstExt C x D).length ≤ 500000 * (C.substOne x D).size := by
  by_cases hx : x ∈ C.vars
  · simp only [singleSubstExt, hx, ↓reduceIte, List.length_append, List.length_cons,
      List.length_nil, HilbertDeriv.toLines_length]
    have h1 := substCongDeriv_nodeCount_le C x .bot D
    have h2 := substCongDeriv_nodeCount_le C x Formula.top D
    have h3 := (caseSplitDeriv_bounds D (C.substOne x .bot) (C.substOne x Formula.top)
      (C.substOne x D)).1
    have hC : 1 ≤ C.size := Formula.size_pos C
    have hY : C.size ≤ (C.substOne x D).size := Formula.size_le_size_subst C _
    omega
  · simp [singleSubstExt, hx]

lemma singleSubstExt_size_le (C : Formula) (x : ℕ) (D : Formula) :
    proofSize (singleSubstExt C x D) ≤ 10000000000 * (C.substOne x D).size ^ 2 := by
  by_cases hx : x ∈ C.vars
  · have hps : ∀ (l : List Formula) (M : ℕ),
        (∀ ψ ∈ l, ψ.size ≤ M) → proofSize l ≤ l.length * M := by
      intro l M hM
      induction l with
      | nil => simp [proofSize]
      | cons a t ih =>
        simp only [proofSize, List.map_cons, List.sum_cons, List.length_cons] at *
        have ha : a.size ≤ M := hM a (List.mem_cons_self ..)
        have ht := ih (fun ψ hψ => hM ψ (List.mem_cons_of_mem _ hψ))
        nlinarith
    have htoLines : ∀ {φ : Formula} (d : HilbertDeriv [] φ) (ψ : Formula),
        ψ ∈ d.toLines → ψ.size ≤ d.maxFormulaSize := by
      intro φ d
      induction d with
      | hyp h => cases h
      | ax _ =>
        intro ψ hψ
        simp only [HilbertDeriv.toLines, HilbertDeriv.maxFormulaSize, List.mem_singleton] at hψ ⊢
        subst hψ
        exact le_refl _
      | mp d₁ d₂ ih₁ ih₂ =>
        intro ψ hψ
        simp only [HilbertDeriv.toLines, HilbertDeriv.maxFormulaSize, List.mem_append,
          List.mem_singleton] at hψ ⊢
        rcases hψ with (h | h) | rfl
        · exact le_trans (ih₁ ψ h) (by omega)
        · exact le_trans (ih₂ ψ h) (by omega)
        · omega
    have hC : C.size ≤ (C.substOne x D).size :=
      Formula.size_le_size_subst C (Formula.singleSubst x D)
    have hD : D.size ≤ (C.substOne x D).size :=
      Formula.size_le_size_substOne_of_mem hx
    have hX0 : (C.substOne x .bot).size = C.size :=
      Formula.size_substOne_bot C x
    have hX1 : (C.substOne x Formula.top).size ≤ 2 * C.size :=
      Formula.size_substOne_top_le C x
    have hYpos : 1 ≤ (C.substOne x D).size := Formula.size_pos _
    have hmax : ∀ ψ ∈ singleSubstExt C x D, ψ.size ≤ 20000 * (C.substOne x D).size := by
      intro ψ hψ
      simp only [singleSubstExt, hx, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hψ
      rcases hψ with (((h | h) | h) | h) | h
      · rcases h with rfl | rfl <;> omega
      · have h1 := htoLines (substCongDeriv C x .bot D) ψ h
        have h2 := substCongDeriv_maxFormulaSize_le C x .bot D
        have hbot : Formula.bot.size = 1 := rfl
        omega
      · have h1 := htoLines (substCongDeriv C x Formula.top D) ψ h
        have h2 := substCongDeriv_maxFormulaSize_le C x Formula.top D
        have htop : Formula.top.size = 2 := Formula.size_top
        omega
      · have h1 := htoLines (caseSplitDeriv D (C.substOne x .bot)
          (C.substOne x Formula.top) (C.substOne x D)) ψ h
        have h2 := (caseSplitDeriv_bounds D (C.substOne x .bot)
          (C.substOne x Formula.top) (C.substOne x D)).2
        omega
      · rcases h with rfl | rfl | rfl | rfl <;>
          (try simp only [Formula.size, Formula.size_iff, Formula.size_top]) <;> omega
    calc proofSize (singleSubstExt C x D)
        ≤ (singleSubstExt C x D).length * (20000 * (C.substOne x D).size) :=
          hps _ _ hmax
      _ ≤ (500000 * (C.substOne x D).size) * (20000 * (C.substOne x D).size) :=
          Nat.mul_le_mul_right _ (singleSubstExt_length_le C x D)
      _ = 10000000000 * (C.substOne x D).size ^ 2 := by ring
  · simp [singleSubstExt, hx, proofSize]

/-- Sequential application of a list of single-variable substitutions. -/
def substSeq (ps : List (ℕ × Formula)) (φ : Formula) : Formula :=
  ps.foldl (fun acc p => acc.substOne p.1 p.2) φ

/-- Simultaneous substitution equivalent to applying the list `ps` sequentially. -/
def composeSubst : List (ℕ × Formula) → (ℕ → Formula)
  | [] => Formula.var
  | (x, E) :: ps => fun y => (Formula.singleSubst x E y).subst (composeSubst ps)

/-- Phase-1 substitution pairs renaming variables `xs` to fresh indices `M, M+1, ...`. -/
def renamePairs (xs : List ℕ) (M : ℕ) : List (ℕ × Formula) :=
  (xs.zipIdx M).map (fun p => (p.1, Formula.var p.2))

/-- Phase-2 substitution pairs replacing fresh indices `M, M+1, ...` by `σ` on `xs`. -/
def applyPairs (xs : List ℕ) (M : ℕ) (σ : ℕ → Formula) : List (ℕ × Formula) :=
  (xs.zipIdx M).map (fun p => (p.2, σ p.1))

/-- `SF01` proof extension executing a sequence of single-variable substitutions `ps`. -/
def substSeqExt (C : Formula) : List (ℕ × Formula) → List Formula
  | [] => []
  | (x, D) :: ps => singleSubstExt C x D ++ substSeqExt (C.substOne x D) ps

/-- `SF01` proof extension simulating the simultaneous substitution `A ↦ A.subst σ`
via fresh variable renaming followed by sequential substitution. -/
def simulSubstExt (A : Formula) (σ : ℕ → Formula) : List Formula :=
  let xs := A.vars.dedup
  let M := max A.freshBound (A.subst σ).freshBound
  substSeqExt A (renamePairs xs M ++ applyPairs xs M σ)

lemma substSeq_eq_subst (ps : List (ℕ × Formula)) (φ : Formula) :
    substSeq ps φ = φ.subst (composeSubst ps) := by
  induction ps generalizing φ with
  | nil =>
    simp [substSeq, composeSubst, Formula.subst_id]
  | cons p ps ih =>
    rcases p with ⟨x, E⟩
    change substSeq ps (φ.substOne x E) = φ.subst (composeSubst ((x, E) :: ps))
    rw [ih, Formula.substOne, Formula.subst_subst]
    rfl

lemma size_le_substSeq (ps : List (ℕ × Formula)) (φ : Formula) :
    φ.size ≤ (substSeq ps φ).size := by
  rw [substSeq_eq_subst]
  exact Formula.size_le_size_subst φ (composeSubst ps)

lemma composeSubst_append (ps₁ ps₂ : List (ℕ × Formula)) (y : ℕ) :
    composeSubst (ps₁ ++ ps₂) y = (composeSubst ps₁ y).subst (composeSubst ps₂) := by
  induction ps₁ generalizing y with
  | nil =>
    simp [composeSubst, Formula.subst]
  | cons p ps₁ ih =>
    rcases p with ⟨x, E⟩
    simp only [List.cons_append, composeSubst, Formula.subst_subst]
    congr 1
    funext z
    exact ih z

lemma composeSubst_renamePairs_eq {xs : List ℕ} {M : ℕ}
    (hnd : xs.Nodup) (hlt : ∀ y ∈ xs, y < M) {i : ℕ} (hi : i < xs.length) :
    composeSubst (renamePairs xs M) xs[i] = .var (M + i) := by
  have hfix : ∀ (ys : List ℕ) (N z : ℕ), z ∉ ys →
      composeSubst (renamePairs ys N) z = .var z := by
    intro ys
    induction ys with
    | nil =>
      intro N z _
      rfl
    | cons a ys' ih =>
      intro N z hz
      simp only [List.mem_cons, not_or] at hz
      simp only [renamePairs, List.zipIdx_cons, List.map_cons, composeSubst,
        Formula.singleSubst, hz.1, ↓reduceIte, Formula.subst]
      exact ih (N + 1) z hz.2
  induction xs generalizing M i with
  | nil =>
    cases hi
  | cons x xs' ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, renamePairs, List.zipIdx_cons, List.map_cons,
        composeSubst, Formula.singleSubst, ↓reduceIte, Formula.subst, Nat.add_zero]
      apply hfix
      intro hM
      have := hlt M (List.mem_cons_of_mem x hM)
      omega
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      have hne : xs'[j] ≠ x := by
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem hi)
      simp only [List.getElem_cons_succ, renamePairs, List.zipIdx_cons, List.map_cons,
        composeSubst, Formula.singleSubst, hne, ↓reduceIte, Formula.subst]
      have hlt' : ∀ y ∈ xs', y < M + 1 := fun y hy =>
        Nat.lt_succ_of_lt (hlt y (List.mem_cons_of_mem x hy))
      change composeSubst (renamePairs xs' (M + 1)) xs'[j] = .var (M + (j + 1))
      rw [ih hnd.2 hlt' hi]
      congr 1
      omega

lemma composeSubst_applyPairs_lt {xs : List ℕ} {M : ℕ} {σ : ℕ → Formula}
    {v : ℕ} (hv : v < M) : composeSubst (applyPairs xs M σ) v = .var v := by
  induction xs generalizing M with
  | nil =>
      simp [applyPairs, composeSubst]
  | cons x xs ih =>
      have hne : v ≠ M := by omega
      have hcons : applyPairs (x :: xs) M σ = (M, σ x) :: applyPairs xs (M + 1) σ := by
        simp [applyPairs]
      rw [hcons, composeSubst]
      simp only [Formula.singleSubst, ite_eq_right hne, Formula.subst]
      exact ih (by omega)

lemma composeSubst_applyPairs_eq {xs : List ℕ} {M : ℕ} {σ : ℕ → Formula}
    (hlt : ∀ x ∈ xs, ∀ v ∈ (σ x).vars, v < M) {i : ℕ} (hi : i < xs.length) :
    composeSubst (applyPairs xs M σ) (M + i) = σ xs[i] := by
  induction xs generalizing M i with
  | nil => simp at hi
  | cons x xs ih =>
    have hcons : applyPairs (x :: xs) M σ = (M, σ x) :: applyPairs xs (M + 1) σ := by
      simp [applyPairs]
    rw [hcons, composeSubst]
    cases i with
    | zero =>
      simp only [add_zero, Formula.singleSubst, ↓reduceIte, List.getElem_cons_zero]
      rw [Formula.subst_congr (τ := Formula.var) (fun v hv =>
        composeSubst_applyPairs_lt (Nat.lt_succ_of_lt (hlt x (List.mem_cons_self ..) v hv)))]
      exact Formula.subst_id (σ x)
    | succ j =>
      have hne : M + (j + 1) ≠ M := by omega
      simp only [Formula.singleSubst, hne, ↓reduceIte, Formula.subst, List.getElem_cons_succ]
      have hadd : M + (j + 1) = (M + 1) + j := by omega
      rw [hadd]
      exact ih (fun y hy v hv => Nat.lt_succ_of_lt (hlt y (List.mem_cons_of_mem _ hy) v hv))
        (Nat.lt_of_succ_lt_succ hi)

lemma substSeq_rename_apply (A : Formula) (σ : ℕ → Formula) :
    substSeq
      (renamePairs A.vars.dedup (max A.freshBound (A.subst σ).freshBound) ++
        applyPairs A.vars.dedup (max A.freshBound (A.subst σ).freshBound) σ)
      A = A.subst σ := by
  let xs := A.vars.dedup
  let M := max A.freshBound (A.subst σ).freshBound
  change substSeq (renamePairs xs M ++ applyPairs xs M σ) A = A.subst σ
  rw [substSeq_eq_subst]
  apply Formula.subst_congr
  intro x hx
  have hx' : x ∈ xs := List.mem_dedup.mpr hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
  rw [composeSubst_append]
  have hnd : xs.Nodup := List.nodup_dedup A.vars
  have hlt1 : ∀ y ∈ xs, y < M := by
    intro y hy
    have hy' : y ∈ A.vars := List.mem_dedup.mp hy
    exact lt_of_lt_of_le (Formula.lt_freshBound_of_mem_vars hy') (le_max_left _ _)
  have hlt2 : ∀ y ∈ xs, ∀ v ∈ (σ y).vars, v < M := by
    intro y hy v hv
    have hy' : y ∈ A.vars := List.mem_dedup.mp hy
    have hv' : v ∈ (A.subst σ).vars := Formula.mem_vars_subst hy' hv
    exact lt_of_lt_of_le (Formula.lt_freshBound_of_mem_vars hv') (le_max_right _ _)
  rw [composeSubst_renamePairs_eq hnd hlt1 hi]
  simp only [Formula.subst]
  exact composeSubst_applyPairs_eq hlt2 hi

lemma substSeqExt_valid {base : List Formula} {C : Formula} {ps : List (ℕ × Formula)}
    (hC : C ∈ base) : IsValidExtension .const01 base (substSeqExt C ps) := by
  induction ps generalizing base C with
  | nil =>
    simp only [substSeqExt]
    apply isValidExtension_nil
  | cons p ps ih =>
    rcases p with ⟨x, D⟩
    simp only [substSeqExt]
    apply isValidExtension_append
    · apply singleSubstExt_valid
      exact hC
    · apply ih
      apply mem_append_singleSubstExt
      exact hC

lemma mem_append_substSeqExt {base : List Formula} {C : Formula} {ps : List (ℕ × Formula)}
    (hC : C ∈ base) : substSeq ps C ∈ base ++ substSeqExt C ps := by
  induction ps generalizing base C with
  | nil =>
    simpa [substSeq, substSeqExt] using hC
  | cons p ps ih =>
    rcases p with ⟨x, D⟩
    change substSeq ps (C.substOne x D) ∈
      base ++ (singleSubstExt C x D ++ substSeqExt (C.substOne x D) ps)
    rw [← List.append_assoc]
    exact ih (mem_append_singleSubstExt hC)

lemma substSeqExt_bounds (C : Formula) (ps : List (ℕ × Formula)) :
    (substSeqExt C ps).length ≤ ps.length * (500000 * (substSeq ps C).size) ∧
      proofSize (substSeqExt C ps) ≤ ps.length * (10000000000 * (substSeq ps C).size ^ 2) := by
  have hps_append : ∀ l₁ l₂, proofSize (l₁ ++ l₂) = proofSize l₁ + proofSize l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [proofSize]
    | cons a l₁ ih => simp [proofSize, Nat.add_assoc]
  induction ps generalizing C with
  | nil =>
    simp [substSeqExt, proofSize]
  | cons p ps' ih =>
    rcases p with ⟨x, D⟩
    have hlen := singleSubstExt_length_le C x D
    have hsz := singleSubstExt_size_le C x D
    have hmono := size_le_substSeq ps' (C.substOne x D)
    have hsq : (C.substOne x D).size ^ 2 ≤ (substSeq ps' (C.substOne x D)).size ^ 2 :=
      Nat.pow_le_pow_left hmono 2
    obtain ⟨ihlen, ihsz⟩ := ih (C.substOne x D)
    simp only [substSeqExt, List.length_append, List.length_cons, hps_append]
    change (singleSubstExt C x D).length + (substSeqExt (C.substOne x D) ps').length ≤
        (ps'.length + 1) * (500000 * (substSeq ps' (C.substOne x D)).size) ∧
      proofSize (singleSubstExt C x D) + proofSize (substSeqExt (C.substOne x D) ps') ≤
        (ps'.length + 1) * (10000000000 * (substSeq ps' (C.substOne x D)).size ^ 2)
    constructor
    · calc
        (singleSubstExt C x D).length + (substSeqExt (C.substOne x D) ps').length
            ≤ 500000 * (C.substOne x D).size +
                ps'.length * (500000 * (substSeq ps' (C.substOne x D)).size) :=
          Nat.add_le_add hlen ihlen
        _ ≤ 500000 * (substSeq ps' (C.substOne x D)).size +
                ps'.length * (500000 * (substSeq ps' (C.substOne x D)).size) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hmono) _
        _ = (ps'.length + 1) * (500000 * (substSeq ps' (C.substOne x D)).size) := by ring
    · calc
        proofSize (singleSubstExt C x D) + proofSize (substSeqExt (C.substOne x D) ps')
            ≤ 10000000000 * (C.substOne x D).size ^ 2 +
                ps'.length * (10000000000 * (substSeq ps' (C.substOne x D)).size ^ 2) :=
          Nat.add_le_add hsz ihsz
        _ ≤ 10000000000 * (substSeq ps' (C.substOne x D)).size ^ 2 +
                ps'.length * (10000000000 * (substSeq ps' (C.substOne x D)).size ^ 2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) _
        _ = (ps'.length + 1) * (10000000000 * (substSeq ps' (C.substOne x D)).size ^ 2) := by ring

lemma simulSubstExt_spec {base : List Formula} {A : Formula} {σ : ℕ → Formula}
    (hA : A ∈ base) :
    IsValidExtension .const01 base (simulSubstExt A σ) ∧
      A.subst σ ∈ base ++ simulSubstExt A σ ∧
      (simulSubstExt A σ).length ≤ 1000000 * (A.subst σ).size ^ 2 ∧
      proofSize (simulSubstExt A σ) ≤ 20000000000 * (A.subst σ).size ^ 3 := by
  dsimp only [simulSubstExt]
  set xs := A.vars.dedup
  set M := max A.freshBound (A.subst σ).freshBound
  set ps := renamePairs xs M ++ applyPairs xs M σ
  have heq : substSeq ps A = A.subst σ := substSeq_rename_apply A σ
  have hlen : ps.length ≤ 2 * (A.subst σ).size := by
    have hps : ps.length = xs.length + xs.length := by
      simp [ps, renamePairs, applyPairs]
    have hdedup : xs.length ≤ A.vars.length := (List.dedup_sublist A.vars).length_le
    have hvars : A.vars.length ≤ A.size := Formula.vars_length_le_size A
    have hsub : A.size ≤ (A.subst σ).size := Formula.size_le_size_subst A σ
    omega
  obtain ⟨h1, h2⟩ := substSeqExt_bounds A ps
  rw [heq] at h1 h2
  refine ⟨substSeqExt_valid hA, ?_, ?_, ?_⟩
  · rw [← heq]
    exact mem_append_substSeqExt hA
  · calc (substSeqExt A ps).length
        ≤ ps.length * (500000 * (A.subst σ).size) := h1
      _ ≤ (2 * (A.subst σ).size) * (500000 * (A.subst σ).size) :=
          Nat.mul_le_mul_right _ hlen
      _ = 1000000 * (A.subst σ).size ^ 2 := by ring
  · calc proofSize (substSeqExt A ps)
        ≤ ps.length * (10000000000 * (A.subst σ).size ^ 2) := h2
      _ ≤ (2 * (A.subst σ).size) * (10000000000 * (A.subst σ).size ^ 2) :=
          Nat.mul_le_mul_right _ hlen
      _ = 20000000000 * (A.subst σ).size ^ 3 := by ring

/-! ## Section 6: Polynomial Simulation of Substitution Frege by 0/1-Substitution Frege -/

lemma sum_sq_le_sq_sum (l : List ℕ) : (l.map (· ^ 2)).sum ≤ l.sum ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc a ^ 2 + (l.map (· ^ 2)).sum
        ≤ a ^ 2 + l.sum ^ 2 := Nat.add_le_add_left ih (a ^ 2)
      _ ≤ a ^ 2 + 2 * a * l.sum + l.sum ^ 2 := by omega
      _ = (a + l.sum) ^ 2 := by ring

lemma sum_cube_le_cube_sum (l : List ℕ) : (l.map (· ^ 3)).sum ≤ l.sum ^ 3 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : (a + t.sum) ^ 3 = a ^ 3 + 3 * a ^ 2 * t.sum + 3 * a * t.sum ^ 2 + t.sum ^ 3 := by ring
    omega

lemma simulate_sf_prefix {π : List Formula} (hvalid : IsValidDeriv .general π) :
    ∀ k ≤ π.length, ∃ π' : List Formula,
      IsValidDeriv .const01 π' ∧
      (∀ φ ∈ π.take k, φ ∈ π') ∧
      π'.length ≤ 1000000 * ((π.take k).map (fun φ => φ.size ^ 2)).sum ∧
      proofSize π' ≤ 20000000000 * ((π.take k).map (fun φ => φ.size ^ 3)).sum := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp at hi
    · simp
    · simp
    · simp [proofSize]
  | succ k ih =>
    intro hk
    have hk' : k < π.length := by omega
    obtain ⟨π', hπ', hmem, hlen, hsize⟩ := ih (by omega)
    have htake : π.take (k + 1) = π.take k ++ [π[k]] := List.take_succ_eq_append_getElem hk'
    have hsum2 : ((π.take (k + 1)).map (fun φ => φ.size ^ 2)).sum =
        ((π.take k).map (fun φ => φ.size ^ 2)).sum + π[k].size ^ 2 := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hsum3 : ((π.take (k + 1)).map (fun φ => φ.size ^ 3)).sum =
        ((π.take k).map (fun φ => φ.size ^ 3)).sum + π[k].size ^ 3 := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hderiv_append : ∀ {ext : List Formula},
        IsValidExtension .const01 π' ext → IsValidDeriv .const01 (π' ++ ext) := by
      intro ext hext i hi
      by_cases hlt : i < π'.length
      · rw [List.take_append_of_le_length (le_of_lt hlt), List.getElem_append_left hlt]
        exact hπ' i hlt
      · have hi' : i - π'.length < ext.length := by
          rw [List.length_append] at hi; omega
        rw [List.take_append, List.take_of_length_le (by omega),
            List.getElem_append_right (by omega)]
        exact hext (i - π'.length) hi'
    have hps_append : ∀ l₁ l₂ : List Formula, proofSize (l₁ ++ l₂) = proofSize l₁
        + proofSize l₂ := by
      intro l₁ l₂
      simp only [proofSize, List.map_append, List.sum_append]
    have hps_singleton : proofSize [π[k]] = π[k].size := by
      simp [proofSize]
    have hpos : 1 ≤ π[k].size := Formula.size_pos π[k]
    have hpos2 : 1 ≤ π[k].size ^ 2 := by nlinarith
    have hpos3 : π[k].size ≤ π[k].size ^ 3 := by nlinarith
    have hstep := hvalid k hk'
    generalize hψ : π[k] = ψ at hstep
    cases hstep with
    | ax hax =>
      subst hψ
      refine ⟨π' ++ [π[k]], hderiv_append (isValidExtension_singleton (.ax hax)), ?_, ?_, ?_⟩
      · intro φ hφ
        rw [htake, List.mem_append, List.mem_singleton] at hφ
        rcases hφ with hφ | rfl
        · exact List.mem_append_left _ (hmem φ hφ)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [List.length_append, List.length_singleton, hsum2]
        omega
      · rw [hps_append, hps_singleton, hsum3]
        omega
    | mp h1 h2 =>
      subst hψ
      refine ⟨π' ++ [π[k]],
        hderiv_append (isValidExtension_singleton (.mp (hmem _ h1) (hmem _ h2))), ?_, ?_, ?_⟩
      · intro φ hφ
        rw [htake, List.mem_append, List.mem_singleton] at hφ
        rcases hφ with hφ | rfl
        · exact List.mem_append_left _ (hmem φ hφ)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [List.length_append, List.length_singleton, hsum2]
        omega
      · rw [hps_append, hps_singleton, hsum3]
        omega
    | @subst A σ h1 _ =>
      have hA' : A ∈ π' := hmem A h1
      obtain ⟨hext, hmem_sub, hlen_sub, hsize_sub⟩ := simulSubstExt_spec (σ := σ) hA'
      refine ⟨π' ++ simulSubstExt A σ, hderiv_append hext, ?_, ?_, ?_⟩
      · intro φ hφ
        rw [htake, List.mem_append, List.mem_singleton] at hφ
        rcases hφ with hφ | rfl
        · exact List.mem_append_left _ (hmem φ hφ)
        · rw [hψ]; exact hmem_sub
      · rw [List.length_append, hsum2, hψ]
        omega
      · rw [hps_append, hsum3, hψ]
        omega

/-- Polynomial simulation of Substitution Frege by `0/1`-Substitution Frege:
every Substitution Frege proof of `φ` of size `s` can be converted into a
`0/1`-Substitution Frege proof of `φ` with at most `10⁶ · s² + 1` lines and
total symbol size at most `2 · 10¹⁰ · s³ + s`. -/
theorem buss_sf_to_sf01 {φ : Formula} (π : SFProof φ) :
    ∃ π' : SF01Proof φ,
      π'.numLines ≤ 1000000 * π.size ^ 2 + 1 ∧
      π'.size ≤ 20000000000 * π.size ^ 3 + π.size := by
  rcases π with ⟨lines, hvalid, hlast⟩
  obtain ⟨π', hvalid', hmem', hlen', hsize'⟩ :=
    simulate_sf_prefix hvalid lines.length le_rfl
  rw [List.take_length] at hmem' hlen' hsize'
  have hφ_in : φ ∈ lines := List.mem_of_getLast? hlast
  have hφ_in' : φ ∈ π' := hmem' φ hφ_in
  have hvalid_final : IsValidDeriv .const01 (π' ++ [φ]) := by
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < π'.length
    · rw [List.take_append_of_le_length (le_of_lt hlt),
          List.getElem_append_left hlt]
      exact hvalid' i hlt
    · have hi_eq : i = π'.length := by omega
      subst hi_eq
      rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [← Formula.subst_id φ]
      exact ValidStep.subst hφ_in' isSubst01_id
  refine ⟨⟨π' ++ [φ], hvalid_final, by simp⟩, ?_, ?_⟩
  · have hsq : (lines.map (fun ψ => ψ.size ^ 2)).sum ≤ (proofSize lines) ^ 2 := by
      have hmap : lines.map (fun ψ => ψ.size ^ 2) = (lines.map Formula.size).map (· ^ 2) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact sum_sq_le_sq_sum (lines.map Formula.size)
    change (π' ++ [φ]).length ≤ 1000000 * (proofSize lines) ^ 2 + 1
    simp only [List.length_append, List.length_singleton]
    have h1 : 1000000 * (lines.map (fun ψ => ψ.size ^ 2)).sum ≤
        1000000 * (proofSize lines) ^ 2 := Nat.mul_le_mul_left _ hsq
    omega
  · have hcube : (lines.map (fun ψ => ψ.size ^ 3)).sum ≤ (proofSize lines) ^ 3 := by
      have hmap : lines.map (fun ψ => ψ.size ^ 3) = (lines.map Formula.size).map (· ^ 3) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact sum_cube_le_cube_sum (lines.map Formula.size)
    have hφ_le : φ.size ≤ proofSize lines :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hφ_in)
    change proofSize (π' ++ [φ]) ≤ 20000000000 * (proofSize lines) ^ 3 + proofSize lines
    have hps : proofSize (π' ++ [φ]) = proofSize π' + φ.size := by
      simp [proofSize]
    rw [hps]
    have h2 : 20000000000 * (lines.map (fun ψ => ψ.size ^ 3)).sum ≤
        20000000000 * (proofSize lines) ^ 3 := Nat.mul_le_mul_left _ hcube
    omega

/-- Polynomial equivalence between Substitution Frege and `0/1`-Substitution Frege:
`SF01` embeds into `SF` with identical size and line count, while `SF` is polynomially
simulated by `SF01`. -/
theorem buss_sf_sf01_p_equivalence (φ : Formula) :
    (∀ π : SF01Proof φ, ∃ π' : SFProof φ,
        π'.numLines = π.numLines ∧ π'.size = π.size) ∧
    (∀ π : SFProof φ, ∃ π' : SF01Proof φ,
        π'.numLines ≤ 1000000 * π.size ^ 2 + 1 ∧
        π'.size ≤ 20000000000 * π.size ^ 3 + π.size) :=
  ⟨fun π => ⟨π.toSF, sf01_to_sf_numLines π, sf01_to_sf_size π⟩, fun π => buss_sf_to_sf01 π⟩

end PaperLib.Computability.ProofComplexity.BussSubstitutionFrege
