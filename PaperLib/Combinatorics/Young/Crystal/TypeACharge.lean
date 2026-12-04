module

public import PaperLib.Combinatorics.Young.Tableau.Basic
public import PaperLib.RepresentationTheory.Crystal.RowInsertion

import PaperLib.Combinatorics.Young.Crystal.Charge
import PaperLib.RepresentationTheory.Crystal.Tableau

/-!
# Type-`A` Kashiwara Crystal Operators, Kostka Symmetry, and `q`-Kostka Polynomials

This module develops the combinatorial type-`A_n` Kashiwara crystal calculus on words and
semistandard Young tableaux, proves full symmetric-group invariance of Kostka numbers via crystal
string reflections, and defines the `q`-Kostka (Kostka--Foulkes) polynomials `K_{λμ}(q)` using
Lascoux--Schützenberger charge, establishing their specialization, diagonal, and
dominance-triangularity properties.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.YoungDiagram.TypeACrystal.signaturePair`, `eps`, `phi`, `raisingOp`, `loweringOp`:
  computable parenthesis-matching signature rule and raising/lowering operators on
  `List (Fin (n + 1))`.
- `PaperLib.YoungDiagram.TypeACrystal.tableauRaisingOp`, `tableauLoweringOp`: induced type-`A_n`
  crystal raising and lowering operators on `SemistandardTableau μ (Fin (n + 1))`.
- `PaperLib.YoungDiagram.TypeACrystal.iterRaising`, `iterLowering`: iterated raising and lowering
  operators on words.
- `PaperLib.YoungDiagram.TypeACrystal.tableauReflection`, `tableauReflectionEquiv`:
  Lascoux--Schützenberger crystal string reflection involutions on semistandard Young tableaux.
- `PaperLib.YoungDiagram.TypeACrystal.kostkaCountFin`: finite-alphabet Kostka count.
- `PaperLib.YoungDiagram.TypeACrystal.qKostka`: the `q`-Kostka (Kostka--Foulkes) polynomial
  `K_{λμ}(q) ∈ Polynomial ℕ`.

## Main results

- `PaperLib.YoungDiagram.TypeACrystal.eps_eq_wordCrystal_eps`,
  `PaperLib.YoungDiagram.TypeACrystal.phi_eq_wordCrystal_phi`,
  `PaperLib.YoungDiagram.TypeACrystal.raisingOp_map_reverse`,
  `PaperLib.YoungDiagram.TypeACrystal.loweringOp_map_reverse`: bridge identifying the
  parenthesis-matching calculus with `(standardCrystal n).wordCrystal` on reversed words.
- `PaperLib.YoungDiagram.TypeACrystal.raisingOp_eq_some_iff_loweringOp_eq_some`,
  `PaperLib.YoungDiagram.TypeACrystal.phi_sub_eps`: Kashiwara crystal axioms on words.
- `PaperLib.YoungDiagram.TypeACrystal.exists_tableau_of_raisingOp_rowWord`,
  `PaperLib.YoungDiagram.TypeACrystal.exists_tableau_of_loweringOp_rowWord`,
  `PaperLib.YoungDiagram.TypeACrystal.knuthCon_of_raisingOp_eq_some`,
  `PaperLib.YoungDiagram.TypeACrystal.knuthCon_of_loweringOp_eq_some`: stability on semistandard
  tableau row reading words and compatibility with Knuth/plactic equivalence.
- `PaperLib.YoungDiagram.TypeACrystal.tableauReflection_involutive`,
  `PaperLib.YoungDiagram.TypeACrystal.weight_tableauReflection`,
  `PaperLib.YoungDiagram.TypeACrystal.kostkaCountFin_comp_perm`: full `S_{n+1}`-symmetry of
  Kostka numbers.
- `PaperLib.YoungDiagram.TypeACrystal.eval_one_qKostka`,
  `PaperLib.YoungDiagram.TypeACrystal.qKostka_self`,
  `PaperLib.YoungDiagram.TypeACrystal.qKostka_eq_zero_of_not_dominates`: specialization at `1`,
  diagonal normalization, and dominance triangularity for `qKostka`.

## References

* M. Kashiwara, *On crystal bases of the Q-analogue of universal enveloping algebras*, Duke Math. J.
  63 (1991), 465--516, doi:10.1215/s0012-7094-91-06321-0.
* W. Fulton, *Young Tableaux*, London Math. Soc. Student Texts 35, Cambridge Univ. Press (1997),
  doi:10.1017/cbo9780511626241.
* A. Nakayashiki and Y. Yamada, *Kostka polynomials and energy functions in solvable lattice
  models*, Selecta Math. (N.S.) 3 (1997), 547--599, doi:10.1007/s000290050020.
* G. Cliff, *Crystal bases and Young tableaux*, J. Algebra 202 (1998), 10--35,
  doi:10.1006/jabr.1997.7244.
* A. Schilling and S. O. Warnaar, *Inhomogeneous lattice paths, generalized Kostka polynomials and
  `A_{n-1}` supernomials*, Comm. Math. Phys. 202 (1999), 359--401, doi:10.1007/s002200050586.
* J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*, Grad. Stud. Math. 42,
  Amer. Math. Soc. (2002), doi:10.1090/gsm/042.
* D. Bump and A. Schilling, *Crystal Bases*, World Scientific (2017), doi:10.1142/9876.
-/

public section

open TauCeti.GeneralLinear
open YoungDiagram
open YoungDiagram.TypeACrystal

namespace PaperLib.YoungDiagram.TypeACrystal

/-! ### Part 1: Kashiwara Signature Rule and Type-`A_n` Word Crystal Operators -/

section SignatureRule

variable {n : ℕ}

private theorem succ_ne_castSucc (i : Fin n) : i.succ ≠ i.castSucc := fun h ↦ by
  have := congrArg Fin.val h; simp at this

private def signatureStep (i : Fin n) (st : List ℕ × List ℕ) (p : Fin (n + 1) × ℕ) :
    List ℕ × List ℕ :=
  if p.1 = i.succ then (st.1, p.2 :: st.2)
  else if p.1 = i.castSucc then
    match st.2 with | [] => (p.2 :: st.1, []) | _ :: rest => (st.1, rest)
  else st

private def signatureState (i : Fin n) (w : List (Fin (n + 1))) : List ℕ × List ℕ :=
  w.zipIdx.foldl (signatureStep i) ([], [])

private theorem signatureState_append_singleton (i : Fin n) (w : List (Fin (n + 1)))
    (a : Fin (n + 1)) :
    signatureState i (w ++ [a]) = signatureStep i (signatureState i w) (a, w.length) := by
  simp [signatureState, List.zipIdx_append]

private theorem signatureState_spec (i : Fin n) (w : List (Fin (n + 1))) :
    (∀ k ∈ (signatureState i w).1, k < w.length ∧ w[k]? = some i.castSucc) ∧
      (∀ k ∈ (signatureState i w).2, k < w.length ∧ w[k]? = some i.succ) := by
  induction w using List.reverseRecOn with
  | nil => simp [signatureState]
  | append_singleton w a ih =>
    have lift : ∀ {v : Fin (n + 1)} {k}, k < w.length ∧ w[k]? = some v →
        k < (w ++ [a]).length ∧ (w ++ [a])[k]? = some v := fun ⟨h1, h2⟩ ↦
      ⟨by simpa using Nat.lt_succ_of_lt h1, by rw [List.getElem?_append_left h1]; exact h2⟩
    rw [signatureState_append_singleton]; unfold signatureStep; dsimp only
    split_ifs with h1 h2
    · exact ⟨fun k hk ↦ lift (ih.1 k hk), fun k hk ↦ by
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact ⟨by simp, by simp [h1]⟩
        · exact lift (ih.2 k hk')⟩
    · cases hs : (signatureState i w).2 with
      | nil => exact ⟨fun k hk ↦ by
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact ⟨by simp, by simp [h2]⟩
          · exact lift (ih.1 k hk'), by simp⟩
      | cons b rest => exact ⟨fun k hk ↦ lift (ih.1 k hk), fun k hk ↦
          lift (ih.2 k (by rw [hs]; exact List.mem_cons_of_mem b hk))⟩
    · exact ⟨fun k hk ↦ lift (ih.1 k hk), fun k hk ↦ lift (ih.2 k hk)⟩

/-- Reduced Kashiwara `i`-signature `(unmatchedCloses, unmatchedOpens)` of `w` by left-to-right
parenthesis matching (`i.castSucc` = `')'`, `i.succ` = `'('`), with both lists increasing. -/
def signaturePair (i : Fin n) (w : List (Fin (n + 1))) : List ℕ × List ℕ :=
  let st := signatureState i w; (st.1.reverse, st.2.reverse)

@[simp, grind =] theorem signaturePair_nil (i : Fin n) : signaturePair i [] = ([], []) := by rfl

/-- Number of unmatched `'('` (`i.succ`) entries in the `i`-signature of `w`. -/
def eps (i : Fin n) (w : List (Fin (n + 1))) : ℕ := (signaturePair i w).2.length

theorem eps_def (i : Fin n) (w : List (Fin (n + 1))) :
    eps i w = (signaturePair i w).2.length := by rfl

@[simp, grind =] theorem eps_nil (i : Fin n) : eps i [] = 0 := by rfl

/-- Number of unmatched `')'` (`i.castSucc`) entries in the `i`-signature of `w`. -/
def phi (i : Fin n) (w : List (Fin (n + 1))) : ℕ := (signaturePair i w).1.length

theorem phi_def (i : Fin n) (w : List (Fin (n + 1))) :
    phi i w = (signaturePair i w).1.length := by rfl

@[simp, grind =] theorem phi_nil (i : Fin n) : phi i [] = 0 := by rfl

/-- Type-`A_n` Kashiwara raising operator `e_i` on words: flips the leftmost unmatched `i.succ`
to `i.castSucc`, or returns `none`. -/
def raisingOp (i : Fin n) (w : List (Fin (n + 1))) : Option (List (Fin (n + 1))) :=
  match (signaturePair i w).2 with | [] => none | idx :: _ => some (w.set idx i.castSucc)

theorem raisingOp_def (i : Fin n) (w : List (Fin (n + 1))) :
    raisingOp i w = match (signaturePair i w).2 with
      | [] => none | idx :: _ => some (w.set idx i.castSucc) := by rfl

@[simp, grind =] theorem raisingOp_nil (i : Fin n) : raisingOp i [] = none := by rfl

/-- Type-`A_n` Kashiwara lowering operator `f_i` on words: flips the rightmost unmatched
`i.castSucc` to `i.succ`, or returns `none`. -/
def loweringOp (i : Fin n) (w : List (Fin (n + 1))) : Option (List (Fin (n + 1))) :=
  match (signaturePair i w).1.getLast? with | none => none | some idx => some (w.set idx i.succ)

theorem loweringOp_def (i : Fin n) (w : List (Fin (n + 1))) :
    loweringOp i w = match (signaturePair i w).1.getLast? with
      | none => none | some idx => some (w.set idx i.succ) := by rfl

@[simp, grind =] theorem loweringOp_nil (i : Fin n) : loweringOp i [] = none := by rfl

section UniversePolymorphic

universe u

private theorem diagonalSimpleNode_symm (i : Fin n) :
    diagonalSimpleNode n ((diagonalSimpleSupportEquiv.{u} n).symm i) = i := by
  rw [← diagonalSimpleSupportEquiv_apply, Equiv.apply_symm_apply]

private theorem eps_phi_eq_wordCrystal (i : Fin n) (w : List (Fin (n + 1))) :
    let p := (diagonalSimpleSupportEquiv.{u} n).symm i
    eps i w = (standardCrystal.{u} n).wordCrystal.ε p w.reverse ∧
      phi i w = (standardCrystal.{u} n).wordCrystal.φ p w.reverse := by
  intro p; have hnode := diagonalSimpleNode_symm.{u} i
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rcases ih with ⟨ihε, ihφ⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      (standardCrystal.{u} n).wordCrystal_ε_cons, (standardCrystal.{u} n).wordCrystal_φ_cons,
      standardCrystal_ε, standardCrystal_φ, hnode, eps_def, phi_def, signaturePair,
      signatureState_append_singleton]
    rw [eps_def, signaturePair] at ihε; rw [phi_def, signaturePair] at ihφ
    simp only [List.length_reverse] at ihε ihφ ⊢; unfold signatureStep; dsimp only
    by_cases h1 : a = i.succ
    · subst h1; simp only [succ_ne_castSucc i, ↓reduceIte, List.length_cons, ihε, ihφ]; omega
    · by_cases h2 : a = i.castSucc
      · subst h2; simp only [(succ_ne_castSucc i).symm, ↓reduceIte]
        cases hs : (signatureState i w).2 with
        | nil => rw [hs] at ihε; simp only [List.length_nil] at ihε; simp [← ihε, ← ihφ]
        | cons _ _ => rw [hs] at ihε; simp only [List.length_cons] at ihε
                      simp only [← ihε, ← ihφ]; omega
      · simp only [h1, h2, ↓reduceIte, ← ihε, ← ihφ]; omega

/-- Bridge identifying `eps i w` with `(standardCrystal n).wordCrystal.ε` on `w.reverse`. -/
theorem eps_eq_wordCrystal_eps (i : Fin n) (w : List (Fin (n + 1))) :
    eps i w = (standardCrystal.{u} n).wordCrystal.ε
      ((diagonalSimpleSupportEquiv.{u} n).symm i) w.reverse :=
  (eps_phi_eq_wordCrystal.{u} i w).1

/-- Bridge identifying `phi i w` with `(standardCrystal n).wordCrystal.φ` on `w.reverse`. -/
theorem phi_eq_wordCrystal_phi (i : Fin n) (w : List (Fin (n + 1))) :
    phi i w = (standardCrystal.{u} n).wordCrystal.φ
      ((diagonalSimpleSupportEquiv.{u} n).symm i) w.reverse :=
  (eps_phi_eq_wordCrystal.{u} i w).2

private theorem reverse_head_eq_of_cons_cons {α : Type*} {a b : α} {l : List α} :
    ((a :: b :: l).reverse).head? = ((b :: l).reverse).head? := by
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  cases l.reverse <;> rfl

/-- Bridge identifying `raisingOp i w` (reversed) with `(standardCrystal n).wordCrystal.e`
on `w.reverse`. -/
theorem raisingOp_map_reverse (i : Fin n) (w : List (Fin (n + 1))) :
    (raisingOp i w).map List.reverse = (standardCrystal.{u} n).wordCrystal.e
      ((diagonalSimpleSupportEquiv.{u} n).symm i) w.reverse := by
  set p := (diagonalSimpleSupportEquiv.{u} n).symm i
  have hnode := diagonalSimpleNode_symm.{u} i
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    have hε : (standardCrystal.{u} n).wordCrystal.ε p w.reverse =
        (signatureState i w).2.length := by
      rw [← eps_eq_wordCrystal_eps.{u}, eps_def, signaturePair, List.length_reverse]
    have hstep : ∀ {b rest}, (signatureState i w).2 = b :: rest →
        ∀ {l : List ℕ}, l.head? = (b :: rest).reverse.head? →
        (match l with | [] => none | idx :: _ => some ((w ++ [a]).set idx i.castSucc)).map
          List.reverse = ((raisingOp i w).map List.reverse).map (a :: ·) := by
      intro b rest hs l hl; rw [raisingOp_def, signaturePair, hs]
      cases hrev : (b :: rest).reverse with
      | nil => simp at hrev
      | cons idx tl =>
        rw [hrev] at hl; cases l with
        | nil => simp at hl
        | cons idx' _ =>
          obtain rfl := Option.some.inj hl
          have hlt : idx' < w.length := ((signatureState_spec i w).2 idx'
            (by rw [hs, ← List.mem_reverse, hrev]; exact List.mem_cons_self)).1
          simp [hlt]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      (standardCrystal.{u} n).wordCrystal_e_cons, standardCrystal_φ, standardCrystal_e, hnode,
      raisingOp_def, signaturePair, signatureState_append_singleton]
    dsimp only; unfold signatureStep; dsimp only
    by_cases h1 : a = i.succ
    · subst h1; simp only [succ_ne_castSucc i, ↓reduceIte]
      cases hs : (signatureState i w).2 with
      | nil => simp [hε, hs]
      | cons b rest =>
        simp only [show ¬ (standardCrystal.{u} n).wordCrystal.ε p w.reverse ≤ 0 by simp [hε, hs],
          ↓reduceIte, ← ih]
        exact hstep hs reverse_head_eq_of_cons_cons
    · by_cases h2 : a = i.castSucc
      · subst h2; simp only [(succ_ne_castSucc i).symm, ↓reduceIte]
        cases hs : (signatureState i w).2 with
        | nil => simp [hε, hs]
        | cons b rest =>
          cases rest with
          | nil => simp [hε, hs]
          | cons c rest' =>
            simp only [show ¬ (standardCrystal.{u} n).wordCrystal.ε p w.reverse ≤ 1 by
              simp [hε, hs], ↓reduceIte, ← ih]
            exact hstep hs reverse_head_eq_of_cons_cons.symm
      · simp only [h1, h2, ↓reduceIte]
        cases hs : (signatureState i w).2 with
        | nil => simp [hε, hs]
        | cons b rest =>
          simp only [show ¬ (standardCrystal.{u} n).wordCrystal.ε p w.reverse ≤ 0 by simp [hε, hs],
            ↓reduceIte, ← ih]
          exact hstep hs rfl

/-- Bridge identifying `loweringOp i w` (reversed) with `(standardCrystal n).wordCrystal.f`
on `w.reverse`. -/
theorem loweringOp_map_reverse (i : Fin n) (w : List (Fin (n + 1))) :
    (loweringOp i w).map List.reverse = (standardCrystal.{u} n).wordCrystal.f
      ((diagonalSimpleSupportEquiv.{u} n).symm i) w.reverse := by
  set p := (diagonalSimpleSupportEquiv.{u} n).symm i
  have hnode := diagonalSimpleNode_symm.{u} i
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    have hε : (standardCrystal.{u} n).wordCrystal.ε p w.reverse =
        (signatureState i w).2.length := by
      rw [← eps_eq_wordCrystal_eps.{u}, eps_def, signaturePair, List.length_reverse]
    have hstep : (match (signatureState i w).1.head? with
        | none => none | some idx => some ((w ++ [a]).set idx i.succ)).map List.reverse =
        ((loweringOp i w).map List.reverse).map (a :: ·) := by
      rw [loweringOp_def, signaturePair]; dsimp only; rw [List.getLast?_reverse]
      cases hc : (signatureState i w).1 with
      | nil => simp
      | cons idx _ =>
        simp [((signatureState_spec i w).1 idx (by rw [hc]; exact List.mem_cons_self)).1]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      (standardCrystal.{u} n).wordCrystal_f_cons, standardCrystal_φ, standardCrystal_f, hnode,
      loweringOp_def, signaturePair, signatureState_append_singleton]
    dsimp only; rw [List.getLast?_reverse]; unfold signatureStep; dsimp only
    by_cases h1 : a = i.succ
    · subst h1; simp only [succ_ne_castSucc i, ↓reduceIte, Nat.not_lt_zero, ← ih]; exact hstep
    · by_cases h2 : a = i.castSucc
      · subst h2; simp only [(succ_ne_castSucc i).symm, ↓reduceIte]
        cases hs : (signatureState i w).2 with
        | nil => simp [hε, hs]
        | cons b rest =>
          simp only [show ¬ (standardCrystal.{u} n).wordCrystal.ε p w.reverse < 1 by
            simp [hε, hs], ↓reduceIte, ← ih]; exact hstep
      · simp only [h1, h2, ↓reduceIte, Nat.not_lt_zero, ← ih]; exact hstep

end UniversePolymorphic

/-! #### Kashiwara Crystal Axioms on Words -/

/-- Raising and lowering operators are partial inverses on words. -/
theorem raisingOp_eq_some_iff_loweringOp_eq_some (i : Fin n) {u v : List (Fin (n + 1))} :
    raisingOp i u = some v ↔ loweringOp i v = some u := by
  have hmap : ∀ {o : Option (List (Fin (n + 1)))} {w : List (Fin (n + 1))},
      o = some w ↔ o.map List.reverse = some w.reverse := fun {o w} ↦ by
    cases o <;> simp [List.reverse_injective.eq_iff]
  rw [hmap (o := raisingOp i u), hmap (o := loweringOp i v), raisingOp_map_reverse.{0},
    loweringOp_map_reverse.{0}, (standardCrystal.{0} n).wordCrystal.e_eq_some_iff]

/-- `eps i w = 0` if and only if `raisingOp i w = none`. -/
theorem eps_eq_zero_iff (i : Fin n) (w : List (Fin (n + 1))) :
    eps i w = 0 ↔ raisingOp i w = none := by
  rw [eps_def, raisingOp_def]; cases (signaturePair i w).2 <;> simp

/-- `phi i w = 0` if and only if `loweringOp i w = none`. -/
theorem phi_eq_zero_iff (i : Fin n) (w : List (Fin (n + 1))) :
    phi i w = 0 ↔ loweringOp i w = none := by
  rw [phi_def, loweringOp_def]
  cases h : (signaturePair i w).1.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some idx =>
    have hne : (signaturePair i w).1 ≠ [] := fun he ↦ by simp [he] at h
    simp [List.length_eq_zero_iff, hne]

/-- Balance identity relating `phi - eps` to the simple-coroot weight pairing on `w`. -/
theorem phi_sub_eps (i : Fin n) (w : List (Fin (n + 1))) :
    (phi i w : ℤ) - (eps i w : ℤ) = (w.count i.castSucc : ℤ) - (w.count i.succ : ℤ) := by
  have hne := succ_ne_castSucc i
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [phi_def, eps_def, signaturePair, signatureState_append_singleton]
    rw [phi_def, eps_def, signaturePair] at ih
    simp only [List.length_reverse, List.count_append, List.count_singleton] at ih ⊢
    unfold signatureStep; dsimp only
    by_cases h1 : a = i.succ
    · subst h1; simp only [beq_iff_eq, hne, ↓reduceIte, List.length_cons]; omega
    · by_cases h2 : a = i.castSucc
      · subst h2; simp only [beq_iff_eq, h1, ↓reduceIte]
        cases hs : (signatureState i w).2 with
        | nil => rw [hs] at ih; simp only [List.length_cons, List.length_nil] at ih ⊢; omega
        | cons _ _ => rw [hs] at ih; simp only [List.length_cons] at ih ⊢; omega
      · simp only [beq_iff_eq, h1, h2, ↓reduceIte]; omega

private theorem count_set_eq_of_getElem? {α : Type*} [DecidableEq α]
    {w : List α} {idx : ℕ} {x y : α} (hget : w[idx]? = some x) (a : α) :
    ((w.set idx y).count a : ℤ) =
      (w.count a : ℤ) + (if a = y then 1 else 0) - (if a = x then 1 else 0) := by
  induction w generalizing idx with
  | nil => simp at hget
  | cons b ws ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero, List.count_cons, beq_iff_eq]; split_ifs <;> grind
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, List.count_cons]; have := ih hget; omega

/-- Exact letter-count shift under `raisingOp`. -/
theorem count_of_raisingOp_eq_some {i : Fin n} {u v : List (Fin (n + 1))}
    (h : raisingOp i u = some v) (a : Fin (n + 1)) :
    (v.count a : ℤ) =
      (u.count a : ℤ) + (if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0) := by
  rw [raisingOp_def, signaturePair] at h; dsimp only at h
  cases hrev : (signatureState i u).2.reverse with
  | nil => simp [hrev] at h
  | cons idx tl =>
    rw [hrev] at h; obtain rfl := Option.some.inj h
    have hmem : idx ∈ (signatureState i u).2 := by
      rw [← List.mem_reverse, hrev]; exact List.mem_cons_self
    exact count_set_eq_of_getElem? ((signatureState_spec i u).2 idx hmem).2 a

/-- Exact letter-count shift under `loweringOp`. -/
theorem count_of_loweringOp_eq_some {i : Fin n} {u v : List (Fin (n + 1))}
    (h : loweringOp i u = some v) (a : Fin (n + 1)) :
    (v.count a : ℤ) =
      (u.count a : ℤ) + (if a = i.succ then 1 else 0) - (if a = i.castSucc then 1 else 0) := by
  have := count_of_raisingOp_eq_some ((raisingOp_eq_some_iff_loweringOp_eq_some i).mpr h) a; omega

/-- `eps` decreases by `1` under `raisingOp`. -/
theorem eps_of_raisingOp_eq_some {i : Fin n} {u v : List (Fin (n + 1))}
    (h : raisingOp i u = some v) : eps i v + 1 = eps i u := by
  rw [eps_eq_wordCrystal_eps, eps_eq_wordCrystal_eps]
  exact (standardCrystal.{0} n).wordCrystal.ε_of_e_eq_some (by rw [← raisingOp_map_reverse, h]; rfl)

/-- `phi` increases by `1` under `raisingOp`. -/
theorem phi_of_raisingOp_eq_some {i : Fin n} {u v : List (Fin (n + 1))}
    (h : raisingOp i u = some v) : phi i v = phi i u + 1 := by
  rw [phi_eq_wordCrystal_phi, phi_eq_wordCrystal_phi]
  exact (standardCrystal.{0} n).wordCrystal.φ_of_e_eq_some (by rw [← raisingOp_map_reverse, h]; rfl)

/-- `eps` increases by `1` under `loweringOp`. -/
theorem eps_of_loweringOp_eq_some {i : Fin n} {u v : List (Fin (n + 1))}
    (h : loweringOp i u = some v) : eps i v = eps i u + 1 := by
  rw [eps_eq_wordCrystal_eps, eps_eq_wordCrystal_eps]
  exact (standardCrystal.{0} n).wordCrystal.ε_of_f_eq_some
    (by rw [← loweringOp_map_reverse, h]; rfl)

/-- `phi` decreases by `1` under `loweringOp`. -/
theorem phi_of_loweringOp_eq_some {i : Fin n} {u v : List (Fin (n + 1))}
    (h : loweringOp i u = some v) : phi i v + 1 = phi i u := by
  rw [phi_eq_wordCrystal_phi, phi_eq_wordCrystal_phi]
  exact (standardCrystal.{0} n).wordCrystal.φ_of_f_eq_some
    (by rw [← loweringOp_map_reverse, h]; rfl)

end SignatureRule

/-! ### Part 2: Stability on `SemistandardTableau` and Knuth/Plactic Compatibility -/

section TableauAndKnuth

/-- Reversing `T.rowWord` yields `TauCeti.rowsReadingWord T.toRows`. -/
theorem reverse_rowWord_eq_rowsReadingWord {μ : YoungDiagram} {α : Type*} [LinearOrder α]
    (T : SemistandardTableau μ α) :
    T.rowWord.reverse = TauCeti.rowsReadingWord T.toRows := by
  rw [SemistandardTableau.rowWord_def, List.rowReading_def, TauCeti.rowsReadingWord_def,
    List.reverse_flatten, List.map_reverse, List.reverse_reverse]

private theorem readingWord_equivBoundedSSYT {n : ℕ} {μ : YoungDiagram}
    (T : SemistandardTableau μ (Fin n)) :
    TauCeti.BoundedSSYT.readingWord (SemistandardTableau.equivBoundedSSYT n μ T) =
      T.rowWord.reverse := by
  rw [TauCeti.BoundedSSYT.readingWord_def, reverse_rowWord_eq_rowsReadingWord]
  congr 1
  rw [TauCeti.BoundedSSYT.toRows_def, SemistandardTableau.toRows_def]
  congr 1; funext i; congr 1; funext j; ext
  simp [SemistandardTableau.equivBoundedSSYT_apply,
    dite_eq_left (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)]

private theorem comp_equivBoundedSSYT_symm (n : ℕ) (μ : YoungDiagram) :
    (List.reverse ∘ SemistandardTableau.rowWord) ∘
        ⇑(SemistandardTableau.equivBoundedSSYT n μ).symm =
      TauCeti.BoundedSSYT.readingWord := by
  funext U; simp only [Function.comp_apply]
  rw [← readingWord_equivBoundedSSYT, Equiv.apply_symm_apply]

/-- Type-`A_n` crystal raising operator on `SemistandardTableau μ (Fin (n + 1))`. -/
noncomputable def tableauRaisingOp {n : ℕ} {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) :
    Option (SemistandardTableau μ (Fin (n + 1))) :=
  ((TauCeti.BoundedSSYT.crystal.{0} n μ).e ((diagonalSimpleSupportEquiv.{0} n).symm i)
    (SemistandardTableau.equivBoundedSSYT (n + 1) μ T)).map
    (SemistandardTableau.equivBoundedSSYT (n + 1) μ).symm

/-- Type-`A_n` crystal lowering operator on `SemistandardTableau μ (Fin (n + 1))`. -/
noncomputable def tableauLoweringOp {n : ℕ} {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) :
    Option (SemistandardTableau μ (Fin (n + 1))) :=
  ((TauCeti.BoundedSSYT.crystal.{0} n μ).f ((diagonalSimpleSupportEquiv.{0} n).symm i)
    (SemistandardTableau.equivBoundedSSYT (n + 1) μ T)).map
    (SemistandardTableau.equivBoundedSSYT (n + 1) μ).symm

/-- `tableauRaisingOp` intertwines `SemistandardTableau.rowWord` with `raisingOp`. -/
theorem map_rowWord_tableauRaisingOp {n : ℕ} {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) :
    (tableauRaisingOp i T).map SemistandardTableau.rowWord = raisingOp i T.rowWord := by
  apply Option.map_injective List.reverse_injective
  rw [Option.map_map, raisingOp_map_reverse, ← readingWord_equivBoundedSSYT, tableauRaisingOp,
    Option.map_map, comp_equivBoundedSSYT_symm]
  have hhom := (TauCeti.BoundedSSYT.readingWordHom.{0} n μ).e_apply
    (i := (diagonalSimpleSupportEquiv.{0} n).symm i)
    (x := SemistandardTableau.equivBoundedSSYT (n + 1) μ T)
  simpa [TauCeti.BoundedSSYT.coe_readingWordHom] using hhom.symm

/-- `tableauLoweringOp` intertwines `SemistandardTableau.rowWord` with `loweringOp`. -/
theorem map_rowWord_tableauLoweringOp {n : ℕ} {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) :
    (tableauLoweringOp i T).map SemistandardTableau.rowWord = loweringOp i T.rowWord := by
  apply Option.map_injective List.reverse_injective
  rw [Option.map_map, loweringOp_map_reverse, ← readingWord_equivBoundedSSYT, tableauLoweringOp,
    Option.map_map, comp_equivBoundedSSYT_symm]
  have hhom := (TauCeti.BoundedSSYT.readingWordHom.{0} n μ).f_apply
    (i := (diagonalSimpleSupportEquiv.{0} n).symm i)
    (x := SemistandardTableau.equivBoundedSSYT (n + 1) μ T)
  simpa [TauCeti.BoundedSSYT.coe_readingWordHom] using hhom.symm

/-- Stability of semistandard tableau row reading words under `raisingOp`. -/
theorem exists_tableau_of_raisingOp_rowWord {n : ℕ} {μ : YoungDiagram} {i : Fin n}
    {T : SemistandardTableau μ (Fin (n + 1))} {w' : List (Fin (n + 1))}
    (h : raisingOp i T.rowWord = some w') :
    ∃ T' : SemistandardTableau μ (Fin (n + 1)), T'.rowWord = w' := by
  rw [← map_rowWord_tableauRaisingOp] at h
  obtain ⟨T', _, hrow⟩ := Option.map_eq_some_iff.mp h; exact ⟨T', hrow⟩

/-- Stability of semistandard tableau row reading words under `loweringOp`. -/
theorem exists_tableau_of_loweringOp_rowWord {n : ℕ} {μ : YoungDiagram} {i : Fin n}
    {T : SemistandardTableau μ (Fin (n + 1))} {w' : List (Fin (n + 1))}
    (h : loweringOp i T.rowWord = some w') :
    ∃ T' : SemistandardTableau μ (Fin (n + 1)), T'.rowWord = w' := by
  rw [← map_rowWord_tableauLoweringOp] at h
  obtain ⟨T', _, hrow⟩ := Option.map_eq_some_iff.mp h; exact ⟨T', hrow⟩

/-- Raising and lowering operators on semistandard tableaux are partial inverses. -/
theorem tableauRaisingOp_eq_some_iff_tableauLoweringOp_eq_some {n : ℕ} {μ : YoungDiagram}
    (i : Fin n) {T T' : SemistandardTableau μ (Fin (n + 1))} :
    tableauRaisingOp i T = some T' ↔ tableauLoweringOp i T' = some T := by
  have hmap : ∀ {o : Option (SemistandardTableau μ (Fin (n + 1)))}
      {S : SemistandardTableau μ (Fin (n + 1))},
      o = some S ↔ o.map SemistandardTableau.rowWord = some S.rowWord := fun {o S} ↦ by
    cases o <;> simp [SemistandardTableau.rowWord_injective.eq_iff]
  rw [hmap (o := tableauRaisingOp i T), hmap (o := tableauLoweringOp i T'),
    map_rowWord_tableauRaisingOp, map_rowWord_tableauLoweringOp,
    raisingOp_eq_some_iff_loweringOp_eq_some]

/-- `eps` is invariant under Knuth (plactic) equivalence. -/
theorem eps_eq_of_knuthCon {n : ℕ} (i : Fin n) {u v : List (Fin (n + 1))}
    (h : FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u) (FreeMonoid.ofList v)) :
    eps i u = eps i v := by
  have hrs : (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
    simpa using (FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq).mp h
  rw [eps_eq_wordCrystal_eps.{0}, eps_eq_wordCrystal_eps.{0},
    (TauCeti.standardCrystal_wordCrystal_ε_φ_robinsonSchensted.{0} _ u.reverse).1,
    (TauCeti.standardCrystal_wordCrystal_ε_φ_robinsonSchensted.{0} _ v.reverse).1,
    List.reverse_reverse, List.reverse_reverse, hrs]

/-- `phi` is invariant under Knuth (plactic) equivalence. -/
theorem phi_eq_of_knuthCon {n : ℕ} (i : Fin n) {u v : List (Fin (n + 1))}
    (h : FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u) (FreeMonoid.ofList v)) :
    phi i u = phi i v := by
  have hrs : (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
    simpa using (FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq).mp h
  rw [phi_eq_wordCrystal_phi.{0}, phi_eq_wordCrystal_phi.{0},
    (TauCeti.standardCrystal_wordCrystal_ε_φ_robinsonSchensted.{0} _ u.reverse).2,
    (TauCeti.standardCrystal_wordCrystal_ε_φ_robinsonSchensted.{0} _ v.reverse).2,
    List.reverse_reverse, List.reverse_reverse, hrs]

/-- Vanishing of `raisingOp` is invariant under Knuth equivalence. -/
theorem raisingOp_eq_none_iff_of_knuthCon {n : ℕ} (i : Fin n) {u v : List (Fin (n + 1))}
    (h : FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u) (FreeMonoid.ofList v)) :
    raisingOp i u = none ↔ raisingOp i v = none := by
  rw [← eps_eq_zero_iff, ← eps_eq_zero_iff, eps_eq_of_knuthCon i h]

/-- Vanishing of `loweringOp` is invariant under Knuth equivalence. -/
theorem loweringOp_eq_none_iff_of_knuthCon {n : ℕ} (i : Fin n) {u v : List (Fin (n + 1))}
    (h : FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u) (FreeMonoid.ofList v)) :
    loweringOp i u = none ↔ loweringOp i v = none := by
  rw [← phi_eq_zero_iff, ← phi_eq_zero_iff, phi_eq_of_knuthCon i h]

private theorem knuthCon_of_rowsReadingWord_rs_eq {α : Type*} [LinearOrder α] {u v : List α}
    (h : TauCeti.rowsReadingWord (TauCeti.robinsonSchensted u).1 =
      TauCeti.rowsReadingWord (TauCeti.robinsonSchensted v).1) :
    FreeMonoid.knuthCon α (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
  have hP : (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
    rw [← TauCeti.robinsonSchensted_fst_reverse_rowsReadingWord
      (TauCeti.isTableauRows_robinsonSchensted_fst u),
      ← TauCeti.robinsonSchensted_fst_reverse_rowsReadingWord
      (TauCeti.isTableauRows_robinsonSchensted_fst v), h]
  exact (FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq).mpr (by simpa using hP)

/-- `raisingOp` preserves Knuth (plactic) equivalence. -/
theorem knuthCon_of_raisingOp_eq_some {n : ℕ} {i : Fin n} {u v u' v' : List (Fin (n + 1))}
    (h : FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u) (FreeMonoid.ofList v))
    (hu : raisingOp i u = some u') (hv : raisingOp i v = some v') :
    FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u') (FreeMonoid.ofList v') := by
  have hrs : (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
    simpa using (FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq).mp h
  have h1 := (TauCeti.standardCrystal_wordCrystal_e_robinsonSchensted
    (by rw [← raisingOp_map_reverse, hu]; rfl :
      (standardCrystal.{0} n).wordCrystal.e _ u.reverse = some u'.reverse)).1
  have h2 := (TauCeti.standardCrystal_wordCrystal_e_robinsonSchensted
    (by rw [← raisingOp_map_reverse, hv]; rfl :
      (standardCrystal.{0} n).wordCrystal.e _ v.reverse = some v'.reverse)).1
  simp only [List.reverse_reverse] at h1 h2; rw [hrs] at h1
  exact knuthCon_of_rowsReadingWord_rs_eq (Option.some.inj (h1.symm.trans h2))

/-- `loweringOp` preserves Knuth (plactic) equivalence. -/
theorem knuthCon_of_loweringOp_eq_some {n : ℕ} {i : Fin n} {u v u' v' : List (Fin (n + 1))}
    (h : FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u) (FreeMonoid.ofList v))
    (hu : loweringOp i u = some u') (hv : loweringOp i v = some v') :
    FreeMonoid.knuthCon (Fin (n + 1)) (FreeMonoid.ofList u') (FreeMonoid.ofList v') := by
  have hrs : (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
    simpa using (FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq).mp h
  have h1 := (TauCeti.standardCrystal_wordCrystal_f_robinsonSchensted
    (by rw [← loweringOp_map_reverse, hu]; rfl :
      (standardCrystal.{0} n).wordCrystal.f _ u.reverse = some u'.reverse)).1
  have h2 := (TauCeti.standardCrystal_wordCrystal_f_robinsonSchensted
    (by rw [← loweringOp_map_reverse, hv]; rfl :
      (standardCrystal.{0} n).wordCrystal.f _ v.reverse = some v'.reverse)).1
  simp only [List.reverse_reverse] at h1 h2; rw [hrs] at h1
  exact knuthCon_of_rowsReadingWord_rs_eq (Option.some.inj (h1.symm.trans h2))

end TableauAndKnuth

/-! ### Part 3: Crystal String Reflection Involution and Symmetric-Group Kostka Symmetry -/

section ReflectionAndKostka

variable {n : ℕ}

/-- Iterated `k`-fold application of `raisingOp i` on words. -/
def iterRaising (i : Fin n) : ℕ → List (Fin (n + 1)) → Option (List (Fin (n + 1)))
  | 0, w => some w
  | k + 1, w => (raisingOp i w).bind (iterRaising i k)

@[simp, grind =] theorem iterRaising_zero (i : Fin n) (w : List (Fin (n + 1))) :
    iterRaising i 0 w = some w := by rfl

@[simp, grind =] theorem iterRaising_succ (i : Fin n) (k : ℕ) (w : List (Fin (n + 1))) :
    iterRaising i (k + 1) w = (raisingOp i w).bind (iterRaising i k) := by rfl

/-- Iterated `k`-fold application of `loweringOp i` on words. -/
def iterLowering (i : Fin n) : ℕ → List (Fin (n + 1)) → Option (List (Fin (n + 1)))
  | 0, w => some w
  | k + 1, w => (loweringOp i w).bind (iterLowering i k)

@[simp, grind =] theorem iterLowering_zero (i : Fin n) (w : List (Fin (n + 1))) :
    iterLowering i 0 w = some w := by rfl

@[simp, grind =] theorem iterLowering_succ (i : Fin n) (k : ℕ) (w : List (Fin (n + 1))) :
    iterLowering i (k + 1) w = (loweringOp i w).bind (iterLowering i k) := by rfl

section UniversePolymorphic

universe u

/-- Bridge identifying `iterRaising i k w` (reversed) with `wordCrystal.eIter`. -/
theorem iterRaising_map_reverse (i : Fin n) (k : ℕ) (w : List (Fin (n + 1))) :
    (iterRaising i k w).map List.reverse = (standardCrystal.{u} n).wordCrystal.eIter
      ((diagonalSimpleSupportEquiv.{u} n).symm i) k w.reverse := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iterRaising_succ, (standardCrystal.{u} n).wordCrystal.eIter_succ,
      ← raisingOp_map_reverse.{u}]
    cases raisingOp i w with | none => simp | some u => simpa using ih u

/-- Bridge identifying `iterLowering i k w` (reversed) with `wordCrystal.fIter`. -/
theorem iterLowering_map_reverse (i : Fin n) (k : ℕ) (w : List (Fin (n + 1))) :
    (iterLowering i k w).map List.reverse = (standardCrystal.{u} n).wordCrystal.fIter
      ((diagonalSimpleSupportEquiv.{u} n).symm i) k w.reverse := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iterLowering_succ, (standardCrystal.{u} n).wordCrystal.fIter_succ,
      ← loweringOp_map_reverse.{u}]
    cases loweringOp i w with | none => simp | some u => simpa using ih u

end UniversePolymorphic

private theorem count_of_iterRaising_eq_some {i : Fin n} {k : ℕ} {u v : List (Fin (n + 1))}
    (h : iterRaising i k u = some v) (a : Fin (n + 1)) :
    (v.count a : ℤ) = (u.count a : ℤ) + (k : ℤ) * (if a = i.castSucc then 1 else 0) -
      (k : ℤ) * (if a = i.succ then 1 else 0) := by
  induction k generalizing u with
  | zero => obtain rfl := Option.some.inj h; simp
  | succ k ih =>
    obtain ⟨w, hw, hwk⟩ := Option.bind_eq_some_iff.mp h
    have h1 := count_of_raisingOp_eq_some hw a; have h2 := ih hwk; push_cast; linarith

private theorem count_of_iterLowering_eq_some {i : Fin n} {k : ℕ} {u v : List (Fin (n + 1))}
    (h : iterLowering i k u = some v) (a : Fin (n + 1)) :
    (v.count a : ℤ) = (u.count a : ℤ) + (k : ℤ) * (if a = i.succ then 1 else 0) -
      (k : ℤ) * (if a = i.castSucc then 1 else 0) := by
  induction k generalizing u with
  | zero => obtain rfl := Option.some.inj h; simp
  | succ k ih =>
    obtain ⟨w, hw, hwk⟩ := Option.bind_eq_some_iff.mp h
    have h1 := count_of_loweringOp_eq_some hw a; have h2 := ih hwk; push_cast; linarith

/-- Lascoux--Schützenberger crystal reflection involution `s_i` on
`SemistandardTableau μ (Fin (n + 1))`. -/
noncomputable def tableauReflection {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) : SemistandardTableau μ (Fin (n + 1)) :=
  (SemistandardTableau.equivBoundedSSYT (n + 1) μ).symm <|
    (TauCeti.BoundedSSYT.crystal.{0} n μ).stringReflection
      ((diagonalSimpleSupportEquiv.{0} n).symm i)
      (SemistandardTableau.equivBoundedSSYT (n + 1) μ T)

/-- `tableauReflection i` is an involution. -/
theorem tableauReflection_involutive {μ : YoungDiagram} (i : Fin n) :
    Function.Involutive (tableauReflection (μ := μ) i) := fun T ↦ by
  simp [tableauReflection, TauCeti.NormalCrystal.stringReflection_stringReflection]

/-- Double application of `tableauReflection i` is the identity. -/
@[simp, grind =]
theorem tableauReflection_tableauReflection {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) :
    tableauReflection i (tableauReflection i T) = T :=
  tableauReflection_involutive i T

/-- Involutive bijection on `SemistandardTableau μ (Fin (n + 1))` induced by `tableauReflection`. -/
noncomputable def tableauReflectionEquiv (μ : YoungDiagram) (i : Fin n) :
    SemistandardTableau μ (Fin (n + 1)) ≃ SemistandardTableau μ (Fin (n + 1)) where
  toFun := tableauReflection i
  invFun := tableauReflection i
  left_inv := tableauReflection_involutive i
  right_inv := tableauReflection_involutive i

@[simp, grind =] theorem tableauReflectionEquiv_apply (μ : YoungDiagram) (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) :
    tableauReflectionEquiv μ i T = tableauReflection i T := by rfl

@[simp, grind =] theorem tableauReflectionEquiv_symm (μ : YoungDiagram) (i : Fin n) :
    (tableauReflectionEquiv μ i).symm = tableauReflectionEquiv μ i := by rfl

/-- Iterated lowering recovers `(tableauReflection i T).rowWord` when `eps ≤ phi`. -/
theorem iterLowering_eq_some_rowWord_tableauReflection {μ : YoungDiagram} (i : Fin n)
    {T : SemistandardTableau μ (Fin (n + 1))} (h : eps i T.rowWord ≤ phi i T.rowWord) :
    iterLowering i (phi i T.rowWord - eps i T.rowWord) T.rowWord =
      some (tableauReflection i T).rowWord := by
  set p := (diagonalSimpleSupportEquiv.{0} n).symm i
  set U := SemistandardTableau.equivBoundedSSYT (n + 1) μ T
  apply Option.map_injective List.reverse_injective
  rw [iterLowering_map_reverse, Option.map_some, ← readingWord_equivBoundedSSYT]
  have hε : eps i T.rowWord = (TauCeti.BoundedSSYT.crystal.{0} n μ).ε p U := by
    rw [eps_eq_wordCrystal_eps, TauCeti.BoundedSSYT.crystal_ε, readingWord_equivBoundedSSYT]
  have hφ : phi i T.rowWord = (TauCeti.BoundedSSYT.crystal.{0} n μ).φ p U := by
    rw [phi_eq_wordCrystal_phi, TauCeti.BoundedSSYT.crystal_φ, readingWord_equivBoundedSSYT]
  rw [hε, hφ] at h ⊢
  have hf := (TauCeti.BoundedSSYT.crystal.{0} n μ).fIter_eq_some_stringReflection p h
  have hhom := (TauCeti.BoundedSSYT.readingWordHom.{0} n μ).fIter_apply (i := p) (x := U)
    ((TauCeti.BoundedSSYT.crystal.{0} n μ).φ p U - (TauCeti.BoundedSSYT.crystal.{0} n μ).ε p U)
  simp only [TauCeti.BoundedSSYT.readingWordHom_apply, TauCeti.BoundedSSYT.coe_readingWordHom]
    at hhom
  rw [hhom, hf, Option.map_some, tableauReflection, ← readingWord_equivBoundedSSYT,
    Equiv.apply_symm_apply]

/-- Iterated raising recovers `(tableauReflection i T).rowWord` when `phi ≤ eps`. -/
theorem iterRaising_eq_some_rowWord_tableauReflection {μ : YoungDiagram} (i : Fin n)
    {T : SemistandardTableau μ (Fin (n + 1))} (h : phi i T.rowWord ≤ eps i T.rowWord) :
    iterRaising i (eps i T.rowWord - phi i T.rowWord) T.rowWord =
      some (tableauReflection i T).rowWord := by
  set p := (diagonalSimpleSupportEquiv.{0} n).symm i
  set U := SemistandardTableau.equivBoundedSSYT (n + 1) μ T
  apply Option.map_injective List.reverse_injective
  rw [iterRaising_map_reverse, Option.map_some, ← readingWord_equivBoundedSSYT]
  have hε : eps i T.rowWord = (TauCeti.BoundedSSYT.crystal.{0} n μ).ε p U := by
    rw [eps_eq_wordCrystal_eps, TauCeti.BoundedSSYT.crystal_ε, readingWord_equivBoundedSSYT]
  have hφ : phi i T.rowWord = (TauCeti.BoundedSSYT.crystal.{0} n μ).φ p U := by
    rw [phi_eq_wordCrystal_phi, TauCeti.BoundedSSYT.crystal_φ, readingWord_equivBoundedSSYT]
  rw [hε, hφ] at h ⊢
  have he := (TauCeti.BoundedSSYT.crystal.{0} n μ).eIter_eq_some_stringReflection p h
  have hhom := (TauCeti.BoundedSSYT.readingWordHom.{0} n μ).eIter_apply (i := p) (x := U)
    ((TauCeti.BoundedSSYT.crystal.{0} n μ).ε p U - (TauCeti.BoundedSSYT.crystal.{0} n μ).φ p U)
  simp only [TauCeti.BoundedSSYT.readingWordHom_apply, TauCeti.BoundedSSYT.coe_readingWordHom]
    at hhom
  rw [hhom, he, Option.map_some, tableauReflection, ← readingWord_equivBoundedSSYT,
    Equiv.apply_symm_apply]

/-- `tableauReflection i` swaps the `i.castSucc` and `i.succ` entries of `T.weight`. -/
theorem weight_tableauReflection {μ : YoungDiagram} (i : Fin n)
    (T : SemistandardTableau μ (Fin (n + 1))) (a : Fin (n + 1)) :
    (tableauReflection i T).weight a = T.weight (Equiv.swap i.castSucc i.succ a) := by
  have hne := (succ_ne_castSucc i).symm
  have hbal := phi_sub_eps i T.rowWord; simp only [SemistandardTableau.count_rowWord] at hbal
  suffices h : ((tableauReflection i T).weight a : ℤ) =
      (T.weight (Equiv.swap i.castSucc i.succ a) : ℤ) by exact Int.ofNat.inj h
  rcases le_total (eps i T.rowWord) (phi i T.rowWord) with hle | hle
  · have hc :=
      count_of_iterLowering_eq_some (iterLowering_eq_some_rowWord_tableauReflection i hle) a
    simp only [SemistandardTableau.count_rowWord] at hc; rw [hc, Nat.cast_sub hle]
    simp only [Equiv.swap_apply_def]; split_ifs <;> grind
  · have hc :=
      count_of_iterRaising_eq_some (iterRaising_eq_some_rowWord_tableauReflection i hle) a
    simp only [SemistandardTableau.count_rowWord] at hc; rw [hc, Nat.cast_sub hle]
    simp only [Equiv.swap_apply_def]; split_ifs <;> grind

/-- Finite-alphabet Kostka count: number of semistandard tableaux of shape `μ` over `Fin (n + 1)`
with prescribed weight function `w : Fin (n + 1) → ℕ`. -/
noncomputable def kostkaCountFin (μ : YoungDiagram) (w : Fin (n + 1) → ℕ) : ℕ :=
  Fintype.card {T : SemistandardTableau μ (Fin (n + 1)) // ⇑T.weight = w}

theorem kostkaCountFin_def (μ : YoungDiagram) (w : Fin (n + 1) → ℕ) :
    kostkaCountFin μ w =
      Fintype.card {T : SemistandardTableau μ (Fin (n + 1)) // ⇑T.weight = w} := by rfl

/-- Adjacent-transposition invariance of `kostkaCountFin`. -/
theorem kostkaCountFin_comp_swap (μ : YoungDiagram) (i : Fin n) (w : Fin (n + 1) → ℕ) :
    kostkaCountFin μ (w ∘ Equiv.swap i.castSucc i.succ) = kostkaCountFin μ w := by
  rw [kostkaCountFin_def, kostkaCountFin_def]
  refine Fintype.card_congr
    { toFun := fun T ↦ ⟨tableauReflection i T.1, by
        funext a; rw [weight_tableauReflection, T.2, Function.comp_apply, Equiv.swap_apply_self]⟩
      invFun := fun T ↦ ⟨tableauReflection i T.1, by
        funext a; rw [weight_tableauReflection, T.2, Function.comp_apply]⟩
      left_inv := fun T ↦ Subtype.ext (tableauReflection_involutive i T.1)
      right_inv := fun T ↦ Subtype.ext (tableauReflection_involutive i T.1) }

private theorem kostkaCountFin_comp_swap_lt (μ : YoungDiagram) :
    ∀ d : ℕ, ∀ (a b : Fin (n + 1)), a.val + d = b.val →
      ∀ w : Fin (n + 1) → ℕ, kostkaCountFin μ (w ∘ Equiv.swap a b) = kostkaCountFin μ w := by
  intro d; induction d with
  | zero => intro a b hab w; obtain rfl : a = b := Fin.ext (by omega); simp
  | succ d ih =>
    intro a b hab w; let i : Fin n := ⟨a.val, by omega⟩
    have ha : a = i.castSucc := Fin.ext rfl
    cases d with
    | zero =>
      rw [ha, show b = i.succ from Fin.ext (by simp [i]; omega)]
      exact kostkaCountFin_comp_swap μ i w
    | succ d' =>
      let m : Fin (n + 1) := ⟨a.val + 1, by omega⟩
      have hm : m = i.succ := Fin.ext (by simp [i, m])
      have hconj : Equiv.swap a b = Equiv.swap a m * Equiv.swap m b * Equiv.swap a m := by
        ext x; simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
        have : a ≠ m ∧ b ≠ m ∧ a ≠ b := ⟨by grind, by grind, by grind⟩; split_ifs <;> grind
      rw [hconj]; change kostkaCountFin μ (((w ∘ Equiv.swap a m) ∘ Equiv.swap m b) ∘
        Equiv.swap a m) = kostkaCountFin μ w
      rw [ha, hm, kostkaCountFin_comp_swap, ← hm, ih m b (by simp [m]; omega),
        hm, kostkaCountFin_comp_swap]

/-- Full symmetric-group invariance of `kostkaCountFin` under any permutation `σ` of the weight. -/
theorem kostkaCountFin_comp_perm (μ : YoungDiagram) (σ : Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1) → ℕ) :
    kostkaCountFin μ (w ∘ σ) = kostkaCountFin μ w := by
  induction σ using Equiv.Perm.swap_induction_on generalizing w with
  | one => simp
  | swap_mul f x y _ ih =>
    change kostkaCountFin μ ((w ∘ Equiv.swap x y) ∘ f) = kostkaCountFin μ w; rw [ih]
    rcases le_total x.val y.val with h | h
    · exact kostkaCountFin_comp_swap_lt μ (y.val - x.val) x y (by omega) w
    · rw [Equiv.swap_comm]; exact kostkaCountFin_comp_swap_lt μ (x.val - y.val) y x (by omega) w

end ReflectionAndKostka

/-! ### Part 4: `q`-Kostka (Kostka--Foulkes) Polynomials and Concrete Examples -/

section QKostka

/-- The **`q`-Kostka (Kostka--Foulkes) polynomial** `K_{λμ}(q) ∈ Polynomial ℕ`, summing
`X ^ lascouxSchutzenbergerCharge T.rowWord` over all semistandard tableaux of shape `lam` and
weight `μ.rowLen`. -/
noncomputable def qKostka (lam μ : YoungDiagram) : Polynomial ℕ :=
  ∑ T : {T : SemistandardTableau lam ℕ // ⇑T.weight = μ.rowLen},
    Polynomial.X ^ lascouxSchutzenbergerCharge T.1.rowWord

/-- Specialization `K_{λμ}(1) = K_{λ, μ}`. -/
theorem eval_one_qKostka (lam μ : YoungDiagram) :
    (qKostka lam μ).eval 1 = kostkaCount lam μ := by
  rw [qKostka, ← Polynomial.coe_evalRingHom, map_sum]
  simp [kostkaCount_eq_card]

/-- Diagonal value `K_{μμ}(q) = 1`. -/
@[simp, grind =]
theorem qKostka_self (μ : YoungDiagram) : qKostka μ μ = 1 := by
  have hcard : Fintype.card {T : SemistandardTableau μ ℕ // ⇑T.weight = μ.rowLen} = 1 := by
    rw [← kostkaCount_eq_card, kostkaCount_self]
  let T0 : {T : SemistandardTableau μ ℕ // ⇑T.weight = μ.rowLen} :=
    ⟨SemistandardTableau.highestWeight μ, SemistandardTableau.weight_highestWeight μ⟩
  have huniq : ∀ T : {T : SemistandardTableau μ ℕ // ⇑T.weight = μ.rowLen}, T = T0 :=
    fun T ↦ (Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)).elim T T0
  rw [qKostka]
  have huniv : (Finset.univ : Finset {T : SemistandardTableau μ ℕ // ⇑T.weight = μ.rowLen}) =
      {T0} := by ext T; simp [huniq T]
  rw [huniv, Finset.sum_singleton]; simp [T0, lascouxSchutzenbergerCharge_highestWeight]

/-- Dominance triangularity: `K_{λμ}(q) = 0` whenever `lam` does not dominate `μ`. -/
theorem qKostka_eq_zero_of_not_dominates {lam μ : YoungDiagram} (h : ¬ lam.Dominates μ) :
    qKostka lam μ = 0 := by
  have hcard : Fintype.card {T : SemistandardTableau lam ℕ // ⇑T.weight = μ.rowLen} = 0 := by
    rw [← kostkaCount_eq_card]
    exact kostkaCount_eq_zero_of_not_dominates h
  have : IsEmpty {T : SemistandardTableau lam ℕ // ⇑T.weight = μ.rowLen} :=
    Fintype.card_eq_zero_iff.mp hcard
  simp [qKostka]

/- Concrete crystal-operator sanity check on `[0, 0, 1]` over `Fin 2`. -/
example :
    eps (0 : Fin 1) ([(0 : Fin 2), 0, 1]) = 1 ∧
      phi (0 : Fin 1) ([(0 : Fin 2), 0, 1]) = 2 ∧
      raisingOp (0 : Fin 1) ([(0 : Fin 2), 0, 1]) = some [(0 : Fin 2), 0, 0] ∧
      loweringOp (0 : Fin 1) ([(0 : Fin 2), 0, 1]) = some [(0 : Fin 2), 1, 1] := by
  decide

/- Concrete `q`-Kostka sanity check on the staircase shape `(2, 1)`. -/
example : qKostka staircaseTwoOne staircaseTwoOne = 1 :=
  qKostka_self staircaseTwoOne

end QKostka

end PaperLib.YoungDiagram.TypeACrystal
