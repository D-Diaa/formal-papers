module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Logic.ProofTheory.MilnerSystem
import PaperLib.Computability.Automata.StarExprBisim

/-!
# Grabmayer's Completeness Theorem for Milner's Proof System

Records Grabmayer's completeness theorem for Milner's equational proof system `milnerSystem`
(`Mil = Mil^- + RSP*`) with respect to process-semantics bisimilarity
`PaperLib.RegularExpression.ProcSemEq` on `_root_.RegularExpression A`, together with its
characterization corollaries and four unconditional base-case and hypothesis-sharpness theorems
proved under standard Lean axioms.

## Main results

- `PaperLib.ProofTheory.EquationalSystem.milnerSystem_isCompleteFor_procSemEq`: Grabmayer's
  completeness theorem (`LICS '22`, Theorem 5.1) as a canonical `megatheorem`.
- `PaperLib.ProofTheory.EquationalSystem.milnerSystem_derivable_of_procSemEq`,
  `PaperLib.ProofTheory.EquationalSystem.milnerSystem_derivable_iff_procSemEq`:
  `@[megatheorem_corollary]` consequences characterizing derivability in `milnerSystem A` by
  `PaperLib.RegularExpression.ProcSemEq`.
- `PaperLib.ProofTheory.EquationalSystem.milnerSystem_complete_on_empty`: unconditional
  completeness of `milnerSystem Empty` proved directly under standard Lean axioms.
- `PaperLib.ProofTheory.EquationalSystem.milnerSystem_derivable_star_double_zero`: explicit process
  bisimilarity and `RSP*` derivation of `(a * a)* * 0 = a* * 0` over `Unit` under standard Lean
  axioms.
- `PaperLib.ProofTheory.EquationalSystem.not_isCompleteFor_milnerMinSystem_procSemEq`:
  hypothesis-sharpness counterexample showing via an 8-element algebra that dropping `RSP*` breaks
  completeness.
- `PaperLib.ProofTheory.EquationalSystem.not_derivable_milnerSystem_zero_one`:
  hypothesis-sharpness counterexample showing that `0 = 1` is not derivable in `milnerSystem Unit`.

## References

* Clemens Grabmayer, *Milner's Proof System for Regular Expressions Modulo Bisimilarity is Complete
  (Crystallization: Near-Collapsing Process Graph Interpretations of Regular Expressions)*,
  Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS '22), ACM,
  2022, DOI `10.1145/3531130.3532430`.
* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
-/

public section

universe u

namespace PaperLib

namespace ProofTheory.EquationalSystem

section MegatheoremAndCorollaries

/-- **Grabmayer's Completeness Theorem for Milner's Proof System**
(Clemens Grabmayer, *"Milner's Proof System for Regular Expressions Modulo Bisimilarity is
Complete (Crystallization: Near-Collapsing Process Graph Interpretations of Regular
Expressions)"*, Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science
(LICS '22), ACM, 2022, DOI `10.1145/3531130.3532430`, Theorem 5.1).

Milner's equational proof system `milnerSystem A` (`Mil = Mil^- + RSP*`) is complete for
process-semantics bisimilarity `PaperLib.RegularExpression.ProcSemEq` on
`_root_.RegularExpression A`. -/
megatheorem milnerSystem_isCompleteFor_procSemEq (A : Type u) :
    IsCompleteFor (milnerSystem A) (RegularExpression.ProcSemEq (A := A))

/-- Process-bisimilar regular expressions are derivably equal in Milner's proof system
`milnerSystem A`. -/
@[megatheorem_corollary]
theorem milnerSystem_derivable_of_procSemEq {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : RegularExpression.ProcSemEq e₁ e₂) : Derivable (milnerSystem A) e₁ e₂ :=
  isCompleteFor_iff.1 (milnerSystem_isCompleteFor_procSemEq A) e₁ e₂ h

/-- Two regular expressions over `A` are derivably equal in `milnerSystem A` if and only if they
are process-bisimilar (`PaperLib.RegularExpression.ProcSemEq`). -/
@[megatheorem_corollary]
theorem milnerSystem_derivable_iff_procSemEq {A : Type u} {e₁ e₂ : _root_.RegularExpression A} :
    Derivable (milnerSystem A) e₁ e₂ ↔ RegularExpression.ProcSemEq e₁ e₂ :=
  ⟨fun h ↦ isSoundFor_iff.1 (milnerSystem_isSoundFor_procSemEq A) e₁ e₂ h,
    fun h ↦ milnerSystem_derivable_of_procSemEq h⟩

end MegatheoremAndCorollaries

section UnconditionalBaseCases

private lemma derivable_min_ax {A : Type u} {e₁ e₂ : _root_.RegularExpression A}
    (h : (e₁, e₂) ∈ milnerMinAxioms A) : Derivable (milnerMinSystem A) e₁ e₂ :=
  Derivable.ax (by rw [milnerMinSystem_axioms]; exact h)

private lemma ax_add_zero {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (e + 0) e :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2 (Or.inr (Or.inl ⟨e, rfl⟩)))

private lemma ax_add_comm {A : Type u} (e₁ e₂ : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (e₁ + e₂) (e₂ + e₁) :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2 (Or.inr (Or.inr (Or.inl ⟨e₁, e₂, rfl⟩))))

private lemma ax_add_idem {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (e + e) e :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))

private lemma ax_mul_assoc {A : Type u} (e₁ e₂ e₃ : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) ((e₁ * e₂) * e₃) (e₁ * (e₂ * e₃)) :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₁, e₂, e₃, rfl⟩))))))

private lemma ax_add_mul {A : Type u} (e₁ e₂ e₃ : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) ((e₁ + e₂) * e₃) (e₁ * e₃ + e₂ * e₃) :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₁, e₂, e₃, rfl⟩)))))))

private lemma ax_one_mul {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (1 * e) e :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))))))))

private lemma ax_zero_mul {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (0 * e) 0 :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))))))))))

private lemma ax_star_unfold {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (.star e) (1 + e * .star e) :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))))))))

private lemma ax_star_one_add {A : Type u} (e : _root_.RegularExpression A) :
    Derivable (milnerMinSystem A) (.star e) (.star (1 + e)) :=
  derivable_min_ax ((mem_milnerMinAxioms_iff _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))))))))))

private lemma derivable_min_star_zero {A : Type u} :
    Derivable (milnerMinSystem A) (.star (0 : _root_.RegularExpression A)) 1 :=
  derivable_milnerMinSystem_trans (ax_star_unfold 0)
    (derivable_milnerMinSystem_trans
      (derivable_milnerMinSystem_add_right 1 (ax_zero_mul (.star 0)))
      (ax_add_zero 1))

private lemma derivable_min_star_one {A : Type u} :
    Derivable (milnerMinSystem A) (.star (1 : _root_.RegularExpression A)) 1 :=
  derivable_milnerMinSystem_trans
    (derivable_milnerMinSystem_star (derivable_milnerMinSystem_symm (ax_add_zero 1)))
    (derivable_milnerMinSystem_trans
      (derivable_milnerMinSystem_symm (ax_star_one_add 0))
      derivable_min_star_zero)

private lemma derivable_min_empty_normalForm (e : _root_.RegularExpression Empty) :
    (¬ RegularExpression.ExprTerminates e → Derivable (milnerMinSystem Empty) e 0) ∧
    (RegularExpression.ExprTerminates e → Derivable (milnerMinSystem Empty) e 1) := by
  induction e with
  | zero =>
    exact ⟨fun _ ↦ derivable_milnerMinSystem_refl 0,
      fun h ↦ (RegularExpression.not_exprTerminates_zero h).elim⟩
  | epsilon =>
    exact ⟨fun h ↦ (h RegularExpression.exprTerminates_one).elim,
      fun _ ↦ derivable_milnerMinSystem_refl 1⟩
  | char a => exact a.elim
  | plus e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      have h1 : ¬ RegularExpression.ExprTerminates e₁ := fun ht ↦
        h ((RegularExpression.exprTerminates_add_iff e₁ e₂).2 (Or.inl ht))
      have h2 : ¬ RegularExpression.ExprTerminates e₂ := fun ht ↦
        h ((RegularExpression.exprTerminates_add_iff e₁ e₂).2 (Or.inr ht))
      exact derivable_milnerMinSystem_trans
        (derivable_milnerMinSystem_add (ih₁.1 h1) (ih₂.1 h2))
        (ax_add_zero 0)
    · intro h
      rcases (RegularExpression.exprTerminates_add_iff e₁ e₂).1 h with h1 | h2
      · by_cases h2' : RegularExpression.ExprTerminates e₂
        · exact derivable_milnerMinSystem_trans
            (derivable_milnerMinSystem_add (ih₁.2 h1) (ih₂.2 h2'))
            (ax_add_idem 1)
        · exact derivable_milnerMinSystem_trans
            (derivable_milnerMinSystem_add (ih₁.2 h1) (ih₂.1 h2'))
            (ax_add_zero 1)
      · by_cases h1' : RegularExpression.ExprTerminates e₁
        · exact derivable_milnerMinSystem_trans
            (derivable_milnerMinSystem_add (ih₁.2 h1') (ih₂.2 h2))
            (ax_add_idem 1)
        · exact derivable_milnerMinSystem_trans
            (derivable_milnerMinSystem_add (ih₁.1 h1') (ih₂.2 h2))
            (derivable_milnerMinSystem_trans (ax_add_comm 0 1) (ax_add_zero 1))
  | comp e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      by_cases h1 : RegularExpression.ExprTerminates e₁
      · have h2 : ¬ RegularExpression.ExprTerminates e₂ := fun ht ↦
          h ((RegularExpression.exprTerminates_mul_iff e₁ e₂).2 ⟨h1, ht⟩)
        exact derivable_milnerMinSystem_trans
          (derivable_milnerMinSystem_mul (ih₁.2 h1) (ih₂.1 h2))
          (ax_one_mul 0)
      · exact derivable_milnerMinSystem_trans
          (derivable_milnerMinSystem_mul_left (ih₁.1 h1) e₂)
          (ax_zero_mul e₂)
    · intro h
      rcases (RegularExpression.exprTerminates_mul_iff e₁ e₂).1 h with ⟨h1, h2⟩
      exact derivable_milnerMinSystem_trans
        (derivable_milnerMinSystem_mul (ih₁.2 h1) (ih₂.2 h2))
        (ax_one_mul 1)
  | star e ih =>
    constructor
    · intro h
      exact (h (RegularExpression.exprTerminates_star e)).elim
    · intro _
      by_cases ht : RegularExpression.ExprTerminates e
      · exact derivable_milnerMinSystem_trans
          (derivable_milnerMinSystem_star (ih.2 ht))
          derivable_min_star_one
      · exact derivable_milnerMinSystem_trans
          (derivable_milnerMinSystem_star (ih.1 ht))
          derivable_min_star_zero

/-- Unconditional completeness of `milnerSystem Empty` for process-semantics bisimilarity over the
empty alphabet, proved directly under standard Lean axioms. -/
theorem milnerSystem_complete_on_empty :
    IsCompleteFor (milnerSystem Empty) (RegularExpression.ProcSemEq (A := Empty)) := by
  rw [isCompleteFor_iff]
  intro e₁ e₂ heq
  have hterm : RegularExpression.ExprTerminates e₁ ↔ RegularExpression.ExprTerminates e₂ :=
    heq.exprTerminates_iff
  by_cases h1 : RegularExpression.ExprTerminates e₁
  · have h2 : RegularExpression.ExprTerminates e₂ := hterm.1 h1
    have hd₁ : Derivable (milnerMinSystem Empty) e₁ 1 := (derivable_min_empty_normalForm e₁).2 h1
    have hd₂ : Derivable (milnerMinSystem Empty) e₂ 1 := (derivable_min_empty_normalForm e₂).2 h2
    exact derivable_milnerSystem_of_milnerMinSystem
      (derivable_milnerMinSystem_trans hd₁ (derivable_milnerMinSystem_symm hd₂))
  · have h2 : ¬ RegularExpression.ExprTerminates e₂ := fun ht ↦ h1 (hterm.2 ht)
    have hd₁ : Derivable (milnerMinSystem Empty) e₁ 0 := (derivable_min_empty_normalForm e₁).1 h1
    have hd₂ : Derivable (milnerMinSystem Empty) e₂ 0 := (derivable_min_empty_normalForm e₂).1 h2
    exact derivable_milnerSystem_of_milnerMinSystem
      (derivable_milnerMinSystem_trans hd₁ (derivable_milnerMinSystem_symm hd₂))

private def doubleZeroBisimRel :
    _root_.RegularExpression Unit → _root_.RegularExpression Unit → Prop :=
  let a : _root_.RegularExpression Unit := .char ()
  fun x y ↦
    (x = .star (a * a) * 0 ∨
      x = ((1 * a) * .star (a * a)) * 0 ∨
      x = (1 * .star (a * a)) * 0) ∧
    (y = .star a * 0 ∨
      y = (1 * .star a) * 0)

private lemma exprStep_star_char_eq {e' : _root_.RegularExpression Unit}
    (h : RegularExpression.ExprStep (.star (.char ())) () e') :
    e' = 1 * .star (.char ()) := by
  rw [RegularExpression.exprStep_star_iff] at h
  rcases h with ⟨f, rfl, hf⟩
  rw [RegularExpression.exprStep_char_iff] at hf
  rw [hf.2]

private lemma exprStep_star_double_eq {e' : _root_.RegularExpression Unit}
    (h : RegularExpression.ExprStep (.star (.char () * .char ())) () e') :
    e' = (1 * .char ()) * .star (.char () * .char ()) := by
  rw [RegularExpression.exprStep_star_iff] at h
  rcases h with ⟨f, rfl, hf⟩
  rw [RegularExpression.exprStep_mul_iff] at hf
  rcases hf with ⟨f₁, rfl, hf₁⟩ | ⟨ht, _⟩
  · rw [RegularExpression.exprStep_char_iff] at hf₁
    rw [hf₁.2]
  · exact (RegularExpression.not_exprTerminates_char () ht).elim

private lemma exprStep_mul_zero_eq {x e' : _root_.RegularExpression Unit}
    (h : RegularExpression.ExprStep (x * 0) () e') :
    ∃ x', e' = x' * 0 ∧ RegularExpression.ExprStep x () x' := by
  rw [RegularExpression.exprStep_mul_iff] at h
  rcases h with h | ⟨_, h0⟩
  · exact h
  · exact (RegularExpression.not_exprStep_zero () e' h0).elim

private lemma procSemEq_star_double_zero :
    RegularExpression.ProcSemEq
      (.star (.char () * .char ()) * 0) (.star (.char ()) * 0) := by
  refine RegularExpression.procSemEq_iff_exists_exprBisim.2 ⟨doubleZeroBisimRel, ?_, ?_⟩
  · rw [RegularExpression.exprBisim_iff]
    intro x y ⟨hx, hy⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [RegularExpression.exprTerminates_mul_iff, RegularExpression.not_exprTerminates_zero]
    · intro u x' hstep
      cases u
      have hy_step :
          RegularExpression.ExprStep y () ((1 * .star (.char ())) * 0) := by
        rcases hy with rfl | rfl
        · exact RegularExpression.ExprStep.comp_left
            (RegularExpression.ExprStep.star (RegularExpression.ExprStep.char ()))
        · exact RegularExpression.ExprStep.comp_left
            (RegularExpression.ExprStep.comp_right RegularExpression.ExprTerminates.epsilon
              (RegularExpression.ExprStep.star (RegularExpression.ExprStep.char ())))
      refine ⟨(1 * .star (.char ())) * 0, hy_step, ?_, Or.inr rfl⟩
      rcases hx with rfl | rfl | rfl
      · rcases exprStep_mul_zero_eq hstep with ⟨w, rfl, hw⟩
        rw [exprStep_star_double_eq hw]
        exact Or.inr (Or.inl rfl)
      · rcases exprStep_mul_zero_eq hstep with ⟨w, rfl, hw⟩
        rw [RegularExpression.exprStep_mul_iff] at hw
        rcases hw with ⟨u, rfl, hu⟩ | ⟨ht, _⟩
        · rw [RegularExpression.exprStep_mul_iff] at hu
          rcases hu with ⟨v, _, hv⟩ | ⟨_, ha⟩
          · exact (RegularExpression.not_exprStep_one () v hv).elim
          · rw [RegularExpression.exprStep_char_iff] at ha
            rw [ha.2]
            exact Or.inr (Or.inr rfl)
        · rw [RegularExpression.exprTerminates_mul_iff] at ht
          exact (RegularExpression.not_exprTerminates_char () ht.2).elim
      · rcases exprStep_mul_zero_eq hstep with ⟨w, rfl, hw⟩
        rw [RegularExpression.exprStep_mul_iff] at hw
        rcases hw with ⟨v, _, hv⟩ | ⟨_, hs⟩
        · exact (RegularExpression.not_exprStep_one () v hv).elim
        · rw [exprStep_star_double_eq hs]
          exact Or.inr (Or.inl rfl)
    · intro u y' hstep
      cases u
      have hy' : y' = (1 * .star (.char ())) * 0 := by
        rcases hy with rfl | rfl
        · rcases exprStep_mul_zero_eq hstep with ⟨w, rfl, hw⟩
          rw [exprStep_star_char_eq hw]
        · rcases exprStep_mul_zero_eq hstep with ⟨w, rfl, hw⟩
          rw [RegularExpression.exprStep_mul_iff] at hw
          rcases hw with ⟨v, _, hv⟩ | ⟨_, hs⟩
          · exact (RegularExpression.not_exprStep_one () v hv).elim
          · rw [exprStep_star_char_eq hs]
      subst hy'
      rcases hx with rfl | rfl | rfl
      · refine ⟨((1 * .char ()) * .star (.char () * .char ())) * 0, ?_, Or.inr (Or.inl rfl),
          Or.inr rfl⟩
        exact RegularExpression.ExprStep.comp_left
          (RegularExpression.ExprStep.star
            (RegularExpression.ExprStep.comp_left (RegularExpression.ExprStep.char ())))
      · refine ⟨(1 * .star (.char () * .char ())) * 0, ?_, Or.inr (Or.inr rfl), Or.inr rfl⟩
        exact RegularExpression.ExprStep.comp_left
          (RegularExpression.ExprStep.comp_left
            (RegularExpression.ExprStep.comp_right RegularExpression.ExprTerminates.epsilon
              (RegularExpression.ExprStep.char ())))
      · refine ⟨((1 * .char ()) * .star (.char () * .char ())) * 0, ?_, Or.inr (Or.inl rfl),
          Or.inr rfl⟩
        exact RegularExpression.ExprStep.comp_left
          (RegularExpression.ExprStep.comp_right RegularExpression.ExprTerminates.epsilon
            (RegularExpression.ExprStep.star
              (RegularExpression.ExprStep.comp_left (RegularExpression.ExprStep.char ()))))
  · exact ⟨Or.inl rfl, Or.inl rfl⟩

private lemma derivable_star_double_zero :
    Derivable (milnerSystem Unit)
      (.star (.char () * .char ()) * 0) (.star (.char ()) * 0) := by
  let a : _root_.RegularExpression Unit := .char ()
  let e : _root_.RegularExpression Unit := .star a * 0
  have h1 : Derivable (milnerMinSystem Unit) (.star a) (1 + a * .star a) := ax_star_unfold a
  have h2 : Derivable (milnerMinSystem Unit) e ((1 + a * .star a) * 0) :=
    derivable_milnerMinSystem_mul_left h1 0
  have h3 : Derivable (milnerMinSystem Unit)
      ((1 + a * .star a) * 0) (1 * 0 + (a * .star a) * 0) :=
    ax_add_mul 1 (a * .star a) 0
  have h4 : Derivable (milnerMinSystem Unit)
      (1 * 0 + (a * .star a) * 0) (0 + (a * .star a) * 0) :=
    derivable_milnerMinSystem_add_left (ax_one_mul 0) _
  have h5 : Derivable (milnerMinSystem Unit)
      (0 + (a * .star a) * 0) ((a * .star a) * 0 + 0) :=
    ax_add_comm 0 ((a * .star a) * 0)
  have h6 : Derivable (milnerMinSystem Unit) ((a * .star a) * 0 + 0) ((a * .star a) * 0) :=
    ax_add_zero ((a * .star a) * 0)
  have h7 : Derivable (milnerMinSystem Unit) ((a * .star a) * 0) (a * e) :=
    ax_mul_assoc a (.star a) 0
  have he_step : Derivable (milnerMinSystem Unit) e (a * e) :=
    derivable_milnerMinSystem_trans h2
      (derivable_milnerMinSystem_trans h3
        (derivable_milnerMinSystem_trans h4
          (derivable_milnerMinSystem_trans h5
            (derivable_milnerMinSystem_trans h6 h7))))
  have he_two : Derivable (milnerMinSystem Unit) e ((a * a) * e + 0) :=
    derivable_milnerMinSystem_trans he_step
      (derivable_milnerMinSystem_trans (derivable_milnerMinSystem_mul_right a he_step)
        (derivable_milnerMinSystem_trans
          (derivable_milnerMinSystem_symm (ax_mul_assoc a a e))
          (derivable_milnerMinSystem_symm (ax_add_zero ((a * a) * e)))))
  have hguard : ¬ RegularExpression.ExprTerminates (a * a) := by
    simp [a, RegularExpression.exprTerminates_mul_iff, RegularExpression.not_exprTerminates_char]
  have hrsp : Derivable (milnerSystem Unit) e (.star (a * a) * 0) :=
    derivable_milnerSystem_rspStar hguard (derivable_milnerSystem_of_milnerMinSystem he_two)
  exact derivable_milnerSystem_symm hrsp

/-- Explicit process-bisimilarity and `RSP*`-derivation witness on `Unit`, proved directly under
standard Lean axioms. -/
theorem milnerSystem_derivable_star_double_zero :
    RegularExpression.ProcSemEq (.star (.char () * .char ()) * 0) (.star (.char ()) * 0) ∧
    Derivable (milnerSystem Unit) (.star (.char () * .char ()) * 0) (.star (.char ()) * 0) :=
  ⟨procSemEq_star_double_zero, derivable_star_double_zero⟩

end UnconditionalBaseCases

section HypothesisSharpness

private abbrev ParityAlg := Bool × Bool × Bool

private def parityAdd (x y : ParityAlg) : ParityAlg :=
  (x.1 || y.1, x.2.1 || y.2.1, x.2.2 || y.2.2)

private def parityMul (x y : ParityAlg) : ParityAlg :=
  (x.1 || ((x.2.1 || x.2.2) && y.1),
    (x.2.1 && y.2.1) || (x.2.2 && y.2.2),
    (x.2.1 && y.2.2) || (x.2.2 && y.2.1))

private def parityStar (x : ParityAlg) : ParityAlg :=
  (x.1 || x.2.2, true, x.2.2)

private def parityEval : _root_.RegularExpression Unit → ParityAlg
  | .zero => (false, false, false)
  | .epsilon => (false, true, false)
  | .char _ => (false, false, true)
  | .plus e₁ e₂ => parityAdd (parityEval e₁) (parityEval e₂)
  | .comp e₁ e₂ => parityMul (parityEval e₁) (parityEval e₂)
  | .star e => parityStar (parityEval e)

private lemma parityEval_plug (c : RegularContext Unit) {e₁ e₂ : _root_.RegularExpression Unit}
    (h : parityEval e₁ = parityEval e₂) :
    parityEval (c.plug e₁) = parityEval (c.plug e₂) := by
  induction c with
  | hole => simpa using h
  | plusLeft c e ih => simp [parityEval, ih]
  | plusRight e c ih => simp [parityEval, ih]
  | compLeft c e ih => simp [parityEval, ih]
  | compRight e c ih => simp [parityEval, ih]
  | star c ih => simp [parityEval, ih]

private lemma parityAdd_assoc (x y z : ParityAlg) :
    parityAdd (parityAdd x y) z = parityAdd x (parityAdd y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; rcases z with ⟨g, h, i⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;> decide

private lemma parityAdd_zero (x : ParityAlg) :
    parityAdd x (false, false, false) = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma parityAdd_comm (x y : ParityAlg) :
    parityAdd x y = parityAdd y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private lemma parityAdd_idem (x : ParityAlg) :
    parityAdd x x = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma parityMul_assoc (x y z : ParityAlg) :
    parityMul (parityMul x y) z = parityMul x (parityMul y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; rcases z with ⟨g, h, i⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;> decide

private lemma parityAdd_mul (x y z : ParityAlg) :
    parityMul (parityAdd x y) z = parityAdd (parityMul x z) (parityMul y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; rcases z with ⟨g, h, i⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;> decide

private lemma parityMul_one_left (x : ParityAlg) :
    parityMul (false, true, false) x = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma parityMul_one_right (x : ParityAlg) :
    parityMul x (false, true, false) = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma parityMul_zero_left (x : ParityAlg) :
    parityMul (false, false, false) x = (false, false, false) := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma parityStar_unfold (x : ParityAlg) :
    parityStar x = parityAdd (false, true, false) (parityMul x (parityStar x)) := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma parityStar_one_add (x : ParityAlg) :
    parityStar x = parityStar (parityAdd (false, true, false) x) := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma milnerMinSystem_sound_parityEval :
    IsSoundFor (milnerMinSystem Unit) (fun e₁ e₂ ↦ parityEval e₁ = parityEval e₂) := by
  refine isSoundFor_of_axioms_rules ?_ ?_
  · intro φ hφ
    rw [milnerMinSystem_axioms, mem_milnerMinAxioms_iff] at hφ
    rcases hφ with
      ⟨e₁, e₂, e₃, rfl⟩ | ⟨e, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e, rfl⟩ |
      ⟨e₁, e₂, e₃, rfl⟩ | ⟨e₁, e₂, e₃, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ |
      ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact parityAdd_assoc _ _ _
    · exact parityAdd_zero _
    · exact parityAdd_comm _ _
    · exact parityAdd_idem _
    · exact parityMul_assoc _ _ _
    · exact parityAdd_mul _ _ _
    · exact parityMul_one_left _
    · exact parityMul_one_right _
    · exact parityMul_zero_left _
    · exact parityStar_unfold _
    · exact parityStar_one_add _
  · intro r hr prems concl hrule hprems
    rw [milnerMinSystem_rules, mem_regularEqLogicRules_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · dsimp only at hrule
      rw [regularReflRule_iff] at hrule
      rcases hrule with ⟨e, rfl⟩
      rfl
    · dsimp only at hrule
      rw [regularSymmRule_iff] at hrule
      rcases hrule with ⟨e₁, e₂, hp, rfl⟩
      have h0 := hprems 0
      rw [hp] at h0
      exact h0.symm
    · dsimp only at hrule
      rw [regularTransRule_iff] at hrule
      rcases hrule with ⟨e₁, e₂, e₃, hp0, hp1, rfl⟩
      have h0 := hprems 0
      have h1 := hprems 1
      rw [hp0] at h0
      rw [hp1] at h1
      exact h0.trans h1
    · dsimp only at hrule
      rw [regularCxtRule_iff] at hrule
      rcases hrule with ⟨c, e₁, e₂, hp, rfl⟩
      have h0 := hprems 0
      rw [hp] at h0
      exact parityEval_plug c h0

/-- Dropping the guarded fixed-point rule `RSP*` strictly weakens Milner's system: `milnerMinSystem`
is not complete for `PaperLib.RegularExpression.ProcSemEq` over `Unit`. -/
theorem not_isCompleteFor_milnerMinSystem_procSemEq :
    ¬ IsCompleteFor (milnerMinSystem Unit) (RegularExpression.ProcSemEq (A := Unit)) := by
  intro hcomp
  have hder : Derivable (milnerMinSystem Unit)
      (.star (.char () * .char ()) * 0) (.star (.char ()) * 0) :=
    isCompleteFor_iff.1 hcomp _ _ procSemEq_star_double_zero
  have heq : parityEval (.star (.char () * .char ()) * 0) =
      parityEval (.star (.char ()) * 0) :=
    isSoundFor_iff.1 milnerMinSystem_sound_parityEval _ _ hder
  have hne : parityEval (.star (.char () * .char ()) * 0) ≠
      parityEval (.star (.char ()) * 0) := by
    decide
  exact hne heq

/-- Dropping the process-bisimilarity hypothesis breaks derivability in `milnerSystem Unit`:
the non-bisimilar pair `(0, 1)` is not derivable. -/
theorem not_derivable_milnerSystem_zero_one :
    ¬ Derivable (milnerSystem Unit) (0 : _root_.RegularExpression Unit) 1 := by
  intro hder
  have hbisim : RegularExpression.ProcSemEq (0 : _root_.RegularExpression Unit) 1 :=
    isSoundFor_iff.1 (milnerSystem_isSoundFor_procSemEq Unit) 0 1 hder
  exact RegularExpression.not_exprTerminates_zero
    (hbisim.exprTerminates_iff.2 RegularExpression.exprTerminates_one)

end HypothesisSharpness

end ProofTheory.EquationalSystem

end PaperLib

end
