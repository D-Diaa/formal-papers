module

public import PaperLib.Logic.Bisimulation.RecursionLTS

/-!
# Strong Bisimilarity, Congruence, and Fixed-Point Laws for Recursion Expressions

This module develops closed and open strong bisimilarity (`ClosedBisim`, `OpenBisim`) on regular
recursion process expressions (`PaperLib.RecursionExpr.RecExpr`), proves equivalence and chart
bisimilarity correspondence, establishes full congruence of `OpenBisim` for all operators
including recursion `μ` and one-hole contexts (`RecContext`), and proves Milner's ACI+0 laws,
`μ`-unfolding, guarded unique fixed-point principles, and unguarded loop elimination.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RecursionExpr.ClosedBisim`, `PaperLib.RecursionExpr.OpenBisim`: closed and open
  strong bisimilarity on `RecExpr A`.
- `PaperLib.RecursionExpr.RecContext`, `PaperLib.RecursionExpr.RecContext.plug`: one-hole
  process contexts and syntactic plugging.

## Main results

- `PaperLib.RecursionExpr.equivalence_closedBisim`,
  `PaperLib.RecursionExpr.equivalence_openBisim`,
  `PaperLib.RecursionExpr.openBisim_iff_closedBisim_of_isClosed`,
  `PaperLib.RecursionExpr.closedBisim_iff_chartOf_labeledBisimilar`,
  `PaperLib.RecursionExpr.closedBisim_iff_chartOf_oneBisimilar`: equivalence properties and
  chart bisimulation correspondence.
- `PaperLib.RecursionExpr.ClosedBisim.pre`, `PaperLib.RecursionExpr.ClosedBisim.sum`,
  `PaperLib.RecursionExpr.OpenBisim.pre`, `PaperLib.RecursionExpr.OpenBisim.sum`,
  `PaperLib.RecursionExpr.OpenBisim.subst`, `PaperLib.RecursionExpr.OpenBisim.mu`,
  `PaperLib.RecursionExpr.OpenBisim.plug`: congruence of closed and open strong bisimilarity.
- `PaperLib.RecursionExpr.openBisim_sum_assoc`, `PaperLib.RecursionExpr.openBisim_sum_comm`,
  `PaperLib.RecursionExpr.openBisim_sum_idem`, `PaperLib.RecursionExpr.openBisim_sum_nil`,
  `PaperLib.RecursionExpr.closedBisim_mu_unfold`, `PaperLib.RecursionExpr.openBisim_mu_unfold`:
  ACI+0 and recursion unfolding laws.
- `PaperLib.RecursionExpr.closedBisim_unique_fix_of_isGuardedAt`,
  `PaperLib.RecursionExpr.openBisim_unique_fix_of_isGuardedAt`,
  `PaperLib.RecursionExpr.openBisim_unique_fix_eq_of_isGuardedAt`: guarded unique fixed points.
- `PaperLib.RecursionExpr.closedBisim_mu_sum_var_zero`,
  `PaperLib.RecursionExpr.openBisim_mu_sum_var_zero`,
  `PaperLib.RecursionExpr.openBisim_mu_var_zero_nil`: unguarded loop elimination.

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Robin Milner, *Communication and Concurrency*, Prentice Hall, 1989, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

namespace RecursionExpr

universe u

/-! ### 1. Closed and Open Strong Bisimilarity and Contexts -/

/-- Closed strong bisimilarity on `RecExpr A`: strong bisimilarity in the operational semantics
LTS `stepLTS`. -/
@[expose] def ClosedBisim {A : Type u} (e₁ e₂ : RecExpr A) : Prop :=
  SetRel.StrongBisim stepLTS e₁ e₂

lemma closedBisim_def {A : Type u} (e₁ e₂ : RecExpr A) :
    ClosedBisim e₁ e₂ = SetRel.StrongBisim stepLTS e₁ e₂ := rfl

@[grind =] theorem closedBisim_iff {A : Type u} {e₁ e₂ : RecExpr A} :
    ClosedBisim e₁ e₂ ↔ SetRel.StrongBisim stepLTS e₁ e₂ := Iff.rfl

@[refl] theorem ClosedBisim.refl {A : Type u} (e : RecExpr A) : ClosedBisim e e :=
  SetRel.StrongBisim.refl stepLTS e

@[symm] theorem ClosedBisim.symm {A : Type u} {e₁ e₂ : RecExpr A} (h : ClosedBisim e₁ e₂) :
    ClosedBisim e₂ e₁ :=
  SetRel.StrongBisim.symm h

@[trans] theorem ClosedBisim.trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁₂ : ClosedBisim e₁ e₂) (h₂₃ : ClosedBisim e₂ e₃) : ClosedBisim e₁ e₃ :=
  SetRel.StrongBisim.trans h₁₂ h₂₃

theorem ClosedBisim.step {A : Type u} {e₁ e₂ e₁' : RecExpr A} {a : A}
    (h : ClosedBisim e₁ e₂) (hstep : Step e₁ a e₁') :
    ∃ e₂', Step e₂ a e₂' ∧ ClosedBisim e₁' e₂' :=
  SetRel.StrongBisim.step h ((mem_stepLTS_iff).mpr hstep)

theorem equivalence_closedBisim {A : Type u} : Equivalence (ClosedBisim (A := A)) :=
  SetRel.equivalence_strongBisim stepLTS

/-- Open strong bisimilarity on `RecExpr A`: `ClosedBisim` under every closing substitution. -/
@[expose] def OpenBisim {A : Type u} (e₁ e₂ : RecExpr A) : Prop :=
  ∀ σ : Nat → RecExpr A, (∀ k, (σ k).IsClosed) → ClosedBisim (e₁.subst σ) (e₂.subst σ)

lemma openBisim_def {A : Type u} (e₁ e₂ : RecExpr A) :
    OpenBisim e₁ e₂ =
      ∀ σ : Nat → RecExpr A, (∀ k, (σ k).IsClosed) → ClosedBisim (e₁.subst σ) (e₂.subst σ) :=
  rfl

@[grind =] theorem openBisim_iff {A : Type u} {e₁ e₂ : RecExpr A} :
    OpenBisim e₁ e₂ ↔
      ∀ σ : Nat → RecExpr A, (∀ k, (σ k).IsClosed) → ClosedBisim (e₁.subst σ) (e₂.subst σ) :=
  Iff.rfl

@[refl] theorem OpenBisim.refl {A : Type u} (e : RecExpr A) : OpenBisim e e :=
  fun _ _ ↦ ClosedBisim.refl _

@[symm] theorem OpenBisim.symm {A : Type u} {e₁ e₂ : RecExpr A} (h : OpenBisim e₁ e₂) :
    OpenBisim e₂ e₁ :=
  fun σ hσ ↦ (h σ hσ).symm

@[trans] theorem OpenBisim.trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁₂ : OpenBisim e₁ e₂) (h₂₃ : OpenBisim e₂ e₃) : OpenBisim e₁ e₃ :=
  fun σ hσ ↦ (h₁₂ σ hσ).trans (h₂₃ σ hσ)

theorem equivalence_openBisim {A : Type u} : Equivalence (OpenBisim (A := A)) :=
  ⟨OpenBisim.refl, OpenBisim.symm, OpenBisim.trans⟩

theorem openBisim_iff_closedBisim_of_isClosed {A : Type u} {e₁ e₂ : RecExpr A}
    (h₁ : e₁.IsClosed) (h₂ : e₂.IsClosed) :
    OpenBisim e₁ e₂ ↔ ClosedBisim e₁ e₂ := by
  constructor
  · intro h
    have hnil := h (fun _ ↦ .nil) (fun _ ↦ RecExpr.isClosed_nil)
    rwa [RecExpr.isClosed_subst h₁, RecExpr.isClosed_subst h₂] at hnil
  · intro h σ _
    rwa [RecExpr.isClosed_subst h₁, RecExpr.isClosed_subst h₂]

theorem closedBisim_iff_chartOf_labeledBisimilar {A : Type u} {e₁ e₂ : RecExpr A} :
    ClosedBisim e₁ e₂ ↔
      SetRel.LabeledBisimilar (chartOf e₁).trans (chartOf e₁).start
        (chartOf e₂).trans (chartOf e₂).start := by
  have h₁ := chartOf_labeledBisimilar e₁
  have h₂ := chartOf_labeledBisimilar e₂
  constructor
  · intro h
    exact h₁.trans ((labeledBisimilar_self_iff_strongBisim.mpr h).trans h₂.symm)
  · intro h
    exact labeledBisimilar_self_iff_strongBisim.mp (h₁.symm.trans (h.trans h₂))

theorem closedBisim_iff_chartOf_oneBisimilar {A : Type u} {e₁ e₂ : RecExpr A} :
    ClosedBisim e₁ e₂ ↔ (chartOf e₁).toOneChart.OneBisimilar (chartOf e₂).toOneChart :=
  closedBisim_iff_chartOf_labeledBisimilar.trans
    (Chart.labeledBisimilar_iff_oneBisimilar (chartOf e₁) (chartOf e₂))

/-- One-hole contexts over regular recursion expressions `RecExpr A`. -/
inductive RecContext (A : Type u) : Type u where
  | hole : RecContext A
  | pre (act : A) (body : RecContext A) : RecContext A
  | sumL (left : RecContext A) (right : RecExpr A) : RecContext A
  | sumR (left : RecExpr A) (right : RecContext A) : RecContext A
  | mu (body : RecContext A) : RecContext A
  deriving DecidableEq

namespace RecContext

variable {A : Type u}

/-- Plugging an expression `e` into the unique hole of context `C`. -/
@[expose] def plug : RecContext A → RecExpr A → RecExpr A
  | .hole, e => e
  | .pre a body, e => .pre a (body.plug e)
  | .sumL left right, e => .sum (left.plug e) right
  | .sumR left right, e => .sum left (right.plug e)
  | .mu body, e => .mu (body.plug e)

theorem plug_def (C : RecContext A) (e : RecExpr A) :
    C.plug e = match C with
      | .hole => e
      | .pre a body => .pre a (body.plug e)
      | .sumL left right => .sum (left.plug e) right
      | .sumR left right => .sum left (right.plug e)
      | .mu body => .mu (body.plug e) := by
  cases C <;> rfl

@[simp, grind =] theorem plug_hole (e : RecExpr A) :
    (RecContext.hole : RecContext A).plug e = e := rfl

@[simp, grind =] theorem plug_pre (a : A) (C : RecContext A) (e : RecExpr A) :
    (RecContext.pre a C).plug e = .pre a (C.plug e) := rfl

@[simp, grind =] theorem plug_sumL (C : RecContext A) (r e : RecExpr A) :
    (RecContext.sumL C r).plug e = .sum (C.plug e) r := rfl

@[simp, grind =] theorem plug_sumR (l : RecExpr A) (C : RecContext A) (e : RecExpr A) :
    (RecContext.sumR l C).plug e = .sum l (C.plug e) := rfl

@[simp, grind =] theorem plug_mu (C : RecContext A) (e : RecExpr A) :
    (RecContext.mu C).plug e = .mu (C.plug e) := rfl

end RecContext

/-! ### 2. Congruence of Closed and Open Strong Bisimilarity -/

private theorem closedBisim_of_step_iff {A : Type u} {p q : RecExpr A}
    (hstep : ∀ a r, Step p a r ↔ Step q a r) : ClosedBisim p q := by
  let R : SetRel (RecExpr A) (RecExpr A) :=
    { x | x.1 = x.2 ∨ (x.1 = p ∧ x.2 = q) ∨ (x.1 = q ∧ x.2 = p) }
  refine ⟨R, ⟨⟨fun u v huv ↦ ?_⟩, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · change u = v ∨ (u = p ∧ v = q) ∨ (u = q ∧ v = p) at huv
    rcases huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro u v huv a u' hu'
    change u = v ∨ (u = p ∧ v = q) ∨ (u = q ∧ v = p) at huv
    rw [mem_stepLTS_iff] at hu'
    rcases huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u', (mem_stepLTS_iff).mpr hu', Or.inl rfl⟩
    · exact ⟨u', (mem_stepLTS_iff).mpr ((hstep a u').mp hu'), Or.inl rfl⟩
    · exact ⟨u', (mem_stepLTS_iff).mpr ((hstep a u').mpr hu'), Or.inl rfl⟩

theorem ClosedBisim.pre {A : Type u} (a : A) {e₁ e₂ : RecExpr A}
    (h : ClosedBisim e₁ e₂) : ClosedBisim (.pre a e₁) (.pre a e₂) := by
  let R : SetRel (RecExpr A) (RecExpr A) :=
    SetRel.strongBisimRel stepLTS ∪
      { x | (x.1 = .pre a e₁ ∧ x.2 = .pre a e₂) ∨ (x.1 = .pre a e₂ ∧ x.2 = .pre a e₁) }
  refine ⟨R, ⟨⟨fun u v huv ↦ ?_⟩, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · change (u, v) ∈ SetRel.strongBisimRel stepLTS ∨
      (u = .pre a e₁ ∧ v = .pre a e₂) ∨ (u = .pre a e₂ ∧ v = .pre a e₁) at huv
    rcases huv with huv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (ClosedBisim.symm huv)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro u v huv b u' hu'
    change (u, v) ∈ SetRel.strongBisimRel stepLTS ∨
      (u = .pre a e₁ ∧ v = .pre a e₂) ∨ (u = .pre a e₂ ∧ v = .pre a e₁) at huv
    rw [mem_stepLTS_iff] at hu'
    rcases huv with huv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have huv' : ClosedBisim u v := huv
      obtain ⟨v', hv', huv''⟩ := huv'.step hu'
      exact ⟨v', (mem_stepLTS_iff).mpr hv', Or.inl huv''⟩
    · rcases (step_pre_iff a e₁ b u').mp hu' with ⟨rfl, rfl⟩
      exact ⟨e₂, (mem_stepLTS_iff).mpr (.pre b e₂), Or.inl h⟩
    · rcases (step_pre_iff a e₂ b u').mp hu' with ⟨rfl, rfl⟩
      exact ⟨e₁, (mem_stepLTS_iff).mpr (.pre b e₁), Or.inl h.symm⟩

theorem ClosedBisim.sum {A : Type u} {e₁ e₂ f₁ f₂ : RecExpr A}
    (he : ClosedBisim e₁ e₂) (hf : ClosedBisim f₁ f₂) :
    ClosedBisim (.sum e₁ f₁) (.sum e₂ f₂) := by
  let R : SetRel (RecExpr A) (RecExpr A) :=
    SetRel.strongBisimRel stepLTS ∪
      { x | (x.1 = .sum e₁ f₁ ∧ x.2 = .sum e₂ f₂) ∨ (x.1 = .sum e₂ f₂ ∧ x.2 = .sum e₁ f₁) }
  refine ⟨R, ⟨⟨fun u v huv ↦ ?_⟩, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · change (u, v) ∈ SetRel.strongBisimRel stepLTS ∨
      (u = .sum e₁ f₁ ∧ v = .sum e₂ f₂) ∨ (u = .sum e₂ f₂ ∧ v = .sum e₁ f₁) at huv
    rcases huv with huv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (ClosedBisim.symm huv)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro u v huv a u' hu'
    change (u, v) ∈ SetRel.strongBisimRel stepLTS ∨
      (u = .sum e₁ f₁ ∧ v = .sum e₂ f₂) ∨ (u = .sum e₂ f₂ ∧ v = .sum e₁ f₁) at huv
    rw [mem_stepLTS_iff] at hu'
    rcases huv with huv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have huv' : ClosedBisim u v := huv
      obtain ⟨v', hv', huv''⟩ := huv'.step hu'
      exact ⟨v', (mem_stepLTS_iff).mpr hv', Or.inl huv''⟩
    · rcases (step_sum_iff e₁ f₁ a u').mp hu' with hstep | hstep
      · obtain ⟨e₂', he₂', hbis⟩ := he.step hstep
        exact ⟨e₂', (mem_stepLTS_iff).mpr (.sumL he₂'), Or.inl hbis⟩
      · obtain ⟨f₂', hf₂', hbis⟩ := hf.step hstep
        exact ⟨f₂', (mem_stepLTS_iff).mpr (.sumR hf₂'), Or.inl hbis⟩
    · rcases (step_sum_iff e₂ f₂ a u').mp hu' with hstep | hstep
      · obtain ⟨e₁', he₁', hbis⟩ := he.symm.step hstep
        exact ⟨e₁', (mem_stepLTS_iff).mpr (.sumL he₁'), Or.inl hbis⟩
      · obtain ⟨f₁', hf₁', hbis⟩ := hf.symm.step hstep
        exact ⟨f₁', (mem_stepLTS_iff).mpr (.sumR hf₁'), Or.inl hbis⟩

theorem OpenBisim.pre {A : Type u} (a : A) {e₁ e₂ : RecExpr A}
    (h : OpenBisim e₁ e₂) : OpenBisim (.pre a e₁) (.pre a e₂) := by
  intro σ hσ
  simpa [RecExpr.subst_pre] using ClosedBisim.pre a (h σ hσ)

theorem OpenBisim.sum {A : Type u} {e₁ e₂ f₁ f₂ : RecExpr A}
    (he : OpenBisim e₁ e₂) (hf : OpenBisim f₁ f₂) :
    OpenBisim (.sum e₁ f₁) (.sum e₂ f₂) := by
  intro σ hσ
  simpa [RecExpr.subst_sum] using ClosedBisim.sum (he σ hσ) (hf σ hσ)

private theorem exists_isClosedAt {A : Type u} : ∀ e : RecExpr A, ∃ n, e.IsClosedAt n
  | .nil => ⟨0, trivial⟩
  | .var k => ⟨k + 1, Nat.lt_succ_self k⟩
  | .pre _ body => exists_isClosedAt body
  | .sum left right => by
    obtain ⟨n₁, h₁⟩ := exists_isClosedAt left
    obtain ⟨n₂, h₂⟩ := exists_isClosedAt right
    exact ⟨max n₁ n₂, h₁.mono (Nat.le_max_left _ _), h₂.mono (Nat.le_max_right _ _)⟩
  | .mu body => by
    obtain ⟨n, h⟩ := exists_isClosedAt body
    exact ⟨n, h.mono (Nat.le_succ n)⟩

private theorem isClosed_subst_of_forall_isClosed {A : Type u} {τ : Nat → RecExpr A}
    (hτ : ∀ k, (τ k).IsClosed) (e : RecExpr A) : (e.subst τ).IsClosed := by
  obtain ⟨n, hn⟩ := exists_isClosedAt e
  exact RecExpr.isClosedAt_subst (fun k _ ↦ hτ k) hn

theorem OpenBisim.subst {A : Type u} (σ : Nat → RecExpr A) {e₁ e₂ : RecExpr A}
    (h : OpenBisim e₁ e₂) : OpenBisim (e₁.subst σ) (e₂.subst σ) := by
  intro τ hτ
  rw [RecExpr.subst_subst, RecExpr.subst_subst]
  exact h (fun k ↦ (σ k).subst τ) (fun k ↦ isClosed_subst_of_forall_isClosed hτ (σ k))

private theorem subst_liftSubst_subst0 {A : Type u} (τ : Nat → RecExpr A)
    (e G : RecExpr A) :
    (e.subst (liftSubst τ)).subst0 G =
      e.subst (fun k ↦ match k with | 0 => G | j + 1 => τ j) := by
  rw [RecExpr.subst0_def, RecExpr.subst_subst]
  congr 1
  funext k
  cases k with
  | zero => rfl
  | succ j =>
    rw [liftSubst_succ]
    exact RecExpr.subst0_rename_succ G (τ j)

private theorem isClosed_mu_subst_liftSubst {A : Type u} {τ : Nat → RecExpr A}
    (hτ : ∀ k, (τ k).IsClosed) (e : RecExpr A) :
    (RecExpr.mu (e.subst (liftSubst τ))).IsClosed := by
  obtain ⟨n, hn⟩ := exists_isClosedAt e
  refine RecExpr.isClosedAt_subst (fun k _ ↦ ?_) hn
  cases k with
  | zero => exact Nat.zero_lt_one
  | succ j =>
    rw [liftSubst_succ]
    exact RecExpr.isClosedAt_rename (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (hτ j)

private theorem openBisim_mu_core {A : Type u} {F₁ F₂ : RecExpr A}
    (hstep₁₂ : ∀ G : RecExpr A, G.IsClosed → ClosedBisim (F₁.subst0 G) (F₂.subst0 G))
    (h₂closed : (RecExpr.mu F₂).IsClosed) :
    ∀ {x : RecExpr A} {a : A} {P' : RecExpr A}, Step x a P' →
      ∀ H : RecExpr A, x = H.subst0 (.mu F₁) →
        ∃ Q' : RecExpr A, Step (H.subst0 (.mu F₂)) a Q' ∧
          ∃ H' : RecExpr A,
            ClosedBisim P' (H'.subst0 (.mu F₁)) ∧ ClosedBisim Q' (H'.subst0 (.mu F₂)) := by
  intro x a P' hstep
  induction hstep with
  | pre b body =>
    intro H heq
    cases H with
    | nil | sum _ _ | mu _ =>
      rw [RecExpr.subst0_def] at heq; simp at heq
    | var k =>
      cases k with
      | zero | succ _ => simp at heq
    | pre c H₁ =>
      simp only [RecExpr.subst0_pre, RecExpr.pre.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨H₁.subst0 (.mu F₂), .pre b _, H₁, ClosedBisim.refl _, ClosedBisim.refl _⟩
  | sumL _ ih =>
    intro H heq
    cases H with
    | nil | pre _ _ | mu _ =>
      rw [RecExpr.subst0_def] at heq; simp at heq
    | var k =>
      cases k with
      | zero | succ _ => simp at heq
    | sum H₁ H₂ =>
      simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨Q', hQ', H', hP', hQ''⟩ := ih H₁ rfl
      exact ⟨Q', .sumL hQ', H', hP', hQ''⟩
  | sumR _ ih =>
    intro H heq
    cases H with
    | nil | pre _ _ | mu _ =>
      rw [RecExpr.subst0_def] at heq; simp at heq
    | var k =>
      cases k with
      | zero | succ _ => simp at heq
    | sum H₁ H₂ =>
      simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨Q', hQ', H', hP', hQ''⟩ := ih H₂ rfl
      exact ⟨Q', .sumR hQ', H', hP', hQ''⟩
  | @mu body _ _ _ ih =>
    intro H heq
    cases H with
    | nil | pre _ _ | sum _ _ =>
      rw [RecExpr.subst0_def] at heq; simp at heq
    | var k =>
      cases k with
      | zero =>
        simp only [RecExpr.subst0_var_zero] at heq
        have hbody : body = F₁ := RecExpr.mu.inj heq
        rw [hbody] at ih
        obtain ⟨Q'', hQ'', H', hP', hQ''H⟩ := ih F₁ rfl
        have hbis : ClosedBisim (F₁.subst0 (.mu F₂)) (F₂.subst0 (.mu F₂)) :=
          hstep₁₂ (.mu F₂) h₂closed
        obtain ⟨Q', hQ', hQ''Q'⟩ := hbis.step hQ''
        exact ⟨Q', .mu hQ', H', hP', hQ''Q'.symm.trans hQ''H⟩
      | succ _ => simp at heq
    | mu H₁ =>
      rw [RecExpr.subst0_def, RecExpr.subst_mu] at heq
      simp only [RecExpr.mu.injEq] at heq
      subst heq
      let σ₁ : Nat → RecExpr A := fun k ↦ match k with | 0 => .mu F₁ | j + 1 => .var j
      let σ₂ : Nat → RecExpr A := fun k ↦ match k with | 0 => .mu F₂ | j + 1 => .var j
      have hsub₁ : (H₁.subst (liftSubst σ₁)).subst0 (.mu (H₁.subst (liftSubst σ₁))) =
          (H₁.subst0 (.mu H₁)).subst0 (.mu F₁) := by
        rw [RecExpr.subst0_def, ← RecExpr.subst_mu σ₁ H₁]
        exact RecExpr.subst_subst0 σ₁ H₁ (.mu H₁)
      obtain ⟨Q', hQ', H', hP', hQ''⟩ := ih (H₁.subst0 (.mu H₁)) hsub₁
      have hsub₂ : (H₁.subst0 (.mu H₁)).subst0 (.mu F₂) =
          (H₁.subst (liftSubst σ₂)).subst0 (.mu (H₁.subst (liftSubst σ₂))) := by
        rw [RecExpr.subst0_def, ← RecExpr.subst_mu σ₂ H₁]
        exact (RecExpr.subst_subst0 σ₂ H₁ (.mu H₁)).symm
      rw [hsub₂] at hQ'
      exact ⟨Q', .mu hQ', H', hP', hQ''⟩

theorem OpenBisim.mu {A : Type u} {e₁ e₂ : RecExpr A}
    (h : OpenBisim e₁ e₂) : OpenBisim (.mu e₁) (.mu e₂) := by
  intro τ hτ
  let F₁ := e₁.subst (liftSubst τ)
  let F₂ := e₂.subst (liftSubst τ)
  have h12 : ∀ G : RecExpr A, G.IsClosed → ClosedBisim (F₁.subst0 G) (F₂.subst0 G) := by
    intro G hG
    rw [subst_liftSubst_subst0, subst_liftSubst_subst0]
    refine h (fun k ↦ match k with | 0 => G | j + 1 => τ j) (fun k ↦ ?_)
    cases k with
    | zero => exact hG
    | succ j => exact hτ j
  have h21 : ∀ G : RecExpr A, G.IsClosed → ClosedBisim (F₂.subst0 G) (F₁.subst0 G) :=
    fun G hG ↦ (h12 G hG).symm
  have hc₁ : (RecExpr.mu F₁).IsClosed := isClosed_mu_subst_liftSubst hτ e₁
  have hc₂ : (RecExpr.mu F₂).IsClosed := isClosed_mu_subst_liftSubst hτ e₂
  let R : SetRel (RecExpr A) (RecExpr A) := { p | ∃ H : RecExpr A,
    (ClosedBisim p.1 (H.subst0 (.mu F₁)) ∧ ClosedBisim p.2 (H.subst0 (.mu F₂))) ∨
    (ClosedBisim p.1 (H.subst0 (.mu F₂)) ∧ ClosedBisim p.2 (H.subst0 (.mu F₁))) }
  refine ⟨R, ⟨⟨fun u v huv ↦ ?_⟩, ?_⟩,
    ⟨.var 0, Or.inl ⟨ClosedBisim.refl _, ClosedBisim.refl _⟩⟩⟩
  · change ∃ H : RecExpr A,
      (ClosedBisim u (H.subst0 (.mu F₁)) ∧ ClosedBisim v (H.subst0 (.mu F₂))) ∨
      (ClosedBisim u (H.subst0 (.mu F₂)) ∧ ClosedBisim v (H.subst0 (.mu F₁))) at huv
    rcases huv with ⟨H, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨H, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨H, Or.inl ⟨h2, h1⟩⟩
  · rintro P Q hPQ a P' hstep
    change ∃ H : RecExpr A,
      (ClosedBisim P (H.subst0 (.mu F₁)) ∧ ClosedBisim Q (H.subst0 (.mu F₂))) ∨
      (ClosedBisim P (H.subst0 (.mu F₂)) ∧ ClosedBisim Q (H.subst0 (.mu F₁))) at hPQ
    rw [mem_stepLTS_iff] at hstep
    rcases hPQ with ⟨H, ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩
    · obtain ⟨P₁, hP₁, hPP₁⟩ := hP.step hstep
      obtain ⟨Q₁, hQ₁, H', hP'₁, hQ₁'⟩ := openBisim_mu_core h12 hc₂ hP₁ H rfl
      obtain ⟨Q', hQ', hQ₁Q'⟩ := hQ.symm.step hQ₁
      exact ⟨Q', (mem_stepLTS_iff).mpr hQ', ⟨H', Or.inl ⟨hPP₁.trans hP'₁, hQ₁Q'.symm.trans hQ₁'⟩⟩⟩
    · obtain ⟨P₁, hP₁, hPP₁⟩ := hP.step hstep
      obtain ⟨Q₁, hQ₁, H', hP'₁, hQ₁'⟩ := openBisim_mu_core h21 hc₁ hP₁ H rfl
      obtain ⟨Q', hQ', hQ₁Q'⟩ := hQ.symm.step hQ₁
      exact ⟨Q', (mem_stepLTS_iff).mpr hQ', ⟨H', Or.inr ⟨hPP₁.trans hP'₁, hQ₁Q'.symm.trans hQ₁'⟩⟩⟩

theorem OpenBisim.plug {A : Type u} (C : RecContext A) {e₁ e₂ : RecExpr A}
    (h : OpenBisim e₁ e₂) : OpenBisim (C.plug e₁) (C.plug e₂) := by
  induction C with
  | hole => exact h
  | pre a body ih => exact OpenBisim.pre a ih
  | sumL left right ih => exact OpenBisim.sum ih (OpenBisim.refl right)
  | sumR left right ih => exact OpenBisim.sum (OpenBisim.refl left) ih
  | mu body ih => exact OpenBisim.mu ih

/-! ### 3. ACI+0, Unfolding, Guarded Unique Fixed Points, and Unguarded Elimination -/

theorem openBisim_sum_assoc {A : Type u} (e₁ e₂ e₃ : RecExpr A) :
    OpenBisim (.sum (.sum e₁ e₂) e₃) (.sum e₁ (.sum e₂ e₃)) := by
  intro σ _
  refine closedBisim_of_step_iff (fun a r ↦ ?_)
  simp [RecExpr.subst_sum, step_sum_iff, or_assoc]

theorem openBisim_sum_comm {A : Type u} (e₁ e₂ : RecExpr A) :
    OpenBisim (.sum e₁ e₂) (.sum e₂ e₁) := by
  intro σ _
  refine closedBisim_of_step_iff (fun a r ↦ ?_)
  simp [RecExpr.subst_sum, step_sum_iff, or_comm]

theorem openBisim_sum_idem {A : Type u} (e : RecExpr A) :
    OpenBisim (.sum e e) e := by
  intro σ _
  refine closedBisim_of_step_iff (fun a r ↦ ?_)
  simp [RecExpr.subst_sum, step_sum_iff]

theorem openBisim_sum_nil {A : Type u} (e : RecExpr A) :
    OpenBisim (.sum e .nil) e := by
  intro σ _
  refine closedBisim_of_step_iff (fun a r ↦ ?_)
  simp [RecExpr.subst_sum, step_sum_iff]

theorem closedBisim_mu_unfold {A : Type u} (e : RecExpr A) :
    ClosedBisim (.mu e) (e.subst0 (.mu e)) :=
  closedBisim_of_step_iff (fun a r ↦ step_mu_unfold_iff e a r)

theorem openBisim_mu_unfold {A : Type u} (e : RecExpr A) :
    OpenBisim (.mu e) (e.subst0 (.mu e)) := by
  intro σ _
  rw [RecExpr.subst_mu, ← RecExpr.subst_subst0 σ e (.mu e), ← RecExpr.subst_mu]
  exact closedBisim_mu_unfold (e.subst (liftSubst σ))

theorem closedBisim_unique_fix_of_isGuardedAt {A : Type u} {E F₁ F₂ : RecExpr A}
    (hE : E.IsGuardedAt 0)
    (h₁ : ClosedBisim F₁ (E.subst0 F₁))
    (h₂ : ClosedBisim F₂ (E.subst0 F₂)) :
    ClosedBisim F₁ F₂ := by
  let R : SetRel (RecExpr A) (RecExpr A) := { p | ∃ H : RecExpr A,
    (ClosedBisim p.1 (H.subst0 F₁) ∧ ClosedBisim p.2 (H.subst0 F₂)) ∨
    (ClosedBisim p.1 (H.subst0 F₂) ∧ ClosedBisim p.2 (H.subst0 F₁)) }
  refine ⟨R, ⟨⟨fun u v huv ↦ ?_⟩, ?_⟩,
    ⟨.var 0, Or.inl ⟨ClosedBisim.refl _, ClosedBisim.refl _⟩⟩⟩
  · change ∃ H : RecExpr A,
      (ClosedBisim u (H.subst0 F₁) ∧ ClosedBisim v (H.subst0 F₂)) ∨
      (ClosedBisim u (H.subst0 F₂) ∧ ClosedBisim v (H.subst0 F₁)) at huv
    rcases huv with ⟨H, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨H, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨H, Or.inl ⟨h2, h1⟩⟩
  · rintro P Q hPQ a P' hstep
    change ∃ H : RecExpr A,
      (ClosedBisim P (H.subst0 F₁) ∧ ClosedBisim Q (H.subst0 F₂)) ∨
      (ClosedBisim P (H.subst0 F₂) ∧ ClosedBisim Q (H.subst0 F₁)) at hPQ
    rw [mem_stepLTS_iff] at hstep
    rcases hPQ with ⟨H, ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩
    · obtain ⟨P₁, hP₁, hPP₁⟩ := hP.step hstep
      rcases (step_subst0_iff F₁ H a P₁).mp hP₁ with ⟨H', hH', rfl⟩ | ⟨hng, hF₁⟩
      · have hH'₂ : Step (H.subst0 F₂) a (H'.subst0 F₂) :=
          (step_subst0_iff F₂ H a (H'.subst0 F₂)).mpr (Or.inl ⟨H', hH', rfl⟩)
        obtain ⟨Q', hQ', hbisQ⟩ := hQ.symm.step hH'₂
        exact ⟨Q', (mem_stepLTS_iff).mpr hQ', ⟨H', Or.inl ⟨hPP₁, hbisQ.symm⟩⟩⟩
      · obtain ⟨P₂, hP₂, hP₁₂⟩ := h₁.step hF₁
        rcases (step_subst0_iff F₁ E a P₂).mp hP₂ with ⟨E', hE', rfl⟩ | ⟨hngE, _⟩
        · have hE'₂ : Step (E.subst0 F₂) a (E'.subst0 F₂) :=
            (step_subst0_iff F₂ E a (E'.subst0 F₂)).mpr (Or.inl ⟨E', hE', rfl⟩)
          obtain ⟨Q₂, hQ₂, hE'Q₂⟩ := h₂.symm.step hE'₂
          have hHF₂ : Step (H.subst0 F₂) a Q₂ :=
            (step_subst0_iff F₂ H a Q₂).mpr (Or.inr ⟨hng, hQ₂⟩)
          obtain ⟨Q', hQ', hQ₂Q'⟩ := hQ.symm.step hHF₂
          exact ⟨Q', (mem_stepLTS_iff).mpr hQ',
            ⟨E', Or.inl ⟨hPP₁.trans hP₁₂, (hE'Q₂.trans hQ₂Q').symm⟩⟩⟩
        · exact absurd hE hngE
    · obtain ⟨P₁, hP₁, hPP₁⟩ := hP.step hstep
      rcases (step_subst0_iff F₂ H a P₁).mp hP₁ with ⟨H', hH', rfl⟩ | ⟨hng, hF₂⟩
      · have hH'₁ : Step (H.subst0 F₁) a (H'.subst0 F₁) :=
          (step_subst0_iff F₁ H a (H'.subst0 F₁)).mpr (Or.inl ⟨H', hH', rfl⟩)
        obtain ⟨Q', hQ', hbisQ⟩ := hQ.symm.step hH'₁
        exact ⟨Q', (mem_stepLTS_iff).mpr hQ', ⟨H', Or.inr ⟨hPP₁, hbisQ.symm⟩⟩⟩
      · obtain ⟨P₂, hP₂, hP₁₂⟩ := h₂.step hF₂
        rcases (step_subst0_iff F₂ E a P₂).mp hP₂ with ⟨E', hE', rfl⟩ | ⟨hngE, _⟩
        · have hE'₁ : Step (E.subst0 F₁) a (E'.subst0 F₁) :=
            (step_subst0_iff F₁ E a (E'.subst0 F₁)).mpr (Or.inl ⟨E', hE', rfl⟩)
          obtain ⟨Q₂, hQ₂, hE'Q₂⟩ := h₁.symm.step hE'₁
          have hHF₁ : Step (H.subst0 F₁) a Q₂ :=
            (step_subst0_iff F₁ H a Q₂).mpr (Or.inr ⟨hng, hQ₂⟩)
          obtain ⟨Q', hQ', hQ₂Q'⟩ := hQ.symm.step hHF₁
          exact ⟨Q', (mem_stepLTS_iff).mpr hQ',
            ⟨E', Or.inr ⟨hPP₁.trans hP₁₂, (hE'Q₂.trans hQ₂Q').symm⟩⟩⟩
        · exact absurd hE hngE

theorem openBisim_unique_fix_of_isGuardedAt {A : Type u} {E F : RecExpr A}
    (hE : E.IsGuardedAt 0) (hF : OpenBisim F (E.subst0 F)) :
    OpenBisim F (.mu E) := by
  intro σ hσ
  have hEσ : (E.subst (liftSubst σ)).IsGuardedAt 0 := by
    refine RecExpr.isGuardedAt_subst (fun j hj ↦ ?_) hE
    cases j with
    | zero => exact absurd rfl hj
    | succ m =>
      rw [liftSubst_succ]
      exact RecExpr.isGuardedAt_rename_succ (σ m)
  have hFσ : ClosedBisim (F.subst σ) ((E.subst (liftSubst σ)).subst0 (F.subst σ)) := by
    rw [RecExpr.subst_subst0]
    exact hF σ hσ
  have hμσ : ClosedBisim ((RecExpr.mu E).subst σ)
      ((E.subst (liftSubst σ)).subst0 ((RecExpr.mu E).subst σ)) := by
    rw [RecExpr.subst_mu]
    exact closedBisim_mu_unfold (E.subst (liftSubst σ))
  exact closedBisim_unique_fix_of_isGuardedAt hEσ hFσ hμσ

theorem openBisim_unique_fix_eq_of_isGuardedAt {A : Type u} {E F₁ F₂ : RecExpr A}
    (hE : E.IsGuardedAt 0)
    (h₁ : OpenBisim F₁ (E.subst0 F₁))
    (h₂ : OpenBisim F₂ (E.subst0 F₂)) :
    OpenBisim F₁ F₂ :=
  (openBisim_unique_fix_of_isGuardedAt hE h₁).trans
    (openBisim_unique_fix_of_isGuardedAt hE h₂).symm

private theorem mu_sum_var_zero_core {A : Type u} (E : RecExpr A) :
    let L := RecExpr.mu (.sum (.var 0) E)
    let R := RecExpr.mu E
    ∀ {x : RecExpr A} {a : A} {P' : RecExpr A}, Step x a P' →
      ∀ H : RecExpr A,
        (x = H.subst0 L → ∃ Q', Step (H.subst0 R) a Q' ∧
          ∃ H' : RecExpr A, (P' = H'.subst0 L ∧ Q' = H'.subst0 R) ∨
            (P' = H'.subst0 R ∧ Q' = H'.subst0 L)) ∧
        (x = H.subst0 R → ∃ Q', Step (H.subst0 L) a Q' ∧
          ∃ H' : RecExpr A, (P' = H'.subst0 L ∧ Q' = H'.subst0 R) ∨
            (P' = H'.subst0 R ∧ Q' = H'.subst0 L)) := by
  intro L R x a P' hstep
  induction hstep with
  | pre b body =>
    intro H
    constructor
    · intro heq
      cases H with
      | nil | sum _ _ | mu _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k => cases k with | zero | succ _ => simp at heq
      | pre c H₁ =>
        simp only [RecExpr.subst0_pre, RecExpr.pre.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨H₁.subst0 R, .pre b _, H₁, Or.inl ⟨rfl, rfl⟩⟩
    · intro heq
      cases H with
      | nil | sum _ _ | mu _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k => cases k with | zero | succ _ => simp at heq
      | pre c H₁ =>
        simp only [RecExpr.subst0_pre, RecExpr.pre.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨H₁.subst0 L, .pre b _, H₁, Or.inr ⟨rfl, rfl⟩⟩
  | sumL _ ih =>
    intro H
    constructor
    · intro heq
      cases H with
      | nil | pre _ _ | mu _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k => cases k with | zero | succ _ => simp at heq
      | sum H₁ H₂ =>
        simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨Q', hQ', H', hEq⟩ := (ih H₁).1 rfl
        exact ⟨Q', .sumL hQ', H', hEq⟩
    · intro heq
      cases H with
      | nil | pre _ _ | mu _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k => cases k with | zero | succ _ => simp at heq
      | sum H₁ H₂ =>
        simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨Q', hQ', H', hEq⟩ := (ih H₁).2 rfl
        exact ⟨Q', .sumL hQ', H', hEq⟩
  | sumR _ ih =>
    intro H
    constructor
    · intro heq
      cases H with
      | nil | pre _ _ | mu _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k => cases k with | zero | succ _ => simp at heq
      | sum H₁ H₂ =>
        simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨Q', hQ', H', hEq⟩ := (ih H₂).1 rfl
        exact ⟨Q', .sumR hQ', H', hEq⟩
    · intro heq
      cases H with
      | nil | pre _ _ | mu _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k => cases k with | zero | succ _ => simp at heq
      | sum H₁ H₂ =>
        simp only [RecExpr.subst0_sum, RecExpr.sum.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨Q', hQ', H', hEq⟩ := (ih H₂).2 rfl
        exact ⟨Q', .sumR hQ', H', hEq⟩
  | @mu body _ _ _ ih =>
    intro H
    constructor
    · intro heq
      cases H with
      | nil | pre _ _ | sum _ _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k =>
        cases k with
        | zero =>
          simp only [RecExpr.subst0_var_zero] at heq
          have hbody : body = .sum (.var 0) E := RecExpr.mu.inj heq
          subst hbody
          obtain ⟨Q', hQ', H', hEq⟩ := (ih (.sum (.var 0) E)).1 rfl
          simp only [RecExpr.subst0_sum, RecExpr.subst0_var_zero] at hQ'
          rcases (step_sum_iff R (E.subst0 R) _ Q').mp hQ' with hR | hER
          · exact ⟨Q', hR, H', hEq⟩
          · exact ⟨Q', .mu hER, H', hEq⟩
        | succ _ => simp at heq
      | mu H₁ =>
        rw [RecExpr.subst0_def, RecExpr.subst_mu] at heq
        simp only [RecExpr.mu.injEq] at heq
        subst heq
        let σL : Nat → RecExpr A := fun k ↦ match k with | 0 => L | j + 1 => .var j
        let σR : Nat → RecExpr A := fun k ↦ match k with | 0 => R | j + 1 => .var j
        have hsubL : (H₁.subst (liftSubst σL)).subst0 (.mu (H₁.subst (liftSubst σL))) =
            (H₁.subst0 (.mu H₁)).subst0 L := by
          rw [RecExpr.subst0_def, ← RecExpr.subst_mu σL H₁]
          exact RecExpr.subst_subst0 σL H₁ (.mu H₁)
        obtain ⟨Q', hQ', H', hEq⟩ := (ih (H₁.subst0 (.mu H₁))).1 hsubL
        have hsubR : (H₁.subst0 (.mu H₁)).subst0 R =
            (H₁.subst (liftSubst σR)).subst0 (.mu (H₁.subst (liftSubst σR))) := by
          rw [RecExpr.subst0_def, ← RecExpr.subst_mu σR H₁]
          exact (RecExpr.subst_subst0 σR H₁ (.mu H₁)).symm
        rw [hsubR] at hQ'
        exact ⟨Q', .mu hQ', H', hEq⟩
    · intro heq
      cases H with
      | nil | pre _ _ | sum _ _ => rw [RecExpr.subst0_def] at heq; simp at heq
      | var k =>
        cases k with
        | zero =>
          simp only [RecExpr.subst0_var_zero] at heq
          have hbody : body = E := RecExpr.mu.inj heq
          rw [hbody] at ih
          obtain ⟨Q', hQ', H', hEq⟩ := (ih E).2 rfl
          exact ⟨Q', .mu (.sumR hQ'), H', hEq⟩
        | succ _ => simp at heq
      | mu H₁ =>
        rw [RecExpr.subst0_def, RecExpr.subst_mu] at heq
        simp only [RecExpr.mu.injEq] at heq
        subst heq
        let σR : Nat → RecExpr A := fun k ↦ match k with | 0 => R | j + 1 => .var j
        let σL : Nat → RecExpr A := fun k ↦ match k with | 0 => L | j + 1 => .var j
        have hsubR : (H₁.subst (liftSubst σR)).subst0 (.mu (H₁.subst (liftSubst σR))) =
            (H₁.subst0 (.mu H₁)).subst0 R := by
          rw [RecExpr.subst0_def, ← RecExpr.subst_mu σR H₁]
          exact RecExpr.subst_subst0 σR H₁ (.mu H₁)
        obtain ⟨Q', hQ', H', hEq⟩ := (ih (H₁.subst0 (.mu H₁))).2 hsubR
        have hsubL : (H₁.subst0 (.mu H₁)).subst0 L =
            (H₁.subst (liftSubst σL)).subst0 (.mu (H₁.subst (liftSubst σL))) := by
          rw [RecExpr.subst0_def, ← RecExpr.subst_mu σL H₁]
          exact (RecExpr.subst_subst0 σL H₁ (.mu H₁)).symm
        rw [hsubL] at hQ'
        exact ⟨Q', .mu hQ', H', hEq⟩

theorem closedBisim_mu_sum_var_zero {A : Type u} (E : RecExpr A) :
    ClosedBisim (.mu (.sum (.var 0) E)) (.mu E) := by
  let L := RecExpr.mu (.sum (.var 0) E)
  let Rexp := RecExpr.mu E
  let B : SetRel (RecExpr A) (RecExpr A) := { p | ∃ H : RecExpr A,
    (p.1 = H.subst0 L ∧ p.2 = H.subst0 Rexp) ∨
    (p.1 = H.subst0 Rexp ∧ p.2 = H.subst0 L) }
  refine ⟨B, ⟨⟨fun u v huv ↦ ?_⟩, ?_⟩, ⟨.var 0, Or.inl ⟨rfl, rfl⟩⟩⟩
  · change ∃ H : RecExpr A,
      (u = H.subst0 L ∧ v = H.subst0 Rexp) ∨ (u = H.subst0 Rexp ∧ v = H.subst0 L) at huv
    rcases huv with ⟨H, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨H, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨H, Or.inl ⟨h2, h1⟩⟩
  · rintro P Q hPQ a P' hstep
    change ∃ H : RecExpr A,
      (P = H.subst0 L ∧ Q = H.subst0 Rexp) ∨ (P = H.subst0 Rexp ∧ Q = H.subst0 L) at hPQ
    rw [mem_stepLTS_iff] at hstep
    rcases hPQ with ⟨H, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨Q', hQ', hB⟩ := (mu_sum_var_zero_core E hstep H).1 rfl
      exact ⟨Q', (mem_stepLTS_iff).mpr hQ', hB⟩
    · obtain ⟨Q', hQ', hB⟩ := (mu_sum_var_zero_core E hstep H).2 rfl
      exact ⟨Q', (mem_stepLTS_iff).mpr hQ', hB⟩

theorem openBisim_mu_sum_var_zero {A : Type u} (E : RecExpr A) :
    OpenBisim (.mu (.sum (.var 0) E)) (.mu E) := by
  intro σ _
  simpa [RecExpr.subst_mu, RecExpr.subst_sum, liftSubst_zero] using
    closedBisim_mu_sum_var_zero (E.subst (liftSubst σ))

theorem openBisim_mu_var_zero_nil {A : Type u} :
    OpenBisim (RecExpr.mu (.var 0) : RecExpr A) .nil := by
  have h1 : OpenBisim (RecExpr.mu (.var 0) : RecExpr A) (.mu (.sum (.var 0) .nil)) :=
    OpenBisim.mu (openBisim_sum_nil (.var 0)).symm
  have h2 : OpenBisim (RecExpr.mu (.sum (.var 0) .nil) : RecExpr A) (.mu .nil) :=
    openBisim_mu_sum_var_zero .nil
  have h3 : OpenBisim (RecExpr.mu (.nil : RecExpr A)) .nil := by
    simpa [RecExpr.subst0_nil] using openBisim_mu_unfold (RecExpr.nil : RecExpr A)
  exact h1.trans (h2.trans h3)

section Witnesses

private theorem exists_nontrivial_openBisim_and_nonbisim :
    ∃ (e₁ e₂ e₃ : RecExpr Bool),
      OpenBisim e₁ e₂ ∧ ¬ ClosedBisim e₁ e₃ := by
  refine ⟨.mu (.sum (.var 0) (.sum (.pre true (.var 0)) (.pre false .nil))),
    .mu (.sum (.pre true (.var 0)) (.pre false .nil)), .nil,
    openBisim_mu_sum_var_zero (.sum (.pre true (.var 0)) (.pre false .nil)), ?_⟩
  intro h
  have hstep : Step
      (RecExpr.mu (.sum (.var 0) (.sum (.pre true (.var 0)) (.pre false .nil))))
      true
      (RecExpr.mu (.sum (.var 0) (.sum (.pre true (.var 0)) (.pre false .nil)))) :=
    Step.mu (Step.sumR (Step.sumL (Step.pre true _)))
  obtain ⟨e₃', he₃', _⟩ := h.step hstep
  exact not_step_nil true e₃' he₃'

end Witnesses

end RecursionExpr

end PaperLib
