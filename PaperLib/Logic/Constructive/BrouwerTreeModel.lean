module

public import PaperLib.Logic.Constructive.BrouwerTree

/-!
# Set-Theoretic Quotient Model of Brouwer Tree Ordinals

This module constructs an explicit type `Constructive.Brw` witnessing `Constructive.BrouwerTree`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `Constructive.RawBrw`: raw countable well-ordered tree syntax with constructors `zero`, `succ`,
  `lim`;
- `Constructive.RawLe`: inductively generated partial order on `RawBrw`;
- `Constructive.RawBrw.IsWF`: well-founded strictly-increasing limit condition on `RawBrw`;
- `Constructive.Brw`: quotient of well-founded raw trees by mutual order equivalence
  `RawLe a b ∧ RawLe b a`;
- `Constructive.instBrouwerTreeBrw`: `BrouwerTree Brw` instance establishing joint satisfiability
  of the axiomatic QIIT specification.

## Main declarations

- `Constructive.RawBrw`: raw inductive Brouwer tree syntax.
- `Constructive.RawLe`: inductive order relation on `RawBrw`.
- `Constructive.RawBrw.IsWF`: well-foundedness predicate enforcing strict increasingness at limits.
- `Constructive.Brw`: quotient of well-founded trees by order bisimilarity.
- `Constructive.instBrouwerTreeBrw`: `BrouwerTree` instance on `Brw`.
-/

public section

namespace Constructive

/-- Raw countable tree syntax prior to quotienting and strict-increasingness filtering. -/
inductive RawBrw : Type
  | zero : RawBrw
  | succ : RawBrw → RawBrw
  | lim : (ℕ → RawBrw) → RawBrw

/-- Inductive order relation on raw Brouwer trees. -/
inductive RawLe : RawBrw → RawBrw → Prop
  | zero (y : RawBrw) : RawLe .zero y
  | succ {x y : RawBrw} : RawLe x y → RawLe (.succ x) (.succ y)
  | step {x y : RawBrw} : RawLe x y → RawLe x (.succ y)
  | cocone {x : RawBrw} {g : ℕ → RawBrw} (m : ℕ) : RawLe x (g m) → RawLe x (.lim g)
  | lim {f : ℕ → RawBrw} {y : RawBrw} : (∀ n, RawLe (f n) y) → RawLe (.lim f) y

namespace RawBrw

/-- Reflexivity of `RawLe`. -/
theorem rawLe_refl : ∀ x : RawBrw, RawLe x x
  | .zero => RawLe.zero .zero
  | .succ x => RawLe.succ (rawLe_refl x)
  | .lim f => RawLe.lim fun n ↦ RawLe.cocone n (rawLe_refl (f n))

/-- Every raw tree lies below its successor. -/
theorem rawLe_step_self (x : RawBrw) : RawLe x (.succ x) :=
  RawLe.step (rawLe_refl x)

private theorem rawLe_lim_left {f : ℕ → RawBrw} {z : RawBrw} (h : RawLe (.lim f) z) :
    ∀ m, RawLe (f m) z := by
  have hgen : ∀ x z : RawBrw, RawLe x z → ∀ f, x = .lim f → ∀ m, RawLe (f m) z := by
    intro x z hr
    induction hr with
    | zero _ => intro f hf; cases hf
    | succ _ _ => intro f hf; cases hf
    | step _ ih =>
      intro f hf m
      exact RawLe.step (ih f hf m)
    | cocone m' _ ih =>
      intro f hf m
      exact RawLe.cocone m' (ih f hf m)
    | @lim f' y' hfn _ =>
      intro f hf m
      cases hf
      exact hfn m
  exact hgen (.lim f) z h f rfl

private theorem rawLe_succ_left_weak {y₀ z : RawBrw} (h : RawLe (.succ y₀) z) :
    RawLe y₀ z := by
  have hgen : ∀ x z : RawBrw, RawLe x z → ∀ y₀, x = .succ y₀ → RawLe y₀ z := by
    intro x z hr
    induction hr with
    | zero _ => intro _ hx; cases hx
    | succ h' _ =>
      intro y₀ hx
      cases hx
      exact RawLe.step h'
    | step _ ih =>
      intro y₀ hx
      exact RawLe.step (ih y₀ hx)
    | cocone m _ ih =>
      intro y₀ hx
      exact RawLe.cocone m (ih y₀ hx)
    | lim _ _ => intro _ hx; cases hx
  exact hgen (.succ y₀) z h y₀ rfl

private theorem rawLe_succ_trans {y₀ : RawBrw}
    (ihy : ∀ {a c : RawBrw}, RawLe a y₀ → RawLe y₀ c → RawLe a c)
    {x z : RawBrw} (h₁ : RawLe x (.succ y₀)) (h₂ : RawLe (.succ y₀) z) : RawLe x z := by
  have hgen₁ : ∀ a b : RawBrw, RawLe a b → b = .succ y₀ → RawLe a z := by
    intro a b hr
    induction hr with
    | zero _ => intro _; exact RawLe.zero z
    | @succ x₀ _ h₁' _ =>
      intro hb
      cases hb
      have hgen₂ : ∀ u v : RawBrw, RawLe u v → u = .succ y₀ → RawLe (.succ x₀) v := by
        intro u v hr₂
        induction hr₂ with
        | zero _ => intro hu; cases hu
        | succ h₂' _ =>
          intro hu
          cases hu
          exact RawLe.succ (ihy h₁' h₂')
        | step _ ih₂ =>
          intro hu
          exact RawLe.step (ih₂ hu)
        | cocone m _ ih₂ =>
          intro hu
          exact RawLe.cocone m (ih₂ hu)
        | lim _ _ => intro hu; cases hu
      exact hgen₂ (.succ y₀) z h₂ rfl
    | step h₁' _ =>
      intro hb
      cases hb
      exact ihy h₁' (rawLe_succ_left_weak h₂)
    | cocone _ _ _ => intro hb; cases hb
    | lim _ ih₁ =>
      intro hb
      exact RawLe.lim fun n ↦ ih₁ n hb
  exact hgen₁ x (.succ y₀) h₁ rfl

/-- Transitivity of `RawLe`. -/
theorem rawLe_trans : ∀ {x y z : RawBrw}, RawLe x y → RawLe y z → RawLe x z := by
  intro x y
  induction y generalizing x with
  | zero =>
    intro z h₁ h₂
    have hgen : ∀ a b : RawBrw, RawLe a b → b = .zero → RawLe a z := by
      intro a b hr
      induction hr with
      | zero _ => intro _; exact RawLe.zero z
      | succ _ _ => intro hb; cases hb
      | step _ _ => intro hb; cases hb
      | cocone _ _ _ => intro hb; cases hb
      | lim _ ih => intro hb; exact RawLe.lim fun n ↦ ih n hb
    exact hgen x .zero h₁ rfl
  | succ y₀ ihy =>
    intro z h₁ h₂
    exact rawLe_succ_trans (fun ha hb ↦ ihy ha hb) h₁ h₂
  | lim g ihg =>
    intro z h₁ h₂
    have hgen : ∀ a b : RawBrw, RawLe a b → b = .lim g → RawLe a z := by
      intro a b hr
      induction hr with
      | zero _ => intro _; exact RawLe.zero z
      | succ _ _ => intro hb; cases hb
      | step _ _ => intro hb; cases hb
      | cocone m h₁' _ =>
        intro hb
        cases hb
        exact ihg m h₁' (rawLe_lim_left h₂ m)
      | lim _ ih =>
        intro hb
        exact RawLe.lim fun n ↦ ih n hb
    exact hgen x (.lim g) h₁ rfl

/-- No successor raw tree is below `.zero`. -/
theorem not_rawLe_succ_zero (x : RawBrw) : ¬ RawLe (.succ x) .zero := by
  intro h
  cases h

/-- Successor inversion on `RawLe`. -/
theorem rawLe_succ_succ_inv {x y : RawBrw} (h : RawLe (.succ x) (.succ y)) : RawLe x y := by
  cases h with
  | succ h' => exact h'
  | step h' => exact rawLe_trans (rawLe_step_self x) h'

/-- Strict lower bound inversion into `.lim`. -/
theorem rawLe_succ_lim_elim {x : RawBrw} {g : ℕ → RawBrw}
    (h : RawLe (.succ x) (.lim g)) : ∃ m, RawLe (.succ x) (g m) := by
  cases h with
  | cocone m h' => exact ⟨m, h'⟩

/-- Well-foundedness predicate enforcing strict increasingness at every `.lim` node. -/
inductive IsWF : RawBrw → Prop
  | zero : IsWF .zero
  | succ {x : RawBrw} : IsWF x → IsWF (.succ x)
  | lim {f : ℕ → RawBrw} :
      (∀ n, IsWF (f n)) →
      (∀ n, RawLe (.succ (f n)) (f (n + 1))) →
      IsWF (.lim f)

/-- Inversion of `IsWF` on `.succ x`. -/
theorem IsWF.succ_inv {x : RawBrw} (h : IsWF (.succ x)) : IsWF x := by
  cases h with
  | succ h' => exact h'

/-- Inversion of `IsWF` on `.lim f` for term well-foundedness. -/
theorem IsWF.lim_wf {f : ℕ → RawBrw} (h : IsWF (.lim f)) (n : ℕ) : IsWF (f n) := by
  cases h with
  | lim hwf _ => exact hwf n

/-- Inversion of `IsWF` on `.lim f` for strict increasingness. -/
theorem IsWF.lim_inc {f : ℕ → RawBrw} (h : IsWF (.lim f)) (n : ℕ) :
    RawLe (.succ (f n)) (f (n + 1)) := by
  cases h with
  | lim _ hinc => exact hinc n

/-- A well-founded limit below `.succ y` already lies below `y`. -/
theorem rawLe_lim_succ_inv {f : ℕ → RawBrw} {y : RawBrw}
    (hwf : ∀ n, RawLe (.succ (f n)) (f (n + 1)))
    (h : RawLe (.lim f) (.succ y)) : RawLe (.lim f) y := by
  refine RawLe.lim fun n ↦ ?_
  have h1 : RawLe (.succ (f n)) (.succ y) :=
    rawLe_trans (hwf n) (rawLe_lim_left h (n + 1))
  exact rawLe_succ_succ_inv h1

/-- If `f` is well-founded and `RawLe (.lim f) (.lim g)`, then `f` is simulated by `g`. -/
theorem rawLe_lim_lim_elim {f g : ℕ → RawBrw}
    (hwf : ∀ n, RawLe (.succ (f n)) (f (n + 1)))
    (h : RawLe (.lim f) (.lim g)) (n : ℕ) : ∃ m, RawLe (f n) (g m) := by
  have h1 : RawLe (.succ (f n)) (.lim g) :=
    rawLe_trans (hwf n) (rawLe_lim_left h (n + 1))
  rcases rawLe_succ_lim_elim h1 with ⟨m, hm⟩
  exact ⟨m, rawLe_trans (rawLe_step_self (f n)) hm⟩

end RawBrw

/-- Well-founded raw Brouwer trees. -/
abbrev RawBrwWF : Type :=
  { x : RawBrw // RawBrw.IsWF x }

/-- Bisimilarity equivalence relation on `RawBrwWF`. -/
@[expose] def brwEquiv (a b : RawBrwWF) : Prop :=
  RawLe a.1 b.1 ∧ RawLe b.1 a.1

@[simp] theorem brwEquiv_iff (a b : RawBrwWF) :
    brwEquiv a b ↔ RawLe a.1 b.1 ∧ RawLe b.1 a.1 := Iff.rfl

@[simp] theorem RawBrw.isWF_zero : RawBrw.IsWF .zero := RawBrw.IsWF.zero

@[simp] theorem RawBrw.isWF_succ_iff {x : RawBrw} :
    RawBrw.IsWF (.succ x) ↔ RawBrw.IsWF x :=
  ⟨RawBrw.IsWF.succ_inv, RawBrw.IsWF.succ⟩

/-- Concrete quotient model of Brouwer tree ordinals. -/
@[expose] def Brw : Type :=
  Quot brwEquiv

namespace Brw

/-- Quotient projection `RawBrwWF → Brw`. -/
@[expose] def mk (a : RawBrwWF) : Brw :=
  Quot.mk brwEquiv a

/-- Partial order `≤` on `Brw`. -/
instance instLEBrw : LE Brw where
  le α β := Quot.lift₂ (fun a b : RawBrwWF ↦ RawLe a.1 b.1)
    (fun _ _ _ hb ↦ propext
      ⟨fun h ↦ RawBrw.rawLe_trans h hb.1, fun h ↦ RawBrw.rawLe_trans h hb.2⟩)
    (fun _ _ _ ha ↦ propext
      ⟨fun h ↦ RawBrw.rawLe_trans ha.2 h, fun h ↦ RawBrw.rawLe_trans ha.1 h⟩)
    α β

@[simp] theorem mk_le_mk (a b : RawBrwWF) : mk a ≤ mk b ↔ RawLe a.1 b.1 := Iff.rfl

private theorem mk_out (x : Brw) : mk (Quot.out x) = x := Quot.out_eq x

/-- Zero ordinal in `Brw`. -/
@[expose] def zero : Brw :=
  mk ⟨.zero, RawBrw.IsWF.zero⟩

/-- Successor operation in `Brw`. -/
@[expose] def succ (α : Brw) : Brw :=
  Quot.lift (fun a : RawBrwWF ↦ mk ⟨.succ a.1, RawBrw.IsWF.succ a.2⟩)
    (fun _ _ h ↦ Quot.sound ⟨RawLe.succ h.1, RawLe.succ h.2⟩) α

/-- Limit of a strictly increasing sequence in `Brw`. -/
@[expose] noncomputable def limit (f : ℕ → Brw) (hf : ∀ n, succ (f n) ≤ f (n + 1)) : Brw :=
  let rep : ℕ → RawBrwWF := fun n ↦ (f n).out
  have hwf : ∀ n, RawLe (.succ (rep n).1) (rep (n + 1)).1 := fun n ↦ by
    have h1 := hf n
    rw [← mk_out (f n), ← mk_out (f (n + 1))] at h1
    exact h1
  mk ⟨.lim (fun n ↦ (rep n).1), RawBrw.IsWF.lim (fun n ↦ (rep n).2) hwf⟩

/-- Quotient equality between a raw well-founded limit and `Brw.limit`. -/
theorem mk_lim_eq_limit (f : ℕ → RawBrwWF)
    (hf : ∀ n, RawLe (.succ (f n).1) (f (n + 1)).1)
    (hg : ∀ n, succ (mk (f n)) ≤ mk (f (n + 1))) :
    mk ⟨.lim (fun n ↦ (f n).1), RawBrw.IsWF.lim (fun n ↦ (f n).2) hf⟩ =
      limit (fun n ↦ mk (f n)) hg := by
  apply Quot.sound
  have hout : ∀ n, brwEquiv (f n) ((mk (f n)).out) := fun n ↦ by
    have heq : mk ((mk (f n)).out) = mk (f n) := mk_out (mk (f n))
    have hle1 : mk (f n) ≤ mk ((mk (f n)).out) := by
      rw [heq]; exact RawBrw.rawLe_refl _
    have hle2 : mk ((mk (f n)).out) ≤ mk (f n) := by
      rw [heq]; exact RawBrw.rawLe_refl _
    exact ⟨hle1, hle2⟩
  constructor
  · exact RawLe.lim fun n ↦ RawLe.cocone n (hout n).1
  · exact RawLe.lim fun n ↦ RawLe.cocone n (hout n).2

/-- Concrete `BrouwerTree` instance on `Brw` under standard Lean axioms. -/
noncomputable instance instBrouwerTreeBrw : BrouwerTree Brw where
  zero := zero
  succ := succ
  limit := limit
  le_zero := fun α ↦ Quot.inductionOn α fun _ ↦ RawLe.zero _
  le_refl := fun α ↦ Quot.inductionOn α fun a ↦ RawBrw.rawLe_refl a.1
  le_trans := fun {α β γ} h1 h2 ↦ by
    induction α using Quot.ind with | _ a =>
    induction β using Quot.ind with | _ b =>
    induction γ using Quot.ind with | _ c =>
    exact RawBrw.rawLe_trans h1 h2
  le_succ_self := fun α ↦ Quot.inductionOn α fun a ↦ RawBrw.rawLe_step_self a.1
  le_succ_mono := fun {α β} h ↦ by
    induction α using Quot.ind with | _ a =>
    induction β using Quot.ind with | _ b =>
    exact RawLe.succ h
  le_cocone := fun f hf n ↦ by
    have h1 : RawLe (f n).out.1 (.lim fun k ↦ (f k).out.1) :=
      RawLe.cocone n (RawBrw.rawLe_refl _)
    change mk (f n).out ≤ limit f hf at h1
    rwa [mk_out] at h1
  le_limiting := fun f hf α h ↦ by
    induction α using Quot.ind with | _ a =>
    refine RawLe.lim fun n ↦ ?_
    have hn := h n
    rw [← mk_out (f n)] at hn
    exact hn
  bisim := fun {f g} hf hg hfg hgf ↦ by
    apply Quot.sound
    constructor
    · refine RawLe.lim fun n ↦ ?_
      rcases hfg n with ⟨m, hm⟩
      have hm' : RawLe (f n).out.1 (g m).out.1 := by
        change mk (f n).out ≤ mk (g m).out
        rwa [mk_out, mk_out]
      exact RawLe.cocone m hm'
    · refine RawLe.lim fun n ↦ ?_
      rcases hgf n with ⟨m, hm⟩
      have hm' : RawLe (g n).out.1 (f m).out.1 := by
        change mk (g n).out ≤ mk (f m).out
        rwa [mk_out, mk_out]
      exact RawLe.cocone m hm'
  not_succ_le_zero := fun α ↦ Quot.inductionOn α fun a h ↦ RawBrw.not_rawLe_succ_zero a.1 h
  succ_le_succ_inv := fun {α β} h ↦ by
    induction α using Quot.ind with | _ a =>
    induction β using Quot.ind with | _ b =>
    exact RawBrw.rawLe_succ_succ_inv h
  lt_limit_elim := fun {α f hf} h ↦ by
    induction α using Quot.ind with | _ a =>
    rcases RawBrw.rawLe_succ_lim_elim h with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change mk ⟨.succ a.1, RawBrw.IsWF.succ a.2⟩ ≤ mk (f n).out at hn
    rwa [mk_out] at hn
  limit_le_succ := fun {f hf α} h ↦ by
    induction α using Quot.ind with | _ a =>
    have hwf : ∀ n, RawLe (.succ (f n).out.1) (f (n + 1)).out.1 := fun n ↦ by
      have h1 := hf n
      rw [← mk_out (f n), ← mk_out (f (n + 1))] at h1
      exact h1
    exact RawBrw.rawLe_lim_succ_inv hwf h
  limit_le_limit_imp := fun {f g hf hg} h n ↦ by
    have hwf : ∀ k, RawLe (.succ (f k).out.1) (f (k + 1)).out.1 := fun k ↦ by
      have h1 := hf k
      rw [← mk_out (f k), ← mk_out (f (k + 1))] at h1
      exact h1
    rcases RawBrw.rawLe_lim_lim_elim hwf h n with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    change mk (f n).out ≤ mk (g m).out at hm
    rwa [mk_out, mk_out] at hm
  subsingletonInd := fun {P} instP h0 hs hl α ↦ by
    have hraw : ∀ r : RawBrw, ∀ hr : RawBrw.IsWF r, P (mk ⟨r, hr⟩) := by
      intro r
      induction r with
      | zero => intro _; exact h0
      | succ x ih =>
        intro hx
        exact hs (mk ⟨x, RawBrw.IsWF.succ_inv hx⟩) (ih (RawBrw.IsWF.succ_inv hx))
      | lim f ih =>
        intro hf
        have hg : ∀ n, succ (mk ⟨f n, RawBrw.IsWF.lim_wf hf n⟩) ≤
            mk ⟨f (n + 1), RawBrw.IsWF.lim_wf hf (n + 1)⟩ :=
          RawBrw.IsWF.lim_inc hf
        have heq := mk_lim_eq_limit (fun n ↦ ⟨f n, RawBrw.IsWF.lim_wf hf n⟩)
          (RawBrw.IsWF.lim_inc hf) hg
        exact heq ▸ hl (fun n ↦ mk ⟨f n, RawBrw.IsWF.lim_wf hf n⟩) hg
          fun n ↦ ih n (RawBrw.IsWF.lim_wf hf n)
    refine Quot.rec (fun a ↦ hraw a.1 a.2) ?_ α
    intro a b hab
    exact @Subsingleton.elim _ (instP _) _ (hraw b.1 b.2)

end Brw

end Constructive
