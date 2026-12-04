module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.IsEmpty.Defs
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Finite Coproduct Cancellation, Lawful Prisms, and Coproduct Extensivity

This module develops finite coproduct cancellation, concrete prism optics with sum-decomposition
classification, and coproduct extensivity in type theory using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite coproduct cancellation** (`sumCancelRight_finiteEquiv`, `sumCancelLeftFiniteEquiv`):
   For `[Finite γ]` and `e : α ⊕ γ ≃ β ⊕ γ`, we construct `α ≃ β` via cycle-chasing through `γ`
   with explicit orbit (`sumCancelRightOrbit`) and exit-time (`sumCancelRightSteps`) API, prove
   reversed-orbit invertibility, provide explicit computable swap-reduction cancellations for
   `Unit` (`sumCancelRightUnitEquiv`) and `Fin k` (`sumCancelRightFinEquiv`) agreeing pointwise
   with `sumCancelRight_finiteEquiv`, and exhibit an infinite counterexample for `γ = ℕ`.
2. **Concrete prisms and bifunctoriality** (`PrismOptic`, `IsLawfulPrism`, `PrismOptic.matching`,
   `PrismOptic.mapSum`):
   We establish the three prism laws (`preview_review`, `review_preview`, `review_injective`),
   equivalence with the three `matching` laws, category laws for `id`/`comp`, canonical prisms
   `inl`/`inr`/`optionSome`, bifunctoriality on `Sum.map`, and lawfulness closure.
3. **Sum-decomposition classification** (`PrismOptic.sumDecompositionEquiv`,
   `lawfulPrism_iff_sumDecomposition`, `lawfulPrismResidualEquiv`):
   `IsLawfulPrism p` holds iff `S ≃ A ⊕ R` compatibly with `review` and `preview`, with `R`
   unique up to explicit equivalence.
4. **Coproduct extensivity** (`sumPredEquiv`, `sumSubtypeEquiv`,
   `coproductExtensivityFiberEquiv`, `isExtensivityPullback_iff`):
   Predicates and subtypes split across sums, every map `γ → α ⊕ β` decomposes `γ` into the
   coproduct of its pullbacks along `Sum.inl`/`Sum.inr`, and two commutative squares over
   `Sum.inl`/`Sum.inr` are pullbacks iff the cotupling `γ₁ ⊕ γ₂ → γ` is bijective.
5. **Non-vacuity and sharpness witnesses**:
   Concrete witnesses for a 3-step `Fin 3` cycle, lawful and unlawful prisms (separating the
   prism laws), an even/odd extensivity pullback on `ℕ`, and the `γ = ℕ` counterexample.
-/

public section

namespace Data.SumProdMultigrid

universe u v w u₁ v₁ u₂ v₂ u₃ u₄

/-! ### Section 1: Finite Coproduct Cancellation via Cycle-Chasing -/

section SumCancel

variable {α : Type u} {β : Type v} {γ : Type w}

/-- One step of the cycle-chasing map for `e : α ⊕ γ ≃ β ⊕ γ`: elements in `β` are absorbing
fixed points, while elements in `γ` advance via `e ∘ Sum.inr`. -/
def sumCancelRightStep (e : α ⊕ γ ≃ β ⊕ γ) : β ⊕ γ → β ⊕ γ
  | Sum.inl b => Sum.inl b
  | Sum.inr c => e (Sum.inr c)

theorem sumCancelRightStep_def (e : α ⊕ γ ≃ β ⊕ γ) :
    sumCancelRightStep e = Sum.elim Sum.inl (fun c => e (Sum.inr c)) := by
  funext x; cases x <;> rfl

@[simp]
theorem sumCancelRightStep_inl (e : α ⊕ γ ≃ β ⊕ γ) (b : β) :
    sumCancelRightStep e (Sum.inl b) = Sum.inl b := by rfl

@[simp]
theorem sumCancelRightStep_inr (e : α ⊕ γ ≃ β ⊕ γ) (c : γ) :
    sumCancelRightStep e (Sum.inr c) = e (Sum.inr c) := by rfl

/-- The `n`-th state along the cycle-chasing orbit starting at `e (Sum.inl a)`. -/
def sumCancelRightOrbit (e : α ⊕ γ ≃ β ⊕ γ) (a : α) (n : ℕ) : β ⊕ γ :=
  (sumCancelRightStep e)^[n] (e (Sum.inl a))

theorem sumCancelRightOrbit_def (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightOrbit e a = fun n => (sumCancelRightStep e)^[n] (e (Sum.inl a)) := by rfl

@[simp]
theorem sumCancelRightOrbit_zero (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightOrbit e a 0 = e (Sum.inl a) := by rfl

@[simp]
theorem sumCancelRightOrbit_succ (e : α ⊕ γ ≃ β ⊕ γ) (a : α) (n : ℕ) :
    sumCancelRightOrbit e a (n + 1) = sumCancelRightStep e (sumCancelRightOrbit e a n) := by
  exact Function.iterate_succ_apply' (sumCancelRightStep e) n (e (Sum.inl a))

private theorem sumCancelRightOrbit_inl_of_le (e : α ⊕ γ ≃ β ⊕ γ) (a : α) {n m : ℕ} {b : β}
    (hnm : n ≤ m) (h : sumCancelRightOrbit e a n = Sum.inl b) :
    sumCancelRightOrbit e a m = Sum.inl b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.add_succ, sumCancelRightOrbit_succ, ih, sumCancelRightStep_inl]

private theorem sumCancelRightOrbit_inr_injective (e : α ⊕ γ ≃ β ⊕ γ) (a : α) (c : ℕ → γ)
    (hc : ∀ n, sumCancelRightOrbit e a n = Sum.inr (c n)) : Function.Injective c := by
  suffices hshift : ∀ d k, c k = c (k + d) → d = 0 by
    intro i j hij
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hd := hshift (d + 1) i (by simpa [Nat.add_assoc] using hij)
      omega
    · exact heq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hd := hshift (d + 1) j (by simpa [Nat.add_assoc] using hij.symm)
      omega
  intro d k
  induction k with
  | zero =>
    intro h0
    cases d with
    | zero => rfl
    | succ d =>
      have h1 : e (Sum.inl a) = Sum.inr (c 0) := by simpa using hc 0
      have h2 : e (Sum.inr (c d)) = Sum.inr (c (d + 1)) := by
        have hstep := hc (d + 1)
        rw [sumCancelRightOrbit_succ, hc d, sumCancelRightStep_inr] at hstep
        exact hstep
      exact False.elim (Sum.inl_ne_inr (e.injective (by rw [h1, h2, h0, Nat.zero_add])))
  | succ k ih =>
    intro hk
    apply ih
    have h1 : e (Sum.inr (c k)) = Sum.inr (c (k + 1)) := by
      have hstep := hc (k + 1)
      rw [sumCancelRightOrbit_succ, hc k, sumCancelRightStep_inr] at hstep
      exact hstep
    have h2 : e (Sum.inr (c (k + d))) = Sum.inr (c (k + d + 1)) := by
      have hstep := hc (k + d + 1)
      rw [sumCancelRightOrbit_succ, hc (k + d), sumCancelRightStep_inr] at hstep
      exact hstep
    have hidx : k + 1 + d = k + d + 1 := by omega
    exact Sum.inr.inj (e.injective (by rw [h1, h2, ← hidx, hk]))

/-- Every cycle-chasing orbit across a finite summand `γ` eventually exits into `β`. -/
theorem exists_sumCancelRightOrbit_isLeft [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    ∃ n : ℕ, (sumCancelRightOrbit e a n).isLeft = true := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ n : ℕ, ∃ c : γ, sumCancelRightOrbit e a n = Sum.inr c := by
    intro n
    cases ho : sumCancelRightOrbit e a n with
    | inl b => exact False.elim (hnone n (by rw [ho]; rfl))
    | inr c => exact ⟨c, rfl⟩
  choose c hc using hall
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite c
  exact hne (sumCancelRightOrbit_inr_injective e a c hc heq)

/-- The exact number of steps through `γ` before the orbit of `a` exits into `β`. -/
noncomputable def sumCancelRightSteps [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) : ℕ := by
  classical exact Nat.find (exists_sumCancelRightOrbit_isLeft e a)

theorem sumCancelRightSteps_spec [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    (sumCancelRightOrbit e a (sumCancelRightSteps e a)).isLeft = true := by
  classical exact Nat.find_spec (exists_sumCancelRightOrbit_isLeft e a)

theorem sumCancelRightSteps_min [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) {k : ℕ}
    (hk : k < sumCancelRightSteps e a) :
    (sumCancelRightOrbit e a k).isLeft = false := by
  classical
  have hnot := Nat.find_min (exists_sumCancelRightOrbit_isLeft e a) hk
  cases hb : (sumCancelRightOrbit e a k).isLeft
  · rfl
  · exact False.elim (hnot hb)

theorem sumCancelRightSteps_le [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) {n : ℕ}
    (hn : (sumCancelRightOrbit e a n).isLeft = true) : sumCancelRightSteps e a ≤ n := by
  classical exact Nat.find_min' (exists_sumCancelRightOrbit_isLeft e a) hn

private noncomputable def sumCancelRightFun [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) : β :=
  match h : sumCancelRightOrbit e a (sumCancelRightSteps e a) with
  | Sum.inl b => b
  | Sum.inr _ =>
    False.elim (by have hs := sumCancelRightSteps_spec e a; rw [h] at hs; simp at hs)

private theorem sumCancelRightOrbit_at_steps [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightOrbit e a (sumCancelRightSteps e a) = Sum.inl (sumCancelRightFun e a) := by
  unfold sumCancelRightFun
  split
  · assumption
  · rename_i c hc
    have hs := sumCancelRightSteps_spec e a
    rw [hc] at hs; simp at hs

private theorem sumCancelRightOrbit_symm_reverse [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    ∀ k ≤ sumCancelRightSteps e a,
      (k < sumCancelRightSteps e a →
        ∃ c : γ, sumCancelRightOrbit e a (sumCancelRightSteps e a - 1 - k) = Sum.inr c ∧
          sumCancelRightOrbit e.symm (sumCancelRightFun e a) k = Sum.inr c) ∧
      (k = sumCancelRightSteps e a →
        sumCancelRightOrbit e.symm (sumCancelRightFun e a) k = Sum.inl a) := by
  set n := sumCancelRightSteps e a
  set b := sumCancelRightFun e a
  have hlast : sumCancelRightOrbit e a n = Sum.inl b := sumCancelRightOrbit_at_steps e a
  have hprev_inr : ∀ m < n, ∃ c : γ, sumCancelRightOrbit e a m = Sum.inr c := by
    intro m hm
    have hf := sumCancelRightSteps_min e a hm
    cases ho : sumCancelRightOrbit e a m with
    | inl b' => rw [ho] at hf; simp at hf
    | inr c => exact ⟨c, rfl⟩
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro hlt
      obtain ⟨c, hc⟩ := hprev_inr (n - 1) (by omega)
      have hstep : e (Sum.inr c) = Sum.inl b := by
        have h1 : n - 1 + 1 = n := by omega
        have h2 := hlast
        rw [← h1, sumCancelRightOrbit_succ, hc, sumCancelRightStep_inr] at h2
        exact h2
      refine ⟨c, by simpa using hc, ?_⟩
      rw [sumCancelRightOrbit_zero]
      exact (e.symm_apply_eq).mpr hstep.symm
    · intro heq
      have hn0 : n = 0 := heq.symm
      rw [hn0, sumCancelRightOrbit_zero] at hlast
      rw [sumCancelRightOrbit_zero]
      exact (e.symm_apply_eq).mpr hlast.symm
  | succ k ih =>
    obtain ⟨c, hc, hprev⟩ := (ih (by omega)).1 (by omega)
    constructor
    · intro hlt
      obtain ⟨c', hc'⟩ := hprev_inr (n - 1 - (k + 1)) (by omega)
      have hstep : e (Sum.inr c') = Sum.inr c := by
        have hidx : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
        have h2 := hc
        rw [← hidx, sumCancelRightOrbit_succ, hc', sumCancelRightStep_inr] at h2
        exact h2
      refine ⟨c', hc', ?_⟩
      rw [sumCancelRightOrbit_succ, hprev, sumCancelRightStep_inr]
      exact (e.symm_apply_eq).mpr hstep.symm
    · intro heq
      have hidx : n - 1 - k = 0 := by omega
      rw [hidx, sumCancelRightOrbit_zero] at hc
      rw [sumCancelRightOrbit_succ, hprev, sumCancelRightStep_inr]
      exact (e.symm_apply_eq).mpr hc.symm

private theorem sumCancelRightSteps_symm_aux [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightSteps e.symm (sumCancelRightFun e a) = sumCancelRightSteps e a := by
  set n := sumCancelRightSteps e a
  set b := sumCancelRightFun e a
  have hrev := sumCancelRightOrbit_symm_reverse e a
  have hhit : sumCancelRightOrbit e.symm b n = Sum.inl a := (hrev n (Nat.le_refl n)).2 rfl
  have hle : sumCancelRightSteps e.symm b ≤ n :=
    sumCancelRightSteps_le e.symm b (by rw [hhit]; rfl)
  have hge : n ≤ sumCancelRightSteps e.symm b := by
    by_contra hlt
    have hk : sumCancelRightSteps e.symm b < n := Nat.lt_of_not_ge hlt
    obtain ⟨c, _, hsymm⟩ := (hrev (sumCancelRightSteps e.symm b) (Nat.le_of_lt hk)).1 hk
    have hsp := sumCancelRightSteps_spec e.symm b
    rw [hsymm] at hsp; simp at hsp
  exact Nat.le_antisymm hle hge

private theorem sumCancelRightFun_left_inv [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightFun e.symm (sumCancelRightFun e a) = a := by
  have hsteps := sumCancelRightSteps_symm_aux e a
  have hhit := (sumCancelRightOrbit_symm_reverse e a (sumCancelRightSteps e a) (Nat.le_refl _)).2
    rfl
  have hat := sumCancelRightOrbit_at_steps e.symm (sumCancelRightFun e a)
  rw [hsteps, hhit] at hat
  exact (Sum.inl.inj hat).symm

/-- Finite right coproduct cancellation: an equivalence `α ⊕ γ ≃ β ⊕ γ` with `[Finite γ]`
induces a canonical cycle-chasing equivalence `α ≃ β`. -/
@[nolint defsWithUnderscore]
noncomputable def sumCancelRight_finiteEquiv [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) : α ≃ β where
  toFun := sumCancelRightFun e
  invFun := sumCancelRightFun e.symm
  left_inv := sumCancelRightFun_left_inv e
  right_inv b := by simpa using sumCancelRightFun_left_inv e.symm b

@[simp]
theorem sumCancelRight_finiteEquiv_symm [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) :
    (sumCancelRight_finiteEquiv e).symm = sumCancelRight_finiteEquiv e.symm := by rfl

/-- Orbit characterization: at `sumCancelRightSteps e a`, the orbit equals
`Sum.inl (sumCancelRight_finiteEquiv e a)`. -/
theorem sumCancelRight_finiteEquiv_orbit_eq [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightOrbit e a (sumCancelRightSteps e a) =
      Sum.inl (sumCancelRight_finiteEquiv e a) :=
  sumCancelRightOrbit_at_steps e a

/-- Any step `m` at which the orbit hits `Sum.inl b` determines `sumCancelRight_finiteEquiv e a`. -/
theorem sumCancelRight_finiteEquiv_eq_of_orbit_inl [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ)
    {a : α} {m : ℕ} {b : β} (h : sumCancelRightOrbit e a m = Sum.inl b) :
    sumCancelRight_finiteEquiv e a = b := by
  have hle := sumCancelRightSteps_le e a (by rw [h]; rfl)
  have habs := sumCancelRightOrbit_inl_of_le e a hle (sumCancelRight_finiteEquiv_orbit_eq e a)
  rw [h] at habs
  exact (Sum.inl.inj habs).symm

/-- Direct-hit specialization: if `e (Sum.inl a) = Sum.inl b`, cancellation sends `a` to `b`. -/
theorem sumCancelRight_finiteEquiv_of_inl [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) {a : α} {b : β}
    (h : e (Sum.inl a) = Sum.inl b) : sumCancelRight_finiteEquiv e a = b :=
  sumCancelRight_finiteEquiv_eq_of_orbit_inl e (m := 0) h

/-- The exit time of the reversed orbit equals that of the forward orbit. -/
theorem sumCancelRightSteps_symm [Finite γ] (e : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    sumCancelRightSteps e.symm (sumCancelRight_finiteEquiv e a) = sumCancelRightSteps e a :=
  sumCancelRightSteps_symm_aux e a

/-- Re-indexing the finite summand `γ` leaves the cancelled equivalence unchanged. -/
theorem sumCancelRight_finiteEquiv_congr_right {γ₁ : Type w} {γ₂ : Type u₁}
    [Finite γ₁] [Finite γ₂] (e : α ⊕ γ₁ ≃ β ⊕ γ₁) (h : γ₁ ≃ γ₂) :
    sumCancelRight_finiteEquiv
      ((Equiv.sumCongr (Equiv.refl α) h).symm.trans
        (e.trans (Equiv.sumCongr (Equiv.refl β) h))) =
      sumCancelRight_finiteEquiv e := by
  set e' :=
    (Equiv.sumCongr (Equiv.refl α) h).symm.trans (e.trans (Equiv.sumCongr (Equiv.refl β) h))
  have horb : ∀ (a : α) (n : ℕ),
      sumCancelRightOrbit e' a n =
        Equiv.sumCongr (Equiv.refl β) h (sumCancelRightOrbit e a n) := by
    intro a n
    induction n with
    | zero => simp [e', sumCancelRightOrbit_zero]
    | succ n ih =>
      rw [sumCancelRightOrbit_succ, ih, sumCancelRightOrbit_succ]
      cases sumCancelRightOrbit e a n <;> simp [e']
  ext a
  apply sumCancelRight_finiteEquiv_eq_of_orbit_inl e' (m := sumCancelRightSteps e a)
  rw [horb a (sumCancelRightSteps e a), sumCancelRight_finiteEquiv_orbit_eq e a]
  rfl

/-- Finite left coproduct cancellation via `Equiv.sumComm` and `sumCancelRight_finiteEquiv`. -/
noncomputable def sumCancelLeftFiniteEquiv [Finite γ] (e : γ ⊕ α ≃ γ ⊕ β) : α ≃ β :=
  sumCancelRight_finiteEquiv ((Equiv.sumComm α γ).trans (e.trans (Equiv.sumComm γ β)))

@[simp]
theorem sumCancelLeftFiniteEquiv_symm [Finite γ] (e : γ ⊕ α ≃ γ ⊕ β) :
    (sumCancelLeftFiniteEquiv e).symm = sumCancelLeftFiniteEquiv e.symm := by
  unfold sumCancelLeftFiniteEquiv
  rw [sumCancelRight_finiteEquiv_symm]
  rfl

theorem sumCancelLeftFiniteEquiv_of_inr [Finite γ] (e : γ ⊕ α ≃ γ ⊕ β) {a : α} {b : β}
    (h : e (Sum.inr a) = Sum.inr b) : sumCancelLeftFiniteEquiv e a = b := by
  apply sumCancelRight_finiteEquiv_of_inl
  simp [h]

/-! ### Constructive Swap-Reduction Cancellation for `Unit` and `Fin k` -/

private def sumCancelRightUnitFun (e : α ⊕ Unit ≃ β ⊕ Unit) (a : α) : β :=
  match h₁ : e (Sum.inl a) with
  | Sum.inl b => b
  | Sum.inr () =>
    match h₂ : e (Sum.inr ()) with
    | Sum.inl b => b
    | Sum.inr () => False.elim (Sum.inl_ne_inr (e.injective (h₁.trans h₂.symm)))

private theorem sumCancelRightUnitFun_of_inl (e : α ⊕ Unit ≃ β ⊕ Unit) {a : α} {b : β}
    (h : e (Sum.inl a) = Sum.inl b) : sumCancelRightUnitFun e a = b := by
  unfold sumCancelRightUnitFun
  split
  · rename_i b' h'; exact Sum.inl.inj (h'.symm.trans h)
  · rename_i h'; exact False.elim (Sum.inl_ne_inr (h.symm.trans h'))

private theorem sumCancelRightUnitFun_of_inr (e : α ⊕ Unit ≃ β ⊕ Unit) {a : α} {b : β}
    (h₁ : e (Sum.inl a) = Sum.inr ()) (h₂ : e (Sum.inr ()) = Sum.inl b) :
    sumCancelRightUnitFun e a = b := by
  unfold sumCancelRightUnitFun
  split
  · rename_i b' h'; exact False.elim (Sum.inl_ne_inr (h'.symm.trans h₁))
  · split
    · rename_i b' h'; exact Sum.inl.inj (h'.symm.trans h₂)
    · rename_i h'; exact False.elim (Sum.inl_ne_inr (h₂.symm.trans h'))

private theorem sumCancelRightUnitFun_left_inv (e : α ⊕ Unit ≃ β ⊕ Unit) (a : α) :
    sumCancelRightUnitFun e.symm (sumCancelRightUnitFun e a) = a := by
  cases h₁ : e (Sum.inl a) with
  | inl b =>
    rw [sumCancelRightUnitFun_of_inl e h₁]
    exact sumCancelRightUnitFun_of_inl e.symm ((e.symm_apply_eq).mpr h₁.symm)
  | inr u =>
    cases u
    cases h₂ : e (Sum.inr ()) with
    | inl b =>
      rw [sumCancelRightUnitFun_of_inr e h₁ h₂]
      exact sumCancelRightUnitFun_of_inr e.symm ((e.symm_apply_eq).mpr h₂.symm)
        ((e.symm_apply_eq).mpr h₁.symm)
    | inr u' =>
      cases u'
      exact False.elim (Sum.inl_ne_inr (e.injective (h₁.trans h₂.symm)))

/-- Explicit constructive swap-reduction cancellation for `γ = Unit`. -/
def sumCancelRightUnitEquiv (e : α ⊕ Unit ≃ β ⊕ Unit) : α ≃ β where
  toFun := sumCancelRightUnitFun e
  invFun := sumCancelRightUnitFun e.symm
  left_inv := sumCancelRightUnitFun_left_inv e
  right_inv b := by simpa using sumCancelRightUnitFun_left_inv e.symm b

@[simp]
theorem sumCancelRightUnitEquiv_symm (e : α ⊕ Unit ≃ β ⊕ Unit) :
    (sumCancelRightUnitEquiv e).symm = sumCancelRightUnitEquiv e.symm := by rfl

theorem sumCancelRightUnitEquiv_of_inl (e : α ⊕ Unit ≃ β ⊕ Unit) {a : α} {b : β}
    (h : e (Sum.inl a) = Sum.inl b) : sumCancelRightUnitEquiv e a = b :=
  sumCancelRightUnitFun_of_inl e h

theorem sumCancelRightUnitEquiv_of_inr (e : α ⊕ Unit ≃ β ⊕ Unit) {a : α} {b : β}
    (h₁ : e (Sum.inl a) = Sum.inr ()) (h₂ : e (Sum.inr ()) = Sum.inl b) :
    sumCancelRightUnitEquiv e a = b :=
  sumCancelRightUnitFun_of_inr e h₁ h₂

/-- Constructive `Unit` swap-reduction agrees pointwise with `sumCancelRight_finiteEquiv`. -/
theorem sumCancelRightUnitEquiv_eq_finiteEquiv (e : α ⊕ Unit ≃ β ⊕ Unit) :
    sumCancelRightUnitEquiv e = sumCancelRight_finiteEquiv e := by
  ext a
  cases h₁ : e (Sum.inl a) with
  | inl b =>
    rw [sumCancelRightUnitEquiv_of_inl e h₁, sumCancelRight_finiteEquiv_of_inl e h₁]
  | inr u =>
    cases u
    cases h₂ : e (Sum.inr ()) with
    | inl b =>
      rw [sumCancelRightUnitEquiv_of_inr e h₁ h₂]
      symm
      apply sumCancelRight_finiteEquiv_eq_of_orbit_inl e (m := 1)
      rw [sumCancelRightOrbit_succ, sumCancelRightOrbit_zero, h₁, sumCancelRightStep_inr, h₂]
    | inr u' =>
      cases u'
      exact False.elim (Sum.inl_ne_inr (e.injective (h₁.trans h₂.symm)))

private def finSuccSumUnitEquiv (k : ℕ) : Fin (k + 1) ≃ Fin k ⊕ Unit :=
  finSuccEquivLast.trans (Equiv.optionEquivSumPUnit (Fin k))

private def sumFinSuccStepEquiv (α : Type u) (k : ℕ) :
    α ⊕ Fin (k + 1) ≃ (α ⊕ Fin k) ⊕ Unit :=
  (Equiv.sumCongr (Equiv.refl α) (finSuccSumUnitEquiv k)).trans
    (Equiv.sumAssoc α (Fin k) Unit).symm

/-- Explicit constructive right cancellation for `γ = Fin k` via iterated swap-reduction. -/
def sumCancelRightFinEquiv : ∀ {k : ℕ}, (α ⊕ Fin k ≃ β ⊕ Fin k) → (α ≃ β)
  | 0, e => (Equiv.sumEmpty α (Fin 0)).symm.trans (e.trans (Equiv.sumEmpty β (Fin 0)))
  | k + 1, e =>
    let eStep : (α ⊕ Fin k) ⊕ Unit ≃ (β ⊕ Fin k) ⊕ Unit :=
      (sumFinSuccStepEquiv α k).symm.trans (e.trans (sumFinSuccStepEquiv β k))
    sumCancelRightFinEquiv (sumCancelRightUnitEquiv eStep)

theorem sumCancelRightFinEquiv_symm :
    ∀ {k : ℕ} (e : α ⊕ Fin k ≃ β ⊕ Fin k),
      (sumCancelRightFinEquiv e).symm = sumCancelRightFinEquiv e.symm
  | 0, _ => by ext b; rfl
  | k + 1, e => by
    simp only [sumCancelRightFinEquiv]
    rw [sumCancelRightFinEquiv_symm]
    congr 1

private theorem sumCancelRight_finiteEquiv_peel_unit [Finite γ]
    (e : (α ⊕ γ) ⊕ Unit ≃ (β ⊕ γ) ⊕ Unit) :
    sumCancelRight_finiteEquiv (sumCancelRightUnitEquiv e) =
      sumCancelRight_finiteEquiv
        ((Equiv.sumAssoc α γ Unit).symm.trans (e.trans (Equiv.sumAssoc β γ Unit))) := by
  set e₁ := sumCancelRightUnitEquiv e
  set e' := (Equiv.sumAssoc α γ Unit).symm.trans (e.trans (Equiv.sumAssoc β γ Unit))
  have hstep : ∀ (x : α ⊕ γ),
      (∃ y : β ⊕ γ, e₁ x = y ∧
        e' (Equiv.sumAssoc α γ Unit (Sum.inl x)) = Equiv.sumAssoc β γ Unit (Sum.inl y)) ∨
      (∃ y : β ⊕ γ, e₁ x = y ∧
        e' (Equiv.sumAssoc α γ Unit (Sum.inl x)) = Sum.inr (Sum.inr ()) ∧
        e' (Sum.inr (Sum.inr ())) = Equiv.sumAssoc β γ Unit (Sum.inl y)) := by
    intro x
    cases h₁ : e (Sum.inl x) with
    | inl y => exact Or.inl ⟨y, sumCancelRightUnitEquiv_of_inl e h₁, by simp [e', h₁]⟩
    | inr u =>
      cases u
      cases h₂ : e (Sum.inr ()) with
      | inl y =>
        exact Or.inr ⟨y, sumCancelRightUnitEquiv_of_inr e h₁ h₂,
          by simp [e', h₁], by simp [e', h₂]⟩
      | inr u' =>
        cases u'
        exact False.elim (Sum.inl_ne_inr (e.injective (h₁.trans h₂.symm)))
  have horb : ∀ (a : α) (k : ℕ), ∃ m : ℕ,
      sumCancelRightOrbit e' a m =
        Equiv.sumAssoc β γ Unit (Sum.inl (sumCancelRightOrbit e₁ a k)) := by
    intro a k
    induction k with
    | zero =>
      rcases hstep (Sum.inl a) with ⟨y, hy₁, hy'⟩ | ⟨y, hy₁, hy'₁, hy'₂⟩
      · exact ⟨0, by simpa [sumCancelRightOrbit_zero, hy₁] using hy'⟩
      · refine ⟨1, ?_⟩
        rw [sumCancelRightOrbit_succ, sumCancelRightOrbit_zero]
        have h0 : e' (Sum.inl a) = Sum.inr (Sum.inr ()) := by simpa using hy'₁
        rw [h0, sumCancelRightStep_inr, hy'₂, sumCancelRightOrbit_zero, hy₁]
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      cases hk : sumCancelRightOrbit e₁ a k with
      | inl b =>
        refine ⟨m, ?_⟩
        rw [sumCancelRightOrbit_succ, hk, sumCancelRightStep_inl]
        simpa [hk] using hm
      | inr c =>
        rw [sumCancelRightOrbit_succ, hk, sumCancelRightStep_inr]
        rw [hk] at hm
        have hm' : sumCancelRightOrbit e' a m = Sum.inr (Sum.inl c) := by simpa using hm
        rcases hstep (Sum.inr c) with ⟨y, hy₁, hy'⟩ | ⟨y, hy₁, hy'₁, hy'₂⟩
        · refine ⟨m + 1, ?_⟩
          rw [sumCancelRightOrbit_succ, hm', sumCancelRightStep_inr, hy₁]
          simpa using hy'
        · refine ⟨m + 2, ?_⟩
          rw [sumCancelRightOrbit_succ, sumCancelRightOrbit_succ, hm', sumCancelRightStep_inr]
          have h1 : e' (Sum.inr (Sum.inl c)) = Sum.inr (Sum.inr ()) := by simpa using hy'₁
          rw [h1, sumCancelRightStep_inr, hy'₂, hy₁]
  ext a
  obtain ⟨m, hm⟩ := horb a (sumCancelRightSteps e₁ a)
  rw [sumCancelRight_finiteEquiv_orbit_eq e₁ a] at hm
  symm
  exact sumCancelRight_finiteEquiv_eq_of_orbit_inl e' (by simpa using hm)

/-- Constructive `Fin k` swap-reduction agrees pointwise with `sumCancelRight_finiteEquiv`. -/
theorem sumCancelRightFinEquiv_eq_finiteEquiv :
    ∀ {k : ℕ} (e : α ⊕ Fin k ≃ β ⊕ Fin k),
      sumCancelRightFinEquiv e = sumCancelRight_finiteEquiv e
  | 0, e => by
    ext a
    cases he : e (Sum.inl a) with
    | inl b =>
      symm
      simpa [sumCancelRightFinEquiv, he] using sumCancelRight_finiteEquiv_of_inl e he
    | inr i => exact IsEmpty.elim inferInstance i
  | k + 1, e => by
    simp only [sumCancelRightFinEquiv]
    rw [sumCancelRightFinEquiv_eq_finiteEquiv, sumCancelRight_finiteEquiv_peel_unit]
    rw [← sumCancelRight_finiteEquiv_congr_right e (finSuccSumUnitEquiv k)]
    congr 1
    ext x
    rcases x with a | (i | u) <;> simp [sumFinSuccStepEquiv]

/-- Infinite right coproduct cancellation fails for `γ = ℕ`: `Unit ⊕ ℕ ≃ Bool ⊕ ℕ` holds while
no equivalence `Unit ≃ Bool` exists. -/
theorem exists_sumCancelRight_infinite_counterexample :
    ∃ _ : Unit ⊕ ℕ ≃ Bool ⊕ ℕ, ¬ Nonempty (Unit ≃ Bool) := by
  let e : Unit ⊕ ℕ ≃ Bool ⊕ ℕ :=
    { toFun := fun
        | Sum.inl () => Sum.inl false
        | Sum.inr 0 => Sum.inl true
        | Sum.inr (n + 1) => Sum.inr n
      invFun := fun
        | Sum.inl false => Sum.inl ()
        | Sum.inl true => Sum.inr 0
        | Sum.inr n => Sum.inr (n + 1)
      left_inv := fun | Sum.inl () => rfl | Sum.inr 0 => rfl | Sum.inr (_ + 1) => rfl
      right_inv := fun | Sum.inl false => rfl | Sum.inl true => rfl | Sum.inr _ => rfl }
  refine ⟨e, ?_⟩
  rintro ⟨f⟩
  have h : f.symm false = f.symm true := Subsingleton.elim _ _
  exact Bool.false_ne_true (f.symm.injective h)

end SumCancel

/-! ### Section 2: Concrete Prisms, Lawfulness, Matching Presentation, and Bifunctoriality -/

/-- A concrete monomorphic prism optic focusing on a summand `A` inside a composite type `S`. -/
@[ext]
structure PrismOptic (S : Type u) (A : Type v) where
  /-- Partial projection attempting to extract a value of type `A` from `S`. -/
  preview : S → Option A
  /-- Total injection embedding a value of type `A` back into `S`. -/
  review : A → S

section Prisms

variable {S : Type u} {A : Type v} {B : Type w}

/-- Lawfulness of a concrete prism: `preview` is a left inverse to `review`, and every successful
`preview` is reconstructed by `review`. -/
def IsLawfulPrism (p : PrismOptic S A) : Prop :=
  (∀ a : A, p.preview (p.review a) = some a) ∧
  (∀ (s : S) (a : A), p.preview s = some a → p.review a = s)

theorem isLawfulPrism_def :
    @IsLawfulPrism S A = fun p =>
      (∀ a : A, p.preview (p.review a) = some a) ∧
      (∀ (s : S) (a : A), p.preview s = some a → p.review a = s) := by rfl

theorem isLawfulPrism_iff (p : PrismOptic S A) :
    IsLawfulPrism p ↔
      (∀ a : A, p.preview (p.review a) = some a) ∧
      (∀ (s : S) (a : A), p.preview s = some a → p.review a = s) := by exact Iff.rfl

theorem IsLawfulPrism.preview_review {p : PrismOptic S A} (hp : IsLawfulPrism p) (a : A) :
    p.preview (p.review a) = some a := hp.1 a

theorem IsLawfulPrism.review_preview {p : PrismOptic S A} (hp : IsLawfulPrism p) {s : S} {a : A}
    (h : p.preview s = some a) : p.review a = s := hp.2 s a h

theorem IsLawfulPrism.review_injective {p : PrismOptic S A} (hp : IsLawfulPrism p) :
    Function.Injective p.review := by
  intro a₁ a₂ h
  have h1 := congrArg p.preview h
  rw [hp.preview_review a₁, hp.preview_review a₂] at h1
  exact Option.some.inj h1

/-- Equivalence of `IsLawfulPrism` with the three prism laws (`preview_review`, `review_preview`,
and `review_injective`). -/
theorem isLawfulPrism_iff_three_laws (p : PrismOptic S A) :
    IsLawfulPrism p ↔
      (∀ a : A, p.preview (p.review a) = some a) ∧
      (∀ (s : S) (a : A), p.preview s = some a → p.review a = s) ∧
      Function.Injective p.review :=
  ⟨fun hp => ⟨hp.preview_review, fun _ _ h => hp.review_preview h, hp.review_injective⟩,
   fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

/-- The `matching` representation of a prism: returns `Sum.inr a` on a match and `Sum.inl s`
otherwise. -/
def PrismOptic.matching (p : PrismOptic S A) (s : S) : S ⊕ A :=
  match p.preview s with
  | some a => Sum.inr a
  | none => Sum.inl s

theorem PrismOptic.matching_def (p : PrismOptic S A) :
    p.matching = fun s =>
      match p.preview s with
      | some a => Sum.inr a
      | none => Sum.inl s := by rfl

@[simp]
theorem PrismOptic.matching_eq_inr_iff (p : PrismOptic S A) (s : S) (a : A) :
    p.matching s = Sum.inr a ↔ p.preview s = some a := by
  unfold PrismOptic.matching; cases p.preview s <;> simp

@[simp]
theorem PrismOptic.matching_eq_inl_iff (p : PrismOptic S A) (s s' : S) :
    p.matching s = Sum.inl s' ↔ p.preview s = none ∧ s = s' := by
  unfold PrismOptic.matching; cases p.preview s <;> simp

/-- The three prism laws phrased directly for a `(review, matching)` pair: build-match,
match-build, and identity preservation on non-matches. -/
def IsLawfulMatchingPrism (review : A → S) (matching : S → S ⊕ A) : Prop :=
  (∀ a : A, matching (review a) = Sum.inr a) ∧
  (∀ (s : S) (a : A), matching s = Sum.inr a → review a = s) ∧
  (∀ (s s' : S), matching s = Sum.inl s' → s' = s)

theorem isLawfulMatchingPrism_def :
    @IsLawfulMatchingPrism S A = fun review matching =>
      (∀ a : A, matching (review a) = Sum.inr a) ∧
      (∀ (s : S) (a : A), matching s = Sum.inr a → review a = s) ∧
      (∀ (s s' : S), matching s = Sum.inl s' → s' = s) := by rfl

/-- Construct a `PrismOptic` from a `(review, matching)` pair. -/
def PrismOptic.ofMatching (review : A → S) (matching : S → S ⊕ A) : PrismOptic S A where
  preview s := (matching s).elim (fun _ => none) some
  review := review

@[simp]
theorem PrismOptic.ofMatching_preview (review : A → S) (matching : S → S ⊕ A) (s : S) :
    (PrismOptic.ofMatching review matching).preview s =
      (matching s).elim (fun _ => none) some := by rfl

@[simp]
theorem PrismOptic.ofMatching_review (review : A → S) (matching : S → S ⊕ A) (a : A) :
    (PrismOptic.ofMatching review matching).review a = review a := by rfl

/-- Equivalence between `IsLawfulPrism p` and the three `matching` prism laws for `p.matching`. -/
theorem isLawfulPrism_iff_matching (p : PrismOptic S A) :
    IsLawfulPrism p ↔ IsLawfulMatchingPrism p.review p.matching := by
  constructor
  · intro hp
    exact ⟨fun a => (p.matching_eq_inr_iff _ _).mpr (hp.preview_review a),
      fun s a h => hp.review_preview ((p.matching_eq_inr_iff s a).mp h),
      fun s s' h => ((p.matching_eq_inl_iff s s').mp h).2.symm⟩
  · rintro ⟨h1, h2, _⟩
    exact ⟨fun a => (p.matching_eq_inr_iff _ _).mp (h1 a),
      fun s a h => h2 s a ((p.matching_eq_inr_iff s a).mpr h)⟩

/-- Canonical bijection between lawful `PrismOptic`s and lawful `(review, matching)` pairs. -/
def lawfulPrismEquivLawfulMatching (S : Type u) (A : Type v) :
    {p : PrismOptic S A // IsLawfulPrism p} ≃
      {rm : (A → S) × (S → S ⊕ A) // IsLawfulMatchingPrism rm.1 rm.2} where
  toFun p := ⟨(p.1.review, p.1.matching), (isLawfulPrism_iff_matching p.1).mp p.2⟩
  invFun rm :=
    ⟨PrismOptic.ofMatching rm.1.1 rm.1.2, by
      rcases rm with ⟨⟨rev, mat⟩, h1, h2, _⟩
      dsimp only at h1 h2
      refine ⟨fun a => by simp [h1 a], fun s a hs => ?_⟩
      cases hm : mat s with
      | inl s' => simp [hm] at hs
      | inr a' =>
        simp only [PrismOptic.ofMatching_preview, hm, Sum.elim_inr, Option.some.injEq] at hs
        subst hs
        exact h2 s a' hm⟩
  left_inv p := by
    apply Subtype.ext; apply PrismOptic.ext
    · funext s
      simp only [PrismOptic.ofMatching_preview]
      unfold PrismOptic.matching
      cases p.1.preview s <;> rfl
    · rfl
  right_inv rm := by
    apply Subtype.ext
    rcases rm with ⟨⟨rev, mat⟩, _, _, h3⟩
    dsimp only at h3
    apply Prod.ext
    · rfl
    · funext s
      unfold PrismOptic.matching
      simp only [PrismOptic.ofMatching_preview]
      cases hm : mat s with
      | inl s' => exact congrArg Sum.inl (h3 s s' hm).symm
      | inr a => rfl

/-- The identity prism on `S`. -/
def PrismOptic.id (S : Type u) : PrismOptic S S where
  preview := some
  review := _root_.id

@[simp] theorem PrismOptic.id_preview (S : Type u) (s : S) :
    (PrismOptic.id S).preview s = some s := by rfl

@[simp] theorem PrismOptic.id_review (S : Type u) (s : S) :
    (PrismOptic.id S).review s = s := by rfl

/-- Sequential composition of prisms `S ▷ A` and `A ▷ B`. -/
def PrismOptic.comp (p : PrismOptic S A) (q : PrismOptic A B) : PrismOptic S B where
  preview s := (p.preview s).bind q.preview
  review b := p.review (q.review b)

@[simp] theorem PrismOptic.comp_preview (p : PrismOptic S A) (q : PrismOptic A B) (s : S) :
    (p.comp q).preview s = (p.preview s).bind q.preview := by rfl

@[simp] theorem PrismOptic.comp_review (p : PrismOptic S A) (q : PrismOptic A B) (b : B) :
    (p.comp q).review b = p.review (q.review b) := by rfl

@[simp] theorem PrismOptic.id_comp (p : PrismOptic S A) :
    (PrismOptic.id S).comp p = p := by
  apply PrismOptic.ext <;> rfl

@[simp] theorem PrismOptic.comp_id (p : PrismOptic S A) :
    p.comp (PrismOptic.id A) = p := by
  apply PrismOptic.ext
  · funext s; simp only [PrismOptic.comp_preview, PrismOptic.id_preview]; cases p.preview s <;> rfl
  · rfl

theorem PrismOptic.comp_assoc {C : Type u₁}
    (p : PrismOptic S A) (q : PrismOptic A B) (r : PrismOptic B C) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  apply PrismOptic.ext
  · funext s; simp only [PrismOptic.comp_preview]; cases p.preview s <;> rfl
  · rfl

/-- Left summand prism focusing on `α` inside `α ⊕ β`. -/
def PrismOptic.inl (α : Type u) (β : Type v) : PrismOptic (α ⊕ β) α where
  preview := Sum.elim some (fun _ => none)
  review := Sum.inl

@[simp] theorem PrismOptic.inl_preview_inl (α : Type u) (β : Type v) (a : α) :
    (PrismOptic.inl α β).preview (Sum.inl a) = some a := by rfl

@[simp] theorem PrismOptic.inl_preview_inr (α : Type u) (β : Type v) (b : β) :
    (PrismOptic.inl α β).preview (Sum.inr b) = none := by rfl

@[simp] theorem PrismOptic.inl_review (α : Type u) (β : Type v) (a : α) :
    (PrismOptic.inl α β).review a = Sum.inl a := by rfl

/-- Right summand prism focusing on `β` inside `α ⊕ β`. -/
def PrismOptic.inr (α : Type u) (β : Type v) : PrismOptic (α ⊕ β) β where
  preview := Sum.elim (fun _ => none) some
  review := Sum.inr

@[simp] theorem PrismOptic.inr_preview_inl (α : Type u) (β : Type v) (a : α) :
    (PrismOptic.inr α β).preview (Sum.inl a) = none := by rfl

@[simp] theorem PrismOptic.inr_preview_inr (α : Type u) (β : Type v) (b : β) :
    (PrismOptic.inr α β).preview (Sum.inr b) = some b := by rfl

@[simp] theorem PrismOptic.inr_review (α : Type u) (β : Type v) (b : β) :
    (PrismOptic.inr α β).review b = Sum.inr b := by rfl

/-- Option prism focusing on `α` inside `Option α`. -/
def PrismOptic.optionSome (α : Type u) : PrismOptic (Option α) α where
  preview := _root_.id
  review := some

@[simp] theorem PrismOptic.optionSome_preview (α : Type u) (x : Option α) :
    (PrismOptic.optionSome α).preview x = x := by rfl

@[simp] theorem PrismOptic.optionSome_review (α : Type u) (a : α) :
    (PrismOptic.optionSome α).review a = some a := by rfl

/-- Bifunctorial action of prisms on coproducts via `Sum.map`. -/
def PrismOptic.mapSum {S₁ : Type u₁} {A₁ : Type v₁} {S₂ : Type u₂} {A₂ : Type v₂}
    (p : PrismOptic S₁ A₁) (q : PrismOptic S₂ A₂) : PrismOptic (S₁ ⊕ S₂) (A₁ ⊕ A₂) where
  preview
    | Sum.inl s₁ => (p.preview s₁).map Sum.inl
    | Sum.inr s₂ => (q.preview s₂).map Sum.inr
  review := Sum.map p.review q.review

@[simp] theorem PrismOptic.mapSum_preview_inl {S₁ : Type u₁} {A₁ : Type v₁}
    {S₂ : Type u₂} {A₂ : Type v₂} (p : PrismOptic S₁ A₁) (q : PrismOptic S₂ A₂) (s₁ : S₁) :
    (p.mapSum q).preview (Sum.inl s₁) = (p.preview s₁).map Sum.inl := by rfl

@[simp] theorem PrismOptic.mapSum_preview_inr {S₁ : Type u₁} {A₁ : Type v₁}
    {S₂ : Type u₂} {A₂ : Type v₂} (p : PrismOptic S₁ A₁) (q : PrismOptic S₂ A₂) (s₂ : S₂) :
    (p.mapSum q).preview (Sum.inr s₂) = (q.preview s₂).map Sum.inr := by rfl

@[simp] theorem PrismOptic.mapSum_review {S₁ : Type u₁} {A₁ : Type v₁}
    {S₂ : Type u₂} {A₂ : Type v₂} (p : PrismOptic S₁ A₁) (q : PrismOptic S₂ A₂) (x : A₁ ⊕ A₂) :
    (p.mapSum q).review x = Sum.map p.review q.review x := by rfl

@[simp] theorem PrismOptic.mapSum_id (S₁ : Type u₁) (S₂ : Type u₂) :
    (PrismOptic.id S₁).mapSum (PrismOptic.id S₂) = PrismOptic.id (S₁ ⊕ S₂) := by
  apply PrismOptic.ext <;> (funext x; cases x <;> rfl)

theorem PrismOptic.mapSum_comp {S₁ : Type u₁} {A₁ : Type v₁} {B₁ : Type u}
    {S₂ : Type u₂} {A₂ : Type v₂} {B₂ : Type v}
    (p₁ : PrismOptic S₁ A₁) (q₁ : PrismOptic A₁ B₁)
    (p₂ : PrismOptic S₂ A₂) (q₂ : PrismOptic A₂ B₂) :
    (p₁.comp q₁).mapSum (p₂.comp q₂) = (p₁.mapSum p₂).comp (q₁.mapSum q₂) := by
  apply PrismOptic.ext
  · funext x
    cases x with
    | inl s₁ =>
      simp only [PrismOptic.mapSum_preview_inl, PrismOptic.comp_preview]
      cases p₁.preview s₁ <;> rfl
    | inr s₂ =>
      simp only [PrismOptic.mapSum_preview_inr, PrismOptic.comp_preview]
      cases p₂.preview s₂ <;> rfl
  · funext x; cases x <;> rfl

theorem PrismOptic.mapSum_comp_inl {S₁ : Type u₁} {A₁ : Type v₁}
    {S₂ : Type u₂} {A₂ : Type v₂} (p : PrismOptic S₁ A₁) (q : PrismOptic S₂ A₂) :
    (p.mapSum q).comp (PrismOptic.inl A₁ A₂) = (PrismOptic.inl S₁ S₂).comp p := by
  apply PrismOptic.ext
  · funext x
    cases x with
    | inl s₁ =>
      simp only [PrismOptic.comp_preview, PrismOptic.mapSum_preview_inl,
        PrismOptic.inl_preview_inl, Option.bind_some]
      cases p.preview s₁ <;> rfl
    | inr s₂ =>
      simp only [PrismOptic.comp_preview, PrismOptic.mapSum_preview_inr,
        PrismOptic.inl_preview_inr]
      cases q.preview s₂ <;> rfl
  · rfl

theorem PrismOptic.mapSum_comp_inr {S₁ : Type u₁} {A₁ : Type v₁}
    {S₂ : Type u₂} {A₂ : Type v₂} (p : PrismOptic S₁ A₁) (q : PrismOptic S₂ A₂) :
    (p.mapSum q).comp (PrismOptic.inr A₁ A₂) = (PrismOptic.inr S₁ S₂).comp q := by
  apply PrismOptic.ext
  · funext x
    cases x with
    | inl s₁ =>
      simp only [PrismOptic.comp_preview, PrismOptic.mapSum_preview_inl,
        PrismOptic.inr_preview_inl]
      cases p.preview s₁ <;> rfl
    | inr s₂ =>
      simp only [PrismOptic.comp_preview, PrismOptic.mapSum_preview_inr,
        PrismOptic.inr_preview_inr, Option.bind_some]
      cases q.preview s₂ <;> rfl
  · rfl

@[simp] theorem isLawfulPrism_id (S : Type u) : IsLawfulPrism (PrismOptic.id S) :=
  ⟨fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩

theorem isLawfulPrism_comp {p : PrismOptic S A} {q : PrismOptic A B}
    (hp : IsLawfulPrism p) (hq : IsLawfulPrism q) : IsLawfulPrism (p.comp q) := by
  refine ⟨fun b => by simp [hp.preview_review, hq.preview_review], fun s b h => ?_⟩
  simp only [PrismOptic.comp_preview] at h
  cases hps : p.preview s with
  | none => simp [hps] at h
  | some a =>
    simp only [hps, Option.bind_some] at h
    simp only [PrismOptic.comp_review, hq.review_preview h, hp.review_preview hps]

@[simp] theorem isLawfulPrism_inl (α : Type u) (β : Type v) :
    IsLawfulPrism (PrismOptic.inl α β) := by
  refine ⟨fun _ => rfl, fun s a h => ?_⟩
  cases s with
  | inl a' => simp only [PrismOptic.inl_preview_inl, Option.some.injEq] at h; simp [h]
  | inr b => simp at h

@[simp] theorem isLawfulPrism_inr (α : Type u) (β : Type v) :
    IsLawfulPrism (PrismOptic.inr α β) := by
  refine ⟨fun _ => rfl, fun s b h => ?_⟩
  cases s with
  | inl a => simp at h
  | inr b' => simp only [PrismOptic.inr_preview_inr, Option.some.injEq] at h; simp [h]

@[simp] theorem isLawfulPrism_optionSome (α : Type u) :
    IsLawfulPrism (PrismOptic.optionSome α) :=
  ⟨fun _ => rfl, fun _ _ h => h.symm⟩

theorem isLawfulPrism_mapSum {S₁ : Type u₁} {A₁ : Type v₁} {S₂ : Type u₂} {A₂ : Type v₂}
    {p : PrismOptic S₁ A₁} {q : PrismOptic S₂ A₂}
    (hp : IsLawfulPrism p) (hq : IsLawfulPrism q) : IsLawfulPrism (p.mapSum q) := by
  refine ⟨fun x => by cases x <;> simp [hp.preview_review, hq.preview_review], fun s x h => ?_⟩
  cases s with
  | inl s₁ =>
    simp only [PrismOptic.mapSum_preview_inl] at h
    cases hps : p.preview s₁ with
    | none => simp [hps] at h
    | some a₁ =>
      simp only [hps, Option.map_some, Option.some.injEq] at h; subst h
      simp [hp.review_preview hps]
  | inr s₂ =>
    simp only [PrismOptic.mapSum_preview_inr] at h
    cases hqs : q.preview s₂ with
    | none => simp [hqs] at h
    | some a₂ =>
      simp only [hqs, Option.map_some, Option.some.injEq] at h; subst h
      simp [hq.review_preview hqs]

/-! ### Section 3: Sum-Decomposition Classification of Lawful Prisms -/

private def sumDecompToFun (p : PrismOptic S A) (s : S) : A ⊕ {s : S // p.preview s = none} :=
  match h : p.preview s with
  | some a => Sum.inl a
  | none => Sum.inr ⟨s, h⟩

private theorem sumDecompToFun_of_some (p : PrismOptic S A) {s : S} {a : A}
    (h : p.preview s = some a) : sumDecompToFun p s = Sum.inl a := by
  unfold sumDecompToFun; split
  · rename_i a' h'; exact congrArg Sum.inl (Option.some.inj (h'.symm.trans h))
  · rename_i h'; cases (h'.symm.trans h)

private theorem sumDecompToFun_of_none (p : PrismOptic S A) {s : S}
    (h : p.preview s = none) : sumDecompToFun p s = Sum.inr ⟨s, h⟩ := by
  unfold sumDecompToFun; split
  · rename_i a' h'; cases (h'.symm.trans h)
  · rfl

/-- Explicit sum decomposition `S ≃ A ⊕ {s : S // p.preview s = none}` induced by a lawful
prism `p : PrismOptic S A`. -/
def PrismOptic.sumDecompositionEquiv (p : PrismOptic S A) (hp : IsLawfulPrism p) :
    S ≃ A ⊕ {s : S // p.preview s = none} where
  toFun := sumDecompToFun p
  invFun
    | Sum.inl a => p.review a
    | Sum.inr r => r.1
  left_inv s := by
    cases h : p.preview s with
    | some a => rw [sumDecompToFun_of_some p h]; exact hp.review_preview h
    | none => rw [sumDecompToFun_of_none p h]
  right_inv x := by
    cases x with
    | inl a => exact sumDecompToFun_of_some p (hp.preview_review a)
    | inr r => exact sumDecompToFun_of_none p r.2

@[simp] theorem PrismOptic.sumDecompositionEquiv_review (p : PrismOptic S A)
    (hp : IsLawfulPrism p) (a : A) :
    p.sumDecompositionEquiv hp (p.review a) = Sum.inl a :=
  (p.sumDecompositionEquiv hp).apply_symm_apply (Sum.inl a)

@[simp] theorem PrismOptic.sumDecompositionEquiv_symm_inl (p : PrismOptic S A)
    (hp : IsLawfulPrism p) (a : A) :
    (p.sumDecompositionEquiv hp).symm (Sum.inl a) = p.review a := by rfl

@[simp] theorem PrismOptic.sumDecompositionEquiv_symm_inr (p : PrismOptic S A)
    (hp : IsLawfulPrism p) (r : {s : S // p.preview s = none}) :
    (p.sumDecompositionEquiv hp).symm (Sum.inr r) = r.1 := by rfl

theorem PrismOptic.sumDecompositionEquiv_preview (p : PrismOptic S A)
    (hp : IsLawfulPrism p) (s : S) :
    (p.sumDecompositionEquiv hp s).elim some (fun _ => none) = p.preview s := by
  change (sumDecompToFun p s).elim some (fun _ => none) = p.preview s
  cases h : p.preview s with
  | some a => rw [sumDecompToFun_of_some p h]; rfl
  | none => rw [sumDecompToFun_of_none p h]; rfl

/-- Exact classification of lawful prisms: `p : PrismOptic S A` is lawful if and only if `S`
decomposes as `A ⊕ R` compatibly with `p.review` and `p.preview`. -/
theorem lawfulPrism_iff_sumDecomposition (p : PrismOptic S A) :
    IsLawfulPrism p ↔
      ∃ (R : Type u) (e : S ≃ A ⊕ R),
        (∀ a : A, e (p.review a) = Sum.inl a) ∧
        (∀ s : S, p.preview s = (e s).elim some (fun _ => none)) := by
  constructor
  · intro hp
    exact ⟨{s : S // p.preview s = none}, p.sumDecompositionEquiv hp,
      fun a => p.sumDecompositionEquiv_review hp a,
      fun s => (p.sumDecompositionEquiv_preview hp s).symm⟩
  · rintro ⟨R, e, hrev, hprev⟩
    refine ⟨fun a => by rw [hprev (p.review a), hrev a]; rfl, fun s a h => ?_⟩
    rw [hprev s] at h
    cases hes : e s with
    | inl a' =>
      rw [hes] at h
      simp only [Sum.elim_inl, Option.some.injEq] at h
      subst h
      exact e.injective ((hrev a').trans hes.symm)
    | inr r => rw [hes] at h; simp at h

private def rightOfInlFixFun {R₁ : Type u₁} {R₂ : Type u₂}
    (e : A ⊕ R₁ ≃ A ⊕ R₂) (hfix : ∀ a : A, e (Sum.inl a) = Sum.inl a) (r₁ : R₁) : R₂ :=
  match h : e (Sum.inr r₁) with
  | Sum.inr r₂ => r₂
  | Sum.inl a => False.elim (Sum.inl_ne_inr (e.injective ((hfix a).trans h.symm)))

private theorem rightOfInlFixFun_eq {R₁ : Type u₁} {R₂ : Type u₂}
    (e : A ⊕ R₁ ≃ A ⊕ R₂) (hfix : ∀ a : A, e (Sum.inl a) = Sum.inl a)
    {r₁ : R₁} {r₂ : R₂} (h : e (Sum.inr r₁) = Sum.inr r₂) :
    rightOfInlFixFun e hfix r₁ = r₂ := by
  unfold rightOfInlFixFun; split
  · rename_i r₂' h'; exact Sum.inr.inj (h'.symm.trans h)
  · rename_i a h'; exact False.elim (Sum.inl_ne_inr (h'.symm.trans h))

private def sumEquivRightOfInlFix {R₁ : Type u₁} {R₂ : Type u₂}
    (e : A ⊕ R₁ ≃ A ⊕ R₂) (hfix : ∀ a : A, e (Sum.inl a) = Sum.inl a) : R₁ ≃ R₂ where
  toFun := rightOfInlFixFun e hfix
  invFun := rightOfInlFixFun e.symm (fun a => (e.symm_apply_eq).mpr (hfix a).symm)
  left_inv r₁ := by
    cases h : e (Sum.inr r₁) with
    | inl a => exact False.elim (Sum.inl_ne_inr (e.injective ((hfix a).trans h.symm)))
    | inr r₂ =>
      rw [rightOfInlFixFun_eq e hfix h]
      exact rightOfInlFixFun_eq e.symm _ ((e.symm_apply_eq).mpr h.symm)
  right_inv r₂ := by
    have hsymm : ∀ a : A, e.symm (Sum.inl a) = Sum.inl a :=
      fun a => (e.symm_apply_eq).mpr (hfix a).symm
    cases h : e.symm (Sum.inr r₂) with
    | inl a => exact False.elim (Sum.inl_ne_inr (e.symm.injective ((hsymm a).trans h.symm)))
    | inr r₁ =>
      rw [rightOfInlFixFun_eq e.symm hsymm h]
      exact rightOfInlFixFun_eq e hfix ((e.symm_apply_eq).mp h).symm

/-- Uniqueness of the residual type up to explicit equivalence: any two sum decompositions of
a prism `p : PrismOptic S A` have equivalent residuals `R₁ ≃ R₂`. -/
def lawfulPrismResidualEquiv {R₁ : Type u₁} {R₂ : Type u₂}
    (p : PrismOptic S A) (e₁ : S ≃ A ⊕ R₁) (e₂ : S ≃ A ⊕ R₂)
    (h₁ : ∀ a : A, e₁ (p.review a) = Sum.inl a)
    (h₂ : ∀ a : A, e₂ (p.review a) = Sum.inl a) : R₁ ≃ R₂ :=
  sumEquivRightOfInlFix (e₁.symm.trans e₂) (fun a => by
    have hs : e₁.symm (Sum.inl a) = p.review a := (e₁.symm_apply_eq).mpr (h₁ a).symm
    simp [hs, h₂ a])

theorem lawfulPrismResidualEquiv_spec {R₁ : Type u₁} {R₂ : Type u₂}
    (p : PrismOptic S A) (e₁ : S ≃ A ⊕ R₁) (e₂ : S ≃ A ⊕ R₂)
    (h₁ : ∀ a : A, e₁ (p.review a) = Sum.inl a)
    (h₂ : ∀ a : A, e₂ (p.review a) = Sum.inl a) (r₁ : R₁) :
    e₂ (e₁.symm (Sum.inr r₁)) =
      Sum.inr (lawfulPrismResidualEquiv p e₁ e₂ h₁ h₂ r₁) := by
  cases h : e₂ (e₁.symm (Sum.inr r₁)) with
  | inr r₂ =>
    have hfix : ∀ a : A, (e₁.symm.trans e₂) (Sum.inl a) = Sum.inl a := fun a => by
      have hs : e₁.symm (Sum.inl a) = p.review a := (e₁.symm_apply_eq).mpr (h₁ a).symm
      simp [hs, h₂ a]
    have heq : lawfulPrismResidualEquiv p e₁ e₂ h₁ h₂ r₁ = r₂ :=
      rightOfInlFixFun_eq (e₁.symm.trans e₂) hfix h
    rw [heq]
  | inl a =>
    have hs₁ : e₁.symm (Sum.inl a) = p.review a := (e₁.symm_apply_eq).mpr (h₁ a).symm
    have hfix : e₂ (e₁.symm (Sum.inl a)) = Sum.inl a := by rw [hs₁, h₂ a]
    exact False.elim (Sum.inl_ne_inr (e₁.symm.injective (e₂.injective (hfix.trans h.symm))))

end Prisms

/-! ### Section 4: Coproduct Extensivity -/

section Extensivity

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Classification of predicates over `α ⊕ β` as pairs of predicates over `α` and `β`. -/
def sumPredEquiv (α : Type u) (β : Type v) :
    (α ⊕ β → Prop) ≃ (α → Prop) × (β → Prop) where
  toFun P := (fun a => P (Sum.inl a), fun b => P (Sum.inr b))
  invFun pq := Sum.elim pq.1 pq.2
  left_inv P := by funext x; cases x <;> rfl
  right_inv pq := by cases pq; rfl

@[simp] theorem sumPredEquiv_apply (α : Type u) (β : Type v) (P : α ⊕ β → Prop) :
    sumPredEquiv α β P = (fun a => P (Sum.inl a), fun b => P (Sum.inr b)) := by rfl

@[simp] theorem sumPredEquiv_symm_apply_inl (α : Type u) (β : Type v)
    (P : α → Prop) (Q : β → Prop) (a : α) :
    (sumPredEquiv α β).symm (P, Q) (Sum.inl a) = P a := by rfl

@[simp] theorem sumPredEquiv_symm_apply_inr (α : Type u) (β : Type v)
    (P : α → Prop) (Q : β → Prop) (b : β) :
    (sumPredEquiv α β).symm (P, Q) (Sum.inr b) = Q b := by rfl

/-- Classification of subtypes over `α ⊕ β` as coproducts of subtypes over `α` and `β`. -/
def sumSubtypeEquiv (P : α ⊕ β → Prop) :
    {x : α ⊕ β // P x} ≃ {a : α // P (Sum.inl a)} ⊕ {b : β // P (Sum.inr b)} where
  toFun
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
  invFun
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv x := by rcases x with ⟨a | b, h⟩ <;> rfl
  right_inv y := by rcases y with ⟨a, h⟩ | ⟨b, h⟩ <;> rfl

@[simp] theorem sumSubtypeEquiv_apply_inl (P : α ⊕ β → Prop) (a : α) (ha : P (Sum.inl a)) :
    sumSubtypeEquiv P ⟨Sum.inl a, ha⟩ = Sum.inl ⟨a, ha⟩ := by rfl

@[simp] theorem sumSubtypeEquiv_apply_inr (P : α ⊕ β → Prop) (b : β) (hb : P (Sum.inr b)) :
    sumSubtypeEquiv P ⟨Sum.inr b, hb⟩ = Sum.inr ⟨b, hb⟩ := by rfl

@[simp] theorem sumSubtypeEquiv_symm_inl (P : α ⊕ β → Prop) (a : {a : α // P (Sum.inl a)}) :
    (sumSubtypeEquiv P).symm (Sum.inl a) = ⟨Sum.inl a.1, a.2⟩ := by rfl

@[simp] theorem sumSubtypeEquiv_symm_inr (P : α ⊕ β → Prop) (b : {b : β // P (Sum.inr b)}) :
    (sumSubtypeEquiv P).symm (Sum.inr b) = ⟨Sum.inr b.1, b.2⟩ := by rfl

private def fiberEquivToFun (f : γ → α ⊕ β) (c : γ) :
    {p : γ × α // f p.1 = Sum.inl p.2} ⊕ {p : γ × β // f p.1 = Sum.inr p.2} :=
  match h : f c with
  | Sum.inl a => Sum.inl ⟨(c, a), h⟩
  | Sum.inr b => Sum.inr ⟨(c, b), h⟩

private theorem fiberEquivToFun_of_inl (f : γ → α ⊕ β) {c : γ} {a : α} (h : f c = Sum.inl a) :
    fiberEquivToFun f c = Sum.inl ⟨(c, a), h⟩ := by
  unfold fiberEquivToFun; split
  · rename_i a' h'
    have ha : a' = a := Sum.inl.inj (h'.symm.trans h)
    subst ha; rfl
  · rename_i b' h'; exact False.elim (Sum.inl_ne_inr (h.symm.trans h'))

private theorem fiberEquivToFun_of_inr (f : γ → α ⊕ β) {c : γ} {b : β} (h : f c = Sum.inr b) :
    fiberEquivToFun f c = Sum.inr ⟨(c, b), h⟩ := by
  unfold fiberEquivToFun; split
  · rename_i a' h'; exact False.elim (Sum.inl_ne_inr (h'.symm.trans h))
  · rename_i b' h'
    have hb : b' = b := Sum.inr.inj (h'.symm.trans h)
    subst hb; rfl

/-- Fiber/pullback decomposition of any map `f : γ → α ⊕ β`: `γ` is canonically equivalent to
the coproduct of the pullbacks of `f` along `Sum.inl` and `Sum.inr`. -/
def coproductExtensivityFiberEquiv (f : γ → α ⊕ β) :
    γ ≃ {p : γ × α // f p.1 = Sum.inl p.2} ⊕ {p : γ × β // f p.1 = Sum.inr p.2} where
  toFun := fiberEquivToFun f
  invFun
    | Sum.inl p => p.1.1
    | Sum.inr p => p.1.1
  left_inv c := by
    cases h : f c with
    | inl a => rw [fiberEquivToFun_of_inl f h]
    | inr b => rw [fiberEquivToFun_of_inr f h]
  right_inv x := by
    rcases x with ⟨⟨c, a⟩, h⟩ | ⟨⟨c, b⟩, h⟩
    · exact fiberEquivToFun_of_inl f h
    · exact fiberEquivToFun_of_inr f h

@[simp] theorem coproductExtensivityFiberEquiv_symm_inl (f : γ → α ⊕ β)
    (p : {p : γ × α // f p.1 = Sum.inl p.2}) :
    (coproductExtensivityFiberEquiv f).symm (Sum.inl p) = p.1.1 := by rfl

@[simp] theorem coproductExtensivityFiberEquiv_symm_inr (f : γ → α ⊕ β)
    (p : {p : γ × β // f p.1 = Sum.inr p.2}) :
    (coproductExtensivityFiberEquiv f).symm (Sum.inr p) = p.1.1 := by rfl

theorem coproductExtensivityFiberEquiv_comp_f (f : γ → α ⊕ β)
    (x : {p : γ × α // f p.1 = Sum.inl p.2} ⊕ {p : γ × β // f p.1 = Sum.inr p.2}) :
    f ((coproductExtensivityFiberEquiv f).symm x) =
      Sum.map (fun p => p.1.2) (fun p => p.1.2) x := by
  rcases x with ⟨⟨c, a⟩, h⟩ | ⟨⟨c, b⟩, h⟩ <;> exact h

/-- Elementary pullback-square predicate in `Type`: a commutative square `(p₁, p₂)` over
`(f, g)` is a pullback when every matching pair `(x, y)` with `f x = g y` lifts uniquely to `P`.
-/
def IsTypePullback {X : Type u₁} {Y : Type u₂} {Z : Type u₃} {P : Type u₄}
    (f : X → Z) (g : Y → Z) (p₁ : P → X) (p₂ : P → Y) : Prop :=
  (∀ p : P, f (p₁ p) = g (p₂ p)) ∧
  ∀ (x : X) (y : Y), f x = g y → ∃! p : P, p₁ p = x ∧ p₂ p = y

theorem isTypePullback_def {X : Type u₁} {Y : Type u₂} {Z : Type u₃} {P : Type u₄} :
    @IsTypePullback X Y Z P = fun f g p₁ p₂ =>
      (∀ p : P, f (p₁ p) = g (p₂ p)) ∧
      ∀ (x : X) (y : Y), f x = g y → ∃! p : P, p₁ p = x ∧ p₂ p = y := by rfl

theorem isTypePullback_iff {X : Type u₁} {Y : Type u₂} {Z : Type u₃} {P : Type u₄}
    (f : X → Z) (g : Y → Z) (p₁ : P → X) (p₂ : P → Y) :
    IsTypePullback f g p₁ p₂ ↔
      (∀ p : P, f (p₁ p) = g (p₂ p)) ∧
      ∀ (x : X) (y : Y), f x = g y → ∃! p : P, p₁ p = x ∧ p₂ p = y := by exact Iff.rfl

/-- Pullback-square extensivity characterization (Carboni–Lack–Walters): given two commutative
squares over `Sum.inl` and `Sum.inr`, both squares are pullbacks if and only if the induced
cotupling `Sum.elim i₁ i₂ : γ₁ ⊕ γ₂ → γ` is bijective. -/
theorem isExtensivityPullback_iff {γ₁ : Type u₁} {γ₂ : Type u₂}
    (f : γ → α ⊕ β) (i₁ : γ₁ → γ) (i₂ : γ₂ → γ) (f₁ : γ₁ → α) (f₂ : γ₂ → β)
    (h₁ : ∀ x : γ₁, f (i₁ x) = Sum.inl (f₁ x))
    (h₂ : ∀ y : γ₂, f (i₂ y) = Sum.inr (f₂ y)) :
    (IsTypePullback f Sum.inl i₁ f₁ ∧ IsTypePullback f Sum.inr i₂ f₂) ↔
      Function.Bijective (Sum.elim i₁ i₂) := by
  constructor
  · rintro ⟨⟨_, hpb₁⟩, ⟨_, hpb₂⟩⟩
    refine ⟨fun z₁ z₂ hz => ?_, fun c => ?_⟩
    · rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
      · simp only [Sum.elim_inl] at hz
        have hf₁ : f₁ x₁ = f₁ x₂ := by
          have := congrArg f hz; rw [h₁ x₁, h₁ x₂] at this; exact Sum.inl.inj this
        obtain ⟨u, _, hu⟩ := hpb₁ (i₁ x₂) (f₁ x₂) (h₁ x₂)
        exact congrArg Sum.inl ((hu x₁ ⟨hz, hf₁⟩).trans (hu x₂ ⟨rfl, rfl⟩).symm)
      · simp only [Sum.elim_inl, Sum.elim_inr] at hz
        have := congrArg f hz; rw [h₁ x₁, h₂ y₂] at this
        exact False.elim (Sum.inl_ne_inr this)
      · simp only [Sum.elim_inr, Sum.elim_inl] at hz
        have := congrArg f hz; rw [h₂ y₁, h₁ x₂] at this
        exact False.elim (Sum.inr_ne_inl this)
      · simp only [Sum.elim_inr] at hz
        have hf₂ : f₂ y₁ = f₂ y₂ := by
          have := congrArg f hz; rw [h₂ y₁, h₂ y₂] at this; exact Sum.inr.inj this
        obtain ⟨u, _, hu⟩ := hpb₂ (i₂ y₂) (f₂ y₂) (h₂ y₂)
        exact congrArg Sum.inr ((hu y₁ ⟨hz, hf₂⟩).trans (hu y₂ ⟨rfl, rfl⟩).symm)
    · cases hc : f c with
      | inl a => obtain ⟨x, ⟨hx, _⟩, _⟩ := hpb₁ c a hc; exact ⟨Sum.inl x, hx⟩
      | inr b => obtain ⟨y, ⟨hy, _⟩, _⟩ := hpb₂ c b hc; exact ⟨Sum.inr y, hy⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨⟨h₁, fun c a hfc => ?_⟩, ⟨h₂, fun c b hfc => ?_⟩⟩
    · obtain ⟨z, hz⟩ := hsurj c
      cases z with
      | inl x =>
        simp only [Sum.elim_inl] at hz
        have hfx : f₁ x = a := by
          have := h₁ x; rw [hz, hfc] at this; exact Sum.inl.inj this.symm
        refine ⟨x, ⟨hz, hfx⟩, fun x' ⟨hx', _⟩ => Sum.inl.inj (hinj (by simp [hx', hz]))⟩
      | inr y =>
        simp only [Sum.elim_inr] at hz
        have := h₂ y; rw [hz, hfc] at this; exact False.elim (Sum.inl_ne_inr this)
    · obtain ⟨z, hz⟩ := hsurj c
      cases z with
      | inl x =>
        simp only [Sum.elim_inl] at hz
        have := h₁ x; rw [hz, hfc] at this; exact False.elim (Sum.inr_ne_inl this)
      | inr y =>
        simp only [Sum.elim_inr] at hz
        have hfy : f₂ y = b := by
          have := h₂ y; rw [hz, hfc] at this; exact Sum.inr.inj this.symm
        refine ⟨y, ⟨hz, hfy⟩, fun y' ⟨hy', _⟩ => Sum.inr.inj (hinj (by simp [hy', hz]))⟩

end Extensivity

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

private def fin3CycleEquiv : Bool ⊕ Fin 3 ≃ Bool ⊕ Fin 3 where
  toFun
    | Sum.inl false => Sum.inr 0
    | Sum.inl true => Sum.inl false
    | Sum.inr ⟨0, _⟩ => Sum.inr 1
    | Sum.inr ⟨1, _⟩ => Sum.inr 2
    | Sum.inr ⟨2, _⟩ => Sum.inl true
  invFun
    | Sum.inl false => Sum.inl true
    | Sum.inl true => Sum.inr 2
    | Sum.inr ⟨0, _⟩ => Sum.inl false
    | Sum.inr ⟨1, _⟩ => Sum.inr 0
    | Sum.inr ⟨2, _⟩ => Sum.inr 1
  left_inv x := by
    rcases x with b | i
    · cases b <;> rfl
    · fin_cases i <;> rfl
  right_inv x := by
    rcases x with b | i
    · cases b <;> rfl
    · fin_cases i <;> rfl

/-- Concrete non-degenerate multi-step witness for `sumCancelRight_finiteEquiv`: a 5-cycle
threading `false ↦ 0 ↦ 1 ↦ 2 ↦ true ↦ false` through all three points of `Fin 3` exits in
exactly `3` steps and cancels to Boolean negation. -/
theorem exists_sumCancelRight_nontrivial_fin3_witness :
    ∃ e : Bool ⊕ Fin 3 ≃ Bool ⊕ Fin 3,
      sumCancelRightSteps e false = 3 ∧
      sumCancelRight_finiteEquiv e false = true ∧
      sumCancelRight_finiteEquiv e true = false := by
  refine ⟨fin3CycleEquiv, ?_, ?_, ?_⟩
  · have h0 : sumCancelRightOrbit fin3CycleEquiv false 0 = Sum.inr 0 := rfl
    have h1 : sumCancelRightOrbit fin3CycleEquiv false 1 = Sum.inr 1 := rfl
    have h2 : sumCancelRightOrbit fin3CycleEquiv false 2 = Sum.inr 2 := rfl
    have h3 : sumCancelRightOrbit fin3CycleEquiv false 3 = Sum.inl true := rfl
    have hle : sumCancelRightSteps fin3CycleEquiv false ≤ 3 :=
      sumCancelRightSteps_le fin3CycleEquiv false (by rw [h3]; rfl)
    have hge : 3 ≤ sumCancelRightSteps fin3CycleEquiv false := by
      by_contra hlt
      have hsp := sumCancelRightSteps_spec fin3CycleEquiv false
      have hcases : sumCancelRightSteps fin3CycleEquiv false = 0 ∨
          sumCancelRightSteps fin3CycleEquiv false = 1 ∨
          sumCancelRightSteps fin3CycleEquiv false = 2 := by omega
      rcases hcases with hc | hc | hc
      · rw [hc, h0] at hsp; simp at hsp
      · rw [hc, h1] at hsp; simp at hsp
      · rw [hc, h2] at hsp; simp at hsp
    exact Nat.le_antisymm hle hge
  · exact sumCancelRight_finiteEquiv_eq_of_orbit_inl fin3CycleEquiv (a := false) (m := 3)
      (b := true) rfl
  · exact sumCancelRight_finiteEquiv_of_inl fin3CycleEquiv (a := true) (b := false) rfl

/-- Concrete non-degenerate witness of a lawful prism with both matching and non-matching inputs.
-/
theorem exists_lawfulPrism_witness :
    ∃ p : PrismOptic (ℕ ⊕ Bool) ℕ,
      IsLawfulPrism p ∧ p.preview (Sum.inl 7) = some 7 ∧ p.preview (Sum.inr true) = none :=
  ⟨PrismOptic.inl ℕ Bool, isLawfulPrism_inl ℕ Bool, rfl, rfl⟩

/-- Concrete sharpness witness of an unlawful prism satisfying `preview_review` and
`review_injective` while violating `review_preview`. -/
theorem exists_unlawfulPrism_witness :
    ∃ p : PrismOptic Bool Unit,
      (∀ a : Unit, p.preview (p.review a) = some a) ∧
      Function.Injective p.review ∧
      ¬ IsLawfulPrism p := by
  let p : PrismOptic Bool Unit := ⟨fun _ => some (), fun _ => true⟩
  refine ⟨p, fun u => by cases u; rfl, fun u₁ u₂ _ => Subsingleton.elim u₁ u₂, fun hp => ?_⟩
  have h := hp.review_preview (s := false) (a := ()) rfl
  exact Bool.false_ne_true h.symm

/-- Concrete sharpness witness showing `review_preview` alone does not imply `preview_review`. -/
theorem exists_unlawfulPrism_previewReview_failure :
    ∃ p : PrismOptic Bool Bool,
      (∀ (s a : Bool), p.preview s = some a → p.review a = s) ∧
      ¬ IsLawfulPrism p := by
  let p : PrismOptic Bool Bool := ⟨fun _ => none, _root_.id⟩
  refine ⟨p, fun _ _ h => (by cases h), fun hp => ?_⟩
  have h := hp.preview_review false
  cases h

/-- Concrete non-degenerate witness for `isExtensivityPullback_iff` via the even/odd partition
of `ℕ`. -/
theorem exists_extensivityPullback_witness :
    ∃ (f : ℕ → ℕ ⊕ ℕ) (i₁ i₂ f₁ f₂ : ℕ → ℕ),
      (∀ x, f (i₁ x) = Sum.inl (f₁ x)) ∧
      (∀ y, f (i₂ y) = Sum.inr (f₂ y)) ∧
      IsTypePullback f Sum.inl i₁ f₁ ∧
      IsTypePullback f Sum.inr i₂ f₂ ∧
      Function.Bijective (Sum.elim i₁ i₂) := by
  let f : ℕ → ℕ ⊕ ℕ := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  let i₁ : ℕ → ℕ := fun k => 2 * k
  let i₂ : ℕ → ℕ := fun k => 2 * k + 1
  have h₁ : ∀ x, f (i₁ x) = Sum.inl x := fun x => by
    have hmod : (2 * x) % 2 = 0 := by omega
    have hdiv : (2 * x) / 2 = x := by omega
    simp [f, i₁, hmod, hdiv]
  have h₂ : ∀ y, f (i₂ y) = Sum.inr y := fun y => by
    have hdiv : (2 * y + 1) / 2 = y := by omega
    simp [f, i₂, hdiv]
  have hbij : Function.Bijective (Sum.elim i₁ i₂) := by
    refine ⟨fun z₁ z₂ hz => ?_, fun n => ?_⟩
    · rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
      · simp only [Sum.elim_inl, i₁] at hz; exact congrArg Sum.inl (by omega)
      · simp only [Sum.elim_inl, Sum.elim_inr, i₁, i₂] at hz; omega
      · simp only [Sum.elim_inr, Sum.elim_inl, i₁, i₂] at hz; omega
      · simp only [Sum.elim_inr, i₂] at hz; exact congrArg Sum.inr (by omega)
    · by_cases hpar : n % 2 = 0
      · exact ⟨Sum.inl (n / 2), by simp [i₁]; omega⟩
      · exact ⟨Sum.inr (n / 2), by simp [i₂]; omega⟩
  have hpb := (isExtensivityPullback_iff f i₁ i₂ _root_.id _root_.id h₁ h₂).mpr hbij
  exact ⟨f, i₁, i₂, _root_.id, _root_.id, h₁, h₂, hpb.1, hpb.2, hbij⟩

end Data.SumProdMultigrid
