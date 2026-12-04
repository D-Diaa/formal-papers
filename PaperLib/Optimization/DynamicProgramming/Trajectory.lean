module

public import PaperLib.Optimization.DynamicProgramming.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

/-!
# Admissible Dynamic Programming Trajectories and Bellman's Principle of Optimality

Admissible state-action prefix trajectories `Optimization.DPTrajectory` and suffix trajectories
`Optimization.DPTailTrajectory` for finite-horizon deterministic-transition dynamic programs,
cumulative trajectory costs, forward and backward value-to-trajectory minimum identities,
stepwise Bellman optimality characterization, and existence of optimal trajectories.

## Main declarations

- **Prefix trajectories**: `Optimization.DPTrajectory`, `DPTrajectory.ext`,
  `DPTrajectory.initState`, `DPTrajectory.lastState`, `DPTrajectory.nil`,
  `DPTrajectory.nil_initState`, `DPTrajectory.nil_lastState`, `Optimization.dpSnocState`,
  `dpSnocState_of_le`, `dpSnocState_last`, `Optimization.dpSnocAction`, `DPTrajectory.snoc`,
  `DPTrajectory.snoc_initState`, `DPTrajectory.snoc_lastState`,
  `Optimization.dpTrajectoryZeroEquiv`,
  `Optimization.dpTrajectorySuccEquiv`, `Optimization.instFintypeDPTrajectory`,
  `Optimization.dpTrajectoryCost`, `dpTrajectoryCost_def`, `dpTrajectoryCost_apply`,
  `dpTrajectoryCost_nil`, `dpTrajectoryCost_snoc`.
- **Suffix (tail) trajectories**: `Optimization.dpTailBundle`, `Optimization.DPTailTrajectory`,
  `DPTailTrajectory.initState`, `Optimization.dpTailLastEquiv`, `Optimization.dpTailCastEquiv`,
  `Optimization.instFintypeDPTailTrajectory`, `Optimization.dpTailCost`, `dpTailCost_def`,
  `dpTailCost_last`, `dpTailCost_apply`.
- **Trajectory optimality theorems**: `Optimization.dpForwardValue_eq_inf_trajectoryCost`,
  `Optimization.dpBackwardValue_eq_inf_tailCost`,
  `Optimization.dpBackwardValue_zero_eq_inf_trajectoryCost`,
  `Optimization.dpBackwardValue_zero_eq_inf_pointInit`,
  `Optimization.dpTrajectoryCost_eq_dpBackwardValue_iff`,
  `Optimization.exists_optimal_dpTrajectory`.
-/

@[expose] public section

namespace Optimization

universe u v w

section PrivateHelpers

private lemma withTop_add_inf {α ι : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (c : WithTop α) (s : Finset ι) (f : ι → WithTop α) :
    c + s.inf f = s.inf fun i ↦ c + f i := by
  refine le_antisymm (Finset.le_inf fun i hi ↦ add_le_add_right (Finset.inf_le hi) c) ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · rw [WithTop.top_add]; exact le_top
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf s hs f; rw [hmin]; exact Finset.inf_le hi

private lemma withTop_inf_add {α ι : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (s : Finset ι) (f : ι → WithTop α) (c : WithTop α) :
    s.inf f + c = s.inf fun i ↦ f i + c := by simpa only [add_comm] using withTop_add_inf c s f

end PrivateHelpers

/-! ### 1. Admissible state-action prefix trajectories -/

section Trajectories

variable {T : ℕ} (S : Fin (T + 1) → Type*) (A : ∀ t : Fin T, S t.castSucc → Type*)
  (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)

/-- Admissible state-action trajectory `(s₀, a₀, s₁, ..., sₜ)` from stage `0` to stage `t`. -/
structure DPTrajectory (t : Fin (T + 1)) where
  /-- State visited at each stage `k ≤ t`. -/
  state : ∀ k : Fin (T + 1), k ≤ t → S k
  /-- Action chosen at each step `k < t`. -/
  action : ∀ k : Fin T, (hk : k.castSucc < t) → A k (state k.castSucc hk.le)
  /-- Stage-transition consistency `g k sₖ aₖ = sₖ₊₁` for all `k < t`. -/
  step_eq : ∀ k : Fin T, (hk : k.castSucc < t) →
    g k (state k.castSucc hk.le) (action k hk) = state k.succ hk

variable {S A g}

/-- Extensionality for `Optimization.DPTrajectory`. -/
@[ext]
theorem DPTrajectory.ext {t : Fin (T + 1)} {tr₁ tr₂ : DPTrajectory S A g t}
    (hs : tr₁.state = tr₂.state)
    (ha : ∀ (k : Fin T) (hk : k.castSucc < t), HEq (tr₁.action k hk) (tr₂.action k hk)) :
    tr₁ = tr₂ := by
  rcases tr₁ with ⟨s₁, a₁, h₁⟩; rcases tr₂ with ⟨s₂, a₂, h₂⟩
  dsimp only at hs ha; subst hs; congr 1; funext k hk; exact eq_of_heq (ha k hk)

/-- Initial state `s₀ : S 0` of a trajectory. -/
def DPTrajectory.initState {t : Fin (T + 1)} (tr : DPTrajectory S A g t) : S 0 :=
  tr.state 0 (Fin.zero_le t)

/-- Terminal state `sₜ : S t` of a trajectory ending at stage `t`. -/
def DPTrajectory.lastState {t : Fin (T + 1)} (tr : DPTrajectory S A g t) : S t :=
  tr.state t le_rfl

variable (S A g)

/-- Zero-step trajectory starting and ending at `s₀ : S 0`. -/
def DPTrajectory.nil (s₀ : S 0) : DPTrajectory S A g 0 where
  state _ hk := (Fin.le_zero_iff.mp hk) ▸ s₀
  action k hk := False.elim (Fin.not_lt_zero k.castSucc hk)
  step_eq k hk := False.elim (Fin.not_lt_zero k.castSucc hk)

@[simp, grind =]
lemma DPTrajectory.nil_initState (s₀ : S 0) : (DPTrajectory.nil S A g s₀).initState = s₀ := rfl

@[simp, grind =]
lemma DPTrajectory.nil_lastState (s₀ : S 0) : (DPTrajectory.nil S A g s₀).lastState = s₀ := rfl

variable {S A g}

/-- State sequence of a one-step extended trajectory. -/
def dpSnocState {t : Fin T} (tr : DPTrajectory S A g t.castSucc) (a : A t tr.lastState)
    (k : Fin (T + 1)) (hk : k ≤ t.succ) : S k :=
  if hk' : k ≤ t.castSucc then tr.state k hk'
  else
    have hkeq : k = t.succ := Fin.ext
      (by simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at hk hk' ⊢; omega)
    hkeq ▸ g t tr.lastState a

/-- Prefix agreement for `Optimization.dpSnocState` at stages `k ≤ t.castSucc`. -/
@[simp, grind =]
lemma dpSnocState_of_le {t : Fin T} (tr : DPTrajectory S A g t.castSucc)
    (a : A t tr.lastState) {k : Fin (T + 1)} (hk : k ≤ t.succ) (hk' : k ≤ t.castSucc) :
    dpSnocState tr a k hk = tr.state k hk' := dite_eq_left hk'

/-- Terminal evaluation of `Optimization.dpSnocState` at stage `t.succ`. -/
@[simp, grind =]
lemma dpSnocState_last {t : Fin T} (tr : DPTrajectory S A g t.castSucc)
    (a : A t tr.lastState) :
    dpSnocState tr a t.succ le_rfl = g t tr.lastState a := by
  dsimp only [dpSnocState]
  rw [dite_eq_right (by simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega)]

/-- Action sequence of a one-step extended trajectory. -/
def dpSnocAction {t : Fin T} (tr : DPTrajectory S A g t.castSucc) (a : A t tr.lastState)
    (k : Fin T) (hk : k.castSucc < t.succ) : A k (dpSnocState tr a k.castSucc hk.le) := by
  by_cases hk' : k.castSucc < t.castSucc
  · exact (dpSnocState_of_le tr a hk.le hk'.le) ▸ tr.action k hk'
  · obtain rfl : k = t := Fin.ext
      (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hk hk' ⊢; omega)
    exact (dpSnocState_of_le tr a hk.le le_rfl) ▸ a

private lemma dpSnocAction_of_lt {t : Fin T} (tr : DPTrajectory S A g t.castSucc)
    (a : A t tr.lastState) {k : Fin T} (hk : k.castSucc < t.succ) (hk' : k.castSucc < t.castSucc) :
    HEq (dpSnocAction tr a k hk) (tr.action k hk') := by
  dsimp only [dpSnocAction]; rw [dite_eq_left hk']; exact eqRec_heq _ _

private lemma dpSnocAction_self {t : Fin T} (tr : DPTrajectory S A g t.castSucc)
    (a : A t tr.lastState) (hk : t.castSucc < t.succ) : HEq (dpSnocAction tr a t hk) a := by
  dsimp only [dpSnocAction]; rw [dite_eq_right (lt_irrefl t.castSucc)]; exact eqRec_heq _ _

private lemma step_heq_congr {t : Fin T} (s₁ s₂ : S t.castSucc) (a₁ : A t s₁) (a₂ : A t s₂)
    (hs : s₁ = s₂) (ha : HEq a₁ a₂) : g t s₁ a₁ = g t s₂ a₂ := by
  subst hs; rw [eq_of_heq ha]

/-- Append one transition `(a : A t tr.lastState)` to a prefix trajectory `tr` at stage `t`. -/
def DPTrajectory.snoc {t : Fin T} (tr : DPTrajectory S A g t.castSucc) (a : A t tr.lastState) :
    DPTrajectory S A g t.succ where
  state := dpSnocState tr a
  action := dpSnocAction tr a
  step_eq k hk := by
    by_cases hk' : k.castSucc < t.castSucc
    · have hk'' : k.succ ≤ t.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hk' ⊢
        omega
      rw [dpSnocState_of_le tr a hk hk'', ← tr.step_eq k hk']
      exact step_heq_congr _ _ _ _ (dpSnocState_of_le tr a hk.le hk'.le)
        (dpSnocAction_of_lt tr a hk hk')
    · obtain rfl : k = t := Fin.ext
        (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hk hk' ⊢; omega)
      rw [dpSnocState_last]
      exact step_heq_congr _ _ _ _ (dpSnocState_of_le tr a hk.le le_rfl)
        (dpSnocAction_self tr a hk)

@[simp, grind =]
lemma DPTrajectory.snoc_initState {t : Fin T} (tr : DPTrajectory S A g t.castSucc)
    (a : A t tr.lastState) : (tr.snoc a).initState = tr.initState :=
  dpSnocState_of_le tr a (Fin.zero_le t.succ) (Fin.zero_le t.castSucc)

@[simp, grind =]
lemma DPTrajectory.snoc_lastState {t : Fin T} (tr : DPTrajectory S A g t.castSucc)
    (a : A t tr.lastState) : (tr.snoc a).lastState = g t tr.lastState a :=
  dpSnocState_last tr a

variable (S A g)

/-- Equivalence between zero-step trajectories `DPTrajectory S A g 0` and initial states `S 0`. -/
def dpTrajectoryZeroEquiv : DPTrajectory S A g 0 ≃ S 0 where
  toFun tr := tr.initState
  invFun s₀ := DPTrajectory.nil S A g s₀
  left_inv tr := by
    apply DPTrajectory.ext
    · funext k hk; obtain rfl : k = 0 := Fin.le_zero_iff.mp hk; rfl
    · intro k hk; exact False.elim (Fin.not_lt_zero k.castSucc hk)
  right_inv _ := rfl

/-- Inductive decomposition equivalence for trajectories at stage `t.succ`. -/
def dpTrajectorySuccEquiv (t : Fin T) :
    DPTrajectory S A g t.succ ≃ Σ tr : DPTrajectory S A g t.castSucc, A t tr.lastState where
  toFun tr' :=
    ⟨{ state := fun k hk ↦ tr'.state k (hk.trans (@Fin.castSucc_le_succ _ t))
       action := fun k hk ↦ tr'.action k (hk.trans (@Fin.castSucc_lt_succ _ t))
       step_eq := fun k hk ↦ tr'.step_eq k (hk.trans (@Fin.castSucc_lt_succ _ t)) },
     tr'.action t (@Fin.castSucc_lt_succ _ t)⟩
  invFun p := p.1.snoc p.2
  left_inv tr' := by
    apply DPTrajectory.ext
    · funext k hk
      by_cases hk' : k ≤ t.castSucc
      · exact dpSnocState_of_le _ _ hk hk'
      · obtain rfl : k = t.succ := Fin.ext
          (by simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at hk hk' ⊢; omega)
        exact (dpSnocState_last _ _).trans (tr'.step_eq t (@Fin.castSucc_lt_succ _ t))
    · intro k hk
      by_cases hk' : k.castSucc < t.castSucc
      · exact dpSnocAction_of_lt _ _ hk hk'
      · obtain rfl : k = t := Fin.ext
          (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hk hk' ⊢; omega)
        exact dpSnocAction_self _ _ hk
  right_inv p := by
    rcases p with ⟨tr, a⟩
    have htr :
        ({ state := fun k hk ↦ (tr.snoc a).state k (hk.trans (@Fin.castSucc_le_succ _ t))
           action := fun k hk ↦ (tr.snoc a).action k (hk.trans (@Fin.castSucc_lt_succ _ t))
           step_eq := fun k hk ↦ (tr.snoc a).step_eq k (hk.trans (@Fin.castSucc_lt_succ _ t)) } :
          DPTrajectory S A g t.castSucc) = tr := by
      apply DPTrajectory.ext
      · funext k hk; exact dpSnocState_of_le tr a (hk.trans (@Fin.castSucc_le_succ _ t)) hk
      · intro k hk; exact dpSnocAction_of_lt tr a (hk.trans (@Fin.castSucc_lt_succ _ t)) hk
    exact Sigma.ext_iff.mpr ⟨htr, dpSnocAction_self tr a (@Fin.castSucc_lt_succ _ t)⟩

/-- Finiteness of `DPTrajectory S A g t` for finite state and action spaces. -/
noncomputable instance instFintypeDPTrajectory [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (t : Fin (T + 1)) : Fintype (DPTrajectory S A g t) :=
  Fin.induction (motive := fun k ↦ Fintype (DPTrajectory S A g k))
    (Fintype.ofEquiv (S 0) (dpTrajectoryZeroEquiv S A g).symm)
    (fun k _ ↦ Fintype.ofEquiv _ (dpTrajectorySuccEquiv S A g k).symm) t

/-- Total trajectory cost `init s₀ + ∑_{k < t} c k sₖ aₖ` along an admissible trajectory `tr`. -/
def dpTrajectoryCost {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (init : S 0 → WithTop α) {t : Fin (T + 1)} (tr : DPTrajectory S A g t) : WithTop α :=
  init tr.initState + ∑ k : Fin T,
    if hk : k.castSucc < t then (c k (tr.state k.castSucc hk.le) (tr.action k hk) : WithTop α)
    else 0

/-- Definitional formula for `Optimization.dpTrajectoryCost`. -/
lemma dpTrajectoryCost_def {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (init : S 0 → WithTop α) {t : Fin (T + 1)} (tr : DPTrajectory S A g t) :
    dpTrajectoryCost S A g c init tr = init tr.initState + ∑ k : Fin T,
      if hk : k.castSucc < t then (c k (tr.state k.castSucc hk.le) (tr.action k hk) : WithTop α)
      else 0 := rfl

/-- Evaluation formula for `Optimization.dpTrajectoryCost`. -/
lemma dpTrajectoryCost_apply {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (init : S 0 → WithTop α) {t : Fin (T + 1)} (tr : DPTrajectory S A g t) :
    dpTrajectoryCost S A g c init tr = init tr.initState + ∑ k : Fin T,
      if hk : k.castSucc < t then (c k (tr.state k.castSucc hk.le) (tr.action k hk) : WithTop α)
      else 0 := rfl

/-- Cost of a zero-step trajectory `DPTrajectory.nil s₀` equals `init s₀`. -/
@[simp, grind =]
lemma dpTrajectoryCost_nil {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α) (init : S 0 → WithTop α) (s₀ : S 0) :
    dpTrajectoryCost S A g c init (DPTrajectory.nil S A g s₀) = init s₀ := by
  simp [dpTrajectoryCost_apply]

/-- Cost of an extended trajectory `tr.snoc a` decomposes additively. -/
@[simp, grind =]
lemma dpTrajectoryCost_snoc {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α) (init : S 0 → WithTop α) {t : Fin T}
    (tr : DPTrajectory S A g t.castSucc) (a : A t tr.lastState) :
    dpTrajectoryCost S A g c init (tr.snoc a) =
      dpTrajectoryCost S A g c init tr + (c t tr.lastState a : WithTop α) := by
  have hact_t := dpSnocAction_self tr a (@Fin.castSucc_lt_succ _ t)
  have hhead : (c t ((tr.snoc a).state t.castSucc (@Fin.castSucc_lt_succ _ t).le)
      ((tr.snoc a).action t (@Fin.castSucc_lt_succ _ t)) : WithTop α) =
      (c t tr.lastState a : WithTop α) := by
    congr 2; exact dpSnocState_of_le tr a (@Fin.castSucc_lt_succ _ t).le le_rfl
  have htail : (∑ k ∈ Finset.univ.erase t, if hk : k.castSucc < t.succ then
      (c k ((tr.snoc a).state k.castSucc hk.le) ((tr.snoc a).action k hk) : WithTop α) else 0) =
      ∑ k ∈ Finset.univ.erase t, if hk : k.castSucc < t.castSucc then
        (c k (tr.state k.castSucc hk.le) (tr.action k hk) : WithTop α) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ t := Finset.ne_of_mem_erase hk
    by_cases hk' : k.castSucc < t.castSucc
    · rw [dite_eq_left (hk'.trans (@Fin.castSucc_lt_succ _ t)), dite_eq_left hk']
      have hact := dpSnocAction_of_lt tr a (hk'.trans (@Fin.castSucc_lt_succ _ t)) hk'
      congr 2; exact dpSnocState_of_le tr a (hk'.trans (@Fin.castSucc_lt_succ _ t)).le hk'.le
    · have hk'' : ¬ (k.castSucc < t.succ) := fun hlt ↦ hne (Fin.ext
        (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt hk' ⊢; omega))
      rw [dite_eq_right hk'', dite_eq_right hk']
  rw [dpTrajectoryCost_apply, dpTrajectoryCost_apply, DPTrajectory.snoc_initState,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
    dite_eq_left (@Fin.castSucc_lt_succ _ t), dite_eq_right (lt_irrefl t.castSucc),
    zero_add, hhead, htail, add_comm (c t tr.lastState a : WithTop α), add_assoc]

end Trajectories

/-! ### 2. Suffix (tail) trajectories and suffix costs -/

section TailTrajectories

variable {T : ℕ} (S : Fin (T + 1) → Type u) (A : ∀ t : Fin T, S t.castSucc → Type v)
  (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)

/-- Recursive type-and-initial-state bundle underlying `Optimization.DPTailTrajectory`. -/
def dpTailBundle : ∀ t : Fin (T + 1), Σ Tail : Type (max u v), Tail → S t :=
  Fin.reverseInduction (motive := fun t : Fin (T + 1) ↦ Σ Tail : Type (max u v), Tail → S t)
    ⟨ULift.{v, u} (S (Fin.last T)), ULift.down⟩
    (fun t ih ↦ ⟨Σ s : S t.castSucc, Σ a : A t s, { tr : ih.1 // ih.2 tr = g t s a }, fun p ↦ p.1⟩)

/-- Admissible suffix trajectory `(sₜ, aₜ, ..., s_T)` starting from stage `t` up to horizon `T`. -/
def DPTailTrajectory (t : Fin (T + 1)) : Type (max u v) := (dpTailBundle S A g t).1

/-- Initial state `sₜ : S t` of a tail trajectory starting at stage `t`. -/
def DPTailTrajectory.initState {S : Fin (T + 1) → Type u}
    {A : ∀ t : Fin T, S t.castSucc → Type v}
    {g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ}
    {t : Fin (T + 1)} (tr : DPTailTrajectory S A g t) : S t := (dpTailBundle S A g t).2 tr

private lemma sigma_equiv_init_apply {β : Type*}
    {b₁ b₂ : Σ Tail : Type w, Tail → β} (h : b₁ = b₂) (x : b₁.1) :
    b₂.2 (Equiv.cast (congrArg Sigma.fst h) x) = b₁.2 x := by subst h; rfl

private lemma sigma_equiv_init_symm {β : Type*}
    {b₁ b₂ : Σ Tail : Type w, Tail → β} (h : b₁ = b₂) (x : b₂.1) :
    b₁.2 ((Equiv.cast (congrArg Sigma.fst h)).symm x) = b₂.2 x := by subst h; rfl

/-- Terminal-stage equivalence `DPTailTrajectory S A g (Fin.last T) ≃ S (Fin.last T)`. -/
def dpTailLastEquiv : DPTailTrajectory S A g (Fin.last T) ≃ S (Fin.last T) :=
  (Equiv.cast (congrArg Sigma.fst (Fin.reverseInduction_last
    (motive := fun t : Fin (T + 1) ↦ Σ Tail : Type (max u v), Tail → S t)
    (zero := ⟨ULift.{v, u} (S (Fin.last T)), ULift.down⟩)
    (succ := fun t ih ↦
      ⟨Σ s : S t.castSucc, Σ a : A t s, { tr : ih.1 // ih.2 tr = g t s a }, fun p ↦ p.1⟩)))).trans
    Equiv.ulift

private lemma dpTailLastEquiv_symm_init (s : S (Fin.last T)) :
    ((dpTailLastEquiv S A g).symm s).initState = s :=
  sigma_equiv_init_symm (Fin.reverseInduction_last
    (motive := fun t : Fin (T + 1) ↦ Σ Tail : Type (max u v), Tail → S t)
    (zero := ⟨ULift.{v, u} (S (Fin.last T)), ULift.down⟩)
    (succ := fun t ih ↦
      ⟨Σ s : S t.castSucc, Σ a : A t s, { tr : ih.1 // ih.2 tr = g t s a }, fun p ↦ p.1⟩)) ⟨s⟩

/-- Inductive decomposition equivalence for tail trajectories at stage `t.castSucc`. -/
def dpTailCastEquiv (t : Fin T) :
    DPTailTrajectory S A g t.castSucc ≃
      Σ s : S t.castSucc, Σ a : A t s,
        { tr : DPTailTrajectory S A g t.succ // tr.initState = g t s a } :=
  Equiv.cast (congrArg Sigma.fst (Fin.reverseInduction_castSucc
    (motive := fun t : Fin (T + 1) ↦ Σ Tail : Type (max u v), Tail → S t)
    (zero := ⟨ULift.{v, u} (S (Fin.last T)), ULift.down⟩)
    (succ := fun t ih ↦
      ⟨Σ s : S t.castSucc, Σ a : A t s, { tr : ih.1 // ih.2 tr = g t s a }, fun p ↦ p.1⟩) t))

private lemma dpTailCastEquiv_init (t : Fin T) (tr : DPTailTrajectory S A g t.castSucc) :
    (dpTailCastEquiv S A g t tr).1 = tr.initState :=
  sigma_equiv_init_apply (Fin.reverseInduction_castSucc
    (motive := fun t : Fin (T + 1) ↦ Σ Tail : Type (max u v), Tail → S t)
    (zero := ⟨ULift.{v, u} (S (Fin.last T)), ULift.down⟩)
    (succ := fun t ih ↦
      ⟨Σ s : S t.castSucc, Σ a : A t s, { tr : ih.1 // ih.2 tr = g t s a }, fun p ↦ p.1⟩) t) tr

private lemma dpTailCastEquiv_symm_init (t : Fin T)
    (p : Σ s : S t.castSucc, Σ a : A t s,
      { tr : DPTailTrajectory S A g t.succ // tr.initState = g t s a }) :
    ((dpTailCastEquiv S A g t).symm p).initState = p.1 :=
  sigma_equiv_init_symm (Fin.reverseInduction_castSucc
    (motive := fun t : Fin (T + 1) ↦ Σ Tail : Type (max u v), Tail → S t)
    (zero := ⟨ULift.{v, u} (S (Fin.last T)), ULift.down⟩)
    (succ := fun t ih ↦
      ⟨Σ s : S t.castSucc, Σ a : A t s, { tr : ih.1 // ih.2 tr = g t s a }, fun p ↦ p.1⟩) t) p

/-- Finiteness of `DPTailTrajectory S A g t` for finite state and action spaces. -/
noncomputable instance instFintypeDPTailTrajectory
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)] (t : Fin (T + 1)) :
    Fintype (DPTailTrajectory S A g t) := by
  classical
  induction t using Fin.reverseInduction with
  | last => exact Fintype.ofEquiv _ (dpTailLastEquiv S A g).symm
  | cast t _ => exact Fintype.ofEquiv _ (dpTailCastEquiv S A g t).symm

/-- Tail trajectory cost `∑_{k ≥ t} c k sₖ aₖ` along a suffix trajectory starting at stage `t`. -/
def dpTailCost {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    {t : Fin (T + 1)} (tr : DPTailTrajectory S A g t) : WithTop α :=
  Fin.reverseInduction (motive := fun k ↦ DPTailTrajectory S A g k → WithTop α) (fun _ ↦ 0)
    (fun k nextCost tr' ↦
      let p := dpTailCastEquiv S A g k tr'; (c k p.1 p.2.1 : WithTop α) + nextCost p.2.2.1)
    t tr

/-- Definitional formula for `Optimization.dpTailCost`. -/
lemma dpTailCost_def {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    {t : Fin (T + 1)} (tr : DPTailTrajectory S A g t) :
    dpTailCost S A g c tr =
      Fin.reverseInduction (motive := fun k ↦ DPTailTrajectory S A g k → WithTop α) (fun _ ↦ 0)
        (fun k nextCost tr' ↦
          let p := dpTailCastEquiv S A g k tr'; (c k p.1 p.2.1 : WithTop α) + nextCost p.2.2.1)
        t tr := rfl

/-- Terminal-stage evaluation of `Optimization.dpTailCost`. -/
@[simp, grind =]
lemma dpTailCost_last {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (tr : DPTailTrajectory S A g (Fin.last T)) : dpTailCost S A g c tr = 0 :=
  congrFun (Fin.reverseInduction_last (motive := fun k ↦ DPTailTrajectory S A g k → WithTop α)) tr

/-- One-step evaluation of `Optimization.dpTailCost`. -/
@[simp, grind =]
lemma dpTailCost_apply {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    {t : Fin T} (tr : DPTailTrajectory S A g t.castSucc) :
    dpTailCost S A g c tr =
      (c t (dpTailCastEquiv S A g t tr).1 (dpTailCastEquiv S A g t tr).2.1 : WithTop α) +
        dpTailCost S A g c (dpTailCastEquiv S A g t tr).2.2.1 :=
  congrFun (Fin.reverseInduction_castSucc (motive := fun k ↦ DPTailTrajectory S A g k → WithTop α)
    t) tr

private lemma dpTailCost_symm_cast {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    {t : Fin T} (s : S t.castSucc) (a : A t s)
    (tr : DPTailTrajectory S A g t.succ) (htr : tr.initState = g t s a) :
    dpTailCost S A g c ((dpTailCastEquiv S A g t).symm ⟨s, a, ⟨tr, htr⟩⟩) =
      (c t s a : WithTop α) + dpTailCost S A g c tr := by
  rw [dpTailCost_apply, (dpTailCastEquiv S A g t).apply_symm_apply]

private def tailToTrajPrefix {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α) :
    ∀ (k : Fin (T + 1)) (pref : DPTrajectory S A g k) (rem : DPTailTrajectory S A g k),
      rem.initState = pref.lastState →
      { full : DPTrajectory S A g (Fin.last T) // full.initState = pref.initState ∧
        dpTrajectoryCost S A g c 0 full =
          dpTrajectoryCost S A g c 0 pref + dpTailCost S A g c rem } :=
  Fin.reverseInduction (fun pref rem _ ↦ ⟨pref, rfl, by rw [dpTailCost_last, add_zero]⟩)
    fun t ih pref rem hrem ↦ by
      rcases hrem_eq : dpTailCastEquiv S A g t rem with ⟨s, a, ⟨tr', htr'⟩⟩
      have hp1 : s = pref.lastState :=
        (congrArg Sigma.fst hrem_eq).symm.trans ((dpTailCastEquiv_init S A g t rem).trans hrem)
      subst hp1
      have hnext : tr'.initState = (pref.snoc a).lastState :=
        htr'.trans (DPTrajectory.snoc_lastState pref a).symm
      obtain ⟨full, hinit, hcost⟩ := ih (pref.snoc a) tr' hnext
      refine ⟨full, hinit.trans (DPTrajectory.snoc_initState pref a), ?_⟩
      rw [hcost, dpTrajectoryCost_snoc, dpTailCost_apply S A g c rem, hrem_eq, add_assoc]

private def trajSuffixSum {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (tr : DPTrajectory S A g (Fin.last T)) (k : Fin (T + 1)) : WithTop α :=
  ∑ j : Fin T, if k ≤ j.castSucc then
    (c j (tr.state j.castSucc (@Fin.castSucc_lt_last _ j).le)
      (tr.action j (@Fin.castSucc_lt_last _ j)) : WithTop α) else 0

private lemma trajSuffixSum_last {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α) (tr : DPTrajectory S A g (Fin.last T)) :
    trajSuffixSum S A g c tr (Fin.last T) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
  have := @Fin.le_last _ j.succ
  simp only [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_succ, Fin.val_castSucc] at this ⊢; omega

private lemma trajSuffixSum_castSucc {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (tr : DPTrajectory S A g (Fin.last T)) (t : Fin T) :
    trajSuffixSum S A g c tr t.castSucc =
      (c t (tr.state t.castSucc (@Fin.castSucc_lt_last _ t).le)
        (tr.action t (@Fin.castSucc_lt_last _ t)) : WithTop α) +
        trajSuffixSum S A g c tr t.succ := by
  dsimp only [trajSuffixSum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), ite_eq_left le_rfl,
    ite_eq_right (by simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega),
    zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hne : j ≠ t := Finset.ne_of_mem_erase hj
  by_cases hj' : t.succ ≤ j.castSucc
  · rw [ite_eq_left hj', ite_eq_left ((@Fin.castSucc_le_succ _ t).trans hj')]
  · have hj'' : ¬ (t.castSucc ≤ j.castSucc) := fun hle ↦ hne (Fin.ext
      (by simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at hle hj' ⊢; omega))
    rw [ite_eq_right hj', ite_eq_right hj'']

private lemma trajSuffixSum_zero {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α) (tr : DPTrajectory S A g (Fin.last T)) :
    trajSuffixSum S A g c tr 0 = dpTrajectoryCost S A g c 0 tr := by
  rw [dpTrajectoryCost_apply]
  have hzero : (0 : S 0 → WithTop α) tr.initState = 0 := rfl
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ite_eq_left (Fin.zero_le j.castSucc), dite_eq_left (@Fin.castSucc_lt_last _ j)]

private def trajToTailAux {α : Type*} [AddCommMonoid α]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α) (full : DPTrajectory S A g (Fin.last T)) :
    ∀ k : Fin (T + 1),
      { rem : DPTailTrajectory S A g k // rem.initState = full.state k (Fin.le_last k) ∧
        dpTailCost S A g c rem = trajSuffixSum S A g c full k } :=
  Fin.reverseInduction
    ⟨(dpTailLastEquiv S A g).symm (full.state (Fin.last T) le_rfl),
      dpTailLastEquiv_symm_init S A g _, by rw [dpTailCost_last, trajSuffixSum_last]⟩
    fun t ih ↦
      let s := full.state t.castSucc (@Fin.castSucc_lt_last _ t).le
      let a := full.action t (@Fin.castSucc_lt_last _ t)
      have hinit : ih.1.initState = g t s a :=
        ih.2.1.trans (full.step_eq t (@Fin.castSucc_lt_last _ t)).symm
      ⟨(dpTailCastEquiv S A g t).symm ⟨s, a, ⟨ih.1, hinit⟩⟩,
        dpTailCastEquiv_symm_init S A g t _, by
        rw [dpTailCost_symm_cast, ih.2.2, trajSuffixSum_castSucc]⟩

end TailTrajectories

/-! ### 3. Bellman's principle of trajectory optimality and optimal trajectory existence -/

section TrajectoryTheorems

variable {T : ℕ} {α : Type*} (S : Fin (T + 1) → Type u)
  (A : ∀ t : Fin T, S t.castSucc → Type v)
  (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)
  (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)

/-- **Forward DP equals minimum admissible trajectory cost**: for every stage `t` and state `s`,
`dpForwardValue S A g c init t s` equals the infimum of `dpTrajectoryCost S A g c init tr` over all
admissible trajectories `tr : DPTrajectory S A g t` ending at `tr.lastState = s`. -/
theorem dpForwardValue_eq_inf_trajectoryCost
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (t : Fin (T + 1)) (s : S t) :
    dpForwardValue S A g c init t s =
      (Finset.univ.filter fun tr : DPTrajectory S A g t ↦ tr.lastState = s).inf
        (dpTrajectoryCost S A g c init) := by
  classical
  induction t using Fin.induction with
  | zero =>
    rw [dpForwardValue_zero]
    have hmem0 : DPTrajectory.nil S A g s ∈
        Finset.univ.filter (fun tr : DPTrajectory S A g 0 ↦ tr.lastState = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine le_antisymm (Finset.le_inf fun tr htr ↦ ?_)
      ((Finset.inf_le hmem0).trans_eq (dpTrajectoryCost_nil S A g c init s))
    rw [Finset.mem_filter] at htr
    have hnil : tr = DPTrajectory.nil S A g s := by
      apply DPTrajectory.ext
      · funext k hk; obtain rfl : k = 0 := Fin.le_zero_iff.mp hk; exact htr.2
      · intro k hk; exact False.elim (Fin.not_lt_zero k.castSucc hk)
    subst hnil; simp
  | succ t ih =>
    refine le_antisymm (Finset.le_inf fun tr' htr' ↦ ?_) ?_
    · rw [Finset.mem_filter] at htr'
      let p := dpTrajectorySuccEquiv S A g t tr'
      have htr'_eq : tr' = p.1.snoc p.2 :=
        ((dpTrajectorySuccEquiv S A g t).symm_apply_apply tr').symm
      rw [htr'_eq] at htr' ⊢; rw [DPTrajectory.snoc_lastState] at htr'; rw [dpTrajectoryCost_snoc]
      have hmem1 : p.1 ∈ Finset.univ.filter
          (fun tr : DPTrajectory S A g t.castSucc ↦ tr.lastState = p.1.lastState) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, rfl⟩
      have ih_le : dpForwardValue S A g c init t.castSucc p.1.lastState ≤
          dpTrajectoryCost S A g c init p.1 := by
        rw [ih p.1.lastState]; exact Finset.inf_le hmem1
      exact (dpForwardValue_succ_le S A g c init t p.1.lastState p.2 htr'.2).trans
        (add_le_add_left ih_le _)
    · rw [le_dpForwardValue_succ_iff]; intro s₀ a ha
      rw [ih s₀, withTop_inf_add]
      refine Finset.le_inf fun tr htr ↦ ?_
      rw [Finset.mem_filter] at htr; rcases htr with ⟨_, rfl⟩
      have hmem2 : tr.snoc a ∈
          Finset.univ.filter (fun tr' : DPTrajectory S A g t.succ ↦ tr'.lastState = s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩
      exact (Finset.inf_le hmem2).trans_eq (dpTrajectoryCost_snoc S A g c init tr a)

/-- **Backward DP equals minimum tail trajectory cost**: for every stage `t` and state `s`,
`dpBackwardValue S A g c t s` equals the infimum of `dpTailCost S A g c tr` over all admissible
suffix trajectories `tr : DPTailTrajectory S A g t` starting at `tr.initState = s`. -/
theorem dpBackwardValue_eq_inf_tailCost
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)] [∀ t s, Fintype (A t s)]
    (t : Fin (T + 1)) (s : S t) :
    dpBackwardValue S A g c t s =
      (Finset.univ.filter fun tr : DPTailTrajectory S A g t ↦ tr.initState = s).inf
        (dpTailCost S A g c) := by
  classical
  induction t using Fin.reverseInduction with
  | last =>
    rw [dpBackwardValue_last]
    have hmem : (dpTailLastEquiv S A g).symm s ∈
        Finset.univ.filter (fun tr : DPTailTrajectory S A g (Fin.last T) ↦ tr.initState = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dpTailLastEquiv_symm_init S A g s⟩
    refine le_antisymm (Finset.le_inf fun tr _ ↦ (dpTailCost_last S A g c tr).ge)
      ((Finset.inf_le hmem).trans_eq (dpTailCost_last S A g c _))
  | cast t ih =>
    refine le_antisymm (Finset.le_inf fun tr htr ↦ ?_) ?_
    · rw [Finset.mem_filter] at htr
      rcases htr_eq : dpTailCastEquiv S A g t tr with ⟨s₀, a, ⟨tr', htr'⟩⟩
      have hp1 : s₀ = s :=
        (congrArg Sigma.fst htr_eq).symm.trans ((dpTailCastEquiv_init S A g t tr).trans htr.2)
      subst hp1
      rw [dpTailCost_apply S A g c tr, htr_eq, dpBackwardValue_castSucc]
      refine (Finset.inf_le (Finset.mem_univ a)).trans (add_le_add_right ?_ _)
      have hmem1 : tr' ∈ Finset.univ.filter
          (fun tr'' : DPTailTrajectory S A g t.succ ↦ tr''.initState = g t s₀ a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ tr', htr'⟩
      rw [ih (g t s₀ a)]; exact Finset.inf_le hmem1
    · rw [dpBackwardValue_castSucc]
      refine Finset.le_inf fun a _ ↦ ?_
      rw [ih (g t s a), withTop_add_inf]
      refine Finset.le_inf fun tr' htr' ↦ ?_
      rw [Finset.mem_filter] at htr'
      have hmem2 : (dpTailCastEquiv S A g t).symm ⟨s, a, ⟨tr', htr'.2⟩⟩ ∈
          Finset.univ.filter (fun tr'' : DPTailTrajectory S A g t.castSucc ↦ tr''.initState = s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, dpTailCastEquiv_symm_init S A g t _⟩
      exact (Finset.inf_le hmem2).trans_eq (dpTailCost_symm_cast S A g c s a tr' htr'.2)

/-- **Bellman's principle of trajectory optimality (zero initial cost)**: at stage `0`,
`dpBackwardValue S A g c 0 s₀` equals the infimum of `dpTrajectoryCost S A g c 0 tr` over all
admissible full-horizon trajectories `tr : DPTrajectory S A g (Fin.last T)` with
`tr.initState = s₀`. -/
theorem dpBackwardValue_zero_eq_inf_trajectoryCost
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)] [∀ t s, Fintype (A t s)] (s₀ : S 0) :
    dpBackwardValue S A g c 0 s₀ =
      (Finset.univ.filter fun tr : DPTrajectory S A g (Fin.last T) ↦ tr.initState = s₀).inf
        (dpTrajectoryCost S A g c 0) := by
  classical
  rw [dpBackwardValue_eq_inf_tailCost]
  refine le_antisymm (Finset.le_inf fun tr htr ↦ ?_) (Finset.le_inf fun tr htr ↦ ?_)
  · rw [Finset.mem_filter] at htr
    let res := trajToTailAux S A g c tr 0
    have hcost : dpTailCost S A g c res.1 = dpTrajectoryCost S A g c 0 tr :=
      res.2.2.trans (trajSuffixSum_zero S A g c tr)
    have hmem : res.1 ∈
        Finset.univ.filter (fun tr' : DPTailTrajectory S A g 0 ↦ tr'.initState = s₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ res.1, res.2.1.trans htr.2⟩
    rw [← hcost]; exact Finset.inf_le hmem
  · rw [Finset.mem_filter] at htr
    let res := tailToTrajPrefix S A g c 0 (DPTrajectory.nil S A g tr.initState) tr rfl
    have hzero : (0 : S 0 → WithTop α) tr.initState = 0 := rfl
    have hcost : dpTrajectoryCost S A g c 0 res.1 = dpTailCost S A g c tr := by
      rw [res.2.2, dpTrajectoryCost_nil, hzero, zero_add]
    have hmem : res.1 ∈
        Finset.univ.filter (fun tr' : DPTrajectory S A g (Fin.last T) ↦ tr'.initState = s₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ res.1, res.2.1.trans htr.2⟩
    rw [← hcost]; exact Finset.inf_le hmem

/-- **Bellman's principle of trajectory optimality (point-mass initial cost)**:
`dpBackwardValue S A g c 0 s₀` equals the unconstrained infimum of
`dpTrajectoryCost S A g c (pointInit s₀)` over all `tr : DPTrajectory S A g (Fin.last T)`. -/
theorem dpBackwardValue_zero_eq_inf_pointInit
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)] [∀ t s, Fintype (A t s)] (s₀ : S 0) :
    dpBackwardValue S A g c 0 s₀ =
      Finset.univ.inf (dpTrajectoryCost S A g c (pointInit s₀) (t := Fin.last T)) := by
  classical
  rw [dpBackwardValue_zero_eq_inf_trajectoryCost]
  refine le_antisymm (Finset.le_inf fun tr _ ↦ ?_) (Finset.le_inf fun tr htr ↦ ?_)
  · by_cases h : tr.initState = s₀
    · have hmem : tr ∈
          Finset.univ.filter (fun tr' : DPTrajectory S A g (Fin.last T) ↦ tr'.initState = s₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ tr, h⟩
      exact (Finset.inf_le hmem).trans_eq (by simp [dpTrajectoryCost_apply, h])
    · simp [dpTrajectoryCost_apply, h]
  · rw [Finset.mem_filter] at htr
    exact (Finset.inf_le (Finset.mem_univ tr)).trans_eq (by simp [dpTrajectoryCost_apply, htr.2])

/-- **Stepwise Bellman optimality characterization**: for any full-horizon trajectory
`tr : DPTrajectory S A g (Fin.last T)`, `dpBackwardValue S A g c 0 tr.initState ≤
dpTrajectoryCost S A g c 0 tr`, with equality if and only if every step satisfies the Bellman
equation. -/
theorem dpTrajectoryCost_eq_dpBackwardValue_iff
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α] [IsLeftCancelAdd α]
    [∀ t s, Fintype (A t s)] (tr : DPTrajectory S A g (Fin.last T)) :
    dpBackwardValue S A g c 0 tr.initState ≤ dpTrajectoryCost S A g c 0 tr ∧
      (dpTrajectoryCost S A g c 0 tr = dpBackwardValue S A g c 0 tr.initState ↔
        ∀ k : Fin T,
          (c k (tr.state k.castSucc (@Fin.castSucc_lt_last _ k).le)
            (tr.action k (@Fin.castSucc_lt_last _ k)) : WithTop α) +
            dpBackwardValue S A g c k.succ (tr.state k.succ (@Fin.le_last _ k.succ)) =
            dpBackwardValue S A g c k.castSucc
              (tr.state k.castSucc (@Fin.castSucc_lt_last _ k).le)) := by
  have hrec : ∀ k : Fin (T + 1),
      dpBackwardValue S A g c k (tr.state k (Fin.le_last k)) ≤ trajSuffixSum S A g c tr k ∧
        (trajSuffixSum S A g c tr k = dpBackwardValue S A g c k (tr.state k (Fin.le_last k)) ↔
          ∀ j : Fin T, k ≤ j.castSucc →
            (c j (tr.state j.castSucc (@Fin.castSucc_lt_last _ j).le)
              (tr.action j (@Fin.castSucc_lt_last _ j)) : WithTop α) +
              dpBackwardValue S A g c j.succ (tr.state j.succ (@Fin.le_last _ j.succ)) =
              dpBackwardValue S A g c j.castSucc
                (tr.state j.castSucc (@Fin.castSucc_lt_last _ j).le)) := by
    intro k; induction k using Fin.reverseInduction with
    | last =>
      rw [trajSuffixSum_last, dpBackwardValue_last]
      refine ⟨le_rfl, ⟨fun _ j hj ↦ ?_, fun _ ↦ rfl⟩⟩
      have := @Fin.le_last _ j.succ; exfalso
      simp only [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_succ, Fin.val_castSucc] at this hj
      omega
    | cast t ih =>
      obtain ⟨hle', hiff'⟩ := ih
      let s := tr.state t.castSucc (@Fin.castSucc_lt_last _ t).le
      let a := tr.action t (@Fin.castSucc_lt_last _ t)
      have hbell : dpBackwardValue S A g c t.castSucc s ≤
          (c t s a : WithTop α) +
            dpBackwardValue S A g c t.succ (tr.state t.succ (@Fin.le_last _ t.succ)) := by
        rw [dpBackwardValue_castSucc, ← tr.step_eq t (@Fin.castSucc_lt_last _ t)]
        exact Finset.inf_le (Finset.mem_univ a)
      rw [trajSuffixSum_castSucc]
      refine ⟨hbell.trans (add_le_add_right hle' _), ⟨fun heq j hj ↦ ?_, fun hall ↦ ?_⟩⟩
      · have h0 : (c t s a : WithTop α) +
            dpBackwardValue S A g c t.succ (tr.state t.succ (@Fin.le_last _ t.succ)) =
            dpBackwardValue S A g c t.castSucc s :=
          le_antisymm ((add_le_add_right hle' _).trans_eq heq) hbell
        have hsuf_eq : trajSuffixSum S A g c tr t.succ =
            dpBackwardValue S A g c t.succ (tr.state t.succ (@Fin.le_last _ t.succ)) :=
          WithTop.add_left_cancel WithTop.coe_ne_top (heq.trans h0.symm)
        by_cases hj' : t.succ ≤ j.castSucc
        · exact hiff'.mp hsuf_eq j hj'
        · obtain rfl : j = t := Fin.ext (by
            simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at hj hj' ⊢; omega)
          exact h0
      · have h0 := hall t le_rfl
        rw [hiff'.mpr fun j hj' ↦ hall j ((@Fin.castSucc_le_succ _ t).trans hj'), h0]
  obtain ⟨hle0, hiff0⟩ := hrec 0
  have hinit0 : tr.state 0 (Fin.le_last 0) = tr.initState := rfl
  rw [trajSuffixSum_zero, hinit0] at hle0 hiff0
  exact ⟨hle0, hiff0.trans ⟨fun h k ↦ h k (Fin.zero_le k.castSucc), fun h k _ ↦ h k⟩⟩

/-- **Existence of an optimal Markov policy and trajectory**: whenever every admissible action set
`A t s` is nonempty, from every initial state `s₀ : S 0` there exists an admissible trajectory
`tr : DPTrajectory S A g (Fin.last T)` with `tr.initState = s₀` achieving
`dpTrajectoryCost S A g c 0 tr = dpBackwardValue S A g c 0 s₀`. -/
theorem exists_optimal_dpTrajectory
    [AddCommMonoid α] [LinearOrder α]
    [∀ t s, Fintype (A t s)] [∀ t s, Nonempty (A t s)] (s₀ : S 0) :
    ∃ tr : DPTrajectory S A g (Fin.last T),
      tr.initState = s₀ ∧ dpTrajectoryCost S A g c 0 tr = dpBackwardValue S A g c 0 s₀ := by
  have htail : ∀ (t : Fin (T + 1)) (s : S t),
      ∃ tr : DPTailTrajectory S A g t,
        tr.initState = s ∧ dpTailCost S A g c tr = dpBackwardValue S A g c t s := by
    intro t; induction t using Fin.reverseInduction with
    | last =>
      intro s
      refine ⟨(dpTailLastEquiv S A g).symm s, dpTailLastEquiv_symm_init S A g s, ?_⟩
      rw [dpTailCost_last, dpBackwardValue_last]
    | cast t ih =>
      intro s
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset (A t s))
        Finset.univ_nonempty
        (fun a ↦ (c t s a : WithTop α) + dpBackwardValue S A g c t.succ (g t s a))
      obtain ⟨tr', hinit', hcost'⟩ := ih (g t s a)
      refine ⟨(dpTailCastEquiv S A g t).symm ⟨s, a, ⟨tr', hinit'⟩⟩,
        dpTailCastEquiv_symm_init S A g t _, ?_⟩
      rw [dpTailCost_symm_cast, hcost', dpBackwardValue_castSucc, ha]
  obtain ⟨tr₀, hinit₀, hcost₀⟩ := htail 0 s₀
  let res := tailToTrajPrefix S A g c 0 (DPTrajectory.nil S A g tr₀.initState) tr₀ rfl
  have hzero : (0 : S 0 → WithTop α) tr₀.initState = 0 := rfl
  refine ⟨res.1, res.2.1.trans hinit₀, ?_⟩
  rw [res.2.2, dpTrajectoryCost_nil, hzero, zero_add, hcost₀]

end TrajectoryTheorems

end Optimization
