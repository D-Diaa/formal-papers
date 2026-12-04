module

public import PaperLib.Optimization.DynamicProgramming.MinPlus
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card

/-!
# Finite-Horizon Dynamic Programs, Transition Collapse, and Forward–Backward Equivalence

Reusable finite-horizon deterministic-transition dynamic programming over `WithTop α`, action-to-
transition Bellman operator collapse into min-plus matrices and layered chains, and forward–backward
cut equivalence across arbitrary intermediate stages.

## Main declarations

- **Point-mass initialization & unbundled DP**: `Optimization.pointInit`, `pointInit_def`,
  `pointInit_apply`, `pointInit_self`, `pointInit_of_ne`, `inf_pointInit_add`,
  `Optimization.dpForwardValue`, `dpForwardValue_def`, `dpForwardValue_zero`, `dpForwardValue_succ`,
  `dpForwardValue_succ_le`, `le_dpForwardValue_succ_iff`, `Optimization.dpTransitionMatrix`,
  `dpTransitionMatrix_def`, `dpTransitionMatrix_apply`, `dpTransitionMatrix_le`,
  `le_dpTransitionMatrix_iff`, `Optimization.dpTransitionForwardValue`,
  `dpTransitionForwardValue_def`, `dpTransitionForwardValue_zero`, `dpTransitionForwardValue_succ`,
  `Optimization.dpBackwardValueWithTerm`, `dpBackwardValueWithTerm_def`,
  `dpBackwardValueWithTerm_last`, `dpBackwardValueWithTerm_castSucc`,
  `Optimization.dpBackwardValue`, `dpBackwardValue_def`, `dpBackwardValue_last`,
  `dpBackwardValue_castSucc`, `dpBackwardValue_ne_top`.
- **Transition collapse & forward–backward equivalence**:
  `Optimization.dpForwardValue_eq_dpTransitionForwardValue`,
  `Optimization.dpTransitionForwardValue_succ_eq_minPlusMulVec`,
  `Optimization.dpForwardValue_succ_eq_minPlusMulVec`,
  `Optimization.dpBackwardValueWithTerm_castSucc_eq_transition`,
  `Optimization.dpBackwardValueWithTerm_castSucc_eq_minPlusDot`,
  `Optimization.dpBackwardValue_castSucc_eq_transition`,
  `Optimization.dpBackwardValue_castSucc_eq_minPlusDot`, `Optimization.dpDim`, `dpDim_def`,
  `dpDim_eq`, `Optimization.dpChainMatrix`, `dpChainMatrix_def`, `dpChainMatrix_apply`,
  `Optimization.dpTransitionForwardValue_eq_minPlusChainPropagate`,
  `Optimization.dpForwardValue_eq_minPlusChainPropagate`,
  `Optimization.dpForwardBackwardWithTerm_cut_equiv`,
  `Optimization.dpForwardBackward_cut_equiv`,
  `Optimization.dpBackwardValue_eq_inf_forwardValue_last`.
-/

namespace Optimization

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

private lemma inf_equiv_comp {α β γ : Type*} [SemilatticeInf γ] [OrderTop γ]
    [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ.inf fun x : α ↦ f (e x)) = Finset.univ.inf f := by
  refine le_antisymm (Finset.le_inf fun b _ ↦ ?_) (Finset.le_inf fun a _ ↦ ?_)
  · exact (Finset.inf_le (Finset.mem_univ (e.symm b))).trans_eq (congrArg f (e.apply_symm_apply b))
  · exact Finset.inf_le (Finset.mem_univ (e a))

end PrivateHelpers

end Optimization

@[expose] public section

namespace Optimization

universe u v

/-! ### 1. Point-mass initial vectors and unbundled DP recursions -/

section PointInit

/-- Canonical min-plus point-mass initial vector: `0` at `s₀` and `⊤` elsewhere. -/
def pointInit {α S₀ : Type*} [Zero α] [DecidableEq S₀] (s₀ : S₀) : S₀ → WithTop α :=
  fun s ↦ if s = s₀ then 0 else ⊤

/-- Definitional formula for `Optimization.pointInit`. -/
lemma pointInit_def {α S₀ : Type*} [Zero α] [DecidableEq S₀] (s₀ : S₀) :
    pointInit (α := α) s₀ = fun s ↦ if s = s₀ then 0 else ⊤ := rfl

/-- Pointwise evaluation of `Optimization.pointInit`. -/
@[simp, grind =]
lemma pointInit_apply {α S₀ : Type*} [Zero α] [DecidableEq S₀] (s₀ s : S₀) :
    pointInit (α := α) s₀ s = if s = s₀ then 0 else ⊤ := rfl

/-- Evaluation of `Optimization.pointInit s₀` at its support state `s₀`. -/
lemma pointInit_self {α S₀ : Type*} [Zero α] [DecidableEq S₀] (s₀ : S₀) :
    pointInit (α := α) s₀ s₀ = 0 := by simp [pointInit_apply]

/-- Evaluation of `Optimization.pointInit s₀` off its support state (`s ≠ s₀`). -/
lemma pointInit_of_ne {α S₀ : Type*} [Zero α] [DecidableEq S₀] {s₀ s : S₀} (h : s ≠ s₀) :
    pointInit (α := α) s₀ s = ⊤ := by simp [pointInit_apply, h]

/-- Infimal pairing against `pointInit s₀` extracts `v s₀`. -/
lemma inf_pointInit_add {α S₀ : Type*} [AddZeroClass α] [LinearOrder α]
    [Fintype S₀] [DecidableEq S₀] (s₀ : S₀) (v : S₀ → WithTop α) :
    (Finset.univ.inf fun s : S₀ ↦ pointInit (α := α) s₀ s + v s) = v s₀ := by
  refine le_antisymm ((Finset.inf_le (Finset.mem_univ s₀)).trans_eq (by simp))
    (Finset.le_inf fun s _ ↦ ?_)
  by_cases h : s = s₀
  · subst h; simp
  · simp [h]

end PointInit

section UnbundledDPDefs

variable {T : ℕ} {α : Type*} (S : Fin (T + 1) → Type*) (A : ∀ t : Fin T, S t.castSucc → Type*)
  (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)
  (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)

/-- Action-level forward Bellman value function `F_t(s)` from initial vector `init`. -/
noncomputable def dpForwardValue [Add α] [LinearOrder α] [∀ t, Fintype (S t)]
    [∀ t s, Fintype (A t s)] (init : S 0 → WithTop α) : ∀ t : Fin (T + 1), S t → WithTop α :=
  Fin.induction init fun t prev s' ↦ Finset.univ.inf fun s : S t.castSucc ↦
    (@Finset.filter (A t s) (fun a ↦ g t s a = s') (Classical.decPred _) Finset.univ).inf
      fun a ↦ prev s + (c t s a : WithTop α)

/-- Definitional formula for `Optimization.dpForwardValue`. -/
lemma dpForwardValue_def [Add α] [LinearOrder α] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) : dpForwardValue S A g c init = Fin.induction init fun t prev s' ↦
      Finset.univ.inf fun s : S t.castSucc ↦ (@Finset.filter (A t s) (fun a ↦ g t s a = s')
        (Classical.decPred _) Finset.univ).inf fun a ↦ prev s + (c t s a : WithTop α) := rfl

/-- Initial-stage evaluation of `Optimization.dpForwardValue`. -/
@[simp, grind =]
lemma dpForwardValue_zero [Add α] [LinearOrder α] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) : dpForwardValue S A g c init 0 = init := rfl

/-- One-step forward Bellman recursion for `Optimization.dpForwardValue`. -/
@[simp, grind =]
lemma dpForwardValue_succ [Add α] [LinearOrder α] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (t : Fin T) (s' : S t.succ) [DecidableEq (S t.succ)] :
    dpForwardValue S A g c init t.succ s' = Finset.univ.inf fun s : S t.castSucc ↦
      (Finset.univ.filter fun a : A t s ↦ g t s a = s').inf
        fun a ↦ dpForwardValue S A g c init t.castSucc s + (c t s a : WithTop α) := by
  dsimp only [dpForwardValue]; rw [Fin.induction_succ]
  exact Finset.inf_congr rfl fun s _ ↦ by rw [Finset.filter_congr_decidable]

/-- Upper bound on `dpForwardValue` at stage `t.succ` from `g t s a = s'`. -/
lemma dpForwardValue_succ_le [Add α] [LinearOrder α] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (t : Fin T) (s : S t.castSucc) (a : A t s) {s' : S t.succ}
    (h : g t s a = s') : dpForwardValue S A g c init t.succ s' ≤
      dpForwardValue S A g c init t.castSucc s + (c t s a : WithTop α) := by
  classical
  rw [dpForwardValue_succ]
  exact (Finset.inf_le (Finset.mem_univ s)).trans
    (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))

/-- Lower-bound characterization of `dpForwardValue` at stage `t.succ`. -/
lemma le_dpForwardValue_succ_iff [Add α] [LinearOrder α] [∀ t, Fintype (S t)]
    [∀ t s, Fintype (A t s)] (init : S 0 → WithTop α) (t : Fin T) (s' : S t.succ) (x : WithTop α) :
    x ≤ dpForwardValue S A g c init t.succ s' ↔ ∀ (s : S t.castSucc) (a : A t s),
      g t s a = s' → x ≤ dpForwardValue S A g c init t.castSucc s + (c t s a : WithTop α) := by
  dsimp only [dpForwardValue]; rw [Fin.induction_succ]
  simp only [Finset.le_inf_iff, Finset.mem_univ, Finset.mem_filter, true_and, forall_true_left]

/-- Collapsed state-to-state transition cost matrix `W^{(t)}_{s, s'}`. -/
noncomputable def dpTransitionMatrix [LinearOrder α] [∀ t s, Fintype (A t s)]
    (t : Fin T) (s : S t.castSucc) (s' : S t.succ) : WithTop α :=
  (@Finset.filter (A t s) (fun a ↦ g t s a = s') (Classical.decPred _) Finset.univ).inf
    fun a ↦ (c t s a : WithTop α)

/-- Definitional formula for `Optimization.dpTransitionMatrix`. -/
lemma dpTransitionMatrix_def [LinearOrder α] [∀ t s, Fintype (A t s)]
    (t : Fin T) (s : S t.castSucc) (s' : S t.succ) : dpTransitionMatrix S A g c t s s' =
      (@Finset.filter (A t s) (fun a ↦ g t s a = s') (Classical.decPred _) Finset.univ).inf
        fun a ↦ (c t s a : WithTop α) := rfl

/-- Entrywise evaluation of `Optimization.dpTransitionMatrix`. -/
@[simp, grind =]
lemma dpTransitionMatrix_apply [LinearOrder α] [∀ t s, Fintype (A t s)]
    (t : Fin T) (s : S t.castSucc) (s' : S t.succ) [DecidableEq (S t.succ)] :
    dpTransitionMatrix S A g c t s s' =
      (Finset.univ.filter fun a : A t s ↦ g t s a = s').inf fun a ↦ (c t s a : WithTop α) := by
  rw [dpTransitionMatrix_def, Finset.filter_congr_decidable]

/-- Action-wise upper bound on `dpTransitionMatrix S A g c t s s'`. -/
lemma dpTransitionMatrix_le [LinearOrder α] [∀ t s, Fintype (A t s)]
    {t : Fin T} {s : S t.castSucc} {a : A t s} {s' : S t.succ} (h : g t s a = s') :
    dpTransitionMatrix S A g c t s s' ≤ (c t s a : WithTop α) := by
  classical
  rw [dpTransitionMatrix_apply]
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)

/-- Lower-bound characterization of `dpTransitionMatrix S A g c t s s'`. -/
lemma le_dpTransitionMatrix_iff [LinearOrder α] [∀ t s, Fintype (A t s)]
    (t : Fin T) (s : S t.castSucc) (s' : S t.succ) (x : WithTop α) :
    x ≤ dpTransitionMatrix S A g c t s s' ↔
      ∀ a : A t s, g t s a = s' → x ≤ (c t s a : WithTop α) := by
  dsimp only [dpTransitionMatrix]
  simp only [Finset.le_inf_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- State-to-state forward Bellman recursion driven by `dpTransitionMatrix`. -/
noncomputable def dpTransitionForwardValue [Add α] [LinearOrder α] [∀ t, Fintype (S t)]
    [∀ t s, Fintype (A t s)] (init : S 0 → WithTop α) : ∀ t : Fin (T + 1), S t → WithTop α :=
  Fin.induction init fun t prev s' ↦
    Finset.univ.inf fun s : S t.castSucc ↦ prev s + dpTransitionMatrix S A g c t s s'

/-- Definitional formula for `Optimization.dpTransitionForwardValue`. -/
lemma dpTransitionForwardValue_def [Add α] [LinearOrder α] [∀ t, Fintype (S t)]
    [∀ t s, Fintype (A t s)] (init : S 0 → WithTop α) :
    dpTransitionForwardValue S A g c init = Fin.induction init fun t prev s' ↦
      Finset.univ.inf fun s : S t.castSucc ↦ prev s + dpTransitionMatrix S A g c t s s' := rfl

/-- Initial-stage evaluation of `Optimization.dpTransitionForwardValue`. -/
@[simp, grind =]
lemma dpTransitionForwardValue_zero [Add α] [LinearOrder α] [∀ t, Fintype (S t)]
    [∀ t s, Fintype (A t s)] (init : S 0 → WithTop α) :
    dpTransitionForwardValue S A g c init 0 = init := rfl

/-- One-step state-to-state transition recursion for `Optimization.dpTransitionForwardValue`. -/
@[simp, grind =]
lemma dpTransitionForwardValue_succ [Add α] [LinearOrder α] [∀ t, Fintype (S t)]
    [∀ t s, Fintype (A t s)] (init : S 0 → WithTop α) (t : Fin T) (s' : S t.succ) :
    dpTransitionForwardValue S A g c init t.succ s' = Finset.univ.inf fun s : S t.castSucc ↦
      dpTransitionForwardValue S A g c init t.castSucc s + dpTransitionMatrix S A g c t s s' := rfl

/-- Backward Bellman value-to-go recursion with terminal cost vector `term`. -/
def dpBackwardValueWithTerm [Add α] [LinearOrder α] [∀ t s, Fintype (A t s)]
    (term : S (Fin.last T) → WithTop α) : ∀ t : Fin (T + 1), S t → WithTop α :=
  Fin.reverseInduction term fun t next s ↦
    Finset.univ.inf fun a : A t s ↦ (c t s a : WithTop α) + next (g t s a)

/-- Definitional formula for `Optimization.dpBackwardValueWithTerm`. -/
lemma dpBackwardValueWithTerm_def [Add α] [LinearOrder α] [∀ t s, Fintype (A t s)]
    (term : S (Fin.last T) → WithTop α) : dpBackwardValueWithTerm S A g c term =
      Fin.reverseInduction term fun t next s ↦
        Finset.univ.inf fun a : A t s ↦ (c t s a : WithTop α) + next (g t s a) := rfl

/-- Terminal-stage evaluation of `Optimization.dpBackwardValueWithTerm`. -/
@[simp, grind =]
lemma dpBackwardValueWithTerm_last [Add α] [LinearOrder α] [∀ t s, Fintype (A t s)]
    (term : S (Fin.last T) → WithTop α) :
    dpBackwardValueWithTerm S A g c term (Fin.last T) = term := by
  dsimp only [dpBackwardValueWithTerm]; exact Fin.reverseInduction_last

/-- One-step backward Bellman recursion for `Optimization.dpBackwardValueWithTerm`. -/
@[simp, grind =]
lemma dpBackwardValueWithTerm_castSucc [Add α] [LinearOrder α] [∀ t s, Fintype (A t s)]
    (term : S (Fin.last T) → WithTop α) (t : Fin T) (s : S t.castSucc) :
    dpBackwardValueWithTerm S A g c term t.castSucc s = Finset.univ.inf fun a : A t s ↦
      (c t s a : WithTop α) + dpBackwardValueWithTerm S A g c term t.succ (g t s a) := by
  dsimp only [dpBackwardValueWithTerm]; rw [Fin.reverseInduction_castSucc]

/-- Backward Bellman value-to-go function `V_t(s)` starting from terminal cost `0`. -/
def dpBackwardValue [AddZeroClass α] [LinearOrder α] [∀ t s, Fintype (A t s)] :
    ∀ t : Fin (T + 1), S t → WithTop α := dpBackwardValueWithTerm S A g c (fun _ ↦ 0)

/-- Definitional formula for `Optimization.dpBackwardValue`. -/
lemma dpBackwardValue_def [AddZeroClass α] [LinearOrder α] [∀ t s, Fintype (A t s)] :
    dpBackwardValue S A g c = dpBackwardValueWithTerm S A g c (fun _ ↦ 0) := rfl

/-- Terminal-stage boundary condition `dpBackwardValue S A g c (Fin.last T) s = 0`. -/
@[simp, grind =]
lemma dpBackwardValue_last [AddZeroClass α] [LinearOrder α] [∀ t s, Fintype (A t s)]
    (s : S (Fin.last T)) : dpBackwardValue S A g c (Fin.last T) s = 0 :=
  congrFun (dpBackwardValueWithTerm_last S A g c (fun _ ↦ 0)) s

/-- One-step backward Bellman recursion for `Optimization.dpBackwardValue`. -/
@[simp, grind =]
lemma dpBackwardValue_castSucc [AddZeroClass α] [LinearOrder α] [∀ t s, Fintype (A t s)]
    (t : Fin T) (s : S t.castSucc) :
    dpBackwardValue S A g c t.castSucc s = Finset.univ.inf fun a : A t s ↦
      (c t s a : WithTop α) + dpBackwardValue S A g c t.succ (g t s a) :=
  dpBackwardValueWithTerm_castSucc S A g c (fun _ ↦ 0) t s

/-- Finiteness (`≠ ⊤`) of `dpBackwardValue` when every action set `A t s` is nonempty. -/
theorem dpBackwardValue_ne_top [AddZeroClass α] [LinearOrder α]
    [∀ t s, Fintype (A t s)] [∀ t s, Nonempty (A t s)] (t : Fin (T + 1)) (s : S t) :
    dpBackwardValue S A g c t s ≠ ⊤ := by
  induction t using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [dpBackwardValue_castSucc]
    obtain ⟨a₀⟩ := ‹∀ t s, Nonempty (A t s)› t s
    have hle := Finset.inf_le (f := fun a : A t s ↦
      (c t s a : WithTop α) + dpBackwardValue S A g c t.succ (g t s a)) (Finset.mem_univ a₀)
    intro htop; rw [htop, top_le_iff] at hle
    exact (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, ih (g t s a₀)⟩) hle

end UnbundledDPDefs

/-! ### 2. Transition collapse, min-plus matrix form, and forward–backward cut equivalence -/

section CoreTheorems

variable {T : ℕ} {α : Type*} (S : Fin (T + 1) → Type u)
  (A : ∀ t : Fin T, S t.castSucc → Type v)
  (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)
  (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → α)

/-- **Action-to-transition equivalence**: `dpForwardValue` equals `dpTransitionForwardValue`. -/
theorem dpForwardValue_eq_dpTransitionForwardValue
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (t : Fin (T + 1)) (s : S t) :
    dpForwardValue S A g c init t s = dpTransitionForwardValue S A g c init t s := by
  classical
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    rw [dpForwardValue_succ, dpTransitionForwardValue_succ]
    refine Finset.inf_congr rfl fun s₀ _ ↦ ?_
    rw [dpTransitionMatrix_apply, withTop_add_inf]
    exact Finset.inf_congr rfl fun a _ ↦ by rw [ih s₀]

/-- One-step state-to-state forward propagation equals `minPlusMulVec` by `dpTransitionMatrix`. -/
theorem dpTransitionForwardValue_succ_eq_minPlusMulVec
    [AddCommMonoid α] [LinearOrder α] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (t : Fin T) :
    dpTransitionForwardValue S A g c init t.succ =
      minPlusMulVec (dpTransitionMatrix S A g c t)
        (dpTransitionForwardValue S A g c init t.castSucc) := by
  ext s'; rw [dpTransitionForwardValue_succ, minPlusMulVec_apply]
  exact Finset.inf_congr rfl fun s _ ↦ add_comm _ _

/-- **Min-plus matrix-vector form of forward DP**: at every stage `t : Fin T`,
`dpForwardValue S A g c init t.succ = minPlusMulVec (dpTransitionMatrix S A g c t)
(dpForwardValue S A g c init t.castSucc)`. -/
theorem dpForwardValue_succ_eq_minPlusMulVec
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (t : Fin T) :
    dpForwardValue S A g c init t.succ =
      minPlusMulVec (dpTransitionMatrix S A g c t)
        (dpForwardValue S A g c init t.castSucc) := by
  ext s'
  rw [dpForwardValue_eq_dpTransitionForwardValue, dpTransitionForwardValue_succ_eq_minPlusMulVec]
  simp only [minPlusMulVec_apply, dpForwardValue_eq_dpTransitionForwardValue]

/-- Single-step backward Bellman operator collapse onto `dpTransitionMatrix`. -/
theorem dpBackwardValue_castSucc_eq_transition
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)] (t : Fin T) (s : S t.castSucc) :
    dpBackwardValue S A g c t.castSucc s = Finset.univ.inf fun s' : S t.succ ↦
      dpTransitionMatrix S A g c t s s' + dpBackwardValue S A g c t.succ s' := by
  classical
  rw [dpBackwardValue_castSucc]
  refine le_antisymm (Finset.le_inf fun s' _ ↦ ?_) (Finset.le_inf fun a _ ↦ ?_)
  · rw [dpTransitionMatrix_apply, withTop_inf_add]
    refine Finset.le_inf fun a ha ↦ ?_
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp ha
    exact Finset.inf_le (Finset.mem_univ a)
  · exact (Finset.inf_le (Finset.mem_univ (g t s a))).trans
      (add_le_add_left (dpTransitionMatrix_le S A g c rfl) _)

/-- Single-step backward Bellman operator in min-plus inner-product (`minPlusDot`) form. -/
theorem dpBackwardValue_castSucc_eq_minPlusDot
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)] (t : Fin T) (s : S t.castSucc) :
    dpBackwardValue S A g c t.castSucc s =
      minPlusDot (dpTransitionMatrix S A g c t s) (dpBackwardValue S A g c t.succ) := by
  rw [dpBackwardValue_castSucc_eq_transition, minPlusDot_apply]

/-- Natural-number-indexed state-dimension extension of `m : Fin (T + 1) → ℕ`. -/
def dpDim {T : ℕ} (m : Fin (T + 1) → ℕ) : ℕ → ℕ
  | 0 => m 0
  | t + 1 => if ht : t < T then m ⟨t + 1, Nat.succ_lt_succ ht⟩ else 0

/-- Definitional formula for `Optimization.dpDim`. -/
lemma dpDim_def {T : ℕ} (m : Fin (T + 1) → ℕ) :
    dpDim m = fun k ↦ match k with
      | 0 => m 0
      | t + 1 => if ht : t < T then m ⟨t + 1, Nat.succ_lt_succ ht⟩ else 0 := rfl

/-- Equality `dpDim m t.1 = m t` for every stage index `t : Fin (T + 1)`. -/
lemma dpDim_eq {T : ℕ} (m : Fin (T + 1) → ℕ) (t : Fin (T + 1)) : dpDim m t.1 = m t := by
  induction t using Fin.cases with
  | zero => rfl
  | succ k => dsimp only [dpDim, Fin.val_succ]; rw [dite_eq_left k.2]; rfl

/-- Sequence of stage transition matrices indexed by `t : ℕ` over `Fin (dpDim m t)`. -/
noncomputable def dpChainMatrix [LinearOrder α] [∀ t s, Fintype (A t s)]
    (m : Fin (T + 1) → ℕ) (e : ∀ t : Fin (T + 1), S t ≃ Fin (m t))
    (t : ℕ) (i : Fin (dpDim m t)) (j : Fin (dpDim m (t + 1))) : WithTop α :=
  if ht : t < T then
    let t' : Fin T := ⟨t, ht⟩
    dpTransitionMatrix S A g c t'
      ((e t'.castSucc).symm (finCongr (dpDim_eq m t'.castSucc) i))
      ((e t'.succ).symm (finCongr (dpDim_eq m t'.succ) j))
  else ⊤

/-- Definitional formula for `Optimization.dpChainMatrix`. -/
lemma dpChainMatrix_def [LinearOrder α] [∀ t s, Fintype (A t s)]
    (m : Fin (T + 1) → ℕ) (e : ∀ t : Fin (T + 1), S t ≃ Fin (m t))
    (t : ℕ) (i : Fin (dpDim m t)) (j : Fin (dpDim m (t + 1))) :
    dpChainMatrix S A g c m e t i j =
      if ht : t < T then
        let t' : Fin T := ⟨t, ht⟩
        dpTransitionMatrix S A g c t'
          ((e t'.castSucc).symm (finCongr (dpDim_eq m t'.castSucc) i))
          ((e t'.succ).symm (finCongr (dpDim_eq m t'.succ) j))
      else ⊤ := rfl

/-- In-horizon evaluation of `Optimization.dpChainMatrix`. -/
@[simp, grind =]
lemma dpChainMatrix_apply [LinearOrder α] [∀ t s, Fintype (A t s)]
    (m : Fin (T + 1) → ℕ) (e : ∀ t : Fin (T + 1), S t ≃ Fin (m t))
    (t : Fin T) (i : Fin (dpDim m t.1)) (j : Fin (dpDim m (t.1 + 1))) :
    dpChainMatrix S A g c m e t.1 i j =
      dpTransitionMatrix S A g c t
        ((e t.castSucc).symm (finCongr (dpDim_eq m t.castSucc) i))
        ((e t.succ).symm (finCongr (dpDim_eq m t.succ) j)) :=
  dite_eq_left t.2

/-- **Layered chain propagation form of transition-based forward DP**: under equivalences
`e : ∀ t : Fin (T + 1), S t ≃ Fin (m t)`, `dpTransitionForwardValue S A g c init t s` equals
`minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm) t.1
(finCongr (dpDim_eq m t).symm (e t s))`. -/
theorem dpTransitionForwardValue_eq_minPlusChainPropagate
    [AddCommMonoid α] [LinearOrder α] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (m : Fin (T + 1) → ℕ) (e : ∀ t : Fin (T + 1), S t ≃ Fin (m t))
    (t : Fin (T + 1)) (s : S t) :
    dpTransitionForwardValue S A g c init t s =
      minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm)
        t.1 (finCongr (dpDim_eq m t).symm (e t s)) := by
  have hzero : ∀ (z : Fin (T + 1)) (hz : z = 0) (s : S z) (i : Fin (dpDim m 0)),
      i.1 = (e z s).1 → dpTransitionForwardValue S A g c init z s =
        minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm) 0 i := by
    intro z hz s i hi; subst hz
    rw [minPlusChainPropagate_zero, dpTransitionForwardValue_zero]
    exact congrArg init ((e 0).symm_apply_eq.mpr (Fin.ext hi)).symm
  have hnat : ∀ (k : ℕ) (hk : k < T + 1) (s : S ⟨k, hk⟩),
      dpTransitionForwardValue S A g c init ⟨k, hk⟩ s =
        minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm)
          k (finCongr (dpDim_eq m ⟨k, hk⟩).symm (e ⟨k, hk⟩ s)) := by
    intro k; induction k with
    | zero =>
      intro hk s
      exact hzero ⟨0, hk⟩ (Fin.ext (Fin.val_zero _).symm) s
        (finCongr (dpDim_eq m ⟨0, hk⟩).symm (e ⟨0, hk⟩ s)) rfl
    | succ n ih =>
      intro hk s
      have hn : n < T := Nat.succ_lt_succ_iff.mp hk
      let t' : Fin T := ⟨n, hn⟩
      change dpTransitionForwardValue S A g c init t'.succ s =
        minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm)
          (n + 1) (finCongr (dpDim_eq m t'.succ).symm (e t'.succ s))
      rw [dpTransitionForwardValue_succ]
      have hprop := congrFun
        (minPlusChainPropagate_succ (dpDim m) (dpChainMatrix S A g c m e)
          (init ∘ (e 0).symm) n)
        (finCongr (dpDim_eq m t'.succ).symm (e t'.succ s))
      rw [hprop, minPlusMulVec_apply,
        ← inf_equiv_comp ((e t'.castSucc).trans (finCongr (dpDim_eq m t'.castSucc).symm))]
      refine Finset.inf_congr rfl fun s₀ _ ↦ ?_
      dsimp only [Equiv.trans_apply]
      have h1 : finCongr (dpDim_eq m t'.castSucc)
          ((finCongr (dpDim_eq m t'.castSucc).symm) ((e t'.castSucc) s₀)) = (e t'.castSucc) s₀ :=
        Fin.ext rfl
      have h2 : finCongr (dpDim_eq m t'.succ)
          ((finCongr (dpDim_eq m t'.succ).symm) ((e t'.succ) s)) = (e t'.succ) s :=
        Fin.ext rfl
      have hchain :
          dpChainMatrix S A g c m e t'.1
            (finCongr (dpDim_eq m t'.castSucc).symm (e t'.castSucc s₀))
            (finCongr (dpDim_eq m t'.succ).symm (e t'.succ s)) =
            dpTransitionMatrix S A g c t' s₀ s := by
        rw [dpChainMatrix_apply, h1, h2, (e t'.castSucc).symm_apply_apply,
          (e t'.succ).symm_apply_apply]
      have ih' : dpTransitionForwardValue S A g c init t'.castSucc s₀ =
          minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm) n
            (finCongr (dpDim_eq m t'.castSucc).symm (e t'.castSucc s₀)) :=
        ih (Nat.lt_succ_of_lt hn) s₀
      rw [hchain, ih', add_comm]
  exact hnat t.1 t.2 s

/-- **Layered chain propagation form of action-level forward DP**: under equivalences
`e : ∀ t : Fin (T + 1), S t ≃ Fin (m t)`, `dpForwardValue S A g c init t s` equals
`minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm) t.1
(finCongr (dpDim_eq m t).symm (e t s))`. -/
theorem dpForwardValue_eq_minPlusChainPropagate
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (m : Fin (T + 1) → ℕ) (e : ∀ t : Fin (T + 1), S t ≃ Fin (m t))
    (t : Fin (T + 1)) (s : S t) :
    dpForwardValue S A g c init t s =
      minPlusChainPropagate (dpDim m) (dpChainMatrix S A g c m e) (init ∘ (e 0).symm)
        t.1 (finCongr (dpDim_eq m t).symm (e t s)) := by
  rw [dpForwardValue_eq_dpTransitionForwardValue,
    dpTransitionForwardValue_eq_minPlusChainPropagate]

/-- **Forward–backward cut equivalence**: for any initial cost vector `init : S 0 → WithTop α`
and any intermediate stage `r : Fin (T + 1)`, the infimal cut pairing
`inf_s (dpForwardValue S A g c init r s + dpBackwardValue S A g c r s)` is independent of `r`
and coincides with both `inf_{s₀} (init s₀ + dpBackwardValue S A g c 0 s₀)` and
`inf_{s_T} (dpForwardValue S A g c init (Fin.last T) s_T)`. -/
theorem dpForwardBackward_cut_equiv
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (init : S 0 → WithTop α) (r : Fin (T + 1)) :
    (Finset.univ.inf fun s₀ : S 0 ↦ init s₀ + dpBackwardValue S A g c 0 s₀) =
      (Finset.univ.inf fun s : S r ↦
        dpForwardValue S A g c init r s + dpBackwardValue S A g c r s) ∧
    (Finset.univ.inf fun s : S r ↦
        dpForwardValue S A g c init r s + dpBackwardValue S A g c r s) =
      Finset.univ.inf (dpForwardValue S A g c init (Fin.last T)) := by
  have hstep : ∀ k : Fin T,
      (Finset.univ.inf fun s : S k.castSucc ↦
        dpForwardValue S A g c init k.castSucc s + dpBackwardValue S A g c k.castSucc s) =
      (Finset.univ.inf fun s' : S k.succ ↦
        dpForwardValue S A g c init k.succ s' + dpBackwardValue S A g c k.succ s') := by
    intro k
    have hrhs :
        (Finset.univ.inf fun s' : S k.succ ↦
          dpForwardValue S A g c init k.succ s' + dpBackwardValue S A g c k.succ s') =
          Finset.univ.inf fun s' : S k.succ ↦ Finset.univ.inf fun s : S k.castSucc ↦
            dpForwardValue S A g c init k.castSucc s +
              (dpTransitionMatrix S A g c k s s' + dpBackwardValue S A g c k.succ s') := by
      refine Finset.inf_congr rfl fun s' _ ↦ ?_
      rw [dpForwardValue_eq_dpTransitionForwardValue, dpTransitionForwardValue_succ,
        withTop_inf_add]
      exact Finset.inf_congr rfl fun s _ ↦
        by rw [dpForwardValue_eq_dpTransitionForwardValue, add_assoc]
    rw [hrhs, Finset.inf_comm]
    refine Finset.inf_congr rfl fun s _ ↦ ?_
    rw [← withTop_add_inf, ← dpBackwardValue_castSucc_eq_transition]
  have hconst : ∀ k : Fin (T + 1),
      (Finset.univ.inf fun s : S k ↦
        dpForwardValue S A g c init k s + dpBackwardValue S A g c k s) =
      (Finset.univ.inf fun s₀ : S 0 ↦ init s₀ + dpBackwardValue S A g c 0 s₀) := by
    intro k; induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hstep k).symm.trans ih
  refine ⟨(hconst r).symm, ?_⟩
  rw [hconst r, ← hconst (Fin.last T)]
  exact Finset.inf_congr rfl fun s _ ↦ by rw [dpBackwardValue_last, add_zero]

/-- **Forward–backward equivalence for point-mass initialization**: starting from `s₀ : S 0` via
`pointInit s₀`, the backward value `dpBackwardValue S A g c 0 s₀` equals the global minimum of the
terminal forward value `dpForwardValue S A g c (pointInit s₀) (Fin.last T)`. -/
theorem dpBackwardValue_eq_inf_forwardValue_last
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    [∀ t, Fintype (S t)] [DecidableEq (S 0)] [∀ t s, Fintype (A t s)] (s₀ : S 0) :
    dpBackwardValue S A g c 0 s₀ =
      Finset.univ.inf (dpForwardValue S A g c (pointInit s₀) (Fin.last T)) := by
  have hcut := dpForwardBackward_cut_equiv S A g c (pointInit s₀) 0
  rw [inf_pointInit_add] at hcut; exact hcut.1.trans hcut.2

end CoreTheorems

end Optimization
