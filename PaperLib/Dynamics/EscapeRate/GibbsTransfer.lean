module

public import PaperLib.Dynamics.EscapeRate.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Word-Prepending Transfer Expansion, Bowen–Gibbs Uniqueness, and Cylinder Bounds

Building on `PaperLib.Dynamics.EscapeRate.Basic`,
`PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs`, and
`PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator`, this module develops the standard Lean
axioms
word-prepending transfer expansion, `k`-step adjoint calculus, Bowen–Gibbs uniqueness, uniform
cylinder kernel bounds, and exponential cylinder decay over primitive finite-alphabet one-sided
Markov shifts:

1. **Word-prepending transfer expansion and `k`-step adjoint calculus**:
   - `Dynamics.CanPrepend`, `Dynamics.prependWord`: finite-word inverse branches of
     `oneSidedMarkovShift T`.
   - `Dynamics.sftTransferOp_iterate_eq_sum_words`,
     `Dynamics.normalizedTransferOp_iterate_mul_comp_shift`,
     `Dynamics.IsRuelleGibbsEquilibrium.integral_mul_comp_shift_eq`, and
     `Dynamics.normalizedTransferOp_iterate_indicator_cylinder`.

2. **Bowen–Gibbs uniqueness, uniform cylinder kernel bounds, and exponential cylinder decay**:
   - `Dynamics.IsRuelleGibbsEquilibrium.isOneSidedGibbsMeasure_nu` and
     `Dynamics.IsRuelleGibbsEquilibrium.exists_cylinder_kernel_bound`: two-sided Bowen–Gibbs
     bounds and uniform transfer-kernel bounds against `ν.real (oneSidedCylinder T w)`.
   - `Dynamics.IsRuelleGibbsEquilibrium.eq_and_pressure_eq_of_isOneSidedGibbsMeasure`: every
     `IsOneSidedGibbsMeasure T ψ P μ` has `P = Real.log lam = sftTopologicalPressure T ψ` and
     `μ = ν`.
   - `Dynamics.IsRuelleGibbsEquilibrium.exists_cylinder_measureReal_le_pow_of_nontrivial`:
     uniform exponential cylinder decay `ν.real (oneSidedCylinder T w) ≤ C₀ * θ₀ ^ s` on
     nontrivial primitive shifts.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Dynamics

/-! ### Word Prepending, Iterated Transfer Expansion, and Adjoint Identity -/

section WordPrepending

variable {β : Type*}

/-- Admissibility predicate for prepending a finite word `w : Fin k → β` to a trajectory
`y : OneSidedMarkovSpace T`. -/
def CanPrepend (T : β → β → Prop) {k : ℕ} (w : Fin k → β)
    (y : OneSidedMarkovSpace T) : Prop :=
  (∀ i : ℕ, (hi : i + 1 < k) → T (w ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i + 1, hi⟩)) ∧
    ∀ hk : 0 < k, T (w ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (y.1 0)

/-- Trajectory obtained by prepending an admissible word `w : Fin k → β` to `y`. -/
def prependWord (T : β → β → Prop) {k : ℕ} (w : Fin k → β)
    (y : OneSidedMarkovSpace T) (hw : CanPrepend T w y) : OneSidedMarkovSpace T :=
  ⟨fun i ↦ if hi : i < k then w ⟨i, hi⟩ else y.1 (i - k), fun i ↦ by
    dsimp only
    by_cases h1 : i + 1 < k
    · have h0 : i < k := Nat.lt_of_succ_lt h1
      rw [dite_eq_left h0, dite_eq_left h1]
      exact hw.1 i h1
    · by_cases h0 : i < k
      · have hik : i = k - 1 := by omega
        have hk : 0 < k := by omega
        rw [dite_eq_left h0, dite_eq_right h1, show i + 1 - k = 0 by omega,
          show (⟨i, h0⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from Fin.ext hik]
        exact hw.2 hk
      · rw [dite_eq_right h0, dite_eq_right h1, show i + 1 - k = (i - k) + 1 by omega]
        exact y.2 (i - k)⟩

@[simp] lemma prependWord_val_of_lt {T : β → β → Prop} {k : ℕ} (w : Fin k → β)
    (y : OneSidedMarkovSpace T) (hw : CanPrepend T w y) {i : ℕ} (hi : i < k) :
    (prependWord T w y hw).1 i = w ⟨i, hi⟩ := dite_eq_left hi

@[simp] lemma prependWord_val_of_ge {T : β → β → Prop} {k : ℕ} (w : Fin k → β)
    (y : OneSidedMarkovSpace T) (hw : CanPrepend T w y) {i : ℕ} (hi : k ≤ i) :
    (prependWord T w y hw).1 i = y.1 (i - k) := dite_eq_right (Nat.not_lt.mpr hi)

@[simp] lemma oneSidedMarkovShift_iterate_prependWord (T : β → β → Prop) {k : ℕ}
    (w : Fin k → β) (y : OneSidedMarkovSpace T) (hw : CanPrepend T w y) :
    (oneSidedMarkovShift T)^[k] (prependWord T w y hw) = y := by
  ext i
  rw [oneSidedMarkovShift_iterate_val_apply, prependWord_val_of_ge w y hw (Nat.le_add_left k i),
    Nat.add_sub_cancel]

lemma prependWord_mem_oneSidedCylinder (T : β → β → Prop) {k : ℕ} (w : Fin k → β)
    (y : OneSidedMarkovSpace T) (hw : CanPrepend T w y) :
    prependWord T w y hw ∈ oneSidedCylinder T w :=
  fun j ↦ prependWord_val_of_lt w y hw j.2

lemma canPrepend_of_mem_oneSidedCylinder {T : β → β → Prop} {k : ℕ} {w : Fin k → β}
    {x y : OneSidedMarkovSpace T} (hx : x ∈ oneSidedCylinder T w)
    (hshift : (oneSidedMarkovShift T)^[k] x = y) : CanPrepend T w y := by
  refine ⟨fun i hi ↦ ?_, fun hk ↦ ?_⟩
  · rw [← hx ⟨i, Nat.lt_of_succ_lt hi⟩, ← hx ⟨i + 1, hi⟩]; exact x.2 i
  · rw [← hx ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, ← hshift, oneSidedMarkovShift_iterate_val_apply,
      zero_add]
    have hx' := x.2 (k - 1)
    rwa [show (k - 1) + 1 = k by omega] at hx'

lemma eq_prependWord_of_mem_oneSidedCylinder {T : β → β → Prop} {k : ℕ} {w : Fin k → β}
    {x y : OneSidedMarkovSpace T} (hx : x ∈ oneSidedCylinder T w)
    (hshift : (oneSidedMarkovShift T)^[k] x = y) (hw : CanPrepend T w y) :
    x = prependWord T w y hw := by
  ext i
  by_cases hi : i < k
  · rw [prependWord_val_of_lt w y hw hi]; exact hx ⟨i, hi⟩
  · rw [prependWord_val_of_ge w y hw (Nat.le_of_not_lt hi), ← hshift,
      oneSidedMarkovShift_iterate_val_apply]
    exact congrArg x.1 (by omega)

private lemma canPrepend_cons_iff {T : β → β → Prop} {k : ℕ} (a : β) (u : Fin k → β)
    (y : OneSidedMarkovSpace T) :
    CanPrepend T (Fin.cons a u) y ↔
      ∃ hu : CanPrepend T u y, T a ((prependWord T u y hu).1 0) := by
  have h0 (hk : 0 < k + 1) : (Fin.cons a u : Fin (k + 1) → β) ⟨0, hk⟩ = a :=
    (congrArg (Fin.cons a u : Fin (k + 1) → β)
      (Fin.ext rfl : (⟨0, hk⟩ : Fin (k + 1)) = 0)).trans
      (Fin.cons_zero (α := fun _ ↦ β) a u)
  have hs {j : ℕ} (hj : j + 1 < k + 1) :
      (Fin.cons a u : Fin (k + 1) → β) ⟨j + 1, hj⟩ = u ⟨j, Nat.lt_of_succ_lt_succ hj⟩ :=
    (congrArg (Fin.cons a u : Fin (k + 1) → β)
      (Fin.ext rfl : (⟨j + 1, hj⟩ : Fin (k + 1)) =
        (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin k).succ)).trans
      (Fin.cons_succ (α := fun _ ↦ β) a u ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  constructor
  · intro h
    have hu : CanPrepend T u y := by
      refine ⟨fun i hi ↦ ?_, fun hk ↦ ?_⟩
      · have hstep := h.1 (i + 1) (Nat.succ_lt_succ hi)
        rwa [hs (by omega), hs (Nat.succ_lt_succ hi)] at hstep
      · rcases k with _ | m
        · omega
        · have hlast := h.2 (Nat.succ_pos (m + 1))
          rw [show (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext rfl,
            ← hs (show m + 1 < m + 2 by omega)]
          exact hlast
    refine ⟨hu, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0' := h.2 zero_lt_one
      rwa [show (⟨1 - 1, _⟩ : Fin 1) = ⟨0, zero_lt_one⟩ from Fin.ext rfl, h0 zero_lt_one] at h0'
    · rw [prependWord_val_of_lt u y hu hk]
      have hstep := h.1 0 (Nat.succ_lt_succ hk)
      rwa [h0 (Nat.succ_pos k), hs (Nat.succ_lt_succ hk)] at hstep
  · rintro ⟨hu, ha⟩
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · cases i with
      | zero =>
        have hk : 0 < k := by omega
        rw [h0 (Nat.succ_pos k), hs hi]
        rwa [prependWord_val_of_lt u y hu hk] at ha
      | succ j =>
        rw [hs (Nat.lt_of_succ_lt hi), hs hi]
        exact hu.1 j (Nat.lt_of_succ_lt_succ hi)
    · rcases k with _ | m
      · rwa [show (⟨1 - 1, _⟩ : Fin 1) = ⟨0, zero_lt_one⟩ from Fin.ext rfl, h0 zero_lt_one]
      · rw [show (⟨(m + 1 + 1) - 1, _⟩ : Fin (m + 1 + 1)) = ⟨m + 1, by omega⟩ from
            Fin.ext rfl, hs (show m + 1 < m + 2 by omega)]
        exact hu.2 (Nat.succ_pos m)

private lemma oneSidedMarkovCons_prependWord {T : β → β → Prop} {k : ℕ} (a : β)
    (u : Fin k → β) (y : OneSidedMarkovSpace T) (hu : CanPrepend T u y)
    (ha : T a ((prependWord T u y hu).1 0)) (hc : CanPrepend T (Fin.cons a u) y) :
    oneSidedMarkovCons a (prependWord T u y hu) ha = prependWord T (Fin.cons a u) y hc := by
  ext m
  cases m with
  | zero =>
    rw [oneSidedMarkovCons_val_zero, prependWord_val_of_lt (Fin.cons a u) y hc (Nat.succ_pos k)]
    exact (Fin.cons_zero (α := fun _ ↦ β) a u).symm
  | succ j =>
    rw [oneSidedMarkovCons_val_succ]
    by_cases hj : j < k
    · rw [prependWord_val_of_lt u y hu hj,
        prependWord_val_of_lt (Fin.cons a u) y hc (Nat.succ_lt_succ hj)]
      exact (Fin.cons_succ (α := fun _ ↦ β) a u ⟨j, hj⟩).symm
    · rw [prependWord_val_of_ge u y hu (Nat.le_of_not_lt hj),
        prependWord_val_of_ge (Fin.cons a u) y hc (Nat.succ_le_succ (Nat.le_of_not_lt hj)),
        Nat.succ_sub_succ]

/-- Word-prepending expansion of `(sftTransferOp T ψ)^[k] F y`. -/
theorem sftTransferOp_iterate_eq_sum_words [Fintype β] (T : β → β → Prop)
    (ψ F : OneSidedMarkovSpace T → ℝ) (k : ℕ) (y : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[k] F y = (by
      classical
      exact (∑ w : Fin k → β,
        if hw : CanPrepend T w y then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k (prependWord T w y hw)) *
            F (prependWord T w y hw)
        else 0)) := by
  classical
  induction k generalizing F y with
  | zero =>
    have h0 : CanPrepend T (Fin.elim0 : Fin 0 → β) y := ⟨fun _ h ↦ by omega, fun h ↦ by omega⟩
    have hp : prependWord T (Fin.elim0 : Fin 0 → β) y h0 = y := by ext i; simp [prependWord]
    simp [Finset.univ_unique, show (default : Fin 0 → β) = Fin.elim0 by ext x; exact x.elim0,
      h0, hp]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (sftTransferOp T ψ F) y]
    symm
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ β)).sum_comp, Fintype.sum_prod_type]
    have hce (a : β) (u : Fin k → β) :
        (Fin.consEquiv (fun _ : Fin (k + 1) ↦ β)) (a, u) = Fin.cons a u := rfl
    simp_rw [hce]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : CanPrepend T u y
    · rw [dite_eq_left hu, sftTransferOp_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : T a ((prependWord T u y hu).1 0)
      · have hc : CanPrepend T (Fin.cons a u) y := (canPrepend_cons_iff a u y).mpr ⟨hu, ha⟩
        rw [dite_eq_left hc, dite_eq_left ha, ← oneSidedMarkovCons_prependWord a u y hu ha hc]
        set z := oneSidedMarkovCons a (prependWord T u y hu) ha
        have hsz : oneSidedMarkovShift T z = prependWord T u y hu :=
          oneSidedMarkovShift_oneSidedMarkovCons a (prependWord T u y hu) ha
        have hbirk : birkhoffSum (oneSidedMarkovShift T) ψ (k + 1) z =
            ψ z + birkhoffSum (oneSidedMarkovShift T) ψ k (prependWord T u y hu) := by
          rw [show k + 1 = 1 + k by omega, birkhoffSum_add_right_apply, birkhoffSum_one,
            Function.iterate_one, hsz]
        rw [hbirk, Real.exp_add]; ring
      · have hnc : ¬ CanPrepend T (Fin.cons a u) y := fun hc ↦
          ha ((canPrepend_cons_iff a u y).mp hc).2
        rw [dite_eq_right hnc, dite_eq_right ha, mul_zero]
    · rw [dite_eq_right hu]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnc : ¬ CanPrepend T (Fin.cons a u) y := fun hc ↦
        hu ((canPrepend_cons_iff a u y).mp hc).1
      rw [dite_eq_right hnc]

/-- Word-prepending expansion of `(normalizedTransferOp T ψ lam h)^[k] F y`. -/
theorem normalizedTransferOp_iterate_eq_sum_words [Fintype β] {T : β → β → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0)
    (F : OneSidedMarkovSpace T → ℝ) (k : ℕ) (y : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] F y = (by
      classical
      exact (∑ w : Fin k → β,
        if hw : CanPrepend T w y then
          lam⁻¹ ^ k * (h y)⁻¹ * h (prependWord T w y hw) *
            Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k (prependWord T w y hw)) *
            F (prependWord T w y hw)
        else 0)) := by
  classical
  rw [normalizedTransferOp_iterate_eq hh_ne, sftTransferOp_iterate_eq_sum_words, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : CanPrepend T w y
  · rw [dite_eq_left hw, dite_eq_left hw]; ring
  · rw [dite_eq_right hw, dite_eq_right hw, mul_zero]

/-- Pull-out identity `(L^[k] (fun x ↦ f x * g (σ^[k] x))) y = g y * (L^[k] f) y` for
`Dynamics.normalizedTransferOp`. -/
theorem normalizedTransferOp_iterate_mul_comp_shift [Fintype β] {T : β → β → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0)
    (f g : OneSidedMarkovSpace T → ℝ) (k : ℕ) (y : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k]
        (fun x ↦ f x * g ((oneSidedMarkovShift T)^[k] x)) y =
      g y * (normalizedTransferOp T ψ lam h)^[k] f y := by
  classical
  rw [normalizedTransferOp_iterate_eq_sum_words hh_ne,
    normalizedTransferOp_iterate_eq_sum_words hh_ne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : CanPrepend T w y
  · rw [dite_eq_left hw, dite_eq_left hw, oneSidedMarkovShift_iterate_prependWord]; ring
  · rw [dite_eq_right hw, dite_eq_right hw, mul_zero]

/-- Single-cylinder evaluation of `(normalizedTransferOp T ψ lam h)^[k]` on
`(oneSidedCylinder T w).indicator f`. -/
theorem normalizedTransferOp_iterate_indicator_cylinder [Fintype β] {T : β → β → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0) {k : ℕ}
    (w : Fin k → β) (f : OneSidedMarkovSpace T → ℝ) (y : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] ((oneSidedCylinder T w).indicator f) y = (by
      classical
      exact (if hw : CanPrepend T w y then
        lam⁻¹ ^ k * (h y)⁻¹ * h (prependWord T w y hw) *
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k (prependWord T w y hw)) *
          f (prependWord T w y hw)
      else 0)) := by
  classical
  rw [normalizedTransferOp_iterate_eq_sum_words hh_ne]
  rw [Finset.sum_eq_single w]
  · by_cases hw : CanPrepend T w y
    · rw [dite_eq_left hw, dite_eq_left hw,
        indicator_of_mem (prependWord_mem_oneSidedCylinder T w y hw)]
    · rw [dite_eq_right hw, dite_eq_right hw]
  · intro w' _ hw'
    by_cases hcp : CanPrepend T w' y
    · rw [dite_eq_left hcp]
      have hnot : prependWord T w' y hcp ∉ oneSidedCylinder T w := by
        intro hmem
        apply hw'
        ext j
        have h1 := prependWord_mem_oneSidedCylinder T w' y hcp j
        have h2 := hmem j
        exact h1.symm.trans h2
      rw [indicator_of_notMem hnot, mul_zero]
    · rw [dite_eq_right hcp]
  · simp

end WordPrepending

/-! ### Transfer Algebra, Cylinder Disjointness, and Bowen–Gibbs Uniqueness Helpers -/

section BasicTransferHelpers

lemma normalizedTransferOp_add {β : Type*} [Fintype β] {T : β → β → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    normalizedTransferOp T ψ lam h (φ₁ + φ₂) x =
      normalizedTransferOp T ψ lam h φ₁ x + normalizedTransferOp T ψ lam h φ₂ x := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne, sftBranchTransferOp_add]

lemma normalizedTransferOp_smul {β : Type*} [Fintype β] {T : β → β → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) :
    normalizedTransferOp T ψ lam h (c • φ) x = c * normalizedTransferOp T ψ lam h φ x := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne, sftBranchTransferOp_smul]

lemma normalizedTransferOp_sub {β : Type*} [Fintype β] {T : β → β → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    normalizedTransferOp T ψ lam h (φ₁ - φ₂) x =
      normalizedTransferOp T ψ lam h φ₁ x - normalizedTransferOp T ψ lam h φ₂ x := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne, sftBranchTransferOp_sub]

lemma normalizedTransferOp_iterate_eq_sftBranchTransferOp {β : Type*} [Fintype β]
    {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (k : ℕ)
    (φ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] φ x =
      (sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h))^[k] φ x := by
  have heq : normalizedTransferOp T ψ lam h =
      sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h) :=
    funext fun f ↦ funext fun y ↦ (sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne f y).symm
  rw [heq]

private lemma sum_geometric_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ m ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, div_eq_mul_inv, div_eq_mul_inv]
  rw [show (r ^ N - 1) * (r - 1)⁻¹ = (1 - r ^ N) * (1 - r)⁻¹ by
    rw [← neg_sub (1 : ℝ) (r ^ N), ← neg_sub (1 : ℝ) r, inv_neg, neg_mul_neg]]
  exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr0 N])
    (inv_nonneg.mpr (by linarith))

private lemma exists_isMarkovWord_of_pow_pos_local {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {r : ℕ} {a b : A} (hpos : 0 < (Matrix.transitionMatrix ℝ T ^ r) a b) :
    ∃ v : Fin (r + 1) → A, IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b := by
  have hcast : (Matrix.transitionMatrix ℝ T ^ r) a b =
      ((Matrix.transitionMatrix ℕ T ^ r) a b : ℝ) := by
    have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ T ^ r) =
        Matrix.transitionMatrix ℝ T ^ r := by
      rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
    exact (congrFun (congrFun hmap a) b).symm
  rw [hcast, pow_transitionMatrix_nat_apply_eq_card] at hpos
  have hcard_pos := Nat.cast_pos.mp hpos
  by_contra! hall
  have hemp : IsEmpty {v : Fin (r + 1) → A | IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b} :=
    ⟨fun ⟨v, hv⟩ ↦ hall v hv.1 hv.2.1 hv.2.2⟩
  rw [@Nat.card_of_isEmpty _ hemp] at hcard_pos
  exact lt_irrefl 0 hcard_pos

private lemma pairwiseDisjoint_cylinders {β : Type*} [Fintype β] (T : β → β → Prop) (n : ℕ) :
    ((Finset.univ : Finset (Fin n → β)) : Set (Fin n → β)).PairwiseDisjoint
      (oneSidedCylinder T) := by
  intro w₁ _ w₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  ext j
  exact (hx₁ j).symm.trans (hx₂ j)

private lemma biUnion_cylinders_eq_univ {β : Type*} [Fintype β] (T : β → β → Prop) (n : ℕ) :
    (⋃ w ∈ (Finset.univ : Finset (Fin n → β)), oneSidedCylinder T w) = Set.univ := by
  ext x
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_univ, iff_true]
  exact ⟨fun j ↦ x.1 j.1, fun _ ↦ rfl⟩

private lemma abs_birkhoffSum_sub_le_of_agrees {β : Type*} {T : β → β → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hψ : IsOneSidedHolder ρ ψ) {k : ℕ} {x y : OneSidedMarkovSpace T}
    (hxy : OneSidedAgreesUpTo k x y) :
    |birkhoffSum (oneSidedMarkovShift T) ψ k x -
        birkhoffSum (oneSidedMarkovShift T) ψ k y| ≤
      oneSidedHolderSeminorm ρ ψ / (1 - ρ) := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      |ψ ((oneSidedMarkovShift T)^[j] x) - ψ ((oneSidedMarkovShift T)^[j] y)| ≤
        oneSidedHolderSeminorm ρ ψ * ρ ^ (k - j) := by
    refine abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ fun i hi ↦ ?_
    rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
    exact hxy (i + j) (by have := Finset.mem_range.mp hj; omega)
  calc ∑ j ∈ Finset.range k,
          |ψ ((oneSidedMarkovShift T)^[j] x) - ψ ((oneSidedMarkovShift T)^[j] y)|
      ≤ ∑ j ∈ Finset.range k, oneSidedHolderSeminorm ρ ψ * ρ ^ (k - j) :=
        Finset.sum_le_sum hterm
    _ = oneSidedHolderSeminorm ρ ψ * ∑ j ∈ Finset.range k, ρ ^ (k - j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ oneSidedHolderSeminorm ρ ψ * (1 / (1 - ρ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (oneSidedHolderSeminorm_nonneg hρ0 ψ)
        have hsub : ∑ j ∈ Finset.range k, ρ ^ (k - j) ≤ ∑ m ∈ Finset.range (k + 1), ρ ^ m := by
          have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k, k - a = k - b → a = b := by
            intro a ha b hb hab
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
          rw [← Finset.sum_image hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ pow_nonneg hρ0.le m)
          intro m hm
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (by omega)
        exact hsub.trans (sum_geometric_le_of_lt_one hρ0.le hρ1 _)
    _ = oneSidedHolderSeminorm ρ ψ / (1 - ρ) := by ring

private lemma agrees_of_mem_atomRefinement {β : Type*} [Finite β] (T : β → β → Prop) (n : ℕ)
    {A : Set (OneSidedMarkovSpace T)}
    (hA : A ∈ ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n).parts)
    {x y : OneSidedMarkovSpace T} (hx : x ∈ A) (hy : y ∈ A) :
    OneSidedAgreesUpTo n x y := by
  induction n generalizing A x y with
  | zero => intro k hk; omega
  | succ m ih =>
    rw [Finpartition.dynamicalRefinement_succ] at hA
    obtain ⟨B₀, hB₀, hAB₀⟩ := (inf_le_left :
      (oneSidedAtomPartition T ⊓ _) ≤ oneSidedAtomPartition T) hA
    obtain ⟨B₁, hB₁, hAB₁⟩ := (inf_le_right :
      (oneSidedAtomPartition T ⊓ _) ≤
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) m).preimage
          (oneSidedMarkovShift T)) hA
    rw [oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts] at hB₀
    obtain ⟨z₀, rfl⟩ := hB₀
    rw [Finpartition.mem_parts_preimage_iff] at hB₁
    obtain ⟨_, C, hC, rfl⟩ := hB₁
    have h0 : x.1 0 = y.1 0 := (hAB₀ hx).trans (hAB₀ hy).symm
    have hm := ih hC (hAB₁ hx) (hAB₁ hy)
    intro k hk
    cases k with
    | zero => exact h0
    | succ j => exact hm j (Nat.lt_of_succ_lt_succ hk)

private lemma gibbs_pressure_le {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {T : β → β → Prop} {ψ : OneSidedMarkovSpace T → ℝ}
    {P₁ P₂ : ℝ} {μ₁ μ₂ : Measure (OneSidedMarkovSpace T)}
    (h₁ : IsOneSidedGibbsMeasure T ψ P₁ μ₁) (h₂ : IsOneSidedGibbsMeasure T ψ P₂ μ₂) :
    P₁ ≤ P₂ := by
  cases nonempty_fintype β
  have := h₁.1; have := h₂.1
  obtain ⟨_, _, c₂, hc₂, hb₁⟩ := h₁.exists_pos_mul_bounds
  obtain ⟨d₁, hd₁, _, _, hb₂⟩ := h₂.exists_pos_mul_bounds
  have hsum_prob (η : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure η] (n : ℕ) :
      ∑ w : Fin n → β, η.real (oneSidedCylinder T w) = 1 := by
    have h1 := measureReal_biUnion_finset (pairwiseDisjoint_cylinders T n)
      (fun w _ ↦ measurableSet_oneSidedCylinder T w) (μ := η)
    rw [biUnion_cylinders_eq_univ T n, probReal_univ] at h1
    exact h1.symm
  by_contra hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (c₂ / d₁) / (P₁ - P₂))
  let n := max N 1
  have hterm (w : Fin n → β) :
      μ₁.real (oneSidedCylinder T w) ≤
        (c₂ / d₁) * Real.exp ((P₂ - P₁) * (n : ℝ)) * μ₂.real (oneSidedCylinder T w) := by
    by_cases hne : (oneSidedCylinder T w).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hcw : oneSidedCylinder T w = oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1) := by
        ext y; simp only [mem_oneSidedCylinder_iff]; exact forall_congr' fun j ↦ by rw [hx j]
      rw [hcw]
      calc μ₁.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))
          ≤ c₂ * Real.exp (-P₁ * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) :=
            (hb₁ n x).2
        _ = (c₂ / d₁) * Real.exp ((P₂ - P₁) * (n : ℝ)) *
              (d₁ * Real.exp (-P₂ * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x)) := by
            rw [show (c₂ / d₁) * Real.exp ((P₂ - P₁) * (n : ℝ)) *
                (d₁ * Real.exp (-P₂ * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x)) =
                (c₂ / d₁) * d₁ * (Real.exp ((P₂ - P₁) * (n : ℝ)) *
                  Real.exp (-P₂ * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x)) by ring,
              div_mul_cancel₀ _ hd₁.ne', ← Real.exp_add]
            congr 2; ring
        _ ≤ (c₂ / d₁) * Real.exp ((P₂ - P₁) * (n : ℝ)) *
              μ₂.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) :=
            mul_le_mul_of_nonneg_left (hb₂ n x).1 (by positivity)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hterm w
  rw [hsum_prob μ₁ n, ← Finset.mul_sum, hsum_prob μ₂ n, mul_one] at hsum
  have hlog := Real.log_le_log zero_lt_one hsum
  rw [Real.log_one, Real.log_mul (div_pos hc₂ hd₁).ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlog
  have hgt : Real.log (c₂ / d₁) < (P₁ - P₂) * (n : ℝ) := by
    have h1 : Real.log (c₂ / d₁) / (P₁ - P₂) < (n : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr (le_max_left N 1))
    have := (div_lt_iff₀ (by linarith : 0 < P₁ - P₂)).mp h1
    linarith
  linarith

end BasicTransferHelpers

section GibbsUniquenessAndCylinderBounds

variable {β : Type*} [Fintype β] [MeasurableSpace β] [TopologicalSpace β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

namespace IsRuelleGibbsEquilibrium

lemma normalizedTransferOp_iterate_one
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) (k : ℕ)
    (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] (fun _ ↦ 1) x = 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',
      show (normalizedTransferOp T ψ lam h)^[j] (fun _ ↦ 1) = fun _ ↦ 1 from funext ih,
      normalizedTransferOp_one H.eigval_pos.ne' (fun y ↦ (H.eigenfunc_pos y).ne')
        H.sftTransferOp_eigenfunc]

lemma normalizedTransferOp_iterate_mono
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} (hφ : ∀ y, φ₁ y ≤ φ₂ y) (k : ℕ)
    (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] φ₁ x ≤ (normalizedTransferOp T ψ lam h)^[k] φ₂ x := by
  have hh_ne : ∀ y, h y ≠ 0 := fun y ↦ (H.eigenfunc_pos y).ne'
  rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
    normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne]
  exact sftBranchTransferOp_iterate_mono
    (fun y ↦ (ruelleNormalizedWeight_pos H.eigval_pos H.eigenfunc_pos y).le) hφ k x

lemma normalizedTransferOp_iterate_nonneg
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : ∀ y, 0 ≤ φ y) (k : ℕ)
    (x : OneSidedMarkovSpace T) :
    0 ≤ (normalizedTransferOp T ψ lam h)^[k] φ x := by
  have hh_ne : ∀ y, h y ≠ 0 := fun y ↦ (H.eigenfunc_pos y).ne'
  have h0 : (normalizedTransferOp T ψ lam h)^[k] 0 x = 0 := by
    rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne, sftBranchTransferOp_iterate_zero]
  exact h0 ▸ H.normalizedTransferOp_iterate_mono hφ k x

lemma abs_normalizedTransferOp_iterate_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) {φ : OneSidedMarkovSpace T → ℝ}
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (k : ℕ) (x : OneSidedMarkovSpace T) :
    |(normalizedTransferOp T ψ lam h)^[k] φ x| ≤ B := by
  have hh_ne : ∀ y, h y ≠ 0 := fun y ↦ (H.eigenfunc_pos y).ne'
  rw [abs_le]
  constructor
  · have hlo := H.normalizedTransferOp_iterate_mono
      (φ₁ := fun _ ↦ -B) (φ₂ := φ) (fun y ↦ neg_le_of_abs_le (hB y)) k x
    have hc : (normalizedTransferOp T ψ lam h)^[k] (fun _ ↦ -B) x = -B := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        show (fun _ : OneSidedMarkovSpace T ↦ -B) = (-B) • (fun _ ↦ (1 : ℝ)) from
          funext fun _ ↦ by simp,
        sftBranchTransferOp_iterate_smul,
        ← normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        H.normalizedTransferOp_iterate_one k x, mul_one]
    linarith
  · have hhi := H.normalizedTransferOp_iterate_mono
      (φ₁ := φ) (φ₂ := fun _ ↦ B) (fun y ↦ (le_abs_self _).trans (hB y)) k x
    have hc : (normalizedTransferOp T ψ lam h)^[k] (fun _ ↦ B) x = B := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        show (fun _ : OneSidedMarkovSpace T ↦ B) = B • (fun _ ↦ (1 : ℝ)) from
          funext fun _ ↦ by simp,
        sftBranchTransferOp_iterate_smul,
        ← normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        H.normalizedTransferOp_iterate_one k x, mul_one]
    linarith

variable [MeasurableSingletonClass β]

lemma measurable_normalizedTransferOp_iterate
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : Measurable φ) (k : ℕ) :
    Measurable ((normalizedTransferOp T ψ lam h)^[k] φ) := by
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  have hψ_m := H.isOneSidedHolder_potential.measurable H.rho_lt_one
  rw [show (normalizedTransferOp T ψ lam h)^[k] φ = fun x ↦
      lam⁻¹ ^ k * (h x)⁻¹ * (sftTransferOp T ψ)^[k] (fun y ↦ h y * φ y) x from
    funext (normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne') k φ)]
  exact (measurable_const.mul hh_m.inv).mul
    (measurable_sftTransferOp_iterate hψ_m (hh_m.mul hφ) k)

/-- Iterated transfer-operator invariance `∫ L^[k] φ dν = ∫ φ dν` for bounded measurable `φ`. -/
theorem integral_normalizedTransferOp_iterate_eq
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : Measurable φ) (hbdd : ∃ B : ℝ, ∀ x, |φ x| ≤ B)
    (k : ℕ) :
    ∫ x, (normalizedTransferOp T ψ lam h)^[k] φ x ∂ν = ∫ x, φ x ∂ν := by
  obtain ⟨B, hB⟩ := hbdd
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [show (fun x ↦ (normalizedTransferOp T ψ lam h)^[j + 1] φ x) =
        normalizedTransferOp T ψ lam h ((normalizedTransferOp T ψ lam h)^[j] φ) from
      funext fun x ↦ congrFun (Function.iterate_succ_apply'
        (normalizedTransferOp T ψ lam h) j φ) x]
    rw [H.integral_normalizedTransferOp_eq (H.measurable_normalizedTransferOp_iterate hφ j)
      ⟨B, fun x ↦ H.abs_normalizedTransferOp_iterate_le hB j x⟩, ih]

/-- `k`-step transfer adjoint identity `∫ x, f x * g (σ^[k] x) ∂ν = ∫ y, g y * (L^[k] f) y ∂ν`. -/
theorem integral_mul_comp_shift_eq (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {f g : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbdd_f : ∃ Bf : ℝ, ∀ x, |f x| ≤ Bf) (hbdd_g : ∃ Bg : ℝ, ∀ x, |g x| ≤ Bg) (k : ℕ) :
    ∫ x, f x * g ((oneSidedMarkovShift T)^[k] x) ∂ν =
      ∫ y, g y * (normalizedTransferOp T ψ lam h)^[k] f y ∂ν := by
  obtain ⟨Bf, hBf⟩ := hbdd_f
  obtain ⟨Bg, hBg⟩ := hbdd_g
  have hprod_m : Measurable fun x ↦ f x * g ((oneSidedMarkovShift T)^[k] x) :=
    hf.mul (hg.comp ((measurable_oneSidedMarkovShift T).iterate k))
  have hprod_b : ∃ B : ℝ, ∀ x, |f x * g ((oneSidedMarkovShift T)^[k] x)| ≤ B :=
    ⟨max Bf 0 * max Bg 0, fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hBf x).trans (le_max_left _ _)) ((hBg _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)⟩
  rw [← H.integral_normalizedTransferOp_iterate_eq hprod_m hprod_b k]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  exact normalizedTransferOp_iterate_mul_comp_shift (fun x ↦ (H.eigenfunc_pos x).ne') f g k y

private lemma exists_atom_measureReal_lower_bound [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ c_atom : ℝ, 0 < c_atom ∧ ∀ b : β, c_atom ≤ ν.real (oneSidedAtomSet T b) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hneX : Nonempty (OneSidedMarkovSpace T) := Measure.nonempty_of_neZero ν
  have hneβ : Nonempty β := ⟨hneX.some.1 0⟩
  obtain ⟨N, _, hMN_pos⟩ := hprim.exists_pos_pow
  obtain ⟨c_h, hc_h, hlo_h⟩ :=
    exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc H.rho_lt_one H.eigenfunc_pos
  let M_h := oneSidedSupNorm h
  have hM_h_pos : 0 < M_h :=
    hc_h.trans_le ((hlo_h hneX.some).trans ((le_abs_self (h hneX.some)).trans
      (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc hneX.some)))
  let Bψ := oneSidedSupNorm ψ
  have hpos_each (b : β) : 0 < ν.real (oneSidedAtomSet T b) := by
    let f := (oneSidedAtomSet T b).indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))
    let vlo : β → ℝ := fun a ↦ if a = b then c_h else 0
    let vhi : β → ℝ := fun _ ↦ M_h
    have hb_vec (y : OneSidedMarkovSpace T) :
        Real.exp (-(N : ℝ) * Bψ) * (vlo ᵥ* Matrix.transitionMatrix ℝ T ^ N) (y.1 0) ≤
          (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] (fun z ↦ h z * f z) y := by
      refine (sftBranchTransferOp_iterate_vecMul_bounds
        (fun z ↦ abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential z)
        (fun a ↦ by dsimp [vlo]; split_ifs <;> positivity [hc_h])
        (fun _ ↦ hM_h_pos.le) (fun z ↦ ?_) (fun z ↦ ?_) N y).1
      · dsimp [vlo, f]
        by_cases hz : z.1 0 = b
        · rw [ite_eq_left hz, indicator_of_mem hz, mul_one]; exact hlo_h z
        · rw [ite_eq_right hz, indicator_of_notMem hz, mul_zero]
      · dsimp [vhi, f]
        by_cases hz : z ∈ oneSidedAtomSet T b
        · rw [indicator_of_mem hz, mul_one]
          exact (le_abs_self (h z)).trans
            (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc z)
        · rw [indicator_of_notMem hz, mul_zero]; exact hM_h_pos.le
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ (Matrix.transitionMatrix ℝ T ^ N) b a)
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hMN_pos b a
    have hδ_le (a : β) : δ ≤ (Matrix.transitionMatrix ℝ T ^ N) b a :=
      Finset.inf'_le _ (Finset.mem_univ a)
    let η := lam⁻¹ ^ N * M_h⁻¹ * Real.exp (-(N : ℝ) * Bψ) * (c_h * δ)
    have hη_pos : 0 < η := by positivity [H.eigval_pos]
    have hL_ge (y : OneSidedMarkovSpace T) :
        η ≤ (normalizedTransferOp T ψ lam h)^[N] f y := by
      rw [normalizedTransferOp_iterate_eq (fun z ↦ (H.eigenfunc_pos z).ne')]
      have hiter_eq : (sftTransferOp T ψ)^[N] (fun z ↦ h z * f z) y =
          (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] (fun z ↦ h z * f z) y := by
        have hop : sftTransferOp T ψ = sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) :=
          funext fun φ ↦ funext fun x ↦ sftTransferOp_apply T ψ φ x
        rw [hop]
      rw [hiter_eq]
      have hvlo_eq : (vlo ᵥ* Matrix.transitionMatrix ℝ T ^ N) (y.1 0) =
          c_h * (Matrix.transitionMatrix ℝ T ^ N) b (y.1 0) := by
        simp [Matrix.vecMul, dotProduct, vlo]
      have hhy : h y ≤ M_h :=
        (le_abs_self (h y)).trans (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc y)
      have hinv : M_h⁻¹ ≤ (h y)⁻¹ := inv_anti₀ (H.eigenfunc_pos y) hhy
      calc η = lam⁻¹ ^ N * M_h⁻¹ * (Real.exp (-(N : ℝ) * Bψ) * (c_h * δ)) := by dsimp [η]; ring
        _ ≤ lam⁻¹ ^ N * (h y)⁻¹ *
            (Real.exp (-(N : ℝ) * Bψ) * (vlo ᵥ* Matrix.transitionMatrix ℝ T ^ N) (y.1 0)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity [H.eigval_pos])) ?_
              (by positivity) (by positivity [H.eigval_pos, H.eigenfunc_pos y])
            rw [hvlo_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hδ_le _) hc_h.le) (Real.exp_pos _).le
        _ ≤ lam⁻¹ ^ N * (h y)⁻¹ *
            (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] (fun z ↦ h z * f z) y :=
            mul_le_mul_of_nonneg_left (hb_vec y)
              (by positivity [H.eigval_pos, H.eigenfunc_pos y])
    have hf_m : Measurable f := measurable_const.indicator (measurableSet_oneSidedAtomSet T b)
    have hf_b1 : ∀ x, |f x| ≤ 1 := fun x ↦ by
      dsimp [f]; by_cases hx : x ∈ oneSidedAtomSet T b <;> simp [hx]
    have hint_eq := H.integral_normalizedTransferOp_iterate_eq hf_m ⟨1, hf_b1⟩ N
    rw [integral_indicator_const _ (measurableSet_oneSidedAtomSet T b), smul_eq_mul,
      mul_one] at hint_eq
    rw [← hint_eq]
    have hint_L : Integrable ((normalizedTransferOp T ψ lam h)^[N] f) ν :=
      .of_bound (H.measurable_normalizedTransferOp_iterate hf_m N).aestronglyMeasurable 1
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
          (H.abs_normalizedTransferOp_iterate_le hf_b1 N x))
    have hle_int : η ≤ ∫ x, (normalizedTransferOp T ψ lam h)^[N] f x ∂ν := by
      have hc : η = ∫ _ : OneSidedMarkovSpace T, η ∂ν := by simp
      rw [hc]; exact integral_mono (integrable_const η) hint_L hL_ge
    exact hη_pos.trans_le hle_int
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun b ↦ ν.real (oneSidedAtomSet T b)),
    (Finset.lt_inf'_iff _).mpr fun b _ ↦ hpos_each b,
    fun b ↦ Finset.inf'_le _ (Finset.mem_univ b)⟩

private lemma isOneSidedGibbsMeasure_nu_and_kernel_bound [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    IsOneSidedGibbsMeasure T ψ (Real.log lam) ν ∧
      ∃ C_kern : ℝ, 0 < C_kern ∧ ∀ (k : ℕ) (w : Fin k → β) (y : OneSidedMarkovSpace T),
        (normalizedTransferOp T ψ lam h)^[k]
            ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤
          C_kern * ν.real (oneSidedCylinder T w) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hmp_ν := H.measurePreserving_oneSidedMarkovShift_nu
  have hneX : Nonempty (OneSidedMarkovSpace T) := Measure.nonempty_of_neZero ν
  have hh_ne : ∀ y, h y ≠ 0 := fun y ↦ (H.eigenfunc_pos y).ne'
  obtain ⟨c_atom, hc_atom, hatom_le⟩ := H.exists_atom_measureReal_lower_bound hprim
  obtain ⟨c_h, hc_h, hlo_h⟩ :=
    exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc H.rho_lt_one H.eigenfunc_pos
  let M_h := oneSidedSupNorm h
  have hhi_h (x : OneSidedMarkovSpace T) : h x ≤ M_h :=
    (le_abs_self (h x)).trans (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x)
  have hM_h : 0 < M_h := hc_h.trans_le ((hlo_h hneX.some).trans (hhi_h hneX.some))
  let Dψ := oneSidedHolderSeminorm ρ ψ / (1 - ρ)
  have hDψ_nn : 0 ≤ Dψ := div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos ψ)
    (sub_nonneg.mpr H.rho_lt_one.le)
  let c₁ := c_atom * (c_h / M_h) * Real.exp (-Dψ)
  let c₂ := (M_h / c_h) * Real.exp Dψ
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hlam_pow (k : ℕ) (S : ℝ) :
      lam⁻¹ ^ k * Real.exp S = Real.exp (-Real.log lam * (k : ℝ) + S) := by
    rw [Real.exp_add, show -Real.log lam * (k : ℝ) = (k : ℝ) * (-Real.log lam) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log H.eigval_pos]
  have hcyl_bounds {k : ℕ} (hk : 1 ≤ k) (w : Fin k → β) (x₀ : OneSidedMarkovSpace T)
      (hx₀ : x₀ ∈ oneSidedCylinder T w) :
      let E := Real.exp (-Real.log lam * (k : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ k x₀)
      (∀ y, (normalizedTransferOp T ψ lam h)^[k]
          ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤ c₂ * E) ∧
        c₁ * E ≤ ν.real (oneSidedCylinder T w) ∧
        ν.real (oneSidedCylinder T w) ≤ c₂ * E := by
    intro E
    set K := (normalizedTransferOp T ψ lam h)^[k]
      ((oneSidedCylinder T w).indicator (fun _ ↦ 1))
    have hK_nn (y : OneSidedMarkovSpace T) : 0 ≤ K y :=
      H.normalizedTransferOp_iterate_nonneg
        (fun z ↦ by by_cases hz : z ∈ oneSidedCylinder T w <;> simp [hz]) k y
    have hK_hi (y : OneSidedMarkovSpace T) : K y ≤ c₂ * E := by
      classical
      dsimp [K]
      rw [normalizedTransferOp_iterate_indicator_cylinder hh_ne]
      by_cases hw : CanPrepend T w y
      · rw [dite_eq_left hw, mul_one]
        set z := prependWord T w y hw
        have hagr : OneSidedAgreesUpTo k z x₀ := fun i hi ↦
          (prependWord_val_of_lt w y hw hi).trans (hx₀ ⟨i, hi⟩).symm
        have hbirk : birkhoffSum (oneSidedMarkovShift T) ψ k z ≤
            birkhoffSum (oneSidedMarkovShift T) ψ k x₀ + Dψ := by
          have := abs_birkhoffSum_sub_le_of_agrees H.rho_pos H.rho_lt_one
            H.isOneSidedHolder_potential hagr
          dsimp [Dψ]; linarith [(abs_le.mp this).2]
        have hexp : lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) ≤
            Real.exp Dψ * E := by
          rw [hlam_pow]
          calc Real.exp (-Real.log lam * (k : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ k z)
              ≤ Real.exp (-Real.log lam * (k : ℝ) +
                  (birkhoffSum (oneSidedMarkovShift T) ψ k x₀ + Dψ)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp Dψ * E := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
        have hrat : (h y)⁻¹ * h z ≤ M_h / c_h := by
          rw [div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ hc_h (hlo_h y)) (hhi_h z) (H.eigenfunc_pos z).le
            (inv_nonneg.mpr hc_h.le)
        calc lam⁻¹ ^ k * (h y)⁻¹ * h z * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z)
            = ((h y)⁻¹ * h z) *
                (lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z)) := by ring
          _ ≤ (M_h / c_h) * (Real.exp Dψ * E) :=
              mul_le_mul hrat hexp (by positivity [H.eigval_pos]) (by positivity)
          _ = c₂ * E := by dsimp [c₂]; ring
      · rw [dite_eq_right hw]
        exact mul_nonneg hc₂.le (Real.exp_pos _).le
    have hf_m : Measurable
        ((oneSidedCylinder T w).indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))) :=
      measurable_const.indicator (measurableSet_oneSidedCylinder T w)
    have hf_b1 : ∀ z : OneSidedMarkovSpace T,
        |(oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)) z| ≤ 1 :=
      fun z ↦ by by_cases hz : z ∈ oneSidedCylinder T w <;> simp [hz]
    have hint_K : ∫ y, K y ∂ν = ν.real (oneSidedCylinder T w) := by
      have h1 := H.integral_normalizedTransferOp_iterate_eq hf_m ⟨1, hf_b1⟩ k
      rwa [integral_indicator_const _ (measurableSet_oneSidedCylinder T w), smul_eq_mul,
        mul_one] at h1
    have hint_int : Integrable K ν :=
      .of_bound (H.measurable_normalizedTransferOp_iterate hf_m k).aestronglyMeasurable 1
        (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
          (H.abs_normalizedTransferOp_iterate_le hf_b1 k y))
    have hν_hi : ν.real (oneSidedCylinder T w) ≤ c₂ * E := by
      rw [← hint_K]
      exact (integral_mono hint_int (integrable_const _) hK_hi).trans_eq (by simp)
    let b := x₀.1 k
    have hK_lo_atom (y : OneSidedMarkovSpace T) (hy : y ∈ oneSidedAtomSet T b) :
        (c_h / M_h) * Real.exp (-Dψ) * E ≤ K y := by
      classical
      have hw : CanPrepend T w y := by
        refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_⟩
        · rw [← hx₀ ⟨i, Nat.lt_of_succ_lt hi⟩, ← hx₀ ⟨i + 1, hi⟩]; exact x₀.2 i
        · rw [← hx₀ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, show y.1 0 = b from hy]
          simpa [show k - 1 + 1 = k by omega] using x₀.2 (k - 1)
      dsimp [K]
      rw [normalizedTransferOp_iterate_indicator_cylinder hh_ne, dite_eq_left hw, mul_one]
      set z := prependWord T w y hw
      have hagr : OneSidedAgreesUpTo k z x₀ := fun i hi ↦
        (prependWord_val_of_lt w y hw hi).trans (hx₀ ⟨i, hi⟩).symm
      have hbirk : birkhoffSum (oneSidedMarkovShift T) ψ k x₀ - Dψ ≤
          birkhoffSum (oneSidedMarkovShift T) ψ k z := by
        have := abs_birkhoffSum_sub_le_of_agrees H.rho_pos H.rho_lt_one
          H.isOneSidedHolder_potential hagr
        dsimp [Dψ]; linarith [(abs_le.mp this).1]
      have hexp : Real.exp (-Dψ) * E ≤
          lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) := by
        rw [hlam_pow]
        calc Real.exp (-Dψ) * E
            = Real.exp (-Real.log lam * (k : ℝ) +
                (birkhoffSum (oneSidedMarkovShift T) ψ k x₀ - Dψ)) := by
              dsimp [E]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.log lam * (k : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ k z) :=
              Real.exp_le_exp.mpr (by linarith)
      have hrat : c_h / M_h ≤ (h y)⁻¹ * h z := by
        rw [div_eq_inv_mul]
        exact mul_le_mul (inv_anti₀ (H.eigenfunc_pos y) (hhi_h y)) (hlo_h z) hc_h.le
          (inv_nonneg.mpr (H.eigenfunc_pos y).le)
      calc (c_h / M_h) * Real.exp (-Dψ) * E
          = (c_h / M_h) * (Real.exp (-Dψ) * E) := by ring
        _ ≤ ((h y)⁻¹ * h z) * (lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z)) :=
            mul_le_mul hrat hexp (by positivity)
              (by positivity [H.eigenfunc_pos y, H.eigenfunc_pos z])
        _ = lam⁻¹ ^ k * (h y)⁻¹ * h z * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) :=
            by ring
    have hν_lo : c₁ * E ≤ ν.real (oneSidedCylinder T w) := by
      rw [← hint_K]
      have hind_le (y : OneSidedMarkovSpace T) :
          (oneSidedAtomSet T b).indicator
              (fun _ ↦ (c_h / M_h) * Real.exp (-Dψ) * E) y ≤ K y := by
        by_cases hy : y ∈ oneSidedAtomSet T b
        · rw [indicator_of_mem hy]; exact hK_lo_atom y hy
        · rw [indicator_of_notMem hy]; exact hK_nn y
      have h1 := integral_mono
        ((integrable_const _).indicator (measurableSet_oneSidedAtomSet T b)) hint_int hind_le
      rw [integral_indicator_const _ (measurableSet_oneSidedAtomSet T b), smul_eq_mul] at h1
      calc c₁ * E = c_atom * ((c_h / M_h) * Real.exp (-Dψ) * E) := by dsimp [c₁]; ring
        _ ≤ ν.real (oneSidedAtomSet T b) * ((c_h / M_h) * Real.exp (-Dψ) * E) :=
            mul_le_mul_of_nonneg_right (hatom_le b) (by positivity)
        _ ≤ ∫ y, K y ∂ν := h1
    exact ⟨hK_hi, hν_lo, hν_hi⟩
  refine ⟨⟨hprob_ν, hmp_ν, c₁, hc₁, c₂, hc₂, fun k hk x ↦ ?_⟩,
    ⟨max (c₂ / c₁) 1, lt_max_of_lt_right zero_lt_one, fun k w y ↦ ?_⟩⟩
  · have hb := hcyl_bounds hk (fun j : Fin k ↦ x.1 j.1) x (fun _ ↦ rfl)
    exact ⟨(le_div_iff₀ (Real.exp_pos _)).mpr hb.2.1,
      (div_le_iff₀ (Real.exp_pos _)).mpr hb.2.2⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hu : oneSidedCylinder T w = Set.univ := by ext z; simp [oneSidedCylinder_def]
      simp [hu]
    · by_cases hne : (oneSidedCylinder T w).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hb := hcyl_bounds hk w x₀ hx₀
        calc (normalizedTransferOp T ψ lam h)^[k]
                ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y
            ≤ c₂ * Real.exp (-Real.log lam * (k : ℝ) +
                birkhoffSum (oneSidedMarkovShift T) ψ k x₀) := hb.1 y
          _ = (c₂ / c₁) * (c₁ * Real.exp (-Real.log lam * (k : ℝ) +
                birkhoffSum (oneSidedMarkovShift T) ψ k x₀)) := by
              field_simp [hc₁.ne']
          _ ≤ (c₂ / c₁) * ν.real (oneSidedCylinder T w) :=
              mul_le_mul_of_nonneg_left hb.2.1 (div_nonneg hc₂.le hc₁.le)
          _ ≤ max (c₂ / c₁) 1 * ν.real (oneSidedCylinder T w) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp only [indicator_empty, measureReal_empty, mul_zero]
        have h0 : (normalizedTransferOp T ψ lam h)^[k] (fun _ ↦ (0 : ℝ)) y = 0 :=
          (H.normalizedTransferOp_iterate_nonneg (fun _ ↦ le_rfl) k y).antisymm'
            (le_of_abs_le (H.abs_normalizedTransferOp_iterate_le (φ := fun _ ↦ 0) (B := 0)
              (fun _ ↦ by simp) k y))
        exact h0.le

/-- Every Ruelle–Gibbs equilibrium measure `ν` on a primitive finite-alphabet one-sided shift
satisfies `Dynamics.IsOneSidedGibbsMeasure T ψ (Real.log lam) ν`. -/
theorem isOneSidedGibbsMeasure_nu [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    IsOneSidedGibbsMeasure T ψ (Real.log lam) ν :=
  (H.isOneSidedGibbsMeasure_nu_and_kernel_bound hprim).1

/-- Uniform cylinder transfer-kernel bound against `ν.real (oneSidedCylinder T w)`. -/
theorem exists_cylinder_kernel_bound [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ C_kern : ℝ, 0 < C_kern ∧ ∀ (k : ℕ) (w : Fin k → β) (y : OneSidedMarkovSpace T),
      (normalizedTransferOp T ψ lam h)^[k]
          ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤
        C_kern * ν.real (oneSidedCylinder T w) :=
  (H.isOneSidedGibbsMeasure_nu_and_kernel_bound hprim).2

/-- Uniqueness of one-sided Bowen–Gibbs measures and identification of their pressure: if
`IsOneSidedGibbsMeasure T ψ P μ` holds on a primitive finite-alphabet shift with Ruelle–Gibbs
equilibrium `H`, then `P = Real.log lam = sftTopologicalPressure T ψ` and `μ = ν`. -/
theorem eq_and_pressure_eq_of_isOneSidedGibbsMeasure [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)} (hμ : IsOneSidedGibbsMeasure T ψ P μ) :
    P = Real.log lam ∧ P = sftTopologicalPressure T ψ ∧ μ = ν := by
  have hprob_μ := hμ.1
  have hmp_μ := hμ.2.1
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  have hP_lam : P = Real.log lam :=
    le_antisymm (gibbs_pressure_le hμ hν_gibbs) (gibbs_pressure_le hν_gibbs hμ)
  have hP_press : P = sftTopologicalPressure T ψ :=
    hP_lam.trans H.sftTopologicalPressure_eq_log_eigval.symm
  refine ⟨hP_lam, hP_press, H.eq_of_measureFreeEnergy_eq_sftTopologicalPressure hmp_μ ?_⟩
  apply le_antisymm (H.measureFreeEnergy_le_sftTopologicalPressure hmp_μ)
  rw [← hP_press, measureFreeEnergy_def,
    kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hmp_μ,
    ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)]
  obtain ⟨_, _, c₂, hc₂, hb_μ⟩ := hμ.exists_pos_mul_bounds
  let Dψ := oneSidedHolderSeminorm ρ ψ / (1 - ρ)
  let K₀ := c₂ * Real.exp Dψ
  have hK₀ : 0 < K₀ := by positivity
  set σ := oneSidedMarkovShift T
  set P₀ := oneSidedAtomPartition T
  have hψ_int := H.isOneSidedHolder_potential.integrable H.rho_lt_one μ
  have hbirk_int (n : ℕ) :
      Integrable (birkhoffSum σ ψ n) μ ∧ ∫ x, birkhoffSum σ ψ n x ∂μ = (n : ℝ) * ∫ x, ψ x ∂μ := by
    induction n with
    | zero => simp [birkhoffSum_zero]
    | succ k ih =>
      have hk_int : Integrable (fun x ↦ ψ (σ^[k] x)) μ := by
        have hmap : Integrable ψ (μ.map (σ^[k])) := by
          simpa [(hmp_μ.iterate k).map_eq] using hψ_int
        exact (integrable_map_measure hmap.aestronglyMeasurable
          (hmp_μ.iterate k).aemeasurable).mp hmap
      have hk_eq : ∫ x, ψ (σ^[k] x) ∂μ = ∫ x, ψ x ∂μ := by
        have hmap : Integrable ψ (μ.map (σ^[k])) := by
          simpa [(hmp_μ.iterate k).map_eq] using hψ_int
        have h1 := integral_map (hmp_μ.iterate k).aemeasurable hmap.aestronglyMeasurable
        rw [(hmp_μ.iterate k).map_eq] at h1
        exact h1.symm
      rw [show birkhoffSum σ ψ (k + 1) = fun x ↦ birkhoffSum σ ψ k x + ψ (σ^[k] x) from
        funext fun x ↦ birkhoffSum_succ_apply σ ψ k x]
      refine ⟨ih.1.add hk_int, ?_⟩
      rw [integral_add ih.1 hk_int, ih.2, hk_eq, Nat.cast_succ]; ring
  have hent_lo {n : ℕ} (hn : 1 ≤ n) :
      -Real.log K₀ + (n : ℝ) * (P - ∫ x, ψ x ∂μ) ≤
        partitionEntropy μ (P₀.dynamicalRefinement σ n) := by
    set Q := P₀.dynamicalRefinement σ n
    let F : OneSidedMarkovSpace T → ℝ :=
      fun x ↦ -Real.log K₀ + P * (n : ℝ) - birkhoffSum σ ψ n x
    have hF_int : Integrable F μ :=
      (integrable_const _).sub (hbirk_int n).1
    have hQm (A : Set (OneSidedMarkovSpace T)) (hA : A ∈ Q.parts) : MeasurableSet A :=
      P₀.measurableSet_of_mem_dynamicalRefinement
        (fun _ ↦ measurableSet_of_mem_oneSidedAtomPartition T) (measurable_oneSidedMarkovShift T)
        n hA
    have hpart (A : Set (OneSidedMarkovSpace T)) (hA : A ∈ Q.parts) :
        ∫ x in A, F x ∂μ ≤ Real.negMulLog (μ.real A) := by
      by_cases hA0 : μ.real A = 0
      · rw [hA0, Real.negMulLog_zero, setIntegral_measure_zero _
          (((ENNReal.toReal_eq_zero_iff _).mp hA0).resolve_right (measure_ne_top μ A))]
      · have hA_pos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
        obtain ⟨xA, hxA⟩ := Set.nonempty_iff_ne_empty.mpr (Q.ne_bot hA)
        have hsub : A ⊆ oneSidedCylinder T (fun j : Fin n ↦ xA.1 j.1) := fun y hy j ↦
          agrees_of_mem_atomRefinement T n hA hy hxA j.1 j.2
        have hμA_le_cyl : μ.real A ≤
            c₂ * Real.exp (-P * (n : ℝ) + birkhoffSum σ ψ n xA) :=
          (measureReal_mono hsub).trans (hb_μ n xA).2
        have hpt : ∀ x ∈ A, F x ≤ -Real.log (μ.real A) := fun x hx ↦ by
          have hagr := agrees_of_mem_atomRefinement T n hA hxA hx
          have hbirk : birkhoffSum σ ψ n xA ≤ birkhoffSum σ ψ n x + Dψ := by
            have := abs_birkhoffSum_sub_le_of_agrees H.rho_pos H.rho_lt_one
              H.isOneSidedHolder_potential hagr
            dsimp [Dψ]; linarith [(abs_le.mp this).2]
          have hμA_le : μ.real A ≤ K₀ * Real.exp (-P * (n : ℝ) + birkhoffSum σ ψ n x) := by
            calc μ.real A ≤ c₂ * Real.exp (-P * (n : ℝ) + birkhoffSum σ ψ n xA) := hμA_le_cyl
              _ ≤ c₂ * Real.exp (-P * (n : ℝ) + (birkhoffSum σ ψ n x + Dψ)) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc₂.le
              _ = K₀ * Real.exp (-P * (n : ℝ) + birkhoffSum σ ψ n x) := by
                  dsimp [K₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          have hlog := Real.log_le_log hA_pos hμA_le
          rw [Real.log_mul hK₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
          dsimp [F]; linarith
        calc ∫ x in A, F x ∂μ
            ≤ ∫ _ in A, (-Real.log (μ.real A)) ∂μ :=
              setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn
                (hQm A hA) hpt
          _ = Real.negMulLog (μ.real A) := by
              rw [setIntegral_const, smul_eq_mul, Real.negMulLog]; ring
    have hdisj : (Q.parts : Set (Set (OneSidedMarkovSpace T))).PairwiseDisjoint id :=
      fun _ h₁ _ h₂ hne ↦ Q.disjoint h₁ h₂ hne
    have huniv : (⋃ A ∈ Q.parts, A) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
    have hsum_int : ∑ A ∈ Q.parts, ∫ x in A, F x ∂μ = ∫ x, F x ∂μ := by
      rw [← MeasureTheory.integral_biUnion_finset Q.parts hQm hdisj
          (fun _ _ ↦ hF_int.integrableOn), huniv, Measure.restrict_univ]
    have hint_F : ∫ x, F x ∂μ = -Real.log K₀ + (n : ℝ) * (P - ∫ x, ψ x ∂μ) := by
      dsimp [F]
      rw [integral_sub (integrable_const (-Real.log K₀ + P * (n : ℝ))) (hbirk_int n).1,
        integral_const, probReal_univ, one_smul, (hbirk_int n).2]
      ring
    rw [partitionEntropy_def, ← hint_F, ← hsum_int]
    exact Finset.sum_le_sum hpart
  have ht_hi := hmp_μ.tendsto_partitionEntropy_div
    (fun _ ↦ measurableSet_of_mem_oneSidedAtomPartition T)
  have ht_lo : Tendsto
      (fun n : ℕ ↦ (-Real.log K₀) / (n : ℝ) + (P - ∫ x, ψ x ∂μ))
      atTop (𝓝 (P - ∫ x, ψ x ∂μ)) := by
    simpa [zero_add] using
      (tendsto_const_nhds (x := -Real.log K₀).div_atTop tendsto_natCast_atTop_atTop).add
        tendsto_const_nhds
  have hle_lim := le_of_tendsto_of_tendsto ht_lo ht_hi
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← mul_div_cancel_right₀ (P - ∫ x, ψ x ∂μ) hn_pos.ne', ← add_div]
      exact div_le_div_of_nonneg_right
        (by linarith [hent_lo hn]) hn_pos.le⟩)
  linarith

/-- On a nontrivial primitive finite-alphabet one-sided Markov shift, cylinder measures under `ν`
decay exponentially in the cylinder length `s`. -/
theorem exists_cylinder_measureReal_le_pow_of_nontrivial [DecidableEq β]
    [Nontrivial (OneSidedMarkovSpace T)]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
      ∀ (s : ℕ) (w : Fin s → β), ν.real (oneSidedCylinder T w) ≤ C₀ * θ₀ ^ s := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  obtain ⟨d₁, hd₁, d₂, hd₂, hb_ν⟩ := hν_gibbs.exists_pos_mul_bounds
  have hnontriv_β : Nontrivial β := by
    obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne (OneSidedMarkovSpace T)
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (Subtype.ext (funext fun k ↦ Subsingleton.elim _ _))
  obtain ⟨b₁, b₂, hb_ne⟩ := exists_pair_ne β
  obtain ⟨M₀, hM₀_pos, hMN_pos⟩ := hprim.exists_pos_pow
  let Bψ := oneSidedSupNorm ψ
  let P₀ := Real.log lam
  let η := (d₁ / d₂) * Real.exp (-(|P₀| + Bψ) * (M₀ : ℝ))
  have hη_pos : 0 < η := by positivity
  have hstep {t : ℕ} (ht : 1 ≤ t) (x : OneSidedMarkovSpace T) :
      ν.real (oneSidedCylinder T (fun j : Fin (t + M₀) ↦ x.1 j.1)) ≤
        (1 - η) * ν.real (oneSidedCylinder T (fun j : Fin t ↦ x.1 j.1)) := by
    let b' : β := if x.1 (t - 1 + M₀) = b₁ then b₂ else b₁
    have hb'_ne : b' ≠ x.1 (t - 1 + M₀) := by
      dsimp [b']; split_ifs with h1
      · exact fun h2 ↦ hb_ne (h1.symm.trans h2.symm)
      · exact Ne.symm h1
    obtain ⟨v, hv, hv0, hvl⟩ :=
      exists_isMarkovWord_of_pow_pos_local (hMN_pos (x.1 (t - 1)) b')
    obtain ⟨z', hz'⟩ := exists_oneSided_val_zero hprim.isIrreducible b'
    let y' : OneSidedMarkovSpace T :=
      ⟨fun i ↦
        if i < t - 1 then x.1 i
        else if hi : i < t - 1 + M₀ then v ⟨i - (t - 1), by omega⟩
        else z'.1 (i - (t - 1 + M₀)),
      fun i ↦ by
        dsimp only
        by_cases h1 : i + 1 < t - 1
        · rw [ite_eq_left (Nat.lt_of_succ_lt h1), ite_eq_left h1]; exact x.2 i
        · by_cases h0 : i < t - 1
          · have hi_eq : i + 1 = t - 1 := by omega
            have h2 : i + 1 < t - 1 + M₀ := by omega
            rw [ite_eq_left h0, ite_eq_right h1, dite_eq_left h2]
            have hv_zero : v ⟨i + 1 - (t - 1), by omega⟩ = x.1 (i + 1) :=
              (congrArg v (Fin.ext (by dsimp; omega))).trans
                (hv0.trans (congrArg x.1 hi_eq.symm))
            rw [hv_zero]; exact x.2 i
          · by_cases h2 : i + 1 < t - 1 + M₀
            · have h20 : i < t - 1 + M₀ := Nat.lt_of_succ_lt h2
              rw [ite_eq_right h0, ite_eq_right h1, dite_eq_left h20, dite_eq_left h2]
              convert hv ⟨i - (t - 1), by omega⟩ using 2
              · exact Fin.ext rfl
              · exact Fin.ext (by dsimp; omega)
            · by_cases h20 : i < t - 1 + M₀
              · rw [ite_eq_right h0, ite_eq_right h1, dite_eq_left h20, dite_eq_right h2,
                  show i + 1 - (t - 1 + M₀) = 0 by omega, hz', ← hvl]
                convert hv ⟨M₀ - 1, Nat.sub_lt hM₀_pos zero_lt_one⟩ using 2
                · ext; dsimp; omega
                · ext; dsimp [Fin.last]; omega
              · rw [ite_eq_right h0, ite_eq_right h1, dite_eq_right h20, dite_eq_right h2,
                  show i + 1 - (t - 1 + M₀) = (i - (t - 1 + M₀)) + 1 by omega]
                exact z'.2 _⟩
    have hy'_mem : y' ∈ oneSidedCylinder T (fun j : Fin t ↦ x.1 j.1) := by
      intro j
      dsimp [y']
      by_cases hj : j.1 < t - 1
      · rw [ite_eq_left hj]
      · have hj_eq : j.1 = t - 1 := by have := j.2; omega
        have hlt : j.1 < t - 1 + M₀ := by omega
        rw [ite_eq_right hj, dite_eq_left hlt]
        exact (congrArg v (Fin.ext (by dsimp; omega))).trans (hv0.trans (congrArg x.1 hj_eq.symm))
    have hy'_coord : y'.1 (t - 1 + M₀) = b' := by
      dsimp [y']
      rw [ite_eq_right (by omega), dite_eq_right (by omega), Nat.sub_self, hz']
    set C_t := oneSidedCylinder T (fun j : Fin t ↦ x.1 j.1)
    set C_x := oneSidedCylinder T (fun j : Fin (t + M₀) ↦ x.1 j.1)
    set C_y := oneSidedCylinder T (fun j : Fin (t + M₀) ↦ y'.1 j.1)
    have hCt_eq : oneSidedCylinder T (fun j : Fin t ↦ y'.1 j.1) = C_t := by
      ext z; simp only [C_t, mem_oneSidedCylinder_iff]
      exact forall_congr' fun j ↦ by rw [hy'_mem j]
    have hsub_x : C_x ⊆ C_t := fun z hz j ↦ hz ⟨j.1, by have := j.2; omega⟩
    have hsub_y : C_y ⊆ C_t := by
      rw [← hCt_eq]; exact fun z hz j ↦ hz ⟨j.1, by have := j.2; omega⟩
    have hdisj : Disjoint C_x C_y := by
      refine Set.disjoint_left.mpr fun z hzx hzy ↦ hb'_ne ?_
      let idx : Fin (t + M₀) := ⟨t - 1 + M₀, by omega⟩
      have h1 := hzx idx
      have h2 := hzy idx
      exact hy'_coord.symm.trans (h2.symm.trans h1)
    have hsum_le : ν.real C_x + ν.real C_y ≤ ν.real C_t := by
      rw [← measureReal_union hdisj (measurableSet_oneSidedCylinder T _)]
      exact measureReal_mono (Set.union_subset hsub_x hsub_y)
    have hbirk_diff : -(Bψ * (M₀ : ℝ)) ≤
        birkhoffSum (oneSidedMarkovShift T) ψ (t + M₀) y' -
          birkhoffSum (oneSidedMarkovShift T) ψ t y' := by
      rw [birkhoffSum_add_right_apply, add_sub_cancel_left]
      have hsum : -(M₀ : ℝ) * Bψ ≤
          ∑ j ∈ Finset.range M₀, ψ ((oneSidedMarkovShift T)^[j]
            ((oneSidedMarkovShift T)^[t] y')) := by
        calc -(M₀ : ℝ) * Bψ = ∑ _ ∈ Finset.range M₀, (-Bψ) := by simp [mul_comm]
          _ ≤ ∑ j ∈ Finset.range M₀, ψ ((oneSidedMarkovShift T)^[j]
                ((oneSidedMarkovShift T)^[t] y')) :=
              Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le
                (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential _)
      simpa [birkhoffSum, mul_comm] using hsum
    have hCy_ge : η * ν.real C_t ≤ ν.real C_y := by
      rw [← hCt_eq]
      have hlo := (hb_ν (t + M₀) y').1
      have hhi := (hb_ν t y').2
      have hexp_le :
          -(|P₀| + Bψ) * (M₀ : ℝ) + (-P₀ * (t : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ t y') ≤
            -P₀ * ((t + M₀ : ℕ) : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ (t + M₀) y' := by
        push_cast
        have hP_abs : -|P₀| * (M₀ : ℝ) ≤ -P₀ * (M₀ : ℝ) := by
          have := le_abs_self P₀; nlinarith
        linarith
      calc η * ν.real (oneSidedCylinder T (fun j : Fin t ↦ y'.1 j.1))
          ≤ η * (d₂ * Real.exp (-P₀ * (t : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ t y')) :=
            mul_le_mul_of_nonneg_left hhi hη_pos.le
        _ = d₁ * Real.exp (-(|P₀| + Bψ) * (M₀ : ℝ) +
              (-P₀ * (t : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ t y')) := by
            dsimp [η]
            rw [show (d₁ / d₂) * Real.exp (-(|P₀| + Bψ) * (M₀ : ℝ)) *
                (d₂ * Real.exp (-P₀ * (t : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ t y')) =
                (d₁ / d₂) * d₂ * (Real.exp (-(|P₀| + Bψ) * (M₀ : ℝ)) *
                  Real.exp (-P₀ * (t : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ t y')) by ring,
              div_mul_cancel₀ _ hd₂.ne', ← Real.exp_add]
        _ ≤ d₁ * Real.exp (-P₀ * ((t + M₀ : ℕ) : ℝ) +
              birkhoffSum (oneSidedMarkovShift T) ψ (t + M₀) y') :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hd₁.le
        _ ≤ ν.real C_y := hlo
    linarith
  obtain ⟨x₀, _, _⟩ := exists_pair_ne (OneSidedMarkovSpace T)
  have h1_sub_pos : 0 < 1 - η := by
    have hpos1 : 0 < ν.real (oneSidedCylinder T (fun j : Fin (1 + M₀) ↦ x₀.1 j.1)) :=
      hν_gibbs.cylinder_measureReal_pos x₀ (1 + M₀)
    have hpos0 : 0 < ν.real (oneSidedCylinder T (fun j : Fin 1 ↦ x₀.1 j.1)) :=
      hν_gibbs.cylinder_measureReal_pos x₀ 1
    have hle := hstep le_rfl x₀
    nlinarith
  have h1_sub_lt : 1 - η < 1 := by linarith
  have hiter_decay (q : ℕ) (x : OneSidedMarkovSpace T) :
      ν.real (oneSidedCylinder T (fun j : Fin (1 + q * M₀) ↦ x.1 j.1)) ≤ (1 - η) ^ q := by
    induction q with
    | zero => simp
    | succ k ih =>
      rw [show 1 + (k + 1) * M₀ = (1 + k * M₀) + M₀ by ring, pow_succ']
      exact (hstep (by omega) x).trans (mul_le_mul_of_nonneg_left ih h1_sub_pos.le)
  let θ₀ : ℝ := (1 - η) ^ ((1 : ℝ) / (M₀ : ℝ))
  have hθ₀_pos : 0 < θ₀ := Real.rpow_pos_of_pos h1_sub_pos _
  have hθ₀_lt : θ₀ < 1 :=
    Real.rpow_lt_one h1_sub_pos.le h1_sub_lt (one_div_pos.mpr (Nat.cast_pos.mpr hM₀_pos))
  let C₀ : ℝ := (1 - η)⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.mpr h1_sub_pos
  refine ⟨C₀, hC₀_pos, θ₀, hθ₀_pos, hθ₀_lt, fun s w ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hC₀_ge : (1 : ℝ) ≤ C₀ := by
      dsimp [C₀]; exact one_le_inv₀ h1_sub_pos |>.mpr h1_sub_lt.le
    calc ν.real (oneSidedCylinder T w) ≤ 1 := by simp
      _ ≤ C₀ * θ₀ ^ 0 := by simpa using hC₀_ge
  · by_cases hne : (oneSidedCylinder T w).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hcw : oneSidedCylinder T w = oneSidedCylinder T (fun j : Fin s ↦ x.1 j.1) := by
        ext y; simp only [mem_oneSidedCylinder_iff]; exact forall_congr' fun j ↦ by rw [hx j]
      rw [hcw]
      let q : ℕ := (s - 1) / M₀
      have hq_le : 1 + q * M₀ ≤ s := by
        have := Nat.div_mul_le_self (s - 1) M₀; dsimp [q]; omega
      have hsub : oneSidedCylinder T (fun j : Fin s ↦ x.1 j.1) ⊆
          oneSidedCylinder T (fun j : Fin (1 + q * M₀) ↦ x.1 j.1) :=
        fun y hy j ↦ hy ⟨j.1, lt_of_lt_of_le j.2 hq_le⟩
      have hdiv_gt : ((s : ℝ) / (M₀ : ℝ)) - 1 ≤ (q : ℝ) := by
        have hmod := Nat.div_add_mod' (s - 1) M₀
        have hlt : (s - 1) % M₀ < M₀ := Nat.mod_lt _ hM₀_pos
        have h1 : s ≤ (q + 1) * M₀ := by rw [add_mul, one_mul]; dsimp [q] at *; omega
        have h2 : (s : ℝ) ≤ ((q : ℝ) + 1) * (M₀ : ℝ) := by exact_mod_cast h1
        have hM_pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
        have h3 := (div_le_iff₀ hM_pos).mpr h2
        linarith
      have hrpow_eq : C₀ * θ₀ ^ s = (1 - η) ^ (((s : ℝ) / (M₀ : ℝ)) - 1) := by
        dsimp [C₀, θ₀]
        rw [← Real.rpow_natCast _ s, ← Real.rpow_mul h1_sub_pos.le,
          ← Real.rpow_neg_one (1 - η), ← Real.rpow_add h1_sub_pos]
        congr 1; ring
      calc ν.real (oneSidedCylinder T (fun j : Fin s ↦ x.1 j.1))
          ≤ ν.real (oneSidedCylinder T (fun j : Fin (1 + q * M₀) ↦ x.1 j.1)) :=
            measureReal_mono hsub
        _ ≤ (1 - η) ^ q := hiter_decay q x
        _ = (1 - η) ^ (q : ℝ) := (Real.rpow_natCast _ q).symm
        _ ≤ (1 - η) ^ (((s : ℝ) / (M₀ : ℝ)) - 1) :=
            Real.rpow_le_rpow_of_exponent_ge h1_sub_pos h1_sub_lt.le hdiv_gt
        _ = C₀ * θ₀ ^ s := hrpow_eq.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
      positivity

end IsRuelleGibbsEquilibrium

end GibbsUniquenessAndCylinderBounds

end Dynamics
