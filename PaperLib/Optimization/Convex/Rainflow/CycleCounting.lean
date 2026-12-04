module

public import PaperLib.Optimization.Convex.Rainflow.PlayHysteresis
public import Mathlib.Data.Matrix.Mul

/-!
# Discrete-Time Four-Point Rainflow Cycle Counting

Discrete-time four-point Rainflow cycle-counting operator on finite-horizon dispatch vectors
`u : Fin T → ℝ`, constructing the cumulative state profile, turning-point stack filter, four-point
cycle-extraction stack, signed Rainflow incidence matrix `rainflowMatrix u`, and half-cycle depth
map `halfCycleDepths u = rainflowMatrix u *ᵥ u`, together with stack invariants, play-variation
bridge identities, scalar homogeneity, definiteness, and low-horizon closed forms.

## Main definitions

- `PaperLib.Rainflow.realSign`, `PaperLib.Rainflow.cumulativeProfile`: sign and cumulative state
  profile.
- `PaperLib.Rainflow.turningPointStep`, `PaperLib.Rainflow.turningPoints`,
  `PaperLib.Rainflow.fourPointReduce`, `PaperLib.Rainflow.fourPointScan`,
  `PaperLib.Rainflow.adjacentPairs`, `PaperLib.Rainflow.fullCyclePairs`,
  `PaperLib.Rainflow.residueStack`, `PaperLib.Rainflow.cyclePairs`:
  turning-point and four-point stack extraction.
- `PaperLib.Rainflow.intervalRow`, `PaperLib.Rainflow.rainflowMatrix`,
  `PaperLib.Rainflow.halfCycleDepths`: signed interval incidence rows, `T × T` Rainflow matrix
  `N(u)`, and half-cycle depths `ν(u) = N(u) *ᵥ u`.

## Main results

- `PaperLib.Rainflow.playRun_turningPoints`,
  `PaperLib.Rainflow.isIrreducibleAlternating_residueStack`,
  `PaperLib.Rainflow.cyclePairs_clipped_sum_eq_playVariation`,
  `PaperLib.Rainflow.sum_clipped_halfCycleDepths_eq_cyclePairs_sum`: stack invariants and
  play-variation bridge.
- `PaperLib.Rainflow.rainflowMatrix_smul_pos`, `PaperLib.Rainflow.rainflowMatrix_neg`,
  `PaperLib.Rainflow.halfCycleDepths_smul`, `PaperLib.Rainflow.sum_sq_halfCycleDepths_smul`,
  `PaperLib.Rainflow.exists_halfCycleDepths_eq_sup_sub_inf`,
  `PaperLib.Rainflow.halfCycleDepths_eq_zero_iff`, `PaperLib.Rainflow.rainflowMatrix_two_pos_neg`,
  `PaperLib.Rainflow.rainflowMatrix_three_benchmark`,
  `PaperLib.Rainflow.rainflowMatrix_four_benchmark`,
  `PaperLib.Rainflow.rainflowMatrix_eq_near_four_benchmark`:
  homogeneity, definiteness, peak-range preservation, benchmarks, and local constancy.

## References

* M. Brokate, "Some BV properties of the Preisach hysteresis operator", *Applicable Analysis*
  **32** (1989), 229–241, doi:10.1080/00036818908839851.
* M. Brokate and J. Sprekels, *Hysteresis and Phase Transitions*, Applied Mathematical Sciences
  **121**, Springer, 1996, doi:10.1007/978-1-4612-4048-8.
* A. Visintin, *Differential Models of Hysteresis*, Applied Mathematical Sciences **111**,
  Springer, 1994, doi:10.1007/978-3-662-11557-2.
* K. Dressler, M. Hack, and W. Krüger, "Stochastic Reconstruction of Loading Histories from a
  Rainflow Matrix", *ZAMM* **77** (1997), doi:10.1002/zamm.19970770315.
* P. Johannesson and J.-J. Thomas, "Extrapolation of Rainflow Matrices", *Extremes* **4** (2001),
  241–262, doi:10.1023/a:1015277305308.
-/

public section

namespace PaperLib.Rainflow

open scoped Matrix

/-! ### Real sign function and cumulative state profile -/

/-- Three-valued sign function on `ℝ`, returning `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at
`0`. -/
@[expose] noncomputable def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
theorem realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl
@[simp, grind =] theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]
@[simp, grind =] theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, hx, not_lt_of_gt hx]
@[simp, grind =] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]
@[simp, grind =] theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_pos (neg_pos.mpr hx), realSign_of_neg hx, neg_neg]
  · simp
  · rw [realSign_of_neg (neg_lt_zero.mpr hx), realSign_of_pos hx]

/-- Positive scalar multiplication preserves `realSign`. -/
theorem realSign_mul_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : realSign (c * x) = realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg (mul_neg_of_pos_of_neg hc hx), realSign_of_neg hx]
  · simp
  · rw [realSign_of_pos (mul_pos hc hx), realSign_of_pos hx]
@[simp, grind =] theorem realSign_mul_self (x : ℝ) : realSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx, one_mul]

/-- The absolute value of `realSign x` never exceeds `1`. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx]
  · simp
  · simp [realSign_of_pos hx]

/-- Cumulative state profile `x_t(u) = ∑_{τ < t} u_τ` associated with a discrete-time dispatch
vector `u : Fin T → ℝ`. -/
@[expose] def cumulativeProfile {T : ℕ} (u : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  fun t ↦ ∑ τ : Fin T with τ.1 < t.1, u τ
theorem cumulativeProfile_def {T : ℕ} (u : Fin T → ℝ) (t : Fin (T + 1)) :
    cumulativeProfile u t = ∑ τ : Fin T with τ.1 < t.1, u τ := rfl
@[simp, grind =] theorem cumulativeProfile_zero {T : ℕ} (u : Fin T → ℝ) :
    cumulativeProfile u 0 = 0 := by simp [cumulativeProfile_def]
@[simp, grind =] theorem cumulativeProfile_succ {T : ℕ} (u : Fin T → ℝ) (t : Fin T) :
    cumulativeProfile u t.succ = cumulativeProfile u t.castSucc + u t := by
  simp only [cumulativeProfile_def, Fin.val_succ, Fin.val_castSucc]
  have hset : ({τ : Fin T | τ.1 < t.1 + 1} : Finset (Fin T)) =
      insert t ({τ : Fin T | τ.1 < t.1} : Finset (Fin T)) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Single-step difference identity `x_{t+1}(u) - x_t(u) = u_t`. -/
theorem cumulativeProfile_sub_castSucc {T : ℕ} (u : Fin T → ℝ) (t : Fin T) :
    cumulativeProfile u t.succ - cumulativeProfile u t.castSucc = u t := by
  rw [cumulativeProfile_succ, add_sub_cancel_left]

/-- Interval increment identity `x_b(u) - x_a(u) = ∑_{a ≤ τ < b} u_τ` for `a ≤ b`. -/
theorem cumulativeProfile_sub_eq_sum {T : ℕ} (u : Fin T → ℝ) {a b : Fin (T + 1)}
    (hab : a.1 ≤ b.1) :
    cumulativeProfile u b - cumulativeProfile u a =
      ∑ τ : Fin T with a.1 ≤ τ.1 ∧ τ.1 < b.1, u τ := by
  simp only [cumulativeProfile_def]
  have hsub : ({τ : Fin T | τ.1 < a.1} : Finset (Fin T)) ⊆
      ({τ : Fin T | τ.1 < b.1} : Finset (Fin T)) := fun _ hτ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; omega
  have hsdiff : ({τ : Fin T | τ.1 < b.1} : Finset (Fin T)) \
      ({τ : Fin T | τ.1 < a.1} : Finset (Fin T)) =
      ({τ : Fin T | a.1 ≤ τ.1 ∧ τ.1 < b.1} : Finset (Fin T)) := by
    ext τ; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]
@[simp, grind =] theorem cumulativeProfile_zero_vec {T : ℕ} :
    cumulativeProfile (0 : Fin T → ℝ) = 0 := by ext t; simp [cumulativeProfile_def]
@[simp, grind =] theorem cumulativeProfile_add {T : ℕ} (u w : Fin T → ℝ) :
    cumulativeProfile (u + w) = cumulativeProfile u + cumulativeProfile w := by
  ext t; simp [cumulativeProfile_def, Finset.sum_add_distrib]
@[simp, grind =] theorem cumulativeProfile_smul {T : ℕ} (c : ℝ) (u : Fin T → ℝ) :
    cumulativeProfile (c • u) = c • cumulativeProfile u := by
  ext t; simp [cumulativeProfile_def, Finset.mul_sum]
@[simp, grind =] theorem cumulativeProfile_neg {T : ℕ} (u : Fin T → ℝ) :
    cumulativeProfile (-u) = -cumulativeProfile u := by ext t; simp [cumulativeProfile_def]

/-! ### Turning-point extraction, four-point stack extraction, and Rainflow matrix -/

/-- Single-step update of a top-first tagged turning-point stack: replaces the top entry when the
stack is a singleton equal in value to `p` or when the top two entries and `p` are monotone, and
pushes `p` otherwise. -/
@[expose] noncomputable def turningPointStep {α : Type*} (stk : List (α × ℝ)) (p : α × ℝ) :
    List (α × ℝ) :=
  match stk with
  | [] => [p]
  | [q₀] => if p.2 = q₀.2 then [p] else [p, q₀]
  | qm :: qprev :: rest =>
    if 0 ≤ (qm.2 - qprev.2) * (p.2 - qm.2) then p :: qprev :: rest
    else p :: qm :: qprev :: rest

/-- Tagged turning-point sequence `[(t₀, y₀), ..., (t_k, y_k)]` extracted from the cumulative
profile `cumulativeProfile u` by scanning `t = 1, ..., T` from initial stack `[(0, 0)]` and
eliminating duplicate initial plateaus and collinear intermediate samples. -/
@[expose] noncomputable def turningPoints {T : ℕ} (u : Fin T → ℝ) : List (Fin (T + 1) × ℝ) :=
  (((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ)).foldl
    turningPointStep [(0, 0)]).reverse

/-- Inner four-point reduction loop on a top-first stack with top element `top` and remaining
entries `stk`, extracting interior full-cycle index pairs `(τ₁, τ₂)` while the top four entries
satisfy `|p₂ - p₁| ≤ |p₁ - p₀|` and `|p₂ - p₁| ≤ |top - p₂|`. -/
@[expose] noncomputable def fourPointReduce {α : Type*} (top : α × ℝ) :
    List (α × ℝ) → List (α × α) × List (α × ℝ)
  | p₂ :: p₁ :: p₀ :: rest =>
    if |p₂.2 - p₁.2| ≤ |p₁.2 - p₀.2| ∧ |p₂.2 - p₁.2| ≤ |top.2 - p₂.2| then
      let res := fourPointReduce top (p₀ :: rest); ((p₁.1, p₂.1) :: res.1, res.2)
    else ([], top :: p₂ :: p₁ :: p₀ :: rest)
  | stk => ([], top :: stk)

/-- Iterative four-point Rainflow stack scan across a tagged turning-point list `tps`, returning
the list of extracted full-cycle index pairs and the bottom-to-top irreducible residue stack. -/
@[expose] noncomputable def fourPointScan {α : Type*} (tps : List (α × ℝ)) :
    List (α × α) × List (α × ℝ) :=
  let res := tps.foldl
    (fun acc p ↦ let step := fourPointReduce p acc.2; (acc.1 ++ step.1, step.2)) ([], [])
  (res.1, res.2.reverse)

/-- Consecutive tag pairs `[(ρ₀, ρ₁), ..., (ρ_{m-1}, ρ_m)]` along a tagged stack. -/
@[expose] def adjacentPairs {α : Type*} : List (α × ℝ) → List (α × α)
  | a :: b :: rest => (a.1, b.1) :: adjacentPairs (b :: rest)
  | _ => []

/-- List of full-cycle endpoint index pairs `(τ₁, τ₂)` extracted in order during the four-point
Rainflow stack scan of `turningPoints u` (one pair per extracted full cycle). -/
@[expose] noncomputable def fullCyclePairs {T : ℕ} (u : Fin T → ℝ) :
    List (Fin (T + 1) × Fin (T + 1)) :=
  (fourPointScan (turningPoints u)).1

/-- Irreducible tagged residue stack `[(ρ₀, q₀), ..., (ρ_m, q_m)]` remaining after four-point
Rainflow cycle extraction on `turningPoints u`. -/
@[expose] noncomputable def residueStack {T : ℕ} (u : Fin T → ℝ) : List (Fin (T + 1) × ℝ) :=
  (fourPointScan (turningPoints u)).2

/-- Complete list of half-cycle endpoint index pairs extracted by the four-point Rainflow
algorithm on `u`, emitting two copies of each extracted full cycle `(τ₁, τ₂) ∈ fullCyclePairs u`
in order followed by the adjacent residue pairs `(ρ₀, ρ₁), ..., (ρ_{m-1}, ρ_m)` of
`residueStack u`. -/
@[expose] noncomputable def cyclePairs {T : ℕ} (u : Fin T → ℝ) : List (Fin (T + 1) × Fin (T + 1)) :=
  (fullCyclePairs u).flatMap (fun p ↦ [p, p]) ++ adjacentPairs (residueStack u)

/-- Signed interval incidence row `e_{a,b}(u) : Fin T → ℝ`, equal to
`realSign (cumulativeProfile u b - cumulativeProfile u a)` on `{τ | a ≤ τ < b}` and `0`
elsewhere. -/
@[expose] noncomputable def intervalRow {T : ℕ} (u : Fin T → ℝ) (a b : Fin (T + 1)) : Fin T → ℝ :=
  fun τ ↦ if a.1 ≤ τ.1 ∧ τ.1 < b.1 then realSign (cumulativeProfile u b - cumulativeProfile u a)
    else 0
theorem intervalRow_def {T : ℕ} (u : Fin T → ℝ) (a b : Fin (T + 1)) :
    intervalRow u a b = fun τ ↦
      if a.1 ≤ τ.1 ∧ τ.1 < b.1 then realSign (cumulativeProfile u b - cumulativeProfile u a)
      else 0 := rfl
@[simp, grind =] theorem intervalRow_apply {T : ℕ} (u : Fin T → ℝ) (a b : Fin (T + 1))
    (τ : Fin T) :
    intervalRow u a b τ =
      if a.1 ≤ τ.1 ∧ τ.1 < b.1 then realSign (cumulativeProfile u b - cumulativeProfile u a)
      else 0 := rfl

/-- The `T × T` signed Rainflow incidence matrix `N(u)`, whose `i`-th row is `intervalRow u a_i b_i`
when `(a_i, b_i)` is the `i`-th half-cycle pair in `cyclePairs u`, and `0` for padding rows
`i ≥ (cyclePairs u).length`. -/
@[expose] noncomputable def rainflowMatrix {T : ℕ} (u : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i τ ↦ match (cyclePairs u)[i.1]? with
    | some p => intervalRow u p.1 p.2 τ | none => 0
theorem rainflowMatrix_def {T : ℕ} (u : Fin T → ℝ) :
    rainflowMatrix u = Matrix.of fun i τ ↦ match (cyclePairs u)[i.1]? with
      | some p => intervalRow u p.1 p.2 τ | none => 0 := rfl
@[simp, grind =] theorem rainflowMatrix_apply {T : ℕ} (u : Fin T → ℝ) (i τ : Fin T) :
    rainflowMatrix u i τ = match (cyclePairs u)[i.1]? with
      | some p => intervalRow u p.1 p.2 τ | none => 0 := rfl
theorem turningPoints_def {T : ℕ} (u : Fin T → ℝ) :
    turningPoints u =
      (((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ)).foldl
        turningPointStep [(0, 0)]).reverse := rfl
theorem fullCyclePairs_def {T : ℕ} (u : Fin T → ℝ) :
    fullCyclePairs u = (fourPointScan (turningPoints u)).1 := rfl
theorem residueStack_def {T : ℕ} (u : Fin T → ℝ) :
    residueStack u = (fourPointScan (turningPoints u)).2 := rfl
theorem cyclePairs_def {T : ℕ} (u : Fin T → ℝ) :
    cyclePairs u =
      (fullCyclePairs u).flatMap (fun p ↦ [p, p]) ++ adjacentPairs (residueStack u) := rfl
@[simp, grind =] theorem adjacentPairs_nil {α : Type*} :
    adjacentPairs ([] : List (α × ℝ)) = [] := rfl
@[simp, grind =] theorem adjacentPairs_singleton {α : Type*} (p : α × ℝ) :
    adjacentPairs [p] = [] := rfl
@[simp, grind =] theorem adjacentPairs_cons_cons {α : Type*} (a b : α × ℝ)
    (rest : List (α × ℝ)) :
    adjacentPairs (a :: b :: rest) = (a.1, b.1) :: adjacentPairs (b :: rest) := rfl

/-- Half-cycle depth vector `ν(u) = N(u) *ᵥ u : Fin T → ℝ` extracted by the four-point Rainflow
algorithm. -/
@[expose] noncomputable def halfCycleDepths {T : ℕ} (u : Fin T → ℝ) : Fin T → ℝ :=
  rainflowMatrix u *ᵥ u
theorem halfCycleDepths_def {T : ℕ} (u : Fin T → ℝ) :
    halfCycleDepths u = rainflowMatrix u *ᵥ u := rfl
private lemma foldl_turningPointStep_all_zero {α : Type*} (init : α) :
    ∀ ps : List (α × ℝ), (∀ p ∈ ps, p.2 = 0) →
      ∃ a, ps.foldl turningPointStep [(init, 0)] = [(a, 0)]
  | [], _ => ⟨init, rfl⟩
  | p :: rest, h0 => by
    have hp0 : p.2 = 0 := h0 p (List.mem_cons_self ..)
    have hstep : turningPointStep [(init, (0 : ℝ))] p = [(p.1, 0)] := by
      rcases p with ⟨a, y⟩; dsimp at hp0; subst hp0; simp [turningPointStep]
    rw [List.foldl_cons, hstep]
    exact foldl_turningPointStep_all_zero p.1 rest (fun q hq ↦ h0 q (List.mem_cons_of_mem p hq))
@[simp, grind =] theorem cyclePairs_zero {T : ℕ} : cyclePairs (0 : Fin T → ℝ) = [] := by
  obtain ⟨a, ha⟩ := foldl_turningPointStep_all_zero (0 : Fin (T + 1))
    ((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile (0 : Fin T → ℝ) t.succ))
    (by intro p hp; rcases List.mem_map.mp hp with ⟨t, _, rfl⟩; simp)
  have htp : turningPoints (0 : Fin T → ℝ) = [(a, 0)] := by rw [turningPoints_def, ha]; rfl
  simp [cyclePairs_def, fullCyclePairs_def, residueStack_def, htp, fourPointScan, fourPointReduce]
@[simp, grind =] theorem rainflowMatrix_zero {T : ℕ} : rainflowMatrix (0 : Fin T → ℝ) = 0 := by
  ext i τ; simp [rainflowMatrix_apply]
@[simp, grind =] theorem halfCycleDepths_zero {T : ℕ} : halfCycleDepths (0 : Fin T → ℝ) = 0 := by
  simp [halfCycleDepths_def]

/-! ### Turning-point stack invariants and play-operator equivalence -/

private def IsAltList : List ℝ → Prop
  | [] => True
  | [_] => True
  | [a, b] => a ≠ b
  | a :: b :: c :: rest => a ≠ b ∧ (b - a) * (c - b) < 0 ∧ IsAltList (b :: c :: rest)
private lemma isAltList_iff (ys : List ℝ) :
    IsAltList ys ↔ (∀ i (h : i + 1 < ys.length), ys[i] ≠ ys[i + 1]) ∧
      (∀ i (h : i + 2 < ys.length), (ys[i + 1] - ys[i]) * (ys[i + 2] - ys[i + 1]) < 0) := by
  induction ys with
  | nil => simp [IsAltList]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, _ | ⟨c, tail⟩⟩
    · simp [IsAltList]
    · simp only [IsAltList, List.length_cons, List.length_nil]
      refine ⟨fun hab ↦ ⟨fun i hi ↦ ?_, fun _ hi ↦ by omega⟩, fun h ↦ h.1 0 (by omega)⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact hab
    · simp only [IsAltList, ih]
      refine ⟨fun ⟨hab, habc, h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1 0 (by simp), h2 0 (by simp), fun j hj ↦ h1 (j + 1) (by simp at hj ⊢; omega),
          fun j hj ↦ h2 (j + 1) (by simp at hj ⊢; omega)⟩⟩
      · cases i with | zero => exact hab | succ j => exact h1 j (by simpa using hi)
      · cases i with | zero => exact habc | succ j => exact h2 j (by simpa using hi)
private lemma isAltList_reverse (ys : List ℝ) : IsAltList ys.reverse ↔ IsAltList ys := by
  suffices ∀ l : List ℝ, IsAltList l → IsAltList l.reverse from
    ⟨fun h ↦ by simpa using this ys.reverse h, this ys⟩
  intro l hl; rw [isAltList_iff] at hl ⊢; rcases hl with ⟨h1, h2⟩
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> simp only [List.length_reverse] at hi <;>
    simp only [List.getElem_reverse]
  · have ha : l[l.length - 1 - i] = l[l.length - 2 - i + 1] := by congr 1; omega
    have hb : l[l.length - 1 - (i + 1)] = l[l.length - 2 - i] := by congr 1; omega
    rw [ha, hb]; exact (h1 (l.length - 2 - i) (by omega)).symm
  · have hk := h2 (l.length - 3 - i) (by omega)
    have h0 : l[l.length - 1 - i] = l[l.length - 3 - i + 2] := by congr 1; omega
    have h1' : l[l.length - 1 - (i + 1)] = l[l.length - 3 - i + 1] := by congr 1; omega
    have h2' : l[l.length - 1 - (i + 2)] = l[l.length - 3 - i] := by congr 1; omega
    rw [h0, h1', h2']; linarith
private lemma same_sign_of_ne_of_mul_nonneg {a b c : ℝ} (hab : b ≠ a)
    (hcol : 0 ≤ (b - a) * (c - b)) :
    c ≠ a ∧ ((c < a ∧ b < a) ∨ (a < c ∧ a < b)) ∧ min a c ≤ b ∧ b ≤ max a c := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hcb : c ≤ b := by nlinarith
    have hca : c < a := lt_of_le_of_lt hcb hlt
    exact ⟨hca.ne, Or.inl ⟨hca, hlt⟩, by rw [min_eq_right hca.le]; exact hcb,
      by rw [max_eq_left hca.le]; exact hlt.le⟩
  · have hbc : b ≤ c := by nlinarith
    have hac : a < c := lt_of_lt_of_le hgt hbc
    exact ⟨hac.ne', Or.inr ⟨hac, hgt⟩, by rw [min_eq_left hac.le]; exact hgt.le,
      by rw [max_eq_right hac.le]; exact hbc⟩
private lemma turningPointStep_props {α : Type*} {r : ℝ} (hr : 0 ≤ r) {stk : List (α × ℝ)}
    (p : α × ℝ) (halt : IsAltList (stk.map Prod.snd)) :
    (∃ tail, turningPointStep stk p = p :: tail) ∧ (turningPointStep stk p).Sublist (p :: stk) ∧
      IsAltList ((turningPointStep stk p).map Prod.snd) ∧
      (∀ q ∈ p :: stk, (∃ s ∈ turningPointStep stk p, s.2 ≤ q.2) ∧
        (∃ s ∈ turningPointStep stk p, q.2 ≤ s.2)) ∧
      playRun r ((turningPointStep stk p).reverse.map Prod.snd) =
        playRun r (stk.reverse.map Prod.snd ++ [p.2]) := by
  rcases stk with _ | ⟨qm, _ | ⟨qprev, rest⟩⟩
  · exact ⟨⟨[], rfl⟩, List.Sublist.refl [p], trivial, fun q hq ↦ by
      rcases List.mem_singleton.mp hq with rfl
      exact ⟨⟨q, by simp [turningPointStep], le_rfl⟩, ⟨q, by simp [turningPointStep], le_rfl⟩⟩, rfl⟩
  · by_cases h : p.2 = qm.2
    · simp only [turningPointStep, h, ↓reduceIte, List.reverse_singleton, List.map_singleton,
        List.singleton_append]
      refine ⟨⟨[], rfl⟩, List.Sublist.cons_cons p (List.nil_sublist [qm]), trivial,
        fun q hq ↦ ?_, by simpa using (playRun_idem hr [] [] qm.2).symm⟩
      rcases List.mem_cons.mp hq with rfl | hqm
      · exact ⟨⟨q, by simp, le_rfl⟩, ⟨q, by simp, le_rfl⟩⟩
      · rcases List.mem_singleton.mp hqm with rfl; exact ⟨⟨p, by simp, h.le⟩, ⟨p, by simp, h.ge⟩⟩
    · simp only [turningPointStep, h, ↓reduceIte]
      exact ⟨⟨[qm], rfl⟩, List.Sublist.refl _, h, fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩,
        by simp⟩
  · by_cases h : 0 ≤ (qm.2 - qprev.2) * (p.2 - qm.2)
    · simp only [turningPointStep, h, ↓reduceIte]
      have hne : qm.2 ≠ qprev.2 := by
        rcases rest with _ | ⟨_, _⟩
        · exact halt
        · exact halt.1
      obtain ⟨hpne, hord, hmin, hmax⟩ := same_sign_of_ne_of_mul_nonneg hne h
      refine ⟨⟨qprev :: rest, rfl⟩,
        List.Sublist.cons_cons p (List.Sublist.cons qm (List.Sublist.refl _)), ?_, ?_, ?_⟩
      · rcases rest with _ | ⟨q2, tail⟩
        · exact hpne
        · exact ⟨hpne, by have hmul := halt.2.1; rcases hord with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith,
            halt.2.2⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨⟨q, by simp, le_rfl⟩, ⟨q, by simp, le_rfl⟩⟩
        · rcases List.mem_cons.mp hq' with rfl | hrest
          · refine ⟨?_, ?_⟩ <;> rcases le_total qprev.2 p.2 with hle | hle
            · exact ⟨qprev, by simp, (min_eq_left hle) ▸ hmin⟩
            · exact ⟨p, by simp, (min_eq_right hle) ▸ hmin⟩
            · exact ⟨p, by simp, (max_eq_right hle) ▸ hmax⟩
            · exact ⟨qprev, by simp, (max_eq_left hle) ▸ hmax⟩
          · exact ⟨⟨q, List.mem_cons_of_mem p hrest, le_rfl⟩,
              ⟨q, List.mem_cons_of_mem p hrest, le_rfl⟩⟩
      · simp only [List.reverse_cons, List.map_append, List.append_assoc, List.singleton_append]
        simpa [List.append_assoc] using (playRun_collinear hr h (rest.reverse.map Prod.snd) []).symm
    · simp only [turningPointStep, h, ↓reduceIte]
      have hlt : (qm.2 - qprev.2) * (p.2 - qm.2) < 0 := not_le.mp h
      exact ⟨⟨_, rfl⟩, List.Sublist.refl _,
        ⟨by intro heq; rw [heq] at hlt; simp at hlt, by linarith, halt⟩,
        fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩, by simp [List.append_assoc]⟩
private lemma foldl_turningPointStep_props {α : Type*} {r : ℝ} (hr : 0 ≤ r) (init : α × ℝ)
    (ps : List (α × ℝ)) :
    let stk := ps.foldl turningPointStep [init]
    (∃ tail, stk = (init :: ps).getLast (List.cons_ne_nil _ _) :: tail) ∧
      stk.reverse.Sublist (init :: ps) ∧ IsAltList (stk.map Prod.snd) ∧
      (∀ q ∈ init :: ps, (∃ s ∈ stk, s.2 ≤ q.2) ∧ (∃ s ∈ stk, q.2 ≤ s.2)) ∧
      playRun r (stk.reverse.map Prod.snd) = playRun r ((init :: ps).map Prod.snd) := by
  induction ps using List.reverseRecOn with
  | nil =>
    refine ⟨⟨[], rfl⟩, List.Sublist.refl [init], trivial, fun q hq ↦ ?_, rfl⟩
    rcases List.mem_singleton.mp hq with rfl; exact ⟨⟨q, by simp, le_rfl⟩, ⟨q, by simp, le_rfl⟩⟩
  | append_singleton ps p ih =>
    rcases ih with ⟨hhead, hsub, halt, hbounds, hplay⟩
    set stk := ps.foldl turningPointStep [init]
    obtain ⟨hs_head, hs_sub, hs_alt, hs_bds, hs_play⟩ := turningPointStep_props hr p halt
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hs1 : (turningPointStep stk p).reverse.Sublist (stk.reverse ++ [p]) := by
      simpa only [List.reverse_cons] using hs_sub.reverse
    refine ⟨by simpa using hs_head,
      by simpa only [List.cons_append] using hs1.trans (hsub.append (List.Sublist.refl [p])),
      hs_alt, fun q hq ↦ ?_, ?_⟩
    · have hq' : q ∈ (init :: ps) ++ [p] := by simpa only [List.cons_append] using hq
      rcases List.mem_append.mp hq' with hq_old | hqp
      · obtain ⟨⟨s₁, hs₁, hle₁⟩, ⟨s₂, hs₂, hle₂⟩⟩ := hbounds q hq_old
        obtain ⟨⟨r₁, hr₁, hrle₁⟩, _⟩ := hs_bds s₁ (List.mem_cons_of_mem p hs₁)
        obtain ⟨_, ⟨r₂, hr₂, hrle₂⟩⟩ := hs_bds s₂ (List.mem_cons_of_mem p hs₂)
        exact ⟨⟨r₁, hr₁, hrle₁.trans hle₁⟩, ⟨r₂, hr₂, hle₂.trans hrle₂⟩⟩
      · rcases List.mem_singleton.mp hqp with rfl; exact hs_bds q (List.mem_cons_self ..)
    · rw [hs_play]; have hcons : stk.reverse ≠ [] := by rcases hhead with ⟨_, hstk⟩; simp [hstk]
      cases hrev : stk.reverse with
      | nil => exact absurd hrev hcons
      | cons z zs =>
        have hplay_eq : playRunAux r (0, -z.2, z.2) (zs.map Prod.snd) =
            playRunAux r (0, -init.2, init.2) (ps.map Prod.snd) := by
          simpa [hrev, playRun_cons] using hplay
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, playRun_cons,
          playRunAux_append, playRunAux_cons, playRunAux_nil, hplay_eq]
private lemma sublist_pairwise {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hs : l₁.Sublist l₂) (hp : l₂.Pairwise R) : l₁.Pairwise R := by
  induction hs with
  | slnil => exact List.Pairwise.nil
  | cons _ _ ih => exact ih (List.pairwise_cons.mp hp).2
  | cons_cons a h ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hp
    exact List.pairwise_cons.mpr ⟨fun b hb ↦ ha b (h.subset hb), ih htail⟩
private def fullProfileList {T : ℕ} (u : Fin T → ℝ) : List (Fin (T + 1) × ℝ) :=
  (0, 0) :: (List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ)
private lemma fullProfileList_eq_ofFn {T : ℕ} (u : Fin T → ℝ) :
    fullProfileList u = List.ofFn fun t : Fin (T + 1) ↦ (t, cumulativeProfile u t) := by
  rw [List.ofFn_succ, cumulativeProfile_zero, List.ofFn_eq_map]; rfl

/-- `turningPoints u` is a sublist of the full tagged trajectory
`[(0, x_0(u)), ..., (T, x_T(u))]`. -/
theorem turningPoints_sublist_ofFn {T : ℕ} (u : Fin T → ℝ) :
    (turningPoints u).Sublist (List.ofFn fun t : Fin (T + 1) ↦ (t, cumulativeProfile u t)) := by
  rw [← fullProfileList_eq_ofFn]; exact (foldl_turningPointStep_props le_rfl (0, 0) _).2.1

/-- `turningPoints u` is always nonempty. -/
theorem turningPoints_nonempty {T : ℕ} (u : Fin T → ℝ) : turningPoints u ≠ [] := by
  obtain ⟨tail, hstk⟩ := (foldl_turningPointStep_props le_rfl (0, 0)
    ((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ))).1
  rw [turningPoints_def, hstk]; simp

/-- The last entry of `turningPoints u` is `(Fin.last T, cumulativeProfile u (Fin.last T))`. -/
theorem turningPoints_getLast {T : ℕ} (u : Fin T → ℝ) :
    (turningPoints u).getLast (turningPoints_nonempty u) =
      (Fin.last T, cumulativeProfile u (Fin.last T)) := by
  obtain ⟨tail, hstk⟩ := (foldl_turningPointStep_props le_rfl (0, 0)
    ((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ))).1
  have hlast_full : (fullProfileList u).getLast (List.cons_ne_nil _ _) =
      (Fin.last T, cumulativeProfile u (Fin.last T)) := by
    have hofFn := fullProfileList_eq_ofFn u
    have hne : (List.ofFn fun t : Fin (T + 1) ↦ (t, cumulativeProfile u t)) ≠ [] := by simp
    calc (fullProfileList u).getLast (List.cons_ne_nil _ _)
      _ = (List.ofFn fun t : Fin (T + 1) ↦ (t, cumulativeProfile u t)).getLast hne := by congr 1
      _ = (Fin.last T, cumulativeProfile u (Fin.last T)) := by
          rw [List.getLast_eq_getElem]
          simp only [List.length_ofFn, add_tsub_cancel_right, List.getElem_ofFn]; rfl
  have hrev : turningPoints u = tail.reverse ++ [(fullProfileList u).getLast
      (List.cons_ne_nil _ _)] := by rw [turningPoints_def, hstk, List.reverse_cons]; rfl
  rw [← hlast_full]; simp [hrev]

/-- Time indices along `turningPoints u` are strictly increasing (`t_0 < t_1 < ... < t_k`). -/
theorem turningPoints_pairwise_lt {T : ℕ} (u : Fin T → ℝ) :
    (turningPoints u).Pairwise (fun a b ↦ a.1 < b.1) := by
  refine sublist_pairwise (turningPoints_sublist_ofFn u) (List.pairwise_iff_getElem.mpr ?_)
  intro i j _ _ hij; simpa only [List.getElem_ofFn, Fin.lt_def] using hij

/-- Every tagged entry `(t, y) ∈ turningPoints u` has `y = cumulativeProfile u t`. -/
theorem snd_eq_cumulativeProfile_of_mem_turningPoints {T : ℕ} {u : Fin T → ℝ}
    {p : Fin (T + 1) × ℝ} (hp : p ∈ turningPoints u) :
    p.2 = cumulativeProfile u p.1 := by
  rcases List.mem_ofFn.mp ((turningPoints_sublist_ofFn u).subset hp) with ⟨_, rfl⟩; rfl

/-- `turningPoints u` contains at most `T + 1` points. -/
theorem turningPoints_length_le {T : ℕ} (u : Fin T → ℝ) : (turningPoints u).length ≤ T + 1 := by
  simpa using (turningPoints_sublist_ofFn u).length_le

/-- Adjacent turning-point values in `turningPoints u` are distinct. -/
theorem turningPoints_adj_ne {T : ℕ} (u : Fin T → ℝ) (i : ℕ)
    (hi : i + 1 < (turningPoints u).length) :
    (turningPoints u)[i].2 ≠ (turningPoints u)[i + 1].2 := by
  have halt_rev : IsAltList ((turningPoints u).map Prod.snd) := by
    rw [turningPoints_def, List.map_reverse, isAltList_reverse]
    exact (foldl_turningPointStep_props le_rfl (0, 0) _).2.2.1
  have h := ((isAltList_iff _).mp halt_rev).1 i (by simpa only [List.length_map] using hi)
  simpa only [List.getElem_map] using h

/-- Consecutive increments along `turningPoints u` strictly alternate in sign. -/
theorem turningPoints_alternating {T : ℕ} (u : Fin T → ℝ) (i : ℕ)
    (hi : i + 2 < (turningPoints u).length) :
    ((turningPoints u)[i + 1].2 - (turningPoints u)[i].2) *
      ((turningPoints u)[i + 2].2 - (turningPoints u)[i + 1].2) < 0 := by
  have halt_rev : IsAltList ((turningPoints u).map Prod.snd) := by
    rw [turningPoints_def, List.map_reverse, isAltList_reverse]
    exact (foldl_turningPointStep_props le_rfl (0, 0) _).2.2.1
  have h := ((isAltList_iff _).mp halt_rev).2 i (by simpa only [List.length_map] using hi)
  simpa only [List.getElem_map] using h

/-- Turning-point extraction preserves the trajectory minimum and maximum. -/
theorem exists_mem_turningPoints_le_ge {T : ℕ} (u : Fin T → ℝ) (t : Fin (T + 1)) :
    (∃ p ∈ turningPoints u, p.2 ≤ cumulativeProfile u t) ∧
      (∃ p ∈ turningPoints u, cumulativeProfile u t ≤ p.2) := by
  have hb := (foldl_turningPointStep_props le_rfl (0, 0)
    ((List.finRange T).map fun τ ↦ (τ.succ, cumulativeProfile u τ.succ))).2.2.2.1
  have hmem : (t, cumulativeProfile u t) ∈ fullProfileList u := by
    rw [fullProfileList_eq_ofFn]; exact List.mem_ofFn.mpr ⟨t, rfl⟩
  obtain ⟨⟨s₁, hs₁, hle₁⟩, ⟨s₂, hs₂, hle₂⟩⟩ := hb (t, cumulativeProfile u t) hmem
  exact ⟨⟨s₁, List.mem_reverse.mpr hs₁, hle₁⟩, ⟨s₂, List.mem_reverse.mpr hs₂, hle₂⟩⟩

/-- Turning-point extraction leaves `playRun r` unchanged for every `0 ≤ r`. -/
theorem playRun_turningPoints {T : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : Fin T → ℝ) :
    playRun r ((turningPoints u).map Prod.snd) = playRun r (List.ofFn (cumulativeProfile u)) := by
  have hp := (foldl_turningPointStep_props hr (0, 0)
    ((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ))).2.2.2.2
  have hmap : (fullProfileList u).map Prod.snd = List.ofFn (cumulativeProfile u) := by
    rw [fullProfileList_eq_ofFn, List.map_ofFn]; rfl
  rw [turningPoints_def, hp]; exact congrArg (playRun r) hmap

/-- Turning-point extraction leaves `playVariation r` unchanged for every `0 ≤ r`. -/
theorem playVariation_turningPoints {T : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : Fin T → ℝ) :
    playVariation r ((turningPoints u).map Prod.snd) =
      playVariation r (List.ofFn (cumulativeProfile u)) := by
  rw [playVariation_def, playRun_turningPoints hr, playVariation_def]

/-! ### Four-point stack invariants, half-cycle depths, and play-variation bridge -/

private lemma isIrreducibleAlternating_reverse (qs : List ℝ) :
    IsIrreducibleAlternating qs.reverse ↔ IsIrreducibleAlternating qs := by
  suffices ∀ l : List ℝ, IsIrreducibleAlternating l → IsIrreducibleAlternating l.reverse from
    ⟨fun h ↦ by simpa using this qs.reverse h, this qs⟩
  intro l hl
  obtain ⟨h1, h2⟩ := (isAltList_iff l.reverse).mp ((isAltList_reverse l).mpr
    ((isAltList_iff l).mpr ⟨hl.1, hl.2.1⟩))
  rw [isIrreducibleAlternating_def] at hl ⊢
  refine ⟨h1, h2, fun i hi ↦ ?_⟩
  simp only [List.length_reverse] at hi; simp only [List.getElem_reverse]
  have h3 := hl.2.2 (l.length - 4 - i) (by omega)
  have h0 : l[l.length - 1 - i] = l[l.length - 4 - i + 3] := by congr 1; omega
  have h1' : l[l.length - 1 - (i + 1)] = l[l.length - 4 - i + 2] := by congr 1; omega
  have h2' : l[l.length - 1 - (i + 2)] = l[l.length - 4 - i + 1] := by congr 1; omega
  have h3' : l[l.length - 1 - (i + 3)] = l[l.length - 4 - i] := by congr 1; omega
  rw [h0, h1', h2', h3', abs_sub_comm (l[l.length - 4 - i + 1]) (l[l.length - 4 - i + 2]),
    abs_sub_comm (l[l.length - 4 - i + 2]) (l[l.length - 4 - i + 3]),
    abs_sub_comm (l[l.length - 4 - i]) (l[l.length - 4 - i + 1])]
  exact fun ⟨ha, hb⟩ ↦ h3 ⟨hb, ha⟩
private lemma fourPoint_order {p₀ p₁ p₂ p₃ : ℝ}
    (h012 : (p₁ - p₀) * (p₂ - p₁) < 0) (h123 : (p₂ - p₁) * (p₃ - p₂) < 0)
    (h10 : |p₂ - p₁| ≤ |p₁ - p₀|) (h32 : |p₂ - p₁| ≤ |p₃ - p₂|) :
    (p₀ ≤ p₂ ∧ p₂ < p₁ ∧ p₁ ≤ p₃) ∨ (p₃ ≤ p₁ ∧ p₁ < p₂ ∧ p₂ ≤ p₀) := by
  have hne : p₁ ≠ p₂ := by intro heq; rw [heq] at h012; simp at h012
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha : p₁ < p₀ := by nlinarith
    have hb : p₃ < p₂ := by nlinarith
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at h10 h32
    exact Or.inr ⟨by linarith, hlt, by linarith⟩
  · have ha : p₀ < p₁ := by nlinarith
    have hb : p₂ < p₃ := by nlinarith
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at h10 h32
    exact Or.inl ⟨by linarith, hgt, by linarith⟩
private lemma isAltList_of_append_left {xs ys : List ℝ} (h : IsAltList (xs ++ ys)) :
    IsAltList xs := by
  rw [isAltList_iff] at h ⊢
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 := h.1 i (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at h1
  · have h2 := h.2 i (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left hi] at h2
private lemma isAltList_fourPoint_delete :
    ∀ (pre : List ℝ) {p₀ p₁ p₂ p₃ : ℝ} {post : List ℝ},
      |p₂ - p₁| ≤ |p₁ - p₀| → |p₂ - p₁| ≤ |p₃ - p₂| →
      IsAltList (pre ++ p₀ :: p₁ :: p₂ :: p₃ :: post) →
      IsAltList (pre ++ p₀ :: p₃ :: post)
  | [], p₀, p₁, p₂, p₃, post, h10, h32, h => by
    have hord := fourPoint_order h.2.1 h.2.2.2.1 h10 h32
    rcases post with _ | ⟨q, tail⟩
    · change p₀ ≠ p₃; rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
    · have ht := h.2.2.2.2
      refine ⟨by rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith, ?_, ht.2.2⟩
      have hmul := ht.2.1; rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith
  | [a], p₀, p₁, p₂, p₃, post, h10, h32, h => by
    have hsub := isAltList_fourPoint_delete [] h10 h32 h.2.2
    have hord := fourPoint_order h.2.2.2.1 h.2.2.2.2.2.1 h10 h32
    refine ⟨h.1, ?_, hsub⟩
    have hmul := h.2.1; rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith
  | a :: b :: pre, p₀, p₁, p₂, p₃, post, h10, h32, h => by
    have h' : a ≠ b ∧ (b - a) * ((pre ++ p₀ :: p₁ :: p₂ :: p₃ :: post).head (by
        cases pre <;> simp) - b) < 0 ∧
        IsAltList (b :: (pre ++ p₀ :: p₁ :: p₂ :: p₃ :: post)) := by
      cases pre with
      | nil => exact h
      | cons _ _ => exact h
    have ih := isAltList_fourPoint_delete (b :: pre) h10 h32 h'.2.2
    cases pre with
    | nil => exact ⟨h'.1, h'.2.1, ih⟩
    | cons _ _ => exact ⟨h'.1, h'.2.1, ih⟩
private lemma fourPointReduce_forward_step {α : Type*} [Preorder α] (f : α → ℝ) (top : α × ℝ)
    (post : List (α × ℝ)) :
    ∀ stk : List (α × ℝ), IsIrreducibleAlternating (stk.map Prod.snd) →
      IsAltList (((top :: stk).reverse ++ post).map Prod.snd) →
      ((top :: stk).reverse ++ post).Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ q ∈ (top :: stk).reverse ++ post, q.2 = f q.1) →
      let res := fourPointReduce top stk
      res.2 ≠ [] ∧ (res.2.reverse ++ post).Sublist ((top :: stk).reverse ++ post) ∧
        res.2.length + 2 * res.1.length = (top :: stk).length ∧
        IsIrreducibleAlternating (res.2.map Prod.snd) ∧
        IsAltList ((res.2.reverse ++ post).map Prod.snd) ∧
        (∀ c ∈ res.1, c.1 < c.2 ∧ f c.1 ≠ f c.2) ∧
        (∀ q ∈ (top :: stk).reverse ++ post, (∃ s ∈ res.2.reverse ++ post, s.2 ≤ q.2) ∧
          (∃ s ∈ res.2.reverse ++ post, q.2 ≤ s.2)) ∧
        (∀ {r : ℝ}, 0 ≤ r → playRun r (((top :: stk).reverse ++ post).map Prod.snd) =
          playShift ((res.1.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum)
            (playRun r ((res.2.reverse ++ post).map Prod.snd)))
  | [], _, halt, _, _ =>
    ⟨List.cons_ne_nil _ _, List.Sublist.refl _, rfl, isIrreducibleAlternating_singleton _, halt,
      by simp [fourPointReduce], fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩,
      fun _ ↦ by simp [fourPointReduce]⟩
  | [p₂], _, halt, _, _ => by
    have htop : IsAltList ([top, p₂].map Prod.snd) := by
      rw [← isAltList_reverse, ← List.map_reverse]
      exact isAltList_of_append_left (by simpa [List.map_append] using halt)
    exact ⟨List.cons_ne_nil _ _, List.Sublist.refl _, rfl,
      (isIrreducibleAlternating_pair_iff _ _).mpr htop, halt, by simp [fourPointReduce],
      fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩, fun _ ↦ by simp [fourPointReduce]⟩
  | [p₂, p₁], _, halt, _, _ => by
    have htop : IsAltList ([top, p₂, p₁].map Prod.snd) := by
      rw [← isAltList_reverse, ← List.map_reverse]
      exact isAltList_of_append_left (by simpa [List.map_append] using halt)
    exact ⟨List.cons_ne_nil _ _, List.Sublist.refl _, rfl,
      (isIrreducibleAlternating_triple_iff _ _ _).mpr htop.2.1, halt, by simp [fourPointReduce],
      fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩, fun _ ↦ by simp [fourPointReduce]⟩
  | p₂ :: p₁ :: p₀ :: rest, hirr, halt, hpw, hprof => by
    have htop : IsAltList ((top :: p₂ :: p₁ :: p₀ :: rest).map Prod.snd) := by
      rw [← isAltList_reverse, ← List.map_reverse]
      exact isAltList_of_append_left (by simpa [List.map_append] using halt)
    by_cases hcond : |p₂.2 - p₁.2| ≤ |p₁.2 - p₀.2| ∧ |p₂.2 - p₁.2| ≤ |top.2 - p₂.2|
    · simp only [fourPointReduce, hcond.1, hcond.2, and_self, ↓reduceIte]
      have h123 : (p₂.2 - p₁.2) * (top.2 - p₂.2) < 0 := by have h := htop.2.1; linarith
      have h012 : (p₁.2 - p₀.2) * (p₂.2 - p₁.2) < 0 := by have h := htop.2.2.2.1; linarith
      have hord := fourPoint_order h012 h123 hcond.1 hcond.2
      have halt' : IsAltList (((top :: p₀ :: rest).reverse ++ post).map Prod.snd) := by
        simpa [List.append_assoc] using isAltList_fourPoint_delete
          (rest.reverse.map Prod.snd) hcond.1 hcond.2 (by simpa [List.append_assoc] using halt)
      have hsub_step : ((top :: p₀ :: rest).reverse ++ post).Sublist
          ((top :: p₂ :: p₁ :: p₀ :: rest).reverse ++ post) := by
        simp only [List.reverse_cons, List.append_assoc]
        exact (List.Sublist.refl rest.reverse).append (List.Sublist.cons_cons p₀
          (List.Sublist.cons p₁ (List.Sublist.cons p₂ (List.Sublist.refl _))))
      obtain ⟨hne, hsub, hlen, hirr_res, halt_res, hcs, hbounds, hplay⟩ :=
        fourPointReduce_forward_step f top post (p₀ :: rest) (by simpa using hirr.drop 2) halt'
          (sublist_pairwise hsub_step hpw) (fun q hq ↦ hprof q (hsub_step.subset hq))
      have hp12_lt : p₁.1 < p₂.1 := by
        have hsub12 : [p₁, p₂].Sublist ((top :: p₂ :: p₁ :: p₀ :: rest).reverse ++ post) := by
          simp only [List.reverse_cons, List.append_assoc]
          exact (List.nil_sublist rest.reverse).append (List.Sublist.cons p₀
            (List.Sublist.cons_cons p₁ (List.Sublist.cons_cons p₂ (List.nil_sublist _))))
        exact (List.pairwise_cons.mp (sublist_pairwise hsub12 hpw)).1 p₂ (List.mem_cons_self ..)
      have hp12_ne : f p₁.1 ≠ f p₂.1 := by
        rw [← hprof p₁ (by simp), ← hprof p₂ (by simp)]
        rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
      refine ⟨hne, hsub.trans hsub_step, by simp at hlen ⊢; omega, hirr_res, halt_res,
        fun c hc ↦ ?_, fun q hq ↦ ?_, fun hr ↦ ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hp12_lt, hp12_ne⟩
        · exact hcs c hc'
      · have hq_red : (∃ u ∈ (top :: p₀ :: rest).reverse ++ post, u.2 ≤ q.2) ∧
            (∃ u ∈ (top :: p₀ :: rest).reverse ++ post, q.2 ≤ u.2) := by
          have hp0_mem : p₀ ∈ (top :: p₀ :: rest).reverse ++ post := by simp
          have htop_mem : top ∈ (top :: p₀ :: rest).reverse ++ post := by simp
          have hq' : q ∈ rest.reverse ∨ q = p₀ ∨ q = p₁ ∨ q = p₂ ∨ q = top ∨ q ∈ post := by
            simpa [or_assoc] using hq
          rcases hq' with hq_r | hq0 | hq1 | hq2 | hq_t | hq_p
          · exact ⟨⟨q, by simp [hq_r], le_rfl⟩, ⟨q, by simp [hq_r], le_rfl⟩⟩
          · exact ⟨⟨p₀, hp0_mem, by rw [hq0]⟩, ⟨p₀, hp0_mem, by rw [hq0]⟩⟩
          · rw [hq1]; rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact ⟨⟨p₀, hp0_mem, h1.trans h2.le⟩, ⟨top, htop_mem, h3⟩⟩
            · exact ⟨⟨top, htop_mem, h1⟩, ⟨p₀, hp0_mem, h2.le.trans h3⟩⟩
          · rw [hq2]; rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact ⟨⟨p₀, hp0_mem, h1⟩, ⟨top, htop_mem, h2.le.trans h3⟩⟩
            · exact ⟨⟨top, htop_mem, h1.trans h2.le⟩, ⟨p₀, hp0_mem, h3⟩⟩
          · exact ⟨⟨top, htop_mem, by rw [hq_t]⟩, ⟨top, htop_mem, by rw [hq_t]⟩⟩
          · exact ⟨⟨q, by simp [hq_p], le_rfl⟩, ⟨q, by simp [hq_p], le_rfl⟩⟩
        obtain ⟨⟨u₁, hu₁, hle₁⟩, ⟨u₂, hu₂, hle₂⟩⟩ := hq_red
        obtain ⟨⟨s₁, hs₁, hsle₁⟩, _⟩ := hbounds u₁ hu₁
        obtain ⟨_, ⟨s₂, hs₂, hsle₂⟩⟩ := hbounds u₂ hu₂
        exact ⟨⟨s₁, hs₁, hsle₁.trans hle₁⟩, ⟨s₂, hs₂, hle₂.trans hsle₂⟩⟩
      · have hfp := playRun_fourPoint hr h012 h123 hcond.1 hcond.2
          (rest.reverse.map Prod.snd) (post.map Prod.snd)
        have hlhs : ((top :: p₂ :: p₁ :: p₀ :: rest).reverse ++ post).map Prod.snd =
            rest.reverse.map Prod.snd ++ [p₀.2, p₁.2, p₂.2, top.2] ++ post.map Prod.snd := by
          simp [List.append_assoc]
        have hrhs : ((top :: p₀ :: rest).reverse ++ post).map Prod.snd =
            rest.reverse.map Prod.snd ++ [p₀.2, top.2] ++ post.map Prod.snd := by
          simp [List.append_assoc]
        rw [hlhs, hfp, ← hrhs, hplay hr, playShift_playShift, List.map_cons, List.sum_cons,
          ← hprof p₁ (by simp), ← hprof p₂ (by simp), add_comm]
    · have hite : (if |p₂.2 - p₁.2| ≤ |p₁.2 - p₀.2| ∧ |p₂.2 - p₁.2| ≤ |top.2 - p₂.2| then
          let res := fourPointReduce top (p₀ :: rest); ((p₁.1, p₂.1) :: res.1, res.2)
        else ([], top :: p₂ :: p₁ :: p₀ :: rest)) = ([], top :: p₂ :: p₁ :: p₀ :: rest) := by
        simp [hcond]
      dsimp only [fourPointReduce]; rw [hite]
      refine ⟨List.cons_ne_nil _ _, List.Sublist.refl _, rfl, ?_, halt, by simp,
        fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩, fun _ ↦ by simp⟩
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        isIrreducibleAlternating_cons₄_iff]
      refine ⟨htop.2.1, ?_, hirr⟩
      rw [abs_sub_comm p₁.2 p₂.2, abs_sub_comm p₂.2 top.2, abs_sub_comm p₀.2 p₁.2]
      exact fun ⟨ha, hb⟩ ↦ hcond ⟨hb, ha⟩
private lemma fourPointScan_props {α : Type*} [Preorder α] (f : α → ℝ) (tps : List (α × ℝ))
    (hne : tps ≠ []) (halt : IsAltList (tps.map Prod.snd))
    (hpw : tps.Pairwise (fun a b ↦ a.1 < b.1)) (hprof : ∀ q ∈ tps, q.2 = f q.1) :
    let scan := fourPointScan tps
    scan.2 ≠ [] ∧ scan.2.Sublist tps ∧ scan.2.length + 2 * scan.1.length = tps.length ∧
      IsIrreducibleAlternating (scan.2.map Prod.snd) ∧
      (∀ c ∈ scan.1, c.1 < c.2 ∧ f c.1 ≠ f c.2) ∧
      (∀ q ∈ tps, (∃ s ∈ scan.2, s.2 ≤ q.2) ∧ (∃ s ∈ scan.2, q.2 ≤ s.2)) ∧
      (∀ {r : ℝ}, 0 ≤ r → playRun r (tps.map Prod.snd) =
        playShift ((scan.1.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum)
          (playRun r (scan.2.map Prod.snd))) := by
  suffices ∀ (rem : List (α × ℝ)) (cs : List (α × α)) (stk : List (α × ℝ)),
      (stk.reverse ++ rem).Sublist tps → stk.length + 2 * cs.length + rem.length = tps.length →
      IsIrreducibleAlternating (stk.map Prod.snd) → IsAltList ((stk.reverse ++ rem).map Prod.snd) →
      (stk.reverse ++ rem).Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ c ∈ cs, c.1 < c.2 ∧ f c.1 ≠ f c.2) →
      (∀ q ∈ tps, (∃ s ∈ stk.reverse ++ rem, s.2 ≤ q.2) ∧
        (∃ s ∈ stk.reverse ++ rem, q.2 ≤ s.2)) →
      (∀ {r : ℝ}, 0 ≤ r → playRun r (tps.map Prod.snd) =
        playShift ((cs.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum)
          (playRun r ((stk.reverse ++ rem).map Prod.snd))) →
      (stk = [] → rem ≠ []) →
      let res := rem.foldl
        (fun acc p ↦ let step := fourPointReduce p acc.2; (acc.1 ++ step.1, step.2)) (cs, stk)
      res.2 ≠ [] ∧ res.2.reverse.Sublist tps ∧ res.2.length + 2 * res.1.length = tps.length ∧
        IsIrreducibleAlternating (res.2.map Prod.snd) ∧ (∀ c ∈ res.1, c.1 < c.2 ∧ f c.1 ≠ f c.2) ∧
        (∀ q ∈ tps, (∃ s ∈ res.2.reverse, s.2 ≤ q.2) ∧ (∃ s ∈ res.2.reverse, q.2 ≤ s.2)) ∧
        (∀ {r : ℝ}, 0 ≤ r → playRun r (tps.map Prod.snd) =
          playShift ((res.1.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum)
            (playRun r (res.2.reverse.map Prod.snd))) by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := this tps [] [] (List.Sublist.refl _) (by simp)
      (by rw [List.map_nil]; exact isIrreducibleAlternating_nil) halt hpw (by simp)
      (fun q hq ↦ ⟨⟨q, hq, le_rfl⟩, ⟨q, hq, le_rfl⟩⟩) (fun _ ↦ by simp) (fun _ ↦ hne)
    refine ⟨by simp [fourPointScan, h1], h2, by simpa [fourPointScan] using h3, ?_, h5, h6, ?_⟩
    · simpa only [fourPointScan, List.map_reverse, isIrreducibleAlternating_reverse] using h4
    · intro r hr; simpa only [fourPointScan, List.map_reverse] using h7 hr
  intro rem; induction rem with
  | nil =>
    intro cs stk hsub hlen hirr _ _ hcs hbounds hplay hne'
    have hstk : stk ≠ [] := fun h ↦ hne' h rfl
    refine ⟨hstk, ?_, hlen, hirr, hcs, fun q hq ↦ ?_, fun hr ↦ ?_⟩
    · simpa using hsub
    · simpa using hbounds q hq
    · simpa using hplay hr
  | cons p rest ih =>
    intro cs stk hsub hlen hirr halt' hpw' hcs hbounds hplay _
    have halt_step : IsAltList (((p :: stk).reverse ++ rest).map Prod.snd) := by
      simpa [List.append_assoc] using halt'
    have hpw_step : ((p :: stk).reverse ++ rest).Pairwise (fun a b ↦ a.1 < b.1) := by
      simpa [List.append_assoc] using hpw'
    have hprof_step : ∀ q ∈ (p :: stk).reverse ++ rest, q.2 = f q.1 := fun q hq ↦
      hprof q (hsub.subset (by simpa [List.append_assoc] using hq))
    obtain ⟨hne1, hsub1, hlen1, hirr1, halt1, hcs1, hbounds1, hplay1⟩ :=
      fourPointReduce_forward_step f p rest stk hirr halt_step hpw_step hprof_step
    set step := fourPointReduce p stk
    refine ih (cs ++ step.1) step.2 (hsub1.trans (by simpa [List.append_assoc] using hsub))
      (by simp only [List.length_append, List.length_cons] at hlen1 hlen ⊢; omega)
      hirr1 halt1 (sublist_pairwise hsub1 hpw_step) (fun c hc ↦ ?_) (fun q hq ↦ ?_)
      (fun {r} hr ↦ ?_) (fun h ↦ absurd h hne1)
    · rcases List.mem_append.mp hc with hc0 | hc1
      · exact hcs c hc0
      · exact hcs1 c hc1
    · obtain ⟨⟨s₁, hs₁, hle₁⟩, ⟨s₂, hs₂, hle₂⟩⟩ := hbounds q hq
      obtain ⟨⟨r₁, hr₁, hrle₁⟩, _⟩ := hbounds1 s₁ (by simpa [List.append_assoc] using hs₁)
      obtain ⟨_, ⟨r₂, hr₂, hrle₂⟩⟩ := hbounds1 s₂ (by simpa [List.append_assoc] using hs₂)
      exact ⟨⟨r₁, hr₁, hrle₁.trans hle₁⟩, ⟨r₂, hr₂, hle₂.trans hrle₂⟩⟩
    · have hsame : ((p :: stk).reverse ++ rest).map Prod.snd =
          (stk.reverse ++ p :: rest).map Prod.snd := by simp [List.append_assoc]
      have hsum_add : ((cs ++ step.1).map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum =
          (cs.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum +
          (step.1.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum := by
        rw [List.map_append, List.sum_append]
      rw [hplay hr, ← hsame, hplay1 hr, playShift_playShift, hsum_add, add_comm]
private lemma fourPointScan_turningPoints_props {T : ℕ} (u : Fin T → ℝ) :
    residueStack u ≠ [] ∧ (residueStack u).Sublist (turningPoints u) ∧
      (residueStack u).length + 2 * (fullCyclePairs u).length = (turningPoints u).length ∧
      IsIrreducibleAlternating ((residueStack u).map Prod.snd) ∧
      (∀ c ∈ fullCyclePairs u, c.1 < c.2 ∧ cumulativeProfile u c.1 ≠ cumulativeProfile u c.2) ∧
      (∀ q ∈ turningPoints u,
        (∃ s ∈ residueStack u, s.2 ≤ q.2) ∧ (∃ s ∈ residueStack u, q.2 ≤ s.2)) ∧
      (∀ {r : ℝ}, 0 ≤ r →
        playRun r ((turningPoints u).map Prod.snd) =
          playShift (((fullCyclePairs u).map fun c ↦
            2 * max 0 (|cumulativeProfile u c.2 - cumulativeProfile u c.1| - r)).sum)
            (playRun r ((residueStack u).map Prod.snd))) := by
  have halt : IsAltList ((turningPoints u).map Prod.snd) := by
    rw [isAltList_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simpa only [List.getElem_map] using
        turningPoints_adj_ne u i (by simpa only [List.length_map] using hi)
    · simpa only [List.getElem_map] using
        turningPoints_alternating u i (by simpa only [List.length_map] using hi)
  exact fourPointScan_props (cumulativeProfile u) (turningPoints u) (turningPoints_nonempty u)
    halt (turningPoints_pairwise_lt u) (fun _ hq ↦ snd_eq_cumulativeProfile_of_mem_turningPoints hq)

/-- `residueStack u` is always nonempty. -/
theorem residueStack_nonempty {T : ℕ} (u : Fin T → ℝ) : residueStack u ≠ [] :=
  (fourPointScan_turningPoints_props u).1

/-- `residueStack u` is a sublist of `turningPoints u`. -/
theorem residueStack_sublist_turningPoints {T : ℕ} (u : Fin T → ℝ) :
    (residueStack u).Sublist (turningPoints u) := (fourPointScan_turningPoints_props u).2.1

/-- Time indices along `residueStack u` are strictly increasing. -/
theorem residueStack_pairwise_lt {T : ℕ} (u : Fin T → ℝ) :
    (residueStack u).Pairwise (fun a b ↦ a.1 < b.1) :=
  sublist_pairwise (residueStack_sublist_turningPoints u) (turningPoints_pairwise_lt u)

/-- Every tagged entry `(ρ, q) ∈ residueStack u` satisfies `q = cumulativeProfile u ρ`. -/
theorem snd_eq_cumulativeProfile_of_mem_residueStack {T : ℕ} {u : Fin T → ℝ}
    {p : Fin (T + 1) × ℝ} (hp : p ∈ residueStack u) : p.2 = cumulativeProfile u p.1 :=
  snd_eq_cumulativeProfile_of_mem_turningPoints ((residueStack_sublist_turningPoints u).subset hp)

/-- The residue values `(residueStack u).map Prod.snd` form an irreducible alternating sequence. -/
theorem isIrreducibleAlternating_residueStack {T : ℕ} (u : Fin T → ℝ) :
    IsIrreducibleAlternating ((residueStack u).map Prod.snd) :=
  (fourPointScan_turningPoints_props u).2.2.2.1

/-- Four-point extraction preserves the trajectory minimum and maximum on `residueStack u`. -/
theorem exists_mem_residueStack_le_ge {T : ℕ} (u : Fin T → ℝ) (t : Fin (T + 1)) :
    (∃ p ∈ residueStack u, p.2 ≤ cumulativeProfile u t) ∧
      (∃ p ∈ residueStack u, cumulativeProfile u t ≤ p.2) := by
  obtain ⟨⟨p₁, hp₁, hle₁⟩, ⟨p₂, hp₂, hle₂⟩⟩ := exists_mem_turningPoints_le_ge u t
  have hb := (fourPointScan_turningPoints_props u).2.2.2.2.2.1
  obtain ⟨⟨r₁, hr₁, hrle₁⟩, _⟩ := hb p₁ hp₁; obtain ⟨_, ⟨r₂, hr₂, hrle₂⟩⟩ := hb p₂ hp₂
  exact ⟨⟨r₁, hr₁, hrle₁.trans hle₁⟩, ⟨r₂, hr₂, hle₂.trans hrle₂⟩⟩
private lemma adjacentPairs_length {α : Type*} :
    ∀ l : List (α × ℝ), l ≠ [] → (adjacentPairs l).length + 1 = l.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: rest, _ => by
    have ih := adjacentPairs_length (b :: rest) (List.cons_ne_nil _ _)
    simp only [adjacentPairs_cons_cons, List.length_cons] at ih ⊢; omega
private lemma flatMap_dup_length {α : Type*} :
    ∀ l : List α, (l.flatMap fun p ↦ [p, p]).length = 2 * l.length
  | [] => rfl
  | _ :: rest => by simp [flatMap_dup_length rest]; omega

/-- Exact half-cycle accounting: `(cyclePairs u).length + 1 = (turningPoints u).length`. -/
theorem cyclePairs_length_add_one {T : ℕ} (u : Fin T → ℝ) :
    (cyclePairs u).length + 1 = (turningPoints u).length := by
  have hlen := (fourPointScan_turningPoints_props u).2.2.1
  have hadj := adjacentPairs_length (residueStack u) (residueStack_nonempty u)
  rw [cyclePairs_def, List.length_append, flatMap_dup_length]; omega

/-- The number of extracted half-cycles `(cyclePairs u).length` never exceeds `T`. -/
theorem cyclePairs_length_le {T : ℕ} (u : Fin T → ℝ) : (cyclePairs u).length ≤ T := by
  have h1 := cyclePairs_length_add_one u; have h2 := turningPoints_length_le u; omega
private lemma mem_adjacentPairs_props {α : Type*} [Preorder α] {f : α → ℝ} :
    ∀ l : List (α × ℝ), l.Pairwise (fun a b ↦ a.1 < b.1) →
      IsIrreducibleAlternating (l.map Prod.snd) → (∀ q ∈ l, q.2 = f q.1) →
      ∀ c ∈ adjacentPairs l, c.1 < c.2 ∧ f c.1 ≠ f c.2
  | [], _, _, _, _, hc => by simp at hc
  | [_], _, _, _, _, hc => by simp at hc
  | a :: b :: rest, hpw, hirr, hprof, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine ⟨(List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..), ?_⟩
      rw [← hprof a (by simp), ← hprof b (by simp)]; exact hirr.1 0 (by simp)
    · exact mem_adjacentPairs_props (b :: rest) (List.pairwise_cons.mp hpw).2 hirr.tail
        (fun q hq ↦ hprof q (List.mem_cons_of_mem a hq)) c hc'

/-- Every pair `(a, b) ∈ cyclePairs u` satisfies `a < b` and `x_a(u) ≠ x_b(u)`. -/
theorem cyclePairs_lt_and_ne {T : ℕ} {u : Fin T → ℝ} {p : Fin (T + 1) × Fin (T + 1)}
    (hp : p ∈ cyclePairs u) : p.1 < p.2 ∧ cumulativeProfile u p.1 ≠ cumulativeProfile u p.2 := by
  rw [cyclePairs_def] at hp
  rcases List.mem_append.mp hp with hfull | hres
  · rcases List.mem_flatMap.mp hfull with ⟨c, hc, hmem⟩
    have hpeq : p = c := by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rfl
      · exact List.mem_singleton.mp hmem'
    subst hpeq; exact (fourPointScan_turningPoints_props u).2.2.2.2.1 p hc
  · exact mem_adjacentPairs_props (residueStack u) (residueStack_pairwise_lt u)
      (isIrreducibleAlternating_residueStack u)
      (fun _ hq ↦ snd_eq_cumulativeProfile_of_mem_residueStack hq) p hres
private lemma sum_intervalRow_mul {T : ℕ} (u : Fin T → ℝ) {a b : Fin (T + 1)} (hab : a.1 ≤ b.1) :
    (∑ τ : Fin T, intervalRow u a b τ * u τ) = |cumulativeProfile u b - cumulativeProfile u a| := by
  calc (∑ τ : Fin T, intervalRow u a b τ * u τ)
    _ = ∑ τ : Fin T with a.1 ≤ τ.1 ∧ τ.1 < b.1,
          realSign (cumulativeProfile u b - cumulativeProfile u a) * u τ := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun τ _ ↦ by simp [intervalRow_apply]
    _ = realSign (cumulativeProfile u b - cumulativeProfile u a) *
          (cumulativeProfile u b - cumulativeProfile u a) := by
        rw [← Finset.mul_sum, cumulativeProfile_sub_eq_sum u hab]
    _ = |cumulativeProfile u b - cumulativeProfile u a| := realSign_mul_self _

/-- For `i < (cyclePairs u).length`, `halfCycleDepths u i = |x_{b_i}(u) - x_{a_i}(u)|`. -/
theorem halfCycleDepths_of_lt {T : ℕ} (u : Fin T → ℝ) {i : Fin T}
    (hi : i.1 < (cyclePairs u).length) :
    halfCycleDepths u i =
      |cumulativeProfile u (cyclePairs u)[i.1].2 - cumulativeProfile u (cyclePairs u)[i.1].1| := by
  have hab : (cyclePairs u)[i.1].1.1 ≤ (cyclePairs u)[i.1].2.1 :=
    (cyclePairs_lt_and_ne (List.getElem_mem hi)).1.le
  rw [halfCycleDepths_def, Matrix.mulVec, dotProduct]
  simp only [rainflowMatrix_apply, List.getElem?_eq_getElem hi]; exact sum_intervalRow_mul u hab

/-- Every active half-cycle depth (`i < (cyclePairs u).length`) is strictly positive. -/
theorem halfCycleDepths_pos_of_lt {T : ℕ} (u : Fin T → ℝ) {i : Fin T}
    (hi : i.1 < (cyclePairs u).length) : 0 < halfCycleDepths u i := by
  rw [halfCycleDepths_of_lt u hi]
  exact abs_pos.mpr (sub_ne_zero.mpr (cyclePairs_lt_and_ne (List.getElem_mem hi)).2.symm)

/-- Zero-padding rows `i ≥ (cyclePairs u).length` have `halfCycleDepths u i = 0`. -/
theorem halfCycleDepths_of_le {T : ℕ} (u : Fin T → ℝ) {i : Fin T}
    (hi : (cyclePairs u).length ≤ i.1) : halfCycleDepths u i = 0 := by
  rw [halfCycleDepths_def, Matrix.mulVec, dotProduct]
  simp [rainflowMatrix_apply, List.getElem?_eq_none hi]

/-- Every coordinate of `halfCycleDepths u` is nonnegative. -/
theorem halfCycleDepths_nonneg {T : ℕ} (u : Fin T → ℝ) (i : Fin T) : 0 ≤ halfCycleDepths u i := by
  rcases lt_or_ge i.1 (cyclePairs u).length with hi | hi
  · exact (halfCycleDepths_pos_of_lt u hi).le
  · rw [halfCycleDepths_of_le u hi]

/-- Upper bound on `halfCycleDepths u` from pairwise cumulative-profile bounds `M ≥ 0`. -/
theorem halfCycleDepths_le_of_sub_le {T : ℕ} (u : Fin T → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a b : Fin (T + 1), cumulativeProfile u a - cumulativeProfile u b ≤ M) (i : Fin T) :
    halfCycleDepths u i ≤ M := by
  rcases lt_or_ge i.1 (cyclePairs u).length with hi | hi
  · rw [halfCycleDepths_of_lt u hi]
    exact abs_le.mpr ⟨by linarith [hM (cyclePairs u)[i.1].1 (cyclePairs u)[i.1].2],
      hM (cyclePairs u)[i.1].2 (cyclePairs u)[i.1].1⟩
  · rw [halfCycleDepths_of_le u hi]; exact hM0
private lemma flatMap_dup_clipped_sum {α : Type*} (f : α → ℝ) (r : ℝ) :
    ∀ l : List (α × α),
      (((l.flatMap fun p ↦ [p, p]).map fun p ↦ max 0 (|f p.2 - f p.1| - r))).sum =
        (l.map fun c ↦ 2 * max 0 (|f c.2 - f c.1| - r)).sum
  | [] => rfl
  | _ :: rest => by simp [flatMap_dup_clipped_sum f r rest]; ring
private lemma adjacentPairs_clipped_sum {α : Type*} {f : α → ℝ} (r : ℝ) :
    ∀ l : List (α × ℝ), (∀ q ∈ l, q.2 = f q.1) →
      ((adjacentPairs l).map fun p ↦ max 0 (|f p.2 - f p.1| - r)).sum =
        adjacentRangesSum r (l.map Prod.snd)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hprof => by
    have ih := adjacentPairs_clipped_sum r (b :: rest)
      (fun q hq ↦ hprof q (List.mem_cons_of_mem a hq))
    simp only [adjacentPairs_cons_cons, List.map_cons, List.sum_cons, adjacentRangesSum_cons_cons,
      ← hprof a (by simp), ← hprof b (by simp)] at ih ⊢; rw [ih]
private lemma playVariation_eq_of_playRun_eq_playShift {r c : ℝ} {xs ys : List ℝ}
    (h : playRun r xs = playShift c (playRun r ys)) :
    playVariation r xs = playVariation r ys + c := by
  rw [playVariation_def, playVariation_def, h, playShift_fst]

/-- Variational play-hysteresis bridge on `cyclePairs u` for every `0 ≤ r`. -/
theorem cyclePairs_clipped_sum_eq_playVariation {T : ℕ} (u : Fin T → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((cyclePairs u).map (fun p ↦
      max 0 (|cumulativeProfile u p.2 - cumulativeProfile u p.1| - r))).sum =
      playVariation r (List.ofFn (cumulativeProfile u)) := by
  have hsplit : ∀ (g : Fin (T + 1) × Fin (T + 1) → ℝ) (l₁ l₂ : List (Fin (T + 1) × Fin (T + 1))),
      ((l₁ ++ l₂).map g).sum = (l₁.map g).sum + (l₂.map g).sum := fun _ _ _ ↦ by
    rw [List.map_append, List.sum_append]
  calc ((cyclePairs u).map (fun p ↦
        max 0 (|cumulativeProfile u p.2 - cumulativeProfile u p.1| - r))).sum
    _ = (((fullCyclePairs u).flatMap fun p ↦ [p, p]).map (fun p ↦
          max 0 (|cumulativeProfile u p.2 - cumulativeProfile u p.1| - r))).sum +
        ((adjacentPairs (residueStack u)).map (fun p ↦
          max 0 (|cumulativeProfile u p.2 - cumulativeProfile u p.1| - r))).sum := by
        rw [cyclePairs_def]; exact hsplit _ _ _
    _ = ((fullCyclePairs u).map fun c ↦
          2 * max 0 (|cumulativeProfile u c.2 - cumulativeProfile u c.1| - r)).sum +
        adjacentRangesSum r ((residueStack u).map Prod.snd) :=
        congrArg₂ (· + ·) (flatMap_dup_clipped_sum (cumulativeProfile u) r (fullCyclePairs u))
          (adjacentPairs_clipped_sum r (residueStack u)
            (fun _ hq ↦ snd_eq_cumulativeProfile_of_mem_residueStack hq))
    _ = playVariation r ((residueStack u).map Prod.snd) +
        ((fullCyclePairs u).map fun c ↦
          2 * max 0 (|cumulativeProfile u c.2 - cumulativeProfile u c.1| - r)).sum :=
        (add_comm _ _).trans (congrArg (· + _)
          (playVariation_of_isIrreducibleAlternating hr
            (isIrreducibleAlternating_residueStack u)).symm)
    _ = playVariation r ((turningPoints u).map Prod.snd) :=
        (playVariation_eq_of_playRun_eq_playShift
          ((fourPointScan_turningPoints_props u).2.2.2.2.2.2 hr)).symm
    _ = playVariation r (List.ofFn (cumulativeProfile u)) := playVariation_turningPoints hr u
private lemma sum_fin_clipped_eq_list_sum {T : ℕ} {β : Type*} (v : Fin T → ℝ) (cs : List β)
    (g : β → ℝ) {r : ℝ} (hr : 0 ≤ r) (hle : cs.length ≤ T)
    (hlt : ∀ (i : Fin T) (hi : i.1 < cs.length), v i = g cs[i.1])
    (hge : ∀ (i : Fin T), cs.length ≤ i.1 → v i = 0) :
    (∑ i : Fin T, max 0 (v i - r)) = (cs.map fun p ↦ max 0 (g p - r)).sum := by
  have hsum_fin : ∀ (h : β → ℝ) (l : List β), (∑ k : Fin l.length, h l[k.1]) = (l.map h).sum := by
    intro h l; induction l with
    | nil => simp
    | cons a rest ih =>
      have hcongr : (∑ k : Fin (rest.length + 1), h (a :: rest)[k.1]) =
          h a + ∑ k : Fin rest.length, h rest[k.1] := by rw [Fin.sum_univ_succ]; simp
      simpa [ih] using hcongr
  have hpad : ∀ i : Fin T, ¬(i.1 < cs.length) → max 0 (v i - r) = 0 := fun i hi ↦ by
    rw [hge i (not_lt.mp hi), max_eq_left (by linarith)]
  calc (∑ i : Fin T, max 0 (v i - r))
    _ = ∑ i : Fin T with i.1 < cs.length, max 0 (v i - r) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i.1 < cs.length <;> simp [hi, hpad i]
    _ = ∑ k : Fin cs.length, max 0 (g cs[k.1] - r) :=
        Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, k.2.trans_le hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun i hi ↦ by dsimp only; rw [hlt i (Finset.mem_filter.mp hi).2])
    _ = (cs.map fun p ↦ max 0 (g p - r)).sum := hsum_fin (fun p ↦ max 0 (g p - r)) cs

/-- Finset-to-list bridge for deadband-clipped half-cycle depths for every `0 ≤ r`. -/
theorem sum_clipped_halfCycleDepths_eq_cyclePairs_sum {T : ℕ} (u : Fin T → ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    (∑ i : Fin T, max 0 (halfCycleDepths u i - r)) =
      ((cyclePairs u).map (fun p ↦
        max 0 (|cumulativeProfile u p.2 - cumulativeProfile u p.1| - r))).sum :=
  sum_fin_clipped_eq_list_sum (halfCycleDepths u) (cyclePairs u)
    (fun p ↦ |cumulativeProfile u p.2 - cumulativeProfile u p.1|) hr (cyclePairs_length_le u)
    (fun _ hi ↦ halfCycleDepths_of_lt u hi) (fun _ hi ↦ halfCycleDepths_of_le u hi)

/-! ### Homogeneity and symmetries -/

private def scaleTag {α : Type*} (c : ℝ) (p : α × ℝ) : α × ℝ := (p.1, c * p.2)
private lemma turningPointStep_scaleTag {α : Type*} {c : ℝ} (hc : c ≠ 0) (stk : List (α × ℝ))
    (p : α × ℝ) :
    turningPointStep (stk.map (scaleTag c)) (scaleTag c p) =
      (turningPointStep stk p).map (scaleTag c) := by
  rcases stk with _ | ⟨q₀, _ | ⟨qprev, rest⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil, turningPointStep, scaleTag, mul_right_inj' hc]
    split_ifs <;> rfl
  · have hiff : 0 ≤ ((scaleTag c q₀).2 - (scaleTag c qprev).2) *
        ((scaleTag c p).2 - (scaleTag c q₀).2) ↔ 0 ≤ (q₀.2 - qprev.2) * (p.2 - q₀.2) := by
      have hmul : ((scaleTag c q₀).2 - (scaleTag c qprev).2) *
          ((scaleTag c p).2 - (scaleTag c q₀).2) =
        c ^ 2 * ((q₀.2 - qprev.2) * (p.2 - q₀.2)) := by simp only [scaleTag]; ring
      rw [hmul, mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hc)]
    simp only [List.map_cons, turningPointStep, hiff]; split_ifs <;> rfl
private lemma foldl_turningPointStep_scaleTag {α : Type*} {c : ℝ} (hc : c ≠ 0) :
    ∀ (ps stk : List (α × ℝ)),
      (ps.map (scaleTag c)).foldl turningPointStep (stk.map (scaleTag c)) =
        (ps.foldl turningPointStep stk).map (scaleTag c)
  | [], _ => rfl
  | p :: rest, stk => by
    simp only [List.map_cons, List.foldl_cons, turningPointStep_scaleTag hc]
    exact foldl_turningPointStep_scaleTag hc rest (turningPointStep stk p)
private lemma fourPointReduce_scaleTag {α : Type*} {c : ℝ} (hc : c ≠ 0) (top : α × ℝ) :
    ∀ stk : List (α × ℝ), fourPointReduce (scaleTag c top) (stk.map (scaleTag c)) =
      let res := fourPointReduce top stk; (res.1, res.2.map (scaleTag c))
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | p₂ :: p₁ :: p₀ :: rest => by
    have hiff :
        (|(scaleTag c p₂).2 - (scaleTag c p₁).2| ≤ |(scaleTag c p₁).2 - (scaleTag c p₀).2| ∧
         |(scaleTag c p₂).2 - (scaleTag c p₁).2| ≤ |(scaleTag c top).2 - (scaleTag c p₂).2|) ↔
        (|p₂.2 - p₁.2| ≤ |p₁.2 - p₀.2| ∧ |p₂.2 - p₁.2| ≤ |top.2 - p₂.2|) := by
      have hs : ∀ x y : α × ℝ, |(scaleTag c x).2 - (scaleTag c y).2| = |c| * |x.2 - y.2| :=
        fun _ _ ↦ by simp only [scaleTag, ← mul_sub, abs_mul]
      rw [hs, hs, hs, mul_le_mul_iff_of_pos_left (abs_pos.mpr hc),
        mul_le_mul_iff_of_pos_left (abs_pos.mpr hc)]
    simp only [List.map_cons, fourPointReduce, hiff]
    by_cases h : |p₂.2 - p₁.2| ≤ |p₁.2 - p₀.2| ∧ |p₂.2 - p₁.2| ≤ |top.2 - p₂.2|
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      have ih := fourPointReduce_scaleTag hc top (p₀ :: rest)
      simp only [List.map_cons] at ih; rw [ih]; rfl
    · simp [h]
private lemma fourPointScan_scaleTag {α : Type*} {c : ℝ} (hc : c ≠ 0) (tps : List (α × ℝ)) :
    fourPointScan (tps.map (scaleTag c)) =
      ((fourPointScan tps).1, (fourPointScan tps).2.map (scaleTag c)) := by
  suffices ∀ (l : List (α × ℝ)) (cs : List (α × α)) (stk : List (α × ℝ)),
      (l.map (scaleTag c)).foldl
        (fun acc p ↦ let step := fourPointReduce p acc.2; (acc.1 ++ step.1, step.2))
        (cs, stk.map (scaleTag c)) =
      let res := l.foldl
        (fun acc p ↦ let step := fourPointReduce p acc.2; (acc.1 ++ step.1, step.2)) (cs, stk)
      (res.1, res.2.map (scaleTag c)) by
    have h := this tps [] []
    simp only [fourPointScan, List.map_nil] at h ⊢; rw [h, List.map_reverse]
  intro l; induction l with
  | nil => intros; rfl
  | cons _ _ ih =>
    intro cs stk
    simp only [List.map_cons, List.foldl_cons, fourPointReduce_scaleTag hc]; exact ih _ _
private lemma adjacentPairs_scaleTag {α : Type*} (c : ℝ) :
    ∀ l : List (α × ℝ), adjacentPairs (l.map (scaleTag c)) = adjacentPairs l
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    have ih := adjacentPairs_scaleTag c (b :: rest)
    simp only [List.map_cons, adjacentPairs_cons_cons] at ih ⊢; rw [ih]; rfl
private lemma turningPoints_smul_ne_zero {T : ℕ} {c : ℝ} (hc : c ≠ 0) (u : Fin T → ℝ) :
    turningPoints (c • u) = (turningPoints u).map (scaleTag c) := by
  have hmap : ((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile (c • u) t.succ)) =
      ((List.finRange T).map fun t ↦ (t.succ, cumulativeProfile u t.succ)).map (scaleTag c) := by
    simp [List.map_map, scaleTag, mul_add]
  have hinit : ([(0, (0 : ℝ))] : List (Fin (T + 1) × ℝ)) = [(0, 0)].map (scaleTag c) := by
    simp [scaleTag]
  rw [turningPoints_def, hmap, hinit, foldl_turningPointStep_scaleTag hc, ← List.map_reverse,
    ← turningPoints_def]

/-- Nonzero scalar multiplication leaves `cyclePairs` invariant. -/
theorem cyclePairs_smul_ne_zero {T : ℕ} {c : ℝ} (hc : c ≠ 0) (u : Fin T → ℝ) :
    cyclePairs (c • u) = cyclePairs u := by
  have hscan := fourPointScan_scaleTag hc (turningPoints u)
  have htp := turningPoints_smul_ne_zero hc u
  have hfull : fullCyclePairs (c • u) = fullCyclePairs u := by
    rw [fullCyclePairs_def, htp, hscan, ← fullCyclePairs_def]
  have hres : residueStack (c • u) = (residueStack u).map (scaleTag c) := by
    rw [residueStack_def, htp, hscan, ← residueStack_def]
  rw [cyclePairs_def, hfull, hres, adjacentPairs_scaleTag, ← cyclePairs_def]

/-- Positive scalar invariance of the Rainflow matrix: `N(c • u) = N(u)` for `0 < c`. -/
theorem rainflowMatrix_smul_pos {T : ℕ} {c : ℝ} (hc : 0 < c) (u : Fin T → ℝ) :
    rainflowMatrix (c • u) = rainflowMatrix u := by
  ext i τ; simp only [rainflowMatrix_apply, cyclePairs_smul_ne_zero hc.ne' u]
  cases (cyclePairs u)[i.1]? with
  | none => rfl
  | some _ => simp only [intervalRow_apply, cumulativeProfile_smul, Pi.smul_apply, smul_eq_mul,
      ← mul_sub, realSign_mul_pos hc]

/-- Nonnegative scalar homogeneity of `halfCycleDepths`: `ν(c • u) = c • ν(u)` for `0 ≤ c`. -/
theorem halfCycleDepths_smul_nonneg {T : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin T → ℝ) :
    halfCycleDepths (c • u) = c • halfCycleDepths u := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · rw [halfCycleDepths_def, rainflowMatrix_smul_pos hpos, Matrix.mulVec_smul,
      ← halfCycleDepths_def]

/-- Negation antisymmetry of the Rainflow matrix: `N(-u) = -N(u)`. -/
@[simp, grind =] theorem rainflowMatrix_neg {T : ℕ} (u : Fin T → ℝ) :
    rainflowMatrix (-u) = -rainflowMatrix u := by
  have hcp : cyclePairs (-u) = cyclePairs u := by
    simpa using cyclePairs_smul_ne_zero (c := (-1 : ℝ)) (by norm_num) u
  ext i τ; simp only [rainflowMatrix_apply, Matrix.neg_apply, hcp]
  cases (cyclePairs u)[i.1]? with
  | none => simp
  | some p =>
    simp only [intervalRow_apply, cumulativeProfile_neg, Pi.neg_apply]
    have hsub : -cumulativeProfile u p.2 - -cumulativeProfile u p.1 =
        -(cumulativeProfile u p.2 - cumulativeProfile u p.1) := by ring
    rw [hsub, realSign_neg]; split_ifs <;> ring

/-- Negation symmetry of half-cycle depths: `ν(-u) = ν(u)`. -/
@[simp, grind =] theorem halfCycleDepths_neg {T : ℕ} (u : Fin T → ℝ) :
    halfCycleDepths (-u) = halfCycleDepths u := by
  rw [halfCycleDepths_def, rainflowMatrix_neg, Matrix.neg_mulVec_neg, ← halfCycleDepths_def]

/-- Full scalar homogeneity of half-cycle depths: `ν(c • u) = |c| • ν(u)` for all `c : ℝ`. -/
theorem halfCycleDepths_smul {T : ℕ} (c : ℝ) (u : Fin T → ℝ) :
    halfCycleDepths (c • u) = |c| • halfCycleDepths u := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc, halfCycleDepths_smul_nonneg hc]
  · have hneg : c • u = -((-c) • u) := by ext t; simp
    rw [hneg, halfCycleDepths_neg, abs_of_neg hc,
      halfCycleDepths_smul_nonneg (neg_nonneg.mpr hc.le)]

/-- Quadratic scalar homogeneity of summed squared half-cycle depths. -/
theorem sum_sq_halfCycleDepths_smul {T : ℕ} (c : ℝ) (u : Fin T → ℝ) :
    (∑ i : Fin T, (halfCycleDepths (c • u) i) ^ 2) =
      c ^ 2 * ∑ i : Fin T, (halfCycleDepths u i) ^ 2 := by
  rw [halfCycleDepths_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs]

/-! ### Peak-range preservation, definiteness, and low-horizon benchmarks -/

private lemma playRunAux_bounds_of_nonneg {r : ℝ} :
    ∀ (l : List ℝ) {s : ℝ × ℝ × ℝ}, 0 ≤ s.1 →
      0 ≤ (playRunAux r s l).1 ∧ s.2.1 ≤ (playRunAux r s l).2.1 ∧
        s.2.2 ≤ (playRunAux r s l).2.2 ∧
        ∀ x ∈ l, -x ≤ (playRunAux r s l).2.1 ∧ x ≤ (playRunAux r s l).2.2
  | [], _, hs => ⟨hs, le_rfl, le_rfl, by simp⟩
  | x :: tail, s, hs => by
    set s' := playStep r s x
    have hv0 : 0 ≤ s'.1 := hs.trans (le_max_left _ _)
    obtain ⟨h0, hta, htb, hmem⟩ := playRunAux_bounds_of_nonneg tail (s := s') hv0
    refine ⟨h0, (le_max_left _ _).trans hta, (le_max_left _ _).trans htb, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | htail
    · exact ⟨((by linarith : -y ≤ s'.1 - y).trans (le_max_right _ _)).trans hta,
        ((by linarith : y ≤ s'.1 + y).trans (le_max_right _ _)).trans htb⟩
    · exact hmem y htail
private lemma sub_le_two_playVariation_add {r : ℝ} (hr : 0 ≤ r) {xs : List ℝ} {x y : ℝ}
    (hx : x ∈ xs) (hy : y ∈ xs) : y - x ≤ 2 * playVariation r xs + r := by
  cases xs with
  | nil => cases hx
  | cons x₀ rest =>
    obtain ⟨_, ha0, hb0, hmem⟩ := playRunAux_bounds_of_nonneg (r := r) rest (s := (0, -x₀, x₀))
      le_rfl
    have hx_b : -x ≤ (playRun r (x₀ :: rest)).2.1 := by
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ha0
      · exact (hmem x hxr).1
    have hy_b : y ≤ (playRun r (x₀ :: rest)).2.2 := by
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hb0
      · exact (hmem y hyr).2
    have hstate := (isPlayState_playRun hr (x₀ :: rest)).2
    rw [← playVariation_def] at hstate; linarith
private lemma profile_range_pos_of_ne_zero {T : ℕ} {u : Fin T → ℝ} (hu : u ≠ 0) :
    0 < Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile u) -
      Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile u) := by
  have hex : ∃ t : Fin T, u t ≠ 0 := by by_contra hall; push Not at hall; exact hu (funext hall)
  rcases hex with ⟨t, ht⟩
  have hdiff := cumulativeProfile_sub_castSucc u t
  have hsup1 := Finset.le_sup' (cumulativeProfile u) (Finset.mem_univ t.succ)
  have hsup2 := Finset.le_sup' (cumulativeProfile u) (Finset.mem_univ t.castSucc)
  have hinf1 := Finset.inf'_le (cumulativeProfile u) (Finset.mem_univ t.succ)
  have hinf2 := Finset.inf'_le (cumulativeProfile u) (Finset.mem_univ t.castSucc)
  rcases lt_or_gt_of_ne ht with _ | _ <;> linarith

/-- Every half-cycle depth is bounded above by `max_t x_t(u) - min_t x_t(u)`. -/
theorem halfCycleDepths_le_sup_sub_inf {T : ℕ} (u : Fin T → ℝ) (i : Fin T) :
    halfCycleDepths u i ≤
      Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile u) -
        Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile u) := by
  refine halfCycleDepths_le_of_sub_le u ?_ (fun a b ↦ ?_) i
  · have h1 := Finset.le_sup' (cumulativeProfile u) (Finset.mem_univ (0 : Fin (T + 1)))
    have h2 := Finset.inf'_le (cumulativeProfile u) (Finset.mem_univ (0 : Fin (T + 1)))
    linarith
  · have h1 := Finset.le_sup' (cumulativeProfile u) (Finset.mem_univ a)
    have h2 := Finset.inf'_le (cumulativeProfile u) (Finset.mem_univ b)
    linarith

/-- Whenever `u ≠ 0`, `residueStack u` has at least two entries. -/
theorem two_le_residueStack_length_of_ne_zero {T : ℕ} {u : Fin T → ℝ} (hu : u ≠ 0) :
    2 ≤ (residueStack u).length := by
  have hpos := profile_range_pos_of_ne_zero hu
  obtain ⟨t_max, _, ht_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cumulativeProfile u)
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cumulativeProfile u)
  obtain ⟨⟨p₁, hp₁, hle₁⟩, _⟩ := exists_mem_residueStack_le_ge u t_min
  obtain ⟨_, ⟨p₂, hp₂, hle₂⟩⟩ := exists_mem_residueStack_le_ge u t_max
  have hne : p₁ ≠ p₂ := by intro heq; subst heq; linarith
  rcases hres : residueStack u with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact absurd hres (residueStack_nonempty u)
  · rw [hres] at hp₁ hp₂
    rcases List.mem_singleton.mp hp₁ with rfl; rcases List.mem_singleton.mp hp₂ with rfl
    exact absurd rfl hne
  · simp

/-- Peak-range preservation: whenever `u ≠ 0`, at least one half-cycle depth equals
`max_t x_t(u) - min_t x_t(u)`. -/
theorem exists_halfCycleDepths_eq_sup_sub_inf {T : ℕ} {u : Fin T → ℝ} (hu : u ≠ 0) :
    ∃ i : Fin T,
      halfCycleDepths u i =
        Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile u) -
          Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile u) := by
  have hpos := profile_range_pos_of_ne_zero hu
  have hT : Nonempty (Fin T) := by
    by_contra h; rw [not_nonempty_iff] at h; exact hu (Subsingleton.elim u 0)
  have huniv : (Finset.univ : Finset (Fin T)).Nonempty := Finset.univ_nonempty
  set M := Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile u) -
    Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile u)
  set r := Finset.univ.sup' huniv (halfCycleDepths u)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' huniv (halfCycleDepths u)
  have hr0 : 0 ≤ r := by
    change 0 ≤ Finset.univ.sup' huniv (halfCycleDepths u); rw [hi₀]
    exact halfCycleDepths_nonneg u i₀
  have hrM : r ≤ M := by
    change Finset.univ.sup' huniv (halfCycleDepths u) ≤ M; rw [hi₀]
    exact halfCycleDepths_le_sup_sub_inf u i₀
  have hsum0 : (∑ i : Fin T, max 0 (halfCycleDepths u i - r)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_left (by
      have hle := Finset.le_sup' (halfCycleDepths u) (Finset.mem_univ i); linarith)
  have hpv0 : playVariation r (List.ofFn (cumulativeProfile u)) = 0 := by
    rw [← cyclePairs_clipped_sum_eq_playVariation u hr0,
      ← sum_clipped_halfCycleDepths_eq_cyclePairs_sum u hr0, hsum0]
  obtain ⟨t_max, _, ht_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cumulativeProfile u)
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cumulativeProfile u)
  have h := sub_le_two_playVariation_add hr0 (xs := List.ofFn (cumulativeProfile u))
    (x := cumulativeProfile u t_min) (y := cumulativeProfile u t_max)
    (List.mem_ofFn.mpr ⟨t_min, rfl⟩) (List.mem_ofFn.mpr ⟨t_max, rfl⟩)
  rw [hpv0] at h; exact ⟨i₀, by linarith⟩

/-- For every positive horizon `T ≥ 1`, `max_i ν_i(u) = max_t x_t(u) - min_t x_t(u)`. -/
theorem sup_halfCycleDepths_eq_sup_sub_inf {T : ℕ} [NeZero T] (u : Fin T → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (halfCycleDepths u) =
      Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile u) -
        Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile u) := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    halfCycleDepths_le_sup_sub_inf u i) ?_
  by_cases hu : u = 0
  · subst hu; simp [Finset.sup'_const]
  · obtain ⟨i, hi⟩ := exists_halfCycleDepths_eq_sup_sub_inf hu
    rw [← hi]; exact Finset.le_sup' (halfCycleDepths u) (Finset.mem_univ i)

/-- Definiteness of `halfCycleDepths`: `ν(u) = 0` if and only if `u = 0`. -/
@[simp, grind =] theorem halfCycleDepths_eq_zero_iff {T : ℕ} (u : Fin T → ℝ) :
    halfCycleDepths u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact halfCycleDepths_zero⟩
  by_contra hu; obtain ⟨i, hi⟩ := exists_halfCycleDepths_eq_sup_sub_inf hu
  have hpos := profile_range_pos_of_ne_zero hu; have hi0 : halfCycleDepths u i = 0 := congrFun h i
  linarith

/-- Definiteness of the Rainflow quadratic kernel: `N(u) *ᵥ u = 0` if and only if `u = 0`. -/
@[simp, grind =] theorem rainflowMatrix_mulVec_eq_zero_iff {T : ℕ} (u : Fin T → ℝ) :
    rainflowMatrix u *ᵥ u = 0 ↔ u = 0 := halfCycleDepths_eq_zero_iff u

/-- Strict positivity of summed squared half-cycle depths for every nonzero dispatch `u ≠ 0`. -/
theorem sum_sq_halfCycleDepths_pos_of_ne_zero {T : ℕ} {u : Fin T → ℝ} (hu : u ≠ 0) :
    0 < ∑ i : Fin T, (halfCycleDepths u i) ^ 2 := by
  have hne : halfCycleDepths u ≠ 0 := mt (halfCycleDepths_eq_zero_iff u).mp hu
  have hex : ∃ i : Fin T, halfCycleDepths u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (halfCycleDepths u j)) (Finset.mem_univ i))
private lemma cumulativeProfile_two (u : Fin 2 → ℝ) :
    cumulativeProfile u 0 = 0 ∧ cumulativeProfile u 1 = u 0 ∧
      cumulativeProfile u 2 = u 0 + u 1 := by
  refine ⟨cumulativeProfile_zero u, by simpa using cumulativeProfile_succ u 0, ?_⟩
  have h1 : cumulativeProfile u 1 = u 0 := by simpa using cumulativeProfile_succ u 0
  simpa [h1] using cumulativeProfile_succ u 1

/-- Two-period oscillating closed form (`0 < u 0`, `u 1 < 0`): `N(u) = diag(1, -1)`. -/
theorem rainflowMatrix_two_pos_neg {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : u 1 < 0) :
    rainflowMatrix u = Matrix.diagonal ![1, -1] := by
  obtain ⟨hx0, hx1, hx2⟩ := cumulativeProfile_two u
  have hnotcol : ¬(0 ≤ u 0 * u 1) := not_le.mpr (mul_neg_of_pos_of_neg hu0 hu1)
  have htp : turningPoints u = [(0, 0), (1, u 0), (2, u 0 + u 1)] := by
    rw [turningPoints_def]; simp [List.finRange, hx1, turningPointStep, hu0.ne', hnotcol]
  have hcp : cyclePairs u = [(0, 1), (1, 2)] := by
    simp [cyclePairs_def, fullCyclePairs_def, residueStack_def, htp, fourPointScan, fourPointReduce]
  ext i τ; fin_cases i <;> fin_cases τ <;>
    simp [rainflowMatrix_apply, hcp, intervalRow_apply, hx0, hx1, hx2, hu0, hu1, Matrix.diagonal]

/-- Two-period oscillating half-cycle depths (`0 < u 0`, `u 1 < 0`): `ν(u) = ![u 0, -u 1]`. -/
theorem halfCycleDepths_two_pos_neg {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : u 1 < 0) :
    halfCycleDepths u = ![u 0, -u 1] := by
  rw [halfCycleDepths_def, rainflowMatrix_two_pos_neg hu0 hu1]
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- Two-period oscillating closed form (`u 0 < 0`, `0 < u 1`): `N(u) = diag(-1, 1)`. -/
theorem rainflowMatrix_two_neg_pos {u : Fin 2 → ℝ} (hu0 : u 0 < 0) (hu1 : 0 < u 1) :
    rainflowMatrix u = Matrix.diagonal ![-1, 1] := by
  have hneg := rainflowMatrix_two_pos_neg (u := -u) (by simp [hu0]) (by simp [hu1])
  rw [rainflowMatrix_neg] at hneg; ext i τ; have hij := congrFun (congrFun hneg i) τ
  fin_cases i <;> fin_cases τ <;> simp [Matrix.diagonal] at hij ⊢ <;> linarith

/-- Two-period oscillating half-cycle depths (`u 0 < 0`, `0 < u 1`): `ν(u) = ![-u 0, u 1]`. -/
theorem halfCycleDepths_two_neg_pos {u : Fin 2 → ℝ} (hu0 : u 0 < 0) (hu1 : 0 < u 1) :
    halfCycleDepths u = ![-u 0, u 1] := by
  rw [← halfCycleDepths_neg, halfCycleDepths_two_pos_neg (by simp [hu0]) (by simp [hu1])]
  ext i; fin_cases i <;> simp

/-- Monotone negative two-period Rainflow matrix (`u 0 < 0`, `u 1 ≤ 0`). -/
theorem rainflowMatrix_two_neg_neg {u : Fin 2 → ℝ} (hu0 : u 0 < 0) (hu1 : u 1 ≤ 0) :
    rainflowMatrix u 0 0 = -1 ∧ rainflowMatrix u 0 1 = -1 ∧
      rainflowMatrix u 1 0 = 0 ∧ rainflowMatrix u 1 1 = 0 := by
  obtain ⟨hx0, hx1, hx2⟩ := cumulativeProfile_two u
  have hcol : 0 ≤ u 0 * u 1 := mul_nonneg_of_nonpos_of_nonpos hu0.le hu1
  have htp : turningPoints u = [(0, 0), (2, u 0 + u 1)] := by
    rw [turningPoints_def]; simp [List.finRange, hx1, turningPointStep, hu0.ne, hcol]
  have hcp : cyclePairs u = [(0, 2)] := by
    simp [cyclePairs_def, fullCyclePairs_def, residueStack_def, htp, fourPointScan, fourPointReduce]
  have hsum_neg : u 0 + u 1 < 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rainflowMatrix_apply, hcp, intervalRow_apply, hx0, hx2, hsum_neg]

/-- Monotone nonpositive two-period half-cycle depths (`u 0 ≤ 0`, `u 1 ≤ 0`). -/
theorem halfCycleDepths_two_neg_neg {u : Fin 2 → ℝ} (hu0 : u 0 ≤ 0) (hu1 : u 1 ≤ 0) :
    halfCycleDepths u = ![-(u 0 + u 1), 0] := by
  rcases eq_or_lt_of_le hu0 with heq0 | hlt0
  · rcases eq_or_lt_of_le hu1 with heq1 | hlt1
    · have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [heq0, heq1]
      subst hu_zero; ext i; fin_cases i <;> simp
    · obtain ⟨_, hx1, hx2⟩ := cumulativeProfile_two u
      have htp : turningPoints u = [(1, 0), (2, u 1)] := by
        rw [turningPoints_def]; simp [List.finRange, hx1, heq0, turningPointStep, hlt1.ne]
      have hcp : cyclePairs u = [(1, 2)] := by
        simp [cyclePairs_def, fullCyclePairs_def, residueStack_def, htp, fourPointScan,
          fourPointReduce]
      ext i; fin_cases i <;>
        simp [halfCycleDepths_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          rainflowMatrix_apply, hcp, intervalRow_apply, hx1, hx2, heq0, hlt1]
  · obtain ⟨h00, h01, h10, h11⟩ := rainflowMatrix_two_neg_neg hlt0 hu1
    have hv0 : halfCycleDepths u 0 = -(u 0 + u 1) := by
      change rainflowMatrix u 0 ⬝ᵥ u = -(u 0 + u 1)
      rw [dotProduct, Fin.sum_univ_two, h00, h01]; ring
    have hv1 : halfCycleDepths u 1 = 0 := by
      change rainflowMatrix u 1 ⬝ᵥ u = 0; rw [dotProduct, Fin.sum_univ_two, h10, h11]; ring
    ext i; fin_cases i <;> simp [hv0, hv1]

/-- Three-period interior full-cycle benchmark `u = ![3, -2, 3]`. -/
theorem rainflowMatrix_three_benchmark :
    rainflowMatrix (![3, -2, 3] : Fin 3 → ℝ) 0 = ![0, -1, 0] ∧
      rainflowMatrix (![3, -2, 3] : Fin 3 → ℝ) 1 = ![0, -1, 0] ∧
      rainflowMatrix (![3, -2, 3] : Fin 3 → ℝ) 2 = ![1, 1, 1] := by
  let u : Fin 3 → ℝ := ![3, -2, 3]
  have hx0 : cumulativeProfile u 0 = 0 := cumulativeProfile_zero u
  have hx1 : cumulativeProfile u 1 = 3 := by simpa [u] using cumulativeProfile_succ u 0
  have hx2 : cumulativeProfile u 2 = 1 := by
    have h := cumulativeProfile_succ u 1; norm_num [u, hx1] at h ⊢; exact h
  have hx3 : cumulativeProfile u 3 = 4 := by
    have h := cumulativeProfile_succ u 2; norm_num [u, hx2] at h ⊢; exact h
  have htp : turningPoints u = [(0, 0), (1, 3), (2, 1), (3, 4)] := by
    rw [turningPoints_def]
    norm_num [List.finRange, u, hx1, hx2, cumulativeProfile_succ, turningPointStep]
  have hcp : cyclePairs u = [(1, 2), (1, 2), (0, 3)] := by
    rw [cyclePairs_def, fullCyclePairs_def, residueStack_def, htp]
    norm_num [fourPointScan, fourPointReduce, adjacentPairs]
  refine ⟨?_, ?_, ?_⟩ <;> ext τ <;> fin_cases τ <;>
    norm_num [u, rainflowMatrix_apply, hcp, intervalRow_apply, hx0, hx1, hx2, hx3, realSign_def]

/-- Three-period benchmark half-cycle depths: `halfCycleDepths ![3, -2, 3] = ![2, 2, 4]`. -/
theorem halfCycleDepths_three_benchmark :
    halfCycleDepths (![3, -2, 3] : Fin 3 → ℝ) = ![2, 2, 4] := by
  obtain ⟨hr0, hr1, hr2⟩ := rainflowMatrix_three_benchmark
  ext i; change rainflowMatrix (![3, -2, 3] : Fin 3 → ℝ) i ⬝ᵥ ![3, -2, 3] = _
  fin_cases i <;> dsimp
  · rw [hr0]; norm_num [dotProduct, Fin.sum_univ_three]
  · rw [hr1]; norm_num [dotProduct, Fin.sum_univ_three]
  · rw [hr2]; norm_num [dotProduct, Fin.sum_univ_three]
private lemma rainflowMatrix_of_near_four_benchmark {u : Fin 4 → ℝ}
    (hu : ∀ i : Fin 4, |u i - (![3, -2, 3, -4] : Fin 4 → ℝ) i| < 1 / 4) :
    rainflowMatrix u 0 = ![0, -1, 0, 0] ∧ rainflowMatrix u 1 = ![0, -1, 0, 0] ∧
      rainflowMatrix u 2 = ![1, 1, 1, 0] ∧ rainflowMatrix u 3 = ![0, 0, 0, -1] := by
  have h0 := abs_lt.mp (by simpa using hu 0); have h1 := abs_lt.mp (by simpa using hu 1)
  have h2 := abs_lt.mp (by simpa using hu 2); have h3 := abs_lt.mp (by simpa using hu 3)
  have hx0 : cumulativeProfile u 0 = 0 := cumulativeProfile_zero u
  have hx1 : cumulativeProfile u 1 = u 0 := by simpa using cumulativeProfile_succ u 0
  have hx2 : cumulativeProfile u 2 = u 0 + u 1 := by
    have h := cumulativeProfile_succ u 1; simpa [hx1] using h
  have hx3 : cumulativeProfile u 3 = u 0 + u 1 + u 2 := by
    have h := cumulativeProfile_succ u 2; simpa [hx2, add_assoc] using h
  have hx4 : cumulativeProfile u 4 = u 0 + u 1 + u 2 + u 3 := by
    have h := cumulativeProfile_succ u 3; simpa [hx3, add_assoc] using h
  have htp : turningPoints u =
      [(0, 0), (1, u 0), (2, u 0 + u 1), (3, u 0 + u 1 + u 2), (4, u 0 + u 1 + u 2 + u 3)] := by
    rw [turningPoints_def]
    simp [List.finRange, hx1, hx2, hx3, add_assoc, turningPointStep, (by linarith : u 0 ≠ 0),
      (not_le.mpr (by nlinarith) : ¬0 ≤ u 0 * u 1),
      (not_le.mpr (by nlinarith) : ¬0 ≤ u 1 * u 2),
      (not_le.mpr (by nlinarith) : ¬0 ≤ u 2 * u 3)]
  have hred : |u 1| ≤ |u 0| ∧ |u 1| ≤ |u 2| := by
    rw [abs_of_neg (by linarith : u 1 < 0), abs_of_pos (by linarith : 0 < u 0),
      abs_of_pos (by linarith : 0 < u 2)]; constructor <;> linarith
  have hcp : cyclePairs u = [(1, 2), (1, 2), (0, 3), (3, 4)] := by
    rw [cyclePairs_def, fullCyclePairs_def, residueStack_def, htp]
    simp [fourPointScan, fourPointReduce, hred.1, hred.2]
  have hs12 : realSign (cumulativeProfile u 2 - cumulativeProfile u 1) = -1 :=
    realSign_of_neg (by rw [hx2, hx1]; linarith)
  have hs03 : realSign (cumulativeProfile u 3) = 1 := realSign_of_pos (by rw [hx3]; linarith)
  have hs34 : realSign (cumulativeProfile u 4 - cumulativeProfile u 3) = -1 :=
    realSign_of_neg (by rw [hx4, hx3]; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext τ <;> fin_cases τ <;>
    simp [rainflowMatrix_apply, hcp, intervalRow_apply, hx0, hs12, hs03, hs34]

/-- Four-period interior full-cycle benchmark `u = ![3, -2, 3, -4]`. -/
theorem rainflowMatrix_four_benchmark :
    rainflowMatrix (![3, -2, 3, -4] : Fin 4 → ℝ) 0 = ![0, -1, 0, 0] ∧
      rainflowMatrix (![3, -2, 3, -4] : Fin 4 → ℝ) 1 = ![0, -1, 0, 0] ∧
      rainflowMatrix (![3, -2, 3, -4] : Fin 4 → ℝ) 2 = ![1, 1, 1, 0] ∧
      rainflowMatrix (![3, -2, 3, -4] : Fin 4 → ℝ) 3 = ![0, 0, 0, -1] :=
  rainflowMatrix_of_near_four_benchmark (by intro i; fin_cases i <;> norm_num)

/-- Four-period benchmark half-cycle depths: `halfCycleDepths ![3, -2, 3, -4] = ![2, 2, 4, 4]`. -/
theorem halfCycleDepths_four_benchmark :
    halfCycleDepths (![3, -2, 3, -4] : Fin 4 → ℝ) = ![2, 2, 4, 4] := by
  obtain ⟨hr0, hr1, hr2, hr3⟩ := rainflowMatrix_four_benchmark
  ext i; change rainflowMatrix (![3, -2, 3, -4] : Fin 4 → ℝ) i ⬝ᵥ ![3, -2, 3, -4] = _
  fin_cases i <;> dsimp
  · rw [hr0]; norm_num [dotProduct, Fin.sum_univ_four]
  · rw [hr1]; norm_num [dotProduct, Fin.sum_univ_four]
  · rw [hr2]; norm_num [dotProduct, Fin.sum_univ_four]
  · rw [hr3]; norm_num [dotProduct, Fin.sum_univ_four]

/-- Local constancy of `rainflowMatrix` on the `ℓ^∞` open ball of radius `1 / 4` around
`![3, -2, 3, -4]`. -/
theorem rainflowMatrix_eq_near_four_benchmark {u : Fin 4 → ℝ}
    (hu : ∀ i : Fin 4, |u i - (![3, -2, 3, -4] : Fin 4 → ℝ) i| < 1 / 4) :
    rainflowMatrix u = rainflowMatrix ![3, -2, 3, -4] := by
  obtain ⟨hu0, hu1, hu2, hu3⟩ := rainflowMatrix_of_near_four_benchmark hu
  obtain ⟨hb0, hb1, hb2, hb3⟩ := rainflowMatrix_four_benchmark
  ext i τ; fin_cases i
  · exact congrFun (hu0.trans hb0.symm) τ
  · exact congrFun (hu1.trans hb1.symm) τ
  · exact congrFun (hu2.trans hb2.symm) τ
  · exact congrFun (hu3.trans hb3.symm) τ
end PaperLib.Rainflow

end
