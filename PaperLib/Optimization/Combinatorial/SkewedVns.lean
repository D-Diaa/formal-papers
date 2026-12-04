/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Skewed Variable Neighborhood Search (SVNS)

Domain-agnostic mathematical framework for the Skewed Variable Neighborhood Search (SVNS)
metaheuristic of Hansen and Mladenović:

1. **Relative objective gap distance (`svnsRelGap`, `IsSkewedFar`)**: normalized gap
   `|fNew - fCur| / |fCur|` (`0` when `fCur = 0`) together with the two-sided acceptance interval
   `[θ₁, θ₂]` (such as `[0.2, 0.5]`) enabling valley-recentering exploration away from the
   incumbent.
2. **SVNS state, recentering step, and loops (`SvnsState`, `svnsRecenter`, `svnsStep`,
   `svnsInnerLoop`, `svnsOuterLoop`, `svnsRun`)**: tracks `(incumbent, current, k, unimproved)`
   across shaking (`shake`), Variable Neighborhood Descent (`vndLoop`), strict-improvement
   recentering (`k ← 0`, `unimproved ← 0`, incumbent update), and skewed-distance valley
   recentering (`k ← 0` with incremented `unimproved`).
3. **Monotone best-incumbent invariants**: feasibility preservation (`svnsRun_preserves`),
   monotone descent of the tracked best-incumbent objective (`svnsRun_incumbent_le`), and local
   optimality of the best incumbent when initialized at a local minimum under convergent VND
   (`svnsRun_incumbent_isLocalMinimum_of_converged`).
4. **Non-vacuity and valley-escape witness on `Fin 3`**: concrete instance where valley
   recentering across a worsening step (`θ₁ ≤ gap ≤ θ₂`) strictly improves the incumbent after a
   subsequent shaking move.

## Main declarations

- `Optimization.svnsRelGap`, `Optimization.svnsRelGap_nonneg`,
  `Optimization.svnsRelGap_eq_of_pos_of_lt`, `Optimization.IsSkewedFar`,
  `Optimization.isSkewedFar_iff`, `Optimization.not_isSkewedFar_of_le`.
- `Optimization.SvnsState`, `Optimization.svnsRecenter`, `Optimization.svnsStep`,
  `Optimization.svnsInnerLoop`, `Optimization.svnsOuterLoop`, `Optimization.svnsRun`.
- `Optimization.svnsRun_preserves`, `Optimization.svnsRun_incumbent_le`,
  `Optimization.svnsRun_incumbent_isLocalMinimum_of_converged`.
- `Optimization.svnsWitnessObj`, `Optimization.exists_svns_valley_escape_fin3`.
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization

/-! ### Relative objective gap and skewed recentering criterion -/

section SkewedGap

/-- Relative objective gap `|fNew - fCur| / |fCur|` between a candidate value `fNew` and current
value `fCur` (`0` when `fCur = 0`). -/
noncomputable def svnsRelGap (fNew fCur : ℝ) : ℝ :=
  if fCur = 0 then 0 else |fNew - fCur| / |fCur|

theorem svnsRelGap_def (fNew fCur : ℝ) :
    svnsRelGap fNew fCur = if fCur = 0 then 0 else |fNew - fCur| / |fCur| := rfl

@[simp, grind =]
theorem svnsRelGap_self (fCur : ℝ) : svnsRelGap fCur fCur = 0 := by
  rw [svnsRelGap_def]
  split_ifs <;> simp

/-- `svnsRelGap` is always nonnegative. -/
theorem svnsRelGap_nonneg (fNew fCur : ℝ) : 0 ≤ svnsRelGap fNew fCur := by
  rw [svnsRelGap_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Explicit positive-denominator formula for `svnsRelGap` on worsening moves `fCur < fNew`. -/
theorem svnsRelGap_eq_of_pos_of_lt {fNew fCur : ℝ} (hf : 0 < fCur) (hlt : fCur < fNew) :
    svnsRelGap fNew fCur = (fNew - fCur) / fCur := by
  rw [svnsRelGap_def, ite_eq_right_iff.mpr ?_]
  · rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos hf]
  · intro h0; exact absurd h0 hf.ne'

/-- Skewed valley-recentering acceptance predicate: `fCur < fNew` (strictly worse) and the
relative objective gap lies in the skewed window `[θ₁, θ₂]`. -/
def IsSkewedFar (θ₁ θ₂ fNew fCur : ℝ) : Prop :=
  fCur < fNew ∧ θ₁ ≤ svnsRelGap fNew fCur ∧ svnsRelGap fNew fCur ≤ θ₂

theorem isSkewedFar_def (θ₁ θ₂ fNew fCur : ℝ) :
    IsSkewedFar θ₁ θ₂ fNew fCur =
      (fCur < fNew ∧ θ₁ ≤ svnsRelGap fNew fCur ∧ svnsRelGap fNew fCur ≤ θ₂) := rfl

@[simp, grind =]
theorem isSkewedFar_iff {θ₁ θ₂ fNew fCur : ℝ} :
    IsSkewedFar θ₁ θ₂ fNew fCur ↔
      fCur < fNew ∧ θ₁ ≤ svnsRelGap fNew fCur ∧ svnsRelGap fNew fCur ≤ θ₂ := Iff.rfl

/-- `IsSkewedFar` never holds when `fNew ≤ fCur`. -/
theorem not_isSkewedFar_of_le (θ₁ θ₂ : ℝ) {fNew fCur : ℝ} (hle : fNew ≤ fCur) :
    ¬ IsSkewedFar θ₁ θ₂ fNew fCur :=
  fun h ↦ not_lt_of_ge hle h.1

end SkewedGap

/-! ### SVNS recentering step, loop, and incumbent monotonicity -/

section SVNSLoop

variable {X : Type*} {m r : ℕ}

/-- State carried across SVNS iterations: best incumbent solution `incumbent`, current search center
`current`, shaking index `k`, and consecutive non-improving iteration count `unimproved`. -/
@[ext]
structure SvnsState (X : Type*) where
  /-- Best feasible solution found so far. -/
  incumbent : X
  /-- Current search center (possibly recentered to a far valley). -/
  current : X
  /-- Current shaking neighborhood index. -/
  k : ℕ
  /-- Number of consecutive inner iterations without improving the current search center. -/
  unimproved : ℕ

/-- Update `(incumbent, current, k, unimproved)` after local search yields candidate `x''`:
if `f x'' < f st.current`, recenter `current := x''`, reset `k := 0` and `unimproved := 0`, and
update `incumbent := x''` when `f x'' < f st.incumbent`; otherwise increment `unimproved` and
recenter `current := x''` (`k := 0`) iff `IsSkewedFar θ₁ θ₂ (f x'') (f st.current)`, else
increment `k`. -/
noncomputable def svnsRecenter (f : X → ℝ) (θ₁ θ₂ : ℝ) (st : SvnsState X) (x'' : X) :
    SvnsState X := by
  classical
  exact if f x'' < f st.current then
    let inc' := if f x'' < f st.incumbent then x'' else st.incumbent
    ⟨inc', x'', 0, 0⟩
  else if IsSkewedFar θ₁ θ₂ (f x'') (f st.current) then
    ⟨st.incumbent, x'', 0, st.unimproved + 1⟩
  else
    ⟨st.incumbent, st.current, st.k + 1, st.unimproved + 1⟩

theorem svnsRecenter_def (f : X → ℝ) (θ₁ θ₂ : ℝ) (st : SvnsState X) (x'' : X) :
    svnsRecenter f θ₁ θ₂ st x'' =
      (by classical
        exact if f x'' < f st.current then
          let inc' := if f x'' < f st.incumbent then x'' else st.incumbent
          ⟨inc', x'', 0, 0⟩
        else if IsSkewedFar θ₁ θ₂ (f x'') (f st.current) then
          ⟨st.incumbent, x'', 0, st.unimproved + 1⟩
        else
          ⟨st.incumbent, st.current, st.k + 1, st.unimproved + 1⟩) := rfl

/-- `svnsRecenter` never worsens the best incumbent objective. -/
theorem svnsRecenter_incumbent_le (f : X → ℝ) (θ₁ θ₂ : ℝ) (st : SvnsState X) (x'' : X) :
    f (svnsRecenter f θ₁ θ₂ st x'').incumbent ≤ f st.incumbent := by
  classical
  rw [svnsRecenter_def]
  split_ifs with hcur hinc hfar
  · exact hinc.le
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- `svnsRecenter` preserves feasibility of both `incumbent` and `current`. -/
theorem svnsRecenter_preserves {Feas : X → Prop} {f : X → ℝ} {θ₁ θ₂ : ℝ} {st : SvnsState X}
    {x'' : X} (hinc : Feas st.incumbent) (hcur : Feas st.current) (hx : Feas x'') :
    Feas (svnsRecenter f θ₁ θ₂ st x'').incumbent ∧
      Feas (svnsRecenter f θ₁ θ₂ st x'').current := by
  classical
  rw [svnsRecenter_def]
  split_ifs <;> exact ⟨‹_›, ‹_›⟩

/-- One SVNS inner step at active shaking index `k < m`: shakes `st.current`, runs `vndLoop`,
and applies `svnsRecenter` to the resulting candidate `x''`. -/
noncomputable def svnsStep (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel : ℕ) (θ₁ θ₂ : ℝ) (st : SvnsState X) : SvnsState X :=
  if hk : st.k < m then
    let x' := shake ⟨st.k, hk⟩ st.current
    let x'' := (vndLoop f vnd vndFuel x').2
    svnsRecenter f θ₁ θ₂ st x''
  else st

theorem svnsStep_def (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel : ℕ) (θ₁ θ₂ : ℝ) (st : SvnsState X) :
    svnsStep f shake vnd vndFuel θ₁ θ₂ st =
      (if hk : st.k < m then
        let x' := shake ⟨st.k, hk⟩ st.current
        let x'' := (vndLoop f vnd vndFuel x').2
        svnsRecenter f θ₁ θ₂ st x''
      else st) := rfl

/-- `svnsStep` never worsens the best incumbent objective. -/
theorem svnsStep_incumbent_le (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel : ℕ) (θ₁ θ₂ : ℝ) (st : SvnsState X) :
    f (svnsStep f shake vnd vndFuel θ₁ θ₂ st).incumbent ≤ f st.incumbent := by
  rw [svnsStep_def]
  split_ifs
  · exact svnsRecenter_incumbent_le f θ₁ θ₂ st _
  · exact le_rfl

/-- `svnsStep` preserves feasibility of both `incumbent` and `current` when `shake` and `vnd`
preserve feasibility. -/
theorem svnsStep_preserves {Feas : X → Prop} {f : X → ℝ} {shake : Fin m → X → X}
    {vnd : Fin r → X → X} {vndFuel : ℕ} {θ₁ θ₂ : ℝ} {st : SvnsState X}
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y))
    (hinc : Feas st.incumbent) (hcur : Feas st.current) :
    Feas (svnsStep f shake vnd vndFuel θ₁ θ₂ st).incumbent ∧
      Feas (svnsStep f shake vnd vndFuel θ₁ θ₂ st).current := by
  rw [svnsStep_def]
  split_ifs with hk
  · exact svnsRecenter_preserves hinc hcur
      (vndLoop_preserves hVnd vndFuel (hShake ⟨st.k, hk⟩ st.current hcur))
  · exact ⟨hinc, hcur⟩

/-- Fuel-bounded inner SVNS loop respecting `st.k < m` and `st.unimproved < unimprovedMax`. -/
noncomputable def svnsInnerLoop (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) : ℕ → SvnsState X → SvnsState X
  | 0, st => st
  | fuel + 1, st =>
    if _h : st.k < m ∧ st.unimproved < unimprovedMax then
      svnsInnerLoop f shake vnd vndFuel unimprovedMax θ₁ θ₂ fuel
        (svnsStep f shake vnd vndFuel θ₁ θ₂ st)
    else st

/-- Outer SVNS loop resetting `k := 0` before each inner sweep while
`st.unimproved < unimprovedMax` (Hansen–Mladenović SVNS). -/
noncomputable def svnsOuterLoop (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel kFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) : ℕ → SvnsState X → SvnsState X
  | 0, st => st
  | outerFuel + 1, st =>
    if st.unimproved < unimprovedMax then
      let st' := svnsInnerLoop f shake vnd vndFuel unimprovedMax θ₁ θ₂ kFuel
        ⟨st.incumbent, st.current, 0, st.unimproved⟩
      svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel st'
    else st

/-- Run SVNS from initial feasible state `x₀` and return the best incumbent found. -/
noncomputable def svnsRun (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel kFuel outerFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) (x₀ : X) : X :=
  (svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel ⟨x₀, x₀, 0, 0⟩).incumbent

theorem svnsRun_def (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel kFuel outerFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) (x₀ : X) :
    svnsRun f shake vnd vndFuel kFuel outerFuel unimprovedMax θ₁ θ₂ x₀ =
      (svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel
        ⟨x₀, x₀, 0, 0⟩).incumbent := rfl

/-- `svnsInnerLoop` preserves feasibility of both `incumbent` and `current`. -/
theorem svnsInnerLoop_preserves {Feas : X → Prop} (f : X → ℝ) {shake : Fin m → X → X}
    {vnd : Fin r → X → X} (vndFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ)
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y)) :
    ∀ (fuel : ℕ) {st : SvnsState X}, Feas st.incumbent → Feas st.current →
      Feas (svnsInnerLoop f shake vnd vndFuel unimprovedMax θ₁ θ₂ fuel st).incumbent ∧
        Feas (svnsInnerLoop f shake vnd vndFuel unimprovedMax θ₁ θ₂ fuel st).current
  | 0, _, hinc, hcur => ⟨hinc, hcur⟩
  | fuel + 1, st, hinc, hcur => by
    rw [svnsInnerLoop]
    split_ifs
    · have hst := svnsStep_preserves (f := f) (vndFuel := vndFuel) (θ₁ := θ₁) (θ₂ := θ₂)
        hShake hVnd hinc hcur
      exact svnsInnerLoop_preserves f vndFuel unimprovedMax θ₁ θ₂ hShake hVnd fuel hst.1 hst.2
    · exact ⟨hinc, hcur⟩

/-- `svnsInnerLoop` never worsens the best incumbent objective. -/
theorem svnsInnerLoop_incumbent_le (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) :
    ∀ (fuel : ℕ) (st : SvnsState X),
      f (svnsInnerLoop f shake vnd vndFuel unimprovedMax θ₁ θ₂ fuel st).incumbent ≤ f st.incumbent
  | 0, _ => le_rfl
  | fuel + 1, st => by
    rw [svnsInnerLoop]
    split_ifs
    · exact le_trans
        (svnsInnerLoop_incumbent_le f shake vnd vndFuel unimprovedMax θ₁ θ₂ fuel _)
        (svnsStep_incumbent_le f shake vnd vndFuel θ₁ θ₂ st)
    · exact le_rfl

/-- `svnsOuterLoop` preserves feasibility of both `incumbent` and `current`. -/
theorem svnsOuterLoop_preserves {Feas : X → Prop} (f : X → ℝ) {shake : Fin m → X → X}
    {vnd : Fin r → X → X} (vndFuel kFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ)
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y)) :
    ∀ (outerFuel : ℕ) {st : SvnsState X}, Feas st.incumbent → Feas st.current →
      Feas (svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel st).incumbent ∧
        Feas (svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel st).current
  | 0, _, hinc, hcur => ⟨hinc, hcur⟩
  | outerFuel + 1, st, hinc, hcur => by
    rw [svnsOuterLoop]
    split_ifs
    · have hin := svnsInnerLoop_preserves f vndFuel unimprovedMax θ₁ θ₂ hShake hVnd kFuel
        (st := ⟨st.incumbent, st.current, 0, st.unimproved⟩) hinc hcur
      exact svnsOuterLoop_preserves f vndFuel kFuel unimprovedMax θ₁ θ₂ hShake hVnd outerFuel
        hin.1 hin.2
    · exact ⟨hinc, hcur⟩

/-- `svnsOuterLoop` never worsens the best incumbent objective. -/
theorem svnsOuterLoop_incumbent_le (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel kFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) :
    ∀ (outerFuel : ℕ) (st : SvnsState X),
      f (svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel st).incumbent ≤
        f st.incumbent
  | 0, _ => le_rfl
  | outerFuel + 1, st => by
    rw [svnsOuterLoop]
    split_ifs
    · exact le_trans
        (svnsOuterLoop_incumbent_le f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel _)
        (svnsInnerLoop_incumbent_le f shake vnd vndFuel unimprovedMax θ₁ θ₂ kFuel
          ⟨st.incumbent, st.current, 0, st.unimproved⟩)
    · exact le_rfl

/-- `svnsRun` preserves any feasibility predicate closed under `shake` and `vnd`. -/
theorem svnsRun_preserves {Feas : X → Prop} (f : X → ℝ) {shake : Fin m → X → X}
    {vnd : Fin r → X → X} (vndFuel kFuel outerFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) {x₀ : X}
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y)) (hx : Feas x₀) :
    Feas (svnsRun f shake vnd vndFuel kFuel outerFuel unimprovedMax θ₁ θ₂ x₀) :=
  (svnsOuterLoop_preserves f vndFuel kFuel unimprovedMax θ₁ θ₂ hShake hVnd outerFuel hx hx).1

/-- `svnsRun` never returns an incumbent worse than the starting point `x₀`. -/
theorem svnsRun_incumbent_le (f : X → ℝ) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel kFuel outerFuel unimprovedMax : ℕ) (θ₁ θ₂ : ℝ) (x₀ : X) :
    f (svnsRun f shake vnd vndFuel kFuel outerFuel unimprovedMax θ₁ θ₂ x₀) ≤ f x₀ :=
  svnsOuterLoop_incumbent_le f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ outerFuel
    ⟨x₀, x₀, 0, 0⟩

/-- If `x₀` is already a `vnd`-local minimum and `vndLoop` converges on every feasible state,
then `svnsRun` outputs a `vnd`-local minimum. -/
theorem svnsRun_incumbent_isLocalMinimum_of_converged {Feas : X → Prop} (f : X → ℝ)
    {shake : Fin m → X → X} {vnd : Fin r → X → X} (vndFuel kFuel outerFuel unimprovedMax : ℕ)
    (θ₁ θ₂ : ℝ) {x₀ : X}
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y))
    (hConv : ∀ y, Feas y → (vndLoop f vnd vndFuel y).1 = true)
    (hx : Feas x₀) (hMin₀ : IsLocalMinimum f vnd x₀) :
    IsLocalMinimum f vnd (svnsRun f shake vnd vndFuel kFuel outerFuel unimprovedMax θ₁ θ₂ x₀) := by
  have hrecenter : ∀ (st : SvnsState X) (x'' : X),
      IsLocalMinimum f vnd st.incumbent → IsLocalMinimum f vnd x'' →
      IsLocalMinimum f vnd (svnsRecenter f θ₁ θ₂ st x'').incumbent := by
    intro st x'' h1 h2
    classical
    rw [svnsRecenter_def]
    split_ifs <;> assumption
  have hstep : ∀ st : SvnsState X, Feas st.current → IsLocalMinimum f vnd st.incumbent →
      IsLocalMinimum f vnd (svnsStep f shake vnd vndFuel θ₁ θ₂ st).incumbent := by
    intro st hcur hmin
    rw [svnsStep_def]
    split_ifs with hk
    · refine hrecenter st _ hmin ?_
      exact vndLoop_isLocalMinimum_of_fst (hConv _ (hShake ⟨st.k, hk⟩ st.current hcur))
    · exact hmin
  have hinner : ∀ (fuel : ℕ) (st : SvnsState X), Feas st.incumbent → Feas st.current →
      IsLocalMinimum f vnd st.incumbent →
      IsLocalMinimum f vnd
        (svnsInnerLoop f shake vnd vndFuel unimprovedMax θ₁ θ₂ fuel st).incumbent := by
    intro fuel
    induction fuel with
    | zero => intro st _ _ hmin; exact hmin
    | succ fuel ih =>
      intro st hinc hcur hmin
      rw [svnsInnerLoop]
      split_ifs
      · have hst := svnsStep_preserves (f := f) (vndFuel := vndFuel) (θ₁ := θ₁) (θ₂ := θ₂)
          hShake hVnd hinc hcur
        exact ih _ hst.1 hst.2 (hstep st hcur hmin)
      · exact hmin
  have houter : ∀ (ofuel : ℕ) (st : SvnsState X), Feas st.incumbent → Feas st.current →
      IsLocalMinimum f vnd st.incumbent →
      IsLocalMinimum f vnd
        (svnsOuterLoop f shake vnd vndFuel kFuel unimprovedMax θ₁ θ₂ ofuel st).incumbent := by
    intro ofuel
    induction ofuel with
    | zero => intro st _ _ hmin; exact hmin
    | succ ofuel ih =>
      intro st hinc hcur hmin
      rw [svnsOuterLoop]
      split_ifs
      · have hin := svnsInnerLoop_preserves f vndFuel unimprovedMax θ₁ θ₂ hShake hVnd kFuel
          (st := ⟨st.incumbent, st.current, 0, st.unimproved⟩) hinc hcur
        exact ih _ hin.1 hin.2 (hinner kFuel ⟨st.incumbent, st.current, 0, st.unimproved⟩
          hinc hcur hmin)
      · exact hmin
  exact houter outerFuel ⟨x₀, x₀, 0, 0⟩ hx hx hMin₀

end SVNSLoop

/-! ### Non-vacuity and valley-escape witness on `Fin 3` -/

section Witnesses

/-- Objective on `Fin 3` with local valley `0 ↦ 10`, barrier/ridge `1 ↦ 13` (30% higher than `0`),
and deeper valley `2 ↦ 5`. -/
def svnsWitnessObj : Fin 3 → ℝ
  | 0 => 10
  | 1 => 13
  | 2 => 5

/-- Shaking operator moving `0 → 1`, `1 → 2`, and fixing `2`. -/
def svnsWitnessShake : Fin 1 → Fin 3 → Fin 3
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 2

/-- Identity VND neighborhood operator on `Fin 3`, isolating the skewed valley-recentering move
through `svnsWitnessShake`. -/
def svnsWitnessVnd : Fin 1 → Fin 3 → Fin 3
  | 0, x => x

/-- Starting from `0` (objective `10`), step 1 moves to `1` (objective `13`, relative gap `0.3`
inside `[0.2, 0.5]`), triggering skewed recentering to `1`; step 2 then shakes `1 → 2` (objective
`5`), improving the incumbent strictly below `10`. -/
theorem exists_svns_valley_escape_fin3 :
    svnsRelGap (svnsWitnessObj 1) (svnsWitnessObj 0) = 0.3 ∧
    IsSkewedFar 0.2 0.5 (svnsWitnessObj 1) (svnsWitnessObj 0) ∧
    svnsRun svnsWitnessObj svnsWitnessShake svnsWitnessVnd 1 2 1 5 0.2 0.5 0 = 2 ∧
    svnsWitnessObj (svnsRun svnsWitnessObj svnsWitnessShake svnsWitnessVnd 1 2 1 5 0.2 0.5 0) <
      svnsWitnessObj 0 := by
  have hgap : svnsRelGap (svnsWitnessObj 1) (svnsWitnessObj 0) = 0.3 := by
    rw [svnsRelGap_eq_of_pos_of_lt (by norm_num [svnsWitnessObj]) (by norm_num [svnsWitnessObj])]
    norm_num [svnsWitnessObj]
  have hfar : IsSkewedFar 0.2 0.5 (svnsWitnessObj 1) (svnsWitnessObj 0) := by
    refine ⟨by norm_num [svnsWitnessObj], ?_, ?_⟩ <;> linarith
  have hvnd : ∀ x : Fin 3, (vndLoop svnsWitnessObj svnsWitnessVnd 1 x).2 = x := by
    intro x
    have hmin : IsLocalMinimum svnsWitnessObj svnsWitnessVnd x := by
      intro k
      fin_cases k
      simp [svnsWitnessVnd]
    have hsw : (vndSweep svnsWitnessObj svnsWitnessVnd x).1 = false :=
      vndSweep_fst_eq_false_iff_isLocalMinimum.mpr hmin
    have hsw2 : (vndSweep svnsWitnessObj svnsWitnessVnd x).2 = x :=
      vndSweep_snd_eq_of_fst_eq_false hsw
    rw [vndLoop_succ]
    dsimp only
    rw [hsw, ite_eq_right_iff.mpr (fun h ↦ by simp at h)]
    exact hsw2
  have hstep1 :
      svnsStep svnsWitnessObj svnsWitnessShake svnsWitnessVnd 1 0.2 0.5 ⟨0, 0, 0, 0⟩ =
        ⟨0, 1, 0, 1⟩ := by
    rw [svnsStep_def]
    split_ifs with hk
    · dsimp only
      change svnsRecenter svnsWitnessObj 0.2 0.5 ⟨0, 0, 0, 0⟩
        (vndLoop svnsWitnessObj svnsWitnessVnd 1 1).2 = ⟨0, 1, 0, 1⟩
      rw [hvnd 1, svnsRecenter_def]
      classical
      have hnotlt : ¬ svnsWitnessObj 1 < svnsWitnessObj 0 := by norm_num [svnsWitnessObj]
      simp only [hnotlt, ↓reduceIte, hfar]
    · exact absurd (by decide : 0 < 1) hk
  have hstep2 :
      svnsStep svnsWitnessObj svnsWitnessShake svnsWitnessVnd 1 0.2 0.5 ⟨0, 1, 0, 1⟩ =
        ⟨2, 2, 0, 0⟩ := by
    rw [svnsStep_def]
    split_ifs with hk
    · dsimp only
      change svnsRecenter svnsWitnessObj 0.2 0.5 ⟨0, 1, 0, 1⟩
        (vndLoop svnsWitnessObj svnsWitnessVnd 1 2).2 = ⟨2, 2, 0, 0⟩
      rw [hvnd 2, svnsRecenter_def]
      classical
      have hlt1 : svnsWitnessObj 2 < svnsWitnessObj 1 := by norm_num [svnsWitnessObj]
      have hlt0 : svnsWitnessObj 2 < svnsWitnessObj 0 := by norm_num [svnsWitnessObj]
      simp only [hlt1, ↓reduceIte, hlt0]
    · exact absurd (by decide : 0 < 1) hk
  have hrun :
      svnsRun svnsWitnessObj svnsWitnessShake svnsWitnessVnd 1 2 1 5 0.2 0.5 0 = 2 := by
    rw [svnsRun_def, svnsOuterLoop]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 0 < 5) h)]
    dsimp only
    rw [svnsInnerLoop]
    split_ifs with h1
    · rw [hstep1, svnsInnerLoop]
      split_ifs with h2
      · rw [hstep2, svnsInnerLoop, svnsOuterLoop]
      · exact absurd (by decide : (⟨0, 1, 0, 1⟩ : SvnsState (Fin 3)).k < 1 ∧
          (⟨0, 1, 0, 1⟩ : SvnsState (Fin 3)).unimproved < 5) h2
    · exact absurd (by decide : (⟨0, 0, 0, 0⟩ : SvnsState (Fin 3)).k < 1 ∧
        (⟨0, 0, 0, 0⟩ : SvnsState (Fin 3)).unimproved < 5) h1
  refine ⟨hgap, hfar, hrun, ?_⟩
  rw [hrun]
  norm_num [svnsWitnessObj]

end Witnesses

end Optimization
