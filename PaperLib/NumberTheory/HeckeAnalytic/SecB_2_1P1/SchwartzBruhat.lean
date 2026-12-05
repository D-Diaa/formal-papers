module

public import PaperLib.Analysis.MellinTransform.Differential
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Schwartz--Bruhat Space $\mathcal{S}(\mathbb{R}_{>0})$ and Semi-Exponential Decay Subspaces

This module develops the Schwartz--Bruhat space $\mathcal{S}(\mathbb{R}_{>0})$ on `(0, ∞)`,
its canonical $\mathbb{C}$-linear equivalence with $\mathcal{S}(\mathbb{R}, \mathbb{C})$ under
exponential/logarithmic change of variables, and its forward, backward, and two-sided
semi-exponential decay subspaces:

1. **Exponential/logarithmic change of variables and Euler's homogeneity operator**:
   `MeasureTheory.expPullback` and `MeasureTheory.logPushforward` intertwine `eulerHomogOp^[n]`
   with `iteratedDeriv n` (`MeasureTheory.eulerHomogOp_iterate_comp_exp`) and preserve smoothness
   on `(0, ∞)` (`MeasureTheory.contDiffOn_eulerHomogOp_iterate`).
2. **The Schwartz--Bruhat space $\mathcal{S}(\mathbb{R}_{>0})$**:
   `MeasureTheory.IsSchwartzBruhatPos` matches $\mathcal{S}(\mathbb{R}, \mathbb{C})$ via
   `MeasureTheory.isSchwartzBruhatPos_iff_expPullback_schwartz`. Bundling vanishing on `(-∞, 0]`
   gives `MeasureTheory.SchwartzBruhatPos`, `MeasureTheory.schwartzBruhatPosEquivSchwartz`, and
   the seminorms `MeasureTheory.schwartzBruhatPosSeminorm`.
3. **Semi-exponential decay subspaces**:
   `MeasureTheory.HasForwardSemiExpDecay`, `MeasureTheory.HasBackwardSemiExpDecay`, and
   `MeasureTheory.HasExpDecayPos` are characterized via exponential pullback weights $e^{\alpha x}$,
   linked by inversion $t \mapsto t^{-1}$, closed under vector operations, `eulerHomogOp^[n]`, and
   positive dilations, and bundled into submodules `MeasureTheory.forwardSemiExpDecaySubmodule`,
   `MeasureTheory.backwardSemiExpDecaySubmodule`, and `MeasureTheory.expDecayPosSubmodule`.
   Every `ψ : 𝓢(ℝ, ℂ)` vanishing on `(-∞, 0]` lies in the two-sided decay space
   (`MeasureTheory.hasExpDecayPos_of_schwartz_eq_zero_Iic`).
4. **Non-vacuity and strict-inclusion witnesses**:
   explicit functions separating $\mathcal{S}(\mathbb{R}_{>0})$, the two semi-exponential decay
   subspaces, and their intersection.

## Main declarations

- Exponential/logarithmic change of variables: `MeasureTheory.expPullback`,
  `MeasureTheory.logPushforward`, `MeasureTheory.expPullback_logPushforward`, and
  `MeasureTheory.logPushforward_expPullback_of_pos`.
- Euler regularity and intertwining identity: `MeasureTheory.contDiffOn_eulerHomogOp`,
  `MeasureTheory.contDiffOn_eulerHomogOp_iterate`,
  `MeasureTheory.contDiffOn_eulerHomogOp_iterate_top`, and
  `MeasureTheory.eulerHomogOp_iterate_comp_exp` (with `_infty` and `_top` corollaries).
- Schwartz--Bruhat space $\mathcal{S}(\mathbb{R}_{>0})$: `MeasureTheory.IsSchwartzBruhatPos`,
  `MeasureTheory.isSchwartzBruhatPos_iff_expPullback_schwartz`,
  `MeasureTheory.SchwartzBruhatPos`, `MeasureTheory.schwartzBruhatPosEquivSchwartz`,
  `MeasureTheory.schwartzBruhatPosSeminorm`, `MeasureTheory.le_schwartzBruhatPosSeminorm`, and
  `MeasureTheory.schwartzBruhatPosSeminorm_le_bound`.
- Semi-exponential decay subspaces and Schwartz support: `MeasureTheory.HasForwardSemiExpDecay`,
  `MeasureTheory.HasBackwardSemiExpDecay`, `MeasureTheory.HasExpDecayPos`,
  `MeasureTheory.hasForwardSemiExpDecay_iff_expPullback`,
  `MeasureTheory.hasBackwardSemiExpDecay_iff_expPullback`,
  `MeasureTheory.hasExpDecayPos_iff_expPullback`,
  `MeasureTheory.hasBackwardSemiExpDecay_iff_comp_inv`,
  `MeasureTheory.forwardSemiExpDecaySubmodule`, `MeasureTheory.backwardSemiExpDecaySubmodule`,
  `MeasureTheory.expDecayPosSubmodule`, `MeasureTheory.expDecayPosSubmodule_eq_inf`, and
  `MeasureTheory.hasExpDecayPos_of_schwartz_eq_zero_Iic`.
- Non-vacuity and separation witnesses: `MeasureTheory.hasExpDecayPos_exp_neg_log_sq`,
  `MeasureTheory.exists_hasExpDecayPos_ne_zero`,
  `MeasureTheory.exists_forwardSemiExpDecay_not_backward`,
  `MeasureTheory.exists_backwardSemiExpDecay_not_forward`, and
  `MeasureTheory.exists_schwartzBruhatPos_not_semiExpDecay`.

## Source correspondence

Formalizes the Schwartz--Bruhat space on `(0, ∞)` and its forward, backward, and two-sided
semi-exponential decay subspaces, the exponential-pullback smoothness and Euler-operator identity,
the linear equivalence with $\mathcal{S}(\mathbb{R}, \mathbb{C})$, invariance under dilations,
inversion, and Euler iterates, the inclusion of Schwartz functions supported in `(0, ∞)`, and the
strict-inclusion witnesses.
-/

@[expose] public section

open Filter Set Real Complex SchwartzMap
open scoped Topology ContDiff

namespace MeasureTheory

/-! ### Exponential/Logarithmic Change of Variables and Euler Iterates -/

section ExpLogChange

/-- Exponential pullback of `φ : ℝ → ℂ` from `(0, ∞)` to `ℝ`, given by `x ↦ φ (Real.exp x)`. -/
noncomputable def expPullback (φ : ℝ → ℂ) (x : ℝ) : ℂ := φ (Real.exp x)

/-- Function-level unfolding equation for `MeasureTheory.expPullback`. -/
theorem expPullback_def (φ : ℝ → ℂ) : expPullback φ = fun x ↦ φ (Real.exp x) := rfl

@[simp, grind =]
theorem expPullback_apply (φ : ℝ → ℂ) (x : ℝ) : expPullback φ x = φ (Real.exp x) := rfl

@[simp] theorem expPullback_zero : expPullback (0 : ℝ → ℂ) = 0 := rfl

@[simp] theorem expPullback_add (φ₁ φ₂ : ℝ → ℂ) :
    expPullback (φ₁ + φ₂) = expPullback φ₁ + expPullback φ₂ := rfl

@[simp] theorem expPullback_neg (φ : ℝ → ℂ) : expPullback (-φ) = -expPullback φ := rfl

@[simp] theorem expPullback_sub (φ₁ φ₂ : ℝ → ℂ) :
    expPullback (φ₁ - φ₂) = expPullback φ₁ - expPullback φ₂ := rfl

@[simp] theorem expPullback_smul {𝕜 : Type*} [SMul 𝕜 ℂ] (c : 𝕜) (φ : ℝ → ℂ) :
    expPullback (c • φ) = c • expPullback φ := rfl

/-- Logarithmic pushforward of `ψ : ℝ → ℂ` from `ℝ` to `ℝ`, sending `t > 0` to `ψ (Real.log t)`
and `t ≤ 0` to `0`. -/
noncomputable def logPushforward (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 < t then ψ (Real.log t) else 0

/-- Function-level unfolding equation for `MeasureTheory.logPushforward`. -/
theorem logPushforward_def (ψ : ℝ → ℂ) :
    logPushforward ψ = fun t ↦ if 0 < t then ψ (Real.log t) else 0 := rfl

@[simp] theorem logPushforward_apply_of_pos (ψ : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    logPushforward ψ t = ψ (Real.log t) := by simp [logPushforward, ht]

@[simp] theorem logPushforward_apply_of_nonpos (ψ : ℝ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    logPushforward ψ t = 0 := by simp [logPushforward, ht]

@[simp] theorem expPullback_logPushforward (ψ : ℝ → ℂ) :
    expPullback (logPushforward ψ) = ψ := by ext x; simp [Real.exp_pos]

/-- Logarithmic pushforward recovers `φ` at positive arguments after exponential pullback. -/
theorem logPushforward_expPullback_of_pos (φ : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    logPushforward (expPullback φ) t = φ t := by simp [ht, Real.exp_log ht]

@[simp] theorem logPushforward_zero : logPushforward (0 : ℝ → ℂ) = 0 := by
  ext t; by_cases ht : 0 < t <;> simp [ht, not_lt.mp]

@[simp] theorem logPushforward_add (ψ₁ ψ₂ : ℝ → ℂ) :
    logPushforward (ψ₁ + ψ₂) = logPushforward ψ₁ + logPushforward ψ₂ := by
  ext t; by_cases ht : 0 < t <;> simp [ht, not_lt.mp]

@[simp] theorem logPushforward_neg (ψ : ℝ → ℂ) :
    logPushforward (-ψ) = -logPushforward ψ := by
  ext t; by_cases ht : 0 < t <;> simp [ht, not_lt.mp]

@[simp] theorem logPushforward_sub (ψ₁ ψ₂ : ℝ → ℂ) :
    logPushforward (ψ₁ - ψ₂) = logPushforward ψ₁ - logPushforward ψ₂ := by
  ext t; by_cases ht : 0 < t <;> simp [ht, not_lt.mp]

@[simp] theorem logPushforward_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (c : 𝕜) (ψ : ℝ → ℂ) : logPushforward (c • ψ) = c • logPushforward ψ := by
  ext t; by_cases ht : 0 < t <;> simp [ht, not_lt.mp]

end ExpLogChange

section EulerExpRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of `eulerHomogOp` preserves order-`k` smoothness on `(0, ∞)` when `φ` is `C^{k+1}`. -/
theorem contDiffOn_eulerHomogOp {m k : ℕ∞ω} {φ : ℝ → E}
    (hφ : ContDiffOn ℝ m φ (Ioi 0)) (hkm : k + 1 ≤ m) :
    ContDiffOn ℝ k (eulerHomogOp φ) (Ioi 0) :=
  (contDiffOn_id.smul (hφ.deriv_of_isOpen isOpen_Ioi hkm)).congr fun t _ ↦ eulerHomogOp_apply φ t

/-- Every iterate `eulerHomogOp^[n] φ` of a `C^∞` function on `(0, ∞)` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_eulerHomogOp_iterate {n : ℕ} {φ : ℝ → E} (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) :
    ContDiffOn ℝ ∞ (eulerHomogOp^[n] φ) (Ioi 0) := by
  induction n with
  | zero => exact hφ
  | succ n ih => rw [eulerHomogOp_iterate_succ]; exact contDiffOn_eulerHomogOp ih (by simp)

/-- Every iterate `eulerHomogOp^[n] φ` of a `C^ω` (`⊤`) function on `(0, ∞)` is `C^ω` on
`(0, ∞)`. -/
theorem contDiffOn_eulerHomogOp_iterate_top {n : ℕ} {φ : ℝ → E} (hφ : ContDiffOn ℝ ⊤ φ (Ioi 0)) :
    ContDiffOn ℝ ⊤ (eulerHomogOp^[n] φ) (Ioi 0) := by
  induction n with
  | zero => exact hφ
  | succ n ih => rw [eulerHomogOp_iterate_succ]; exact contDiffOn_eulerHomogOp ih (by simp)

/-- Exponential pullback intertwines `eulerHomogOp^[n]` on `(0, ∞)` with `iteratedDeriv n` on `ℝ`
for any `C^n` function `φ` on `(0, ∞)`. -/
theorem eulerHomogOp_iterate_comp_exp {φ : ℝ → E} {n : ℕ}
    (hφ : ContDiffOn ℝ n φ (Ioi 0)) (x : ℝ) :
    eulerHomogOp^[n] φ (Real.exp x) = iteratedDeriv n (fun u : ℝ ↦ φ (Real.exp u)) x := by
  induction n generalizing φ x with
  | zero => simp
  | succ n ih =>
    have hstep : ContDiffOn ℝ n (eulerHomogOp φ) (Ioi 0) :=
      contDiffOn_eulerHomogOp hφ (by rw [Nat.cast_succ])
    have hdiff : DifferentiableOn ℝ φ (Ioi 0) := hφ.differentiableOn (by simp)
    have hderiv_eq : deriv (fun u : ℝ ↦ φ (Real.exp u)) =
        fun u : ℝ ↦ eulerHomogOp φ (Real.exp u) := by
      ext u
      have hf_at : DifferentiableAt ℝ φ (Real.exp u) :=
        (hdiff _ (Real.exp_pos u)).differentiableAt (isOpen_Ioi.mem_nhds (Real.exp_pos u))
      have hd : HasDerivAt (fun v : ℝ ↦ φ (Real.exp v))
          (Real.exp u • deriv φ (Real.exp u)) u :=
        hf_at.hasDerivAt.scomp u (Real.hasDerivAt_exp u)
      rw [hd.deriv, eulerHomogOp_apply]
    rw [eulerHomogOp_iterate_succ', ih hstep x, iteratedDeriv_succ', hderiv_eq]

/-- Exponential pullback intertwining identity for `C^∞` functions on `(0, ∞)`. -/
theorem eulerHomogOp_iterate_comp_exp_infty {φ : ℝ → E} (n : ℕ)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (x : ℝ) :
    eulerHomogOp^[n] φ (Real.exp x) = iteratedDeriv n (fun u : ℝ ↦ φ (Real.exp u)) x :=
  eulerHomogOp_iterate_comp_exp (hφ.of_le (mod_cast le_top)) x

/-- Exponential pullback intertwining identity for `C^ω` (`⊤`) functions on `(0, ∞)`. -/
theorem eulerHomogOp_iterate_comp_exp_top {φ : ℝ → E} (n : ℕ)
    (hφ : ContDiffOn ℝ ⊤ φ (Ioi 0)) (x : ℝ) :
    eulerHomogOp^[n] φ (Real.exp x) = iteratedDeriv n (fun u : ℝ ↦ φ (Real.exp u)) x :=
  eulerHomogOp_iterate_comp_exp (hφ.of_le le_top) x

end EulerExpRegularity

/-! ### The Schwartz--Bruhat Space on `(0, ∞)` -/

section IsSchwartzBruhatPos

/-- Membership predicate for $\mathcal{S}(\mathbb{R}_{>0})$: `φ` is $C^\infty$ on `(0, ∞)` and
`(1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] φ t‖` is bounded on `(0, ∞)` for all `m, N : ℕ`. -/
def IsSchwartzBruhatPos (φ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ φ (Ioi 0) ∧
    ∀ m N : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] φ t‖ ≤ C

/-- Definitional unfolding of `MeasureTheory.IsSchwartzBruhatPos`. -/
theorem isSchwartzBruhatPos_def (φ : ℝ → ℂ) :
    IsSchwartzBruhatPos φ =
      (ContDiffOn ℝ ∞ φ (Ioi 0) ∧
        ∀ m N : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t →
          (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] φ t‖ ≤ C) := rfl

@[simp, grind =]
theorem isSchwartzBruhatPos_iff (φ : ℝ → ℂ) :
    IsSchwartzBruhatPos φ ↔
      ContDiffOn ℝ ∞ φ (Ioi 0) ∧
        ∀ m N : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t →
          (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] φ t‖ ≤ C := Iff.rfl

/-- A function `φ : ℝ → ℂ` satisfies `IsSchwartzBruhatPos` iff its exponential pullback agrees
with a Schwartz function `ψ : 𝓢(ℝ, ℂ)`. -/
theorem isSchwartzBruhatPos_iff_expPullback_schwartz (φ : ℝ → ℂ) :
    IsSchwartzBruhatPos φ ↔ ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ (Real.exp x) = ψ x := by
  constructor
  · rintro ⟨hsm, hbnd⟩
    have hcont_exp : ContDiff ℝ ∞ (expPullback φ) := by
      rw [← contDiffOn_univ]
      exact hsm.comp Real.contDiff_exp.contDiffOn fun x _ ↦ Real.exp_pos x
    refine ⟨{ toFun := expPullback φ, smooth' := hcont_exp, decay' := fun k n ↦ ?_ }, fun _ ↦ rfl⟩
    obtain ⟨C, hC⟩ := hbnd n k
    refine ⟨C, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, expPullback_def,
      ← eulerHomogOp_iterate_comp_exp_infty n hsm x]
    have hle : |x| ^ k ≤ 1 + |Real.log (Real.exp x)| ^ k := by
      rw [Real.log_exp]; exact le_add_of_nonneg_left zero_le_one
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (hC (Real.exp x) (Real.exp_pos x))
  · rintro ⟨ψ, hψ⟩
    have heq_pos : Set.EqOn φ (fun t ↦ ψ (Real.log t)) (Ioi 0) := fun t ht ↦ by
      dsimp only; rw [← hψ (Real.log t), Real.exp_log ht]
    have hsm : ContDiffOn ℝ ∞ φ (Ioi 0) :=
      ((ψ.smooth ⊤).comp_contDiffOn (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht)).congr
        heq_pos
    refine ⟨hsm, fun m N ↦ ?_⟩
    refine ⟨SchwartzMap.seminorm ℝ 0 m ψ + SchwartzMap.seminorm ℝ N m ψ, fun t ht ↦ ?_⟩
    have hderiv : eulerHomogOp^[m] φ t = iteratedDeriv m ψ (Real.log t) := by
      calc
        eulerHomogOp^[m] φ t = eulerHomogOp^[m] φ (Real.exp (Real.log t)) := by
          rw [Real.exp_log ht]
        _ = iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) (Real.log t) :=
          eulerHomogOp_iterate_comp_exp_infty m hsm (Real.log t)
        _ = iteratedDeriv m ψ (Real.log t) := by
          rw [show (fun u ↦ φ (Real.exp u)) = ψ from funext hψ]
    rw [hderiv, add_mul, one_mul]
    have h0 := ψ.le_seminorm' ℝ 0 m (Real.log t)
    rw [pow_zero, one_mul] at h0
    exact add_le_add h0 (ψ.le_seminorm' ℝ N m (Real.log t))

/-- The zero function satisfies `IsSchwartzBruhatPos`. -/
theorem IsSchwartzBruhatPos.zero : IsSchwartzBruhatPos 0 :=
  (isSchwartzBruhatPos_iff_expPullback_schwartz 0).2 ⟨0, fun _ ↦ rfl⟩

/-- `IsSchwartzBruhatPos` is closed under addition. -/
theorem IsSchwartzBruhatPos.add {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsSchwartzBruhatPos φ₁) (h₂ : IsSchwartzBruhatPos φ₂) :
    IsSchwartzBruhatPos (φ₁ + φ₂) := by
  obtain ⟨ψ₁, hψ₁⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ₁).1 h₁
  obtain ⟨ψ₂, hψ₂⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ₂).1 h₂
  exact (isSchwartzBruhatPos_iff_expPullback_schwartz _).2 ⟨ψ₁ + ψ₂, fun x ↦ by simp [hψ₁ x, hψ₂ x]⟩

/-- `IsSchwartzBruhatPos` is closed under negation. -/
theorem IsSchwartzBruhatPos.neg {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) :
    IsSchwartzBruhatPos (-φ) := by
  obtain ⟨ψ, hψ⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ).1 h
  exact (isSchwartzBruhatPos_iff_expPullback_schwartz _).2 ⟨-ψ, fun x ↦ by simp [hψ x]⟩

/-- `IsSchwartzBruhatPos` is closed under subtraction. -/
theorem IsSchwartzBruhatPos.sub {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsSchwartzBruhatPos φ₁) (h₂ : IsSchwartzBruhatPos φ₂) :
    IsSchwartzBruhatPos (φ₁ - φ₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- `IsSchwartzBruhatPos` is closed under scalar multiplication. -/
theorem IsSchwartzBruhatPos.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] (c : 𝕜) {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) :
    IsSchwartzBruhatPos (c • φ) := by
  obtain ⟨ψ, hψ⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ).1 h
  exact (isSchwartzBruhatPos_iff_expPullback_schwartz _).2 ⟨c • ψ, fun x ↦ by simp [hψ x]⟩

/-- `IsSchwartzBruhatPos` is preserved by `eulerHomogOp`. -/
theorem IsSchwartzBruhatPos.eulerHomogOp {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) :
    IsSchwartzBruhatPos (MeasureTheory.eulerHomogOp φ) := by
  refine ⟨contDiffOn_eulerHomogOp h.1 (by simp), fun m N ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 (m + 1) N
  exact ⟨C, fun t ht ↦ by simpa only [eulerHomogOp_iterate_succ'] using hC t ht⟩

/-- `IsSchwartzBruhatPos` is preserved by `eulerHomogOp^[n]`. -/
theorem IsSchwartzBruhatPos.eulerHomogOp_iterate (n : ℕ) {φ : ℝ → ℂ}
    (h : IsSchwartzBruhatPos φ) :
    IsSchwartzBruhatPos (MeasureTheory.eulerHomogOp^[n] φ) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [eulerHomogOp_iterate_succ]; exact ih.eulerHomogOp

/-- `IsSchwartzBruhatPos` is preserved by positive multiplicative dilations `t ↦ φ (c * t)`. -/
theorem IsSchwartzBruhatPos.comp_mul_left {c : ℝ} (hc : 0 < c) {φ : ℝ → ℂ}
    (h : IsSchwartzBruhatPos φ) : IsSchwartzBruhatPos (fun t ↦ φ (c * t)) := by
  obtain ⟨ψ, hψ⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ).1 h
  refine (isSchwartzBruhatPos_iff_expPullback_schwartz _).2
    ⟨ψ.compSubConstCLM ℂ (-Real.log c), fun x ↦ ?_⟩
  calc
    φ (c * Real.exp x) = φ (Real.exp (Real.log c + x)) := by rw [Real.exp_add, Real.exp_log hc]
    _ = ψ (Real.log c + x) := hψ _
    _ = (ψ.compSubConstCLM ℂ (-Real.log c)) x := by simp [sub_neg_eq_add, add_comm]

/-- `IsSchwartzBruhatPos` is invariant under multiplicative inversion `t ↦ φ t⁻¹`. -/
theorem isSchwartzBruhatPos_comp_inv_iff (φ : ℝ → ℂ) :
    IsSchwartzBruhatPos (fun t ↦ φ t⁻¹) ↔ IsSchwartzBruhatPos φ := by
  suffices key : ∀ g : ℝ → ℂ, IsSchwartzBruhatPos g → IsSchwartzBruhatPos (fun t ↦ g t⁻¹) from
    ⟨fun h ↦ by simpa only [inv_inv] using key (fun t ↦ φ t⁻¹) h, key φ⟩
  intro g hg
  obtain ⟨ψ, hψ⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz g).1 hg
  refine (isSchwartzBruhatPos_iff_expPullback_schwartz _).2
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ, fun x ↦ ?_⟩
  rw [← Real.exp_neg, hψ (-x)]; rfl

end IsSchwartzBruhatPos

section SchwartzBruhatPosType

/-- The Schwartz--Bruhat space $\mathcal{S}(\mathbb{R}_{>0})$ of smooth rapidly log-decaying
complex functions on `(0, ∞)`, canonically extended by `0` on `(-∞, 0]`. -/
structure SchwartzBruhatPos where
  /-- The underlying function `ℝ → ℂ`. Use the `FunLike` coercion. -/
  toFun : ℝ → ℂ
  /-- Smoothness on `(0, ∞)` and rapid decay in logarithmic weights under Euler iterates. -/
  isSchwartzBruhatPos' : IsSchwartzBruhatPos toFun
  /-- Normalization by zero outside `(0, ∞)`. -/
  eq_zero_of_nonpos' : ∀ t : ℝ, t ≤ 0 → toFun t = 0

namespace SchwartzBruhatPos

/-- Function-like coercion from `SchwartzBruhatPos` to `ℝ → ℂ`. -/
instance instFunLike : FunLike SchwartzBruhatPos ℝ ℂ where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

/-- Two elements of `SchwartzBruhatPos` are equal iff they agree on `(0, ∞)`. -/
@[ext]
theorem ext {φ₁ φ₂ : SchwartzBruhatPos}
    (h : ∀ t : ℝ, 0 < t → (φ₁ : ℝ → ℂ) t = φ₂ t) : φ₁ = φ₂ := by
  refine DFunLike.ext φ₁ φ₂ fun t ↦ ?_
  rcases lt_or_ge 0 t with ht | ht
  · exact h t ht
  · exact (φ₁.eq_zero_of_nonpos' t ht).trans (φ₂.eq_zero_of_nonpos' t ht).symm

/-- Every `φ : SchwartzBruhatPos` satisfies `IsSchwartzBruhatPos`. -/
theorem isSchwartzBruhatPos (φ : SchwartzBruhatPos) : IsSchwartzBruhatPos φ :=
  φ.isSchwartzBruhatPos'

/-- Every `φ : SchwartzBruhatPos` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn (φ : SchwartzBruhatPos) : ContDiffOn ℝ ∞ φ (Ioi 0) := φ.isSchwartzBruhatPos'.1

/-- Every `φ : SchwartzBruhatPos` vanishes on `(-∞, 0]`. -/
theorem eq_zero_of_nonpos (φ : SchwartzBruhatPos) {t : ℝ} (ht : t ≤ 0) : φ t = 0 :=
  φ.eq_zero_of_nonpos' t ht

/-- Zero element of `SchwartzBruhatPos`. -/
instance instZero : Zero SchwartzBruhatPos := ⟨⟨0, IsSchwartzBruhatPos.zero, fun _ _ ↦ rfl⟩⟩

/-- `SchwartzBruhatPos` is inhabited by `0`. -/
instance instInhabited : Inhabited SchwartzBruhatPos := ⟨0⟩

/-- Pointwise evaluation of `0 : SchwartzBruhatPos`. -/
instance instIsZeroApply : IsZeroApply SchwartzBruhatPos where

/-- Pointwise negation on `SchwartzBruhatPos`. -/
instance instNeg : Neg SchwartzBruhatPos :=
  ⟨fun φ ↦ ⟨-φ, φ.isSchwartzBruhatPos'.neg, fun t ht ↦
    show -(φ : ℝ → ℂ) t = 0 by rw [φ.eq_zero_of_nonpos ht, neg_zero]⟩⟩

/-- Pointwise evaluation of negation on `SchwartzBruhatPos`. -/
instance instIsNegApply : IsNegApply SchwartzBruhatPos where

/-- Pointwise addition on `SchwartzBruhatPos`. -/
instance instAdd : Add SchwartzBruhatPos :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁ + φ₂, φ₁.isSchwartzBruhatPos'.add φ₂.isSchwartzBruhatPos', fun t ht ↦
    show (φ₁ : ℝ → ℂ) t + φ₂ t = 0 by
      rw [φ₁.eq_zero_of_nonpos ht, φ₂.eq_zero_of_nonpos ht, add_zero]⟩⟩

/-- Pointwise evaluation of addition on `SchwartzBruhatPos`. -/
instance instIsAddApply : IsAddApply SchwartzBruhatPos where

/-- Pointwise subtraction on `SchwartzBruhatPos`. -/
instance instSub : Sub SchwartzBruhatPos :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁ - φ₂, φ₁.isSchwartzBruhatPos'.sub φ₂.isSchwartzBruhatPos', fun t ht ↦
    show (φ₁ : ℝ → ℂ) t - φ₂ t = 0 by
      rw [φ₁.eq_zero_of_nonpos ht, φ₂.eq_zero_of_nonpos ht, sub_zero]⟩⟩

/-- Pointwise evaluation of subtraction on `SchwartzBruhatPos`. -/
instance instIsSubApply : IsSubApply SchwartzBruhatPos where

/-- Scalar action of a normed field `𝕜` commuting with `ℝ` on `SchwartzBruhatPos`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 SchwartzBruhatPos :=
  ⟨fun c φ ↦ ⟨c • (φ : ℝ → ℂ), φ.isSchwartzBruhatPos'.smul c, fun t ht ↦
    show c • (φ : ℝ → ℂ) t = 0 by rw [φ.eq_zero_of_nonpos ht, smul_zero]⟩⟩

/-- Pointwise evaluation of scalar multiplication on `SchwartzBruhatPos`. -/
instance instIsSMulApply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    IsSMulApply 𝕜 SchwartzBruhatPos where

/-- Scalar tower compatibility on `SchwartzBruhatPos`. -/
instance instIsScalarTower {𝕜 𝕜' : Type*}
    [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ]
    [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' ℂ] :
    IsScalarTower 𝕜 𝕜' SchwartzBruhatPos := FunLike.isScalarTower

/-- Natural-number scalar action on `SchwartzBruhatPos`. -/
instance instNSMul : SMul ℕ SchwartzBruhatPos :=
  ⟨fun n φ ↦ ⟨n • (φ : ℝ → ℂ), by
    have heq : n • (φ : ℝ → ℂ) = (n : ℝ) • (φ : ℝ → ℂ) :=
      funext fun t ↦ (Nat.cast_smul_eq_nsmul ℝ n (φ t)).symm
    rw [heq]; exact φ.isSchwartzBruhatPos'.smul (n : ℝ),
    fun t ht ↦ show n • (φ : ℝ → ℂ) t = 0 by rw [φ.eq_zero_of_nonpos ht, smul_zero]⟩⟩

/-- Pointwise evaluation of `ℕ`-scalar multiplication on `SchwartzBruhatPos`. -/
instance instIsSMulApplyNat : IsSMulApply ℕ SchwartzBruhatPos where

/-- Integer scalar action on `SchwartzBruhatPos`. -/
instance instZSMul : SMul ℤ SchwartzBruhatPos :=
  ⟨fun n φ ↦ ⟨n • (φ : ℝ → ℂ), by
    have heq : n • (φ : ℝ → ℂ) = (n : ℝ) • (φ : ℝ → ℂ) :=
      funext fun t ↦ (Int.cast_smul_eq_zsmul ℝ n (φ t)).symm
    rw [heq]; exact φ.isSchwartzBruhatPos'.smul (n : ℝ),
    fun t ht ↦ show n • (φ : ℝ → ℂ) t = 0 by rw [φ.eq_zero_of_nonpos ht, smul_zero]⟩⟩

/-- Pointwise evaluation of `ℤ`-scalar multiplication on `SchwartzBruhatPos`. -/
instance instIsSMulApplyInt : IsSMulApply ℤ SchwartzBruhatPos where

/-- Additive commutative group structure on `SchwartzBruhatPos`. -/
instance instAddCommGroup : AddCommGroup SchwartzBruhatPos :=
  fast_instance% FunLike.addCommGroup

/-- Module structure on `SchwartzBruhatPos` over any normed field `𝕜` commuting with `ℝ`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 SchwartzBruhatPos :=
  fast_instance% FunLike.module

end SchwartzBruhatPos

private lemma schwartzWitness_apply (φ : SchwartzBruhatPos) (x : ℝ) :
    Classical.choose ((isSchwartzBruhatPos_iff_expPullback_schwartz φ).1
      φ.isSchwartzBruhatPos') x = φ (Real.exp x) :=
  (Classical.choose_spec
    ((isSchwartzBruhatPos_iff_expPullback_schwartz φ).1 φ.isSchwartzBruhatPos') x).symm

/-- Canonical $\mathbb{C}$-linear isomorphism `SchwartzBruhatPos ≃ₗ[ℂ] 𝓢(ℝ, ℂ)` induced by
exponential pullback and logarithmic pushforward. -/
noncomputable def schwartzBruhatPosEquivSchwartz : SchwartzBruhatPos ≃ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun φ := Classical.choose
    ((isSchwartzBruhatPos_iff_expPullback_schwartz φ).1 φ.isSchwartzBruhatPos')
  invFun ψ :=
    { toFun := logPushforward ψ
      isSchwartzBruhatPos' := (isSchwartzBruhatPos_iff_expPullback_schwartz _).2
        ⟨ψ, fun x ↦ congrFun (expPullback_logPushforward ψ) x⟩
      eq_zero_of_nonpos' := fun _ ht ↦ logPushforward_apply_of_nonpos ψ ht }
  left_inv φ := by
    ext t ht
    change logPushforward _ t = φ t
    rw [logPushforward_apply_of_pos _ ht, schwartzWitness_apply, Real.exp_log ht]
  right_inv ψ := by
    ext x
    rw [schwartzWitness_apply]
    exact congrFun (expPullback_logPushforward ψ) x
  map_add' φ₁ φ₂ := by
    ext x
    rw [add_apply, schwartzWitness_apply, schwartzWitness_apply, schwartzWitness_apply]
    rfl
  map_smul' c φ := by
    ext x
    rw [RingHom.id_apply, smul_apply, schwartzWitness_apply, schwartzWitness_apply]
    rfl

@[simp]
theorem schwartzBruhatPosEquivSchwartz_apply (φ : SchwartzBruhatPos) (x : ℝ) :
    schwartzBruhatPosEquivSchwartz φ x = φ (Real.exp x) :=
  schwartzWitness_apply φ x

@[simp]
theorem schwartzBruhatPosEquivSchwartz_symm_apply_of_pos (ψ : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    schwartzBruhatPosEquivSchwartz.symm ψ t = ψ (Real.log t) :=
  logPushforward_apply_of_pos ψ ht

@[simp]
theorem schwartzBruhatPosEquivSchwartz_symm_apply_of_nonpos (ψ : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ≤ 0) :
    schwartzBruhatPosEquivSchwartz.symm ψ t = 0 :=
  logPushforward_apply_of_nonpos ψ ht

/-- Unfolding of `schwartzBruhatPosEquivSchwartz.symm` as `logPushforward`. -/
theorem schwartzBruhatPosEquivSchwartz_symm_apply (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    schwartzBruhatPosEquivSchwartz.symm ψ t = logPushforward ψ t := rfl

/-- Canonical family of seminorms on `SchwartzBruhatPos`, given by
`⨆ t : Set.Ioi (0 : ℝ), (1 + |Real.log (t : ℝ)| ^ N) * ‖eulerHomogOp^[m] φ t‖`. -/
noncomputable def schwartzBruhatPosSeminorm (m N : ℕ) (φ : SchwartzBruhatPos) : ℝ :=
  ⨆ t : Set.Ioi (0 : ℝ), (1 + |Real.log (t : ℝ)| ^ N) * ‖eulerHomogOp^[m] φ t‖

/-- Function-level unfolding of `MeasureTheory.schwartzBruhatPosSeminorm`. -/
theorem schwartzBruhatPosSeminorm_def (m N : ℕ) (φ : SchwartzBruhatPos) :
    schwartzBruhatPosSeminorm m N φ =
      ⨆ t : Set.Ioi (0 : ℝ), (1 + |Real.log (t : ℝ)| ^ N) * ‖eulerHomogOp^[m] φ t‖ := rfl

/-- Nonnegativity of `MeasureTheory.schwartzBruhatPosSeminorm`. -/
theorem schwartzBruhatPosSeminorm_nonneg (m N : ℕ) (φ : SchwartzBruhatPos) :
    0 ≤ schwartzBruhatPosSeminorm m N φ :=
  Real.iSup_nonneg fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)

/-- Pointwise bound controlled by `MeasureTheory.schwartzBruhatPosSeminorm`. -/
theorem le_schwartzBruhatPosSeminorm (m N : ℕ) (φ : SchwartzBruhatPos) {t : ℝ} (ht : 0 < t) :
    (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] φ t‖ ≤ schwartzBruhatPosSeminorm m N φ := by
  obtain ⟨C, hC⟩ := φ.isSchwartzBruhatPos'.2 m N
  have hbdd : BddAbove (Set.range fun u : Set.Ioi (0 : ℝ) ↦
      (1 + |Real.log (u : ℝ)| ^ N) * ‖eulerHomogOp^[m] φ u‖) := by
    refine ⟨C, fun _ hu ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hu
    exact hC u u.2
  exact le_ciSup hbdd ⟨t, ht⟩

/-- Upper bound criterion for `MeasureTheory.schwartzBruhatPosSeminorm`. -/
theorem schwartzBruhatPosSeminorm_le_bound (m N : ℕ) (φ : SchwartzBruhatPos) {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] φ t‖ ≤ C) :
    schwartzBruhatPosSeminorm m N φ ≤ C :=
  ciSup_le fun u ↦ hC u u.2

end SchwartzBruhatPosType

/-! ### Forward, Backward, and Two-Sided Semi-Exponential Decay Subspaces -/

section SemiExpDecay

/-- Forward semi-exponential decay on `(0, ∞)`: `φ` satisfies `IsSchwartzBruhatPos` and
`t ^ k * ‖eulerHomogOp^[m] φ t‖` is bounded on `[1, ∞)` for every `m, k : ℕ`. -/
def HasForwardSemiExpDecay (φ : ℝ → ℂ) : Prop :=
  IsSchwartzBruhatPos φ ∧
    ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ k * ‖eulerHomogOp^[m] φ t‖ ≤ C

/-- Definitional unfolding of `MeasureTheory.HasForwardSemiExpDecay`. -/
theorem hasForwardSemiExpDecay_def (φ : ℝ → ℂ) :
    HasForwardSemiExpDecay φ =
      (IsSchwartzBruhatPos φ ∧
        ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ k * ‖eulerHomogOp^[m] φ t‖ ≤ C) := rfl

@[simp, grind =]
theorem hasForwardSemiExpDecay_iff (φ : ℝ → ℂ) :
    HasForwardSemiExpDecay φ ↔
      IsSchwartzBruhatPos φ ∧
        ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ k * ‖eulerHomogOp^[m] φ t‖ ≤ C := Iff.rfl

/-- Backward semi-exponential decay on `(0, ∞)`: `φ` satisfies `IsSchwartzBruhatPos` and
`t ^ (-(k : ℤ)) * ‖eulerHomogOp^[m] φ t‖` is bounded on `(0, 1]` for every `m, k : ℕ`. -/
def HasBackwardSemiExpDecay (φ : ℝ → ℂ) : Prop :=
  IsSchwartzBruhatPos φ ∧
    ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → t ^ (-(k : ℤ)) * ‖eulerHomogOp^[m] φ t‖ ≤ C

/-- Definitional unfolding of `MeasureTheory.HasBackwardSemiExpDecay`. -/
theorem hasBackwardSemiExpDecay_def (φ : ℝ → ℂ) :
    HasBackwardSemiExpDecay φ =
      (IsSchwartzBruhatPos φ ∧
        ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
          t ^ (-(k : ℤ)) * ‖eulerHomogOp^[m] φ t‖ ≤ C) := rfl

@[simp, grind =]
theorem hasBackwardSemiExpDecay_iff (φ : ℝ → ℂ) :
    HasBackwardSemiExpDecay φ ↔
      IsSchwartzBruhatPos φ ∧
        ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
          t ^ (-(k : ℤ)) * ‖eulerHomogOp^[m] φ t‖ ≤ C := Iff.rfl

/-- Two-sided exponential decay on `(0, ∞)`: both forward and backward semi-exponential decay. -/
def HasExpDecayPos (φ : ℝ → ℂ) : Prop :=
  HasForwardSemiExpDecay φ ∧ HasBackwardSemiExpDecay φ

/-- Definitional unfolding of `MeasureTheory.HasExpDecayPos`. -/
theorem hasExpDecayPos_def (φ : ℝ → ℂ) :
    HasExpDecayPos φ = (HasForwardSemiExpDecay φ ∧ HasBackwardSemiExpDecay φ) := rfl

@[simp, grind =]
theorem hasExpDecayPos_iff (φ : ℝ → ℂ) :
    HasExpDecayPos φ ↔ HasForwardSemiExpDecay φ ∧ HasBackwardSemiExpDecay φ := Iff.rfl

private lemma eulerHomogOp_iterate_eq_iteratedDeriv_of_exp {φ : ℝ → ℂ} {ψ : 𝓢(ℝ, ℂ)}
    (hsm : ContDiffOn ℝ ∞ φ (Ioi 0)) (hψ : ∀ x : ℝ, φ (Real.exp x) = ψ x)
    (m : ℕ) (x : ℝ) :
    eulerHomogOp^[m] φ (Real.exp x) = iteratedDeriv m ψ x := by
  rw [eulerHomogOp_iterate_comp_exp_infty m hsm x,
    show (fun u : ℝ ↦ φ (Real.exp u)) = ψ from funext hψ]

private lemma eulerHomogOp_iterate_add_eqOn (m : ℕ) {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : ContDiffOn ℝ ∞ φ₁ (Ioi 0)) (h₂ : ContDiffOn ℝ ∞ φ₂ (Ioi 0)) :
    EqOn (MeasureTheory.eulerHomogOp^[m] (φ₁ + φ₂))
      (MeasureTheory.eulerHomogOp^[m] φ₁ + MeasureTheory.eulerHomogOp^[m] φ₂) (Ioi 0) := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro t ht
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi ih ht,
      eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ, Pi.add_apply]
    exact eulerHomogOp_add
      (((contDiffOn_eulerHomogOp_iterate h₁).differentiableOn (by simp) _ ht).differentiableAt
        (isOpen_Ioi.mem_nhds ht))
      (((contDiffOn_eulerHomogOp_iterate h₂).differentiableOn (by simp) _ ht).differentiableAt
        (isOpen_Ioi.mem_nhds ht))

private lemma hasForwardSemiExpDecay_comp_inv_of_backward {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) : HasForwardSemiExpDecay (fun t ↦ φ t⁻¹) := by
  refine ⟨(isSchwartzBruhatPos_comp_inv_iff φ).2 h.1, fun m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 m k
  refine ⟨C, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [eulerHomogOp_iterate_comp_inv, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul,
    show t ^ k = (t⁻¹) ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]]
  exact hC t⁻¹ (inv_pos.2 ht0) (inv_le_one_of_one_le₀ ht)

private lemma hasBackwardSemiExpDecay_comp_inv_of_forward {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) : HasBackwardSemiExpDecay (fun t ↦ φ t⁻¹) := by
  refine ⟨(isSchwartzBruhatPos_comp_inv_iff φ).2 h.1, fun m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 m k
  refine ⟨C, fun t ht0 ht1 ↦ ?_⟩
  rw [eulerHomogOp_iterate_comp_inv, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, show t ^ (-(k : ℤ)) = (t⁻¹) ^ k by rw [zpow_neg, zpow_natCast, ← inv_pow]]
  exact hC t⁻¹ ((one_le_inv₀ ht0).2 ht1)

/-- Inversion duality: `φ` has backward semi-exponential decay iff `t ↦ φ t⁻¹` has forward
semi-exponential decay. -/
theorem hasBackwardSemiExpDecay_iff_comp_inv (φ : ℝ → ℂ) :
    HasBackwardSemiExpDecay φ ↔ HasForwardSemiExpDecay (fun t ↦ φ t⁻¹) :=
  ⟨hasForwardSemiExpDecay_comp_inv_of_backward,
    fun h ↦ by simpa only [inv_inv] using hasBackwardSemiExpDecay_comp_inv_of_forward h⟩

/-- Dual inversion equivalence: `φ` has forward semi-exponential decay iff `t ↦ φ t⁻¹` has
backward semi-exponential decay. -/
theorem hasForwardSemiExpDecay_iff_comp_inv (φ : ℝ → ℂ) :
    HasForwardSemiExpDecay φ ↔ HasBackwardSemiExpDecay (fun t ↦ φ t⁻¹) := by
  simpa only [inv_inv] using (hasBackwardSemiExpDecay_iff_comp_inv (fun t ↦ φ t⁻¹)).symm

/-- Inversion invariance of two-sided exponential decay on `(0, ∞)`. -/
theorem hasExpDecayPos_iff_comp_inv (φ : ℝ → ℂ) :
    HasExpDecayPos (fun t ↦ φ t⁻¹) ↔ HasExpDecayPos φ := by
  rw [hasExpDecayPos_iff, hasExpDecayPos_iff, ← hasForwardSemiExpDecay_iff_comp_inv,
    ← hasBackwardSemiExpDecay_iff_comp_inv, and_comm]

/-- Exponential-pullback characterization of forward semi-exponential decay on `(0, ∞)`. -/
theorem hasForwardSemiExpDecay_iff_expPullback (φ : ℝ → ℂ) :
    HasForwardSemiExpDecay φ ↔
      ∃ ψ : 𝓢(ℝ, ℂ), (∀ x : ℝ, φ (Real.exp x) = ψ x) ∧
        ∀ m : ℕ, ∀ α : ℝ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
          Real.exp (α * x) * ‖iteratedDeriv m ψ x‖ ≤ C := by
  constructor
  · rintro ⟨hSB, hfwd⟩
    obtain ⟨ψ, hψ⟩ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ).1 hSB
    refine ⟨ψ, hψ, fun m α ↦ ?_⟩
    rcases le_or_gt α 0 with hα | hα
    · refine ⟨SchwartzMap.seminorm ℝ 0 m ψ, fun x hx ↦ ?_⟩
      have hexp : Real.exp (α * x) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hα hx)
      have hnorm : ‖iteratedDeriv m ψ x‖ ≤ SchwartzMap.seminorm ℝ 0 m ψ := by
        simpa using ψ.le_seminorm' ℝ 0 m x
      exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (by simpa using hnorm)
    · obtain ⟨C, hC⟩ := hfwd m ⌈α⌉₊
      refine ⟨C, fun x hx ↦ ?_⟩
      have hexp_le : Real.exp (α * x) ≤ (Real.exp x) ^ ⌈α⌉₊ := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil α) hx)
      rw [← eulerHomogOp_iterate_eq_iteratedDeriv_of_exp hSB.1 hψ m x]
      exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans
        (hC (Real.exp x) (Real.one_le_exp hx))
  · rintro ⟨ψ, hψ, hdec⟩
    have hSB : IsSchwartzBruhatPos φ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ).2 ⟨ψ, hψ⟩
    refine ⟨hSB, fun m k ↦ ?_⟩
    obtain ⟨C, hC⟩ := hdec m (k : ℝ)
    refine ⟨C, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hderiv := eulerHomogOp_iterate_eq_iteratedDeriv_of_exp hSB.1 hψ m (Real.log t)
    rw [Real.exp_log ht0] at hderiv
    rw [hderiv, show t ^ k = Real.exp ((k : ℝ) * Real.log t) by
      rw [Real.exp_nat_mul, Real.exp_log ht0]]
    exact hC (Real.log t) (Real.log_nonneg ht)

private lemma norm_iteratedDeriv_comp_negCLE (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) (x : ℝ) :
    ‖iteratedDeriv m
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ) x‖ =
      ‖iteratedDeriv m ψ (-x)‖ := by
  have h : ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.neg ℝ) ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun u ↦ ψ (-u) := rfl
  rw [h, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Exponential-pullback characterization of backward semi-exponential decay on `(0, ∞)`. -/
theorem hasBackwardSemiExpDecay_iff_expPullback (φ : ℝ → ℂ) :
    HasBackwardSemiExpDecay φ ↔
      ∃ ψ : 𝓢(ℝ, ℂ), (∀ x : ℝ, φ (Real.exp x) = ψ x) ∧
        ∀ m : ℕ, ∀ α : ℝ, ∃ C : ℝ, ∀ x : ℝ, x ≤ 0 →
          Real.exp (α * x) * ‖iteratedDeriv m ψ x‖ ≤ C := by
  rw [hasBackwardSemiExpDecay_iff_comp_inv, hasForwardSemiExpDecay_iff_expPullback]
  constructor
  · rintro ⟨ψ, hψ, hf⟩
    let ψ' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ
    refine ⟨ψ', fun x ↦ by rw [← inv_inv (Real.exp x), ← Real.exp_neg, hψ (-x)]; rfl,
      fun m α ↦ ?_⟩
    obtain ⟨C, hC⟩ := hf m (-α)
    exact ⟨C, fun x hx ↦ by
      rw [norm_iteratedDeriv_comp_negCLE, show α * x = (-α) * (-x) by ring]
      exact hC (-x) (neg_nonneg.2 hx)⟩
  · rintro ⟨ψ, hψ, hb⟩
    let ψ' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ
    refine ⟨ψ', fun x ↦ by rw [← Real.exp_neg, hψ (-x)]; rfl, fun m α ↦ ?_⟩
    obtain ⟨C, hC⟩ := hb m (-α)
    exact ⟨C, fun x hx ↦ by
      rw [norm_iteratedDeriv_comp_negCLE, show α * x = (-α) * (-x) by ring]
      exact hC (-x) (neg_nonpos.2 hx)⟩

/-- Exponential-pullback characterization of two-sided exponential decay on `(0, ∞)`. -/
theorem hasExpDecayPos_iff_expPullback (φ : ℝ → ℂ) :
    HasExpDecayPos φ ↔
      ∃ ψ : 𝓢(ℝ, ℂ), (∀ x : ℝ, φ (Real.exp x) = ψ x) ∧
        ∀ m : ℕ, ∀ α : ℝ, ∃ C : ℝ, ∀ x : ℝ,
          Real.exp (α * x) * ‖iteratedDeriv m ψ x‖ ≤ C := by
  constructor
  · rintro ⟨hfwd, hbwd⟩
    obtain ⟨ψ, hψ, hf⟩ := (hasForwardSemiExpDecay_iff_expPullback φ).1 hfwd
    obtain ⟨ψ', hψ', hb⟩ := (hasBackwardSemiExpDecay_iff_expPullback φ).1 hbwd
    have hψ_eq : ψ' = ψ := SchwartzMap.ext fun x ↦ by rw [← hψ' x, hψ x]
    subst ψ'
    refine ⟨ψ, hψ, fun m α ↦ ?_⟩
    obtain ⟨C₁, hC₁⟩ := hf m α
    obtain ⟨C₂, hC₂⟩ := hb m α
    exact ⟨max C₁ C₂, fun x ↦ (le_total 0 x).elim
      (fun hx ↦ (hC₁ x hx).trans (le_max_left _ _))
      (fun hx ↦ (hC₂ x hx).trans (le_max_right _ _))⟩
  · rintro ⟨ψ, hψ, hdec⟩
    exact ⟨(hasForwardSemiExpDecay_iff_expPullback φ).2
        ⟨ψ, hψ, fun m α ↦ let ⟨C, hC⟩ := hdec m α; ⟨C, fun x _ ↦ hC x⟩⟩,
      (hasBackwardSemiExpDecay_iff_expPullback φ).2
        ⟨ψ, hψ, fun m α ↦ let ⟨C, hC⟩ := hdec m α; ⟨C, fun x _ ↦ hC x⟩⟩⟩

/-- Zero satisfies `HasForwardSemiExpDecay`. -/
theorem HasForwardSemiExpDecay.zero : HasForwardSemiExpDecay 0 :=
  (hasForwardSemiExpDecay_iff_expPullback 0).2 ⟨0, fun _ ↦ rfl, fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

/-- `HasForwardSemiExpDecay` is closed under addition. -/
theorem HasForwardSemiExpDecay.add {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : HasForwardSemiExpDecay φ₁) (h₂ : HasForwardSemiExpDecay φ₂) :
    HasForwardSemiExpDecay (φ₁ + φ₂) := by
  refine ⟨h₁.1.add h₂.1, fun m k ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁.2 m k
  obtain ⟨C₂, hC₂⟩ := h₂.2 m k
  refine ⟨C₁ + C₂, fun t ht ↦ ?_⟩
  rw [eulerHomogOp_iterate_add_eqOn m h₁.1.1 h₂.1.1 (zero_lt_one.trans_le ht), Pi.add_apply]
  calc
    t ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ₁ t + MeasureTheory.eulerHomogOp^[m] φ₂ t‖
      ≤ t ^ k * (‖MeasureTheory.eulerHomogOp^[m] φ₁ t‖ +
          ‖MeasureTheory.eulerHomogOp^[m] φ₂ t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = t ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ₁ t‖ +
        t ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ₂ t‖ := by ring
    _ ≤ C₁ + C₂ := add_le_add (hC₁ t ht) (hC₂ t ht)

/-- `HasForwardSemiExpDecay` is closed under negation. -/
theorem HasForwardSemiExpDecay.neg {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    HasForwardSemiExpDecay (-φ) := by
  refine ⟨h.1.neg, fun m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 m k
  exact ⟨C, fun t ht ↦ by
    simpa only [eulerHomogOp_iterate_neg, Pi.neg_apply, norm_neg] using hC t ht⟩

/-- `HasForwardSemiExpDecay` is closed under subtraction. -/
theorem HasForwardSemiExpDecay.sub {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : HasForwardSemiExpDecay φ₁) (h₂ : HasForwardSemiExpDecay φ₂) :
    HasForwardSemiExpDecay (φ₁ - φ₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- `HasForwardSemiExpDecay` is closed under complex scalar multiplication. -/
theorem HasForwardSemiExpDecay.smul (c : ℂ) {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    HasForwardSemiExpDecay (c • φ) := by
  refine ⟨h.1.smul c, fun m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 m k
  refine ⟨‖c‖ * C, fun t ht ↦ ?_⟩
  rw [eulerHomogOp_iterate_const_smul, Pi.smul_apply, norm_smul,
    show t ^ k * (‖c‖ * ‖MeasureTheory.eulerHomogOp^[m] φ t‖) =
      ‖c‖ * (t ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ t‖) by ring]
  exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c)

/-- `HasForwardSemiExpDecay` is preserved by `eulerHomogOp`. -/
theorem HasForwardSemiExpDecay.eulerHomogOp {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    HasForwardSemiExpDecay (MeasureTheory.eulerHomogOp φ) := by
  refine ⟨h.1.eulerHomogOp, fun m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 (m + 1) k
  exact ⟨C, fun t ht ↦ by simpa only [eulerHomogOp_iterate_succ'] using hC t ht⟩

/-- `HasForwardSemiExpDecay` is preserved by `eulerHomogOp^[n]`. -/
theorem HasForwardSemiExpDecay.eulerHomogOp_iterate (n : ℕ) {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) :
    HasForwardSemiExpDecay (MeasureTheory.eulerHomogOp^[n] φ) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [eulerHomogOp_iterate_succ]; exact ih.eulerHomogOp

/-- `HasForwardSemiExpDecay` is preserved by positive multiplicative dilations `t ↦ φ (c * t)`. -/
theorem HasForwardSemiExpDecay.comp_mul_left {c : ℝ} (hc : 0 < c) {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) : HasForwardSemiExpDecay (fun t ↦ φ (c * t)) := by
  refine ⟨h.1.comp_mul_left hc, fun m k ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h.2 m k
  obtain ⟨C₀, hC₀⟩ := h.1.2 m 0
  refine ⟨(c⁻¹) ^ k * max C₁ (max C₀ 0), fun t ht ↦ ?_⟩
  rw [eulerHomogOp_iterate_comp_mul_left]
  rcases le_total 1 (c * t) with hct | hct
  · have hctk : t ^ k = (c⁻¹) ^ k * (c * t) ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    calc
      t ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ (c * t)‖
        = (c⁻¹) ^ k * ((c * t) ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ (c * t)‖) := by
          rw [hctk, mul_assoc]
      _ ≤ (c⁻¹) ^ k * C₁ := mul_le_mul_of_nonneg_left (hC₁ (c * t) hct) (by positivity)
      _ ≤ (c⁻¹) ^ k * max C₁ (max C₀ 0) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have h2 := hC₀ (c * t) (mul_pos hc (zero_lt_one.trans_le ht))
    rw [pow_zero] at h2
    have hbound0 : ‖MeasureTheory.eulerHomogOp^[m] φ (c * t)‖ ≤ C₀ := by
      linarith [norm_nonneg (MeasureTheory.eulerHomogOp^[m] φ (c * t)), h2]
    have htc : t ≤ c⁻¹ := calc
      t = c⁻¹ * (c * t) := (inv_mul_cancel_left₀ hc.ne' t).symm
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hct (inv_pos.2 hc).le
      _ = c⁻¹ := mul_one _
    calc
      t ^ k * ‖MeasureTheory.eulerHomogOp^[m] φ (c * t)‖
        ≤ (c⁻¹) ^ k * max C₀ 0 :=
          mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans ht) htc k)
            (hbound0.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ ≤ (c⁻¹) ^ k * max C₁ (max C₀ 0) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- Zero satisfies `HasBackwardSemiExpDecay`. -/
theorem HasBackwardSemiExpDecay.zero : HasBackwardSemiExpDecay 0 :=
  (hasBackwardSemiExpDecay_iff_comp_inv 0).2 HasForwardSemiExpDecay.zero

/-- `HasBackwardSemiExpDecay` is closed under addition. -/
theorem HasBackwardSemiExpDecay.add {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : HasBackwardSemiExpDecay φ₁) (h₂ : HasBackwardSemiExpDecay φ₂) :
    HasBackwardSemiExpDecay (φ₁ + φ₂) :=
  (hasBackwardSemiExpDecay_iff_comp_inv _).2 <|
    ((hasBackwardSemiExpDecay_iff_comp_inv φ₁).1 h₁).add
      ((hasBackwardSemiExpDecay_iff_comp_inv φ₂).1 h₂)

/-- `HasBackwardSemiExpDecay` is closed under negation. -/
theorem HasBackwardSemiExpDecay.neg {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    HasBackwardSemiExpDecay (-φ) :=
  (hasBackwardSemiExpDecay_iff_comp_inv _).2 ((hasBackwardSemiExpDecay_iff_comp_inv φ).1 h).neg

/-- `HasBackwardSemiExpDecay` is closed under subtraction. -/
theorem HasBackwardSemiExpDecay.sub {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : HasBackwardSemiExpDecay φ₁) (h₂ : HasBackwardSemiExpDecay φ₂) :
    HasBackwardSemiExpDecay (φ₁ - φ₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- `HasBackwardSemiExpDecay` is closed under complex scalar multiplication. -/
theorem HasBackwardSemiExpDecay.smul (c : ℂ) {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    HasBackwardSemiExpDecay (c • φ) :=
  (hasBackwardSemiExpDecay_iff_comp_inv _).2 (((hasBackwardSemiExpDecay_iff_comp_inv φ).1 h).smul c)

/-- `HasBackwardSemiExpDecay` is preserved by `eulerHomogOp`. -/
theorem HasBackwardSemiExpDecay.eulerHomogOp {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    HasBackwardSemiExpDecay (MeasureTheory.eulerHomogOp φ) := by
  refine ⟨h.1.eulerHomogOp, fun m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 (m + 1) k
  exact ⟨C, fun t ht0 ht1 ↦ by simpa only [eulerHomogOp_iterate_succ'] using hC t ht0 ht1⟩

/-- `HasBackwardSemiExpDecay` is preserved by `eulerHomogOp^[n]`. -/
theorem HasBackwardSemiExpDecay.eulerHomogOp_iterate (n : ℕ) {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) :
    HasBackwardSemiExpDecay (MeasureTheory.eulerHomogOp^[n] φ) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [eulerHomogOp_iterate_succ]; exact ih.eulerHomogOp

/-- `HasBackwardSemiExpDecay` is preserved by positive multiplicative dilations `t ↦ φ (c * t)`. -/
theorem HasBackwardSemiExpDecay.comp_mul_left {c : ℝ} (hc : 0 < c) {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) : HasBackwardSemiExpDecay (fun t ↦ φ (c * t)) := by
  rw [hasBackwardSemiExpDecay_iff_comp_inv]
  have heq : (fun t : ℝ ↦ φ (c⁻¹ * t)⁻¹) = fun t : ℝ ↦ φ (c * t⁻¹) := by
    ext t; rw [mul_inv, inv_inv]
  exact heq ▸ (((hasBackwardSemiExpDecay_iff_comp_inv φ).1 h).comp_mul_left (inv_pos.2 hc))

/-- Zero satisfies `HasExpDecayPos`. -/
theorem HasExpDecayPos.zero : HasExpDecayPos 0 :=
  ⟨HasForwardSemiExpDecay.zero, HasBackwardSemiExpDecay.zero⟩

/-- `HasExpDecayPos` is closed under addition. -/
theorem HasExpDecayPos.add {φ₁ φ₂ : ℝ → ℂ} (h₁ : HasExpDecayPos φ₁) (h₂ : HasExpDecayPos φ₂) :
    HasExpDecayPos (φ₁ + φ₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- `HasExpDecayPos` is closed under negation. -/
theorem HasExpDecayPos.neg {φ : ℝ → ℂ} (h : HasExpDecayPos φ) : HasExpDecayPos (-φ) :=
  ⟨h.1.neg, h.2.neg⟩

/-- `HasExpDecayPos` is closed under subtraction. -/
theorem HasExpDecayPos.sub {φ₁ φ₂ : ℝ → ℂ} (h₁ : HasExpDecayPos φ₁) (h₂ : HasExpDecayPos φ₂) :
    HasExpDecayPos (φ₁ - φ₂) := ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

/-- `HasExpDecayPos` is closed under complex scalar multiplication. -/
theorem HasExpDecayPos.smul (c : ℂ) {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    HasExpDecayPos (c • φ) := ⟨h.1.smul c, h.2.smul c⟩

/-- `HasExpDecayPos` is preserved by `eulerHomogOp`. -/
theorem HasExpDecayPos.eulerHomogOp {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    HasExpDecayPos (MeasureTheory.eulerHomogOp φ) := ⟨h.1.eulerHomogOp, h.2.eulerHomogOp⟩

/-- `HasExpDecayPos` is preserved by `eulerHomogOp^[n]`. -/
theorem HasExpDecayPos.eulerHomogOp_iterate (n : ℕ) {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    HasExpDecayPos (MeasureTheory.eulerHomogOp^[n] φ) :=
  ⟨h.1.eulerHomogOp_iterate n, h.2.eulerHomogOp_iterate n⟩

/-- `HasExpDecayPos` is preserved by positive multiplicative dilations `t ↦ φ (c * t)`. -/
theorem HasExpDecayPos.comp_mul_left {c : ℝ} (hc : 0 < c) {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    HasExpDecayPos (fun t ↦ φ (c * t)) := ⟨h.1.comp_mul_left hc, h.2.comp_mul_left hc⟩

/-- `HasExpDecayPos` is preserved by multiplicative inversion `t ↦ φ t⁻¹`. -/
theorem HasExpDecayPos.comp_inv {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    HasExpDecayPos (fun t ↦ φ t⁻¹) := (hasExpDecayPos_iff_comp_inv φ).2 h

/-- Complex submodule of `SchwartzBruhatPos` functions with forward semi-exponential decay. -/
def forwardSemiExpDecaySubmodule : Submodule ℂ SchwartzBruhatPos where
  carrier := {φ : SchwartzBruhatPos | HasForwardSemiExpDecay φ}
  zero_mem' := HasForwardSemiExpDecay.zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_forwardSemiExpDecaySubmodule_iff {φ : SchwartzBruhatPos} :
    φ ∈ forwardSemiExpDecaySubmodule ↔ HasForwardSemiExpDecay φ := Iff.rfl

/-- Complex submodule of `SchwartzBruhatPos` functions with backward semi-exponential decay. -/
def backwardSemiExpDecaySubmodule : Submodule ℂ SchwartzBruhatPos where
  carrier := {φ : SchwartzBruhatPos | HasBackwardSemiExpDecay φ}
  zero_mem' := HasBackwardSemiExpDecay.zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_backwardSemiExpDecaySubmodule_iff {φ : SchwartzBruhatPos} :
    φ ∈ backwardSemiExpDecaySubmodule ↔ HasBackwardSemiExpDecay φ := Iff.rfl

/-- Complex submodule of `SchwartzBruhatPos` functions with two-sided exponential decay. -/
def expDecayPosSubmodule : Submodule ℂ SchwartzBruhatPos where
  carrier := {φ : SchwartzBruhatPos | HasExpDecayPos φ}
  zero_mem' := HasExpDecayPos.zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_expDecayPosSubmodule_iff {φ : SchwartzBruhatPos} :
    φ ∈ expDecayPosSubmodule ↔ HasExpDecayPos φ := Iff.rfl

/-- `expDecayPosSubmodule` equals the intersection of the forward and backward submodules. -/
theorem expDecayPosSubmodule_eq_inf :
    expDecayPosSubmodule = forwardSemiExpDecaySubmodule ⊓ backwardSemiExpDecaySubmodule := by
  ext φ; simp [hasExpDecayPos_iff]

end SemiExpDecay

section SchwartzSupportedPos

private noncomputable def schwartzEulerOp (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) (SchwartzMap.derivCLM ℂ ℂ ψ)

private lemma schwartzEulerOp_apply (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    schwartzEulerOp ψ t = eulerHomogOp (ψ : ℝ → ℂ) t := by
  rw [schwartzEulerOp, SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
    SchwartzMap.derivCLM_apply, eulerHomogOp_apply, Complex.real_smul]; rfl

private lemma schwartzEulerOp_iterate_apply (m : ℕ) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (schwartzEulerOp^[m] ψ) t = eulerHomogOp^[m] (ψ : ℝ → ℂ) t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    have hfun : ((schwartzEulerOp^[m] ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = eulerHomogOp^[m] (ψ : ℝ → ℂ) :=
      funext ih
    rw [Function.iterate_succ_apply', eulerHomogOp_iterate_succ, schwartzEulerOp_apply, hfun]

private lemma deriv_eq_zero_of_eq_zero_Iic (ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ t : ℝ, t ≤ 0 → ψ t = 0) {t : ℝ} (ht : t ≤ 0) : deriv ψ t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hloc : (ψ : ℝ → ℂ) =ᶠ[𝓝 t] 0 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ hψ x (le_of_lt hx)
    simp [hloc.deriv_eq]
  · have ht1 : Tendsto (deriv (ψ : ℝ → ℂ)) (𝓝[<] 0) (𝓝 (deriv (ψ : ℝ → ℂ) 0)) :=
      (SchwartzMap.derivCLM ℂ ℂ ψ).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (ψ : ℝ → ℂ)) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hloc : (ψ : ℝ → ℂ) =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy ↦ hψ y (le_of_lt hy)
      simp [hloc.deriv_eq]
    exact tendsto_nhds_unique ht1 ht2

private lemma schwartzEulerOp_iterate_eq_zero_Iic (m : ℕ) (ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ t : ℝ, t ≤ 0 → ψ t = 0) : ∀ t : ℝ, t ≤ 0 → (schwartzEulerOp^[m] ψ) t = 0 := by
  induction m with
  | zero => exact hψ
  | succ m ih =>
    intro t ht
    rw [Function.iterate_succ_apply', schwartzEulerOp_apply, eulerHomogOp_apply,
      deriv_eq_zero_of_eq_zero_Iic (schwartzEulerOp^[m] ψ) ih ht, smul_zero]

private lemma norm_le_const_mul_pow_of_eq_zero_Iic (k : ℕ) :
    ∀ ψ : 𝓢(ℝ, ℂ), (∀ t : ℝ, t ≤ 0 → ψ t = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ‖ψ t‖ ≤ C * t ^ k := by
  induction k with
  | zero =>
    intro ψ _
    exact ⟨SchwartzMap.seminorm ℝ 0 0 ψ, apply_nonneg _ _,
      fun t _ _ ↦ by simpa using ψ.norm_le_seminorm ℝ t⟩
  | succ k ih =>
    intro ψ hψ
    obtain ⟨C, hC0, hC⟩ := ih (SchwartzMap.derivCLM ℂ ℂ ψ) fun t ht ↦
      deriv_eq_zero_of_eq_zero_Iic ψ hψ ht
    refine ⟨C, hC0, fun t ht0 ht1 ↦ ?_⟩
    have hderiv_bound : ∀ u ∈ Icc (0 : ℝ) t, ‖deriv (ψ : ℝ → ℂ) u‖ ≤ C * t ^ k := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [deriv_eq_zero_of_eq_zero_Iic ψ hψ le_rfl, norm_zero]
        exact mul_nonneg hC0 (pow_nonneg ht0.le k)
      · exact (hC u hu0 (hu.2.trans ht1)).trans (by gcongr; exact hu.2)
    have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (ψ.hasDerivAt u).hasDerivWithinAt) hderiv_bound (convex_Icc 0 t)
      ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩
    rw [hψ 0 le_rfl, sub_zero, sub_zero, Real.norm_of_nonneg ht0.le] at hmvi
    simpa [pow_succ, mul_assoc] using hmvi

/-- Every Schwartz function `ψ : 𝓢(ℝ, ℂ)` vanishing on `(-∞, 0]` belongs to `HasExpDecayPos`. -/
theorem hasExpDecayPos_of_schwartz_eq_zero_Iic (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ t : ℝ, t ≤ 0 → ψ t = 0) :
    HasExpDecayPos (ψ : ℝ → ℂ) := by
  have hbwd : ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      t ^ (-(k : ℤ)) * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ ≤ C := by
    intro m k
    obtain ⟨C, _, hC⟩ := norm_le_const_mul_pow_of_eq_zero_Iic k (schwartzEulerOp^[m] ψ)
      (schwartzEulerOp_iterate_eq_zero_Iic m ψ hψ)
    refine ⟨C, fun t ht0 ht1 ↦ ?_⟩
    rw [← schwartzEulerOp_iterate_apply m ψ t, zpow_neg, zpow_natCast]
    calc
      (t ^ k)⁻¹ * ‖(schwartzEulerOp^[m] ψ) t‖ ≤ (t ^ k)⁻¹ * (C * t ^ k) :=
        mul_le_mul_of_nonneg_left (hC t ht0 ht1) (by positivity)
      _ = C := by rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero k ht0.ne'), mul_one]
  have hfwd : ∀ m k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      t ^ k * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ ≤ C := fun m k ↦
    ⟨SchwartzMap.seminorm ℝ k 0 (schwartzEulerOp^[m] ψ), fun t ht ↦ by
      rw [← schwartzEulerOp_iterate_apply m ψ t]
      have hnorm := (schwartzEulerOp^[m] ψ).le_seminorm' ℝ k 0 t
      simpa [abs_of_nonneg (zero_le_one.trans ht)] using hnorm⟩
  have hSB : IsSchwartzBruhatPos (ψ : ℝ → ℂ) := by
    refine ⟨(ψ.smooth ⊤).contDiffOn, fun m N ↦ ?_⟩
    obtain ⟨C₀, hC₀⟩ := hbwd m 0
    obtain ⟨C_N, hC_N⟩ := hbwd m N
    let C_top := SchwartzMap.seminorm ℝ 0 0 (schwartzEulerOp^[m] ψ) +
      SchwartzMap.seminorm ℝ N 0 (schwartzEulerOp^[m] ψ)
    refine ⟨max (C₀ + C_N) C_top, fun t ht0 ↦ ?_⟩
    rcases le_or_gt t 1 with ht1 | ht1
    · have hlog_le : |Real.log t| ≤ t⁻¹ := by
        rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1), ← Real.log_inv]
        exact (Real.log_le_sub_one_of_pos (inv_pos.2 ht0)).trans (by linarith)
      have hlog_pow : |Real.log t| ^ N ≤ t ^ (-(N : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hlog_le N
      have hbound0 : ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ ≤ C₀ := by simpa using hC₀ t ht0 ht1
      calc
        (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖
          ≤ (1 + t ^ (-(N : ℤ))) * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ := by gcongr
        _ = ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ +
            t ^ (-(N : ℤ)) * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ := by ring
        _ ≤ C₀ + C_N := add_le_add hbound0 (hC_N t ht0 ht1)
        _ ≤ max (C₀ + C_N) C_top := le_max_left _ _
    · have hlog_pow : |Real.log t| ^ N ≤ |t| ^ N := by
        rw [abs_of_pos ht0]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ N
        rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
        exact (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
      have h0 := (schwartzEulerOp^[m] ψ).le_seminorm' ℝ 0 0 t
      have hN := (schwartzEulerOp^[m] ψ).le_seminorm' ℝ N 0 t
      rw [pow_zero, one_mul, iteratedDeriv_zero, schwartzEulerOp_iterate_apply] at h0
      rw [iteratedDeriv_zero, schwartzEulerOp_iterate_apply] at hN
      calc
        (1 + |Real.log t| ^ N) * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖
          ≤ (1 + |t| ^ N) * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ := by gcongr
        _ = ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ +
            |t| ^ N * ‖eulerHomogOp^[m] (ψ : ℝ → ℂ) t‖ := by ring
        _ ≤ C_top := add_le_add h0 hN
        _ ≤ max (C₀ + C_N) C_top := le_max_right _ _
  exact ⟨⟨hSB, hfwd⟩, ⟨hSB, hbwd⟩⟩

end SchwartzSupportedPos

/-! ### Non-Vacuity and Strict-Inclusion Witnesses -/

section Witnesses

private lemma one_add_pow_mul_exp_neg_le (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ d * Real.exp (-y) ≤ 2 ^ d * (1 + (d.factorial : ℝ)) := by
  have h1y : (1 + y) ^ d ≤ 2 ^ d * (1 + y ^ d) := by
    have hle : 1 + y ≤ 2 * max 1 y := by
      rcases le_total 1 y with h | h <;> simp [h] <;> linarith
    calc
      (1 + y) ^ d ≤ (2 * max 1 y) ^ d := pow_le_pow_left₀ (by positivity) hle d
      _ = 2 ^ d * (max 1 y) ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d * (1 + y ^ d) := by
          gcongr
          rcases le_total 1 y with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
          · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (pow_nonneg hy d)
  have hexp1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hy)
  have hexp2 : y ^ d * Real.exp (-y) ≤ (d.factorial : ℝ) := by
    have hdiv := Real.pow_div_factorial_le_exp y hy d
    rw [div_le_iff₀ (by positivity)] at hdiv
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
    linarith [mul_comm (d.factorial : ℝ) (Real.exp y)]
  calc
    (1 + y) ^ d * Real.exp (-y) ≤ 2 ^ d * (1 + y ^ d) * Real.exp (-y) := by gcongr
    _ = 2 ^ d * (Real.exp (-y) + y ^ d * Real.exp (-y)) := by ring
    _ ≤ 2 ^ d * (1 + (d.factorial : ℝ)) := by gcongr

private lemma ofReal_iteratedDeriv_eq {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ (g u : ℂ)) x = Complex.ofReal (iteratedDeriv n g x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun u : ℝ ↦ (g u : ℂ)) =
        fun u : ℝ ↦ Complex.ofReal (iteratedDeriv n g u) := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv n g) x :=
      (hg.differentiable_iteratedDeriv n (mod_cast ENat.natCast_lt_top n)) x
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

private lemma abs_iteratedDeriv_exp_le_of_step {h W : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hW : ∀ x : ℝ, 1 ≤ W x) {M k : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i < M, ∀ x : ℝ, |iteratedDeriv (i + 1) h x| ≤ B * W x ^ k) :
    ∀ m ≤ M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, |iteratedDeriv m (fun u : ℝ ↦ Real.exp (h u)) x| ≤
        C * W x ^ (m * k) * Real.exp (h x) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ⟨1, zero_le_one, fun x ↦ by simp [abs_of_pos (Real.exp_pos _)]⟩
    | succ m =>
      have hderiv_eq : deriv (fun u : ℝ ↦ Real.exp (h u)) =
          deriv h * fun u : ℝ ↦ Real.exp (h u) := by
        ext u
        have hhd := ((Real.hasDerivAt_exp (h u)).comp u
          ((hh.differentiable (by simp)) u).hasDerivAt).deriv
        change deriv (fun v : ℝ ↦ Real.exp (h v)) u = Real.exp (h u) * deriv h u at hhd
        rw [Pi.mul_apply, hhd, mul_comm]
      have hex (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (i ≤ m → ∀ x : ℝ,
          |iteratedDeriv (m - i) (fun u : ℝ ↦ Real.exp (h u)) x| ≤
            C * W x ^ ((m - i) * k) * Real.exp (h x)) :=
        if hi : i ≤ m then
          let ⟨C, hC0, hC⟩ := ih (m - i) (by omega) (by omega)
          ⟨C, hC0, fun _ ↦ hC⟩
        else ⟨0, le_rfl, fun h' ↦ absurd h' hi⟩
      choose C_sub hC_sub0 hC_sub using hex
      refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B * C_sub i,
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (hC_sub0 i),
        fun x ↦ ?_⟩
      have hderiv_smooth : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hh).2
      rw [iteratedDeriv_succ', hderiv_eq,
        iteratedDeriv_mul (hderiv_smooth.contDiffAt.of_le (mod_cast le_top))
          (hh.exp.contDiffAt.of_le (mod_cast le_top)),
        Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi_mem ↦ ?_)
      have hi : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
      have hCi0 : 0 ≤ C_sub i := hC_sub0 i
      have hW0 : 0 ≤ W x := zero_le_one.trans (hW x)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← iteratedDeriv_succ']
      calc
        (m.choose i : ℝ) * |iteratedDeriv (i + 1) h x| *
            |iteratedDeriv (m - i) (fun u : ℝ ↦ Real.exp (h u)) x|
          ≤ (m.choose i : ℝ) * (B * W x ^ k) *
              (C_sub i * W x ^ ((m - i) * k) * Real.exp (h x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB i (by omega) x) (Nat.cast_nonneg _))
              (hC_sub i hi x) (abs_nonneg _) (by positivity)
        _ = (m.choose i : ℝ) * B * C_sub i * W x ^ (k + (m - i) * k) * Real.exp (h x) := by
            rw [pow_add]; ring
        _ ≤ (m.choose i : ℝ) * B * C_sub i * W x ^ ((m + 1) * k) * Real.exp (h x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (hW x) (by nlinarith [Nat.sub_le m i]))
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (hC_sub0 i)))
              (Real.exp_pos _).le

private lemma abs_iteratedDeriv_exp_temperate {h : ℝ → ℝ} (hh : h.HasTemperateGrowth) (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x : ℝ, |iteratedDeriv m (fun u : ℝ ↦ Real.exp (h u)) x| ≤
        C * (1 + |x|) ^ d * Real.exp (h x) := by
  obtain ⟨k, B, hB0, hB⟩ := hh.norm_iteratedFDeriv_le_uniform m
  obtain ⟨C, hC0, hC⟩ := abs_iteratedDeriv_exp_le_of_step hh.1
    (fun x ↦ le_add_of_nonneg_right (abs_nonneg x)) hB0
    (fun i hi x ↦ by
      simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        hB (i + 1) (Nat.succ_le_of_lt hi) x)
    m le_rfl
  exact ⟨m * k, C, hC0, hC⟩

private lemma exp_schwartz_exists {h : ℝ → ℝ} (hh : h.HasTemperateGrowth)
    (M : ℝ) (hdom : ∀ x : ℝ, h x ≤ M - |x|) :
    ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, ψ x = (Real.exp (h x) : ℂ) := by
  refine ⟨{
    toFun := fun x ↦ (Real.exp (h x) : ℂ)
    smooth' := Complex.ofRealCLM.contDiff.comp hh.1.exp
    decay' := fun k n ↦ ?_
  }, fun _ ↦ rfl⟩
  obtain ⟨d, C, hC0, hC⟩ := abs_iteratedDeriv_exp_temperate hh n
  refine ⟨C * Real.exp M * (2 ^ (k + d) * (1 + ((k + d).factorial : ℝ))), fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ofReal_iteratedDeriv_eq hh.1.exp n x,
    Complex.norm_real, Real.norm_eq_abs]
  have hexp_le : Real.exp (h x) ≤ Real.exp M * Real.exp (-|x|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hdom x])
  have h1x : |x| ^ k ≤ (1 + |x|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) k
  have hpos : 0 ≤ C * (1 + |x|) ^ k * (1 + |x|) ^ d :=
    mul_nonneg (mul_nonneg hC0 (pow_nonneg (by positivity) k)) (pow_nonneg (by positivity) d)
  calc
    |x| ^ k * |iteratedDeriv n (fun u : ℝ ↦ Real.exp (h u)) x|
      ≤ (1 + |x|) ^ k * (C * (1 + |x|) ^ d * Real.exp (h x)) :=
        mul_le_mul h1x (hC x) (abs_nonneg _) (by positivity)
    _ = C * (1 + |x|) ^ k * (1 + |x|) ^ d * Real.exp (h x) := by ring
    _ ≤ C * (1 + |x|) ^ k * (1 + |x|) ^ d * (Real.exp M * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left hexp_le hpos
    _ = C * Real.exp M * ((1 + |x|) ^ (k + d) * Real.exp (-|x|)) := by rw [pow_add]; ring
    _ ≤ C * Real.exp M * (2 ^ (k + d) * (1 + ((k + d).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le (k + d) (abs_nonneg x))
          (mul_nonneg hC0 (Real.exp_pos M).le)

private lemma exp_neg_sqrt_schwartz_exists :
    ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, ψ x = (Real.exp (-Real.sqrt (1 + x ^ 2)) : ℂ) := by
  have heq : (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) = fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    ext x; rw [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  exact exp_schwartz_exists
    (heq ▸ Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (1 / 2)).neg 0 fun x ↦ by
      have hsqrt : |x| ≤ Real.sqrt (1 + x ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      linarith

private lemma exp_neg_sq_schwartz_exists :
    ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, ψ x = (Real.exp (-x ^ 2) : ℂ) :=
  exp_schwartz_exists (by fun_prop) 1 fun x ↦ by nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Concrete non-vacuity witness: `t ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)` satisfies
`HasExpDecayPos`. -/
theorem hasExpDecayPos_exp_neg_log_sq :
    HasExpDecayPos (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) := by
  obtain ⟨ψ, hψ⟩ := exp_neg_sq_schwartz_exists
  refine (hasExpDecayPos_iff_expPullback _).2 ⟨ψ, fun x ↦ by rw [Real.log_exp, hψ x],
    fun m α ↦ ?_⟩
  obtain ⟨d, C, hC0, hC⟩ := abs_iteratedDeriv_exp_temperate
    (by fun_prop : Function.HasTemperateGrowth fun x : ℝ ↦ -x ^ 2) m
  have hfun : (ψ : ℝ → ℂ) = fun u : ℝ ↦ (Real.exp (-u ^ 2) : ℂ) := funext hψ
  refine ⟨C * Real.exp (α ^ 2 / 2) * (2 ^ d * (2 ^ d * (1 + (d.factorial : ℝ)))), fun x ↦ ?_⟩
  rw [hfun, ofReal_iteratedDeriv_eq (by fun_prop) m x, Complex.norm_real, Real.norm_eq_abs]
  have hexp_half : Real.exp (α * x) * Real.exp (-x ^ 2) ≤
      Real.exp (α ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [sq_nonneg (x - α)])
  have h1x : (1 + |x|) ^ d ≤ 2 ^ d * (1 + x ^ 2 / 2) ^ d := by
    have hle : 1 + |x| ≤ 2 * (1 + x ^ 2 / 2) := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc
      (1 + |x|) ^ d ≤ (2 * (1 + x ^ 2 / 2)) ^ d := pow_le_pow_left₀ (by positivity) hle d
      _ = 2 ^ d * (1 + x ^ 2 / 2) ^ d := mul_pow _ _ _
  calc
    Real.exp (α * x) * |iteratedDeriv m (fun u : ℝ ↦ Real.exp (-u ^ 2)) x|
      ≤ Real.exp (α * x) * (C * (1 + |x|) ^ d * Real.exp (-x ^ 2)) :=
        mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le
    _ = C * (1 + |x|) ^ d * (Real.exp (α * x) * Real.exp (-x ^ 2)) := by ring
    _ ≤ C * (2 ^ d * (1 + x ^ 2 / 2) ^ d) * (Real.exp (α ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1x hC0) hexp_half (by positivity) (by positivity)
    _ = C * Real.exp (α ^ 2 / 2) * (2 ^ d * ((1 + x ^ 2 / 2) ^ d * Real.exp (-(x ^ 2 / 2)))) := by
        ring
    _ ≤ C * Real.exp (α ^ 2 / 2) * (2 ^ d * (2 ^ d * (1 + (d.factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le d (by positivity)) (by positivity))
          (mul_nonneg hC0 (Real.exp_pos _).le)

/-- Non-triviality witness: there exists `φ ∈ expDecayPosSubmodule` with `φ 1 ≠ 0`. -/
theorem exists_hasExpDecayPos_ne_zero :
    ∃ φ : SchwartzBruhatPos, φ ∈ expDecayPosSubmodule ∧ φ 1 ≠ 0 := by
  let φ : SchwartzBruhatPos :=
    { toFun := logPushforward (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ))
      isSchwartzBruhatPos' := by
        obtain ⟨ψ, hψ⟩ := exp_neg_sq_schwartz_exists
        exact (isSchwartzBruhatPos_iff_expPullback_schwartz _).2
          ⟨ψ, fun x ↦ by rw [logPushforward_apply_of_pos _ (Real.exp_pos x), Real.log_exp, hψ x]⟩
      eq_zero_of_nonpos' := fun _ ht ↦ logPushforward_apply_of_nonpos _ ht }
  have hdecay : HasExpDecayPos (φ : ℝ → ℂ) := by
    obtain ⟨ψ, hψ, hdec⟩ := (hasExpDecayPos_iff_expPullback _).1 hasExpDecayPos_exp_neg_log_sq
    refine (hasExpDecayPos_iff_expPullback _).2 ⟨ψ, fun x ↦ ?_, hdec⟩
    change logPushforward (fun u : ℝ ↦ (Real.exp (-u ^ 2) : ℂ)) (Real.exp x) = ψ x
    rw [logPushforward_apply_of_pos _ (Real.exp_pos x), Real.log_exp, ← hψ x, Real.log_exp]
  refine ⟨φ, hdecay, ?_⟩
  change logPushforward (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ)) 1 ≠ 0
  rw [logPushforward_apply_of_pos _ zero_lt_one]
  norm_num

private lemma exp_neg_exp_hasTemperateGrowth_and_deriv_le :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (Real.exp (-Real.exp x) : ℂ)) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x : ℝ, |iteratedDeriv m (fun u : ℝ ↦ Real.exp (-Real.exp u)) x| ≤
          C * (1 + Real.exp x) ^ m * Real.exp (-Real.exp x) := by
  have hg_smooth : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (-Real.exp u)) := Real.contDiff_exp.neg.exp
  have hpow_bd (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, |iteratedDeriv m (fun u : ℝ ↦ Real.exp (-Real.exp u)) x| ≤
        C * (1 + Real.exp x) ^ m * Real.exp (-Real.exp x) := by
    simpa [mul_one] using abs_iteratedDeriv_exp_le_of_step Real.contDiff_exp.neg
      (fun x ↦ le_add_of_nonneg_right (Real.exp_pos x).le) (k := 1) zero_le_one
      (fun i _ x ↦ by
        change |iteratedDeriv (i + 1) (-Real.exp) x| ≤ 1 * (1 + Real.exp x) ^ 1
        rw [iteratedDeriv_neg, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
          abs_neg, abs_of_pos (Real.exp_pos x), pow_one, one_mul]
        exact le_add_of_nonneg_left zero_le_one)
      m le_rfl
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp hg_smooth, fun n ↦ ?_⟩, hpow_bd⟩
  obtain ⟨C, hC0, hC⟩ := hpow_bd n
  refine ⟨0, C * (2 ^ n * (1 + (n.factorial : ℝ))), fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ofReal_iteratedDeriv_eq hg_smooth n x,
    Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
  exact le_trans (by simpa [mul_assoc] using hC x)
    (mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le n (Real.exp_pos x).le) hC0)

/-- Strict inclusion `HasExpDecayPos ⊂ HasForwardSemiExpDecay`. -/
theorem exists_forwardSemiExpDecay_not_backward :
    ∃ φ : ℝ → ℂ, HasForwardSemiExpDecay φ ∧ ¬ HasBackwardSemiExpDecay φ := by
  let φ : ℝ → ℂ := fun t ↦ (Real.exp (-t - Real.sqrt (1 + (Real.log t) ^ 2)) : ℂ)
  obtain ⟨ψ₄, hψ₄⟩ := exp_neg_sqrt_schwartz_exists
  let g₁ : ℝ → ℂ := fun x ↦ (Real.exp (-Real.exp x) : ℂ)
  obtain ⟨hg₁_temp, hCg_exists⟩ := exp_neg_exp_hasTemperateGrowth_and_deriv_le
  let ψ₂ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ g₁ ψ₄
  have hψ₂_eq : ∀ x : ℝ, φ (Real.exp x) = ψ₂ x := fun x ↦ by
    simp only [φ, ψ₂, SchwartzMap.smulLeftCLM_apply_apply hg₁_temp, g₁, hψ₄ x, Real.log_exp,
      smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg, add_comm]
  have hfwd : HasForwardSemiExpDecay φ := by
    refine (hasForwardSemiExpDecay_iff_expPullback φ).2 ⟨ψ₂, hψ₂_eq, fun m α ↦ ?_⟩
    have hψ₂_fun : (ψ₂ : ℝ → ℂ) = g₁ * (ψ₄ : ℝ → ℂ) := by
      ext x; rw [Pi.mul_apply, SchwartzMap.smulLeftCLM_apply_apply hg₁_temp, smul_eq_mul]
    choose Cg hCg0 hCg using hCg_exists
    let N : ℕ := ⌈max α 0⌉₊
    refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
      (Cg i * (2 ^ (N + i) * (1 + ((N + i).factorial : ℝ)))) *
        SchwartzMap.seminorm ℝ 0 (m - i) ψ₄, fun x hx ↦ ?_⟩
    rw [hψ₂_fun, iteratedDeriv_mul (hg₁_temp.1.contDiffAt.of_le (mod_cast le_top))
      ((ψ₄.smooth ⊤).contDiffAt.of_le (mod_cast le_top))]
    have hαN : Real.exp (α * x) ≤ (Real.exp x) ^ N := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        ((le_max_left α 0).trans (Nat.le_ceil _)) hx)
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hCi0 : 0 ≤ Cg i := hCg0 i
    have hgi : Real.exp (α * x) * ‖iteratedDeriv i g₁ x‖ ≤
        Cg i * (2 ^ (N + i) * (1 + ((N + i).factorial : ℝ))) := by
      have hdg : ‖iteratedDeriv i g₁ x‖ =
          |iteratedDeriv i (fun u : ℝ ↦ Real.exp (-Real.exp u)) x| := by
        change ‖iteratedDeriv i (fun u : ℝ ↦ (Real.exp (-Real.exp u) : ℂ)) x‖ = _
        rw [ofReal_iteratedDeriv_eq Real.contDiff_exp.neg.exp i x,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hdg]
      let y : ℝ := Real.exp x
      have hy1 : y ^ N ≤ (1 + y) ^ N := pow_le_pow_left₀ (Real.exp_pos x).le (by linarith) N
      calc
        Real.exp (α * x) * |iteratedDeriv i (fun u : ℝ ↦ Real.exp (-Real.exp u)) x|
          ≤ y ^ N * (Cg i * (1 + y) ^ i * Real.exp (-y)) :=
            mul_le_mul hαN (hCg i x) (abs_nonneg _) (by positivity)
        _ ≤ (1 + y) ^ N * (Cg i * (1 + y) ^ i * Real.exp (-y)) :=
            mul_le_mul_of_nonneg_right hy1 (by positivity)
        _ = Cg i * ((1 + y) ^ (N + i) * Real.exp (-y)) := by rw [pow_add]; ring
        _ ≤ Cg i * (2 ^ (N + i) * (1 + ((N + i).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le (N + i) (Real.exp_pos x).le) hCi0
    have hnorm_ψ₄ : ‖iteratedDeriv (m - i) ψ₄ x‖ ≤ SchwartzMap.seminorm ℝ 0 (m - i) ψ₄ := by
      simpa using ψ₄.le_seminorm' ℝ 0 (m - i) x
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      show Real.exp (α * x) * ((m.choose i : ℝ) * ‖iteratedDeriv i g₁ x‖ *
          ‖iteratedDeriv (m - i) ψ₄ x‖) =
        (m.choose i : ℝ) * (Real.exp (α * x) * ‖iteratedDeriv i g₁ x‖) *
          ‖iteratedDeriv (m - i) ψ₄ x‖ by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgi (Nat.cast_nonneg _)) hnorm_ψ₄
      (norm_nonneg _) (by positivity)
  refine ⟨φ, hfwd, fun hbwd ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbwd.2 0 2
  let x : ℝ := -max C 0 - 3
  have hx : x ≤ 0 := by dsimp [x]; linarith [le_max_right C 0]
  let t : ℝ := Real.exp x
  have ht_le : t ≤ 1 := Real.exp_le_one_iff.2 hx
  have hsqrt_le : Real.sqrt (1 + x ^ 2) ≤ 1 - x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [hx]
  have hlow : Real.exp (-x - 2) ≤ t ^ (-(2 : ℤ)) * ‖eulerHomogOp^[0] φ t‖ := by
    rw [eulerHomogOp_iterate_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show t ^ (-(2 : ℤ)) = (t ^ (2 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast]
    dsimp only [t]
    rw [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith [ht_le]
  linarith [hlow.trans (hC t (Real.exp_pos x) ht_le), Real.add_one_le_exp (-x - 2), le_max_left C 0]

/-- Strict inclusion `HasExpDecayPos ⊂ HasBackwardSemiExpDecay`. -/
theorem exists_backwardSemiExpDecay_not_forward :
    ∃ φ : ℝ → ℂ, HasBackwardSemiExpDecay φ ∧ ¬ HasForwardSemiExpDecay φ := by
  obtain ⟨φ, hfwd, hbwd⟩ := exists_forwardSemiExpDecay_not_backward
  exact ⟨fun t ↦ φ t⁻¹, (hasBackwardSemiExpDecay_iff_comp_inv _).2
    (by simpa only [inv_inv] using hfwd),
    fun hf ↦ hbwd ((hasBackwardSemiExpDecay_iff_comp_inv φ).2 hf)⟩

/-- Strict inclusion of both semi-exponential decay subspaces in $\mathcal{S}(\mathbb{R}_{>0})$. -/
theorem exists_schwartzBruhatPos_not_semiExpDecay :
    ∃ φ : ℝ → ℂ, IsSchwartzBruhatPos φ ∧
      ¬ HasForwardSemiExpDecay φ ∧ ¬ HasBackwardSemiExpDecay φ := by
  let φ : ℝ → ℂ := fun t ↦ (Real.exp (-Real.sqrt (1 + (Real.log t) ^ 2)) : ℂ)
  obtain ⟨ψ₄, hψ₄⟩ := exp_neg_sqrt_schwartz_exists
  have hSB : IsSchwartzBruhatPos φ := (isSchwartzBruhatPos_iff_expPullback_schwartz φ).2
    ⟨ψ₄, fun x ↦ by dsimp only [φ]; rw [Real.log_exp, hψ₄ x]⟩
  have hnot_fwd : ¬ HasForwardSemiExpDecay φ := by
    intro hfwd
    obtain ⟨C, hC⟩ := hfwd.2 0 2
    let x : ℝ := max C 0 + 2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [le_max_right C 0]
    let t : ℝ := Real.exp x
    have hsqrt_le : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith [hx0]
    have hlow : Real.exp (x - 1) ≤ t ^ 2 * ‖eulerHomogOp^[0] φ t‖ := by
      rw [eulerHomogOp_iterate_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [t]
      rw [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    linarith [hlow.trans (hC t (Real.one_le_exp hx0)), Real.add_one_le_exp (x - 1), le_max_left C 0]
  have hnot_bwd : ¬ HasBackwardSemiExpDecay φ := by
    intro hbwd
    apply hnot_fwd
    have hfwd_inv := (hasBackwardSemiExpDecay_iff_comp_inv φ).1 hbwd
    refine ⟨hSB, fun m k ↦ ?_⟩
    obtain ⟨C, hC⟩ := hfwd_inv.2 m k
    refine ⟨C, fun t ht ↦ ?_⟩
    have heq_on : EqOn (fun u ↦ φ u⁻¹) φ (Ioi 0) := fun u hu ↦ by
      dsimp only [φ]; rw [Real.log_inv, neg_sq]
    rw [← eulerHomogOp_iterate_congr_open m isOpen_Ioi heq_on (lt_of_lt_of_le zero_lt_one ht)]
    exact hC t ht
  exact ⟨φ, hSB, hnot_fwd, hnot_bwd⟩

end Witnesses

end MeasureTheory
