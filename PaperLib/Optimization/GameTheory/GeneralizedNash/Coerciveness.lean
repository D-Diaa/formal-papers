module

public import PaperLib.Analysis.Convex.PseudoContinuity.GeneralizedConvex
public import PaperLib.Optimization.GameTheory.GeneralizedNash.Basic

import PaperLib.Optimization.GameTheory.GeneralizedNash.RosenGame
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coerciveness Conditions and Unbounded Rosen Shared-Constraint Games

Coerciveness theory for Rosen's shared-constraint generalized Nash equilibrium problems (`RGNEP`)
on unbounded constraint sets in `PiLp 2 E`:

1. **Nikaido–Isoda function and Ky Fan normalized equilibrium**:
   `PaperLib.GameTheory.nikaidoIsodaFun`, joint continuity, right-argument convexity, Ky Fan
   minimax equilibrium existence
   (`PaperLib.GameTheory.exists_forall_nonneg_nikaidoIsodaFun_of_convexOn`) in arbitrary real
   topological vector spaces, and equilibrium extraction
   (`PaperLib.GameTheory.isRosenGenNashEquilibrium_of_forall_nonneg_nikaidoIsodaFun`).
2. **Coerciveness predicates on `PiLp 2 E`**:
   - `PaperLib.GameTheory.IsRosenCoerciveC0`: boundary-sphere inward improvement (`(C₀)`),
   - `PaperLib.GameTheory.IsRosenCoerciveC1`: boundary-sphere box-inward improvement (`(C₁)`),
   - `PaperLib.GameTheory.IsRosenCoerciveC2`: exterior box-contraction improvement (`(C₂)`),
   - `PaperLib.GameTheory.IsRosenCoerciveC3`: exterior box-interior improvement (`(C₃)`),
   with `_def`, `*_iff`, `.pos`, and `.nonempty_inter_closedBall` APIs.
3. **Unbounded Rosen GNEP existence**:
   `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC0`,
   `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC1`, and
   `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC2`.
4. **Coerciveness implications and nonemptiness**: `(C₂)` at `ρ` implies `(C₁)` at `2 * ρ`;
   `PaperLib.GameTheory.norm_lt_of_norm_eq_of_playerUpdate_mem_ball`; `(C₁)` implies `(C₀)` on
   `piLpStrategySet K`; for `2 ≤ Fintype.card N`, `(C₂)` implies `(C₃)` and uniform boundedness of
   `X`; and
   `PaperLib.GameTheory.nonempty_inter_closedBall_of_forall_rosenBox_inter_closedBall_nonempty`.
5. **Positive and sharpness witnesses**: `PaperLib.GameTheory.hyperbolaConstraintSet` (projections
   `Set.Ioi 0`), `PaperLib.GameTheory.hyperbolaShiftedLoss`,
   `PaperLib.GameTheory.originDipLoss`, `PaperLib.GameTheory.nonnegRaySet`,
   `PaperLib.GameTheory.rayMinZeroOneSubLoss`, and `PaperLib.GameTheory.hyperbolaNormSqLoss`.

## Main definitions

- `PaperLib.GameTheory.nikaidoIsodaFun`: Nikaido–Isoda equilibrium bifunction on `PiLp 2 E`.
- `PaperLib.GameTheory.IsRosenCoerciveC0`, `PaperLib.GameTheory.IsRosenCoerciveC1`,
  `PaperLib.GameTheory.IsRosenCoerciveC2`, `PaperLib.GameTheory.IsRosenCoerciveC3`: coerciveness
  conditions `(C₀)`–`(C₃)` for unbounded Rosen shared-constraint games.
- `PaperLib.GameTheory.hyperbolaConstraintSet`, `PaperLib.GameTheory.hyperbolaShiftedLoss`,
  `PaperLib.GameTheory.originDipLoss`, `PaperLib.GameTheory.nonnegRaySet`,
  `PaperLib.GameTheory.rayMinZeroOneSubLoss`, `PaperLib.GameTheory.hyperbolaNormSqLoss`: positive
  existence and coerciveness-separation witnesses.

## Main results

- `PaperLib.GameTheory.exists_forall_nonneg_nikaidoIsodaFun_of_convexOn`,
  `PaperLib.GameTheory.isRosenGenNashEquilibrium_of_forall_nonneg_nikaidoIsodaFun`: Ky Fan
  normalized equilibrium existence and extraction of Rosen generalized Nash equilibria.
- `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC0`,
  `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC1`,
  `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC2`: unbounded Rosen
  GNEP existence under `(C₀)`, `(C₁)`, and `(C₂)`.
- `PaperLib.GameTheory.IsRosenCoerciveC2.isRosenCoerciveC1_two_mul`,
  `PaperLib.GameTheory.norm_lt_of_norm_eq_of_playerUpdate_mem_ball`,
  `PaperLib.GameTheory.IsRosenCoerciveC1.isRosenCoerciveC0_of_eq_piLpStrategySet`,
  `PaperLib.GameTheory.IsRosenCoerciveC2.isRosenCoerciveC3_of_two_le_card`,
  `PaperLib.GameTheory.IsRosenCoerciveC2.norm_le_of_two_le_card`,
  `PaperLib.GameTheory.nonempty_inter_closedBall_of_forall_rosenBox_inter_closedBall_nonempty`:
  structural implications among `(C₀)`–`(C₃)` and Hilbert-projection nonemptiness.

## References

- H. Nikaido and K. Isoda, *Note on non-cooperative convex game*,
  Pacific Journal of Mathematics 5 (1955), 807–815, doi:10.2140/pjm.1955.5.807.
- J. B. Rosen, *Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*,
  Econometrica 33 (1965), 520–534, doi:10.2307/1911749.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, doi:10.1007/b97544.
- F. Facchinei and C. Kanzow, *Generalized Nash Equilibrium Problems*,
  Annals of Operations Research 175 (2009), 177–211, doi:10.1007/s10479-009-0653-x.
-/

public section

open Filter Set Topology

namespace PaperLib.GameTheory

open PaperLib.PseudoContinuity _root_.GameTheory

/-! ### Nikaido–Isoda function and Ky Fan normalized equilibrium -/

section NikaidoIsoda

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}

/-- The Nikaido–Isoda bifunction `Φ(x, y) = ∑ ν, (θ ν (playerUpdate x ν (y ν)) - θ ν x)`. -/
def nikaidoIsodaFun (θ : N → PiLp 2 E → ℝ) (x y : PiLp 2 E) : ℝ :=
  ∑ ν : N, (θ ν (playerUpdate x ν (y ν)) - θ ν x)

/-- Definitional equality for `PaperLib.GameTheory.nikaidoIsodaFun`. -/
theorem nikaidoIsodaFun_def (θ : N → PiLp 2 E → ℝ) (x y : PiLp 2 E) :
    nikaidoIsodaFun θ x y = ∑ ν : N, (θ ν (playerUpdate x ν (y ν)) - θ ν x) := by rfl

/-- Pointwise evaluation formula for `PaperLib.GameTheory.nikaidoIsodaFun`. -/
@[grind =] theorem nikaidoIsodaFun_apply (θ : N → PiLp 2 E → ℝ) (x y : PiLp 2 E) :
    nikaidoIsodaFun θ x y = ∑ ν : N, (θ ν (playerUpdate x ν (y ν)) - θ ν x) := by rfl

/-- Diagonal vanishing of `PaperLib.GameTheory.nikaidoIsodaFun`. -/
theorem nikaidoIsodaFun_self (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    nikaidoIsodaFun θ x x = 0 := by simp [nikaidoIsodaFun_apply]

/-- Joint continuity of `PaperLib.GameTheory.nikaidoIsodaFun` when every loss `θ ν` is
continuous. -/
theorem continuous_nikaidoIsodaFun [∀ ν, TopologicalSpace (E ν)] {θ : N → PiLp 2 E → ℝ}
    (hθ : ∀ ν, Continuous (θ ν)) :
    Continuous (fun p : PiLp 2 E × PiLp 2 E ↦ nikaidoIsodaFun θ p.1 p.2) :=
  continuous_finsetSum Finset.univ fun ν _ ↦
    ((hθ ν).comp ((continuous_playerUpdate ν).comp (continuous_fst.prodMk
      ((PiLp.continuous_apply 2 E ν).comp continuous_snd)))).sub ((hθ ν).comp continuous_fst)

/-- Convexity of `nikaidoIsodaFun θ x` in its second argument on any convex set `s`. -/
theorem convexOn_nikaidoIsodaFun_right [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} {s : Set (PiLp 2 E)} (hs : Convex ℝ s)
    (hconv : ∀ ν, ConvexOn ℝ Set.univ (fun w ↦ θ ν (playerUpdate x ν w))) :
    ConvexOn ℝ s (fun y ↦ nikaidoIsodaFun θ x y) := by
  refine ⟨hs, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [nikaidoIsodaFun_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  have hle := (hconv ν).2 (Set.mem_univ (y₁ ν)) (Set.mem_univ (y₂ ν)) ha hb hab
  have hsub : θ ν x = a * θ ν x + b * θ ν x := by rw [← add_mul, hab, one_mul]
  change θ ν (playerUpdate x ν (a • y₁ ν + b • y₂ ν)) - θ ν x ≤ _
  simp only [smul_eq_mul] at hle; linarith

/-- Ky Fan normalized equilibrium existence on any nonempty compact convex subset `X` of
`PiLp 2 E` (without finite-dimensionality). -/
theorem exists_forall_nonneg_nikaidoIsodaFun_of_convexOn
    [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)] [∀ ν, TopologicalSpace (E ν)]
    [∀ ν, ContinuousAdd (E ν)] [∀ ν, ContinuousSMul ℝ (E ν)] {X : Set (PiLp 2 E)}
    {θ : N → PiLp 2 E → ℝ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ_cont : ∀ ν, Continuous (θ ν))
    (hθ_conv : ∀ ν, ∀ x ∈ X, ConvexOn ℝ Set.univ (fun w ↦ θ ν (playerUpdate x ν w))) :
    ∃ xHat ∈ X, ∀ y ∈ X, 0 ≤ nikaidoIsodaFun θ xHat y := by
  have _ : ContinuousAdd (PiLp 2 E) := ⟨(PiLp.continuous_toLp 2 E).comp (continuous_pi fun ν ↦
    ((PiLp.continuous_apply 2 E ν).comp continuous_fst).add
      ((PiLp.continuous_apply 2 E ν).comp continuous_snd))⟩
  have _ : ContinuousSMul ℝ (PiLp 2 E) := ⟨(PiLp.continuous_toLp 2 E).comp (continuous_pi fun ν ↦
    continuous_fst.smul ((PiLp.continuous_apply 2 E ν).comp continuous_snd))⟩
  let f : PiLp 2 E → PiLp 2 E → ℝ := fun y x ↦ -nikaidoIsodaFun θ x y
  obtain ⟨xHat, hxHat, hle⟩ := exists_mem_forall_le_of_concaveOn (f := f) (c := 0) hX_ne hX_comp
    hX_conv (fun x _ ↦ by simp [f, nikaidoIsodaFun_self])
    (fun x hx ↦ (convexOn_nikaidoIsodaFun_right hX_conv fun ν ↦ hθ_conv ν x hx).neg)
    fun y _ ↦ ((continuous_nikaidoIsodaFun hθ_cont).comp
      (continuous_id.prodMk continuous_const)).neg.continuousOn.lowerSemicontinuousOn
  exact ⟨xHat, hxHat, fun y hy ↦ neg_nonpos.mp (hle y hy)⟩

/-- Any point `xHat ∈ X` with `0 ≤ nikaidoIsodaFun θ xHat y` for all `y ∈ X` is a Rosen
generalized Nash equilibrium on `X`. -/
theorem isRosenGenNashEquilibrium_of_forall_nonneg_nikaidoIsodaFun
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E}
    (hxHat : xHat ∈ X) (hni : ∀ y ∈ X, 0 ≤ nikaidoIsodaFun θ xHat y) :
    IsRosenGenNashEquilibrium X θ xHat := by
  refine isRosenGenNashEquilibrium_iff.mpr ⟨hxHat, fun ν z hz ↦ ?_⟩
  have hnonneg := hni (playerUpdate xHat ν z) (mem_rosenSlice_iff.mp hz)
  rw [nikaidoIsodaFun_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ν), playerUpdate_self] at hnonneg
  have hzero : ∑ μ ∈ Finset.univ.erase ν,
      (θ μ (playerUpdate xHat μ (playerUpdate xHat ν z μ)) - θ μ xHat) = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦ by
      rw [playerUpdate_of_ne xHat (Finset.ne_of_mem_erase hμ), playerUpdate_eq_self, sub_self]
  linarith

end NikaidoIsoda

/-! ### Coerciveness predicates on `PiLp 2 E` -/

section CoercivenessPredicates

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
  [∀ ν, NormedAddCommGroup (E ν)]

/-- Boundary-sphere inward-improvement coerciveness `(C₀)` at radius `ρ > 0` for a Rosen game
`(X, θ)`: `X ∩ closedBall 0 ρ` is nonempty, and every `x ∈ X` with `‖x‖ = ρ` admits a feasible
`y ∈ X` with `‖y‖ < ρ` that does not increase any player's unilaterally updated loss. -/
def IsRosenCoerciveC0 (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
    ∀ x ∈ X, ‖x‖ = ρ → ∃ y ∈ X, ‖y‖ < ρ ∧ ∀ ν, θ ν (playerUpdate x ν (y ν)) ≤ θ ν x

/-- Definitional equality for `PaperLib.GameTheory.IsRosenCoerciveC0`. -/
theorem isRosenCoerciveC0_def (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) :
    IsRosenCoerciveC0 X θ ρ = (0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X, ‖x‖ = ρ → ∃ y ∈ X, ‖y‖ < ρ ∧
        ∀ ν, θ ν (playerUpdate x ν (y ν)) ≤ θ ν x) := by rfl

/-- Logical characterization of `PaperLib.GameTheory.IsRosenCoerciveC0`. -/
theorem isRosenCoerciveC0_iff {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ} :
    IsRosenCoerciveC0 X θ ρ ↔ 0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X, ‖x‖ = ρ → ∃ y ∈ X, ‖y‖ < ρ ∧ ∀ ν, θ ν (playerUpdate x ν (y ν)) ≤ θ ν x := Iff.rfl

/-- Positivity of the coerciveness radius in `PaperLib.GameTheory.IsRosenCoerciveC0`. -/
theorem IsRosenCoerciveC0.pos {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (h : IsRosenCoerciveC0 X θ ρ) : 0 < ρ := h.1

/-- Nonemptiness of `X ∩ Metric.closedBall 0 ρ` from `PaperLib.GameTheory.IsRosenCoerciveC0`. -/
theorem IsRosenCoerciveC0.nonempty_inter_closedBall {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {ρ : ℝ} (h : IsRosenCoerciveC0 X θ ρ) : (X ∩ Metric.closedBall 0 ρ).Nonempty := h.2.1

/-- Boundary-sphere box-inward coerciveness `(C₁)` at radius `ρ > 0` for a Rosen game `(X, θ)`:
`X ∩ closedBall 0 ρ` is nonempty, and every `x ∈ X` with `‖x‖ = ρ` admits `y ∈ rosenBox X x`
whose unilateral updates all lie in `Metric.ball 0 ρ` without increasing any player's loss. -/
def IsRosenCoerciveC1 (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧ ∀ x ∈ X, ‖x‖ = ρ → ∃ y ∈ rosenBox X x,
    ∀ ν, playerUpdate x ν (y ν) ∈ Metric.ball 0 ρ ∧ θ ν (playerUpdate x ν (y ν)) ≤ θ ν x

/-- Definitional equality for `PaperLib.GameTheory.IsRosenCoerciveC1`. -/
theorem isRosenCoerciveC1_def (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) :
    IsRosenCoerciveC1 X θ ρ = (0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X, ‖x‖ = ρ → ∃ y ∈ rosenBox X x,
        ∀ ν, playerUpdate x ν (y ν) ∈ Metric.ball 0 ρ ∧
          θ ν (playerUpdate x ν (y ν)) ≤ θ ν x) := by rfl

/-- Logical characterization of `PaperLib.GameTheory.IsRosenCoerciveC1`. -/
theorem isRosenCoerciveC1_iff {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ} :
    IsRosenCoerciveC1 X θ ρ ↔ 0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X, ‖x‖ = ρ → ∃ y ∈ rosenBox X x,
        ∀ ν, playerUpdate x ν (y ν) ∈ Metric.ball 0 ρ ∧ θ ν (playerUpdate x ν (y ν)) ≤ θ ν x :=
  Iff.rfl

/-- Positivity of the coerciveness radius in `PaperLib.GameTheory.IsRosenCoerciveC1`. -/
theorem IsRosenCoerciveC1.pos {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (h : IsRosenCoerciveC1 X θ ρ) : 0 < ρ := h.1

/-- Nonemptiness of `X ∩ Metric.closedBall 0 ρ` from `PaperLib.GameTheory.IsRosenCoerciveC1`. -/
theorem IsRosenCoerciveC1.nonempty_inter_closedBall {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {ρ : ℝ} (h : IsRosenCoerciveC1 X θ ρ) : (X ∩ Metric.closedBall 0 ρ).Nonempty := h.2.1

/-- Exterior box-contraction coerciveness `(C₂)` at radius `ρ > 0` for a Rosen game `(X, θ)`:
`X ∩ closedBall 0 ρ` is nonempty, and every `x ∈ X \ closedBall 0 ρ` admits `y ∈ rosenBox X x`
whose unilateral updates all lie in `Metric.closedBall 0 ρ` without increasing any loss. -/
def IsRosenCoerciveC2 (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧ ∀ x ∈ X \ Metric.closedBall 0 ρ,
    ∃ y ∈ rosenBox X x,
      ∀ ν, playerUpdate x ν (y ν) ∈ Metric.closedBall 0 ρ ∧ θ ν (playerUpdate x ν (y ν)) ≤ θ ν x

/-- Definitional equality for `PaperLib.GameTheory.IsRosenCoerciveC2`. -/
theorem isRosenCoerciveC2_def (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) :
    IsRosenCoerciveC2 X θ ρ = (0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X \ Metric.closedBall 0 ρ, ∃ y ∈ rosenBox X x, ∀ ν,
        playerUpdate x ν (y ν) ∈ Metric.closedBall 0 ρ ∧ θ ν (playerUpdate x ν (y ν)) ≤ θ ν x) := by
  rfl

/-- Logical characterization of `PaperLib.GameTheory.IsRosenCoerciveC2`. -/
theorem isRosenCoerciveC2_iff {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ} :
    IsRosenCoerciveC2 X θ ρ ↔ 0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X \ Metric.closedBall 0 ρ, ∃ y ∈ rosenBox X x, ∀ ν,
        playerUpdate x ν (y ν) ∈ Metric.closedBall 0 ρ ∧ θ ν (playerUpdate x ν (y ν)) ≤ θ ν x :=
  Iff.rfl

/-- Positivity of the coerciveness radius in `PaperLib.GameTheory.IsRosenCoerciveC2`. -/
theorem IsRosenCoerciveC2.pos {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (h : IsRosenCoerciveC2 X θ ρ) : 0 < ρ := h.1

/-- Nonemptiness of `X ∩ Metric.closedBall 0 ρ` from `PaperLib.GameTheory.IsRosenCoerciveC2`. -/
theorem IsRosenCoerciveC2.nonempty_inter_closedBall {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {ρ : ℝ} (h : IsRosenCoerciveC2 X θ ρ) : (X ∩ Metric.closedBall 0 ρ).Nonempty := h.2.1

/-- Exterior box-interior coerciveness `(C₃)` at radius `ρ > 0` for a Rosen game `(X, θ)`:
`X ∩ closedBall 0 ρ` is nonempty, and every `x ∈ X \ closedBall 0 ρ` admits `y ∈ rosenBox X x`
with `‖y‖ < ρ` that does not increase any player's unilaterally updated loss. -/
def IsRosenCoerciveC3 (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧ ∀ x ∈ X \ Metric.closedBall 0 ρ,
    ∃ y ∈ rosenBox X x, ‖y‖ < ρ ∧ ∀ ν, θ ν (playerUpdate x ν (y ν)) ≤ θ ν x

/-- Definitional equality for `PaperLib.GameTheory.IsRosenCoerciveC3`. -/
theorem isRosenCoerciveC3_def (X : Set (PiLp 2 E)) (θ : N → PiLp 2 E → ℝ) (ρ : ℝ) :
    IsRosenCoerciveC3 X θ ρ = (0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X \ Metric.closedBall 0 ρ, ∃ y ∈ rosenBox X x,
        ‖y‖ < ρ ∧ ∀ ν, θ ν (playerUpdate x ν (y ν)) ≤ θ ν x) := by rfl

/-- Logical characterization of `PaperLib.GameTheory.IsRosenCoerciveC3`. -/
theorem isRosenCoerciveC3_iff {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ} :
    IsRosenCoerciveC3 X θ ρ ↔ 0 < ρ ∧ (X ∩ Metric.closedBall 0 ρ).Nonempty ∧
      ∀ x ∈ X \ Metric.closedBall 0 ρ, ∃ y ∈ rosenBox X x,
        ‖y‖ < ρ ∧ ∀ ν, θ ν (playerUpdate x ν (y ν)) ≤ θ ν x := Iff.rfl

/-- Positivity of the coerciveness radius in `PaperLib.GameTheory.IsRosenCoerciveC3`. -/
theorem IsRosenCoerciveC3.pos {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (h : IsRosenCoerciveC3 X θ ρ) : 0 < ρ := h.1

/-- Nonemptiness of `X ∩ Metric.closedBall 0 ρ` from `PaperLib.GameTheory.IsRosenCoerciveC3`. -/
theorem IsRosenCoerciveC3.nonempty_inter_closedBall {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {ρ : ℝ} (h : IsRosenCoerciveC3 X θ ρ) : (X ∩ Metric.closedBall 0 ρ).Nonempty := h.2.1

end CoercivenessPredicates

/-! ### Unbounded Rosen shared-constraint existence theorems -/

section UnboundedExistence

private lemma exists_step_in_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} {u v : F} (hu : ‖u‖ < ρ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • v + (1 - t) • u ∈ Metric.closedBall (0 : F) ρ := by
  let t : ℝ := min (1 / 2) ((ρ - ‖u‖) / (‖v - u‖ + 1))
  have hden : 0 < ‖v - u‖ + 1 := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hu) hden)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hmul : t * ‖v - u‖ ≤ ρ - ‖u‖ := calc
    t * ‖v - u‖ ≤ ((ρ - ‖u‖) / (‖v - u‖ + 1)) * ‖v - u‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ = (ρ - ‖u‖) * (‖v - u‖ / (‖v - u‖ + 1)) := by ring
    _ ≤ (ρ - ‖u‖) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hden).mpr (by linarith)) (sub_nonneg.mpr hu.le)
    _ = ρ - ‖u‖ := mul_one _
  refine ⟨t, ht0, ht1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, show t • v + (1 - t) • u = u + t • (v - u) by module]
  calc ‖u + t • (v - u)‖ ≤ ‖u‖ + ‖t • (v - u)‖ := norm_add_le _ _
    _ = ‖u‖ + t * ‖v - u‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    _ ≤ ρ := by linarith

private lemma exists_mem_inter_closedBall_convex_neg {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Set F} (hX_conv : Convex ℝ X) {f : F → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {ρ : ℝ} {y z : F} (hy : y ∈ X) (hz : z ∈ X)
    (hy_norm : ‖y‖ < ρ) (hfy : f y ≤ 0) (hfz : f z < 0) :
    ∃ w ∈ X ∩ Metric.closedBall (0 : F) ρ, f w < 0 := by
  obtain ⟨s, hs0, hs1, hw_ball⟩ := exists_step_in_closedBall (v := z) hy_norm
  have hle := hf_conv.2 (Set.mem_univ z) (Set.mem_univ y) hs0.le (sub_nonneg.mpr hs1.le)
    (add_sub_cancel s 1)
  simp only [smul_eq_mul] at hle
  exact ⟨s • z + (1 - s) • y, ⟨hX_conv hz hy hs0.le (sub_nonneg.mpr hs1.le) (add_sub_cancel s 1),
    hw_ball⟩, by linarith [mul_neg_of_pos_of_neg hs0 hfz,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1.le) hfy]⟩

/-- **Unbounded convex Rosen GNEP existence under coerciveness `(C₀)`**. -/
theorem exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC0
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hθ_cont : ∀ ν, Continuous (θ ν))
    (hθ_conv : ∀ ν, ∀ x : PiLp 2 E, ConvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y)))
    (hC0 : IsRosenCoerciveC0 X θ ρ) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  obtain ⟨xHat, hxHat, hni⟩ := exists_forall_nonneg_nikaidoIsodaFun_of_convexOn
    hC0.nonempty_inter_closedBall ((isCompact_closedBall (0 : PiLp 2 E) ρ).inter_left hX_closed)
    (hX_conv.inter (convex_closedBall (0 : PiLp 2 E) ρ)) hθ_cont fun ν x _ ↦ hθ_conv ν x
  refine ⟨xHat, isRosenGenNashEquilibrium_of_forall_nonneg_nikaidoIsodaFun hxHat.1 fun z hz ↦ ?_⟩
  by_contra! hlt
  have hconv_ni := convexOn_nikaidoIsodaFun_right convex_univ fun ν ↦ hθ_conv ν xHat
  rcases lt_or_eq_of_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hxHat.2) with
    hxHat_lt | hxHat_eq
  · obtain ⟨w, hw, hw_lt⟩ := exists_mem_inter_closedBall_convex_neg hX_conv hconv_ni
      hxHat.1 hz hxHat_lt (by rw [nikaidoIsodaFun_self]) hlt
    exact (hni w hw).not_gt hw_lt
  · obtain ⟨y, hyX, hy_norm, hy_le⟩ := hC0.2.2 xHat hxHat.1 hxHat_eq
    have hni_y : nikaidoIsodaFun θ xHat y ≤ 0 :=
      Finset.sum_nonpos fun ν _ ↦ sub_nonpos.mpr (hy_le ν)
    obtain ⟨w, hw, hw_lt⟩ := exists_mem_inter_closedBall_convex_neg hX_conv hconv_ni
      hyX hz hy_norm hni_y hlt
    exact (hni w hw).not_gt hw_lt

private lemma exists_slice_mem_closedBall_ssq_lt {N : Type*} [Fintype N] [DecidableEq N]
    {E : N → Type*} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]
    {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X) {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    {xHat : PiLp 2 E} {ν₀ : N} {y₀ w₀ : E ν₀}
    (hy₀ : y₀ ∈ rosenSlice X ν₀ xHat) (hw₀ : w₀ ∈ rosenSlice X ν₀ xHat)
    (hssq : IsSemiStrictlyQuasiconvexOn Set.univ (fun u ↦ θ ν₀ (playerUpdate xHat ν₀ u)))
    (hy_ball : ‖playerUpdate xHat ν₀ y₀‖ < ρ)
    (hy_le : θ ν₀ (playerUpdate xHat ν₀ y₀) ≤ θ ν₀ xHat)
    (hw_lt : θ ν₀ (playerUpdate xHat ν₀ w₀) < θ ν₀ (playerUpdate xHat ν₀ y₀)) :
    ∃ z ∈ rosenSlice (X ∩ Metric.closedBall (0 : PiLp 2 E) ρ) ν₀ xHat,
      θ ν₀ (playerUpdate xHat ν₀ z) < θ ν₀ xHat := by
  obtain ⟨t, ht0, ht1, hball⟩ := exists_step_in_closedBall (v := playerUpdate xHat ν₀ w₀) hy_ball
  refine ⟨t • w₀ + (1 - t) • y₀, mem_rosenSlice_iff.mpr
    ⟨mem_rosenSlice_iff.mp (convex_rosenSlice hX_conv ν₀ xHat hw₀ hy₀
      ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)), ?_⟩,
    (hssq.lt_of_lt (Set.mem_univ w₀) (Set.mem_univ y₀) hw_lt ht0 ht1).trans_le hy_le⟩
  rwa [playerUpdate_smul_add_smul xHat ν₀ (add_sub_cancel t 1)]

/-- **Unbounded semi-strictly quasiconvex Rosen GNEP existence under coerciveness `(C₁)`**. -/
theorem exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC1
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hθ : ∀ ν, IsPseudoContinuous (θ ν))
    (hssq : ∀ ν, ∀ x : PiLp 2 E,
      IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate x ν y)))
    (hC1 : IsRosenCoerciveC1 X θ ρ) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  let Xρ : Set (PiLp 2 E) := X ∩ Metric.closedBall 0 ρ
  obtain ⟨xHat, hxHat_eq⟩ := exists_isRosenGenNashEquilibrium_of_isPseudoContinuous_quasiconvexOn
    hC1.nonempty_inter_closedBall ((isCompact_closedBall (0 : PiLp 2 E) ρ).inter_left hX_closed)
    (hX_conv.inter (convex_closedBall (0 : PiLp 2 E) ρ)) hθ fun ν x _ ↦ (hssq ν x).quasiconvexOn
  refine ⟨xHat, isRosenGenNashEquilibrium_iff.mpr ⟨hxHat_eq.mem.1, fun ν₀ w₀ hw₀ ↦ ?_⟩⟩
  by_contra! hlt
  have hxHat_le : ‖xHat‖ ≤ ρ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hxHat_eq.mem.2
  rcases lt_or_eq_of_le hxHat_le with hxHat_lt | hxHat_eq_norm
  · obtain ⟨z, hz, hz_lt⟩ := exists_slice_mem_closedBall_ssq_lt hX_conv
      (self_mem_rosenSlice ν₀ hxHat_eq.mem.1) hw₀ (hssq ν₀ xHat)
      (by simpa [playerUpdate_eq_self] using hxHat_lt) (by simp)
      (by simpa [playerUpdate_eq_self] using hlt)
    exact (hxHat_eq.le hz).not_gt hz_lt
  · obtain ⟨y, hy_box, hy_prop⟩ := hC1.2.2 xHat hxHat_eq.mem.1 hxHat_eq_norm
    obtain ⟨hy_ball, hy_le⟩ := hy_prop ν₀
    have hy_mem_Xρ : y ν₀ ∈ rosenSlice Xρ ν₀ xHat := mem_rosenSlice_iff.mpr
      ⟨mem_rosenSlice_iff.mp ((mem_rosenBox_iff.mp hy_box) ν₀),
        Metric.ball_subset_closedBall hy_ball⟩
    obtain ⟨z, hz, hz_lt⟩ := exists_slice_mem_closedBall_ssq_lt hX_conv
      ((mem_rosenBox_iff.mp hy_box) ν₀) hw₀ (hssq ν₀ xHat)
      (by simpa [Metric.mem_ball, dist_zero_right] using hy_ball) hy_le
      (hlt.trans_le (hxHat_eq.le hy_mem_Xρ))
    exact (hxHat_eq.le hz).not_gt hz_lt

/-- **Unbounded quasiconvex Rosen GNEP existence under coerciveness `(C₂)`**. -/
theorem exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC2
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hθ : ∀ ν, IsPseudoContinuous (θ ν))
    (hqc : ∀ ν, ∀ x : PiLp 2 E, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y)))
    (hC2 : IsRosenCoerciveC2 X θ ρ) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  let Xρ : Set (PiLp 2 E) := X ∩ Metric.closedBall 0 ρ
  obtain ⟨xHat, hxHat_eq⟩ := exists_isRosenGenNashEquilibrium_of_isPseudoContinuous_quasiconvexOn
    hC2.nonempty_inter_closedBall ((isCompact_closedBall (0 : PiLp 2 E) ρ).inter_left hX_closed)
    (hX_conv.inter (convex_closedBall (0 : PiLp 2 E) ρ)) hθ fun ν x _ ↦ hqc ν x
  refine ⟨xHat, isRosenGenNashEquilibrium_iff.mpr ⟨hxHat_eq.mem.1, fun ν₀ w₀ hw₀ ↦ ?_⟩⟩
  by_contra! hlt
  let x' : PiLp 2 E := playerUpdate xHat ν₀ w₀
  have hx'_X : x' ∈ X := mem_rosenSlice_iff.mp hw₀
  have hx'_notBall : x' ∉ Metric.closedBall (0 : PiLp 2 E) ρ := fun hx'_ball ↦
    (hxHat_eq.le (mem_rosenSlice_iff.mpr ⟨hx'_X, hx'_ball⟩ : w₀ ∈ rosenSlice Xρ ν₀ xHat)).not_gt hlt
  obtain ⟨y, hy_box, hy_prop⟩ := hC2.2.2 x' ⟨hx'_X, hx'_notBall⟩
  obtain ⟨hy_ball, hy_le⟩ := hy_prop ν₀
  have hy_mem_Xρ : y ν₀ ∈ rosenSlice Xρ ν₀ xHat := by
    rw [mem_rosenSlice_iff]
    refine ⟨?_, by rwa [← playerUpdate_idem xHat ν₀ w₀ (y ν₀)]⟩
    rw [← playerUpdate_idem xHat ν₀ w₀ (y ν₀)]
    exact mem_rosenSlice_iff.mp ((mem_rosenBox_iff.mp hy_box) ν₀)
  have h1 : θ ν₀ xHat ≤ θ ν₀ (playerUpdate xHat ν₀ (y ν₀)) := hxHat_eq.le hy_mem_Xρ
  have h2 : θ ν₀ (playerUpdate xHat ν₀ (y ν₀)) ≤ θ ν₀ x' := by
    rwa [← playerUpdate_idem xHat ν₀ w₀ (y ν₀)]
  linarith

end UnboundedExistence

/-! ### Coerciveness implications and nonemptiness criterion -/

section CoercivenessRelations

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
  [∀ ν, NormedAddCommGroup (E ν)]

private lemma sum_norm_sq_playerUpdate (x y : PiLp 2 E) :
    ∑ ν : N, ‖playerUpdate x ν (y ν)‖ ^ 2 =
      ‖y‖ ^ 2 + ((Fintype.card N : ℝ) - 1) * ‖x‖ ^ 2 := by
  have hterm : ∀ ν : N, ‖playerUpdate x ν (y ν)‖ ^ 2 = ‖y ν‖ ^ 2 + ‖x‖ ^ 2 - ‖x ν‖ ^ 2 := fun ν ↦ by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.add_sum_erase Finset.univ (fun μ ↦ ‖playerUpdate x ν (y ν) μ‖ ^ 2)
        (Finset.mem_univ ν),
      ← Finset.add_sum_erase Finset.univ (fun μ ↦ ‖x μ‖ ^ 2) (Finset.mem_univ ν),
      playerUpdate_self, Finset.sum_congr rfl fun μ hμ ↦ by
        rw [playerUpdate_of_ne x (Finset.ne_of_mem_erase hμ)]]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← PiLp.norm_sq_eq_of_L2]; ring

private lemma sum_norm_sq_playerUpdate_le_card_mul_sq {x y : PiLp 2 E} {ρ : ℝ}
    (hball : ∀ ν, playerUpdate x ν (y ν) ∈ Metric.closedBall (0 : PiLp 2 E) ρ) :
    ‖y‖ ^ 2 + ((Fintype.card N : ℝ) - 1) * ‖x‖ ^ 2 ≤ (Fintype.card N : ℝ) * ρ ^ 2 := by
  rw [← sum_norm_sq_playerUpdate]
  refine (Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hball ν) 2).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ]

/-- Coerciveness `(C₂)` at radius `ρ` implies coerciveness `(C₁)` at radius `2 * ρ`. -/
theorem IsRosenCoerciveC2.isRosenCoerciveC1_two_mul {X : Set (PiLp 2 E)}
    {θ : N → PiLp 2 E → ℝ} {ρ : ℝ} (hC2 : IsRosenCoerciveC2 X θ ρ) :
    IsRosenCoerciveC1 X θ (2 * ρ) := by
  refine ⟨by linarith [hC2.pos], ?_, fun x hx hx_norm ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hx₀_ball⟩ := hC2.nonempty_inter_closedBall
    exact ⟨x₀, hx₀, Metric.closedBall_subset_closedBall (by linarith [hC2.pos]) hx₀_ball⟩
  · obtain ⟨y, hy_box, hy_prop⟩ := hC2.2.2 x ⟨hx, by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]; linarith [hC2.pos]⟩
    exact ⟨y, hy_box, fun ν ↦
      ⟨Metric.closedBall_subset_ball (by linarith [hC2.pos]) (hy_prop ν).1, (hy_prop ν).2⟩⟩

/-- If `0 < ρ`, `‖x‖ = ρ`, and every unilateral update `playerUpdate x ν (y ν)` lies in the
open ball `Metric.ball 0 ρ`, then `‖y‖ < ρ`. -/
theorem norm_lt_of_norm_eq_of_playerUpdate_mem_ball {x y : PiLp 2 E} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : ‖x‖ = ρ)
    (hball : ∀ ν, playerUpdate x ν (y ν) ∈ Metric.ball (0 : PiLp 2 E) ρ) : ‖y‖ < ρ := by
  by_cases hN : Nonempty N
  · have hsum_lt : ∑ ν : N, ‖playerUpdate x ν (y ν)‖ ^ 2 < ∑ _ν : N, ρ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ν _ ↦ by
        have hlt : ‖playerUpdate x ν (y ν)‖ < ρ := by
          simpa [Metric.mem_ball, dist_zero_right] using hball ν
        nlinarith [norm_nonneg (playerUpdate x ν (y ν))]
    rw [sum_norm_sq_playerUpdate, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    nlinarith [norm_nonneg y]
  · have _ : IsEmpty N := not_nonempty_iff.mp hN
    linarith [sq_eq_zero_iff.mp (by rw [PiLp.norm_sq_eq_of_L2]; simp : ‖x‖ ^ 2 = 0)]

/-- On a product strategy set `X = piLpStrategySet K`, coerciveness `(C₁)` implies `(C₀)`. -/
theorem IsRosenCoerciveC1.isRosenCoerciveC0_of_eq_piLpStrategySet
    {X : Set (PiLp 2 E)} {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (hX : X = piLpStrategySet K) (hC1 : IsRosenCoerciveC1 X θ ρ) :
    IsRosenCoerciveC0 X θ ρ := by
  refine ⟨hC1.pos, hC1.nonempty_inter_closedBall, fun x hx hx_norm ↦ ?_⟩
  obtain ⟨y, hy_box, hy_prop⟩ := hC1.2.2 x hx hx_norm
  refine ⟨y, ?_, norm_lt_of_norm_eq_of_playerUpdate_mem_ball hC1.pos hx_norm
    fun ν ↦ (hy_prop ν).1, fun ν ↦ (hy_prop ν).2⟩
  rw [hX, mem_piLpStrategySet_iff]; intro ν
  have hslice := (mem_rosenBox_iff.mp hy_box) ν
  rw [mem_rosenSlice_iff, hX, mem_piLpStrategySet_iff] at hslice
  simpa [playerUpdate_self] using hslice ν

/-- When `2 ≤ Fintype.card N`, coerciveness `(C₂)` implies `(C₃)` at the same radius `ρ`. -/
theorem IsRosenCoerciveC2.isRosenCoerciveC3_of_two_le_card
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (hcard : 2 ≤ Fintype.card N) (hC2 : IsRosenCoerciveC2 X θ ρ) :
    IsRosenCoerciveC3 X θ ρ := by
  refine ⟨hC2.pos, hC2.nonempty_inter_closedBall, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_box, hy_prop⟩ := hC2.2.2 x hx
  have hsum_le := sum_norm_sq_playerUpdate_le_card_mul_sq fun ν ↦ (hy_prop ν).1
  have hx_gt : ρ < ‖x‖ :=
    lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hcard_real : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by exact_mod_cast hcard
  have hdiff_sq : ρ ^ 2 < ‖x‖ ^ 2 := by nlinarith [hC2.pos]
  exact ⟨y, hy_box, by nlinarith [norm_nonneg y, hC2.pos], fun ν ↦ (hy_prop ν).2⟩

/-- When `2 ≤ Fintype.card N` and `IsRosenCoerciveC2 X θ ρ` holds, every `x ∈ X` satisfies
`((Fintype.card N : ℝ) - 1) * ‖x‖ ^ 2 ≤ (Fintype.card N : ℝ) * ρ ^ 2`. -/
theorem IsRosenCoerciveC2.norm_le_of_two_le_card
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {ρ : ℝ}
    (hcard : 2 ≤ Fintype.card N) (hC2 : IsRosenCoerciveC2 X θ ρ) {x : PiLp 2 E} (hx : x ∈ X) :
    ((Fintype.card N : ℝ) - 1) * ‖x‖ ^ 2 ≤ (Fintype.card N : ℝ) * ρ ^ 2 := by
  have hcard_real : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by exact_mod_cast hcard
  by_cases hball : x ∈ Metric.closedBall (0 : PiLp 2 E) ρ
  · nlinarith [hcard_real, pow_le_pow_left₀ (norm_nonneg x)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hball : ‖x‖ ≤ ρ) 2]
  · obtain ⟨y, _, hy_prop⟩ := hC2.2.2 x ⟨hx, hball⟩
    nlinarith [hcard_real, sum_norm_sq_playerUpdate_le_card_mul_sq fun ν ↦ (hy_prop ν).1,
      sq_nonneg ‖y‖]

/-- If `N` is nonempty, `X` is nonempty closed convex in a complete inner product space
`PiLp 2 E`, and every `rosenBox X u` (`u ∈ X`) meets `Metric.closedBall 0 ρ`, then
`X ∩ Metric.closedBall 0 ρ` is nonempty. -/
theorem nonempty_inter_closedBall_of_forall_rosenBox_inter_closedBall_nonempty
    [Nonempty N] [∀ ν, InnerProductSpace ℝ (E ν)] [∀ ν, CompleteSpace (E ν)]
    {X : Set (PiLp 2 E)} {ρ : ℝ} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hρ : ∀ u ∈ X, (rosenBox X u ∩ Metric.closedBall 0 ρ).Nonempty) :
    (X ∩ Metric.closedBall 0 ρ).Nonempty := by
  by_contra hnot
  let u : PiLp 2 E := hilbertProjection X hX_ne hX_closed.isComplete hX_conv 0
  have hu_mem : u ∈ X := hilbertProjection_mem X hX_ne hX_closed.isComplete hX_conv 0
  have hu_min : ∀ w ∈ X, ‖u‖ ≤ ‖w‖ := fun w hw ↦ by
    have hinf := norm_sub_hilbertProjection_eq_iInf X hX_ne hX_closed.isComplete hX_conv 0
    simpa only [zero_sub, norm_neg] using hinf.trans_le
      (ciInf_le ⟨(0 : ℝ), Set.forall_mem_range.mpr fun v : ↥X ↦ norm_nonneg (0 - v.1)⟩ ⟨w, hw⟩)
  have hu_gt : ρ < ‖u‖ := lt_of_not_ge
    (by simpa [Metric.mem_closedBall, dist_zero_right] using fun hb ↦ hnot ⟨u, hu_mem, hb⟩)
  obtain ⟨z, hz_box, hz_ball⟩ := hρ u hu_mem
  have hz_le : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  let p : ℝ := (Fintype.card N : ℝ)
  have hp_pos : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  have hp_inv_pos : 0 < p⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_le : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  let w : PiLp 2 E := ∑ ν : N, p⁻¹ • playerUpdate u ν (z ν)
  have hw_mem : w ∈ X := hX_conv.sum_mem (fun _ _ ↦ hp_inv_pos.le)
    (by simp [p, Finset.sum_const, Finset.card_univ, hp_pos.ne'])
    fun ν _ ↦ mem_rosenSlice_iff.mp ((mem_rosenBox_iff.mp hz_box) ν)
  have hw_eq : w = p⁻¹ • z + (1 - p⁻¹) • u := by
    ext μ; change (WithLp.ofLp (∑ ν : N, p⁻¹ • playerUpdate u ν (z ν))) μ = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply]
    change ∑ ν : N, p⁻¹ • playerUpdate u ν (z ν) μ = p⁻¹ • z μ + (1 - p⁻¹) • u μ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ), playerUpdate_self,
      Finset.sum_congr rfl fun ν hν ↦ by rw [playerUpdate_of_ne u (Finset.ne_of_mem_erase hν).symm],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card N - 1), Nat.cast_sub Fintype.card_pos,
      Nat.cast_one, smul_smul]
    congr 2; change (p - 1) * p⁻¹ = 1 - p⁻¹; have := hp_pos.ne'; field_simp
  have hw_lt : ‖w‖ < ‖u‖ := by
    rw [hw_eq]
    calc ‖p⁻¹ • z + (1 - p⁻¹) • u‖ ≤ ‖p⁻¹ • z‖ + ‖(1 - p⁻¹) • u‖ := norm_add_le _ _
      _ = p⁻¹ * ‖z‖ + (1 - p⁻¹) * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hp_inv_pos.le,
            Real.norm_of_nonneg (sub_nonneg.mpr hp_inv_le)]
      _ < p⁻¹ * ‖u‖ + (1 - p⁻¹) * ‖u‖ := by
          linarith [mul_lt_mul_of_pos_left (hz_le.trans_lt hu_gt) hp_inv_pos]
      _ = ‖u‖ := by ring
  exact hw_lt.not_ge (hu_min w hw_mem)

end CoercivenessRelations

/-! ### Nontrivial positive and sharpness witnesses -/

section CoercivenessWitnesses

/-- Coupled unbounded hyperbolic shared constraint set
`{x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 1 ≤ x 0 * x 1}`. -/
def hyperbolaConstraintSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 1 ≤ x 0 * x 1}

/-- Definitional equality for `PaperLib.GameTheory.hyperbolaConstraintSet`. -/
theorem hyperbolaConstraintSet_def :
    hyperbolaConstraintSet = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 1 ≤ x 0 * x 1} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.hyperbolaConstraintSet`. -/
@[grind =] theorem mem_hyperbolaConstraintSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hyperbolaConstraintSet ↔ 0 < x 0 ∧ 1 ≤ x 0 * x 1 := Iff.rfl

/-- `PaperLib.GameTheory.hyperbolaConstraintSet` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_hyperbolaConstraintSet : IsClosed hyperbolaConstraintSet := by
  have heq : hyperbolaConstraintSet = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 * x 1} := by
    ext x; simp only [mem_hyperbolaConstraintSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 fun heq0 ↦ ?_, h1⟩⟩
    rw [← heq0, zero_mul] at h1; linarith
  rw [heq]
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const (h0.mul h1))

/-- `PaperLib.GameTheory.hyperbolaConstraintSet` is convex over `ℝ`. -/
theorem convex_hyperbolaConstraintSet : Convex ℝ hyperbolaConstraintSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_hyperbolaConstraintSet_iff] at hx hy ⊢
  have hx1_pos : 0 < x 1 := by nlinarith [hx.1, hx.2]
  have hy1_pos : 0 < y 1 := by nlinarith [hy.1, hy.2]
  have hpos0 : 0 < a * x 0 + b * y 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le)
  refine ⟨by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hpos0, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let u : ℝ := x 0 * y 1
  let v : ℝ := y 0 * x 1
  have huv_nn : 0 ≤ u + v := add_nonneg (mul_nonneg hx.1.le hy1_pos.le)
    (mul_nonneg hy.1.le hx1_pos.le)
  have hmul : 1 ≤ u * v := calc
    (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (x 0 * x 1) * (y 0 * y 1) :=
        mul_le_mul hx.2 hy.2 zero_le_one (mul_nonneg hx.1.le hx1_pos.le)
    _ = u * v := by dsimp [u, v]; ring
  have huv_ge : 2 ≤ u + v := by nlinarith [sq_nonneg (u - v)]
  have hdiff : (a * x 0 + b * y 0) * (a * x 1 + b * y 1) - 1 =
      a ^ 2 * (x 0 * x 1 - 1) + b ^ 2 * (y 0 * y 1 - 1) + a * b * (u + v - 2) := by
    calc (a * x 0 + b * y 0) * (a * x 1 + b * y 1) - 1
        = (a * x 0 + b * y 0) * (a * x 1 + b * y 1) - (a + b) ^ 2 := by rw [hab, one_pow]
      _ = a ^ 2 * (x 0 * x 1 - 1) + b ^ 2 * (y 0 * y 1 - 1) + a * b * (u + v - 2) := by
          dsimp [u, v]; ring
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

/-- `PaperLib.GameTheory.hyperbolaConstraintSet` is unbounded (and hence non-compact). -/
theorem not_isBounded_hyperbolaConstraintSet : ¬ Bornology.IsBounded hyperbolaConstraintSet := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let t : ℝ := max R 1 + 1
  let x : EuclideanSpace ℝ (Fin 2) := !₂[t, 1]
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [le_max_right R 1]
  have hmem := hR (show x ∈ hyperbolaConstraintSet from
    ⟨by dsimp [x]; linarith, by change 1 ≤ t * 1; linarith⟩)
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have hle : t ≤ ‖x‖ := by
    simpa [x, Real.norm_of_nonneg (by linarith : 0 ≤ t)] using PiLp.norm_apply_le x 0
  linarith [show R < t by dsimp [t]; linarith [le_max_left R 1]]

/-- Each coordinate projection `rosenProj hyperbolaConstraintSet ν` equals `Set.Ioi 0`. -/
theorem rosenProj_hyperbolaConstraintSet (ν : Fin 2) :
    rosenProj hyperbolaConstraintSet ν = Set.Ioi (0 : ℝ) := by
  ext t; rw [mem_rosenProj_iff, Set.mem_Ioi]; fin_cases ν
  · exact ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ hx.1, fun ht ↦
      ⟨!₂[t, 1 / t], ⟨ht, by simp [mul_inv_cancel₀ ht.ne']⟩, rfl⟩⟩
  · refine ⟨fun ⟨x, hx, hxt⟩ ↦ ?_, fun ht ↦
      ⟨!₂[1 / t, t], ⟨one_div_pos.mpr ht, by simp [inv_mul_cancel₀ ht.ne']⟩, rfl⟩⟩
    change x 1 = t at hxt; rw [← hxt]; by_contra! hle
    linarith [hx.2, mul_nonpos_of_nonneg_of_nonpos hx.1.le hle]

/-- Neither coordinate projection of `PaperLib.GameTheory.hyperbolaConstraintSet` is closed. -/
theorem not_isClosed_rosenProj_hyperbolaConstraintSet (ν : Fin 2) :
    ¬ IsClosed (rosenProj hyperbolaConstraintSet ν) := by
  rw [rosenProj_hyperbolaConstraintSet ν]; intro hclosed
  exact (Set.mem_Ioi.mp (hclosed.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun _ ↦ Nat.one_div_pos_of_nat))).false

/-- Shifted separable quadratic loss `θ ν x = (x ν - 1) ^ 2` for `ν : Fin 2`. -/
def hyperbolaShiftedLoss (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x ν - 1) ^ 2

/-- Definitional equality for `PaperLib.GameTheory.hyperbolaShiftedLoss`. -/
theorem hyperbolaShiftedLoss_def (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolaShiftedLoss ν x = (x ν - 1) ^ 2 := by rfl

/-- Pointwise evaluation formula for `PaperLib.GameTheory.hyperbolaShiftedLoss`. -/
@[grind =] theorem hyperbolaShiftedLoss_apply (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolaShiftedLoss ν x = (x ν - 1) ^ 2 := by rfl

/-- `(hyperbolaConstraintSet, hyperbolaShiftedLoss)` satisfies `(C₀)` at `2 * Real.sqrt 2`. -/
theorem isRosenCoerciveC0_hyperbolaShiftedLoss :
    IsRosenCoerciveC0 hyperbolaConstraintSet hyperbolaShiftedLoss (2 * Real.sqrt 2) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hy_X : y ∈ hyperbolaConstraintSet := by rw [mem_hyperbolaConstraintSet_iff]; norm_num [y]
  have hy_norm : ‖y‖ < 2 * Real.sqrt 2 := by
    have hsq : ‖y‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [y]
    linarith [((Real.sqrt_eq_iff_eq_sq zero_le_two (norm_nonneg y)).mpr hsq.symm).symm]
  refine ⟨by positivity, ⟨y, hy_X, by simpa [Metric.mem_closedBall, dist_zero_right] using
    hy_norm.le⟩, fun x _ _ ↦ ⟨y, hy_X, hy_norm, fun ν ↦ ?_⟩⟩
  fin_cases ν <;> simp [hyperbolaShiftedLoss_apply, playerUpdate_self, y, sq_nonneg]

/-- `!₂[1, 1]` is a Rosen equilibrium of `(hyperbolaConstraintSet, hyperbolaShiftedLoss)`. -/
theorem isRosenGenNashEquilibrium_hyperbolaShiftedLoss_one_one :
    IsRosenGenNashEquilibrium hyperbolaConstraintSet hyperbolaShiftedLoss !₂[1, 1] := by
  refine isRosenGenNashEquilibrium_iff.mpr ⟨by rw [mem_hyperbolaConstraintSet_iff]; norm_num,
    fun ν z _ ↦ ?_⟩
  fin_cases ν <;> simp [hyperbolaShiftedLoss_apply, playerUpdate_self, sq_nonneg]

private lemma not_isRosenCoerciveC3_hyperbolaConstraintSet
    (θ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsRosenCoerciveC3 hyperbolaConstraintSet θ ρ := by
  intro hC3
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / (ρ + 1), ρ + 1]
  have hx_X : x ∈ hyperbolaConstraintSet := ⟨one_div_pos.mpr (by linarith), by
    change 1 ≤ (1 / (ρ + 1)) * (ρ + 1); rw [one_div_mul_cancel (by linarith)]⟩
  have hx_notBall : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    have hx1 : ‖x 1‖ = ρ + 1 := by simpa [x] using abs_of_nonneg (by linarith : 0 ≤ ρ + 1)
    linarith
  obtain ⟨y, hy_box, hy_norm, _⟩ := hC3.2.2 x ⟨hx_X, hx_notBall⟩
  have h1 := (mem_rosenBox_iff.mp hy_box) 1
  rw [mem_rosenSlice_iff, mem_hyperbolaConstraintSet_iff,
    playerUpdate_of_ne x (by decide : (0 : Fin 2) ≠ 1), playerUpdate_self] at h1
  have hprod : 1 ≤ (1 / (ρ + 1)) * y 1 := h1.2
  have hne : ρ + 1 ≠ 0 := by linarith
  have hy1 : ρ + 1 ≤ y 1 := by
    have hmul := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ ρ + 1)
    have hid : (ρ + 1) * ((1 / (ρ + 1)) * y 1) = y 1 := by field_simp
    linarith
  have hnorm : y 1 ≤ ‖y‖ := by
    simpa [Real.norm_of_nonneg (by linarith : 0 ≤ y 1)] using PiLp.norm_apply_le y 1
  linarith [hy1.trans hnorm]

/-- `(hyperbolaConstraintSet, hyperbolaShiftedLoss)` fails `(C₃)` at every `ρ > 0`. -/
theorem not_isRosenCoerciveC3_hyperbolaShiftedLoss {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsRosenCoerciveC3 hyperbolaConstraintSet hyperbolaShiftedLoss ρ :=
  not_isRosenCoerciveC3_hyperbolaConstraintSet hyperbolaShiftedLoss hρ

/-- Discontinuous 1-player loss `x ↦ if x 0 = 0 then -1 else |x 0|`. -/
noncomputable def originDipLoss (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 = 0 then -1 else |x 0|

/-- Definitional equality for `PaperLib.GameTheory.originDipLoss`. -/
theorem originDipLoss_def (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    originDipLoss ν x = if x 0 = 0 then -1 else |x 0| := by rfl

/-- Pointwise evaluation formula for `PaperLib.GameTheory.originDipLoss`. -/
@[grind =] theorem originDipLoss_apply (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    originDipLoss ν x = if x 0 = 0 then -1 else |x 0| := by rfl

private lemma isPseudoContinuous_realDip :
    IsPseudoContinuous (fun t : ℝ ↦ if t = 0 then (-1 : ℝ) else |t|) := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then -1 else |t|
  refine ⟨isUpperPseudoContinuous_iff_isOpen.mpr fun y ↦ ?_,
    isLowerPseudoContinuous_iff_isOpen.mpr fun y ↦ ?_⟩
  · by_cases hy : y = 0
    · refine (show {t : ℝ | g t < g y} = ∅ from ?_) ▸ isOpen_empty
      ext t; simp only [g, hy, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases ht : t = 0 <;> simp [ht]; linarith [abs_nonneg t]
    · refine (show {t : ℝ | g t < g y} = Set.Ioo (-|y|) |y| from ?_) ▸ isOpen_Ioo
      ext t; simp only [g, hy, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ioo]
      by_cases ht : t = 0
      · have hy_pos := abs_pos.mpr hy
        simp only [ht, ↓reduceIte]; exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
      · simp [ht, abs_lt]
  · by_cases hy : y = 0
    · refine (show {t : ℝ | g y < g t} = ({0} : Set ℝ)ᶜ from ?_) ▸ isClosed_singleton.isOpen_compl
      ext t; simp only [g, hy, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      by_cases ht : t = 0
      · simp [ht]
      · simp only [ht, ↓reduceIte, not_false_eq_true, iff_true]; linarith [abs_nonneg t]
    · refine (show {t : ℝ | g y < g t} = Set.Iio (-|y|) ∪ Set.Ioi |y| from ?_) ▸
        isOpen_Iio.union isOpen_Ioi
      ext t; simp only [g, hy, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio,
        Set.mem_Ioi]
      by_cases ht : t = 0
      · have hy_pos := abs_pos.mpr hy
        simp only [ht, ↓reduceIte]; exact ⟨fun _ ↦ by linarith, by rintro (h | h) <;> linarith⟩
      · simp only [ht, ↓reduceIte, lt_abs]; rw [lt_neg, or_comm]

/-- `PaperLib.GameTheory.originDipLoss ν` is pseudo-continuous for every `ν : Fin 1`. -/
theorem isPseudoContinuous_originDipLoss (ν : Fin 1) :
    IsPseudoContinuous (originDipLoss ν) := by
  have heq : originDipLoss ν = (fun t : ℝ ↦ if t = 0 then (-1 : ℝ) else |t|) ∘
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by ext x; simp [originDipLoss_apply]
  rw [heq]
  exact isPseudoContinuous_realDip.comp_continuous (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

/-- `PaperLib.GameTheory.originDipLoss ν` is globally semi-strictly quasiconvex in player `ν`'s
variable. -/
theorem isSemiStrictlyQuasiconvexOn_originDipLoss (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ originDipLoss ν (playerUpdate x ν y)) := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then -1 else |t|
  have heq : (fun y ↦ originDipLoss ν (playerUpdate x ν y)) = g := by
    ext y; fin_cases ν; simp [g, originDipLoss_apply, playerUpdate_self]
  rw [heq, isSemiStrictlyQuasiconvexOn_iff, quasiconvexOn_iff_le_max]
  have hg_ge : ∀ t : ℝ, -1 ≤ g t := fun t ↦ by
    by_cases ht : t = 0 <;> simp [g, ht]; linarith [abs_nonneg t]
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, fun u _ v _ huv t ht0 ht1 ↦ ?_⟩
  · simp only [smul_eq_mul]
    by_cases hcomb : a * u + b * v = 0
    · simp only [g, hcomb, ↓reduceIte]; exact (hg_ge u).trans (le_max_left _ _)
    · simp only [g, hcomb, ↓reduceIte]
      have hub : a * |u| ≤ a * max (g u) (g v) := by
        by_cases hu : u = 0
        · have hv : v ≠ 0 := fun hv0 ↦ hcomb (by simp [hu, hv0])
          simpa [hu] using mul_nonneg ha ((abs_nonneg v).trans (by simp [g, hv]))
        · exact mul_le_mul_of_nonneg_left (by simp [g, hu]) ha
      have hvb : b * |v| ≤ b * max (g u) (g v) := by
        by_cases hv : v = 0
        · have hu : u ≠ 0 := fun hu0 ↦ hcomb (by simp [hu0, hv])
          simpa [hv] using mul_nonneg hb ((abs_nonneg u).trans (by simp [g, hu]))
        · exact mul_le_mul_of_nonneg_left (by simp [g, hv]) hb
      calc |a * u + b * v| ≤ a * |u| + b * |v| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * u) (b * v)
        _ ≤ a * max (g u) (g v) + b * max (g u) (g v) := add_le_add hub hvb
        _ = max (g u) (g v) := by rw [← add_mul, hab, one_mul]
  · have hv : v ≠ 0 := by rintro rfl; have := hg_ge u; simp only [g, ↓reduceIte] at huv; linarith
    have hu_lt : |u| < |v| := by
      by_cases hu : u = 0 <;> [simpa [hu] using abs_pos.mpr hv; simpa [g, hu, hv] using huv]
    simp only [smul_eq_mul]
    by_cases hcomb : t * u + (1 - t) * v = 0
    · simp only [g, hcomb, ↓reduceIte, hv]; linarith [abs_pos.mpr hv]
    · simp only [g, hcomb, ↓reduceIte, hv]
      calc |t * u + (1 - t) * v| ≤ t * |u| + (1 - t) * |v| := by
            simpa [abs_mul, abs_of_nonneg ht0.le, abs_of_nonneg (sub_nonneg.mpr ht1.le)] using
              abs_add_le (t * u) ((1 - t) * v)
        _ < t * |v| + (1 - t) * |v| := by linarith [mul_lt_mul_of_pos_left hu_lt ht0]
        _ = |v| := by ring

/-- `PaperLib.GameTheory.originDipLoss ν` fails convexity in player `ν`'s variable on
`Set.univ`. -/
theorem not_convexOn_originDipLoss (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    ¬ ConvexOn ℝ Set.univ (fun y ↦ originDipLoss ν (playerUpdate x ν y)) := by
  intro hc
  have h := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain rfl : ν = 0 := Subsingleton.elim ν 0
  simp only [originDipLoss_apply, smul_eq_mul] at h; norm_num [playerUpdate_self] at h

private lemma originDipLoss_zero_le (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    originDipLoss ν 0 ≤ originDipLoss ν x := by
  by_cases hx : x 0 = 0 <;> simp [originDipLoss_apply, hx]; linarith [abs_nonneg (x 0)]

/-- `PaperLib.GameTheory.originDipLoss` satisfies coerciveness `(C₁)` on `Set.univ` at `ρ = 1`. -/
theorem isRosenCoerciveC1_originDipLoss : IsRosenCoerciveC1 Set.univ originDipLoss 1 := by
  refine ⟨one_pos, ⟨0, Set.mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, fun x _ _ ↦
    ⟨0, mem_rosenBox_iff.mpr fun _ ↦ by simp [mem_rosenSlice_iff], fun ν ↦ ?_⟩⟩
  obtain rfl : ν = 0 := Subsingleton.elim ν 0
  have hupd : playerUpdate x 0 0 = 0 := by ext i; fin_cases i; simp [playerUpdate_self]
  exact ⟨by simp [hupd], by simpa [hupd] using originDipLoss_zero_le 0 x⟩

/-- `PaperLib.GameTheory.originDipLoss` satisfies coerciveness `(C₂)` on `Set.univ` at `ρ = 1`. -/
theorem isRosenCoerciveC2_originDipLoss : IsRosenCoerciveC2 Set.univ originDipLoss 1 := by
  refine ⟨one_pos, ⟨0, Set.mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, fun x _ ↦
    ⟨0, mem_rosenBox_iff.mpr fun _ ↦ by simp [mem_rosenSlice_iff], fun ν ↦ ?_⟩⟩
  obtain rfl : ν = 0 := Subsingleton.elim ν 0
  have hupd : playerUpdate x 0 0 = 0 := by ext i; fin_cases i; simp [playerUpdate_self]
  exact ⟨by simp [hupd], by simpa [hupd] using originDipLoss_zero_le 0 x⟩

/-- Unbounded 1-player equilibrium existence for `PaperLib.GameTheory.originDipLoss` on
`Set.univ`. -/
theorem exists_isRosenGenNashEquilibrium_originDipLoss :
    ∃ x, IsRosenGenNashEquilibrium Set.univ originDipLoss x :=
  exists_isRosenGenNashEquilibrium_of_isRosenCoerciveC1 isClosed_univ convex_univ
    isPseudoContinuous_originDipLoss isSemiStrictlyQuasiconvexOn_originDipLoss
    isRosenCoerciveC1_originDipLoss

/-- Nonnegative half-line `{x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}`. -/
def nonnegRaySet : Set (EuclideanSpace ℝ (Fin 1)) := {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}

/-- Definitional equality for `PaperLib.GameTheory.nonnegRaySet`. -/
theorem nonnegRaySet_def : nonnegRaySet = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.nonnegRaySet`. -/
@[simp, grind =] theorem mem_nonnegRaySet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ nonnegRaySet ↔ 0 ≤ x 0 := Iff.rfl

/-- 1-player loss `θ 0 x = min 0 (1 - x 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
def rayMinZeroOneSubLoss (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := min 0 (1 - x 0)

/-- Definitional equality for `PaperLib.GameTheory.rayMinZeroOneSubLoss`. -/
theorem rayMinZeroOneSubLoss_def (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    rayMinZeroOneSubLoss ν x = min 0 (1 - x 0) := by rfl

/-- Pointwise evaluation formula for `PaperLib.GameTheory.rayMinZeroOneSubLoss`. -/
@[grind =] theorem rayMinZeroOneSubLoss_apply (ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    rayMinZeroOneSubLoss ν x = min 0 (1 - x 0) := by rfl

/-- `(nonnegRaySet, rayMinZeroOneSubLoss)` satisfies coerciveness `(C₁)` at `ρ = 1`. -/
theorem isRosenCoerciveC1_rayMinZeroOneSubLoss :
    IsRosenCoerciveC1 nonnegRaySet rayMinZeroOneSubLoss 1 := by
  refine ⟨one_pos, ⟨0, by simp [nonnegRaySet], Metric.mem_closedBall_self zero_le_one⟩,
    fun x hx hx_norm ↦ ⟨0, mem_rosenBox_iff.mpr fun ν ↦ by
      obtain rfl : ν = 0 := Subsingleton.elim ν 0
      simp [mem_rosenSlice_iff, nonnegRaySet, playerUpdate_self],
      fun ν ↦ ?_⟩⟩
  obtain rfl : ν = 0 := Subsingleton.elim ν 0
  have hupd : playerUpdate x 0 0 = 0 := by ext i; fin_cases i; simp [playerUpdate_self]
  have hx_abs : |x 0| = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hx_norm
    simpa [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using hx_norm
  have hx0 : x 0 = 1 := by rwa [abs_of_nonneg (mem_nonnegRaySet_iff.mp hx)] at hx_abs
  exact ⟨by simp [hupd], by simp [rayMinZeroOneSubLoss_apply, hupd, hx0]⟩

/-- `(nonnegRaySet, rayMinZeroOneSubLoss)` fails coerciveness `(C₃)` at every `ρ > 0`. -/
theorem not_isRosenCoerciveC3_rayMinZeroOneSubLoss {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsRosenCoerciveC3 nonnegRaySet rayMinZeroOneSubLoss ρ := by
  intro hC3
  let x : EuclideanSpace ℝ (Fin 1) := !₂[ρ + 1]
  have hx_mem : x ∈ nonnegRaySet := by rw [mem_nonnegRaySet_iff]; change 0 ≤ ρ + 1; linarith
  have hx_notBall : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have h0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have hx0 : ‖x 0‖ = ρ + 1 := by simpa [x] using abs_of_nonneg (by linarith : 0 ≤ ρ + 1)
    linarith
  obtain ⟨y, _, hy_norm, hy_le⟩ := hC3.2.2 x ⟨hx_mem, hx_notBall⟩
  have hy0_lt : y 0 < ρ := (le_abs_self (y 0)).trans_lt
    ((by simpa using PiLp.norm_apply_le y 0 : |y 0| ≤ ‖y‖).trans_lt hy_norm)
  have hle := hy_le 0
  simp only [rayMinZeroOneSubLoss_apply, playerUpdate_self] at hle
  have hx_min : min (0 : ℝ) (1 - x 0) = -ρ := by
    change min (0 : ℝ) (1 - (ρ + 1)) = -ρ; rw [min_eq_right (by linarith)]; ring
  rw [hx_min] at hle; rcases min_le_iff.mp hle with h0 | h1 <;> linarith

/-- `(nonnegRaySet, rayMinZeroOneSubLoss)` has no Rosen generalized Nash equilibrium. -/
theorem not_exists_isRosenGenNashEquilibrium_rayMinZeroOneSubLoss :
    ¬ ∃ x, IsRosenGenNashEquilibrium nonnegRaySet rayMinZeroOneSubLoss x := by
  rintro ⟨x, hx⟩
  let z : ℝ := max 2 (x 0 + 1)
  have hle := hx.le (ν := 0) (y := z) (by
    rw [mem_rosenSlice_iff, mem_nonnegRaySet_iff, playerUpdate_self]
    exact (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
  simp only [rayMinZeroOneSubLoss_apply, playerUpdate_self] at hle
  rw [show min (0 : ℝ) (1 - z) = 1 - z from
    min_eq_right (by linarith [show (2 : ℝ) ≤ z from le_max_left _ _])] at hle
  rcases min_le_iff.mp hle with h0 | h1
  · linarith [show (2 : ℝ) ≤ z from le_max_left _ _]
  · linarith [show x 0 + 1 ≤ z from le_max_right _ _]

/-- Squared Euclidean norm loss `θ ν x = (x 0) ^ 2 + (x 1) ^ 2`. -/
def hyperbolaNormSqLoss (_ : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Definitional equality for `PaperLib.GameTheory.hyperbolaNormSqLoss`. -/
theorem hyperbolaNormSqLoss_def (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolaNormSqLoss ν x = x 0 ^ 2 + x 1 ^ 2 := by rfl

/-- Pointwise evaluation formula for `PaperLib.GameTheory.hyperbolaNormSqLoss`. -/
@[grind =] theorem hyperbolaNormSqLoss_apply (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolaNormSqLoss ν x = x 0 ^ 2 + x 1 ^ 2 := by rfl

/-- `(hyperbolaConstraintSet, hyperbolaNormSqLoss)` fails coerciveness `(C₃)` at every `ρ > 0`. -/
theorem not_isRosenCoerciveC3_hyperbolaNormSqLoss {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsRosenCoerciveC3 hyperbolaConstraintSet hyperbolaNormSqLoss ρ :=
  not_isRosenCoerciveC3_hyperbolaConstraintSet hyperbolaNormSqLoss hρ

/-- `(hyperbolaConstraintSet, hyperbolaNormSqLoss)` fails coerciveness `(C₀)` at every `ρ > 0`
(refuting the claim in Calderón–Cotrina that `(x₀² + x₁², x₀² + x₁²)` satisfies `(C₀)` on
`hyperbolaConstraintSet`). -/
theorem not_isRosenCoerciveC0_hyperbolaNormSqLoss {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsRosenCoerciveC0 hyperbolaConstraintSet hyperbolaNormSqLoss ρ := by
  intro hC0
  by_cases hsmall : ρ < Real.sqrt 2
  · obtain ⟨x, hx, hx_ball⟩ := hC0.nonempty_inter_closedBall
    have hx_norm : ‖x‖ < Real.sqrt 2 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball : ‖x‖ ≤ ρ).trans_lt hsmall
    have hsq : ‖x‖ ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [norm_nonneg x]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt zero_le_two] at hsq
    nlinarith [sq_nonneg (x 0 - x 1), hx.2]
  · have hρ2 : 2 ≤ ρ ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) (le_of_not_gt hsmall)
      rwa [Real.mul_self_sqrt zero_le_two, ← sq] at h
    have hdisc : 0 ≤ ρ ^ 4 - 4 := by nlinarith
    let u : ℝ := (ρ ^ 2 + Real.sqrt (ρ ^ 4 - 4)) / 2
    have hu_pos : 0 < u := by dsimp [u]; linarith [Real.sqrt_nonneg (ρ ^ 4 - 4)]
    let t : ℝ := Real.sqrt u
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hu_pos
    have hu_inv : u⁻¹ = (ρ ^ 2 - Real.sqrt (ρ ^ 4 - 4)) / 2 := inv_eq_of_mul_eq_one_right (by
      dsimp [u]; have hsq := Real.sq_sqrt hdisc
      linarith [show ((ρ ^ 2 + Real.sqrt (ρ ^ 4 - 4)) / 2) *
          ((ρ ^ 2 - Real.sqrt (ρ ^ 4 - 4)) / 2) =
          (ρ ^ 4 - (Real.sqrt (ρ ^ 4 - 4)) ^ 2) / 4 from by ring])
    let x : EuclideanSpace ℝ (Fin 2) := !₂[t, 1 / t]
    have hx_X : x ∈ hyperbolaConstraintSet := ⟨ht_pos, by simp [x, mul_inv_cancel₀ ht_pos.ne']⟩
    have hx_norm_sq : ‖x‖ ^ 2 = ρ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; change t ^ 2 + (1 / t) ^ 2 = ρ ^ 2
      rw [one_div, inv_pow, Real.sq_sqrt hu_pos.le, hu_inv]; dsimp [u]; ring
    obtain ⟨y, hy_X, hy_lt, hy_le⟩ := hC0.2.2 x hx_X (by nlinarith [norm_nonneg x])
    have hy_sq0 : y 0 ^ 2 ≤ x 0 ^ 2 := by
      have h0 := hy_le 0; simp only [hyperbolaNormSqLoss_apply, playerUpdate_self,
        playerUpdate_of_ne x (by decide : (1 : Fin 2) ≠ 0)] at h0; linarith
    have hy_sq1 : y 1 ^ 2 ≤ x 1 ^ 2 := by
      have h1 := hy_le 1; simp only [hyperbolaNormSqLoss_apply, playerUpdate_self,
        playerUpdate_of_ne x (by decide : (0 : Fin 2) ≠ 1)] at h1; linarith
    have hy1_pos : 0 < y 1 := by nlinarith [hy_X.1, hy_X.2]
    have hx1_pos : 0 < x 1 := by change 0 < 1 / t; positivity
    have hy0_le : y 0 ≤ x 0 := by nlinarith [hy_X.1, hx_X.1]
    have hy1_le : y 1 ≤ x 1 := by nlinarith
    have hy_sq_lt : y 0 ^ 2 + y 1 ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using
        (show ‖y‖ ^ 2 < ‖x‖ ^ 2 by nlinarith [norm_nonneg y])
    have hmul_eq : x 0 * x 1 = 1 := by change t * (1 / t) = 1; exact mul_one_div_cancel ht_pos.ne'
    have hy_mul_lt : y 0 * y 1 < 1 := by
      rw [← hmul_eq]; rcases lt_or_eq_of_le hy0_le with h0_lt | h0_eq
      · exact (mul_le_mul_of_nonneg_left hy1_le hy_X.1.le).trans_lt
          (mul_lt_mul_of_pos_right h0_lt hx1_pos)
      · rw [h0_eq] at hy_sq_lt ⊢; exact mul_lt_mul_of_pos_left (by nlinarith) hx_X.1
    linarith [hy_X.2]

end CoercivenessWitnesses

end PaperLib.GameTheory

end
