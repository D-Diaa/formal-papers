/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FirstOrder.MixtureFrankWolfe.Basic

/-!
# Inexact Mixture Frank–Wolfe Convergence and Two-Regime Stopping Guarantees

Convergence analysis for inexact Frank–Wolfe optimization on abstract convex-mixture spaces
`(amb, mix)` equipped with `PaperLib.Optimization.HasGSmoothOn` and
`PaperLib.Optimization.IsConcaveOnMix`:

1. **Two-regime step-size schedule**: `PaperLib.Optimization.twoRegimeStepSize K k`, following
   `TauCeti.frankWolfeStepSize k` (`2 / (k + 2)`) for `k < K` and freezing at
   `TauCeti.frankWolfeStepSize K` (`2 / (K + 2)`) for `K ≤ k`, with positivity, unit-interval,
   and branch evaluation API.
2. **Inexact mixture Frank–Wolfe sequences**: `PaperLib.Optimization.IsInexactMixtureFWSeqOn`,
   capturing `δ`-inexact directional-derivative maximization oracles with automatic `BddAbove`
   and `sSup` gap bounds derived from `oracle_le`, plus accuracy monotonicity `.mono_accuracy`.
3. **One-step curvature and suboptimality inequalities**: directional-derivative upper bounds
   (`mixtureDeriv_le_of_hasGSmoothOn`, `bddAbove_mixtureDeriv_of_hasGSmoothOn`), concave gap
   lower bounds (`sub_le_sSup_mixtureDeriv_of_isConcaveOnMix`), one-step Frank–Wolfe gap bounds
   (`one_step_gap_le`, `one_step_gap_le_sSup`), and one-step suboptimality recursions
   (`one_step_suboptimality_le`, `one_step_suboptimality_le_sSup`).
4. **A priori `O(1 / k)` primal suboptimality**: `sub_le_apriori_of_step_eq` (for any schedule
   matching `TauCeti.frankWolfeStepSize` on `j < K`) and
   `sub_le_apriori_of_isInexactMixtureFWSeqOn`, establishing `4 * C * (1 + δ) / (k + 2)` for
   all `k ≥ 1`.
5. **A posteriori two-regime gap certificates and explicit `ε`-stopping**:
   `exists_mixtureDeriv_le_of_twoRegime`, `sub_le_of_twoRegime_gap_le`, `twoRegimeHorizon`,
   `exists_eps_gap_of_twoRegimeHorizon`, and `sub_le_eps_of_twoRegimeHorizon_gap_le`.

## Main definitions

- `PaperLib.Optimization.twoRegimeStepSize`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn`,
  `PaperLib.Optimization.twoRegimeHorizon`.

## Main results

- `PaperLib.Optimization.twoRegimeStepSize_def`,
  `PaperLib.Optimization.twoRegimeStepSize_of_lt`,
  `PaperLib.Optimization.twoRegimeStepSize_of_le`,
  `PaperLib.Optimization.twoRegimeStepSize_pos`,
  `PaperLib.Optimization.twoRegimeStepSize_nonneg`,
  `PaperLib.Optimization.twoRegimeStepSize_le_one`,
  `PaperLib.Optimization.twoRegimeStepSize_mem_Ioc`,
  `PaperLib.Optimization.twoRegimeStepSize_mem_Icc`.
- `PaperLib.Optimization.isInexactMixtureFWSeqOn_def`,
  `PaperLib.Optimization.isInexactMixtureFWSeqOn_iff`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.nonneg_delta`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.mem_P`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.mem_Q`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.step_eq`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.oracle_le`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.bddAbove_mixtureDeriv`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.sSup_mixtureDeriv_le`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.le_sSup_mixtureDeriv`,
  `PaperLib.Optimization.IsInexactMixtureFWSeqOn.mono_accuracy`.
- `PaperLib.Optimization.mixtureDeriv_le_of_hasGSmoothOn`,
  `PaperLib.Optimization.mixtureDeriv_le_sSup_of_hasGSmoothOn`,
  `PaperLib.Optimization.bddAbove_mixtureDeriv_of_hasGSmoothOn`,
  `PaperLib.Optimization.mem_sub_le_sSup_mixtureDeriv_of_isConcaveOnMix`,
  `PaperLib.Optimization.sub_le_sSup_mixtureDeriv_of_isConcaveOnMix`,
  `PaperLib.Optimization.sub_le_sSup_mixtureDeriv_of_isConcaveOnMix_sSup`,
  `PaperLib.Optimization.sSup_mixtureDeriv_le_one_step`,
  `PaperLib.Optimization.one_step_gap_le`, `PaperLib.Optimization.one_step_gap_le_sSup`,
  `PaperLib.Optimization.one_step_suboptimality_le_mem`,
  `PaperLib.Optimization.one_step_suboptimality_le`,
  `PaperLib.Optimization.one_step_suboptimality_le_sSup`.
- `PaperLib.Optimization.sub_le_apriori_of_step_eq_mem`,
  `PaperLib.Optimization.sub_le_apriori_of_step_eq`,
  `PaperLib.Optimization.sub_le_apriori_of_step_eq_sSup`,
  `PaperLib.Optimization.sub_le_apriori_of_isInexactMixtureFWSeqOn_mem`,
  `PaperLib.Optimization.sub_le_apriori_of_isInexactMixtureFWSeqOn`,
  `PaperLib.Optimization.sub_le_apriori_of_isInexactMixtureFWSeqOn_sSup`.
- `PaperLib.Optimization.exists_mixtureDeriv_le_of_twoRegime`,
  `PaperLib.Optimization.sub_le_of_twoRegime_gap_le_isLUB`,
  `PaperLib.Optimization.sub_le_of_twoRegime_gap_le`.
- `PaperLib.Optimization.twoRegimeHorizon_def`,
  `PaperLib.Optimization.one_le_twoRegimeHorizon`,
  `PaperLib.Optimization.le_twoRegimeHorizon_add_two`,
  `PaperLib.Optimization.twoRegimeHorizon_div_le`,
  `PaperLib.Optimization.four_mul_one_add_div_twoRegimeHorizon_le`,
  `PaperLib.Optimization.exists_eps_gap_of_twoRegimeHorizon`,
  `PaperLib.Optimization.sub_le_eps_of_twoRegimeHorizon_gap_le_isLUB`,
  `PaperLib.Optimization.sub_le_eps_of_twoRegimeHorizon_gap_le`.

## References

- Marguerite Frank and Philip Wolfe, *An algorithm for quadratic programming*, Naval Research
  Logistics Quarterly (1956), DOI `10.1002/nav.3800030109`.
- Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Springer, Boston (2004),
  DOI `10.1007/978-1-4419-8853-9`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press
  (2004), DOI `10.1017/cbo9780511804441`.
-/

public section

noncomputable section

open Filter Set BigOperators

namespace PaperLib.Optimization

/-! ### Two-regime step sizes -/

section TwoRegimeStepSize

/-- Two-regime Frank–Wolfe step-size schedule with switching threshold `K`:
`TauCeti.frankWolfeStepSize k` (`2 / (k + 2)`) for `k < K` and constant
`TauCeti.frankWolfeStepSize K` (`2 / (K + 2)`) for `K ≤ k`. -/
@[expose]
def twoRegimeStepSize (K k : ℕ) : ℝ :=
  if k < K then TauCeti.frankWolfeStepSize k else TauCeti.frankWolfeStepSize K

/-- Definitional unfolding of `twoRegimeStepSize`. -/
theorem twoRegimeStepSize_def (K k : ℕ) :
    twoRegimeStepSize K k =
      if k < K then TauCeti.frankWolfeStepSize k else TauCeti.frankWolfeStepSize K := rfl

/-- Evaluation of `twoRegimeStepSize K k` in the open-loop regime `k < K`. -/
@[simp, grind =]
theorem twoRegimeStepSize_of_lt {K k : ℕ} (hk : k < K) :
    twoRegimeStepSize K k = TauCeti.frankWolfeStepSize k := by
  simp [twoRegimeStepSize_def, hk]

/-- Evaluation of `twoRegimeStepSize K k` in the constant-step regime `K ≤ k`. -/
@[simp, grind =]
theorem twoRegimeStepSize_of_le {K k : ℕ} (hk : K ≤ k) :
    twoRegimeStepSize K k = TauCeti.frankWolfeStepSize K := by
  simp [twoRegimeStepSize_def, not_lt.mpr hk]

/-- Every two-regime step size is strictly positive. -/
theorem twoRegimeStepSize_pos (K k : ℕ) : 0 < twoRegimeStepSize K k := by
  rcases lt_or_ge k K with hk | hk
  · rw [twoRegimeStepSize_of_lt hk]
    exact TauCeti.frankWolfeStepSize_pos k
  · rw [twoRegimeStepSize_of_le hk]
    exact TauCeti.frankWolfeStepSize_pos K

/-- Every two-regime step size is nonnegative. -/
theorem twoRegimeStepSize_nonneg (K k : ℕ) : 0 ≤ twoRegimeStepSize K k :=
  (twoRegimeStepSize_pos K k).le

/-- Every two-regime step size is at most `1`. -/
theorem twoRegimeStepSize_le_one (K k : ℕ) : twoRegimeStepSize K k ≤ 1 := by
  rcases lt_or_ge k K with hk | hk
  · rw [twoRegimeStepSize_of_lt hk]
    exact TauCeti.frankWolfeStepSize_le_one k
  · rw [twoRegimeStepSize_of_le hk]
    exact TauCeti.frankWolfeStepSize_le_one K

/-- Every two-regime step size lies in `Ioc (0 : ℝ) 1`. -/
theorem twoRegimeStepSize_mem_Ioc (K k : ℕ) : twoRegimeStepSize K k ∈ Ioc (0 : ℝ) 1 :=
  ⟨twoRegimeStepSize_pos K k, twoRegimeStepSize_le_one K k⟩

/-- Every two-regime step size lies in `Icc (0 : ℝ) 1`. -/
theorem twoRegimeStepSize_mem_Icc (K k : ℕ) : twoRegimeStepSize K k ∈ Icc (0 : ℝ) 1 :=
  ⟨twoRegimeStepSize_nonneg K k, twoRegimeStepSize_le_one K k⟩

end TwoRegimeStepSize

/-! ### Inexact mixture Frank–Wolfe sequences -/

section InexactSeq

/-- Predicate characterizing a `δ`-inexact mixture Frank–Wolfe sequence `(P, Q)` on `amb` for
functional `R`, smoothness constant `C`, and step-size schedule `step`: `0 ≤ δ`, every iterate
`P k` and direction `Q k` lies in `amb`, `P (k + 1) = mix (P k) (Q k) (step k)`, and
`mixtureDeriv mix R (P k) Q' ≤ step k * δ * C + mixtureDeriv mix R (P k) (Q k)` for all
`Q' ∈ amb`. -/
@[expose]
def IsInexactMixtureFWSeqOn {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) (R : M → ℝ)
    (C δ : ℝ) (step : ℕ → ℝ) (P Q : ℕ → M) : Prop :=
  0 ≤ δ ∧ (∀ k, P k ∈ amb) ∧ (∀ k, Q k ∈ amb) ∧
    (∀ k, P (k + 1) = mix (P k) (Q k) (step k)) ∧
    ∀ k, ∀ Q' ∈ amb,
      mixtureDeriv mix R (P k) Q' ≤ step k * δ * C + mixtureDeriv mix R (P k) (Q k)

/-- Definitional unfolding of `IsInexactMixtureFWSeqOn`. -/
theorem isInexactMixtureFWSeqOn_def {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) (R : M → ℝ)
    (C δ : ℝ) (step : ℕ → ℝ) (P Q : ℕ → M) :
    IsInexactMixtureFWSeqOn mix amb R C δ step P Q =
      (0 ≤ δ ∧ (∀ k, P k ∈ amb) ∧ (∀ k, Q k ∈ amb) ∧
        (∀ k, P (k + 1) = mix (P k) (Q k) (step k)) ∧
        ∀ k, ∀ Q' ∈ amb,
          mixtureDeriv mix R (P k) Q' ≤ step k * δ * C + mixtureDeriv mix R (P k) (Q k)) :=
  rfl

/-- Equivalence characterization of `IsInexactMixtureFWSeqOn`. -/
@[grind =]
theorem isInexactMixtureFWSeqOn_iff {M : Type*} {mix : M → M → ℝ → M} {amb : Set M}
    {R : M → ℝ} {C δ : ℝ} {step : ℕ → ℝ} {P Q : ℕ → M} :
    IsInexactMixtureFWSeqOn mix amb R C δ step P Q ↔
      0 ≤ δ ∧ (∀ k, P k ∈ amb) ∧ (∀ k, Q k ∈ amb) ∧
        (∀ k, P (k + 1) = mix (P k) (Q k) (step k)) ∧
        ∀ k, ∀ Q' ∈ amb,
          mixtureDeriv mix R (P k) Q' ≤ step k * δ * C + mixtureDeriv mix R (P k) (Q k) :=
  Iff.rfl

namespace IsInexactMixtureFWSeqOn

variable {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ}
  {C δ : ℝ} {step : ℕ → ℝ} {P Q : ℕ → M}

/-- Nonnegativity of the inexactness tolerance `δ`. -/
theorem nonneg_delta (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) : 0 ≤ δ := h.1

/-- Membership `P k ∈ amb` of every iterate. -/
theorem mem_P (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ) : P k ∈ amb := h.2.1 k

/-- Membership `Q k ∈ amb` of every oracle point. -/
theorem mem_Q (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ) : Q k ∈ amb := h.2.2.1 k

/-- Mixture update identity `P (k + 1) = mix (P k) (Q k) (step k)`. -/
theorem step_eq (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ) :
    P (k + 1) = mix (P k) (Q k) (step k) := h.2.2.2.1 k

/-- Additive `δ`-inexact linear-maximization oracle inequality at step `k`. -/
theorem oracle_le (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ)
    {Q' : M} (hQ' : Q' ∈ amb) :
    mixtureDeriv mix R (P k) Q' ≤ step k * δ * C + mixtureDeriv mix R (P k) (Q k) :=
  h.2.2.2.2 k Q' hQ'

/-- Boundedness above of the directional-derivative image `{mixtureDeriv mix R (P k) Q' | Q' ∈ amb}`
derived directly from the oracle inequality. -/
theorem bddAbove_mixtureDeriv (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ) :
    BddAbove ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) := by
  refine ⟨step k * δ * C + mixtureDeriv mix R (P k) (Q k), ?_⟩
  rintro _ ⟨Q', hQ', rfl⟩
  exact h.oracle_le k hQ'

/-- Upper bound on the Frank–Wolfe gap `sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb)`
at step `k`. -/
theorem sSup_mixtureDeriv_le (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ) :
    sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤
      step k * δ * C + mixtureDeriv mix R (P k) (Q k) := by
  refine csSup_le (Set.Nonempty.image _ ⟨Q k, h.mem_Q k⟩) ?_
  rintro _ ⟨Q', hQ', rfl⟩
  exact h.oracle_le k hQ'

/-- Any feasible direction `Q' ∈ amb` satisfies `mixtureDeriv mix R (P k) Q' ≤ sSup (...)`. -/
theorem le_sSup_mixtureDeriv (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q) (k : ℕ)
    {Q' : M} (hQ' : Q' ∈ amb) :
    mixtureDeriv mix R (P k) Q' ≤ sSup ((fun z ↦ mixtureDeriv mix R (P k) z) '' amb) :=
  le_csSup (h.bddAbove_mixtureDeriv k) (mem_image_of_mem _ hQ')

/-- Monotonicity of `IsInexactMixtureFWSeqOn` in the accuracy parameter `δ ≤ δ'` when `0 ≤ C`
and `0 ≤ step k` for all `k`. -/
theorem mono_accuracy (h : IsInexactMixtureFWSeqOn mix amb R C δ step P Q)
    (hC : 0 ≤ C) (hstep : ∀ k, 0 ≤ step k) {δ' : ℝ} (hδ : δ ≤ δ') :
    IsInexactMixtureFWSeqOn mix amb R C δ' step P Q := by
  refine ⟨h.nonneg_delta.trans hδ, h.mem_P, h.mem_Q, h.step_eq, fun k Q' hQ' ↦ ?_⟩
  have hmul : step k * δ * C ≤ step k * δ' * C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (hstep k)) hC
  exact (h.oracle_le k hQ').trans (by linarith)

end IsInexactMixtureFWSeqOn

end InexactSeq

/-! ### One-step curvature inequality and suboptimality recursion -/

section OneStep

variable {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ} {C : ℝ}

/-- For a mixture-concave and `C`-`G`-smooth functional `R` on a convex-mixture set `(amb, mix)`
bounded above by `RStar`, every directional derivative at `P ∈ amb` satisfies
`mixtureDeriv mix R P Q ≤ C + RStar - R P` for all `Q ∈ amb`. -/
theorem mixtureDeriv_le_of_hasGSmoothOn (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    {RStar : ℝ} (hRStar : ∀ z ∈ amb, R z ≤ RStar) {P : M} (hP : P ∈ amb) :
    ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ C + RStar - R P := by
  intro Q hQ
  have hspec := hG.spec hP hQ ⟨zero_le_one, le_rfl⟩
  rw [hmix.mix_one hP hQ, one_pow, one_mul] at hspec
  have hconc := sub_le_mixtureDeriv_of_isConcaveOnMix hR hQ hP ⟨_, hG.hasMixtureDerivAt hQ hP⟩
  have hQR := hRStar Q hQ
  linarith

/-- Supremum version of `mixtureDeriv_le_of_hasGSmoothOn` when `BddAbove (R '' amb)`. -/
theorem mixtureDeriv_le_sSup_of_hasGSmoothOn (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hbdd : BddAbove (R '' amb)) {P : M} (hP : P ∈ amb) :
    ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ C + sSup (R '' amb) - R P :=
  mixtureDeriv_le_of_hasGSmoothOn hmix hR hG (fun _ hz ↦ le_csSup hbdd (mem_image_of_mem R hz)) hP

/-- Under mixture-concavity, `G`-smoothness, and `BddAbove (R '' amb)`, the directional-derivative
image `(fun Q ↦ mixtureDeriv mix R P Q) '' amb` is bounded above at every `P ∈ amb`. -/
theorem bddAbove_mixtureDeriv_of_hasGSmoothOn (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hbdd : BddAbove (R '' amb)) {P : M} (hP : P ∈ amb) :
    BddAbove ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) := by
  obtain ⟨RStar, hRStar⟩ := hbdd
  refine ⟨C + RStar - R P, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact mixtureDeriv_le_of_hasGSmoothOn hmix hR hG
    (fun z hz ↦ hRStar (mem_image_of_mem R hz)) hP Q hQ

/-- For any feasible point `z ∈ amb` and `P ∈ amb`, mixture-concavity bounds `R z - R P` above by
the Frank–Wolfe gap `sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb)`, assuming directional
differentiability and boundedness above of the directional derivatives at `P`. -/
theorem mem_sub_le_sSup_mixtureDeriv_of_isConcaveOnMix (hR : IsConcaveOnMix mix amb R)
    {P : M} (hP : P ∈ amb) (hdiff : ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d)
    (hbdd_d : BddAbove ((fun Q ↦ mixtureDeriv mix R P Q) '' amb)) {z : M} (hz : z ∈ amb) :
    R z - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) := by
  have h1 := sub_le_mixtureDeriv_of_isConcaveOnMix hR hP hz (hdiff z hz)
  have h2 : mixtureDeriv mix R P z ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) :=
    le_csSup hbdd_d (mem_image_of_mem _ hz)
  exact h1.trans h2

/-- Under mixture-concavity, directional differentiability at `P ∈ amb`, and boundedness above
of the directional-derivative image at `P`, any least upper bound `RStar` of `R '' amb` satisfies
`RStar - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb)`. -/
theorem sub_le_sSup_mixtureDeriv_of_isConcaveOnMix (hR : IsConcaveOnMix mix amb R)
    {P : M} (hP : P ∈ amb) (hdiff : ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d)
    (hbdd_d : BddAbove ((fun Q ↦ mixtureDeriv mix R P Q) '' amb))
    {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) :
    RStar - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) := by
  have hub : R P + sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ∈ upperBounds (R '' amb) := by
    rintro _ ⟨z, hz, rfl⟩
    linarith [mem_sub_le_sSup_mixtureDeriv_of_isConcaveOnMix hR hP hdiff hbdd_d hz]
  linarith [hRStar.2 hub]

/-- `sSup (R '' amb)` version of `sub_le_sSup_mixtureDeriv_of_isConcaveOnMix` when
`BddAbove (R '' amb)`. -/
theorem sub_le_sSup_mixtureDeriv_of_isConcaveOnMix_sSup (hR : IsConcaveOnMix mix amb R)
    {P : M} (hP : P ∈ amb) (hdiff : ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d)
    (hbdd_d : BddAbove ((fun Q ↦ mixtureDeriv mix R P Q) '' amb))
    (hbdd : BddAbove (R '' amb)) :
    sSup (R '' amb) - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) :=
  sub_le_sSup_mixtureDeriv_of_isConcaveOnMix hR hP hdiff hbdd_d
    (isLUB_csSup (Set.Nonempty.image R ⟨P, hP⟩) hbdd)

private lemma mul_sSup_mixtureDeriv_le_one_step (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb) {δ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q') :
    γ * sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤
      R (mix P Q' γ) - R P + γ ^ 2 * C * (1 + δ) := by
  set Pγ := mix P Q' γ
  have hPγ : Pγ ∈ amb := hmix.mix_mem hP hQ' hγ
  have hconc := sub_le_mixtureDeriv_of_isConcaveOnMix hR hPγ hP ⟨_, hG.hasMixtureDerivAt hPγ hP⟩
  have hspec := hG.spec hP hQ' hγ
  have hhom := mixtureDeriv_mix_right hmix hP hQ' hγ ⟨_, hG.hasMixtureDerivAt hP hQ'⟩
  have hsSup : sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤
      γ * δ * C + mixtureDeriv mix R P Q' := by
    refine csSup_le (Set.Nonempty.image _ ⟨P, hP⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact horacle Q hQ
  have hmul : γ * (sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) - γ * δ * C) ≤
      γ * mixtureDeriv mix R P Q' :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.1
  linarith

/-- One-step Frank–Wolfe gap bound in terms of function ascent: for `γ ∈ Ioc (0 : ℝ) 1` and a
`γ`-step `δ`-inexact direction `Q' ∈ amb`,
`sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤ (R (mix P Q' γ) - R P) / γ + γ * C * (1 + δ)`. -/
theorem sSup_mixtureDeriv_le_one_step (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb) {δ γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q') :
    sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤
      (R (mix P Q' γ) - R P) / γ + γ * C * (1 + δ) := by
  have hmul := mul_sSup_mixtureDeriv_le_one_step hmix hR hG hP hQ' ⟨hγ.1.le, hγ.2⟩ horacle
  rw [← sub_le_iff_le_add, le_div_iff₀ hγ.1]
  linarith

/-- One-step curvature inequality (least-upper-bound form): for `γ ∈ Ioc (0 : ℝ) 1` and
`IsLUB (R '' amb) RStar`,
`RStar - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb)` and
`sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤ (R (mix P Q' γ) - R P) / γ + γ * C * (1 + δ)`. -/
theorem one_step_gap_le (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb) {δ γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q')
    {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) :
    RStar - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ∧
      sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤
        (R (mix P Q' γ) - R P) / γ + γ * C * (1 + δ) := by
  have hbdd_d : BddAbove ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) := by
    refine ⟨γ * δ * C + mixtureDeriv mix R P Q', ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact horacle Q hQ
  refine ⟨sub_le_sSup_mixtureDeriv_of_isConcaveOnMix hR hP
    (fun Q hQ ↦ ⟨_, hG.hasMixtureDerivAt hP hQ⟩) hbdd_d hRStar, ?_⟩
  exact sSup_mixtureDeriv_le_one_step hmix hR hG hP hQ' hγ horacle

/-- One-step curvature inequality (`sSup` form) assuming `BddAbove (R '' amb)`. -/
theorem one_step_gap_le_sSup (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hbdd : BddAbove (R '' amb)) {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb)
    {δ γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q') :
    sSup (R '' amb) - R P ≤ sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ∧
      sSup ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) ≤
        (R (mix P Q' γ) - R P) / γ + γ * C * (1 + δ) :=
  one_step_gap_le hmix hR hG hP hQ' hγ horacle (isLUB_csSup (Set.Nonempty.image R ⟨P, hP⟩) hbdd)

/-- Pointwise one-step suboptimality recursion: for any `z ∈ amb` and `γ ∈ Icc (0 : ℝ) 1`,
`R z - R (mix P Q' γ) ≤ γ ^ 2 * C * (1 + δ) + (1 - γ) * (R z - R P)`. -/
theorem one_step_suboptimality_le_mem (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb) {δ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q')
    {z : M} (hz : z ∈ amb) :
    R z - R (mix P Q' γ) ≤ γ ^ 2 * C * (1 + δ) + (1 - γ) * (R z - R P) := by
  have hmul := mul_sSup_mixtureDeriv_le_one_step hmix hR hG hP hQ' hγ horacle
  have hbdd_d : BddAbove ((fun Q ↦ mixtureDeriv mix R P Q) '' amb) := by
    refine ⟨γ * δ * C + mixtureDeriv mix R P Q', ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact horacle Q hQ
  have hsub := mem_sub_le_sSup_mixtureDeriv_of_isConcaveOnMix hR hP
    (fun Q hQ ↦ ⟨_, hG.hasMixtureDerivAt hP hQ⟩) hbdd_d hz
  have hγ_sub := mul_le_mul_of_nonneg_left hsub hγ.1
  linarith

/-- One-step suboptimality recursion (least-upper-bound form): for `γ ∈ Icc (0 : ℝ) 1` and
`IsLUB (R '' amb) RStar`,
`RStar - R (mix P Q' γ) ≤ γ ^ 2 * C * (1 + δ) + (1 - γ) * (RStar - R P)`. -/
theorem one_step_suboptimality_le (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb) {δ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q')
    {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) :
    RStar - R (mix P Q' γ) ≤ γ ^ 2 * C * (1 + δ) + (1 - γ) * (RStar - R P) := by
  have hub : R (mix P Q' γ) + γ ^ 2 * C * (1 + δ) + (1 - γ) * (RStar - R P) ∈
      upperBounds (R '' amb) := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem := one_step_suboptimality_le_mem hmix hR hG hP hQ' hγ horacle hz
    have h1mγ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
    have hle : R z ≤ RStar := hRStar.1 (mem_image_of_mem R hz)
    have hmul : (1 - γ) * (R z - R P) ≤ (1 - γ) * (RStar - R P) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) h1mγ
    linarith
  linarith [hRStar.2 hub]

/-- One-step suboptimality recursion (`sSup` form) assuming `BddAbove (R '' amb)`. -/
theorem one_step_suboptimality_le_sSup (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hbdd : BddAbove (R '' amb)) {P Q' : M} (hP : P ∈ amb) (hQ' : Q' ∈ amb)
    {δ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (horacle : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ γ * δ * C + mixtureDeriv mix R P Q') :
    sSup (R '' amb) - R (mix P Q' γ) ≤
      γ ^ 2 * C * (1 + δ) + (1 - γ) * (sSup (R '' amb) - R P) :=
  one_step_suboptimality_le hmix hR hG hP hQ' hγ horacle
    (isLUB_csSup (Set.Nonempty.image R ⟨P, hP⟩) hbdd)

end OneStep

/-! ### A priori `O(1 / k)` primal suboptimality -/

section APriori

variable {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ}
  {C δ : ℝ} {step : ℕ → ℝ} {P Q : ℕ → M}

/-- Pointwise prefix a priori `O(1 / k)` suboptimality bound: if `step j = frankWolfeStepSize j`
for all `j < K`, then for any `z ∈ amb` and `1 ≤ k ≤ K`,
`R z - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2)`. -/
theorem sub_le_apriori_of_step_eq_mem (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ step P Q)
    {K : ℕ} (hstep : ∀ j, j < K → step j = TauCeti.frankWolfeStepSize j)
    {z : M} (hz : z ∈ amb) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    R z - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2) := by
  have hCδ : 0 ≤ C * (1 + δ) := mul_nonneg hG.nonneg (by linarith [hseq.nonneg_delta])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction m with
  | zero =>
    have h0K : 0 < K := by omega
    have hs0 : step 0 = 1 := by
      rw [hstep 0 h0K, TauCeti.frankWolfeStepSize_zero]
    have hor0 : ∀ Q' ∈ amb, mixtureDeriv mix R (P 0) Q' ≤
        1 * δ * C + mixtureDeriv mix R (P 0) (Q 0) := by
      intro Q' hQ'
      simpa [hs0] using hseq.oracle_le 0 hQ'
    have hrec := one_step_suboptimality_le_mem hmix hR hG (hseq.mem_P 0) (hseq.mem_Q 0)
      ⟨zero_le_one, le_rfl⟩ hor0 hz
    have hp1 : P 1 = mix (P 0) (Q 0) 1 := by rw [hseq.step_eq 0, hs0]
    rw [← hp1] at hrec
    norm_num at hrec ⊢
    linarith
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m)) (by omega)
    have hmK : m + 1 < K := by omega
    have hsm : step (m + 1) = TauCeti.frankWolfeStepSize (m + 1) := hstep (m + 1) hmK
    have hor_m : ∀ Q' ∈ amb, mixtureDeriv mix R (P (m + 1)) Q' ≤
        TauCeti.frankWolfeStepSize (m + 1) * δ * C +
          mixtureDeriv mix R (P (m + 1)) (Q (m + 1)) := by
      intro Q' hQ'
      simpa [hsm] using hseq.oracle_le (m + 1) hQ'
    have hrec := one_step_suboptimality_le_mem hmix hR hG (hseq.mem_P (m + 1)) (hseq.mem_Q (m + 1))
      (TauCeti.frankWolfeStepSize_mem_Icc (m + 1)) hor_m hz
    have hp_next : P (m + 1 + 1) =
        mix (P (m + 1)) (Q (m + 1)) (TauCeti.frankWolfeStepSize (m + 1)) := by
      rw [hseq.step_eq (m + 1), hsm]
    rw [← hp_next] at hrec
    set d : ℝ := ((m + 1 : ℕ) : ℝ) + 2
    have hd_pos : 0 < d := by positivity
    have hγ_eq : TauCeti.frankWolfeStepSize (m + 1) = 2 / d :=
      TauCeti.frankWolfeStepSize_def (m + 1)
    have h1mγ : 0 ≤ 1 - TauCeti.frankWolfeStepSize (m + 1) :=
      sub_nonneg.2 (TauCeti.frankWolfeStepSize_le_one (m + 1))
    have hcomb : R z - R (P (m + 1 + 1)) ≤ 4 * C * (1 + δ) * (d - 1) / d ^ 2 := by
      have hm_step := mul_le_mul_of_nonneg_left hprev h1mγ
      have halg : (2 / d) ^ 2 * C * (1 + δ) + (1 - 2 / d) * (4 * C * (1 + δ) / d) =
          4 * C * (1 + δ) * (d - 1) / d ^ 2 := by field_simp; ring
      rw [hγ_eq] at hrec hm_step
      linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    have hsq : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
    calc 4 * C * (1 + δ) * (d - 1) * (d + 1)
        = 4 * (C * (1 + δ)) * ((d - 1) * (d + 1)) := by ring
      _ ≤ 4 * (C * (1 + δ)) * d ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 4 * C * (1 + δ) * d ^ 2 := by ring

/-- Prefix a priori `O(1 / k)` suboptimality bound (least-upper-bound form): if
`step j = frankWolfeStepSize j` for all `j < K` and `IsLUB (R '' amb) RStar`, then for all
`1 ≤ k ≤ K`, `RStar - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2)`. -/
theorem sub_le_apriori_of_step_eq (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ step P Q)
    {K : ℕ} (hstep : ∀ j, j < K → step j = TauCeti.frankWolfeStepSize j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) :
    RStar - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2) := by
  have hub : R (P k) + 4 * C * (1 + δ) / ((k : ℝ) + 2) ∈ upperBounds (R '' amb) := by
    rintro _ ⟨z, hz, rfl⟩
    linarith [sub_le_apriori_of_step_eq_mem hmix hR hG hseq hstep hz hk1 hkK]
  linarith [hRStar.2 hub]

/-- Prefix a priori `O(1 / k)` suboptimality bound (`sSup` form) assuming `BddAbove (R '' amb)`. -/
theorem sub_le_apriori_of_step_eq_sSup (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ step P Q)
    {K : ℕ} (hstep : ∀ j, j < K → step j = TauCeti.frankWolfeStepSize j)
    (hbdd : BddAbove (R '' amb)) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    sSup (R '' amb) - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2) :=
  sub_le_apriori_of_step_eq hmix hR hG hseq hstep hk1 hkK
    (isLUB_csSup (Set.Nonempty.image R ⟨P k, hseq.mem_P k⟩) hbdd)

/-- Pointwise a priori `O(1 / k)` suboptimality bound for open-loop `TauCeti.frankWolfeStepSize`:
for all `z ∈ amb` and `1 ≤ k`, `R z - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2)`. -/
theorem sub_le_apriori_of_isInexactMixtureFWSeqOn_mem (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ TauCeti.frankWolfeStepSize P Q)
    {z : M} (hz : z ∈ amb) {k : ℕ} (hk : 1 ≤ k) :
    R z - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2) :=
  sub_le_apriori_of_step_eq_mem hmix hR hG hseq (fun _ _ ↦ rfl) hz hk le_rfl

/-- A priori `O(1 / k)` primal suboptimality bound (least-upper-bound form) for open-loop
`TauCeti.frankWolfeStepSize`: for `IsLUB (R '' amb) RStar` and `1 ≤ k`,
`RStar - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2)`. -/
theorem sub_le_apriori_of_isInexactMixtureFWSeqOn (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ TauCeti.frankWolfeStepSize P Q)
    {k : ℕ} (hk : 1 ≤ k) {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) :
    RStar - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2) :=
  sub_le_apriori_of_step_eq hmix hR hG hseq (fun _ _ ↦ rfl) hk le_rfl hRStar

/-- A priori `O(1 / k)` primal suboptimality bound (`sSup` form) for open-loop
`TauCeti.frankWolfeStepSize` assuming `BddAbove (R '' amb)`. -/
theorem sub_le_apriori_of_isInexactMixtureFWSeqOn_sSup (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ TauCeti.frankWolfeStepSize P Q)
    (hbdd : BddAbove (R '' amb)) {k : ℕ} (hk : 1 ≤ k) :
    sSup (R '' amb) - R (P k) ≤ 4 * C * (1 + δ) / ((k : ℝ) + 2) :=
  sub_le_apriori_of_step_eq_sSup hmix hR hG hseq (fun _ _ ↦ rfl) hbdd hk le_rfl

end APriori

/-! ### A posteriori two-regime Frank–Wolfe gap certificates -/

section APosteriori

/-- A posteriori two-regime Frank–Wolfe gap certificate: for `1 ≤ K` and a `δ`-inexact mixture
Frank–Wolfe sequence `(P, Q)` under `twoRegimeStepSize K`, there exists an index
`k ∈ Finset.Icc K (2 * K + 1)` at which both the Frank–Wolfe gap and the observable gap are at
most `4 * C * (1 + δ) / ((K : ℝ) + 2)`. -/
theorem exists_mixtureDeriv_le_of_twoRegime {M : Type*} {mix : M → M → ℝ → M} {amb : Set M}
    {R : M → ℝ} {C δ : ℝ} {P Q : ℕ → M} (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R) {K : ℕ} (hK : 1 ≤ K)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ (twoRegimeStepSize K) P Q) :
    ∃ k ∈ Finset.Icc K (2 * K + 1),
      sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤
          4 * C * (1 + δ) / ((K : ℝ) + 2) ∧
        mixtureDeriv mix R (P k) (Q k) ≤ 4 * C * (1 + δ) / ((K : ℝ) + 2) := by
  by_contra! hcontra
  have hlt_each : ∀ k ∈ Finset.Icc K (2 * K + 1),
      R (P k) - R (P (k + 1)) < -(4 * C * (1 + δ) / ((K : ℝ) + 2) ^ 2) := by
    intro k hk
    have hk_ge : K ≤ k := (Finset.mem_Icc.1 hk).1
    have hstep_k : twoRegimeStepSize K k = TauCeti.frankWolfeStepSize K :=
      twoRegimeStepSize_of_le hk_ge
    have hor_k : ∀ Q' ∈ amb, mixtureDeriv mix R (P k) Q' ≤
        TauCeti.frankWolfeStepSize K * δ * C + mixtureDeriv mix R (P k) (Q k) := by
      intro Q' hQ'
      simpa [hstep_k] using hseq.oracle_le k hQ'
    have hmul := mul_sSup_mixtureDeriv_le_one_step hmix hR hG (hseq.mem_P k) (hseq.mem_Q k)
      (TauCeti.frankWolfeStepSize_mem_Icc K) hor_k
    have hpk : P (k + 1) = mix (P k) (Q k) (TauCeti.frankWolfeStepSize K) := by
      rw [hseq.step_eq k, hstep_k]
    rw [← hpk] at hmul
    have hgt : 4 * C * (1 + δ) / ((K : ℝ) + 2) <
        sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) := by
      by_contra! hle
      exact absurd ((hseq.le_sSup_mixtureDeriv k (hseq.mem_Q k)).trans hle)
        (not_le.mpr (hcontra k hk hle))
    have hγ_pos : 0 < TauCeti.frankWolfeStepSize K := TauCeti.frankWolfeStepSize_pos K
    have hγ_lt := mul_lt_mul_of_pos_left hgt hγ_pos
    have hγ_eq : TauCeti.frankWolfeStepSize K = 2 / ((K : ℝ) + 2) :=
      TauCeti.frankWolfeStepSize_def K
    have halg : (2 / ((K : ℝ) + 2)) ^ 2 * C * (1 + δ) -
        (2 / ((K : ℝ) + 2)) * (4 * C * (1 + δ) / ((K : ℝ) + 2)) =
        -(4 * C * (1 + δ) / ((K : ℝ) + 2) ^ 2) := by
      field_simp; ring
    rw [hγ_eq] at hmul hγ_lt
    linarith
  have hIcc_ne : (Finset.Icc K (2 * K + 1)).Nonempty := Finset.nonempty_Icc.2 (by omega)
  have hsum_lt : ∑ k ∈ Finset.Icc K (2 * K + 1), (R (P k) - R (P (k + 1))) <
      ∑ _k ∈ Finset.Icc K (2 * K + 1), -(4 * C * (1 + δ) / ((K : ℝ) + 2) ^ 2) :=
    Finset.sum_lt_sum_of_nonempty hIcc_ne hlt_each
  have htel : ∑ k ∈ Finset.Icc K (2 * K + 1), (R (P k) - R (P (k + 1))) =
      R (P K) - R (P (2 * K + 2)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ show R (P k) - R (P (k + 1)) = -R (P (k + 1)) - (-R (P k))
      by ring, Finset.sum_Icc_sub (m := K) (n := 2 * K + 1) (by omega) (fun k ↦ -R (P k)),
      show 2 * K + 1 + 1 = 2 * K + 2 by omega]
    ring
  have hcard : ∑ _k ∈ Finset.Icc K (2 * K + 1), -(4 * C * (1 + δ) / ((K : ℝ) + 2) ^ 2) =
      -(4 * C * (1 + δ) / ((K : ℝ) + 2)) := by
    rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 + 1 - K = K + 2 by omega, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat]
    field_simp
  have hapriori : R (P (2 * K + 2)) - R (P K) ≤ 4 * C * (1 + δ) / ((K : ℝ) + 2) :=
    sub_le_apriori_of_step_eq_mem hmix hR hG hseq (fun _ hj ↦ twoRegimeStepSize_of_lt hj)
      (hseq.mem_P (2 * K + 2)) hK le_rfl
  linarith

/-- A posteriori two-regime gap-to-suboptimality bound (least-upper-bound form): for any `k ≥ K`
verifying the observable check `mixtureDeriv mix R (P k) (Q k) ≤ 4 * C * (1 + δ) / ((K : ℝ) + 2)`,
both `RStar - R (P k) ≤ sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb)` and
`sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤ 2 * C * (2 + 3 * δ) / ((K : ℝ) + 2)`. -/
theorem sub_le_of_twoRegime_gap_le_isLUB {M : Type*} {mix : M → M → ℝ → M} {amb : Set M}
    {R : M → ℝ} {C δ : ℝ} {P Q : ℕ → M} (hR : IsConcaveOnMix mix amb R)
    (hG : HasGSmoothOn mix amb C R) {K : ℕ}
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ (twoRegimeStepSize K) P Q)
    {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) {k : ℕ} (hk : K ≤ k)
    (hgap : mixtureDeriv mix R (P k) (Q k) ≤ 4 * C * (1 + δ) / ((K : ℝ) + 2)) :
    RStar - R (P k) ≤ sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ∧
      sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤
        2 * C * (2 + 3 * δ) / ((K : ℝ) + 2) := by
  refine ⟨sub_le_sSup_mixtureDeriv_of_isConcaveOnMix hR (hseq.mem_P k)
    (fun Q' hQ' ↦ ⟨_, hG.hasMixtureDerivAt (hseq.mem_P k) hQ'⟩)
    (hseq.bddAbove_mixtureDeriv k) hRStar, ?_⟩
  have hsSup := hseq.sSup_mixtureDeriv_le k
  rw [twoRegimeStepSize_of_le hk, TauCeti.frankWolfeStepSize_def] at hsSup
  have halg : 2 / ((K : ℝ) + 2) * δ * C + 4 * C * (1 + δ) / ((K : ℝ) + 2) =
      2 * C * (2 + 3 * δ) / ((K : ℝ) + 2) := by
    field_simp; ring
  linarith

/-- A posteriori two-regime gap-to-suboptimality bound (`sSup` form) assuming
`BddAbove (R '' amb)`. -/
theorem sub_le_of_twoRegime_gap_le {M : Type*} {mix : M → M → ℝ → M} {amb : Set M}
    {R : M → ℝ} {C δ : ℝ} {P Q : ℕ → M} (hR : IsConcaveOnMix mix amb R)
    (hG : HasGSmoothOn mix amb C R) {K : ℕ}
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ (twoRegimeStepSize K) P Q)
    (hbdd : BddAbove (R '' amb)) {k : ℕ} (hk : K ≤ k)
    (hgap : mixtureDeriv mix R (P k) (Q k) ≤ 4 * C * (1 + δ) / ((K : ℝ) + 2)) :
    sSup (R '' amb) - R (P k) ≤ sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ∧
      sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤
        2 * C * (2 + 3 * δ) / ((K : ℝ) + 2) :=
  sub_le_of_twoRegime_gap_le_isLUB hR hG hseq
    (isLUB_csSup (Set.Nonempty.image R ⟨P k, hseq.mem_P k⟩) hbdd) hk hgap

end APosteriori

/-! ### Explicit `ε`-stopping horizon -/

section StoppingHorizon

/-- Explicit two-regime switching horizon `K(ε) = max 1 (Nat.ceil (2 * C * (2 + 3 * δ) / ε) - 2)`
for attaining an `ε`-accurate Frank–Wolfe gap certificate. -/
@[expose]
def twoRegimeHorizon (C δ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * C * (2 + 3 * δ) / ε) - 2)

/-- Definitional unfolding of `twoRegimeHorizon`. -/
theorem twoRegimeHorizon_def (C δ ε : ℝ) :
    twoRegimeHorizon C δ ε = max 1 (Nat.ceil (2 * C * (2 + 3 * δ) / ε) - 2) := rfl

/-- The outer guard guarantees `1 ≤ twoRegimeHorizon C δ ε`. -/
theorem one_le_twoRegimeHorizon (C δ ε : ℝ) : 1 ≤ twoRegimeHorizon C δ ε :=
  le_max_left 1 _

/-- Lower bound `2 * C * (2 + 3 * δ) / ε ≤ (twoRegimeHorizon C δ ε : ℝ) + 2`. -/
theorem le_twoRegimeHorizon_add_two (C δ ε : ℝ) :
    2 * C * (2 + 3 * δ) / ε ≤ (twoRegimeHorizon C δ ε : ℝ) + 2 := by
  have hceil : 2 * C * (2 + 3 * δ) / ε ≤ (Nat.ceil (2 * C * (2 + 3 * δ) / ε) : ℝ) :=
    Nat.le_ceil _
  have hnat : Nat.ceil (2 * C * (2 + 3 * δ) / ε) ≤ twoRegimeHorizon C δ ε + 2 := by
    have hmax : Nat.ceil (2 * C * (2 + 3 * δ) / ε) - 2 ≤ twoRegimeHorizon C δ ε :=
      le_max_right 1 _
    omega
  have hcast : (Nat.ceil (2 * C * (2 + 3 * δ) / ε) : ℝ) ≤ (twoRegimeHorizon C δ ε : ℝ) + 2 := by
    exact_mod_cast hnat
  exact hceil.trans hcast

/-- For `0 ≤ δ` and `0 < ε`, `2 * C / ((twoRegimeHorizon C δ ε : ℝ) + 2) ≤ ε / (2 + 3 * δ)`. -/
theorem twoRegimeHorizon_div_le (C : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    2 * C / ((twoRegimeHorizon C δ ε : ℝ) + 2) ≤ ε / (2 + 3 * δ) := by
  have hle := le_twoRegimeHorizon_add_two C δ ε
  have h23 : 0 < 2 + 3 * δ := by linarith
  have hK : (0 : ℝ) < (twoRegimeHorizon C δ ε : ℝ) + 2 := by positivity
  rw [div_le_iff₀ hε] at hle
  rw [div_le_div_iff₀ hK h23]
  linarith

/-- Observable stopping threshold inequality for `twoRegimeHorizon`: for `0 ≤ δ` and `0 < ε`,
`4 * C * (1 + δ) / ((twoRegimeHorizon C δ ε : ℝ) + 2) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ)`. -/
theorem four_mul_one_add_div_twoRegimeHorizon_le (C : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    4 * C * (1 + δ) / ((twoRegimeHorizon C δ ε : ℝ) + 2) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ) := by
  have h1 : 4 * C * (1 + δ) / ((twoRegimeHorizon C δ ε : ℝ) + 2) =
      2 * C / ((twoRegimeHorizon C δ ε : ℝ) + 2) * (2 * (1 + δ)) := by ring
  have h2 : ε / (2 + 3 * δ) * (2 * (1 + δ)) = ε * (2 + 2 * δ) / (2 + 3 * δ) := by ring
  rw [h1, ← h2]
  exact mul_le_mul_of_nonneg_right (twoRegimeHorizon_div_le C hδ hε) (by linarith)

/-- Explicit `ε`-stopping existence guarantee: running two-regime mixture Frank–Wolfe with horizon
`K := twoRegimeHorizon C δ ε` (`0 < ε`) produces an iterate `k ∈ Finset.Icc K (2 * K + 1)`
satisfying both
`sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ)` and the
observable check `mixtureDeriv mix R (P k) (Q k) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ)`. -/
theorem exists_eps_gap_of_twoRegimeHorizon {M : Type*} {mix : M → M → ℝ → M} {amb : Set M}
    {R : M → ℝ} {C δ ε : ℝ} {P Q : ℕ → M} (hmix : IsConvexMixOn mix amb)
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R) (hε : 0 < ε)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ
      (twoRegimeStepSize (twoRegimeHorizon C δ ε)) P Q) :
    ∃ k ∈ Finset.Icc (twoRegimeHorizon C δ ε) (2 * twoRegimeHorizon C δ ε + 1),
      sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤
          ε * (2 + 2 * δ) / (2 + 3 * δ) ∧
        mixtureDeriv mix R (P k) (Q k) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ) := by
  obtain ⟨k, hk_mem, hk_sup, hk_obs⟩ :=
    exists_mixtureDeriv_le_of_twoRegime hmix hR hG (one_le_twoRegimeHorizon C δ ε) hseq
  have hbd := four_mul_one_add_div_twoRegimeHorizon_le C hseq.nonneg_delta hε
  exact ⟨k, hk_mem, hk_sup.trans hbd, hk_obs.trans hbd⟩

/-- Explicit `ε`-stopping certificate (least-upper-bound form): for `K := twoRegimeHorizon C δ ε`
(`0 < ε`), any `k ≥ K` satisfying `mixtureDeriv mix R (P k) (Q k) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ)`
obeys `RStar - R (P k) ≤ sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤ ε`. -/
theorem sub_le_eps_of_twoRegimeHorizon_gap_le_isLUB {M : Type*} {mix : M → M → ℝ → M}
    {amb : Set M} {R : M → ℝ} {C δ ε : ℝ} {P Q : ℕ → M}
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R) (hε : 0 < ε)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ
      (twoRegimeStepSize (twoRegimeHorizon C δ ε)) P Q)
    {RStar : ℝ} (hRStar : IsLUB (R '' amb) RStar) {k : ℕ}
    (hk : twoRegimeHorizon C δ ε ≤ k)
    (hgap : mixtureDeriv mix R (P k) (Q k) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ)) :
    RStar - R (P k) ≤ sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ∧
      sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤ ε := by
  refine ⟨sub_le_sSup_mixtureDeriv_of_isConcaveOnMix hR (hseq.mem_P k)
    (fun Q' hQ' ↦ ⟨_, hG.hasMixtureDerivAt (hseq.mem_P k) hQ'⟩)
    (hseq.bddAbove_mixtureDeriv k) hRStar, ?_⟩
  have hsSup := hseq.sSup_mixtureDeriv_le k
  rw [twoRegimeStepSize_of_le hk, TauCeti.frankWolfeStepSize_def] at hsSup
  have hdiv : 2 * C / ((twoRegimeHorizon C δ ε : ℝ) + 2) * δ ≤ δ / (2 + 3 * δ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right
      (twoRegimeHorizon_div_le C hseq.nonneg_delta hε) hseq.nonneg_delta
    refine hmul.trans_eq ?_
    ring
  have hleft : 2 / ((twoRegimeHorizon C δ ε : ℝ) + 2) * δ * C =
      2 * C / ((twoRegimeHorizon C δ ε : ℝ) + 2) * δ := by ring
  have h23 : 2 + 3 * δ ≠ 0 := by linarith [hseq.nonneg_delta]
  have hsum : δ / (2 + 3 * δ) * ε + ε * (2 + 2 * δ) / (2 + 3 * δ) = ε := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h23]
    ring
  linarith

/-- Explicit `ε`-stopping certificate (`sSup` form) assuming `BddAbove (R '' amb)`. -/
theorem sub_le_eps_of_twoRegimeHorizon_gap_le {M : Type*} {mix : M → M → ℝ → M}
    {amb : Set M} {R : M → ℝ} {C δ ε : ℝ} {P Q : ℕ → M}
    (hR : IsConcaveOnMix mix amb R) (hG : HasGSmoothOn mix amb C R) (hε : 0 < ε)
    (hseq : IsInexactMixtureFWSeqOn mix amb R C δ
      (twoRegimeStepSize (twoRegimeHorizon C δ ε)) P Q)
    (hbdd : BddAbove (R '' amb)) {k : ℕ} (hk : twoRegimeHorizon C δ ε ≤ k)
    (hgap : mixtureDeriv mix R (P k) (Q k) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ)) :
    sSup (R '' amb) - R (P k) ≤ sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ∧
      sSup ((fun Q' ↦ mixtureDeriv mix R (P k) Q') '' amb) ≤ ε :=
  sub_le_eps_of_twoRegimeHorizon_gap_le_isLUB hR hG hε hseq
    (isLUB_csSup (Set.Nonempty.image R ⟨P k, hseq.mem_P k⟩) hbdd) hk hgap

end StoppingHorizon

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open Topology

private lemma isConcaveOnMix_neg_half_sq_real :
    IsConcaveOnMix lineMix (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -(x ^ 2) / 2) := by
  intro P _ Q _ t ht
  rw [lineMix_apply, smul_eq_mul, smul_eq_mul]
  have hsq : 0 ≤ t * (1 - t) * (P - Q) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  linarith [show -(((1 - t) * P + t * Q) ^ 2) / 2 -
    ((1 - t) * (-(P ^ 2) / 2) + t * (-(Q ^ 2) / 2)) =
    t * (1 - t) * (P - Q) ^ 2 / 2 by ring]

private lemma mixtureDeriv_neg_half_sq_real (P Q : ℝ) :
    mixtureDeriv lineMix (fun x : ℝ ↦ -(x ^ 2) / 2) P Q = P * (P - Q) := by
  refine HasMixtureDerivAt.mixtureDeriv_eq ?_
  rw [hasMixtureDerivAt_iff]
  have hlim : Tendsto (fun γ : ℝ ↦ P * (P - Q) - (Q - P) ^ 2 / 2 * γ) (𝓝[>] 0)
      (𝓝 (P * (P - Q))) := by
    simpa using ((tendsto_const_nhds (x := P * (P - Q))).sub
      ((tendsto_const_nhds (x := (Q - P) ^ 2 / 2)).mul
        (tendsto_id (x := 𝓝 (0 : ℝ))))).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  rw [lineMix_apply, smul_eq_mul, smul_eq_mul]
  field_simp; ring

private lemma hasMixtureDerivAt_id_real (P Q : ℝ) :
    HasMixtureDerivAt lineMix (id : ℝ → ℝ) P Q (Q - P) := by
  rw [hasMixtureDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  rw [lineMix_apply, smul_eq_mul, smul_eq_mul, id_eq, id_eq]
  field_simp; ring

private lemma mixtureDeriv_id_real (P Q : ℝ) :
    mixtureDeriv lineMix (id : ℝ → ℝ) P Q = Q - P :=
  (hasMixtureDerivAt_id_real P Q).mixtureDeriv_eq

private lemma isConcaveOnMix_id_real :
    IsConcaveOnMix lineMix (Set.Icc (0 : ℝ) 1) (id : ℝ → ℝ) := by
  intro P _ Q _ t _
  rw [lineMix_apply, smul_eq_mul, smul_eq_mul, id_eq, id_eq, id_eq]

private lemma hasGSmoothOn_id_real :
    HasGSmoothOn lineMix (Set.Icc (0 : ℝ) 1) 0 (id : ℝ → ℝ) := by
  refine ⟨le_rfl, fun P _ Q _ ↦ ⟨Q - P, hasMixtureDerivAt_id_real P Q⟩, ?_⟩
  intro P _ Q _ γ _
  rw [mixtureDeriv_id_real, mixtureDeriv_id_real]
  linarith

/-- Non-vacuity positive convergence witness: on `[0, 1]` with `R x = -(x ^ 2) / 2` (`1`-`G`-smooth
via `hasGSmoothOn_neg_half_sq_real`), the trajectory starting at `P 0 = 1` with oracle `Q k = 0` is
`0`-inexact for both `TauCeti.frankWolfeStepSize` and `twoRegimeStepSize (twoRegimeHorizon 1 0 ε)`
(`0 < ε`), decreases monotonically (`Antitone P`, `P 0 = 1 ≠ 0 = P 1`), attains
`sSup (R '' [0, 1]) = 0`, and satisfies both the a priori `O(1 / k)` bound and the
`twoRegimeHorizon` stopping guarantees. -/
private theorem twoRegime_neg_half_sq_real_witness :
    let amb : Set ℝ := Set.Icc (0 : ℝ) 1
    let R : ℝ → ℝ := fun x ↦ -(x ^ 2) / 2
    let P : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let Q : ℕ → ℝ := fun _ ↦ 0
    P 0 = 1 ∧ Antitone P ∧ P 1 = 0 ∧
      BddAbove (R '' amb) ∧ sSup (R '' amb) = 0 ∧
      IsInexactMixtureFWSeqOn lineMix amb R 1 0 TauCeti.frankWolfeStepSize P Q ∧
      (∀ k : ℕ, 1 ≤ k → sSup (R '' amb) - R (P k) ≤ 4 * 1 * (1 + 0) / ((k : ℝ) + 2)) ∧
      ∀ {ε : ℝ}, 0 < ε →
        IsInexactMixtureFWSeqOn lineMix amb R 1 0
          (twoRegimeStepSize (twoRegimeHorizon 1 0 ε)) P Q ∧
        ∃ k ∈ Finset.Icc (twoRegimeHorizon 1 0 ε) (2 * twoRegimeHorizon 1 0 ε + 1),
          mixtureDeriv lineMix R (P k) (Q k) ≤ ε * (2 + 2 * 0) / (2 + 3 * 0) ∧
          sSup (R '' amb) - R (P k) ≤ ε := by
  intro amb R P Q
  have hmix : IsConvexMixOn lineMix amb := isConvexMixOn_lineMix_of_convex (convex_Icc 0 1)
  have hanti : Antitone P := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [P]
  have hbdd : BddAbove (R '' amb) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) zero_le_two
  have hsSup : sSup (R '' amb) = 0 := by
    refine le_antisymm (csSup_le (Set.Nonempty.image R ⟨0, ⟨le_rfl, zero_le_one⟩⟩) ?_)
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [R]⟩)
    rintro _ ⟨x, _, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) zero_le_two
  have hseq_of : ∀ step : ℕ → ℝ, step 0 = 1 →
      IsInexactMixtureFWSeqOn lineMix amb R 1 0 step P Q := by
    intro step hstep0
    refine ⟨le_rfl, ?_, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · intro k
      cases k <;> simp [P, amb]
    · intro k
      cases k with
      | zero => simp [P, Q, hstep0]
      | succ n => simp [P, Q]
    · intro k Q' hQ'
      rw [mixtureDeriv_neg_half_sq_real, mixtureDeriv_neg_half_sq_real]
      cases k with
      | zero =>
        simp only [P, Q, ↓reduceIte, mul_zero]
        linarith [hQ'.1]
      | succ n =>
        simp [P, Q]
  have hseq_ol : IsInexactMixtureFWSeqOn lineMix amb R 1 0 TauCeti.frankWolfeStepSize P Q :=
    hseq_of TauCeti.frankWolfeStepSize TauCeti.frankWolfeStepSize_zero
  refine ⟨rfl, hanti, rfl, hbdd, hsSup, hseq_ol, ?_, ?_⟩
  · intro k hk
    exact sub_le_apriori_of_isInexactMixtureFWSeqOn_sSup hmix isConcaveOnMix_neg_half_sq_real
      hasGSmoothOn_neg_half_sq_real hseq_ol hbdd hk
  · intro ε hε
    have hstep0 : twoRegimeStepSize (twoRegimeHorizon 1 0 ε) 0 = 1 := by
      rw [twoRegimeStepSize_of_lt (one_le_twoRegimeHorizon 1 0 ε), TauCeti.frankWolfeStepSize_zero]
    have hseq_tr : IsInexactMixtureFWSeqOn lineMix amb R 1 0
        (twoRegimeStepSize (twoRegimeHorizon 1 0 ε)) P Q :=
      hseq_of _ hstep0
    refine ⟨hseq_tr, ?_⟩
    obtain ⟨k, hk_mem, _, hk_obs⟩ := exists_eps_gap_of_twoRegimeHorizon hmix
      isConcaveOnMix_neg_half_sq_real hasGSmoothOn_neg_half_sq_real hε hseq_tr
    have hsub := sub_le_eps_of_twoRegimeHorizon_gap_le isConcaveOnMix_neg_half_sq_real
      hasGSmoothOn_neg_half_sq_real hε hseq_tr hbdd (Finset.mem_Icc.1 hk_mem).1 hk_obs
    exact ⟨k, hk_mem, hk_obs, hsub.1.trans hsub.2⟩

/-- Non-oracle negative witness: on `[0, 1]` with `R x = -(x ^ 2) / 2`, the stationary sequence
`P k = 1`, `Q k = 1` satisfies feasibility and `P (k + 1) = lineMix (P k) (Q k) (step k)` for
every `step : ℕ → ℝ`, yet violates `IsInexactMixtureFWSeqOn` at `C = 1`, `δ = 0`. -/
private theorem not_isInexactMixtureFWSeqOn_const_step_witness (step : ℕ → ℝ) :
    let amb : Set ℝ := Set.Icc (0 : ℝ) 1
    let R : ℝ → ℝ := fun x ↦ -(x ^ 2) / 2
    let P : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := fun _ ↦ 1
    (∀ k, P k ∈ amb) ∧ (∀ k, Q k ∈ amb) ∧ (∀ k, P (k + 1) = lineMix (P k) (Q k) (step k)) ∧
      ¬ IsInexactMixtureFWSeqOn lineMix amb R 1 0 step P Q := by
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun _ ↦ (lineMix_self 1 _).symm, fun hseq ↦ ?_⟩
  have hor := hseq.oracle_le 0 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  rw [mixtureDeriv_neg_half_sq_real, mixtureDeriv_neg_half_sq_real] at hor
  norm_num at hor

/-- Sharpness witness for the outer `max 1` guard in `twoRegimeHorizon` and the `1 ≤ k` hypothesis
in `sub_le_apriori_of_isInexactMixtureFWSeqOn`: for `R = id` on `[0, 1]` (`0`-`G`-smooth), `C = 0`,
`δ = 0`, `ε = 1`, and the open-loop `0`-inexact sequence `P 0 = 0`, `P (k + 1) = 1`, `Q k = 1`,
the unguarded ceiling expression `Nat.ceil (2 * C * (2 + 3 * δ) / ε) - 2` evaluates to `0` (whereas
`twoRegimeHorizon 0 0 1 = 1`), and at `k = 0` the initial suboptimality
`sSup (R '' [0, 1]) - R (P 0) = 1` strictly exceeds `4 * C * (1 + δ) / ((0 : ℝ) + 2) = 0`. -/
private theorem twoRegimeHorizon_unguarded_sharpness_witness :
    let amb : Set ℝ := Set.Icc (0 : ℝ) 1
    let R : ℝ → ℝ := id
    let P : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let Q : ℕ → ℝ := fun _ ↦ 1
    IsConvexMixOn lineMix amb ∧ IsConcaveOnMix lineMix amb R ∧ HasGSmoothOn lineMix amb 0 R ∧
      IsInexactMixtureFWSeqOn lineMix amb R 0 0 TauCeti.frankWolfeStepSize P Q ∧
      Nat.ceil (2 * (0 : ℝ) * (2 + 3 * 0) / 1) - 2 = 0 ∧
      twoRegimeHorizon 0 0 1 = 1 ∧
      BddAbove (R '' amb) ∧ sSup (R '' amb) = 1 ∧
      ¬ sSup (R '' amb) - R (P 0) ≤ 4 * (0 : ℝ) * (1 + 0) / ((0 : ℝ) + 2) := by
  intro amb R P Q
  have hmix : IsConvexMixOn lineMix amb := isConvexMixOn_lineMix_of_convex (convex_Icc 0 1)
  have hseq : IsInexactMixtureFWSeqOn lineMix amb R 0 0 TauCeti.frankWolfeStepSize P Q := by
    refine ⟨le_rfl, ?_, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · intro k
      cases k <;> simp [P, amb]
    · intro k
      cases k with
      | zero => simp [P, Q, TauCeti.frankWolfeStepSize_zero]
      | succ n => simp [P, Q]
    · intro k Q' hQ'
      rw [mixtureDeriv_id_real, mixtureDeriv_id_real]
      cases k with
      | zero =>
        simp only [P, Q, ↓reduceIte, sub_zero, mul_zero, zero_add]
        exact hQ'.2
      | succ n =>
        simp only [P, Q, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_self,
          mul_zero, zero_add, sub_nonpos]
        exact hQ'.2
  have hbdd : BddAbove (R '' amb) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hsSup : sSup (R '' amb) = 1 := by
    refine le_antisymm (csSup_le (Set.Nonempty.image R ⟨1, ⟨zero_le_one, le_rfl⟩⟩) ?_)
      (le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  refine ⟨hmix, isConcaveOnMix_id_real, hasGSmoothOn_id_real, hseq, by norm_num, ?_, hbdd,
    hsSup, ?_⟩
  · rw [twoRegimeHorizon_def]
    norm_num
  · rw [hsSup]
    norm_num [P, R]

end Witnesses

end PaperLib.Optimization

end
