module

public import PaperLib.Dynamics.Nonautonomous.NonautonomousDichotomy.FlatSectorEstimates
public import PaperLib.Dynamics.NonautonomousDichotomy.PolynomialNormalForm

import PaperLib.Dynamics.NonautonomousDichotomy.FlatCutoffFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Nonautonomous Sternberg Smooth Linearization

This module completes Steps 3 and 4 of the nonautonomous Sternberg-type smooth linearization theorem
at the exponential scale under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Nonautonomous.flatConjG₁`: local $C^{\max(\ell, 1)}$ inverse of `flatConjG₂ D`
  on `B_{1/4}(0)` constructed via Banach contraction on `closedBall 0 (1 / 2)` and the $C^\ell$
  inverse function theorem.

## Main results

- `PaperLib.Dynamics.Nonautonomous.nonautSternbergNonresonant_iff_disjoint_Icc`: equivalence
  between the endpoint gap nonresonance condition `NonautSternbergNonresonant k a_end b_end` and
  disjointness of Sacker–Sell spectral intervals `[a_i, b_i]` from `[⟨a, q⟩, ⟨b, q⟩]`.
- `PaperLib.Dynamics.Nonautonomous.flatConjContractionMap_mem_closedBall`,
  `PaperLib.Dynamics.Nonautonomous.flatConjContractionMap_contracting`,
  `PaperLib.Dynamics.Nonautonomous.flatConjG₂_apply_flatConjG₁`,
  `PaperLib.Dynamics.Nonautonomous.flatConjG₁_apply_flatConjG₂`,
  `PaperLib.Dynamics.Nonautonomous.flatConjG₁_zero`,
  `PaperLib.Dynamics.Nonautonomous.norm_flatConjG₁_le`,
  `PaperLib.Dynamics.Nonautonomous.flatConjG₁_continuousOn`,
  `PaperLib.Dynamics.Nonautonomous.flatConjG₁_contDiffOn`: contraction, inverse, growth,
  joint continuity, and $C^\ell$ regularity API for `flatConjG₁`.
- `PaperLib.Dynamics.Nonautonomous.exists_cutoff_areEndpointLocallyContDiffEquiv`: endpoint-only
  local $C^\ell$-equivalence `AreEndpointLocallyContDiffEquiv ℓ D.T U_bar` for cut-off $k$-flat
  perturbations `flatConjCutoff ρ f_hat`, and tube equivalence
  `AreLocallyContDiffEquivFlows ℓ U_bar U_hat` with any mild flow `U_hat` of `(D.T, f_hat)`.
- `PaperLib.Dynamics.Nonautonomous.exists_nonaut_sternberg_linearization`: nonautonomous Sternberg
  $C^\ell$ smooth linearization producing `AreStrongLinearLocallyContDiffEquiv ℓ T U`.
- `PaperLib.Dynamics.Nonautonomous.exists_flat_localized_areEndpointLocallyContDiffEquiv`: globally
  localized flat endpoint-equivalence theorem.
- `PaperLib.Dynamics.Nonautonomous.mem_uniformDichotomySpectrum_id_and_not_areStrongLinear`:
  obstruction showing the identity evolution family has `0` in its exponential dichotomy spectrum
  and is not strong-linear locally $C^0$-equivalent to `expContractionEvol`.

## References

- Shlomo Sternberg, *Local Contractions and a Theorem of Poincaré*, American Journal of Mathematics
  79 (1957), 809–824, DOI `10.2307/2372437`.
- Shlomo Sternberg, *On the Structure of Local Homeomorphisms of Euclidean $n$-Space, II*, American
  Journal of Mathematics 80 (1958), 623–631, DOI `10.2307/2372774`.
- Stefan Siegmund, *Normal Forms for Nonautonomous Differential Equations*, Journal of Differential
  Equations 178 (2002), 541–573, DOI `10.1006/jdeq.2000.4008`.
- Stefan Siegmund, *Dichotomy Spectrum for Nonautonomous Differential Equations*, Journal of
  Dynamics and Differential Equations 14 (2002), 243–258, DOI `10.1023/a:1012919512399`.
- Luis Barreira and Claudia Valls, *Stability of Nonautonomous Differential Equations*, Springer
  (2007), DOI `10.1007/978-3-540-74775-8`.
- Peter E. Kloeden and Martin Rasmussen, *Nonautonomous Dynamical Systems*, American Mathematical
  Society (2011), DOI `10.1090/surv/176`.
- Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), DOI `10.1017/cbo9780511809187`.

## Tags

nonautonomous dynamics, exponential dichotomy, Sacker–Sell spectrum, Sternberg linearization,
smooth conjugacy, normal forms
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace PaperLib.Dynamics.Nonautonomous

/-! ### 1. Interval-disjointness characterization of `NonautSternbergNonresonant` -/

section IntervalDisjointness

/-- Equivalence between `NonautSternbergNonresonant k a_end b_end` and disjointness of every
spectral interval `[a_end i, b_end i]` from every multi-index sum interval
`[∑ j, q_j * a_end j, ∑ j, q_j * b_end j]` with `2 ≤ ∑ j, q_j ≤ k`,
when `a_end ≤ b_end`. -/
theorem nonautSternbergNonresonant_iff_disjoint_Icc {n k : ℕ} {a_end b_end : Fin n → ℝ}
    (hab : ∀ i : Fin n, a_end i ≤ b_end i) :
    NonautSternbergNonresonant k a_end b_end ↔
      ∀ (i : Fin n) (q : Fin n → ℕ),
        2 ≤ (∑ j : Fin n, q j) → (∑ j : Fin n, q j) ≤ k →
        Disjoint (Icc (a_end i) (b_end i))
          (Icc (∑ j : Fin n, (q j : ℝ) * a_end j) (∑ j : Fin n, (q j : ℝ) * b_end j)) := by
  rw [nonautSternbergNonresonant_iff]
  refine forall₄_congr fun i q _ _ ↦ ?_
  have hle_q : (∑ j : Fin n, (q j : ℝ) * a_end j) ≤ ∑ j : Fin n, (q j : ℝ) * b_end j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hab j) (Nat.cast_nonneg _)
  rw [Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff, not_le,
    min_lt_iff, lt_max_iff, lt_max_iff]
  constructor
  · rintro (h | h); exacts [Or.inl (Or.inr h), Or.inr (Or.inl h)]
  · rintro ((h | h) | (h | h))
    · exact Or.inr (by linarith [hab i])
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (by linarith)

end IntervalDisjointness

/-! ### 2. Local inverse `flatConjG₁` and endpoint equivalence for $k$-flat cut-off flows -/

section FlatEndpointConjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma sub_lipschitz_on_closedBall {G : E → E} (hcd : ContDiff ℝ (1 : ℕ∞) G)
    (hfd : ∀ z ∈ Metric.ball (0 : E) 1,
      ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∀ u ∈ Metric.closedBall (0 : E) (1 / 2), ∀ v ∈ Metric.closedBall (0 : E) (1 / 2),
      ‖(u - G u) - (v - G v)‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
  intro u hu v hv
  have hdiff : ∀ z ∈ Metric.closedBall (0 : E) (1 / 2),
      DifferentiableAt ℝ (fun w ↦ w - G w) z := fun z _ ↦
    differentiableAt_id.sub (hcd.differentiable one_ne_zero z)
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E) (1 / 2),
      ‖fderiv ℝ (fun w ↦ w - G w) z‖ ≤ (1 / 2 : ℝ) := fun z hz ↦ by
    have hfd' : fderiv ℝ (fun w ↦ w - G w) z = ContinuousLinearMap.id ℝ E - fderiv ℝ G z :=
      (hasFDerivAt_id z |>.sub (hcd.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [hfd', norm_sub_rev]
    exact hfd z (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hz)
  simpa only [dist_eq_norm] using
    (convex_closedBall (0 : E) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv hv hu

omit [FiniteDimensional ℝ E] in
private lemma norm_bounds_on_closedBall {G : E → E} (h0 : G 0 = 0)
    (hcd : ContDiff ℝ (1 : ℕ∞) G)
    (hfd : ∀ z ∈ Metric.ball (0 : E) 1,
      ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    {z : E} (hz : z ∈ Metric.closedBall (0 : E) (1 / 2)) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖G z‖ ∧ ‖G z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
  have hlip := sub_lipschitz_on_closedBall hcd hfd z hz 0 (Metric.mem_closedBall_self (by norm_num))
  rw [sub_zero, h0, sub_zero, sub_zero] at hlip
  have h1 : ‖z‖ - ‖G z‖ ≤ ‖z - G z‖ := norm_sub_norm_le _ _
  have h2 : ‖G z‖ - ‖z‖ ≤ ‖z - G z‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  exact ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] in
/-- Self-map property of `z ↦ x + (z - G z)` on `closedBall 0 (1 / 2)`. -/
lemma flatConjContractionMap_mem_closedBall {G : E → E} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 4)) (h0 : G 0 = 0)
    (hcd : ContDiff ℝ (1 : ℕ∞) G)
    (hfd : ∀ z ∈ Metric.ball (0 : E) 1,
      ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (z : Metric.closedBall (0 : E) (1 / 2)) :
    x + (z.1 - G z.1) ∈ Metric.closedBall (0 : E) (1 / 2) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hlip := sub_lipschitz_on_closedBall hcd hfd z.1 z.2 0
    (Metric.mem_closedBall_self (by norm_num))
  rw [sub_zero, h0, sub_zero, sub_zero] at hlip
  have hz_norm : ‖z.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using z.2
  calc ‖x + (z.1 - G z.1)‖ ≤ ‖x‖ + ‖z.1 - G z.1‖ := norm_add_le _ _
    _ ≤ 1 / 4 + (1 / 2 : ℝ) * ‖z.1‖ := add_le_add hx hlip
    _ ≤ 1 / 4 + (1 / 2 : ℝ) * (1 / 2) := by gcongr
    _ = 1 / 2 := by norm_num

omit [FiniteDimensional ℝ E] in
/-- `(1 / 2)`-contraction property of `z ↦ x + (z - G z)` on `closedBall 0 (1 / 2)`. -/
lemma flatConjContractionMap_contracting {G : E → E} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 4)) (h0 : G 0 = 0)
    (hcd : ContDiff ℝ (1 : ℕ∞) G)
    (hfd : ∀ z ∈ Metric.ball (0 : E) 1,
      ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (fun z : Metric.closedBall (0 : E) (1 / 2) ↦
      (⟨x + (z.1 - G z.1), flatConjContractionMap_mem_closedBall hx h0 hcd hfd z⟩ :
        Metric.closedBall (0 : E) (1 / 2))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have hsub : (x + (z₁.1 - G z₁.1)) - (x + (z₂.1 - G z₂.1)) =
      (z₁.1 - G z₁.1) - (z₂.1 - G z₂.1) := by abel
  change ‖(x + (z₁.1 - G z₁.1)) - (x + (z₂.1 - G z₂.1))‖ ≤ _
  rw [hsub]
  exact sub_lipschitz_on_closedBall hcd hfd z₁.1 z₁.2 z₂.1 z₂.2

/-- Local inverse map `flatConjG₁ G₂ t x` on `closedBall 0 (1 / 4)`, obtained as the unique
fixed point of `z ↦ x + (z - G₂ t z)` in `closedBall 0 (1 / 2)` when `G₂` satisfies
`G₂ s 0 = 0`, `ContDiff ℝ 1 (G₂ s)`, and `‖fderiv ℝ (G₂ s) z - id‖ ≤ 1 / 2` on
`ball 0 1` (totalized to `0` elsewhere). -/
noncomputable def flatConjG₁ (G₂ : ℝ → E → E) (t : ℝ) (x : E) : E := by
  classical
  exact if h : (∀ s, G₂ s 0 = 0) ∧ (∀ s, ContDiff ℝ (1 : ℕ∞) (G₂ s)) ∧
      (∀ s, ∀ z ∈ Metric.ball (0 : E) 1,
        ‖fderiv ℝ (G₂ s) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) ∧
      x ∈ Metric.closedBall (0 : E) (1 / 4) then
    have : Nonempty (Metric.closedBall (0 : E) (1 / 2)) :=
      ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
    have : CompleteSpace (Metric.closedBall (0 : E) (1 / 2)) :=
      Metric.isClosed_closedBall.completeSpace_coe
    ((flatConjContractionMap_contracting h.2.2.2 (h.1 t) (h.2.1 t) (h.2.2.1 t)).fixedPoint _).1
  else 0

section FlatConjG1API

variable {G₂ : ℝ → E → E}
  (hG₂_zero : ∀ t, G₂ t 0 = 0)
  (hG₂_cd1 : ∀ t, ContDiff ℝ (1 : ℕ∞) (G₂ t))
  (hG₂_fd : ∀ t, ∀ z ∈ Metric.ball (0 : E) 1,
    ‖fderiv ℝ (G₂ t) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)

include hG₂_zero hG₂_cd1 hG₂_fd

private lemma flatConjG₁_eq_fixedPoint (t : ℝ) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 4)) :
    let _ : Nonempty (Metric.closedBall (0 : E) (1 / 2)) :=
      ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
    let _ : CompleteSpace (Metric.closedBall (0 : E) (1 / 2)) :=
      Metric.isClosed_closedBall.completeSpace_coe
    flatConjG₁ G₂ t x =
      ((flatConjContractionMap_contracting hx (hG₂_zero t) (hG₂_cd1 t)
        (hG₂_fd t)).fixedPoint _).1 := by
  classical
  have hcond : (∀ s, G₂ s 0 = 0) ∧ (∀ s, ContDiff ℝ (1 : ℕ∞) (G₂ s)) ∧
      (∀ s, ∀ z ∈ Metric.ball (0 : E) 1,
        ‖fderiv ℝ (G₂ s) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) ∧
      x ∈ Metric.closedBall (0 : E) (1 / 4) := ⟨hG₂_zero, hG₂_cd1, hG₂_fd, hx⟩
  dsimp only [flatConjG₁]
  split_ifs with h
  · rfl
  · exact absurd hcond h

private lemma flatConjG₁_mem_closedBall {t : ℝ} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 4)) :
    flatConjG₁ G₂ t x ∈ Metric.closedBall (0 : E) (1 / 2) := by
  rw [flatConjG₁_eq_fixedPoint hG₂_zero hG₂_cd1 hG₂_fd t hx]; exact Subtype.coe_prop _

/-- Right-inverse identity `G₂ t (flatConjG₁ G₂ t x) = x` on `closedBall 0 (1 / 4)`. -/
lemma flatConjG₂_apply_flatConjG₁ {t : ℝ} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 4)) :
    G₂ t (flatConjG₁ G₂ t x) = x := by
  let _ : Nonempty (Metric.closedBall (0 : E) (1 / 2)) :=
    ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : E) (1 / 2)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hpt :
      x + (flatConjG₁ G₂ t x - G₂ t (flatConjG₁ G₂ t x)) = flatConjG₁ G₂ t x := by
    rw [flatConjG₁_eq_fixedPoint hG₂_zero hG₂_cd1 hG₂_fd t hx]
    exact congrArg Subtype.val ((flatConjContractionMap_contracting hx (hG₂_zero t) (hG₂_cd1 t)
      (hG₂_fd t)).fixedPoint_isFixedPt)
  have h0 : x - G₂ t (flatConjG₁ G₂ t x) = 0 := by
    calc x - G₂ t (flatConjG₁ G₂ t x)
        = (x + (flatConjG₁ G₂ t x - G₂ t (flatConjG₁ G₂ t x))) -
            flatConjG₁ G₂ t x := by abel
      _ = 0 := sub_eq_zero.mpr hpt
  exact (sub_eq_zero.mp h0).symm

/-- Left-inverse identity `flatConjG₁ G₂ t (G₂ t z) = z` when `z ∈ closedBall 0 (1 / 2)` and
`G₂ t z ∈ closedBall 0 (1 / 4)`. -/
lemma flatConjG₁_apply_flatConjG₂ {t : ℝ} {z : E}
    (hz : z ∈ Metric.closedBall (0 : E) (1 / 2))
    (hGz : G₂ t z ∈ Metric.closedBall (0 : E) (1 / 4)) :
    flatConjG₁ G₂ t (G₂ t z) = z := by
  let _ : Nonempty (Metric.closedBall (0 : E) (1 / 2)) :=
    ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : E) (1 / 2)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have huniq := (flatConjContractionMap_contracting hGz (hG₂_zero t) (hG₂_cd1 t)
    (hG₂_fd t)).fixedPoint_unique (x := ⟨z, hz⟩) (Subtype.ext (by
      change G₂ t z + (z - G₂ t z) = z; abel))
  rw [flatConjG₁_eq_fixedPoint hG₂_zero hG₂_cd1 hG₂_fd t hGz]
  exact (congrArg Subtype.val huniq).symm

/-- Origin preservation `flatConjG₁ G₂ t 0 = 0` for all `t : ℝ`. -/
lemma flatConjG₁_zero (t : ℝ) : flatConjG₁ G₂ t 0 = 0 := by
  have h0 := flatConjG₁_apply_flatConjG₂ hG₂_zero hG₂_cd1 hG₂_fd
    (Metric.mem_closedBall_self (by norm_num))
    (by rw [hG₂_zero t]; exact Metric.mem_closedBall_self (by norm_num))
  simpa only [hG₂_zero t] using h0

/-- Linear growth bound `‖flatConjG₁ G₂ t x‖ ≤ 2 * ‖x‖` on `closedBall 0 (1 / 4)`. -/
lemma norm_flatConjG₁_le {t : ℝ} {x : E} (hx : x ∈ Metric.closedBall (0 : E) (1 / 4)) :
    ‖flatConjG₁ G₂ t x‖ ≤ 2 * ‖x‖ := by
  set u := flatConjG₁ G₂ t x
  have hu := flatConjG₁_mem_closedBall hG₂_zero hG₂_cd1 hG₂_fd (t := t) hx
  have hlip := sub_lipschitz_on_closedBall (hG₂_cd1 t) (hG₂_fd t) u hu 0
    (Metric.mem_closedBall_self (by norm_num))
  rw [sub_zero, hG₂_zero t, sub_zero, sub_zero,
    flatConjG₂_apply_flatConjG₁ hG₂_zero hG₂_cd1 hG₂_fd hx] at hlip
  have htri : ‖u‖ ≤ ‖x‖ + (1 / 2 : ℝ) * ‖u‖ :=
    calc ‖u‖ = ‖x + (u - x)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖u - x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + (1 / 2 : ℝ) * ‖u‖ := add_le_add_right hlip ‖x‖
  linarith

/-- Joint continuity of `(t, x) ↦ flatConjG₁ G₂ t x` on `univ ×ˢ ball 0 (1 / 4)`. -/
lemma flatConjG₁_continuousOn (hG₂_cont : Continuous (fun p : ℝ × E ↦ G₂ p.1 p.2)) :
    ContinuousOn (Function.uncurry (flatConjG₁ G₂))
      (univ ×ˢ Metric.ball (0 : E) (1 / 4)) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨_, hx₀⟩ ε hε
  have hx₀_cb : x₀ ∈ Metric.closedBall (0 : E) (1 / 4) := Metric.ball_subset_closedBall hx₀
  set y₀ := flatConjG₁ G₂ t₀ x₀
  have hy₀_cb := flatConjG₁_mem_closedBall hG₂_zero hG₂_cd1 hG₂_fd (t := t₀) hx₀_cb
  have hG_contAt : ContinuousAt (fun t : ℝ ↦ G₂ t y₀) t₀ :=
    (hG₂_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨δ_t, hδ_t, hG_close⟩ :=
    Metric.continuousAt_iff.mp hG_contAt (ε / 4) (by positivity)
  refine ⟨min δ_t (ε / 4), lt_min hδ_t (by positivity), fun ⟨t, x⟩ hmem hdist ↦ ?_⟩
  have hx : x ∈ Metric.ball (0 : E) (1 / 4) := hmem.2
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hxt : dist x x₀ < ε / 4 := hdist.2.trans_le (min_le_right _ _)
  have hx_cb : x ∈ Metric.closedBall (0 : E) (1 / 4) := Metric.ball_subset_closedBall hx
  set y := flatConjG₁ G₂ t x
  have hy_cb := flatConjG₁_mem_closedBall hG₂_zero hG₂_cd1 hG₂_fd (t := t) hx_cb
  have hGy := flatConjG₂_apply_flatConjG₁ hG₂_zero hG₂_cd1 hG₂_fd (t := t) hx_cb
  have hG0 := flatConjG₂_apply_flatConjG₁ hG₂_zero hG₂_cd1 hG₂_fd (t := t₀) hx₀_cb
  have hlip := sub_lipschitz_on_closedBall (hG₂_cd1 t) (hG₂_fd t) y hy_cb y₀ hy₀_cb
  have hid : y - y₀ =
      (x - x₀) + (G₂ t₀ y₀ - G₂ t y₀) + ((y - G₂ t y) - (y₀ - G₂ t y₀)) := by
    rw [hGy, hG0]; abel
  have h1 : ‖y - y₀‖ ≤
      ‖x - x₀‖ + ‖G₂ t₀ y₀ - G₂ t y₀‖ + (1 / 2 : ℝ) * ‖y - y₀‖ := by
    calc ‖y - y₀‖
        = ‖(x - x₀) + (G₂ t₀ y₀ - G₂ t y₀) +
            ((y - G₂ t y) - (y₀ - G₂ t y₀))‖ := congrArg norm hid
      _ ≤ ‖x - x₀ + (G₂ t₀ y₀ - G₂ t y₀)‖ +
            ‖(y - G₂ t y) - (y₀ - G₂ t y₀)‖ := norm_add_le _ _
      _ ≤ ‖x - x₀‖ + ‖G₂ t₀ y₀ - G₂ t y₀‖ + (1 / 2 : ℝ) * ‖y - y₀‖ :=
          add_le_add (norm_add_le _ _) hlip
  have h2 : dist (G₂ t y₀) (G₂ t₀ y₀) < ε / 4 :=
    hG_close (hdist.1.trans_le (min_le_left _ _))
  rw [dist_comm, dist_eq_norm] at h2
  rw [dist_eq_norm] at hxt ⊢
  change ‖y - y₀‖ < ε; linarith

omit hG₂_zero hG₂_cd1 hG₂_fd in
/-- Local `ContDiffOn ℝ ℓ` smoothness of `flatConjG₁ G₂ t` on `ball 0 (1 / 4)`. -/
lemma flatConjG₁_contDiffOn {ℓ : ℕ}
    (hG₂_zero : ∀ t, G₂ t 0 = 0)
    (hG₂_cd : ∀ t, ContDiff ℝ ((max ℓ 1 : ℕ) : ℕ∞) (G₂ t))
    (hG₂_fd : ∀ t, ∀ z ∈ Metric.ball (0 : E) 1,
      ‖fderiv ℝ (G₂ t) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) (t : ℝ) :
    ContDiffOn ℝ (ℓ : ℕ∞) (flatConjG₁ G₂ t) (Metric.ball (0 : E) (1 / 4)) := by
  have hG₂_cd1 : ∀ s : ℝ, ContDiff ℝ (1 : ℕ∞) (G₂ s) := fun s ↦
    (hG₂_cd s).of_le (by exact_mod_cast (le_max_right ℓ 1))
  intro x₀ hx₀
  have hx₀_cb : x₀ ∈ Metric.closedBall (0 : E) (1 / 4) := Metric.ball_subset_closedBall hx₀
  set y₀ := flatConjG₁ G₂ t x₀
  have hy₀_cb := flatConjG₁_mem_closedBall hG₂_zero hG₂_cd1 hG₂_fd (t := t) hx₀_cb
  have hy₀_ball := Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hy₀_cb
  have hG_at : ContDiffAt ℝ ((max ℓ 1 : ℕ) : ℕ∞) (G₂ t) y₀ := (hG₂_cd t).contDiffAt
  have hm_ne0 : ((max ℓ 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (by omega : max ℓ 1 ≠ 0)
  have hderiv_inv : (fderiv ℝ (G₂ t) y₀).IsInvertible := by
    rcases subsingleton_or_nontrivial E with _ | _
    · exact ⟨ContinuousLinearEquiv.refl ℝ E,
        ContinuousLinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]⟩
    · have hid : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        change ‖ContinuousLinearMap.id ℝ E‖₊ = 1; simp [ContinuousLinearMap.nnNorm_id]
      have hnorm : ‖fderiv ℝ (G₂ t) y₀ -
            ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊ <
          ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
        rw [hid, inv_one, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
        exact (hG₂_fd t y₀ hy₀_ball).trans_lt (by norm_num)
      exact ContinuousLinearMap.isInvertible_of_norm_sub_lt (ContinuousLinearEquiv.refl ℝ E) hnorm
  obtain ⟨e, he⟩ := hderiv_inv
  have hfd_eq : HasFDerivAt (G₂ t) (e : E →L[ℝ] E) y₀ := by
    rw [he]; exact ((hG₂_cd1 t).differentiable one_ne_zero y₀).hasFDerivAt
  have hinv_cd := hG_at.to_localInverse hfd_eq hm_ne0
  have hGy₀ := flatConjG₂_apply_flatConjG₁ hG₂_zero hG₂_cd1 hG₂_fd (t := t) hx₀_cb
  rw [hGy₀] at hinv_cd
  have h_right_inv := (hG_at.hasStrictFDerivAt hfd_eq hm_ne0).eventually_right_inverse
  have h_tend := (hG_at.hasStrictFDerivAt hfd_eq hm_ne0).localInverse_tendsto
  rw [hGy₀] at h_right_inv h_tend
  have h_ev_eq : flatConjG₁ G₂ t =ᶠ[𝓝 x₀] hG_at.localInverse hfd_eq hm_ne0 := by
    have hy₀_lt : ‖y₀‖ < 1 / 2 := by
      have hnx₀ : ‖x₀‖ < 1 / 4 := by simpa [mem_ball_zero_iff] using hx₀
      linarith [norm_flatConjG₁_le hG₂_zero hG₂_cd1 hG₂_fd (t := t) hx₀_cb]
    have h_loc_in := h_tend (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hy₀_lt))
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₀, h_right_inv, h_loc_in] with
      x hx hrinv hloc_cb
    have h1 := flatConjG₁_apply_flatConjG₂ hG₂_zero hG₂_cd1 hG₂_fd hloc_cb
      (by rw [hrinv]; exact Metric.ball_subset_closedBall hx)
    rwa [hrinv] at h1
  exact ((hinv_cd.congr_of_eventuallyEq h_ev_eq).of_le
    (by exact_mod_cast (le_max_left ℓ 1))).contDiffWithinAt

end FlatConjG1API

private lemma norm_evol_uIcc_lt_of_fields (D : FlatConjLyapEquiv E)
    {r s t τ : ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) r)
    (hTx : D.T t s x ∈ Metric.ball (0 : E) r) (hτ : τ ∈ uIcc s t) :
    ‖D.T τ s x‖ < 2 * D.N * r := by
  have hdich : HasContMuDichotomyOnWith univ D.T D.P Real.exp D.γ₀ 0 D.N := by
    refine ⟨D.hγ₀, le_rfl, D.hN, fun u _ ↦ D.hidem u, fun u _ v _ _ ↦ D.hcomm u v,
      fun u _ v _ _ ↦ D.hT.restrictsToKerEquiv (D.hcomm u v),
      fun u _ v _ hvu ↦ ?_, fun u _ v _ huv ↦ ?_⟩
    · have hf := D.hfwd u v hvu
      rwa [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (u - v) (-D.γ₀)]
    · rw [D.hT.contEvolBack_eq (D.hidem v) (D.hcomm v u)]
      have hQQ : ((D.T u v).comp (ContinuousLinearMap.id ℝ E - D.P v)).comp
          (ContinuousLinearMap.id ℝ E - D.P v) =
          (D.T u v).comp (ContinuousLinearMap.id ℝ E - D.P v) := by
        ext z; have hPP : D.P v (D.P v z) = D.P v z := DFunLike.congr_fun (D.hidem v).eq z
        simp [hPP]
      have hb := D.hbwd u v huv
      rwa [hQQ, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
        mul_comm (v - u) (-D.γ₀)]
  exact norm_evol_mem_uIcc_lt_of_dichotomy D.hT hdich hx hTx hτ

/-- **Step 3 Completion (Endpoint Conjugacy for Cut-Off Flat Flows)**: assuming `1 ≤ D.K`,
`1 ≤ D.a`, `flatConjFlatnessOrder ℓ D.K D.a D.γ₀ ≤ k`,
`f_hat ∈ MemExpCaratheodoryClass (k + 2)`, and `f_hat` is `k`-flat at `0` a.e., there exists
`ρ₀ ∈ (0, 1]` such that for all `0 < ρ ≤ ρ₀`:
1. `flatConjCutoff ρ f_hat` admits a global mild Carathéodory flow `U_bar` satisfying
   `AreEndpointLocallyContDiffEquiv ℓ D.T U_bar`;
2. for any global mild Carathéodory flow `U_hat` of `(D.T, f_hat)`,
   `AreLocallyContDiffEquivFlows ℓ U_bar U_hat` holds. -/
theorem exists_cutoff_areEndpointLocallyContDiffEquiv
    (D : FlatConjLyapEquiv E) (hK1 : 1 ≤ D.K) (ha1 : 1 ≤ D.a) (ℓ k : ℕ)
    (hk : flatConjFlatnessOrder ℓ D.K D.a D.γ₀ ≤ k)
    {f_hat : ℝ → E → E} (hf_class : MemExpCaratheodoryClass (k + 2) f_hat)
    (hf_flat : ∀ᵐ t ∂volume, ∀ j ≤ k, iteratedFDeriv ℝ j (f_hat t) 0 = 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
        ∃ U_bar : ℝ → ℝ → E → E,
          IsMildCaratheodoryFlow D.T (flatConjCutoff ρ f_hat) U_bar ∧
          AreEndpointLocallyContDiffEquiv ℓ D.T U_bar ∧
          (∀ {U_hat : ℝ → ℝ → E → E}, IsMildCaratheodoryFlow D.T f_hat U_hat →
            AreLocallyContDiffEquivFlows ℓ U_bar U_hat) := by
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le1, hprop⟩ :=
    exists_cutoff_radius_flatConjG₂_properties D hK1 ha1 ℓ k hk hf_class hf_flat
  refine ⟨ρ₀, hρ₀_pos, hρ₀_le1, fun {ρ} hρ hρ_le ↦ ?_⟩
  obtain ⟨⟨L, hL_nn, _, hbar_lip, U_bar, hU_bar⟩, hU_prop⟩ := hprop hρ hρ_le
  obtain ⟨hG2_zero, hG2_cd, hG2_fd, hintertwine, hG2_cont⟩ := hU_prop hU_bar
  set G₂ : ℝ → E → E := flatConjG₂ D ρ f_hat U_bar
  have hG2_cd1 : ∀ t : ℝ, ContDiff ℝ (1 : ℕ∞) (G₂ t) := fun t ↦
    (hG2_cd t).of_le (by exact_mod_cast (le_max_right ℓ 1))
  set G₁ : ℝ → E → E := flatConjG₁ G₂
  set p : ℝ := 1 / 2
  set p' : ℝ := 1
  set r : ℝ := 1 / (16 * D.N)
  set r' : ℝ := 1 / 4
  have hN1 : 1 ≤ D.N := D.hN
  have hr_pos : 0 < r := by positivity
  have hr_le_116 : r ≤ 1 / 16 := by
    dsimp only [r]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hr_le_14 : r ≤ 1 / 4 := hr_le_116.trans (by norm_num)
  have hr_lt_p : r < p := hr_le_116.trans_lt (by norm_num)
  have hG1_mem : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r,
      G₁ t x ∈ Metric.ball (0 : E) p' := fun t x hx ↦ by
    have hx_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_14 hx)
    have hle := norm_flatConjG₁_le hG2_zero hG2_cd1 hG2_fd (t := t) hx_cb
    have hnx : ‖x‖ < r := by simpa [mem_ball_zero_iff] using hx
    rw [mem_ball_zero_iff]; change ‖G₁ t x‖ < p'; linarith
  have hG2_mem : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
      G₂ t x ∈ Metric.ball (0 : E) p := fun t x hx ↦ by
    have hx_cb := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : r' ≤ 1 / 2) hx)
    have hle := (norm_bounds_on_closedBall (hG2_zero t) (hG2_cd1 t) (hG2_fd t) hx_cb).2
    have hnx : ‖x‖ < r' := by simpa [mem_ball_zero_iff] using hx
    rw [mem_ball_zero_iff]; change ‖G₂ t x‖ < p; dsimp only [p, r'] at *; linarith
  have hconj1 : ∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r,
      D.T t s x ∈ Metric.ball (0 : E) r → G₁ t (D.T t s x) = U_bar t s (G₁ s x) := by
    intro t s x hx hTx
    have hT_tube : ∀ τ ∈ uIcc s t, ‖D.T τ s x‖ < 1 / 8 := fun τ hτ ↦ by
      have hlt := norm_evol_uIcc_lt_of_fields D hx hTx hτ
      have h2Nr : 2 * D.N * r = 1 / 8 := by
        dsimp only [r]
        rw [mul_one_div, show (16 * D.N : ℝ) = 2 * D.N * 8 by ring,
          div_mul_cancel_left₀ (by positivity : 2 * D.N ≠ 0), one_div]
      linarith
    have hx_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_14 hx)
    have hTx_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_14 hTx)
    set u : ℝ → E := fun τ ↦ U_bar τ s (G₁ s x)
    have hu_cont : Continuous u := hU_bar.isNonlinearWholeLineEvol.continuous s (G₁ s x)
    have hs_lt : ‖u s‖ < 1 / 4 := by
      dsimp only [u]; rw [hU_bar.isNonlinearWholeLineEvol.diag]
      have hx_r : ‖x‖ < r := by simpa [mem_ball_zero_iff] using hx
      linarith [norm_flatConjG₁_le hG2_zero hG2_cd1 hG2_fd (t := s) hx_cb]
    have hG2_u : ∀ τ : ℝ, G₂ τ (u τ) = D.T τ s x := fun τ ↦ by
      dsimp only [u]
      rw [← hintertwine τ s (G₁ s x),
        flatConjG₂_apply_flatConjG₁ hG2_zero hG2_cd1 hG2_fd hx_cb]
    have hno_gap : ∀ τ ∈ uIcc s t, ‖u τ‖ ≤ 1 / 2 → ‖u τ‖ < 1 / 4 :=
      fun τ hτ hle ↦ by
        have hlow := (norm_bounds_on_closedBall (hG2_zero τ) (hG2_cd1 τ) (hG2_fd τ)
          (mem_closedBall_zero_iff.mpr hle)).1
        rw [hG2_u τ] at hlow; linarith [hT_tube τ hτ]
    have hut_lt : ‖u t‖ < 1 / 4 :=
      (isPreconnected_Icc.subset_left_of_subset_union (isOpen_lt hu_cont.norm continuous_const)
        (isOpen_lt continuous_const hu_cont.norm)
        (Set.disjoint_left.mpr fun τ h1 h2 ↦ by
          linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2])
        (fun τ hτ ↦ if hle : ‖u τ‖ ≤ 1 / 2 then Or.inl (hno_gap τ hτ hle)
          else Or.inr (not_le.mp hle))
        ⟨s, left_mem_uIcc, hs_lt⟩) right_mem_uIcc
    calc G₁ t (D.T t s x)
        = G₁ t (G₂ t (u t)) := by rw [hG2_u t]
      _ = u t := flatConjG₁_apply_flatConjG₂ hG2_zero hG2_cd1 hG2_fd
          (mem_closedBall_zero_iff.mpr (by linarith)) (hG2_u t ▸ hTx_cb)
  refine ⟨U_bar, hU_bar, ?_, ?_⟩
  · refine ⟨p, p', r, r', G₁, G₂, by norm_num, by norm_num, hr_pos, hr_lt_p, by norm_num,
      by norm_num,
      (flatConjG₁_continuousOn hG2_zero hG2_cd1 hG2_fd hG2_cont).mono
        (prod_mono_right (Metric.ball_subset_ball hr_le_14)),
      hG2_cont.continuousOn,
      fun t ↦ flatConjG₁_zero hG2_zero hG2_cd1 hG2_fd t, hG2_zero, hG1_mem, hG2_mem,
      fun t ↦ (flatConjG₁_contDiffOn hG2_zero hG2_cd hG2_fd t).mono
        (Metric.ball_subset_ball hr_le_14),
      fun t ↦ ((hG2_cd t).of_le (by exact_mod_cast (le_max_left ℓ 1))).contDiffOn,
      fun t x hx hG2x ↦ flatConjG₁_apply_flatConjG₂ hG2_zero hG2_cd1 hG2_fd
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : r' ≤ 1 / 2) hx))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_14 hG2x)),
      fun t x hx _ ↦ flatConjG₂_apply_flatConjG₁ hG2_zero hG2_cd1 hG2_fd
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_14 hx)),
      hconj1, fun t s x _ _ ↦ hintertwine t s x,
      fun ε hε ↦ ⟨ε / 2, half_pos hε, fun t x hx _ ↦ by
        have hle := norm_flatConjG₁_le hG2_zero hG2_cd1 hG2_fd (t := t)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_14 hx))
        change ‖G₁ t x‖ < ε; linarith⟩,
      fun ε hε ↦ ⟨2 * ε / 3, by positivity, fun t x hx _ ↦ by
        have hcb := Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num : r' ≤ 1 / 2) hx)
        have hle := (norm_bounds_on_closedBall (hG2_zero t) (hG2_cd1 t) (hG2_fd t) hcb).2
        linarith⟩⟩
  · intro U_hat hU_hat
    let L_nn : ℝ≥0 := ⟨L, hL_nn⟩
    have hbar_lip_nn : ∀ᵐ τ ∂volume, LipschitzWith L_nn (flatConjCutoff ρ f_hat τ) :=
      hbar_lip.mono fun τ hτ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hτ x y
    exact areLocallyContDiffEquivFlows_of_eq_on_ball ℓ D.hT hbar_lip_nn hU_bar hU_hat
      (half_pos hρ) fun τ y hy ↦ flatConjCutoff_eq_of_norm_le hρ (mem_ball_zero_iff.mp hy).le

end FlatEndpointConjugacy

/-! ### 3. Step 4 assembly: nonautonomous Sternberg smooth linearization -/

section SternbergAssembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def flatConjLyapEquivOfSpec0
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    (hspec0 : (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp) : FlatConjLyapEquiv E :=
  let hdich0 : HasUniformContMuDichotomyOn univ T Real.exp := by
    rw [mem_uniformDichotomySpectrum_iff, not_not, hasUniformContMuDichotomyOn_iff] at hspec0
    obtain ⟨ν, N, P, hd⟩ := hspec0
    rw [hasUniformContMuDichotomyOn_iff]
    exact ⟨ν, N, P, hd.congr_evol fun u _ v _ ↦ by simp [shiftedEvol_exp]⟩
  let hK_nn : 0 ≤ K := by
    have hb0 := hbound 0 0
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] at hb0
    exact (norm_nonneg _).trans hb0
  let hbound' : ∀ t s : ℝ, ‖T t s‖ ≤ max K 1 * Real.exp (max a 1 * |t - s|) := fun t s ↦
    (hbound t s).trans (mul_le_mul (le_max_left K 1)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 1) (abs_nonneg _)))
      (Real.exp_pos _).le (le_max_of_le_left hK_nn))
  FlatConjLyapEquiv.ofDichotomy hT (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos)
    hbound' hdich0

private lemma flatConjLyapEquivOfSpec0_props
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    (hspec0 : (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp) :
    let D := flatConjLyapEquivOfSpec0 hT hbound hspec0
    D.T = T ∧ 1 ≤ D.K ∧ 1 ≤ D.a :=
  ⟨rfl, le_max_right K 1, le_max_right a 1⟩

/-- **Nonautonomous Sternberg Smooth Linearization**
(`\label{thm:nonaut-sternberg-smooth-linearization}`):
given an invertible whole-line linear evolution family `T` on a finite-dimensional real normed
space `E` with exponential bound `‖T t s‖ ≤ K * Real.exp (a * |t - s|)` and Sacker–Sell
spectral interval decomposition `⋃ i : Fin n, Icc (a_end i) (b_end i)`, for every target
smoothness order `ℓ : ℕ`, there exists a flatness/nonresonance order `k : ℕ` (depending on
`T` and `ℓ`) such that whenever `0 ∉ uniformDichotomySpectrum univ T Real.exp`,
`f ∈ MemExpCaratheodoryClass (k + 2)`, `U` is a mild Carathéodory flow for `(T, f)`, and
`NonautSternbergNonresonant k a_end b_end` holds, `T` and `U` satisfy
`AreStrongLinearLocallyContDiffEquiv ℓ T U`. -/
theorem exists_nonaut_sternberg_linearization
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {n : ℕ} (hn : 1 ≤ n) {a_end b_end : Fin n → ℝ}
    (hab : ∀ i : Fin n, a_end i ≤ b_end i)
    (hsep : ∀ i j : Fin n, i < j → b_end i < a_end j)
    (hspec : uniformDichotomySpectrum univ T Real.exp = ⋃ i : Fin n, Icc (a_end i) (b_end i))
    (ℓ : ℕ) :
    ∃ k : ℕ,
      (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp →
      ∀ {f : ℝ → E → E} {U : ℝ → ℝ → E → E},
        MemExpCaratheodoryClass (k + 2) f →
        IsMildCaratheodoryFlow T f U →
        NonautSternbergNonresonant k a_end b_end →
        AreStrongLinearLocallyContDiffEquiv ℓ T U := by
  by_cases h0 : (0 : ℝ) ∈ uniformDichotomySpectrum univ T Real.exp
  · exact ⟨0, fun hnot0 ↦ (hnot0 h0).elim⟩
  · let D := flatConjLyapEquivOfSpec0 hT hbound h0
    obtain ⟨hDT, hDK1, hDa1⟩ := flatConjLyapEquivOfSpec0_props hT hbound h0
    refine ⟨flatConjFlatnessOrder ℓ D.K D.a D.γ₀, fun _ f U hf hU hres ↦ ?_⟩
    obtain ⟨f_hat, _, U_hat, hf_class, hf_flat, _, hU_hat, heq_U_Uhat⟩ :=
      exists_polynomialNormalForm_reduction (flatConjFlatnessOrder ℓ D.K D.a D.γ₀)
        hT hbound hn hab hsep hspec hres hf hU
    rw [← hDT] at hU_hat
    obtain ⟨ρ₀, hρ₀_pos, _, hcut⟩ := exists_cutoff_areEndpointLocallyContDiffEquiv D
      hDK1 hDa1 ℓ (flatConjFlatnessOrder ℓ D.K D.a D.γ₀) le_rfl hf_class hf_flat
    obtain ⟨U_bar, _, heq_end, hflows⟩ := hcut hρ₀_pos le_rfl
    rw [hDT] at heq_end hflows
    exact ((heq_end.areLocallyContDiffEquiv.trans_flows (hflows hU_hat)).trans_flows
      (heq_U_Uhat ℓ).symm).areStrongLinearLocallyContDiffEquiv_of_dichotomy hT h0

/-- **Globally Localized Flat Endpoint Equivalence**
(`\label{thm:nonaut-sternberg-flat-localized}`):
when `0 ∉ uniformDichotomySpectrum univ T Real.exp` and
`‖T t s‖ ≤ K * Real.exp (a * |t - s|)`, for every `ℓ : ℕ` there exists `k : ℕ` such that
for every `k`-flat perturbation `f_hat ∈ MemExpCaratheodoryClass (k + 2)`:
1. there exists `ρ₀ > 0` such that for all `0 < ρ ≤ ρ₀`, `flatConjCutoff ρ f_hat`
   generates a mild flow `U_bar` with `AreEndpointLocallyContDiffEquiv ℓ T U_bar`;
2. if `f_hat` vanishes outside `ball 0 (ρ / 2)` for some `0 < ρ ≤ ρ₀`, then any global mild
   Carathéodory flow `U` of `(T, f_hat)` satisfies `AreEndpointLocallyContDiffEquiv ℓ T U`. -/
theorem exists_flat_localized_areEndpointLocallyContDiffEquiv
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    (hspec0 : (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp) (ℓ : ℕ) :
    ∃ k : ℕ, ∀ {f_hat : ℝ → E → E},
      MemExpCaratheodoryClass (k + 2) f_hat →
      (∀ᵐ t ∂volume, ∀ j ≤ k, iteratedFDeriv ℝ j (f_hat t) 0 = 0) →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
          ∃ U_bar : ℝ → ℝ → E → E,
            IsMildCaratheodoryFlow T (flatConjCutoff ρ f_hat) U_bar ∧
            AreEndpointLocallyContDiffEquiv ℓ T U_bar) ∧
        (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
          (∀ t : ℝ, ∀ z : E, ρ / 2 ≤ ‖z‖ → f_hat t z = 0) →
          ∀ {U : ℝ → ℝ → E → E}, IsMildCaratheodoryFlow T f_hat U →
            AreEndpointLocallyContDiffEquiv ℓ T U) := by
  let D := flatConjLyapEquivOfSpec0 hT hbound hspec0
  obtain ⟨hDT, hDK1, hDa1⟩ := flatConjLyapEquivOfSpec0_props hT hbound hspec0
  refine ⟨flatConjFlatnessOrder ℓ D.K D.a D.γ₀, fun {f_hat} hf_class hf_flat ↦ ?_⟩
  obtain ⟨ρ₀, hρ₀_pos, _, hprop⟩ := exists_cutoff_radius_flatConjG₂_properties D
    hDK1 hDa1 ℓ (flatConjFlatnessOrder ℓ D.K D.a D.γ₀) le_rfl hf_class hf_flat
  obtain ⟨ρ₁, hρ₁_pos, _, hcut⟩ := exists_cutoff_areEndpointLocallyContDiffEquiv D
    hDK1 hDa1 ℓ (flatConjFlatnessOrder ℓ D.K D.a D.γ₀) le_rfl hf_class hf_flat
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀_pos hρ₁_pos, fun hρ hρ_le ↦ ?_,
    fun {ρ} hρ hρ_le hsupp U hU ↦ ?_⟩
  · obtain ⟨U_bar, hU_bar, heq_end, _⟩ := hcut hρ (hρ_le.trans (min_le_right _ _))
    rw [hDT] at hU_bar heq_end; exact ⟨U_bar, hU_bar, heq_end⟩
  · obtain ⟨U_bar, hU_bar, heq_end, _⟩ := hcut hρ (hρ_le.trans (min_le_right _ _))
    obtain ⟨⟨L, hL_nn, _, hbar_lip, _⟩, _⟩ := hprop hρ (hρ_le.trans (min_le_left _ _))
    rw [hDT] at heq_end hU_bar
    have hcut_eq : flatConjCutoff ρ f_hat = f_hat := by
      ext t z
      by_cases hz : ‖z‖ ≤ ρ / 2
      · exact flatConjCutoff_eq_of_norm_le hρ hz
      · have hz_ge : ρ / 2 ≤ ‖z‖ := le_of_not_ge hz
        rw [hsupp t z hz_ge]
        change flatConjRadBump ρ z • f_hat t z = 0
        rw [hsupp t z hz_ge, smul_zero]
    have hL_lip : ∀ᵐ τ ∂volume, ∀ x y : E,
        ‖f_hat τ x - f_hat τ y‖ ≤ L * ‖x - y‖ := by
      simpa only [hcut_eq] using hbar_lip
    rw [hcut_eq] at hU_bar
    exact (flatConj_eq_of_isMildCaratheodoryFlow hbound hL_nn hL_lip hU hU_bar) ▸ heq_end

end SternbergAssembly

/-! ### 4. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma norm_expContractionEvol_le (t s : ℝ) :
    ‖expContractionEvol (X := E) t s‖ ≤ 1 * Real.exp (1 * |t - s|) := by
  rw [expContractionEvol_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, one_mul]
  calc Real.exp (-(t - s)) * ‖ContinuousLinearMap.id ℝ E‖
      ≤ Real.exp (-(t - s)) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le
    _ = Real.exp (-(t - s)) := mul_one _
    _ ≤ Real.exp |t - s| := Real.exp_le_exp.mpr (neg_le_abs (t - s))

-- Positive `[Nontrivial]` nonlinear witness for nonautonomous Sternberg smooth linearization:
-- for `T(t, s) = e^{-(t - s)} Id` on any nontrivial finite-dimensional real normed space `E` and
-- any target smoothness `ℓ : ℕ`, there exists a genuinely nonlinear (`∃ t x, f t x ≠ 0`) smooth
-- perturbation `f` belonging to `MemExpCaratheodoryClass (k + 2)` for every `k`, together with a
-- global mild Carathéodory flow `U` for `(T, f)` satisfying
-- `AreStrongLinearLocallyContDiffEquiv ℓ T U`.
example [Nontrivial E] (ℓ : ℕ) :
    ∃ (f : ℝ → E → E) (U : ℝ → ℝ → E → E),
      (∃ t : ℝ, ∃ x : E, f t x ≠ 0) ∧
      (∀ k : ℕ, MemExpCaratheodoryClass (k + 2) f) ∧
      IsMildCaratheodoryFlow (expContractionEvol (X := E)) f U ∧
      AreStrongLinearLocallyContDiffEquiv ℓ (expContractionEvol (X := E)) U := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  obtain ⟨φ, _, hφ_apply⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)
  let q : E → E := fun x ↦ (φ x) ^ 2 • v₀
  let b : E → ℝ := normFormRadialBump 1 zero_lt_one
  let f : ℝ → E → E := fun _ x ↦ b x • q x
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) b := normFormRadialBump_contDiff zero_lt_one
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := ((φ.contDiff.pow 2).smul contDiff_const)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (f 0) := hb_cd.smul hq_cd
  have hq_0 : q 0 = 0 := by simp [q]
  have hf_0 : ∀ t : ℝ, f t 0 = 0 := fun _ ↦ by simp [f, hq_0]
  have hq_fd0 : fderiv ℝ q 0 = 0 := by
    have hd1 : HasFDerivAt (fun x : E ↦ (φ x) ^ 2) ((2 * φ 0) • (φ : E →L[ℝ] ℝ)) 0 :=
      (φ.hasFDerivAt.pow 2).congr_fderiv (by simp)
    have hd2 := hd1.smul_const v₀
    have h0 : ((2 * φ 0) • (φ : E →L[ℝ] ℝ)).smulRight v₀ = 0 := by ext x; simp
    rw [h0] at hd2; exact hd2.fderiv
  have hf_fd0 : ∀ t : ℝ, fderiv ℝ (f t) 0 = 0 := fun _ ↦ by
    have hd : HasFDerivAt (fun x : E ↦ b x • q x)
        (b 0 • (0 : E →L[ℝ] E) + ((fderiv ℝ b 0).smulRight (q 0))) 0 :=
      (hb_cd.differentiable (by simp) 0).hasFDerivAt.smul
        ((hq_cd.differentiable (by simp) 0).hasFDerivAt.congr_fderiv hq_fd0)
    simpa [hq_0] using hd.fderiv
  have hbdd_deriv : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ j (f 0) x‖ ≤ M_j := fun j ↦ by
    have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ j (f 0) x‖) :=
      continuous_norm.comp
        ((hf_cd.of_le (by simp : (j : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv le_rfl)
    obtain ⟨M_j, hM_j⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M_j 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 1
    · have h1 := hM_j x (mem_closedBall_zero_iff.mpr hx)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    · have hev : f 0 =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (not_le.mp hx)] with y hy
        simp [f, b, normFormRadialBump_zero_of_le_norm zero_lt_one hy.le]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]; simp
  have hf_class : ∀ k : ℕ, MemExpCaratheodoryClass (k + 2) f := fun k ↦ by
    choose M_arr hM_nn hM_le using hbdd_deriv
    let M : ℝ := 1 + ∑ j ∈ Finset.range (k + 3), M_arr j
    have hM_pos : 0 < M :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ hM_nn j)
    have hle_M : ∀ x : E, ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j (f 0) x‖ ≤ M :=
      fun x j hj ↦ (hM_le j x).trans (by
        have hs := Finset.single_le_sum (f := M_arr) (fun i _ ↦ hM_nn i)
          (Finset.mem_range.mpr (by omega : j < k + 3))
        dsimp only [M]; linarith)
    rw [memExpCaratheodoryClass_iff]
    refine ⟨isCaratheodoryContDiff_of_locallyIntegrable_bound
        (fun _ ↦ aestronglyMeasurable_const)
        (Eventually.of_forall fun _ ↦ hf_cd.of_le (by simp : ((k + 2 : ℕ) : ℕ∞ω) ≤ ∞))
        (locallyIntegrable_const M) (Eventually.of_forall fun _ x j hj ↦ hle_M x j hj),
      hf_0, hf_fd0, M, hM_pos, Eventually.of_forall fun _ x j hj ↦ hle_M x j hj⟩
  obtain ⟨M₁, hM₁_nn, hM₁_le⟩ := hbdd_deriv 1
  have hf_lip : ∀ᵐ t ∂volume, LipschitzWith ⟨M₁, hM₁_nn⟩ (f t) :=
    Eventually.of_forall fun _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hf_cd.differentiable (by simp) z)
        (fun z _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hM₁_le z)
        (mem_univ y) (mem_univ x)
  have hf_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume :=
    fun _ ↦ aestronglyMeasurable_const
  obtain ⟨U, hU⟩ := exists_isMildCaratheodoryFlow_of_lipschitz
    isInvertibleWholeLineEvol_expContractionEvol hf_meas hf_lip
    (fun a b ↦ by
      rw [show (fun t : ℝ ↦ f t 0) = fun _ ↦ (0 : E) from funext hf_0]
      exact intervalIntegrable_const)
  have hnonzero : ∃ t : ℝ, ∃ x : E, f t x ≠ 0 := by
    let w : E := ((1 / 2) / ‖v₀‖) • v₀
    have hw_norm : ‖w‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]
    have hb_w : b w = 1 :=
      normFormRadialBump_one_of_mem_closedBall zero_lt_one
        (mem_closedBall_zero_iff.mpr (by linarith))
    have hφ_w : φ w ≠ 0 := by
      have : φ w = 1 / 2 := by
        calc φ w = ((1 / 2) / ‖v₀‖) * φ v₀ := by simp [w]
          _ = ((1 / 2) / ‖v₀‖) * ‖v₀‖ := by rw [hφ_apply]; rfl
          _ = 1 / 2 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)
      rw [this]; norm_num
    exact ⟨0, w, by simp [f, hb_w, q, hφ_w, hv₀]⟩
  have hspec : uniformDichotomySpectrum univ (expContractionEvol (X := E)) Real.exp =
      ⋃ _ : Fin 1, Icc (-1 : ℝ) (-1 : ℝ) := by
    rw [uniformDichotomySpectrum_expContractionEvol]; ext x; simp
  have hnonres : ∀ k : ℕ,
      NonautSternbergNonresonant k (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (-1 : ℝ)) :=
    fun k _ q h2 _ ↦ Or.inr (by
      have hq_real : (2 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast (by simpa using h2 : 2 ≤ q 0)
      simp only [Fin.sum_univ_one]; linarith)
  obtain ⟨k, hk⟩ := exists_nonaut_sternberg_linearization
    (isInvertibleWholeLineEvol_expContractionEvol (E := E)) norm_expContractionEvol_le
    (le_refl 1) (fun _ ↦ le_rfl) (fun _ _ h ↦ absurd h (by omega)) hspec ℓ
  have h0_not_mem :
      (0 : ℝ) ∉ uniformDichotomySpectrum univ (expContractionEvol (X := E)) Real.exp := by
    rw [uniformDichotomySpectrum_expContractionEvol]; simp
  exact ⟨f, U, hnonzero, hf_class, hU, hk h0_not_mem (hf_class k) hU (hnonres k)⟩

omit [FiniteDimensional ℝ E] in
/-- Negative `[Nontrivial]` witness: on any nontrivial real normed space `E`, the identity
evolution family `T_id(t, s) = Id` has `0 ∈ uniformDichotomySpectrum univ T_id Real.exp` and fails
to be `AreStrongLinearLocallyContDiffEquiv 0` to `expContractionEvol`. -/
theorem mem_uniformDichotomySpectrum_id_and_not_areStrongLinear [Nontrivial E] :
    (0 : ℝ) ∈ uniformDichotomySpectrum univ
        (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ E) Real.exp ∧
      ¬ AreStrongLinearLocallyContDiffEquiv 0 (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ E)
        (fun t s x ↦ expContractionEvol t s x) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [mem_uniformDichotomySpectrum_iff, hasUniformContMuDichotomyOn_iff]
    rintro ⟨ν, N, P, hdich⟩
    have hid_inv : IsInvertibleWholeLineEvol (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ E) :=
      ⟨fun _ ↦ rfl, fun _ _ _ ↦ ContinuousLinearMap.id_comp _, fun _ _ ↦ continuous_const⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h0_mem : (0 : ℝ) ∉ uniformDichotomySpectrum univ
        (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ E) Real.exp := by
      rw [mem_uniformDichotomySpectrum_iff, not_not, hasUniformContMuDichotomyOn_iff]
      exact ⟨ν, N, P, hdich⟩
    have hsh : ∀ τ : ℝ, shiftedEvol (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ E)
        Real.exp 0 τ 0 v = v := fun τ ↦ by simp [shiftedEvol_exp]
    exact hv (eq_zero_of_mem_stableSubspace_of_mem_unstableSubspace hid_inv h0_mem
      ⟨‖v‖, fun τ _ ↦ by rw [hsh τ]⟩ ⟨‖v‖, fun τ _ ↦ by rw [hsh τ]⟩)
  · exact not_areLocallyContDiffEquiv_id_expContractionEvol h.areLocallyContDiffEquiv

end Witnesses

end PaperLib.Dynamics.Nonautonomous
