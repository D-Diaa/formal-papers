module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Calculus
public import PaperLib.Analysis.Approximation.ShallowNetwork.LinearIndependence
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Full-Rank Jacobian Locus and the Shallow Network Independence Conjecture

Defines the full-rank Jacobian locus `fullRankJacobianSet` of `evalL2 σ hσ` in parameter space
`Params d N`, establishes its unconditional openness and local coercivity together with structural
obstructions, and formalizes the canonical open Jacobian linear-independence conjecture
`ShallowNetwork.IndependenceConjecture` as a `Prop` predicate:

* `ShallowNetwork.fullRankJacobianSet`, `ShallowNetwork.mem_fullRankJacobianSet`,
  `ShallowNetwork.mem_fullRankJacobianSet_iff_ker_eq_bot`,
  `ShallowNetwork.mem_fullRankJacobianSet_iff_linearIndependent_basis`,
  `ShallowNetwork.mem_fullRankJacobianSet_iff_finrank_range`,
  `ShallowNetwork.partialIndexEquiv`,
  `ShallowNetwork.mem_fullRankJacobianSet_iff_linearIndependent_partials`: exact equivalences
  between injectivity of `fderiv ℝ (evalL2 σ hσ.continuous) P`, full Jacobian rank
  `N * d + (N + N)`, and linear independence of the partial derivatives `partialWeightL2`,
  `partialDirL2`, and `partialBiasL2` in `Lp ℝ 2 (unitCubeVolume d)`.
* `ShallowNetwork.isOpen_fullRankJacobianSet`,
  `ShallowNetwork.exists_ball_uniformLowerBound_fderiv_evalL2`: unconditional openness of
  `fullRankJacobianSet σ hσ d N` for every `ContDiff ℝ 1 σ`, with local uniform coercivity on
  balls inside the full-rank locus.
* `ShallowNetwork.fullRankJacobianSet_width_zero`,
  `ShallowNetwork.not_mem_fullRankJacobianSet_of_weights_eq_zero`,
  `ShallowNetwork.fullRankJacobianSet_dim_zero`, `ShallowNetwork.fullRankJacobianSet_const`,
  `ShallowNetwork.not_mem_fullRankJacobianSet_of_evenDeriv_neg`: unconditional sharpness and
  obstruction theorems showing why `0 < d`, nonzero output weights, non-constant activations,
  and symmetry-breaking away from `(w_i, θ_i) = -(w_j, θ_j)` are necessary.
* `ShallowNetwork.JacobianFullRankDenseFor`, `ShallowNetwork.IndependenceConjecture`: canonical
  open conjecture `Prop` predicates asserting density of the full-rank Jacobian locus for
  `Real.sigmoid` and `Real.tanh` across all `0 < d` and `N : ℕ`, with conditional
  open-dense immersion corollaries.

## References

* B. Hofmann and O. Schuster, *On the role of linear independence of activation functions for the
  local convergence of Gauss–Newton methods for shallow neural network coders*, 2023
  (`arXiv:2303.14058`, Conjecture on Jacobian linear independence).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace ShallowNetwork

/-- `Real.sigmoid` is `C¹` on `ℝ`. -/
lemma contDiff_one_sigmoid : ContDiff ℝ 1 Real.sigmoid :=
  contDiff_sigmoid.of_le (by simp)

/-- `Real.tanh` is `C¹` on `ℝ`. -/
lemma contDiff_one_tanh : ContDiff ℝ 1 Real.tanh :=
  contDiff_tanh.of_le (by simp)

section JacobianLocus

/-- The set of parameters `P : Params d N` at which the Fréchet derivative of `evalL2 σ hσ` is
injective into `Lp ℝ 2 (unitCubeVolume d)` (equivalently, has full rank `N * d + (N + N)`). -/
def fullRankJacobianSet (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d N : ℕ) : Set (Params d N) :=
  {P | Function.Injective (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P)}

/-- Definitional equation for `ShallowNetwork.fullRankJacobianSet`. -/
theorem fullRankJacobianSet_def (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d N : ℕ) :
    fullRankJacobianSet σ hσ d N =
      {P : Params d N |
        Function.Injective (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P)} := rfl

@[simp, grind =] theorem mem_fullRankJacobianSet {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} :
    P ∈ fullRankJacobianSet σ hσ d N ↔
      Function.Injective (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P) := Iff.rfl

/-- `P ∈ fullRankJacobianSet σ hσ d N` iff the Jacobian kernel is trivial. -/
theorem mem_fullRankJacobianSet_iff_ker_eq_bot {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} :
    P ∈ fullRankJacobianSet σ hσ d N ↔
      LinearMap.ker (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.symm

/-- `P ∈ fullRankJacobianSet σ hσ d N` iff the images of the canonical orthonormal basis
`Params.basis d N` under `fderiv ℝ (evalL2 σ hσ.continuous) P` are linearly independent in
`Lp ℝ 2 (unitCubeVolume d)`. -/
theorem mem_fullRankJacobianSet_iff_linearIndependent_basis {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} :
    P ∈ fullRankJacobianSet σ hσ d N ↔
      LinearIndependent ℝ (fun k : Fin (N * d + (N + N)) ↦
        fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (Params.basis d N k)) := by
  let T := fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P
  constructor
  · intro hinj
    exact ((Params.basis d N).toBasis.linearIndependent.map' T.toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj))
  · intro hli
    rw [mem_fullRankJacobianSet_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro V hV
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hV
    have hsum : ∑ k : Fin (N * d + (N + N)),
        ⟪Params.basis d N k, V⟫_ℝ • T (Params.basis d N k) = 0 := by
      calc _ = T (∑ k, ⟪Params.basis d N k, V⟫_ℝ • Params.basis d N k) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
        _ = T V := by rw [(Params.basis d N).sum_repr']
        _ = 0 := hV
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun k ↦ ⟪Params.basis d N k, V⟫_ℝ) hsum
    rw [← (Params.basis d N).sum_repr' V]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoeff k, zero_smul]

/-- `P ∈ fullRankJacobianSet σ hσ d N` iff the Jacobian range has full dimension
`N * d + (N + N)`. -/
theorem mem_fullRankJacobianSet_iff_finrank_range {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} :
    P ∈ fullRankJacobianSet σ hσ d N ↔
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P).toLinearMap) =
        N * d + (N + N) := by
  let T := (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P).toLinearMap
  have hdim : Module.finrank ℝ (Params d N) = N * d + (N + N) := by
    rw [Module.finrank_eq_card_basis (Params.basis d N).toBasis, Fintype.card_fin]
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [hdim] at hrk
  dsimp only [T] at hrk
  rw [mem_fullRankJacobianSet_iff_ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- Canonical indexing equivalence between the three partial-derivative blocks
`(Fin N) ⊕ (Fin N × Fin d) ⊕ (Fin N)` (weights, directions, biases) and the flattened parameter
indices `Fin (N * d + (N + N))`. -/
def partialIndexEquiv (d N : ℕ) :
    (Fin N ⊕ (Fin N × Fin d) ⊕ Fin N) ≃ Fin (N * d + (N + N)) :=
  ((Equiv.sumAssoc (Fin N) (Fin N × Fin d) (Fin N)).symm.trans
    ((Equiv.sumComm (Fin N) (Fin N × Fin d)).sumCongr (Equiv.refl (Fin N)))).trans
    ((Equiv.sumAssoc (Fin N × Fin d) (Fin N) (Fin N)).trans
      (((finProdFinEquiv.sumCongr
        ((Equiv.sumComm (Fin N) (Fin N)).trans finSumFinEquiv)).trans finSumFinEquiv)))

/-- Indexed block of all `N * (d + 2)` partial derivatives of `evalL2 σ hσ` at `P` in
`Lp ℝ 2 (unitCubeVolume d)`. -/
def jacobianPartialBlock {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {d N : ℕ} (P : Params d N) :
    Fin N ⊕ (Fin N × Fin d) ⊕ Fin N → Lp ℝ 2 (unitCubeVolume d)
  | Sum.inl s => partialWeightL2 hσ.continuous P s
  | Sum.inr (Sum.inl (s, t)) => partialDirL2 hσ P s t
  | Sum.inr (Sum.inr s) => partialBiasL2 hσ P s

@[simp] lemma jacobianPartialBlock_inl {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {d N : ℕ}
    (P : Params d N) (s : Fin N) :
    jacobianPartialBlock hσ P (Sum.inl s) = partialWeightL2 hσ.continuous P s := rfl

@[simp] lemma jacobianPartialBlock_inr_inl {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {d N : ℕ}
    (P : Params d N) (s : Fin N) (t : Fin d) :
    jacobianPartialBlock hσ P (Sum.inr (Sum.inl (s, t))) = partialDirL2 hσ P s t := rfl

@[simp] lemma jacobianPartialBlock_inr_inr {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {d N : ℕ}
    (P : Params d N) (s : Fin N) :
    jacobianPartialBlock hσ P (Sum.inr (Sum.inr s)) = partialBiasL2 hσ P s := rfl

private lemma fderiv_evalL2_basis_partialIndexEquiv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {d N : ℕ}
    (P : Params d N) (i : Fin N ⊕ (Fin N × Fin d) ⊕ Fin N) :
    fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P
      (Params.basis d N (partialIndexEquiv d N i)) = jacobianPartialBlock hσ P i := by
  rcases i with s | ⟨s, t⟩ | s
  · have hidx : partialIndexEquiv d N (Sum.inl s) = Fin.natAdd (N * d) (Fin.natAdd N s) := by
      ext; simp [partialIndexEquiv]
    rw [hidx, Params.basis_natAdd_natAdd, fderiv_evalL2_basisWeight hσ P s]; rfl
  · have hidx : partialIndexEquiv d N (Sum.inr (Sum.inl (s, t))) =
        Fin.castAdd (N + N) (finProdFinEquiv (s, t)) := by
      ext; simp [partialIndexEquiv]
    rw [hidx, Params.basis_castAdd_finProdFinEquiv, fderiv_evalL2_basisDir hσ P s t]; rfl
  · have hidx : partialIndexEquiv d N (Sum.inr (Sum.inr s)) =
        Fin.natAdd (N * d) (Fin.castAdd N s) := by
      ext; simp [partialIndexEquiv]
    rw [hidx, Params.basis_natAdd_castAdd, fderiv_evalL2_basisBias hσ P s]; rfl

/-- `P ∈ fullRankJacobianSet σ hσ d N` iff the `N * (d + 2)` partial-derivative functions
`partialWeightL2`, `partialDirL2`, and `partialBiasL2` are linearly independent in
`Lp ℝ 2 (unitCubeVolume d)`. -/
theorem mem_fullRankJacobianSet_iff_linearIndependent_partials {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} :
    P ∈ fullRankJacobianSet σ hσ d N ↔
      LinearIndependent ℝ (jacobianPartialBlock hσ P) := by
  rw [mem_fullRankJacobianSet_iff_linearIndependent_basis]
  have hcomp : jacobianPartialBlock hσ P =
      (fun k : Fin (N * d + (N + N)) ↦
        fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (Params.basis d N k)) ∘
        partialIndexEquiv d N := by
    ext1 i; exact (fderiv_evalL2_basis_partialIndexEquiv hσ P i).symm
  rw [hcomp]
  exact (linearIndependent_equiv (partialIndexEquiv d N)).symm

private lemma exists_norm_le_apply_of_injective_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hT : Function.Injective T) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ≤ ‖T v‖ := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
      (continuous_norm.comp T.continuous).continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀
    have hc : 0 < ‖T v₀‖ := norm_pos_iff.mpr fun h ↦ hv₀_ne (hT (by simpa using h))
    refine ⟨‖T v₀‖, hc, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hle : ‖T v₀‖ ≤ ‖T (‖v‖⁻¹ • v)‖ := hmin hunit
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))] at hle
      simpa [mul_comm] using (le_inv_mul_iff₀ (norm_pos_iff.mpr hv)).mp hle

/-- **Unconditional openness of the full-rank Jacobian locus**: for every `C¹` activation `σ` and
every `(d, N)`, `fullRankJacobianSet σ hσ d N` is open in `Params d N`. -/
theorem isOpen_fullRankJacobianSet (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d N : ℕ) :
    IsOpen (fullRankJacobianSet σ hσ d N) := by
  rw [Metric.isOpen_iff]
  intro P hP
  obtain ⟨c, hc, hbound⟩ := exists_norm_le_apply_of_injective_finiteDimensional hP
  have hcont : Continuous (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N))) :=
    (contDiff_evalL2 (n := 1) hσ).continuous_fderiv one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (c / 2) (half_pos hc)
  refine ⟨r, hr, fun Q hQ ↦ ?_⟩
  have hQ_dist : ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q -
      fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P‖ < c / 2 := by
    simpa [dist_eq_norm] using hball hQ
  intro V₁ V₂ hV
  have hker : V₁ - V₂ = 0 := by
    let V := V₁ - V₂
    have hTV : fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q V = 0 := by
      simp [V, map_sub, hV]
    have hineq : c * ‖V‖ ≤ (c / 2) * ‖V‖ := by
      calc c * ‖V‖ ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P V‖ := hbound V
        _ = ‖(fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q) V‖ := by simp [hTV]
        _ ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P‖ * ‖V‖ := by
            rw [← norm_neg (fderiv ℝ _ Q - fderiv ℝ _ P), neg_sub]
            exact ContinuousLinearMap.le_opNorm _ V
        _ ≤ (c / 2) * ‖V‖ := mul_le_mul_of_nonneg_right hQ_dist.le (norm_nonneg V)
    have hnorm0 : ‖V‖ = 0 := by nlinarith [norm_nonneg V]
    exact norm_eq_zero.mp hnorm0
  exact sub_eq_zero.mp hker

/-- **Local uniform coercivity on balls in the full-rank Jacobian locus**: every point
`P ∈ fullRankJacobianSet σ hσ d N` admits an open ball `ball P r ⊆ fullRankJacobianSet σ hσ d N`
and a constant `c > 0` such that `c * ‖V‖ ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous) Q V‖` uniformly for
all `Q ∈ ball P r` and `V : Params d N`. -/
theorem exists_ball_uniformLowerBound_fderiv_evalL2 {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} (hP : P ∈ fullRankJacobianSet σ hσ d N) :
    ∃ r > 0, ∃ c > 0,
      Metric.ball P r ⊆ fullRankJacobianSet σ hσ d N ∧
      ∀ Q ∈ Metric.ball P r, ∀ V : Params d N,
        c * ‖V‖ ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q V‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_norm_le_apply_of_injective_finiteDimensional hP
  have hcont : Continuous (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N))) :=
    (contDiff_evalL2 (n := 1) hσ).continuous_fderiv one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (c / 2) (half_pos hc)
  refine ⟨r, hr, c / 2, half_pos hc, fun Q hQ ↦ ?_, fun Q hQ V ↦ ?_⟩
  · have hQ_dist : ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q -
        fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P‖ < c / 2 := by
      simpa [dist_eq_norm] using hball hQ
    intro V₁ V₂ hV
    have hTV : fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q (V₁ - V₂) = 0 := by
      simp [map_sub, hV]
    have hineq : c * ‖V₁ - V₂‖ ≤ (c / 2) * ‖V₁ - V₂‖ := by
      calc c * ‖V₁ - V₂‖ ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (V₁ - V₂)‖ :=
            hbound _
        _ = ‖(fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q) (V₁ - V₂)‖ := by simp [hTV]
        _ ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P‖ * ‖V₁ - V₂‖ := by
            rw [← norm_neg (fderiv ℝ _ Q - fderiv ℝ _ P), neg_sub]
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c / 2) * ‖V₁ - V₂‖ := mul_le_mul_of_nonneg_right hQ_dist.le (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (V₁ - V₂)]))
  · have hQ_dist : ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q -
        fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P‖ < c / 2 := by
      simpa [dist_eq_norm] using hball hQ
    have htri : ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P V‖ ≤
        ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q V‖ +
          ‖(fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
            fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q) V‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q V)
        ((fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
          fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q) V)
    have hdiff : ‖(fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
          fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q) V‖ ≤ (c / 2) * ‖V‖ := by
      calc ‖(fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q) V‖
          ≤ ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q‖ * ‖V‖ :=
            ContinuousLinearMap.le_opNorm _ V
        _ = ‖fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) Q -
              fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P‖ * ‖V‖ := by
            rw [← norm_neg (fderiv ℝ _ Q - fderiv ℝ _ P), neg_sub]
        _ ≤ (c / 2) * ‖V‖ := mul_le_mul_of_nonneg_right hQ_dist.le (norm_nonneg V)
    linarith [hbound V]

/-- At width `N = 0`, `Params d 0` is trivial so `fullRankJacobianSet σ hσ d 0 = Set.univ`. -/
theorem fullRankJacobianSet_width_zero (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d : ℕ) :
    fullRankJacobianSet σ hσ d 0 = Set.univ := by
  ext P
  simp only [mem_fullRankJacobianSet, Set.mem_univ, iff_true]
  intro V₁ V₂ _
  ext i <;> exact Fin.elim0 i

/-- Sharpness obstruction: any parameter tuple `P` with a vanishing output weight `P.weights s = 0`
cannot lie in `fullRankJacobianSet σ hσ d N`. -/
theorem not_mem_fullRankJacobianSet_of_weights_eq_zero {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    {d N : ℕ} {P : Params d N} {s : Fin N} (hs : P.weights s = 0) :
    P ∉ fullRankJacobianSet σ hσ d N := by
  intro hinj
  have h0 : fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (Params.basisBias d N s) =
      fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P 0 := by
    rw [map_zero, fderiv_evalL2_basisBias hσ P s]
    ext1
    filter_upwards [partialBiasL2_ae hσ P s, Lp.coeFn_zero ℝ 2 (unitCubeVolume d)] with x h1 h2
    rw [h1, h2, hs, zero_mul, Pi.zero_apply]
  have hne : Params.basisBias d N s ≠ 0 := fun h ↦ by
    have := congrArg (fun Q : Params d N ↦ Q.biases s) h
    simp at this
  exact hne (hinj h0)

/-- Dimension-zero obstruction: when `d = 0` and `0 < N`, `L²([0, 1]^0)` is one-dimensional while
`Params 0 N` has dimension `2 * N ≥ 2`, so `fullRankJacobianSet σ hσ 0 N = ∅`. -/
theorem fullRankJacobianSet_dim_zero (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) {N : ℕ} (hN : 0 < N) :
    fullRankJacobianSet σ hσ 0 N = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hinj
  let i₀ : Fin N := ⟨0, hN⟩
  let c₁ : ℝ := σ (P.biases i₀)
  let c₂ : ℝ := P.weights i₀ * deriv σ (P.biases i₀)
  let V : Params 0 N :=
    if c₂ = 0 then Params.basisBias 0 N i₀
    else c₁ • Params.basisBias 0 N i₀ - c₂ • Params.basisWeight 0 N i₀
  have hV_ne : V ≠ 0 := by
    by_cases hc2 : c₂ = 0
    · simp only [V, hc2, ↓reduceIte]
      intro h; have := congrArg (fun Q : Params 0 N ↦ Q.biases i₀) h; simp at this
    · simp only [V, hc2, ↓reduceIte]
      intro h; have := congrArg (fun Q : Params 0 N ↦ Q.weights i₀) h
      simp [hc2] at this
  have hTV : fderiv ℝ (evalL2 σ hσ.continuous (d := 0) (N := N)) P V = 0 := by
    by_cases hc2 : c₂ = 0
    · simp only [V, hc2, ↓reduceIte]
      rw [fderiv_evalL2_basisBias hσ P i₀]
      ext1
      filter_upwards [partialBiasL2_ae hσ P i₀, Lp.coeFn_zero ℝ 2 (unitCubeVolume 0)] with x h1 h2
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [h1, h2]; simp only [Pi.zero_apply]; rw [hx0, inner_zero_right, zero_add]; exact hc2
    · simp only [V, hc2, ↓reduceIte, map_sub, map_smul]
      rw [fderiv_evalL2_basisBias hσ P i₀, fderiv_evalL2_basisWeight hσ P i₀]
      ext1
      filter_upwards [Lp.coeFn_sub (c₁ • partialBiasL2 hσ P i₀)
          (c₂ • partialWeightL2 hσ.continuous P i₀),
        Lp.coeFn_smul c₁ (partialBiasL2 hσ P i₀),
        Lp.coeFn_smul c₂ (partialWeightL2 hσ.continuous P i₀),
        partialBiasL2_ae hσ P i₀,
        partialWeightL2_ae hσ.continuous P i₀,
        Lp.coeFn_zero ℝ 2 (unitCubeVolume 0)] with x hsub hsm1 hsm2 h1 h2 h3
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        h1, h2, h3, Pi.zero_apply]
      simp only [hx0, inner_zero_right, zero_add, ridgeAtom_def]
      dsimp only [c₁, c₂]; ring
  exact hV_ne (hinj (by simpa using hTV))

/-- For `d = 0` and `0 < N`, `fullRankJacobianSet σ hσ 0 N` is empty, hence never dense. -/
theorem not_dense_fullRankJacobianSet_dim_zero (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) {N : ℕ}
    (hN : 0 < N) :
    ¬ Dense (fullRankJacobianSet σ hσ 0 N) := by
  rw [fullRankJacobianSet_dim_zero σ hσ hN]
  intro hd
  have hcl := hd.closure_eq
  rw [closure_empty] at hcl
  exact Set.empty_ne_univ hcl

/-- Constant-activation obstruction: if `σ` is constant and `0 < N`, then
`fullRankJacobianSet σ hσ d N = ∅` and is not dense. -/
theorem fullRankJacobianSet_const (c : ℝ) {d N : ℕ} (hN : 0 < N) :
    fullRankJacobianSet (fun _ : ℝ ↦ c) (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ c) d N =
      ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hinj
  let i₀ : Fin N := ⟨0, hN⟩
  have h0 : fderiv ℝ (evalL2 (fun _ : ℝ ↦ c)
        (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ c).continuous (d := d) (N := N)) P
      (Params.basisBias d N i₀) = 0 := by
    rw [fderiv_evalL2_basisBias (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ c) P i₀]
    ext1
    filter_upwards [partialBiasL2_ae (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ c) P i₀,
      Lp.coeFn_zero ℝ 2 (unitCubeVolume d)] with x h1 h2
    rw [h1, h2]; simp
  have hne : Params.basisBias d N i₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun Q : Params d N ↦ Q.biases i₀) h; simp at this
  exact hne (hinj (by simpa using h0))

/-- Mirror-symmetry obstruction (Hofmann–Schuster antisymmetry remark): whenever `deriv σ` is
even (`∀ t, deriv σ (-t) = deriv σ t`) and two distinct neurons satisfy
`(P.dirs i, P.biases i) = (-P.dirs j, -P.biases j)`, the Jacobian fails to be injective. -/
theorem not_mem_fullRankJacobianSet_of_evenDeriv_neg {σ : ℝ → ℝ} {hσ : ContDiff ℝ 1 σ}
    (heven : ∀ t : ℝ, deriv σ (-t) = deriv σ t) {d N : ℕ} {P : Params d N}
    {i j : Fin N} (hij : i ≠ j) (hdirs : P.dirs i = -P.dirs j)
    (hbiases : P.biases i = -P.biases j) :
    P ∉ fullRankJacobianSet σ hσ d N := by
  by_cases hwi : P.weights i = 0
  · exact not_mem_fullRankJacobianSet_of_weights_eq_zero hwi
  · by_cases hwj : P.weights j = 0
    · exact not_mem_fullRankJacobianSet_of_weights_eq_zero hwj
    · intro hinj
      let V : Params d N :=
        P.weights j • Params.basisBias d N i - P.weights i • Params.basisBias d N j
      have hV_ne : V ≠ 0 := fun h ↦ by
        have := congrArg (fun Q : Params d N ↦ Q.biases i) h
        simp [V, hij.symm, hwj] at this
      have hTV : fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P V = 0 := by
        simp only [V, map_sub, map_smul]
        rw [fderiv_evalL2_basisBias hσ P i, fderiv_evalL2_basisBias hσ P j]
        ext1
        filter_upwards [Lp.coeFn_sub (P.weights j • partialBiasL2 hσ P i)
            (P.weights i • partialBiasL2 hσ P j),
          Lp.coeFn_smul (P.weights j) (partialBiasL2 hσ P i),
          Lp.coeFn_smul (P.weights i) (partialBiasL2 hσ P j),
          partialBiasL2_ae hσ P i,
          partialBiasL2_ae hσ P j,
          Lp.coeFn_zero ℝ 2 (unitCubeVolume d)] with x hsub hsm1 hsm2 h1 h2 h3
        rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          h1, h2, h3, Pi.zero_apply, hdirs, hbiases, inner_neg_left,
          show -⟪P.dirs j, x⟫_ℝ + -P.biases j = -(⟪P.dirs j, x⟫_ℝ + P.biases j) by ring,
          heven]
        ring
      exact hV_ne (hinj (by simpa using hTV))

/-- `deriv Real.sigmoid` is an even function on `ℝ`. -/
theorem deriv_sigmoid_neg (t : ℝ) : deriv Real.sigmoid (-t) = deriv Real.sigmoid t := by
  have hdiff : Differentiable ℝ Real.sigmoid := contDiff_one_sigmoid.differentiable one_ne_zero
  have hfn : (fun s : ℝ ↦ Real.sigmoid (-s)) = fun s : ℝ ↦ 1 - Real.sigmoid s := by
    funext s; exact Real.sigmoid_neg s
  have h1 : deriv (fun s : ℝ ↦ Real.sigmoid (-s)) t = -deriv Real.sigmoid (-t) :=
    deriv_comp_neg Real.sigmoid t
  have h2 : deriv (fun s : ℝ ↦ 1 - Real.sigmoid s) t = -deriv Real.sigmoid t := by
    simp [(hdiff t).hasDerivAt.const_sub 1 |>.deriv]
  rw [hfn] at h1
  linarith

/-- `deriv Real.tanh` is an even function on `ℝ`. -/
theorem deriv_tanh_neg (t : ℝ) : deriv Real.tanh (-t) = deriv Real.tanh t := by
  have hdiff : Differentiable ℝ Real.tanh := contDiff_one_tanh.differentiable one_ne_zero
  have hfn : (fun s : ℝ ↦ Real.tanh (-s)) = fun s : ℝ ↦ -Real.tanh s := by
    funext s; exact Real.tanh_neg s
  have h1 : deriv (fun s : ℝ ↦ Real.tanh (-s)) t = -deriv Real.tanh (-t) :=
    deriv_comp_neg Real.tanh t
  have h2 : deriv (fun s : ℝ ↦ -Real.tanh s) t = -deriv Real.tanh t :=
    ((hdiff t).hasDerivAt.neg).deriv
  rw [hfn] at h1
  linarith

/-- Mirror-symmetry obstruction specialized to `Real.sigmoid`: opposite-pair neurons
`(w_i, θ_i) = -(w_j, θ_j)` never belong to `fullRankJacobianSet Real.sigmoid`. -/
theorem not_mem_fullRankJacobianSet_sigmoid_of_neg {d N : ℕ} {P : Params d N}
    {i j : Fin N} (hij : i ≠ j) (hdirs : P.dirs i = -P.dirs j)
    (hbiases : P.biases i = -P.biases j) :
    P ∉ fullRankJacobianSet Real.sigmoid contDiff_one_sigmoid d N :=
  not_mem_fullRankJacobianSet_of_evenDeriv_neg deriv_sigmoid_neg hij hdirs hbiases

/-- Mirror-symmetry obstruction specialized to `Real.tanh`: opposite-pair neurons
`(w_i, θ_i) = -(w_j, θ_j)` never belong to `fullRankJacobianSet Real.tanh`. -/
theorem not_mem_fullRankJacobianSet_tanh_of_neg {d N : ℕ} {P : Params d N}
    {i j : Fin N} (hij : i ≠ j) (hdirs : P.dirs i = -P.dirs j)
    (hbiases : P.biases i = -P.biases j) :
    P ∉ fullRankJacobianSet Real.tanh contDiff_one_tanh d N :=
  not_mem_fullRankJacobianSet_of_evenDeriv_neg deriv_tanh_neg hij hdirs hbiases

end JacobianLocus

section Conjecture

/-- Density of the full-rank Jacobian locus for a `C¹` activation `σ` at input dimension `d` and
width `N`: `Dense (fullRankJacobianSet σ hσ d N)`. -/
def JacobianFullRankDenseFor (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d N : ℕ) : Prop :=
  Dense (fullRankJacobianSet σ hσ d N)

/-- Definitional characterization of `ShallowNetwork.JacobianFullRankDenseFor`. -/
theorem jacobianFullRankDenseFor_def (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d N : ℕ) :
    JacobianFullRankDenseFor σ hσ d N = Dense (fullRankJacobianSet σ hσ d N) := rfl

/-- Equivalent unfolding of `ShallowNetwork.JacobianFullRankDenseFor` in terms of linear
independence of all `N * (d + 2)` partial derivatives on a dense set of parameters. -/
theorem jacobianFullRankDenseFor_iff (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (d N : ℕ) :
    JacobianFullRankDenseFor σ hσ d N ↔
      Dense {P : Params d N | LinearIndependent ℝ (jacobianPartialBlock hσ P)} := by
  have heq : fullRankJacobianSet σ hσ d N =
      {P : Params d N | LinearIndependent ℝ (jacobianPartialBlock hσ P)} := by
    ext P; exact mem_fullRankJacobianSet_iff_linearIndependent_partials
  rw [jacobianFullRankDenseFor_def, heq]

/-- **Shallow network Jacobian linear-independence conjecture** (Hofmann–Schuster, 2023): for
every positive input dimension `d ≥ 1` and every width `N : ℕ`, the full-rank Jacobian locus of
`evalL2` in `Lp ℝ 2 (unitCubeVolume d)` is dense in `Params d N` for both `Real.sigmoid` and
`Real.tanh`. The positivity condition `0 < d` is sharp (`not_dense_fullRankJacobianSet_dim_zero`),
and openness of the full-rank locus holds unconditionally (`isOpen_fullRankJacobianSet`). -/
def IndependenceConjecture : Prop :=
  ∀ d N : ℕ, 0 < d →
    JacobianFullRankDenseFor Real.sigmoid contDiff_one_sigmoid d N ∧
    JacobianFullRankDenseFor Real.tanh contDiff_one_tanh d N

/-- Definitional characterization of `ShallowNetwork.IndependenceConjecture`. -/
theorem independenceConjecture_def :
    IndependenceConjecture ↔
      ∀ d N : ℕ, 0 < d →
        Dense (fullRankJacobianSet Real.sigmoid contDiff_one_sigmoid d N) ∧
        Dense (fullRankJacobianSet Real.tanh contDiff_one_tanh d N) := Iff.rfl

/-- Unfolding of `ShallowNetwork.IndependenceConjecture` in terms of `jacobianPartialBlock`. -/
theorem independenceConjecture_iff :
    IndependenceConjecture ↔
      ∀ d N : ℕ, 0 < d →
        Dense {P : Params d N |
          LinearIndependent ℝ (jacobianPartialBlock contDiff_one_sigmoid P)} ∧
        Dense {P : Params d N |
          LinearIndependent ℝ (jacobianPartialBlock contDiff_one_tanh P)} := by
  have h1 : ∀ d N : ℕ, fullRankJacobianSet Real.sigmoid contDiff_one_sigmoid d N =
      {P : Params d N | LinearIndependent ℝ (jacobianPartialBlock contDiff_one_sigmoid P)} :=
    fun d N ↦ by ext P; exact mem_fullRankJacobianSet_iff_linearIndependent_partials
  have h2 : ∀ d N : ℕ, fullRankJacobianSet Real.tanh contDiff_one_tanh d N =
      {P : Params d N | LinearIndependent ℝ (jacobianPartialBlock contDiff_one_tanh P)} :=
    fun d N ↦ by ext P; exact mem_fullRankJacobianSet_iff_linearIndependent_partials
  rw [independenceConjecture_def]
  simp_rw [h1, h2]

/-- Under `IndependenceConjecture`, the full-rank Jacobian locus for `Real.sigmoid` is open and
dense in `Params d N` whenever `0 < d`. -/
theorem IndependenceConjecture.isOpen_and_dense_sigmoid (h : IndependenceConjecture) {d N : ℕ}
    (hd : 0 < d) :
    IsOpen (fullRankJacobianSet Real.sigmoid contDiff_one_sigmoid d N) ∧
    Dense (fullRankJacobianSet Real.sigmoid contDiff_one_sigmoid d N) :=
  ⟨isOpen_fullRankJacobianSet _ _ d N, (independenceConjecture_def.mp h d N hd).1⟩

/-- Under `IndependenceConjecture`, the full-rank Jacobian locus for `Real.tanh` is open and
dense in `Params d N` whenever `0 < d`. -/
theorem IndependenceConjecture.isOpen_and_dense_tanh (h : IndependenceConjecture) {d N : ℕ}
    (hd : 0 < d) :
    IsOpen (fullRankJacobianSet Real.tanh contDiff_one_tanh d N) ∧
    Dense (fullRankJacobianSet Real.tanh contDiff_one_tanh d N) :=
  ⟨isOpen_fullRankJacobianSet _ _ d N, (independenceConjecture_def.mp h d N hd).2⟩

/-- Conditional local immersion neighborhood from `IndependenceConjecture` for `Real.sigmoid`:
every nonempty open subset `U ⊆ Params d N` (`0 < d`) contains an open ball on which `evalL2` is
a `C²` Lipschitz-differentiable immersion with uniformly bounded-below Fréchet derivative. -/
theorem IndependenceConjecture.exists_immersion_ball_sigmoid (h : IndependenceConjecture)
    {d N : ℕ} (hd : 0 < d) {U : Set (Params d N)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ P ∈ U, ∃ r > 0, ∃ c > 0,
      Metric.ball P r ⊆ U ∩
        fullRankJacobianSet Real.sigmoid contDiff_one_sigmoid d N ∧
      ∀ Q ∈ Metric.ball P r, ∀ V : Params d N,
        c * ‖V‖ ≤ ‖fderiv ℝ (evalL2 Real.sigmoid continuous_sigmoid (d := d) (N := N)) Q V‖ := by
  obtain ⟨P, hPU, hPfull⟩ :=
    (independenceConjecture_def.mp h d N hd).1.inter_open_nonempty U hU_open hU_ne
  obtain ⟨r₁, hr₁, hU_ball⟩ := Metric.isOpen_iff.mp hU_open P hPU
  obtain ⟨r₂, hr₂, c, hc, hfull_ball, hbound⟩ :=
    exists_ball_uniformLowerBound_fderiv_evalL2 hPfull
  refine ⟨P, hPU, min r₁ r₂, lt_min hr₁ hr₂, c, hc, fun Q hQ ↦ ⟨hU_ball ?_, hfull_ball ?_⟩,
    fun Q hQ V ↦ hbound Q ?_ V⟩
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hQ).trans_le (min_le_left _ _))
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hQ).trans_le (min_le_right _ _))
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hQ).trans_le (min_le_right _ _))

/-- Conditional local immersion neighborhood from `IndependenceConjecture` for `Real.tanh`. -/
theorem IndependenceConjecture.exists_immersion_ball_tanh (h : IndependenceConjecture)
    {d N : ℕ} (hd : 0 < d) {U : Set (Params d N)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ P ∈ U, ∃ r > 0, ∃ c > 0,
      Metric.ball P r ⊆ U ∩
        fullRankJacobianSet Real.tanh contDiff_one_tanh d N ∧
      ∀ Q ∈ Metric.ball P r, ∀ V : Params d N,
        c * ‖V‖ ≤ ‖fderiv ℝ (evalL2 Real.tanh Real.continuous_tanh (d := d) (N := N)) Q V‖ := by
  obtain ⟨P, hPU, hPfull⟩ :=
    (independenceConjecture_def.mp h d N hd).2.inter_open_nonempty U hU_open hU_ne
  obtain ⟨r₁, hr₁, hU_ball⟩ := Metric.isOpen_iff.mp hU_open P hPU
  obtain ⟨r₂, hr₂, c, hc, hfull_ball, hbound⟩ :=
    exists_ball_uniformLowerBound_fderiv_evalL2 hPfull
  refine ⟨P, hPU, min r₁ r₂, lt_min hr₁ hr₂, c, hc, fun Q hQ ↦ ⟨hU_ball ?_, hfull_ball ?_⟩,
    fun Q hQ V ↦ hbound Q ?_ V⟩
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hQ).trans_le (min_le_left _ _))
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hQ).trans_le (min_le_right _ _))
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hQ).trans_le (min_le_right _ _))

end Conjecture

end ShallowNetwork
