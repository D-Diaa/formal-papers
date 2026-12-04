module

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import PaperLib.Analysis.FunctionalSpaces.BesselLift
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Littlewood–Paley Frequency Envelopes on Bessel-Potential Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure, `F` be a
complex Hilbert space, and `φ : ContDiffBump (0 : E)` be a smooth radial bump generating the
inhomogeneous Littlewood–Paley partition `(ψₖ)_{k ≥ 0}`. Using the Hilbert–Plancherel isomorphism
`B^s_{2, 2}(E; F) ≃L[ℂ] H^{s}(E, F)`, this module develops frequency envelopes on `H^{s}(E, F)`:

- dyadic block projections `BesselPotentialSpace.dyadicBlock` (`P_k`) and
  `BesselPotentialSpace.dyadicBlockCLM`, together with low-pass and high-pass splitting operators
  `BesselPotentialSpace.lowPassCLM` (`P_{< N}`) and `BesselPotentialSpace.highPassCLM`
  (`P_{≥ N} = I - P_{< N}`), satisfying two-sided Hilbert–Plancherel norm equivalence, uniform
  boundedness, strong convergence, low-frequency Bernstein upgrades, and high-frequency tail bounds;
- the dyadic profile `BesselPotentialSpace.dyadicProfile` (`a_k^{(σ)}(u) = 2^{σ k} ‖P_k u‖_{L²}`),
  slowly varying sequences `BesselPotentialSpace.IsSlowlyVaryingEnvelope`, admissible envelopes
  `BesselPotentialSpace.IsAdmissibleEnvelope`, the guarded envelope-boundedness predicate
  `BesselPotentialSpace.HasEnvelopeBound`, and the envelope norm `BesselPotentialSpace.envelopeNorm`
  with its algebra, higher-Sobolev and low-pass membership, norm recovery, and high-pass tail
  estimates;
- the canonical `δ`-admissible frequency envelope `BesselPotentialSpace.canonicalEnvelope` and its
  unconditionally strictly positive perturbation `BesselPotentialSpace.canonicalPosEnvelope`,
  satisfying dominance, slow variation, two-sided `ℓ²` equivalence, global `ℓ²`-Lipschitz
  continuity, and uniform high-frequency tail vanishing along convergent sequences in `H^{σ}(E, F)`;
- nontrivial positive and negative witnesses on `(ℝ, ℂ)` demonstrating non-vacuity and sharpness
  of `IsAdmissibleEnvelope` and `HasEnvelopeBound`.

## Main declarations

- `BesselPotentialSpace.dyadicBlock`, `BesselPotentialSpace.dyadicBlockCLM`,
  `BesselPotentialSpace.lowPassCLM`, `BesselPotentialSpace.highPassCLM`: Littlewood–Paley dyadic
  block, low-pass, and high-pass operators on `H^{s}(E, F)`.
- `BesselPotentialSpace.exists_norm_sq_equiv_tsum_dyadicBlock`,
  `BesselPotentialSpace.exists_norm_lowPassCLM_le`, `BesselPotentialSpace.tendsto_lowPassCLM`,
  `BesselPotentialSpace.tendsto_highPassCLM`, `BesselPotentialSpace.exists_norm_lowPassCLM_le_rpow`,
  `BesselPotentialSpace.exists_norm_highPassCLM_sq_le`: Hilbert–Plancherel equivalence, strong
  approximation, Bernstein upgrade, and high-frequency tail bounds.
- `BesselPotentialSpace.dyadicProfile`, `BesselPotentialSpace.IsSlowlyVaryingEnvelope`,
  `BesselPotentialSpace.IsAdmissibleEnvelope`, `BesselPotentialSpace.HasEnvelopeBound`,
  `BesselPotentialSpace.envelopeNorm`: frequency-envelope definitions and guarded norm API.
- `BesselPotentialSpace.hasEnvelopeBound_inclusion_of_isSlowlyVaryingEnvelope`,
  `BesselPotentialSpace.hasEnvelopeBound_lowPassCLM`,
  `BesselPotentialSpace.exists_envelopeNorm_lowPassCLM_le`,
  `BesselPotentialSpace.exists_norm_le_envelopeNorm_mul`,
  `BesselPotentialSpace.exists_norm_highPassCLM_sq_le_of_hasEnvelopeBound`: higher-Sobolev and
  low-pass envelope stability, norm recovery, and tail bounds.
- `BesselPotentialSpace.canonicalEnvelope`, `BesselPotentialSpace.canonicalPosEnvelope`,
  `BesselPotentialSpace.isAdmissibleEnvelope_canonicalEnvelope`,
  `BesselPotentialSpace.isAdmissibleEnvelope_canonicalPosEnvelope`,
  `BesselPotentialSpace.exists_tsum_canonicalEnvelope_sq_equiv`,
  `BesselPotentialSpace.exists_tsum_canonicalEnvelope_sub_sq_le`,
  `BesselPotentialSpace.exists_tsum_canonicalEnvelope_tail_lt_of_tendsto`: canonical frequency
  envelope construction, `ℓ²` equivalence, global Lipschitz continuity, and uniform tail vanishing.
- `BesselPotentialSpace.exists_isAdmissibleEnvelope_real_complex`,
  `BesselPotentialSpace.not_isAdmissibleEnvelope_const_one_real_complex`,
  `BesselPotentialSpace.exists_not_hasEnvelopeBound_real_complex`: nontrivial positive and negative
  witnesses on `(ℝ, ℂ)`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology Metric
open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace BesselPotentialSpace

/-! ### Private `ℓ²` and geometric-series helpers -/

section Helpers

private theorem summable_sq_of_memℓp_two {c : ℕ → ℝ} (hc2 : Memℓp c 2) :
    Summable (fun k : ℕ ↦ (c k) ^ 2) :=
  ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 hc2).congr fun _ ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem lp_two_norm_sq_eq {c : ℕ → ℝ} (hc2 : Memℓp c 2) :
    ‖(⟨c, hc2⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = ∑' k : ℕ, (c k) ^ 2 := by
  let clp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨c, hc2⟩
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) clp
  have hnonneg : 0 ≤ ∑' k : ℕ, (c k) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hcongr : (fun k : ℕ ↦ ‖clp k‖ ^ (2 : ℝ≥0∞).toReal) = fun k : ℕ ↦ (c k) ^ 2 := funext fun k ↦
    by change ‖c k‖ ^ (2 : ℝ≥0∞).toReal = (c k) ^ 2
       rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h, hcongr, ENNReal.toReal_ofNat, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
    Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

private theorem summable_tail_of_nonneg {a : ℕ → ℝ} (ha0 : ∀ k : ℕ, 0 ≤ a k) (ha : Summable a)
    (K : ℕ) : Summable (fun k : ℕ ↦ if K < k then a k else 0) :=
  ha.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact ha0 k; exact le_rfl])
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact ha0 k])

private theorem rpow_neg_two_mul_eq_pow (δ : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (-2 * δ * (k : ℝ)) = ((2 : ℝ) ^ (-2 * δ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]

private theorem summable_rpow_neg_two_mul {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-2 * δ * (k : ℝ))) := by
  simp_rw [rpow_neg_two_mul_eq_pow]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

private theorem rpow_neg_two_le_rpow_abs_sub_mul {δ : ℝ} (hδ : 0 ≤ δ) (j k : ℕ) :
    (2 : ℝ) ^ (-2 * δ * (j : ℝ)) ≤
      (2 : ℝ) ^ (2 * δ * |(j : ℝ) - (k : ℝ)|) * (2 : ℝ) ^ (-2 * δ * (k : ℝ)) := by
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have habs : (k : ℝ) - (j : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
  nlinarith

private theorem rpow_sq_eq_two_mul (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring

end Helpers

/-! ### 1. Dyadic Blocks and Low-Pass / High-Pass Splitting Operators -/

section DyadicProjections

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private theorem lp_eq_of_toDistr_eq {f g : Lp F 2 (volume : Measure E)}
    (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

/-- The `k`-th inhomogeneous Littlewood–Paley dyadic block `P_k u` of `u ∈ H^{s}(E, F)`, valued in
`L²(E; F)`, obtained by transporting `u` across `B^s_{2, 2}(E; F) ≃L[ℂ] H^{s}(E, F)`. -/
def dyadicBlock (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (u : H^{s}(E, F)) :
    Lp F 2 (volume : Measure E) :=
  ((TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm u).block k

/-- Definitional formula for `BesselPotentialSpace.dyadicBlock`. -/
theorem dyadicBlock_def (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (u : H^{s}(E, F)) :
    dyadicBlock φ k u = ((TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm u).block k := by
  rfl

@[simp]
theorem dyadicBlock_zero (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) :
    dyadicBlock φ k (0 : H^{s}(E, F)) = 0 := by
  rw [dyadicBlock_def, map_zero, TauCeti.BesovSpace.block_zero]

@[simp]
theorem dyadicBlock_add (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (u v : H^{s}(E, F)) :
    dyadicBlock φ k (u + v) = dyadicBlock φ k u + dyadicBlock φ k v := by
  rw [dyadicBlock_def, map_add, TauCeti.BesovSpace.block_add, dyadicBlock_def, dyadicBlock_def]

@[simp]
theorem dyadicBlock_neg (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (u : H^{s}(E, F)) :
    dyadicBlock φ k (-u) = -dyadicBlock φ k u := by
  rw [dyadicBlock_def, map_neg, TauCeti.BesovSpace.block_neg, dyadicBlock_def]

@[simp]
theorem dyadicBlock_sub (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (u v : H^{s}(E, F)) :
    dyadicBlock φ k (u - v) = dyadicBlock φ k u - dyadicBlock φ k v := by
  rw [dyadicBlock_def, map_sub, TauCeti.BesovSpace.block_sub, dyadicBlock_def, dyadicBlock_def]

@[simp]
theorem dyadicBlock_smul (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (a : ℂ) (u : H^{s}(E, F)) :
    dyadicBlock φ k (a • u) = a • dyadicBlock φ k u := by
  rw [dyadicBlock_def, map_smul, TauCeti.BesovSpace.block_smul, dyadicBlock_def]

/-- As a tempered distribution, `dyadicBlock φ k u` equals `Δ_k u.toDistr`. -/
@[simp, grind =]
theorem coe_dyadicBlock (φ : ContDiffBump (0 : E)) {s : ℝ} (k : ℕ) (u : H^{s}(E, F)) :
    (dyadicBlock φ k u : 𝓢'(E, F)) = littlewoodPaleyBlock F φ k u.toDistr := by
  rw [dyadicBlock_def, TauCeti.BesovSpace.coe_block,
    TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm]

/-- Elements of `H^{r}(E, F)` and `H^{s}(E, F)` with equal tempered distributions share blocks. -/
theorem dyadicBlock_eq_of_toDistr_eq (φ : ContDiffBump (0 : E)) {r s : ℝ} {u : H^{r}(E, F)}
    {v : H^{s}(E, F)} (h : u.toDistr = v.toDistr) (k : ℕ) :
    dyadicBlock φ k u = dyadicBlock φ k v :=
  TauCeti.BesovSpace.block_eq_of_toDistr_eq (by simp [h]) k

/-- Dyadic blocks are independent of the ambient Sobolev order under `inclusion`. -/
@[simp, grind =]
theorem dyadicBlock_inclusion (φ : ContDiffBump (0 : E)) {r s : ℝ} (h : r ≤ s) (k : ℕ)
    (u : H^{s}(E, F)) : dyadicBlock φ k (inclusion h u) = dyadicBlock φ k u :=
  dyadicBlock_eq_of_toDistr_eq φ (toDistr_inclusion h u) k

/-- The `k`-th dyadic projection `P_k : H^{s}(E, F) →L[ℂ] L²(E; F)`, bundled as a CLM. -/
def dyadicBlockCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (k : ℕ) :
    H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E) :=
  (((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ •
    (lp.evalCLM ℂ (fun _ : ℕ ↦ Lp F 2 (volume : Measure E)) 2 k ∘L
      (TauCeti.BesovSpace.weightedBlocksₗᵢ F φ s 2 2).toContinuousLinearMap ∘L
      (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm.toContinuousLinearMap)

/-- Definitional factorization of `BesselPotentialSpace.dyadicBlockCLM`. -/
theorem dyadicBlockCLM_def (φ : ContDiffBump (0 : E)) (s : ℝ) (k : ℕ) :
    dyadicBlockCLM (E := E) (F := F) φ s k =
      (((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ •
        (lp.evalCLM ℂ (fun _ : ℕ ↦ Lp F 2 (volume : Measure E)) 2 k ∘L
          (TauCeti.BesovSpace.weightedBlocksₗᵢ F φ s 2 2).toContinuousLinearMap ∘L
          (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm.toContinuousLinearMap) := by
  rfl

@[simp, grind =]
theorem dyadicBlockCLM_apply (φ : ContDiffBump (0 : E)) (s : ℝ) (k : ℕ) (u : H^{s}(E, F)) :
    dyadicBlockCLM φ s k u = dyadicBlock φ k u := by
  rw [dyadicBlockCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometry.coe_toContinuousLinearMap, TauCeti.BesovSpace.weightedBlocksₗᵢ_apply,
    lp.evalCLM_apply, TauCeti.BesovSpace.weightedBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity)), dyadicBlock_def]

/-- The low-pass Littlewood–Paley truncation operator `S_N u = ∑_{k < N} P_k u`, mapping
`H^{s}(E, F)` continuously and linearly into `H^{σ}(E, F)` for arbitrary `s, σ ∈ ℝ` and `N ∈ ℕ`. -/
def lowPassCLM (φ : ContDiffBump (0 : E)) (s σ : ℝ) (N : ℕ) :
    H^{s}(E, F) →L[ℂ] H^{σ}(E, F) :=
  (TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).toContinuousLinearMap ∘L
    TauCeti.BesovSpace.truncation F φ s σ 2 2 2 N ∘L
    (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm.toContinuousLinearMap

/-- Definitional factorization of `BesselPotentialSpace.lowPassCLM`. -/
theorem lowPassCLM_def (φ : ContDiffBump (0 : E)) (s σ : ℝ) (N : ℕ) :
    lowPassCLM (E := E) (F := F) φ s σ N =
      (TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).toContinuousLinearMap ∘L
        TauCeti.BesovSpace.truncation F φ s σ 2 2 2 N ∘L
        (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem toDistr_lowPassCLM (φ : ContDiffBump (0 : E)) {s σ : ℝ} (N : ℕ) (u : H^{s}(E, F)) :
    (lowPassCLM φ s σ N u).toDistr =
      ∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k u.toDistr := by
  simp [lowPassCLM_def]

@[simp]
theorem lowPassCLM_zero (φ : ContDiffBump (0 : E)) (s σ : ℝ) :
    lowPassCLM (E := E) (F := F) φ s σ 0 = 0 := by
  ext1 u; exact ext (by simp)

@[simp]
theorem inclusion_lowPassCLM (φ : ContDiffBump (0 : E)) {s r σ : ℝ} (h : r ≤ σ) (N : ℕ)
    (u : H^{s}(E, F)) : inclusion h (lowPassCLM φ s σ N u) = lowPassCLM φ s r N u :=
  ext (by simp)

@[simp]
theorem lowPassCLM_inclusion (φ : ContDiffBump (0 : E)) {r s σ : ℝ} (h : r ≤ s) (N : ℕ)
    (u : H^{s}(E, F)) : lowPassCLM φ r σ N (inclusion h u) = lowPassCLM φ s σ N u :=
  ext (by simp)

/-- The complementary high-pass Littlewood–Paley projection `I - S_N` on `H^{s}(E, F)`. -/
def highPassCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (N : ℕ) :
    H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  ContinuousLinearMap.id ℂ H^{s}(E, F) - lowPassCLM φ s s N

/-- Definitional formula for `BesselPotentialSpace.highPassCLM`. -/
theorem highPassCLM_def (φ : ContDiffBump (0 : E)) (s : ℝ) (N : ℕ) :
    highPassCLM (E := E) (F := F) φ s N =
      ContinuousLinearMap.id ℂ H^{s}(E, F) - lowPassCLM φ s s N := by
  rfl

@[simp, grind =]
theorem lowPassCLM_add_highPassCLM (φ : ContDiffBump (0 : E)) {s : ℝ} (N : ℕ) (u : H^{s}(E, F)) :
    lowPassCLM φ s s N u + highPassCLM φ s N u = u := by
  simp [highPassCLM_def]

@[simp]
theorem highPassCLM_zero (φ : ContDiffBump (0 : E)) (s : ℝ) :
    highPassCLM (E := E) (F := F) φ s 0 = ContinuousLinearMap.id ℂ H^{s}(E, F) := by
  simp [highPassCLM_def]

@[simp, grind =]
theorem toDistr_highPassCLM (φ : ContDiffBump (0 : E)) {s : ℝ} (N : ℕ) (u : H^{s}(E, F)) :
    (highPassCLM φ s N u).toDistr =
      u.toDistr - ∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k u.toDistr := by
  simp [highPassCLM_def]

@[simp]
theorem inclusion_highPassCLM (φ : ContDiffBump (0 : E)) {r s : ℝ} (h : r ≤ s) (N : ℕ)
    (u : H^{s}(E, F)) :
    inclusion h (highPassCLM φ s N u) = highPassCLM φ r N (inclusion h u) :=
  ext (by simp)

/-- The squared weighted dyadic block norms of any `u ∈ H^{s}(E, F)` are summable. -/
theorem summable_dyadicBlock_norm_sq (φ : ContDiffBump (0 : E)) {s : ℝ} (u : H^{s}(E, F)) :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2) := by
  have h := (lp.memℓp ((TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm u).weightedBlocks)
    |>.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact h.congr fun k ↦ by
    rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, ENNReal.toReal_ofNat, Real.rpow_two,
      dyadicBlock_def]

/-- The sum of squared weighted dyadic block norms equals the squared `B^s_{2, 2}` norm of `u`. -/
theorem tsum_dyadicBlock_norm_sq_eq (φ : ContDiffBump (0 : E)) {s : ℝ} (u : H^{s}(E, F)) :
    ∑' k : ℕ, ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2 =
      ‖(TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm u‖ ^ 2 := by
  have hnorm := TauCeti.BesovSpace.norm_eq_tsum_rpow (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    ((TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).symm u)
  have hnonneg : 0 ≤ ∑' k : ℕ, ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  rw [hnorm]
  simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, ← dyadicBlock_def, one_div]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

/-- **Two-sided Hilbert–Plancherel dyadic norm equivalence.** There exist `C₁, C₂ > 0` (depending
only on `E`, `F`, `φ`, and `s`) such that
`C₁ ‖u‖² ≤ ∑_{k ≥ 0} (2^{s k} ‖P_k u‖_{L²})² ≤ C₂ ‖u‖²` for every `u ∈ H^{s}(E, F)`. -/
theorem exists_norm_sq_equiv_tsum_dyadicBlock (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : H^{s}(E, F),
      C₁ * ‖u‖ ^ 2 ≤ ∑' k : ℕ, ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2 ∧
        ∑' k : ℕ, ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2 ≤ C₂ * ‖u‖ ^ 2 := by
  let e := TauCeti.BesovSpace.equivBesselPotentialSpace F φ s
  let M₁ : ℝ := ‖e.toContinuousLinearMap‖ + 1
  let M₂ : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  refine ⟨M₁⁻¹ ^ 2, M₂ ^ 2, by positivity, by positivity, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [tsum_dyadicBlock_norm_sq_eq, inv_pow, inv_mul_le_iff₀ (by positivity)]
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖u‖ = ‖e (e.symm u)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm u‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ M₁ * ‖e.symm u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · rw [tsum_dyadicBlock_norm_sq_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((e.symm.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) 2

/-- Almost orthogonality for `lowPassCLM`: `P_j (S_N u) = 0` whenever `N + L ≤ j`. -/
theorem exists_dyadicBlock_lowPassCLM_eq_zero (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {s σ : ℝ} (j N : ℕ) (u : H^{s}(E, F)), N + L ≤ j →
      dyadicBlock φ j (lowPassCLM φ s σ N u) = 0 := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  refine ⟨L, fun {s σ} j N u hj ↦ lp_eq_of_toDistr_eq ?_⟩
  rw [coe_dyadicBlock, toDistr_lowPassCLM, map_sum, Lp.toTemperedDistribution_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.1 hk
  exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr) (hL k j (by omega)).2

/-- Almost orthogonality for `highPassCLM`: `P_j ((I - S_N) u) = 0` whenever `j + L ≤ N`. -/
theorem exists_dyadicBlock_highPassCLM_eq_zero (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {s : ℝ} (j N : ℕ) (u : H^{s}(E, F)), j + L ≤ N →
      dyadicBlock φ j (highPassCLM φ s N u) = 0 := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  refine ⟨L, fun {s} j N u hN ↦ lp_eq_of_toDistr_eq ?_⟩
  rw [coe_dyadicBlock, toDistr_highPassCLM, map_sub, map_sum, Lp.toTemperedDistribution_zero,
    sub_eq_zero]
  have hrec := ((littlewoodPaleyBlock F φ j).continuous.tendsto u.toDistr).comp
    (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)
  refine tendsto_nhds_unique hrec (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with M hM
  simp only [Function.comp_apply, map_sum]
  exact Finset.sum_subset (Finset.range_mono hM) fun k _ hkN ↦
    congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
      (hL j k (hN.trans (not_lt.1 (Finset.mem_range.not.1 hkN)))).1

/-- **Blockwise uniform bound for `lowPassCLM`.** There exists `C ≥ 0` (depending only on `E`, `F`,
and `φ`) such that `‖P_j (S_N u)‖_{L²} ≤ C ‖P_j u‖_{L²}` for all `s, σ, N, j, u`. -/
theorem exists_norm_dyadicBlock_lowPassCLM_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s σ : ℝ} (N j : ℕ) (u : H^{s}(E, F)),
      ‖dyadicBlock φ j (lowPassCLM φ s σ N u)‖ ≤ C * ‖dyadicBlock φ j u‖ := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  let K : ℝ := max C₀ 0
  refine ⟨2 * L * K, by positivity, fun {s σ} N j u ↦ ?_⟩
  let win : Finset ℕ := (Finset.Ico (j - L) (j + L)).filter (· < N)
  choose g hg hgC using fun k ↦ hC₀ (p := 2) k (dyadicBlock φ j u)
  have hblk_eq : dyadicBlock φ j (lowPassCLM φ s σ N u) = ∑ k ∈ win, g k := by
    refine lp_eq_of_toDistr_eq ?_
    rw [coe_dyadicBlock, toDistr_lowPassCLM, map_sum, Lp.toTemperedDistribution_sum]
    have hcomm : ∑ k ∈ Finset.range N,
        littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u.toDistr) =
        ∑ k ∈ win, littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u.toDistr) := by
      calc ∑ k ∈ Finset.range N,
            littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u.toDistr)
          = ∑ k ∈ Finset.range N,
              littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u.toDistr) :=
            Finset.sum_congr rfl fun k _ ↦ littlewoodPaleyBlock_comm φ j k u.toDistr
        _ = ∑ k ∈ win, littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u.toDistr) := by
            refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
              fun k hk hnot ↦ ?_).symm
            have hkN : k < N := Finset.mem_range.1 hk
            have hnotIco : k ∉ Finset.Ico (j - L) (j + L) := fun hI ↦
              hnot (Finset.mem_filter.2 ⟨hI, hkN⟩)
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnotIco
            rcases hnotIco with hlt | hge
            · exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
                (hL k j (by omega)).1
            · exact congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
                (hL j k (by omega)).2
    rw [hcomm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← coe_dyadicBlock φ j u, hg k]
  have hcard : (win.card : ℝ) ≤ 2 * L := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by rw [Nat.card_Ico]; omega : (Finset.Ico (j - L) (j + L)).card ≤ 2 * L)
  rw [hblk_eq]
  calc ‖∑ k ∈ win, g k‖
      ≤ ∑ k ∈ win, ‖g k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ win, K * ‖dyadicBlock φ j u‖ := Finset.sum_le_sum fun k _ ↦
          (hgC k).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
    _ = (win.card : ℝ) * (K * ‖dyadicBlock φ j u‖) := by simp
    _ ≤ (2 * L) * (K * ‖dyadicBlock φ j u‖) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * L * K) * ‖dyadicBlock φ j u‖ := by ring

/-- **Uniform boundedness of `lowPassCLM` on `H^{s}(E, F)`.** -/
theorem exists_norm_lowPassCLM_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (u : H^{s}(E, F)), ‖lowPassCLM φ s s N u‖ ≤ C * ‖u‖ := by
  obtain ⟨C₀, hC₀, htrunc⟩ := TauCeti.BesovSpace.exists_norm_truncation_le (E := E) F φ
  let e := TauCeti.BesovSpace.equivBesselPotentialSpace F φ s
  refine ⟨‖e.toContinuousLinearMap‖ * C₀ * ‖e.symm.toContinuousLinearMap‖, by positivity,
    fun N u ↦ ?_⟩
  calc ‖lowPassCLM φ s s N u‖
      ≤ ‖e.toContinuousLinearMap‖ * ‖TauCeti.BesovSpace.truncation F φ s s 2 2 2 N (e.symm u)‖ :=
        e.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.toContinuousLinearMap‖ * (C₀ * (‖e.symm.toContinuousLinearMap‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left ((htrunc N (e.symm u)).trans
          (mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm u) hC₀))
          (norm_nonneg _)
    _ = ‖e.toContinuousLinearMap‖ * C₀ * ‖e.symm.toContinuousLinearMap‖ * ‖u‖ := by ring

/-- **Strong convergence of `lowPassCLM`.** `lowPassCLM φ s s N u → u` in `H^{s}(E, F)`. -/
theorem tendsto_lowPassCLM (φ : ContDiffBump (0 : E)) {s : ℝ} (u : H^{s}(E, F)) :
    Tendsto (fun N ↦ lowPassCLM φ s s N u) atTop (𝓝 u) := by
  let e := TauCeti.BesovSpace.equivBesselPotentialSpace F φ s
  simpa [Function.comp_def, lowPassCLM_def, e] using (e.continuous.tendsto (e.symm u)).comp
    (TauCeti.BesovSpace.tendsto_truncation (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (e.symm u))

/-- **Strong convergence of `highPassCLM` to zero.** `highPassCLM φ s N u → 0` in `H^{s}(E, F)`. -/
theorem tendsto_highPassCLM (φ : ContDiffBump (0 : E)) {s : ℝ} (u : H^{s}(E, F)) :
    Tendsto (fun N ↦ highPassCLM φ s N u) atTop (𝓝 0) := by
  simpa [highPassCLM_def] using tendsto_const_nhds (x := u).sub (tendsto_lowPassCLM φ u)

/-- **Low-frequency Bernstein upgrade.** For `s ≤ σ`, there exists `C ≥ 0` (depending only on `E`,
`F`, `φ`, `s`, and `σ`) such that `‖lowPassCLM φ s σ N u‖ ≤ C 2^{(σ - s) N} ‖u‖`. -/
theorem exists_norm_lowPassCLM_le_rpow (φ : ContDiffBump (0 : E)) {s σ : ℝ} (h : s ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (u : H^{s}(E, F)),
      ‖lowPassCLM φ s σ N u‖ ≤ C * (2 : ℝ) ^ ((σ - s) * N) * ‖u‖ := by
  obtain ⟨L, hL⟩ := exists_dyadicBlock_lowPassCLM_eq_zero (E := E) (F := F) φ
  obtain ⟨C₀, hC₀, htrunc⟩ := TauCeti.BesovSpace.exists_norm_truncation_le (E := E) F φ
  let eσ := TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ
  let es := TauCeti.BesovSpace.equivBesselPotentialSpace F φ s
  let C : ℝ := ‖eσ.toContinuousLinearMap‖ * (2 : ℝ) ^ ((σ - s) * L) * C₀ *
    ‖es.symm.toContinuousLinearMap‖
  refine ⟨C, by positivity, fun N u ↦ ?_⟩
  let uB := es.symm u
  let vB := TauCeti.BesovSpace.truncation F φ s σ 2 2 2 N uB
  let wB := TauCeti.BesovSpace.truncation F φ s s 2 2 2 N uB
  let M : ℝ := (2 : ℝ) ^ ((σ - s) * L) * (2 : ℝ) ^ ((σ - s) * N)
  have hM : 0 ≤ M := by positivity
  have hvb_le : ‖vB‖ ≤ M * ‖wB‖ := by
    rw [← TauCeti.BesovSpace.norm_weightedBlocks, ← TauCeti.BesovSpace.norm_weightedBlocks]
    calc ‖vB.weightedBlocks‖
        ≤ ‖(M : ℂ) • wB.weightedBlocks‖ := by
          refine lp.norm_mono (by norm_num) fun j ↦ ?_
          rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, lp.coeFn_smul, Pi.smul_apply,
            norm_smul, Complex.norm_of_nonneg hM, TauCeti.BesovSpace.norm_weightedBlocks_apply]
          by_cases hj : N + L ≤ j
          · have hzero : vB.block j = 0 := by
              have h1 := hL (s := s) (σ := σ) j N u hj
              rw [dyadicBlock_def, lowPassCLM_def] at h1
              simpa [eσ, es, uB, vB] using h1
            rw [hzero, norm_zero, mul_zero]; positivity
          · have hjlt : j < N + L := not_le.1 hj
            rw [TauCeti.BesovSpace.block_eq_of_toDistr_eq (v := wB) (by simp [vB, wB]) j]
            have hexp : (2 : ℝ) ^ (σ * j) ≤ M * (2 : ℝ) ^ (s * j) := by
              dsimp only [M]
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have hjle : (j : ℝ) ≤ (N : ℝ) + (L : ℝ) := by exact_mod_cast hjlt.le
              have hdiff : 0 ≤ σ - s := sub_nonneg.2 h
              nlinarith
            exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (by ring)
      _ = M * ‖wB.weightedBlocks‖ := by
          rw [lp.norm_const_smul (by norm_num), Complex.norm_of_nonneg hM]
  calc ‖lowPassCLM φ s σ N u‖
      ≤ ‖eσ.toContinuousLinearMap‖ * ‖vB‖ := eσ.toContinuousLinearMap.le_opNorm vB
    _ ≤ ‖eσ.toContinuousLinearMap‖ * (M * (C₀ * (‖es.symm.toContinuousLinearMap‖ * ‖u‖))) :=
        mul_le_mul_of_nonneg_left (hvb_le.trans (mul_le_mul_of_nonneg_left
          ((htrunc N uB).trans (mul_le_mul_of_nonneg_left
            (es.symm.toContinuousLinearMap.le_opNorm u) hC₀)) hM)) (norm_nonneg _)
    _ = C * (2 : ℝ) ^ ((σ - s) * N) * ‖u‖ := by simp only [C, M]; ring

/-- **High-frequency tail bound.** There exist `L : ℕ` and `C ≥ 0` (depending only on `E`, `F`,
`φ`, and `s`) such that `‖highPassCLM φ s (K + L) u‖² ≤ C ∑_{k > K} (2^{s k} ‖P_k u‖_{L²})²`
for all `K ∈ ℕ` and `u ∈ H^{s}(E, F)`. -/
theorem exists_norm_highPassCLM_sq_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (K : ℕ) (u : H^{s}(E, F)),
      ‖highPassCLM φ s (K + L) u‖ ^ 2 ≤
        C * ∑' k : ℕ, if K < k then ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2 else 0 := by
  obtain ⟨L, hL⟩ := exists_dyadicBlock_highPassCLM_eq_zero (E := E) (F := F) φ
  obtain ⟨Cblk, hCblk, hblk⟩ := exists_norm_dyadicBlock_lowPassCLM_le (E := E) (F := F) φ
  let e := TauCeti.BesovSpace.equivBesselPotentialSpace F φ s
  let C : ℝ := ‖e.toContinuousLinearMap‖ ^ 2 * (Cblk + 1) ^ 2
  refine ⟨L, C, by positivity, fun K u ↦ ?_⟩
  let r := highPassCLM φ s (K + L) u
  have hr_norm : ‖r‖ ^ 2 ≤ ‖e.toContinuousLinearMap‖ ^ 2 *
      ∑' k : ℕ, ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k r‖) ^ 2 := by
    rw [tsum_dyadicBlock_norm_sq_eq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖r‖ = ‖e (e.symm r)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm r‖ := e.toContinuousLinearMap.le_opNorm _
  have hsum_tail :=
    summable_tail_of_nonneg (fun _ ↦ sq_nonneg _) (summable_dyadicBlock_norm_sq φ u) K
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k r‖) ^ 2 ≤
      (Cblk + 1) ^ 2 * (if K < k then ((2 : ℝ) ^ (s * k) * ‖dyadicBlock φ k u‖) ^ 2 else 0) := by
    intro k
    by_cases hk : K < k
    · simp only [hk, ↓reduceIte]
      have htri : ‖dyadicBlock φ k r‖ ≤ (Cblk + 1) * ‖dyadicBlock φ k u‖ := by
        have hsub : dyadicBlock φ k r =
            dyadicBlock φ k u - dyadicBlock φ k (lowPassCLM φ s s (K + L) u) := by
          simp [r, highPassCLM_def]
        rw [hsub]
        exact (norm_sub_le _ _).trans
          ((add_le_add_right (hblk (K + L) k u) _).trans_eq (by ring))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)) 2
    · simp only [hk, ↓reduceIte, mul_zero]
      rw [hL k (K + L) u (by omega), norm_zero, mul_zero, zero_pow two_ne_zero]
  have htsum_le := (summable_dyadicBlock_norm_sq φ r).tsum_le_tsum hterm (hsum_tail.mul_left _)
  rw [tsum_mul_left] at htsum_le
  exact (hr_norm.trans (mul_le_mul_of_nonneg_left htsum_le (sq_nonneg _))).trans_eq
    (by simp only [C]; ring)

end DyadicProjections

/-! ### 2. Slowly Varying Sequences, Dyadic Profile, Admissible Envelopes, and Envelope Norm -/

section SlowlyVarying

/-- A sequence `c : ℕ → ℝ` is a `δ`-slowly varying frequency envelope if `0 < δ`, every term
`c k` is strictly positive, and `c j ≤ 2^{δ |j - k|} c k` for all `j, k ∈ ℕ`. -/
def IsSlowlyVaryingEnvelope (δ : ℝ) (c : ℕ → ℝ) : Prop :=
  0 < δ ∧ (∀ k : ℕ, 0 < c k) ∧ ∀ j k : ℕ, c j ≤ (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k

/-- Definitional expansion of `BesselPotentialSpace.IsSlowlyVaryingEnvelope`. -/
theorem isSlowlyVaryingEnvelope_def (δ : ℝ) (c : ℕ → ℝ) :
    IsSlowlyVaryingEnvelope δ c ↔
      0 < δ ∧ (∀ k : ℕ, 0 < c k) ∧ ∀ j k : ℕ, c j ≤ (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k :=
  Iff.rfl

@[grind =]
theorem isSlowlyVaryingEnvelope_iff {δ : ℝ} {c : ℕ → ℝ} :
    IsSlowlyVaryingEnvelope δ c ↔
      0 < δ ∧ (∀ k : ℕ, 0 < c k) ∧ ∀ j k : ℕ, c j ≤ (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k :=
  Iff.rfl

theorem IsSlowlyVaryingEnvelope.delta_pos {δ : ℝ} {c : ℕ → ℝ}
    (h : IsSlowlyVaryingEnvelope δ c) : 0 < δ := h.1

theorem IsSlowlyVaryingEnvelope.pos {δ : ℝ} {c : ℕ → ℝ}
    (h : IsSlowlyVaryingEnvelope δ c) (k : ℕ) : 0 < c k := h.2.1 k

theorem IsSlowlyVaryingEnvelope.nonneg {δ : ℝ} {c : ℕ → ℝ}
    (h : IsSlowlyVaryingEnvelope δ c) (k : ℕ) : 0 ≤ c k := (h.pos k).le

theorem IsSlowlyVaryingEnvelope.ratio_le {δ : ℝ} {c : ℕ → ℝ}
    (h : IsSlowlyVaryingEnvelope δ c) (j k : ℕ) :
    c j ≤ (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k := h.2.2 j k

/-- Every `δ`-slowly varying envelope decays at most at rate `2^{-δ k}` relative to `c 0`. -/
theorem IsSlowlyVaryingEnvelope.lower_bound_zero {δ : ℝ} {c : ℕ → ℝ}
    (h : IsSlowlyVaryingEnvelope δ c) (k : ℕ) : c 0 * (2 : ℝ) ^ (-(δ * k)) ≤ c k := by
  have h0 := h.ratio_le 0 k
  rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at h0
  rw [Real.rpow_neg zero_le_two, mul_inv_le_iff₀ (by positivity)]
  linarith

theorem IsSlowlyVaryingEnvelope.smul {δ a : ℝ} {c : ℕ → ℝ} (ha : 0 < a)
    (h : IsSlowlyVaryingEnvelope δ c) : IsSlowlyVaryingEnvelope δ (fun k ↦ a * c k) :=
  ⟨h.1, fun k ↦ mul_pos ha (h.pos k), fun j k ↦
    (mul_le_mul_of_nonneg_left (h.ratio_le j k) ha.le).trans_eq (by ring)⟩

theorem IsSlowlyVaryingEnvelope.add {δ : ℝ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : IsSlowlyVaryingEnvelope δ c₁) (h₂ : IsSlowlyVaryingEnvelope δ c₂) :
    IsSlowlyVaryingEnvelope δ (fun k ↦ c₁ k + c₂ k) :=
  ⟨h₁.1, fun k ↦ add_pos (h₁.pos k) (h₂.pos k), fun j k ↦ by
    rw [mul_add]; exact add_le_add (h₁.ratio_le j k) (h₂.ratio_le j k)⟩

end SlowlyVarying

section EnvelopeNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The `H^{σ}` dyadic profile `a_k^{(σ)}(u) = 2^{σ k} ‖P_k u‖_{L²}` of `u ∈ H^{σ}(E, F)`. -/
def dyadicProfile (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k u‖

/-- Definitional formula for `BesselPotentialSpace.dyadicProfile`. -/
theorem dyadicProfile_def (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) (k : ℕ) :
    dyadicProfile φ σ u k = (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k u‖ := by rfl

theorem dyadicProfile_nonneg (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) (k : ℕ) :
    0 ≤ dyadicProfile φ σ u k := by rw [dyadicProfile_def]; positivity

@[simp]
theorem dyadicProfile_zero (φ : ContDiffBump (0 : E)) (σ : ℝ) (k : ℕ) :
    dyadicProfile φ σ (0 : H^{σ}(E, F)) k = 0 := by
  rw [dyadicProfile_def, dyadicBlock_zero, norm_zero, mul_zero]

@[simp]
theorem dyadicProfile_neg (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) (k : ℕ) :
    dyadicProfile φ σ (-u) k = dyadicProfile φ σ u k := by
  rw [dyadicProfile_def, dyadicBlock_neg, norm_neg, dyadicProfile_def]

theorem dyadicProfile_add_le (φ : ContDiffBump (0 : E)) (σ : ℝ) (u v : H^{σ}(E, F)) (k : ℕ) :
    dyadicProfile φ σ (u + v) k ≤ dyadicProfile φ σ u k + dyadicProfile φ σ v k := by
  rw [dyadicProfile_def, dyadicProfile_def, dyadicProfile_def, dyadicBlock_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

theorem dyadicProfile_sub_le (φ : ContDiffBump (0 : E)) (σ : ℝ) (u v : H^{σ}(E, F)) (k : ℕ) :
    dyadicProfile φ σ (u - v) k ≤ dyadicProfile φ σ u k + dyadicProfile φ σ v k := by
  rw [dyadicProfile_def, dyadicProfile_def, dyadicProfile_def, dyadicBlock_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

theorem abs_dyadicProfile_sub_le (φ : ContDiffBump (0 : E)) (σ : ℝ) (u v : H^{σ}(E, F)) (k : ℕ) :
    |dyadicProfile φ σ u k - dyadicProfile φ σ v k| ≤ dyadicProfile φ σ (u - v) k := by
  rw [dyadicProfile_def, dyadicProfile_def, dyadicProfile_def, dyadicBlock_sub, ← mul_sub,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

@[simp]
theorem dyadicProfile_smul (φ : ContDiffBump (0 : E)) (σ : ℝ) (a : ℂ) (u : H^{σ}(E, F)) (k : ℕ) :
    dyadicProfile φ σ (a • u) k = ‖a‖ * dyadicProfile φ σ u k := by
  rw [dyadicProfile_def, dyadicProfile_def, dyadicBlock_smul, norm_smul]; ring

/-- Lowering the Sobolev order from `σ` to `r ≤ σ` multiplies `dyadicProfile` by `2^{(r - σ) k}`. -/
theorem dyadicProfile_inclusion (φ : ContDiffBump (0 : E)) {r σ : ℝ} (h : r ≤ σ)
    (u : H^{σ}(E, F)) (k : ℕ) :
    dyadicProfile φ r (inclusion h u) k = (2 : ℝ) ^ ((r - σ) * k) * dyadicProfile φ σ u k := by
  rw [dyadicProfile_def, dyadicProfile_def, dyadicBlock_inclusion, ← mul_assoc,
    ← Real.rpow_add two_pos]
  congr 2; ring

theorem summable_dyadicProfile_sq (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) :
    Summable (fun k : ℕ ↦ (dyadicProfile φ σ u k) ^ 2) :=
  summable_dyadicBlock_norm_sq φ u

theorem memℓp_dyadicProfile (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) :
    Memℓp (dyadicProfile φ σ u) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <|
    (summable_dyadicProfile_sq φ σ u).congr fun k ↦ by
      rw [Real.norm_of_nonneg (dyadicProfile_nonneg φ σ u k), ENNReal.toReal_ofNat, Real.rpow_two]

theorem tsum_dyadicProfile_sq_eq (φ : ContDiffBump (0 : E)) (σ : ℝ) (u : H^{σ}(E, F)) :
    ∑' k : ℕ, (dyadicProfile φ σ u k) ^ 2 =
      ‖(TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm u‖ ^ 2 :=
  tsum_dyadicBlock_norm_sq_eq φ u

/-- A sequence `c : ℕ → ℝ` is a `δ`-admissible `H^{σ}` frequency envelope for `u ∈ H^{σ}(E, F)` if
`c` is `δ`-slowly varying, belongs to `ℓ²(ℕ)`, and dominates `dyadicProfile φ σ u` termwise. -/
def IsAdmissibleEnvelope (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (u : H^{σ}(E, F))
    (c : ℕ → ℝ) : Prop :=
  IsSlowlyVaryingEnvelope δ c ∧ Memℓp c 2 ∧ ∀ k : ℕ, dyadicProfile φ σ u k ≤ c k

/-- Definitional expansion of `BesselPotentialSpace.IsAdmissibleEnvelope`. -/
theorem isAdmissibleEnvelope_def (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (u : H^{σ}(E, F))
    (c : ℕ → ℝ) :
    IsAdmissibleEnvelope φ σ δ u c ↔
      IsSlowlyVaryingEnvelope δ c ∧ Memℓp c 2 ∧ ∀ k : ℕ, dyadicProfile φ σ u k ≤ c k :=
  Iff.rfl

@[grind =]
theorem isAdmissibleEnvelope_iff {φ : ContDiffBump (0 : E)} {σ δ : ℝ} {u : H^{σ}(E, F)}
    {c : ℕ → ℝ} :
    IsAdmissibleEnvelope φ σ δ u c ↔
      IsSlowlyVaryingEnvelope δ c ∧ Memℓp c 2 ∧ ∀ k : ℕ, dyadicProfile φ σ u k ≤ c k :=
  Iff.rfl

/-- Guard predicate asserting that `f ∈ H^{σ}(E, F)` has finite frequency-envelope norm with
respect to `c : ℕ → ℝ`, avoiding `csSup` unboundedness and division-by-zero totalized defaults. -/
def HasEnvelopeBound (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) (f : H^{σ}(E, F)) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, dyadicProfile φ σ f k ≤ M * c k

/-- Definitional expansion of `BesselPotentialSpace.HasEnvelopeBound`. -/
theorem hasEnvelopeBound_def (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) (f : H^{σ}(E, F)) :
    HasEnvelopeBound φ σ c f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, dyadicProfile φ σ f k ≤ M * c k :=
  Iff.rfl

@[grind =]
theorem hasEnvelopeBound_iff {φ : ContDiffBump (0 : E)} {σ : ℝ} {c : ℕ → ℝ} {f : H^{σ}(E, F)} :
    HasEnvelopeBound φ σ c f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, dyadicProfile φ σ f k ≤ M * c k :=
  Iff.rfl

/-- The frequency-envelope norm `‖f‖_{H_c^σ} := sup_{k ≥ 0} (2^{σ k} ‖P_k f‖_{L²} / c_k)`.
Always pair with `∀ k, 0 < c k` and `HasEnvelopeBound φ σ c f` to guard `⨆` and `/`. -/
def envelopeNorm (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) (f : H^{σ}(E, F)) : ℝ :=
  ⨆ k : ℕ, dyadicProfile φ σ f k / c k

/-- Definitional formula for `BesselPotentialSpace.envelopeNorm`. -/
theorem envelopeNorm_def (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) (f : H^{σ}(E, F)) :
    envelopeNorm φ σ c f = ⨆ k : ℕ, dyadicProfile φ σ f k / c k := by rfl

section EnvelopeAPI

variable {φ : ContDiffBump (0 : E)} {σ δ : ℝ} {c : ℕ → ℝ} {u f g : H^{σ}(E, F)}

theorem IsAdmissibleEnvelope.slowlyVarying (h : IsAdmissibleEnvelope φ σ δ u c) :
    IsSlowlyVaryingEnvelope δ c := h.1

theorem IsAdmissibleEnvelope.memℓp (h : IsAdmissibleEnvelope φ σ δ u c) : Memℓp c 2 := h.2.1

theorem IsAdmissibleEnvelope.dyadicProfile_le (h : IsAdmissibleEnvelope φ σ δ u c) (k : ℕ) :
    dyadicProfile φ σ u k ≤ c k := h.2.2 k

theorem IsAdmissibleEnvelope.pos (h : IsAdmissibleEnvelope φ σ δ u c) (k : ℕ) : 0 < c k := h.1.pos k

theorem IsAdmissibleEnvelope.summable_sq (h : IsAdmissibleEnvelope φ σ δ u c) :
    Summable (fun k : ℕ ↦ (c k) ^ 2) := summable_sq_of_memℓp_two h.2.1

/-- Under `∀ k, 0 < c k` and `HasEnvelopeBound φ σ c f`, the envelope ratios are bounded above. -/
theorem bddAbove_range_dyadicProfile_div (hc : ∀ k : ℕ, 0 < c k) (hf : HasEnvelopeBound φ σ c f) :
    BddAbove (Set.range fun k : ℕ ↦ dyadicProfile φ σ f k / c k) := by
  obtain ⟨M, -, hM⟩ := hf
  exact ⟨M, by rintro _ ⟨k, rfl⟩; exact (div_le_iff₀ (hc k)).2 (hM k)⟩

theorem envelopeNorm_nonneg (hc : ∀ k : ℕ, 0 < c k) (hf : HasEnvelopeBound φ σ c f) :
    0 ≤ envelopeNorm φ σ c f :=
  le_ciSup_of_le (bddAbove_range_dyadicProfile_div hc hf) 0
    (div_nonneg (dyadicProfile_nonneg φ σ f 0) (hc 0).le)

theorem dyadicProfile_le_envelopeNorm_mul (hc : ∀ k : ℕ, 0 < c k) (hf : HasEnvelopeBound φ σ c f)
    (k : ℕ) : dyadicProfile φ σ f k ≤ envelopeNorm φ σ c f * c k :=
  (div_le_iff₀ (hc k)).1 (le_ciSup (bddAbove_range_dyadicProfile_div hc hf) k)

theorem envelopeNorm_le_of_forall_le (hc : ∀ k : ℕ, 0 < c k) {M : ℝ}
    (hM : ∀ k : ℕ, dyadicProfile φ σ f k ≤ M * c k) : envelopeNorm φ σ c f ≤ M :=
  ciSup_le fun k ↦ (div_le_iff₀ (hc k)).2 (hM k)

/-- Guarded characterization of upper bounds on `envelopeNorm φ σ c f`. -/
theorem envelopeNorm_le_iff (hc : ∀ k : ℕ, 0 < c k) (hf : HasEnvelopeBound φ σ c f) {M : ℝ} :
    envelopeNorm φ σ c f ≤ M ↔ ∀ k : ℕ, dyadicProfile φ σ f k ≤ M * c k :=
  ⟨fun h k ↦ (dyadicProfile_le_envelopeNorm_mul hc hf k).trans
      (mul_le_mul_of_nonneg_right h (hc k).le),
    envelopeNorm_le_of_forall_le hc⟩

theorem hasEnvelopeBound_zero (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) :
    HasEnvelopeBound φ σ c (0 : H^{σ}(E, F)) :=
  ⟨0, le_rfl, fun _ ↦ by simp⟩

@[simp]
theorem envelopeNorm_zero (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) :
    envelopeNorm φ σ c (0 : H^{σ}(E, F)) = 0 := by simp [envelopeNorm_def]

theorem HasEnvelopeBound.add (hf : HasEnvelopeBound φ σ c f) (hg : HasEnvelopeBound φ σ c g) :
    HasEnvelopeBound φ σ c (f + g) := by
  obtain ⟨Mf, hMf0, hMf⟩ := hf
  obtain ⟨Mg, hMg0, hMg⟩ := hg
  refine ⟨Mf + Mg, add_nonneg hMf0 hMg0, fun k ↦ ?_⟩
  exact (dyadicProfile_add_le φ σ f g k).trans
    ((add_le_add (hMf k) (hMg k)).trans_eq (by ring))

theorem HasEnvelopeBound.neg (hf : HasEnvelopeBound φ σ c f) : HasEnvelopeBound φ σ c (-f) := by
  obtain ⟨M, hM0, hM⟩ := hf; exact ⟨M, hM0, fun k ↦ by simpa using hM k⟩

theorem HasEnvelopeBound.sub (hf : HasEnvelopeBound φ σ c f) (hg : HasEnvelopeBound φ σ c g) :
    HasEnvelopeBound φ σ c (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasEnvelopeBound.smul (a : ℂ) (hf : HasEnvelopeBound φ σ c f) :
    HasEnvelopeBound φ σ c (a • f) := by
  obtain ⟨M, hM0, hM⟩ := hf
  refine ⟨‖a‖ * M, mul_nonneg (norm_nonneg a) hM0, fun k ↦ ?_⟩
  rw [dyadicProfile_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg a)

theorem envelopeNorm_add_le (hc : ∀ k : ℕ, 0 < c k) (hf : HasEnvelopeBound φ σ c f)
    (hg : HasEnvelopeBound φ σ c g) :
    envelopeNorm φ σ c (f + g) ≤ envelopeNorm φ σ c f + envelopeNorm φ σ c g :=
  envelopeNorm_le_of_forall_le hc fun k ↦ (dyadicProfile_add_le φ σ f g k).trans
    ((add_le_add (dyadicProfile_le_envelopeNorm_mul hc hf k)
      (dyadicProfile_le_envelopeNorm_mul hc hg k)).trans_eq (by ring))

@[simp]
theorem envelopeNorm_neg (φ : ContDiffBump (0 : E)) (σ : ℝ) (c : ℕ → ℝ) (f : H^{σ}(E, F)) :
    envelopeNorm φ σ c (-f) = envelopeNorm φ σ c f := by simp [envelopeNorm_def]

theorem envelopeNorm_smul (hc : ∀ k : ℕ, 0 < c k) (hf : HasEnvelopeBound φ σ c f) (a : ℂ) :
    envelopeNorm φ σ c (a • f) = ‖a‖ * envelopeNorm φ σ c f := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine le_antisymm ?_ ?_
  · refine envelopeNorm_le_of_forall_le hc fun k ↦ ?_
    rw [dyadicProfile_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (dyadicProfile_le_envelopeNorm_mul hc hf k) ha_pos.le
  · refine (le_inv_mul_iff₀ ha_pos).1 (envelopeNorm_le_of_forall_le hc fun k ↦ ?_)
    have hk := dyadicProfile_le_envelopeNorm_mul hc (hf.smul a) k
    rw [dyadicProfile_smul] at hk
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' ha_pos]
    exact hk

theorem IsAdmissibleEnvelope.hasEnvelopeBound (h : IsAdmissibleEnvelope φ σ δ u c) :
    HasEnvelopeBound φ σ c u :=
  ⟨1, zero_le_one, fun k ↦ by simpa using h.dyadicProfile_le k⟩

theorem IsAdmissibleEnvelope.envelopeNorm_le_one (h : IsAdmissibleEnvelope φ σ δ u c) :
    envelopeNorm φ σ c u ≤ 1 :=
  envelopeNorm_le_of_forall_le h.pos fun k ↦ by simpa using h.dyadicProfile_le k

/-- **Dyadic `ℓ²` recovery from an envelope bound.** -/
theorem tsum_dyadicProfile_sq_le_of_hasEnvelopeBound (hc : ∀ k : ℕ, 0 < c k) (hc2 : Memℓp c 2)
    (hf : HasEnvelopeBound φ σ c f) :
    ∑' k : ℕ, (dyadicProfile φ σ f k) ^ 2 ≤
      (envelopeNorm φ σ c f) ^ 2 * ∑' k : ℕ, (c k) ^ 2 := by
  rw [← tsum_mul_left]
  refine (summable_dyadicProfile_sq φ σ f).tsum_le_tsum (fun k ↦ ?_)
    ((summable_sq_of_memℓp_two hc2).mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (dyadicProfile_nonneg φ σ f k)
    (dyadicProfile_le_envelopeNorm_mul hc hf k) 2

end EnvelopeAPI

/-- **Higher-Sobolev automatic envelope boundedness.** If `c` is `δ`-slowly varying and
`f ∈ H^{σ + δ}(E, F)`, then `f` (viewed in `H^{σ}(E, F)`) satisfies `HasEnvelopeBound φ σ c`. -/
theorem hasEnvelopeBound_inclusion_of_isSlowlyVaryingEnvelope (φ : ContDiffBump (0 : E))
    {σ δ : ℝ} {c : ℕ → ℝ} (hc : IsSlowlyVaryingEnvelope δ c) (f : H^{σ + δ}(E, F)) :
    HasEnvelopeBound φ σ c (inclusion (by linarith [hc.delta_pos] : σ ≤ σ + δ) f) := by
  let fB := (TauCeti.BesovSpace.equivBesselPotentialSpace F φ (σ + δ)).symm f
  refine ⟨‖fB‖ / c 0, div_nonneg (norm_nonneg _) (hc.pos 0).le, fun k ↦ ?_⟩
  rw [dyadicProfile_inclusion φ (by linarith [hc.delta_pos] : σ ≤ σ + δ) f k,
    show σ - (σ + δ) = -δ by ring, neg_mul]
  have hblk : dyadicProfile φ (σ + δ) f k ≤ ‖fB‖ :=
    TauCeti.BesovSpace.rpow_mul_norm_block_le fB k
  have hlow : (2 : ℝ) ^ (-(δ * k)) ≤ c k / c 0 :=
    (le_div_iff₀ (hc.pos 0)).2 (by linarith [hc.lower_bound_zero k])
  exact (mul_le_mul hlow hblk (dyadicProfile_nonneg _ _ _ _)
    (div_nonneg (hc.nonneg k) (hc.pos 0).le)).trans_eq (by ring)

/-- **Low-pass automatic envelope boundedness.** For any `δ`-slowly varying sequence `c`, every
low-pass truncation `lowPassCLM φ s σ N u` satisfies `HasEnvelopeBound φ σ c`. -/
theorem hasEnvelopeBound_lowPassCLM (φ : ContDiffBump (0 : E)) {s σ δ : ℝ} {c : ℕ → ℝ}
    (hc : IsSlowlyVaryingEnvelope δ c) (N : ℕ) (u : H^{s}(E, F)) :
    HasEnvelopeBound φ σ c (lowPassCLM φ s σ N u) := by
  rw [← inclusion_lowPassCLM φ (by linarith [hc.delta_pos] : σ ≤ σ + δ) N u]
  exact hasEnvelopeBound_inclusion_of_isSlowlyVaryingEnvelope φ hc _

/-- **Uniform envelope-norm stability of `lowPassCLM`.** There exists `C ≥ 0` (depending only on
`E`, `F`, and `φ`) such that `lowPassCLM φ σ σ N` preserves `HasEnvelopeBound φ σ c` with
`envelopeNorm φ σ c (lowPassCLM φ σ σ N f) ≤ C * envelopeNorm φ σ c f`. -/
theorem exists_envelopeNorm_lowPassCLM_le_mul (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ} {c : ℕ → ℝ} {f : H^{σ}(E, F)},
      (∀ k : ℕ, 0 < c k) → HasEnvelopeBound φ σ c f → ∀ N : ℕ,
        HasEnvelopeBound φ σ c (lowPassCLM φ σ σ N f) ∧
          envelopeNorm φ σ c (lowPassCLM φ σ σ N f) ≤ C * envelopeNorm φ σ c f := by
  obtain ⟨C, hC, hblk⟩ := exists_norm_dyadicBlock_lowPassCLM_le (E := E) (F := F) φ
  refine ⟨C, hC, fun {σ c f} hc hf N ↦ ?_⟩
  have hpt : ∀ k : ℕ,
      dyadicProfile φ σ (lowPassCLM φ σ σ N f) k ≤ (C * envelopeNorm φ σ c f) * c k := fun k ↦ by
    rw [dyadicProfile_def]
    calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (lowPassCLM φ σ σ N f)‖
        ≤ C * dyadicProfile φ σ f k :=
          (mul_le_mul_of_nonneg_left (hblk N k f) (by positivity)).trans_eq
            (by rw [dyadicProfile_def]; ring)
      _ ≤ (C * envelopeNorm φ σ c f) * c k :=
          (mul_le_mul_of_nonneg_left (dyadicProfile_le_envelopeNorm_mul hc hf k) hC).trans_eq
            (by ring)
  exact ⟨⟨C * envelopeNorm φ σ c f, mul_nonneg hC (envelopeNorm_nonneg hc hf), hpt⟩,
    envelopeNorm_le_of_forall_le hc hpt⟩

/-- **Uniform envelope bound for `lowPassCLM` on admissible envelopes.** -/
theorem exists_envelopeNorm_lowPassCLM_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ δ : ℝ} {u : H^{σ}(E, F)} {c : ℕ → ℝ},
      IsAdmissibleEnvelope φ σ δ u c → ∀ N : ℕ,
        envelopeNorm φ σ c (lowPassCLM φ σ σ N u) ≤ C := by
  obtain ⟨C, hC, hmul⟩ := exists_envelopeNorm_lowPassCLM_le_mul (E := E) (F := F) φ
  exact ⟨C, hC, fun hu N ↦ (hmul hu.pos hu.hasEnvelopeBound N).2.trans
    (mul_le_of_le_one_right hC hu.envelopeNorm_le_one)⟩

/-- **Sobolev norm recovery from an envelope bound.** There exists `C > 0` (depending only on `E`,
`F`, `φ`, and `σ`) such that `‖f‖ ≤ C ‖f‖_{H_c^σ} ‖c‖_{ℓ²}` whenever `HasEnvelopeBound φ σ c f`. -/
theorem exists_norm_le_envelopeNorm_mul (φ : ContDiffBump (0 : E)) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℕ → ℝ}, (∀ k : ℕ, 0 < c k) → ∀ (hc2 : Memℓp c 2)
      {f : H^{σ}(E, F)}, HasEnvelopeBound φ σ c f →
        ‖f‖ ≤ C * envelopeNorm φ σ c f * ‖(⟨c, hc2⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ := by
  obtain ⟨C₁, _, hC₁, _, hEq⟩ := exists_norm_sq_equiv_tsum_dyadicBlock (E := E) (F := F) φ σ
  refine ⟨Real.sqrt C₁⁻¹, Real.sqrt_pos.2 (inv_pos.2 hC₁), fun {c} hc hc2 {f} hf ↦ ?_⟩
  have hsq : ‖f‖ ^ 2 ≤ (Real.sqrt C₁⁻¹ * envelopeNorm φ σ c f *
      ‖(⟨c, hc2⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.2 hC₁.le), lp_two_norm_sq_eq hc2, mul_assoc]
    exact (le_inv_mul_iff₀ hC₁).2 ((hEq f).1.trans
      (tsum_dyadicProfile_sq_le_of_hasEnvelopeBound hc hc2 hf))
  exact (pow_le_pow_iff_left₀ (norm_nonneg f)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (envelopeNorm_nonneg hc hf)) (norm_nonneg _))
    two_ne_zero).1 hsq

/-- **High-pass Sobolev tail bound from an envelope bound.** There exist `L : ℕ` and `C ≥ 0`
(depending only on `E`, `F`, `φ`, and `σ`) such that
`‖highPassCLM φ σ (K + L) f‖² ≤ C ‖f‖_{H_c^σ}² ∑_{k > K} c_k²`. -/
theorem exists_norm_highPassCLM_sq_le_of_hasEnvelopeBound (φ : ContDiffBump (0 : E)) (σ : ℝ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, (∀ k : ℕ, 0 < c k) → Memℓp c 2 →
      ∀ {f : H^{σ}(E, F)}, HasEnvelopeBound φ σ c f → ∀ K : ℕ,
        ‖highPassCLM φ σ (K + L) f‖ ^ 2 ≤
          C * (envelopeNorm φ σ c f) ^ 2 * ∑' k : ℕ, if K < k then (c k) ^ 2 else 0 := by
  obtain ⟨L, C, hC, htail⟩ := exists_norm_highPassCLM_sq_le (E := E) (F := F) φ σ
  refine ⟨L, C, hC, fun {c} hc hc2 {f} hf K ↦ ?_⟩
  have hsum_f := summable_tail_of_nonneg (fun _ ↦ sq_nonneg _) (summable_dyadicBlock_norm_sq φ f) K
  have hsum_c := summable_tail_of_nonneg (fun _ ↦ sq_nonneg _) (summable_sq_of_memℓp_two hc2) K
  have htsum_le :
      ∑' k : ℕ, (if K < k then ((2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k f‖) ^ 2 else 0) ≤
        (envelopeNorm φ σ c f) ^ 2 * ∑' k : ℕ, if K < k then (c k) ^ 2 else 0 := by
    rw [← tsum_mul_left]
    refine hsum_f.tsum_le_tsum (fun k ↦ ?_) (hsum_c.mul_left _)
    split_ifs
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (dyadicProfile_nonneg φ σ f k)
        (dyadicProfile_le_envelopeNorm_mul hc hf k) 2
    · simp
  exact (htail K f).trans ((mul_le_mul_of_nonneg_left htsum_le hC).trans_eq (by ring))

end EnvelopeNorm

/-! ### 3. Canonical Frequency Envelope and Uniform High-Frequency Tail Vanishing -/

section CanonicalEnvelope

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The canonical `δ`-admissible `H^{σ}` frequency envelope of `f ∈ H^{σ}(E, F)`:
`c_k(f; σ) := √(2^{-2 δ k} ‖f‖² + ∑_{m ≥ 0} 2^{-2 δ |k - m|} (a_m^{(σ)}(f))²)`. -/
def canonicalEnvelope (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (f : H^{σ}(E, F)) (k : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (-2 * δ * k) * ‖f‖ ^ 2 +
    ∑' m : ℕ, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (dyadicProfile φ σ f m) ^ 2)

/-- Definitional formula for `BesselPotentialSpace.canonicalEnvelope`. -/
theorem canonicalEnvelope_def (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (f : H^{σ}(E, F)) (k : ℕ) :
    canonicalEnvelope φ σ δ f k =
      Real.sqrt ((2 : ℝ) ^ (-2 * δ * k) * ‖f‖ ^ 2 +
        ∑' m : ℕ, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (dyadicProfile φ σ f m) ^ 2) := by
  rfl

/-- Unconditionally strictly positive perturbation of `canonicalEnvelope`, satisfying
`IsAdmissibleEnvelope φ σ δ f` for all `f ∈ H^{σ}(E, F)` (including `f = 0`) when `0 < δ, ε`. -/
def canonicalPosEnvelope (φ : ContDiffBump (0 : E)) (σ δ ε : ℝ) (f : H^{σ}(E, F)) (k : ℕ) : ℝ :=
  Real.sqrt ((canonicalEnvelope φ σ δ f k) ^ 2 + ε ^ 2 * (2 : ℝ) ^ (-2 * δ * k))

/-- Definitional formula for `BesselPotentialSpace.canonicalPosEnvelope`. -/
theorem canonicalPosEnvelope_def (φ : ContDiffBump (0 : E)) (σ δ ε : ℝ) (f : H^{σ}(E, F))
    (k : ℕ) :
    canonicalPosEnvelope φ σ δ ε f k =
      Real.sqrt ((canonicalEnvelope φ σ δ f k) ^ 2 + ε ^ 2 * (2 : ℝ) ^ (-2 * δ * k)) := by rfl

/-- Summability of the inner convolution series defining `canonicalEnvelope φ σ δ f k`. -/
theorem summable_rpow_abs_sub_mul_dyadicProfile_sq (φ : ContDiffBump (0 : E)) {σ δ : ℝ}
    (hδ : 0 ≤ δ) (f : H^{σ}(E, F)) (k : ℕ) :
    Summable (fun m : ℕ ↦
      (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (dyadicProfile φ σ f m) ^ 2) :=
  (summable_dyadicProfile_sq φ σ f).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
    mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (by nlinarith [abs_nonneg ((k : ℝ) - (m : ℝ))]))

theorem canonicalEnvelope_sq (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (f : H^{σ}(E, F)) (k : ℕ) :
    (canonicalEnvelope φ σ δ f k) ^ 2 =
      (2 : ℝ) ^ (-2 * δ * k) * ‖f‖ ^ 2 +
        ∑' m : ℕ, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (dyadicProfile φ σ f m) ^ 2 :=
  Real.sq_sqrt (add_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))

theorem canonicalEnvelope_nonneg (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (f : H^{σ}(E, F)) (k : ℕ) :
    0 ≤ canonicalEnvelope φ σ δ f k := Real.sqrt_nonneg _

@[simp]
theorem canonicalEnvelope_zero (φ : ContDiffBump (0 : E)) (σ δ : ℝ) (k : ℕ) :
    canonicalEnvelope φ σ δ (0 : H^{σ}(E, F)) k = 0 := by simp [canonicalEnvelope_def]

theorem canonicalEnvelope_pos (φ : ContDiffBump (0 : E)) (σ δ : ℝ) {f : H^{σ}(E, F)}
    (hf : f ≠ 0) (k : ℕ) : 0 < canonicalEnvelope φ σ δ f k :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (sq_pos_of_pos (norm_pos_iff.2 hf)))
    (tsum_nonneg fun _ ↦ by positivity))

/-- **Dominance of `canonicalEnvelope`.** For `0 < δ`, `a_k^{(σ)}(f) ≤ c_k(f; σ)`. -/
theorem dyadicProfile_le_canonicalEnvelope (φ : ContDiffBump (0 : E)) {σ δ : ℝ} (hδ : 0 < δ)
    (f : H^{σ}(E, F)) (k : ℕ) : dyadicProfile φ σ f k ≤ canonicalEnvelope φ σ δ f k :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le (by positivity) <| by
    simpa using (summable_rpow_abs_sub_mul_dyadicProfile_sq φ hδ.le f k).le_tsum k
      (fun _ _ ↦ by positivity))

/-- **Slow variation of `canonicalEnvelope`.** For `0 < δ`,
`c_j(f; σ) ≤ 2^{δ |j - k|} c_k(f; σ)` for all `j, k ∈ ℕ`. -/
theorem canonicalEnvelope_le_rpow_mul (φ : ContDiffBump (0 : E)) {σ δ : ℝ} (hδ : 0 < δ)
    (f : H^{σ}(E, F)) (j k : ℕ) :
    canonicalEnvelope φ σ δ f j ≤
      (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * canonicalEnvelope φ σ δ f k := by
  refine (pow_le_pow_iff_left₀ (canonicalEnvelope_nonneg φ σ δ f j)
    (mul_nonneg (by positivity) (canonicalEnvelope_nonneg φ σ δ f k)) two_ne_zero).1 ?_
  rw [mul_pow, canonicalEnvelope_sq, canonicalEnvelope_sq, mul_add, rpow_sq_eq_two_mul,
    show 2 * (δ * |(j : ℝ) - (k : ℝ)|) = 2 * δ * |(j : ℝ) - (k : ℝ)| by ring]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_neg_two_le_rpow_abs_sub_mul hδ.le j k) (sq_nonneg _)
  · rw [← tsum_mul_left]
    refine (summable_rpow_abs_sub_mul_dyadicProfile_sq φ hδ.le f j).tsum_le_tsum (fun m ↦ ?_)
      ((summable_rpow_abs_sub_mul_dyadicProfile_sq φ hδ.le f k).mul_left _)
    rw [← mul_assoc, ← Real.rpow_add two_pos]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (sq_nonneg _)
    have htri : |(k : ℝ) - (m : ℝ)| ≤ |(j : ℝ) - (k : ℝ)| + |(j : ℝ) - (m : ℝ)| := by
      have h := abs_sub_le (k : ℝ) (j : ℝ) (m : ℝ); rwa [abs_sub_comm (k : ℝ) (j : ℝ)] at h
    nlinarith

private theorem finset_sum_rpow_abs_sub_le {δ : ℝ} (hδ : 0 < δ) (A : Finset ℕ) (m : ℕ) :
    ∑ k ∈ A, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) ≤ 2 * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ := by
  let r : ℝ := (2 : ℝ) ^ (-2 * δ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable (fun d : ℕ ↦ r ^ d) := summable_geometric_of_lt_one hr0 hr1
  have hle_inv : ∀ (S : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f S →
      (∀ k ∈ S, |(k : ℝ) - (m : ℝ)| = (f k : ℝ)) →
      ∑ k ∈ S, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) ≤ (1 - r)⁻¹ := fun S f hinj hval ↦ by
    have hsum_eq : ∑ k ∈ S, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) = ∑ d ∈ S.image f, r ^ d := by
      rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hinj hk₁ hk₂ heq)]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hval k hk, rpow_neg_two_mul_eq_pow]
    rw [hsum_eq, ← tsum_geometric_of_lt_one hr0 hr1]
    exact hgeom.sum_le_tsum _ fun d _ ↦ pow_nonneg hr0 d
  rw [← Finset.sum_filter_add_sum_filter_not A (· ≤ m)]
  have hL := hle_inv (A.filter (· ≤ m)) (fun k ↦ m - k)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Finset.mem_filter.1 hk₁).2; have h2 := (Finset.mem_filter.1 hk₂).2
      dsimp only at heq; omega)
    (fun k hk ↦ by
      have hkm : k ≤ m := (Finset.mem_filter.1 hk).2
      rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hkm)), neg_sub, ← Nat.cast_sub hkm])
  have hR := hle_inv (A.filter (fun k ↦ ¬ k ≤ m)) (fun k ↦ k - m)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Finset.mem_filter.1 hk₁).2; have h2 := (Finset.mem_filter.1 hk₂).2
      dsimp only at heq; omega)
    (fun k hk ↦ by
      have hmk : m ≤ k := le_of_not_ge (Finset.mem_filter.1 hk).2
      rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hmk)), ← Nat.cast_sub hmk])
  linarith

private theorem summable_and_tsum_conv_sq_le {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : Summable (fun m : ℕ ↦ (a m) ^ 2)) :
    Summable (fun k : ℕ ↦ ∑' m : ℕ, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (a m) ^ 2) ∧
      (∑' k : ℕ, ∑' m : ℕ, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (a m) ^ 2) ≤
        2 * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ * ∑' m : ℕ, (a m) ^ 2 := by
  let K : ℝ := 2 * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹
  have hinner : ∀ k : ℕ,
      Summable (fun m : ℕ ↦ (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (a m) ^ 2) := fun k ↦
    ha.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
      mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (by nlinarith [abs_nonneg ((k : ℝ) - (m : ℝ))]))
  have hfin : ∀ A : Finset ℕ,
      ∑ k ∈ A, (∑' m : ℕ, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (a m) ^ 2) ≤
        K * ∑' m : ℕ, (a m) ^ 2 := fun A ↦ by
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hinner k)]
    simp_rw [← Finset.sum_mul A]
    rw [← tsum_mul_left]
    have hpt : ∀ m : ℕ,
        (∑ k ∈ A, (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|)) * (a m) ^ 2 ≤ K * (a m) ^ 2 :=
      fun m ↦ mul_le_mul_of_nonneg_right (finset_sum_rpow_abs_sub_le hδ A m) (sq_nonneg _)
    exact ((ha.mul_left K).of_nonneg_of_le (fun _ ↦ by positivity) hpt).tsum_le_tsum hpt
      (ha.mul_left K)
  have hsum := summable_of_sum_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- For `0 < δ`, the squared canonical envelope is summable over `ℕ`. -/
theorem summable_canonicalEnvelope_sq (φ : ContDiffBump (0 : E)) {σ δ : ℝ} (hδ : 0 < δ)
    (f : H^{σ}(E, F)) : Summable (fun k : ℕ ↦ (canonicalEnvelope φ σ δ f k) ^ 2) :=
  (((summable_rpow_neg_two_mul hδ).mul_right (‖f‖ ^ 2)).add
    (summable_and_tsum_conv_sq_le hδ (summable_dyadicProfile_sq φ σ f)).1).congr
    fun k ↦ (canonicalEnvelope_sq φ σ δ f k).symm

/-- For `0 < δ`, the canonical frequency envelope belongs to `ℓ²(ℕ)`. -/
theorem memℓp_canonicalEnvelope (φ : ContDiffBump (0 : E)) {σ δ : ℝ} (hδ : 0 < δ)
    (f : H^{σ}(E, F)) : Memℓp (canonicalEnvelope φ σ δ f) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <|
    (summable_canonicalEnvelope_sq φ hδ f).congr fun k ↦ by
      rw [Real.norm_of_nonneg (canonicalEnvelope_nonneg φ σ δ f k), ENNReal.toReal_ofNat,
        Real.rpow_two]

/-- **Two-sided `ℓ²` equivalence of `canonicalEnvelope`.** For `0 < δ`, there exist `C₁, C₂ > 0`
(depending only on `E`, `F`, `φ`, `σ`, and `δ`) such that
`C₁ ‖f‖² ≤ ∑_{k ≥ 0} c_k(f; σ)² ≤ C₂ ‖f‖²` for every `f ∈ H^{σ}(E, F)`. -/
theorem exists_tsum_canonicalEnvelope_sq_equiv (φ : ContDiffBump (0 : E)) (σ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ f : H^{σ}(E, F),
      C₁ * ‖f‖ ^ 2 ≤ ∑' k : ℕ, (canonicalEnvelope φ σ δ f k) ^ 2 ∧
        ∑' k : ℕ, (canonicalEnvelope φ σ δ f k) ^ 2 ≤ C₂ * ‖f‖ ^ 2 := by
  obtain ⟨_, C₀, _, hC₀, hEq⟩ := exists_norm_sq_equiv_tsum_dyadicBlock (E := E) (F := F) φ σ
  let r : ℝ := (2 : ℝ) ^ (-2 * δ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  let C₂ : ℝ := (1 - r)⁻¹ + 2 * (1 - r)⁻¹ * C₀
  refine ⟨1, C₂, zero_lt_one, by positivity, fun f ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul]
    have h0 : ‖f‖ ^ 2 ≤ (canonicalEnvelope φ σ δ f 0) ^ 2 := by
      rw [canonicalEnvelope_sq]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
      exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by positivity)
    exact h0.trans ((summable_canonicalEnvelope_sq φ hδ f).le_tsum 0 (fun _ _ ↦ sq_nonneg _))
  · have h1sum := (summable_rpow_neg_two_mul hδ).mul_right (‖f‖ ^ 2)
    have h1val : (∑' k : ℕ, (2 : ℝ) ^ (-2 * δ * (k : ℝ)) * ‖f‖ ^ 2) = (1 - r)⁻¹ * ‖f‖ ^ 2 := by
      simp_rw [rpow_neg_two_mul_eq_pow]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
    obtain ⟨h2sum, h2le⟩ := summable_and_tsum_conv_sq_le hδ (summable_dyadicProfile_sq φ σ f)
    have hsplit : (∑' k : ℕ, (canonicalEnvelope φ σ δ f k) ^ 2) =
        (∑' k : ℕ, (2 : ℝ) ^ (-2 * δ * (k : ℝ)) * ‖f‖ ^ 2) +
          ∑' k : ℕ, ∑' m : ℕ,
            (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (dyadicProfile φ σ f m) ^ 2 := by
      rw [← h1sum.tsum_add h2sum]; exact tsum_congr fun k ↦ canonicalEnvelope_sq φ σ δ f k
    rw [hsplit, h1val]
    have h2le' := h2le.trans (mul_le_mul_of_nonneg_left (hEq f).2 (by positivity))
    calc (1 - r)⁻¹ * ‖f‖ ^ 2 + _ ≤ (1 - r)⁻¹ * ‖f‖ ^ 2 + 2 * (1 - r)⁻¹ * (C₀ * ‖f‖ ^ 2) :=
          add_le_add_right h2le' _
      _ = C₂ * ‖f‖ ^ 2 := by simp only [C₂]; ring

/-- For every nonzero `f ∈ H^{σ}(E, F)` and `0 < δ`, `canonicalEnvelope φ σ δ f` is admissible. -/
theorem isAdmissibleEnvelope_canonicalEnvelope (φ : ContDiffBump (0 : E)) {σ δ : ℝ} (hδ : 0 < δ)
    {f : H^{σ}(E, F)} (hf : f ≠ 0) :
    IsAdmissibleEnvelope φ σ δ f (canonicalEnvelope φ σ δ f) :=
  ⟨⟨hδ, fun k ↦ canonicalEnvelope_pos φ σ δ hf k, canonicalEnvelope_le_rpow_mul φ hδ f⟩,
    memℓp_canonicalEnvelope φ hδ f, dyadicProfile_le_canonicalEnvelope φ hδ f⟩

theorem canonicalPosEnvelope_sq (φ : ContDiffBump (0 : E)) (σ δ ε : ℝ) (f : H^{σ}(E, F)) (k : ℕ) :
    (canonicalPosEnvelope φ σ δ ε f k) ^ 2 =
      (canonicalEnvelope φ σ δ f k) ^ 2 + ε ^ 2 * (2 : ℝ) ^ (-2 * δ * k) :=
  Real.sq_sqrt (by positivity)

theorem canonicalPosEnvelope_pos (φ : ContDiffBump (0 : E)) (σ δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (f : H^{σ}(E, F)) (k : ℕ) : 0 < canonicalPosEnvelope φ σ δ ε f k :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (sq_pos_of_pos hε) (by positivity)))

theorem canonicalEnvelope_le_canonicalPosEnvelope (φ : ContDiffBump (0 : E)) (σ δ ε : ℝ)
    (f : H^{σ}(E, F)) (k : ℕ) :
    canonicalEnvelope φ σ δ f k ≤ canonicalPosEnvelope φ σ δ ε f k :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

/-- For every `f ∈ H^{σ}(E, F)` (including `f = 0`), `0 < δ`, and `0 < ε`,
`canonicalPosEnvelope φ σ δ ε f` is a `δ`-admissible `H^{σ}` frequency envelope for `f`. -/
theorem isAdmissibleEnvelope_canonicalPosEnvelope (φ : ContDiffBump (0 : E)) {σ δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (f : H^{σ}(E, F)) :
    IsAdmissibleEnvelope φ σ δ f (canonicalPosEnvelope φ σ δ ε f) := by
  refine ⟨⟨hδ, fun k ↦ canonicalPosEnvelope_pos φ σ δ hε f k, fun j k ↦ ?_⟩, ?_, fun k ↦
    (dyadicProfile_le_canonicalEnvelope φ hδ f k).trans
      (canonicalEnvelope_le_canonicalPosEnvelope φ σ δ ε f k)⟩
  · refine (pow_le_pow_iff_left₀ (canonicalPosEnvelope_pos φ σ δ hε f j).le
      (mul_nonneg (by positivity) (canonicalPosEnvelope_pos φ σ δ hε f k).le) two_ne_zero).1 ?_
    rw [mul_pow, canonicalPosEnvelope_sq, canonicalPosEnvelope_sq, mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (canonicalEnvelope_nonneg _ _ _ _ _)
        (canonicalEnvelope_le_rpow_mul φ hδ f j k) 2
    · rw [rpow_sq_eq_two_mul,
        show 2 * (δ * |(j : ℝ) - (k : ℝ)|) = 2 * δ * |(j : ℝ) - (k : ℝ)| by ring, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (rpow_neg_two_le_rpow_abs_sub_mul hδ.le j k) (sq_nonneg _)
  · refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 ?_
    refine ((summable_canonicalEnvelope_sq φ hδ f).add
      ((summable_rpow_neg_two_mul hδ).mul_left (ε ^ 2))).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (canonicalPosEnvelope_pos φ σ δ hε f k).le, ENNReal.toReal_ofNat,
      Real.rpow_two, canonicalPosEnvelope_sq]

/-- Pointwise reverse-triangle Lipschitz bound:
`|c_k(f; σ) - c_k(g; σ)| ≤ c_k(f - g; σ)` for all `f, g ∈ H^{σ}(E, F)`, `0 < δ`, and `k ∈ ℕ`. -/
theorem abs_canonicalEnvelope_sub_le (φ : ContDiffBump (0 : E)) {σ δ : ℝ} (hδ : 0 < δ)
    (f g : H^{σ}(E, F)) (k : ℕ) :
    |canonicalEnvelope φ σ δ f k - canonicalEnvelope φ σ δ g k| ≤
      canonicalEnvelope φ σ δ (f - g) k := by
  let vec : H^{σ}(E, F) → ℕ → ℝ := fun h n ↦
    match n with
    | 0 => (2 : ℝ) ^ (-δ * k) * ‖h‖
    | m + 1 => (2 : ℝ) ^ (-δ * |(k : ℝ) - (m : ℝ)|) * dyadicProfile φ σ h m
  have hvec_sq : ∀ (h : H^{σ}(E, F)) (m : ℕ),
      (vec h (m + 1)) ^ 2 =
        (2 : ℝ) ^ (-2 * δ * |(k : ℝ) - (m : ℝ)|) * (dyadicProfile φ σ h m) ^ 2 := fun h m ↦ by
    dsimp only [vec]; rw [mul_pow, rpow_sq_eq_two_mul]; congr 2; ring
  have hvec_zero_sq : ∀ h : H^{σ}(E, F), (vec h 0) ^ 2 = (2 : ℝ) ^ (-2 * δ * k) * ‖h‖ ^ 2 :=
    fun h ↦ by dsimp only [vec]; rw [mul_pow, rpow_sq_eq_two_mul]; congr 2; ring
  have hvec_nonneg : ∀ (h : H^{σ}(E, F)) (n : ℕ), 0 ≤ vec h n := fun h n ↦ by
    cases n with
    | zero => dsimp only [vec]; positivity
    | succ m => exact mul_nonneg (by positivity) (dyadicProfile_nonneg φ σ h m)
  have hvec_mem : ∀ h : H^{σ}(E, F), Memℓp (vec h) 2 := fun h ↦ by
    refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 ?_
    rw [← summable_nat_add_iff 1]
    exact (summable_rpow_abs_sub_mul_dyadicProfile_sq φ hδ.le h k).congr fun m ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (hvec_nonneg h (m + 1)),
        hvec_sq h m]
  let V : H^{σ}(E, F) → lp (fun _ : ℕ ↦ ℝ) 2 := fun h ↦ ⟨vec h, hvec_mem h⟩
  have hV_norm : ∀ h : H^{σ}(E, F), ‖V h‖ = canonicalEnvelope φ σ δ h k := fun h ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (canonicalEnvelope_nonneg φ σ δ h k)).1 ?_
    rw [lp_two_norm_sq_eq (hvec_mem h), (summable_sq_of_memℓp_two (hvec_mem h)).tsum_eq_zero_add,
      hvec_zero_sq h, canonicalEnvelope_sq]
    congr 1; exact tsum_congr fun m ↦ hvec_sq h m
  rw [← hV_norm f, ← hV_norm g, ← hV_norm (f - g)]
  refine (abs_norm_sub_norm_le (V f) (V g)).trans (lp.norm_mono (by norm_num) fun n ↦ ?_)
  rw [lp.coeFn_sub, Pi.sub_apply]
  change |vec f n - vec g n| ≤ |vec (f - g) n|
  rw [abs_of_nonneg (hvec_nonneg (f - g) n)]
  cases n with
  | zero =>
      dsimp only [vec]; rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le f g) (by positivity)
  | succ m =>
      dsimp only [vec]; rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_dyadicProfile_sub_le φ σ f g m) (by positivity)

/-- **Global `ℓ²`-Lipschitz continuity of `canonicalEnvelope`.** For `0 < δ`, there exists `C > 0`
(depending only on `E`, `F`, `φ`, `σ`, and `δ`) such that
`∑_{k ≥ 0} |c_k(f; σ) - c_k(g; σ)|² ≤ C ‖f - g‖²` for all `f, g ∈ H^{σ}(E, F)`. -/
theorem exists_tsum_canonicalEnvelope_sub_sq_le (φ : ContDiffBump (0 : E)) (σ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : H^{σ}(E, F),
      ∑' k : ℕ, |canonicalEnvelope φ σ δ f k - canonicalEnvelope φ σ δ g k| ^ 2 ≤
        C * ‖f - g‖ ^ 2 := by
  obtain ⟨_, C, _, hC, hEq⟩ := exists_tsum_canonicalEnvelope_sq_equiv (E := E) (F := F) φ σ hδ
  refine ⟨C, hC, fun f g ↦ ?_⟩
  have hterm : ∀ k : ℕ,
      |canonicalEnvelope φ σ δ f k - canonicalEnvelope φ σ δ g k| ^ 2 ≤
        (canonicalEnvelope φ σ δ (f - g) k) ^ 2 := fun k ↦
    pow_le_pow_left₀ (abs_nonneg _) (abs_canonicalEnvelope_sub_le φ hδ f g k) 2
  have hsum_lhs := (summable_canonicalEnvelope_sq φ hδ (f - g)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) hterm
  exact (hsum_lhs.tsum_le_tsum hterm (summable_canonicalEnvelope_sq φ hδ (f - g))).trans
    (hEq (f - g)).2

private theorem exists_tsum_tail_lt {a : ℕ → ℝ} (ha0 : ∀ k : ℕ, 0 ≤ a k) (ha : Summable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∑' k : ℕ, if K < k then a k else 0) < ε := by
  have htail_eq : ∀ K : ℕ,
      (∑' k : ℕ, if K < k then a k else 0) = (∑' k : ℕ, a k) - ∑ k ∈ Finset.range (K + 1), a k :=
    fun K ↦ by
      have h1 := summable_tail_of_nonneg ha0 ha K
      have h2 : Summable (fun k : ℕ ↦ if k < K + 1 then a k else 0) :=
        ha.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact ha0 k; exact le_rfl])
          (fun k ↦ by split_ifs <;> [exact le_rfl; exact ha0 k])
      have hsplit : (∑' k : ℕ, if K < k then a k else 0) +
          (∑' k : ℕ, if k < K + 1 then a k else 0) = ∑' k : ℕ, a k := by
        rw [← h1.tsum_add h2]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : K < k <;> simp [hk, show (k < K + 1) ↔ ¬ K < k by omega]
      have hfin : (∑' k : ℕ, if k < K + 1 then a k else 0) = ∑ k ∈ Finset.range (K + 1), a k := by
        rw [tsum_eq_sum (s := Finset.range (K + 1))]
        · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]
        · intro k hk; simp [Finset.mem_range.not.1 hk]
      linarith
  have htend : Tendsto (fun K : ℕ ↦ (∑' k : ℕ, a k) - ∑ k ∈ Finset.range (K + 1), a k)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_const_nhds (x := ∑' k : ℕ, a k).sub
      (ha.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 htend ε hε
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hdist := hK₀ K hK
  rwa [Real.dist_eq, sub_zero, ← htail_eq K,
    abs_of_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> [exact ha0 k; exact le_rfl])] at hdist

/-- **Uniform high-frequency envelope tail vanishing.** If `f_seq → f` in `H^{σ}(E, F)` and
`0 < δ`, then for every `ε > 0` there exists `K : ℕ` such that `∑_{k > K} c_k(·; σ)² < ε` both
for `f` and uniformly for all `f_seq n`. -/
theorem exists_tsum_canonicalEnvelope_tail_lt_of_tendsto (φ : ContDiffBump (0 : E)) {σ δ : ℝ}
    (hδ : 0 < δ) {f_seq : ℕ → H^{σ}(E, F)} {f : H^{σ}(E, F)}
    (hf : Tendsto f_seq atTop (𝓝 f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ,
      (∑' k : ℕ, if K < k then (canonicalEnvelope φ σ δ f k) ^ 2 else 0) < ε ∧
      ∀ n : ℕ,
        (∑' k : ℕ, if K < k then (canonicalEnvelope φ σ δ (f_seq n) k) ^ 2 else 0) < ε := by
  obtain ⟨C, hC, hLip⟩ := exists_tsum_canonicalEnvelope_sub_sq_le (E := E) (F := F) φ σ hδ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hf (Real.sqrt (ε / (4 * C)))
    (Real.sqrt_pos.2 (by positivity))
  obtain ⟨Kf, hKf⟩ := exists_tsum_tail_lt (fun _ ↦ sq_nonneg _)
    (summable_canonicalEnvelope_sq φ hδ f) (show 0 < ε / 4 by linarith)
  choose Kn hKn using fun n : ℕ ↦
    exists_tsum_tail_lt (fun _ ↦ sq_nonneg _) (summable_canonicalEnvelope_sq φ hδ (f_seq n)) hε
  let K : ℕ := max Kf ((Finset.range N₀).sup Kn)
  refine ⟨K, (hKf K (le_max_left _ _)).trans (by linarith), fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · exact hKn n K ((Finset.le_sup (Finset.mem_range.2 hn)).trans (le_max_right _ _))
  · have hnorm_sq : ‖f_seq n - f‖ ^ 2 < ε / (4 * C) := by
      have hdist : ‖f_seq n - f‖ < Real.sqrt (ε / (4 * C)) := by
        simpa [dist_eq_norm] using hN₀ n (not_lt.1 hn)
      simpa [Real.sq_sqrt (by positivity : 0 ≤ ε / (4 * C))] using
        pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
    have hsum_fn := summable_tail_of_nonneg (fun _ ↦ sq_nonneg _)
      (summable_canonicalEnvelope_sq φ hδ (f_seq n)) K
    have hsum_f := summable_tail_of_nonneg (fun _ ↦ sq_nonneg _)
      (summable_canonicalEnvelope_sq φ hδ f) K
    have hsum_diff := (summable_canonicalEnvelope_sq φ hδ (f_seq n - f)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _)
      (fun k ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_canonicalEnvelope_sub_le φ hδ (f_seq n) f k) 2)
    have htail_le :
        (∑' k : ℕ, if K < k then (canonicalEnvelope φ σ δ (f_seq n) k) ^ 2 else 0) ≤
          2 * (∑' k : ℕ, if K < k then (canonicalEnvelope φ σ δ f k) ^ 2 else 0) +
            2 * ∑' k : ℕ,
              |canonicalEnvelope φ σ δ (f_seq n) k - canonicalEnvelope φ σ δ f k| ^ 2 := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_f.mul_left 2).tsum_add (hsum_diff.mul_left 2)]
      refine hsum_fn.tsum_le_tsum (fun k ↦ ?_) ((hsum_f.mul_left 2).add (hsum_diff.mul_left 2))
      split_ifs
      · rw [sq_abs]
        nlinarith [sq_nonneg (canonicalEnvelope φ σ δ (f_seq n) k -
          2 * canonicalEnvelope φ σ δ f k)]
      · positivity
    have hf_small := hKf K (le_max_left _ _)
    have hdiff_small :
        (∑' k : ℕ, |canonicalEnvelope φ σ δ (f_seq n) k - canonicalEnvelope φ σ δ f k| ^ 2) <
          ε / 4 := by
      calc _ ≤ C * ‖f_seq n - f‖ ^ 2 := hLip (f_seq n) f
        _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hnorm_sq hC
        _ = ε / 4 := by field_simp [hC.ne']
    linarith

end CanonicalEnvelope

/-! ### 4. Nontrivial Positive and Negative Witnesses on `(ℝ, ℂ)` -/

section Witnesses

/-- **Positive non-vacuity witness on `(ℝ, ℂ)`.** For every `φ : ContDiffBump (0 : ℝ)`, `σ : ℝ`,
and `0 < δ`, there exists `u ≠ 0` in `H^{σ}(ℝ, ℂ)` whose canonical envelope is `δ`-admissible,
witnesses `HasEnvelopeBound`, and assigns `u` a strictly positive envelope norm. -/
theorem exists_isAdmissibleEnvelope_real_complex (φ : ContDiffBump (0 : ℝ)) (σ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ u : H^{σ}(ℝ, ℂ), u ≠ 0 ∧
      IsAdmissibleEnvelope φ σ δ u (canonicalEnvelope φ σ δ u) ∧
      HasEnvelopeBound φ σ (canonicalEnvelope φ σ δ u) u ∧
      0 < envelopeNorm φ σ (canonicalEnvelope φ σ δ u) u := by
  obtain ⟨f, hf_pos⟩ := TauCeti.BesovSpace.exists_ne_zero_real_complex φ σ 2 2
  set uB : TauCeti.BesovSpace ℂ φ σ 2 2 := SchwartzMap.toBesovSpaceCLM ℂ φ σ 2 2 f
  let u : H^{σ}(ℝ, ℂ) := TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ uB
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have huB0 := (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ).injective
      (hu0.trans (map_zero _).symm)
    rw [huB0, norm_zero] at hf_pos; exact lt_irrefl 0 hf_pos
  have hadm := isAdmissibleEnvelope_canonicalEnvelope φ hδ hu_ne
  refine ⟨u, hu_ne, hadm, hadm.hasEnvelopeBound, ?_⟩
  have hsum_pos : 0 < ∑' k : ℕ, (dyadicProfile φ σ u k) ^ 2 := by
    rw [tsum_dyadicProfile_sq_eq,
      (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ).symm_apply_apply uB]
    exact sq_pos_of_pos hf_pos
  have hex : ∃ k : ℕ, 0 < dyadicProfile φ σ u k := by
    by_contra hall; push Not at hall
    have hzero : ∀ k : ℕ, (dyadicProfile φ σ u k) ^ 2 = 0 := fun k ↦ by
      simp [le_antisymm (hall k) (dyadicProfile_nonneg φ σ u k)]
    simp_rw [hzero] at hsum_pos; simp at hsum_pos
  obtain ⟨k, hk_pos⟩ := hex
  exact (div_pos hk_pos (hadm.pos k)).trans_le
    (le_ciSup (bddAbove_range_dyadicProfile_div hadm.pos hadm.hasEnvelopeBound) k)

/-- **Negative witness for `IsAdmissibleEnvelope` on `(ℝ, ℂ)`.** The constant sequence `1` is
`δ`-slowly varying for every `0 < δ`, yet fails `IsAdmissibleEnvelope φ σ δ u` because `1 ∉ ℓ²`. -/
theorem not_isAdmissibleEnvelope_const_one_real_complex (φ : ContDiffBump (0 : ℝ)) {σ δ : ℝ}
    (hδ : 0 < δ) (u : H^{σ}(ℝ, ℂ)) :
    IsSlowlyVaryingEnvelope δ (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ¬ IsAdmissibleEnvelope φ σ δ u (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨⟨hδ, fun _ ↦ zero_lt_one, fun j k ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [mul_one]; exact Real.one_le_rpow one_le_two (mul_nonneg hδ.le (abs_nonneg _))
  · have h10 : (1 : ℝ) ^ 2 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds h.summable_sq.tendsto_atTop_zero
    simp at h10

/-- **Negative witness for `HasEnvelopeBound` and `IsAdmissibleEnvelope` on `(ℝ, ℂ)`.** For every
`φ : ContDiffBump (0 : ℝ)` and `σ : ℝ`, there exist a `2`-slowly varying `ℓ²` sequence `c` and an
element `f ∈ H^{σ}(ℝ, ℂ)` with `¬ HasEnvelopeBound φ σ c f` and
`¬ IsAdmissibleEnvelope φ σ 2 f c`. -/
theorem exists_not_hasEnvelopeBound_real_complex (φ : ContDiffBump (0 : ℝ)) (σ : ℝ) :
    ∃ (c : ℕ → ℝ) (f : H^{σ}(ℝ, ℂ)),
      IsSlowlyVaryingEnvelope 2 c ∧ Memℓp c 2 ∧
        ¬ HasEnvelopeBound φ σ c f ∧ ¬ IsAdmissibleEnvelope φ σ 2 f c := by
  let c : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-2 * (k : ℝ))
  have hc_sv : IsSlowlyVaryingEnvelope 2 c := ⟨by norm_num, fun _ ↦ by positivity, fun j k ↦ by
    dsimp only [c]; rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have habs : (k : ℝ) - (j : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
    nlinarith⟩
  have hc_mem : Memℓp c 2 := by
    refine Memℓp.of_norm_le_geometric (C := 1) (r := (2 : ℝ) ^ (-2 : ℝ)) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)) (fun k ↦ ?_) (by norm_num)
    dsimp only [c]
    rw [Real.norm_of_nonneg (by positivity), one_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
  let gFun : ℝ → ℂ := fun ξ ↦ (((1 + ξ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hg_cont : Continuous gFun := Complex.continuous_ofReal.comp <|
    Continuous.rpow_const (continuous_const.add (continuous_pow 2)) fun ξ ↦
      Or.inl (by positivity : (1 : ℝ) + ξ ^ 2 ≠ 0)
  have hg_memLp : MemLp gFun 2 (volume : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [gFun]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast ((1 + ξ ^ 2) ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ξ ^ 2)]
    norm_num [Real.rpow_neg_one]
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg_memLp.toLp gFun
  let f : H^{σ}(ℝ, ℂ) := (toLpₗᵢ ℝ ℂ σ 2).symm (𝓕⁻ G)
  have hnot_bound : ¬ HasEnvelopeBound φ σ c f := by
    intro ⟨M, hM0, hM⟩
    have hf_besov : f.toDistr.MemBesov φ (σ + 1) 2 2 := by
      refine memBesov_iff.2 ⟨fun k ↦ dyadicBlock φ k f, fun k ↦ (coe_dyadicBlock φ k f).symm, ?_⟩
      refine Memℓp.of_norm_le_geometric (C := M) (r := (2 : ℝ) ^ (-1 : ℝ)) (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)) (fun k ↦ ?_) (by norm_num)
      rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      have hsplit : (2 : ℝ) ^ ((σ + 1) * k) * ‖dyadicBlock φ k f‖ =
          (2 : ℝ) ^ (k : ℝ) * dyadicProfile φ σ f k := by
        rw [dyadicProfile_def, ← mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
      rw [hsplit]
      calc (2 : ℝ) ^ (k : ℝ) * dyadicProfile φ σ f k
          ≤ (2 : ℝ) ^ (k : ℝ) * (M * c k) := mul_le_mul_of_nonneg_left (hM k) (by positivity)
        _ = M * (2 : ℝ) ^ ((-1 : ℝ) * (k : ℝ)) := by
            dsimp only [c]; rw [mul_left_comm, ← Real.rpow_add two_pos]; congr 3; ring
    have hf_sob := (memBesov_two_two_iff_memSobolev φ).1 hf_besov
    let f1 : H^{σ + 1}(ℝ, ℂ) := hf_sob.toBesselPotentialSpace
    let G1 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f1.toLp
    have hF0 : smulLeftCLM ℂ (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) (𝓕 f.toDistr) =
        (G : 𝓢'(ℝ, ℂ)) := by
      rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, f.bessel_toDistr_eq_toLp,
        Lp.fourier_toTemperedDistribution_eq,
        show f.toLp = 𝓕⁻ G by rw [← toLpₗᵢ_apply]; exact (toLpₗᵢ ℝ ℂ σ 2).apply_symm_apply _,
        FourierTransform.fourier_fourierInv_eq]
    have hF1 : smulLeftCLM ℂ (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((σ + 1) / 2) : ℝ) : ℂ))
        (𝓕 f.toDistr) = (G1 : 𝓢'(ℝ, ℂ)) := by
      rw [← MemSobolev.toBesselPotentialSpace_toDistr hf_sob,
        ← fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        f1.bessel_toDistr_eq_toLp, Lp.fourier_toTemperedDistribution_eq]
    let wInv : ℝ → ℂ := fun x ↦ (((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hwInv : wInv.HasTemperateGrowth := by fun_prop
    have hwInv_le : ∀ x : ℝ, ‖wInv x‖ ≤ 1 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
    have hweight : (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) =
        (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((σ + 1) / 2) : ℝ) : ℂ)) * wInv := by
      ext x; simp only [wInv, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)]; congr 2; ring
    have hwInv_eq : smulLeftCLM ℂ wInv (G1 : 𝓢'(ℝ, ℂ)) = (G : 𝓢'(ℝ, ℂ)) := by
      rw [← hF1, smulLeftCLM_smulLeftCLM_apply (by fun_prop) hwInv, ← hweight, hF0]
    have hprod_mem : MemLp (fun x : ℝ ↦ wInv x • G1 x) 2 (volume : Measure ℝ) :=
      (Lp.memLp G1).of_le
        (hwInv.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable G1))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hwInv_le x))
    have hprod_eq : hprod_mem.toLp = G := by
      refine lp_eq_of_toDistr_eq ?_; rw [← hwInv_eq]; ext ψ
      rw [Lp.smulLeftCLM_toTemperedDistribution_apply hwInv, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hprod_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hF1_eq : (G1 : ℝ → ℂ) =ᵐ[volume] fun _ : ℝ ↦ (1 : ℂ) := by
      have hcoe : (hprod_mem.toLp : ℝ → ℂ) =ᵐ[volume] (G : ℝ → ℂ) := Filter.EventuallyEq.of_eq
        (congrArg (fun u : Lp ℂ 2 (volume : Measure ℝ) ↦ (u : ℝ → ℂ)) hprod_eq)
      filter_upwards [hprod_mem.coeFn_toLp, hg_memLp.coeFn_toLp, hcoe] with x hx₁ hx₂ hx₃
      have hmul : wInv x * G1 x = gFun x := by rw [← smul_eq_mul, ← hx₁, hx₃, hx₂]
      have hwInv_eq_g : wInv x = gFun x := by dsimp only [wInv, gFun]; rw [Real.norm_eq_abs, sq_abs]
      have hg_ne : gFun x ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
      rw [hwInv_eq_g] at hmul; exact mul_left_cancel₀ hg_ne (by simpa using hmul)
    have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G1)).1 (Lp.memLp G1)).congr
        (hF1_eq.mono fun x hx ↦ by simp [hx])
    exact ((integrable_const_iff.1 hint1).resolve_left one_ne_zero).measure_univ_lt_top.ne
      Real.volume_univ
  exact ⟨c, f, hc_sv, hc_mem, hnot_bound, fun hadm ↦ hnot_bound hadm.hasEnvelopeBound⟩
end Witnesses
end BesselPotentialSpace
