module

public import PaperLib.AlgebraicGeometry.Arakelov.JetFiltrationSlope.FilteredEvaluation
public import PaperLib.AlgebraicGeometry.Arakelov.JetFiltrationSlope.AbelJetSummation
public import PaperLib.AlgebraicGeometry.Arakelov.JetFiltrationSlope.PadicJetRadius
public import PaperLib.AlgebraicGeometry.Arakelov.JetFiltrationSlope.PolynomialJetTower
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Order Jet Filtrations, Symmetric-Tensor Slopes, and Bost's Evaluation Slope Bound

This headline module unifies Pillar I (Euclidean and adelic symmetric-tensor slope bounds via
Huayi Chen's absorbed defect `symTwistedDefect`) and Pillar II (abstract multi-order jet
filtrations, Hardy–Littlewood–Abel hockey-stick rearrangement, `S`-adelic formal leaf convergence
radii, and multivariate Hasse–Schmidt polynomial jet towers) to establish Jean-Benoît Bost's
multi-order jet evaluation slope inequality and the `d > t` asymptotic vanishing-section criterion
for formal leaves over number fields.

## Mathematical overview

1. **Bost–Chen jet evaluation envelope (`BostJetSlopeEnvelope`)**: Packages the formal-leaf
   dimension `t`, target fiber rank `m₀`, conormal maximal slope `cotangentMaxSlope`, target fiber
   maximal slope `fiberMaxSlope`, and `S`-adelic convergence radius `radius : AdelicJetRadius`.
   Unifies `SymmetricPowerSlope.symRank` with `AbelJetSummation.jetHomogeneousDim` and proves the
   fundamental linear step majorant `BostJetSlopeEnvelope.exactStepBound_le_linear`, together with
   strict Legendre prime-power and absorbed Chen tensor-power improvements.
2. **Bost's multi-order jet evaluation slope inequality**: Combines Grassmannian supermodular
   filtered degree telescoping (`FilteredEvaluation`) with double Pascal hockey-stick Abel
   rearrangement (`AbelJetSummation`) to prove subbundle, exhausting ambient, horizon-free
   `finrank ^ (1 / t)`, maximal-destabilizing, and non-exhausting quotient slope bounds.
3. **Vanishing-section & `d > t` formal-leaf algebraicity criteria**: Proves finite-degree nonzero
   jet-vanishing section existence (`exists_nonzero_jet_vanishing_section_of_bost_bound`),
   semistable jet-image codimension bounds, and Bost's asymptotic `d > t` auxiliary-section theorem
   (`exists_asymptotic_jet_vanishing_section_of_dim_gt`) for families with `h⁰ ≥ c D^d`.
4. **Number-field polynomial jet towers & sharpness**: Bridges `PolynomialJetTower` into
   `DecreasingJetFiltration` (`polynomialJetFiltration`, `parabolaLeafFiltration`), establishes
   vanishing step degrees and twisted slope bounds on `adelicShiftDegree (taylorAdelicDegree x₀) θ`
   over any number field `K`, and proves sharpness at the `d = t` linear barrier and along the
   formal parabola leaf `y = x²` (`t = 1 < d = 2`).

## Main declarations

* `Arakelov.JetFiltrationSlope.symRank_eq_jetHomogeneousDim_one`,
  `Arakelov.JetFiltrationSlope.symRank_mul_eq_jetHomogeneousDim`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope.gradedTargetSlopeBound`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope.exactStepBound`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope.constantOffset`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope.positivityExcess`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope.exactStepBound_le_linear`,
  `Arakelov.JetFiltrationSlope.BostJetSlopeEnvelope.exactStepBound_lt_linear_of_badPrimes`.
* `Arakelov.JetFiltrationSlope.deg_sub_deg_inf_le_bost_jet_bound`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_subspace_le_bost_jet_bound`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_subspace_le_bost_sharp`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_subspace_le_bost_rpow`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_top_le_bost_jet_bound`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_top_le_bost_rpow`,
  `Arakelov.JetFiltrationSlope.maximalArakelovSlope_top_le_bost_jet_bound`,
  `Arakelov.JetFiltrationSlope.maximalArakelovSlope_top_le_bost_rpow`,
  `Arakelov.JetFiltrationSlope.quotientArakelovSlope_inf_step_le_bost_jet_bound`.
* `Arakelov.JetFiltrationSlope.exists_nonzero_jet_vanishing_section_of_bost_bound`,
  `Arakelov.JetFiltrationSlope.exists_nonzero_jet_vanishing_section_of_bost_rpow`,
  `Arakelov.JetFiltrationSlope.codim_jet_kernel_lt_jetCumulativeDim_of_bost_bound`,
  `Arakelov.JetFiltrationSlope.exists_asymptotic_jet_vanishing_section_of_dim_gt`,
  `Arakelov.JetFiltrationSlope.exists_asymptotic_jet_vanishing_section_twistFiber`.
* `Arakelov.JetFiltrationSlope.polynomialJetFiltration`,
  `Arakelov.JetFiltrationSlope.taylorAdelicDegree_jetVanishingSubmodule_eq_zero`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_adelicShift_taylorAdelicDegree_le_bost_bound`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_adelicShift_taylorAdelicDegree_le_bost_rpow`,
  `Arakelov.JetFiltrationSlope.polynomialJetFiltration_equal_dim_barrier`,
  `Arakelov.JetFiltrationSlope.parabolaLeafFiltration`,
  `Arakelov.JetFiltrationSlope.parabolaLeafFiltration_sharpness`.

## References

* Jean-Benoît Bost (2001), *Algebraic leaves of algebraic foliations over number fields*,
  Publications Mathématiques de l'IHÉS **93**, 161–221, §4.1.3–§4.3.
* Huayi Chen (2010), *Maximal slope of tensor product of Hermitian vector bundles*,
  Journal of Algebraic Geometry **19**, 575–603, Corollary 4.2.
* Jean-Benoît Bost (1996), *Intrinsic heights of stable varieties and abelian varieties*,
  Duke Mathematical Journal **82**, 21–70.
* Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*,
  Cambridge University Press.
-/

@[expose] public section

namespace Arakelov.JetFiltrationSlope

open Arakelov.SymmetricTensorSlope

/-! ### 1. Bost–Chen Jet Evaluation Envelope & Symmetric-Tensor Slope Decomposition -/

section SymmetricJetCapacityBridge

/-- For `1 ≤ t`, the symmetric-power rank `symRank t i` of a rank-`t` cotangent bundle coincides
with the unit-rank homogeneous jet capacity `jetHomogeneousDim 1 t i`. -/
theorem symRank_eq_jetHomogeneousDim_one {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    symRank t i = jetHomogeneousDim 1 t i := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [← symDegreeCoeff_succ_eq_symRank t' i, symDegreeCoeff_succ, jetHomogeneousDim_succ_vars,
    one_mul, Nat.add_comm t' i, Nat.choose_symm_add]

/-- **Pillar-I / Pillar-II rank identity**: for `1 ≤ t`, the rank `symRank t i * m₀` of the
twisted symmetric jet bundle `Sym^i(Ω¹_{ℱ, P}) ⊗ F_P` equals `jetHomogeneousDim m₀ t i`. -/
theorem symRank_mul_eq_jetHomogeneousDim {t : ℕ} (ht : 1 ≤ t) (m₀ i : ℕ) :
    symRank t i * m₀ = jetHomogeneousDim m₀ t i := by
  rw [symRank_eq_jetHomogeneousDim_one ht i, Nat.mul_comm, ← jetHomogeneousDim_eq_mul_one]

/-- Summing `symRank t i * m₀` below horizon `k` (`1 ≤ t`) recovers `jetCumulativeDim m₀ t k`. -/
theorem sum_range_symRank_mul_eq_jetCumulativeDim {t : ℕ} (ht : 1 ≤ t) (m₀ k : ℕ) :
    ∑ i ∈ Finset.range k, symRank t i * m₀ = jetCumulativeDim m₀ t k := by
  rw [jetCumulativeDim_def]
  exact Finset.sum_congr rfl fun i _ ↦ symRank_mul_eq_jetHomogeneousDim ht m₀ i

/-- Homogeneous degree-`i` monomial count in `t ≥ 1` variables equals `symRank t i`. -/
theorem card_homogMonomialIdx_eq_symRank {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    Fintype.card (HomogMonomialIdx t i) = symRank t i := by
  rw [card_homogMonomialIdx_of_one_le ht, symRank_eq_jetHomogeneousDim_one ht i,
    jetHomogeneousDim_eq_choose ht i, one_mul]

/-- Bounded-degree monomial count up to degree `D` in `t ≥ 1` variables equals
`jetCumulativeDim 1 t (D + 1)`. -/
theorem card_monomialIdx_eq_jetCumulativeDim_one {t : ℕ} (ht : 1 ≤ t) (D : ℕ) :
    Fintype.card (MonomialIdx t D) = jetCumulativeDim 1 t (D + 1) := by
  rw [card_monomialIdx, jetCumulativeDim_eq_choose 1 ht (D + 1), one_mul]
  have hidx : D + 1 + t - 1 = D + t := by omega
  rw [hidx]

end SymmetricJetCapacityBridge

/-- **Bost–Chen jet evaluation slope envelope** (Bost 2001, §4.1.3–§4.2, Chen 2010, Corollary 4.2):
packages the formal-leaf tangent dimension `leafDim`, the auxiliary target fiber rank `fiberRank`,
the maximal Arakelov slopes of the leaf cotangent bundle `Ω¹_{ℱ, P}` and target fiber `F_P`, and
the `S`-adelic formal leaf convergence-radius parameters `radius`. -/
structure BostJetSlopeEnvelope where
  /-- Dimension `t` of the formal leaf (or smooth analytic center). -/
  leafDim : ℕ
  /-- Rank `m₀` of the auxiliary target fiber bundle `F_P`. -/
  fiberRank : ℕ
  /-- Maximal Arakelov slope `μ̂_max(Ω̄¹_{ℱ, P})` of the leaf cotangent bundle at `P`. -/
  cotangentMaxSlope : ℝ
  /-- Maximal Arakelov slope `μ̂_max(F̄_P)` of the target fiber bundle at `P`. -/
  fiberMaxSlope : ℝ
  /-- `S`-adelic formal leaf convergence radius and bad-prime factorial denominator penalty. -/
  radius : AdelicJetRadius

namespace BostJetSlopeEnvelope

/-- Order-`i` **graded symmetric-tensor target slope bound**
`i * μ̂_max(Ω̄¹_{ℱ, P}) + μ̂_max(F̄_P) + symTwistedDefect t m₀ i` bounding the maximal Arakelov
slope of `Sym^i(Ω̄¹_{ℱ, P}) ⊗ F̄_P` via Huayi Chen's absorbed symmetric-power defect. -/
noncomputable def gradedTargetSlopeBound (B : BostJetSlopeEnvelope) (i : ℕ) : ℝ :=
  (i : ℝ) * B.cotangentMaxSlope + B.fiberMaxSlope + symTwistedDefect B.leafDim B.fiberRank i

/-- Exact order-`i` **total jet evaluation step slope bound** combining `gradedTargetSlopeBound i`
with `B.radius.exactJetHeightBound i`. -/
noncomputable def exactStepBound (B : BostJetSlopeEnvelope) (i : ℕ) : ℝ :=
  B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i

/-- Order-independent **constant slope offset** `μ̂_max(F̄_P) + (1 / 2) * log m₀ + C₀`. -/
noncomputable def constantOffset (B : BostJetSlopeEnvelope) : ℝ :=
  B.fiberMaxSlope + (1 / 2 : ℝ) * Real.log (B.fiberRank : ℝ) + B.radius.C₀

/-- **Adelic radius positivity excess** `r_eff - (μ̂_max(Ω̄¹_{ℱ, P}) + (1 / 2) * log t)`. -/
noncomputable def positivityExcess (B : BostJetSlopeEnvelope) : ℝ :=
  B.radius.effectiveLogRadius - (B.cotangentMaxSlope + (1 / 2 : ℝ) * Real.log (B.leafDim : ℝ))

/-- Linearized order-`i` jet step majorant `B.constantOffset - B.positivityExcess * i`. -/
noncomputable def linearStepBound (B : BostJetSlopeEnvelope) (i : ℕ) : ℝ :=
  B.constantOffset - B.positivityExcess * (i : ℝ)

/-- Twisting `F̄_P` by a metrized line bundle of Arakelov slope `θ` shifts `fiberMaxSlope` by `θ`.
-/
def twistFiber (B : BostJetSlopeEnvelope) (θ : ℝ) : BostJetSlopeEnvelope where
  leafDim := B.leafDim
  fiberRank := B.fiberRank
  cotangentMaxSlope := B.cotangentMaxSlope
  fiberMaxSlope := B.fiberMaxSlope + θ
  radius := B.radius

/-- Pure Hasse–Schmidt divided-power `BostJetSlopeEnvelope` (`badPrimes = ∅`). -/
def dividedPower (leafDim fiberRank : ℕ)
    (cotangentMaxSlope fiberMaxSlope archLogRadius C₀ : ℝ) : BostJetSlopeEnvelope where
  leafDim := leafDim
  fiberRank := fiberRank
  cotangentMaxSlope := cotangentMaxSlope
  fiberMaxSlope := fiberMaxSlope
  radius := AdelicJetRadius.dividedPower archLogRadius C₀

@[simp]
theorem gradedTargetSlopeBound_zero (B : BostJetSlopeEnvelope) :
    B.gradedTargetSlopeBound 0 = B.fiberMaxSlope := by simp [gradedTargetSlopeBound]

@[simp]
theorem exactStepBound_zero (B : BostJetSlopeEnvelope) :
    B.exactStepBound 0 = B.fiberMaxSlope + B.radius.C₀ := by simp [exactStepBound]

@[simp]
theorem linearStepBound_zero (B : BostJetSlopeEnvelope) :
    B.linearStepBound 0 = B.constantOffset := by simp [linearStepBound]

@[simp]
theorem twistFiber_zero (B : BostJetSlopeEnvelope) : B.twistFiber 0 = B := by
  cases B
  simp [twistFiber]

@[simp]
theorem twistFiber_positivityExcess (B : BostJetSlopeEnvelope) (θ : ℝ) :
    (B.twistFiber θ).positivityExcess = B.positivityExcess := rfl

@[simp]
theorem twistFiber_constantOffset (B : BostJetSlopeEnvelope) (θ : ℝ) :
    (B.twistFiber θ).constantOffset = B.constantOffset + θ := by
  simp only [constantOffset, twistFiber]
  ring

@[simp]
theorem twistFiber_gradedTargetSlopeBound (B : BostJetSlopeEnvelope) (θ : ℝ) (i : ℕ) :
    (B.twistFiber θ).gradedTargetSlopeBound i = B.gradedTargetSlopeBound i + θ := by
  simp only [gradedTargetSlopeBound, twistFiber]
  ring

@[simp]
theorem twistFiber_exactStepBound (B : BostJetSlopeEnvelope) (θ : ℝ) (i : ℕ) :
    (B.twistFiber θ).exactStepBound i = B.exactStepBound i + θ := by
  have hrad : (B.twistFiber θ).radius = B.radius := rfl
  rw [exactStepBound, exactStepBound, twistFiber_gradedTargetSlopeBound, hrad]
  ring

@[simp]
theorem dividedPower_positivityExcess (t m₀ : ℕ) (μc μf r C₀ : ℝ) :
    (dividedPower t m₀ μc μf r C₀).positivityExcess =
      r - (μc + (1 / 2 : ℝ) * Real.log (t : ℝ)) := by simp [dividedPower, positivityExcess]

/-- Compatibility of `B.leafDim` and `B.fiberRank` between `symRank` and `jetHomogeneousDim`. -/
theorem symRank_leafDim_mul_fiberRank (B : BostJetSlopeEnvelope) (ht : 1 ≤ B.leafDim) (i : ℕ) :
    symRank B.leafDim i * B.fiberRank = jetHomogeneousDim B.fiberRank B.leafDim i :=
  symRank_mul_eq_jetHomogeneousDim ht B.fiberRank i

/-- Order-`i` linear logarithmic bound on `B.gradedTargetSlopeBound i` from Huayi Chen's absorbed
symmetric-power defect bound `symTwistedDefect_le_linear_log`. -/
theorem gradedTargetSlopeBound_le_linear_log (B : BostJetSlopeEnvelope) (i : ℕ) :
    B.gradedTargetSlopeBound i ≤
      B.fiberMaxSlope + (1 / 2 : ℝ) * Real.log (B.fiberRank : ℝ) +
        (i : ℝ) * (B.cotangentMaxSlope + (1 / 2 : ℝ) * Real.log (B.leafDim : ℝ)) := by
  have hsym := symTwistedDefect_le_linear_log B.leafDim B.fiberRank i
  rw [gradedTargetSlopeBound]
  linarith

/-- **Fundamental Pillar-I + Pillar-II Linear Step Majorant** (Bost 2001, §4.2.2, Chen 2010): for
every jet order `i : ℕ`, `B.exactStepBound i ≤ B.constantOffset - B.positivityExcess * (i : ℝ)`. -/
theorem exactStepBound_le_linear (B : BostJetSlopeEnvelope) (i : ℕ) :
    B.exactStepBound i ≤ B.constantOffset - B.positivityExcess * (i : ℝ) := by
  have htarget := B.gradedTargetSlopeBound_le_linear_log i
  have hrad := B.radius.exactJetHeightBound_le_linearJetHeightBound i
  have hlin : B.radius.linearJetHeightBound i =
      B.radius.C₀ + (i : ℝ) * (-B.radius.effectiveLogRadius) := rfl
  rw [exactStepBound, constantOffset, positivityExcess]
  linarith

/-- Equivalent formulation of `exactStepBound_le_linear` in terms of `B.linearStepBound i`. -/
theorem exactStepBound_le_linearStepBound (B : BostJetSlopeEnvelope) (i : ℕ) :
    B.exactStepBound i ≤ B.linearStepBound i :=
  B.exactStepBound_le_linear i

private lemma exactJetHeightBound_lt_of_badPrimes (J : AdelicJetRadius) {i : ℕ}
    (hi : 1 ≤ i) (hne : J.badPrimes.Nonempty) :
    J.exactJetHeightBound i < J.C₀ + (i : ℝ) * (-J.effectiveLogRadius) := by
  have hlt := J.exactBadPrimePenalty_lt_mul_badPrimeSlopePenalty hi hne
  change J.C₀ - (i : ℝ) * J.archLogRadius + J.exactBadPrimePenalty i <
    J.C₀ + (i : ℝ) * (-(J.archLogRadius - J.badPrimeSlopePenalty))
  linarith

/-- **Strict finite-order Legendre gap**: whenever `B.radius.badPrimes.Nonempty` and `1 ≤ i`,
Legendre's base-`p` digit-sum remainder `1 ≤ s_p(i)` makes `B.exactStepBound i` strictly smaller
than `B.constantOffset - B.positivityExcess * i`. -/
theorem exactStepBound_lt_linear_of_badPrimes (B : BostJetSlopeEnvelope) {i : ℕ} (hi : 1 ≤ i)
    (hne : B.radius.badPrimes.Nonempty) :
    B.exactStepBound i < B.constantOffset - B.positivityExcess * (i : ℝ) := by
  have htarget := B.gradedTargetSlopeBound_le_linear_log i
  have hrad := exactJetHeightBound_lt_of_badPrimes B.radius hi hne
  rw [exactStepBound, constantOffset, positivityExcess]
  linarith

/-- **Strict Chen vs. naive Bost defect improvement**: for `2 ≤ B.leafDim` and `3 ≤ i`, the
absorbed Chen target bound `B.gradedTargetSlopeBound i` is strictly sharper than the un-absorbed
quadratic tensor-power formula using `bostNaiveTensorDefect B.leafDim i`. -/
theorem gradedTargetSlopeBound_lt_bostNaive (B : BostJetSlopeEnvelope) (ht : 2 ≤ B.leafDim)
    {i : ℕ} (hi : 3 ≤ i) :
    B.gradedTargetSlopeBound i <
      (i : ℝ) * B.cotangentMaxSlope + B.fiberMaxSlope +
        bostNaiveTensorDefect B.leafDim i +
          bostChenBinaryDefect (symRank B.leafDim i) B.fiberRank := by
  have hlt := tensorPowerDefect_lt_bostNaiveTensorDefect ht hi
  have hi0 : i ≠ 0 := by omega
  have hsym : symTwistedDefect B.leafDim B.fiberRank i =
      tensorPowerDefect B.leafDim i + bostChenBinaryDefect (symRank B.leafDim i) B.fiberRank := by
    change (if i = 0 then 0 else
      tensorPowerDefect B.leafDim i + bostChenBinaryDefect (symRank B.leafDim i) B.fiberRank) = _
    simp only [hi0, ↓reduceIte]
  rw [gradedTargetSlopeBound, hsym]
  linarith

/-- When `0 ≤ B.positivityExcess`, every step satisfies `B.exactStepBound i ≤ B.constantOffset`. -/
theorem exactStepBound_le_constantOffset (B : BostJetSlopeEnvelope)
    (hpos : 0 ≤ B.positivityExcess) (i : ℕ) :
    B.exactStepBound i ≤ B.constantOffset := by
  have hlin := B.exactStepBound_le_linear i
  have hnn : 0 ≤ B.positivityExcess * (i : ℝ) := mul_nonneg hpos (Nat.cast_nonneg i)
  linarith

end BostJetSlopeEnvelope

/-! ### 2. Bost's Fundamental Multi-Order Jet Evaluation Slope Inequality -/

section BostJetSlopeInequality

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {T : ℕ}

private noncomputable def truncInfRank (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) : ℝ :=
  if i < T then (F.infGradedRank W i : ℝ) else 0

private lemma truncInfRank_nonneg (F : DecreasingJetFiltration K V T) (W : Submodule K V)
    (i : ℕ) : 0 ≤ truncInfRank F W i := by
  dsimp [truncInfRank]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

private lemma sum_range_truncInfRank_mul_eq (F : DecreasingJetFiltration K V T)
    (W : Submodule K V) (μ : ℕ → ℝ) :
    ∑ i ∈ Finset.range T, truncInfRank F W i * μ i =
      ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) * μ i := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < T := Finset.mem_range.mp hi
  dsimp [truncInfRank]
  simp only [hlt, ↓reduceIte]

variable [FiniteDimensional K V]

private lemma truncInfRank_le_jetHomogeneousDim (F : DecreasingJetFiltration K V T)
    (W : Submodule K V) {m₀ t : ℕ}
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim m₀ t i) (i : ℕ) :
    truncInfRank F W i ≤ (jetHomogeneousDim m₀ t i : ℝ) := by
  dsimp [truncInfRank]
  split_ifs with hi
  · exact_mod_cast (F.infGradedRank_le_gradedRank W i).trans (hcap i hi)
  · exact Nat.cast_nonneg _

private lemma sum_range_truncInfRank_eq (F : DecreasingJetFiltration K V T) (W : Submodule K V) :
    ∑ i ∈ Finset.range T, truncInfRank F W i =
      (Module.finrank K W : ℝ) - (Module.finrank K (W ⊓ F.step T : Submodule K V) : ℝ) := by
  have hcongr : ∑ i ∈ Finset.range T, truncInfRank F W i =
      ∑ i ∈ Finset.range T, (F.infGradedRank W i : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < T := Finset.mem_range.mp hi
    dsimp [truncInfRank]
    simp only [hlt, ↓reduceIte]
  rw [hcongr, ← Nat.cast_sum, F.sum_infGradedRank_eq_sub W,
    Nat.cast_sub (Submodule.finrank_mono inf_le_left)]

/-- **Bost's Non-Exhausting Subspace Degree Deficit Inequality**: under graded rank bounds
`F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i` (`i < T`) and step quotient slope
bounds `≤ B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i`, if `1 ≤ B.leafDim`,
`0 ≤ B.positivityExcess`, and `(jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ r_eff`, then
`d W - d (W ⊓ F.step T) ≤ (B.constantOffset - B.positivityExcess * (t / (t + 1)) * (k - 1)) *
r_eff`. -/
theorem deg_sub_deg_inf_le_bost_jet_bound {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (W : Submodule K V) (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤
      (Module.finrank K W : ℝ) - (Module.finrank K (W ⊓ F.step T : Submodule K V) : ℝ)) :
    d W - d (W ⊓ F.step T) ≤
      (B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1)) *
        ((Module.finrank K W : ℝ) - (Module.finrank K (W ⊓ F.step T : Submodule K V) : ℝ)) := by
  have hdeg := deg_sub_deg_inf_le_sum_infGradedRank F W B.gradedTargetSlopeBound
    B.radius.exactJetHeightBound hjet
  have hsum_rk := sum_range_truncInfRank_eq F W
  have hub := sum_mul_le_bost_linear_jet_bound (r := truncInfRank F W) (μ_step := B.exactStepBound)
    T B.fiberRank ht k (truncInfRank_nonneg F W)
    (fun i _ ↦ truncInfRank_le_jetHomogeneousDim F W hcap i)
    (fun i _ ↦ B.exactStepBound_le_linear i) hpos (hsum_rk.symm ▸ hR)
  rw [sum_range_truncInfRank_mul_eq, hsum_rk] at hub
  exact hdeg.trans hub

/-- **Bost's Subbundle Multi-Order Jet Evaluation Slope Inequality** (Bost 2001, Theorem 4.2 &
Proposition 4.10): for any nonzero submodule `W : Submodule K V` satisfying `W ⊓ F.step T = ⊥` and
`(jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ (Module.finrank K W : ℝ)`,
`Submodule.arakelovSlope d W ≤ B.constantOffset - B.positivityExcess * (t / (t + 1)) * (k - 1)`. -/
theorem arakelovSlope_subspace_le_bost_jet_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW : W ≠ ⊥) (hWT : W ⊓ F.step T = ⊥) (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ (Module.finrank K W : ℝ)) :
    Submodule.arakelovSlope d W ≤
      B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hsl := slope_subspace_le_weighted_jet_bound F hW hWT B.gradedTargetSlopeBound
    B.radius.exactJetHeightBound hjet
  have hsum_rk : ∑ i ∈ Finset.range T, truncInfRank F W i = (Module.finrank K W : ℝ) := by
    rw [sum_range_truncInfRank_eq, hWT, finrank_bot, Nat.cast_zero, sub_zero]
  have hrk_pos : 0 < ∑ i ∈ Finset.range T, truncInfRank F W i :=
    hsum_rk.symm ▸ (by exact_mod_cast Submodule.one_le_finrank_iff.mpr hW)
  have hbost := bost_linear_jet_sum_le_of_lt (r := truncInfRank F W) (μ_step := B.exactStepBound)
    T B.fiberRank ht k (truncInfRank_nonneg F W)
    (fun i _ ↦ truncInfRank_le_jetHomogeneousDim F W hcap i)
    (fun i _ ↦ B.exactStepBound_le_linear i) hpos hrk_pos (hsum_rk.symm ▸ hR)
  rw [sum_range_truncInfRank_mul_eq, hsum_rk] at hbost
  exact hsl.trans hbost

/-- **Sharper Unabsorbed Binomial Subbundle Jet Slope Bound** retaining the exact second
hockey-stick binomial term `m₀ * Nat.choose (k + t) (t + 1) / finrank K W`. -/
theorem arakelovSlope_subspace_le_bost_sharp {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW : W ≠ ⊥) (hWT : W ⊓ F.step T = ⊥) (k : ℕ) :
    Submodule.arakelovSlope d W ≤
      B.constantOffset - B.positivityExcess *
        ((k : ℝ) -
          ((B.fiberRank : ℝ) * (Nat.choose (k + B.leafDim) (B.leafDim + 1) : ℝ)) /
            (Module.finrank K W : ℝ)) := by
  have hsl := slope_subspace_le_weighted_jet_bound F hW hWT B.gradedTargetSlopeBound
    B.radius.exactJetHeightBound hjet
  have hsum_rk : ∑ i ∈ Finset.range T, truncInfRank F W i = (Module.finrank K W : ℝ) := by
    rw [sum_range_truncInfRank_eq, hWT, finrank_bot, Nat.cast_zero, sub_zero]
  have hrk_pos : 0 < ∑ i ∈ Finset.range T, truncInfRank F W i :=
    hsum_rk.symm ▸ (by exact_mod_cast Submodule.one_le_finrank_iff.mpr hW)
  have hsharp := bost_linear_jet_sum_le_sharp (r := truncInfRank F W) (μ_step := B.exactStepBound)
    T B.fiberRank ht k (truncInfRank_nonneg F W)
    (fun i _ ↦ truncInfRank_le_jetHomogeneousDim F W hcap i)
    (fun i _ ↦ B.exactStepBound_le_linear i) hpos hrk_pos
  rw [sum_range_truncInfRank_mul_eq, hsum_rk] at hsharp
  exact hsl.trans hsharp

/-- **Horizon-Free `finrank ^ (1 / t)` Subbundle Jet Slope Bound**: when `1 ≤ B.fiberRank ≤
Module.finrank K W` and `W ⊓ F.step T = ⊥`, choosing the unique bracketing jet horizon bounds
`Submodule.arakelovSlope d W` in terms of `((t ! * finrank K W) / m₀) ^ (1 / t)`. -/
theorem arakelovSlope_subspace_le_bost_rpow {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (hm₀ : 1 ≤ B.fiberRank) (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW : W ≠ ⊥) (hWT : W ⊓ F.step T = ⊥)
    (hR : B.fiberRank ≤ Module.finrank K W) :
    Submodule.arakelovSlope d W ≤
      B.constantOffset - B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) *
        (((((Nat.factorial B.leafDim : ℝ) * (Module.finrank K W : ℝ)) / (B.fiberRank : ℝ)) ^
          (1 / (B.leafDim : ℝ))) - ((B.leafDim : ℝ) + 1)) := by
  have hsl := slope_subspace_le_weighted_jet_bound F hW hWT B.gradedTargetSlopeBound
    B.radius.exactJetHeightBound hjet
  have hsum_rk : ∑ i ∈ Finset.range T, truncInfRank F W i = (Module.finrank K W : ℝ) := by
    rw [sum_range_truncInfRank_eq, hWT, finrank_bot, Nat.cast_zero, sub_zero]
  have hR_real : (B.fiberRank : ℝ) ≤ ∑ i ∈ Finset.range T, truncInfRank F W i :=
    hsum_rk.symm ▸ (by exact_mod_cast hR)
  have hrpow := bost_linear_jet_sum_le_rpow (r := truncInfRank F W) (μ_step := B.exactStepBound)
    T hm₀ ht (truncInfRank_nonneg F W) (truncInfRank_le_jetHomogeneousDim F W hcap)
    (fun i _ ↦ B.exactStepBound_le_linear i) hpos hR_real
  rw [sum_range_truncInfRank_mul_eq, hsum_rk] at hrpow
  exact hsl.trans hrpow

/-- **Exhausting Ambient `k`-Horizon Jet Slope Bound** (`F.step T = ⊥`). -/
theorem arakelovSlope_top_le_bost_jet_bound [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting)
    (B : BostJetSlopeEnvelope) (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (k : ℕ) (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ (Module.finrank K V : ℝ)) :
    Submodule.arakelovSlope d ⊤ ≤
      B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) :=
  arakelovSlope_subspace_le_bost_jet_bound F B ht hpos hcap hjet top_ne_bot
    (by rw [top_inf_eq, hF]) k (by rwa [finrank_top])

/-- **Exhausting Horizon-Free `finrank ^ (1 / t)` Ambient Slope Bound** (Bost 2001, Proposition
4.10). -/
theorem arakelovSlope_top_le_bost_rpow [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting)
    (B : BostJetSlopeEnvelope) (hm₀ : 1 ≤ B.fiberRank) (ht : 1 ≤ B.leafDim)
    (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (hR : B.fiberRank ≤ Module.finrank K V) :
    Submodule.arakelovSlope d ⊤ ≤
      B.constantOffset - B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) *
        (((((Nat.factorial B.leafDim : ℝ) * (Module.finrank K V : ℝ)) / (B.fiberRank : ℝ)) ^
          (1 / (B.leafDim : ℝ))) - ((B.leafDim : ℝ) + 1)) := by
  have hb := arakelovSlope_subspace_le_bost_rpow F B hm₀ ht hpos hcap hjet top_ne_bot
    (by rw [top_inf_eq, hF]) (by rwa [finrank_top])
  rwa [finrank_top] at hb

/-- **Maximal Destabilizing Ambient Jet Slope Bound** along `Submodule.maximalDestabilizing`. -/
theorem maximalArakelovSlope_top_le_bost_jet_bound [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting)
    (B : BostJetSlopeEnvelope) (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤
      (Module.finrank K (Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)) :
        ℝ)) :
    Submodule.maximalArakelovSlope d ⊤ ≤
      B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) := by
  rw [← Submodule.arakelovSlope_maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)]
  exact arakelovSlope_subspace_le_bost_jet_bound F B ht hpos hcap hjet
    (Submodule.maximalDestabilizing_ne_bot d top_ne_bot) (by rw [hF, inf_bot_eq]) k hR

/-- **Horizon-Free `finrank ^ (1 / t)` Maximal Slope Bound** along `maximalDestabilizing`. -/
theorem maximalArakelovSlope_top_le_bost_rpow [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting)
    (B : BostJetSlopeEnvelope) (hm₀ : 1 ≤ B.fiberRank) (ht : 1 ≤ B.leafDim)
    (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (hR : B.fiberRank ≤
      Module.finrank K (Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥))) :
    let W_des := Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)
    Submodule.maximalArakelovSlope d ⊤ ≤
      B.constantOffset - B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) *
        (((((Nat.factorial B.leafDim : ℝ) * (Module.finrank K W_des : ℝ)) / (B.fiberRank : ℝ)) ^
          (1 / (B.leafDim : ℝ))) - ((B.leafDim : ℝ) + 1)) := by
  dsimp only
  rw [← Submodule.arakelovSlope_maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)]
  exact arakelovSlope_subspace_le_bost_rpow F B hm₀ ht hpos hcap hjet
    (Submodule.maximalDestabilizing_ne_bot d top_ne_bot) (by rw [hF, inf_bot_eq]) hR

/-- Unconditional maximal-slope ceiling `Submodule.maximalArakelovSlope d ⊤ ≤ B.constantOffset`. -/
theorem maximalArakelovSlope_top_le_constantOffset [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {F : DecreasingJetFiltration K V T} (hF : F.IsExhausting)
    (B : BostJetSlopeEnvelope) (hpos : 0 ≤ B.positivityExcess)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i) :
    Submodule.maximalArakelovSlope d ⊤ ≤ B.constantOffset :=
  maximalArakelovSlope_top_le_of_uniform_jet_bound hF B.gradedTargetSlopeBound
    B.radius.exactJetHeightBound B.constantOffset hjet fun i _ ↦
      B.exactStepBound_le_constantOffset hpos i

/-- **Non-Exhausting Subspace Quotient Jet Slope Bound** whenever `W ⊓ F.step T < W`. -/
theorem quotientArakelovSlope_inf_step_le_bost_jet_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hlt : W ⊓ F.step T < W) (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤
      ((Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V) : ℕ) : ℝ)) :
    Submodule.quotientArakelovSlope d (W ⊓ F.step T) W ≤
      B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hle_rk : Module.finrank K (W ⊓ F.step T : Submodule K V) ≤ Module.finrank K W :=
    Submodule.finrank_mono inf_le_left
  have hsub_pos : 0 < (Module.finrank K W : ℝ) -
      (Module.finrank K (W ⊓ F.step T : Submodule K V) : ℝ) :=
    sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hlt)
  rw [Nat.cast_sub hle_rk] at hR
  rw [Submodule.quotientArakelovSlope_def, div_le_iff₀ hsub_pos]
  exact deg_sub_deg_inf_le_bost_jet_bound F B ht hpos hcap hjet W k hR

/-- **Non-Exhausting Horizon-Free Quotient Slope Bound** in terms of `r_eff`. -/
theorem quotientArakelovSlope_inf_step_le_bost_rpow {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (hm₀ : 1 ≤ B.fiberRank) (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hlt : W ⊓ F.step T < W)
    (hR : B.fiberRank ≤
      Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V)) :
    let r_eff := Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V)
    Submodule.quotientArakelovSlope d (W ⊓ F.step T) W ≤
      B.constantOffset - B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) *
        (((((Nat.factorial B.leafDim : ℝ) * (r_eff : ℝ)) / (B.fiberRank : ℝ)) ^
          (1 / (B.leafDim : ℝ))) - ((B.leafDim : ℝ) + 1)) := by
  dsimp only
  set r_eff := Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V)
  have hle_rk : Module.finrank K (W ⊓ F.step T : Submodule K V) ≤ Module.finrank K W :=
    Submodule.finrank_mono inf_le_left
  have hsum_rk : ∑ i ∈ Finset.range T, truncInfRank F W i = (r_eff : ℝ) := by
    rw [sum_range_truncInfRank_eq, ← Nat.cast_sub hle_rk]
  have hq := quotientArakelovSlope_inf_step_le_jet_bound F hlt B.gradedTargetSlopeBound
    B.radius.exactJetHeightBound hjet
  rw [← Nat.cast_sub hle_rk, div_eq_inv_mul, ← one_div] at hq
  have hrpow := bost_linear_jet_sum_le_rpow (r := truncInfRank F W) (μ_step := B.exactStepBound)
    T hm₀ ht (truncInfRank_nonneg F W) (truncInfRank_le_jetHomogeneousDim F W hcap)
    (fun i _ ↦ B.exactStepBound_le_linear i) hpos (hsum_rk.symm ▸ (by exact_mod_cast hR))
  rw [sum_range_truncInfRank_mul_eq, hsum_rk] at hrpow
  exact hq.trans hrpow

/-- Ambient non-exhausting quotient slope bound when `F.step T < ⊤`. -/
theorem quotientArakelovSlope_step_top_le_bost_jet_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (hlt : F.step T < ⊤) (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤
      ((Module.finrank K V - Module.finrank K (F.step T) : ℕ) : ℝ)) :
    Submodule.quotientArakelovSlope d (F.step T) ⊤ ≤
      B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hb := quotientArakelovSlope_inf_step_le_bost_jet_bound F B ht hpos hcap hjet
    (W := ⊤) (by rwa [top_inf_eq]) k (by rwa [finrank_top, top_inf_eq])
  rwa [top_inf_eq] at hb

end BostJetSlopeInequality

/-! ### 3. Bost's Vanishing-Section & Asymptotic Formal-Leaf Algebraicity Criterion (`d > t`) -/

section FiniteDegreeVanishingSection

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {T : ℕ}

/-- **Nontrivial Jet-Kernel Criterion from Bost's Slope Bound**: if `W ≠ ⊥` has rank at least
`jetCumulativeDim B.fiberRank B.leafDim k` and its Arakelov slope strictly exceeds
`B.constantOffset - B.positivityExcess * (t / (t + 1)) * (k - 1)`, then `W ⊓ F.step T ≠ ⊥`. -/
theorem jet_kernel_ne_bot_of_bost_bound {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW : W ≠ ⊥) (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ (Module.finrank K W : ℝ))
    (hlt : B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) <
      Submodule.arakelovSlope d W) :
    W ⊓ F.step T ≠ ⊥ := fun hbot ↦
  hlt.not_ge (arakelovSlope_subspace_le_bost_jet_bound F B ht hpos hcap hjet hW hbot k hR)

/-- **Bost's Finite-Degree Nonzero Jet-Vanishing Section Theorem** (Bost 2001, §4.2.3): whenever a
nonzero subspace `W ≤ V` has rank `≥ jetCumulativeDim B.fiberRank B.leafDim k` and Arakelov slope
strictly greater than `B.constantOffset - B.positivityExcess * (t / (t + 1)) * (k - 1)`, we have
`W ⊓ F.step T ≠ ⊥` and there exists `s ∈ W` with `s ≠ 0` and `s ∈ F.step T`. -/
theorem exists_nonzero_jet_vanishing_section_of_bost_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW : W ≠ ⊥) (k : ℕ)
    (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ (Module.finrank K W : ℝ))
    (hlt : B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) <
      Submodule.arakelovSlope d W) :
    W ⊓ F.step T ≠ ⊥ ∧ ∃ s ∈ W, s ≠ 0 ∧ s ∈ F.step T := by
  have hne := jet_kernel_ne_bot_of_bost_bound F B ht hpos hcap hjet hW k hR hlt
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨hne, s, hs.1, hs0, hs.2⟩

/-- **Horizon-Free `finrank ^ (1 / t)` Nonzero Jet-Vanishing Section Criterion**. -/
theorem exists_nonzero_jet_vanishing_section_of_bost_rpow {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (hm₀ : 1 ≤ B.fiberRank) (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW : W ≠ ⊥) (hR : B.fiberRank ≤ Module.finrank K W)
    (hlt : B.constantOffset - B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) *
        (((((Nat.factorial B.leafDim : ℝ) * (Module.finrank K W : ℝ)) / (B.fiberRank : ℝ)) ^
          (1 / (B.leafDim : ℝ))) - ((B.leafDim : ℝ) + 1)) <
      Submodule.arakelovSlope d W) :
    W ⊓ F.step T ≠ ⊥ ∧ ∃ s ∈ W, s ≠ 0 ∧ s ∈ F.step T := by
  have hne : W ⊓ F.step T ≠ ⊥ := fun hbot ↦
    hlt.not_ge (arakelovSlope_subspace_le_bost_rpow F B hm₀ ht hpos hcap hjet hW hbot hR)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨hne, s, hs.1, hs0, hs.2⟩

/-- Ambient vanishing-section existence on a nontrivial space `V`. -/
theorem exists_ambient_jet_vanishing_section_of_bost_bound [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (ht : 1 ≤ B.leafDim) (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    (k : ℕ) (hR : (jetCumulativeDim B.fiberRank B.leafDim k : ℝ) ≤ (Module.finrank K V : ℝ))
    (hlt : B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) <
      Submodule.arakelovSlope d ⊤) :
    F.step T ≠ ⊥ ∧ ∃ s : V, s ≠ 0 ∧ s ∈ F.step T := by
  obtain ⟨hne, s, _, hs0, hsT⟩ := exists_nonzero_jet_vanishing_section_of_bost_bound F B ht hpos
    hcap hjet top_ne_bot k (by rwa [finrank_top]) hlt
  rw [top_inf_eq] at hne
  exact ⟨hne, s, hs0, hsT⟩

/-- **Semistable Jet-Image Dimension Bound**: if `W` is slope-semistable (`1 ≤ m₀`, `1 ≤ t`,
`1 ≤ k`) and `Submodule.arakelovSlope d W` strictly exceeds Bost's `k`-horizon bound, then
`finrank K W - finrank K (W ⊓ F.step T) < jetCumulativeDim B.fiberRank B.leafDim k`. -/
theorem codim_jet_kernel_lt_jetCumulativeDim_of_bost_bound {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (F : DecreasingJetFiltration K V T) (B : BostJetSlopeEnvelope)
    (hm₀ : 1 ≤ B.fiberRank) (ht : 1 ≤ B.leafDim) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 ≤ B.positivityExcess)
    (hcap : ∀ i < T, F.gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ i < T, ∀ U : Submodule K V, F.step (i + 1) < U → U ≤ F.step i →
      Submodule.quotientArakelovSlope d (F.step (i + 1)) U ≤
        B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K V} (hW_ss : Submodule.IsSlopeSemistable d W)
    (hlt : B.constantOffset -
        B.positivityExcess * ((B.leafDim : ℝ) / ((B.leafDim : ℝ) + 1)) * ((k : ℝ) - 1) <
      Submodule.arakelovSlope d W) :
    Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V) <
      jetCumulativeDim B.fiberRank B.leafDim k := by
  by_contra hnot_lt
  have hle : jetCumulativeDim B.fiberRank B.leafDim k ≤
      Module.finrank K W - Module.finrank K (W ⊓ F.step T : Submodule K V) :=
    Nat.le_of_not_lt hnot_lt
  have hcap_pos := jetCumulativeDim_pos hm₀ B.leafDim hk
  have hrk_lt : Module.finrank K (W ⊓ F.step T : Submodule K V) < Module.finrank K W := by omega
  have hlt_sub : W ⊓ F.step T < W :=
    lt_of_le_of_ne inf_le_left fun hEq ↦
      hrk_lt.ne (congrArg (fun S : Submodule K V ↦ Module.finrank K S) hEq)
  have hsl_le_quot : Submodule.arakelovSlope d W ≤
      Submodule.quotientArakelovSlope d (W ⊓ F.step T) W := by
    by_cases hbot : W ⊓ F.step T = ⊥
    · rw [hbot, Submodule.quotientArakelovSlope_bot_left]
    · exact (Submodule.isSlopeSemistable_iff_le_quotientArakelovSlope.mp hW_ss).2
        (W ⊓ F.step T) hbot hlt_sub
  exact hlt.not_ge (hsl_le_quot.trans
    (quotientArakelovSlope_inf_step_le_bost_jet_bound F B ht hpos hcap hjet hlt_sub k
      (by exact_mod_cast hle)))

end FiniteDegreeVanishingSection

section AsymptoticLeafAlgebraicity

/-- **Bost's Asymptotic `d > t` Auxiliary-Section Existence Theorem** (Bost 2001, Theorem 2.1 &
§4.2.3): for an indexed family of finite-dimensional section spaces `V D` (`D : ℕ`) of Hilbert–
Samuel growth `c * D ^ d ≤ finrank K (V D)` (`0 < c`) along a formal leaf of dimension `1 ≤ t < d`
with uniform positive `S`-adelic radius excess `0 < α_pos ≤ (B D).positivityExcess`, linearly
bounded constant offset `(B D).constantOffset ≤ β_lead * D + δ_const`, and linear Arakelov slope
lower bound `γ * D + δ₀ ≤ arakelovSlope (d_deg D) ⊤`, there exists `D₀ : ℕ` such that for every
`D ≥ D₀`, `(F D).step (T D) ≠ ⊥` and `V D` contains a nonzero global section vanishing to order
`T D` along the formal leaf. -/
theorem exists_asymptotic_jet_vanishing_section_of_dim_gt
    {K : Type*} [DivisionRing K] (V : ℕ → Type*)
    [∀ D, AddCommGroup (V D)] [∀ D, Module K (V D)] [∀ D, FiniteDimensional K (V D)]
    (d_deg : ∀ D : ℕ, Submodule K (V D) → ℝ) [∀ D, Submodule.IsArakelovDegree (d_deg D)]
    (T : ℕ → ℕ) (F : ∀ D : ℕ, DecreasingJetFiltration K (V D) (T D))
    (B : ℕ → BostJetSlopeEnvelope) {m₀ t d : ℕ} (ht : 1 ≤ t) (htd : t < d)
    (hleaf : ∀ D : ℕ, (B D).leafDim = t) (hfiber : ∀ D : ℕ, (B D).fiberRank = m₀)
    {c α_pos : ℝ} (hc : 0 < c) (hα : 0 < α_pos)
    (hdim : ∀ D : ℕ, c * (D : ℝ) ^ d ≤ (Module.finrank K (V D) : ℝ))
    (hpos : ∀ D : ℕ, α_pos ≤ (B D).positivityExcess) (β_lead δ_const γ δ₀ : ℝ)
    (hoffset : ∀ D : ℕ, (B D).constantOffset ≤ β_lead * (D : ℝ) + δ_const)
    (hcap : ∀ D : ℕ, ∀ i < T D,
      (F D).gradedRank i ≤ jetHomogeneousDim (B D).fiberRank (B D).leafDim i)
    (hjet : ∀ D : ℕ, ∀ i < T D, ∀ U : Submodule K (V D),
      (F D).step (i + 1) < U → U ≤ (F D).step i →
        Submodule.quotientArakelovSlope (d_deg D) ((F D).step (i + 1)) U ≤
          (B D).gradedTargetSlopeBound i + (B D).radius.exactJetHeightBound i)
    (hslope : ∀ D : ℕ, γ * (D : ℝ) + δ₀ ≤ Submodule.arakelovSlope (d_deg D) ⊤) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      (F D).step (T D) ≠ ⊥ ∧ ∃ s : V D, s ≠ 0 ∧ s ∈ (F D).step (T D) := by
  obtain ⟨D₁, hD₁⟩ := bost_superlinear_divergence m₀ ht htd hc hα hdim β_lead γ (δ₀ - δ_const)
  refine ⟨max 1 D₁, fun D hD ↦ ?_⟩
  have hD_one : 1 ≤ D := le_trans (le_max_left 1 D₁) hD
  obtain ⟨k, hk_one, hk_cap, hk_lt⟩ := hD₁ D (le_trans (le_max_right 1 D₁) hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_one
  have hfin_pos : (0 : ℝ) < (Module.finrank K (V D) : ℝ) :=
    lt_of_lt_of_le (mul_pos hc (pow_pos hD_pos d)) (hdim D)
  have hfin_nat : 1 ≤ Module.finrank K (⊤ : Submodule K (V D)) := by
    rw [finrank_top]
    exact Nat.pos_of_ne_zero fun h0 ↦ hfin_pos.ne' (by simp [h0])
  have htop_ne : (⊤ : Submodule K (V D)) ≠ ⊥ := Submodule.one_le_finrank_iff.mp hfin_nat
  have hk_sub_nn : 0 ≤ (k : ℝ) - 1 := by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_one
    linarith
  have hpen_le : α_pos * (((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1)) ≤
      (B D).positivityExcess * (((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right (hpos D) (by positivity)
  have hstep_lt : (B D).constantOffset -
      (B D).positivityExcess * (((B D).leafDim : ℝ) / (((B D).leafDim : ℝ) + 1)) * ((k : ℝ) - 1) <
        Submodule.arakelovSlope (d_deg D) ⊤ := by
    rw [hleaf D]
    linarith [hoffset D, hslope D]
  have hk_cap' : (jetCumulativeDim (B D).fiberRank (B D).leafDim k : ℝ) ≤
      (Module.finrank K (⊤ : Submodule K (V D)) : ℝ) := by rwa [hfiber D, hleaf D, finrank_top]
  obtain ⟨hne, s, _, hs0, hsT⟩ := exists_nonzero_jet_vanishing_section_of_bost_bound (F D) (B D)
    ((hleaf D).symm ▸ ht) (hα.le.trans (hpos D)) (hcap D) (hjet D) htop_ne k hk_cap' hstep_lt
  rw [top_inf_eq] at hne
  exact ⟨hne, s, hs0, hsT⟩

/-- **Line-Bundle Tensor-Power Specialization (`E ⊗ L^{\otimes D}`)**: twisting a fixed envelope
`B` (`1 ≤ B.leafDim < d`, `0 < B.positivityExcess`) via `B.twistFiber ((D : ℝ) * θ_L)` produces
nonzero `T D`-order jet-vanishing sections for all sufficiently large `D`. -/
theorem exists_asymptotic_jet_vanishing_section_twistFiber
    {K : Type*} [DivisionRing K] (V : ℕ → Type*)
    [∀ D, AddCommGroup (V D)] [∀ D, Module K (V D)] [∀ D, FiniteDimensional K (V D)]
    (d_deg : ∀ D : ℕ, Submodule K (V D) → ℝ) [∀ D, Submodule.IsArakelovDegree (d_deg D)]
    (T : ℕ → ℕ) (F : ∀ D : ℕ, DecreasingJetFiltration K (V D) (T D))
    (B : BostJetSlopeEnvelope) {d : ℕ} (ht : 1 ≤ B.leafDim) (htd : B.leafDim < d)
    (hpos : 0 < B.positivityExcess) {c : ℝ} (hc : 0 < c)
    (hdim : ∀ D : ℕ, c * (D : ℝ) ^ d ≤ (Module.finrank K (V D) : ℝ))
    (θ_L γ δ₀ : ℝ)
    (hcap : ∀ D : ℕ, ∀ i < T D,
      (F D).gradedRank i ≤ jetHomogeneousDim B.fiberRank B.leafDim i)
    (hjet : ∀ D : ℕ, ∀ i < T D, ∀ U : Submodule K (V D),
      (F D).step (i + 1) < U → U ≤ (F D).step i →
        Submodule.quotientArakelovSlope (d_deg D) ((F D).step (i + 1)) U ≤
          (B.twistFiber ((D : ℝ) * θ_L)).gradedTargetSlopeBound i +
            B.radius.exactJetHeightBound i)
    (hslope : ∀ D : ℕ, γ * (D : ℝ) + δ₀ ≤ Submodule.arakelovSlope (d_deg D) ⊤) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      (F D).step (T D) ≠ ⊥ ∧ ∃ s : V D, s ≠ 0 ∧ s ∈ (F D).step (T D) :=
  exists_asymptotic_jet_vanishing_section_of_dim_gt V d_deg T F
    (fun D ↦ B.twistFiber ((D : ℝ) * θ_L)) ht htd (fun _ ↦ rfl) (fun _ ↦ rfl) hc hpos hdim
    (fun _ ↦ le_rfl) θ_L B.constantOffset γ δ₀
    (fun D ↦ by
      rw [BostJetSlopeEnvelope.twistFiber_constantOffset]
      linarith)
    hcap hjet hslope

end AsymptoticLeafAlgebraicity

/-! ### 4. Concrete Instantiation on Number-Field Polynomial Jet Towers & Sharpness -/

section PolynomialJetFiltrationBridge

/-- Bundled decreasing jet filtration of horizon `D + 1` on `BoundedDegPoly K t D`
(`MonomialIdx t D → K`) centered at `x₀ : Fin t → K`, with `step i = jetVanishingSubmodule x₀ i`. -/
def polynomialJetFiltration (K : Type*) [Field K] {t : ℕ} (D : ℕ) (x₀ : Fin t → K) :
    DecreasingJetFiltration K (MonomialIdx t D → K) (D + 1) where
  step i := jetVanishingSubmodule (D := D) x₀ i
  step_zero := jetVanishingSubmodule_zero x₀
  antitone := jetVanishingSubmodule_antitone x₀

@[simp]
theorem polynomialJetFiltration_step (K : Type*) [Field K] {t : ℕ} (D : ℕ) (x₀ : Fin t → K)
    (i : ℕ) :
    (polynomialJetFiltration K D x₀).step i = jetVanishingSubmodule (D := D) x₀ i := rfl

/-- Identification of `polynomialJetFiltration` with `DecreasingJetFiltration.ofJetMaps` cut out by
`jetPrincipalMap x₀`. -/
theorem polynomialJetFiltration_eq_ofJetMaps (K : Type*) [Field K] {t : ℕ} (D : ℕ)
    (x₀ : Fin t → K) :
    polynomialJetFiltration K D x₀ =
      DecreasingJetFiltration.ofJetMaps (jetPrincipalMap (D := D) x₀) (D + 1) := by
  ext i P
  rw [polynomialJetFiltration_step, mem_jetVanishingSubmodule_iff,
    DecreasingJetFiltration.mem_ofJetMaps_step_iff]

/-- Every `polynomialJetFiltration K D x₀` is exhausting at horizon `D + 1`. -/
theorem isExhausting_polynomialJetFiltration (K : Type*) [Field K] {t : ℕ} (D : ℕ)
    (x₀ : Fin t → K) :
    (polynomialJetFiltration K D x₀).IsExhausting := by
  rw [DecreasingJetFiltration.isExhausting_iff, polynomialJetFiltration_step,
    jetVanishingSubmodule_succ_deg]

/-- Intersected graded ranks of `polynomialJetFiltration` coincide with `subbundleJetRank`. -/
theorem polynomialJetFiltration_infGradedRank_eq {K : Type*} [Field K] {t D : ℕ} (x₀ : Fin t → K)
    (W : Submodule K (MonomialIdx t D → K)) (i : ℕ) :
    (polynomialJetFiltration K D x₀).infGradedRank W i = subbundleJetRank x₀ W i := by
  rw [DecreasingJetFiltration.infGradedRank_def, polynomialJetFiltration_step,
    polynomialJetFiltration_step]
  rfl

/-- **Exact Graded Rank Identity**: for `1 ≤ t` and `i ≤ D`,
`(polynomialJetFiltration K D x₀).gradedRank i = jetHomogeneousDim 1 t i`. -/
theorem polynomialJetFiltration_gradedRank_eq_jetHomogeneousDim (K : Type*) [Field K] {t D : ℕ}
    (ht : 1 ≤ t) (x₀ : Fin t → K) {i : ℕ} (hi : i ≤ D) :
    (polynomialJetFiltration K D x₀).gradedRank i = jetHomogeneousDim 1 t i := by
  rw [DecreasingJetFiltration.gradedRank_def, polynomialJetFiltration_step,
    polynomialJetFiltration_step, finrank_jetVanishingSubmodule_sub_succ_of_one_le x₀ ht hi,
    jetHomogeneousDim_eq_choose ht i, one_mul]

/-- Pointwise graded-rank upper bound across all orders `i : ℕ` (`1 ≤ t`). -/
theorem polynomialJetFiltration_gradedRank_le_jetHomogeneousDim (K : Type*) [Field K] {t D : ℕ}
    (ht : 1 ≤ t) (x₀ : Fin t → K) (i : ℕ) :
    (polynomialJetFiltration K D x₀).gradedRank i ≤ jetHomogeneousDim 1 t i := by
  by_cases hi : i ≤ D
  · exact (polynomialJetFiltration_gradedRank_eq_jetHomogeneousDim K ht x₀ hi).le
  · rw [(isExhausting_polynomialJetFiltration K D x₀).gradedRank_eq_zero_of_ge (by omega)]
    exact Nat.zero_le _

private lemma mem_jetVanishingSubmodule_zero_origin_iff {K : Type*} [Field K] {t D : ℕ}
    (i : ℕ) (P : MonomialIdx t D → K) :
    P ∈ jetVanishingSubmodule (D := D) (0 : Fin t → K) i ↔
      ∀ α : MonomialIdx t D, ∑ j, α.exp j < i → P α = 0 := by
  rw [mem_jetVanishingSubmodule_iff]
  refine ⟨fun h α hlt ↦ ?_, fun h m hm ↦ ?_⟩
  · have h0 := congrFun (h (∑ j, α.exp j) hlt) ⟨α.exp, rfl⟩
    rwa [jetPrincipalMap_apply_of_le 0 α.sum_le, taylorShift_zero, Pi.zero_apply] at h0
  · by_cases hm_le : m ≤ D
    · ext β
      rw [jetPrincipalMap_apply_of_le 0 hm_le, taylorShift_zero, Pi.zero_apply]
      exact h (β.toMonomialIdx hm_le) (β.sum_eq.trans_lt hm)
    · rw [jetPrincipalMap_of_gt 0 (by omega), LinearMap.zero_apply]

private lemma jetVanishingSubmodule_zero_origin_eq_biSup {K : Type*} [Field K] {t D : ℕ} (i : ℕ) :
    jetVanishingSubmodule (D := D) (0 : Fin t → K) i =
      ⨆ α ∈ Finset.univ.filter (fun α : MonomialIdx t D ↦ i ≤ ∑ j, α.exp j),
        (K ∙ Pi.single α (1 : K)) := by
  set S := Finset.univ.filter (fun α : MonomialIdx t D ↦ i ≤ ∑ j, α.exp j)
  refine le_antisymm ?_ ?_
  · intro P hP
    rw [mem_jetVanishingSubmodule_zero_origin_iff] at hP
    have hdecomp : P = ∑ α : MonomialIdx t D, P α • Pi.single α (1 : K) := by
      ext β
      simp [Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    by_cases hα : i ≤ ∑ j, α.exp j
    · exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩)
        (Submodule.mem_span_singleton.mpr ⟨P α, rfl⟩))
    · rw [hP α (by omega), zero_smul]
      exact Submodule.zero_mem _
  · refine iSup₂_le fun α hα ↦ ?_
    rw [Submodule.span_singleton_le_iff_mem, mem_jetVanishingSubmodule_zero_origin_iff]
    intro β hβ
    exact Pi.single_eq_of_ne (fun heq ↦ (heq ▸ hβ).not_ge (Finset.mem_filter.mp hα).2) 1

end PolynomialJetFiltrationBridge

section NumberFieldPolynomialTowerSlope

variable {K : Type*} [Field K] [NumberField K] {t D : ℕ}

private lemma adelicTwistDegree_refl_span_single_monomial (α₀ : MonomialIdx t D) :
    Submodule.adelicTwistDegree (LinearEquiv.refl K (MonomialIdx t D → K))
      (K ∙ Pi.single α₀ (1 : K)) = 0 := by
  let ψ : MonomialIdx t D ≃ Option { β : MonomialIdx t D // β ≠ α₀ } :=
    { toFun := fun β ↦ if h : β = α₀ then none else some ⟨β, h⟩
      invFun := fun o ↦ o.elim α₀ Subtype.val
      left_inv := fun β ↦ by
        by_cases h : β = α₀
        · simp [h]
        · simp [h]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some b => simp [b.2] }
  have hsingle : Pi.single α₀ (1 : K) =
      (fun o : Option { β : MonomialIdx t D // β ≠ α₀ } ↦ o.elim (1 : K) 0) ∘ ψ := by
    ext β
    simp only [Function.comp_apply, ψ, Equiv.coe_fn_mk]
    by_cases h : β = α₀
    · subst h
      simp
    · simp [h]
  have hmul : TauCeti.arakelovMulHeight
      (fun o : Option { β : MonomialIdx t D // β ≠ α₀ } ↦ o.elim (1 : K) 0) = 1 := by
    rw [← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero]
  rw [Submodule.adelicTwistDegree_def,
    show (K ∙ Pi.single α₀ (1 : K)).map
      (LinearEquiv.refl K (MonomialIdx t D → K)).toLinearMap =
      (K ∙ Pi.single α₀ (1 : K)) from Submodule.map_id _,
    Submodule.relativeSubspaceArakelovLogHeight_span_singleton, hsingle,
    TauCeti.arakelovLogHeight_comp_equiv, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    hmul, Real.log_one, neg_zero]

private lemma adelicTwistDegree_refl_biSup_span_single (S : Finset (MonomialIdx t D)) :
    Submodule.adelicTwistDegree (LinearEquiv.refl K (MonomialIdx t D → K))
      (⨆ α ∈ S, (K ∙ Pi.single α (1 : K))) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert α₀ s _ ih =>
    rw [Finset.iSup_insert]
    set d₀ := Submodule.adelicTwistDegree (LinearEquiv.refl K (MonomialIdx t D → K))
    set U : Submodule K (MonomialIdx t D → K) := K ∙ Pi.single α₀ (1 : K)
    set W : Submodule K (MonomialIdx t D → K) := ⨆ α ∈ s, (K ∙ Pi.single α (1 : K))
    have hU : d₀ U = 0 := adelicTwistDegree_refl_span_single_monomial α₀
    have hsm := Submodule.IsArakelovDegree.supermodular (d := d₀) U W
    linarith [Submodule.adelicTwistDegree_nonpos (LinearEquiv.refl K _) (U ⊓ W),
      Submodule.adelicTwistDegree_nonpos (LinearEquiv.refl K _) (U ⊔ W)]

/-- **Vanishing Step Degree in Taylor Coordinates**: over any number field `K`, every step
`jetVanishingSubmodule x₀ i` has `taylorAdelicDegree x₀` equal to `0`. -/
theorem taylorAdelicDegree_jetVanishingSubmodule_eq_zero (x₀ : Fin t → K) (i : ℕ) :
    taylorAdelicDegree (D := D) x₀ (jetVanishingSubmodule x₀ i) = 0 := by
  rw [taylorAdelicDegree_jetVanishingSubmodule, jetVanishingSubmodule_zero_origin_eq_biSup,
    adelicTwistDegree_refl_biSup_span_single]

/-- Every intermediate jet step submodule `jetVanishingSubmodule x₀ (i + 1) < U` has nonpositive
relative quotient slope under `taylorAdelicDegree x₀`. -/
theorem quotientArakelovSlope_taylorAdelicDegree_nonpos (x₀ : Fin t → K) (i : ℕ)
    {U : Submodule K (MonomialIdx t D → K)} (hlt : jetVanishingSubmodule x₀ (i + 1) < U) :
    Submodule.quotientArakelovSlope (taylorAdelicDegree (D := D) x₀)
      (jetVanishingSubmodule x₀ (i + 1)) U ≤ 0 := by
  have hsub_pos : 0 < (Module.finrank K U : ℝ) -
      (Module.finrank K (jetVanishingSubmodule (D := D) x₀ (i + 1)) : ℝ) :=
    sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hlt)
  rw [Submodule.quotientArakelovSlope_def,
    taylorAdelicDegree_jetVanishingSubmodule_eq_zero x₀ (i + 1), sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (taylorAdelicDegree_nonpos x₀ U) hsub_pos.le

/-- Twisting `taylorAdelicDegree x₀` by `θ : ℝ` via `adelicShiftDegree` bounds every step quotient
slope `Submodule.quotientArakelovSlope (adelicShiftDegree (taylorAdelicDegree x₀) θ) E_{i+1} U` by
`θ`. -/
theorem quotientArakelovSlope_adelicShift_taylorAdelicDegree_le (x₀ : Fin t → K) (θ : ℝ) (i : ℕ)
    {U : Submodule K (MonomialIdx t D → K)} (hlt : jetVanishingSubmodule x₀ (i + 1) < U) :
    Submodule.quotientArakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ)
      (jetVanishingSubmodule x₀ (i + 1)) U ≤ θ := by
  rw [quotientArakelovSlope_adelicShiftDegree _ θ hlt]
  linarith [quotientArakelovSlope_taylorAdelicDegree_nonpos x₀ i hlt]

/-- **Bost's Twisted Slope Inequality on Number-Field Polynomial Jet Towers**: over any number
field `K`, for `1 ≤ t`, `x₀ : Fin t → K`, `θ : ℝ`, and any envelope `B : BostJetSlopeEnvelope`
with `B.leafDim = t`, `B.fiberRank = 1`, `0 ≤ B.positivityExcess`, if step quotient slopes of
`adelicShiftDegree (taylorAdelicDegree x₀) θ` along `polynomialJetFiltration K D x₀` are bounded by
`B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i`, every nonzero submodule `W` of rank
`≥ jetCumulativeDim 1 t k` satisfies Bost's linear-decay slope bound. -/
theorem arakelovSlope_adelicShift_taylorAdelicDegree_le_bost_bound (ht : 1 ≤ t) (x₀ : Fin t → K)
    (θ : ℝ) (B : BostJetSlopeEnvelope) (hleaf : B.leafDim = t) (hfiber : B.fiberRank = 1)
    (hpos : 0 ≤ B.positivityExcess)
    (hjet : ∀ i < D + 1, ∀ U : Submodule K (MonomialIdx t D → K),
      jetVanishingSubmodule x₀ (i + 1) < U → U ≤ jetVanishingSubmodule x₀ i →
        Submodule.quotientArakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ)
          (jetVanishingSubmodule x₀ (i + 1)) U ≤
            B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K (MonomialIdx t D → K)} (hW : W ≠ ⊥) (k : ℕ)
    (hR : (jetCumulativeDim 1 t k : ℝ) ≤ (Module.finrank K W : ℝ)) :
    Submodule.arakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) W ≤
      B.constantOffset -
        B.positivityExcess * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hcap : ∀ i < D + 1, (polynomialJetFiltration K D x₀).gradedRank i ≤
      jetHomogeneousDim B.fiberRank B.leafDim i := fun i _ ↦ by
    rw [hfiber, hleaf]
    exact polynomialJetFiltration_gradedRank_le_jetHomogeneousDim K ht x₀ i
  have hb := arakelovSlope_subspace_le_bost_jet_bound (polynomialJetFiltration K D x₀) B
    (hleaf.symm ▸ ht) hpos hcap hjet hW
    (by rw [isExhausting_polynomialJetFiltration K D x₀, inf_bot_eq]) k (by rwa [hfiber, hleaf])
  rwa [hleaf] at hb

/-- **Horizon-Free `finrank ^ (1 / t)` Twisted Polynomial-Tower Slope Bound** over any number
field `K`. -/
theorem arakelovSlope_adelicShift_taylorAdelicDegree_le_bost_rpow (ht : 1 ≤ t) (x₀ : Fin t → K)
    (θ : ℝ) (B : BostJetSlopeEnvelope) (hleaf : B.leafDim = t) (hfiber : B.fiberRank = 1)
    (hpos : 0 ≤ B.positivityExcess)
    (hjet : ∀ i < D + 1, ∀ U : Submodule K (MonomialIdx t D → K),
      jetVanishingSubmodule x₀ (i + 1) < U → U ≤ jetVanishingSubmodule x₀ i →
        Submodule.quotientArakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ)
          (jetVanishingSubmodule x₀ (i + 1)) U ≤
            B.gradedTargetSlopeBound i + B.radius.exactJetHeightBound i)
    {W : Submodule K (MonomialIdx t D → K)} (hW : W ≠ ⊥) :
    Submodule.arakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) W ≤
      B.constantOffset - B.positivityExcess * ((t : ℝ) / ((t : ℝ) + 1)) *
        ((((Nat.factorial t : ℝ) * (Module.finrank K W : ℝ)) ^ (1 / (t : ℝ))) -
          ((t : ℝ) + 1)) := by
  have hcap : ∀ i < D + 1, (polynomialJetFiltration K D x₀).gradedRank i ≤
      jetHomogeneousDim B.fiberRank B.leafDim i := fun i _ ↦ by
    rw [hfiber, hleaf]
    exact polynomialJetFiltration_gradedRank_le_jetHomogeneousDim K ht x₀ i
  have hb := arakelovSlope_subspace_le_bost_rpow (polynomialJetFiltration K D x₀) B
    (hfiber.symm ▸ le_rfl) (hleaf.symm ▸ ht) hpos hcap hjet hW
    (by rw [isExhausting_polynomialJetFiltration K D x₀, inf_bot_eq])
    (hfiber.symm ▸ Submodule.one_le_finrank_iff.mpr hW)
  rwa [hleaf, hfiber, Nat.cast_one, div_one] at hb

/-- Exact maximal-slope attainment on `adelicShiftDegree (taylorAdelicDegree x₀) θ` certified via
`quotientArakelovSlope_adelicShift_taylorAdelicDegree_le`. -/
theorem maximalArakelovSlope_adelicShift_taylorAdelicDegree_eq (x₀ : Fin t → K) (θ : ℝ) :
    Submodule.maximalArakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) ⊤ = θ ∧
      Submodule.arakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) ⊤ = θ := by
  have hsl_top : Submodule.arakelovSlope
      (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) ⊤ = θ := by
    rw [arakelovSlope_adelicShiftDegree _ θ top_ne_bot, Submodule.arakelovSlope_def,
      taylorAdelicDegree_top, zero_div, zero_add]
  refine ⟨le_antisymm ?_ ?_, hsl_top⟩
  · exact maximalArakelovSlope_top_le_of_uniform_jet_bound
      (isExhausting_polynomialJetFiltration K D x₀) (fun _ ↦ θ) (fun _ ↦ 0) θ
      (fun i _ U hlt _ ↦ by
        rw [add_zero]
        exact quotientArakelovSlope_adelicShift_taylorAdelicDegree_le x₀ θ i hlt)
      (fun _ _ ↦ by rw [add_zero])
  · calc
      θ = Submodule.arakelovSlope (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) ⊤ :=
        hsl_top.symm
      _ ≤ Submodule.maximalArakelovSlope
          (adelicShiftDegree (taylorAdelicDegree (D := D) x₀) θ) ⊤ :=
        Submodule.arakelovSlope_le_maximalArakelovSlope top_ne_bot le_rfl

end NumberFieldPolynomialTowerSlope

section SharpnessAndParabolaLeaf

/-- Boosting an Arakelov degree `d` along the horizon kernel `F.step T` leaves all graded step
quotient slopes `Submodule.quotientArakelovSlope _ (F.step (i + 1)) U` (`i < T`) unchanged. -/
theorem quotientArakelovSlope_subspaceBoost_step_eq {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {T : ℕ} (F : DecreasingJetFiltration K V T)
    (d : Submodule K V → ℝ) (c : ℝ) {i : ℕ} (hi : i < T) {U : Submodule K V}
    (hlt : F.step (i + 1) < U) :
    Submodule.quotientArakelovSlope (Submodule.subspaceBoostDegree d (F.step T) c)
      (F.step (i + 1)) U = Submodule.quotientArakelovSlope d (F.step (i + 1)) U := by
  have hT_le_succ : F.step T ≤ F.step (i + 1) := F.antitone (by omega)
  rw [Submodule.quotientArakelovSlope_def, Submodule.quotientArakelovSlope_def,
    Submodule.subspaceBoostDegree_def, Submodule.subspaceBoostDegree_def,
    inf_eq_right.mpr (hT_le_succ.trans hlt.le), inf_eq_right.mpr hT_le_succ]
  congr 1
  ring

/-- **Equal-Dimension `d = t` Sharpness Barrier on `BoundedDegPoly K t D`**: when `d = t ≥ 1`,
`finrank = Nat.choose (D + t) t = jetCumulativeDim 1 t (D + 1)`, `step (D + 1) = ⊥`, and every
admissible horizon `k` satisfies `k ≤ D + 1`, so Bost's linear bound cannot drop below
`(β - α_pos * (t / (t + 1))) * D`. -/
theorem polynomialJetFiltration_equal_dim_barrier (K : Type*) [Field K] {t : ℕ} (ht : 1 ≤ t)
    (D : ℕ) (x₀ : Fin t → K) {β α_pos : ℝ} (hα : 0 ≤ α_pos) {k : ℕ}
    (hk_cap : (jetCumulativeDim 1 t k : ℝ) ≤ (Module.finrank K (BoundedDegPoly K t D) : ℝ)) :
    Module.finrank K (BoundedDegPoly K t D) = Nat.choose (D + t) t ∧
      Nat.choose (D + t) t = jetCumulativeDim 1 t (D + 1) ∧
      (polynomialJetFiltration K D x₀).step (D + 1) = ⊥ ∧
      k ≤ D + 1 ∧
      (β - α_pos * ((t : ℝ) / ((t : ℝ) + 1))) * (D : ℝ) ≤
        β * (D : ℝ) - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hfin : Module.finrank K (BoundedDegPoly K t D) = Nat.choose (D + t) t :=
    finrank_boundedDegPoly K t D
  have hcum : Nat.choose (D + t) t = jetCumulativeDim 1 t (D + 1) := by
    rw [← card_monomialIdx t D, card_monomialIdx_eq_jetCumulativeDim_one ht D]
  have hk_cap' : (jetCumulativeDim 1 t k : ℝ) ≤ (jetCumulativeDim 1 t (D + 1) : ℝ) := by
    rwa [hfin, hcum] at hk_cap
  have hk_nat : jetCumulativeDim 1 t k ≤ jetCumulativeDim 1 t (D + 1) := by exact_mod_cast hk_cap'
  have hk_le : k ≤ D + 1 := by
    by_contra hgt
    have hlt := jetCumulativeDim_strictMono (le_rfl : 1 ≤ 1) ht (by omega : D + 1 < k)
    omega
  exact ⟨hfin, hcum, isExhausting_polynomialJetFiltration K D x₀, hk_le,
    bost_equal_dim_linear_barrier le_rfl ht hα D k hk_cap'⟩

/-- Decreasing jet filtration of horizon `5` on `BoundedDegPoly K 2 2` (`d = 2`) induced by
pullback along the `t = 1` formal parabola leaf `z ↦ (z, z²)`. -/
def parabolaLeafFiltration (K : Type*) [Field K] :
    DecreasingJetFiltration K (MonomialIdx 2 2 → K) 5 where
  step k := leafJetVanishingSubmodule (K := K) k
  step_zero := leafJetVanishingSubmodule_zero
  antitone _ _ hij _ hP := by
    rw [mem_leafJetVanishingSubmodule_iff] at hP ⊢
    exact fun m hm ↦ hP m (hm.trans_le hij)

@[simp]
theorem parabolaLeafFiltration_step (K : Type*) [Field K] (k : ℕ) :
    (parabolaLeafFiltration K).step k = leafJetVanishingSubmodule (K := K) k := rfl

/-- Each graded step `i < 5` along `parabolaLeafFiltration K` has dimension
`1 = jetHomogeneousDim 1 1 i`. -/
theorem parabolaLeafFiltration_gradedRank_eq (K : Type*) [Field K] {i : ℕ} (hi : i < 5) :
    (parabolaLeafFiltration K).gradedRank i = jetHomogeneousDim 1 1 i := by
  rw [DecreasingJetFiltration.gradedRank_def, parabolaLeafFiltration_step,
    parabolaLeafFiltration_step, (finrank_leafJetVanishingSubmodule_sub_succ (K := K) hi).1,
    jetHomogeneousDim_one_var]

/-- At horizon `5`, `(parabolaLeafFiltration K).step 5` is spanned by `parabolaSection`
(`X₂ - X₁²`). -/
theorem parabolaLeafFiltration_step_five_eq_span (K : Type*) [Field K] :
    (parabolaLeafFiltration K).step 5 = K ∙ (parabolaSection (K := K)) := by
  rw [parabolaLeafFiltration_step, leafJetVanishingSubmodule_five, ker_leafJetPullback_eq_span]

/-- **`t = 1 < d = 2` Formal Parabola Leaf Sharpness Witness**: on `BoundedDegPoly K 2 2`,
`finrank = 6 > 5 = jetCumulativeDim 1 1 5`, forcing `parabolaLeafFiltration K` to be
non-exhausting at horizon `5` with explicit nonzero section `parabolaSection` in `step 5`. -/
theorem parabolaLeafFiltration_sharpness (K : Type*) [Field K] :
    ¬ (parabolaLeafFiltration K).IsExhausting ∧
      Module.finrank K (BoundedDegPoly K 2 2) = 6 ∧
      (jetCumulativeDim 1 1 5 : ℝ) < (Module.finrank K (BoundedDegPoly K 2 2) : ℝ) ∧
      Module.finrank K ((parabolaLeafFiltration K).step 5) = 1 ∧
      (parabolaSection : MonomialIdx 2 2 → K) ≠ 0 ∧
      parabolaSection ∈ (parabolaLeafFiltration K).step 5 := by
  have hfin6 : Module.finrank K (BoundedDegPoly K 2 2) = 6 := by
    rw [finrank_boundedDegPoly]
    decide
  have hfin5 : Module.finrank K ((parabolaLeafFiltration K).step 5) = 1 := by
    rw [parabolaLeafFiltration_step]
    exact (finrank_leafJetVanishingSubmodule_sub_succ (K := K) (by omega : 0 < 5)).2.2.2
  have hmem : parabolaSection ∈ (parabolaLeafFiltration K).step 5 := by
    rw [parabolaLeafFiltration_step_five_eq_span]
    exact Submodule.mem_span_singleton_self _
  have hnot_exh : ¬ (parabolaLeafFiltration K).IsExhausting := fun hbot ↦ by
    rw [DecreasingJetFiltration.isExhausting_iff] at hbot
    rw [hbot, finrank_bot] at hfin5
    omega
  have hlt_cap : (jetCumulativeDim 1 1 5 : ℝ) < (Module.finrank K (BoundedDegPoly K 2 2) : ℝ) := by
    rw [jetCumulativeDim_one_var, hfin6]
    norm_num
  exact ⟨hnot_exh, hfin6, hlt_cap, hfin5, parabolaSection_ne_zero, hmem⟩

end SharpnessAndParabolaLeaf

/-! ### 5. End-to-End Euclidean Fiber Synthesis with `SymmetricTensorSlope` -/

section EuclideanFiberSynthesis

/-- Canonical `BostJetSlopeEnvelope` associated to a Euclidean conormal bundle `Ω`, a Euclidean
target fiber `F_fib`, and an `S`-adelic leaf convergence radius `J`. -/
noncomputable def BostJetSlopeEnvelope.ofEuclideanFibers
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Ω : FramedLattice ι₁) (F_fib : FramedLattice ι₂) (J : AdelicJetRadius) :
    BostJetSlopeEnvelope where
  leafDim := Fintype.card ι₁
  fiberRank := Fintype.card ι₂
  cotangentMaxSlope := Ω.maxSlope
  fiberMaxSlope := F_fib.maxSlope
  radius := J

@[simp]
theorem BostJetSlopeEnvelope.ofEuclideanFibers_leafDim
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Ω : FramedLattice ι₁) (F_fib : FramedLattice ι₂) (J : AdelicJetRadius) :
    (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).leafDim = Fintype.card ι₁ := rfl

@[simp]
theorem BostJetSlopeEnvelope.ofEuclideanFibers_fiberRank
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Ω : FramedLattice ι₁) (F_fib : FramedLattice ι₂) (J : AdelicJetRadius) :
    (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).fiberRank = Fintype.card ι₂ := rfl

/-- **Euclidean-Fiber Bost–Chen Step Majorant**: combining Huayi Chen's symmetric-subbundle tensor
maximal slope bound `FramedLattice.maxSlope_symSubbundle_tensor_le` from `SymmetricTensorSlope`
with `AdelicJetRadius.exactJetHeightBound_le_linearJetHeightBound` bounds the order-`i` Euclidean
jet target slope plus morphism height by `constantOffset - positivityExcess * i`. -/
theorem maxSlope_symSubbundle_tensor_add_jetHeight_le_linear
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (Ω : FramedLattice ι₁) (F_fib : FramedLattice ι₂) (J : AdelicJetRadius) (i : ℕ) :
    ((Ω.symSubbundle i).tensor F_fib).maxSlope + J.exactJetHeightBound i ≤
      (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).constantOffset -
        (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).positivityExcess * (i : ℝ) := by
  have hchen := Ω.maxSlope_symSubbundle_tensor_le F_fib i
  have hrad := J.exactJetHeightBound_le_linearJetHeightBound i
  dsimp only [BostJetSlopeEnvelope.ofEuclideanFibers, BostJetSlopeEnvelope.constantOffset,
    BostJetSlopeEnvelope.positivityExcess]
  linarith

/-- **End-to-End Euclidean-Fiber Bost Multi-Order Jet Evaluation Slope Inequality**: if a rational
space `V` carries an Arakelov degree `d` and a decreasing jet filtration `F_jet` whose step-`i`
quotients are slope-bounded by
`((Ω.symSubbundle i).tensor F_fib).maxSlope + J.exactJetHeightBound i` for concrete Euclidean
bundles `Ω` and `F_fib`, then every nonzero `W` with `W ⊓ F_jet.step T = ⊥` satisfies Bost's
absorbed hockey-stick slope bound. -/
theorem arakelovSlope_subspace_le_of_euclideanJetFibers
    {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {T : ℕ} {d : Submodule ℚ V → ℝ} [Submodule.IsArakelovDegree d]
    (F_jet : DecreasingJetFiltration ℚ V T)
    (Ω : FramedLattice ι₁) (F_fib : FramedLattice ι₂) (J : AdelicJetRadius)
    (hpos : 0 ≤ (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).positivityExcess)
    (hcap : ∀ i < T, F_jet.gradedRank i ≤ jetHomogeneousDim (Fintype.card ι₂) (Fintype.card ι₁) i)
    (hjet : ∀ i < T, ∀ U : Submodule ℚ V, F_jet.step (i + 1) < U → U ≤ F_jet.step i →
      Submodule.quotientArakelovSlope d (F_jet.step (i + 1)) U ≤
        ((Ω.symSubbundle i).tensor F_fib).maxSlope + J.exactJetHeightBound i)
    {W : Submodule ℚ V} (hW : W ≠ ⊥) (hWT : W ⊓ F_jet.step T = ⊥) (k : ℕ)
    (hR : (jetCumulativeDim (Fintype.card ι₂) (Fintype.card ι₁) k : ℝ) ≤ (Module.finrank ℚ W : ℝ)) :
    Submodule.arakelovSlope d W ≤
      (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).constantOffset -
        (BostJetSlopeEnvelope.ofEuclideanFibers Ω F_fib J).positivityExcess *
          ((Fintype.card ι₁ : ℝ) / ((Fintype.card ι₁ : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hsl :=
    slope_subspace_le_weighted_jet_bound F_jet hW hWT
      (fun i ↦ ((Ω.symSubbundle i).tensor F_fib).maxSlope) J.exactJetHeightBound hjet
  have hsum_rk : ∑ i ∈ Finset.range T, truncInfRank F_jet W i = (Module.finrank ℚ W : ℝ) := by
    rw [sum_range_truncInfRank_eq, hWT, finrank_bot, Nat.cast_zero, sub_zero]
  have hrk_pos : 0 < ∑ i ∈ Finset.range T, truncInfRank F_jet W i :=
    hsum_rk.symm ▸ (by exact_mod_cast Submodule.one_le_finrank_iff.mpr hW)
  have hbost :=
    bost_linear_jet_sum_le_of_lt (r := truncInfRank F_jet W)
      (μ_step := fun i ↦ ((Ω.symSubbundle i).tensor F_fib).maxSlope + J.exactJetHeightBound i)
      T (Fintype.card ι₂) Fintype.card_pos k (truncInfRank_nonneg F_jet W)
      (fun i _ ↦ truncInfRank_le_jetHomogeneousDim F_jet W hcap i)
      (fun i _ ↦ maxSlope_symSubbundle_tensor_add_jetHeight_le_linear Ω F_fib J i)
      hpos hrk_pos (hsum_rk.symm ▸ hR)
  rw [sum_range_truncInfRank_mul_eq, hsum_rk] at hbost
  exact hsl.trans hbost

/-- Closed unramified ground `BostJetSlopeEnvelope` on the rank-`2` trivial lattice and rank-`1`
trivial target fiber. -/
noncomputable def trivialPlaneJetEnvelope : BostJetSlopeEnvelope :=
  BostJetSlopeEnvelope.ofEuclideanFibers
    (trivialFramedLattice (Fin 2)) (trivialFramedLattice (Fin 1)) unitDividedPowerJetRadius

/-- Closed `2`-adically ramified ground `BostJetSlopeEnvelope` on the rank-`2` hexagonal lattice
and rank-`2` trivial target fiber. -/
noncomputable def hexagonalDyadicJetEnvelope : BostJetSlopeEnvelope :=
  BostJetSlopeEnvelope.ofEuclideanFibers
    hexagonalLattice (trivialFramedLattice (Fin 2)) dyadicRamifiedJetRadius

/-- Dimension and rank evaluations for `trivialPlaneJetEnvelope` and `hexagonalDyadicJetEnvelope`.
-/
theorem ground_bostJetSlopeEnvelope_properties :
    trivialPlaneJetEnvelope.leafDim = 2 ∧
      trivialPlaneJetEnvelope.fiberRank = 1 ∧
      hexagonalDyadicJetEnvelope.leafDim = 2 ∧
      hexagonalDyadicJetEnvelope.fiberRank = 2 := by
  simp [trivialPlaneJetEnvelope, hexagonalDyadicJetEnvelope]

end EuclideanFiberSynthesis

end Arakelov.JetFiltrationSlope
