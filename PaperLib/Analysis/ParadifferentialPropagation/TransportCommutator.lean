module

public import PaperLib.Analysis.ParadifferentialPropagation.KernelCommutator

import Mathlib.Analysis.Normed.Lp.lpHolder
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Bahouri–Chemin–Danchin Dyadic Besov Transport Commutator Estimates

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let
`F` be a complex Banach space. Building on the dyadic Littlewood–Paley kernel commutator bounds,
band-limited Lipschitz regularity, and high-pass reverse Bernstein estimates in
`PaperLib.Analysis.ParadifferentialPropagation.KernelCommutator`, this module constructs Bony's
scalar action and dyadic transport commutator operators on inhomogeneous Besov spaces
`TauCeti.BesovSpace` and proves the sharp gradient-controlled weighted-`ℓ¹` commutator estimates.

## Main declarations

* `TauCeti.BesovSpace.bonyActionCLM`, `TauCeti.BesovSpace.bonyActionCLM_apply`: Bony scalar action
  `B^{n/p + 1}_{p, 1}(E; ℂ) × B^{s - 1}_{p, 1}(E; F) → B^{s - 1}_{p, 1}(E; F)`.
* `TauCeti.BesovSpace.commutatorBlock`, `TauCeti.BesovSpace.commutatorBlock_def`,
  `TauCeti.BesovSpace.commutatorBlock_add_left`, `TauCeti.BesovSpace.commutatorBlock_add_right`:
  dyadic scalar commutator block `[Δ_j, a] v ∈ Lᵖ(E; F)` and its algebraic `@[simp]` API.
* `TauCeti.BesovSpace.transportCommutatorBlock`, `TauCeti.BesovSpace.transportCommutatorBlock_def`,
  `TauCeti.BesovSpace.euclideanTransportCommutatorBlock`,
  `TauCeti.BesovSpace.euclideanTransportCommutatorBlock_def`: dyadic transport commutator blocks
  on general inner product spaces and Euclidean `B^s_{2, 1}(ℝⁿ; ℂ)`.
* `TauCeti.BesovSpace.exists_tsum_commutatorBlock_le`,
  `TauCeti.BesovSpace.exists_tsum_transportCommutatorBlock_le`,
  `TauCeti.BesovSpace.exists_tsum_euclideanTransportCommutatorBlock_le`: gradient-controlled
  Bahouri–Chemin–Danchin weighted-`ℓ¹` commutator estimates.
* `TauCeti.BesovSpace.exists_ne_zero_transportCommutatorBlock_real_complex`: active non-vacuity
  witness on `(ℝ, ℂ)`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal RealInnerProductSpace SchwartzMap

namespace TauCeti.BesovSpace

/-! ### 1. Bony Scalar Action and Dyadic Commutator Blocks -/

section BonyActionAndBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section ScalarBlocks

variable (φ : ContDiffBump (0 : E)) {s : ℝ} (hs_pos : 0 < s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹)

/-- **Bony scalar action `B^{n/p + 1}_{p, 1}(ℂ) × B^{s - 1}_{p, 1}(F) → B^{s - 1}_{p, 1}(F)`.**
Defined via Bony's decomposition `T_a v + T_v a + R(a, v)` whenever `0 < s < 1 + n / p` and
`1 ≤ p ≤ ∞`. -/
def bonyActionCLM :
    BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 →L[ℂ]
      BesovSpace F φ (s - 1) p 1 →L[ℂ] BesovSpace F φ (s - 1) p 1 :=
  let σ : ℝ := (finrank ℝ E : ℝ) * p.toReal⁻¹
  let hsup : σ < σ + 1 ∨ σ + 1 = σ ∧ (1 : ℝ≥0∞) = 1 := Or.inl (by linarith)
  let c₁ := (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1 (show (σ + 1) - (finrank ℝ E : ℝ) *
    (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 1 by simp [σ])).toContinuousLinearEquiv
  let ι_one : BesovSpace ℂ φ (σ + 1) p 1 →L[ℂ] BesovSpace ℂ φ 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    inclusion ℂ φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) ∘L
      c₁.toContinuousLinearMap ∘L inclusionOfExponentLE ℂ φ 1 (le_top : p ≤ (∞ : ℝ≥0∞))
  let c_v := (copyEquiv F φ (∞ : ℝ≥0∞) 1 (show (s - 1) - (finrank ℝ E : ℝ) *
    (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = s - 1 - σ by simp [σ])).toContinuousLinearEquiv
  let ι_vneg : BesovSpace F φ (s - 1) p 1 →L[ℂ] BesovSpace F φ (s - 1 - σ) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    inclusion F φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) ∘L
      c_v.toContinuousLinearMap ∘L inclusionOfExponentLE F φ 1 (le_top : p ≤ (∞ : ℝ≥0∞))
  let T₁ := (paraproductLinftyCLM φ (s - 1) p 1 (ContinuousLinearMap.lsmul ℂ ℂ (E := F))).comp
    (toLinftyOfSupercriticalCLM ℂ φ hsup)
  let c₂ := (copyEquiv F φ p 1 (show (σ + 1) + (s - 1 - σ) = s by ring)).toContinuousLinearEquiv
  let lift₂ := inclusion F φ p (show s - 1 ≤ s by linarith) le_rfl ∘L c₂.toContinuousLinearMap
  let T₂ := ((ContinuousLinearMap.compL ℂ _ _ _ lift₂).comp
    ((paraproductNegCLM φ (show s - 1 - σ < 0 by dsimp only [σ]; linarith) (σ + 1)
      (∞ : ℝ≥0∞) p p (∞ : ℝ≥0∞) 1 1
      (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).flip).comp ι_vneg)).flip
  let cR := (copyEquiv F φ p 1 (show 1 + (s - 1) = s by ring)).toContinuousLinearEquiv
  let liftR := inclusion F φ p (show s - 1 ≤ s by linarith) le_rfl ∘L cR.toContinuousLinearMap
  let R := (ContinuousLinearMap.compL ℂ _ _ _ liftR).comp
    ((resonantRemainderCLM φ (show 0 < 1 + (s - 1) by linarith) (∞ : ℝ≥0∞) p p (∞ : ℝ≥0∞) 1 1
      (ContinuousLinearMap.lsmul ℂ ℂ (E := F))).comp ι_one)
  T₁ + T₂ + R

/-- Explicit Bony decomposition formula for `bonyActionCLM`. -/
theorem bonyActionCLM_apply (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (v : BesovSpace F φ (s - 1) p 1) :
    let σ : ℝ := (finrank ℝ E : ℝ) * p.toReal⁻¹
    let hsup : σ < σ + 1 ∨ σ + 1 = σ ∧ (1 : ℝ≥0∞) = 1 := Or.inl (by linarith)
    let a_one : BesovSpace ℂ φ 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
      inclusion ℂ φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
        (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1
          (show (σ + 1) - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 1 by simp [σ])
          (inclusionOfExponentLE ℂ φ 1 (le_top : p ≤ (∞ : ℝ≥0∞)) a))
    let v_neg : BesovSpace F φ (s - 1 - σ) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
      inclusion F φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
        (copyEquiv F φ (∞ : ℝ≥0∞) 1
          (show (s - 1) - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = s - 1 - σ
            by simp [σ])
          (inclusionOfExponentLE F φ 1 (le_top : p ≤ (∞ : ℝ≥0∞)) v))
    bonyActionCLM F φ hs_pos hs_lt a v =
      paraproductLinftyCLM φ (s - 1) p 1 (ContinuousLinearMap.lsmul ℂ ℂ (E := F))
        (toLinftyOfSupercriticalCLM ℂ φ hsup a) v +
      inclusion F φ p (show s - 1 ≤ s by linarith) le_rfl
        (copyEquiv F φ p 1 (show (σ + 1) + (s - 1 - σ) = s by ring)
          (paraproductNegCLM φ (show s - 1 - σ < 0 by dsimp only [σ]; linarith) (σ + 1)
            (∞ : ℝ≥0∞) p p (∞ : ℝ≥0∞) 1 1
            (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).flip v_neg a)) +
      inclusion F φ p (show s - 1 ≤ s by linarith) le_rfl
        (copyEquiv F φ p 1 (show 1 + (s - 1) = s by ring)
          (resonantRemainderCLM φ (show 0 < 1 + (s - 1) by linarith) (∞ : ℝ≥0∞) p p
            (∞ : ℝ≥0∞) 1 1 (ContinuousLinearMap.lsmul ℂ ℂ (E := F)) a_one v)) := by rfl

/-- **Dyadic scalar commutator block `[Δ_j, a] v ∈ Lᵖ(E; F)`.**
Defined directly from `bonyActionCLM` and `holderL` as `Δ_j (a · v) - a · Δ_j v`. -/
def commutatorBlock (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (v : BesovSpace F φ (s - 1) p 1) (j : ℕ) : Lp F p (volume : Measure E) :=
  (bonyActionCLM F φ hs_pos hs_lt a v).block j -
    (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holderL volume (∞ : ℝ≥0∞) p p
      (toLinftyOfSupercriticalCLM ℂ φ (Or.inl (by linarith) : (finrank ℝ E : ℝ) * p.toReal⁻¹ <
        (finrank ℝ E : ℝ) * p.toReal⁻¹ + 1 ∨ _) a) (v.block j)

/-- Explicit definition of `TauCeti.BesovSpace.commutatorBlock`. -/
theorem commutatorBlock_def (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (v : BesovSpace F φ (s - 1) p 1) (j : ℕ) :
    commutatorBlock F φ hs_pos hs_lt a v j =
      (bonyActionCLM F φ hs_pos hs_lt a v).block j -
        (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holderL volume (∞ : ℝ≥0∞) p p
          (toLinftyOfSupercriticalCLM ℂ φ (Or.inl (by linarith) : (finrank ℝ E : ℝ) * p.toReal⁻¹ <
            (finrank ℝ E : ℝ) * p.toReal⁻¹ + 1 ∨ _) a) (v.block j) := by rfl

/-- Zero multiplier yields zero `commutatorBlock`. -/
@[simp]
theorem commutatorBlock_zero_left (v : BesovSpace F φ (s - 1) p 1) (j : ℕ) :
    commutatorBlock F φ hs_pos hs_lt 0 v j = 0 := by simp [commutatorBlock_def]

/-- Zero operand yields zero `commutatorBlock`. -/
@[simp]
theorem commutatorBlock_zero_right (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (j : ℕ) : commutatorBlock F φ hs_pos hs_lt a 0 j = 0 := by
  simp only [commutatorBlock_def, map_zero, block_zero, sub_self]

/-- Additivity of `commutatorBlock` in the multiplier `a`. -/
theorem commutatorBlock_add_left (a₁ a₂ : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (v : BesovSpace F φ (s - 1) p 1) (j : ℕ) :
    commutatorBlock F φ hs_pos hs_lt (a₁ + a₂) v j =
      commutatorBlock F φ hs_pos hs_lt a₁ v j + commutatorBlock F φ hs_pos hs_lt a₂ v j := by
  simp only [commutatorBlock_def, map_add, _root_.add_apply, block_add]; abel

/-- Additivity of `commutatorBlock` in the operand `v`. -/
theorem commutatorBlock_add_right (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (v₁ v₂ : BesovSpace F φ (s - 1) p 1) (j : ℕ) :
    commutatorBlock F φ hs_pos hs_lt a (v₁ + v₂) j =
      commutatorBlock F φ hs_pos hs_lt a v₁ j + commutatorBlock F φ hs_pos hs_lt a v₂ j := by
  simp only [commutatorBlock_def, map_add, block_add]; abel

/-- Scalar homogeneity of `commutatorBlock` in the multiplier `a`. -/
@[simp]
theorem commutatorBlock_smul_left (c : ℂ)
    (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1) (v : BesovSpace F φ (s - 1) p 1)
    (j : ℕ) : commutatorBlock F φ hs_pos hs_lt (c • a) v j =
      c • commutatorBlock F φ hs_pos hs_lt a v j := by
  simp only [commutatorBlock_def, map_smul, _root_.smul_apply, block_smul, smul_sub]

/-- Scalar homogeneity of `commutatorBlock` in the operand `v`. -/
@[simp]
theorem commutatorBlock_smul_right (c : ℂ)
    (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1) (v : BesovSpace F φ (s - 1) p 1)
    (j : ℕ) : commutatorBlock F φ hs_pos hs_lt a (c • v) j =
      c • commutatorBlock F φ hs_pos hs_lt a v j := by
  simp only [commutatorBlock_def, map_smul, block_smul, smul_sub]

end ScalarBlocks

section TransportBlocks

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E))
  {s : ℝ} (hs_pos : 0 < s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹)

/-- **Dyadic transport commutator block `R_j(a, u) = ∑_i [Δ_j, a_i] ∂_{b_i} u ∈ Lᵖ(E; F)`.** -/
def transportCommutatorBlock (a : ι → BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (u : BesovSpace F φ s p 1) (j : ℕ) : Lp F p (volume : Measure E) :=
  ∑ i : ι, commutatorBlock F φ hs_pos hs_lt (a i) (lineDerivOpCLM F φ s p 1 (b i) u) j

/-- Explicit definition of `TauCeti.BesovSpace.transportCommutatorBlock`. -/
theorem transportCommutatorBlock_def
    (a : ι → BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1) (u : BesovSpace F φ s p 1)
    (j : ℕ) : transportCommutatorBlock F b φ hs_pos hs_lt a u j =
      ∑ i : ι, commutatorBlock F φ hs_pos hs_lt (a i) (lineDerivOpCLM F φ s p 1 (b i) u) j := by rfl

/-- Zero velocity field yields zero `transportCommutatorBlock`. -/
@[simp]
theorem transportCommutatorBlock_zero_left (u : BesovSpace F φ s p 1) (j : ℕ) :
    transportCommutatorBlock F b φ hs_pos hs_lt 0 u j = 0 := by simp [transportCommutatorBlock_def]

/-- Zero transported field yields zero `transportCommutatorBlock`. -/
@[simp]
theorem transportCommutatorBlock_zero_right
    (a : ι → BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1) (j : ℕ) :
    transportCommutatorBlock F b φ hs_pos hs_lt a 0 j = 0 := by simp [transportCommutatorBlock_def]

/-- Scalar homogeneity of `transportCommutatorBlock` in `u`. -/
@[simp]
theorem transportCommutatorBlock_smul_right (c : ℂ)
    (a : ι → BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1) (u : BesovSpace F φ s p 1)
    (j : ℕ) : transportCommutatorBlock F b φ hs_pos hs_lt a (c • u) j =
      c • transportCommutatorBlock F b φ hs_pos hs_lt a u j := by
  simp [transportCommutatorBlock_def, Finset.smul_sum]

end TransportBlocks

end BonyActionAndBlocks

/-! ### 2. Band-Limited Identification and Low-Pass / Full-Norm Commutator Bounds -/

section CommutatorBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Band-limited Bony identity: if `𝓕 a` vanishes outside `closedBall 0 R`, then `bonyActionCLM a v`
is the distributional limit of `∑_{k < N} a_∞ · Δ_k v`. -/
private theorem tendsto_sum_holderL_bonyActionCLM_of_isVanishingOn {φ : ContDiffBump (0 : E)}
    {s : ℝ} (hs_pos : 0 < s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹)
    (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
    (v : BesovSpace F φ (s - 1) p 1) {R : ℝ}
    (hvan : IsVanishingOn (𝓕 a.toDistr : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ) :
    let hsup : (finrank ℝ E : ℝ) * p.toReal⁻¹ < (finrank ℝ E : ℝ) * p.toReal⁻¹ + 1 ∨
        (finrank ℝ E : ℝ) * p.toReal⁻¹ + 1 = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ (1 : ℝ≥0∞) = 1 :=
      Or.inl (by linarith)
    let a_inf := toLinftyOfSupercriticalCLM ℂ φ hsup a
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (((ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holderL volume (∞ : ℝ≥0∞) p p a_inf
          (v.block k) : Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 (bonyActionCLM F φ hs_pos hs_lt a v).toDistr) := by
  classical
  dsimp only
  let σ : ℝ := (finrank ℝ E : ℝ) * p.toReal⁻¹
  have hsup : σ < σ + 1 ∨ σ + 1 = σ ∧ (1 : ℝ≥0∞) = 1 := Or.inl (by linarith)
  let a_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) := toLinftyOfSupercriticalCLM ℂ φ hsup a
  let a_blk : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) :=
    (Lp.toBesovSpaceCLM ℂ φ (∞ : ℝ≥0∞) a_inf).block
  let B : ℂ →L[ℂ] F →L[ℂ] F := ContinuousLinearMap.lsmul ℂ ℂ
  let mulL := B.holderL (volume : Measure E) (∞ : ℝ≥0∞) p p
  set M : ℕ := φ.bonyOffset
  set K : ℕ := Nat.clog 2 (⌈R / φ.rIn⌉₊ + 1) + 1
  have hR_lt : R < (2 : ℝ) ^ (K - 1) * φ.rIn := by
    have h1 : R / φ.rIn < (⌈R / φ.rIn⌉₊ + 1 : ℕ) := by push_cast; linarith [Nat.le_ceil (R / φ.rIn)]
    have h2 : ((⌈R / φ.rIn⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
      simpa [K] using (Nat.cast_le (α := ℝ)).2 (Nat.le_pow_clog one_lt_two (⌈R / φ.rIn⌉₊ + 1))
    exact (div_lt_iff₀ φ.rIn_pos).1 (h1.trans_le h2)
  have ha_zero {m : ℕ} (hm : K ≤ m) : littlewoodPaleyBlock ℂ φ m a.toDistr = 0 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_add_one.2 (by omega)
    rw [littlewoodPaleyBlock_apply]
    refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hvan
      ((tsupport_comp_subset Complex.ofReal_zero _).trans
        ((φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset m').trans fun ξ hξ hmem ↦ ?_))
    have hpow : (2 : ℝ) ^ (K - 1) ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ one_le_two (by omega)
    nlinarith [hξ.1, φ.rIn_pos, mem_closedBall_zero_iff.1 hmem]
  have ha_inf_blk_zero {m : ℕ} (hm : K ≤ m) : a_blk m = 0 :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_zero,
        coe_block, Lp.toDistr_toBesovSpaceCLM, coe_toLinftyOfSupercriticalCLM, ha_zero hm]
  have ha_inf_eq_sum : ∀ N ≥ K, ∑ m ∈ Finset.range N, a_blk m = a_inf := fun N hN ↦
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_sum,
        coe_toLinftyOfSupercriticalCLM]
      have hlim := (tendsto_sum_littlewoodPaleyBlock φ a.toDistr).congr'
        (by filter_upwards [eventually_ge_atTop N] with n hn
            exact (Finset.sum_subset (Finset.range_mono hn) fun m _ hmN ↦
              ha_zero (by rw [Finset.mem_range] at hmN; omega)).symm)
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
        (tendsto_nhds_unique hlim tendsto_const_nhds).symm
      rw [coe_block, Lp.toDistr_toBesovSpaceCLM, coe_toLinftyOfSupercriticalCLM]
  let a_one : BesovSpace ℂ φ 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    inclusion ℂ φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
      (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1
        (show (σ + 1) - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 1 by simp [σ])
        (inclusionOfExponentLE ℂ φ 1 (le_top : p ≤ (∞ : ℝ≥0∞)) a))
  let v_neg : BesovSpace F φ (s - 1 - σ) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    inclusion F φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
      (copyEquiv F φ (∞ : ℝ≥0∞) 1
        (show (s - 1) - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = s - 1 - σ
          by simp [σ])
        (inclusionOfExponentLE F φ 1 (le_top : p ≤ (∞ : ℝ≥0∞)) v))
  have ha_one_blk (m : ℕ) : a_one.block m = a_blk m :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, coe_block, coe_block, Lp.toDistr_toBesovSpaceCLM,
        coe_toLinftyOfSupercriticalCLM]
      dsimp only [a_one]; rw [toDistr_inclusion, toDistr_copyEquiv, toDistr_inclusionOfExponentLE]
  have hT₁ := tendsto_sum_paraproductBlock_linfty (φ := φ) (s := s - 1) (p := p) (q := 1) B a_inf v
  have hT₂ := tendsto_sum_paraproductBlock_neg (φ := φ)
    (ht := show s - 1 - σ < 0 by dsimp only [σ]; linarith) (s := σ + 1)
    (p₁ := (∞ : ℝ≥0∞)) (p₂ := p) (p := p) (q₁ := (∞ : ℝ≥0∞)) (q₂ := 1) (q := 1) B.flip v_neg a
  have hR := tendsto_sum_resonantBlock (φ := φ) (hs := show 0 < 1 + (s - 1) by linarith)
    (p₁ := (∞ : ℝ≥0∞)) (p₂ := p) (p := p) (q₁ := (∞ : ℝ≥0∞)) (q₂ := 1) (q := 1) B a_one v
  have hsum_lim : Tendsto (fun N ↦
        (∑ k ∈ Finset.range N, ((Lp.paraproductBlock φ B (∞ : ℝ≥0∞) p p a_blk v.block k :
            Lp F p volume) : 𝓢'(E, F))) +
        (∑ k ∈ Finset.range N, ((Lp.paraproductBlock φ B.flip (∞ : ℝ≥0∞) p p v_neg.block a.block k :
            Lp F p volume) : 𝓢'(E, F))) +
        (∑ k ∈ Finset.range N, ((Lp.resonantBlock φ B (∞ : ℝ≥0∞) p p a_one.block v.block k :
            Lp F p volume) : 𝓢'(E, F))))
      atTop (𝓝 (bonyActionCLM F φ hs_pos hs_lt a v).toDistr) := by
    simpa only [bonyActionCLM_apply, toDistr_add, toDistr_inclusion, toDistr_copyEquiv] using
      (hT₁.add hT₂).add hR
  have hT₂_eq (k : ℕ) : Lp.paraproductBlock φ B.flip (∞ : ℝ≥0∞) p p v_neg.block a.block k =
      Lp.paraproductBlock φ B.flip p (∞ : ℝ≥0∞) p v.block a_blk k := by
    by_cases hk : k < M
    · rw [Lp.paraproductBlock_of_lt _ _ hk, Lp.paraproductBlock_of_lt _ _ hk]
    have hkle : M ≤ k := not_lt.1 hk
    rw [Lp.paraproductBlock_of_le _ _ hkle, Lp.paraproductBlock_of_le _ _ hkle]
    refine Lp.ext ?_
    rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
    have hv_ae (m : ℕ) : (v_neg.block m : E → F) =ᵐ[volume] (v.block m : E → F) :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq (v_neg.block m)
        ((Lp.memLp (v.block m)).locallyIntegrable Fact.out) fun ψ ↦ by
        have hv_d : v_neg.toDistr = v.toDistr := by
          dsimp only [v_neg]
          rw [toDistr_inclusion, toDistr_copyEquiv, toDistr_inclusionOfExponentLE]
        rw [← Lp.toTemperedDistribution_apply, coe_block, hv_d, ← coe_block,
          Lp.toTemperedDistribution_apply]
    have ha_ae : (a.block k : E → ℂ) =ᵐ[volume] (a_blk k : E → ℂ) :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq (a.block k)
        ((Lp.memLp _).locallyIntegrable Fact.out) fun ψ ↦ by
        rw [← Lp.toTemperedDistribution_apply, coe_block,
          show littlewoodPaleyBlock ℂ φ k a.toDistr = (a_blk k : 𝓢'(E, ℂ)) by
            rw [coe_block, Lp.toDistr_toBesovSpaceCLM, coe_toLinftyOfSupercriticalCLM],
          Lp.toTemperedDistribution_apply]
    have hsum_ae :
        ((∑ m ∈ Finset.range (k - M + 1), v_neg.block m : Lp F (∞ : ℝ≥0∞) volume) : E → F)
          =ᵐ[volume] ((∑ m ∈ Finset.range (k - M + 1), v.block m : Lp F p volume) : E → F) := by
      have hall := (ae_ball_iff (Finset.countable_toSet _)).2
        fun m (_ : m ∈ Finset.range (k - M + 1)) ↦ hv_ae m
      filter_upwards [Lp.coeFn_finsetSum (Finset.range (k - M + 1)) v_neg.block,
        Lp.coeFn_finsetSum (Finset.range (k - M + 1)) v.block, hall] with x hx1 hx2 hxm
      rw [hx1, hx2, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m hm ↦ hxm m hm
    filter_upwards [B.flip.coeFn_holder (p := (∞ : ℝ≥0∞)) (q := p) (r := p) (μ := volume)
        (∑ m ∈ Finset.range (k - M + 1), v_neg.block m) (a.block k),
      B.flip.coeFn_holder (p := p) (q := (∞ : ℝ≥0∞)) (r := p) (μ := volume)
        (∑ m ∈ Finset.range (k - M + 1), v.block m) (a_blk k), hsum_ae, ha_ae] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (K + M)] with N hN
  have hfin := Lp.sum_holderL_eq_paraproduct_add_resonant (φ := φ) (B := B)
    (p₁ := (∞ : ℝ≥0∞)) (p₂ := p) (p := p) a_blk v.block N
  have hlhs : mulL (∑ m ∈ Finset.range N, a_blk m) (∑ k ∈ Finset.range N, v.block k) =
      ∑ k ∈ Finset.range N, mulL a_inf (v.block k) := by rw [ha_inf_eq_sum N (by omega), map_sum]
  have hIco₁ : ∑ k ∈ Finset.Ico M N, Lp.paraproductBlock φ B (∞ : ℝ≥0∞) p p a_blk v.block k =
      ∑ k ∈ Finset.range N, Lp.paraproductBlock φ B (∞ : ℝ≥0∞) p p a_blk v.block k :=
    Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun k hk hkIco ↦
      Lp.paraproductBlock_of_lt _ _
        (by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hkIco; omega)
  have hIco₂ : ∑ k ∈ Finset.Ico M N, Lp.paraproductBlock φ B.flip p (∞ : ℝ≥0∞) p v.block a_blk k =
      ∑ k ∈ Finset.range N, Lp.paraproductBlock φ B.flip (∞ : ℝ≥0∞) p p v_neg.block a.block k :=
    (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun k hk hkIco ↦
      Lp.paraproductBlock_of_lt _ _
        (by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hkIco; omega)).trans
      (Finset.sum_congr rfl fun k _ ↦ (hT₂_eq k).symm)
  have hRes : ∑ k ∈ Finset.range N,
      ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N), mulL (a_blk k) (v.block m) =
      ∑ k ∈ Finset.range N, Lp.resonantBlock φ B (∞ : ℝ≥0∞) p p a_one.block v.block k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Lp.resonantBlock_apply, ha_one_blk k]
    by_cases hkK : k < K
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    · simp only [ha_inf_blk_zero (not_lt.1 hkK), map_zero, _root_.zero_apply, Finset.sum_const_zero]
  rw [show B.holderL volume (∞ : ℝ≥0∞) p p = mulL from rfl] at hfin
  rw [hlhs, hIco₁, hIco₂, hRes] at hfin
  simpa only [Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_add] using
    (congrArg (fun x : Lp F p volume ↦ (x : 𝓢'(E, F))) hfin).symm

/-- Low-pass commutator bound for `a₀ = Δ_0 a`, controlled strictly by `‖∇ a‖_{B^{n/p}_{p, 1}}`. -/
private theorem exists_tsum_commutatorBlock_lowPassZero_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {s : ℝ} (hs_pos : 0 < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
        (v : BesovSpace F φ (s - 1) p 1),
        let a₀ := truncation ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1)
          ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 1 1 a
        Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a₀ v j‖) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a₀ v j‖) ≤
          C * (∑ k : ι, ‖lineDerivOpCLM ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 (b k) a‖) *
            ‖v‖ := by
  let σ : ℝ := (finrank ℝ E : ℝ) * p.toReal⁻¹
  have hsup : σ < σ + 1 ∨ σ + 1 = σ ∧ (1 : ℝ≥0∞) = 1 := Or.inl (by linarith)
  let B : ℂ →L[ℂ] F →L[ℂ] F := ContinuousLinearMap.lsmul ℂ ℂ
  obtain ⟨C_lip, hC_lip, hlip⟩ := exists_lipschitz_rep_of_isVanishingOn_fourier (E := E) b
  obtain ⟨C_comm, hC_comm, hcomm⟩ := exists_littlewoodPaleyBlock_commutator_le (E := E) φ
  obtain ⟨K_lp, hK_lp, hlp⟩ := Lp.exists_lp_block_norm_le (E := E) φ
  obtain ⟨L_lp, hL_lp⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  set L : ℕ := max (max (Nat.clog 2 ⌈2 * φ.rOut / φ.rIn⌉₊ + 3) 3) L_lp
  have hL3 : 3 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h2rOut_le : 2 * φ.rOut ≤ (2 : ℝ) ^ (L - 3) * φ.rIn := by
    have h2 : (⌈2 * φ.rOut / φ.rIn⌉₊ : ℝ) ≤ (2 : ℝ) ^ (L - 3) := by
      exact_mod_cast (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega))
    exact (div_le_iff₀ φ.rIn_pos).1 ((Nat.le_ceil _).trans h2)
  let c_g := (copyEquiv ℂ φ p 1 (add_sub_cancel_right σ 1)).toContinuousLinearEquiv
  let Emb_g : BesovSpace ℂ φ ((σ + 1) - 1) p 1 →L[ℂ] Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) :=
    toLinftyCLM ℂ φ p ∘L c_g.toContinuousLinearMap
  set C : ℝ := (2 * L : ℝ) * (2 : ℝ) ^ ((|s - 1| + 1) * L) * (C_comm * C_lip * K_lp * ‖Emb_g‖)
  refine ⟨C, by positivity, fun a v ↦ ?_⟩
  dsimp only
  let a₀ : BesovSpace ℂ φ (σ + 1) p 1 := truncation ℂ φ (σ + 1) (σ + 1) p 1 1 1 a
  let a₀_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) := toLinftyOfSupercriticalCLM ℂ φ hsup a₀
  have ha₀_distr : a₀.toDistr = littlewoodPaleyBlock ℂ φ 0 a.toDistr := by
    simp [a₀, toDistr_truncation]
  have hvan_a₀ : IsVanishingOn (𝓕 (a₀_inf : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 φ.rOut)ᶜ := by
    rw [coe_toLinftyOfSupercriticalCLM, ha₀_distr]
    simpa using isVanishingOn_fourier_littlewoodPaleyBlock φ 0 a.toDistr
  have hgrad_ex (m : ι) : ∃ g : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E),
      ∂_{b m} (a₀_inf : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) ∧
      ‖g‖ ≤ K_lp * ‖Emb_g‖ * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m) a‖ := by
    set d_m := Emb_g (lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m) a)
    obtain ⟨g, hgd, hgn⟩ := hlp (F := ℂ) 0 d_m
    refine ⟨g, ?_, ?_⟩
    · rw [← hgd, coe_toLinftyOfSupercriticalCLM, ha₀_distr, ← littlewoodPaleyBlock_lineDerivOp_comm]
      congr 1; simp [d_m, Emb_g, c_g]
    · exact (hgn.trans (mul_le_mul_of_nonneg_left (Emb_g.le_opNorm _) hK_lp)).trans_eq (by ring)
  choose g hg_deriv hg_norm using hgrad_ex
  obtain ⟨hRep, hhRep, hhRep_eq, hhRep_lip⟩ := hlip φ.rOut_pos a₀_inf g hvan_a₀ hg_deriv
  set G_a : ℝ := ∑ m : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m) a‖
  have hG_a_nn : 0 ≤ G_a := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_le : C_lip * (∑ m : ι, ‖g m‖) ≤ C_lip * K_lp * ‖Emb_g‖ * G_a := by
    calc C_lip * (∑ m : ι, ‖g m‖)
        ≤ C_lip * ∑ m : ι, K_lp * ‖Emb_g‖ * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m) a‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hg_norm m) hC_lip
      _ = C_lip * K_lp * ‖Emb_g‖ * G_a := by rw [← Finset.mul_sum]; ring
  have hlim_a₀ := tendsto_sum_holderL_bonyActionCLM_of_isVanishingOn hs_pos hs_lt a₀ v
    (by rwa [← coe_toLinftyOfSupercriticalCLM (h := hsup)])
  have hcomm_k (j k : ℕ) :
      ∃ w : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j ((B.holderL volume (∞ : ℝ≥0∞) p p a₀_inf (v.block k) :
            Lp F p volume) : 𝓢'(E, F)) -
          ((B.holderL volume (∞ : ℝ≥0∞) p p a₀_inf
            ((Lp.toBesovSpaceCLM F φ p (v.block k)).block j) : Lp F p volume) : 𝓢'(E, F)) =
          (w : 𝓢'(E, F)) ∧
        ‖w‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * K_lp * ‖Emb_g‖ * G_a) * ‖v.block k‖ := by
    obtain ⟨w, hw_d, hw_n⟩ := hcomm j hhRep (by positivity : 0 ≤ C_lip * (∑ m : ι, ‖g m‖))
      hhRep_lip (v.block k) ((Lp.toBesovSpaceCLM F φ p (v.block k)).block j)
      (by symm; rw [coe_block, Lp.toDistr_toBesovSpaceCLM])
    exact ⟨w, by simpa [hhRep_eq, B] using hw_d, hw_n.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le (by positivity)) (norm_nonneg _))⟩
  choose w hw_d hw_n using hcomm_k
  have hblk_zero (j k : ℕ) (hsep : k + L ≤ j ∨ j + L ≤ k) :
      littlewoodPaleyBlock F φ j ((B.holderL volume (∞ : ℝ≥0∞) p p a₀_inf (v.block k) :
          Lp F p volume) : 𝓢'(E, F)) = 0 := by
    rw [littlewoodPaleyBlock_apply]
    rcases hsep with hkj | hjk
    · have hk_out : IsVanishingOn (𝓕 (v.block k : 𝓢'(E, F)) : 𝓢'(E, F))
          (closedBall 0 ((2 : ℝ) ^ k * φ.rOut))ᶜ := by
        rw [coe_block]; exact isVanishingOn_fourier_littlewoodPaleyBlock φ k v.toDistr
      have hprod := isVanishingOn_fourier_holderL_closedBall_compl
        (p₁ := (∞ : ℝ≥0∞)) (p₂ := p) (p := p) B φ.rOut_pos
        (mul_pos (pow_pos two_pos k) φ.rOut_pos) hvan_a₀ hk_out
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hprod
        ((tsupport_comp_subset Complex.ofReal_zero _).trans
          ((φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans fun ξ hξ hmem ↦ ?_))
      have hsum_le : φ.rOut + (2 : ℝ) ^ k * φ.rOut ≤ (2 : ℝ) ^ k * (2 * φ.rOut) := by
        nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k), φ.rOut_pos]
      have h2_le : 2 * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (L - 3) * φ.rIn)) ≤ (2 : ℝ) ^ j' * φ.rIn := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le
      nlinarith [hξ.1, h2rOut_le, pow_pos (two_pos (α := ℝ)) k, mem_closedBall_zero_iff.1 hmem,
        φ.rIn_pos, φ.rOut_pos]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
      have hk_ann : IsVanishingOn (𝓕 (v.block (k' + 1) : 𝓢'(E, F)) : 𝓢'(E, F))
          (ball 0 ((2 : ℝ) ^ k' * φ.rIn) ∪ (closedBall 0 ((2 : ℝ) ^ (k' + 1) * φ.rOut))ᶜ) := by
        rw [coe_block]
        refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ k' v.toDistr).mono fun _ hξ ↦ ?_
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff] at hξ ⊢; tauto
      have hr_lt : φ.rOut < (2 : ℝ) ^ k' * φ.rIn := by
        have hpow : (2 : ℝ) ^ (L - 3) ≤ (2 : ℝ) ^ k' := pow_le_pow_right₀ one_le_two (by omega)
        nlinarith [h2rOut_le, φ.rIn_pos, φ.rOut_pos]
      have hprod := isVanishingOn_fourier_holderL_ball
        (p₁ := (∞ : ℝ≥0∞)) (p₂ := p) (p := p) B φ.rOut_pos
        (mul_pos (pow_pos two_pos (k' + 1)) φ.rOut_pos) hr_lt hvan_a₀
        (hk_ann.mono Set.subset_union_right) (hk_ann.mono Set.subset_union_left)
      refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hprod
        ((tsupport_comp_subset Complex.ofReal_zero _).trans
          ((φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans
            (closedBall_subset_ball ?_)))
      have h1 : (2 : ℝ) ^ j * φ.rOut + φ.rOut ≤ (2 : ℝ) ^ j * (2 * φ.rOut) := by
        nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := j), φ.rOut_pos]
      have hpow2 : 2 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (L - 3)) ≤ (2 : ℝ) ^ k' := by
        rw [← mul_assoc, ← pow_succ', ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
      nlinarith [h2rOut_le, pow_pos (two_pos (α := ℝ)) j, φ.rIn_pos, φ.rOut_pos]
  have hcomm_eq (j : ℕ) :
      commutatorBlock F φ hs_pos hs_lt a₀ v j = ∑ k ∈ Finset.Ico (j - L) (j + L), w j k := by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, commutatorBlock_def, Lp.toTemperedDistribution_sub,
      coe_block, Lp.toTemperedDistribution_sum]
    have hΔ_action : littlewoodPaleyBlock F φ j (bonyActionCLM F φ hs_pos hs_lt a₀ v).toDistr =
        ∑ k ∈ Finset.Ico (j - L) (j + L), littlewoodPaleyBlock F φ j
          ((B.holderL volume (∞ : ℝ≥0∞) p p a₀_inf (v.block k) : Lp F p volume) : 𝓢'(E, F)) := by
      refine tendsto_nhds_unique
        ((((littlewoodPaleyBlock F φ j).continuous.tendsto _).comp hlim_a₀).congr' ?_)
        tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (j + L)] with N hN
      dsimp only [Function.comp_apply]; rw [map_sum]
      exact (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (by
        have := (Finset.mem_Ico.1 hk).2; omega)) fun k hk hkIco ↦
        hblk_zero j k (by rw [Finset.mem_Ico] at hkIco; omega)).symm
    have hvj_eq := block_eq_sum_Ico_block (L := L)
      (fun j k hjk ↦ hL_lp j k (by omega)) v j
    rw [hΔ_action, hvj_eq, map_sum, Lp.toTemperedDistribution_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hw_d j k
  set K₀ : ℝ := C_comm * C_lip * K_lp * ‖Emb_g‖
  let term : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ ((|s - 1| + 1) * L) * K₀ * G_a * ((2 : ℝ) ^ ((s - 1) * k) * ‖v.block k‖)
  have hwin := summable_sum_Ico_and_tsum_le (b := term) (fun _ ↦ by dsimp only [term]; positivity)
    ((summable_rpow_mul_norm_block_one v).mul_left _) L
  have hpoint (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a₀ v j‖ ≤
      ∑ k ∈ Finset.Ico (j - L) (j + L), term k := by
    rw [hcomm_eq j]
    refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
      (Finset.mul_sum ..)).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have h1 := mul_le_mul_of_nonneg_left (hw_n j k) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (s * j))
    have h2 := mul_le_mul_of_nonneg_right (rpow_mul_rpow_neg_le_of_mem_Ico (s := s) hk)
      (by positivity : 0 ≤ K₀ * G_a * ‖v.block k‖)
    exact (h1.trans_eq (by dsimp only [K₀]; ring)).trans (h2.trans_eq (by dsimp only [term]; ring))
  have hsum_comm := hwin.1.of_nonneg_of_le (fun _ ↦ by positivity) hpoint
  refine ⟨hsum_comm, (hsum_comm.tsum_le_tsum hpoint hwin.1).trans (hwin.2.trans_eq ?_)⟩
  dsimp only [term]; rw [tsum_mul_left, tsum_rpow_mul_norm_block_one v]
  dsimp only [C, K₀, G_a]; ring

/-- Algebraic rearrangement of a dyadic commutator block once `T₁` and `v.block j` are expanded
over the sliding window `Ico (j - L) (j + L)`. -/
private theorem commutatorBlock_decomp_of_paraproduct {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (a_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E))
    (v : BesovSpace F φ (s - 1) p 1) (U_j : Lp F p (volume : Measure E))
    (S : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E)) (L j : ℕ)
    (w : ℕ → Lp F p (volume : Measure E))
    (hv : v.block j = ∑ k ∈ Finset.Ico (j - L) (j + L),
      (Lp.toBesovSpaceCLM F φ p (v.block k)).block j)
    (hw_d : ∀ k : ℕ,
      littlewoodPaleyBlock F φ j
          (((ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holderL volume (∞ : ℝ≥0∞) p p
            (S j) (v.block k) : Lp F p volume) : 𝓢'(E, F)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holderL volume (∞ : ℝ≥0∞) p p
          (S j) ((Lp.toBesovSpaceCLM F φ p (v.block k)).block j) : Lp F p volume) : 𝓢'(E, F)) =
        (w k : 𝓢'(E, F))) :
    let B : ℂ →L[ℂ] F →L[ℂ] F := ContinuousLinearMap.lsmul ℂ ℂ
    (∑ k ∈ Finset.Ico (j - L) (j + L),
        (Lp.toBesovSpaceCLM F φ p (B.holderL volume (∞ : ℝ≥0∞) p p (S k) (v.block k))).block j) +
      U_j - B.holderL volume (∞ : ℝ≥0∞) p p a_inf (v.block j) =
      U_j - B.holderL volume (∞ : ℝ≥0∞) p p (a_inf - S j) (v.block j) +
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        ((Lp.toBesovSpaceCLM F φ p
          (B.holderL volume (∞ : ℝ≥0∞) p p (S k - S j) (v.block k))).block j + w k) := by
  dsimp only
  let B : ℂ →L[ℂ] F →L[ℂ] F := ContinuousLinearMap.lsmul ℂ ℂ
  let mulL := B.holderL (volume : Measure E) (∞ : ℝ≥0∞) p p
  let toB := Lp.toBesovSpaceCLM F φ p
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistributionCLM_apply]
  have hterm_eq (k : ℕ) : (((toB (mulL (S k - S j) (v.block k))).block j + w k : Lp F p volume) :
      𝓢'(E, F)) = ((toB (mulL (S k) (v.block k))).block j : 𝓢'(E, F)) -
      ((mulL (S j) ((toB (v.block k)).block j) : Lp F p volume) : 𝓢'(E, F)) := by
    rw [Lp.toTemperedDistribution_add, ← hw_d k, coe_block, coe_block,
      Lp.toDistr_toBesovSpaceCLM, Lp.toDistr_toBesovSpaceCLM, map_sub, _root_.sub_apply,
      Lp.toTemperedDistribution_sub, map_sub]; abel
  have hsum_eq :
      ((∑ k ∈ Finset.Ico (j - L) (j + L), ((toB (mulL (S k - S j) (v.block k))).block j + w k) :
        Lp F p volume) : 𝓢'(E, F)) =
      ((∑ k ∈ Finset.Ico (j - L) (j + L), (toB (mulL (S k) (v.block k))).block j :
        Lp F p volume) : 𝓢'(E, F)) - ((mulL (S j) (v.block j) : Lp F p volume) : 𝓢'(E, F)) := by
    rw [Lp.toTemperedDistribution_sum, Finset.sum_congr rfl fun k _ ↦ hterm_eq k,
      Finset.sum_sub_distrib, ← Lp.toTemperedDistribution_sum,
      ← Lp.toTemperedDistribution_sum, ← map_sum, ← hv]
  rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub, hsum_eq, map_sub,
    _root_.sub_apply, Lp.toTemperedDistribution_sub]; abel

/-- High-pass commutator bound controlled by the full norm `‖a‖_{B^{n/p + 1}_{p, 1}} * ‖v‖`. -/
private theorem exists_tsum_commutatorBlock_fullNorm_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {s : ℝ} (hs_pos : 0 < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
        (v : BesovSpace F φ (s - 1) p 1),
        Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖) ≤
          C * ‖a‖ * ‖v‖ := by
  let σ : ℝ := (finrank ℝ E : ℝ) * p.toReal⁻¹
  have hsup : σ < σ + 1 ∨ σ + 1 = σ ∧ (1 : ℝ≥0∞) = 1 := Or.inl (by linarith)
  let B : ℂ →L[ℂ] F →L[ℂ] F := ContinuousLinearMap.lsmul ℂ ℂ
  let mulL := B.holderL (volume : Measure E) (∞ : ℝ≥0∞) p p
  let toB := Lp.toBesovSpaceCLM F φ p
  have hB_le (f : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E)) (g : Lp F p (volume : Measure E)) :
      ‖mulL f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := mulL.le_of_opNorm₂_le_of_le B.norm_holderL_le le_rfl le_rfl
  set M : ℕ := φ.bonyOffset
  obtain ⟨C_lip, hC_lip, hlip⟩ := exists_lipschitz_rep_of_isVanishingOn_fourier (E := E) b
  obtain ⟨C_comm, hC_comm, hcomm⟩ := exists_littlewoodPaleyBlock_commutator_le (E := E) φ
  obtain ⟨K_lp, hK_lp, hlp⟩ := Lp.exists_lp_block_norm_le (E := E) φ
  obtain ⟨K_sum, hK_sum, hlp_sum⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le (E := E) φ
  obtain ⟨L₁, _, hL_lo, hL_hi⟩ := BesovSpace.exists_annular_overlap_offset
    (c₁ := (3 / 8 : ℝ) * φ.rIn) (c₂ := (5 / 4 : ℝ) * φ.rOut) (mul_pos (by norm_num) φ.rIn_pos) φ
  obtain ⟨L_lp, hL_lp⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  set L : ℕ := max (max L₁ 2) L_lp
  let c_one := (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1 (show (σ + 1) - (finrank ℝ E : ℝ) *
    (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 1 by simp [σ])).toContinuousLinearEquiv
  let Emb_one : BesovSpace ℂ φ (σ + 1) p 1 →L[ℂ] BesovSpace ℂ φ 1 (∞ : ℝ≥0∞) 1 :=
    c_one.toContinuousLinearMap ∘L inclusionOfExponentLE ℂ φ 1 (le_top : p ≤ (∞ : ℝ≥0∞))
  let c_g := (copyEquiv ℂ φ p 1 (add_sub_cancel_right σ 1)).toContinuousLinearEquiv
  let Emb_g : BesovSpace ℂ φ ((σ + 1) - 1) p 1 →L[ℂ] Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) :=
    toLinftyCLM ℂ φ p ∘L c_g.toContinuousLinearMap
  let c_v := (copyEquiv F φ (∞ : ℝ≥0∞) 1 (show (s - 1) - (finrank ℝ E : ℝ) *
    (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = s - 1 - σ by simp [σ])).toContinuousLinearEquiv
  let Emb_vneg : BesovSpace F φ (s - 1) p 1 →L[ℂ] BesovSpace F φ (s - 1 - σ) ∞ ∞ :=
    inclusion F φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) ∘L
      c_v.toContinuousLinearMap ∘L inclusionOfExponentLE F φ 1 (le_top : p ≤ (∞ : ℝ≥0∞))
  let c₂ := (copyEquiv F φ p 1 (show (σ + 1) + (s - 1 - σ) = s by ring)).toContinuousLinearEquiv
  let T₂_op := (ContinuousLinearMap.compL ℂ _ _ _ c₂.toContinuousLinearMap).comp
    ((paraproductNegCLM φ (show s - 1 - σ < 0 by dsimp only [σ]; linarith) (σ + 1)
      (∞ : ℝ≥0∞) p p (∞ : ℝ≥0∞) 1 1 B.flip).comp Emb_vneg)
  let cR := (copyEquiv F φ p 1 (show 1 + (s - 1) = s by ring)).toContinuousLinearEquiv
  let R_op := (ContinuousLinearMap.compL ℂ _ _ _ cR.toContinuousLinearMap).comp
    ((resonantRemainderCLM φ (show 0 < 1 + (s - 1) by linarith) (∞ : ℝ≥0∞) p p
      (∞ : ℝ≥0∞) 1 1 B).comp
      (inclusion ℂ φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) ∘L Emb_one))
  set C_grad : ℝ := ∑ m : ι, ‖Emb_g‖ * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m)‖
  set C_op : ℝ := ‖T₂_op‖ + ‖R_op‖
  set C_tail : ℝ := ‖B‖ * (2 : ℝ) ^ (M : ℝ) * ‖Emb_one‖
  set K₁ : ℝ := K_lp * ‖B‖ * (2 * (2 : ℝ) ^ ((M + L : ℕ) : ℝ)) * ‖Emb_one‖ +
    C_comm * C_lip * K_sum * C_grad
  set C_diff : ℝ := (2 * L : ℝ) * (2 : ℝ) ^ ((|s - 1| + 1) * L) * K₁
  set C : ℝ := C_op + C_tail + C_diff
  refine ⟨C, by positivity, fun a v ↦ ?_⟩
  let a_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) := toLinftyOfSupercriticalCLM ℂ φ hsup a
  let a_blk : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) :=
    (Lp.toBesovSpaceCLM ℂ φ (∞ : ℝ≥0∞) a_inf).block
  have ha_one_d : (a_inf : 𝓢'(E, ℂ)) = (Emb_one a).toDistr := by
    rw [coe_toLinftyOfSupercriticalCLM]
    change a.toDistr = (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1 _ (inclusionOfExponentLE ℂ φ 1 _ a)).toDistr
    rw [toDistr_copyEquiv, toDistr_inclusionOfExponentLE]
  let S : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E) := fun k ↦
    if k < M then 0 else ∑ m ∈ Finset.range (k - M + 1), (Emb_one a).block m
  have hS_eq (k : ℕ) (hk : M ≤ k) : S k = ∑ m ∈ Finset.range (k - M + 1), a_blk m := by
    simp only [S, not_lt.2 hk, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, coe_block, coe_block, Lp.toDistr_toBesovSpaceCLM,
      ha_one_d]
  have hpara_eq (k : ℕ) :
      Lp.paraproductBlock φ B (∞ : ℝ≥0∞) p p a_blk v.block k = mulL (S k) (v.block k) := by
    by_cases hk : k < M
    · rw [Lp.paraproductBlock_of_lt _ _ hk]; simp [S, hk, mulL]
    · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), hS_eq k (not_lt.1 hk)]
  have htail_le (j : ℕ) :
      ‖a_inf - S j‖ ≤ (2 : ℝ) ^ (M : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (‖Emb_one‖ * ‖a‖) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Emb_one.le_opNorm a) (by positivity))
    by_cases hj : j < M
    · simp only [S, hj, ↓reduceIte, sub_zero]
      have h0 := norm_sub_lowPass_le_of_besov_one (Emb_one a) a_inf ha_one_d 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, neg_zero,
        Real.rpow_zero, one_mul] at h0
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        exact Real.one_le_rpow one_le_two (by linarith [(Nat.cast_le (α := ℝ)).2 hj.le])
      exact h0.trans (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (Emb_one a)))
    · have hjM : M ≤ j := not_lt.1 hj
      simp only [S, not_lt.2 hjM, ↓reduceIte]
      refine (norm_sub_lowPass_le_of_besov_one (Emb_one a) a_inf ha_one_d (j - M + 1)).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [Nat.cast_add, Nat.cast_sub hjM, Nat.cast_one]; linarith
  have hS_diff_le (j k : ℕ) (hk : k ∈ Finset.Ico (j - L) (j + L)) :
      ‖S k - S j‖ ≤ 2 * (2 : ℝ) ^ ((M + L : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (‖Emb_one‖ * ‖a‖) := by
    rw [show S k - S j = (a_inf - S j) - (a_inf - S k) by abel]
    have hkj : (j : ℝ) - (k : ℝ) ≤ (L : ℝ) := by
      have := (Finset.mem_Ico.1 hk).1; exact_mod_cast (by omega : (j : ℤ) - k ≤ L)
    have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [← Real.rpow_add two_pos]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hML : (2 : ℝ) ^ (M : ℝ) * (2 : ℝ) ^ (L : ℝ) = (2 : ℝ) ^ ((M + L : ℕ) : ℝ) := by
      rw [← Real.rpow_add two_pos, Nat.cast_add]
    have h1L : (1 : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := Real.one_le_rpow one_le_two (Nat.cast_nonneg L)
    have h1 : ‖a_inf - S k‖ ≤ (2 : ℝ) ^ ((M + L : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) *
        (‖Emb_one‖ * ‖a‖) :=
      (htail_le k).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2k (by positivity)) (by positivity)).trans_eq
        (by rw [← hML]; ring))
    have h2 : (2 : ℝ) ^ (M : ℝ) + (2 : ℝ) ^ ((M + L : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ ((M + L : ℕ) : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos two_pos (M : ℝ), hML]
    refine (norm_sub_le _ _).trans ((add_le_add (htail_le j) h1).trans ?_)
    exact ((mul_le_mul_of_nonneg_right h2 (by positivity :
        (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)) * (‖Emb_one‖ * ‖a‖))).trans_eq' (by ring)).trans_eq (by ring)
  have hS_lip (j : ℕ) :
      ∃ gRep : E → ℂ, ∃ hgRep : MemLp gRep (∞ : ℝ≥0∞) volume,
        hgRep.toLp gRep = S j ∧
        ∀ x y : E, ‖gRep x - gRep y‖ ≤ C_lip * K_sum * C_grad * ‖a‖ * ‖x - y‖ := by
    by_cases hj : j < M
    · refine ⟨0, MemLp.zero, by simp [S, hj], fun x y ↦ ?_⟩
      simp only [Pi.zero_apply, sub_self, norm_zero]; positivity
    have hjM : M ≤ j := not_lt.1 hj
    have hvan_S : IsVanishingOn (𝓕 (S j : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (closedBall 0 ((2 : ℝ) ^ (j - M) * φ.rOut))ᶜ := by
      rw [hS_eq j hjM, Lp.toTemperedDistribution_sum,
        ← fourierCLM_apply (R := ℂ) (E := 𝓢'(E, ℂ)) (F := 𝓢'(E, ℂ)), map_sum]
      refine isVanishingOn_finsetSum fun m hm ↦ ?_
      rw [fourierCLM_apply, coe_block]
      exact (isVanishingOn_fourier_littlewoodPaleyBlock φ m _).mono
        (Set.compl_subset_compl.2 (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)))
          φ.rOut_pos.le)))
    have hgrad_S (m : ι) : ∃ g : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E),
        ∂_{b m} (S j : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) ∧
        ‖g‖ ≤ K_sum * ‖Emb_g‖ * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m)‖ * ‖a‖ := by
      set d_m := Emb_g (lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m) a)
      refine ⟨∑ r ∈ Finset.range (j - M + 1), (Lp.toBesovSpaceCLM ℂ φ (∞ : ℝ≥0∞) d_m).block r,
        ?_, ?_⟩
      · rw [hS_eq j hjM, Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum,
          LineDeriv.lineDerivOp_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coe_block, coe_block, Lp.toDistr_toBesovSpaceCLM, Lp.toDistr_toBesovSpaceCLM,
          coe_toLinftyOfSupercriticalCLM, ← littlewoodPaleyBlock_lineDerivOp_comm]
        congr 1; simp [d_m, Emb_g, c_g]
      · exact ((hlp_sum (j - M) d_m).trans (mul_le_mul_of_nonneg_left
          ((Emb_g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m)).le_opNorm a) (norm_nonneg _))) hK_sum)).trans_eq
          (by ring)
    choose g hg_deriv hg_norm using hgrad_S
    obtain ⟨gRep, hgRep, hgRep_eq, hgRep_lip⟩ :=
      hlip (mul_pos (pow_pos two_pos _) φ.rOut_pos) (S j) g hvan_S hg_deriv
    refine ⟨gRep, hgRep, hgRep_eq, fun x y ↦ (hgRep_lip x y).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))⟩
    calc C_lip * ∑ m : ι, ‖g m‖
        ≤ C_lip * ∑ m : ι, K_sum * ‖Emb_g‖ * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b m)‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hg_norm m) hC_lip
      _ = C_lip * K_sum * C_grad * ‖a‖ := by
          dsimp only [C_grad]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hT₁_block (j : ℕ) : (paraproductLinftyCLM φ (s - 1) p 1 B a_inf v).block j =
      ∑ k ∈ Finset.Ico (j - L) (j + L), (toB (mulL (S k) (v.block k))).block j := by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, coe_block, Lp.toTemperedDistribution_sum]
    have hlim := ((littlewoodPaleyBlock F φ j).continuous.tendsto _).comp
      (tendsto_sum_paraproductBlock_linfty (φ := φ) (s := s - 1) (p := p) (q := 1) B a_inf v)
    have horth (k : ℕ) (hsep : j + L ≤ k ∨ k + L ≤ j) : littlewoodPaleyBlock F φ j
        ((Lp.paraproductBlock φ B ∞ p p a_blk v.block k : Lp F p volume) : 𝓢'(E, F)) = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [Lp.paraproductBlock_zero]
      rw [littlewoodPaleyBlock_apply]
      refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn
        (isVanishingOn_fourier_paraproductBlock φ B
          (fun m ↦ by rw [coe_block, Lp.toDistr_toBesovSpaceCLM]) (fun _ ↦ coe_block ..) k)
        ((tsupport_comp_subset Complex.ofReal_zero _).trans ?_)
      rcases hsep with hjk | hkj
      · exact (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans
          ((closedBall_subset_ball (hL_lo j k (by omega))).trans Set.subset_union_left)
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
        refine (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans fun ξ hξ ↦
          Or.inr fun hmem ↦ ?_
        have hgt := hL_hi (j' + 1) k (Nat.one_le_iff_ne_zero.2 hk0) (by omega)
        rw [Nat.add_sub_cancel] at hgt; linarith [hξ.1, mem_closedBall_zero_iff.1 hmem]
    refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (j + L)] with N hN
    dsimp only [Function.comp_apply]; rw [map_sum]
    refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (by
      have := (Finset.mem_Ico.1 hk).2; omega)) fun k hk hkIco ↦
      horth k (by rw [Finset.mem_Ico] at hkIco; omega)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [coe_block, Lp.toDistr_toBesovSpaceCLM, hpara_eq k])
  have hv_block (j : ℕ) := block_eq_sum_Ico_block (L := L)
    (fun j k hjk ↦ hL_lp j k (by omega)) v j
  set U_op : BesovSpace F φ s p 1 := T₂_op v a + R_op a v
  have hU_op_le : ‖U_op‖ ≤ C_op * ‖a‖ * ‖v‖ :=
    ((norm_add_le _ _).trans (add_le_add (T₂_op.le_opNorm₂ v a) (R_op.le_opNorm₂ a v))).trans_eq
      (by dsimp only [C_op]; ring)
  let b_diff : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ ((|s - 1| + 1) * L) * K₁ * ‖a‖ * ((2 : ℝ) ^ ((s - 1) * k) * ‖v.block k‖)
  have hwin := summable_sum_Ico_and_tsum_le (b := b_diff)
    (fun _ ↦ by dsimp only [b_diff, K₁]; positivity)
    ((summable_rpow_mul_norm_block_one v).mul_left _) L
  let b_tail : ℕ → ℝ := fun j ↦ C_tail * ‖a‖ * ((2 : ℝ) ^ ((s - 1) * j) * ‖v.block j‖)
  have hb_tail_sum : Summable b_tail := (summable_rpow_mul_norm_block_one v).mul_left _
  let b_op : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (s * j) * ‖U_op.block j‖
  have hb_op_sum : Summable b_op := summable_rpow_mul_norm_block_one U_op
  have hact_distr : (bonyActionCLM F φ hs_pos hs_lt a v).toDistr =
      (paraproductLinftyCLM φ (s - 1) p 1 B a_inf v).toDistr + U_op.toDistr := by
    rw [bonyActionCLM_apply, toDistr_add, toDistr_add, toDistr_inclusion, toDistr_inclusion,
      add_assoc]; rfl
  have hpoint (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖ ≤
      b_op j + b_tail j + ∑ k ∈ Finset.Ico (j - L) (j + L), b_diff k := by
    obtain ⟨gRep, hgRep, hgRep_eq, hgRep_lip⟩ := hS_lip j
    have hcomm_jk (k : ℕ) : ∃ w : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j ((mulL (S j) (v.block k) : Lp F p volume) : 𝓢'(E, F)) -
          ((mulL (S j) ((toB (v.block k)).block j) : Lp F p volume) : 𝓢'(E, F)) = (w : 𝓢'(E, F)) ∧
        ‖w‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * K_sum * C_grad * ‖a‖) * ‖v.block k‖ := by
      obtain ⟨w, hw_d, hw_n⟩ := hcomm j hgRep (by positivity) hgRep_lip (v.block k)
        ((toB (v.block k)).block j) (by symm; rw [coe_block, Lp.toDistr_toBesovSpaceCLM])
      exact ⟨w, by simpa [hgRep_eq, mulL, B] using hw_d, hw_n⟩
    choose w hw_d hw_n using hcomm_jk
    have hact : (bonyActionCLM F φ hs_pos hs_lt a v).block j =
        (paraproductLinftyCLM φ (s - 1) p 1 B a_inf v).block j + U_op.block j :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_add,
          coe_block, coe_block, coe_block, ← map_add, hact_distr]
    set sumTerm : Lp F p (volume : Measure E) := ∑ k ∈ Finset.Ico (j - L) (j + L),
      ((toB (mulL (S k - S j) (v.block k))).block j + w k)
    have hdecomp : commutatorBlock F φ hs_pos hs_lt a v j =
        U_op.block j - mulL (a_inf - S j) (v.block j) + sumTerm := by
      rw [commutatorBlock_def, hact, hT₁_block j]
      exact commutatorBlock_decomp_of_paraproduct a_inf v (U_op.block j) S L j w (hv_block j) hw_d
    have hnorm_tail : (2 : ℝ) ^ (s * j) * ‖mulL (a_inf - S j) (v.block j)‖ ≤ b_tail j := by
      have hpow : (2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ ((s - 1) * j) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have h1 := (hB_le (a_inf - S j) (v.block j)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htail_le j) (norm_nonneg B)) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by dsimp only [b_tail, C_tail]; rw [← hpow]; ring)
    have hnorm_sum : (2 : ℝ) ^ (s * j) * ‖sumTerm‖ ≤
        ∑ k ∈ Finset.Ico (j - L) (j + L), b_diff k := by
      refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
        (Finset.mul_sum ..)).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hterm1 : ‖(toB (mulL (S k - S j) (v.block k))).block j‖ ≤
          K_lp * ‖B‖ * (2 * (2 : ℝ) ^ ((M + L : ℕ) : ℝ)) * ‖Emb_one‖ * ‖a‖ *
            (2 : ℝ) ^ (-(j : ℝ)) * ‖v.block k‖ := by
        obtain ⟨g, hgd, hgn⟩ := hlp (F := F) j (mulL (S k - S j) (v.block k))
        have heq : (toB (mulL (S k - S j) (v.block k))).block j = g :=
          LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
            rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
              Lp.toTemperedDistributionCLM_apply, coe_block, Lp.toDistr_toBesovSpaceCLM, hgd]
        exact ((heq ▸ hgn).trans (mul_le_mul_of_nonneg_left
          ((hB_le (S k - S j) (v.block k)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hS_diff_le j k hk) (norm_nonneg B)) (norm_nonneg _)))
          hK_lp)).trans_eq (by ring)
      have hcomb : ‖(toB (mulL (S k - S j) (v.block k))).block j + w k‖ ≤
          (2 : ℝ) ^ (-(j : ℝ)) * (K₁ * ‖a‖ * ‖v.block k‖) :=
        (norm_add_le _ _).trans ((add_le_add hterm1 (hw_n k)).trans_eq (by dsimp only [K₁]; ring))
      have h1 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (s * j))
      have h2 := mul_le_mul_of_nonneg_right (rpow_mul_rpow_neg_le_of_mem_Ico (s := s) hk)
        (by dsimp only [K₁]; positivity : 0 ≤ K₁ * ‖a‖ * ‖v.block k‖)
      exact (h1.trans_eq (by ring)).trans (h2.trans_eq (by dsimp only [b_diff]; ring))
    rw [hdecomp]
    have htri := (norm_add_le _ sumTerm).trans
      (add_le_add (norm_sub_le (U_op.block j) (mulL (a_inf - S j) (v.block j))) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (s * j))
    dsimp only [b_op] at *; linarith
  have hsum_rhs : Summable (fun j : ℕ ↦
      b_op j + b_tail j + ∑ k ∈ Finset.Ico (j - L) (j + L), b_diff k) :=
    (hb_op_sum.add hb_tail_sum).add hwin.1
  have hsum := hsum_rhs.of_nonneg_of_le (fun _ ↦ by positivity) hpoint
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖
      ≤ (∑' j, b_op j) + (∑' j, b_tail j) + ∑' j, ∑ k ∈ Finset.Ico (j - L) (j + L), b_diff k :=
        (hsum.tsum_le_tsum hpoint hsum_rhs).trans_eq
          (by rw [(hb_op_sum.add hb_tail_sum).tsum_add hwin.1, hb_op_sum.tsum_add hb_tail_sum])
    _ ≤ C_op * ‖a‖ * ‖v‖ + C_tail * ‖a‖ * ‖v‖ + (2 * L : ℝ) * ∑' k, b_diff k :=
        add_le_add (add_le_add
          (by simpa only [b_op, tsum_rpow_mul_norm_block_one U_op] using hU_op_le)
          (by simp only [b_tail, tsum_mul_left, tsum_rpow_mul_norm_block_one v]; exact le_rfl))
          hwin.2
    _ = C * ‖a‖ * ‖v‖ := by
        simp only [b_diff, tsum_mul_left, tsum_rpow_mul_norm_block_one v]
        dsimp only [C, C_diff, K₁]; ring

/-! ### 3. Main Bahouri–Chemin–Danchin Commutator Estimates and Euclidean Specialization -/

/-- **Dyadic scalar Besov commutator estimate (gradient-controlled, Bahouri–Chemin–Danchin).**
For any finite orthonormal basis `b`, bump `φ`, `1 ≤ p ≤ ∞`, and `0 < s < 1 + n / p`,
`∑' j, 2^{s j} ‖[Δ_j, a] v‖_p ≤ C * (∑ k, ‖∂_{b k} a‖) * ‖v‖`. -/
theorem exists_tsum_commutatorBlock_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs_pos : 0 < s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
        (v : BesovSpace F φ (s - 1) p 1),
        Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖) ≤
          C * (∑ k : ι, ‖lineDerivOpCLM ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 (b k) a‖) *
            ‖v‖ := by
  let σ : ℝ := (finrank ℝ E : ℝ) * p.toReal⁻¹
  obtain ⟨C₀, hC₀, hlow⟩ := exists_tsum_commutatorBlock_lowPassZero_le (F := F) b φ hs_pos hs_lt
  obtain ⟨C₁, hC₁, hfull⟩ := exists_tsum_commutatorBlock_fullNorm_le (F := F) b φ hs_pos hs_lt
  obtain ⟨Crev, hCrev, hrev⟩ := exists_norm_sub_truncation_one_le b φ σ p
  refine ⟨C₀ + C₁ * Crev, by positivity, fun a v ↦ ?_⟩
  let a₀ := truncation ℂ φ (σ + 1) (σ + 1) p 1 1 1 a
  let a' := a - a₀
  obtain ⟨hsum₀, hle₀⟩ := hlow a v
  obtain ⟨hsum₁, hle₁⟩ := hfull a' v
  have hpoint (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖ ≤
      (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a₀ v j‖ +
      (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a' v j‖ := by
    rw [show a = a₀ + a' by simp [a'], commutatorBlock_add_left, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have hsum := (hsum₀.add hsum₁).of_nonneg_of_le (fun _ ↦ by positivity) hpoint
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a v j‖
      ≤ (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a₀ v j‖) +
          ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖commutatorBlock F φ hs_pos hs_lt a' v j‖ :=
        (hsum.tsum_le_tsum hpoint (hsum₀.add hsum₁)).trans_eq (hsum₀.tsum_add hsum₁)
    _ ≤ C₀ * (∑ k : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖) * ‖v‖ + C₁ * ‖a'‖ * ‖v‖ :=
        add_le_add hle₀ hle₁
    _ ≤ C₀ * (∑ k : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖) * ‖v‖ +
        C₁ * (Crev * ∑ k : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖) * ‖v‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrev a) hC₁) (norm_nonneg v))
    _ = (C₀ + C₁ * Crev) * (∑ k : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖) * ‖v‖ := by ring

/-- **Bahouri–Chemin–Danchin dyadic Besov transport commutator estimate.**
For any finite orthonormal basis `b`, bump `φ`, `1 ≤ p ≤ ∞`, and `0 < s < 1 + n / p`,
`∑' j, 2^{s j} ‖R_j(a, u)‖_p ≤ C * (∑ i, ∑ k, ‖∂_{b k} a_i‖_{B^{n/p}_{p, 1}}) * ‖u‖`. -/
theorem exists_tsum_transportCommutatorBlock_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {s : ℝ} (hs_pos : 0 < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs_lt : s < 1 + (finrank ℝ E : ℝ) * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : ι → BesovSpace ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1)
        (u : BesovSpace F φ s p 1),
        Summable (fun j : ℕ ↦
          (2 : ℝ) ^ (s * j) * ‖transportCommutatorBlock F b φ hs_pos hs_lt a u j‖) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖transportCommutatorBlock F b φ hs_pos hs_lt a u j‖) ≤
          C * (∑ i : ι, ∑ k : ι,
            ‖lineDerivOpCLM ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 (b k) (a i)‖) *
            ‖u‖ := by
  obtain ⟨C₁, hC₁, hcomm⟩ := exists_tsum_commutatorBlock_le (F := F) b φ hs_pos hs_lt
  let M_d : ℝ := ∑ i : ι, ‖lineDerivOpCLM F φ s p 1 (b i)‖
  refine ⟨C₁ * M_d, mul_nonneg hC₁ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun a u ↦ ?_⟩
  have hi (i : ι) := hcomm (a i) (lineDerivOpCLM F φ s p 1 (b i) u)
  have hsum_fin := summable_sum fun i (_ : i ∈ Finset.univ) ↦ (hi i).1
  have hpoint (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖transportCommutatorBlock F b φ hs_pos hs_lt a u j‖ ≤
      ∑ i : ι, (2 : ℝ) ^ (s * j) *
        ‖commutatorBlock F φ hs_pos hs_lt (a i) (lineDerivOpCLM F φ s p 1 (b i) u) j‖ := by
    rw [transportCommutatorBlock_def, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsum := hsum_fin.of_nonneg_of_le (fun _ ↦ by positivity) hpoint
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖transportCommutatorBlock F b φ hs_pos hs_lt a u j‖
      ≤ ∑ i : ι, ∑' j : ℕ, (2 : ℝ) ^ (s * j) *
          ‖commutatorBlock F φ hs_pos hs_lt (a i) (lineDerivOpCLM F φ s p 1 (b i) u) j‖ :=
        (hsum.tsum_le_tsum hpoint hsum_fin).trans_eq (Summable.tsum_finsetSum fun i _ ↦ (hi i).1)
    _ ≤ ∑ i : ι, C₁ * (∑ k : ι,
          ‖lineDerivOpCLM ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 (b k) (a i)‖) *
          (M_d * ‖u‖) := Finset.sum_le_sum fun i _ ↦ (hi i).2.trans (mul_le_mul_of_nonneg_left
          (((lineDerivOpCLM F φ s p 1 (b i)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun j : ι ↦ ‖lineDerivOpCLM F φ s p 1 (b j)‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg u)))
          (mul_nonneg hC₁ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    _ = (C₁ * M_d) * (∑ i : ι, ∑ k : ι,
          ‖lineDerivOpCLM ℂ φ ((finrank ℝ E : ℝ) * p.toReal⁻¹ + 1) p 1 (b k) (a i)‖) * ‖u‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

end CommutatorBounds

section Euclidean

variable {n : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs_pos : 0 < s)
  (hs_lt : s < 1 + (n : ℝ) / 2)

/-- Euclidean `B^s_{2, 1}(ℝⁿ; ℂ)` specialization of `transportCommutatorBlock`. -/
def euclideanTransportCommutatorBlock (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1)
    (u : BesovSpace ℂ φ s 2 1) (j : ℕ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  transportCommutatorBlock ℂ (EuclideanSpace.basisFun (Fin n) ℝ) φ hs_pos (p := 2) (by linarith)
    (fun i ↦ copyEquiv ℂ φ 2 1 (show (n : ℝ) / 2 + 1 =
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1 by linarith) (a i))
    u j

/-- Explicit definition of `TauCeti.BesovSpace.euclideanTransportCommutatorBlock`. -/
theorem euclideanTransportCommutatorBlock_def (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1)
    (u : BesovSpace ℂ φ s 2 1) (j : ℕ) :
    have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
      simp [div_eq_mul_inv]
    euclideanTransportCommutatorBlock φ hs_pos hs_lt a u j =
      transportCommutatorBlock ℂ (EuclideanSpace.basisFun (Fin n) ℝ) φ hs_pos (p := 2) (by linarith)
        (fun i ↦ copyEquiv ℂ φ 2 1 (show (n : ℝ) / 2 + 1 =
          (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1 by linarith) (a i))
        u j := by rfl

/-- Zero velocity field yields zero `euclideanTransportCommutatorBlock`. -/
@[simp]
theorem euclideanTransportCommutatorBlock_zero_left (u : BesovSpace ℂ φ s 2 1) (j : ℕ) :
    euclideanTransportCommutatorBlock φ hs_pos hs_lt 0 u j = 0 := by
  rw [euclideanTransportCommutatorBlock_def, transportCommutatorBlock_def]
  simp only [Pi.zero_apply, map_zero, commutatorBlock_zero_left, Finset.sum_const_zero]

/-- Zero transported field yields zero `euclideanTransportCommutatorBlock`. -/
@[simp]
theorem euclideanTransportCommutatorBlock_zero_right
    (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1) (j : ℕ) :
    euclideanTransportCommutatorBlock φ hs_pos hs_lt a 0 j = 0 := by
  simp [euclideanTransportCommutatorBlock_def]

/-- Scalar homogeneity of `euclideanTransportCommutatorBlock` in `u`. -/
@[simp]
theorem euclideanTransportCommutatorBlock_smul_right (c : ℂ)
    (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1) (u : BesovSpace ℂ φ s 2 1) (j : ℕ) :
    euclideanTransportCommutatorBlock φ hs_pos hs_lt a (c • u) j =
      c • euclideanTransportCommutatorBlock φ hs_pos hs_lt a u j := by
  simp [euclideanTransportCommutatorBlock_def]

/-- **Euclidean `B^s_{2, 1}(ℝⁿ; ℂ)` Bahouri–Chemin–Danchin transport commutator estimate.**
For `0 < s < 1 + n / 2`, `euclideanTransportCommutatorBlock` is weighted-`ℓ¹` summable with bound
controlled by `∑ i, ∑ k, ‖∂_{e_k} a_i‖_{B^{n/2}_{2, 1}}` and `‖u‖_{B^s_{2, 1}}`. -/
theorem exists_tsum_euclideanTransportCommutatorBlock_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1) (u : BesovSpace ℂ φ s 2 1),
        Summable (fun j : ℕ ↦
          (2 : ℝ) ^ (s * j) * ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt a u j‖) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt a u j‖) ≤
          C * (∑ i : Fin n, ∑ k : Fin n,
            ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
              (EuclideanSpace.basisFun (Fin n) ℝ k) (a i)‖) * ‖u‖ := by
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  obtain ⟨C, hC, htr⟩ := exists_tsum_transportCommutatorBlock_le (F := ℂ)
    (EuclideanSpace.basisFun (Fin n) ℝ) φ hs_pos (p := 2) (by linarith)
  refine ⟨C, hC, fun a u ↦ ?_⟩
  let a' : Fin n → BesovSpace ℂ φ
      ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1) 2 1 :=
    fun i ↦ copyEquiv ℂ φ 2 1 (show (n : ℝ) / 2 + 1 =
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1 by linarith) (a i)
  have hnorm_d (i k : Fin n) :
      ‖lineDerivOpCLM ℂ φ
          ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1) 2 1
          (EuclideanSpace.basisFun (Fin n) ℝ k) (a' i)‖ =
      ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
          (EuclideanSpace.basisFun (Fin n) ℝ k) (a i)‖ := by
    have hcopy : lineDerivOpCLM ℂ φ
        ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1) 2 1
        (EuclideanSpace.basisFun (Fin n) ℝ k) (a' i) =
      copyEquiv ℂ φ 2 1 (by linarith) (lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
        (EuclideanSpace.basisFun (Fin n) ℝ k) (a i)) := ext (by simp [a'])
    rw [hcopy, copyEquiv_apply, norm_copy]
  simpa only [euclideanTransportCommutatorBlock_def, hnorm_d] using htr a' u

end Euclidean

/-! ### 4. Active Non-Vacuity Witness on `(ℝ, ℂ)` -/

section Witness

/-- A Schwartz function whose Fourier transform vanishes pointwise on `U` defines a tempered
distribution whose Fourier transform vanishes on `U`. -/
private theorem isVanishingOn_fourier_fourierInv_of_eq_zero {ψ : 𝓢(ℝ, ℂ)} {U : Set ℝ}
    (hψ : ∀ ξ ∈ U, ψ ξ = 0) :
    IsVanishingOn (𝓕 ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) U := by
  rw [fourier_toTemperedDistributionCLM_eq, FourierTransform.fourier_fourierInv_eq]
  intro τ hτ
  rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
  refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
  by_cases hmem : ξ ∈ tsupport (τ : ℝ → ℂ)
  · simp [hψ ξ (hτ hmem)]
  · simp [image_eq_zero_of_notMem_tsupport hmem]

/-- **Active non-vacuity witness for `transportCommutatorBlock` on `(ℝ, ℂ)`.**
For every bump `φ : ContDiffBump (0 : ℝ)`, `1 ≤ p ≤ ∞`, and `0 < s < 1 + 1 / p`, frequency-separated
Schwartz functions `a` and `u` satisfy `a ≠ 0`, `u ≠ 0`, and
`transportCommutatorBlock ℂ (OrthonormalBasis.singleton Unit ℝ) φ hs_pos hs_lt a u 0 ≠ 0`. -/
theorem exists_ne_zero_transportCommutatorBlock_real_complex (φ : ContDiffBump (0 : ℝ))
    {s : ℝ} (hs_pos : 0 < s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hs_lt : s < 1 + (finrank ℝ ℝ : ℝ) * p.toReal⁻¹) :
    ∃ (a : Unit → BesovSpace ℂ φ ((finrank ℝ ℝ : ℝ) * p.toReal⁻¹ + 1) p 1)
      (u : BesovSpace ℂ φ s p 1),
      a ≠ 0 ∧ u ≠ 0 ∧
      transportCommutatorBlock ℂ (OrthonormalBasis.singleton Unit ℝ) φ hs_pos hs_lt a u 0 ≠ 0 := by
  let b := OrthonormalBasis.singleton Unit ℝ
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨φ.rIn / 8, φ.rIn / 4, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩
  let ξ₀ : ℝ := φ.rIn / 2
  let freq : ℝ := 2 * φ.rOut
  let shiftBump (c : ℝ) : 𝓢(ℝ, ℂ) :=
    ((χ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c)).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hshift (c ξ : ℝ) : shiftBump c ξ = (χ (ξ - c) : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  have hχ_int_pos : 0 < ∫ ξ : ℝ, χ ξ := by
    have hne0 : shiftBump 0 ≠ 0 := fun h0 ↦ by
      have h10 : shiftBump 0 0 = 0 := by rw [h0]; rfl
      rw [hshift, sub_zero, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
        Complex.ofReal_one] at h10
      exact one_ne_zero h10
    have hint_pos : 0 < ∫ x : ℝ, ‖shiftBump 0 x‖ ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        (Ne.symm (mt (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).1 hne0))
    refine hint_pos.trans_le (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (by simpa [hshift, Real.norm_of_nonneg (χ.nonneg' _)] using (shiftBump 0).integrable.norm)
      (.of_forall fun x ↦ ?_))
    dsimp only; rw [hshift, sub_zero, Complex.norm_real, Real.norm_of_nonneg (χ.nonneg' x)]
    nlinarith [χ.nonneg' x, (χ.le_one : χ x ≤ 1)]
  let a_s : 𝓢(ℝ, ℂ) := 𝓕⁻ (shiftBump freq)
  let u_s : 𝓢(ℝ, ℂ) := 𝓕⁻ (shiftBump ξ₀)
  let ψ_v : 𝓢(ℝ, ℂ) :=
    (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) (shiftBump ξ₀)
  let v_s : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} u_s
  have hv_s_eq : v_s = 𝓕⁻ ψ_v := SchwartzMap.lineDerivOp_fourierInv_eq (shiftBump ξ₀) (1 : ℝ)
  have hψ_v_coe (ξ : ℝ) : ψ_v ξ = (2 * Real.pi * Complex.I) * ((ξ : ℂ) * (χ (ξ - ξ₀) : ℂ)) := by
    have htg : Function.HasTemperateGrowth (fun x : ℝ ↦ inner ℝ x (1 : ℝ)) := by fun_prop
    change (2 * Real.pi * Complex.I) •
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ inner ℝ x (1 : ℝ)) (shiftBump ξ₀)) ξ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, hshift]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, Complex.real_smul]
  have ha_s0_ne : a_s 0 ≠ 0 := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp_rw [inner_zero_right, Real.fourierChar.map_zero_eq_one, one_smul, hshift]
    rw [integral_complex_ofReal, integral_sub_right_eq_self (fun ξ : ℝ ↦ χ ξ) freq]
    exact Complex.ofReal_ne_zero.2 hχ_int_pos.ne'
  have hv_s0_ne : v_s 0 ≠ 0 := by
    rw [hv_s_eq, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp_rw [inner_zero_right, Real.fourierChar.map_zero_eq_one, one_smul, hψ_v_coe]
    rw [integral_const_mul, show (fun ξ : ℝ ↦ (ξ : ℂ) * (χ (ξ - ξ₀) : ℂ)) =
      fun ξ : ℝ ↦ ((ξ * χ (ξ - ξ₀) : ℝ) : ℂ) by ext ξ; push_cast; rfl, integral_complex_ofReal]
    have hint_chi : Integrable (fun ξ : ℝ ↦ χ (ξ - ξ₀)) volume := by
      simpa [hshift, Real.norm_of_nonneg (χ.nonneg' _)] using (shiftBump ξ₀).integrable.norm
    have hint_prod : Integrable (fun ξ : ℝ ↦ ξ * χ (ξ - ξ₀)) volume := by
      have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
      refine (ψ_v.integrable.norm.const_mul (2 * Real.pi)⁻¹).mono'
        (continuous_id.mul (χ.continuous.comp
          (continuous_id.sub continuous_const))).aestronglyMeasurable
        (.of_forall fun ξ ↦ ?_)
      have hnorm : ‖ψ_v ξ‖ = 2 * Real.pi * (|ξ| * χ (ξ - ξ₀)) := by
        simp [hψ_v_coe, abs_of_pos Real.pi_pos, abs_of_nonneg (χ.nonneg' _), mul_assoc]
      rw [hnorm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (χ.nonneg' _)]
      exact le_of_eq (by field_simp [hc])
    have hpos_int : 0 < ∫ ξ : ℝ, ξ * χ (ξ - ξ₀) := by
      have hle : (φ.rIn / 4) * ∫ ξ : ℝ, χ (ξ - ξ₀) ≤ ∫ ξ : ℝ, ξ * χ (ξ - ξ₀) := by
        rw [← integral_const_mul]
        refine integral_mono (hint_chi.const_mul _) hint_prod fun ξ ↦ ?_
        by_cases hmem : ξ - ξ₀ ∈ ball (0 : ℝ) (φ.rIn / 4)
        · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hmem
          exact mul_le_mul_of_nonneg_right (by dsimp only [ξ₀] at hmem; linarith) (χ.nonneg' _)
        · simp [Function.notMem_support.1 (by rwa [χ.support_eq] : ξ - ξ₀ ∉ Function.support χ)]
      rw [integral_sub_right_eq_self (fun ξ : ℝ ↦ χ ξ) ξ₀] at hle
      exact lt_of_lt_of_le (mul_pos (by linarith [φ.rIn_pos]) hχ_int_pos) hle
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hpos_int.ne')
  let a0 : BesovSpace ℂ φ ((finrank ℝ ℝ : ℝ) * p.toReal⁻¹ + 1) p 1 :=
    SchwartzMap.toBesovSpaceCLM ℂ φ _ p 1 a_s
  let a : Unit → BesovSpace ℂ φ ((finrank ℝ ℝ : ℝ) * p.toReal⁻¹ + 1) p 1 := fun _ ↦ a0
  let u : BesovSpace ℂ φ s p 1 := SchwartzMap.toBesovSpaceCLM ℂ φ s p 1 u_s
  let v : BesovSpace ℂ φ (s - 1) p 1 := lineDerivOpCLM ℂ φ s p 1 (b ()) u
  have hv_distr : v.toDistr = (v_s : 𝓢'(ℝ, ℂ)) := by
    dsimp only [v, u, v_s, b]
    rw [toDistr_lineDerivOpCLM, SchwartzMap.toDistr_toBesovSpaceCLM,
      OrthonormalBasis.singleton_apply, lineDerivOp_toTemperedDistributionCLM_eq]
  have hsup : (finrank ℝ ℝ : ℝ) * p.toReal⁻¹ < (finrank ℝ ℝ : ℝ) * p.toReal⁻¹ + 1 ∨
      (finrank ℝ ℝ : ℝ) * p.toReal⁻¹ + 1 = (finrank ℝ ℝ : ℝ) * p.toReal⁻¹ ∧ (1 : ℝ≥0∞) = 1 :=
    Or.inl (by linarith)
  let a_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := toLinftyOfSupercriticalCLM ℂ φ hsup a0
  have ha_inf_ae : (a_inf : ℝ → ℂ) =ᵐ[volume] (a_s : ℝ → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq _ a_s.integrable.locallyIntegrable fun η ↦ by
      rw [coe_toLinftyOfSupercriticalCLM, SchwartzMap.toDistr_toBesovSpaceCLM]; rfl
  have hv_blk (k : ℕ) : littlewoodPaleyBlock ℂ φ k v.toDistr =
      if k = 0 then (v_s : 𝓢'(ℝ, ℂ)) else 0 := by
    rw [hv_distr]
    refine littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite (φ := φ) (j := 0)
      (fun m ξ hξ ↦ ?_) k
    rw [hv_s_eq, FourierTransform.fourier_fourierInv_eq, hψ_v_coe] at hξ
    have hmem_ball : ξ - ξ₀ ∈ ball (0 : ℝ) (φ.rIn / 4) := by
      rw [← χ.support_eq, Function.mem_support]; exact fun h0 ↦ hξ (by simp [h0])
    have hnorm_lt : ‖ξ‖ < φ.rIn := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hmem_ball
      rw [Real.norm_eq_abs, abs_lt]; dsimp only [ξ₀] at hmem_ball
      constructor <;> linarith [φ.rIn_pos]
    rcases m with _ | m'
    · simpa using φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hnorm_lt.le)
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (by nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := m'), φ.rIn_pos])
  have hv_blk0_ae : (v.block 0 : ℝ → ℂ) =ᵐ[volume] (v_s : ℝ → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq _ v_s.integrable.locallyIntegrable fun η ↦ by
      rw [coe_block, hv_blk 0]; rfl
  have hv_blk_zero {k : ℕ} (hk : k ≠ 0) : v.block k = 0 :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp [coe_block, hv_blk k, hk]
  have hχ_zero_of_ge {x : ℝ} (hx : φ.rIn / 4 ≤ ‖x‖) : χ x = 0 :=
    Function.notMem_support.1 (by
      rw [χ.support_eq]; exact fun hb ↦ not_lt.2 hx (mem_ball_zero_iff.1 hb))
  have hfreq : ‖freq‖ = freq := Real.norm_of_nonneg (by dsimp only [freq]; linarith [φ.rOut_pos])
  have ha_van : IsVanishingOn (𝓕 a0.toDistr : 𝓢'(ℝ, ℂ)) (closedBall 0 (freq + φ.rIn / 4))ᶜ := by
    rw [show a0.toDistr = (a_s : 𝓢'(ℝ, ℂ)) from SchwartzMap.toDistr_toBesovSpaceCLM φ _ p 1 a_s]
    refine isVanishingOn_fourier_fourierInv_of_eq_zero fun ξ hξ ↦ ?_
    have hgt : freq + φ.rIn / 4 < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
    rw [hshift, hχ_zero_of_ge (by linarith [norm_sub_norm_le ξ freq]), Complex.ofReal_zero]
  have ha_van_ball :
      IsVanishingOn (𝓕 (a_inf : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (ball 0 (freq - φ.rIn / 4)) := by
    rw [coe_toLinftyOfSupercriticalCLM,
      show a0.toDistr = (a_s : 𝓢'(ℝ, ℂ)) from SchwartzMap.toDistr_toBesovSpaceCLM φ _ p 1 a_s]
    refine isVanishingOn_fourier_fourierInv_of_eq_zero fun ξ hξ ↦ ?_
    have hlt : ‖ξ‖ < freq - φ.rIn / 4 := mem_ball_zero_iff.1 hξ
    have htri : ‖freq‖ - ‖ξ‖ ≤ ‖ξ - freq‖ := by
      have := norm_sub_norm_le freq ξ; rwa [norm_sub_rev] at this
    rw [hshift, hχ_zero_of_ge (by linarith), Complex.ofReal_zero]
  have hv_van_out : IsVanishingOn (𝓕 (v.block 0 : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
      (closedBall 0 (3 * φ.rIn / 4))ᶜ := by
    rw [coe_block, hv_blk 0]; simp only [↓reduceIte, hv_s_eq]
    refine isVanishingOn_fourier_fourierInv_of_eq_zero fun ξ hξ ↦ ?_
    have hgt : 3 * φ.rIn / 4 < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
    have hξ₀ : ‖ξ₀‖ = φ.rIn / 2 := Real.norm_of_nonneg (by dsimp only [ξ₀]; linarith [φ.rIn_pos])
    rw [hψ_v_coe, hχ_zero_of_ge (by linarith [norm_sub_norm_le ξ ξ₀]), Complex.ofReal_zero,
      mul_zero, mul_zero]
  have hact_eq : (bonyActionCLM ℂ φ hs_pos hs_lt a0 v).toDistr =
      (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p a_inf (v.block 0) :
        Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
    refine tendsto_nhds_unique (tendsto_sum_holderL_bonyActionCLM_of_isVanishingOn hs_pos hs_lt a0 v
      ha_van) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [a_inf]
    symm; refine Finset.sum_eq_single 0 ?_ ?_
    · intro k _ hk0; rw [hv_blk_zero hk0, map_zero, Lp.toTemperedDistribution_zero]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  have hΔ0_act : (bonyActionCLM ℂ φ hs_pos hs_lt a0 v).block 0 = 0 := by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_zero, coe_block,
      hact_eq, littlewoodPaleyBlock_apply]
    have hprod_flip :
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p a_inf (v.block 0) :
          Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) =
        (((ContinuousLinearMap.lsmul ℂ ℂ).flip.holderL volume p (∞ : ℝ≥0∞) p (v.block 0) a_inf :
          Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
      refine congrArg Lp.toTemperedDistribution (Lp.ext ?_)
      rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := p) (r := p)
          (μ := volume) a_inf (v.block 0),
        (ContinuousLinearMap.lsmul ℂ ℂ).flip.coeFn_holder (p := p) (q := ∞) (r := p)
          (μ := volume) (v.block 0) a_inf] with x h1 h2
      simpa using h1.trans h2.symm
    rw [hprod_flip]
    have hvan_prod := isVanishingOn_fourier_holderL_ball
      (p₁ := p) (p₂ := (∞ : ℝ≥0∞)) (p := p) (ContinuousLinearMap.lsmul ℂ ℂ).flip
      (by linarith [φ.rIn_pos] : (0 : ℝ) < 3 * φ.rIn / 4)
      (by dsimp only [freq]; linarith [φ.rIn_pos, φ.rOut_pos] : (0 : ℝ) < freq + φ.rIn / 4)
      (by dsimp only [freq]; linarith [φ.rIn_lt_rOut, φ.rIn_pos] : 3 * φ.rIn / 4 < freq - φ.rIn / 4)
      hv_van_out (by rwa [coe_toLinftyOfSupercriticalCLM]) ha_van_ball
    refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hvan_prod
      ((tsupport_comp_subset Complex.ofReal_zero _).trans
        ((φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall 0).trans
          (closedBall_subset_ball ?_)))
    dsimp only [freq]; simp only [pow_zero, one_mul]; linarith [φ.rIn_lt_rOut, φ.rIn_pos]
  have htr_ne : transportCommutatorBlock ℂ b φ hs_pos hs_lt a u 0 ≠ 0 := by
    rw [transportCommutatorBlock_def, Fintype.sum_unique]
    change commutatorBlock ℂ φ hs_pos hs_lt a0 v 0 ≠ 0
    rw [commutatorBlock_def, hΔ0_act, zero_sub, neg_ne_zero]
    intro h0
    have hae : (fun x : ℝ ↦ a_s x * v_s x) =ᵐ[volume] (0 : ℝ → ℂ) := by
      have h1 := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := p) (r := p)
        (μ := volume) a_inf (v.block 0)
      rw [← ContinuousLinearMap.holderL_apply_apply, h0] at h1
      filter_upwards [(Lp.coeFn_zero ℂ p volume).symm.trans h1, ha_inf_ae, hv_blk0_ae]
        with x hx0 hxa hxv
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hxa, hxv] at hx0; exact hx0.symm
    exact mul_ne_zero ha_s0_ne hv_s0_ne
      (congrFun (((a_s.continuous.mul v_s.continuous).ae_eq_iff_eq volume continuous_zero).1 hae) 0)
  exact ⟨a, u, fun ha0 ↦ htr_ne (by rw [ha0, transportCommutatorBlock_zero_left]),
    fun hu0 ↦ htr_ne (by rw [hu0, transportCommutatorBlock_zero_right]), htr_ne⟩

end Witness

end TauCeti.BesovSpace

end
