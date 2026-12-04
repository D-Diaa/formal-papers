module

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Belief Propagation on Bipartite Tanner Graphs: Smoothness, Chain Rule, and Lipschitz Bound

This module develops the real-analytic and combinatorial theory of log-likelihood ratio (LLR)
sum-product belief propagation (BP) on finite bipartite Tanner graphs (`CodingTheory.TannerGraph`):

1. **Hyperbolic Tangent and Inverse Hyperbolic Tangent Calculus**:
   derivative $1 - \tanh^2 x$ of `Real.tanh`, local $C^n$ regularity of `Real.artanh` on
   $(-1, 1)$, stability of `Set.Ioc (-1) 1` under finite products and variable-to-check-to-variable
   (VCV) chain-rule weights, and the derivative formula for
   $z \mapsto 2\,\mathrm{artanh}(c \tanh(z / 2))$.
2. **Belief Propagation LLR Message Passing and Estimator**:
   synchronous $R$-round sum-product LLR recurrences, posterior LLRs, soft-bit coordinate
   denoiser, and Euclidean-space BP denoiser on `CodingTheory.TannerGraph`.
3. **Smoothness and Unconditional Global Lipschitz Bound**:
   VCV chain-rule weights in `Set.Ioc (-1) 1`, explicit Fréchet derivative operators for message
   updates and posterior LLRs, global Fréchet differentiability, and unconditional global Lipschitz
   continuity for all rounds $R$ whenever every check node has degree at least $2$.

## Main definitions

- `PaperLib.InformationTheory.varToCheckMsg`, `PaperLib.InformationTheory.checkToVarMsg`:
  synchronous variable-to-check and check-to-variable LLR messages.
- `PaperLib.InformationTheory.bpPosteriorLLR`, `PaperLib.InformationTheory.bpDenoiseCoord`,
  `PaperLib.InformationTheory.bpDenoiser`: posterior LLR, soft-bit coordinate denoiser, and
  Euclidean-space BP denoiser.
- `PaperLib.InformationTheory.vcvStepWeight`, `PaperLib.InformationTheory.varToCheckFDeriv`,
  `PaperLib.InformationTheory.checkToVarFDeriv`: VCV chain-rule step weight and explicit Fréchet
  derivative operators for BP message passing.

## Main results

- `PaperLib.InformationTheory.hasDerivAt_tanh_one_sub_sq'`,
  `PaperLib.InformationTheory.contDiffAt_artanh`, `PaperLib.InformationTheory.prod_mem_Ioc`,
  `PaperLib.InformationTheory.vcvWeight_mem_Ioc`,
  `PaperLib.InformationTheory.hasDerivAt_two_artanh_mul_tanh`: hyperbolic calculus and VCV
  chain-rule weight bounds on `Set.Ioc (-1) 1`.
- `PaperLib.InformationTheory.varToCheckMsg_zero`,
  `PaperLib.InformationTheory.checkToVarMsg_zero`,
  `PaperLib.InformationTheory.checkToVarMsg_succ`,
  `PaperLib.InformationTheory.varToCheckMsg_succ`,
  `PaperLib.InformationTheory.bpPosteriorLLR_def`,
  `PaperLib.InformationTheory.bpDenoiseCoord_def`,
  `PaperLib.InformationTheory.bpDenoiser_apply`: recursion and evaluation formulas for BP LLR
  message passing and the BP denoiser.
- `PaperLib.InformationTheory.vcvStepWeight_def`,
  `PaperLib.InformationTheory.vcvStepWeight_mem_Ioc`,
  `PaperLib.InformationTheory.varToCheckFDeriv_zero`,
  `PaperLib.InformationTheory.varToCheckFDeriv_succ`,
  `PaperLib.InformationTheory.checkToVarFDeriv_zero`,
  `PaperLib.InformationTheory.checkToVarFDeriv_succ`,
  `PaperLib.InformationTheory.hasFDerivAt_varToCheckMsg_and_checkToVarMsg`,
  `PaperLib.InformationTheory.hasFDerivAt_bpPosteriorLLR`,
  `PaperLib.InformationTheory.differentiable_bpPosteriorLLR`,
  `PaperLib.InformationTheory.differentiable_bpDenoiser`,
  `PaperLib.InformationTheory.lipschitzWith_bpDenoiser`: global Fréchet differentiability and
  unconditional global Lipschitz continuity of the BP denoiser.

## References

- Joris M. Mooij and Hilbert J. Kappen, *Sufficient Conditions for Convergence of the Sum–Product
  Algorithm*, IEEE Transactions on Information Theory, 2007, DOI `10.1109/tit.2007.909166`.
- Kevin P. Murphy, Yair Weiss, and Michael I. Jordan, *Loopy Belief Propagation for Approximate
  Inference: An Empirical Study*, 2013, DOI `10.48550/arxiv.1301.6725`.
- W. Cary Huffman and Vera Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN `978-0-521-78280-7`.
-/

public section

noncomputable section

open scoped BigOperators NNReal

namespace PaperLib.InformationTheory

/-- The derivative of `Real.tanh` at `x` expressed as `1 - Real.tanh x ^ 2`. -/
theorem hasDerivAt_tanh_one_sub_sq' (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh x

/-- `Real.artanh` is `C^n` at every point of `Set.Ioo (-1 : ℝ) 1`. -/
theorem contDiffAt_artanh {n : WithTop ℕ∞} {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ n Real.artanh y := by
  have hsub : (1 : ℝ) - y ≠ 0 := sub_ne_zero.mpr hy.2.ne'
  have hpos : (0 : ℝ) < (1 + y) / (1 - y) := div_pos (by linarith [hy.1]) (by linarith [hy.2])
  have hlog : ContDiffAt ℝ n (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + z) / (1 - z))) y :=
    contDiffAt_const.mul
      (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) hsub).log
        hpos.ne')
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hz)

/-- Finite products of real numbers in `Set.Ioc (-1 : ℝ) 1` remain in `Set.Ioc (-1 : ℝ) 1`. -/
theorem prod_mem_Ioc {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ Set.Ioc (-1 : ℝ) 1) :
    (∏ i ∈ s, f i) ∈ Set.Ioc (-1 : ℝ) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_mem := hf a (Finset.mem_insert_self a s)
      have hs_mem := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine ⟨?_, ?_⟩ <;> nlinarith [ha_mem.1, ha_mem.2, hs_mem.1, hs_mem.2]

private lemma mul_tanh_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioc (-1 : ℝ) 1) (u : ℝ) :
    c * Real.tanh (u / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have ht := abs_lt.mp (Real.abs_tanh_lt_one (u / 2))
  exact ⟨by nlinarith [hc.1, hc.2, ht.1, ht.2], by nlinarith [hc.1, hc.2, ht.1, ht.2]⟩

/-- Every variable-to-check-to-variable (VCV) chain-rule step weight lies in `Set.Ioc (-1 : ℝ) 1`
whenever the extrinsic product `c` lies in `Set.Ioc (-1 : ℝ) 1`. -/
theorem vcvWeight_mem_Ioc {c : ℝ} (hc : c ∈ Set.Ioc (-1 : ℝ) 1) (u : ℝ) :
    (c * (1 - Real.tanh (u / 2) ^ 2)) / (1 - c ^ 2 * Real.tanh (u / 2) ^ 2) ∈
      Set.Ioc (-1 : ℝ) 1 := by
  set t : ℝ := Real.tanh (u / 2)
  set s : ℝ := t ^ 2
  have ht := abs_lt.mp (Real.abs_tanh_lt_one (u / 2))
  have hs0 : 0 ≤ s := sq_nonneg t
  have hs1 : s < 1 := by nlinarith [ht.1, ht.2]
  have hden : 0 < 1 - c ^ 2 * s := by
    have hcs : 0 ≤ s * (1 - c ^ 2) := mul_nonneg hs0 (by nlinarith [hc.1, hc.2])
    linarith [show 1 - c ^ 2 * s = (1 - s) + s * (1 - c ^ 2) by ring]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    have h1cs : 0 < 1 - c * s := by nlinarith [hc.1, hc.2, hs0, hs1]
    have hfac : 0 < (1 + c) * (1 - c * s) := mul_pos (by linarith [hc.1]) h1cs
    linarith [show (1 - c ^ 2 * s) + c * (1 - s) = (1 + c) * (1 - c * s) by ring]
  · rw [div_le_one hden]
    have h1cs : 0 < 1 + c * s := by nlinarith [hc.1, hc.2, hs0, hs1]
    have hfac : 0 ≤ (1 - c) * (1 + c * s) := mul_nonneg (by linarith [hc.2]) h1cs.le
    linarith [show (1 - c ^ 2 * s) - c * (1 - s) = (1 - c) * (1 + c * s) by ring]

/-- Chain-rule derivative identity for the VCV message update
`z ↦ 2 * Real.artanh (c * Real.tanh (z / 2))`. -/
theorem hasDerivAt_two_artanh_mul_tanh {c : ℝ} (hc : c ∈ Set.Ioc (-1 : ℝ) 1) (u : ℝ) :
    HasDerivAt (fun z ↦ 2 * Real.artanh (c * Real.tanh (z / 2)))
      ((c * (1 - Real.tanh (u / 2) ^ 2)) / (1 - c ^ 2 * Real.tanh (u / 2) ^ 2)) u := by
  have hmem : c * Real.tanh (u / 2) ∈ Set.Ioo (-1 : ℝ) 1 := mul_tanh_mem_Ioo hc u
  have hhalf : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) u := by
    simpa [one_div] using (hasDerivAt_id u).div_const 2
  have htanh : HasDerivAt (fun z : ℝ ↦ Real.tanh (z / 2))
      ((1 - Real.tanh (u / 2) ^ 2) * (1 / 2)) u :=
    HasDerivAt.comp (h₂ := Real.tanh) u (hasDerivAt_tanh_one_sub_sq' (u / 2)) hhalf
  have hmul : HasDerivAt (fun z : ℝ ↦ c * Real.tanh (z / 2))
      (c * ((1 - Real.tanh (u / 2) ^ 2) * (1 / 2))) u :=
    htanh.const_mul c
  have hart : HasDerivAt (fun z : ℝ ↦ 2 * Real.artanh (c * Real.tanh (z / 2)))
      (2 * ((1 - (c * Real.tanh (u / 2)) ^ 2)⁻¹ *
        (c * ((1 - Real.tanh (u / 2) ^ 2) * (1 / 2))))) u :=
    (HasDerivAt.comp (h₂ := Real.artanh) u (Real.hasDerivAt_artanh hmem) hmul).const_mul 2
  have hne : 1 - c ^ 2 * Real.tanh (u / 2) ^ 2 ≠ 0 := by
    have hsq : (c * Real.tanh (u / 2)) ^ 2 < 1 := by nlinarith [hmem.1, hmem.2]
    linarith [show (c * Real.tanh (u / 2)) ^ 2 = c ^ 2 * Real.tanh (u / 2) ^ 2 by ring]
  convert hart using 1
  field_simp

/-! ### Belief propagation LLR message passing and denoiser -/

section MessagePassing

variable {V C : Type*} [Fintype V] [Fintype C] (G : CodingTheory.TannerGraph V C)
  [DecidableEq V] [DecidableEq C]

/-- Variable-to-check LLR message `m^{(r)}_{j → i}` after `r` rounds of sum-product belief
propagation initialized from channel LLRs `ℓ₀`. -/
def varToCheckMsg : ℕ → (V → ℝ) → V → C → ℝ
  | 0, ℓ₀, j, _ => ℓ₀ j
  | r + 1, ℓ₀, j, i =>
      ℓ₀ j + ∑ i' ∈ (G.checkNeighbors j).erase i,
        2 * Real.artanh
          (∏ j' ∈ (G.vnNeighbors i').erase j, Real.tanh (varToCheckMsg r ℓ₀ j' i' / 2))

/-- Check-to-variable LLR message `m^{(r)}_{i → j}` after `r` rounds of sum-product belief
propagation initialized from channel LLRs `ℓ₀`. -/
def checkToVarMsg : ℕ → (V → ℝ) → C → V → ℝ
  | 0, _, _, _ => 0
  | r + 1, ℓ₀, i, j =>
      2 * Real.artanh
        (∏ j' ∈ (G.vnNeighbors i).erase j, Real.tanh (varToCheckMsg G r ℓ₀ j' i / 2))

@[simp]
theorem varToCheckMsg_zero (ℓ₀ : V → ℝ) (j : V) (i : C) :
    varToCheckMsg G 0 ℓ₀ j i = ℓ₀ j := by
  rfl

@[simp]
theorem checkToVarMsg_zero (ℓ₀ : V → ℝ) (i : C) (j : V) :
    checkToVarMsg G 0 ℓ₀ i j = 0 := by
  rfl

@[simp]
theorem checkToVarMsg_succ (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j : V) :
    checkToVarMsg G (r + 1) ℓ₀ i j =
      2 * Real.artanh
        (∏ j' ∈ (G.vnNeighbors i).erase j, Real.tanh (varToCheckMsg G r ℓ₀ j' i / 2)) := by
  rfl

@[simp]
theorem varToCheckMsg_succ (r : ℕ) (ℓ₀ : V → ℝ) (j : V) (i : C) :
    varToCheckMsg G (r + 1) ℓ₀ j i =
      ℓ₀ j + ∑ i' ∈ (G.checkNeighbors j).erase i, checkToVarMsg G (r + 1) ℓ₀ i' j := by
  rfl

/-- Posterior log-likelihood ratio at variable node `j` after `R` rounds of belief propagation. -/
def bpPosteriorLLR (R : ℕ) (ℓ₀ : V → ℝ) (j : V) : ℝ :=
  ℓ₀ j + ∑ i ∈ G.checkNeighbors j, checkToVarMsg G R ℓ₀ i j

theorem bpPosteriorLLR_def (R : ℕ) (ℓ₀ : V → ℝ) (j : V) :
    bpPosteriorLLR G R ℓ₀ j = ℓ₀ j + ∑ i ∈ G.checkNeighbors j, checkToVarMsg G R ℓ₀ i j := by
  rfl

/-- Coordinate soft-bit posterior mean estimate `√E * tanh (ℓ_j^{(R)} / 2)` for BPSK signals of
energy `E`. -/
def bpDenoiseCoord (R : ℕ) (E : ℝ) (ℓ₀ : V → ℝ) (j : V) : ℝ :=
  Real.sqrt E * Real.tanh (bpPosteriorLLR G R ℓ₀ j / 2)

theorem bpDenoiseCoord_def (R : ℕ) (E : ℝ) (ℓ₀ : V → ℝ) (j : V) :
    bpDenoiseCoord G R E ℓ₀ j = Real.sqrt E * Real.tanh (bpPosteriorLLR G R ℓ₀ j / 2) := by
  rfl

end MessagePassing

/-- Belief propagation denoiser on `EuclideanSpace ℝ (Fin d)` induced by a Tanner graph `G`,
round count `R`, signal energy `E`, and diagonal noise variance matrix `M`. -/
def bpDenoiser {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m)) (R : ℕ) (E : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (bpDenoiseCoord G R E (fun j ↦ 2 * Real.sqrt E * s j / M j j))

@[simp]
theorem bpDenoiser_apply {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (R : ℕ) (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    bpDenoiser G R E M s j =
      bpDenoiseCoord G R E (fun k ↦ 2 * Real.sqrt E * s k / M k k) j := by
  rfl

/-! ### Differentiability, chain rule, and unconditional Lipschitz bound -/

private lemma norm_proj_le_one {V : Type*} [Fintype V] (j : V) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  simpa using norm_le_pi_norm h j

private def varToCheckDerivBound (V C : Type*) [Fintype V] [Fintype C] : ℕ → ℝ
  | 0 => 1
  | r + 1 => 1 + (Fintype.card C : ℝ) * ((Fintype.card V : ℝ) * varToCheckDerivBound V C r)

private lemma varToCheckDerivBound_nonneg (V C : Type*) [Fintype V] [Fintype C] (r : ℕ) :
    0 ≤ varToCheckDerivBound V C r := by
  induction r with
  | zero => simp [varToCheckDerivBound]
  | succ r ih => simp only [varToCheckDerivBound]; positivity

private lemma varToCheckDerivBound_le_succ (V C : Type*) [Fintype V] [Fintype C] (r : ℕ) :
    varToCheckDerivBound V C r ≤ varToCheckDerivBound V C (r + 1) := by
  induction r with
  | zero =>
      simp only [varToCheckDerivBound]
      have h0 : 0 ≤ (Fintype.card C : ℝ) * ((Fintype.card V : ℝ) * 1) := by positivity
      exact le_add_of_nonneg_right h0
  | succ r ih =>
      change 1 + (Fintype.card C : ℝ) * ((Fintype.card V : ℝ) * varToCheckDerivBound V C r) ≤
        1 + (Fintype.card C : ℝ) * ((Fintype.card V : ℝ) * varToCheckDerivBound V C (r + 1))
      gcongr

section Differentiability

variable {V C : Type*} [Fintype V] [Fintype C] (G : CodingTheory.TannerGraph V C)
  [DecidableEq V] [DecidableEq C]

/-- Single variable-to-check-to-variable (VCV) chain-rule derivative factor at round `r` through
check node `i` from variable `j'` to variable `j`. -/
def vcvStepWeight (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j j' : V) : ℝ :=
  let c : ℝ := ∏ j'' ∈ ((G.vnNeighbors i).erase j).erase j',
    Real.tanh (varToCheckMsg G r ℓ₀ j'' i / 2)
  let u : ℝ := varToCheckMsg G r ℓ₀ j' i
  (c * (1 - Real.tanh (u / 2) ^ 2)) / (1 - c ^ 2 * Real.tanh (u / 2) ^ 2)

/-- Definitional expansion of `vcvStepWeight`. -/
theorem vcvStepWeight_def (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j j' : V) :
    vcvStepWeight G r ℓ₀ i j j' =
      let c : ℝ := ∏ j'' ∈ ((G.vnNeighbors i).erase j).erase j',
        Real.tanh (varToCheckMsg G r ℓ₀ j'' i / 2)
      let u : ℝ := varToCheckMsg G r ℓ₀ j' i
      (c * (1 - Real.tanh (u / 2) ^ 2)) / (1 - c ^ 2 * Real.tanh (u / 2) ^ 2) := by
  rw [vcvStepWeight]

/-- Every VCV chain-rule step weight `vcvStepWeight G r ℓ₀ i j j'` lies in `Set.Ioc (-1 : ℝ) 1`. -/
theorem vcvStepWeight_mem_Ioc (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j j' : V) :
    vcvStepWeight G r ℓ₀ i j j' ∈ Set.Ioc (-1 : ℝ) 1 := by
  refine vcvWeight_mem_Ioc (prod_mem_Ioc fun j'' _ ↦ ?_) _
  have ht := abs_lt.mp (Real.abs_tanh_lt_one (varToCheckMsg G r ℓ₀ j'' i / 2))
  exact ⟨ht.1, ht.2.le⟩

/-- Fréchet derivative of `ℓ ↦ varToCheckMsg G r ℓ j i` at `ℓ₀`. -/
def varToCheckFDeriv : ℕ → (V → ℝ) → V → C → ((V → ℝ) →L[ℝ] ℝ)
  | 0, _, j, _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j
  | r + 1, ℓ₀, j, i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j +
        ∑ i' ∈ (G.checkNeighbors j).erase i,
          ∑ j' ∈ (G.vnNeighbors i').erase j,
            vcvStepWeight G r ℓ₀ i' j j' • varToCheckFDeriv r ℓ₀ j' i'

/-- Fréchet derivative of `ℓ ↦ checkToVarMsg G r ℓ i j` at `ℓ₀`. -/
def checkToVarFDeriv : ℕ → (V → ℝ) → C → V → ((V → ℝ) →L[ℝ] ℝ)
  | 0, _, _, _ => 0
  | r + 1, ℓ₀, i, j =>
      ∑ j' ∈ (G.vnNeighbors i).erase j,
        vcvStepWeight G r ℓ₀ i j j' • varToCheckFDeriv G r ℓ₀ j' i

@[simp]
theorem varToCheckFDeriv_zero (ℓ₀ : V → ℝ) (j : V) (i : C) :
    varToCheckFDeriv G 0 ℓ₀ j i = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j := by
  rfl

@[simp]
theorem varToCheckFDeriv_succ (r : ℕ) (ℓ₀ : V → ℝ) (j : V) (i : C) :
    varToCheckFDeriv G (r + 1) ℓ₀ j i =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j +
        ∑ i' ∈ (G.checkNeighbors j).erase i,
          ∑ j' ∈ (G.vnNeighbors i').erase j,
            vcvStepWeight G r ℓ₀ i' j j' • varToCheckFDeriv G r ℓ₀ j' i' := by
  rfl

@[simp]
theorem checkToVarFDeriv_zero (ℓ₀ : V → ℝ) (i : C) (j : V) :
    checkToVarFDeriv G 0 ℓ₀ i j = 0 := by
  rfl

@[simp]
theorem checkToVarFDeriv_succ (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j : V) :
    checkToVarFDeriv G (r + 1) ℓ₀ i j =
      ∑ j' ∈ (G.vnNeighbors i).erase j,
        vcvStepWeight G r ℓ₀ i j j' • varToCheckFDeriv G r ℓ₀ j' i := by
  rfl

private lemma prod_tanh_mem_Ioo_of_two_le
    (hdeg : ∀ i : C, 2 ≤ (G.vnNeighbors i).card) (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j : V) :
    (∏ j' ∈ (G.vnNeighbors i).erase j, Real.tanh (varToCheckMsg G r ℓ₀ j' i / 2)) ∈
      Set.Ioo (-1 : ℝ) 1 := by
  have hcard : 0 < ((G.vnNeighbors i).erase j).card := by
    have hi := hdeg i
    by_cases hj : j ∈ G.vnNeighbors i
    · rw [Finset.card_erase_of_mem hj]; omega
    · rw [Finset.erase_eq_of_notMem hj]; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hcard
  rw [← Finset.mul_prod_erase _ _ hj₀]
  have ht₀ := abs_lt.mp (Real.abs_tanh_lt_one (varToCheckMsg G r ℓ₀ j₀ i / 2))
  have hrest := prod_mem_Ioc (s := ((G.vnNeighbors i).erase j).erase j₀)
    (f := fun j'' ↦ Real.tanh (varToCheckMsg G r ℓ₀ j'' i / 2)) fun j'' _ ↦ by
      have ht := abs_lt.mp (Real.abs_tanh_lt_one (varToCheckMsg G r ℓ₀ j'' i / 2))
      exact ⟨ht.1, ht.2.le⟩
  exact ⟨by nlinarith [ht₀.1, ht₀.2, hrest.1, hrest.2],
    by nlinarith [ht₀.1, ht₀.2, hrest.1, hrest.2]⟩

private lemma hasFDerivAt_checkToVarMsg_step
    (hdeg : ∀ i : C, 2 ≤ (G.vnNeighbors i).card) {r : ℕ}
    (ih : ∀ ℓ₀ j i, HasFDerivAt (fun ℓ ↦ varToCheckMsg G r ℓ j i)
      (varToCheckFDeriv G r ℓ₀ j i) ℓ₀)
    (ℓ₀ : V → ℝ) (i : C) (j : V) :
    HasFDerivAt (fun ℓ ↦ checkToVarMsg G (r + 1) ℓ i j)
      (checkToVarFDeriv G (r + 1) ℓ₀ i j) ℓ₀ := by
  let g : V → (V → ℝ) → ℝ := fun j' ℓ ↦ Real.tanh (varToCheckMsg G r ℓ j' i / 2)
  let g' : V → ((V → ℝ) →L[ℝ] ℝ) := fun j' ↦
    ((1 - Real.tanh (varToCheckMsg G r ℓ₀ j' i / 2) ^ 2) * (1 / 2)) •
      varToCheckFDeriv G r ℓ₀ j' i
  have hg : ∀ j' ∈ (G.vnNeighbors i).erase j, HasFDerivAt (g j') (g' j') ℓ₀ := by
    intro j' _
    have hdiv : HasFDerivAt (fun ℓ ↦ varToCheckMsg G r ℓ j' i / 2)
        ((1 / 2 : ℝ) • varToCheckFDeriv G r ℓ₀ j' i) ℓ₀ := by
      simpa [div_eq_inv_mul] using (ih ℓ₀ j' i).const_mul (1 / 2 : ℝ)
    have hcomp := (hasDerivAt_tanh_one_sub_sq'
      (varToCheckMsg G r ℓ₀ j' i / 2)).comp_hasFDerivAt ℓ₀ hdiv
    rwa [smul_smul] at hcomp
  have hprod : HasFDerivAt (fun ℓ ↦ ∏ j' ∈ (G.vnNeighbors i).erase j, g j' ℓ)
      (∑ j' ∈ (G.vnNeighbors i).erase j,
        (∏ j'' ∈ ((G.vnNeighbors i).erase j).erase j', g j'' ℓ₀) • g' j') ℓ₀ :=
    HasFDerivAt.finsetProd hg
  have hmem := prod_tanh_mem_Ioo_of_two_le G hdeg r ℓ₀ i j
  have hart := HasDerivAt.comp_hasFDerivAt (h₂ := fun y ↦ 2 * Real.artanh y) ℓ₀
    ((Real.hasDerivAt_artanh hmem).const_mul 2) hprod
  convert hart using 1
  · rfl
  · ext h
    simp only [checkToVarFDeriv, sum_apply, smul_apply, smul_eq_mul, g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    set c : ℝ := ∏ j'' ∈ ((G.vnNeighbors i).erase j).erase j',
      Real.tanh (varToCheckMsg G r ℓ₀ j'' i / 2)
    have hprod_eq : (∏ j'' ∈ ((G.vnNeighbors i).erase j),
        Real.tanh (varToCheckMsg G r ℓ₀ j'' i / 2)) =
        Real.tanh (varToCheckMsg G r ℓ₀ j' i / 2) * c :=
      (Finset.mul_prod_erase ((G.vnNeighbors i).erase j)
        (fun j'' ↦ Real.tanh (varToCheckMsg G r ℓ₀ j'' i / 2)) hj').symm
    rw [hprod_eq]
    simp only [vcvStepWeight, c, g', smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring

/-- Fréchet differentiability of `varToCheckMsg` and `checkToVarMsg` with explicit derivative
operators `varToCheckFDeriv` and `checkToVarFDeriv`. -/
theorem hasFDerivAt_varToCheckMsg_and_checkToVarMsg
    (hdeg : ∀ i : C, 2 ≤ (G.vnNeighbors i).card) (r : ℕ) (ℓ₀ : V → ℝ) :
    (∀ j i, HasFDerivAt (fun ℓ ↦ varToCheckMsg G r ℓ j i)
      (varToCheckFDeriv G r ℓ₀ j i) ℓ₀) ∧
    (∀ i j, HasFDerivAt (fun ℓ ↦ checkToVarMsg G r ℓ i j)
      (checkToVarFDeriv G r ℓ₀ i j) ℓ₀) := by
  induction r generalizing ℓ₀ with
  | zero =>
      refine ⟨fun j _ ↦ ?_, fun _ _ ↦ ?_⟩
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
      · exact hasFDerivAt_const (0 : ℝ) ℓ₀
  | succ r ih =>
      have hcheck : ∀ i j, HasFDerivAt (fun ℓ ↦ checkToVarMsg G (r + 1) ℓ i j)
          (checkToVarFDeriv G (r + 1) ℓ₀ i j) ℓ₀ :=
        hasFDerivAt_checkToVarMsg_step G hdeg (fun ℓ j i ↦ (ih ℓ).1 j i) ℓ₀
      refine ⟨fun j i ↦ ?_, hcheck⟩
      have hproj : HasFDerivAt (fun ℓ : V → ℝ ↦ ℓ j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) ℓ₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
      have hsum : HasFDerivAt
          (fun ℓ ↦ ∑ i' ∈ (G.checkNeighbors j).erase i, checkToVarMsg G (r + 1) ℓ i' j)
          (∑ i' ∈ (G.checkNeighbors j).erase i, checkToVarFDeriv G (r + 1) ℓ₀ i' j) ℓ₀ :=
        HasFDerivAt.fun_sum fun i' _ ↦ hcheck i' j
      exact hproj.add hsum

/-- Exact Fréchet derivative of `ℓ ↦ bpPosteriorLLR G R ℓ j` at `ℓ₀`. -/
theorem hasFDerivAt_bpPosteriorLLR
    (hdeg : ∀ i : C, 2 ≤ (G.vnNeighbors i).card) (R : ℕ) (ℓ₀ : V → ℝ) (j : V) :
    HasFDerivAt (fun ℓ ↦ bpPosteriorLLR G R ℓ j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j +
        ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R ℓ₀ i j) ℓ₀ := by
  have hproj : HasFDerivAt (fun ℓ : V → ℝ ↦ ℓ j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) ℓ₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
  have hsum : HasFDerivAt (fun ℓ ↦ ∑ i ∈ G.checkNeighbors j, checkToVarMsg G R ℓ i j)
      (∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R ℓ₀ i j) ℓ₀ :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasFDerivAt_varToCheckMsg_and_checkToVarMsg G hdeg R ℓ₀).2 i j
  exact hproj.add hsum

/-- `ℓ ↦ bpPosteriorLLR G R ℓ j` is differentiable on `V → ℝ` whenever every check node has
degree at least `2`. -/
theorem differentiable_bpPosteriorLLR
    (hdeg : ∀ i : C, 2 ≤ (G.vnNeighbors i).card) (R : ℕ) (j : V) :
    Differentiable ℝ (fun ℓ₀ : V → ℝ ↦ bpPosteriorLLR G R ℓ₀ j) :=
  fun ℓ₀ ↦ (hasFDerivAt_bpPosteriorLLR G hdeg R ℓ₀ j).differentiableAt

private lemma norm_vcvStep_sum_le (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j : V)
    (ih : ∀ j' i', ‖varToCheckFDeriv G r ℓ₀ j' i'‖ ≤ varToCheckDerivBound V C r) :
    ‖∑ j' ∈ (G.vnNeighbors i).erase j,
      vcvStepWeight G r ℓ₀ i j j' • varToCheckFDeriv G r ℓ₀ j' i‖ ≤
      (Fintype.card V : ℝ) * varToCheckDerivBound V C r := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j' ∈ (G.vnNeighbors i).erase j,
      ‖vcvStepWeight G r ℓ₀ i j j' • varToCheckFDeriv G r ℓ₀ j' i‖ ≤
        varToCheckDerivBound V C r := by
    intro j' _
    rw [norm_smul, Real.norm_eq_abs]
    have hw := vcvStepWeight_mem_Ioc G r ℓ₀ i j j'
    have habs : |vcvStepWeight G r ℓ₀ i j j'| ≤ 1 := abs_le.mpr ⟨hw.1.le, hw.2⟩
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg _)).trans
      (by simpa using ih j' i)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_univ _)) (varToCheckDerivBound_nonneg V C r)

private lemma norm_varToCheckFDeriv_le (r : ℕ) (ℓ₀ : V → ℝ) (j : V) (i : C) :
    ‖varToCheckFDeriv G r ℓ₀ j i‖ ≤ varToCheckDerivBound V C r := by
  induction r generalizing j i with
  | zero => simpa [varToCheckFDeriv, varToCheckDerivBound] using norm_proj_le_one j
  | succ r ih =>
      simp only [varToCheckFDeriv, varToCheckDerivBound]
      refine (norm_add_le _ _).trans (add_le_add (norm_proj_le_one j) ?_)
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i' _ ↦ norm_vcvStep_sum_le G r ℓ₀ i' j ih).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
        (mul_nonneg (Nat.cast_nonneg _) (varToCheckDerivBound_nonneg V C r))

private lemma norm_checkToVarFDeriv_le (r : ℕ) (ℓ₀ : V → ℝ) (i : C) (j : V) :
    ‖checkToVarFDeriv G r ℓ₀ i j‖ ≤ (Fintype.card V : ℝ) * varToCheckDerivBound V C r := by
  cases r with
  | zero =>
      simp only [checkToVarFDeriv, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (varToCheckDerivBound_nonneg V C 0)
  | succ r =>
      have hle := norm_vcvStep_sum_le G r ℓ₀ i j (norm_varToCheckFDeriv_le G r ℓ₀)
      exact hle.trans (mul_le_mul_of_nonneg_left (varToCheckDerivBound_le_succ V C r)
        (Nat.cast_nonneg _))

end Differentiability

section DenoiserCalculus

private noncomputable def channelScaleCLM {d : ℕ} (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (2 * Real.sqrt E / M j j) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap)

private lemma channelScaleCLM_apply {d : ℕ} (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    channelScaleCLM E M v j = 2 * Real.sqrt E * v j / M j j := by
  change (2 * Real.sqrt E / M j j) * v j = 2 * Real.sqrt E * v j / M j j
  ring

private lemma channelScaleCLM_single {d : ℕ} (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (j₁ : Fin d) :
    channelScaleCLM E M (EuclideanSpace.single j₁ 1) =
      (2 * Real.sqrt E / M j₁ j₁) • Pi.single j₁ (1 : ℝ) := by
  ext k
  rw [channelScaleCLM_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hk : k = j₁
  · subst hk; simp
  · simp [hk]

private lemma piLp_symm_toCLM_apply {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap x) j =
      x j :=
  rfl

private lemma hasFDerivAt_bpDenoiser {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    (R : ℕ) (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (bpDenoiser G R E M)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦
          (Real.sqrt E * ((1 - Real.tanh (bpPosteriorLLR G R (channelScaleCLM E M s) j / 2) ^ 2) *
            (1 / 2))) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
              ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R (channelScaleCLM E M s) i j).comp
              (channelScaleCLM E M)))) s := by
  have heq : bpDenoiser G R E M =
      fun s' ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
        (fun j ↦ bpDenoiseCoord G R E (channelScaleCLM E M s') j) := by
    ext s' j
    change bpDenoiser G R E M s' j = bpDenoiseCoord G R E (channelScaleCLM E M s') j
    rw [bpDenoiser_apply]
    congr 1
    ext k
    exact (channelScaleCLM_apply E M s' k).symm
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    s (hasFDerivAt_pi.mpr fun j ↦ ?_)
  have hllr := (hasFDerivAt_bpPosteriorLLR G hdeg R (channelScaleCLM E M s) j).comp s
    (channelScaleCLM E M).hasFDerivAt
  have hhalf : HasFDerivAt (fun s' ↦ bpPosteriorLLR G R (channelScaleCLM E M s') j / 2)
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
        ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R (channelScaleCLM E M s) i j).comp
        (channelScaleCLM E M))) s := by
    simpa [div_eq_inv_mul] using hllr.const_mul (1 / 2 : ℝ)
  have htanh := (hasDerivAt_tanh_one_sub_sq'
    (bpPosteriorLLR G R (channelScaleCLM E M s) j / 2)).comp_hasFDerivAt s hhalf
  simpa [bpDenoiseCoord_def, smul_smul, mul_assoc] using htanh.const_mul (Real.sqrt E)

/-- The BP denoiser `bpDenoiser G R E M` is differentiable everywhere on `EuclideanSpace ℝ (Fin d)`
when every check node has degree at least `2` and `∀ j, M j j ≠ 0`. -/
theorem differentiable_bpDenoiser {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    (R : ℕ) (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (_hM : ∀ j : Fin d, M j j ≠ 0) :
    Differentiable ℝ (bpDenoiser G R E M) :=
  fun s ↦ (hasFDerivAt_bpDenoiser G hdeg R E M s).differentiableAt

private lemma euclideanSpace_norm_le_sum_abs {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ≤ ∑ j : Fin d, |y j| := by
  have hy : y = ∑ j : Fin d, y j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hy]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Unconditional global Lipschitz continuity of `bpDenoiser G R E M` for ALL rounds `R : ℕ`,
all signal energies `0 ≤ E`, and all positive-diagonal variance matrices `M`. -/
theorem lipschitzWith_bpDenoiser {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    (R : ℕ) {E : ℝ} (_hE : 0 ≤ E) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ j : Fin d, 0 < M j j) :
    ∃ K : ℝ≥0, LipschitzWith K (bpDenoiser G R E M) := by
  have hdiff : Differentiable ℝ (bpDenoiser G R E M) :=
    differentiable_bpDenoiser G hdeg R E M fun j ↦ (hM j).ne'
  set M_llr : ℝ := 1 + (Fintype.card (Fin m) : ℝ) *
    ((Fintype.card (Fin d) : ℝ) * varToCheckDerivBound (Fin d) (Fin m) R)
  have hM_llr_nn : 0 ≤ M_llr := by
    have := varToCheckDerivBound_nonneg (Fin d) (Fin m) R; positivity
  set M_ch : ℝ := ∑ k : Fin d, 2 * Real.sqrt E / M k k
  have hM_ch_nn : 0 ≤ M_ch :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg E)) (hM k).le
  set K_real : ℝ := (d : ℝ) * ((Real.sqrt E / 2) * (M_llr * M_ch))
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨⟨K_real, hK_nn⟩, lipschitzWith_of_nnNorm_fderiv_le hdiff fun s ↦ ?_⟩
  change ‖fderiv ℝ (bpDenoiser G R E M) s‖ ≤ K_real
  refine ContinuousLinearMap.opNorm_le_bound _ hK_nn fun v ↦ ?_
  rw [(hasFDerivAt_bpDenoiser G hdeg R E M s).fderiv]
  refine (euclideanSpace_norm_le_sum_abs _).trans ?_
  have hch_norm : ‖channelScaleCLM E M v‖ ≤ M_ch * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_ch_nn (norm_nonneg v))]
    intro k
    rw [channelScaleCLM_apply, Real.norm_eq_abs]
    have hnum : |2 * Real.sqrt E * v k| = 2 * Real.sqrt E * |v k| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg E))]
    have hk_le : 2 * Real.sqrt E / M k k ≤ M_ch :=
      Finset.single_le_sum (f := fun j ↦ 2 * Real.sqrt E / M j j)
        (fun j _ ↦ div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg E)) (hM j).le)
        (Finset.mem_univ k)
    calc |2 * Real.sqrt E * v k / M k k|
        = |2 * Real.sqrt E * v k| / |M k k| := abs_div _ _
      _ = (2 * Real.sqrt E / M k k) * |v k| := by
          rw [hnum, abs_of_pos (hM k)]; ring
      _ ≤ M_ch * ‖v‖ := mul_le_mul hk_le (PiLp.norm_apply_le v k) (abs_nonneg _) hM_ch_nn
  have hcoord : ∀ j : Fin d,
      |(((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j' ↦
          (Real.sqrt E * ((1 - Real.tanh (bpPosteriorLLR G R (channelScaleCLM E M s) j' / 2) ^ 2) *
            (1 / 2))) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j' +
              ∑ i ∈ G.checkNeighbors j', checkToVarFDeriv G R (channelScaleCLM E M s) i j').comp
              (channelScaleCLM E M)))) v) j| ≤
        (Real.sqrt E / 2) * (M_llr * M_ch) * ‖v‖ := by
    intro j
    set u := bpPosteriorLLR G R (channelScaleCLM E M s) j / 2
    set D := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
      ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R (channelScaleCLM E M s) i j
    have hD_norm : ‖D‖ ≤ M_llr := by
      refine (norm_add_le _ _).trans (add_le_add (norm_proj_le_one j) ?_)
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ norm_checkToVarFDeriv_le G R _ i j).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
        (mul_nonneg (Nat.cast_nonneg _) (varToCheckDerivBound_nonneg (Fin d) (Fin m) R))
    have ht_sq : |1 - Real.tanh u ^ 2| ≤ 1 := by
      have ht := abs_lt.mp (Real.abs_tanh_lt_one u)
      have h1 : Real.tanh u ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht0 : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hcoeff : |Real.sqrt E * ((1 - Real.tanh u ^ 2) * (1 / 2))| ≤ Real.sqrt E / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg E),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [Real.sqrt_nonneg E]
    rw [ContinuousLinearMap.comp_apply, piLp_symm_toCLM_apply, ContinuousLinearMap.pi_apply,
      smul_apply, smul_eq_mul, abs_mul]
    have hDv : |D (channelScaleCLM E M v)| ≤ M_llr * M_ch * ‖v‖ := by
      calc |D (channelScaleCLM E M v)|
          = ‖D (channelScaleCLM E M v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖D‖ * ‖channelScaleCLM E M v‖ := D.le_opNorm _
        _ ≤ M_llr * (M_ch * ‖v‖) := mul_le_mul hD_norm hch_norm (norm_nonneg _) hM_llr_nn
        _ = M_llr * M_ch * ‖v‖ := by ring
    calc |Real.sqrt E * ((1 - Real.tanh u ^ 2) * (1 / 2))| * |D (channelScaleCLM E M v)|
        ≤ (Real.sqrt E / 2) * (M_llr * M_ch * ‖v‖) :=
          mul_le_mul hcoeff hDv (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg E) two_pos.le)
      _ = (Real.sqrt E / 2) * (M_llr * M_ch) * ‖v‖ := by ring
  refine (Finset.sum_le_sum fun j _ ↦ hcoord j).trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change (d : ℝ) * ((Real.sqrt E / 2) * (M_llr * M_ch) * ‖v‖) ≤ K_real * ‖v‖
  simp only [K_real]
  ring_nf
  exact le_rfl

end DenoiserCalculus

end PaperLib.InformationTheory

end
