/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Harish-Chandra Cusp-Form Rapid Decay on Siegel Sets and Trace-Class Convolution

Standalone textbook formalization of Harish-Chandra's rapid decay theorem for automorphic cusp
forms on Siegel sets in arbitrary finite relative rank, together with the deduction that right
convolution by Dixmier--Malliavin factorized smooth compactly supported test functions acts as a
Hilbert--Schmidt, trace-class, and compact operator on $L^2_{\mathrm{cusp}}$. All results hold
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

- `PaperLib.SiegelWeil.siegelDomain`, `PaperLib.SiegelWeil.siegelGrowthWeight`,
  `PaperLib.SiegelWeil.siegelDecayWeight`, `PaperLib.SiegelWeil.unitarySimpleRootWeight`,
  `PaperLib.SiegelWeil.siegelModularFactorMeasure`,
  `PaperLib.SiegelWeil.siegelModularConeMeasure`, `PaperLib.SiegelWeil.unipotentConstantTerm`:
  Siegel domains, root-height envelopes, $U(p, q)$ modular weights, Iwasawa--Siegel cone measures,
  and parabolic constant terms.
- `PaperLib.SiegelWeil.cuspForm_rapidDecay_siegelSet`: Harish-Chandra multi-rank rapid decay on
  Siegel sets, with single-root, boundedness, dyadic-torus, and $L^2$-integrability corollaries.
- `PaperLib.SiegelWeil.rightConv`, `PaperLib.SiegelWeil.groupConv`,
  `PaperLib.SiegelWeil.memLp_rightConv`, `PaperLib.SiegelWeil.cuspidalOp_groupConv_eq_comp`:
  $L^1 * L^2 \to L^2$ Young bound and convolution homomorphism $R(f_1 * f_2) = R(f_1) \circ R(f_2)$.
- `PaperLib.SiegelWeil.mem_hilbertSchmidt_of_pointwise_L2_weight`,
  `PaperLib.SiegelWeil.mem_traceClass_comp_of_mem_hilbertSchmidt`,
  `PaperLib.SiegelWeil.cuspidalConvolution_hilbertSchmidt`,
  `PaperLib.SiegelWeil.cuspidalConvolution_traceClass`: Godement's Hilbert--Schmidt criterion,
  Schatten product theorem ($\mathcal{S}_2 \circ \mathcal{S}_2 \subseteq \mathcal{S}_1$), and
  trace-class / compactness of cuspidal convolution.
- Concrete evaluations (`PaperLib.SiegelWeil.rankTwoComplexCuspForm_rapidDecay`,
  `PaperLib.SiegelWeil.zmodTwoAltKernel_traceClass_projection`) and sharpness counterexamples.

## References

- Harish-Chandra, *Automorphic Forms on Semisimple Lie Groups*, LNM 62, Springer, 1968, Ch. I.
- A. Borel, *Introduction aux groupes arithmétiques*, Hermann, Paris, 1969, Sec. 12--15.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge Univ.
  Press, 1995, Ch. I.2.12 and I.2.18.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate lp unitInterval

namespace PaperLib.SiegelWeil

/-! ### 1. Siegel Domains, Root-Height Weights, and Iwasawa--Siegel Cone Measures -/

section SiegelGeometry

/-- The Siegel domain `{x | ∀ α : Δ, t ≤ rootHeight x α}` of simple-root threshold `t`. -/
@[expose] def siegelDomain {Δ X : Type*} (t : ℝ) (rootHeight : X → Δ → ℝ) : Set X :=
  {x | ∀ α : Δ, t ≤ rootHeight x α}

/-- Membership characterization for `siegelDomain`. -/
theorem mem_siegelDomain_iff {Δ X : Type*} {t : ℝ} {rootHeight : X → Δ → ℝ} {x : X} :
    x ∈ siegelDomain t rootHeight ↔ ∀ α : Δ, t ≤ rootHeight x α := by rfl

/-- Strict positivity of every simple-root height coordinate on `siegelDomain t rootHeight`. -/
theorem rootHeight_pos_of_mem_siegelDomain {Δ X : Type*} {t : ℝ} {rootHeight : X → Δ → ℝ}
    (ht : 0 < t) {x : X} (hx : x ∈ siegelDomain t rootHeight) (α : Δ) : 0 < rootHeight x α :=
  lt_of_lt_of_le ht (mem_siegelDomain_iff.mp hx α)

/-- Moderate-growth root-height envelope `∏ α : Δ, (a α) ^ (r α)` on a Siegel torus cone. -/
@[expose] def siegelGrowthWeight {Δ : Type*} [Fintype Δ] (r : Δ → ℝ) (a : Δ → ℝ) : ℝ :=
  ∏ α : Δ, (a α) ^ (r α)

/-- Positivity of `siegelGrowthWeight` on strictly positive root-height tuples. -/
theorem siegelGrowthWeight_pos {Δ : Type*} [Fintype Δ] (r : Δ → ℝ) {a : Δ → ℝ}
    (ha : ∀ α : Δ, 0 < a α) : 0 < siegelGrowthWeight r a :=
  Finset.prod_pos fun α _ ↦ Real.rpow_pos_of_pos (ha α) (r α)

/-- Simultaneous super-polynomial decay envelope `∏ α : Δ, ((a α) ^ N)⁻¹` of degree `N`. -/
@[expose] def siegelDecayWeight {Δ : Type*} [Fintype Δ] (N : ℕ) (a : Δ → ℝ) : ℝ :=
  ∏ α : Δ, ((a α) ^ N)⁻¹

/-- Positivity of `siegelDecayWeight` on strictly positive root-height tuples. -/
theorem siegelDecayWeight_pos {Δ : Type*} [Fintype Δ] (N : ℕ) {a : Δ → ℝ}
    (ha : ∀ α : Δ, 0 < a α) : 0 < siegelDecayWeight N a :=
  Finset.prod_pos fun α _ ↦ inv_pos.mpr (pow_pos (ha α) N)

/-- At degree `N = 0`, `siegelDecayWeight 0 a = 1`. -/
@[simp]
theorem siegelDecayWeight_zero {Δ : Type*} [Fintype Δ] (a : Δ → ℝ) : siegelDecayWeight 0 a = 1 := by
  simp [siegelDecayWeight]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Comparison between the simultaneous product decay weight and a single simple root `α₀`. -/
theorem siegelDecayWeight_le_single_root {Δ : Type*} [Fintype Δ]
    {t : ℝ} (ht : 0 < t) (N : ℕ) {a : Δ → ℝ} (ha : ∀ α : Δ, t ≤ a α) (α₀ : Δ) :
    siegelDecayWeight N a ≤ ((t ^ N)⁻¹) ^ (Fintype.card Δ - 1) * ((a α₀) ^ N)⁻¹ := by
  classical
  have hpos : ∀ α : Δ, 0 < a α := fun α ↦ lt_of_lt_of_le ht (ha α)
  unfold siegelDecayWeight
  rw [← Finset.mul_prod_erase Finset.univ (fun α ↦ ((a α) ^ N)⁻¹) (Finset.mem_univ α₀), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (hpos α₀).le N))
  calc ∏ x ∈ Finset.univ.erase α₀, ((a x) ^ N)⁻¹
      ≤ ∏ _x ∈ Finset.univ.erase α₀, ((t ^ N)⁻¹) :=
        finset_prod_le_prod_of_nonneg (fun x _ ↦ inv_nonneg.mpr (pow_nonneg (hpos x).le N))
          (fun x _ ↦ inv_anti₀ (pow_pos ht N) (pow_le_pow_left₀ ht.le (ha x) N))
    _ = ((t ^ N)⁻¹) ^ (Fintype.card Δ - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_univ]

/-- Minimal-parabolic simple-root modular weights $m_i$ of $U(p, q)$ ($q \le p$). -/
@[expose] def unitarySimpleRootWeight (p q : ℕ) (i : Fin q) : ℝ :=
  if (i : ℕ) + 1 < q then 2 * ((i : ℝ) + 1) * ((p : ℝ) + (q : ℝ) - (i : ℝ) - 1)
  else if p ≤ q then (q : ℝ) ^ 2 else 2 * (p : ℝ) * (q : ℝ)

/-- Every minimal-parabolic simple-root modular weight of $U(p, q)$ is positive when $q \le p$. -/
theorem unitarySimpleRootWeight_pos {p q : ℕ} (hpq : q ≤ p) (i : Fin q) :
    0 < unitarySimpleRootWeight p q i := by
  unfold unitarySimpleRootWeight
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hp : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hq (by exact_mod_cast hpq)
  split_ifs with hi _
  · have hlt : ((i : ℕ) + 1 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast Nat.lt_add_left p hi
    push_cast at hlt; nlinarith [show (0 : ℝ) < (i : ℝ) + 1 by positivity]
  · positivity
  · positivity

/-- Closed ground evaluations of the rank-2 modular weights of $U(2, 2)$ and $U(3, 2)$. -/
theorem unitarySimpleRootWeight_rankTwo_values :
    unitarySimpleRootWeight 2 2 0 = 6 ∧ unitarySimpleRootWeight 2 2 1 = 4 ∧
    unitarySimpleRootWeight 3 2 0 = 8 ∧ unitarySimpleRootWeight 3 2 1 = 12 := by
  unfold unitarySimpleRootWeight; norm_num

/-- One-dimensional Iwasawa--Siegel modular measure $y^{-(m+1)}\,dy$ on $[t, \infty)$. -/
@[expose] def siegelModularFactorMeasure (t m : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ici t)).withDensity fun y ↦ ENNReal.ofReal (y ^ (-(m + 1)))

/-- Product Iwasawa--Siegel modular measure on the Siegel cone $[t, \infty)^\Delta$. -/
@[expose] def siegelModularConeMeasure {Δ : Type*} [Fintype Δ] (t : ℝ) (m : Δ → ℝ) :
    Measure (Δ → ℝ) :=
  Measure.pi fun α ↦ siegelModularFactorMeasure t (m α)

private lemma lintegral_Ici_rpow_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫⁻ y in Set.Ici t, ENNReal.ofReal (y ^ (-(s + 1))) = ENNReal.ofReal (t ^ (-s) / s) := by
  have ha : -(s + 1) < -1 := by linarith
  have hInt : IntegrableOn (fun y : ℝ ↦ y ^ (-(s + 1))) (Set.Ici t) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt ha ht)
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Ici t)), 0 ≤ y ^ (-(s + 1)) :=
    (ae_restrict_mem measurableSet_Ici).mono fun _ hy ↦ Real.rpow_nonneg (ht.le.trans hy) _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, integral_Ioi_rpow_of_lt ha ht,
    show -(s + 1) + 1 = -s by ring]
  congr 1; field_simp [hs.ne']

/-- Exact closed-form integral of $y^{-2N}$ against `siegelModularFactorMeasure t m`. -/
theorem lintegral_siegelModularFactorMeasure_sq_inv_pow {t m : ℝ} (ht : 0 < t) (N : ℕ)
    (hs : 0 < 2 * (N : ℝ) + m) :
    ∫⁻ y, ‖((y ^ N)⁻¹ : ℝ)‖ₑ ^ 2 ∂(siegelModularFactorMeasure t m) =
      ENNReal.ofReal (t ^ (-(2 * (N : ℝ) + m)) / (2 * (N : ℝ) + m)) := by
  unfold siegelModularFactorMeasure
  have hmd : Measurable fun y : ℝ ↦ ENNReal.ofReal (y ^ (-(m + 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hmd (by fun_prop)]
  have hae : (fun y : ℝ ↦ ((fun z ↦ ENNReal.ofReal (z ^ (-(m + 1)))) *
      fun z ↦ ‖((z ^ N)⁻¹ : ℝ)‖ₑ ^ 2) y) =ᵐ[volume.restrict (Set.Ici t)]
      fun y : ℝ ↦ ENNReal.ofReal (y ^ (-(2 * (N : ℝ) + m + 1))) :=
    (ae_restrict_mem measurableSet_Ici).mono fun y hy ↦ by
      have hypos : 0 < y := lt_of_lt_of_le ht hy
      have hnorm : ‖((y ^ N)⁻¹ : ℝ)‖ₑ ^ 2 = ENNReal.ofReal (y ^ (-(2 * (N : ℝ)))) := by
        rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg hypos.le N)),
          ← ENNReal.ofReal_pow (inv_nonneg.mpr (pow_nonneg hypos.le N))]
        congr 1; rw [inv_pow, ← pow_mul, mul_comm N 2, Real.rpow_neg hypos.le, ← Real.rpow_natCast]
        norm_cast
      simp only [Pi.mul_apply, hnorm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hypos.le _),
        ← Real.rpow_add hypos]
      congr 2; ring
  rw [lintegral_congr_ae hae, lintegral_Ici_rpow_eq ht hs]

/-- Every `siegelModularFactorMeasure t m` is sigma-finite. -/
theorem sigmaFinite_siegelModularFactorMeasure (t m : ℝ) :
    SigmaFinite (siegelModularFactorMeasure t m) :=
  SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

/-- Explicit $L^2$-integrability of `siegelDecayWeight N` on the Iwasawa--Siegel cone
$[t, \infty)^\Delta$ whenever $2N + m_\alpha > 0$ for every simple root $\alpha \in \Delta$. -/
theorem memLp_siegelDecayWeight_siegelModularCone {Δ : Type*} [Fintype Δ] {t : ℝ} (ht : 0 < t)
    {m : Δ → ℝ} (N : ℕ) (hs : ∀ α : Δ, 0 < 2 * (N : ℝ) + m α) :
    MemLp (siegelDecayWeight N) 2 (siegelModularConeMeasure t m) := by
  have : ∀ α : Δ, SigmaFinite (siegelModularFactorMeasure t (m α)) :=
    fun α ↦ sigmaFinite_siegelModularFactorMeasure t (m α)
  have hmeas : Measurable (siegelDecayWeight (Δ := Δ) N) := by unfold siegelDecayWeight; fun_prop
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  rw [show (fun a : Δ → ℝ ↦ (siegelDecayWeight N a) ^ 2) =
      fun a : Δ → ℝ ↦ ∏ α : Δ, ((a α) ^ N)⁻¹ ^ 2 from
    funext fun a ↦ by unfold siegelDecayWeight; rw [Finset.prod_pow], siegelModularConeMeasure]
  refine Integrable.fintype_prod (μ := fun α ↦ siegelModularFactorMeasure t (m α))
    (f := fun _ y ↦ ((y ^ N)⁻¹ : ℝ) ^ 2) fun α ↦ ⟨(by fun_prop : Measurable _).aestronglyMeasurable,
      ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun y : ℝ ↦ ‖((y ^ N)⁻¹ : ℝ) ^ 2‖ₑ) =
      fun y : ℝ ↦ ‖((y ^ N)⁻¹ : ℝ)‖ₑ ^ 2 from funext fun y ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_pow, ENNReal.ofReal_pow (norm_nonneg _)],
    lintegral_siegelModularFactorMeasure_sq_inv_pow ht N (hs α)]
  exact ENNReal.ofReal_lt_top

end SiegelGeometry

/-! ### 2. Parabolic Constant Terms & Harish-Chandra Rapid Decay on Siegel Sets -/

section HarishChandraRapidDecay

/-- Unipotent constant term of a complex-valued function `φ : X → ℂ` along `(Q α, μ α)`. -/
@[expose] def unipotentConstantTerm {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (unipAct : ∀ α, Q α → X → X) (α : Δ) (φ : X → ℂ) (x : X) : ℂ :=
  ∫ u, φ (unipAct α u x) ∂(μ α)

/-- Additivity of `unipotentConstantTerm` for integrable fiber slices. -/
theorem unipotentConstantTerm_add {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (unipAct : ∀ α, Q α → X → X) (α : Δ) {φ ψ : X → ℂ} {x : X}
    (hφ : Integrable (fun u ↦ φ (unipAct α u x)) (μ α))
    (hψ : Integrable (fun u ↦ ψ (unipAct α u x)) (μ α)) :
    unipotentConstantTerm μ unipAct α (φ + ψ) x =
      unipotentConstantTerm μ unipAct α φ x + unipotentConstantTerm μ unipAct α ψ x :=
  integral_add hφ hψ

/-- Complex scalar homogeneity of `unipotentConstantTerm`. -/
@[simp]
theorem unipotentConstantTerm_smul {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (unipAct : ∀ α, Q α → X → X) (α : Δ) (c : ℂ) (φ : X → ℂ) (x : X) :
    unipotentConstantTerm μ unipAct α (c • φ) x = c * unipotentConstantTerm μ unipAct α φ x :=
  integral_const_mul c (fun u ↦ φ (unipAct α u x))

/-- Complex zero-mean oscillation inequality on a probability space. -/
theorem norm_le_integral_norm_sub_of_integral_eq_zero {Q₀ : Type*} [MeasurableSpace Q₀]
    (μ₀ : Measure Q₀) [IsProbabilityMeasure μ₀] {f : Q₀ → ℂ} (hf : Integrable f μ₀)
    (hzero : ∫ u, f u ∂μ₀ = 0) (v : ℂ) :
    ‖v‖ ≤ ∫ u, ‖f u - v‖ ∂μ₀ := by
  have hv : v = ∫ u, (v - f u) ∂μ₀ := by
    rw [integral_sub (integrable_const v) hf, integral_const, probReal_univ, one_smul, hzero,
      sub_zero]
  calc ‖v‖ = ‖∫ u, (v - f u) ∂μ₀‖ := congrArg norm hv
    _ ≤ ∫ u, ‖v - f u‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ = ∫ u, ‖f u - v‖ ∂μ₀ := integral_congr_ae (Eventually.of_forall fun u ↦ norm_sub_rev v (f u))

/-- Mean-value adjoint-contraction bound along a $C^1$ unipotent path $\Phi : [0, 1] \to \mathbb{C}$
(Harish-Chandra, LNM 62, Ch. I, Sec. 4). -/
theorem norm_sub_le_inv_mul_of_hasDerivWithinAt {Φ Φ' : ℝ → ℂ} {aα B : ℝ}
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ (Φ' s) (Set.Icc 0 1) s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Φ' s‖ ≤ aα⁻¹ * B) :
    ‖Φ 1 - Φ 0‖ ≤ aα⁻¹ * B := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Harish-Chandra's fundamental difference estimate (LNM 62, Ch. I, Sec. 4, Lemma 8). -/
theorem zero_unipotentConstantTerm_contraction {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    (unipAct : ∀ α, Q α → X → X) (α : Δ) {φ : X → ℂ} {x : X} {aα B : ℝ}
    (hint : Integrable (fun u ↦ φ (unipAct α u x)) (μ α))
    (hcusp : unipotentConstantTerm μ unipAct α φ x = 0)
    (hosc : ∀ u : Q α, ‖φ (unipAct α u x) - φ x‖ ≤ aα⁻¹ * B) :
    ‖φ x‖ ≤ aα⁻¹ * B := by
  calc ‖φ x‖ ≤ ∫ u, ‖φ (unipAct α u x) - φ x‖ ∂(μ α) :=
        norm_le_integral_norm_sub_of_integral_eq_zero (μ α) hint hcusp (φ x)
    _ ≤ ∫ _u, aα⁻¹ * B ∂(μ α) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall hosc)
    _ = aα⁻¹ * B := by rw [integral_const, probReal_univ, one_smul]

/-- Homogeneous multi-root upper bound (Harish-Chandra, LNM 62, Lemma 10, part 1). -/
theorem prod_rpow_le_max_root_rpow {Δ : Type*} [Fintype Δ] {r a : Δ → ℝ}
    (hr : ∀ β : Δ, 0 ≤ r β) (ha : ∀ β : Δ, 0 < a β) {α₀ : Δ}
    (hmax : ∀ β : Δ, a β ≤ a α₀) :
    siegelGrowthWeight r a ≤ (a α₀) ^ (∑ β : Δ, r β) := by
  unfold siegelGrowthWeight
  calc ∏ β : Δ, (a β) ^ (r β) ≤ ∏ β : Δ, (a α₀) ^ (r β) :=
        finset_prod_le_prod_of_nonneg (fun β _ ↦ Real.rpow_nonneg (ha β).le _)
          (fun β _ ↦ Real.rpow_le_rpow (ha β).le (hmax β) (hr β))
    _ = (a α₀) ^ (∑ β : Δ, r β) := (Real.rpow_sum_of_pos (ha α₀) r Finset.univ).symm

/-- Homogeneous multi-root lower comparison (Harish-Chandra, LNM 62, Lemma 10, part 2). -/
theorem max_root_pow_inv_le_siegelDecayWeight {Δ : Type*} [Fintype Δ] (N : ℕ) {a : Δ → ℝ}
    (ha : ∀ β : Δ, 0 < a β) {α₀ : Δ} (hmax : ∀ β : Δ, a β ≤ a α₀) :
    ((a α₀) ^ (N * Fintype.card Δ))⁻¹ ≤ siegelDecayWeight N a := by
  unfold siegelDecayWeight
  calc ((a α₀) ^ (N * Fintype.card Δ))⁻¹ = (((a α₀) ^ N) ^ Fintype.card Δ)⁻¹ := by rw [pow_mul]
    _ = ((a α₀) ^ N)⁻¹ ^ Fintype.card Δ := (inv_pow _ _).symm
    _ = ∏ _β : Δ, ((a α₀) ^ N)⁻¹ := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ β : Δ, ((a β) ^ N)⁻¹ :=
        finset_prod_le_prod_of_nonneg (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (ha α₀).le N))
          (fun β _ ↦ inv_anti₀ (pow_pos (ha β) N) (pow_le_pow_left₀ (ha β).le (hmax β) N))

section RapidDecayTheorems

variable {Δ X : Type*} [Fintype Δ] {Q : Δ → Type*}
  [∀ β, MeasurableSpace (Q β)] (μ : ∀ β, Measure (Q β)) [∀ β, IsProbabilityMeasure (μ β)]
  (unipAct : ∀ β, Q β → X → X) (rootHeight : X → Δ → ℝ) {t : ℝ} (ht : 0 < t)
  {r : Δ → ℝ} (D : ℕ → X → ℂ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
  (hint : ∀ m β (x : X), x ∈ siegelDomain t rootHeight →
    Integrable (fun u ↦ D m (unipAct β u x)) (μ β))
  (hcusp : ∀ m β (x : X), x ∈ siegelDomain t rootHeight →
    unipotentConstantTerm μ unipAct β (D m) x = 0)
  (hgrow : ∀ m (x : X), x ∈ siegelDomain t rootHeight →
    ‖D m x‖ ≤ C m * siegelGrowthWeight r (rootHeight x))
  (hdiff : ∀ m β (x : X) (u : Q β) (B : ℝ), x ∈ siegelDomain t rootHeight → 0 ≤ B →
    (∀ z : X, rootHeight z = rootHeight x → ‖D (m + 1) z‖ ≤ B) →
    ‖D m (unipAct β u x) - D m x‖ ≤ (rootHeight x β)⁻¹ * B)

include μ unipAct ht hC hint hcusp hgrow hdiff

/-- Harish-Chandra's iterated single-root parabolic decay estimate (LNM 62, Ch. I, Sec. 4,
Lemma 9). -/
theorem iterated_cuspForm_decay_along_root (α : Δ) :
    ∀ (k m : ℕ) (x : X), x ∈ siegelDomain t rootHeight →
      ‖D m x‖ ≤ C (m + k) * ((rootHeight x α) ^ k)⁻¹ * siegelGrowthWeight r (rootHeight x) := by
  intro k; induction k with
  | zero => intro m x hx; simpa using hgrow m x hx
  | succ k ih =>
    intro m x hx
    have hpos : ∀ β : Δ, 0 < rootHeight x β := rootHeight_pos_of_mem_siegelDomain ht hx
    let B : ℝ := C (m + 1 + k) * ((rootHeight x α) ^ k)⁻¹ * siegelGrowthWeight r (rootHeight x)
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (hC _) (inv_nonneg.mpr (pow_nonneg (hpos α).le k)))
      (siegelGrowthWeight_pos r hpos).le
    have hstep := zero_unipotentConstantTerm_contraction μ unipAct α (hint m α x hx)
      (hcusp m α x hx) (fun u ↦ hdiff m α x u B hx hB fun z hz ↦ by
        simpa only [B, hz] using ih (m + 1) z (fun β ↦ hz ▸ hx β))
    have hEq : (rootHeight x α)⁻¹ * B =
        C (m + (k + 1)) * ((rootHeight x α) ^ (k + 1))⁻¹ * siegelGrowthWeight r (rootHeight x) := by
      dsimp only [B]; rw [show m + 1 + k = m + (k + 1) by omega, pow_succ', mul_inv]; ring
    linarith

/-- **Harish-Chandra Rapid Decay Theorem on Siegel Sets** (Harish-Chandra, LNM 62, Ch. I, Sec. 4,
Theorem 1; Mœglin--Waldspurger, Ch. I.2.12).

On a Siegel domain `siegelDomain t rootHeight` ($t > 0$) of arbitrary finite relative rank
`[Fintype Δ] [Nonempty Δ]`, any smooth cuspidal derivative tower `D : ℕ → X → ℂ` of moderate
growth `r ≥ 0` satisfies super-polynomial decay in every simple-root height parameter
simultaneously, with explicit constant `B_N = C (⌈∑ r⌉₊ + N * |Δ|) * t ^ (-(⌈∑ r⌉₊ - ∑ r))`. -/
theorem cuspForm_rapidDecay_siegelSet [Nonempty Δ] (hr : ∀ β : Δ, 0 ≤ r β) (N : ℕ) :
    let R : ℝ := ∑ β : Δ, r β
    let k : ℕ := Nat.ceil R + N * Fintype.card Δ
    let B : ℝ := C k * t ^ (-((Nat.ceil R : ℝ) - R))
    0 ≤ B ∧ ∀ x : X, x ∈ siegelDomain t rootHeight →
      ‖D 0 x‖ ≤ B * siegelDecayWeight N (rootHeight x) := by
  intro R k B
  refine ⟨mul_nonneg (hC k) (Real.rpow_nonneg ht.le _), fun x hx ↦ ?_⟩
  have hpos : ∀ β : Δ, 0 < rootHeight x β := rootHeight_pos_of_mem_siegelDomain ht hx
  obtain ⟨α₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (rootHeight x) Finset.univ_nonempty
  have hmax' : ∀ β : Δ, rootHeight x β ≤ rootHeight x α₀ := fun β ↦ hmax β (Finset.mem_univ β)
  have hiter := iterated_cuspForm_decay_along_root μ unipAct rootHeight ht D C hC
    hint hcusp hgrow hdiff α₀ k 0 x hx
  simp only [zero_add] at hiter
  have hε_le : (rootHeight x α₀) ^ (-((Nat.ceil R : ℝ) - R)) ≤ t ^ (-((Nat.ceil R : ℝ) - R)) := by
    rw [Real.rpow_neg (hpos α₀).le, Real.rpow_neg ht.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht _)
      (Real.rpow_le_rpow ht.le (mem_siegelDomain_iff.mp hx α₀) (sub_nonneg.mpr (Nat.le_ceil R)))
  have hsplit : ((rootHeight x α₀) ^ k)⁻¹ * (rootHeight x α₀) ^ R =
      (rootHeight x α₀) ^ (-((Nat.ceil R : ℝ) - R)) *
        ((rootHeight x α₀) ^ (N * Fintype.card Δ))⁻¹ := by
    rw [← Real.rpow_natCast (rootHeight x α₀) k, ← Real.rpow_neg (hpos α₀).le,
      ← Real.rpow_add (hpos α₀), ← Real.rpow_natCast (rootHeight x α₀) (N * Fintype.card Δ),
      ← Real.rpow_neg (hpos α₀).le, ← Real.rpow_add (hpos α₀)]
    congr 1; dsimp only [k]; push_cast; ring
  have hprod_le := mul_le_mul hε_le (max_root_pow_inv_le_siegelDecayWeight N hpos hmax')
    (inv_nonneg.mpr (pow_nonneg (hpos α₀).le _)) (Real.rpow_nonneg ht.le _)
  calc ‖D 0 x‖ ≤ C k * ((rootHeight x α₀) ^ k)⁻¹ * siegelGrowthWeight r (rootHeight x) := hiter
    _ ≤ C k * ((rootHeight x α₀) ^ k)⁻¹ * (rootHeight x α₀) ^ R :=
        mul_le_mul_of_nonneg_left (prod_rpow_le_max_root_rpow hr hpos hmax')
          (mul_nonneg (hC k) (inv_nonneg.mpr (pow_nonneg (hpos α₀).le k)))
    _ = C k * ((rootHeight x α₀) ^ (-((Nat.ceil R : ℝ) - R)) *
          ((rootHeight x α₀) ^ (N * Fintype.card Δ))⁻¹) := by rw [mul_assoc, hsplit]
    _ ≤ B * siegelDecayWeight N (rootHeight x) := by
        simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left hprod_le (hC k)

/-- Single-root super-polynomial decay corollary of `cuspForm_rapidDecay_siegelSet`. -/
theorem cuspForm_rapidDecay_singleRoot [Nonempty Δ] (hr : ∀ β : Δ, 0 ≤ r β)
    (α₀ : Δ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, x ∈ siegelDomain t rootHeight →
      ‖D 0 x‖ ≤ B * ((rootHeight x α₀) ^ N)⁻¹ := by
  obtain ⟨hB0, hdecay⟩ := cuspForm_rapidDecay_siegelSet μ unipAct rootHeight ht D C hC
    hint hcusp hgrow hdiff hr N
  refine ⟨_ * ((t ^ N)⁻¹) ^ (Fintype.card Δ - 1),
    mul_nonneg hB0 (pow_nonneg (inv_nonneg.mpr (pow_nonneg ht.le N)) _), fun x hx ↦ ?_⟩
  calc ‖D 0 x‖ ≤ _ * siegelDecayWeight N (rootHeight x) := hdecay x hx
    _ ≤ _ * (((t ^ N)⁻¹) ^ (Fintype.card Δ - 1) * ((rootHeight x α₀) ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_left (siegelDecayWeight_le_single_root ht N hx α₀) hB0
    _ = _ * ((t ^ N)⁻¹) ^ (Fintype.card Δ - 1) * ((rootHeight x α₀) ^ N)⁻¹ := by ring

/-- Global uniform boundedness on a Siegel domain (`N = 0` specialization). -/
theorem cuspForm_bounded_siegelSet [Nonempty Δ] (hr : ∀ β : Δ, 0 ≤ r β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, x ∈ siegelDomain t rootHeight → ‖D 0 x‖ ≤ B := by
  obtain ⟨hB0, hdecay⟩ := cuspForm_rapidDecay_siegelSet μ unipAct rootHeight ht D C hC
    hint hcusp hgrow hdiff hr 0
  exact ⟨_, hB0, fun x hx ↦ by simpa [siegelDecayWeight_zero] using hdecay x hx⟩

end RapidDecayTheorems

/-- Specialization of `cuspForm_rapidDecay_siegelSet` to dyadic Siegel-torus coordinates
`rootHeight x α = (2 : ℝ) ^ (dyadic x α)` ($2^{x_\alpha} \ge 1$). -/
theorem cuspForm_rapidDecay_dyadicTorus {Δ X : Type*} [Fintype Δ] [Nonempty Δ] {Q : Δ → Type*}
    [∀ β, MeasurableSpace (Q β)] (μ : ∀ β, Measure (Q β)) [∀ β, IsProbabilityMeasure (μ β)]
    (unipAct : ∀ β, Q β → X → X) (dyadic : X → Δ → ℕ)
    {r : Δ → ℝ} (hr : ∀ β : Δ, 0 ≤ r β) (D : ℕ → X → ℂ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hint : ∀ m β (x : X), Integrable (fun u ↦ D m (unipAct β u x)) (μ β))
    (hcusp : ∀ m β (x : X), unipotentConstantTerm μ unipAct β (D m) x = 0)
    (hgrow : ∀ m (x : X),
      ‖D m x‖ ≤ C m * siegelGrowthWeight r (fun β ↦ (2 : ℝ) ^ (dyadic x β)))
    (hdiff : ∀ m β (x : X) (u : Q β) (B : ℝ), 0 ≤ B →
      (∀ z : X, dyadic z = dyadic x → ‖D (m + 1) z‖ ≤ B) →
      ‖D m (unipAct β u x) - D m x‖ ≤ ((2 : ℝ) ^ (dyadic x β))⁻¹ * B) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X,
      ‖D 0 x‖ ≤ B * (((2 : ℝ) ^ (N * ∑ β : Δ, dyadic x β))⁻¹) := by
  obtain ⟨hB0, hdec⟩ := cuspForm_rapidDecay_siegelSet μ unipAct (fun x β ↦ (2 : ℝ) ^ (dyadic x β))
    zero_lt_one D C hC (fun m β x _ ↦ hint m β x) (fun m β x _ ↦ hcusp m β x)
    (fun m x _ ↦ hgrow m x) (fun m β x u B _ hB hz ↦ hdiff m β x u B hB fun z hzd ↦
      hz z (funext fun _ ↦ by rw [hzd])) hr N
  refine ⟨_, hB0, fun x ↦ ?_⟩
  rw [show (((2 : ℝ) ^ (N * ∑ β : Δ, dyadic x β))⁻¹) =
      siegelDecayWeight N (fun β ↦ (2 : ℝ) ^ (dyadic x β)) by
    unfold siegelDecayWeight; rw [Finset.prod_inv_distrib]; congr 1
    simp only [← pow_mul, mul_comm _ N, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]]
  exact hdec x (fun _ ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

end HarishChandraRapidDecay

/-! ### 3. Automorphic Convolution, Godement's Criterion & Trace-Class Operators -/

section ConvolutionAndTraceClass

/-- Right-regular automorphic convolution `(R(f) φ)(x) = ∫_G f(y) φ(x · y) dν(y)`. -/
@[expose] def rightConv {X G : Type*} [MeasurableSpace G] (ν : Measure G) (act : X → G → X)
    (f : G → ℂ) (φ : X → ℂ) (x : X) : ℂ :=
  ∫ y, f y * φ (act x y) ∂ν

/-- Group convolution `(f₁ * f₂)(z) = ∫_G f₁(y) f₂(y⁻¹ z) dν(y)`. -/
@[expose] def groupConv {G : Type*} [Group G] [MeasurableSpace G] (ν : Measure G)
    (f₁ f₂ : G → ℂ) (z : G) : ℂ :=
  ∫ y, f₁ y * f₂ (y⁻¹ * z) ∂ν

/-- Additivity of `rightConv` in the automorphic function `φ`. -/
theorem rightConv_add {X G : Type*} [MeasurableSpace G] (ν : Measure G) (act : X → G → X)
    {f : G → ℂ} {φ ψ : X → ℂ} {x : X}
    (hφ : Integrable (fun y ↦ f y * φ (act x y)) ν)
    (hψ : Integrable (fun y ↦ f y * ψ (act x y)) ν) :
    rightConv ν act f (φ + ψ) x = rightConv ν act f φ x + rightConv ν act f ψ x := by
  unfold rightConv; simp only [Pi.add_apply, mul_add]; exact integral_add hφ hψ

/-- Complex scalar homogeneity of `rightConv` in the automorphic function `φ`. -/
@[simp]
theorem rightConv_smul {X G : Type*} [MeasurableSpace G] (ν : Measure G) (act : X → G → X)
    (f : G → ℂ) (c : ℂ) (φ : X → ℂ) (x : X) :
    rightConv ν act f (c • φ) x = c * rightConv ν act f φ x := by
  unfold rightConv; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact integral_const_mul c _

/-- Young/Minkowski $L^1 * L^2 \to L^2$ extended-norm inequality for right-regular automorphic
convolution on a right measure-preserving space `(X, μ)`. -/
theorem lintegral_eNorm_sq_rightConv_le {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μ : Measure X) (ν : Measure G) [SigmaFinite μ] [SigmaFinite ν]
    (act : X → G → X) (hact : Measurable (Function.uncurry act))
    (hμ_inv : ∀ y : G, MeasurePreserving (fun x ↦ act x y) μ μ)
    {f : G → ℂ} (hf_meas : StronglyMeasurable f)
    {φ : X → ℂ} (hφ_meas : StronglyMeasurable φ) :
    ∫⁻ x, ‖rightConv ν act f φ x‖ₑ ^ 2 ∂μ ≤ (∫⁻ y, ‖f y‖ₑ ∂ν) ^ 2 * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hpt : ∀ x : X, ‖rightConv ν act f φ x‖ₑ ^ 2 ≤
      (∫⁻ y, ‖f y‖ₑ ∂ν) * ∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂ν := fun x ↦ by
    have h1 : ‖rightConv ν act f φ x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ∂ν := by
      unfold rightConv
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ by simp)
    have hact_x : Measurable fun y : G ↦ act x y :=
      hact.comp (measurable_const.prodMk measurable_id)
    have hprod : (fun y : G ↦ ‖f y‖ₑ * ‖φ (act x y)‖ₑ) =
        (fun y : G ↦ ‖f y‖ₑ ^ (1 / 2 : ℝ)) *
          (fun y : G ↦ ‖f y‖ₑ ^ (1 / 2 : ℝ) * ‖φ (act x y)‖ₑ) := funext fun y ↦ by
      simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hhalf hhalf]; norm_num
    have hcs : ∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ∂ν ≤ (∫⁻ y, ‖f y‖ₑ ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
      rw [hprod]
      have hga : AEMeasurable (fun y : G ↦ ‖f y‖ₑ ^ (1 / 2 : ℝ) * ‖φ (act x y)‖ₑ) ν :=
        ((hf_meas.eNorm.pow_const _).mul (hφ_meas.comp_measurable hact_x).eNorm).aemeasurable
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν
        (Real.holderConjugate_iff.2 (by norm_num) : (2 : ℝ).HolderConjugate 2)
        (hf_meas.eNorm.pow_const _).aemeasurable hga).trans_eq ?_
      congr 1
      · congr 1; exact lintegral_congr fun y ↦ by rw [← ENNReal.rpow_mul]; norm_num
      · congr 1; exact lintegral_congr fun y ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
          norm_num
    calc ‖rightConv ν act f φ x‖ₑ ^ 2
        ≤ ((∫⁻ y, ‖f y‖ₑ ∂ν) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr; exact h1.trans hcs
      _ = (∫⁻ y, ‖f y‖ₑ ∂ν) * ∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂ν := by
          rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]; norm_num
  have hjoint : Measurable fun p : X × G ↦ ‖f p.2‖ₑ * ‖φ (act p.1 p.2)‖ₑ ^ 2 :=
    (hf_meas.eNorm.comp measurable_snd).mul ((hφ_meas.comp_measurable hact).eNorm.pow_const 2)
  calc ∫⁻ x, ‖rightConv ν act f φ x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ∂ν) * ∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂ν ∂μ := lintegral_mono hpt
    _ = (∫⁻ y, ‖f y‖ₑ ∂ν) * ∫⁻ x, ∫⁻ y, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂ν ∂μ :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hjoint)
    _ = (∫⁻ y, ‖f y‖ₑ ∂ν) * ∫⁻ y, ∫⁻ x, ‖f y‖ₑ * ‖φ (act x y)‖ₑ ^ 2 ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ = (∫⁻ y, ‖f y‖ₑ ∂ν) * ∫⁻ y, ‖f y‖ₑ * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ ∂ν := by
        congr 1; refine lintegral_congr fun y ↦ ?_
        have hcomp : Measurable fun x : X ↦ ‖φ (act x y)‖ₑ ^ 2 :=
          (hφ_meas.comp_measurable
            (hact.comp (measurable_id.prodMk measurable_const))).eNorm.pow_const 2
        rw [lintegral_const_mul _ hcomp]; congr 1
        exact (hμ_inv y).lintegral_comp (hφ_meas.eNorm.pow_const 2)
    _ = (∫⁻ y, ‖f y‖ₑ ∂ν) ^ 2 * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ := by
        rw [lintegral_mul_const _ hf_meas.eNorm, sq, mul_assoc]

/-- Right-regular convolution by any integrable function `f ∈ L¹(G, ν)` maps `L²(X, μ)` into
`L²(X, μ)`. -/
theorem memLp_rightConv {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μ : Measure X) (ν : Measure G) [SigmaFinite μ] [SigmaFinite ν]
    (act : X → G → X) (hact : Measurable (Function.uncurry act))
    (hμ_inv : ∀ y : G, MeasurePreserving (fun x ↦ act x y) μ μ)
    {f : G → ℂ} (hf_meas : StronglyMeasurable f) (hf : Integrable f ν)
    {φ : X → ℂ} (hφ_meas : StronglyMeasurable φ) (hφ : MemLp φ 2 μ) :
    MemLp (rightConv ν act f φ) 2 μ := by
  have hsm : StronglyMeasurable (rightConv ν act f φ) :=
    StronglyMeasurable.integral_prod_right
      ((hf_meas.comp_measurable measurable_snd).mul (hφ_meas.comp_measurable hact))
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  change eLpNorm (rightConv ν act f φ) 2 μ < ∞
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hsm.aestronglyMeasurable, h2]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hφ_lt : ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ < ∞ := by
    have h := hφ.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hφ_meas.aestronglyMeasurable, h2] at h
    simpa only [ENNReal.rpow_two] using
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
  rw [show (fun x : X ↦ ‖rightConv ν act f φ x‖ₑ ^ (2 : ℝ)) =
    fun x : X ↦ ‖rightConv ν act f φ x‖ₑ ^ 2 from funext fun _ ↦ ENNReal.rpow_two _]
  exact (lintegral_eNorm_sq_rightConv_le μ ν act hact hμ_inv hf_meas hφ_meas).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hf.2) hφ_lt)

/-- Pointwise associativity of right-regular convolution with group convolution. -/
theorem rightConv_groupConv_eq {X G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [SigmaFinite ν] [Measure.IsMulLeftInvariant ν]
    (act : X → G → X) (hact_mul : ∀ x g₁ g₂, act (act x g₁) g₂ = act x (g₁ * g₂))
    {f₁ f₂ : G → ℂ} {φ : X → ℂ} {x : X}
    (hint : Integrable (Function.uncurry fun z y ↦ f₁ y * f₂ (y⁻¹ * z) * φ (act x z))
      (ν.prod ν)) :
    rightConv ν act (groupConv ν f₁ f₂) φ x =
      rightConv ν act f₁ (rightConv ν act f₂ φ) x := by
  unfold rightConv groupConv
  rw [show (∫ z, (∫ y, f₁ y * f₂ (y⁻¹ * z) ∂ν) * φ (act x z) ∂ν) =
      ∫ z, ∫ y, f₁ y * f₂ (y⁻¹ * z) * φ (act x z) ∂ν ∂ν from
    integral_congr_ae (Eventually.of_forall fun _ ↦ (integral_mul_const _ _).symm),
    integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [show (∫ z, f₁ y * f₂ (y⁻¹ * z) * φ (act x z) ∂ν) =
      f₁ y * ∫ z, f₂ (y⁻¹ * z) * φ (act x z) ∂ν by
    simp_rw [mul_assoc]; exact integral_const_mul _ _]
  congr 1; rw [← MeasureTheory.integral_mul_left_eq_self (fun z ↦ f₂ (y⁻¹ * z) * φ (act x z)) y]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [inv_mul_cancel_left, hact_mul])

/-- Operator-level convolution homomorphism on a closed cuspidal subspace `H_cusp`. -/
theorem cuspidalOp_groupConv_eq_comp {X G : Type*} [Group G] [MeasurableSpace X]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure X} (ν : Measure G) [SigmaFinite ν]
    [Measure.IsMulLeftInvariant ν] (act : X → G → X)
    (hact_mul : ∀ x g₁ g₂, act (act x g₁) g₂ = act x (g₁ * g₂))
    (hact_qmp : ∀ x : X, QuasiMeasurePreserving (fun y ↦ act x y) ν μ)
    {H_cusp : Submodule ℂ (Lp ℂ 2 μ)} {f₁ f₂ : G → ℂ}
    {R₁ R₂ R₁₂ : H_cusp →L[ℂ] H_cusp}
    (hR₁ : ∀ φ : H_cusp, ((R₁ φ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] rightConv ν act f₁ (φ : X → ℂ))
    (hR₂ : ∀ φ : H_cusp, ((R₂ φ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] rightConv ν act f₂ (φ : X → ℂ))
    (hR₁₂ : ∀ φ : H_cusp,
      ((R₁₂ φ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] rightConv ν act (groupConv ν f₁ f₂) (φ : X → ℂ))
    (hint : ∀ (φ : H_cusp), ∀ᵐ x ∂μ,
      Integrable (Function.uncurry fun z y ↦ f₁ y * f₂ (y⁻¹ * z) * (φ : X → ℂ) (act x z))
        (ν.prod ν)) :
    R₁₂ = R₁ ∘L R₂ := by
  ext1 φ; apply Subtype.ext; apply Lp.ext
  filter_upwards [hR₁₂ φ, hR₁ (R₂ φ), hint φ] with x hx12 hx1 hxint
  rw [hx12, ContinuousLinearMap.comp_apply, hx1, rightConv_groupConv_eq ν act hact_mul hxint]
  refine integral_congr_ae (((hact_qmp x).ae_eq_comp (hR₂ φ)).mono fun y hy ↦ ?_)
  dsimp only [Function.comp_apply] at hy ⊢; rw [hy]

private lemma lintegral_finset_sum_ae {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Godement's Hilbert--Schmidt Criterion** (Harish-Chandra, LNM 62, Ch. I, Sec. 2, Lemma 2). -/
theorem hilbertSchmidtEnergy_le_of_pointwise_L2_weight {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V : Submodule ℂ (Lp ℂ 2 μ)}
    (T : V →L[ℂ] Lp ℂ 2 μ) (T_pt : V →ₗ[ℂ] (X → ℂ))
    (hae : ∀ v : V, (T v : X → ℂ) =ᵐ[μ] T_pt v)
    {w : X → ℝ} (hw_nonneg : ∀ x : X, 0 ≤ w x)
    (hpt : ∀ (v : V) (x : X), ‖T_pt v x‖ ≤ w x * ‖v‖)
    {ι : Type*} (b : HilbertBasis ι ℂ V) :
    T.hilbertSchmidtEnergy b ≤ ∫⁻ x, ‖w x‖ₑ ^ 2 ∂μ := by
  classical
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hfin_pt : ∀ x : X, ∑ i ∈ s, ‖T_pt (b i) x‖ ^ 2 ≤ (w x) ^ 2 := fun x ↦ by
    let v : V := ∑ i ∈ s, conj (T_pt (b i) x) • b i
    have hTv : T_pt v x = ∑ i ∈ s, ((‖T_pt (b i) x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [v]; rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Complex.conj_mul', Complex.ofReal_pow]
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ i ∈ s, ‖T_pt (b i) x‖ ^ 2 := by
      have hinner : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [hinner]; dsimp only [v]
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · change (⟪conj (T_pt (b i) x) • (b i : Lp ℂ 2 μ),
          conj (T_pt (b i) x) • (b i : Lp ℂ 2 μ)⟫_ℂ).re = ‖T_pt (b i) x‖ ^ 2
        rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
        have hbi : ‖(b i : Lp ℂ 2 μ)‖ = 1 := b.orthonormal.1 i
        rw [hbi]; simp [Complex.mul_conj', sq]
      · intro j _ hji
        change ⟪conj (T_pt (b i) x) • (b i : Lp ℂ 2 μ),
          conj (T_pt (b j) x) • (b j : Lp ℂ 2 μ)⟫_ℂ = 0
        rw [inner_smul_left, inner_smul_right]
        have horth : ⟪(b i : Lp ℂ 2 μ), (b j : Lp ℂ 2 μ)⟫_ℂ = 0 := b.orthonormal.2 hji.symm
        rw [horth, mul_zero, mul_zero]
      · intro hni; exact absurd hi hni
    let S : ℝ := ∑ i ∈ s, ‖T_pt (b i) x‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbound : S ≤ w x * ‖v‖ := by
      have hnorm : ‖T_pt v x‖ = S := by
        rw [hTv, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hS]
      rw [← hnorm]; exact hpt v x
    have hsq : S ^ 2 ≤ (w x) ^ 2 * S := by
      calc S ^ 2 ≤ (w x * ‖v‖) ^ 2 := pow_le_pow_left₀ hS hbound 2
        _ = (w x) ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
        _ = (w x) ^ 2 * S := by rw [hv_norm_sq]
    nlinarith
  have hfin_enorm : ∀ x : X, ∑ i ∈ s, ‖T_pt (b i) x‖ₑ ^ 2 ≤ ‖w x‖ₑ ^ 2 := fun x ↦ by
    have h1 : ∑ i ∈ s, ‖T_pt (b i) x‖ₑ ^ 2 = ENNReal.ofReal (∑ i ∈ s, ‖T_pt (b i) x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h1, Real.eNorm_eq_ofReal (hw_nonneg x), ← ENNReal.ofReal_pow (hw_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (hfin_pt x)
  have hterm : ∀ i : ι, ‖T (b i)‖ₑ ^ 2 = ∫⁻ x, ‖T_pt (b i) x‖ₑ ^ 2 ∂μ := fun i ↦ by
    have hnorm : ‖T (b i)‖ₑ = eLpNorm (T (b i) : X → ℂ) 2 μ := by
      rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [hnorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr_ae ((hae (b i)).mono fun x hx ↦ by dsimp only; rw [hx, ENNReal.rpow_two])
  calc ∑ i ∈ s, ‖T (b i)‖ₑ ^ 2
      = ∑ i ∈ s, ∫⁻ x, ‖T_pt (b i) x‖ₑ ^ 2 ∂μ := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∫⁻ x, ∑ i ∈ s, ‖T_pt (b i) x‖ₑ ^ 2 ∂μ := (lintegral_finset_sum_ae μ s _ fun i _ ↦
        ((Lp.aestronglyMeasurable (T (b i))).congr (hae (b i))).eNorm.pow_const 2).symm
    _ ≤ ∫⁻ x, ‖w x‖ₑ ^ 2 ∂μ := lintegral_mono hfin_enorm

/-- Pointwise $L^2$-weight domination implies Hilbert--Schmidt membership. -/
theorem mem_hilbertSchmidt_of_pointwise_L2_weight {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace V]
    (T : V →L[ℂ] Lp ℂ 2 μ) (T_pt : V →ₗ[ℂ] (X → ℂ))
    (hae : ∀ v : V, (T v : X → ℂ) =ᵐ[μ] T_pt v)
    {w : X → ℝ} (hw_nonneg : ∀ x : X, 0 ≤ w x) (hw_L2 : MemLp w 2 μ)
    (hpt : ∀ (v : V) (x : X), ‖T_pt v x‖ ≤ w x * ‖v‖) :
    T ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge V
      (Lp ℂ 2 μ)).finiteSubmodule := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ V
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T b]
  have hw_lt : ∫⁻ x, ‖w x‖ₑ ^ 2 ∂μ < ∞ := by
    have h := hw_L2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hw_L2.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
    simpa only [ENNReal.rpow_two] using
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
  exact ((hilbertSchmidtEnergy_le_of_pointwise_L2_weight T T_pt hae hw_nonneg hpt b).trans_lt
    hw_lt).ne

/-- **Schatten Product Bound** ($\mathcal{S}_2 \circ \mathcal{S}_2 \subseteq \mathcal{S}_1$). -/
theorem nuclearENorm_comp_le_two_mul_hilbertSchmidt {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : F →L[ℂ] H) (T : E →L[ℂ] F) :
    (S ∘L T).nuclearENorm ≤
      2 * (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge S *
        (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge T := by
  obtain ⟨_, bF, -⟩ := exists_hilbertBasis ℂ F
  obtain ⟨_, bE, -⟩ := exists_hilbertBasis ℂ E
  rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt S bF,
    TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt T bE,
    ← S.tsum_singularValue_sq_eq_hilbertSchmidtEnergy bF,
    ← T.tsum_singularValue_sq_eq_hilbertSchmidtEnergy bE,
    ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun k ↦ (Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.le_mul_of_pos_left k two_pos))).trans ?_
  have hsplit : ∑ n ∈ Finset.range (2 * k), ((S ∘L T).singularValue n : ℝ≥0∞) =
      ∑ j ∈ Finset.range k, (((S ∘L T).singularValue (2 * j) : ℝ≥0∞) +
        ((S ∘L T).singularValue (2 * j + 1) : ℝ≥0∞)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        add_assoc]
  have hterm : ∀ j ∈ Finset.range k,
      ((S ∘L T).singularValue (2 * j) : ℝ≥0∞) + ((S ∘L T).singularValue (2 * j + 1) : ℝ≥0∞) ≤
      2 * ((S.singularValue j : ℝ≥0∞) * (T.singularValue j : ℝ≥0∞)) := fun j _ ↦ by
    have he : ((S ∘L T).singularValue (2 * j) : ℝ≥0∞) ≤
        (S.singularValue j : ℝ≥0∞) * (T.singularValue j : ℝ≥0∞) := by
      exact_mod_cast (by simpa [two_mul] using
        ContinuousLinearMap.singularValue_comp_add_le_mul S T j j)
    have ho := (ENNReal.coe_le_coe.mpr ((S ∘L T).antitone_singularValue (Nat.le_succ _))).trans he
    simpa [two_mul] using add_le_add he ho
  have hof : ∀ (a : ℕ → ℝ≥0), ENNReal.ofReal (Real.sqrt (∑ j ∈ Finset.range k, (a j : ℝ) ^ 2)) =
      (∑ j ∈ Finset.range k, (a j : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := fun a ↦ by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
    congr 1; rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
  have hL : ENNReal.ofReal (∑ j ∈ Finset.range k,
      (S.singularValue j : ℝ) * (T.singularValue j : ℝ)) =
      ∑ j ∈ Finset.range k, (S.singularValue j : ℝ≥0∞) * (T.singularValue j : ℝ≥0∞) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_coe_nnreal]
  have hcs_enn : ∑ j ∈ Finset.range k, (S.singularValue j : ℝ≥0∞) * (T.singularValue j : ℝ≥0∞) ≤
      (∑ j ∈ Finset.range k, (S.singularValue j : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) *
        (∑ j ∈ Finset.range k, (T.singularValue j : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← hL, ← hof S.singularValue, ← hof T.singularValue,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range k) _ _)
  have hsum_le : ∀ (a : ℕ → ℝ≥0), ∑ j ∈ Finset.range k, (a j : ℝ≥0∞) ^ 2 ≤
      ∑' m, (a m : ℝ≥0∞) ^ 2 := fun a ↦ by
    rw [tsum_eq_iSup_sum]
    exact le_iSup (fun s : Finset ℕ ↦ ∑ j ∈ s, (a j : ℝ≥0∞) ^ 2) (Finset.range k)
  rw [hsplit]
  calc ∑ j ∈ Finset.range k, (((S ∘L T).singularValue (2 * j) : ℝ≥0∞) +
        ((S ∘L T).singularValue (2 * j + 1) : ℝ≥0∞))
      ≤ 2 * ∑ j ∈ Finset.range k, (S.singularValue j : ℝ≥0∞) * (T.singularValue j : ℝ≥0∞) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ 2 * (∑' m, (S.singularValue m : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) *
          (∑' m, (T.singularValue m : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc]; gcongr; exact hcs_enn.trans (by gcongr <;> exact hsum_le _)

/-- Composition of two Hilbert--Schmidt operators is trace class. -/
theorem mem_traceClass_comp_of_mem_hilbertSchmidt {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : F →L[ℂ] H} {T : E →L[ℂ] F}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge F H).finiteSubmodule)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge E F).finiteSubmodule) :
    S ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E H).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule] at hS hT ⊢
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hS hT
  exact (nuclearENorm_comp_le_two_mul_hilbertSchmidt S T).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hS) hT)

/-- **Hilbert--Schmidt Property of Cuspidal Convolution** (Harish-Chandra, LNM 62, Ch. I, Sec. 4).
Smooth cuspidal convolution `R_g` on `H_cusp` with a Harish-Chandra derivative tower on a Siegel
domain covering `X` is Hilbert--Schmidt whenever `siegelDecayWeight N ∘ rootHeight ∈ L²(X, μ)`. -/
theorem cuspidalConvolution_hilbertSchmidt {Δ X G : Type*} [Fintype Δ] [Nonempty Δ]
    [MeasurableSpace X] [MeasurableSpace G] {μ : Measure X} (ν : Measure G)
    (act : X → G → X) (hact_qmp : ∀ x : X, QuasiMeasurePreserving (fun y ↦ act x y) ν μ)
    {Q : Δ → Type*} [∀ β, MeasurableSpace (Q β)]
    (μQ : ∀ β, Measure (Q β)) [∀ β, IsProbabilityMeasure (μQ β)]
    (unipAct : ∀ β, Q β → X → X) (rootHeight : X → Δ → ℝ) {t : ℝ} (ht : 0 < t)
    (hcover : ∀ x : X, x ∈ siegelDomain t rootHeight)
    {r : Δ → ℝ} (hr : ∀ β : Δ, 0 ≤ r β)
    {H_cusp : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace H_cusp]
    (g : G → ℂ) (R_g : H_cusp →L[ℂ] H_cusp)
    (hR_pt : ∀ φ : H_cusp, ((R_g φ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] rightConv ν act g (φ : X → ℂ))
    (hlin_int : ∀ (φ : H_cusp) (x : X), Integrable (fun y ↦ g y * (φ : X → ℂ) (act x y)) ν)
    (D : H_cusp → ℕ → X → ℂ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hD0 : ∀ φ : H_cusp, D φ 0 = rightConv ν act g (φ : X → ℂ))
    (hint : ∀ φ m β (x : X), Integrable (fun u ↦ D φ m (unipAct β u x)) (μQ β))
    (hcusp : ∀ φ m β (x : X), unipotentConstantTerm μQ unipAct β (D φ m) x = 0)
    (hgrow : ∀ φ m (x : X), ‖D φ m x‖ ≤ (C m * ‖φ‖) * siegelGrowthWeight r (rootHeight x))
    (hdiff : ∀ φ m β (x : X) (u : Q β) (B : ℝ), 0 ≤ B →
      (∀ z : X, rootHeight z = rootHeight x → ‖D φ (m + 1) z‖ ≤ B) →
      ‖D φ m (unipAct β u x) - D φ m x‖ ≤ (rootHeight x β)⁻¹ * B)
    {N : ℕ} (hdec_L2 : MemLp (fun x : X ↦ siegelDecayWeight N (rootHeight x)) 2 μ) :
    R_g ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H_cusp
      H_cusp).finiteSubmodule := by
  let R : ℝ := ∑ β : Δ, r β
  let k : ℕ := Nat.ceil R + N * Fintype.card Δ
  let B₀ : ℝ := C k * t ^ (-((Nat.ceil R : ℝ) - R))
  have hB₀ : 0 ≤ B₀ := mul_nonneg (hC k) (Real.rpow_nonneg ht.le _)
  let T_pt : H_cusp →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun φ ↦ rightConv ν act g (φ : X → ℂ)
      map_add' := fun φ ψ ↦ funext fun x ↦ by
        have hcongr : rightConv ν act g ((φ + ψ : H_cusp) : X → ℂ) x =
            rightConv ν act g ((φ : X → ℂ) + (ψ : X → ℂ)) x := by
          unfold rightConv
          refine integral_congr_ae
            (((hact_qmp x).ae_eq_comp (Lp.coeFn_add (φ : Lp ℂ 2 μ) (ψ : Lp ℂ 2 μ))).mono
              fun y hy ↦ by
                simp only [Function.comp_apply, Submodule.coe_add, Pi.add_apply] at hy ⊢; rw [hy])
        rw [hcongr]; exact rightConv_add ν act (hlin_int φ x) (hlin_int ψ x)
      map_smul' := fun c φ ↦ funext fun x ↦ by
        have hcongr : rightConv ν act g ((c • φ : H_cusp) : X → ℂ) x =
            rightConv ν act g (c • (φ : X → ℂ)) x := by
          unfold rightConv
          refine integral_congr_ae
            (((hact_qmp x).ae_eq_comp (Lp.coeFn_smul c (φ : Lp ℂ 2 μ))).mono
              fun y hy ↦ by
                simp only [Function.comp_apply, Submodule.coe_smul_of_tower,
                  Pi.smul_apply] at hy ⊢
                rw [hy])
        rw [hcongr, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact rightConv_smul ν act g c (φ : X → ℂ) x }
  let w : X → ℝ := fun x ↦ B₀ * siegelDecayWeight N (rootHeight x)
  have hw_nonneg : ∀ x : X, 0 ≤ w x := fun x ↦
    mul_nonneg hB₀ (siegelDecayWeight_pos N (rootHeight_pos_of_mem_siegelDomain ht (hcover x))).le
  have hpt : ∀ (φ : H_cusp) (x : X), ‖T_pt φ x‖ ≤ w x * ‖φ‖ := fun φ x ↦ by
    obtain ⟨_, hdec⟩ := cuspForm_rapidDecay_siegelSet μQ unipAct rootHeight ht (D φ)
      (fun m ↦ C m * ‖φ‖) (fun m ↦ mul_nonneg (hC m) (norm_nonneg φ))
      (fun m β z _ ↦ hint φ m β z) (fun m β z _ ↦ hcusp φ m β z)
      (fun m z _ ↦ hgrow φ m z) (fun m β z u B _ hB hz ↦ hdiff φ m β z u B hB hz) hr N
    have h1 := hdec x (hcover x); rw [hD0 φ] at h1
    change ‖rightConv ν act g (φ : X → ℂ) x‖ ≤ B₀ * siegelDecayWeight N (rootHeight x) * ‖φ‖
    linarith [show C k * ‖φ‖ * t ^ (-((Nat.ceil R : ℝ) - R)) * siegelDecayWeight N (rootHeight x) =
      B₀ * siegelDecayWeight N (rootHeight x) * ‖φ‖ by dsimp only [B₀]; ring]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H_cusp
  have hHS_sub := mem_hilbertSchmidt_of_pointwise_L2_weight (H_cusp.subtypeL.comp R_g) T_pt
    hR_pt hw_nonneg (hdec_L2.const_mul B₀) hpt
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b] at hHS_sub ⊢
  rwa [show (H_cusp.subtypeL.comp R_g).hilbertSchmidtEnergy b = R_g.hilbertSchmidtEnergy b by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def]
    rfl] at hHS_sub

/-- **Trace-Class & Compactness Theorem for Cuspidal Convolution** (Harish-Chandra, LNM 62, Ch. I,
Sec. 4; Borel 1969; Mœglin--Waldspurger, Ch. I.2.18).

For any cuspidal convolution operator `R_f = ∑ j : J, R_g j ∘L R_h j` whose Dixmier--Malliavin
factors produce Harish-Chandra cuspidal derivative towers on a Siegel domain covering `X` with
`siegelDecayWeight N ∘ rootHeight ∈ L²(X, μ)`, `R_f` is trace class, has summable singular values,
finite nuclear norm, is Hilbert--Schmidt, and is compact on `H_cusp`. -/
theorem cuspidalConvolution_traceClass {Δ X G J : Type*} [Fintype Δ] [Nonempty Δ] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace G] {μ : Measure X} (ν : Measure G)
    (act : X → G → X) (hact_qmp : ∀ x : X, QuasiMeasurePreserving (fun y ↦ act x y) ν μ)
    {Q : Δ → Type*} [∀ β, MeasurableSpace (Q β)]
    (μQ : ∀ β, Measure (Q β)) [∀ β, IsProbabilityMeasure (μQ β)]
    (unipAct : ∀ β, Q β → X → X) (rootHeight : X → Δ → ℝ) {t : ℝ} (ht : 0 < t)
    (hcover : ∀ x : X, x ∈ siegelDomain t rootHeight)
    {r : Δ → ℝ} (hr : ∀ β : Δ, 0 ≤ r β)
    {H_cusp : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace H_cusp]
    (g h : J → G → ℂ) (R_g R_h : J → H_cusp →L[ℂ] H_cusp) (R_f : H_cusp →L[ℂ] H_cusp)
    (hfactor : R_f = ∑ j : J, R_g j ∘L R_h j)
    (hRg_pt : ∀ j (φ : H_cusp),
      ((R_g j φ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] rightConv ν act (g j) (φ : X → ℂ))
    (hRh_pt : ∀ j (φ : H_cusp),
      ((R_h j φ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] rightConv ν act (h j) (φ : X → ℂ))
    (hlin_g : ∀ j (φ : H_cusp) (x : X), Integrable (fun y ↦ g j y * (φ : X → ℂ) (act x y)) ν)
    (hlin_h : ∀ j (φ : H_cusp) (x : X), Integrable (fun y ↦ h j y * (φ : X → ℂ) (act x y)) ν)
    (Dg Dh : J → H_cusp → ℕ → X → ℂ) (Cg Ch : J → ℕ → ℝ)
    (hCg : ∀ j m, 0 ≤ Cg j m) (hCh : ∀ j m, 0 ≤ Ch j m)
    (hDg0 : ∀ j (φ : H_cusp), Dg j φ 0 = rightConv ν act (g j) (φ : X → ℂ))
    (hDh0 : ∀ j (φ : H_cusp), Dh j φ 0 = rightConv ν act (h j) (φ : X → ℂ))
    (hint_g : ∀ j φ m β (x : X), Integrable (fun u ↦ Dg j φ m (unipAct β u x)) (μQ β))
    (hint_h : ∀ j φ m β (x : X), Integrable (fun u ↦ Dh j φ m (unipAct β u x)) (μQ β))
    (hcusp_g : ∀ j φ m β (x : X), unipotentConstantTerm μQ unipAct β (Dg j φ m) x = 0)
    (hcusp_h : ∀ j φ m β (x : X), unipotentConstantTerm μQ unipAct β (Dh j φ m) x = 0)
    (hgrow_g : ∀ j φ m (x : X),
      ‖Dg j φ m x‖ ≤ (Cg j m * ‖φ‖) * siegelGrowthWeight r (rootHeight x))
    (hgrow_h : ∀ j φ m (x : X),
      ‖Dh j φ m x‖ ≤ (Ch j m * ‖φ‖) * siegelGrowthWeight r (rootHeight x))
    (hdiff_g : ∀ j φ m β (x : X) (u : Q β) (B : ℝ), 0 ≤ B →
      (∀ z : X, rootHeight z = rootHeight x → ‖Dg j φ (m + 1) z‖ ≤ B) →
      ‖Dg j φ m (unipAct β u x) - Dg j φ m x‖ ≤ (rootHeight x β)⁻¹ * B)
    (hdiff_h : ∀ j φ m β (x : X) (u : Q β) (B : ℝ), 0 ≤ B →
      (∀ z : X, rootHeight z = rootHeight x → ‖Dh j φ (m + 1) z‖ ≤ B) →
      ‖Dh j φ m (unipAct β u x) - Dh j φ m x‖ ≤ (rootHeight x β)⁻¹ * B)
    {N : ℕ} (hdec_L2 : MemLp (fun x : X ↦ siegelDecayWeight N (rootHeight x)) 2 μ) :
    R_f ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_cusp
        H_cusp).finiteSubmodule ∧
      Summable R_f.singularValue ∧
      R_f.nuclearENorm < ∞ ∧
      R_f ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H_cusp
        H_cusp).finiteSubmodule ∧
      IsCompactOperator R_f := by
  have htc : R_f ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_cusp
      H_cusp).finiteSubmodule := by
    rw [hfactor]
    refine Submodule.sum_mem _ fun j _ ↦ mem_traceClass_comp_of_mem_hilbertSchmidt
      (cuspidalConvolution_hilbertSchmidt ν act hact_qmp μQ unipAct rootHeight ht hcover hr
        (g j) (R_g j) (hRg_pt j) (hlin_g j) (Dg j) (Cg j) (hCg j) (hDg0 j)
        (hint_g j) (hcusp_g j) (hgrow_g j) (hdiff_g j) hdec_L2)
      (cuspidalConvolution_hilbertSchmidt ν act hact_qmp μQ unipAct rootHeight ht hcover hr
        (h j) (R_h j) (hRh_pt j) (hlin_h j) (Dh j) (Ch j) (hCh j) (hDh0 j)
        (hint_h j) (hcusp_h j) (hgrow_h j) (hdiff_h j) hdec_L2)
  have hne_top : R_f.nuclearENorm < ∞ := by
    have hlt := (TauCeti.OperatorGauge.mem_finiteSubmodule).mp htc
    rwa [TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hlt
  have hHS : R_f ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H_cusp
      H_cusp).finiteSubmodule := by
    rw [← TauCeti.OperatorIdealFamily.schatten_two]
    have h1 := TauCeti.OperatorIdealFamily.finiteSubmodule_schatten_le_of_le (𝕜 := ℂ) H_cusp H_cusp
      (p := 1) (q := 2) le_rfl (by norm_num) (by norm_num)
    rw [TauCeti.OperatorIdealFamily.schatten_one] at h1; exact h1 htc
  exact ⟨htc, (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff R_f).mp htc,
    hne_top, hHS, ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hne_top.ne⟩

end ConvolutionAndTraceClass

/-! ### 4. Concrete Evaluations and Drop-One Sharpness Counterexamples -/

section ConcreteEvaluationsAndSharpness

/-- Coordinate shift by `u ∈ I` along the `α`-th unipotent coordinate. -/
@[expose] def rankTwoUnipShift (α : Fin 2) (u : I)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (Function.update x.1 α (x.1 α + (u : ℝ)), x.2)

/-- Concrete rank-2 complex cusp form `φ(u, a) = exp(2πi(u₀ + u₁)) * exp(-(a₀ + a₁))`. -/
@[expose] def rankTwoComplexCuspForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.1 0 + x.1 1 : ℝ) : ℂ)) *
    (Real.exp (-(x.2 0 + x.2 1)) : ℂ)

private lemma norm_exp_two_pi_I_real (z : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ = 1 := by
  have hre : (2 * Real.pi * Complex.I * (z : ℂ)).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integral_unitInterval_exp_two_pi_I (c : ℝ) :
    ∫ u : I, Complex.exp (2 * Real.pi * Complex.I * ((c + (u : ℝ) : ℝ) : ℂ)) = 0 := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let F : ℝ → ℂ := fun s ↦
    (2 * Real.pi * Complex.I)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((c + s : ℝ) : ℂ))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Complex.exp (2 * Real.pi * Complex.I * ((c + s : ℝ) : ℂ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((c + t : ℝ) : ℂ)) 1 s := by
      simpa using ((hasDerivAt_id s).const_add c).ofReal_comp
    convert ((h1.const_mul (2 * Real.pi * Complex.I)).cexp).const_mul
      (2 * Real.pi * Complex.I)⁻¹ using 1
    field_simp [hpi]
  have hsub : (∫ u : I, Complex.exp (2 * Real.pi * Complex.I * ((c + (u : ℝ) : ℝ) : ℂ))) =
      ∫ s in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((c + s : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo,
      ← MeasureTheory.integral_subtype (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
  rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  dsimp only [F]
  rw [show 2 * Real.pi * Complex.I * ((c + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ((c + 0 : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, sub_self]

/-- **Concrete Rank-2 Rapid-Decay Evaluation**: `rankTwoComplexCuspForm` satisfies every hypothesis
of `cuspForm_rapidDecay_siegelSet` on `siegelDomain 1 Prod.snd`, evaluates to norm `exp(-2)` at
`(0, ![1, 1])`, has vanishing constant terms along both roots, and decays super-polynomially. -/
theorem rankTwoComplexCuspForm_rapidDecay :
    ‖rankTwoComplexCuspForm (0, ![1, 1])‖ = Real.exp (-2) ∧
    (∀ α : Fin 2, ∀ x, unipotentConstantTerm (fun _ : Fin 2 ↦ (volume : Measure I))
      rankTwoUnipShift α rankTwoComplexCuspForm x = 0) ∧
    (∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ siegelDomain 1 (Prod.snd :
        (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ),
      ‖rankTwoComplexCuspForm x‖ ≤ B * siegelDecayWeight N x.2) := by
  let D : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℂ := fun m x ↦
    (((2 * Real.pi * (x.2 0 * x.2 1)) ^ m : ℝ) : ℂ) * rankTwoComplexCuspForm x
  let C : ℕ → ℝ := fun m ↦ (2 * Real.pi) ^ m * ((m.factorial : ℝ) ^ 2)
  have hnorm_phi : ∀ x, ‖rankTwoComplexCuspForm x‖ = Real.exp (-(x.2 0 + x.2 1)) := fun x ↦ by
    unfold rankTwoComplexCuspForm
    rw [norm_mul, norm_exp_two_pi_I_real, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcusp_D : ∀ m (α : Fin 2) x,
      unipotentConstantTerm (fun _ : Fin 2 ↦ (volume : Measure I))
        rankTwoUnipShift α (D m) x = 0 := fun m α x ↦ by
    unfold unipotentConstantTerm; dsimp only [D, rankTwoComplexCuspForm, rankTwoUnipShift]
    have hpull : (fun u : I ↦ (((2 * Real.pi * (x.2 0 * x.2 1)) ^ m : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (((Function.update x.1 α (x.1 α + u) 0 +
          Function.update x.1 α (x.1 α + u) 1 : ℝ) : ℂ))) * (Real.exp (-(x.2 0 + x.2 1)) : ℂ))) =
        fun u : I ↦ ((((2 * Real.pi * (x.2 0 * x.2 1)) ^ m : ℝ) : ℂ) *
            (Real.exp (-(x.2 0 + x.2 1)) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((x.1 0 + x.1 1) + (u : ℝ) : ℝ) : ℂ)) :=
      funext fun u ↦ by
        have hsum : Function.update x.1 α (x.1 α + (u : ℝ)) 0 +
            Function.update x.1 α (x.1 α + (u : ℝ)) 1 = (x.1 0 + x.1 1) + (u : ℝ) := by
          fin_cases α <;> simp [add_assoc, add_comm, add_left_comm]
        rw [hsum]; ring
    rw [hpull, integral_const_mul, integral_unitInterval_exp_two_pi_I, mul_zero]
  have hD0 : D 0 = rankTwoComplexCuspForm := funext fun x ↦ by simp [D]
  refine ⟨by rw [hnorm_phi]; norm_num, fun α x ↦ by simpa [hD0] using hcusp_D 0 α x, fun N ↦ ?_⟩
  have hgrow : ∀ m x, x ∈ siegelDomain 1 Prod.snd →
      ‖D m x‖ ≤ C m * siegelGrowthWeight (0 : Fin 2 → ℝ) x.2 := fun m x hx ↦ by
    have ha0 : 0 ≤ x.2 0 := zero_le_one.trans (hx 0)
    have ha1 : 0 ≤ x.2 1 := zero_le_one.trans (hx 1)
    have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h0 := (div_le_iff₀ hfpos).mp (Real.pow_div_factorial_le_exp (x.2 0) ha0 m)
    have h1 := (div_le_iff₀ hfpos).mp (Real.pow_div_factorial_le_exp (x.2 1) ha1 m)
    rw [show siegelGrowthWeight (0 : Fin 2 → ℝ) x.2 = 1 by simp [siegelGrowthWeight], mul_one]
    dsimp only [D, C]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_phi, mul_pow,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_pow, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), Real.exp_add]
    calc x.2 0 ^ m * x.2 1 ^ m
        ≤ (Real.exp (x.2 0) * m.factorial) * (Real.exp (x.2 1) * m.factorial) :=
          mul_le_mul h0 h1 (pow_nonneg ha1 m) (by positivity)
      _ = (m.factorial : ℝ) ^ 2 * (Real.exp (x.2 0) * Real.exp (x.2 1)) := by ring
  have hdiff : ∀ m (β : Fin 2) x u B, x ∈ siegelDomain 1 Prod.snd → 0 ≤ B →
      (∀ z, z.2 = x.2 → ‖D (m + 1) z‖ ≤ B) →
      ‖D m (rankTwoUnipShift β u x) - D m x‖ ≤ (x.2 β)⁻¹ * B := fun m β x u B hx _ hz ↦ by
    let Φ : ℝ → ℂ := fun s ↦ (((2 * Real.pi * (x.2 0 * x.2 1)) ^ m : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (((x.1 0 + x.1 1) + s * u : ℝ) : ℂ)) *
        (Real.exp (-(x.2 0 + x.2 1)) : ℂ))
    have hΦ0 : Φ 0 = D m x := by dsimp only [Φ, D, rankTwoComplexCuspForm]; simp
    have hΦ1 : Φ 1 = D m (rankTwoUnipShift β u x) := by
      dsimp only [Φ, D, rankTwoComplexCuspForm, rankTwoUnipShift]
      rw [show Function.update x.1 β (x.1 β + u) 0 + Function.update x.1 β (x.1 β + u) 1 =
        (x.1 0 + x.1 1) + 1 * u by fin_cases β <;> simp [add_assoc, add_comm, add_left_comm]]
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt Φ ((2 * Real.pi * Complex.I * ((u : ℝ) : ℂ)) * Φ s) (Set.Icc 0 1) s :=
      fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (((x.1 0 + x.1 1) + t * u : ℝ) : ℂ)) ((u : ℝ) : ℂ) s :=
          (by simpa using ((hasDerivAt_id s).mul_const (u : ℝ)).const_add (x.1 0 + x.1 1) :
            HasDerivAt (fun t : ℝ ↦ (x.1 0 + x.1 1) + t * u) (u : ℝ) s).ofReal_comp
        have hlin : HasDerivAt (fun t : ℝ ↦
            2 * Real.pi * Complex.I * (((x.1 0 + x.1 1) + t * u : ℝ) : ℂ))
            (2 * Real.pi * Complex.I * ((u : ℝ) : ℂ)) s := by
          simpa [mul_assoc] using h1.const_mul (2 * Real.pi * Complex.I)
        convert ((hlin.cexp.mul_const (Real.exp (-(x.2 0 + x.2 1)) : ℂ)).const_mul
          (((2 * Real.pi * (x.2 0 * x.2 1)) ^ m : ℝ) : ℂ)).hasDerivWithinAt
            (s := Set.Icc 0 1) using 1
        dsimp only [Φ]; ring
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(2 * Real.pi * Complex.I * ((u : ℝ) : ℂ)) * Φ s‖ ≤ (x.2 β)⁻¹ * B := fun s _ ↦ by
      have hxa : 0 < x.2 β := zero_lt_one.trans_le (hx β)
      have ha01 : x.2 β ≤ x.2 0 * x.2 1 := by
        fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> nlinarith [hx 0, hx 1]
      have h0' : 0 ≤ x.2 0 := zero_le_one.trans (hx 0)
      have h1' : 0 ≤ x.2 1 := zero_le_one.trans (hx 1)
      have hnorm_Φ : ‖Φ s‖ = (2 * Real.pi * (x.2 0 * x.2 1)) ^ m * Real.exp (-(x.2 0 + x.2 1)) := by
        dsimp only [Φ]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_exp_two_pi_I_real, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnorm_Dm1 : ‖D (m + 1) x‖ = (2 * Real.pi * (x.2 0 * x.2 1)) * ‖Φ s‖ := by
        dsimp only [D]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_phi, hnorm_Φ,
          pow_succ']; ring
      have hnorm_c : ‖2 * Real.pi * Complex.I * ((u : ℝ) : ℂ)‖ ≤ 2 * Real.pi := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg u.2.1]; nlinarith [Real.pi_pos, u.2.2]
      calc ‖(2 * Real.pi * Complex.I * ((u : ℝ) : ℂ)) * Φ s‖
          ≤ (2 * Real.pi) * ‖Φ s‖ := by rw [norm_mul]; gcongr
        _ = (x.2 β)⁻¹ * ((2 * Real.pi * x.2 β) * ‖Φ s‖) := by field_simp [hxa.ne']
        _ ≤ (x.2 β)⁻¹ * ‖D (m + 1) x‖ := by rw [hnorm_Dm1]; gcongr
        _ ≤ (x.2 β)⁻¹ * B := mul_le_mul_of_nonneg_left (hz x rfl) (inv_nonneg.mpr hxa.le)
    rw [← hΦ0, ← hΦ1]; exact norm_sub_le_inv_mul_of_hasDerivWithinAt hderiv hbound
  have hint : ∀ m (β : Fin 2) x, x ∈ siegelDomain 1 Prod.snd →
      Integrable (fun u : I ↦ D m (rankTwoUnipShift β u x)) volume := fun m β x _ ↦
    (show Continuous fun u : I ↦ D m (rankTwoUnipShift β u x) by
      dsimp only [D, rankTwoComplexCuspForm, rankTwoUnipShift]
      fin_cases β <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Function.update_self,
        Function.update_of_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] <;>
        fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hB0, hdec⟩ := cuspForm_rapidDecay_siegelSet (fun _ : Fin 2 ↦ (volume : Measure I))
    rankTwoUnipShift Prod.snd zero_lt_one D C (fun m ↦ by dsimp only [C]; positivity)
    hint (fun m β x _ ↦ hcusp_D m β x) hgrow hdiff (fun _ ↦ le_rfl) N
  exact ⟨_, hB0, fun x hx ↦ by simpa [hD0] using hdec x hx⟩

/-- Concrete rank-2 non-cuspidal function `ψ(u, a) = exp(2πi u₀) * exp(-a₀)`. -/
@[expose] def rankTwoNoncuspidalForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.1 0 : ℂ)) * (Real.exp (-x.2 0) : ℂ)

/-- **Drop-One Sharpness Counterexample 1 (Partial Cuspidality Obstruction)**:
`rankTwoNoncuspidalForm` is uniformly bounded and cuspidal along root `0`, yet has nonzero
constant term `exp(-1)` along root `1` and fails rapid decay for every `N ≥ 1`. -/
theorem rankTwoNoncuspidalForm_sharpness :
    (∀ x, unipotentConstantTerm (fun _ : Fin 2 ↦ (volume : Measure I))
      rankTwoUnipShift 0 rankTwoNoncuspidalForm x = 0) ∧
    unipotentConstantTerm (fun _ : Fin 2 ↦ (volume : Measure I))
      rankTwoUnipShift 1 rankTwoNoncuspidalForm (0, ![1, 1]) = (Real.exp (-1) : ℂ) ∧
    (∀ x ∈ siegelDomain 1 (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ),
      ‖rankTwoNoncuspidalForm x‖ ≤ 1) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ B : ℝ, ∃ x ∈ siegelDomain 1
        (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ),
      B * siegelDecayWeight N x.2 < ‖rankTwoNoncuspidalForm x‖) := by
  refine ⟨fun x ↦ ?_, ?_, fun x hx ↦ ?_, fun N hN B ↦ ?_⟩
  · unfold unipotentConstantTerm rankTwoNoncuspidalForm rankTwoUnipShift
    simp only [Function.update_self]
    rw [show (fun u : I ↦ Complex.exp (2 * Real.pi * Complex.I * ((x.1 0 + (u : ℝ) : ℝ) : ℂ)) *
        (Real.exp (-x.2 0) : ℂ)) = fun u : I ↦ (Real.exp (-x.2 0) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x.1 0 + (u : ℝ) : ℝ) : ℂ)) from
        funext fun _ ↦ mul_comm _ _, integral_const_mul, integral_unitInterval_exp_two_pi_I,
        mul_zero]
  · unfold unipotentConstantTerm rankTwoNoncuspidalForm rankTwoUnipShift
    rw [show (fun u : I ↦ Complex.exp (2 * Real.pi * Complex.I *
        (Function.update (0 : Fin 2 → ℝ) 1 ((0 : Fin 2 → ℝ) 1 + (u : ℝ)) 0 : ℂ)) *
        (Real.exp (-(![(1 : ℝ), 1] 0)) : ℂ)) = fun _ ↦ (Real.exp (-1) : ℂ) from
        funext fun _ ↦ by simp, integral_const, probReal_univ, one_smul]
  · unfold rankTwoNoncuspidalForm
    rw [norm_mul, norm_exp_two_pi_I_real, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hx 0])
  · let R : ℝ := max 1 (max B 0 * Real.exp 1 + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRpos : 0 < R := zero_lt_one.trans_le hR1
    refine ⟨(0, ![1, R]), fun β ↦ by fin_cases β <;> simp [hR1], ?_⟩
    rw [show ‖rankTwoNoncuspidalForm (0, ![1, R])‖ = Real.exp (-1) by
        unfold rankTwoNoncuspidalForm; simp [Complex.norm_exp],
      show siegelDecayWeight N ![1, R] = (R ^ N)⁻¹ by
        unfold siegelDecayWeight; simp [Fin.prod_univ_two]]
    have hinv : (R ^ N)⁻¹ ≤ R⁻¹ := inv_anti₀ hRpos (by simpa using pow_le_pow_right₀ hR1 hN)
    have hB_le : B * (R ^ N)⁻¹ ≤ max B 0 * R⁻¹ :=
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (inv_nonneg.mpr (pow_nonneg hRpos.le N))).trans
        (mul_le_mul_of_nonneg_left hinv (le_max_right B 0))
    refine lt_of_le_of_lt hB_le ?_
    rw [Real.exp_neg, mul_inv_lt_iff₀ hRpos, lt_inv_mul_iff₀ (Real.exp_pos 1), mul_comm]
    linarith [le_max_right (1 : ℝ) (max B 0 * Real.exp 1 + 1)]

/-- Alternating character convolution kernel on `Multiplicative (ZMod 2)`. -/
@[expose] def zmodTwoAltKernel (z : Multiplicative (ZMod 2)) : ℂ :=
  if Multiplicative.toAdd z = 0 then 1 else -1

/-- Uniform probability Haar measure `(1 / 2) • Measure.count` on `Multiplicative (ZMod 2)`. -/
@[expose] def zmodTwoProbMeasure : Measure (Multiplicative (ZMod 2)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.count

/-- **Concrete Trace-Class Convolution Evaluation on `ZMod 2`**: on `Multiplicative (ZMod 2)` with
uniform probability measure `zmodTwoProbMeasure`, `zmodTwoAltKernel` is a zero-mean convolution
idempotent (`k * k = k`) whose right-convolution operator `P` on the 1-dimensional cuspidal
subspace `H_cusp = Submodule.span ℂ {k_L2}` is a trace-class projection of exact nuclear norm `1`.
-/
theorem zmodTwoAltKernel_traceClass_projection :
    (∀ z : Multiplicative (ZMod 2),
      groupConv zmodTwoProbMeasure zmodTwoAltKernel zmodTwoAltKernel z = zmodTwoAltKernel z) ∧
    (∫ z, zmodTwoAltKernel z ∂zmodTwoProbMeasure = 0) ∧
    ∃ (hχ : MemLp zmodTwoAltKernel 2 zmodTwoProbMeasure)
      (H_cusp : Submodule ℂ (Lp ℂ 2 zmodTwoProbMeasure)) (_ : CompleteSpace H_cusp)
      (P : H_cusp →L[ℂ] H_cusp),
      H_cusp = Submodule.span ℂ {hχ.toLp zmodTwoAltKernel} ∧
      Module.finrank ℂ H_cusp = 1 ∧
      (∀ φ : H_cusp, ((P φ : Lp ℂ 2 zmodTwoProbMeasure) : Multiplicative (ZMod 2) → ℂ)
        =ᵐ[zmodTwoProbMeasure]
          rightConv zmodTwoProbMeasure (· * ·) zmodTwoAltKernel (φ : _ → ℂ)) ∧
      P = P ∘L P ∧
      P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_cusp
        H_cusp).finiteSubmodule ∧
      P.nuclearENorm = 1 := by
  have hdisc : DiscreteMeasurableSpace (Multiplicative (ZMod 2)) :=
    inferInstanceAs (DiscreteMeasurableSpace (ZMod 2))
  have hprob : IsProbabilityMeasure zmodTwoProbMeasure :=
    ⟨by unfold zmodTwoProbMeasure; simp [Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  have hmean : ∫ z, zmodTwoAltKernel z ∂zmodTwoProbMeasure = 0 := by
    unfold zmodTwoProbMeasure zmodTwoAltKernel
    rw [integral_smul_measure, integral_fintype Integrable.of_finite,
      show (2⁻¹ : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ by norm_num,
      Fintype.sum_equiv Multiplicative.toAdd _
        (fun y : ZMod 2 ↦ if y = 0 then (1 : ℂ) else -1) (fun x ↦ by simp [Measure.real]),
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [show (1 : ZMod 2) ≠ 0 by decide]
  have hidem : ∀ z : Multiplicative (ZMod 2),
      groupConv zmodTwoProbMeasure zmodTwoAltKernel zmodTwoAltKernel z = zmodTwoAltKernel z := by
    intro z; unfold groupConv zmodTwoProbMeasure zmodTwoAltKernel
    rw [integral_smul_measure, integral_fintype Integrable.of_finite,
      show (2⁻¹ : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ by norm_num]
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = z := ⟨Multiplicative.toAdd z, rfl⟩
    have hsum : ∑ x : Multiplicative (ZMod 2), (Measure.count.real {x}) •
          ((if Multiplicative.toAdd x = 0 then (1 : ℂ) else -1) *
            if Multiplicative.toAdd (x⁻¹ * Multiplicative.ofAdd a) = 0 then 1 else -1) =
        ∑ y : ZMod 2, ((if y = 0 then (1 : ℂ) else -1) * if -y + a = 0 then 1 else -1) :=
      Fintype.sum_equiv Multiplicative.toAdd _ _ fun x ↦ by simp [Measure.real]
    rw [hsum, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), Complex.real_smul, toAdd_ofAdd]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) a with rfl | rfl
    · simp only [ite_true, neg_zero, add_zero, show (1 : ZMod 2) ≠ 0 by decide, ite_false,
        show -(1 : ZMod 2) ≠ 0 by decide]; norm_num
    · simp only [ite_true, neg_zero, zero_add, show (1 : ZMod 2) ≠ 0 by decide, ite_false,
        show -(1 : ZMod 2) + 1 = 0 by decide]; norm_num
  have hχ_mem : MemLp zmodTwoAltKernel 2 zmodTwoProbMeasure := MemLp.of_discrete
  let v₀ : Lp ℂ 2 zmodTwoProbMeasure := hχ_mem.toLp zmodTwoAltKernel
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hχ_mem),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hχ_mem.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    simp_rw [show ∀ z : Multiplicative (ZMod 2), ‖zmodTwoAltKernel z‖ₑ ^ (2 : ℝ) = 1 from
      fun z ↦ by unfold zmodTwoAltKernel; split_ifs <;> simp]
    rw [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, ENNReal.toReal_one]
  let H_cusp : Submodule ℂ (Lp ℂ 2 zmodTwoProbMeasure) := Submodule.span ℂ {v₀}
  have : FiniteDimensional ℂ H_cusp := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v₀)
  have : CompleteSpace H_cusp := FiniteDimensional.completeSpace ℂ H_cusp
  let e₀ : H_cusp := ⟨v₀, Submodule.subset_span (Set.mem_singleton v₀)⟩
  let P : H_cusp →L[ℂ] H_cusp := (innerSL ℂ e₀).smulRight e₀
  have hP_id : P = ContinuousLinearMap.id ℂ H_cusp := by
    ext1 ⟨w, hw⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; apply Subtype.ext
    change ⟪e₀, c • e₀⟫_ℂ • v₀ = c • v₀
    rw [show ⟪e₀, c • e₀⟫_ℂ = c by
      change ⟪v₀, c • v₀⟫_ℂ = c; rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀_norm]; simp]
  have hae_eq : ∀ {f g : Multiplicative (ZMod 2) → ℂ},
      f =ᵐ[zmodTwoProbMeasure] g → ∀ y, f y = g y := fun h y ↦ by_contra fun hne ↦
    (by unfold zmodTwoProbMeasure; simp : zmodTwoProbMeasure {y} ≠ 0)
      (measure_mono_null (Set.singleton_subset_iff.mpr hne) h)
  have hP_conv : ∀ φ : H_cusp, ((P φ : Lp ℂ 2 zmodTwoProbMeasure) : Multiplicative (ZMod 2) → ℂ)
      =ᵐ[zmodTwoProbMeasure]
        rightConv zmodTwoProbMeasure (· * ·) zmodTwoAltKernel (φ : _ → ℂ) := fun ⟨w, hw⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hφ : ((⟨c • v₀, hw⟩ : H_cusp) : Multiplicative (ZMod 2) → ℂ) =
        c • zmodTwoAltKernel := funext (hae_eq ((Lp.coeFn_smul c v₀).trans
      ((MemLp.coeFn_toLp hχ_mem).const_smul c)))
    refine Eventually.of_forall fun x ↦ ?_
    rw [hP_id, ContinuousLinearMap.id_apply, hφ, rightConv_smul, Pi.smul_apply, smul_eq_mul]
    congr 1; rw [← hidem x]; unfold rightConv groupConv
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hxy : x * y = y⁻¹ * x := by
      apply Multiplicative.toAdd.injective; simp only [toAdd_mul, toAdd_inv]
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 (Multiplicative.toAdd x) with hx | hx <;>
        rcases hz2 (Multiplicative.toAdd y) with hy | hy <;> rw [hx, hy] <;> decide
    dsimp only; rw [hxy]
  have hP_nuc : P.nuclearENorm = 1 := by
    rw [ContinuousLinearMap.nuclearENorm_smulRight, ← ofReal_norm, ← ofReal_norm,
      innerSL_apply_norm, show ‖e₀‖ = 1 from hv₀_norm]; simp
  have hP_tc : P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_cusp
      H_cusp).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, hP_nuc]; exact ENNReal.one_lt_top
  exact ⟨hidem, hmean, hχ_mem, H_cusp, inferInstance, P, rfl,
    finrank_span_singleton (fun h ↦ by simp [h] at hv₀_norm),
    hP_conv, by rw [hP_id, ContinuousLinearMap.id_comp], hP_tc, hP_nuc⟩

/-- Concrete harmonic diagonal operator on `ℓ²(ℕ, ℂ)` with singular values `1 / (n + 1)`. -/
@[expose] def harmonicDiagonalOp : (ℓ^2(ℕ, ℂ)) →L[ℂ] (ℓ^2(ℕ, ℂ)) :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (c := fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) fun _ _ hmn ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))

/-- **Drop-One Sharpness Counterexample 2 (Hilbert--Schmidt Strictly Weaker Than Trace Class)**:
`harmonicDiagonalOp` on `ℓ²(ℕ, ℂ)` is Hilbert--Schmidt yet NOT trace class (`nuclearENorm = ∞`),
whereas its square `harmonicDiagonalOp ∘L harmonicDiagonalOp` IS trace class. -/
theorem harmonicDiagonalOp_hilbertSchmidt_not_traceClass :
    harmonicDiagonalOp ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
        (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule ∧
    harmonicDiagonalOp ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule ∧
    harmonicDiagonalOp.nuclearENorm = ∞ ∧
    (harmonicDiagonalOp ∘L harmonicDiagonalOp) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule := by
  have hsv : ∀ n : ℕ, harmonicDiagonalOp.singularValue n = ((n + 1 : ℝ≥0)⁻¹) := fun n ↦
    lp.singularValue_diagonalCLM_ofAntitone (c := fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹))
      (fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) n
  have hHS : harmonicDiagonalOp ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
      (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (ℓ^2(ℕ, ℂ))
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq,
      show (fun n : ℕ ↦ (harmonicDiagonalOp.singularValue n : ℝ) ^ 2) =
        fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 from funext fun n ↦ by
          rw [hsv n]; push_cast; rw [one_div, inv_pow]]
    exact ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)).comp_injective
      Nat.succ_injective
  have hnot_sum : ¬ Summable harmonicDiagonalOp.singularValue := fun hsum ↦ by
    have hreal : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 1 := by
      simpa [hsv, pow_one, one_div] using NNReal.summable_coe.mpr hsum
    exact absurd ((Real.summable_one_div_nat_pow (p := 1)).1
      ((summable_nat_add_iff 1).mp (by simpa using hreal))) (by norm_num)
  have hnot_tc : harmonicDiagonalOp ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule := by
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]; exact hnot_sum
  exact ⟨hHS, hnot_tc,
    by_contra fun hne ↦ hnot_sum (harmonicDiagonalOp.nuclearENorm_ne_top_iff_summable.mp hne),
    mem_traceClass_comp_of_mem_hilbertSchmidt hHS hHS⟩

/-- **Drop-One Sharpness Counterexample 3 (Non-Compactness / Unweighted Identity Obstruction)**:
the identity on `ℓ²(ℕ, ℂ)` has `nuclearENorm = ∞` and is neither trace class nor
Hilbert--Schmidt. -/
theorem identity_lpTwo_not_traceClass_and_not_hilbertSchmidt :
    (ContinuousLinearMap.id ℂ (ℓ^2(ℕ, ℂ))).nuclearENorm = ∞ ∧
    ContinuousLinearMap.id ℂ (ℓ^2(ℕ, ℂ)) ∉
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule ∧
    ContinuousLinearMap.id ℂ (ℓ^2(ℕ, ℂ)) ∉
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
        (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule := by
  have hinf : ¬ FiniteDimensional ℂ (ℓ^2(ℕ, ℂ)) := fun hfd ↦ by
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)) := by
      rw [linearIndependent_iff']; intro s c hsum i hi
      have hev := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ f i) hsum
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_zero, Pi.zero_apply] at hev
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [lp.single_apply, hji])
        (fun hni ↦ absurd hi hni)] at hev
      simpa [lp.single_apply] using hev
    exact not_lt_of_ge (by simpa using hli.cardinal_lift_le_rank) (Module.rank_lt_aleph0 ℂ _)
  have htop := ContinuousLinearMap.nuclearENorm_id_eq_top (𝕜 := ℂ) (E := ℓ^2(ℕ, ℂ)) hinf
  have hnot_tc : ContinuousLinearMap.id ℂ (ℓ^2(ℕ, ℂ)) ∉
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (ℓ^2(ℕ, ℂ)) (ℓ^2(ℕ, ℂ))).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, htop]
    exact lt_irrefl _
  exact ⟨htop, hnot_tc, fun hhs ↦
    hnot_tc (by simpa using mem_traceClass_comp_of_mem_hilbertSchmidt hhs hhs)⟩

end ConcreteEvaluationsAndSharpness

end PaperLib.SiegelWeil

end
