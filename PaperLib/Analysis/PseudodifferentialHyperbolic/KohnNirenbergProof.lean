module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformAdjoint
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformSharp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic

import TauCeti.Analysis.Pseudodifferential.CalderonVaillancourt
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Proof of the Global Uniform Kohn–Nirenberg Sobolev Calculus

This module constructs the canonical global uniform Kohn–Nirenberg Sobolev quantization family
`TauCeti.Symbol.kohnNirenbergOpSob` on Bessel-potential spaces `H^s(ℝⁿ, V)` for every finite-
dimensional complex Hilbert space `V`, and proves all four axioms of the global uniform symbolic
calculus:

1. **Sobolev mapping (`isSobolevExtension_kohnNirenbergOpSob`)**: conjugating an order-`m` uniform
   symbol `a` by Bessel potentials `Λ^{s - m} # (a # Λ^{-s})` yields an order-`0` uniform symbol
   to which TauCeti's Calderón–Vaillancourt theorem (`Symbol.exists_quantizeUniformOrderZero`)
   applies on `H⁰ = L²`, lifting to `H^s →L[ℂ] H^{s - m}`.
2. **Global uniform composition (`toDistr_kohnNirenbergOpSob_comp`)**: on every `H^s`, the
   composition `OpSob(a) ∘ OpSob(b)` agrees as a tempered distribution with `OpSob(a #_u b)` from
   `PaperLib.Analysis.PseudodifferentialHyperbolic.UniformSharp`.
3. **Arbitrary-order global elliptic parametrices
   (`exists_globalEllipticParametrix_kohnNirenbergOpSob`)**: for every uniform symbol
   `p ∈ S^m_{\mathrm{unif}}` uniformly elliptic above `R ≥ 0`, iterating the left and right Neumann
   series of the order-`-1` remainders of a cut-off inverse `q₀ ∈ S^{-m}_{\mathrm{unif}}` and
   upgrading to a common two-sided parametrix produces `q ∈ S^{-m}_{\mathrm{unif}}` and
   `rL, rR ∈ S^{-K}_{\mathrm{unif}}` for any `K ≥ 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Finset
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff Topology

namespace TauCeti

namespace Symbol

/-! ### Auxiliary uniform symbol algebra and Schwartz quantization identities -/

section UniformHelpers

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Negation preserves uniform symbol estimates. -/
private lemma isUniform_neg {m : ℝ} {a : Symbol n V V m} (ha : a.IsUniform) : (-a).IsUniform := by
  have h : -a = (-1 : ℂ) • a := (neg_one_smul ℂ a).symm
  rw [h]
  exact ha.smul (-1)

/-- Subtraction preserves uniform symbol estimates. -/
private lemma isUniform_sub {m : ℝ} {a b : Symbol n V V m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a - b).IsUniform := by
  rw [sub_eq_add_neg]
  exact ha.add (isUniform_neg hb)

/-- Finite sums preserve uniform symbol estimates. -/
private lemma isUniform_sum {ι : Type*} {m : ℝ} (s : Finset ι) {f : ι → Symbol n V V m}
    (hf : ∀ i ∈ s, (f i).IsUniform) : (∑ i ∈ s, f i).IsUniform := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isUniform_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Uniform mixed-derivative bound at arbitrary order `μ` for a uniform symbol vanishing above
frequency radius `R'`. -/
private lemma exists_uniform_bound_of_vanishesAbove {m₀ : ℝ} (f : Symbol n V V m₀)
    (hf : f.IsUniform) (R' : ℝ) (hvan : ∀ x ξ, R' ≤ ‖ξ‖ → f.coefficient (x, ξ) = 0)
    (μ : ℝ) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedDeriv α β f.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((μ - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ := isUniform_iff.1 hf α β
  let M : ℝ := (1 + (max R' 0) ^ 2) ^ (|m₀ - μ| / 2)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨C * M, mul_nonneg hC0 hM0, fun x ξ ↦ ?_⟩
  by_cases hξ : R' < ‖ξ‖
  · have hU : IsOpen {q : CoordinateSpace n × CoordinateSpace n | R' < ‖q.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    have hev : f.coefficient =ᶠ[nhds (x, ξ)]
        (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V) :=
      Filter.eventually_of_mem (hU.mem_nhds hξ) fun q hq ↦ hvan q.1 q.2 (le_of_lt hq)
    rw [hev.mixedDeriv_eq α β, mixedDeriv_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 hM0) (rpow_weight_pos ξ _).le
  · have hξ' : ‖ξ‖ ≤ R' := not_lt.1 hξ
    have hξM : ‖ξ‖ ≤ max R' 0 := hξ'.trans (le_max_left R' 0)
    have hbase_le : 1 + ‖ξ‖ ^ 2 ≤ 1 + (max R' 0) ^ 2 := by
      nlinarith [norm_nonneg ξ, le_max_right R' 0]
    have hsplit : (1 + ‖ξ‖ ^ 2) ^ ((m₀ - β.length) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m₀ - μ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((μ - β.length) / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 1
      ring
    have hratio : (1 + ‖ξ‖ ^ 2) ^ ((m₀ - μ) / 2) ≤ M :=
      calc (1 + ‖ξ‖ ^ 2) ^ ((m₀ - μ) / 2)
          ≤ (1 + ‖ξ‖ ^ 2) ^ (|m₀ - μ| / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖])
              (by linarith [le_abs_self (m₀ - μ)])
        _ ≤ (1 + (max R' 0) ^ 2) ^ (|m₀ - μ| / 2) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    calc ‖mixedDeriv α β f.coefficient x ξ‖
        ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m₀ - β.length) / 2) := hC x ξ
      _ = C * ((1 + ‖ξ‖ ^ 2) ^ ((m₀ - μ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((μ - β.length) / 2)) := by
            rw [hsplit]
      _ ≤ C * (M * (1 + ‖ξ‖ ^ 2) ^ ((μ - β.length) / 2)) := by
            gcongr
      _ = C * M * (1 + ‖ξ‖ ^ 2) ^ ((μ - β.length) / 2) := by ring

/-- A uniform symbol vanishing for `‖ξ‖ ≥ R'` belongs to every uniform symbol class `S^μ`. -/
private def reOrderOfVanishesAbove {m₀ : ℝ} (f : Symbol n V V m₀) (hf : f.IsUniform) (R' : ℝ)
    (hvan : ∀ x ξ, R' ≤ ‖ξ‖ → f.coefficient (x, ξ) = 0) (μ : ℝ) : Symbol n V V μ where
  coefficient := f.coefficient
  contDiff_coefficient := f.contDiff_coefficient
  exists_bound _ _ α β := by
    obtain ⟨C, hC0, hC⟩ := exists_uniform_bound_of_vanishesAbove f hf R' hvan μ α β
    exact ⟨C, hC0, fun x _ ξ ↦ hC x ξ⟩

/-- Coefficient of `reOrderOfVanishesAbove`. -/
private lemma coefficient_reOrderOfVanishesAbove {m₀ : ℝ} (f : Symbol n V V m₀) (hf : f.IsUniform)
    (R' : ℝ) (hvan : ∀ x ξ, R' ≤ ‖ξ‖ → f.coefficient (x, ξ) = 0) (μ : ℝ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (reOrderOfVanishesAbove f hf R' hvan μ).coefficient p = f.coefficient p :=
  rfl

/-- Uniform estimates for `reOrderOfVanishesAbove`. -/
private lemma isUniform_reOrderOfVanishesAbove {m₀ : ℝ} (f : Symbol n V V m₀) (hf : f.IsUniform)
    (R' : ℝ) (hvan : ∀ x ξ, R' ≤ ‖ξ‖ → f.coefficient (x, ξ) = 0) (μ : ℝ) :
    (reOrderOfVanishesAbove f hf R' hvan μ).IsUniform := by
  rw [isUniform_iff]
  exact exists_uniform_bound_of_vanishesAbove f hf R' hvan μ

/-- Two uniform symbols with identical coefficients have identical Schwartz quantizations. -/
private lemma quantizeUniformCLM_eq_of_coefficient_eq {m₁ m₂ : ℝ} {a : Symbol n V V m₁}
    (ha : a.IsUniform) {b : Symbol n V V m₂} (hb : b.IsUniform) (h : a.coefficient = b.coefficient)
    (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformCLM ha u = b.quantizeUniformCLM hb u := by
  ext x
  simp [quantizeUniformCLM_apply, h]

/-- Quantization of `besselPotential s` agrees with Mathlib's Bessel Fourier multiplier. -/
private lemma quantizeUniformCLM_besselPotential_eq (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    (besselPotential s).quantizeUniformCLM (isUniform_besselPotential s) u =
      SchwartzMap.fourierMultiplierCLM V
        (fun ξ : CoordinateSpace n ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u := by
  ext x
  rw [quantizeUniformCLM_apply, quantizeSchwartzValue_besselPotential]

/-- Order inclusion does not change `quantizeUniformCLM` (proof-irrelevant pointwise form). -/
private lemma quantizeUniformCLM_inclusion_apply {m m' : ℝ} {a : Symbol n V V m}
    (h : m ≤ m') (ha : a.IsUniform) (ha' : (Symbol.inclusion h a).IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (Symbol.inclusion h a).quantizeUniformCLM ha' u = a.quantizeUniformCLM ha u :=
  quantizeUniformCLM_eq_of_coefficient_eq ha' ha (coefficient_inclusion h a) u

/-- Addition commutes with `quantizeUniformCLM` (proof-irrelevant pointwise form). -/
private lemma quantizeUniformCLM_add_apply {m : ℝ} {a b : Symbol n V V m}
    (ha : a.IsUniform) (hb : b.IsUniform) (hab : (a + b).IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (a + b).quantizeUniformCLM hab u =
      a.quantizeUniformCLM ha u + b.quantizeUniformCLM hb u := by
  rw [quantizeUniformCLM_eq_of_coefficient_eq hab (ha.add hb) rfl u,
    quantizeUniformCLM_add ha hb, add_apply]

/-- Negation commutes with `quantizeUniformCLM` (proof-irrelevant pointwise form). -/
private lemma quantizeUniformCLM_neg_apply {m : ℝ} {a : Symbol n V V m}
    (ha : a.IsUniform) (hneg : (-a).IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    (-a).quantizeUniformCLM hneg u = -(a.quantizeUniformCLM ha u) := by
  have h : -a = (-1 : ℂ) • a := (neg_one_smul ℂ a).symm
  have hcoeff : (-a).coefficient = ((-1 : ℂ) • a).coefficient := congrArg Symbol.coefficient h
  rw [quantizeUniformCLM_eq_of_coefficient_eq hneg (ha.smul (-1)) hcoeff u,
    quantizeUniformCLM_smul ha (-1), smul_apply, neg_one_smul]

/-- Subtraction commutes with `quantizeUniformCLM` (proof-irrelevant pointwise form). -/
private lemma quantizeUniformCLM_sub_apply {m : ℝ} {a b : Symbol n V V m}
    (ha : a.IsUniform) (hb : b.IsUniform) (hab : (a - b).IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (a - b).quantizeUniformCLM hab u =
      a.quantizeUniformCLM ha u - b.quantizeUniformCLM hb u := by
  have h : a - b = a + -b := sub_eq_add_neg a b
  have hcoeff : (a - b).coefficient = (a + -b).coefficient := congrArg Symbol.coefficient h
  rw [quantizeUniformCLM_eq_of_coefficient_eq hab (ha.add (isUniform_neg hb)) hcoeff u,
    quantizeUniformCLM_add ha (isUniform_neg hb), add_apply,
    quantizeUniformCLM_neg_apply hb (isUniform_neg hb), sub_eq_add_neg]

variable [CompleteSpace V]

/-- Quantization of `uniformSharp a ha b hb` equals the composition of the quantizations. -/
private lemma quantizeUniformCLM_uniformSharp {m₁ m₂ : ℝ} (a : Symbol n V V m₁) (ha : a.IsUniform)
    (b : Symbol n V V m₂) (hb : b.IsUniform) (hab : (uniformSharp a ha b hb).IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (uniformSharp a ha b hb).quantizeUniformCLM hab u =
      a.quantizeUniformCLM ha (b.quantizeUniformCLM hb u) := by
  ext x
  rw [quantizeUniformCLM_apply, quantizeSchwartzValue_uniformSharp, quantizeUniformCLM_apply]

/-- The constant identity symbol quantizes to the identity on Schwartz space. -/
private lemma quantizeUniformCLM_const_id (u : 𝓢(CoordinateSpace n, V)) :
    (const (.id ℂ V)).quantizeUniformCLM (isUniform_const (.id ℂ V)) u = u := by
  ext x
  rw [quantizeUniformCLM_const, SchwartzMap.postcompCLM_apply]
  rfl

/-- Iterated uniform sharp powers `e^{#k} ∈ S^{-k}_{\mathrm{unif}}` of an order-`-1` uniform
symbol `e`. -/
private def sharpPowSub (e : Symbol n V V (-1)) (he : e.IsUniform) :
    (k : ℕ) → { s : Symbol n V V (-(k : ℝ)) // s.IsUniform }
  | 0 => ⟨Symbol.inclusion (by simp) (const (.id ℂ V)), (isUniform_const _).inclusion _⟩
  | k + 1 =>
    let prev := sharpPowSub e he k
    ⟨Symbol.inclusion (by push_cast; linarith) (uniformSharp e he prev.1 prev.2),
      (isUniform_uniformSharp e he prev.1 prev.2).inclusion _⟩

/-- `0`-th sharp power acts as the identity on Schwartz space. -/
private lemma quantizeUniformCLM_sharpPowSub_zero (e : Symbol n V V (-1)) (he : e.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (sharpPowSub e he 0).1.quantizeUniformCLM (sharpPowSub e he 0).2 u = u := by
  simp only [sharpPowSub]
  rw [quantizeUniformCLM_inclusion_apply _ (isUniform_const (.id ℂ V)), quantizeUniformCLM_const_id]

/-- `(k + 1)`-st sharp power acts by `Op(e) ∘ Op(e^{#k})` on Schwartz space. -/
private lemma quantizeUniformCLM_sharpPowSub_succ (e : Symbol n V V (-1)) (he : e.IsUniform)
    (k : ℕ) (u : 𝓢(CoordinateSpace n, V)) :
    (sharpPowSub e he (k + 1)).1.quantizeUniformCLM (sharpPowSub e he (k + 1)).2 u =
      e.quantizeUniformCLM he
        ((sharpPowSub e he k).1.quantizeUniformCLM (sharpPowSub e he k).2 u) := by
  simp only [sharpPowSub]
  rw [quantizeUniformCLM_inclusion_apply _
      (isUniform_uniformSharp e he (sharpPowSub e he k).1 (sharpPowSub e he k).2),
    quantizeUniformCLM_uniformSharp]

/-- `Op(e^{#k})` commutes with `Op(e)` on Schwartz space. -/
private lemma quantizeUniformCLM_sharpPowSub_comm (e : Symbol n V V (-1)) (he : e.IsUniform)
    (k : ℕ) (u : 𝓢(CoordinateSpace n, V)) :
    (sharpPowSub e he k).1.quantizeUniformCLM (sharpPowSub e he k).2
        (e.quantizeUniformCLM he u) =
      (sharpPowSub e he (k + 1)).1.quantizeUniformCLM (sharpPowSub e he (k + 1)).2 u := by
  induction k with
  | zero =>
    rw [quantizeUniformCLM_sharpPowSub_zero, quantizeUniformCLM_sharpPowSub_succ,
      quantizeUniformCLM_sharpPowSub_zero]
  | succ k ih =>
    rw [quantizeUniformCLM_sharpPowSub_succ, ih, ← quantizeUniformCLM_sharpPowSub_succ]

end UniformHelpers

/-! ### Global uniform Sobolev quantization family -/

section SobolevCalculus

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- Canonical Sobolev quantization `OpSob(a) : H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` of a global
uniform symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))`, obtained by conjugating
`Λ^{s - m} #_u (a #_u Λ^{-s}) ∈ S^0_{\mathrm{unif}}` via TauCeti's `H⁰` Calderón–Vaillancourt
theorem and isometric Bessel shifts. -/
def kohnNirenbergOpSob (m s : ℝ) (a : Symbol n V V m) (ha : a.IsUniform) :
    H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V) :=
  let b₁ := uniformSharp a ha (besselPotential (-s)) (isUniform_besselPotential (-s))
  let hb₁ := isUniform_uniformSharp a ha (besselPotential (-s)) (isUniform_besselPotential (-s))
  let b₀ := Symbol.inclusion (by linarith : (s - m) + (m + (-s)) ≤ 0)
    (uniformSharp (besselPotential (s - m)) (isUniform_besselPotential (s - m)) b₁ hb₁)
  let hb₀ := (isUniform_uniformSharp (besselPotential (s - m))
    (isUniform_besselPotential (s - m)) b₁ hb₁).inclusion
    (by linarith : (s - m) + (m + (-s)) ≤ 0)
  let T₀ := (exists_quantizeUniformOrderZero b₀ hb₀).choose
  BesselPotentialSpace.inclusion (by linarith : s - m ≤ 0 - (-(s - m))) ∘L
    besselShiftCLM 0 (-(s - m)) ∘L T₀ ∘L
    BesselPotentialSpace.inclusion (sub_self s).ge ∘L besselShiftCLM s s

/-- `kohnNirenbergOpSob m s a ha` is a Sobolev extension of `Op(a)` on `H^s → H^{s - m}`. -/
theorem isSobolevExtension_kohnNirenbergOpSob (m s : ℝ) (a : Symbol n V V m) (ha : a.IsUniform) :
    IsSobolevExtension s (s - m) a (kohnNirenbergOpSob m s a ha) := by
  rw [isSobolevExtension_iff_quantizeUniformCLM (ha := ha)]
  intro u
  set b₁ := uniformSharp a ha (besselPotential (-s)) (isUniform_besselPotential (-s))
  set hb₁ := isUniform_uniformSharp a ha (besselPotential (-s)) (isUniform_besselPotential (-s))
  set b₀ := Symbol.inclusion (by linarith : (s - m) + (m + (-s)) ≤ 0)
    (uniformSharp (besselPotential (s - m)) (isUniform_besselPotential (s - m)) b₁ hb₁)
  set hb₀ := (isUniform_uniformSharp (besselPotential (s - m))
    (isUniform_besselPotential (s - m)) b₁ hb₁).inclusion
    (by linarith : (s - m) + (m + (-s)) ≤ 0)
  set T₀ := (exists_quantizeUniformOrderZero b₀ hb₀).choose
  have hT₀ : IsSobolevExtension 0 0 b₀ T₀ :=
    isSobolevExtension_iff.2 (exists_quantizeUniformOrderZero b₀ hb₀).choose_spec
  let v : 𝓢(CoordinateSpace n, V) :=
    SchwartzMap.fourierMultiplierCLM V
      (fun ξ : CoordinateSpace n ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u
  have hb₀_v : b₀.quantizeUniformCLM hb₀ v =
      SchwartzMap.fourierMultiplierCLM V
        (fun ξ : CoordinateSpace n ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ))
        (a.quantizeUniformCLM ha u) := by
    have hcancel : (besselPotential (-s)).quantizeUniformCLM (isUniform_besselPotential (-s)) v =
        u := by
      rw [quantizeUniformCLM_besselPotential_eq]
      simpa [v, neg_neg] using
        SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg (-s) u
    have hraw := isUniform_uniformSharp (besselPotential (s - m))
      (isUniform_besselPotential (s - m)) b₁ hb₁
    rw [quantizeUniformCLM_inclusion_apply _ hraw, quantizeUniformCLM_uniformSharp,
      quantizeUniformCLM_uniformSharp, hcancel, quantizeUniformCLM_besselPotential_eq]
  have hT₀_v : (T₀ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)).toDistr =
      (b₀.quantizeUniformCLM hb₀ v : 𝓢'(CoordinateSpace n, V)) :=
    (isSobolevExtension_iff_quantizeUniformCLM (ha := hb₀)).1 hT₀ v
  change (BesselPotentialSpace.inclusion (by linarith : s - m ≤ 0 - (-(s - m)))
    (besselShiftCLM 0 (-(s - m))
      (T₀ (BesselPotentialSpace.inclusion (sub_self s).ge
        (besselShiftCLM s s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)))))).toDistr = _
  rw [BesselPotentialSpace.toDistr_inclusion, toDistr_besselShiftCLM,
    besselShiftCLM_toBesselPotentialSpaceCLM,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    show SchwartzMap.fourierMultiplierCLM V
        (fun ξ : CoordinateSpace n ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u = v from rfl,
    hT₀_v, hb₀_v, ← TemperedDistribution.besselPotential_toTemperedDistributionCLM_eq,
    TemperedDistribution.besselPotential_besselPotential_apply,
    add_neg_cancel, TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]

/-- Action of `kohnNirenbergOpSob` on Schwartz functions embedded in `H^s`. -/
private lemma kohnNirenbergOpSob_toBesselPotentialSpaceCLM (m s : ℝ) (a : Symbol n V V m)
    (ha : a.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    kohnNirenbergOpSob m s a ha (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (a.quantizeUniformCLM ha u) := by
  apply BesselPotentialSpace.ext
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact (isSobolevExtension_iff_quantizeUniformCLM (ha := ha)).1
    (isSobolevExtension_kohnNirenbergOpSob m s a ha) u

/-- **Global uniform composition on Sobolev spaces**: `OpSob(a) ∘ OpSob(b) = OpSob(a #_u b)` as
tempered distributions on every `H^s(ℝⁿ, V)`. -/
theorem toDistr_kohnNirenbergOpSob_comp {m₁ m₂ : ℝ} (a : Symbol n V V m₁) (ha : a.IsUniform)
    (b : Symbol n V V m₂) (hb : b.IsUniform) (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (kohnNirenbergOpSob m₁ (s - m₂) a ha (kohnNirenbergOpSob m₂ s b hb u)).toDistr =
      (kohnNirenbergOpSob (m₁ + m₂) s (uniformSharp a ha b hb)
        (isUniform_uniformSharp a ha b hb) u).toDistr := by
  let L₁ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂)}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s - (m₁ + m₂) ≤ s - m₂ - m₁) ∘L
      kohnNirenbergOpSob m₁ (s - m₂) a ha ∘L kohnNirenbergOpSob m₂ s b hb
  have hL₁ : IsSobolevExtension s (s - (m₁ + m₂)) (uniformSharp a ha b hb) L₁ := by
    rw [isSobolevExtension_iff_quantizeUniformCLM (ha := isUniform_uniformSharp a ha b hb)]
    intro v
    simp only [L₁, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      kohnNirenbergOpSob_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      quantizeUniformCLM_uniformSharp]
  have heq : L₁ = kohnNirenbergOpSob (m₁ + m₂) s (uniformSharp a ha b hb)
      (isUniform_uniformSharp a ha b hb) :=
    eq_of_isSobolevExtension hL₁ (isSobolevExtension_kohnNirenbergOpSob (m₁ + m₂) s _ _)
  simpa only [L₁, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] using
    congrArg (fun T : H^{s}(CoordinateSpace n, V) →L[ℂ]
      H^{s - (m₁ + m₂)}(CoordinateSpace n, V) ↦ (T u).toDistr) heq

/-- **Arbitrary-order global elliptic parametrices**: every uniform symbol `p ∈ S^m_{\mathrm{unif}}`
uniformly elliptic above `R ≥ 0` admits a two-sided uniform parametrix `q ∈ S^{-m}_{\mathrm{unif}}`
with remainders `rL, rR ∈ S^{-K}_{\mathrm{unif}}` for every `K ≥ 0`. -/
theorem exists_globalEllipticParametrix_kohnNirenbergOpSob {m R K : ℝ}
    (p : Symbol n V V m) (hp : p.IsUniform) (_hR : 0 ≤ R) (hK : 0 ≤ K)
    (hell : p.IsUniformlyEllipticAbove R) :
    ∃ (q : Symbol n V V (-m)) (hq : q.IsUniform)
      (rL rR : Symbol n V V (-K)) (hrL : rL.IsUniform) (hrR : rR.IsUniform),
      (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
        (kohnNirenbergOpSob (-m) (s - m) q hq (kohnNirenbergOpSob m s p hp u)).toDistr =
          u.toDistr + (kohnNirenbergOpSob (-K) s rL hrL u).toDistr) ∧
      (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
        (kohnNirenbergOpSob m (s - (-m)) p hp (kohnNirenbergOpSob (-m) s q hq u)).toDistr =
          u.toDistr + (kohnNirenbergOpSob (-K) s rR hrR u).toDistr) := by
  -- Step 1: Extract a uniform high-frequency two-sided inverse `q₀ ∈ S^{-m}_{unif}`.
  obtain ⟨q₀, hq₀, R', hinv⟩ := (exists_isUniformlyEllipticAbove_iff hp).1 ⟨R, hell⟩
  -- Step 2: Construct order-`-1` uniform errors `eL, eR` with `Q₀ P = I - E_L`, `P Q₀ = I - E_R`.
  let fL : Symbol n V V (-m + m) :=
    Symbol.inclusion (by linarith : (0 : ℝ) ≤ -m + m) (const (.id ℂ V)) - q₀.comp p
  have hfL : fL.IsUniform := isUniform_sub ((isUniform_const _).inclusion _) (hq₀.comp hp)
  have hvanL : ∀ x ξ, R' ≤ ‖ξ‖ → fL.coefficient (x, ξ) = 0 := fun x ξ hξ ↦ by
    simp [fL, (hinv x ξ hξ).1]
  let gL : Symbol n V V (-1) := reOrderOfVanishesAbove fL hfL R' hvanL (-1)
  have hgL : gL.IsUniform := isUniform_reOrderOfVanishesAbove fL hfL R' hvanL (-1)
  let remL : Symbol n V V (-1) :=
    Symbol.inclusion (by norm_num : -m + m - (1 : ℕ) ≤ -1) (uniformSharpRemainder q₀ hq₀ p hp 1)
  have hremL : remL.IsUniform := (isUniform_uniformSharpRemainder q₀ hq₀ p hp 1).inclusion _
  let eL : Symbol n V V (-1) := gL - remL
  have heL : eL.IsUniform := isUniform_sub hgL hremL
  have heL_op (u : 𝓢(CoordinateSpace n, V)) :
      q₀.quantizeUniformCLM hq₀ (p.quantizeUniformCLM hp u) =
        u - eL.quantizeUniformCLM heL u := by
    let rhsL : Symbol n V V 0 :=
      const (.id ℂ V) -
        Symbol.inclusion (by linarith : -m + m ≤ 0) (uniformSharp q₀ hq₀ p hp)
    have hrhsL : rhsL.IsUniform :=
      isUniform_sub (isUniform_const _) ((isUniform_uniformSharp q₀ hq₀ p hp).inclusion _)
    have hcoeff : eL.coefficient = rhsL.coefficient := by
      funext z
      have hrem := coefficient_uniformSharp_sub_comp q₀ hq₀ p hp z
      simp only [eL, gL, remL, fL, rhsL, coefficient_sub, Pi.sub_apply,
        coefficient_reOrderOfVanishesAbove, coefficient_inclusion, ← hrem]
      abel
    have hq := quantizeUniformCLM_eq_of_coefficient_eq heL hrhsL hcoeff u
    rw [quantizeUniformCLM_sub_apply (isUniform_const _)
        ((isUniform_uniformSharp q₀ hq₀ p hp).inclusion _) hrhsL,
      quantizeUniformCLM_const_id,
      quantizeUniformCLM_inclusion_apply _ (isUniform_uniformSharp q₀ hq₀ p hp),
      quantizeUniformCLM_uniformSharp] at hq
    exact eq_sub_of_add_eq (by rw [hq]; abel)
  let fR : Symbol n V V (m + (-m)) :=
    Symbol.inclusion (by linarith : (0 : ℝ) ≤ m + (-m)) (const (.id ℂ V)) - p.comp q₀
  have hfR : fR.IsUniform := isUniform_sub ((isUniform_const _).inclusion _) (hp.comp hq₀)
  have hvanR : ∀ x ξ, R' ≤ ‖ξ‖ → fR.coefficient (x, ξ) = 0 := fun x ξ hξ ↦ by
    simp [fR, (hinv x ξ hξ).2]
  let gR : Symbol n V V (-1) := reOrderOfVanishesAbove fR hfR R' hvanR (-1)
  have hgR : gR.IsUniform := isUniform_reOrderOfVanishesAbove fR hfR R' hvanR (-1)
  let remR : Symbol n V V (-1) :=
    Symbol.inclusion (by norm_num : m + (-m) - (1 : ℕ) ≤ -1) (uniformSharpRemainder p hp q₀ hq₀ 1)
  have hremR : remR.IsUniform := (isUniform_uniformSharpRemainder p hp q₀ hq₀ 1).inclusion _
  let eR : Symbol n V V (-1) := gR - remR
  have heR : eR.IsUniform := isUniform_sub hgR hremR
  have heR_op (u : 𝓢(CoordinateSpace n, V)) :
      p.quantizeUniformCLM hp (q₀.quantizeUniformCLM hq₀ u) =
        u - eR.quantizeUniformCLM heR u := by
    let rhsR : Symbol n V V 0 :=
      const (.id ℂ V) -
        Symbol.inclusion (by linarith : m + (-m) ≤ 0) (uniformSharp p hp q₀ hq₀)
    have hrhsR : rhsR.IsUniform :=
      isUniform_sub (isUniform_const _) ((isUniform_uniformSharp p hp q₀ hq₀).inclusion _)
    have hcoeff : eR.coefficient = rhsR.coefficient := by
      funext z
      have hrem := coefficient_uniformSharp_sub_comp p hp q₀ hq₀ z
      simp only [eR, gR, remR, fR, rhsR, coefficient_sub, Pi.sub_apply,
        coefficient_reOrderOfVanishesAbove, coefficient_inclusion, ← hrem]
      abel
    have hq := quantizeUniformCLM_eq_of_coefficient_eq heR hrhsR hcoeff u
    rw [quantizeUniformCLM_sub_apply (isUniform_const _)
        ((isUniform_uniformSharp p hp q₀ hq₀).inclusion _) hrhsR,
      quantizeUniformCLM_const_id,
      quantizeUniformCLM_inclusion_apply _ (isUniform_uniformSharp p hp q₀ hq₀),
      quantizeUniformCLM_uniformSharp] at hq
    exact eq_sub_of_add_eq (by rw [hq]; abel)
  -- Step 3: Form order-`-K` left and right parametrices via finite Neumann sums of length `⌈K⌉₊`.
  let N : ℕ := ⌈K⌉₊
  have hNK : -(N : ℝ) ≤ -K := by linarith [Nat.le_ceil K]
  let termL : ℕ → Symbol n V V 0 := fun j ↦
    Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) j] : -(j : ℝ) ≤ 0)
      (sharpPowSub eL heL j).1
  have htermL (j : ℕ) : (termL j).IsUniform := (sharpPowSub eL heL j).2.inclusion _
  let sL : Symbol n V V 0 := ∑ j ∈ Finset.range N, termL j
  have hsL : sL.IsUniform := isUniform_sum (Finset.range N) fun j _ ↦ htermL j
  let qL : Symbol n V V (-m) :=
    Symbol.inclusion (by linarith : (0 : ℝ) + (-m) ≤ -m) (uniformSharp sL hsL q₀ hq₀)
  have hqL : qL.IsUniform := (isUniform_uniformSharp sL hsL q₀ hq₀).inclusion _
  let rL : Symbol n V V (-K) := -(Symbol.inclusion hNK (sharpPowSub eL heL N).1)
  have hrL : rL.IsUniform := isUniform_neg ((sharpPowSub eL heL N).2.inclusion hNK)
  have hleft_schwartz (u : 𝓢(CoordinateSpace n, V)) :
      qL.quantizeUniformCLM hqL (p.quantizeUniformCLM hp u) = u + rL.quantizeUniformCLM hrL u := by
    have hsL_eval (w : 𝓢(CoordinateSpace n, V)) :
        sL.quantizeUniformCLM hsL w =
          ∑ j ∈ Finset.range N,
            (sharpPowSub eL heL j).1.quantizeUniformCLM (sharpPowSub eL heL j).2 w := by
      rw [quantizeUniformCLM_sum _ termL htermL hsL, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact quantizeUniformCLM_inclusion_apply _ (sharpPowSub eL heL j).2 (htermL j) w
    have hqL_eval : qL.quantizeUniformCLM hqL (p.quantizeUniformCLM hp u) =
        sL.quantizeUniformCLM hsL (q₀.quantizeUniformCLM hq₀ (p.quantizeUniformCLM hp u)) := by
      rw [quantizeUniformCLM_inclusion_apply _ (isUniform_uniformSharp sL hsL q₀ hq₀) hqL,
        quantizeUniformCLM_uniformSharp]
    rw [hqL_eval, heL_op u, hsL_eval]
    have htele :
        (∑ j ∈ Finset.range N, (sharpPowSub eL heL j).1.quantizeUniformCLM
            (sharpPowSub eL heL j).2 (u - eL.quantizeUniformCLM heL u)) =
          (sharpPowSub eL heL 0).1.quantizeUniformCLM (sharpPowSub eL heL 0).2 u -
            (sharpPowSub eL heL N).1.quantizeUniformCLM (sharpPowSub eL heL N).2 u := by
      rw [← Finset.sum_range_sub' (fun j ↦
        (sharpPowSub eL heL j).1.quantizeUniformCLM (sharpPowSub eL heL j).2 u) N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sub, quantizeUniformCLM_sharpPowSub_comm]
    rw [htele, quantizeUniformCLM_sharpPowSub_zero,
      quantizeUniformCLM_neg_apply ((sharpPowSub eL heL N).2.inclusion hNK) hrL,
      quantizeUniformCLM_inclusion_apply hNK (sharpPowSub eL heL N).2, sub_eq_add_neg]
  let termR : ℕ → Symbol n V V 0 := fun j ↦
    Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) j] : -(j : ℝ) ≤ 0)
      (sharpPowSub eR heR j).1
  have htermR (j : ℕ) : (termR j).IsUniform := (sharpPowSub eR heR j).2.inclusion _
  let sR : Symbol n V V 0 := ∑ j ∈ Finset.range N, termR j
  have hsR : sR.IsUniform := isUniform_sum (Finset.range N) fun j _ ↦ htermR j
  let qR : Symbol n V V (-m) :=
    Symbol.inclusion (by linarith : -m + (0 : ℝ) ≤ -m) (uniformSharp q₀ hq₀ sR hsR)
  have hqR : qR.IsUniform := (isUniform_uniformSharp q₀ hq₀ sR hsR).inclusion _
  let rR' : Symbol n V V (-K) := -(Symbol.inclusion hNK (sharpPowSub eR heR N).1)
  have hrR' : rR'.IsUniform := isUniform_neg ((sharpPowSub eR heR N).2.inclusion hNK)
  have hright_schwartz' (u : 𝓢(CoordinateSpace n, V)) :
      p.quantizeUniformCLM hp (qR.quantizeUniformCLM hqR u) =
        u + rR'.quantizeUniformCLM hrR' u := by
    have hsR_eval : sR.quantizeUniformCLM hsR u =
        ∑ j ∈ Finset.range N,
          (sharpPowSub eR heR j).1.quantizeUniformCLM (sharpPowSub eR heR j).2 u := by
      rw [quantizeUniformCLM_sum _ termR htermR hsR, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact quantizeUniformCLM_inclusion_apply _ (sharpPowSub eR heR j).2 (htermR j) u
    have hqR_eval : qR.quantizeUniformCLM hqR u =
        q₀.quantizeUniformCLM hq₀ (sR.quantizeUniformCLM hsR u) := by
      rw [quantizeUniformCLM_inclusion_apply _ (isUniform_uniformSharp q₀ hq₀ sR hsR) hqR,
        quantizeUniformCLM_uniformSharp]
    rw [hqR_eval, heR_op, hsR_eval, map_sum, ← Finset.sum_sub_distrib]
    have htele :
        (∑ j ∈ Finset.range N,
          ((sharpPowSub eR heR j).1.quantizeUniformCLM (sharpPowSub eR heR j).2 u -
            eR.quantizeUniformCLM heR
              ((sharpPowSub eR heR j).1.quantizeUniformCLM (sharpPowSub eR heR j).2 u))) =
          (sharpPowSub eR heR 0).1.quantizeUniformCLM (sharpPowSub eR heR 0).2 u -
            (sharpPowSub eR heR N).1.quantizeUniformCLM (sharpPowSub eR heR N).2 u := by
      rw [← Finset.sum_range_sub' (fun j ↦
        (sharpPowSub eR heR j).1.quantizeUniformCLM (sharpPowSub eR heR j).2 u) N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [quantizeUniformCLM_sharpPowSub_succ]
    rw [htele, quantizeUniformCLM_sharpPowSub_zero,
      quantizeUniformCLM_neg_apply ((sharpPowSub eR heR N).2.inclusion hNK) hrR',
      quantizeUniformCLM_inclusion_apply hNK (sharpPowSub eR heR N).2, sub_eq_add_neg]
  -- Step 4: Upgrade `qL` to a common two-sided parametrix `P Q_L = I + R_R`.
  let corr₁ : Symbol n V V (-K) :=
    Symbol.inclusion (by linarith : m + (-K + (-m)) ≤ -K)
      (uniformSharp p hp (uniformSharp rL hrL qR hqR) (isUniform_uniformSharp rL hrL qR hqR))
  have hcorr₁ : corr₁.IsUniform := (isUniform_uniformSharp _ _ _ _).inclusion _
  let corr₂ : Symbol n V V (-K) :=
    Symbol.inclusion (by linarith : m + (-m + (-K)) ≤ -K)
      (uniformSharp p hp (uniformSharp qL hqL rR' hrR') (isUniform_uniformSharp qL hqL rR' hrR'))
  have hcorr₂ : corr₂.IsUniform := (isUniform_uniformSharp _ _ _ _).inclusion _
  let rR : Symbol n V V (-K) := rR' + corr₁ - corr₂
  have hrR : rR.IsUniform := isUniform_sub (hrR'.add hcorr₁) hcorr₂
  have hright_schwartz (u : 𝓢(CoordinateSpace n, V)) :
      p.quantizeUniformCLM hp (qL.quantizeUniformCLM hqL u) = u + rR.quantizeUniformCLM hrR u := by
    have h1 := hleft_schwartz (qR.quantizeUniformCLM hqR u)
    have h2 := hright_schwartz' u
    rw [h2, map_add] at h1
    have h3 := congrArg (p.quantizeUniformCLM hp) h1
    rw [map_add, map_add, h2] at h3
    have hc1 : corr₁.quantizeUniformCLM hcorr₁ u =
        p.quantizeUniformCLM hp (rL.quantizeUniformCLM hrL (qR.quantizeUniformCLM hqR u)) := by
      rw [quantizeUniformCLM_inclusion_apply _ (isUniform_uniformSharp _ _ _ _) hcorr₁,
        quantizeUniformCLM_uniformSharp, quantizeUniformCLM_uniformSharp]
    have hc2 : corr₂.quantizeUniformCLM hcorr₂ u =
        p.quantizeUniformCLM hp (qL.quantizeUniformCLM hqL (rR'.quantizeUniformCLM hrR' u)) := by
      rw [quantizeUniformCLM_inclusion_apply _ (isUniform_uniformSharp _ _ _ _) hcorr₂,
        quantizeUniformCLM_uniformSharp, quantizeUniformCLM_uniformSharp]
    rw [← hc1, ← hc2] at h3
    have hrR_eval : rR.quantizeUniformCLM hrR u =
        rR'.quantizeUniformCLM hrR' u + corr₁.quantizeUniformCLM hcorr₁ u -
          corr₂.quantizeUniformCLM hcorr₂ u := by
      rw [quantizeUniformCLM_sub_apply (hrR'.add hcorr₁) hcorr₂ hrR,
        quantizeUniformCLM_add_apply hrR' hcorr₁]
    rw [hrR_eval, ← add_sub_assoc, ← add_assoc]
    exact eq_sub_of_add_eq h3
  -- Step 5: Lift both Schwartz identities to all Sobolev spaces `H^s` by density.
  refine ⟨qL, hqL, rL, rR, hrL, hrR, fun s u ↦ ?_, fun s u ↦ ?_⟩
  · let LHS : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
      BesselPotentialSpace.inclusion (by linarith : s ≤ s - m - (-m)) ∘L
        kohnNirenbergOpSob (-m) (s - m) qL hqL ∘L kohnNirenbergOpSob m s p hp
    let RHS : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
      ContinuousLinearMap.id ℂ H^{s}(CoordinateSpace n, V) +
        BesselPotentialSpace.inclusion (by linarith : s ≤ s - (-K)) ∘L
          kohnNirenbergOpSob (-K) s rL hrL
    have heq : LHS = RHS :=
      BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun v ↦ by
        apply BesselPotentialSpace.ext
        simp only [LHS, RHS, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_add,
          BesselPotentialSpace.toDistr_inclusion, kohnNirenbergOpSob_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM, hleft_schwartz v, map_add]
    simpa only [LHS, RHS, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_inclusion] using
      congrArg (fun T : H^{s}(CoordinateSpace n, V) →L[ℂ]
        H^{s}(CoordinateSpace n, V) ↦ (T u).toDistr) heq
  · let LHS : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
      BesselPotentialSpace.inclusion (by linarith : s ≤ s - (-m) - m) ∘L
        kohnNirenbergOpSob m (s - (-m)) p hp ∘L kohnNirenbergOpSob (-m) s qL hqL
    let RHS : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
      ContinuousLinearMap.id ℂ H^{s}(CoordinateSpace n, V) +
        BesselPotentialSpace.inclusion (by linarith : s ≤ s - (-K)) ∘L
          kohnNirenbergOpSob (-K) s rR hrR
    have heq : LHS = RHS :=
      BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun v ↦ by
        apply BesselPotentialSpace.ext
        simp only [LHS, RHS, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_add,
          BesselPotentialSpace.toDistr_inclusion, kohnNirenbergOpSob_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM, hright_schwartz v, map_add]
    simpa only [LHS, RHS, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_inclusion] using
      congrArg (fun T : H^{s}(CoordinateSpace n, V) →L[ℂ]
        H^{s}(CoordinateSpace n, V) ↦ (T u).toDistr) heq

end SobolevCalculus

end Symbol

end TauCeti
