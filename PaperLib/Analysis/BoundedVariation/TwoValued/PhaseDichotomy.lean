module

public import PaperLib.Analysis.BoundedVariation.TwoValued.ModicaMortola
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.IntervalLemma
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order Modica--Mortola Phase Dichotomy and Transition Cost

This module develops the foundational definitions, affine pullback identities, unit-interval
phase-deviation dichotomy, and strict transition-cost positivity for the higher-order (`n ≥ 1`)
Modica--Mortola theory on a bounded open interval `(a, b) ⊆ ℝ`:
`G_ε^{0,n}[W; u] = ∫ x in Ioo a b, (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) *`
`(u^(n)(x)) ^ 2`.

## Main declarations

* `TwoValuedBV.higherOrderAdmissibleSet`, `TwoValuedBV.higherOrderAdmissibleSet_def`,
  `TwoValuedBV.mem_higherOrderAdmissibleSet`: the whole-line `W^{n,2}_loc(ℝ)` transition class
  `𝒜ⁿ(ℝ)` of functions equal to `1` on `(T, ∞)` and `-1` on `(-∞, -T)` for some `T > 0`.
* `TwoValuedBV.higherOrderTransitionIntegrand`, `TwoValuedBV.higherOrderTransitionIntegrand_def`,
`TwoValuedBV.higherOrderTransitionIntegrand_apply`,
  `TwoValuedBV.higherOrderTransitionIntegrand_nonneg`,
  `TwoValuedBV.higherOrderTransitionCost`, `TwoValuedBV.higherOrderTransitionCost_def`,
`TwoValuedBV.bddBelow_higherOrderTransitionCost_image`,
  `TwoValuedBV.higherOrderTransitionCost_nonneg`:
  the whole-line transition integrand and optimal transition cost `c_W^{0,n}`.
* `TwoValuedBV.higherOrderModicaMortolaEnergy`, `TwoValuedBV.higherOrderModicaMortolaEnergy_def`,
  `TwoValuedBV.integrableOn_W_value_wkp`, `TwoValuedBV.integrableOn_partialIter_sq`,
  `TwoValuedBV.integrableOn_higherOrderModicaMortolaEnergy`,
  `TwoValuedBV.higherOrderModicaMortolaEnergy_nonneg`: the `n`-th order Modica--Mortola energy on
  `Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n`, with componentwise integrability (`1 ≤ n`, continuous `W`)
  and nonnegativity.
* `TwoValuedBV.exists_wkp_affine_pullback_Ioo`: affine rescaling of `W^{n,2}` functions between open
  intervals with exact energy scaling identity.
* `TwoValuedBV.unitInterval_phase_dichotomy`: unit-interval `(-1, 1)` phase-deviation dichotomy
  showing
  any `v ∈ W^{n,2}(-1, 1)` deviating by at least `η ∈ (0, 1)` from both `1` and `-1` has energy
  at least `c₀(n, W, η) > 0`.
* `TwoValuedBV.smoothPhaseTransition`, `TwoValuedBV.smoothPhaseTransition_def`,
  `TwoValuedBV.smoothPhaseTransition_apply`, `TwoValuedBV.contDiff_smoothPhaseTransition`,
  `TwoValuedBV.smoothPhaseTransition_of_le_neg_one`, `TwoValuedBV.smoothPhaseTransition_of_one_le`,
`TwoValuedBV.smoothPhaseTransition_mem_Icc`: smooth `C^∞` `[-1, 1]` transition profile from `-1` on
  `(-∞, -1]` to `1` on `[1, ∞)`.
* `TwoValuedBV.higherOrderAdmissibleSet_nonempty`,
  `TwoValuedBV.integrable_higherOrderTransitionIntegrand_of_mem`,
  `TwoValuedBV.higherOrderTransitionCost_pos`: nonemptiness of `𝒜ⁿ(ℝ)` and strict positivity
  `0 < c_W^{0,n}` for double-well potentials with tail lower bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open intervalIntegral HigherGagliardoNirenberg OneDimensionalSobolev TauCeti
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace TwoValuedBV

/-! ### 1. Admissible transition class, transition cost, and higher-order energy -/

section Definitions

/-- The admissible transition class `𝒜ⁿ(ℝ)` of functions `f ∈ W^{n,2}_loc(ℝ)` equal to `1`
for `x > T` and `-1` for `x < -T` for some `T > 0`. -/
def higherOrderAdmissibleSet (n : ℕ) : Set (ℝ → ℝ) :=
  { f : ℝ → ℝ |
    MemWkpLoc n 2 f ∧ ∃ T > (0 : ℝ), (∀ x > T, f x = 1) ∧ (∀ x < -T, f x = -1) }

/-- Unfolding identity for `higherOrderAdmissibleSet`. -/
theorem higherOrderAdmissibleSet_def (n : ℕ) :
    higherOrderAdmissibleSet n =
      { f : ℝ → ℝ |
        MemWkpLoc n 2 f ∧ ∃ T > (0 : ℝ), (∀ x > T, f x = 1) ∧ (∀ x < -T, f x = -1) } := by
  rfl

/-- Membership characterization for `higherOrderAdmissibleSet`. -/
@[simp, grind =]
theorem mem_higherOrderAdmissibleSet {n : ℕ} {f : ℝ → ℝ} :
    f ∈ higherOrderAdmissibleSet n ↔
      MemWkpLoc n 2 f ∧ ∃ T > (0 : ℝ), (∀ x > T, f x = 1) ∧ (∀ x < -T, f x = -1) := by
  rfl

/-- Whole-line `n`-th order transition integrand `W (f x) + (weakDerivLoc n 2 n f x) ^ 2`. -/
def higherOrderTransitionIntegrand (W : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  W (f x) + (weakDerivLoc n 2 n f x) ^ 2

/-- Unfolding identity for `higherOrderTransitionIntegrand`. -/
theorem higherOrderTransitionIntegrand_def (W : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    higherOrderTransitionIntegrand W n f x =
      W (f x) + (weakDerivLoc n 2 n f x) ^ 2 := by
  rfl

/-- Evaluation of `higherOrderTransitionIntegrand`. -/
@[simp, grind =]
theorem higherOrderTransitionIntegrand_apply (W : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    higherOrderTransitionIntegrand W n f x =
      W (f x) + (weakDerivLoc n 2 n f x) ^ 2 := by
  rfl

/-- Nonnegativity of `higherOrderTransitionIntegrand` when `0 ≤ W`. -/
theorem higherOrderTransitionIntegrand_nonneg {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t)
    (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ higherOrderTransitionIntegrand W n f x :=
  add_nonneg (hW (f x)) (sq_nonneg _)

/-- Optimal `n`-th order transition cost `c_W^{0,n}` defined as the infimum of whole-line
transition energies over `higherOrderAdmissibleSet n`. -/
def higherOrderTransitionCost (W : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun f ↦ ∫ x : ℝ, higherOrderTransitionIntegrand W n f x) '' higherOrderAdmissibleSet n)

/-- Unfolding identity for `higherOrderTransitionCost`. -/
theorem higherOrderTransitionCost_def (W : ℝ → ℝ) (n : ℕ) :
    higherOrderTransitionCost W n =
      sInf ((fun f ↦ ∫ x : ℝ, higherOrderTransitionIntegrand W n f x) ''
        higherOrderAdmissibleSet n) := by
  rfl

/-- When `0 ≤ W`, the set of whole-line transition energies over `higherOrderAdmissibleSet n` is
bounded below by `0`. -/
theorem bddBelow_higherOrderTransitionCost_image {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (n : ℕ) :
    BddBelow
      ((fun f ↦ ∫ x : ℝ, higherOrderTransitionIntegrand W n f x) ''
        higherOrderAdmissibleSet n) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact integral_nonneg (higherOrderTransitionIntegrand_nonneg hW n f)⟩

/-- Nonnegativity of `higherOrderTransitionCost W n` when `0 ≤ W`. -/
theorem higherOrderTransitionCost_nonneg {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (n : ℕ) :
    0 ≤ higherOrderTransitionCost W n :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦
    hy ▸ integral_nonneg (higherOrderTransitionIntegrand_nonneg hW n _)

/-- The `n`-th order Modica--Mortola energy `G_ε^{0,n}[W; u]` on `(a, b)` for
`u ∈ W^{n,2}(a, b)`. -/
def higherOrderModicaMortolaEnergy (ε : ℝ) (W : ℝ → ℝ) (n : ℕ) (a b : ℝ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) : ℝ :=
  ∫ x in Ioo a b,
    (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2

/-- Unfolding identity for `higherOrderModicaMortolaEnergy`. -/
theorem higherOrderModicaMortolaEnergy_def (ε : ℝ) (W : ℝ → ℝ) (n : ℕ) (a b : ℝ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) :
    higherOrderModicaMortolaEnergy ε W n a b u =
      ∫ x in Ioo a b,
        (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2 := by
  rfl

/-- Integrability of `x ↦ W (Wkp.value n u x)` on `(a, b)` when `a < b`, `1 ≤ n`, and `W` is
continuous. -/
theorem integrableOn_W_value_wkp {a b : ℝ} (hab : a < b) {W : ℝ → ℝ} (hW : Continuous W)
    {n : ℕ} (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) :
    IntegrableOn (fun x ↦ W (Wkp.value n u x)) (Ioo a b) volume := by
  obtain ⟨g, hgCD, hgae, -, -⟩ := exists_contDiff_representative_of_wkp_interval hab hn u
  have hval : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g := by
    simpa only [iteratedDeriv_zero, partialIter_zero] using (hgae 0 hn).symm
  exact ((hW.comp hgCD.continuous).continuousOn.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun_ae (hval.symm.mono fun _ hx ↦ by dsimp only; exact congrArg W hx)

/-- Integrability of the squared top weak derivative `(partialIter n n le_rfl u x) ^ 2` on
`(a, b)`. -/
theorem integrableOn_partialIter_sq {a b : ℝ} {n : ℕ}
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) :
    IntegrableOn (fun x ↦ (partialIter n n le_rfl u x) ^ 2) (Ioo a b) volume := by
  have h2 : MemLp (partialIter n n le_rfl u) 2 (volume.restrict (Ioo a b)) := by
    simpa only [Opens.coe_mk] using Lp.memLp (partialIter n n le_rfl u)
  rw [IntegrableOn]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2

/-- Integrability of the `n`-th order Modica--Mortola integrand on `(a, b)` when `1 ≤ n` and `W`
is continuous. -/
theorem integrableOn_higherOrderModicaMortolaEnergy (ε : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) :
    IntegrableOn
      (fun x ↦
        (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2)
      (Ioo a b) volume := by
  rcases le_or_gt b a with hba | hab
  · have hzero : volume.restrict (Ioo a b) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Ioo_eq_empty_of_le hba, measure_empty])
    exact integrable_zero_measure.mono_measure (le_of_eq hzero)
  · exact ((integrableOn_W_value_wkp hab hW hn u).const_mul (1 / ε)).add
      ((integrableOn_partialIter_sq u).const_mul (ε ^ (2 * n - 1)))

/-- Nonnegativity of `higherOrderModicaMortolaEnergy` when `0 ≤ ε` and `0 ≤ W`. -/
theorem higherOrderModicaMortolaEnergy_nonneg {ε : ℝ} (hε : 0 ≤ ε) {W : ℝ → ℝ}
    (hW : ∀ t, 0 ≤ W t) (n : ℕ) (a b : ℝ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) :
    0 ≤ higherOrderModicaMortolaEnergy ε W n a b u := by
  rw [higherOrderModicaMortolaEnergy_def]
  exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    add_nonneg (mul_nonneg (one_div_nonneg.mpr hε) (hW _))
      (mul_nonneg (pow_nonneg hε _) (sq_nonneg _))

end Definitions

/-! ### 2. Affine rescaling helpers and unit-interval phase dichotomy -/

section Dichotomy

private lemma qmp_affine_Ioo {s c a₀ b₀ : ℝ} (hs : 0 < s) :
    QuasiMeasurePreserving (fun y : ℝ ↦ s * y + c)
      (volume.restrict (Ioo a₀ b₀)) (volume.restrict (Ioo (s * a₀ + c) (s * b₀ + c))) := by
  have hm : Measurable (fun y : ℝ ↦ s * y + c) := (measurable_const_mul s).add_const c
  refine QuasiMeasurePreserving.of_map_le_smul hm (C := ENNReal.ofReal |s⁻¹|)
    (Measure.le_iff.2 fun A hA ↦ ?_)
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), smul_apply,
    Measure.restrict_apply hA]
  have hsub : (fun y : ℝ ↦ s * y + c) ⁻¹' A ∩ Ioo a₀ b₀ ⊆
      (fun y : ℝ ↦ s * y + c) ⁻¹' (A ∩ Ioo (s * a₀ + c) (s * b₀ + c)) := by
    rintro y ⟨hyA, hy1, hy2⟩; exact ⟨hyA, by nlinarith, by nlinarith⟩
  have hmap_vol : Measure.map (fun x : ℝ ↦ s * x + c) volume = ENNReal.ofReal |s⁻¹| • volume := by
    rw [show (fun x : ℝ ↦ s * x + c) = (· + c) ∘ (s • ·) from funext fun x ↦ by
        simp [smul_eq_mul],
      ← Measure.map_map (measurable_add_const c) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne',
      Measure.map_smul _ (measurable_add_const c).aemeasurable, map_add_right_eq_self]
    simp
  calc
    volume ((fun y : ℝ ↦ s * y + c) ⁻¹' A ∩ Ioo a₀ b₀)
        ≤ volume ((fun y : ℝ ↦ s * y + c) ⁻¹' (A ∩ Ioo (s * a₀ + c) (s * b₀ + c))) :=
          measure_mono hsub
    _ = Measure.map (fun y : ℝ ↦ s * y + c) volume (A ∩ Ioo (s * a₀ + c) (s * b₀ + c)) :=
          (Measure.map_apply hm (hA.inter isOpen_Ioo.measurableSet)).symm
    _ = ENNReal.ofReal |s⁻¹| * volume (A ∩ Ioo (s * a₀ + c) (s * b₀ + c)) := by
          rw [hmap_vol, smul_apply, smul_eq_mul]

private lemma setIntegral_comp_affine_Ioo {s c a₀ b₀ : ℝ} (hs : 0 < s) (hle : a₀ ≤ b₀)
    (f : ℝ → ℝ) :
    ∫ y in Ioo a₀ b₀, f (s * y + c) = s⁻¹ * ∫ x in Ioo (s * a₀ + c) (s * b₀ + c), f x := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := a₀) (b := b₀)
    (fun z ↦ f (z + c)) hs.ne'
  have h2 := intervalIntegral.integral_comp_add_right (a := s * a₀) (b := s * b₀) f c
  rw [h2, smul_eq_mul, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le (by nlinarith : s * a₀ + c ≤ s * b₀ + c),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h1
  exact h1

/-- Affine pullback of `u ∈ W^{n,2}(a, b)` from a subinterval `(a', b') ⊆ (a, b)` to `(a₀, b₀)`,
together with the pulled-back representative identity and exact `n`-th order energy scaling law. -/
theorem exists_wkp_affine_pullback_Ioo {a b a₀ b₀ a' b' : ℝ} (ha₀b₀ : a₀ < b₀)
    (ha'b' : a' < b') (hsub : Ioo a' b' ⊆ Ioo a b) {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ}
    (hW : Continuous W) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) {g : ℝ → ℝ}
    (hgae : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    ∃ v : Wkp volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 n,
      (Wkp.value n v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a₀ b₀)]
        (fun y ↦ g (((b' - a') / (b₀ - a₀)) * y + (a' * b₀ - b' * a₀) / (b₀ - a₀))) ∧
      ∫ y in Ioo a₀ b₀, W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2 =
        ((b' - a') / (b₀ - a₀))⁻¹ * (∫ x in Ioo a' b', W (Wkp.value n u x)) +
          ((b' - a') / (b₀ - a₀)) ^ (2 * n - 1) *
            ∫ x in Ioo a' b', (partialIter n n le_rfl u x) ^ 2 := by
  let s : ℝ := (b' - a') / (b₀ - a₀)
  let c : ℝ := (a' * b₀ - b' * a₀) / (b₀ - a₀)
  have hden : b₀ - a₀ ≠ 0 := (sub_pos.mpr ha₀b₀).ne'
  have hs : 0 < s := div_pos (sub_pos.mpr ha'b') (sub_pos.mpr ha₀b₀)
  have ha' : s * a₀ + c = a' := by dsimp [s, c]; field_simp [hden]; ring
  have hb' : s * b₀ + c = b' := by dsimp [s, c]; field_simp [hden]; ring
  have hmaps : MapsTo (fun y : ℝ ↦ s * y + c) (⟨Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ)
      (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) := fun y hy ↦
    hsub ⟨by nlinarith [hy.1, ha'], by nlinarith [hy.2, hb']⟩
  obtain ⟨v, hv⟩ := exists_comp_affine_of_wkp n hs.ne' c hmaps u
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ s * y + c)
      (volume.restrict (Ioo a₀ b₀)) (volume.restrict (Ioo a' b')) := by
    rw [← ha', ← hb']; exact qmp_affine_Ioo hs
  have hv0 : (Wkp.value n v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a₀ b₀)]
      fun y ↦ Wkp.value n u (s * y + c) := by
    simpa only [Opens.coe_mk, partialIter_zero, pow_zero, one_mul] using hv 0 (Nat.zero_le n)
  have hvg : (Wkp.value n v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a₀ b₀)] fun y ↦ g (s * y + c) :=
    hv0.trans (hqmp.ae (ae_restrict_of_ae_restrict_of_subset hsub hgae))
  have hvn : (partialIter n n le_rfl v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a₀ b₀)]
      fun y ↦ s ^ n * partialIter n n le_rfl u (s * y + c) := hv n le_rfl
  have hW_eq : ∫ y in Ioo a₀ b₀, W (Wkp.value n v y) =
      s⁻¹ * ∫ x in Ioo a' b', W (Wkp.value n u x) := by
    have hW_ae : ∀ᵐ y ∂volume, y ∈ Ioo a₀ b₀ →
        W (Wkp.value n v y) = W (Wkp.value n u (s * y + c)) :=
      (ae_restrict_iff' measurableSet_Ioo).mp (hv0.fun_comp W)
    rw [setIntegral_congr_ae measurableSet_Ioo hW_ae, ← ha', ← hb']
    exact setIntegral_comp_affine_Ioo hs ha₀b₀.le (fun x ↦ W (Wkp.value n u x))
  have hD_eq : ∫ y in Ioo a₀ b₀, (partialIter n n le_rfl v y) ^ 2 =
      s ^ (2 * n - 1) * ∫ x in Ioo a' b', (partialIter n n le_rfl u x) ^ 2 := by
    have hcongr : ∫ y in Ioo a₀ b₀, (partialIter n n le_rfl v y) ^ 2 =
        ∫ y in Ioo a₀ b₀, s ^ (2 * n) * (partialIter n n le_rfl u (s * y + c)) ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
      filter_upwards [hvn] with y hy; rw [hy, mul_pow, ← pow_mul, mul_comm n 2]
    rw [hcongr, MeasureTheory.integral_const_mul, ← ha', ← hb',
      setIntegral_comp_affine_Ioo hs ha₀b₀.le (fun x ↦ (partialIter n n le_rfl u x) ^ 2),
      ha', hb', ← mul_assoc]
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    have hs_pow : s ^ (2 * n) * s⁻¹ = s ^ (2 * n - 1) := by
      nth_rw 1 [h2n]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    rw [hs_pow]
  refine ⟨v, hvg, ?_⟩
  rw [integral_add (integrableOn_W_value_wkp ha₀b₀ hW hn v) (integrableOn_partialIter_sq v),
    hW_eq, hD_eq]

private lemma contDiff_poly_eval (P : Polynomial ℝ) (m : ℕ∞ω) :
    ContDiff ℝ m (fun x ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.add hQ
  | monomial k a =>
      simpa only [Polynomial.eval_monomial] using
        (by fun_prop : ContDiff ℝ m fun x : ℝ ↦ a * x ^ k)

private def polyOfFin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Polynomial ℝ :=
  (Polynomial.degreeLT ℝ n).subtype.comp (Polynomial.degreeLTEquiv ℝ n).symm.toLinearMap

private def polyToC0L (n : ℕ) : (Fin n → ℝ) →L[ℝ] C(Icc (-1 / 2 : ℝ) (1 / 2), ℝ) :=
  let L : (Fin n → ℝ) →ₗ[ℝ] C(Icc (-1 / 2 : ℝ) (1 / 2), ℝ) :=
    { toFun := fun c ↦
        ⟨fun x ↦ (polyOfFin n c).eval x.1,
          (contDiff_poly_eval (polyOfFin n c) 0).continuous.comp continuous_subtype_val⟩
      map_add' := fun c₁ c₂ ↦ by ext x; simp [polyOfFin]
      map_smul' := fun a c ↦ by ext x; simp [polyOfFin] }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma polyToC0L_apply (n : ℕ) (c : Fin n → ℝ) (x : Icc (-1 / 2 : ℝ) (1 / 2)) :
    polyToC0L n c x = (polyOfFin n c).eval x.1 :=
  rfl

private lemma polyToC0L_injective (n : ℕ) : Function.Injective (polyToC0L n) := by
  intro c₁ c₂ h
  have hsub : polyToC0L n (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
  have hroot : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), (polyOfFin n (c₁ - c₂)).IsRoot x := fun x hx ↦ by
    have := DFunLike.congr_fun hsub ⟨x, Ioo_subset_Icc_self hx⟩
    simpa only [polyToC0L_apply, ContinuousMap.zero_apply, Polynomial.IsRoot.def] using this
  have hP0 : polyOfFin n (c₁ - c₂) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite (by norm_num)).mono hroot)
  exact sub_eq_zero.mp ((Subtype.coe_injective.comp (Polynomial.degreeLTEquiv ℝ n).symm.injective)
    (hP0.trans (map_zero (polyOfFin n)).symm))

private lemma exists_polyToC0L_norm_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ α₀ > (0 : ℝ), ∀ c : Fin n → ℝ, α₀ * ‖c‖ ≤ ‖polyToC0L n c‖ := by
  have hS_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := ⟨fun _ ↦ 1, by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]⟩
  obtain ⟨c₀, hc₀S, hc₀min⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS_ne
    (continuous_norm.comp (polyToC0L n).continuous).continuousOn
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hc₀S; norm_num at hc₀S
  have hα_pos : 0 < ‖polyToC0L n c₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ hc₀_ne (polyToC0L_injective n (h0.trans (map_zero _).symm))
  refine ⟨‖polyToC0L n c₀‖, hα_pos, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmin : ‖polyToC0L n c₀‖ ≤ ‖polyToC0L n (‖c‖⁻¹ • c)‖ := hc₀min (by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hcnorm.ne'])
    rw [map_smul, norm_smul, norm_inv, norm_norm] at hmin
    calc
      ‖polyToC0L n c₀‖ * ‖c‖ ≤ (‖c‖⁻¹ * ‖polyToC0L n c‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right hmin hcnorm.le
      _ = ‖polyToC0L n c‖ := by field_simp [hcnorm.ne']

private lemma norm_polyToC0L_le_of_Ioo {n : ℕ} {c : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), |(polyOfFin n c).eval y| ≤ C) :
    ‖polyToC0L n c‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, polyToC0L_apply]
  have hcl : x.1 ∈ closure (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    rw [closure_Ioo (by norm_num)]; exact x.2
  have hcont : Continuous fun y ↦ |(polyOfFin n c).eval y| :=
    (contDiff_poly_eval (polyOfFin n c) 0).continuous.abs
  exact (isClosed_Iic.preimage hcont).closure_subset_iff.mpr hle hcl

private lemma norm_one_Icc_half : ‖(1 : C(Icc (-1 / 2 : ℝ) (1 / 2), ℝ))‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa using ContinuousMap.norm_coe_le_norm (1 : C(Icc (-1 / 2 : ℝ) (1 / 2), ℝ))
    ⟨0, by norm_num, by norm_num⟩

private lemma exists_poly_sphere_measure_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ m₁ > (0 : ℝ), ∀ c : Fin n → ℝ, ‖polyToC0L n c‖ = 1 →
      2 * m₁ ≤ volume.real {y ∈ Ioo (-1 / 2 : ℝ) (1 / 2) | 1 / 2 ≤ |(polyOfFin n c).eval y|} := by
  obtain ⟨α₀, hα₀, hα_bd⟩ := exists_polyToC0L_norm_lower_bound hn
  let S₁ : Set (Fin n → ℝ) := {c | ‖polyToC0L n c‖ = 1}
  have hS₁_cpt : IsCompact S₁ := (isCompact_closedBall (0 : Fin n → ℝ) α₀⁻¹).of_isClosed_subset
    (isClosed_singleton.preimage (continuous_norm.comp (polyToC0L n).continuous)) fun c hc ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hα₀]
      have h1 := hα_bd c; rw [show ‖polyToC0L n c‖ = 1 from hc] at h1; linarith
  let c₁ : Fin n → ℝ := Polynomial.degreeLTEquiv ℝ n
    ⟨1, Polynomial.mem_degreeLT.2 (by rw [Polynomial.degree_one]; exact_mod_cast hn)⟩
  have hS₁_ne : S₁.Nonempty := ⟨c₁, by
    change ‖polyToC0L n c₁‖ = 1
    have hP1 : polyOfFin n c₁ = 1 := by simp [polyOfFin, c₁]
    have h1 : polyToC0L n c₁ = 1 := by ext x; simp [polyToC0L_apply, hP1]
    rw [h1, norm_one_Icc_half]⟩
  let Φ₁ : (Fin n → ℝ) → ℝ := fun c ↦
    ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), max (|(polyOfFin n c).eval y| - 1 / 2) 0
  have h_int : ∀ c, IntegrableOn (fun y ↦ max (|(polyOfFin n c).eval y| - 1 / 2) 0)
      (Ioo (-1 / 2 : ℝ) (1 / 2)) volume := fun c ↦
    (((contDiff_poly_eval (polyOfFin n c) 0).continuous.abs.sub continuous_const).max
      continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hΦ₁_lip : LipschitzWith ‖polyToC0L n‖₊ Φ₁ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, coe_nnNorm, show Φ₁ a - Φ₁ b = ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2),
      (max (|(polyOfFin n a).eval y| - 1 / 2) 0 - max (|(polyOfFin n b).eval y| - 1 / 2) 0) from
      (integral_sub (h_int a) (h_int b)).symm, ← Real.norm_eq_abs]
    have hpt : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        ‖max (|(polyOfFin n a).eval y| - 1 / 2) 0 -
          max (|(polyOfFin n b).eval y| - 1 / 2) 0‖ ≤ ‖polyToC0L n‖ * ‖a - b‖ := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |max (|(polyOfFin n a).eval y| - 1 / 2) 0 -
          max (|(polyOfFin n b).eval y| - 1 / 2) 0| ≤
          |(|(polyOfFin n a).eval y| - |(polyOfFin n b).eval y|)| :=
        (abs_max_sub_max_le_max (|(polyOfFin n a).eval y| - 1 / 2) 0
          (|(polyOfFin n b).eval y| - 1 / 2) 0).trans_eq (by
            rw [sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_left (abs_nonneg _)])
      have h3 : |(polyOfFin n a).eval y - (polyOfFin n b).eval y| =
          ‖(polyToC0L n (a - b)) ⟨y, Ioo_subset_Icc_self hy⟩‖ := by
        simp [polyToC0L_apply, polyOfFin, Real.norm_eq_abs]
      exact h1.trans ((abs_abs_sub_abs_le_abs_sub _ _).trans (h3 ▸
        ((ContinuousMap.norm_coe_le_norm (polyToC0L n (a - b)) ⟨y, Ioo_subset_Icc_self hy⟩).trans
          ((polyToC0L n).le_opNorm (a - b)))))
    exact (norm_setIntegral_le_of_norm_le_const (by simp) hpt).trans (by
      simp [Measure.real, Real.volume_Ioo]; norm_num)
  obtain ⟨cm, hcmS, hcm_min⟩ := hS₁_cpt.exists_isMinOn hS₁_ne hΦ₁_lip.continuous.continuousOn
  have hm₁_pos : 0 < Φ₁ cm := by
    have hnn : 0 ≤ Φ₁ cm := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hcont_f : Continuous (fun y ↦ max (|(polyOfFin n cm).eval y| - 1 / 2) 0) :=
      ((contDiff_poly_eval (polyOfFin n cm) 0).continuous.abs.sub continuous_const).max
        continuous_const
    have hnn_ae : ∀ᵐ y ∂volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)),
        0 ≤ max (|(polyOfFin n cm).eval y| - 1 / 2) 0 :=
      Eventually.of_forall fun _ ↦ le_max_right _ _
    have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn_ae (h_int cm)).mp h0.symm
    have heq0 : EqOn (fun y ↦ max (|(polyOfFin n cm).eval y| - 1 / 2) 0) 0
        (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioo hcont_f.continuousOn continuousOn_const
    have hnorm_le : ‖polyToC0L n cm‖ ≤ 1 / 2 := norm_polyToC0L_le_of_Ioo (by norm_num) fun y hy ↦ by
      have hy0 : max (|(polyOfFin n cm).eval y| - 1 / 2) 0 = 0 := heq0 hy
      linarith [le_max_left (|(polyOfFin n cm).eval y| - 1 / 2) 0]
    linarith [show ‖polyToC0L n cm‖ = 1 from hcmS]
  refine ⟨Φ₁ cm, hm₁_pos, fun c hc ↦ ?_⟩
  let A : Set ℝ := {y ∈ Ioo (-1 / 2 : ℝ) (1 / 2) | 1 / 2 ≤ |(polyOfFin n c).eval y|}
  have hA_meas : MeasurableSet A := measurableSet_Ioo.inter
    (isClosed_Ici.preimage (contDiff_poly_eval (polyOfFin n c) 0).continuous.abs).measurableSet
  have hA_sub : A ⊆ Ioo (-1 / 2 : ℝ) (1 / 2) := fun _ hy ↦ hy.1
  have hA_fin : volume A < ⊤ := (measure_mono hA_sub).trans_lt (by simp [Real.volume_Ioo])
  have h_split : Φ₁ c = ∫ y in A, max (|(polyOfFin n c).eval y| - 1 / 2) 0 := by
    have hcongr : Φ₁ c = ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2),
        A.indicator (fun y ↦ max (|(polyOfFin n c).eval y| - 1 / 2) 0) y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA]
      · rw [indicator_of_notMem hyA]
        refine max_eq_right ?_
        have hlt : |(polyOfFin n c).eval y| < 1 / 2 :=
          by_contradiction fun hge ↦ hyA ⟨hy, not_lt.mp hge⟩
        linarith
    rw [hcongr, setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub]
  have h_bound : ∫ y in A, max (|(polyOfFin n c).eval y| - 1 / 2) 0 ≤ (1 / 2) * volume.real A := by
    rw [← show ∫ _ in A, (1 / 2 : ℝ) = (1 / 2) * volume.real A by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on ((h_int c).mono_set hA_sub) (integrableOn_const hA_fin.ne) hA_meas
      fun y hy ↦ max_le ?_ (by norm_num)
    have hcoe := ContinuousMap.norm_coe_le_norm (polyToC0L n c) ⟨y, Ioo_subset_Icc_self hy.1⟩
    rw [Real.norm_eq_abs, polyToC0L_apply, hc] at hcoe; linarith
  have hcm_le : Φ₁ cm ≤ Φ₁ c := hcm_min hc
  dsimp only [A] at h_split h_bound
  linarith

private lemma exists_poly_well_min {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    {R η : ℝ} (hR : 1 < R) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ m₂ > (0 : ℝ), ∀ c : Fin n → ℝ,
      ‖polyToC0L n c‖ ≤ 2 * (R + 1) →
      η / 2 ≤ ‖polyToC0L n c - 1‖ →
      η / 2 ≤ ‖polyToC0L n c + 1‖ →
      m₂ ≤ ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W ((polyOfFin n c).eval y) := by
  obtain ⟨α₀, hα₀, hα_bd⟩ := exists_polyToC0L_norm_lower_bound hn
  let K₂ : Set (Fin n → ℝ) := {c | ‖polyToC0L n c‖ ≤ 2 * (R + 1) ∧
    η / 2 ≤ ‖polyToC0L n c - 1‖ ∧ η / 2 ≤ ‖polyToC0L n c + 1‖}
  have hK₂_closed : IsClosed K₂ :=
    (isClosed_Iic.preimage (by fun_prop : Continuous fun c ↦ ‖polyToC0L n c‖)).inter
      ((isClosed_Ici.preimage (by fun_prop : Continuous fun c ↦ ‖polyToC0L n c - 1‖)).inter
        (isClosed_Ici.preimage (by fun_prop : Continuous fun c ↦ ‖polyToC0L n c + 1‖)))
  have hK₂_cpt : IsCompact K₂ :=
    (isCompact_closedBall (0 : Fin n → ℝ) ((2 * (R + 1)) / α₀)).of_isClosed_subset hK₂_closed
      fun c hc ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_div_iff₀ hα₀).mpr (by linarith [hα_bd c, hc.1])
  have hK₂_ne : K₂.Nonempty := ⟨0, ⟨by simp only [map_zero, norm_zero]; positivity,
    by simp [norm_one_Icc_half]; linarith, by simp [norm_one_Icc_half]; linarith⟩⟩
  let Φ₂ : (Fin n → ℝ) → ℝ := fun c ↦
    ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W ((polyOfFin n c).eval y)
  have h_int : ∀ c, IntegrableOn (fun y ↦ W ((polyOfFin n c).eval y))
      (Ioo (-1 / 2 : ℝ) (1 / 2)) volume := fun c ↦
    (hW.continuous.comp
      (contDiff_poly_eval (polyOfFin n c) 0).continuous).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hΦ₂_cont : ContinuousOn Φ₂ K₂ := by
    rw [Metric.continuousOn_iff]; intro c hc ε hε
    obtain ⟨δ, hδ, hWδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := -(2 * (R + 1))) (b := 2 * (R + 1))).uniformContinuousOn_of_continuous
        hW.continuous.continuousOn) (ε / 2) (half_pos hε)
    refine ⟨δ / (‖polyToC0L n‖ + 1), div_pos hδ (by positivity), fun c' hc' hdist ↦ ?_⟩
    rw [Real.dist_eq, show Φ₂ c' - Φ₂ c = ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2),
      (W ((polyOfFin n c').eval y) - W ((polyOfFin n c).eval y)) from
      (integral_sub (h_int c') (h_int c)).symm, ← Real.norm_eq_abs]
    have hpt : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        ‖W ((polyOfFin n c').eval y) - W ((polyOfFin n c).eval y)‖ ≤ ε / 2 := fun y hy ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      have hy_cc : y ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Icc_self hy
      have hbd : ∀ d ∈ K₂, (polyOfFin n d).eval y ∈ Icc (-(2 * (R + 1))) (2 * (R + 1)) :=
        fun d hd ↦ by
          have hcoe : |(polyOfFin n d).eval y| ≤ ‖polyToC0L n d‖ := by
            simpa only [polyToC0L_apply, Real.norm_eq_abs] using
              ContinuousMap.norm_coe_le_norm (polyToC0L n d) ⟨y, hy_cc⟩
          exact abs_le.mp (hcoe.trans hd.1)
      have h1 : dist ((polyOfFin n c').eval y) ((polyOfFin n c).eval y) ≤
          ‖polyToC0L n‖ * dist c' c := by
        rw [Real.dist_eq, ← Real.norm_eq_abs, dist_eq_norm]
        have hcoe : |(polyOfFin n (c' - c)).eval y| ≤ ‖polyToC0L n (c' - c)‖ := by
          simpa only [polyToC0L_apply, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (polyToC0L n (c' - c)) ⟨y, hy_cc⟩
        have hsub : (polyOfFin n (c' - c)).eval y =
            (polyOfFin n c').eval y - (polyOfFin n c).eval y := by
          simp [polyOfFin]
        rw [hsub] at hcoe
        exact hcoe.trans ((polyToC0L n).le_opNorm (c' - c))
      have h2 : ‖polyToC0L n‖ * dist c' c < δ := by
        have h3 : ‖polyToC0L n‖ * (δ / (‖polyToC0L n‖ + 1)) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        rcases eq_or_lt_of_le (norm_nonneg (polyToC0L n)) with h0 | hpos
        · rw [← h0, zero_mul]; exact hδ
        · exact (mul_lt_mul_of_pos_left hdist hpos).trans_le h3
      exact (hWδ _ (hbd c' hc') _ (hbd c hc) (h1.trans_lt h2)).le
    exact (norm_setIntegral_le_of_norm_le_const (by simp) hpt).trans_lt (by
      simp only [Measure.real, Real.volume_Ioo]; norm_num; linarith)
  obtain ⟨cm, hcmK, hcm_min⟩ := hK₂_cpt.exists_isMinOn hK₂_ne hΦ₂_cont
  have hm₂_pos : 0 < Φ₂ cm := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hW.nonneg _) fun h0 ↦ ?_
    have hcont_f : Continuous (fun y ↦ W ((polyOfFin n cm).eval y)) :=
      hW.continuous.comp (contDiff_poly_eval (polyOfFin n cm) 0).continuous
    have heq0 : EqOn (fun y ↦ W ((polyOfFin n cm).eval y)) 0 (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ hW.nonneg _) (h_int cm)).mp h0.symm)
        isOpen_Ioo hcont_f.continuousOn continuousOn_const
    have hval : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        (polyOfFin n cm).eval y = -1 ∨ (polyOfFin n cm).eval y = 1 := fun y hy ↦
      (hW.eq_zero_iff _).mp ((isClosed_singleton.preimage hcont_f).closure_subset_iff.mpr heq0
        (by rw [closure_Ioo (by norm_num)]; exact hy))
    by_cases hneg : ∃ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), (polyOfFin n cm).eval y = -1
    · obtain ⟨y₁, hy₁, hval₁⟩ := hneg
      have h_all : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), (polyOfFin n cm).eval y = -1 := fun y₂ hy₂ ↦
        (hval y₂ hy₂).elim id fun h ↦ False.elim (by
          obtain ⟨y₀, hy₀, hzero⟩ := intermediate_value_uIcc (a := y₁) (b := y₂)
            (f := fun y ↦ (polyOfFin n cm).eval y)
            (contDiff_poly_eval (polyOfFin n cm) 0).continuous.continuousOn
            (show (0 : ℝ) ∈ uIcc ((polyOfFin n cm).eval y₁) ((polyOfFin n cm).eval y₂) from by
              rw [hval₁, h, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num)
          rcases hval y₀ (uIcc_subset_Icc hy₁ hy₂ hy₀) with hz | hz <;> linarith)
      have hnorm : ‖polyToC0L n cm + 1‖ = 0 := le_antisymm
        ((ContinuousMap.norm_le _ le_rfl).mpr fun x ↦ by simp [polyToC0L_apply, h_all x.1 x.2])
        (norm_nonneg _)
      linarith [hcmK.2.2]
    · push Not at hneg
      have h_all : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), (polyOfFin n cm).eval y = 1 :=
        fun y hy ↦ (hval y hy).resolve_left (hneg y hy)
      have hnorm : ‖polyToC0L n cm - 1‖ = 0 := le_antisymm
        ((ContinuousMap.norm_le _ le_rfl).mpr fun x ↦ by simp [polyToC0L_apply, h_all x.1 x.2])
        (norm_nonneg _)
      linarith [hcmK.2.1]
  exact ⟨Φ₂ cm, hm₂_pos, fun c h1 h2 h3 ↦ hcm_min ⟨h1, h2, h3⟩⟩

private lemma unitInterval_phase_dichotomy_half {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ}
    (hW : IsDoubleWellOn W) (hW_tail : HasTailLowerBound W) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ c₁ > (0 : ℝ), ∀ (w : Wkp volume ⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ 2 n) (g : ℝ → ℝ),
      ContinuousOn g (Ioo (-1 / 2 : ℝ) (1 / 2)) →
      g =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))] Wkp.value n w →
      (∃ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), η ≤ |g y - 1|) →
      (∃ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), η ≤ |g y + 1|) →
      c₁ ≤ ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2),
        W (Wkp.value n w y) + (partialIter n n le_rfl w y) ^ 2 := by
  obtain ⟨R, hR, δ₀, hδ₀, htail⟩ := (hasTailLowerBound_iff W).mp hW_tail
  obtain ⟨m₁, hm₁, hm₁_bd⟩ := exists_poly_sphere_measure_lower hn
  obtain ⟨m₂, hm₂, hm₂_bd⟩ := exists_poly_well_min hn hW hR hη₀ hη₁
  obtain ⟨δ₁, hδ₁, hWδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(2 * R + 3)) (b := 2 * R + 3)).uniformContinuousOn_of_continuous
      hW.continuous.continuousOn) (m₂ / 4) (by positivity)
  let τ : ℝ := min (min (δ₁ / 2) 1) (η / 2)
  have hτ_pos : 0 < τ := lt_min (lt_min (half_pos hδ₁) zero_lt_one) (half_pos hη₀)
  let c₁ : ℝ := min (τ ^ 2) (min (2 * m₁ * δ₀) (m₂ / 2))
  refine ⟨c₁, lt_min (sq_pos_of_pos hτ_pos) (lt_min (by positivity) (half_pos hm₂)),
    fun w g hgCont hgae ⟨y₁, hy₁, hdev₁⟩ ⟨y₂, hy₂, hdev₂⟩ ↦ ?_⟩
  obtain ⟨g₀, P, hg₀CD, hPmem, hgae₀, hsubWeak, hPmean⟩ := exists_meanZero_poly_sub hn w
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))] Wkp.value n w := by
    simpa only [iteratedDeriv_zero, partialIter_zero] using hgae₀ 0 hn
  have hEq : EqOn g g₀ (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    Measure.eqOn_open_of_ae_eq (hgae.trans hg₀_ae.symm) isOpen_Ioo hgCont
      hg₀CD.continuous.continuousOn
  let D : ℝ := intervalLpNorm 2 (-1 / 2) (1 / 2) (partialIter n n le_rfl w)
  have hu₀_pt : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), |g₀ y - P.eval y| ≤ D := fun y hy ↦ by
    have : IsFiniteMeasure
        (volume.restrict ((⟨Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      ⟨by simp⟩
    have h1 := abs_iteratedDeriv_le_integral_of_meanZero hn (hg₀CD.sub (contDiff_poly_eval P _))
      hPmean hsubWeak ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hn
      (Ioo_subset_Icc_self hy)
    rw [iteratedDeriv_zero] at h1
    have h2 := integral_abs_le_mul_intervalLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (Lp.memLp (partialIter n n le_rfl w))
    rw [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, Real.one_rpow, one_mul] at h2
    exact h1.trans h2
  have hD_sq : D ^ 2 = ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), (partialIter n n le_rfl w y) ^ 2 := by
    dsimp only [D]
    rw [intervalLpNorm_eq_norm_Lp, ← Lp.integral_norm_sq_eq_norm_sq (partialIter n n le_rfl w)]
    simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs]
  have hsplit : ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2),
      W (Wkp.value n w y) + (partialIter n n le_rfl w y) ^ 2 =
      (∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W (g₀ y)) + D ^ 2 := by
    rw [integral_add (integrableOn_W_value_wkp (by norm_num) hW.continuous hn w)
      (integrableOn_partialIter_sq w), hD_sq]
    congr 1
    exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
      (hg₀_ae.symm.mono fun _ hx ↦ congrArg W hx))
  rw [hsplit]
  have hD_nn : 0 ≤ D ^ 2 := sq_nonneg D
  rcases le_or_gt τ D with hD_ge | hD_lt
  · have hW_nn : 0 ≤ ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W (g₀ y) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hW.nonneg _
    have hsq : τ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hτ_pos.le hD_ge 2
    linarith [min_le_left (τ ^ 2) (min (2 * m₁ * δ₀) (m₂ / 2))]
  · have hdiff_lt : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), |g₀ y - P.eval y| < τ :=
      fun y hy ↦ (hu₀_pt y hy).trans_lt hD_lt
    let c : Fin n → ℝ := Polynomial.degreeLTEquiv ℝ n ⟨P, hPmem⟩
    have hPc : polyOfFin n c = P := by simp [polyOfFin, c]
    have hτ_le_eta : τ ≤ η / 2 := min_le_right _ _
    have hdevP₁ : η / 2 ≤ ‖polyToC0L n c - 1‖ := by
      have h1 : η / 2 ≤ |P.eval y₁ - 1| := by
        have hlt := hdiff_lt y₁ hy₁; rw [← hEq hy₁] at hlt
        have htri : |g y₁ - 1| ≤ |g y₁ - P.eval y₁| + |P.eval y₁ - 1| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (g y₁ - P.eval y₁) (P.eval y₁ - 1)
        linarith
      have hcoe := ContinuousMap.norm_coe_le_norm (polyToC0L n c - 1) ⟨y₁, Ioo_subset_Icc_self hy₁⟩
      rw [ContinuousMap.sub_apply, ContinuousMap.one_apply, polyToC0L_apply, hPc,
        Real.norm_eq_abs] at hcoe
      exact h1.trans hcoe
    have hdevP₂ : η / 2 ≤ ‖polyToC0L n c + 1‖ := by
      have h1 : η / 2 ≤ |P.eval y₂ + 1| := by
        have hlt := hdiff_lt y₂ hy₂; rw [← hEq hy₂] at hlt
        have htri : |g y₂ + 1| ≤ |g y₂ - P.eval y₂| + |P.eval y₂ + 1| := by
          have heq : g y₂ - P.eval y₂ + (P.eval y₂ + 1) = g y₂ + 1 := by ring
          simpa only [heq] using abs_add_le (g y₂ - P.eval y₂) (P.eval y₂ + 1)
        linarith
      have hcoe := ContinuousMap.norm_coe_le_norm (polyToC0L n c + 1) ⟨y₂, Ioo_subset_Icc_self hy₂⟩
      rw [ContinuousMap.add_apply, ContinuousMap.one_apply, polyToC0L_apply, hPc,
        Real.norm_eq_abs] at hcoe
      exact h1.trans hcoe
    have hg₀_int : IntegrableOn (fun y ↦ W (g₀ y)) (Ioo (-1 / 2 : ℝ) (1 / 2)) volume :=
      (hW.continuous.comp hg₀CD.continuous).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hτ_le1 : τ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hτ_lt_delta : τ < δ₁ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)
    rcases le_or_gt ‖polyToC0L n c‖ (2 * (R + 1)) with hP_le | hP_gt
    · have hm₂_le : m₂ ≤ ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W (P.eval y) := by
        simpa only [hPc] using hm₂_bd c hP_le hdevP₁ hdevP₂
      have hP_int : IntegrableOn (fun y ↦ W (P.eval y)) (Ioo (-1 / 2 : ℝ) (1 / 2)) volume :=
        (hW.continuous.comp
          (contDiff_poly_eval P 0).continuous).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hpt_W : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), W (P.eval y) - m₂ / 4 ≤ W (g₀ y) := fun y hy ↦ by
        have hP_abs : |P.eval y| ≤ 2 * (R + 1) := by
          have hcoe := ContinuousMap.norm_coe_le_norm (polyToC0L n c) ⟨y, Ioo_subset_Icc_self hy⟩
          rw [Real.norm_eq_abs, polyToC0L_apply, hPc] at hcoe; exact hcoe.trans hP_le
        have htri : |g₀ y| ≤ |P.eval y| + |g₀ y - P.eval y| := by
          simpa only [add_sub_cancel] using abs_add_le (P.eval y) (g₀ y - P.eval y)
        have hg₀_abs : |g₀ y| ≤ 2 * R + 3 := by linarith [hdiff_lt y hy]
        have hWdiff := hWδ (g₀ y) (abs_le.mp hg₀_abs) (P.eval y) (abs_le.mp (by linarith))
          (by rw [Real.dist_eq]; exact (hdiff_lt y hy).trans hτ_lt_delta)
        rw [Real.dist_eq, abs_sub_lt_iff] at hWdiff; linarith
      have hsub_int : ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), (W (P.eval y) - m₂ / 4) =
          (∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W (P.eval y)) - m₂ / 4 := by
        rw [integral_sub hP_int (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ioo]; norm_num
      have hle_int : (∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W (P.eval y) - m₂ / 4) ≤
          ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), W (g₀ y) :=
        setIntegral_mono_on (hP_int.sub (integrableOn_const (by simp))) hg₀_int
          measurableSet_Ioo hpt_W
      have hc₁_le : c₁ ≤ m₂ / 2 := (min_le_right (τ ^ 2) _).trans (min_le_right (2 * m₁ * δ₀) _)
      linarith
    · let M : ℝ := ‖polyToC0L n c‖
      have hM_pos : 0 < M := by linarith
      let q : Fin n → ℝ := M⁻¹ • c
      have hq_norm : ‖polyToC0L n q‖ = 1 := by
        dsimp only [q]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
          inv_mul_cancel₀ hM_pos.ne']
      let A : Set ℝ := {y ∈ Ioo (-1 / 2 : ℝ) (1 / 2) | 1 / 2 ≤ |(polyOfFin n q).eval y|}
      have hA_meas : MeasurableSet A := measurableSet_Ioo.inter
        (isClosed_Ici.preimage (contDiff_poly_eval (polyOfFin n q) 0).continuous.abs).measurableSet
      have hA_sub : A ⊆ Ioo (-1 / 2 : ℝ) (1 / 2) := fun _ hy ↦ hy.1
      have hA_fin : volume A < ⊤ := (measure_mono hA_sub).trans_lt (by simp [Real.volume_Ioo])
      have hA_tail : ∀ y ∈ A, δ₀ ≤ W (g₀ y) := fun y hy ↦ by
        have hPq : (polyOfFin n q).eval y = M⁻¹ * P.eval y := by
          dsimp only [q]; rw [← hPc, map_smul, Polynomial.eval_smul, smul_eq_mul]
        have hP_ge : R + 1 ≤ |P.eval y| := by
          have h1 : (2 * (R + 1)) * (1 / 2) ≤ M * |(polyOfFin n q).eval y| :=
            mul_le_mul hP_gt.le hy.2 (by norm_num) (by linarith)
          rw [hPq, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), ← mul_assoc,
            mul_inv_cancel₀ hM_pos.ne', one_mul] at h1
          linarith
        have htri : |P.eval y| ≤ |g₀ y| + |g₀ y - P.eval y| := by
          simpa only [add_sub_cancel, abs_sub_comm] using abs_add_le (g₀ y) (P.eval y - g₀ y)
        exact htail (g₀ y) (by linarith [hdiff_lt y hy.1])
      have h1 : 2 * m₁ * δ₀ ≤ ∫ y in A, W (g₀ y) := calc
        2 * m₁ * δ₀ ≤ volume.real A * δ₀ := mul_le_mul_of_nonneg_right (hm₁_bd q hq_norm) hδ₀.le
        _ = ∫ _ in A, δ₀ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in A, W (g₀ y) := setIntegral_mono_on (integrableOn_const hA_fin.ne)
              (hg₀_int.mono_set hA_sub) hA_meas hA_tail
      have h2 := setIntegral_mono_set hg₀_int (Eventually.of_forall fun _ ↦ hW.nonneg _)
        (Eventually.of_forall hA_sub)
      linarith [(min_le_right (τ ^ 2) _).trans (min_le_left (2 * m₁ * δ₀) (m₂ / 2))]

/-- **Unit-Interval Phase-Deviation Dichotomy (`lem:higher-modica-mortola-dichotomy`).**
For `1 ≤ n`, a double-well potential `W` with `HasTailLowerBound W`, and any tolerance `η ∈ (0, 1)`,
there exists `c₀ > 0` depending only on `(n, W, η)` such that every `v ∈ W^{n,2}(-1, 1)` with a
continuous representative `g` deviating by at least `η` from both `1` and `-1` on `(-1, 1)`
satisfies `c₀ ≤ ∫ y in Ioo (-1) 1, W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2`.
-/
theorem unitInterval_phase_dichotomy {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ c₀ > (0 : ℝ), ∀ (v : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 n) (g : ℝ → ℝ),
      ContinuousOn g (Ioo (-1 : ℝ) 1) →
      g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] Wkp.value n v →
      (∃ x ∈ Ioo (-1 : ℝ) 1, η ≤ |g x - 1|) →
      (∃ x ∈ Ioo (-1 : ℝ) 1, η ≤ |g x + 1|) →
      c₀ ≤ ∫ y in Ioo (-1 : ℝ) 1, W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2 := by
  obtain ⟨c₁, hc₁_pos, hc₁_bd⟩ := unitInterval_phase_dichotomy_half hn hW hW_tail hη₀ hη₁
  refine ⟨c₁ / (2 : ℝ) ^ (2 * n - 1), div_pos hc₁_pos (by positivity),
    fun v g hgCont hgae ⟨x₁, hx₁, hx₁_dev⟩ ⟨x₂, hx₂, hx₂_dev⟩ ↦ ?_⟩
  obtain ⟨w, hwg, hE_eq⟩ := exists_wkp_affine_pullback_Ioo (a := -1) (b := 1)
    (a₀ := -1 / 2) (b₀ := 1 / 2) (a' := -1) (b' := 1) (by norm_num) (by norm_num) Subset.rfl hn
    hW.continuous v hgae.symm
  have hscale : (1 - (-1 : ℝ)) / (1 / 2 - (-1 / 2 : ℝ)) = 2 := by norm_num
  have hshift : (-1 * (1 / 2 : ℝ) - 1 * (-1 / 2 : ℝ)) / (1 / 2 - (-1 / 2 : ℝ)) = 0 := by norm_num
  rw [hscale] at hwg hE_eq
  rw [hshift] at hwg
  simp only [add_zero] at hwg hE_eq
  have hg_half_cont : ContinuousOn (fun y : ℝ ↦ g (2 * y)) (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    hgCont.comp (continuous_const_mul 2).continuousOn fun y hy ↦ by
      simp only [mem_Ioo] at hy ⊢; constructor <;> linarith
  have hhalf_bd := hc₁_bd w (fun y ↦ g (2 * y)) hg_half_cont hwg.symm
    ⟨x₁ / 2, by simp only [mem_Ioo] at hx₁ ⊢; constructor <;> linarith,
      by simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hx₁_dev⟩
    ⟨x₂ / 2, by simp only [mem_Ioo] at hx₂ ⊢; constructor <;> linarith,
      by simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hx₂_dev⟩
  have h2_le : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (2 * n - 1) := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
      have h1 : 1 ≤ 2 * n - 1 := by omega
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    linarith [show (2 : ℝ)⁻¹ ≤ 2 by norm_num]
  have hE_le : ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2),
      W (Wkp.value n w y) + (partialIter n n le_rfl w y) ^ 2 ≤
      (2 : ℝ) ^ (2 * n - 1) *
        ∫ x in Ioo (-1 : ℝ) 1, W (Wkp.value n v x) + (partialIter n n le_rfl v x) ^ 2 := by
    rw [hE_eq, integral_add (integrableOn_W_value_wkp (by norm_num) hW.continuous hn v)
      (integrableOn_partialIter_sq v), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h2_le
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hW.nonneg _)) le_rfl
  exact (div_le_iff₀' (by positivity)).mpr (hhalf_bd.trans hE_le)

end Dichotomy

/-! ### 3. Smooth transition profile and strict positivity of the higher-order transition cost -/

section TransitionCostLower

/-- Smooth `C^∞` phase-transition profile interpolating from `-1` on `(-∞, -1]` to `1` on
`[1, ∞)`. -/
def smoothPhaseTransition (x : ℝ) : ℝ :=
  2 * Real.smoothTransition ((x + 1) / 2) - 1

/-- Unfolding identity for `smoothPhaseTransition`. -/
theorem smoothPhaseTransition_def (x : ℝ) :
    smoothPhaseTransition x = 2 * Real.smoothTransition ((x + 1) / 2) - 1 := by rfl

/-- Evaluation of `smoothPhaseTransition`. -/
@[simp, grind =]
theorem smoothPhaseTransition_apply (x : ℝ) :
    smoothPhaseTransition x = 2 * Real.smoothTransition ((x + 1) / 2) - 1 := by rfl

/-- `smoothPhaseTransition` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothPhaseTransition : ContDiff ℝ ∞ smoothPhaseTransition := by
  rw [show smoothPhaseTransition = fun x : ℝ ↦ 2 * Real.smoothTransition ((x + 1) / 2) - 1 from
    funext smoothPhaseTransition_apply]
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const

/-- `smoothPhaseTransition x = -1` whenever `x ≤ -1`. -/
theorem smoothPhaseTransition_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    smoothPhaseTransition x = -1 := by
  rw [smoothPhaseTransition_apply,
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two),
    mul_zero, zero_sub]

/-- `smoothPhaseTransition x = 1` whenever `1 ≤ x`. -/
theorem smoothPhaseTransition_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    smoothPhaseTransition x = 1 := by
  rw [smoothPhaseTransition_apply,
    Real.smoothTransition.one_of_one_le ((one_le_div zero_lt_two).mpr (by linarith)), mul_one]
  norm_num

/-- `smoothPhaseTransition` takes values in `[-1, 1]` everywhere on `ℝ`. -/
theorem smoothPhaseTransition_mem_Icc (x : ℝ) : smoothPhaseTransition x ∈ Icc (-1 : ℝ) 1 := by
  rw [smoothPhaseTransition_apply]
  exact ⟨by linarith [Real.smoothTransition.nonneg ((x + 1) / 2)],
    by linarith [Real.smoothTransition.le_one ((x + 1) / 2)]⟩

/-- `higherOrderAdmissibleSet n` is nonempty for every `n : ℕ`. -/
theorem higherOrderAdmissibleSet_nonempty (n : ℕ) : (higherOrderAdmissibleSet n).Nonempty :=
  ⟨smoothPhaseTransition, mem_higherOrderAdmissibleSet.mpr
    ⟨memWkpLoc_of_contDiff (contDiff_smoothPhaseTransition.of_le (by simp)), 1, one_pos,
      fun _ hx ↦ smoothPhaseTransition_of_one_le hx.le,
      fun _ hx ↦ smoothPhaseTransition_of_le_neg_one hx.le⟩⟩

private lemma weakDerivLoc_eq_zero_of_const_open {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hgCD : ContDiff ℝ (n - 1 : ℕ) g)
    (hgWeak : HasWeakLineDerivOn volume ⊤ (iteratedDeriv (n - 1) g) (weakDerivLoc n 2 n f) 1)
    {U : Opens ℝ} (hc : ℝ) (hconst : ∀ x ∈ (U : Set ℝ), g x = hc) :
    weakDerivLoc n 2 n f =ᵐ[volume.restrict (U : Set ℝ)] 0 := by
  have hweak0 : HasWeakLineDerivOn volume U (iteratedDeriv (n - 1) g) 0 1 := by
    have hev : EqOn (iteratedDeriv (n - 1) g)
        (fun _ ↦ if n = 1 then hc else 0) (U : Set ℝ) := fun x hx ↦ by
      have heq : g =ᶠ[𝓝 x] fun _ ↦ hc := eventually_of_mem (U.isOpen.mem_nhds hx) hconst
      rw [heq.iteratedDeriv_eq (n - 1)]
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · rw [ite_eq_right (by omega), iteratedDeriv_const, ite_eq_right (by omega)]
    exact (hasWeakLineDerivOn_const _).congr_ae
      ((ae_restrict_iff' U.isOpen.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ (hev hx).symm))
  exact (hgWeak.mono le_top).ae_eq hweak0

/-- Every `f ∈ higherOrderAdmissibleSet n` (`1 ≤ n`) has `ℝ`-integrable
`higherOrderTransitionIntegrand W n f` whenever `W` is continuous and `W (-1) = 0`, `W 1 = 0`. -/
theorem integrable_higherOrderTransitionIntegrand_of_mem {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ}
    (hW_cont : Continuous W) (hW_neg : W (-1) = 0) (hW_pos : W 1 = 0) {f : ℝ → ℝ}
    (hf : f ∈ higherOrderAdmissibleSet n) :
    Integrable (higherOrderTransitionIntegrand W n f) volume := by
  obtain ⟨hf_loc, T, _, hf_right, hf_left⟩ := mem_higherOrderAdmissibleSet.mp hf
  obtain ⟨g, hgCD, hgf, _, hgWeak⟩ := exists_contDiff_representative_of_memWkpLoc hn hf_loc
  have hfg_right : g =ᵐ[volume.restrict (Ioi T)] fun _ ↦ (1 : ℝ) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hgf)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_right))
  have hfg_left : g =ᵐ[volume.restrict (Iio (-T))] fun _ ↦ (-1 : ℝ) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hgf)
      ((ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall hf_left))
  have hg_right : ∀ x ∈ Ioi T, g x = 1 :=
    Measure.eqOn_open_of_ae_eq hfg_right isOpen_Ioi hgCD.continuous.continuousOn
      continuousOn_const
  have hg_left : ∀ x ∈ Iio (-T), g x = -1 :=
    Measure.eqOn_open_of_ae_eq hfg_left isOpen_Iio hgCD.continuous.continuousOn
      continuousOn_const
  have hweak_right : weakDerivLoc n 2 n f =ᵐ[volume.restrict (Ioi T)] 0 :=
    weakDerivLoc_eq_zero_of_const_open hn hgCD hgWeak (U := ⟨Ioi T, isOpen_Ioi⟩) 1 hg_right
  have hweak_left : weakDerivLoc n 2 n f =ᵐ[volume.restrict (Iio (-T))] 0 :=
    weakDerivLoc_eq_zero_of_const_open hn hgCD hgWeak (U := ⟨Iio (-T), isOpen_Iio⟩) (-1) hg_left
  let a : ℝ := -T - 1
  let b : ℝ := T + 1
  have hab : a < b := by dsimp [a, b]; linarith
  have hzero_out : ∀ᵐ x ∂volume, x ∉ Ioo a b →
      higherOrderTransitionIntegrand W n f x = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hweak_left,
      (ae_restrict_iff' measurableSet_Ioi).mp hweak_right] with x hxl hxr hxnot
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxnot
    rw [higherOrderTransitionIntegrand_apply]
    rcases hxnot with hxa | hxb
    · have hxT : x < -T := by dsimp [a] at hxa; linarith
      rw [hf_left x hxT, hW_neg, hxl hxT, Pi.zero_apply, zero_pow two_ne_zero, add_zero]
    · have hxT : T < x := by dsimp [b] at hxb; linarith
      rw [hf_right x hxT, hW_pos, hxr hxT, Pi.zero_apply, zero_pow two_ne_zero, add_zero]
  obtain ⟨u, hu⟩ := (memWkpLoc_def n 2 f).mp hf_loc a b hab
  have hW_int : IntegrableOn (fun x ↦ W (f x)) (Ioo a b) volume :=
    (integrableOn_W_value_wkp hab hW_cont hn u).congr_fun_ae (hu.mono fun _ hx ↦ by dsimp; rw [hx])
  have hD_int : IntegrableOn (fun x ↦ (weakDerivLoc n 2 n f x) ^ 2) (Ioo a b) volume :=
    (integrableOn_partialIter_sq u).congr_fun_ae
      ((weakDerivLoc_ae_eq_partialIter hf_loc le_rfl hab u hu).symm.mono fun _ hx ↦ by
        dsimp; rw [hx])
  refine ((hW_int.add hD_int).integrable_indicator measurableSet_Ioo).congr ?_
  filter_upwards [hzero_out] with x hx
  by_cases hmem : x ∈ Ioo a b
  · rw [indicator_of_mem hmem]; rfl
  · rw [indicator_of_notMem hmem, hx hmem]

/-- **Strict Positivity of the Higher-Order Transition Cost (`prop:higher-modica-mortola-lower`).**
For `1 ≤ n`, `IsDoubleWellOn W`, and `HasTailLowerBound W`, `0 < higherOrderTransitionCost W n`. -/
theorem higherOrderTransitionCost_pos {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) :
    0 < higherOrderTransitionCost W n := by
  obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ := unitInterval_phase_dichotomy hn hW hW_tail
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hlow : ∀ f ∈ higherOrderAdmissibleSet n,
      c₀ ≤ ∫ x : ℝ, higherOrderTransitionIntegrand W n f x := by
    intro f hf
    obtain ⟨hf_loc, T, _, hf_right, hf_left⟩ := mem_higherOrderAdmissibleSet.mp hf
    obtain ⟨g, hgCD, hgf, _, _⟩ := exists_contDiff_representative_of_memWkpLoc hn hf_loc
    have hfg_right : g =ᵐ[volume.restrict (Ioi T)] fun _ ↦ (1 : ℝ) :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae hgf)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_right))
    have hfg_left : g =ᵐ[volume.restrict (Iio (-T))] fun _ ↦ (-1 : ℝ) :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae hgf)
        ((ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall hf_left))
    have hg_right : ∀ x ∈ Ioi T, g x = 1 :=
      Measure.eqOn_open_of_ae_eq hfg_right isOpen_Ioi hgCD.continuous.continuousOn
        continuousOn_const
    have hg_left : ∀ x ∈ Iio (-T), g x = -1 :=
      Measure.eqOn_open_of_ae_eq hfg_left isOpen_Iio hgCD.continuous.continuousOn
        continuousOn_const
    have hg_neg : g (-T - 1) = -1 := hg_left (-T - 1) (by simp only [mem_Iio]; linarith)
    have hg_pos : g (T + 1) = 1 := hg_right (T + 1) (by simp only [mem_Ioi]; linarith)
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc (by linarith : -T - 1 ≤ T + 1)
      hgCD.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (g (-T - 1)) (g (T + 1)) from by rw [hg_neg, hg_pos]; norm_num)
    let a' : ℝ := x₀ - 1
    let b' : ℝ := x₀ + 1
    have ha'b' : a' < b' := by dsimp [a', b']; linarith
    obtain ⟨u, hu⟩ := (memWkpLoc_def n 2 f).mp hf_loc a' b' ha'b'
    obtain ⟨v, hvg, hE_eq⟩ := exists_wkp_affine_pullback_Ioo (a₀ := -1) (b₀ := 1) (by norm_num)
      ha'b' Subset.rfl hn hW.continuous u
      (Filter.EventuallyEq.trans hu (ae_restrict_of_ae hgf.symm))
    have hscale : (b' - a') / (1 - (-1 : ℝ)) = 1 := by dsimp [a', b']; ring
    have hshift : (a' * 1 - b' * (-1 : ℝ)) / (1 - (-1 : ℝ)) = x₀ := by dsimp [a', b']; ring
    rw [hscale] at hvg hE_eq; rw [hshift] at hvg
    simp only [one_mul, inv_one, one_pow] at hvg hE_eq
    have hdic := hc₀_bd v (fun y ↦ g (y + x₀))
      (hgCD.continuous.comp (continuous_id.add continuous_const)).continuousOn hvg.symm
      ⟨0, by norm_num, by simp [hx₀]; norm_num⟩ ⟨0, by norm_num, by simp [hx₀]; norm_num⟩
    have hIoo_eq :
        ∫ y in Ioo (-1 : ℝ) 1, W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2 =
          ∫ x in Ioo a' b', higherOrderTransitionIntegrand W n f x := by
      rw [hE_eq, ← integral_add (integrableOn_W_value_wkp ha'b' hW.continuous hn u)
        (integrableOn_partialIter_sq u)]
      refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
      filter_upwards [hu, weakDerivLoc_ae_eq_partialIter hf_loc le_rfl ha'b' u hu]
        with x hxv hxd
      rw [higherOrderTransitionIntegrand_apply, hxv, hxd]
    have hf_int := integrable_higherOrderTransitionIntegrand_of_mem hn hW.continuous
      ((hW.eq_zero_iff (-1)).mpr (Or.inl rfl)) ((hW.eq_zero_iff 1).mpr (Or.inr rfl)) hf
    exact hdic.trans (hIoo_eq.le.trans (setIntegral_le_integral hf_int
      (Eventually.of_forall (higherOrderTransitionIntegrand_nonneg hW.nonneg n f))))
  rw [higherOrderTransitionCost_def]
  exact lt_of_lt_of_le hc₀_pos (le_csInf ((higherOrderAdmissibleSet_nonempty n).image _)
    (by rintro _ ⟨f, hf, rfl⟩; exact hlow f hf))

end TransitionCostLower

end TwoValuedBV

end
