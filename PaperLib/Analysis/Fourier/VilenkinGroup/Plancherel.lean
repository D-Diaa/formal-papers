module

public import PaperLib.Analysis.Fourier.VilenkinGroup.Duality
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Step Functions, Fourier Duality, and Plancherel Theorem on Vilenkin Groups

This module develops the locally constant, compactly supported step-function algebra
`PaperLib.VilenkinGroup.IsLocalConstSupport p L K`, exact Fourier transform and inversion formulas
on step functions, density of step functions in `Lp ℂ 2 (haarMeasure p)`, and the unitary
Plancherel equivalence `PaperLib.VilenkinGroup.plancherelEquiv`.

## Main declarations

* `PaperLib.VilenkinGroup.IsLocalConstSupport`: predicate on `f : VilenkinGroup p → ℂ` meaning `f`
  vanishes outside `openSubgroup p K` and is invariant under translations by `openSubgroup p L`.
* `PaperLib.VilenkinGroup.cosetRep`, `PaperLib.VilenkinGroup.integral_of_isLocalConstSupport`:
  coset decomposition and exact integral of step functions.
* `PaperLib.VilenkinGroup.stepSubmodule`: `ℂ`-submodule of `Lp ℂ 2 (haarMeasure p)` spanned by step
  functions.
* `PaperLib.VilenkinGroup.fourierIntegral`, `PaperLib.VilenkinGroup.invFourierIntegral`: Fourier
  and inverse Fourier integrals, exact step-function inversion, and Parseval's identity.
* `PaperLib.VilenkinGroup.dense_stepSubmodule`: density of `stepSubmodule p` in
  `Lp ℂ 2 (haarMeasure p)`.
* `PaperLib.VilenkinGroup.plancherelEquiv`: unitary equivalence
  `Lp ℂ 2 (haarMeasure p) ≃ₗᵢ[ℂ] Lp ℂ 2 (haarMeasure p)` extending the Fourier transform on step
  functions, with `L¹ ∩ L²` integral agreement and translation/dilation covariance laws.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise InnerProductSpace

namespace PaperLib.VilenkinGroup

section StepFunctions

/-- A function `f : VilenkinGroup p → ℂ` belongs to `IsLocalConstSupport p L K` (`𝔇_L(U_K)`)
if it vanishes outside `openSubgroup p K` and is invariant under addition of
`u ∈ openSubgroup p L`. -/
@[expose] def IsLocalConstSupport (p : ℕ) (L K : ℤ) (f : VilenkinGroup p → ℂ) : Prop :=
  (∀ x, x ∉ openSubgroup p K → f x = 0) ∧
    (∀ x, ∀ u ∈ openSubgroup p L, f (x + u) = f x)

theorem isLocalConstSupport_iff (p : ℕ) (L K : ℤ) (f : VilenkinGroup p → ℂ) :
    IsLocalConstSupport p L K f ↔
      (∀ x, x ∉ openSubgroup p K → f x = 0) ∧
        (∀ x, ∀ u ∈ openSubgroup p L, f (x + u) = f x) :=
  Iff.rfl

@[simp]
theorem isLocalConstSupport_zero (p : ℕ) (L K : ℤ) :
    IsLocalConstSupport p L K (0 : VilenkinGroup p → ℂ) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem isLocalConstSupport_add {p : ℕ} {L K : ℤ} {f g : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) (hg : IsLocalConstSupport p L K g) :
    IsLocalConstSupport p L K (f + g) :=
  ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx],
    fun x u hu ↦ by simp [hf.2 x u hu, hg.2 x u hu]⟩

theorem isLocalConstSupport_smul {p : ℕ} {L K : ℤ} (c : ℂ) {f : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) :
    IsLocalConstSupport p L K (c • f) :=
  ⟨fun x hx ↦ by simp [hf.1 x hx],
    fun x u hu ↦ by simp [hf.2 x u hu]⟩

theorem isLocalConstSupport_mono {p : ℕ} {L₁ L₂ K₁ K₂ : ℤ}
    (hL : L₁ ≤ L₂) (hK : K₂ ≤ K₁) {f : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L₁ K₁ f) :
    IsLocalConstSupport p L₂ K₂ f :=
  ⟨fun x hx ↦ hf.1 x fun h1 ↦ hx (openSubgroup_antitone p hK h1),
    fun x u hu ↦ hf.2 x u (openSubgroup_antitone p hL hu)⟩

theorem isLocalConstSupport_continuous (p : ℕ) (L K : ℤ) {f : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hopen : IsOpen (x₀ +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) :=
    (openSubgroup p L).isOpen.vadd x₀
  have hmem : x₀ ∈ x₀ +ᵥ (openSubgroup p L : Set (VilenkinGroup p)) :=
    ⟨0, zero_mem _, by simp⟩
  refine ContinuousAt.congr (f := fun _ ↦ f x₀) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with x hx
  obtain ⟨u, hu, hux⟩ := hx
  dsimp only at hux
  rw [vadd_eq_add] at hux
  rw [← hux, hf.2 x₀ u hu]

private lemma isLocalConstSupport_hasCompactSupport (p : ℕ) [NeZero p] (L K : ℤ)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_openSubgroup p K) fun x hx ↦ hf.1 x hx

theorem isLocalConstSupport_integrable (p : ℕ) [Fact (1 < p)] (L K : ℤ)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    Integrable f (haarMeasure p) :=
  (isLocalConstSupport_continuous p L K hf).integrable_of_hasCompactSupport
    (isLocalConstSupport_hasCompactSupport p L K hf)

theorem isLocalConstSupport_memLp (p : ℕ) [Fact (1 < p)] (L K : ℤ)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) (q : ℝ≥0∞) :
    MemLp f q (haarMeasure p) :=
  (isLocalConstSupport_continuous p L K hf).memLp_of_hasCompactSupport
    (isLocalConstSupport_hasCompactSupport p L K hf)

theorem isLocalConstSupport_conj {p : ℕ} {L K : ℤ} {f : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) :
    IsLocalConstSupport p L K (fun x ↦ starRingEnd ℂ (f x)) :=
  ⟨fun x hx ↦ by simp [hf.1 x hx], fun x u hu ↦ by simp [hf.2 x u hu]⟩

theorem isLocalConstSupport_shiftZPow {p : ℕ} {L K : ℤ} (n : ℤ) {f : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) :
    IsLocalConstSupport p (L + n) (K + n) (fun x ↦ f (shiftZPow p n x)) :=
  ⟨fun x hx ↦ hf.1 _ ((shiftZPow_mem_openSubgroup_iff p n K x).not.mpr hx),
    fun x u hu ↦ by
      dsimp only
      rw [map_add]
      exact hf.2 (shiftZPow p n x) (shiftZPow p n u)
        ((shiftZPow_mem_openSubgroup_iff p n L u).mpr hu)⟩

private lemma isLocalConstSupport_neg {p : ℕ} {L K : ℤ} {f : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) :
    IsLocalConstSupport p L K (fun x ↦ f (-x)) :=
  ⟨fun x hx ↦ hf.1 (-x) (fun h ↦ hx ((openSubgroup p K).neg_mem_iff.mp h)),
    fun x u hu ↦ by
      dsimp only
      rw [neg_add]
      exact hf.2 (-x) (-u) ((openSubgroup p L).neg_mem hu)⟩

/-- Canonical coset representative in `openSubgroup p K / openSubgroup p L` indexed by
`a : Fin (L - K).toNat → ZMod p`. -/
@[expose] def cosetRep (p : ℕ) (K L : ℤ) (a : Fin (L - K).toNat → ZMod p) :
    VilenkinGroup p where
  coord j :=
    if h : K < j ∧ j ≤ L then
      a ⟨(j - K - 1).toNat, by omega⟩
    else 0
  eventually_zero := ⟨K, fun j hj ↦ by
    have hnot : ¬ (K < j ∧ j ≤ L) := fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr hj.le)
    simp [hnot]⟩

private lemma cosetRep_coord_between {p : ℕ} {K L : ℤ} (a : Fin (L - K).toNat → ZMod p)
    {j : ℤ} (hK : K < j) (hL : j ≤ L) :
    (cosetRep p K L a).coord j =
      a ⟨(j - K - 1).toNat, by omega⟩ := by
  simp [cosetRep, hK, hL]

theorem cosetRep_mem_openSubgroup (p : ℕ) (K L : ℤ) (a : Fin (L - K).toNat → ZMod p) :
    cosetRep p K L a ∈ openSubgroup p K := by
  intro j hj
  have hnot : ¬ (K < j ∧ j ≤ L) := fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr hj)
  simp [cosetRep, hnot]

private lemma cosetRep_coord_idx {p : ℕ} {K L : ℤ} (hKL : K ≤ L)
    (a : Fin (L - K).toNat → ZMod p) (i : Fin (L - K).toNat) :
    (cosetRep p K L a).coord (K + (i.1 : ℤ) + 1) = a i := by
  have hK : K < K + (i.1 : ℤ) + 1 := by omega
  have hL : K + (i.1 : ℤ) + 1 ≤ L := by omega
  rw [cosetRep_coord_between a hK hL]
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma pairwise_disjoint_vadd_cosetRep (p : ℕ) {K L : ℤ} (hKL : K ≤ L) :
    Pairwise fun a b : Fin (L - K).toNat → ZMod p ↦
      Disjoint (cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p)))
        (cosetRep p K L b +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) := by
  intro a b hab
  rw [Set.disjoint_left]
  rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
  dsimp only at hux hvx
  rw [vadd_eq_add] at hux hvx
  have hdiff : cosetRep p K L a - cosetRep p K L b = v - u :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [hux, add_comm v, hvx])
  apply hab
  ext i
  rw [← cosetRep_coord_idx hKL a i, ← cosetRep_coord_idx hKL b i]
  have hmem : cosetRep p K L a - cosetRep p K L b ∈ openSubgroup p L := by
    rw [hdiff]
    exact (openSubgroup p L).sub_mem hv hu
  have h0 := hmem (K + (i.1 : ℤ) + 1) (by omega)
  rw [sub_coord] at h0
  exact sub_eq_zero.mp h0

theorem openSubgroup_eq_iUnion_cosetRep (p : ℕ) {K L : ℤ} (hKL : K ≤ L) :
    (openSubgroup p K : Set (VilenkinGroup p)) =
      ⋃ a : Fin (L - K).toNat → ZMod p,
        cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p)) := by
  ext x
  simp only [SetLike.mem_coe, mem_iUnion, mem_vadd_set, vadd_eq_add]
  constructor
  · intro hx
    let a : Fin (L - K).toNat → ZMod p := fun i ↦ x.coord (K + (i.1 : ℤ) + 1)
    refine ⟨a, x - cosetRep p K L a, fun j hj ↦ ?_, by abel⟩
    rw [sub_coord]
    by_cases hjK : j ≤ K
    · rw [hx j hjK, cosetRep_mem_openSubgroup p K L a j hjK, sub_self]
    · have hKlt : K < j := not_le.mp hjK
      have hjeq : K + ((j - K - 1).toNat : ℤ) + 1 = j := by omega
      rw [cosetRep_coord_between a hKlt hj]
      simp only [a, hjeq, sub_self]
  · rintro ⟨a, u, hu, rfl⟩
    exact (openSubgroup p K).add_mem (cosetRep_mem_openSubgroup p K L a)
      (openSubgroup_antitone p hKL hu)

theorem integral_eq_sum_cosetRep (p : ℕ) [Fact (1 < p)] {K L : ℤ} (hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IntegrableOn f (openSubgroup p K) (haarMeasure p)) :
    ∫ x in (openSubgroup p K : Set (VilenkinGroup p)), f x ∂(haarMeasure p) =
      ∑ a : Fin (L - K).toNat → ZMod p,
        ∫ x in cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p)),
          f x ∂(haarMeasure p) := by
  have hU : (openSubgroup p K : Set (VilenkinGroup p)) =
      ⋃ a ∈ (Finset.univ : Finset (Fin (L - K).toNat → ZMod p)),
        cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p)) := by
    rw [openSubgroup_eq_iUnion_cosetRep p hKL]; simp
  rw [hU, integral_biUnion_finset Finset.univ
    (fun a _ ↦ ((openSubgroup p L).isOpen.vadd (cosetRep p K L a)).measurableSet)
    (fun a _ b _ hab ↦ pairwise_disjoint_vadd_cosetRep p hKL hab)]
  intro a _
  refine hf.mono_set ?_
  rw [openSubgroup_eq_iUnion_cosetRep p hKL]
  exact Set.subset_iUnion
    (fun a ↦ cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) a

private lemma ennreal_toReal_zpow_plan (p : ℕ) (m : ℤ) :
    ((p : ℝ≥0∞) ^ m).toReal = (p : ℝ) ^ m := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp [ENNReal.toReal_pow]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hm' : m = -(k : ℤ) := by omega
    rw [hm', ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, zpow_neg, zpow_natCast]

theorem integral_of_isLocalConstSupport (p : ℕ) [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    ∫ x, f x ∂(haarMeasure p) =
      ((p : ℝ) ^ (-L) : ℂ) * ∑ a : Fin (L - K).toNat → ZMod p, f (cosetRep p K L a) := by
  have hint : Integrable f (haarMeasure p) := isLocalConstSupport_integrable p L K hf
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSubgroup p K)
    fun x hx ↦ hf.1 x hx]
  rw [integral_eq_sum_cosetRep p hKL hint.integrableOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs : MeasurableSet (cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) :=
    ((openSubgroup p L).isOpen.vadd (cosetRep p K L a)).measurableSet
  have hcongr : Set.EqOn f (fun _ ↦ f (cosetRep p K L a))
      (cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := hx
    dsimp only at hux
    rw [vadd_eq_add] at hux
    rw [← hux, hf.2 (cosetRep p K L a) u hu]
  rw [setIntegral_congr_fun hs hcongr, setIntegral_const, Complex.real_smul, measureReal_def,
    haarMeasure_vadd_openSubgroup p (cosetRep p K L a) L, ennreal_toReal_zpow_plan]
  push_cast
  ring

/-- Complex linear submodule of `Lp ℂ 2 (haarMeasure p)` consisting of classes represented by
locally constant, compactly supported step functions. -/
noncomputable def stepSubmodule (p : ℕ) [Fact (1 < p)] :
    Submodule ℂ (Lp ℂ 2 (haarMeasure p)) where
  carrier := {F | ∃ (L K : ℤ) (f : VilenkinGroup p → ℂ)
    (hf : IsLocalConstSupport p L K f), K ≤ L ∧ (isLocalConstSupport_memLp p L K hf 2).toLp f = F}
  zero_mem' := ⟨0, 0, 0, isLocalConstSupport_zero p 0 0, le_rfl, MemLp.toLp_zero _⟩
  add_mem' := by
    rintro F₁ F₂ ⟨L₁, K₁, f₁, hf₁, hKL₁, rfl⟩ ⟨L₂, K₂, f₂, hf₂, hKL₂, rfl⟩
    let L := max L₁ L₂
    let K := min K₁ K₂
    have hKL : K ≤ L := le_trans (min_le_left _ _) (le_trans hKL₁ (le_max_left _ _))
    have hf₁' : IsLocalConstSupport p L K f₁ :=
      isLocalConstSupport_mono (le_max_left _ _) (min_le_left _ _) hf₁
    have hf₂' : IsLocalConstSupport p L K f₂ :=
      isLocalConstSupport_mono (le_max_right _ _) (min_le_right _ _) hf₂
    have hf₁₂ : IsLocalConstSupport p L K (f₁ + f₂) := isLocalConstSupport_add hf₁' hf₂'
    refine ⟨L, K, f₁ + f₂, hf₁₂, hKL, ?_⟩
    exact (MemLp.toLp_add (isLocalConstSupport_memLp p L K hf₁' 2)
      (isLocalConstSupport_memLp p L K hf₂' 2)).trans rfl
  smul_mem' := by
    rintro c F ⟨L, K, f, hf, hKL, rfl⟩
    have hcf : IsLocalConstSupport p L K (c • f) := isLocalConstSupport_smul c hf
    refine ⟨L, K, c • f, hcf, hKL, ?_⟩
    exact MemLp.toLp_const_smul c (isLocalConstSupport_memLp p L K hf 2)

theorem mem_stepSubmodule_iff {p : ℕ} [Fact (1 < p)] {F : Lp ℂ 2 (haarMeasure p)} :
    F ∈ stepSubmodule p ↔
      ∃ (L K : ℤ) (f : VilenkinGroup p → ℂ) (hf : IsLocalConstSupport p L K f),
        K ≤ L ∧ (isLocalConstSupport_memLp p L K hf 2).toLp f = F :=
  Iff.rfl

theorem mem_stepSubmodule_of_isLocalConstSupport {p : ℕ} [Fact (1 < p)] {L K : ℤ}
    (hKL : K ≤ L) {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    (isLocalConstSupport_memLp p L K hf 2).toLp f ∈ stepSubmodule p :=
  ⟨L, K, f, hf, hKL, rfl⟩

end StepFunctions

section FourierStep

/-- Direct Fourier transform integral
`∫ x, f x * starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p)`. -/
@[expose] noncomputable def fourierIntegral (p : ℕ) [NeZero p]
    (f : VilenkinGroup p → ℂ) (ξ : VilenkinGroup p) : ℂ :=
  ∫ x, f x * starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p)

theorem fourierIntegral_def (p : ℕ) [NeZero p] (f : VilenkinGroup p → ℂ) (ξ : VilenkinGroup p) :
    fourierIntegral p f ξ = ∫ x, f x * starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p) := rfl

/-- Direct inverse Fourier transform integral `∫ ξ, g ξ * pairing p ξ x ∂(haarMeasure p)`. -/
@[expose] noncomputable def invFourierIntegral (p : ℕ) [NeZero p]
    (g : VilenkinGroup p → ℂ) (x : VilenkinGroup p) : ℂ :=
  ∫ ξ, g ξ * pairing p ξ x ∂(haarMeasure p)

theorem invFourierIntegral_def (p : ℕ) [NeZero p] (g : VilenkinGroup p → ℂ) (x : VilenkinGroup p) :
    invFourierIntegral p g x = ∫ ξ, g ξ * pairing p ξ x ∂(haarMeasure p) := rfl

private lemma invFourierIntegral_eq_fourierIntegral_neg (p : ℕ) [NeZero p]
    (g : VilenkinGroup p → ℂ) (x : VilenkinGroup p) :
    invFourierIntegral p g x = fourierIntegral p g (-x) := by
  rw [invFourierIntegral_def, fourierIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [starRingEnd_pairing, neg_neg, pairing_comm]

private lemma fourierIntegral_isLocalConstSupport_eq (p : ℕ) [Fact (1 < p)] {L K : ℤ}
    (hKL : K ≤ L) {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f)
    (ξ : VilenkinGroup p) :
    fourierIntegral p f ξ =
      (openSubgroup p (-L) : Set (VilenkinGroup p)).indicator
        (fun ξ ↦ ((p : ℝ) ^ (-L) : ℂ) * ∑ a : Fin (L - K).toNat → ZMod p,
          f (cosetRep p K L a) * starRingEnd ℂ (pairing p ξ (cosetRep p K L a))) ξ := by
  classical
  rw [fourierIntegral_def]
  have hint_prod : Integrable (fun x ↦ f x * starRingEnd ℂ (pairing p ξ x)) (haarMeasure p) :=
    ((isLocalConstSupport_continuous p L K hf).mul
      (Complex.continuous_conj.comp (continuous_pairing_right p ξ))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_openSubgroup p K) fun x hx ↦ by simp [hf.1 x hx])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSubgroup p K)
    fun x hx ↦ by simp [hf.1 x hx]]
  rw [integral_eq_sum_cosetRep p hKL hint_prod.integrableOn]
  have hterm : ∀ a : Fin (L - K).toNat → ZMod p,
      (∫ x in cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p)),
        f x * starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p)) =
      f (cosetRep p K L a) *
        if ξ ∈ openSubgroup p (-L) then
          ((p : ℝ) ^ (-L) : ℂ) * starRingEnd ℂ (pairing p ξ (cosetRep p K L a))
        else 0 := by
    intro a
    have hs : MeasurableSet (cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) :=
      ((openSubgroup p L).isOpen.vadd (cosetRep p K L a)).measurableSet
    have hcongr : Set.EqOn (fun x ↦ f x * starRingEnd ℂ (pairing p ξ x))
        (fun x ↦ f (cosetRep p K L a) * starRingEnd ℂ (pairing p ξ x))
        (cosetRep p K L a +ᵥ (openSubgroup p L : Set (VilenkinGroup p))) := by
      intro x ⟨u, hu, hux⟩
      dsimp only at hux ⊢; rw [vadd_eq_add] at hux
      rw [← hux, hf.2 (cosetRep p K L a) u hu]
    rw [setIntegral_congr_fun hs hcongr, integral_const_mul,
      setIntegral_vadd_openSubgroup_conj_pairing]
  simp_rw [hterm]
  by_cases hξ : ξ ∈ openSubgroup p (-L)
  · rw [Set.indicator_of_mem hξ]
    simp only [hξ, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · rw [Set.indicator_of_notMem hξ]; simp [hξ]

theorem fourierIntegral_isLocalConstSupport (p : ℕ) [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    IsLocalConstSupport p (-K) (-L) (fourierIntegral p f) := by
  classical
  constructor
  · intro ξ hξ
    rw [fourierIntegral_isLocalConstSupport_eq p hKL hf ξ, Set.indicator_of_notMem hξ]
  · intro ξ η hη
    rw [fourierIntegral_isLocalConstSupport_eq p hKL hf (ξ + η),
      fourierIntegral_isLocalConstSupport_eq p hKL hf ξ]
    have hηL : η ∈ openSubgroup p (-L) := openSubgroup_antitone p (neg_le_neg hKL) hη
    have hmem : ξ + η ∈ openSubgroup p (-L) ↔ ξ ∈ openSubgroup p (-L) :=
      ⟨fun h ↦ by simpa using (openSubgroup p (-L)).sub_mem h hηL,
        fun h ↦ (openSubgroup p (-L)).add_mem h hηL⟩
    by_cases hξ : ξ ∈ openSubgroup p (-L)
    · rw [Set.indicator_of_mem (hmem.mpr hξ), Set.indicator_of_mem hξ]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 2
      exact pairing_eq_const_on_vadd_openSubgroup_left p (-K)
        (by simpa using cosetRep_mem_openSubgroup p K L a) ⟨η, hη, by simp [vadd_eq_add]⟩
    · rw [Set.indicator_of_notMem (hmem.not.mpr hξ), Set.indicator_of_notMem hξ]

theorem invFourierIntegral_isLocalConstSupport (p : ℕ) [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {g : VilenkinGroup p → ℂ} (hg : IsLocalConstSupport p L K g) :
    IsLocalConstSupport p (-K) (-L) (invFourierIntegral p g) := by
  have heq : invFourierIntegral p g = fun x ↦ fourierIntegral p g (-x) := by
    ext x; exact invFourierIntegral_eq_fourierIntegral_neg p g x
  rw [heq]
  exact isLocalConstSupport_neg (fourierIntegral_isLocalConstSupport p hKL hg)

theorem invFourierIntegral_fourierIntegral_of_isLocalConstSupport (p : ℕ) [Fact (1 < p)]
    {L K : ℤ} (hKL : K ≤ L) {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f)
    (x : VilenkinGroup p) :
    invFourierIntegral p (fourierIntegral p f) x = f x := by
  classical
  have hp : 1 < p := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans Nat.zero_lt_one hp).ne'
  have hF := fourierIntegral_isLocalConstSupport p hKL hf
  rw [invFourierIntegral_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := openSubgroup p (-L)) fun ξ hξ ↦ by simp [hF.1 ξ hξ]]
  have hs : MeasurableSet (openSubgroup p (-L) : Set (VilenkinGroup p)) :=
    (openSubgroup p (-L)).isOpen.measurableSet
  have hcongr : Set.EqOn (fun ξ ↦ fourierIntegral p f ξ * pairing p ξ x)
      (fun ξ ↦ ((p : ℝ) ^ (-L) : ℂ) * ∑ a : Fin (L - K).toNat → ZMod p,
        f (cosetRep p K L a) * pairing p ξ (x - cosetRep p K L a))
      (openSubgroup p (-L) : Set (VilenkinGroup p)) := by
    intro ξ hξ
    dsimp only
    rw [fourierIntegral_isLocalConstSupport_eq p hKL hf ξ, Set.indicator_of_mem hξ,
      mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hp_eq : starRingEnd ℂ (pairing p ξ (cosetRep p K L a)) * pairing p ξ x =
        pairing p ξ (x - cosetRep p K L a) := by
      rw [starRingEnd_pairing, pairing_neg_left, ← pairing_neg_right, mul_comm,
        ← pairing_add_right, ← sub_eq_add_neg]
    rw [← hp_eq]; ring
  rw [setIntegral_congr_fun hs hcongr, integral_const_mul, integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul, setIntegral_openSubgroup_neg_pairing_left]
    by_cases hx : x ∈ openSubgroup p K
    · have hx' : x ∈ (openSubgroup p K : Set (VilenkinGroup p)) := hx
      rw [openSubgroup_eq_iUnion_cosetRep p hKL] at hx'
      simp only [mem_iUnion, mem_vadd_set, vadd_eq_add] at hx'
      obtain ⟨a₀, u₀, hu₀, hux₀⟩ := hx'
      have hdiff0 : x - cosetRep p K L a₀ ∈ openSubgroup p L := by rw [← hux₀]; simpa using hu₀
      rw [Finset.sum_eq_single a₀]
      · simp only [hdiff0, ↓reduceIte]
        have hf0 : f (cosetRep p K L a₀) = f x := by
          rw [← hux₀, hf.2 (cosetRep p K L a₀) u₀ hu₀]
        have hpow : ((p : ℝ) ^ (-L) : ℂ) * ((p : ℝ) ^ L : ℂ) = 1 := by
          norm_cast; rw [← zpow_add₀ hp0]; simp
        rw [hf0]
        calc ((p : ℝ) ^ (-L) : ℂ) * (f x * ((p : ℝ) ^ L : ℂ))
            = f x * (((p : ℝ) ^ (-L) : ℂ) * ((p : ℝ) ^ L : ℂ)) := by ring
          _ = f x := by rw [hpow, mul_one]
      · intro a _ ha0
        have hnot : x - cosetRep p K L a ∉ openSubgroup p L := fun hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_vadd_cosetRep p hKL ha0)
            (show x ∈ _ from ⟨x - cosetRep p K L a, hmem, by simp [vadd_eq_add]⟩)
            (show x ∈ _ from ⟨u₀, hu₀, by simp [vadd_eq_add, hux₀]⟩)
        simp [hnot]
      · intro hni; exact (hni (Finset.mem_univ a₀)).elim
    · rw [hf.1 x hx]
      have hzero : ∀ a : Fin (L - K).toNat → ZMod p,
          x - cosetRep p K L a ∉ openSubgroup p L := fun a hmem ↦ hx <| by
        simpa using (openSubgroup p K).add_mem (cosetRep_mem_openSubgroup p K L a)
          (openSubgroup_antitone p hKL hmem)
      simp [hzero]
  · intro a _
    exact ((continuous_pairing_left p (x - cosetRep p K L a)).continuousOn.integrableOn_compact
      (isCompact_openSubgroup p (-L))).const_mul _

private lemma fourierIntegral_comp_neg_apply (p : ℕ) [Fact (1 < p)] (g : VilenkinGroup p → ℂ)
    (ξ : VilenkinGroup p) :
    fourierIntegral p (fun y ↦ g (-y)) ξ = fourierIntegral p g (-ξ) := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  rw [fourierIntegral_def, fourierIntegral_def,
    ← MeasureTheory.integral_neg_eq_self
      (fun y ↦ g (-y) * starRingEnd ℂ (pairing p ξ y)) (haarMeasure p)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [neg_neg, pairing_neg_right, pairing_neg_left]

theorem fourierIntegral_invFourierIntegral_of_isLocalConstSupport (p : ℕ) [Fact (1 < p)]
    {L K : ℤ} (hKL : K ≤ L) {g : VilenkinGroup p → ℂ} (hg : IsLocalConstSupport p L K g)
    (ξ : VilenkinGroup p) :
    fourierIntegral p (invFourierIntegral p g) ξ = g ξ := by
  have heq : invFourierIntegral p g = fun y ↦ fourierIntegral p g (-y) := by
    ext y; exact invFourierIntegral_eq_fourierIntegral_neg p g y
  rw [heq, fourierIntegral_comp_neg_apply, ← invFourierIntegral_eq_fourierIntegral_neg]
  exact invFourierIntegral_fourierIntegral_of_isLocalConstSupport p hKL hg ξ

theorem integral_mul_conj_fourierIntegral_of_isLocalConstSupport (p : ℕ) [Fact (1 < p)]
    {L K : ℤ} (hKL : K ≤ L) {f g : VilenkinGroup p → ℂ}
    (hf : IsLocalConstSupport p L K f) (hg : IsLocalConstSupport p L K g) :
    ∫ ξ, fourierIntegral p f ξ * starRingEnd ℂ (fourierIntegral p g ξ) ∂(haarMeasure p) =
      ∫ x, f x * starRingEnd ℂ (g x) ∂(haarMeasure p) := by
  classical
  have hp : 1 < p := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans Nat.zero_lt_one hp).ne'
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  have hF := fourierIntegral_isLocalConstSupport p hKL hf
  have hprod : IsLocalConstSupport p L K (fun x ↦ f x * starRingEnd ℂ (g x)) :=
    ⟨fun x hx ↦ by simp [hf.1 x hx], fun x u hu ↦ by simp [hf.2 x u hu, hg.2 x u hu]⟩
  rw [integral_of_isLocalConstSupport p hKL hprod,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSubgroup p (-L))
      fun ξ hξ ↦ by simp [hF.1 ξ hξ]]
  have hs : MeasurableSet (openSubgroup p (-L) : Set (VilenkinGroup p)) :=
    (openSubgroup p (-L)).isOpen.measurableSet
  have hcongr : Set.EqOn
      (fun ξ ↦ fourierIntegral p f ξ * starRingEnd ℂ (fourierIntegral p g ξ))
      (fun ξ ↦ ((p : ℝ) ^ (-2 * L) : ℂ) * ∑ a : Fin (L - K).toNat → ZMod p,
        ∑ b : Fin (L - K).toNat → ZMod p,
          (f (cosetRep p K L a) * starRingEnd ℂ (g (cosetRep p K L b))) *
            pairing p ξ (cosetRep p K L b - cosetRep p K L a))
      (openSubgroup p (-L) : Set (VilenkinGroup p)) := by
    intro ξ hξ
    dsimp only
    rw [fourierIntegral_isLocalConstSupport_eq p hKL hf ξ,
      fourierIntegral_isLocalConstSupport_eq p hKL hg ξ]
    simp_rw [Set.indicator_of_mem hξ, map_mul, map_sum]
    rw [map_zpow₀, Complex.conj_ofReal]
    simp_rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hpc0 : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
    have hpow2 : ((p : ℝ) ^ (-L) : ℂ) * ((p : ℝ) ^ (-L) : ℂ) = ((p : ℝ) ^ (-2 * L) : ℂ) := by
      rw [← zpow_add₀ hpc0, show -L + -L = -2 * L by ring]
    rw [mul_mul_mul_comm, hpow2, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hp_eq : starRingEnd ℂ (pairing p ξ (cosetRep p K L a)) *
          pairing p ξ (cosetRep p K L b) =
        pairing p ξ (cosetRep p K L b - cosetRep p K L a) := by
      rw [starRingEnd_pairing, pairing_neg_left, ← pairing_neg_right, mul_comm,
        ← pairing_add_right, ← sub_eq_add_neg]
    rw [← hp_eq]; ring
  rw [setIntegral_congr_fun hs hcongr, integral_const_mul, integral_finsetSum Finset.univ]
  · have hinner : ∀ a : Fin (L - K).toNat → ZMod p,
        (∫ ξ in (openSubgroup p (-L) : Set (VilenkinGroup p)),
          ∑ b : Fin (L - K).toNat → ZMod p,
            (f (cosetRep p K L a) * starRingEnd ℂ (g (cosetRep p K L b))) *
              pairing p ξ (cosetRep p K L b - cosetRep p K L a) ∂(haarMeasure p)) =
        ((p : ℝ) ^ L : ℂ) * (f (cosetRep p K L a) * starRingEnd ℂ (g (cosetRep p K L a))) := by
      intro a
      rw [integral_finsetSum Finset.univ]
      · simp_rw [integral_const_mul, setIntegral_openSubgroup_neg_pairing_left]
        rw [Finset.sum_eq_single a]
        · have h0 : cosetRep p K L a - cosetRep p K L a ∈ openSubgroup p L := by simp
          simp only [h0, ↓reduceIte]; ring
        · intro b _ hba
          have hnot : cosetRep p K L b - cosetRep p K L a ∉ openSubgroup p L := fun hmem ↦
            Set.disjoint_left.mp (pairwise_disjoint_vadd_cosetRep p hKL hba)
              (show cosetRep p K L b ∈ _ from ⟨0, zero_mem _, by simp⟩)
              (show cosetRep p K L b ∈ _ from
                ⟨cosetRep p K L b - cosetRep p K L a, hmem, by simp [vadd_eq_add]⟩)
          simp [hnot]
        · intro hni; exact (hni (Finset.mem_univ a)).elim
      · intro b _
        exact ((continuous_pairing_left p _).continuousOn.integrableOn_compact
          (isCompact_openSubgroup p (-L))).const_mul _
    simp_rw [hinner, ← Finset.mul_sum]
    have hpow3 : ((p : ℝ) ^ (-2 * L) : ℂ) * ((p : ℝ) ^ L : ℂ) = ((p : ℝ) ^ (-L) : ℂ) := by
      rw [← zpow_add₀ (Complex.ofReal_ne_zero.mpr hp0), show -2 * L + L = -L by ring]
    rw [← mul_assoc, hpow3]
  · intro a _
    exact integrable_finsetSum Finset.univ fun b _ ↦
      ((continuous_pairing_left p _).continuousOn.integrableOn_compact
        (isCompact_openSubgroup p (-L))).const_mul _

theorem fourierIntegral_comp_sub (p : ℕ) [Fact (1 < p)] (f : VilenkinGroup p → ℂ)
    (h ξ : VilenkinGroup p) :
    fourierIntegral p (fun x ↦ f (x - h)) ξ =
      starRingEnd ℂ (pairing p ξ h) * fourierIntegral p f ξ := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  rw [fourierIntegral_def, fourierIntegral_def, ← integral_const_mul]
  have hshift :=
    (MeasureTheory.integral_sub_right_eq_self (μ := haarMeasure p)
      (fun y ↦ f y * starRingEnd ℂ (pairing p ξ (y + h))) h).symm
  calc
    ∫ x, f (x - h) * starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p)
        = ∫ x, f (x - h) * starRingEnd ℂ (pairing p ξ ((x - h) + h)) ∂(haarMeasure p) := by simp
    _ = ∫ y, f y * starRingEnd ℂ (pairing p ξ (y + h)) ∂(haarMeasure p) := hshift.symm
    _ = ∫ y, starRingEnd ℂ (pairing p ξ h) * (f y * starRingEnd ℂ (pairing p ξ y))
          ∂(haarMeasure p) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            dsimp only; rw [pairing_add_right, map_mul]; ring

theorem fourierIntegral_comp_shiftZPow (p : ℕ) [Fact (1 < p)] (n : ℤ)
    (f : VilenkinGroup p → ℂ) (ξ : VilenkinGroup p) :
    fourierIntegral p (fun x ↦ f (shiftZPow p n x)) ξ =
      ((p : ℝ) ^ (-n) : ℂ) * fourierIntegral p f (shiftZPow p (-n) ξ) := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  rw [fourierIntegral_def, fourierIntegral_def]
  have heq : (fun x ↦ f (shiftZPow p n x) * starRingEnd ℂ (pairing p ξ x)) =
      fun x ↦ f (shiftZPow p n x) *
        starRingEnd ℂ (pairing p (shiftZPow p (-n) ξ) (shiftZPow p n x)) := by
    ext x
    congr 2
    rw [pairing_shiftZPow_left, ← shiftZPow_add, neg_add_cancel, shiftZPow_zero]
    rfl
  rw [heq]
  have hsc := integral_comp_shiftZPow p n
    (fun y ↦ f y * starRingEnd ℂ (pairing p (shiftZPow p (-n) ξ) y))
  simpa [Complex.real_smul] using hsc

end FourierStep

section Plancherel

private lemma isTopologicalBasis_cosets (p : ℕ) :
    TopologicalSpace.IsTopologicalBasis
      {s : Set (VilenkinGroup p) |
        s = ∅ ∨ ∃ (g : VilenkinGroup p) (l : ℤ),
          s = g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s (rfl | ⟨g, l, rfl⟩)
    · exact isOpen_empty
    · exact (openSubgroup p l).isOpen.vadd g
  · intro x U hx hU
    obtain ⟨l, -, hl⟩ := (nhds_hasBasis_openSubgroup p x).mem_iff.mp (hU.mem_nhds hx)
    exact ⟨x +ᵥ (openSubgroup p l : Set (VilenkinGroup p)), Or.inr ⟨x, l, rfl⟩,
      ⟨0, zero_mem _, by simp⟩, hl⟩

private lemma vadd_openSubgroup_inter (p : ℕ) (g₁ g₂ : VilenkinGroup p) (l₁ l₂ : ℤ) :
    ((g₁ +ᵥ (openSubgroup p l₁ : Set (VilenkinGroup p))) ∩
      (g₂ +ᵥ (openSubgroup p l₂ : Set (VilenkinGroup p)))) = ∅ ∨
    ∃ x : VilenkinGroup p,
      ((g₁ +ᵥ (openSubgroup p l₁ : Set (VilenkinGroup p))) ∩
        (g₂ +ᵥ (openSubgroup p l₂ : Set (VilenkinGroup p)))) =
      x +ᵥ (openSubgroup p (max l₁ l₂) : Set (VilenkinGroup p)) := by
  by_cases hne : ((g₁ +ᵥ (openSubgroup p l₁ : Set (VilenkinGroup p))) ∩
      (g₂ +ᵥ (openSubgroup p l₂ : Set (VilenkinGroup p)))).Nonempty
  · obtain ⟨x, ⟨u₁, hu₁, hux₁⟩, ⟨u₂, hu₂, hux₂⟩⟩ := hne
    dsimp only at hux₁ hux₂; rw [vadd_eq_add] at hux₁ hux₂
    refine Or.inr ⟨x, ?_⟩; ext y
    simp only [mem_inter_iff, mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    refine ⟨?_, fun ⟨w, hw, hw_eq⟩ ↦ ?_⟩
    · rintro ⟨⟨v₁, hv₁, hvy₁⟩, ⟨v₂, hv₂, hvy₂⟩⟩
      refine ⟨y - x, fun j hj ↦ ?_, by abel⟩
      rcases le_max_iff.mp hj with h1 | h2
      · rw [show y - x = v₁ - u₁ by rw [← hvy₁, ← hux₁]; abel]
        exact (openSubgroup p l₁).sub_mem hv₁ hu₁ j h1
      · rw [show y - x = v₂ - u₂ by rw [← hvy₂, ← hux₂]; abel]
        exact (openSubgroup p l₂).sub_mem hv₂ hu₂ j h2
    · rw [← hw_eq]
      exact ⟨⟨u₁ + w, (openSubgroup p l₁).add_mem hu₁
          (openSubgroup_antitone p (le_max_left _ _) hw), by rw [← hux₁]; abel⟩,
        ⟨u₂ + w, (openSubgroup p l₂).add_mem hu₂
          (openSubgroup_antitone p (le_max_right _ _) hw), by rw [← hux₂]; abel⟩⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

private lemma isPiSystem_cosets (p : ℕ) :
    IsPiSystem
      {s : Set (VilenkinGroup p) |
        s = ∅ ∨ ∃ (g : VilenkinGroup p) (l : ℤ),
          s = g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))} := by
  rintro s₁ (rfl | ⟨g₁, l₁, rfl⟩) s₂ hs₂ _
  · left; simp
  · rcases hs₂ with rfl | ⟨g₂, l₂, rfl⟩
    · left; simp
    · rcases vadd_openSubgroup_inter p g₁ g₂ l₁ l₂ with h | ⟨x, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, max l₁ l₂, h⟩

private lemma indicator_vadd_openSubgroup_isLocalConstSupport (p : ℕ) {K M : ℤ}
    (hKM : K ≤ M) (x : VilenkinGroup p) (hx : x ∈ openSubgroup p K) :
    IsLocalConstSupport p M K ((x +ᵥ (openSubgroup p M : Set (VilenkinGroup p))).indicator 1) := by
  refine ⟨fun y hy ↦ Set.indicator_of_notMem ?_ _, fun y u hu ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact hy ((openSubgroup p K).add_mem hx (openSubgroup_antitone p hKM hv))
  · have hmem : y + u ∈ x +ᵥ (openSubgroup p M : Set (VilenkinGroup p)) ↔
        y ∈ x +ᵥ (openSubgroup p M : Set (VilenkinGroup p)) := by
      simp only [mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v - u, (openSubgroup p M).sub_mem hv hu,
          by calc x + (v - u) = (x + v) - u := by abel
            _ = (y + u) - u := by rw [h]
            _ = y := by abel⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨v + u, (openSubgroup p M).add_mem hv hu,
          by calc x + (v + u) = (x + v) + u := by abel
            _ = y + u := by rw [h]⟩⟩
    by_cases hy : y ∈ x +ᵥ (openSubgroup p M : Set (VilenkinGroup p)) <;> simp [hmem, hy]

private lemma indicatorConstLp_vadd_openSubgroup_mem (p : ℕ) [Fact (1 < p)] {K M : ℤ}
    (hKM : K ≤ M) (x : VilenkinGroup p) (hx : x ∈ openSubgroup p K)
    {s : Set (VilenkinGroup p)} (hs_eq : s = x +ᵥ (openSubgroup p M : Set (VilenkinGroup p)))
    (hs : MeasurableSet s) (hfin : haarMeasure p s ≠ ∞) :
    indicatorConstLp 2 hs hfin (1 : ℂ) ∈ (stepSubmodule p).topologicalClosure := by
  have hφ := indicator_vadd_openSubgroup_isLocalConstSupport p hKM x hx
  have heq : indicatorConstLp 2 hs hfin (1 : ℂ) =
      (isLocalConstSupport_memLp p M K hφ 2).toLp _ := by
    have h1 : (indicatorConstLp 2 hs hfin (1 : ℂ) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
        s.indicator 1 := indicatorConstLp_coeFn
    have h2 := (isLocalConstSupport_memLp p M K hφ 2).coeFn_toLp
    refine Lp.ext ?_
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2, hs_eq]
  rw [heq]
  exact Submodule.le_topologicalClosure _ (mem_stepSubmodule_of_isLocalConstSupport hKM hφ)

private lemma tendsto_indicatorConstLp_iUnion (p : ℕ)
    {g : ℕ → Set (VilenkinGroup p)} (hg_mono : Monotone g) (hg_meas : ∀ n, MeasurableSet (g n))
    {S : Set (VilenkinGroup p)} (hS_eq : (⋃ n, g n) = S)
    (hS_meas : MeasurableSet S) (hS_fin : haarMeasure p S ≠ ∞) :
    Tendsto (fun n ↦ indicatorConstLp 2 (hg_meas n)
      (measure_lt_top_of_subset (hS_eq ▸ subset_iUnion g n) hS_fin).ne (1 : ℂ)) atTop
      (𝓝 (indicatorConstLp 2 hS_meas hS_fin (1 : ℂ))) := by
  refine tendsto_indicatorConstLp_set (by norm_num) ?_
  have hsub : ∀ n, g n ⊆ S := fun n ↦ hS_eq ▸ subset_iUnion g n
  have hsym : ∀ n, symmDiff (g n) S = S \ g n := fun n ↦ by
    rw [symmDiff_eq_sup_sdiff_inf, sup_eq_right.mpr (hsub n), inf_eq_left.mpr (hsub n)]
  have hU := MeasureTheory.tendsto_measure_iUnion_atTop (μ := haarMeasure p) hg_mono
  rw [hS_eq] at hU
  have hdiff : ∀ n, haarMeasure p (S \ g n) = haarMeasure p S - haarMeasure p (g n) := fun n ↦
    measure_sdiff (hsub n) (hg_meas n).nullMeasurableSet
      (measure_lt_top_of_subset (hsub n) hS_fin).ne
  simp_rw [hsym, hdiff]
  simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hU (Or.inl hS_fin)

private lemma indicatorConstLp_inter_compact_mem_closure (p : ℕ) [Fact (1 < p)] (N : ℕ) :
    ∀ (s : Set (VilenkinGroup p)) (hs : MeasurableSet s),
      indicatorConstLp 2 (hs.inter (openSubgroup p (-(N : ℤ))).isOpen.measurableSet)
        (measure_lt_top_of_subset Set.inter_subset_right
          (isCompact_openSubgroup p (-(N : ℤ))).measure_lt_top.ne).ne
        (1 : ℂ) ∈ (stepSubmodule p).topologicalClosure := by
  let Kset : Set (VilenkinGroup p) := openSubgroup p (-(N : ℤ))
  have hK_meas : MeasurableSet Kset := (openSubgroup p (-(N : ℤ))).isOpen.measurableSet
  have hK_fin : haarMeasure p Kset ≠ ∞ := (isCompact_openSubgroup p (-(N : ℤ))).measure_lt_top.ne
  let ℬ : Set (Set (VilenkinGroup p)) :=
    {s | s = ∅ ∨ ∃ (g : VilenkinGroup p) (l : ℤ),
      s = g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))}
  have h_eq : (inferInstance : MeasurableSpace (VilenkinGroup p)) =
      MeasurableSpace.generateFrom ℬ := by
    rw [BorelSpace.measurable_eq (α := VilenkinGroup p)]
    exact (isTopologicalBasis_cosets p).borel_eq_generateFrom
  refine MeasurableSpace.induction_on_inter h_eq (isPiSystem_cosets p) ?empty ?basic ?compl ?union
  · simp only [Set.empty_inter, indicatorConstLp_empty]
    exact (stepSubmodule p).topologicalClosure.zero_mem
  · rintro s (rfl | ⟨g, l, rfl⟩)
    · simp only [Set.empty_inter, indicatorConstLp_empty]
      exact (stepSubmodule p).topologicalClosure.zero_mem
    · rcases vadd_openSubgroup_inter p g 0 l (-(N : ℤ)) with h_empty | ⟨x, hinter⟩
      · have h0 : (g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) ∩ Kset = ∅ := by
          simpa [Kset] using h_empty
        have hz : ∀ (hm : MeasurableSet ((g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) ∩ Kset))
            (hf : haarMeasure p ((g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) ∩ Kset) ≠ ∞),
            indicatorConstLp 2 hm hf (1 : ℂ) = 0 := fun hm hf ↦ by
          refine Lp.ext ?_
          have hc : (indicatorConstLp 2 hm hf (1 : ℂ) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
              ((g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) ∩ Kset).indicator 1 :=
            indicatorConstLp_coeFn
          filter_upwards [hc, Lp.coeFn_zero ℂ 2 (haarMeasure p)] with y hy1 hy2
          rw [hy1, hy2, Pi.zero_apply, h0]; simp
        rw [hz]; exact (stepSubmodule p).topologicalClosure.zero_mem
      · have hinter' : (g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) ∩ Kset =
            x +ᵥ (openSubgroup p (max l (-(N : ℤ))) : Set (VilenkinGroup p)) := by
          simpa [Kset] using hinter
        have hxx : x ∈ x +ᵥ (openSubgroup p (max l (-(N : ℤ))) : Set (VilenkinGroup p)) :=
          ⟨0, zero_mem _, by simp⟩
        rw [← hinter'] at hxx
        exact indicatorConstLp_vadd_openSubgroup_mem p (le_max_right l (-(N : ℤ))) x hxx.2 hinter'
          (((openSubgroup p l).isOpen.vadd g).measurableSet.inter hK_meas)
          (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne
  · intro s hs hmem
    have hK_mem : indicatorConstLp 2 hK_meas hK_fin (1 : ℂ) ∈
        (stepSubmodule p).topologicalClosure :=
      @indicatorConstLp_vadd_openSubgroup_mem p _ (-(N : ℤ)) (-(N : ℤ)) le_rfl 0 (zero_mem _)
        Kset (by rw [zero_vadd]) hK_meas hK_fin
    have hsub_lp : indicatorConstLp 2 (hs.compl.inter hK_meas)
        (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne (1 : ℂ) =
        indicatorConstLp 2 hK_meas hK_fin (1 : ℂ) -
        indicatorConstLp 2 (hs.inter hK_meas)
          (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne (1 : ℂ) := by
      have h1 : (indicatorConstLp 2 (hs.compl.inter hK_meas)
          (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne (1 : ℂ) :
          VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] (sᶜ ∩ Kset).indicator 1 := indicatorConstLp_coeFn
      have h3 : (indicatorConstLp 2 hK_meas hK_fin (1 : ℂ) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
          Kset.indicator 1 := indicatorConstLp_coeFn
      have h4 : (indicatorConstLp 2 (hs.inter hK_meas)
          (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne (1 : ℂ) :
          VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] (s ∩ Kset).indicator 1 := indicatorConstLp_coeFn
      refine Lp.ext ?_
      filter_upwards [h1, Lp.coeFn_sub (indicatorConstLp 2 hK_meas hK_fin (1 : ℂ))
          (indicatorConstLp 2 (hs.inter hK_meas)
            (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne (1 : ℂ)),
          h3, h4] with y hy1 hy2 hy3 hy4
      rw [hy1, hy2, Pi.sub_apply, hy3, hy4]
      by_cases hyK : y ∈ Kset <;> by_cases hys : y ∈ s <;> simp [hyK, hys]
    rw [hsub_lp]; exact (stepSubmodule p).topologicalClosure.sub_mem hK_mem hmem
  · intro f hdisj hf_meas hf_mem
    let g : ℕ → Set (VilenkinGroup p) := fun n ↦ (⋃ i < n, f i) ∩ Kset
    have hg_meas : ∀ n, MeasurableSet (g n) := fun n ↦
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hf_meas _).inter hK_meas
    have hfin_lt : ∀ s : Set (VilenkinGroup p), haarMeasure p (s ∩ Kset) ≠ ∞ := fun _ ↦
      (measure_lt_top_of_subset Set.inter_subset_right hK_fin).ne
    have hg_sum : ∀ n, indicatorConstLp 2 (hg_meas n) (hfin_lt _) (1 : ℂ) =
        ∑ i ∈ Finset.range n,
          indicatorConstLp 2 ((hf_meas i).inter hK_meas) (hfin_lt _) (1 : ℂ) := by
      intro n; induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]; refine Lp.ext ?_
        have h1 : (indicatorConstLp 2 (hg_meas 0) (hfin_lt _) (1 : ℂ) :
            VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] (g 0).indicator 1 := indicatorConstLp_coeFn
        filter_upwards [h1, Lp.coeFn_zero ℂ 2 (haarMeasure p)] with y hy1 hy2
        rw [hy1, hy2]; exact Set.indicator_of_notMem (fun h ↦ by simp [g] at h) _
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]; refine Lp.ext ?_
        have h1 : (indicatorConstLp 2 (hg_meas (n + 1)) (hfin_lt _) (1 : ℂ) :
            VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] (g (n + 1)).indicator 1 :=
          indicatorConstLp_coeFn
        have h3 : (indicatorConstLp 2 (hg_meas n) (hfin_lt _) (1 : ℂ) :
            VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] (g n).indicator 1 := indicatorConstLp_coeFn
        have h4 : (indicatorConstLp 2 ((hf_meas n).inter hK_meas) (hfin_lt _) (1 : ℂ) :
            VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] (f n ∩ Kset).indicator 1 :=
          indicatorConstLp_coeFn
        have hdisj_n : Disjoint (g n) (f n ∩ Kset) :=
          Set.disjoint_left.mpr fun y ⟨hu, _⟩ ⟨hn, _⟩ ↦ by
          simp only [mem_iUnion, exists_prop] at hu
          exact let ⟨i, hi, hyi⟩ := hu; Set.disjoint_left.mp (hdisj hi.ne) hyi hn
        have hunion : g (n + 1) = g n ∪ (f n ∩ Kset) := by
          ext y; simp only [g, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
          exact ⟨fun ⟨⟨i, hi, hyi⟩, hyK⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun h ↦ Or.inl ⟨⟨i, h, hyi⟩, hyK⟩) (fun h ↦ Or.inr ⟨h ▸ hyi, hyK⟩),
            fun h ↦ h.elim (fun ⟨⟨i, hi, hyi⟩, hyK⟩ ↦ ⟨⟨i, Nat.lt_succ_of_lt hi, hyi⟩, hyK⟩)
              (fun ⟨hyn, hyK⟩ ↦ ⟨⟨n, Nat.lt_succ_self n, hyn⟩, hyK⟩)⟩
        filter_upwards [h1, Lp.coeFn_add (indicatorConstLp 2 (hg_meas n) (hfin_lt _) (1 : ℂ))
            (indicatorConstLp 2 ((hf_meas n).inter hK_meas) (hfin_lt _) (1 : ℂ)),
            h3, h4] with y hy1 hy2 hy3 hy4
        rw [hy1, hy2, Pi.add_apply, hy3, hy4, hunion, Set.indicator_union_of_disjoint hdisj_n]
    have hg_mem : ∀ n, indicatorConstLp 2 (hg_meas n) (hfin_lt _) (1 : ℂ) ∈
        (stepSubmodule p).topologicalClosure := fun n ↦ by
      rw [hg_sum n]; exact (stepSubmodule p).topologicalClosure.sum_mem fun i _ ↦ hf_mem i
    have hiU : (⋃ n, g n) = (⋃ i, f i) ∩ Kset := by
      ext x; simp only [g, mem_iUnion, mem_inter_iff, exists_prop]
      exact ⟨fun ⟨n, ⟨i, _, hxi⟩, hxK⟩ ↦ ⟨⟨i, hxi⟩, hxK⟩,
        fun ⟨⟨i, hxi⟩, hxK⟩ ↦ ⟨i + 1, ⟨i, Nat.lt_succ_self i, hxi⟩, hxK⟩⟩
    have hg_mono : Monotone g := fun m n hmn x ⟨hu, hxK⟩ ↦ by
      refine ⟨?_, hxK⟩; simp only [mem_iUnion, exists_prop] at hu ⊢
      obtain ⟨i, hi, hxi⟩ := hu; exact ⟨i, hi.trans_le hmn, hxi⟩
    exact (stepSubmodule p).isClosed_topologicalClosure.mem_of_tendsto
      (tendsto_indicatorConstLp_iUnion p hg_mono hg_meas hiU
        ((MeasurableSet.iUnion hf_meas).inter hK_meas) (hfin_lt _))
      (Filter.Eventually.of_forall hg_mem)

theorem dense_stepSubmodule (p : ℕ) [Fact (1 < p)] :
    Dense (stepSubmodule p : Set (Lp ℂ 2 (haarMeasure p))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  refine Lp.induction (E := ℂ) (p := 2) (μ := haarMeasure p) (by norm_num)
    (fun z ↦ z ∈ (stepSubmodule p).topologicalClosure) ?_ ?_
    (stepSubmodule p).isClosed_topologicalClosure x
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : indicatorConstLp 2 hs hμs.ne c = c • indicatorConstLp 2 hs hμs.ne (1 : ℂ) := by
      have h1 : (indicatorConstLp 2 hs hμs.ne c : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
          s.indicator (fun _ ↦ c) := indicatorConstLp_coeFn
      have h3 : (indicatorConstLp 2 hs hμs.ne (1 : ℂ) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
          s.indicator 1 := indicatorConstLp_coeFn
      refine Lp.ext ?_
      filter_upwards [h1, Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℂ)), h3]
        with z hz1 hz2 hz3
      rw [hz1, hz2, Pi.smul_apply, hz3, smul_eq_mul]
      by_cases hz : z ∈ s <;> simp [hz]
    rw [hc]; refine (stepSubmodule p).topologicalClosure.smul_mem c ?_
    have hK_cov : (⋃ N : ℕ, (openSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p))) = Set.univ := by
      ext z; simp only [mem_iUnion, SetLike.mem_coe, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := z.eventually_zero; exact ⟨(1 - k).toNat, fun j hj ↦ hk j (by omega)⟩
    have hiU : (⋃ N : ℕ, s ∩ (openSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p))) = s := by
      rw [← Set.inter_iUnion, hK_cov, Set.inter_univ]
    have hmono : Monotone (fun N : ℕ ↦
        s ∩ (openSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p))) := fun m n hmn ↦
      Set.inter_subset_inter_right s (openSubgroup_antitone p (by omega))
    exact (stepSubmodule p).isClosed_topologicalClosure.mem_of_tendsto
      (tendsto_indicatorConstLp_iUnion p hmono
        (fun N ↦ hs.inter (openSubgroup p (-(N : ℤ))).isOpen.measurableSet) hiU hs hμs.ne)
      (Filter.Eventually.of_forall fun N ↦ indicatorConstLp_inter_compact_mem_closure p N s hs)
  · intro f g _ _ _ hmf hmg; exact (stepSubmodule p).topologicalClosure.add_mem hmf hmg

private noncomputable def stepRep (p : ℕ) [Fact (1 < p)] (u : stepSubmodule p) :
    VilenkinGroup p → ℂ :=
  u.2.choose_spec.choose_spec.choose

private lemma stepRep_spec (p : ℕ) [Fact (1 < p)] (u : stepSubmodule p) :
    ∃ (L K : ℤ) (hf : IsLocalConstSupport p L K (stepRep p u)),
      K ≤ L ∧ (isLocalConstSupport_memLp p L K hf 2).toLp (stepRep p u) = u.1 :=
  ⟨u.2.choose, u.2.choose_spec.choose, u.2.choose_spec.choose_spec.choose_spec.choose,
    u.2.choose_spec.choose_spec.choose_spec.choose_spec⟩

private lemma stepRep_eq_of_toLp {p : ℕ} [Fact (1 < p)] {L K : ℤ} (_hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f)
    (u : stepSubmodule p) (hu : u.1 = (isLocalConstSupport_memLp p L K hf 2).toLp f) :
    stepRep p u = f := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  obtain ⟨L', K', hf', _, h'⟩ := stepRep_spec p u
  have hae : stepRep p u =ᵐ[haarMeasure p] f := by
    filter_upwards [(isLocalConstSupport_memLp p L' K' hf' 2).coeFn_toLp,
        (isLocalConstSupport_memLp p L K hf 2).coeFn_toLp] with x hx1 hx2
    rw [← hx1, h', hu, hx2]
  exact MeasureTheory.Measure.eq_of_ae_eq hae
    (isLocalConstSupport_continuous p L' K' hf') (isLocalConstSupport_continuous p L K hf)

private lemma fourierIntegral_linearity_add (p : ℕ) [Fact (1 < p)] {f g : VilenkinGroup p → ℂ}
    (hf : Integrable f (haarMeasure p)) (hg : Integrable g (haarMeasure p)) (ξ : VilenkinGroup p) :
    fourierIntegral p (f + g) ξ = fourierIntegral p f ξ + fourierIntegral p g ξ := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  have hmul : ∀ h : VilenkinGroup p → ℂ, Integrable h (haarMeasure p) →
      Integrable (fun x ↦ h x * starRingEnd ℂ (pairing p ξ x)) (haarMeasure p) := fun h hh ↦
    hh.mul_bdd (c := 1)
      (Complex.continuous_conj.comp (continuous_pairing_right p ξ)).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [norm_pairing])
  rw [fourierIntegral_def, fourierIntegral_def, fourierIntegral_def]
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (hmul f hf) (hmul g hg)

private lemma fourierIntegral_linearity_smul (p : ℕ) [Fact (1 < p)] (c : ℂ)
    (f : VilenkinGroup p → ℂ) (ξ : VilenkinGroup p) :
    fourierIntegral p (c • f) ξ = c * fourierIntegral p f ξ := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  rw [fourierIntegral_def, fourierIntegral_def, ← integral_const_mul]
  congr 1; ext x; simp [smul_eq_mul, mul_assoc]

private noncomputable def stepFourierToFun (p : ℕ) [Fact (1 < p)] (u : stepSubmodule p) :
    stepSubmodule p :=
  let hf := (stepRep_spec p u).choose_spec.choose_spec.choose
  let hKL := (stepRep_spec p u).choose_spec.choose_spec.choose_spec.1
  ⟨(isLocalConstSupport_memLp _ _ _ (fourierIntegral_isLocalConstSupport p hKL hf) 2).toLp
      (fourierIntegral p (stepRep p u)),
    mem_stepSubmodule_of_isLocalConstSupport (neg_le_neg hKL)
      (fourierIntegral_isLocalConstSupport p hKL hf)⟩

private lemma stepFourierToFun_eq {p : ℕ} [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f)
    (u : stepSubmodule p) (hu : u.1 = (isLocalConstSupport_memLp p L K hf 2).toLp f) :
    (stepFourierToFun p u).1 =
      (isLocalConstSupport_memLp p (-K) (-L)
        (fourierIntegral_isLocalConstSupport p hKL hf) 2).toLp (fourierIntegral p f) := by
  have hrep := stepRep_eq_of_toLp hKL hf u hu
  have h1 : ((stepFourierToFun p u).1 : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
      fourierIntegral p (stepRep p u) :=
    (isLocalConstSupport_memLp _ _ _ (fourierIntegral_isLocalConstSupport p
      (stepRep_spec p u).choose_spec.choose_spec.choose_spec.1
      (stepRep_spec p u).choose_spec.choose_spec.choose) 2).coeFn_toLp
  have h2 := (isLocalConstSupport_memLp p (-K) (-L)
    (fourierIntegral_isLocalConstSupport p hKL hf) 2).coeFn_toLp
  refine Lp.ext ?_; filter_upwards [h1, h2] with ξ hξ1 hξ2; rw [hξ1, hξ2, hrep]

private noncomputable def stepFourierInvFun (p : ℕ) [Fact (1 < p)] (v : stepSubmodule p) :
    stepSubmodule p :=
  let hg := (stepRep_spec p v).choose_spec.choose_spec.choose
  let hKL := (stepRep_spec p v).choose_spec.choose_spec.choose_spec.1
  ⟨(isLocalConstSupport_memLp _ _ _ (invFourierIntegral_isLocalConstSupport p hKL hg) 2).toLp
      (invFourierIntegral p (stepRep p v)),
    mem_stepSubmodule_of_isLocalConstSupport (neg_le_neg hKL)
      (invFourierIntegral_isLocalConstSupport p hKL hg)⟩

private lemma stepFourierInvFun_eq {p : ℕ} [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {g : VilenkinGroup p → ℂ} (hg : IsLocalConstSupport p L K g)
    (v : stepSubmodule p) (hv : v.1 = (isLocalConstSupport_memLp p L K hg 2).toLp g) :
    (stepFourierInvFun p v).1 =
      (isLocalConstSupport_memLp p (-K) (-L)
        (invFourierIntegral_isLocalConstSupport p hKL hg) 2).toLp (invFourierIntegral p g) := by
  have hrep := stepRep_eq_of_toLp hKL hg v hv
  have h1 : ((stepFourierInvFun p v).1 : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
      invFourierIntegral p (stepRep p v) :=
    (isLocalConstSupport_memLp _ _ _ (invFourierIntegral_isLocalConstSupport p
      (stepRep_spec p v).choose_spec.choose_spec.choose_spec.1
      (stepRep_spec p v).choose_spec.choose_spec.choose) 2).coeFn_toLp
  have h2 := (isLocalConstSupport_memLp p (-K) (-L)
    (invFourierIntegral_isLocalConstSupport p hKL hg) 2).coeFn_toLp
  refine Lp.ext ?_; filter_upwards [h1, h2] with x hx1 hx2; rw [hx1, hx2, hrep]

private noncomputable def stepFourierLinEquiv (p : ℕ) [Fact (1 < p)] :
    stepSubmodule p ≃ₗ[ℂ] stepSubmodule p where
  toFun := stepFourierToFun p
  invFun := stepFourierInvFun p
  left_inv u := by
    ext1; obtain ⟨L, K, hf, hKL, hu⟩ := stepRep_spec p u
    have hF := fourierIntegral_isLocalConstSupport p hKL hf
    rw [stepFourierInvFun_eq (neg_le_neg hKL) hF (stepFourierToFun p u)
      (stepFourierToFun_eq hKL hf u hu.symm), ← hu]
    refine Lp.ext ?_
    filter_upwards [(isLocalConstSupport_memLp p (- -L) (- -K)
        (invFourierIntegral_isLocalConstSupport p (neg_le_neg hKL) hF) 2).coeFn_toLp,
        (isLocalConstSupport_memLp p L K hf 2).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, invFourierIntegral_fourierIntegral_of_isLocalConstSupport p hKL hf x]
  right_inv v := by
    ext1; obtain ⟨L, K, hg, hKL, hv⟩ := stepRep_spec p v
    have hG := invFourierIntegral_isLocalConstSupport p hKL hg
    rw [stepFourierToFun_eq (neg_le_neg hKL) hG (stepFourierInvFun p v)
      (stepFourierInvFun_eq hKL hg v hv.symm), ← hv]
    refine Lp.ext ?_
    filter_upwards [(isLocalConstSupport_memLp p (- -L) (- -K)
        (fourierIntegral_isLocalConstSupport p (neg_le_neg hKL) hG) 2).coeFn_toLp,
        (isLocalConstSupport_memLp p L K hg 2).coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1, hξ2, fourierIntegral_invFourierIntegral_of_isLocalConstSupport p hKL hg ξ]
  map_add' u v := by
    ext1
    obtain ⟨L₁, K₁, hf₁, hKL₁, h1⟩ := stepRep_spec p u
    obtain ⟨L₂, K₂, hf₂, hKL₂, h2⟩ := stepRep_spec p v
    let L := max L₁ L₂; let K := min K₁ K₂
    have hKL : K ≤ L := le_trans (min_le_left _ _) (le_trans hKL₁ (le_max_left _ _))
    have hf₁' := isLocalConstSupport_mono (le_max_left L₁ L₂) (min_le_left K₁ K₂) hf₁
    have hf₂' := isLocalConstSupport_mono (le_max_right L₁ L₂) (min_le_right K₁ K₂) hf₂
    have hf₁₂ := isLocalConstSupport_add hf₁' hf₂'
    have hsum : (u + v).1 =
        (isLocalConstSupport_memLp p L K hf₁₂ 2).toLp (stepRep p u + stepRep p v) := by
      change u.1 + v.1 = _; rw [← h1, ← h2]
      exact (MemLp.toLp_add (isLocalConstSupport_memLp p L K hf₁' 2)
        (isLocalConstSupport_memLp p L K hf₂' 2)).symm
    change (stepFourierToFun p (u + v)).1 = (stepFourierToFun p u).1 + (stepFourierToFun p v).1
    rw [stepFourierToFun_eq hKL hf₁₂ (u + v) hsum,
      stepFourierToFun_eq hKL₁ hf₁ u h1.symm, stepFourierToFun_eq hKL₂ hf₂ v h2.symm]
    let m12 := isLocalConstSupport_memLp p (-K) (-L)
      (fourierIntegral_isLocalConstSupport p hKL hf₁₂) 2
    let m1 := isLocalConstSupport_memLp p (-K₁) (-L₁)
      (fourierIntegral_isLocalConstSupport p hKL₁ hf₁) 2
    let m2 := isLocalConstSupport_memLp p (-K₂) (-L₂)
      (fourierIntegral_isLocalConstSupport p hKL₂ hf₂) 2
    refine Lp.ext ?_
    filter_upwards [m12.coeFn_toLp, Lp.coeFn_add (m1.toLp _) (m2.toLp _),
        m1.coeFn_toLp, m2.coeFn_toLp] with ξ hξ1 hξ2 hξ3 hξ4
    rw [hξ1, hξ2, Pi.add_apply, hξ3, hξ4]
    exact fourierIntegral_linearity_add p (isLocalConstSupport_integrable p L₁ K₁ hf₁)
      (isLocalConstSupport_integrable p L₂ K₂ hf₂) ξ
  map_smul' c u := by
    ext1; obtain ⟨L, K, hf, hKL, hu⟩ := stepRep_spec p u
    have hcf := isLocalConstSupport_smul c hf
    have hsm : (c • u).1 = (isLocalConstSupport_memLp p L K hcf 2).toLp (c • stepRep p u) := by
      change c • u.1 = _; rw [← hu, MemLp.toLp_const_smul]
    change (stepFourierToFun p (c • u)).1 = c • (stepFourierToFun p u).1
    rw [stepFourierToFun_eq hKL hcf (c • u) hsm, stepFourierToFun_eq hKL hf u hu.symm]
    let m1 := isLocalConstSupport_memLp p (-K) (-L)
      (fourierIntegral_isLocalConstSupport p hKL hcf) 2
    let m2 := isLocalConstSupport_memLp p (-K) (-L)
      (fourierIntegral_isLocalConstSupport p hKL hf) 2
    refine Lp.ext ?_
    filter_upwards [m1.coeFn_toLp, Lp.coeFn_smul c (m2.toLp _), m2.coeFn_toLp]
      with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, Pi.smul_apply, smul_eq_mul, hξ3, fourierIntegral_linearity_smul]

private lemma denseRange_stepSubmodule (p : ℕ) [Fact (1 < p)] :
    DenseRange (stepSubmodule p).subtype := by
  rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype]; exact dense_stepSubmodule p

private lemma l2_norm_sq_eq_integral (p : ℕ) (F : Lp ℂ 2 (haarMeasure p)) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂(haarMeasure p) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) F, L2.inner_def]
  change RCLike.re (∫ x, ⟪F x, F x⟫_ℂ ∂(haarMeasure p)) = _
  rw [← integral_re (L2.integrable_inner F F)]
  exact integral_congr_ae (.of_forall fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (F x)).symm)

private lemma exists_common_ae_subseq {p : ℕ}
    {f g : ℕ → Lp ℂ 2 (haarMeasure p)} {F G : Lp ℂ 2 (haarMeasure p)}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ x ∂(haarMeasure p), Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (F x))) ∧
      (∀ᵐ x ∂(haarMeasure p), Tendsto (fun k ↦ g (φ k) x) atTop (𝓝 (G x))) := by
  obtain ⟨ns, hns_mono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  exact ⟨ns ∘ ms, hns_mono.comp hms_mono, hns.mono fun _ hx ↦ hx.comp hms_mono.tendsto_atTop, hms⟩

private lemma stepFourierLinEquiv_norm (p : ℕ) [Fact (1 < p)] (u : stepSubmodule p) :
    ‖(stepSubmodule p).subtype (stepFourierLinEquiv p u)‖ = ‖(stepSubmodule p).subtype u‖ := by
  obtain ⟨L, K, hf, hKL, hu⟩ := stepRep_spec p u
  have hF := fourierIntegral_isLocalConstSupport p hKL hf
  have hsub : (stepSubmodule p).subtype (stepFourierLinEquiv p u) =
      (isLocalConstSupport_memLp p (-K) (-L) hF 2).toLp (fourierIntegral p (stepRep p u)) :=
    stepFourierToFun_eq hKL hf u hu.symm
  have hnorm_sq : ∀ F : Lp ℂ 2 (haarMeasure p),
      ‖F‖ ^ 2 = (∫ x, (F x) * starRingEnd ℂ (F x) ∂(haarMeasure p)).re := fun F ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) F, L2.inner_def]
    exact congrArg Complex.re <| integral_congr_ae
      (.of_forall fun x ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
  have hsq : ‖(stepSubmodule p).subtype (stepFourierLinEquiv p u)‖ ^ 2 =
      ‖(stepSubmodule p).subtype u‖ ^ 2 := by
    rw [hnorm_sq, hnorm_sq]
    have hl : (∫ ξ, ((stepSubmodule p).subtype (stepFourierLinEquiv p u)) ξ *
          starRingEnd ℂ (((stepSubmodule p).subtype (stepFourierLinEquiv p u)) ξ)
          ∂(haarMeasure p)) =
        ∫ ξ, fourierIntegral p (stepRep p u) ξ *
          starRingEnd ℂ (fourierIntegral p (stepRep p u) ξ) ∂(haarMeasure p) := by
      refine integral_congr_ae ?_
      filter_upwards [hsub ▸ (isLocalConstSupport_memLp p (-K) (-L) hF 2).coeFn_toLp]
        with ξ hξ; rw [hξ]
    have hr : (∫ x, ((stepSubmodule p).subtype u) x *
          starRingEnd ℂ (((stepSubmodule p).subtype u) x) ∂(haarMeasure p)) =
        ∫ x, stepRep p u x * starRingEnd ℂ (stepRep p u x) ∂(haarMeasure p) := by
      refine integral_congr_ae ?_
      filter_upwards [hu ▸ (isLocalConstSupport_memLp p L K hf 2).coeFn_toLp] with x hx
      change u.1 x * starRingEnd ℂ (u.1 x) = _; rw [hx]
    rw [hl, hr, integral_mul_conj_fourierIntegral_of_isLocalConstSupport p hKL hf hf]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unitary Plancherel equivalence `L²(G_p, μ) ≃ₗᵢ[ℂ] L²(G_p, μ)` extending the Fourier transform
on locally constant compactly supported step functions. -/
noncomputable def plancherelEquiv (p : ℕ) [Fact (1 < p)] :
    Lp ℂ 2 (haarMeasure p) ≃ₗᵢ[ℂ] Lp ℂ 2 (haarMeasure p) :=
  (stepFourierLinEquiv p).extendOfIsometry (stepSubmodule p).subtype (stepSubmodule p).subtype
    (denseRange_stepSubmodule p) (denseRange_stepSubmodule p) (stepFourierLinEquiv_norm p)

theorem plancherelEquiv_toLp_of_isLocalConstSupport (p : ℕ) [Fact (1 < p)] {L K : ℤ} (hKL : K ≤ L)
    {f : VilenkinGroup p → ℂ} (hf : IsLocalConstSupport p L K f) :
    plancherelEquiv p ((isLocalConstSupport_memLp p L K hf 2).toLp f) =
      (isLocalConstSupport_memLp p (-K) (-L)
        (fourierIntegral_isLocalConstSupport p hKL hf) 2).toLp (fourierIntegral p f) := by
  let u : stepSubmodule p :=
    ⟨(isLocalConstSupport_memLp p L K hf 2).toLp f, mem_stepSubmodule_of_isLocalConstSupport hKL hf⟩
  have h := LinearEquiv.extendOfIsometry_eq (stepFourierLinEquiv p) (stepSubmodule p).subtype
    (stepSubmodule p).subtype (denseRange_stepSubmodule p) (denseRange_stepSubmodule p)
    (stepFourierLinEquiv_norm p) u
  change plancherelEquiv p u.1 = (stepFourierToFun p u).1 at h
  rw [h]; exact stepFourierToFun_eq hKL hf u rfl

theorem plancherelEquiv_symm_toLp_of_isLocalConstSupport (p : ℕ) [Fact (1 < p)] {L K : ℤ}
    (hKL : K ≤ L) {g : VilenkinGroup p → ℂ} (hg : IsLocalConstSupport p L K g) :
    (plancherelEquiv p).symm ((isLocalConstSupport_memLp p L K hg 2).toLp g) =
      (isLocalConstSupport_memLp p (-K) (-L)
        (invFourierIntegral_isLocalConstSupport p hKL hg) 2).toLp (invFourierIntegral p g) := by
  let v : stepSubmodule p :=
    ⟨(isLocalConstSupport_memLp p L K hg 2).toLp g, mem_stepSubmodule_of_isLocalConstSupport hKL hg⟩
  have h := LinearEquiv.extendOfIsometry_symm_eq (stepFourierLinEquiv p) (stepSubmodule p).subtype
    (stepSubmodule p).subtype (denseRange_stepSubmodule p) (denseRange_stepSubmodule p)
    (stepFourierLinEquiv_norm p) v
  change (plancherelEquiv p).symm v.1 = (stepFourierInvFun p v).1 at h
  rw [h]; exact stepFourierInvFun_eq hKL hg v rfl

theorem plancherelEquiv_inner (p : ℕ) [Fact (1 < p)] (f g : Lp ℂ 2 (haarMeasure p)) :
    ⟪plancherelEquiv p f, plancherelEquiv p g⟫_ℂ = ⟪f, g⟫_ℂ :=
  LinearIsometryEquiv.inner_map_map (plancherelEquiv p) f g

private lemma plancherelEquiv_eq_fourierIntegral_of_support_openSubgroup (p : ℕ) [Fact (1 < p)]
    (N : ℕ) {f : VilenkinGroup p → ℂ} (hsupp : ∀ x, x ∉ openSubgroup p (-(N : ℤ)) → f x = 0)
    (hf1 : Integrable f (haarMeasure p)) (hf2 : MemLp f 2 (haarMeasure p)) :
    ∀ᵐ ξ ∂(haarMeasure p), (plancherelEquiv p (hf2.toLp f)) ξ = fourierIntegral p f ξ := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  let Kset : Set (VilenkinGroup p) := openSubgroup p (-(N : ℤ))
  have hK_meas : MeasurableSet Kset := (openSubgroup p (-(N : ℤ))).isOpen.measurableSet
  have hK_fin : haarMeasure p Kset ≠ ∞ := (isCompact_openSubgroup p (-(N : ℤ))).measure_lt_top.ne
  have hdense : hf2.toLp f ∈ closure (stepSubmodule p : Set (Lp ℂ 2 (haarMeasure p))) :=
    (dense_stepSubmodule p).closure_eq.symm ▸ trivial
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hdense
  let s : ℕ → VilenkinGroup p → ℂ := fun k ↦ Kset.indicator (stepRep p ⟨u k, hu_mem k⟩)
  have hs_spec : ∀ k, ∃ L_k : ℤ, -(N : ℤ) ≤ L_k ∧
      IsLocalConstSupport p L_k (-(N : ℤ)) (s k) := fun k ↦ by
    obtain ⟨L_k, _, hf_k, _, _⟩ := stepRep_spec p ⟨u k, hu_mem k⟩
    refine ⟨max L_k (-(N : ℤ)), le_max_right _ _, fun x hx ↦ by simp [s, Kset, hx], fun x v hv ↦ ?_⟩
    have hvN : v ∈ Kset := openSubgroup_antitone p (le_max_right _ _) hv
    have hmem : x + v ∈ Kset ↔ x ∈ Kset :=
      ⟨fun h ↦ show x ∈ openSubgroup p (-(N : ℤ)) from by
          simpa using (openSubgroup p (-(N : ℤ))).sub_mem h hvN,
        fun h ↦ (openSubgroup p (-(N : ℤ))).add_mem h hvN⟩
    by_cases hx : x ∈ Kset
    · simp [s, hmem.mpr hx, hx, hf_k.2 x v (openSubgroup_antitone p (le_max_left _ _) hv)]
    · simp [s, (hmem.not.mpr hx), hx]
  let sLp : ℕ → Lp ℂ 2 (haarMeasure p) := fun k ↦
    (isLocalConstSupport_memLp p (hs_spec k).choose (-(N : ℤ))
      (hs_spec k).choose_spec.2 2).toLp (s k)
  have hsLp_norm : ∀ k, ‖sLp k - hf2.toLp f‖ ≤ ‖u k - hf2.toLp f‖ := fun k ↦ by
    obtain ⟨L_k, K_k, hf_k, _, huk⟩ := stepRep_spec p ⟨u k, hu_mem k⟩
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (sLp k) (hf2.toLp f), Lp.coeFn_sub (u k) (hf2.toLp f),
        (isLocalConstSupport_memLp p (hs_spec k).choose (-(N : ℤ))
          (hs_spec k).choose_spec.2 2).coeFn_toLp,
        hf2.coeFn_toLp, huk ▸ (isLocalConstSupport_memLp p L_k K_k hf_k 2).coeFn_toLp]
      with x hx1 hx2 hx3 hx4 hx5
    have hx5' : (u k : VilenkinGroup p → ℂ) x = stepRep p ⟨u k, hu_mem k⟩ x := hx5
    rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hx3, hx4, hx5']
    by_cases hxK : x ∈ Kset
    · simp [s, hxK]
    · simp [s, hxK, hsupp x hxK]
  have hsLp_tend : Tendsto sLp atTop (𝓝 (hf2.toLp f)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hsLp_norm
      (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend))
  have hint_tend : Tendsto (fun k ↦ ∫ x, ‖s k x - f x‖ ∂(haarMeasure p)) atTop (𝓝 0) := by
    let u₁ : Lp ℝ 2 (haarMeasure p) := indicatorConstLp 2 hK_meas hK_fin (1 : ℝ)
    have hxu1 : (u₁ : VilenkinGroup p → ℝ) =ᵐ[haarMeasure p] Kset.indicator 1 :=
      indicatorConstLp_coeFn
    have hle : ∀ k, ∫ x, ‖s k x - f x‖ ∂(haarMeasure p) ≤ ‖u₁‖ * ‖sLp k - hf2.toLp f‖ := fun k ↦ by
      let u₂ : Lp ℝ 2 (haarMeasure p) := (Lp.memLp (sLp k - hf2.toLp f)).norm.toLp _
      have hae_eq : (fun x ↦ ‖s k x - f x‖) =ᵐ[haarMeasure p]
          fun x ↦ (u₁ x : ℝ) * (u₂ x : ℝ) := by
        filter_upwards [hxu1, Lp.coeFn_sub (sLp k) (hf2.toLp f),
            (isLocalConstSupport_memLp p (hs_spec k).choose (-(N : ℤ))
              (hs_spec k).choose_spec.2 2).coeFn_toLp,
            hf2.coeFn_toLp, (Lp.memLp (sLp k - hf2.toLp f)).norm.coeFn_toLp]
          with x hx1 hxdiff hxs hxf hx2
        rw [hx1, hx2, hxdiff, Pi.sub_apply, hxs, hxf]
        by_cases hxK : x ∈ Kset
        · simp [s, hxK]
        · simp [s, hxK, hsupp x hxK]
      have hinner : (∫ x, (u₁ x : ℝ) * (u₂ x : ℝ) ∂(haarMeasure p)) = ⟪u₁, u₂⟫_ℝ := by
        rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])
      have hu2_norm : ‖u₂‖ = ‖sLp k - hf2.toLp f‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]; exact Lp.aestronglyMeasurable _
      rw [integral_congr_ae hae_eq, hinner, ← hu2_norm]
      exact real_inner_le_norm u₁ u₂
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle ?_
    simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hsLp_tend)
  have hF_tend : ∀ ξ, Tendsto (fun k ↦ fourierIntegral p (s k) ξ) atTop
      (𝓝 (fourierIntegral p f ξ)) := fun ξ ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hint_tend)
    rw [fourierIntegral_def, fourierIntegral_def, ← integral_sub]
    · refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _)
        ((isLocalConstSupport_integrable p _ _ (hs_spec k).choose_spec.2).sub hf1).norm ?_)
      filter_upwards with x
      rw [← sub_mul, norm_mul, show ‖starRingEnd ℂ (pairing p ξ x)‖ = 1 by simp [norm_pairing],
        mul_one]
    · exact (isLocalConstSupport_integrable p _ _ (hs_spec k).choose_spec.2).mul_bdd (c := 1)
        (Complex.continuous_conj.comp (continuous_pairing_right p ξ)).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [norm_pairing])
    · exact hf1.mul_bdd (c := 1)
        (Complex.continuous_conj.comp (continuous_pairing_right p ξ)).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [norm_pairing])
  obtain ⟨ns, hns_mono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((plancherelEquiv p).continuous.continuousAt.tendsto.comp hsLp_tend)).exists_seq_tendsto_ae
  have hmatch : ∀ k, (plancherelEquiv p (sLp (ns k)) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
      fourierIntegral p (s (ns k)) := fun k ↦ by
    rw [plancherelEquiv_toLp_of_isLocalConstSupport p (hs_spec (ns k)).choose_spec.1
      (hs_spec (ns k)).choose_spec.2]
    exact (isLocalConstSupport_memLp p (-(-(N : ℤ))) (-(hs_spec (ns k)).choose)
      (fourierIntegral_isLocalConstSupport p (hs_spec (ns k)).choose_spec.1
        (hs_spec (ns k)).choose_spec.2) 2).coeFn_toLp
  filter_upwards [hns, ae_all_iff.mpr hmatch] with ξ hξ hmk
  exact tendsto_nhds_unique (hξ.congr fun k ↦ hmk k) ((hF_tend ξ).comp hns_mono.tendsto_atTop)

private lemma tendsto_of_norm_sub_sq_zero {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → E} {b : E} (h : Tendsto (fun k ↦ ‖a k - b‖ ^ 2) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hs
  exact hs.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

theorem plancherelEquiv_eq_fourierIntegral (p : ℕ) [Fact (1 < p)] {f : VilenkinGroup p → ℂ}
    (hf1 : Integrable f (haarMeasure p)) (hf2 : MemLp f 2 (haarMeasure p)) :
    ∀ᵐ ξ ∂(haarMeasure p), (plancherelEquiv p (hf2.toLp f)) ξ = fourierIntegral p f ξ := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  let fN : ℕ → VilenkinGroup p → ℂ := fun N ↦
    (openSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator f
  have hfN1 : ∀ N, Integrable (fN N) (haarMeasure p) := fun N ↦
    hf1.indicator (openSubgroup p (-(N : ℤ))).isOpen.measurableSet
  have hfN2 : ∀ N, MemLp (fN N) 2 (haarMeasure p) := fun N ↦
    hf2.indicator (openSubgroup p (-(N : ℤ))).isOpen.measurableSet.nullMeasurableSet
  have hpt : ∀ x, Tendsto (fun N ↦ fN N x) atTop (𝓝 (f x)) := fun x ↦ by
    obtain ⟨k, hk⟩ := x.eventually_zero
    refine tendsto_atTop_of_eventually_const (i₀ := (1 - k).toNat) fun N hN ↦ ?_
    have hx : x ∈ openSubgroup p (-(N : ℤ)) := fun j hj ↦ hk j (by omega)
    simp [fN, hx]
  have hF_tend : ∀ ξ, Tendsto (fun N ↦ fourierIntegral p (fN N) ξ) atTop
      (𝓝 (fourierIntegral p f ξ)) := fun ξ ↦ by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun N ↦ ((hfN1 N).mul_bdd (c := 1)
        (Complex.continuous_conj.comp (continuous_pairing_right p ξ)).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [norm_pairing])).aestronglyMeasurable)
      hf1.norm (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ (hpt x).mul_const _)
    by_cases hx : x ∈ openSubgroup p (-(N : ℤ)) <;> simp [fN, hx, norm_pairing]
  have hL2_sq : Tendsto (fun N ↦ ‖(hfN2 N).toLp (fN N) - hf2.toLp f‖ ^ 2) atTop (𝓝 0) := by
    have hsq_eq : ∀ N, ‖(hfN2 N).toLp (fN N) - hf2.toLp f‖ ^ 2 =
        ∫ x, ‖fN N x - f x‖ ^ 2 ∂(haarMeasure p) := fun N ↦ by
      rw [l2_norm_sq_eq_integral p]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hfN2 N).toLp (fN N)) (hf2.toLp f),
          (hfN2 N).coeFn_toLp, hf2.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    simp_rw [hsq_eq]
    rw [show (0 : ℝ) = ∫ _ : VilenkinGroup p, (0 : ℝ) ∂(haarMeasure p) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
      (fun N ↦ ((hfN2 N).sub hf2).norm.integrable_sq.aestronglyMeasurable)
      hf2.norm.integrable_sq (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ openSubgroup p (-(N : ℤ)) <;> simp [fN, hx]
    · simpa using ((hpt x).sub (tendsto_const_nhds (x := f x))).norm.pow 2
  obtain ⟨ns, hns_mono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((plancherelEquiv p).continuous.continuousAt.tendsto.comp
      (tendsto_of_norm_sub_sq_zero hL2_sq))).exists_seq_tendsto_ae
  have hmatch : ∀ k, (plancherelEquiv p ((hfN2 (ns k)).toLp (fN (ns k))) :
      VilenkinGroup p → ℂ) =ᵐ[haarMeasure p] fourierIntegral p (fN (ns k)) := fun k ↦
    plancherelEquiv_eq_fourierIntegral_of_support_openSubgroup p (ns k)
      (fun x hx ↦ Set.indicator_of_notMem hx f) (hfN1 (ns k)) (hfN2 (ns k))
  filter_upwards [hns, ae_all_iff.mpr hmatch] with ξ hξ hmk
  exact tendsto_nhds_unique (hξ.congr fun k ↦ hmk k) ((hF_tend ξ).comp hns_mono.tendsto_atTop)

private lemma plancherelEquiv_symm_eq_comp_neg (p : ℕ) [Fact (1 < p)]
    (F : Lp ℂ 2 (haarMeasure p)) :
    (plancherelEquiv p).symm F =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (haarMeasure p))
        (plancherelEquiv p F) := by
  let T₁ := (plancherelEquiv p).symm
  let T₂ : Lp ℂ 2 (haarMeasure p) → Lp ℂ 2 (haarMeasure p) := fun G ↦
    Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (haarMeasure p))
      (plancherelEquiv p G)
  have hT₂ : Continuous T₂ := (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg
    (Measure.measurePreserving_neg (haarMeasure p))).continuous.comp (plancherelEquiv p).continuous
  have heq : (stepSubmodule p : Set (Lp ℂ 2 (haarMeasure p))) ⊆ {G | T₁ G = T₂ G} := by
    rintro _ ⟨L, K, f, hf, hKL, rfl⟩
    simp only [Set.mem_ofPred_eq, T₁, T₂]
    rw [plancherelEquiv_symm_toLp_of_isLocalConstSupport p hKL hf,
      plancherelEquiv_toLp_of_isLocalConstSupport p hKL hf, Lp.toLp_compMeasurePreserving]
    refine Lp.ext ?_
    have h1 := (isLocalConstSupport_memLp p (-K) (-L)
      (invFourierIntegral_isLocalConstSupport p hKL hf) 2).coeFn_toLp
    have h2 := ((isLocalConstSupport_memLp p (-K) (-L)
      (fourierIntegral_isLocalConstSupport p hKL hf) 2).comp_measurePreserving
      (Measure.measurePreserving_neg (haarMeasure p))).coeFn_toLp
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, Function.comp_apply, invFourierIntegral_eq_fourierIntegral_neg]
  exact ((dense_stepSubmodule p).closure_eq ▸ closure_minimal heq
    (isClosed_eq (plancherelEquiv p).symm.continuous hT₂)) trivial

theorem plancherelEquiv_symm_eq_invFourierIntegral (p : ℕ) [Fact (1 < p)]
    {g : VilenkinGroup p → ℂ} (hg1 : Integrable g (haarMeasure p))
    (hg2 : MemLp g 2 (haarMeasure p)) :
    ∀ᵐ x ∂(haarMeasure p),
      ((plancherelEquiv p).symm (hg2.toLp g)) x = invFourierIntegral p g x := by
  have hmp := Measure.measurePreserving_neg (haarMeasure p)
  have hneg := Lp.coeFn_compMeasurePreserving (plancherelEquiv p (hg2.toLp g)) hmp
  have hae := hmp.quasiMeasurePreserving.ae (plancherelEquiv_eq_fourierIntegral p hg1 hg2)
  filter_upwards [hneg, hae] with x hx1 hx2
  rw [plancherelEquiv_symm_eq_comp_neg p (hg2.toLp g), hx1, Function.comp_apply, hx2,
    invFourierIntegral_eq_fourierIntegral_neg]

theorem plancherelEquiv_comp_sub (p : ℕ) [Fact (1 < p)] (h : VilenkinGroup p)
    {f : VilenkinGroup p → ℂ} (hf : MemLp f 2 (haarMeasure p))
    (hf_sub : MemLp (fun x ↦ f (x - h)) 2 (haarMeasure p)) :
    ∀ᵐ ξ ∂(haarMeasure p),
      (plancherelEquiv p (hf_sub.toLp (fun x ↦ f (x - h)))) ξ =
        starRingEnd ℂ (pairing p ξ h) * (plancherelEquiv p (hf.toLp f)) ξ := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  have hmp : MeasurePreserving (· - h) (haarMeasure p) (haarMeasure p) :=
    measurePreserving_sub_right (haarMeasure p) h
  let S : Lp ℂ 2 (haarMeasure p) → Lp ℂ 2 (haarMeasure p) := Lp.compMeasurePreserving (· - h) hmp
  have hS_cont : Continuous S := (Lp.compMeasurePreservingₗᵢ ℂ (· - h) hmp).continuous
  have hS_eq : S (hf.toLp f) = hf_sub.toLp (fun x ↦ f (x - h)) :=
    Lp.toLp_compMeasurePreserving hf hmp
  have hdense : hf.toLp f ∈ closure (stepSubmodule p : Set (Lp ℂ 2 (haarMeasure p))) :=
    (dense_stepSubmodule p).closure_eq.symm ▸ trivial
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hdense
  obtain ⟨φ, -, hAE₁, hAE₂⟩ := exists_common_ae_subseq
    ((plancherelEquiv p).continuous.continuousAt.tendsto.comp
      (hS_cont.continuousAt.tendsto.comp hu_tend))
    ((plancherelEquiv p).continuous.continuousAt.tendsto.comp hu_tend)
  have hmatch : ∀ k, ∀ᵐ ξ ∂(haarMeasure p),
      (plancherelEquiv p (S (u (φ k)))) ξ =
        starRingEnd ℂ (pairing p ξ h) * (plancherelEquiv p (u (φ k))) ξ := fun k ↦ by
    obtain ⟨L_k, K_k, hf_k, hKL_k, huk⟩ := stepRep_spec p ⟨u (φ k), hu_mem (φ k)⟩
    let g_k := stepRep p ⟨u (φ k), hu_mem (φ k)⟩
    have huk' : u (φ k) = (isLocalConstSupport_memLp p L_k K_k hf_k 2).toLp g_k := huk.symm
    have hS_uk : S (u (φ k)) =
        ((isLocalConstSupport_memLp p L_k K_k hf_k 2).comp_measurePreserving hmp).toLp
          (fun x ↦ g_k (x - h)) := by
      conv_lhs => rw [huk']
      exact Lp.toLp_compMeasurePreserving _ hmp
    have hL := plancherelEquiv_eq_fourierIntegral p
      ((isLocalConstSupport_integrable p L_k K_k hf_k).comp_sub_right h)
      ((isLocalConstSupport_memLp p L_k K_k hf_k 2).comp_measurePreserving hmp)
    have hR := plancherelEquiv_toLp_of_isLocalConstSupport p hKL_k hf_k
    filter_upwards [hL, hR ▸ (isLocalConstSupport_memLp p (-K_k) (-L_k)
      (fourierIntegral_isLocalConstSupport p hKL_k hf_k) 2).coeFn_toLp] with ξ hξ1 hξ2
    have hξ2' : (plancherelEquiv p (u (φ k))) ξ = fourierIntegral p g_k ξ := by
      conv_lhs => rw [huk']
      exact hξ2
    rw [hS_uk, hξ1, fourierIntegral_comp_sub, hξ2']
  filter_upwards [hAE₁, hAE₂, ae_all_iff.mpr hmatch] with ξ h1 h2 hm
  rw [hS_eq] at h1
  exact tendsto_nhds_unique h1 ((tendsto_const_nhds.mul h2).congr fun k ↦ (hm k).symm)

theorem plancherelEquiv_comp_shiftZPow (p : ℕ) [Fact (1 < p)] (n : ℤ)
    {f : VilenkinGroup p → ℂ} (hf : MemLp f 2 (haarMeasure p))
    (hf_shift : MemLp (fun x ↦ f (shiftZPow p n x)) 2 (haarMeasure p)) :
    ∀ᵐ ξ ∂(haarMeasure p),
      (plancherelEquiv p (hf_shift.toLp (fun x ↦ f (shiftZPow p n x)))) ξ =
        ((p : ℝ) ^ (-n) : ℂ) * (plancherelEquiv p (hf.toLp f)) (shiftZPow p (-n) ξ) := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  have hdense : hf.toLp f ∈ closure (stepSubmodule p : Set (Lp ℂ 2 (haarMeasure p))) :=
    (dense_stepSubmodule p).closure_eq.symm ▸ trivial
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hdense
  let g_k : ℕ → VilenkinGroup p → ℂ := fun k ↦ stepRep p ⟨u k, hu_mem k⟩
  let L_k := fun k ↦ (stepRep_spec p ⟨u k, hu_mem k⟩).choose
  let K_k := fun k ↦ (stepRep_spec p ⟨u k, hu_mem k⟩).choose_spec.choose
  let hf_k := fun k ↦ (stepRep_spec p ⟨u k, hu_mem k⟩).choose_spec.choose_spec.choose
  let hKL_k := fun k ↦ (stepRep_spec p ⟨u k, hu_mem k⟩).choose_spec.choose_spec.choose_spec.1
  let huk := fun k ↦ (stepRep_spec p ⟨u k, hu_mem k⟩).choose_spec.choose_spec.choose_spec.2
  let hψ_k := fun k ↦ isLocalConstSupport_shiftZPow n (hf_k k)
  let v : ℕ → Lp ℂ 2 (haarMeasure p) := fun k ↦
    (isLocalConstSupport_memLp p (L_k k + n) (K_k k + n) (hψ_k k) 2).toLp
      (fun x ↦ g_k k (shiftZPow p n x))
  have hv_sq : ∀ k, ‖v k - hf_shift.toLp (fun x ↦ f (shiftZPow p n x))‖ ^ 2 =
      (p : ℝ) ^ (-n) * ‖u k - hf.toLp f‖ ^ 2 := fun k ↦ by
    rw [l2_norm_sq_eq_integral p, l2_norm_sq_eq_integral p]
    have hl : (∫ x, ‖(v k - hf_shift.toLp (fun x ↦ f (shiftZPow p n x))) x‖ ^ 2
          ∂(haarMeasure p)) =
        ∫ x, ‖g_k k (shiftZPow p n x) - f (shiftZPow p n x)‖ ^ 2 ∂(haarMeasure p) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (v k) _,
          (isLocalConstSupport_memLp p (L_k k + n) (K_k k + n) (hψ_k k) 2).coeFn_toLp,
          hf_shift.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hr : (∫ y, ‖(u k - hf.toLp f) y‖ ^ 2 ∂(haarMeasure p)) =
        ∫ y, ‖g_k k y - f y‖ ^ 2 ∂(haarMeasure p) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u k) (hf.toLp f),
          (huk k) ▸ (isLocalConstSupport_memLp p (L_k k) (K_k k) (hf_k k) 2).coeFn_toLp,
          hf.coeFn_toLp] with y h1 h2 h3
      have h2' : (u k : VilenkinGroup p → ℂ) y = g_k k y := h2
      rw [h1, Pi.sub_apply, h2', h3]
    rw [hl, hr]
    simpa [smul_eq_mul] using integral_comp_shiftZPow p n (fun y ↦ ‖g_k k y - f y‖ ^ 2)
  have hv_tend : Tendsto v atTop (𝓝 (hf_shift.toLp (fun x ↦ f (shiftZPow p n x)))) := by
    refine tendsto_of_norm_sub_sq_zero ?_
    have h0 : Tendsto (fun k ↦ ‖v k - hf_shift.toLp (fun x ↦ f (shiftZPow p n x))‖ ^ 2)
        atTop (𝓝 ((p : ℝ) ^ (-n) * 0 ^ 2)) := by
      simp_rw [hv_sq]
      exact tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mp hu_tend).pow 2)
    simpa using h0
  obtain ⟨φ, -, hAE₁, hAE₂⟩ := exists_common_ae_subseq
    ((plancherelEquiv p).continuous.continuousAt.tendsto.comp hv_tend)
    ((plancherelEquiv p).continuous.continuousAt.tendsto.comp hu_tend)
  have hqmp : QuasiMeasurePreserving (shiftZPow p (-n)) (haarMeasure p) (haarMeasure p) :=
    ⟨(continuous_shiftZPow p (-n)).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
      rw [map_shiftZPow_haarMeasure, smul_apply, smul_eq_mul, h0, mul_zero]⟩
  have hmatch : ∀ k, ∀ᵐ ξ ∂(haarMeasure p),
      (plancherelEquiv p (v (φ k))) ξ =
        ((p : ℝ) ^ (-n) : ℂ) * (plancherelEquiv p (u (φ k))) (shiftZPow p (-n) ξ) := fun k ↦ by
    have hKL' : K_k (φ k) + n ≤ L_k (φ k) + n := add_le_add (hKL_k (φ k)) le_rfl
    have hL : (plancherelEquiv p (v (φ k)) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
        fourierIntegral p (fun x ↦ g_k (φ k) (shiftZPow p n x)) := by
      rw [show v (φ k) = (isLocalConstSupport_memLp p (L_k (φ k) + n) (K_k (φ k) + n)
        (hψ_k (φ k)) 2).toLp (fun x ↦ g_k (φ k) (shiftZPow p n x)) from rfl,
        plancherelEquiv_toLp_of_isLocalConstSupport p hKL' (hψ_k (φ k))]
      exact (isLocalConstSupport_memLp p (-(K_k (φ k) + n)) (-(L_k (φ k) + n))
        (fourierIntegral_isLocalConstSupport p hKL' (hψ_k (φ k))) 2).coeFn_toLp
    have hR : (plancherelEquiv p (u (φ k)) : VilenkinGroup p → ℂ) =ᵐ[haarMeasure p]
        fourierIntegral p (g_k (φ k)) := by
      have huk' : u (φ k) = (isLocalConstSupport_memLp p (L_k (φ k)) (K_k (φ k))
          (hf_k (φ k)) 2).toLp (g_k (φ k)) := (huk (φ k)).symm
      conv_lhs => rw [huk']
      rw [plancherelEquiv_toLp_of_isLocalConstSupport p (hKL_k (φ k)) (hf_k (φ k))]
      exact (isLocalConstSupport_memLp p (-K_k (φ k)) (-L_k (φ k))
        (fourierIntegral_isLocalConstSupport p (hKL_k (φ k)) (hf_k (φ k))) 2).coeFn_toLp
    filter_upwards [hL, QuasiMeasurePreserving.ae hqmp hR] with ξ hξ1 hξ2
    rw [hξ1, fourierIntegral_comp_shiftZPow, hξ2]
  filter_upwards [hAE₁, QuasiMeasurePreserving.ae hqmp hAE₂,
      ae_all_iff.mpr hmatch] with ξ h1 h2 hm
  exact tendsto_nhds_unique h1 ((tendsto_const_nhds.mul h2).congr fun k ↦ (hm k).symm)

end Plancherel

end PaperLib.VilenkinGroup

