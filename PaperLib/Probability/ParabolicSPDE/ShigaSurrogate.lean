module

public import PaperLib.Probability.ParabolicSPDE.ShigaField
public import PaperLib.Probability.ParabolicSPDE.BesselKernel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Limit Martingale Functionals and Continuous Box Surrogates

This module builds the bridge between the pre-limit canonical processes (`shigaCanMart`,
`shigaCanModeB`, `shigaCanModeH`, `shigaCanQuad`) and the limiting tempered SPDE field
`shigaLimU` on `ShigaPathSpace`:

1. **Limit functionals and continuous box surrogates**: defines `shigaLimMart`, `shigaLimPhi1`,
   `shigaLimPhi2`, `shigaLimQuad`, together with finite-box surrogates `shigaBoxVal`,
   `shigaBoxPair`, `shigaBoxMart`, `shigaBoxModeB`, `shigaBoxModeH`, `shigaBoxQuad`, and
   `shigaBoxBracketH` that agree identically with the pre-limit objects along `shigaCanonMap`
   and with the limit objects on `shigaGlobalGood u₀`.
2. **Continuity and filtration adaptedness**: establishes path-space continuity of every box
   surrogate and its time integral over `Set.Ioc s t`, together with exact
   `StronglyMeasurable[shigaFiltration s]` adaptedness for every `s ≤ T + 1` (and globally in
   time for `shigaAdapPhi1`, `shigaAdapPhi2`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Limit Functionals, Box Surrogates, and Exact Agreements -/

section SurrogateDefs

/-- Limit test-function martingale functional on `ShigaPathSpace`. -/
def shigaLimMart (u₀ φ : ℝ → ℝ) (t : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  (∫ x : ℝ, shigaLimU u₀ t z x * φ x) - (∫ x : ℝ, u₀ x * φ x) -
    ∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaLimU u₀ s z x * deriv (deriv φ) x) ∂nnvolume

lemma shigaLimMart_def (u₀ φ : ℝ → ℝ) (t : ℝ≥0) (z : ShigaPathSpace) :
    shigaLimMart u₀ φ t z =
      (∫ x : ℝ, shigaLimU u₀ t z x * φ x) - (∫ x : ℝ, u₀ x * φ x) -
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaLimU u₀ s z x * deriv (deriv φ) x) ∂nnvolume := rfl

/-- Limit first-channel cylindrical integrand `Φ₁(r, z, k) = ∫ u_r(x)^γ b_k(x) φ(x) dx`. -/
def shigaLimPhi1 (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (φ : ℝ → ℝ)
    (r : ℝ≥0) (z : ShigaPathSpace) (k : ℕ) : ℝ :=
  ∫ x : ℝ, (shigaLimU u₀ r z x) ^ γ * (b k : ℝ → ℝ) x * φ x

lemma shigaLimPhi1_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (φ : ℝ → ℝ)
    (r : ℝ≥0) (z : ShigaPathSpace) (k : ℕ) :
    shigaLimPhi1 γ u₀ b φ r z k =
      ∫ x : ℝ, (shigaLimU u₀ r z x) ^ γ * (b k : ℝ → ℝ) x * φ x := rfl

/-- Limit second-channel cylindrical integrand `Φ₂(r, z, k) = ∫ u_r(x) h_k(x) φ(x) dx`. -/
def shigaLimPhi2 (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (r : ℝ≥0) (z : ShigaPathSpace) (k : ℕ) : ℝ :=
  ∫ x : ℝ, shigaLimU u₀ r z x * h k x * φ x

lemma shigaLimPhi2_def (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (r : ℝ≥0) (z : ShigaPathSpace) (k : ℕ) :
    shigaLimPhi2 u₀ h φ r z k =
      ∫ x : ℝ, shigaLimU u₀ r z x * h k x * φ x := rfl

/-- Limit first-channel quadratic-variation density `∫ u_r(x)^{2γ} φ(x)^2 dx`. -/
def shigaLimQuad (γ : ℝ) (u₀ φ : ℝ → ℝ) (r : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  ∫ x : ℝ, (shigaLimU u₀ r z x) ^ (2 * γ) * (φ x) ^ 2

lemma shigaLimQuad_def (γ : ℝ) (u₀ φ : ℝ → ℝ) (r : ℝ≥0) (z : ShigaPathSpace) :
    shigaLimQuad γ u₀ φ r z =
      ∫ x : ℝ, (shigaLimU u₀ r z x) ^ (2 * γ) * (φ x) ^ 2 := rfl

@[simp] lemma shigaLimMart_zero {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (φ : ℝ → ℝ) (z : ShigaPathSpace) :
    shigaLimMart u₀ φ 0 z = 0 := by
  simp [shigaLimMart, shigaLimU_zero hu₀_nn]

lemma shigaLimQuad_nonneg {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (φ : ℝ → ℝ) (r : ℝ≥0) (z : ShigaPathSpace) :
    0 ≤ shigaLimQuad γ u₀ φ r z :=
  integral_nonneg fun x ↦
    mul_nonneg (rpow_nonneg (shigaLimU_nonneg hu₀_nn r z x) _) (sq_nonneg _)

/-- Local continuous box value `max 0 (P_s u₀ (k + y) + Z_{T,k}(s/(T+1), y))`. -/
def shigaBoxVal (T : ℕ) (u₀ : ℝ → ℝ) (k : ℤ) (s : ℝ≥0)
    (z : ShigaPathSpace) (y : ℝ) : ℝ :=
  max 0 (shigaHeatFlow (s : ℝ) u₀ ((k : ℝ) + y) +
    z.1 (T, k) (shigaTimeCoord T s, Set.projIcc 0 1 zero_le_one y))

lemma shigaBoxVal_nonneg (T : ℕ) (u₀ : ℝ → ℝ) (k : ℤ) (s : ℝ≥0)
    (z : ShigaPathSpace) (y : ℝ) :
    0 ≤ shigaBoxVal T u₀ k s z y :=
  le_max_left _ _

/-- Single-box integral `∫_0^1 (shigaBoxVal T u₀ k s z y) ^ q * G (k + y) dy`. -/
def shigaBoxCell (T : ℕ) (u₀ : ℝ → ℝ) (q : ℝ) (G : ℝ → ℝ) (k : ℤ)
    (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  ∫ y in (0 : ℝ)..1, (shigaBoxVal T u₀ k s z y) ^ q * G ((k : ℝ) + y)

lemma shigaBoxCell_def (T : ℕ) (u₀ : ℝ → ℝ) (q : ℝ) (G : ℝ → ℝ) (k : ℤ)
    (s : ℝ≥0) (z : ShigaPathSpace) :
    shigaBoxCell T u₀ q G k s z =
      ∫ y in (0 : ℝ)..1, (shigaBoxVal T u₀ k s z y) ^ q * G ((k : ℝ) + y) := rfl

/-- Finite box-sum integral over `[-R, R]`:
`∑_{k=-R}^{R-1} ∫_0^1 (shigaBoxVal T u₀ k s z y) ^ q * G (k + y) dy`. -/
def shigaBoxSum (T R : ℕ) (u₀ : ℝ → ℝ) (q : ℝ) (G : ℝ → ℝ)
    (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  ∑ k ∈ Finset.Ico (-(R : ℤ)) (R : ℤ), shigaBoxCell T u₀ q G k s z

lemma shigaBoxSum_def (T R : ℕ) (u₀ : ℝ → ℝ) (q : ℝ) (G : ℝ → ℝ)
    (s : ℝ≥0) (z : ShigaPathSpace) :
    shigaBoxSum T R u₀ q G s z =
      ∑ k ∈ Finset.Ico (-(R : ℤ)) (R : ℤ), shigaBoxCell T u₀ q G k s z := rfl

/-- Continuous box surrogate for the spatial pairing `⟨u_s, g⟩`. -/
def shigaBoxPair (T R : ℕ) (u₀ g : ℝ → ℝ) (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  shigaBoxSum T R u₀ 1 g s z

/-- Continuous box surrogate for the test-function martingale `M_s(φ)`. -/
def shigaBoxMart (T R : ℕ) (u₀ φ : ℝ → ℝ) (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  shigaBoxPair T R u₀ φ s z - (∫ x : ℝ, u₀ x * φ x) -
    ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaBoxPair T R u₀ (deriv (deriv φ)) r z ∂nnvolume

/-- Continuous box surrogate for the first-channel mode `Φ₁(s, z, k)`. -/
def shigaBoxModeB (γ : ℝ) (T R : ℕ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (φ : ℝ → ℝ)
    (k : ℕ) (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  shigaBoxSum T R u₀ γ (fun x ↦ (b k : ℝ → ℝ) x * φ x) s z

/-- Continuous box surrogate for the second-channel mode `Φ₂(s, z, k)`. -/
def shigaBoxModeH (T R : ℕ) (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (k : ℕ) (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  shigaBoxSum T R u₀ 1 (fun x ↦ h k x * φ x) s z

lemma shigaBoxModeH_def (T R : ℕ) (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ)
    (φ : ℝ → ℝ)
    (k : ℕ) (s : ℝ≥0) (z : ShigaPathSpace) :
    shigaBoxModeH T R u₀ h φ k s z =
      shigaBoxSum T R u₀ 1 (fun x ↦ h k x * φ x) s z := rfl

/-- Continuous box surrogate for the quadratic-variation density `∫ u_s^{2γ} φ^2`. -/
def shigaBoxQuad (γ : ℝ) (T R : ℕ) (u₀ φ : ℝ → ℝ)
    (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  shigaBoxSum T R u₀ (2 * γ) (fun x ↦ (φ x) ^ 2) s z

/-- Box surrogate for the second-channel cumulative cylindrical bracket on `(0, s]`. -/
def shigaBoxBracketH (T R : ℕ) (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (s : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  ∫ r in Set.Ioc (0 : ℝ≥0) s,
    (∑' k : ℕ, (shigaBoxModeH T R u₀ h φ k r z) ^ 2) ∂nnvolume

lemma shigaBoxBracketH_def (T R : ℕ) (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ)
    (φ : ℝ → ℝ)
    (s : ℝ≥0) (z : ShigaPathSpace) :
    shigaBoxBracketH T R u₀ h φ s z =
      ∫ r in Set.Ioc (0 : ℝ≥0) s,
        (∑' k : ℕ, (shigaBoxModeH T R u₀ h φ k r z) ^ 2) ∂nnvolume := rfl

/-- Horizon-free `shigaFiltration`-adapted version of `shigaLimPhi1`. -/
def shigaAdapPhi1 (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (φ : ℝ → ℝ) (R : ℕ)
    (r : ℝ≥0) (z : ShigaPathSpace) (k : ℕ) : ℝ :=
  shigaBoxModeB γ (shigaSliceT r) R u₀ b φ k r z

/-- Horizon-free `shigaFiltration`-adapted version of `shigaLimPhi2`. -/
def shigaAdapPhi2 (u₀ : ℝ → ℝ) (h : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) (R : ℕ)
    (r : ℝ≥0) (z : ShigaPathSpace) (k : ℕ) : ℝ :=
  shigaBoxModeH (shigaSliceT r) R u₀ h φ k r z

lemma shigaBoxVal_canonMap {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T : ℕ} {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    (n : ℕ) (k : ℤ) (ω : ShigaCoin) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    shigaBoxVal T u₀ k s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) y =
      shigaCanU γ u₀ b h M_h n s ω ((k : ℝ) + y) := by
  unfold shigaBoxVal
  rw [shigaCanonMap_fst, shigaBoxMap_apply, shigaCanU_def]
  have ht_eq : (⟨((T + 1 : ℕ) : ℝ) * (shigaTimeCoord T s : ℝ),
      mul_nonneg (Nat.cast_nonneg _) (shigaTimeCoord T s).2.1⟩ : ℝ≥0) = s :=
    Subtype.ext (mul_shigaTimeCoord_of_le hs)
  have hy_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) = y :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hy)
  rw [ht_eq, hy_eq]
  ring_nf

lemma shigaBoxVal_of_mem_globalGood {u₀ : ℝ → ℝ} {z : ShigaPathSpace}
    (hz : z ∈ shigaGlobalGood u₀) {T : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (k : ℤ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    shigaBoxVal T u₀ k s z y = shigaLimU u₀ s z ((k : ℝ) + y) := by
  have hy_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) = y :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hy)
  have h := shigaLimU_eq_max_box_of_mem_globalGood hz hs k (Set.projIcc 0 1 zero_le_one y)
  rw [hy_eq] at h
  exact h.symm

/-- Decomposition of `∫ x, F x` into unit-interval integrals over `[-R, R]` when `F` is integrable
and vanishes for `|x| > R`. -/
lemma integral_eq_sum_box_intervalIntegral {F : ℝ → ℝ} {R : ℕ}
    (hF_int : Integrable F volume) (hFR : ∀ x : ℝ, (R : ℝ) < |x| → F x = 0) :
    ∫ x : ℝ, F x =
      ∑ k ∈ Finset.Ico (-(R : ℤ)) (R : ℤ), ∫ y in (0 : ℝ)..1, F ((k : ℝ) + y) := by
  have h1 : ∫ x : ℝ, F x = ∫ x in (-(R : ℝ))..(R : ℝ), F x := by
    have hle : (-(R : ℝ)) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
    rw [intervalIntegral.integral_of_le hle]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -(R : ℝ) := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬x ≠ -(R : ℝ)} = {-(R : ℝ)} := by ext x; simp
      rw [hset, Real.volume_singleton]
    filter_upwards [hne] with x hne_x hx
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    refine hFR x ?_
    rcases hx with hx1 | hx2
    · have hlt : x < -(R : ℝ) := lt_of_le_of_ne hx1 hne_x
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) R])]
      linarith
    · exact hx2.trans_le (le_abs_self x)
  have h2 : ∀ (a : ℤ) (m : ℕ),
      ∫ x in (a : ℝ)..((a + m : ℤ) : ℝ), F x =
        ∑ j ∈ Finset.range m, ∫ y in (0 : ℝ)..1, F (((a + j : ℤ) : ℝ) + y) := by
    intro a m
    induction m with
    | zero => simp [intervalIntegral.integral_same]
    | succ m ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (a : ℝ)) (b := ((a + m : ℤ) : ℝ)) (c := ((a + (m + 1 : ℕ) : ℤ) : ℝ))
        (hF_int.intervalIntegrable) (hF_int.intervalIntegrable)
      rw [← hsplit, ih, Finset.sum_range_succ]
      congr 1
      have hc : ((a + (m + 1 : ℕ) : ℤ) : ℝ) = ((a + m : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hc]
      have htr := intervalIntegral.integral_comp_add_left (f := F) ((a + m : ℤ) : ℝ)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simpa only [add_zero] using htr.symm
  rw [h1]
  have htop : (R : ℝ) = ((-(R : ℤ) + (2 * R : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hneg : ((-(R : ℤ) : ℤ) : ℝ) = -(R : ℝ) := by push_cast; rfl
  have h2R := h2 (-(R : ℤ)) (2 * R)
  rw [← htop, hneg] at h2R
  rw [h2R]
  refine Finset.sum_nbij (fun j : ℕ ↦ -(R : ℤ) + (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨(k + (R : ℤ)).toNat, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
    dsimp only
    omega
  · intro j _
    rfl

/-- Integrability of `x ↦ (f x) ^ q * G x` for continuous nonnegative `f`, `q > 0`, and
integrable `G` vanishing outside `[-R, R]`. -/
lemma integrable_rpow_mul_of_radius {f G : ℝ → ℝ} {q : ℝ} {R : ℕ}
    (hf_cont : Continuous f) (hq : 0 < q)
    (hG_int : Integrable G volume) (hGR : ∀ x, (R : ℝ) < |x| → G x = 0) :
    Integrable (fun x : ℝ ↦ (f x) ^ q * G x) volume := by
  have hf_q : Continuous (fun x ↦ (f x) ^ q) :=
    hf_cont.rpow_const fun _ ↦ Or.inr hq.le
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -(R : ℝ)) (b := (R : ℝ))).exists_bound_of_continuousOn
    hf_q.continuousOn
  refine (hG_int.norm.const_mul (max M 0)).mono'
    (hf_q.aestronglyMeasurable.mul hG_int.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  by_cases hx : |x| ≤ (R : ℝ)
  · exact mul_le_mul_of_nonneg_right
      ((hM x (abs_le.1 hx)).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [hGR x (lt_of_not_ge hx), norm_zero, mul_zero, mul_zero]

lemma shigaBoxSum_canonMap {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ}
    (hG_int : Integrable G volume) (hGR : ∀ x, (R : ℝ) < |x| → G x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (n : ℕ) (ω : ShigaCoin) :
    shigaBoxSum T R u₀ q G s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n s ω x) ^ q * G x := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  have hf_cont : Continuous (fun x ↦ shigaCanU γ u₀ b h M_h n s ω x) :=
    (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id)
  have hF_int := integrable_rpow_mul_of_radius hf_cont hq hG_int hGR
  have hFR : ∀ x, (R : ℝ) < |x| → (shigaCanU γ u₀ b h M_h n s ω x) ^ q * G x = 0 :=
    fun x hx ↦ by rw [hGR x hx, mul_zero]
  rw [integral_eq_sum_box_intervalIntegral hF_int hFR]
  unfold shigaBoxSum shigaBoxCell
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hy
  rw [shigaBoxVal_canonMap hu₀_cont hu₀_nn b hh_meas hh_bdd hs n k ω hy]

lemma shigaBoxSum_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ}
    (hG_int : Integrable G volume) (hGR : ∀ x, (R : ℝ) < |x| → G x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxSum T R u₀ q G s z =
      ∫ x : ℝ, (shigaLimU u₀ s z x) ^ q * G x := by
  have hf_cont : Continuous (fun x ↦ shigaLimU u₀ s z x) :=
    continuous_shigaLimU_space hu₀_cont hu₀_tem s z
  have hF_int := integrable_rpow_mul_of_radius hf_cont hq hG_int hGR
  have hFR : ∀ x, (R : ℝ) < |x| → (shigaLimU u₀ s z x) ^ q * G x = 0 :=
    fun x hx ↦ by rw [hGR x hx, mul_zero]
  rw [integral_eq_sum_box_intervalIntegral hF_int hFR]
  unfold shigaBoxSum shigaBoxCell
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hy
  rw [shigaBoxVal_of_mem_globalGood hz hs k hy]

lemma shigaBoxPair_canonMap {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {g : ℝ → ℝ} (hg : Continuous g) (hgR : ∀ x, (R : ℝ) < |x| → g x = 0)
    (hsupp : HasCompactSupport g)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (n : ℕ) (ω : ShigaCoin) :
    shigaBoxPair T R u₀ g s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      ∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * g x := by
  simpa only [shigaBoxPair, rpow_one] using
    shigaBoxSum_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd (q := 1)
      zero_lt_one (hg.integrable_of_hasCompactSupport hsupp) hgR hs n ω

lemma shigaBoxPair_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {g : ℝ → ℝ} (hg : Continuous g) (hgR : ∀ x, (R : ℝ) < |x| → g x = 0)
    (hsupp : HasCompactSupport g)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxPair T R u₀ g s z = ∫ x : ℝ, shigaLimU u₀ s z x * g x := by
  simpa only [shigaBoxPair, rpow_one] using
    shigaBoxSum_of_mem_globalGood hu₀_cont hu₀_tem (q := 1)
      zero_lt_one (hg.integrable_of_hasCompactSupport hsupp) hgR hs hz

lemma deriv_deriv_eq_zero_of_radius {φ : ℝ → ℝ} {R : ℕ}
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0) :
    ∀ x, (R : ℝ) < |x| → deriv (deriv φ) x = 0 := by
  have h1 : ∀ x, (R : ℝ) < |x| → deriv φ x = 0 := fun x hx ↦ by
    have hopen : IsOpen {y : ℝ | (R : ℝ) < |y|} :=
      isOpen_lt continuous_const continuous_abs
    have hmem : {y : ℝ | (R : ℝ) < |y|} ∈ 𝓝 x := hopen.mem_nhds hx
    have hloc : φ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      Filter.mem_of_superset hmem fun y hy ↦ hφR y hy
    rw [hloc.deriv_eq, deriv_const]
  intro x hx
  have hopen : IsOpen {y : ℝ | (R : ℝ) < |y|} :=
    isOpen_lt continuous_const continuous_abs
  have hmem : {y : ℝ | (R : ℝ) < |y|} ∈ 𝓝 x := hopen.mem_nhds hx
  have hloc : deriv φ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    Filter.mem_of_superset hmem fun y hy ↦ h1 y hy
  rw [hloc.deriv_eq, deriv_const]

lemma shigaBoxMart_canonMap {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (n : ℕ) (ω : ShigaCoin) :
    shigaBoxMart T R u₀ φ s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      shigaCanMart γ u₀ b h M_h n φ s ω := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hφ''R := deriv_deriv_eq_zero_of_radius hφR
  rw [shigaBoxMart, shigaCanMart_def,
    shigaBoxPair_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hφR hsupp hs n ω]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans hs
  exact shigaBoxPair_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
    hφ''_cont hφ''R hφ''_supp hr_le n ω

lemma shigaBoxMart_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxMart T R u₀ φ s z = shigaLimMart u₀ φ s z := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hφ''R := deriv_deriv_eq_zero_of_radius hφR
  rw [shigaBoxMart, shigaLimMart,
    shigaBoxPair_of_mem_globalGood hu₀_cont hu₀_tem hφ.continuous hφR hsupp hs hz]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hr_le : (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans hs
  exact shigaBoxPair_of_mem_globalGood hu₀_cont hu₀_tem
    hφ''_cont hφ''R hφ''_supp hr_le hz

lemma integrable_basis_mul_test
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (b k : ℝ → ℝ) x * φ x) volume :=
  (Lp.memLp (b k)).integrable_mul (hφ.memLp_of_hasCompactSupport (p := 2) hsupp)

lemma integrable_env_mul_test {h : ℕ → ℝ → ℝ} {M_h : ℝ}
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ h k x * φ x) volume :=
  (hφ.integrable_of_hasCompactSupport hsupp).bdd_mul (hh_meas k).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh_bdd k x)

lemma shigaBoxModeB_canonMap {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (n k : ℕ) (ω : ShigaCoin) :
    shigaBoxModeB γ T R u₀ b φ k s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      shigaCanModeB γ u₀ b h M_h n φ k s ω := by
  have hG_int := integrable_basis_mul_test b hφ hsupp k
  have hGR : ∀ x, (R : ℝ) < |x| → (b k : ℝ → ℝ) x * φ x = 0 :=
    fun x hx ↦ by rw [hφR x hx, mul_zero]
  rw [shigaBoxModeB,
    shigaBoxSum_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hγ0 hG_int hGR hs n ω,
    shigaCanModeB_def]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

lemma shigaBoxModeB_of_mem_globalGood {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (k : ℕ)
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxModeB γ T R u₀ b φ k s z = shigaLimPhi1 γ u₀ b φ s z k := by
  have hG_int := integrable_basis_mul_test b hφ hsupp k
  have hGR : ∀ x, (R : ℝ) < |x| → (b k : ℝ → ℝ) x * φ x = 0 :=
    fun x hx ↦ by rw [hφR x hx, mul_zero]
  rw [shigaBoxModeB,
    shigaBoxSum_of_mem_globalGood hu₀_cont hu₀_tem hγ0 hG_int hGR hs hz,
    shigaLimPhi1]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

lemma shigaBoxModeH_canonMap {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (n k : ℕ) (ω : ShigaCoin) :
    shigaBoxModeH T R u₀ h φ k s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      shigaCanModeH γ u₀ b h M_h n φ k s ω := by
  have hG_int := integrable_env_mul_test hh_meas hh_bdd hφ hsupp k
  have hGR : ∀ x, (R : ℝ) < |x| → h k x * φ x = 0 :=
    fun x hx ↦ by rw [hφR x hx, mul_zero]
  rw [shigaBoxModeH,
    shigaBoxSum_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd zero_lt_one
      hG_int hGR hs n ω,
    shigaCanModeH_def]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [rpow_one]; ring)

lemma shigaBoxModeH_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (k : ℕ)
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxModeH T R u₀ h φ k s z = shigaLimPhi2 u₀ h φ s z k := by
  have hG_int := integrable_env_mul_test hh_meas hh_bdd hφ hsupp k
  have hGR : ∀ x, (R : ℝ) < |x| → h k x * φ x = 0 :=
    fun x hx ↦ by rw [hφR x hx, mul_zero]
  rw [shigaBoxModeH,
    shigaBoxSum_of_mem_globalGood hu₀_cont hu₀_tem zero_lt_one hG_int hGR hs hz,
    shigaLimPhi2]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [rpow_one]; ring)

lemma shigaBoxQuad_canonMap {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) (n : ℕ) (ω : ShigaCoin) :
    shigaBoxQuad γ T R u₀ φ s
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      shigaCanQuad γ u₀ b h M_h n φ s ω := by
  have hsupp2 : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hG_int : Integrable (fun x ↦ (φ x) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hsupp2
  have hGR : ∀ x, (R : ℝ) < |x| → (φ x) ^ 2 = 0 :=
    fun x hx ↦ by rw [hφR x hx, zero_pow (by norm_num)]
  rw [shigaBoxQuad,
    shigaBoxSum_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      (by linarith : (0 : ℝ) < 2 * γ) hG_int hGR hs n ω,
    shigaCanQuad_def]

lemma shigaBoxQuad_of_mem_globalGood {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaBoxQuad γ T R u₀ φ s z = shigaLimQuad γ u₀ φ s z := by
  have hsupp2 : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hG_int : Integrable (fun x ↦ (φ x) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hsupp2
  have hGR : ∀ x, (R : ℝ) < |x| → (φ x) ^ 2 = 0 :=
    fun x hx ↦ by rw [hφR x hx, zero_pow (by norm_num)]
  rw [shigaBoxQuad,
    shigaBoxSum_of_mem_globalGood hu₀_cont hu₀_tem
      (by linarith : (0 : ℝ) < 2 * γ) hG_int hGR hs hz,
    shigaLimQuad]

lemma shigaAdapPhi1_of_mem_globalGood {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    (r : ℝ≥0) (k : ℕ) {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaAdapPhi1 γ u₀ b φ R r z k = shigaLimPhi1 γ u₀ b φ r z k :=
  shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ hsupp hφR
    (le_shigaSliceT_add_one r) k hz

lemma shigaAdapPhi2_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    (r : ℝ≥0) (k : ℕ) {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    shigaAdapPhi2 u₀ h φ R r z k = shigaLimPhi2 u₀ h φ r z k :=
  shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ hsupp hφR
    (le_shigaSliceT_add_one r) k hz

end SurrogateDefs

/-! ### Section 2: Continuity and Filtration Adaptedness of Box Surrogates -/

section ContinuityAndAdaptedness

/-- Continuity of `a ↦ ∫ r in Set.Ioc s t, F r a ∂nnvolume` from separate continuity and a
uniform bound on `Set.Ioc s t`. -/
lemma continuous_setIntegral_Ioc_nnvolume_of_local_bound
    {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {F : ℝ≥0 → α → ℝ} {s t : ℝ≥0}
    (hcont_r : ∀ a, Continuous (fun r ↦ F r a))
    (hcont_a : ∀ r, Continuous (fun a ↦ F r a))
    (hloc : ∀ a₀, ∃ U ∈ 𝓝 a₀, ∃ B : ℝ,
      ∀ a ∈ U, ∀ r ∈ Set.Ioc s t, |F r a| ≤ B) :
    Continuous (fun a ↦ ∫ r in Set.Ioc s t, F r a ∂nnvolume) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  obtain ⟨U, hU, B, hB⟩ := hloc a₀
  have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]
    exact ENNReal.coe_ne_top
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ : ℝ≥0 ↦ B) ?_ ?_ ?_ ?_
  · exact .of_forall fun a ↦ (hcont_r a).aestronglyMeasurable
  · filter_upwards [hU] with a ha
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hB a ha r hr
  · exact integrableOn_const (hs := hmeas_lt)
  · exact .of_forall fun r ↦ (hcont_a r).continuousAt

lemma continuous_shigaBoxVal {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T : ℕ) (k : ℤ) :
    Continuous (fun p : ℝ≥0 × ShigaPathSpace × ℝ ↦
      shigaBoxVal T u₀ k p.1 p.2.1 p.2.2) := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  have hheat : Continuous (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow (p.1 : ℝ) u₀ p.2) :=
    continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf
  have h1 : Continuous (fun p : ℝ≥0 × ShigaPathSpace × ℝ ↦
      shigaHeatFlow (p.1 : ℝ) u₀ ((k : ℝ) + p.2.2)) :=
    hheat.comp (continuous_fst.prodMk (continuous_const.add (continuous_snd.comp continuous_snd)))
  have hbox : Continuous (fun p : ℝ≥0 × ShigaPathSpace × ℝ ↦ p.2.1.1 (T, k)) :=
    (continuous_apply (T, k)).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have harg : Continuous (fun p : ℝ≥0 × ShigaPathSpace × ℝ ↦
      (shigaTimeCoord T p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2.2)) :=
    ((continuous_shigaTimeCoord T).comp continuous_fst).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_snd))
  exact continuous_const.max (h1.add (continuous_eval.comp (hbox.prodMk harg)))

lemma exists_local_bound_shigaBoxVal {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T : ℕ) (k : ℤ) (t : ℝ≥0) (z₀ : ShigaPathSpace) :
    ∃ U ∈ 𝓝 z₀, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ U, ∀ r : ℝ≥0, r ≤ t → ∀ y ∈ Set.Icc (0 : ℝ) 1,
        shigaBoxVal T u₀ k r z y ≤ B := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  have hheat : Continuous (fun p : ℝ≥0 × ℝ ↦
      shigaHeatFlow (p.1 : ℝ) u₀ ((k : ℝ) + p.2)) :=
    (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd))
  let K : Set (ℝ≥0 × ℝ) := Set.Icc (0 : ℝ≥0) t ×ˢ Set.Icc (0 : ℝ) 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := K) hheat.continuousOn
  let U : Set ShigaPathSpace := {z | dist (z.1 (T, k)) (z₀.1 (T, k)) < 1}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply (T, k)).comp continuous_fst |>.dist continuous_const)
      continuous_const
  have hz₀U : z₀ ∈ U := by simp [U]
  refine ⟨U, hU_open.mem_nhds hz₀U, max M₀ 0 + ‖z₀.1 (T, k)‖ + 1, by positivity,
    fun z hz r hr y hy ↦ ?_⟩
  have hmemK : (r, y) ∈ K := ⟨⟨r.2, hr⟩, hy⟩
  have hheat_le : shigaHeatFlow (r : ℝ) u₀ ((k : ℝ) + y) ≤ max M₀ 0 :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ (r, y) hmemK)).trans
      (le_max_left _ _)
  have hnorm_le : ‖z.1 (T, k)‖ ≤ ‖z₀.1 (T, k)‖ + 1 := by
    have hdist : dist (z.1 (T, k)) (z₀.1 (T, k)) < 1 := hz
    have htri : ‖z.1 (T, k)‖ - ‖z₀.1 (T, k)‖ ≤ dist (z.1 (T, k)) (z₀.1 (T, k)) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith
  have hval_le : z.1 (T, k) (shigaTimeCoord T r, Set.projIcc 0 1 zero_le_one y) ≤
      ‖z₀.1 (T, k)‖ + 1 :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      (z.1 (T, k)).norm_coe_le_norm _)).trans hnorm_le
  exact max_le (by positivity) (by linarith)

lemma continuous_shigaBoxCell_time {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T : ℕ) (k : ℤ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (z : ShigaPathSpace) :
    Continuous (fun r : ℝ≥0 ↦ shigaBoxCell T u₀ q G k r z) := by
  have hbox := continuous_shigaBoxVal hu₀_cont hu₀_tem T k
  have hG_shift : Integrable (fun y : ℝ ↦ G ((k : ℝ) + y)) volume :=
    hG_int.comp_add_left (k : ℝ)
  have hrew : (fun r : ℝ≥0 ↦ shigaBoxCell T u₀ q G k r z) =
      fun r : ℝ≥0 ↦ ∫ y in Set.Ioc (0 : ℝ) 1,
        (shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y) := by
    ext r
    rw [shigaBoxCell, intervalIntegral.integral_of_le zero_le_one]
  rw [hrew, continuous_iff_continuousAt]
  intro r₀
  obtain ⟨U, hU, B, hB0, hB⟩ :=
    exists_local_bound_shigaBoxVal hu₀_cont hu₀_tem T k (r₀ + 1) z
  have hzU : z ∈ U := mem_of_mem_nhds hU
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y : ℝ ↦ B ^ q * ‖G ((k : ℝ) + y)‖) ?_ ?_ ?_ ?_
  · refine .of_forall fun r ↦ ?_
    have hc : Continuous (fun y : ℝ ↦ (shigaBoxVal T u₀ k r z y) ^ q) :=
      (hbox.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).rpow_const
        fun _ ↦ Or.inr hq.le
    exact hc.aestronglyMeasurable.mul hG_shift.aestronglyMeasurable.restrict
  · filter_upwards [Iic_mem_nhds (lt_add_one r₀)] with r hr
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (shigaBoxVal_nonneg ..) _)]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (shigaBoxVal_nonneg ..) (hB z hzU r hr y ⟨hy.1.le, hy.2⟩) hq.le)
      (norm_nonneg _)
  · exact hG_shift.norm.integrableOn.const_mul (B ^ q)
  · refine .of_forall fun y ↦ ?_
    have hc : Continuous (fun r : ℝ≥0 ↦
        (shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y)) :=
      ((hbox.comp (continuous_id.prodMk (continuous_const (y := (z, y))))).rpow_const
        fun _ ↦ Or.inr hq.le).mul continuous_const
    exact hc.continuousAt

lemma continuous_shigaBoxCell_state {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T : ℕ) (k : ℤ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (r : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦ shigaBoxCell T u₀ q G k r z) := by
  have hbox := continuous_shigaBoxVal hu₀_cont hu₀_tem T k
  have hG_shift : Integrable (fun y : ℝ ↦ G ((k : ℝ) + y)) volume :=
    hG_int.comp_add_left (k : ℝ)
  have hrew : (fun z : ShigaPathSpace ↦ shigaBoxCell T u₀ q G k r z) =
      fun z : ShigaPathSpace ↦ ∫ y in Set.Ioc (0 : ℝ) 1,
        (shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y) := by
    ext z
    rw [shigaBoxCell, intervalIntegral.integral_of_le zero_le_one]
  rw [hrew, continuous_iff_continuousAt]
  intro z₀
  obtain ⟨U, hU, B, hB0, hB⟩ := exists_local_bound_shigaBoxVal hu₀_cont hu₀_tem T k r z₀
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y : ℝ ↦ B ^ q * ‖G ((k : ℝ) + y)‖) ?_ ?_ ?_ ?_
  · refine .of_forall fun z ↦ ?_
    have hc : Continuous (fun y : ℝ ↦ (shigaBoxVal T u₀ k r z y) ^ q) :=
      (hbox.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).rpow_const
        fun _ ↦ Or.inr hq.le
    exact hc.aestronglyMeasurable.mul hG_shift.aestronglyMeasurable.restrict
  · filter_upwards [hU] with z hz
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (shigaBoxVal_nonneg ..) _)]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (shigaBoxVal_nonneg ..) (hB z hz r le_rfl y ⟨hy.1.le, hy.2⟩) hq.le)
      (norm_nonneg _)
  · exact hG_shift.norm.integrableOn.const_mul (B ^ q)
  · refine .of_forall fun y ↦ ?_
    have hc : Continuous (fun z : ShigaPathSpace ↦
        (shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y)) :=
      ((hbox.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).rpow_const
        fun _ ↦ Or.inr hq.le).mul continuous_const
    exact hc.continuousAt

lemma exists_local_bound_shigaBoxSum {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (t : ℝ≥0) (z₀ : ShigaPathSpace) :
    ∃ U ∈ 𝓝 z₀, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ U, ∀ r : ℝ≥0, r ≤ t → |shigaBoxSum T R u₀ q G r z| ≤ B := by
  have hcell : ∀ k : ℤ, ∃ U ∈ 𝓝 z₀, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ U, ∀ r : ℝ≥0, r ≤ t → ∀ y ∈ Set.Icc (0 : ℝ) 1,
        shigaBoxVal T u₀ k r z y ≤ B :=
    fun k ↦ exists_local_bound_shigaBoxVal hu₀_cont hu₀_tem T k t z₀
  choose Uk hUk Bk hBk0 hBk using hcell
  let I : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
  let U : Set ShigaPathSpace := ⋂ k ∈ I, Uk k
  have hU : U ∈ 𝓝 z₀ := (biInter_mem I.finite_toSet).2 fun k _ ↦ hUk k
  set B : ℝ := ∑ k ∈ I, (Bk k) ^ q * ∫ y in Set.Ioc (0 : ℝ) 1, |G ((k : ℝ) + y)|
  refine ⟨U, hU, B, Finset.sum_nonneg fun k _ ↦
    mul_nonneg (rpow_nonneg (hBk0 k) _)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _),
    fun z hz r hr ↦ ?_⟩
  unfold shigaBoxSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hzk : z ∈ Uk k := Set.mem_iInter₂.1 hz k hk
  rw [shigaBoxCell, intervalIntegral.integral_of_le zero_le_one]
  have hG_shift : IntegrableOn (fun y : ℝ ↦ |G ((k : ℝ) + y)|) (Set.Ioc (0 : ℝ) 1) volume :=
    (hG_int.comp_add_left (k : ℝ)).abs.integrableOn
  have hint_f : IntegrableOn (fun y : ℝ ↦
      |(shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y)|) (Set.Ioc (0 : ℝ) 1) volume := by
    have hcont : Continuous (fun y : ℝ ↦ (shigaBoxVal T u₀ k r z y) ^ q) :=
      ((continuous_shigaBoxVal hu₀_cont hu₀_tem T k).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).rpow_const
        fun _ ↦ Or.inr hq.le
    refine (hG_shift.const_mul ((Bk k) ^ q)).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (hcont.aestronglyMeasurable.mul
          (hG_int.comp_add_left (k : ℝ)).aestronglyMeasurable.restrict)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (rpow_nonneg (shigaBoxVal_nonneg ..) _)]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (shigaBoxVal_nonneg ..) (hBk k z hzk r hr y ⟨hy.1.le, hy.2⟩) hq.le)
      (abs_nonneg _)
  calc |∫ y in Set.Ioc (0 : ℝ) 1, (shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y)|
      ≤ ∫ y in Set.Ioc (0 : ℝ) 1, |(shigaBoxVal T u₀ k r z y) ^ q * G ((k : ℝ) + y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in Set.Ioc (0 : ℝ) 1, (Bk k) ^ q * |G ((k : ℝ) + y)| := by
        refine setIntegral_mono_on hint_f (hG_shift.const_mul _) measurableSet_Ioc fun y hy ↦ ?_
        rw [abs_mul, abs_of_nonneg (rpow_nonneg (shigaBoxVal_nonneg ..) _)]
        exact mul_le_mul_of_nonneg_right
          (rpow_le_rpow (shigaBoxVal_nonneg ..) (hBk k z hzk r hr y ⟨hy.1.le, hy.2⟩) hq.le)
          (abs_nonneg _)
    _ = (Bk k) ^ q * ∫ y in Set.Ioc (0 : ℝ) 1, |G ((k : ℝ) + y)| := integral_const_mul _ _

lemma continuous_shigaBoxSum_time {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (z : ShigaPathSpace) :
    Continuous (fun r : ℝ≥0 ↦ shigaBoxSum T R u₀ q G r z) :=
  continuous_finsetSum _ fun k _ ↦
    continuous_shigaBoxCell_time hu₀_cont hu₀_tem T k hq hG_int z

lemma continuous_shigaBoxSum_state {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (r : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦ shigaBoxSum T R u₀ q G r z) :=
  continuous_finsetSum _ fun k _ ↦
    continuous_shigaBoxCell_state hu₀_cont hu₀_tem T k hq hG_int r

lemma continuous_setIntegral_shigaBoxSum {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, shigaBoxSum T R u₀ q G r z ∂nnvolume) :=
  continuous_setIntegral_Ioc_nnvolume_of_local_bound
    (fun z ↦ continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R hq hG_int z)
    (fun r ↦ continuous_shigaBoxSum_state hu₀_cont hu₀_tem T R hq hG_int r)
    (fun z₀ ↦ by
      obtain ⟨U, hU, B, _, hB⟩ :=
        exists_local_bound_shigaBoxSum hu₀_cont hu₀_tem T R hq hG_int t z₀
      exact ⟨U, hU, B, fun z hz r hr ↦ hB z hz r hr.2⟩)

lemma continuous_setIntegral_sq_shigaBoxSum {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, (shigaBoxSum T R u₀ q G r z) ^ 2 ∂nnvolume) :=
  continuous_setIntegral_Ioc_nnvolume_of_local_bound
    (fun z ↦ (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R hq hG_int z).pow 2)
    (fun r ↦ (continuous_shigaBoxSum_state hu₀_cont hu₀_tem T R hq hG_int r).pow 2)
    (fun z₀ ↦ by
      obtain ⟨U, hU, B, hB0, hB⟩ :=
        exists_local_bound_shigaBoxSum hu₀_cont hu₀_tem T R hq hG_int t z₀
      refine ⟨U, hU, B ^ 2, fun z hz r hr ↦ ?_⟩
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB z hz r hr.2) 2)

lemma continuous_shigaBoxMart {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (s : ℝ≥0) :
    Continuous (shigaBoxMart T R u₀ φ s) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  exact ((continuous_shigaBoxSum_state hu₀_cont hu₀_tem T R zero_lt_one
      (hφ.continuous.integrable_of_hasCompactSupport hsupp) s).sub continuous_const).sub
    (continuous_setIntegral_shigaBoxSum hu₀_cont hu₀_tem T R zero_lt_one
      (hφ''_cont.integrable_of_hasCompactSupport hφ''_supp) 0 s)

lemma continuous_setIntegral_shigaBoxModeB {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (T R : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, shigaBoxModeB γ T R u₀ b φ k r z ∂nnvolume) :=
  continuous_setIntegral_shigaBoxSum hu₀_cont hu₀_tem T R hγ0
    (integrable_basis_mul_test b hφ hsupp k) s t

lemma continuous_setIntegral_sq_shigaBoxModeB {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (T R : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume) :=
  continuous_setIntegral_sq_shigaBoxSum hu₀_cont hu₀_tem T R hγ0
    (integrable_basis_mul_test b hφ hsupp k) s t

lemma continuous_setIntegral_shigaBoxModeH {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (T R : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, shigaBoxModeH T R u₀ h φ k r z ∂nnvolume) :=
  continuous_setIntegral_shigaBoxSum hu₀_cont hu₀_tem T R zero_lt_one
    (integrable_env_mul_test hh_meas hh_bdd hφ hsupp k) s t

lemma continuous_setIntegral_sq_shigaBoxModeH {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (T R : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume) :=
  continuous_setIntegral_sq_shigaBoxSum hu₀_cont hu₀_tem T R zero_lt_one
    (integrable_env_mul_test hh_meas hh_bdd hφ hsupp k) s t

lemma continuous_setIntegral_shigaBoxQuad {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (s t : ℝ≥0) :
    Continuous (fun z : ShigaPathSpace ↦
      ∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume) :=
  continuous_setIntegral_shigaBoxSum hu₀_cont hu₀_tem T R (by linarith)
    ((hφ.pow 2).integrable_of_hasCompactSupport
      (hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0)))) s t

/-- Partition of `Set.Ioc (0 : ℝ) 1` into `N + 1` disjoint uniform subintervals. -/
private lemma iUnion_Ioc_dyadic_partition (N : ℕ) :
    ∀ m ≤ N + 1,
      (⋃ i ∈ Finset.range m,
        Set.Ioc ((i : ℝ) / ((N + 1 : ℕ) : ℝ))
          (((i + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) =
        Set.Ioc (0 : ℝ) ((m : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hU : (⋃ i ∈ Finset.range (m + 1),
        Set.Ioc ((i : ℝ) / ((N + 1 : ℕ) : ℝ))
          (((i + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) =
      (⋃ i ∈ Finset.range m,
        Set.Ioc ((i : ℝ) / ((N + 1 : ℕ) : ℝ))
          (((i + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) ∪
      Set.Ioc ((m : ℝ) / ((N + 1 : ℕ) : ℝ))
        (((m + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, Nat.lt_succ_iff,
        le_iff_lt_or_eq]
      constructor
      · rintro ⟨i, hlt | rfl, hxi⟩
        · exact Or.inl ⟨i, hlt, hxi⟩
        · exact Or.inr hxi
      · rintro (⟨i, hlt, hxi⟩ | hxm)
        · exact ⟨i, Or.inl hlt, hxi⟩
        · exact ⟨m, Or.inr rfl, hxm⟩
    rw [hU, ih (Nat.le_of_succ_le hm)]
    exact Set.Ioc_union_Ioc_eq_Ioc (by positivity)
      (div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le)

/-- `shigaFiltration s`-strong measurability of a single box cell integral for `s ≤ T + 1`. -/
lemma stronglyMeasurable_shigaBoxCell {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T : ℕ} (k : ℤ) {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxCell T u₀ q G k s) := by
  have hG_shift : Integrable (fun y : ℝ ↦ G ((k : ℝ) + y)) volume :=
    hG_int.comp_add_left (k : ℝ)
  let a : ℕ → ℕ → ℝ := fun N i ↦ (i : ℝ) / ((N + 1 : ℕ) : ℝ)
  let bpt : ℕ → ℕ → ℝ := fun N i ↦ ((i + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  let S : ℕ → ShigaPathSpace → ℝ := fun N z ↦
    ∑ i ∈ Finset.range (N + 1),
      (shigaBoxVal T u₀ k s z (a N i)) ^ q *
        ∫ y in Set.Ioc (a N i) (bpt N i), G ((k : ℝ) + y)
  have hS_meas : ∀ N : ℕ, StronglyMeasurable[shigaFiltration s] (S N) := fun N ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hr : ((T + 1 : ℕ) : ℝ) * (shigaTimeCoord T s : ℝ) ≤ (s : ℝ) :=
      (mul_shigaTimeCoord_of_le hs).le
    have hbox_m : Measurable[shigaFiltration s]
        (fun z : ShigaPathSpace ↦ shigaBoxVal T u₀ k s z (a N i)) := by
      have hcoord := measurable_shigaPastEval_filtration
        (.box T k (shigaTimeCoord T s) (Set.projIcc 0 1 zero_le_one (a N i)) hr)
      exact measurable_const.max (measurable_const.add hcoord)
    exact ((hbox_m.pow_const q).mul measurable_const).stronglyMeasurable
  refine stronglyMeasurable_of_tendsto atTop hS_meas (tendsto_pi_nhds.2 fun z ↦ ?_)
  have hbox_y : Continuous (fun y : ℝ ↦ (shigaBoxVal T u₀ k s z y) ^ q) :=
    ((continuous_shigaBoxVal hu₀_cont hu₀_tem T k).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).rpow_const
      fun _ ↦ Or.inr hq.le
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hbox_y.continuousOn
  set M : ℝ := max M₀ 0
  have hM_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, (shigaBoxVal T u₀ k s z y) ^ q ≤ M :=
    fun y hy ↦ by
    have h1 := hM₀ y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (shigaBoxVal_nonneg ..) _)] at h1
    exact h1.trans (le_max_left _ _)
  let stepF : ℕ → ℝ → ℝ := fun N y ↦
    ∑ i ∈ Finset.range (N + 1),
      (Set.Ioc (a N i) (bpt N i)).indicator
        (fun _ ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q) y
  have hS_eq : ∀ N : ℕ, S N z =
      ∫ y in Set.Ioc (0 : ℝ) 1, stepF N y * G ((k : ℝ) + y) := fun N ↦ by
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hterm : ∀ i ∈ Finset.range (N + 1),
        IntegrableOn (fun y : ℝ ↦
          (Set.Ioc (a N i) (bpt N i)).indicator
            (fun _ ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q) y * G ((k : ℝ) + y))
          (Set.Ioc (0 : ℝ) 1) volume := fun i _ ↦ by
      have hrew : (fun y : ℝ ↦
          (Set.Ioc (a N i) (bpt N i)).indicator
            (fun _ ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q) y * G ((k : ℝ) + y)) =
          (Set.Ioc (a N i) (bpt N i)).indicator
            (fun y ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q * G ((k : ℝ) + y)) := by
        ext y; by_cases hy : y ∈ Set.Ioc (a N i) (bpt N i) <;> simp [hy]
      rw [hrew]
      exact (hG_shift.const_mul _).integrableOn.indicator measurableSet_Ioc
    have hsum_eq : (fun y : ℝ ↦ stepF N y * G ((k : ℝ) + y)) =
        fun y ↦ ∑ i ∈ Finset.range (N + 1),
          (Set.Ioc (a N i) (bpt N i)).indicator
            (fun _ ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q) y * G ((k : ℝ) + y) := by
      ext y; dsimp only [stepF]; rw [Finset.sum_mul]
    rw [hsum_eq, integral_finsetSum _ hterm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < N + 1 := Finset.mem_range.1 hi
    have hsub : Set.Ioc (a N i) (bpt N i) ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ by
      refine ⟨lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ a N i) hy.1,
        hy.2.trans ((div_le_one hpos).2 (by exact_mod_cast hi_lt))⟩
    have hrew : (fun y : ℝ ↦
        (Set.Ioc (a N i) (bpt N i)).indicator
          (fun _ ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q) y * G ((k : ℝ) + y)) =
        (Set.Ioc (a N i) (bpt N i)).indicator
          (fun y ↦ (shigaBoxVal T u₀ k s z (a N i)) ^ q * G ((k : ℝ) + y)) := by
      ext y; by_cases hy : y ∈ Set.Ioc (a N i) (bpt N i) <;> simp [hy]
    rw [hrew, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
      integral_const_mul]
  have huniq : ∀ (N : ℕ) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      ∃ i ∈ Finset.range (N + 1),
        y ∈ Set.Ioc (a N i) (bpt N i) ∧
        stepF N y = (shigaBoxVal T u₀ k s z (a N i)) ^ q := by
    intro N y hy
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hpart := iUnion_Ioc_dyadic_partition N (N + 1) le_rfl
    rw [div_self hpos.ne'] at hpart
    rw [← hpart, Set.mem_iUnion₂] at hy
    obtain ⟨i, hi, hyi⟩ := hy
    refine ⟨i, hi, hyi, ?_⟩
    dsimp only [stepF]
    rw [Finset.sum_eq_single i]
    · have hyi' : y ∈ Set.Ioc (a N i) (bpt N i) := hyi
      simp [hyi']
    · intro j _ hji
      have hnot : y ∉ Set.Ioc (a N j) (bpt N j) := by
        intro hyj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hle : bpt N j ≤ a N i :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlt) hpos.le
          linarith [hyi.1, hyj.2]
        · have hle : bpt N i ≤ a N j :=
            div_le_div_of_nonneg_right (by exact_mod_cast hgt) hpos.le
          linarith [hyi.2, hyj.1]
      simp [hnot]
    · intro hni; exact absurd hi hni
  have hrew_lim : shigaBoxCell T u₀ q G k s z =
      ∫ y in Set.Ioc (0 : ℝ) 1, (shigaBoxVal T u₀ k s z y) ^ q * G ((k : ℝ) + y) := by
    rw [shigaBoxCell, intervalIntegral.integral_of_le zero_le_one]
  rw [hrew_lim]
  simp_rw [hS_eq]
  refine tendsto_integral_of_dominated_convergence
    (bound := fun y : ℝ ↦ M * ‖G ((k : ℝ) + y)‖) ?_ ?_ ?_ ?_
  · intro N
    have hsm : Measurable (stepF N) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Ioc
    exact hsm.aestronglyMeasurable.mul hG_shift.aestronglyMeasurable.restrict
  · exact hG_shift.norm.integrableOn.const_mul M
  · intro N
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy ↦ ?_)
    obtain ⟨i, hi, _, hstep⟩ := huniq N hy
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hai : a N i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hpos).2
        (by exact_mod_cast (Finset.mem_range.1 hi).le)⟩
    rw [hstep, norm_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (shigaBoxVal_nonneg ..) _)]
    exact mul_le_mul_of_nonneg_right (hM_le (a N i) hai) (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy ↦ ?_)
    have hstep_lim : Tendsto (fun N ↦ stepF N y) atTop
        (𝓝 ((shigaBoxVal T u₀ k s z y) ^ q)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ :=
        Metric.continuousAt_iff.1 (hbox_y.continuousAt (x := y)) ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      obtain ⟨i, _, hyi, hstep⟩ := huniq N hy
      rw [hstep]
      refine hδ_cont ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hyi.1.le), neg_sub]
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hgap : bpt N i - a N i = 1 / ((N + 1 : ℕ) : ℝ) := by
        dsimp only [a, bpt]; push_cast; ring
      have hinv_lt : 1 / ((N + 1 : ℕ) : ℝ) < δ := by
        have h1 : 1 / δ < ((N + 1 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hN
          push_cast; linarith
        rw [div_lt_iff₀ hpos]
        have h2 := (div_lt_iff₀ hδ).1 h1
        linarith
      linarith [hyi.2]
    exact hstep_lim.mul tendsto_const_nhds

lemma stronglyMeasurable_shigaBoxSum {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ} (hG_int : Integrable G volume)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxSum T R u₀ q G s) :=
  Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    stronglyMeasurable_shigaBoxCell hu₀_cont hu₀_tem k hq hG_int hs

/-- `shigaFiltration s`-strong measurability of `z ↦ ∫ r in Set.Ioc 0 s, F r z ∂nnvolume` for
pathwise-continuous adapted processes `F`. -/
lemma stronglyMeasurable_setIntegral_Ioc_of_continuous_time
    {F : ℝ≥0 → ShigaPathSpace → ℝ} {s : ℝ≥0}
    (hcont : ∀ z, Continuous (fun r : ℝ≥0 ↦ F r z))
    (hmeas : ∀ r ≤ s, StronglyMeasurable[shigaFiltration r] (F r)) :
    StronglyMeasurable[shigaFiltration s]
      (fun z ↦ ∫ r in Set.Ioc (0 : ℝ≥0) s, F r z ∂nnvolume) := by
  let D : ℕ → ShigaPathSpace → ℝ := fun N z ↦
    ∑ i ∈ Finset.range (N + 1),
      ((s : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        F (Real.toNNReal ((i : ℝ) * ((s : ℝ) / ((N + 1 : ℕ) : ℝ)))) z
  have hD_meas : ∀ N : ℕ, StronglyMeasurable[shigaFiltration s] (D N) := fun N ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have hi_le : (i : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_range.1 hi).le
    have hr_le : Real.toNNReal ((i : ℝ) * ((s : ℝ) / ((N + 1 : ℕ) : ℝ))) ≤ s := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      calc (i : ℝ) * ((s : ℝ) / ((N + 1 : ℕ) : ℝ))
          = ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) * (s : ℝ) := by ring
        _ ≤ 1 * (s : ℝ) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 hi_le) s.2
        _ = (s : ℝ) := one_mul _
    exact ((hmeas _ hr_le).mono (shigaFiltration.mono hr_le)).const_mul _
  refine stronglyMeasurable_of_tendsto atTop hD_meas (tendsto_pi_nhds.2 fun z ↦ ?_)
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ s), NNReal.coe_zero]
  simpa [D] using tendsto_riemannSum_intervalIntegral
    ((hcont z).comp continuous_real_toNNReal) (NNReal.coe_nonneg s)

lemma stronglyMeasurable_shigaBoxMart {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxMart T R u₀ φ s) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hsupp
  have hφ''_int : Integrable (deriv (deriv φ)) volume :=
    hφ''_cont.integrable_of_hasCompactSupport hφ''_supp
  refine ((stronglyMeasurable_shigaBoxSum hu₀_cont hu₀_tem zero_lt_one hφ_int hs).sub
    stronglyMeasurable_const).sub ?_
  refine stronglyMeasurable_setIntegral_Ioc_of_continuous_time
    (fun z ↦ continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R zero_lt_one hφ''_int z)
    (fun r hr ↦ stronglyMeasurable_shigaBoxSum hu₀_cont hu₀_tem zero_lt_one hφ''_int
      ((NNReal.coe_le_coe.2 hr).trans hs))

lemma stronglyMeasurable_shigaBoxModeB {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxModeB γ T R u₀ b φ k s) :=
  stronglyMeasurable_shigaBoxSum hu₀_cont hu₀_tem hγ0
    (integrable_basis_mul_test b hφ hsupp k) hs

lemma stronglyMeasurable_shigaBoxModeH {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxModeH T R u₀ h φ k s) :=
  stronglyMeasurable_shigaBoxSum hu₀_cont hu₀_tem zero_lt_one
    (integrable_env_mul_test hh_meas hh_bdd hφ hsupp k) hs

lemma stronglyMeasurable_shigaBoxQuad {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {T R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    StronglyMeasurable[shigaFiltration s] (shigaBoxQuad γ T R u₀ φ s) :=
  stronglyMeasurable_shigaBoxSum hu₀_cont hu₀_tem (by linarith)
    ((hφ.pow 2).integrable_of_hasCompactSupport
      (hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0)))) hs

lemma stronglyMeasurable_shigaAdapPhi1 {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (r : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[shigaFiltration r] (fun z ↦ shigaAdapPhi1 γ u₀ b φ R r z k) :=
  stronglyMeasurable_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b hφ hsupp k
    (le_shigaSliceT_add_one r)

lemma stronglyMeasurable_shigaAdapPhi2 {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {R : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (r : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[shigaFiltration r] (fun z ↦ shigaAdapPhi2 u₀ h φ R r z k) :=
  stronglyMeasurable_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd hφ hsupp k
    (le_shigaSliceT_add_one r)

end ContinuityAndAdaptedness

end ProbabilityTheory.Shiga
