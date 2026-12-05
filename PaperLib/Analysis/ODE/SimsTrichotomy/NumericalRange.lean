/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SimsTrichotomy.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Numerical-Range Cones, Separating Half-Planes, and Sims Energy Identities

Numerical-range geometry, Hilbert closest-point separation, weighted `L²_w([a, b))` membership,
finite Sims Dirichlet energy, and the rotated sesquilinear dissipation identity for complex
Carathéodory Sturm–Liouville equations `-(p y')' + q y = λ w y` on `ODE.sturmInterval a b`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Numerical-range cones, separating pairs, and separating half-planes -/

section NumericalRangeCone

/-- Generator set `{q(x) / w(x) + r * p(x) | x ∈ E, 0 < r}` of the numerical-range cone. -/
noncomputable def numericalRangeGen (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ x ∈ E, ∃ r : ℝ, 0 < r ∧ z = q x / (w x : ℂ) + (r : ℂ) * p x}

theorem numericalRangeGen_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) :
    numericalRangeGen p q w E =
      {z : ℂ | ∃ x ∈ E, ∃ r : ℝ, 0 < r ∧ z = q x / (w x : ℂ) + (r : ℂ) * p x} := by rfl

@[simp, grind =] theorem mem_numericalRangeGen {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {z : ℂ} :
    z ∈ numericalRangeGen p q w E ↔
      ∃ x ∈ E, ∃ r : ℝ, 0 < r ∧ z = q x / (w x : ℂ) + (r : ℂ) * p x := Iff.rfl

/-- Closed convex numerical-range cone `Q = closure (convexHull ℝ (numericalRangeGen p q w E))`.
-/
noncomputable def numericalRangeCone (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) : Set ℂ :=
  closure (convexHull ℝ (numericalRangeGen p q w E))

theorem numericalRangeCone_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) :
    numericalRangeCone p q w E = closure (convexHull ℝ (numericalRangeGen p q w E)) := by rfl

@[simp, grind =] theorem mem_numericalRangeCone {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {z : ℂ} :
    z ∈ numericalRangeCone p q w E ↔
      z ∈ closure (convexHull ℝ (numericalRangeGen p q w E)) := Iff.rfl

theorem isClosed_numericalRangeCone (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) :
    IsClosed (numericalRangeCone p q w E) := isClosed_closure

theorem convex_numericalRangeCone (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) :
    Convex ℝ (numericalRangeCone p q w E) := (convex_convexHull ℝ _).closure

theorem numericalRangeGen_subset_numericalRangeCone (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) :
    numericalRangeGen p q w E ⊆ numericalRangeCone p q w E :=
  (subset_convexHull ℝ _).trans subset_closure

theorem mem_numericalRangeCone_of_mem {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {x : ℝ}
    (hx : x ∈ E) {r : ℝ} (hr : 0 < r) :
    q x / (w x : ℂ) + (r : ℂ) * p x ∈ numericalRangeCone p q w E :=
  numericalRangeGen_subset_numericalRangeCone p q w E ⟨x, hx, r, hr, rfl⟩

theorem numericalRangeCone_nonempty {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} (hE : E.Nonempty) :
    (numericalRangeCone p q w E).Nonempty :=
  let ⟨x, hx⟩ := hE
  ⟨q x / (w x : ℂ) + (1 : ℂ) * p x, by
    simpa using mem_numericalRangeCone_of_mem (p := p) (q := q) (w := w) hx zero_lt_one⟩

theorem numericalRangeCone_mono {p q : ℝ → ℂ} {w : ℝ → ℝ} {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂) :
    numericalRangeCone p q w E₁ ⊆ numericalRangeCone p q w E₂ :=
  closure_mono (convexHull_mono fun _ ⟨x, hx, r, hr, hz⟩ ↦ ⟨x, hE hx, r, hr, hz⟩)

/-- Admissible separating pair `(θ, K) ∈ ℝ × ℂ`:
`0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (z - K)).re` for every `z ∈ numericalRangeCone p q w E`.
-/
def IsAdmissibleSeparatingPair (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) (θ : ℝ) (K : ℂ) : Prop :=
  ∀ z ∈ numericalRangeCone p q w E, 0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (z - K)).re

theorem isAdmissibleSeparatingPair_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (E : Set ℝ) (θ : ℝ) (K : ℂ) :
    IsAdmissibleSeparatingPair p q w E θ K =
      ∀ z ∈ numericalRangeCone p q w E,
        0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (z - K)).re := by rfl

@[simp, grind =] theorem isAdmissibleSeparatingPair_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K : ℂ} :
    IsAdmissibleSeparatingPair p q w E θ K ↔
      ∀ z ∈ numericalRangeCone p q w E,
        0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (z - K)).re := Iff.rfl

/-- Negative separating half-plane `Λ_{θ, K} = {λ ∈ ℂ | Re(e^{iθ} (λ - K)) < 0}`. -/
def separatingHalfPlane (θ : ℝ) (K : ℂ) : Set ℂ :=
  {lam : ℂ | (Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re < 0}

theorem separatingHalfPlane_def (θ : ℝ) (K : ℂ) :
    separatingHalfPlane θ K =
      {lam : ℂ | (Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re < 0} := by rfl

@[simp, grind =] theorem mem_separatingHalfPlane {θ : ℝ} {K lam : ℂ} :
    lam ∈ separatingHalfPlane θ K ↔
      (Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re < 0 := Iff.rfl

theorem isOpen_separatingHalfPlane (θ : ℝ) (K : ℂ) : IsOpen (separatingHalfPlane θ K) :=
  isOpen_lt
    (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    continuous_const

theorem disjoint_numericalRangeCone_separatingHalfPlane {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K : ℂ} (hS : IsAdmissibleSeparatingPair p q w E θ K) :
    Disjoint (numericalRangeCone p q w E) (separatingHalfPlane θ K) :=
  disjoint_left.mpr fun z hzQ hzΛ ↦ not_lt_of_ge (hS z hzQ) hzΛ

end NumericalRangeCone

/-! ### 2. Hilbert closest-point separation and generator-level characterization -/

section Separation

/-- Existence and uniqueness of the closest point `K ∈ numericalRangeCone p q w E` to `lam : ℂ`.
-/
theorem existsUnique_closest_numericalRangeCone {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    (hE : E.Nonempty) (lam : ℂ) :
    ∃! K : ℂ, K ∈ numericalRangeCone p q w E ∧
      ‖lam - K‖ = ⨅ z : numericalRangeCone p q w E, ‖lam - z‖ := by
  have hQ_conv := convex_numericalRangeCone p q w E
  obtain ⟨K, hK_mem, hK_min⟩ := exists_norm_eq_iInf_of_complete_convex
    (numericalRangeCone_nonempty hE) (isClosed_numericalRangeCone p q w E).isComplete hQ_conv lam
  refine ⟨K, ⟨hK_mem, hK_min⟩, fun K' ⟨hK'_mem, hK'_min⟩ ↦ ?_⟩
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hQ_conv hK_mem).mp hK_min K' hK'_mem
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hQ_conv hK'_mem).mp hK'_min K hK_mem
  have hsq : ‖K' - K‖ ^ 2 ≤ 0 := by
    have hsum : inner ℝ (K' - K) (K' - K) =
        inner ℝ (lam - K) (K' - K) + inner ℝ (lam - K') (K - K') := by
      rw [← neg_sub K' K, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]; congr 1; abel
    rw [real_inner_self_eq_norm_sq] at hsum; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (K' - K)]))

/-- **Hilbert closest-point separation:** for any `lam ∉ numericalRangeCone p q w E` (with
`E.Nonempty`), there exist `θ : ℝ` and `K ∈ numericalRangeCone p q w E` forming an admissible
separating pair with `lam ∈ separatingHalfPlane θ K` and
`-(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re = ‖lam - K‖`. -/
theorem exists_isAdmissibleSeparatingPair_of_notMem {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    (hE : E.Nonempty) {lam : ℂ} (hlam : lam ∉ numericalRangeCone p q w E) :
    ∃ θ : ℝ, ∃ K ∈ numericalRangeCone p q w E,
      IsAdmissibleSeparatingPair p q w E θ K ∧ lam ∈ separatingHalfPlane θ K ∧
        -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re = ‖lam - K‖ := by
  obtain ⟨K, ⟨hK_mem, hK_min⟩, _⟩ :=
    existsUnique_closest_numericalRangeCone (p := p) (q := q) (w := w) hE lam
  have hnorm_pos : 0 < ‖lam - K‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hlam (h ▸ hK_mem))
  have hnorm_ne : (‖lam - K‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  let θ : ℝ := Complex.arg (-starRingEnd ℂ (lam - K))
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      -starRingEnd ℂ (lam - K) / (‖lam - K‖ : ℂ) := by
    have hmul := Complex.norm_mul_exp_arg_mul_I (-starRingEnd ℂ (lam - K))
    rw [norm_neg, Complex.norm_conj, mul_comm] at hmul; exact (eq_div_iff hnorm_ne).mpr hmul
  have hinner :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_numericalRangeCone p q w E) hK_mem).mp hK_min
  have hprod : Complex.exp ((θ : ℂ) * Complex.I) * (lam - K) = -(‖lam - K‖ : ℂ) := by
    rw [hexp, div_mul_eq_mul_div, neg_mul, Complex.conj_mul']; field_simp [hnorm_ne]
  refine ⟨θ, K, hK_mem, fun z hz ↦ ?_, ?_, ?_⟩
  · have hre : (Complex.exp ((θ : ℂ) * Complex.I) * (z - K)).re =
        -inner ℝ (lam - K) (z - K) / ‖lam - K‖ := by
      rw [hexp, neg_div, neg_mul, div_mul_eq_mul_div, Complex.neg_re, Complex.div_ofReal_re,
        mul_comm, Complex.inner, neg_div]
    rw [hre]; exact div_nonneg (neg_nonneg.mpr (hinner z hz)) hnorm_pos.le
  · rw [mem_separatingHalfPlane, hprod, Complex.neg_re, Complex.ofReal_re]; linarith
  · rw [hprod, Complex.neg_re, Complex.ofReal_re, neg_neg]

/-- Complement of `ODE.numericalRangeCone p q w E` as the union of all separating half-planes. -/
theorem compl_numericalRangeCone_eq_iUnion_separatingHalfPlane {p q : ℝ → ℂ} {w : ℝ → ℝ}
    {E : Set ℝ} (hE : E.Nonempty) :
    (numericalRangeCone p q w E)ᶜ =
      ⋃ (θ : ℝ) (K : ℂ) (_ : IsAdmissibleSeparatingPair p q w E θ K),
        separatingHalfPlane θ K := by
  ext lam; simp only [mem_compl_iff, mem_iUnion, exists_prop]
  refine ⟨fun hnot ↦ ?_, fun ⟨θ, K, hS, hlam⟩ hmem ↦
    (disjoint_left.mp (disjoint_numericalRangeCone_separatingHalfPlane hS) hmem) hlam⟩
  obtain ⟨θ, K, _, hS, hlam, _⟩ := exists_isAdmissibleSeparatingPair_of_notMem hE hnot
  exact ⟨θ, K, hS, hlam⟩

private noncomputable def rotReCLM (θ : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((θ : ℂ) * Complex.I)))

private lemma rotReCLM_mul_sq (θ : ℝ) (z : ℂ) (r : ℝ) :
    rotReCLM θ (z * ((r : ℝ) ^ 2 : ℂ)) = (Complex.exp ((θ : ℂ) * Complex.I) * z).re * r ^ 2 := by
  change (Complex.exp ((θ : ℂ) * Complex.I) * (z * ((r : ℝ) ^ 2 : ℂ))).re = _
  rw [← mul_assoc, ← Complex.ofReal_pow, mul_comm _ ((r ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul,
    mul_comm]

/-- Pointwise generator characterization of `ODE.IsAdmissibleSeparatingPair` when `0 < w` on `E`.
-/
theorem isAdmissibleSeparatingPair_iff_forall_mem {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    (hw : ∀ x ∈ E, 0 < w x) {θ : ℝ} {K : ℂ} :
    IsAdmissibleSeparatingPair p q w E θ K ↔
      ∀ x ∈ E, 0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re ∧
        0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re := by
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let H : Set ℂ := {z : ℂ | 0 ≤ (ζ * (z - K)).re}
  have hH_eq : H = rotReCLM θ ⁻¹' Ici (rotReCLM θ K) := by
    ext z; simp only [H, mem_ofPred_eq, mem_preimage, mem_Ici]
    change _ ↔ rotReCLM θ K ≤ rotReCLM θ z; rw [mul_sub, Complex.sub_re, sub_nonneg]; rfl
  have hsub_iff : numericalRangeCone p q w E ⊆ H ↔ numericalRangeGen p q w E ⊆ H :=
    ⟨fun h ↦ (numericalRangeGen_subset_numericalRangeCone p q w E).trans h, fun h ↦ by
      rw [numericalRangeCone_def]
      exact closure_minimal (convexHull_min h
        (hH_eq ▸ (convex_Ici _).linear_preimage (rotReCLM θ).toLinearMap))
        (hH_eq ▸ isClosed_Ici.preimage (rotReCLM θ).continuous)⟩
  have hid : ∀ x ∈ E, ∀ r : ℝ, (ζ * (q x / (w x : ℂ) + (r : ℂ) * p x - K)).re =
      (w x)⁻¹ * (ζ * (q x - (w x : ℂ) * K)).re + r * (ζ * p x).re := fun x hx r ↦ by
    have hw_ne : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x hx).ne'
    have hz_eq : ζ * (q x / (w x : ℂ) + (r : ℂ) * p x - K) =
        ((w x : ℂ)⁻¹ * (ζ * (q x - (w x : ℂ) * K))) + (r : ℂ) * (ζ * p x) := by
      field_simp [hw_ne]; ring
    rw [hz_eq, Complex.add_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  change numericalRangeCone p q w E ⊆ H ↔ _
  rw [hsub_iff]
  refine ⟨fun h x hx ↦ ?_, fun h z ⟨x, hx, r, hr, hz⟩ ↦ ?_⟩
  · have hw_pos := hw x hx
    let A : ℝ := (ζ * (q x - (w x : ℂ) * K)).re; let B : ℝ := (ζ * p x).re
    have hr_bound : ∀ r : ℝ, 0 < r → 0 ≤ (w x)⁻¹ * A + r * B := fun r hr ↦ by
      have hz_mem : q x / (w x : ℂ) + (r : ℂ) * p x ∈ H := h ⟨x, hx, r, hr, rfl⟩
      dsimp only [H, mem_ofPred_eq] at hz_mem; rwa [hid x hx r] at hz_mem
    have hB : 0 ≤ B := by
      by_contra! hB_neg
      have hbad := hr_bound ((|(w x)⁻¹ * A| + 1) / (-B))
        (div_pos (by positivity) (neg_pos.mpr hB_neg))
      rw [show (|(w x)⁻¹ * A| + 1) / (-B) * B = -(|(w x)⁻¹ * A| + 1) by
        field_simp [hB_neg.ne]] at hbad
      linarith [le_abs_self ((w x)⁻¹ * A)]
    have hA : 0 ≤ A := by
      suffices hinv : 0 ≤ (w x)⁻¹ * A from nonneg_of_mul_nonneg_right hinv (inv_pos.mpr hw_pos)
      by_contra! hinv_neg
      let r : ℝ := -((w x)⁻¹ * A) / (2 * (B + 1))
      have hr_pos : 0 < r := div_pos (neg_pos.mpr hinv_neg) (by positivity)
      have hbad := hr_bound r hr_pos
      have hr_le : r * B ≤ r * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      rw [show r * (B + 1) = -((w x)⁻¹ * A) / 2 by
        dsimp only [r]; field_simp [(by linarith : B + 1 ≠ 0)]] at hr_le
      linarith
    exact ⟨hB, hA⟩
  · change 0 ≤ (ζ * (z - K)).re
    rw [hz, hid x hx r]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (hw x hx).le) (h x hx).2)
      (mul_nonneg hr.le (h x hx).1)

end Separation

/-! ### 3. Weighted `L²_w`, finite Sims Dirichlet energy, and dissipation identity -/

section WeightedL2AndEnergy

/-- Weighted `L²_w([a, b))` membership predicate. -/
def MemWeightedL2On (w : ℝ → ℝ) (a : ℝ) (b : WithTop ℝ) (y : ℝ → ℂ) : Prop :=
  IntegrableOn (fun x ↦ ‖y x‖ ^ 2 * w x) (sturmInterval a b) volume

theorem memWeightedL2On_def (w : ℝ → ℝ) (a : ℝ) (b : WithTop ℝ) (y : ℝ → ℂ) :
    MemWeightedL2On w a b y =
      IntegrableOn (fun x ↦ ‖y x‖ ^ 2 * w x) (sturmInterval a b) volume := by rfl

@[simp, grind =] theorem memWeightedL2On_iff {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} :
    MemWeightedL2On w a b y ↔
      IntegrableOn (fun x ↦ ‖y x‖ ^ 2 * w x) (sturmInterval a b) volume := Iff.rfl

theorem memWeightedL2On_zero (w : ℝ → ℝ) (a : ℝ) (b : WithTop ℝ) : MemWeightedL2On w a b 0 := by
  simp [MemWeightedL2On]

theorem MemWeightedL2On.smul {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} (c : ℂ)
    (hy : MemWeightedL2On w a b y) : MemWeightedL2On w a b (c • y) := by
  rw [memWeightedL2On_iff] at hy ⊢
  rw [show (fun x ↦ ‖(c • y) x‖ ^ 2 * w x) = fun x ↦ ‖c‖ ^ 2 * (‖y x‖ ^ 2 * w x) from by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring]
  exact hy.const_mul (‖c‖ ^ 2)

theorem MemWeightedL2On.neg {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ}
    (hy : MemWeightedL2On w a b y) : MemWeightedL2On w a b (-y) := by
  simpa only [neg_one_smul] using hy.smul (-1 : ℂ)

private lemma integrableOn_mul_norm_sq_add {α : ℝ → ℝ} {u v : ℝ → ℂ} {S : Set ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict S))
    (hv_meas : AEStronglyMeasurable v (volume.restrict S))
    (hu : IntegrableOn (fun x ↦ α x * ‖u x‖ ^ 2) S volume)
    (hv : IntegrableOn (fun x ↦ α x * ‖v x‖ ^ 2) S volume) :
    IntegrableOn (fun x ↦ α x * ‖u x + v x‖ ^ 2) S volume := by
  let g : ℝ → ℝ := fun x ↦ ‖u x + v x‖ ^ 2 / (‖u x‖ ^ 2 + ‖v x‖ ^ 2)
  have hfact : ∀ x : ℝ, g x * (α x * ‖u x‖ ^ 2 + α x * ‖v x‖ ^ 2) =
      α x * ‖u x + v x‖ ^ 2 := fun x ↦ by
    by_cases h0 : ‖u x‖ ^ 2 + ‖v x‖ ^ 2 = 0
    · obtain ⟨hu0, hv0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
      simp [g, norm_eq_zero.mp (sq_eq_zero_iff.mp hu0), norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)]
    · dsimp only [g]; field_simp [h0]
  have hg_le : ∀ x : ℝ, 0 ≤ g x ∧ g x ≤ 2 := fun x ↦ by
    refine ⟨by dsimp only [g]; positivity, ?_⟩
    by_cases h0 : ‖u x‖ ^ 2 + ‖v x‖ ^ 2 = 0
    · dsimp only [g]; rw [h0, div_zero]; exact zero_le_two
    · have hpos : 0 < ‖u x‖ ^ 2 + ‖v x‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      dsimp only [g]; rw [div_le_iff₀ hpos]
      nlinarith [norm_add_le (u x) (v x), sq_nonneg (‖u x‖ - ‖v x‖), norm_nonneg (u x + v x)]
  have hg_meas : AEStronglyMeasurable g (volume.restrict S) :=
    ((hu_meas.add hv_meas).aemeasurable.norm.pow_const 2 |>.div
      ((hu_meas.aemeasurable.norm.pow_const 2).add
        (hv_meas.aemeasurable.norm.pow_const 2))).aestronglyMeasurable
  have hsum := hu.add hv
  refine (Integrable.mono' (hsum.norm.const_mul 2) (hg_meas.mul hsum.aestronglyMeasurable) ?_)
    |>.congr (ae_of_all _ hfact)
  filter_upwards with x
  simp only [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_le x).1]
  exact mul_le_mul_of_nonneg_right (hg_le x).2 (abs_nonneg _)

theorem MemWeightedL2On.add {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {y z : ℝ → ℂ}
    (hy_meas : AEStronglyMeasurable y (volume.restrict (sturmInterval a b)))
    (hz_meas : AEStronglyMeasurable z (volume.restrict (sturmInterval a b)))
    (hy : MemWeightedL2On w a b y) (hz : MemWeightedL2On w a b z) :
    MemWeightedL2On w a b (y + z) := by
  rw [memWeightedL2On_iff] at hy hz ⊢
  simpa only [Pi.add_apply, mul_comm] using integrableOn_mul_norm_sq_add hy_meas hz_meas
    (by simpa only [mul_comm] using hy) (by simpa only [mul_comm] using hz)

theorem MemWeightedL2On.sub {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {y z : ℝ → ℂ}
    (hy_meas : AEStronglyMeasurable y (volume.restrict (sturmInterval a b)))
    (hz_meas : AEStronglyMeasurable z (volume.restrict (sturmInterval a b)))
    (hy : MemWeightedL2On w a b y) (hz : MemWeightedL2On w a b z) :
    MemWeightedL2On w a b (y - z) := by
  simpa only [sub_eq_add_neg] using hy.add hy_meas hz_meas.neg hz.neg

theorem MemWeightedL2On.congr_ae {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {y z : ℝ → ℂ}
    (hy : MemWeightedL2On w a b y) (h : y =ᵐ[volume.restrict (sturmInterval a b)] z) :
    MemWeightedL2On w a b z :=
  hy.congr_fun_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Monotone-exhaustion characterization of `IntegrableOn f (sturmInterval a b) volume` for a.e.
nonnegative `f` integrable on every `[a, c n]`. -/
theorem integrableOn_sturmInterval_iff_bddAbove_intervalIntegral {f : ℝ → ℝ} {a : ℝ}
    {b : WithTop ℝ} {c : ℕ → ℝ} (hc_mem : ∀ n, c n ∈ sturmInterval a b)
    (hc_tend : Tendsto c atTop (sturmEndpointFilter b))
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 ≤ f x)
    (h_loc : ∀ n, IntegrableOn f (Icc a (c n)) volume) :
    IntegrableOn f (sturmInterval a b) volume ↔
      BddAbove (Set.range fun n ↦ ∫ t in a..c n, f t) := by
  have hsub : ∀ n, Ioc a (c n) ⊆ sturmInterval a b := fun n ↦
    Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval (hc_mem n))
  refine ⟨fun hf ↦ ⟨∫ t in sturmInterval a b, f t, ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only; rw [intervalIntegral.integral_of_le (mem_sturmInterval.mp (hc_mem n)).1]
    exact setIntegral_mono_set hf hf_nonneg (Eventually.of_forall (hsub n))
  · have hcov : AECover (volume.restrict (sturmInterval a b)) atTop (fun n ↦ Ioc a (c n)) :=
      { ae_eventually_mem := by
          rw [← restrict_sturmOpenInterval_eq_restrict_sturmInterval a b]
          filter_upwards [ae_restrict_mem (measurableSet_sturmOpenInterval a b)] with x hx
          have hx' := mem_sturmOpenInterval.mp hx
          exact (hc_tend.eventually
            (eventually_mem_sturmOpenInterval_sturmEndpointFilter hx'.2)).mono
            fun n hn ↦ ⟨hx'.1, (mem_sturmOpenInterval.mp hn).1.le⟩
        measurableSet := fun _ ↦ measurableSet_Ioc }
    refine hcov.integrable_of_integral_bounded_of_nonneg_ae M
      (fun n ↦ by rw [IntegrableOn, Measure.restrict_restrict_of_subset (hsub n)]
                  exact (h_loc n).mono_set Ioc_subset_Icc_self) hf_nonneg
      (Eventually.of_forall fun n ↦ by
        rw [Measure.restrict_restrict_of_subset (hsub n),
          ← intervalIntegral.integral_of_le (mem_sturmInterval.mp (hc_mem n)).1]
        exact hM ⟨n, rfl⟩)

/-- Monotone-exhaustion characterization of `ODE.MemWeightedL2On w a b y`. -/
theorem memWeightedL2On_iff_bddAbove_intervalIntegral {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    {y : ℝ → ℂ} {c : ℕ → ℝ} (hc_mem : ∀ n, c n ∈ sturmInterval a b)
    (hc_tend : Tendsto c atTop (sturmEndpointFilter b))
    (hw_nonneg : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 ≤ w x)
    (h_loc : ∀ n, IntegrableOn (fun t ↦ ‖y t‖ ^ 2 * w t) (Icc a (c n)) volume) :
    MemWeightedL2On w a b y ↔ BddAbove (Set.range fun n ↦ ∫ t in a..c n, ‖y t‖ ^ 2 * w t) :=
  integrableOn_sturmInterval_iff_bddAbove_intervalIntegral hc_mem hc_tend
    (hw_nonneg.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx) h_loc

/-- Monotone-exhaustion characterization of `ODE.MemWeightedL2On w a b y` when `0 ≤ w` a.e.,
`w ∈ L¹_loc([a, b))`, and `y` is continuous on `[a, b)`. -/
theorem memWeightedL2On_iff_bddAbove_intervalIntegral_of_continuousOn {w : ℝ → ℝ} {a : ℝ}
    {b : WithTop ℝ} {y : ℝ → ℂ} {c : ℕ → ℝ} (hc_mem : ∀ n, c n ∈ sturmInterval a b)
    (hc_tend : Tendsto c atTop (sturmEndpointFilter b))
    (hw_nonneg : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 ≤ w x)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hy_cont : ContinuousOn y (sturmInterval a b)) :
    MemWeightedL2On w a b y ↔ BddAbove (Set.range fun n ↦ ∫ t in a..c n, ‖y t‖ ^ 2 * w t) := by
  refine memWeightedL2On_iff_bddAbove_intervalIntegral hc_mem hc_tend hw_nonneg fun n ↦ ?_
  have hw_c := (locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) (c n) (hc_mem n)
  have hy_sq : ContinuousOn (fun t ↦ ‖y t‖ ^ 2) (Icc a (c n)) :=
    (hy_cont.mono (Icc_subset_sturmInterval (hc_mem n))).norm.pow 2
  simpa only [mul_comm] using hw_c.continuousOn_mul hy_sq isCompact_Icc

/-- Finite Sims Dirichlet energy predicate at `(θ, K)` on `[a, b)`. -/
def HasFiniteSimsEnergyOn (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K : ℂ)
    (a : ℝ) (b : WithTop ℝ) (y : ℝ → ℂ) : Prop :=
  LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
    IntegrableOn (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv y x‖ ^ 2)
      (sturmInterval a b) volume ∧
    IntegrableOn
      (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖y x‖ ^ 2)
      (sturmInterval a b) volume ∧
    MemWeightedL2On w a b y

theorem hasFiniteSimsEnergyOn_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K : ℂ)
    (a : ℝ) (b : WithTop ℝ) (y : ℝ → ℂ) :
    HasFiniteSimsEnergyOn p q w θ K a b y =
      (LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
        IntegrableOn (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv y x‖ ^ 2)
          (sturmInterval a b) volume ∧
        IntegrableOn
          (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖y x‖ ^ 2)
          (sturmInterval a b) volume ∧
        MemWeightedL2On w a b y) := by rfl

@[simp, grind =] theorem hasFiniteSimsEnergyOn_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} :
    HasFiniteSimsEnergyOn p q w θ K a b y ↔
      LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
        IntegrableOn (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv y x‖ ^ 2)
          (sturmInterval a b) volume ∧
        IntegrableOn
          (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖y x‖ ^ 2)
          (sturmInterval a b) volume ∧
        MemWeightedL2On w a b y := Iff.rfl

theorem HasFiniteSimsEnergyOn.memWeightedL2On {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} (hy : HasFiniteSimsEnergyOn p q w θ K a b y) :
    MemWeightedL2On w a b y := hy.2.2.2

theorem HasFiniteSimsEnergyOn.continuousOn {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} (hy : HasFiniteSimsEnergyOn p q w θ K a b y) :
    ContinuousOn y (sturmInterval a b) :=
  continuousOn_of_locallyAbsolutelyContinuousOn_sturmInterval hy.1

theorem hasFiniteSimsEnergyOn_zero (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K : ℂ)
    (a : ℝ) (b : WithTop ℝ) : HasFiniteSimsEnergyOn p q w θ K a b 0 := by
  refine ⟨(LipschitzWith.const (0 : ℂ)).locallyAbsolutelyContinuousOn (sturmInterval a b),
    ?_, ?_, memWeightedL2On_zero w a b⟩ <;> simp

theorem HasFiniteSimsEnergyOn.smul {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} (c : ℂ) (hy : HasFiniteSimsEnergyOn p q w θ K a b y) :
    HasFiniteSimsEnergyOn p q w θ K a b (c • y) := by
  have hlip : LipschitzWith ‖c‖₊ (fun z : ℂ ↦ c * z) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by simp [dist_eq_norm, ← mul_sub]
  have hac : LocallyAbsolutelyContinuousOn (c • y) (sturmInterval a b) :=
    locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab hsub ↦
      hlip.comp_absolutelyContinuousOnInterval
        ((locallyAbsolutelyContinuousOn_iff.mp hy.1) hab hsub)
  have hderiv_ae :
      (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv (c • y) x‖ ^ 2)
        =ᵐ[volume.restrict (sturmInterval a b)]
      (fun x ↦ ‖c‖ ^ 2 * ((Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv y x‖ ^ 2)) := by
    filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn_sturmInterval hy.1]
      with x hdx
    have hd : deriv (c • y) x = c * deriv y x := (hdx.hasDerivAt.const_mul c).deriv
    rw [hd, norm_mul, mul_pow]; ring
  refine ⟨hac, (hy.2.1.const_mul (‖c‖ ^ 2)).congr hderiv_ae.symm, ?_, hy.2.2.2.smul c⟩
  rw [show (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re *
      ‖(c • y) x‖ ^ 2) = fun x ↦ ‖c‖ ^ 2 * ((Complex.exp ((θ : ℂ) * Complex.I) *
      (q x - (w x : ℂ) * K)).re * ‖y x‖ ^ 2) from by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring]
  exact hy.2.2.1.const_mul (‖c‖ ^ 2)

theorem HasFiniteSimsEnergyOn.neg {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} (hy : HasFiniteSimsEnergyOn p q w θ K a b y) :
    HasFiniteSimsEnergyOn p q w θ K a b (-y) := by
  simpa only [neg_one_smul] using hy.smul (-1 : ℂ)

theorem HasFiniteSimsEnergyOn.add {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y z : ℝ → ℂ} (hy : HasFiniteSimsEnergyOn p q w θ K a b y)
    (hz : HasFiniteSimsEnergyOn p q w θ K a b z) :
    HasFiniteSimsEnergyOn p q w θ K a b (y + z) := by
  have hac : LocallyAbsolutelyContinuousOn (y + z) (sturmInterval a b) :=
    locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab hsub ↦
      ((locallyAbsolutelyContinuousOn_iff.mp hy.1) hab hsub).add
        ((locallyAbsolutelyContinuousOn_iff.mp hz.1) hab hsub)
  have hmeas := measurableSet_sturmInterval a b
  have hy_meas : AEStronglyMeasurable y (volume.restrict (sturmInterval a b)) :=
    hy.continuousOn.aestronglyMeasurable hmeas
  have hz_meas : AEStronglyMeasurable z (volume.restrict (sturmInterval a b)) :=
    hz.continuousOn.aestronglyMeasurable hmeas
  have hderiv_ae :
      (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv (y + z) x‖ ^ 2)
        =ᵐ[volume.restrict (sturmInterval a b)]
      (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv y x + deriv z x‖ ^ 2) := by
    filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn_sturmInterval hy.1,
      ae_differentiableAt_of_locallyAbsolutelyContinuousOn_sturmInterval hz.1] with x hdy hdz
    rw [(hdy.hasDerivAt.add hdz.hasDerivAt).deriv]
  refine ⟨hac, (integrableOn_mul_norm_sq_add (measurable_deriv (f := y)).aestronglyMeasurable
      (measurable_deriv (f := z)).aestronglyMeasurable hy.2.1 hz.2.1).congr_fun_ae
      hderiv_ae.symm, ?_, hy.2.2.2.add hy_meas hz_meas hz.2.2.2⟩
  simpa only [Pi.add_apply] using integrableOn_mul_norm_sq_add hy_meas hz_meas hy.2.2.1 hz.2.2.1

theorem HasFiniteSimsEnergyOn.sub {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y z : ℝ → ℂ} (hy : HasFiniteSimsEnergyOn p q w θ K a b y)
    (hz : HasFiniteSimsEnergyOn p q w θ K a b z) :
    HasFiniteSimsEnergyOn p q w θ K a b (y - z) := by
  simpa only [sub_eq_add_neg] using hy.add hz.neg

/-- The 3-term **Sims energy** on `[a, c]` at `(θ, K, λ)`. -/
noncomputable def simsEnergyOn (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a c : ℝ) (y : ℝ → ℂ) : ℝ :=
  (∫ t in a..c, (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv y t‖ ^ 2) +
    (∫ t in a..c,
      (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re * ‖y t‖ ^ 2) +
    -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re * ∫ t in a..c, ‖y t‖ ^ 2 * w t

theorem simsEnergyOn_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ) (a c : ℝ) (y : ℝ → ℂ) :
    simsEnergyOn p q w θ K lam a c y =
      (∫ t in a..c, (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv y t‖ ^ 2) +
        (∫ t in a..c,
          (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re * ‖y t‖ ^ 2) +
        -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re * ∫ t in a..c, ‖y t‖ ^ 2 * w t := by
  rfl

@[simp] theorem simsEnergyOn_self (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ) (a : ℝ)
    (y : ℝ → ℂ) : simsEnergyOn p q w θ K lam a a y = 0 := by simp [simsEnergyOn_def]

@[simp] theorem simsEnergyOn_zero (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ) (a c : ℝ) :
    simsEnergyOn p q w θ K lam a c 0 = 0 := by simp [simsEnergyOn_def]

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E}
    {a c : ℝ} (hf : IntervalIntegrable f volume a c) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a c :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_sl_energy_terms {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} (K : ℂ)
    {a c : ℝ} {b : WithTop ℝ} {y y₁ : ℝ → ℂ} (hy : IsComplexSLPairOn p q w lam a b y y₁)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) (hc : c ∈ sturmInterval a b) :
    IntervalIntegrable (fun t ↦ p t * ((‖deriv y t‖ : ℝ) ^ 2 : ℂ)) volume a c ∧
      IntervalIntegrable (fun t ↦ (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) volume a c ∧
      IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2 * w t) volume a c := by
  have hac := (mem_sturmInterval.mp hc).1; have hsub := Icc_subset_sturmInterval hc
  have hsub_uIoc : uIoc a c ⊆ sturmInterval a b := by
    rw [uIoc_of_le hac]; exact Ioc_subset_Icc_self.trans hsub
  have hy_qd := isComplexSLPairOn_iff.mp hy
  have hy_ac : AbsolutelyContinuousOnInterval y a c :=
    (locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mp
      hy_qd.locallyAbsolutelyContinuousOn_fst) c hc
  have hy₁_ac : AbsolutelyContinuousOnInterval y₁ a c :=
    (locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mp
      hy_qd.locallyAbsolutelyContinuousOn_snd) c hc
  have hp_int_c : IntervalIntegrable (fun t ↦ p t * ((‖deriv y t‖ : ℝ) ^ 2 : ℂ)) volume a c := by
    refine ((intervalIntegrable_clm_comp Complex.conjCLE.toContinuousLinearMap
      hy_ac.intervalIntegrable_deriv_of_finiteDimensional).continuousOn_mul
      (uIcc_of_le hac ▸ hy_qd.continuousOn_snd.mono hsub)).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hp₀,
      (ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy_qd.ae_deriv_fst]
      with t hpt hdt hmem
    have hy₁_eq : y₁ t = p t * deriv y t := by
      rw [hdt (hsub_uIoc hmem), mul_div_cancel₀ _ (hpt (hsub_uIoc hmem))]
    change y₁ t * starRingEnd ℂ (deriv y t) = _
    rw [hy₁_eq, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hw_c : IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2 * w t) volume a c := by
    have hw_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr
      ((locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) c hc)
    simpa only [mul_comm] using hw_int.continuousOn_mul
      (uIcc_of_le hac ▸ (hy_qd.continuousOn_fst.mono hsub).norm.pow 2)
  have hqK_int_c :
      IntervalIntegrable (fun t ↦ (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) volume a c := by
    have hlam_int : IntervalIntegrable
        (fun t ↦ (q t - (w t : ℂ) * lam) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) volume a c := by
      refine (hy₁_ac.intervalIntegrable_deriv_of_finiteDimensional.mul_continuousOn
        (uIcc_of_le hac ▸ Complex.conjCLE.continuous.comp_continuousOn
          (hy_qd.continuousOn_fst.mono hsub))).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy_qd.ae_deriv_snd]
        with t hdt hmem
      have hd : deriv y₁ t = (q t - (w t : ℂ) * lam) * y t := by
        simpa only [Pi.zero_apply, add_zero] using hdt (hsub_uIoc hmem)
      change deriv y₁ t * starRingEnd ℂ (y t) = _
      rw [hd, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hshift := (intervalIntegrable_clm_comp Complex.ofRealCLM hw_c).const_mul (lam - K)
    simp only [Complex.ofRealCLM_apply] at hshift
    rw [show (fun t ↦ (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) = fun t ↦
        (q t - (w t : ℂ) * lam) * ((‖y t‖ : ℝ) ^ 2 : ℂ) +
          (lam - K) * ((‖y t‖ ^ 2 * w t : ℝ) : ℂ) from by ext t; push_cast; ring]
    exact hlam_int.add hshift
  exact ⟨hp_int_c, hqK_int_c, hw_c⟩

/-- **Sims dissipation identity** along `ODE.IsComplexSLPairOn p q w lam a b y y₁` with `p ≠ 0`
a.e. and `w ∈ L¹_loc([a, b))`. -/
theorem simsEnergyOn_eq_re_sub_mul_conj {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K lam : ℂ}
    {a c : ℝ} {b : WithTop ℝ} {y y₁ : ℝ → ℂ} (hy : IsComplexSLPairOn p q w lam a b y y₁)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) (hc : c ∈ sturmInterval a b) :
    (Complex.exp ((θ : ℂ) * Complex.I) *
        (y₁ c * starRingEnd ℂ (y c) - y₁ a * starRingEnd ℂ (y a))).re =
      simsEnergyOn p q w θ K lam a c y := by
  obtain ⟨hp_int, hqK_int, hw_c⟩ := intervalIntegrable_sl_energy_terms K hy hp₀ hw_loc hc
  have hgreen := sub_mul_conj_self_eq_integral_deriv_of_isComplexQuasiDerivPairOn
    (isComplexSLPairOn_iff.mp hy) hp₀ hc
  have hsplit : (∫ t in a..c, (q t - (w t : ℂ) * lam) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) =
      (∫ t in a..c, (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) -
        (lam - K) * ∫ t in a..c, ((‖y t‖ ^ 2 * w t : ℝ) : ℂ) := by
    have hshift := (intervalIntegrable_clm_comp Complex.ofRealCLM hw_c).const_mul (lam - K)
    simp only [Complex.ofRealCLM_apply] at hshift
    rw [show (fun t ↦ (q t - (w t : ℂ) * lam) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) = fun t ↦
        (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ) -
          (lam - K) * ((‖y t‖ ^ 2 * w t : ℝ) : ℂ) from by ext t; push_cast; ring,
      intervalIntegral.integral_sub hqK_int hshift, intervalIntegral.integral_const_mul]
  have hL_green :
      (Complex.exp ((θ : ℂ) * Complex.I) *
          (y₁ c * starRingEnd ℂ (y c) - y₁ a * starRingEnd ℂ (y a))).re =
        (∫ t in a..c, rotReCLM θ (p t * ((‖deriv y t‖ : ℝ) ^ 2 : ℂ))) +
          (∫ t in a..c, rotReCLM θ ((q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ))) -
          rotReCLM θ ((lam - K) * ∫ t in a..c, ((‖y t‖ ^ 2 * w t : ℝ) : ℂ)) := by
    change rotReCLM θ (y₁ c * starRingEnd ℂ (y c) - y₁ a * starRingEnd ℂ (y a)) = _
    rw [hgreen, hsplit, map_add, map_sub, (rotReCLM θ).intervalIntegral_comp_comm hp_int,
      (rotReCLM θ).intervalIntegral_comp_comm hqK_int]; ring
  have hL_lam : rotReCLM θ ((lam - K) * ∫ t in a..c, ((‖y t‖ ^ 2 * w t : ℝ) : ℂ)) =
      (Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re * ∫ t in a..c, ‖y t‖ ^ 2 * w t := by
    change (Complex.exp ((θ : ℂ) * Complex.I) * ((lam - K) *
      ∫ t in a..c, Complex.ofRealCLM (‖y t‖ ^ 2 * w t))).re = _
    rw [Complex.ofRealCLM.intervalIntegral_comp_comm hw_c, Complex.ofRealCLM_apply, ← mul_assoc,
      mul_comm (Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)) _, Complex.re_ofReal_mul, mul_comm]
  simp only [rotReCLM_mul_sq] at hL_green; rw [hL_green, hL_lam, simsEnergyOn_def]; ring

private lemma intervalIntegral_add_split {f : ℝ → ℝ} {a c₁ c₂ : ℝ} (hac₁ : a ≤ c₁) (hc : c₁ ≤ c₂)
    (hf : IntegrableOn f (Icc a c₂) volume) :
    (∫ t in a..c₂, f t) = (∫ t in a..c₁, f t) + ∫ t in c₁..c₂, f t :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac₁).mpr
      (hf.mono_set (Icc_subset_Icc_right hc)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
      (hf.mono_set (Icc_subset_Icc_left hac₁)))).symm

/-- Monotonicity in `c` of `ODE.simsEnergyOn` when `(θ, K) ∈ S`, `λ ∈ Λ_{θ, K}`, `0 < w` a.e.,
and all three energy integrands are integrable on `[a, c₂]`. -/
theorem simsEnergyOn_mono {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {θ : ℝ} {K lam : ℂ}
    {a c₁ c₂ : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ}
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    (hc₁ : c₁ ∈ sturmInterval a b) (hc₂ : c₂ ∈ sturmInterval a b) (hc : c₁ ≤ c₂)
    (hp_int : IntegrableOn
      (fun t ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv y t‖ ^ 2) (Icc a c₂) volume)
    (hq_int : IntegrableOn
      (fun t ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re * ‖y t‖ ^ 2)
      (Icc a c₂) volume)
    (hw_int : IntegrableOn (fun t ↦ ‖y t‖ ^ 2 * w t) (Icc a c₂) volume) :
    simsEnergyOn p q w θ K lam a c₁ y ≤ simsEnergyOn p q w θ K lam a c₂ y := by
  have hac₁ := (mem_sturmInterval.mp hc₁).1
  have hS' : IsAdmissibleSeparatingPair p q w (E ∩ {x : ℝ | 0 < w x}) θ K := fun z hz ↦
    hS z (numericalRangeCone_mono inter_subset_left hz)
  have h_all := (isAdmissibleSeparatingPair_iff_forall_mem
    (E := E ∩ {x : ℝ | 0 < w x}) fun _ hx ↦ hx.2).mp hS'
  have hS_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re ∧
        0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re := by
    filter_upwards [hE_ae, hw_pos] with x hxE hwx using h_all x ⟨hxE, hwx⟩
  have hsub : Icc c₁ c₂ ⊆ sturmInterval a b := fun _ hx ↦ mem_sturmInterval.mpr
    ⟨hac₁.trans hx.1, (WithTop.coe_le_coe.mpr hx.2).trans_lt (mem_sturmInterval.mp hc₂).2⟩
  have hae_sub : ∀ {P : ℝ → Prop}, (∀ᵐ x ∂volume.restrict (sturmInterval a b), P x) →
      ∀ᵐ x ∂volume.restrict (Icc c₁ c₂), P x := fun h ↦
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  have hp_nonneg := intervalIntegral.integral_nonneg_of_ae_restrict hc
    ((hae_sub hS_ae).mono fun t ht ↦ mul_nonneg ht.1 (sq_nonneg (‖deriv y t‖)))
  have hq_nonneg := intervalIntegral.integral_nonneg_of_ae_restrict hc
    ((hae_sub hS_ae).mono fun t ht ↦ mul_nonneg ht.2 (sq_nonneg (‖y t‖)))
  have hw_nonneg := intervalIntegral.integral_nonneg_of_ae_restrict hc
    ((hae_sub hw_pos).mono fun t ht ↦ mul_nonneg (sq_nonneg (‖y t‖)) ht.le)
  have hη : 0 < -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re :=
    neg_pos.mpr (mem_separatingHalfPlane.mp hlam)
  rw [simsEnergyOn_def, simsEnergyOn_def, intervalIntegral_add_split hac₁ hc hp_int,
    intervalIntegral_add_split hac₁ hc hq_int, intervalIntegral_add_split hac₁ hc hw_int]
  nlinarith

/-- Monotonicity of `ODE.simsEnergyOn` along any complex Sturm–Liouville pair. -/
theorem simsEnergyOn_mono_of_isComplexSLPairOn {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K lam : ℂ} {a c₁ c₂ : ℝ} {b : WithTop ℝ} {y y₁ : ℝ → ℂ}
    (hy : IsComplexSLPairOn p q w lam a b y y₁)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    (hc₁ : c₁ ∈ sturmInterval a b) (hc₂ : c₂ ∈ sturmInterval a b) (hc : c₁ ≤ c₂) :
    simsEnergyOn p q w θ K lam a c₁ y ≤ simsEnergyOn p q w θ K lam a c₂ y := by
  have hac₂ := (mem_sturmInterval.mp hc₂).1
  obtain ⟨hp_int, hqK_int, hw_c⟩ := intervalIntegrable_sl_energy_terms K hy hp₀ hw_loc hc₂
  exact simsEnergyOn_mono hS hlam hE_ae hw_pos hc₁ hc₂ hc
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac₂).mp
      (by simpa only [rotReCLM_mul_sq] using intervalIntegrable_clm_comp (rotReCLM θ) hp_int))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac₂).mp
      (by simpa only [rotReCLM_mul_sq] using intervalIntegrable_clm_comp (rotReCLM θ) hqK_int))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac₂).mp hw_c)

end WeightedL2AndEnergy

/-! ### 4. Concrete witnesses on `[0, ∞)` with `p = 1`, `q = i`, `w = 1` -/

section Witnesses

theorem numericalRangeGen_const_I_Ici_zero :
    numericalRangeGen (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) (sturmInterval 0 ⊤) =
      {z : ℂ | 0 < z.re ∧ z.im = 1} := by
  ext z; simp only [mem_numericalRangeGen, sturmInterval_top, mem_Ici, Pi.one_apply,
    Complex.ofReal_one, div_one, mul_one, mem_ofPred_eq]
  exact ⟨fun ⟨_, _, r, hr, h⟩ ↦ h ▸ ⟨by simpa using hr, by simp⟩,
    fun ⟨hz_re, hz_im⟩ ↦ ⟨0, le_rfl, z.re, hz_re, Complex.ext (by simp) (by simp [hz_im])⟩⟩

theorem numericalRangeCone_const_I_Ici_zero :
    numericalRangeCone (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) (sturmInterval 0 ⊤) =
      {z : ℂ | 0 ≤ z.re ∧ z.im = 1} := by
  let C : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 1}
  have hC_conv : Convex ℝ C := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
    ⟨by simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
        exact add_nonneg (mul_nonneg ha hz₁.1) (mul_nonneg hb hz₂.1),
     by simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, hz₁.2, hz₂.2,
          mul_one]; exact hab⟩
  have hsub : numericalRangeCone (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ)
      (sturmInterval 0 ⊤) ⊆ C := by
    rw [numericalRangeCone_def, numericalRangeGen_const_I_Ici_zero]
    exact closure_minimal (convexHull_min (fun z ⟨hz_re, hz_im⟩ ↦ ⟨hz_re.le, hz_im⟩) hC_conv)
      ((isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_singleton.preimage Complex.continuous_im))
  refine Subset.antisymm hsub fun z ⟨hz_re, hz_im⟩ ↦ ?_
  rw [numericalRangeCone_def, Metric.mem_closure_iff]; intro ε hε
  refine ⟨z + ((ε / 2 : ℝ) : ℂ), subset_convexHull ℝ _ ?_, ?_⟩
  · rw [numericalRangeGen_const_I_Ici_zero]; exact ⟨by simp; linarith, by simp [hz_im]⟩
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith

theorem isAdmissibleSeparatingPair_const_I :
    IsAdmissibleSeparatingPair (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ)
      (sturmInterval 0 ⊤) 0 Complex.I := by
  rw [isAdmissibleSeparatingPair_iff, numericalRangeCone_const_I_Ici_zero]
  intro z ⟨hz_re, _⟩; simpa using hz_re

theorem mem_separatingHalfPlane_I_sub_one :
    Complex.I - 1 ∈ separatingHalfPlane 0 Complex.I ∧
      Complex.I - 1 ∉ numericalRangeCone (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ)
        (sturmInterval 0 ⊤) :=
  ⟨by simp [mem_separatingHalfPlane], by rw [numericalRangeCone_const_I_Ici_zero]; simp⟩

theorem notMem_separatingHalfPlane_neg_I : -Complex.I ∉ separatingHalfPlane 0 Complex.I := by
  simp [mem_separatingHalfPlane]

theorem not_isAdmissibleSeparatingPair_const_I_zero_one :
    ¬ IsAdmissibleSeparatingPair (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ)
      (sturmInterval 0 ⊤) 0 1 := by
  rw [isAdmissibleSeparatingPair_iff, numericalRangeCone_const_I_Ici_zero]
  intro h; have hI := h Complex.I ⟨le_rfl, Complex.I_im⟩; simp at hI; linarith

theorem hasFiniteSimsEnergyOn_exp_neg_const_I :
    IsComplexSLPairOn (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) (Complex.I - 1) 0 ⊤
      (fun x ↦ Complex.exp (-(x : ℂ))) (fun x ↦ -Complex.exp (-(x : ℂ))) ∧
    (∀ c : ℝ, 0 ≤ c →
      simsEnergyOn (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) 0 Complex.I (Complex.I - 1) 0 c
        (fun x ↦ Complex.exp (-(x : ℂ))) = 1 - Real.exp (-2 * c)) ∧
    HasFiniteSimsEnergyOn (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) 0 Complex.I 0 ⊤
      (fun x ↦ Complex.exp (-(x : ℂ))) := by
  have hsl : IsComplexSLPairOn (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) (Complex.I - 1) 0 ⊤
      (fun x ↦ Complex.exp (-(x : ℂ))) (fun x ↦ -Complex.exp (-(x : ℂ))) :=
    isComplexSLPairOn_iff.mpr ((isComplexQuasiDerivPairOn_exp_neg).congr_ae_coeffs
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp) EventuallyEq.rfl)
  have hexp_real : ∀ x : ℝ, Complex.exp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  refine ⟨hsl, fun c hc ↦ ?_, ?_⟩
  · rw [← simsEnergyOn_eq_re_sub_mul_conj hsl (Eventually.of_forall fun _ ↦ one_ne_zero)
      (locallyIntegrableOn_const 1) (mem_sturmInterval.mpr ⟨hc, WithTop.coe_lt_top c⟩),
      hexp_real c, Complex.conj_ofReal]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_zero, map_one,
      mul_one]
    rw [neg_mul, ← Complex.ofReal_mul, ← Real.exp_add, show -c + -c = -2 * c by ring,
      Complex.sub_re, Complex.neg_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]; ring
  · have hnorm_sq : ∀ x : ℝ, ‖Complex.exp (-(x : ℂ))‖ ^ 2 = Real.exp (-2 * x) := fun x ↦ by
      rw [hexp_real x, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]; congr 1; ring
    have hderiv_eq : ∀ x : ℝ, deriv (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) x =
        -Complex.exp (-(x : ℂ)) := fun x ↦ by
      simpa only [Function.comp_def, mul_neg_one] using
        (((Complex.hasDerivAt_exp (-(x : ℂ))).comp (x : ℂ)
          (hasDerivAt_neg (x : ℂ))).comp_ofReal).deriv
    have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x)) (sturmInterval 0 ⊤) volume := by
      rw [sturmInterval_top, integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
    refine ⟨(isComplexSLPairOn_iff.mp hsl).locallyAbsolutelyContinuousOn_fst, ?_, ?_, ?_⟩
    · simpa [hderiv_eq, hnorm_sq] using hint_exp
    · simp [hnorm_sq]
    · simpa [MemWeightedL2On, hnorm_sq] using hint_exp

theorem not_memWeightedL2On_one_Ici_zero : ¬ MemWeightedL2On (1 : ℝ → ℝ) 0 ⊤ 1 := by
  rw [memWeightedL2On_iff, sturmInterval_top]
  simp only [Pi.one_apply, norm_one, one_pow, mul_one]
  intro h; have hlt := (integrableOn_const_iff (C := (1 : ℝ))).mp h
  simp [Real.volume_Ici] at hlt

end Witnesses

end ODE

end
