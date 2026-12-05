/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Simplex Barycentric Rational Integrals and Warren's Adjoint Polynomial

This module establishes the Feynman–Warren barycentric rational integral identity over standard
and general Euclidean simplices, together with Warren's integral representation and
triangulation-independence theorem for the adjoint polynomial of a triangulated region in
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Unit corner simplex and standard simplex barycentric integral**:
  `Convex.unitCornerSimplex`, `Convex.unitCornerSimplex_def`, `Convex.mem_unitCornerSimplex_iff`,
  `Convex.zero_mem_unitCornerSimplex`, `Convex.convex_unitCornerSimplex`,
  `Convex.isClosed_unitCornerSimplex`, `Convex.isCompact_unitCornerSimplex`,
  `Convex.measurableSet_unitCornerSimplex`, `Convex.stdSimplexBarycentricIntegral_eq`,
  `Convex.stdSimplexBarycentricIntegral_zpow_eq`, `Convex.volume_real_unitCornerSimplex`.
- **General Euclidean simplex barycentric integral**:
  `Convex.volume_convexHull_eq_zero_of_card_le`,
  `Convex.volume_real_convexHull_eq_zero_of_card_le`,
  `Convex.setIntegral_convexHull_eq_zero_of_card_le`,
  `Convex.volume_real_convexHull_pos_of_affineIndependent`,
  `Convex.simplexBarycentricIntegral_eq`,
  `Convex.simplexBarycentricIntegral_closedInterior_eq`.
- **Warren's adjoint polynomial and triangulation-independence**:
  `Convex.polarLinearForm`, `Convex.polarLinearForm_def`, `Convex.eval_polarLinearForm`,
  `Convex.eval_polarLinearForm_eq_add_inner`, `Convex.isHomogeneous_polarLinearForm`,
  `Convex.warrenAdjointPoly`, `Convex.warrenAdjointPoly_def`,
  `Convex.warrenAdjointPoly_eq_sum_of_compl`, `Convex.eval_warrenAdjointPoly_eq_mul_integral`,
  `Convex.warrenAdjointPoly_eq_of_triangulation`, `Convex.isHomogeneous_warrenAdjointPoly`,
  `Convex.eval_origin_warrenAdjointPoly`, `Convex.warrenAdjointPoly_ne_zero`.
- **Planar unit-square diagonal triangulation witness**:
  `Convex.unitSquareSet`, `Convex.unitSquareVertices`, `Convex.unitSquareDiagComplex₁`,
  `Convex.unitSquareDiagComplex₂`, `Convex.warrenAdjointPoly_unitSquare_diag_eq_and_ne_zero`.
-/

public section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Convex

/-! ### 1. Unit corner simplex and standard simplex barycentric integral -/

/-- The closed unit corner `n`-simplex `{t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}`. -/
def unitCornerSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

theorem unitCornerSimplex_def (n : ℕ) :
    unitCornerSimplex n = {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
  rfl

theorem mem_unitCornerSimplex_iff {n : ℕ} {t : Fin n → ℝ} :
    t ∈ unitCornerSimplex n ↔ (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1 := by
  rfl

/-- The origin lies in the unit corner `n`-simplex for every `n`. -/
theorem zero_mem_unitCornerSimplex (n : ℕ) : (0 : Fin n → ℝ) ∈ unitCornerSimplex n := by
  simp [unitCornerSimplex]

/-- The unit corner `n`-simplex is convex over `ℝ`. -/
theorem convex_unitCornerSimplex (n : ℕ) : Convex ℝ (unitCornerSimplex n) := by
  rintro x ⟨hx₀, hxs⟩ y ⟨hy₀, hys⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx₀ i)) (mul_nonneg hb (hy₀ i)), ?_⟩
  calc ∑ i, (a * x i + b * y i) = a * ∑ i, x i + b * ∑ i, y i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hxs ha)
        (mul_le_mul_of_nonneg_left hys hb)
    _ = 1 := by linarith

/-- The unit corner `n`-simplex is closed in `Fin n → ℝ`. -/
theorem isClosed_unitCornerSimplex (n : ℕ) : IsClosed (unitCornerSimplex n) := by
  have h1 : IsClosed {t : Fin n → ℝ | ∀ i, 0 ≤ t i} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin n ↦
      isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : Fin n → ℝ | ∑ i, t i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

/-- The unit corner `n`-simplex is compact in `Fin n → ℝ`. -/
theorem isCompact_unitCornerSimplex (n : ℕ) : IsCompact (unitCornerSimplex n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox (isClosed_unitCornerSimplex n) fun t ⟨ht₀, hts⟩ i _ ↦ ?_
  exact ⟨ht₀ i, (Finset.single_le_sum (fun j _ ↦ ht₀ j) (Finset.mem_univ i)).trans hts⟩

/-- The unit corner `n`-simplex is Borel measurable. -/
theorem measurableSet_unitCornerSimplex (n : ℕ) : MeasurableSet (unitCornerSimplex n) :=
  (isClosed_unitCornerSimplex n).measurableSet

private lemma barycentric_affine_eq {n : ℕ} (b₀ : ℝ) (b : Fin n → ℝ) (t : Fin n → ℝ) :
    b₀ + ∑ i, (b i - b₀) * t i = b₀ * (1 - ∑ i, t i) + ∑ i, b i * t i := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma exists_pos_lower_bound {n : ℕ} {b₀ : ℝ} {b : Fin n → ℝ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) : ∃ m : ℝ, 0 < m ∧ m ≤ b₀ ∧ ∀ i, m ≤ b i := by
  classical
  let S : Finset ℝ := insert b₀ (Finset.univ.image b)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, Finset.min'_le S b₀ (Finset.mem_insert_self _ _), fun i ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hb₀
    · rcases Finset.mem_image.mp hx' with ⟨i, -, rfl⟩; exact hb i
  · exact Finset.min'_le S (b i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ i)))

private lemma barycentric_ge_of_mem_unitCornerSimplex {n : ℕ} {b₀ m : ℝ} {b : Fin n → ℝ}
    {t : Fin n → ℝ} (ht : t ∈ unitCornerSimplex n) (hm₀ : m ≤ b₀) (hmb : ∀ i, m ≤ b i) :
    m ≤ b₀ + ∑ i, (b i - b₀) * t i := by
  rw [barycentric_affine_eq]
  have h1 : 0 ≤ 1 - ∑ i, t i := sub_nonneg.mpr ht.2
  calc m = m * (1 - ∑ i, t i) + ∑ i, m * t i := by rw [← Finset.mul_sum]; ring
    _ ≤ b₀ * (1 - ∑ i, t i) + ∑ i, b i * t i := add_le_add (mul_le_mul_of_nonneg_right hm₀ h1)
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmb i) (ht.1 i))

private lemma integrableOn_barycentric_inv_pow {n k : ℕ} {b₀ : ℝ} {b : Fin n → ℝ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    IntegrableOn (fun t : Fin n → ℝ ↦ ((b₀ + ∑ i, (b i - b₀) * t i) ^ k)⁻¹)
      (unitCornerSimplex n) volume := by
  obtain ⟨m, hm_pos, hm₀, hmb⟩ := exists_pos_lower_bound hb₀ hb
  have hcont : Continuous fun t : Fin n → ℝ ↦ (b₀ + ∑ i, (b i - b₀) * t i) ^ k := by fun_prop
  refine (ContinuousOn.inv₀ hcont.continuousOn fun t ht ↦ pow_ne_zero k ?_).integrableOn_compact
    (isCompact_unitCornerSimplex n)
  linarith [barycentric_ge_of_mem_unitCornerSimplex ht hm₀ hmb]

private lemma slice_intervalIntegral_inv_pow (n : ℕ) {A c L : ℝ} (hc : c ≠ 0) (hL : 0 ≤ L)
    (hpos : ∀ s ∈ Icc 0 L, 0 < A + c * s) :
    ∫ s in Icc 0 L, ((A + c * s) ^ (n + 2))⁻¹ =
      (((n + 1 : ℝ) * c)⁻¹) * (((A ^ (n + 1))⁻¹) - (((A + c * L) ^ (n + 1))⁻¹)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  let F : ℝ → ℝ := fun s ↦ -((((n + 1 : ℝ) * c)⁻¹) * ((A + c * s) ^ (n + 1))⁻¹)
  have hderiv : ∀ s ∈ uIcc 0 L, HasDerivAt F (((A + c * s) ^ (n + 2))⁻¹) s := by
    intro s hs; rw [uIcc_of_le hL] at hs
    have hAs : A + c * s ≠ 0 := (hpos s hs).ne'
    have hpow : HasDerivAt (fun x ↦ (A + c * x) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (A + c * s) ^ n * c) s := by
      simpa [Nat.add_sub_cancel] using (((hasDerivAt_id s).const_mul c).const_add A).fun_pow (n + 1)
    refine ((hpow.fun_inv (pow_ne_zero (n + 1) hAs)).const_mul
      (((n + 1 : ℝ) * c)⁻¹)).neg.congr_deriv ?_
    push_cast; have hn1 : (n + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero n
    field_simp [hAs, hc, hn1]; ring
  have hint : IntervalIntegrable (fun s ↦ ((A + c * s) ^ (n + 2))⁻¹) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hL]
    exact ContinuousOn.inv₀ (((continuous_const.add (continuous_const.mul continuous_id)).pow
      (n + 2)).continuousOn) fun s hs ↦ pow_ne_zero (n + 2) (hpos s hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, add_zero]; ring

private lemma setIntegral_succ_slice {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : IntegrableOn g (unitCornerSimplex (n + 1)) volume) :
    ∫ t in unitCornerSimplex (n + 1), g t =
      ∫ u in unitCornerSimplex n,
        ∫ s in Icc (0 : ℝ) (1 - ∑ i, u i), g (Fin.cons s u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    rintro ⟨s, u⟩; ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
  let S : Set (ℝ × (Fin n → ℝ)) := e '' unitCornerSimplex (n + 1)
  have hS_meas : MeasurableSet S :=
    e.measurableEmbedding.measurableSet_image.mpr (measurableSet_unitCornerSimplex (n + 1))
  have hS_mem : ∀ s u, (s, u) ∈ S ↔ u ∈ unitCornerSimplex n ∧ s ∈ Icc (0 : ℝ) (1 - ∑ i, u i) := by
    intro s u; constructor
    · rintro ⟨t, ⟨ht₀, htsum⟩, htu⟩
      have hts : t 0 = s := by simpa [e] using congrArg Prod.fst htu
      have htu' : ∀ i : Fin n, t i.succ = u i := fun i ↦ by
        simpa [e, Fin.tail] using congrFun (congrArg Prod.snd htu) i
      rw [Fin.sum_univ_succ] at htsum; simp_rw [hts, htu'] at htsum
      exact ⟨⟨fun i ↦ htu' i ▸ ht₀ i.succ, by linarith [ht₀ 0]⟩, hts ▸ ht₀ 0, by linarith⟩
    · rintro ⟨⟨hu₀, hus⟩, hs₀, hs₁⟩
      refine ⟨Fin.cons s u, ⟨fun j ↦ Fin.cases hs₀ hu₀ j, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_succ]; simp; linarith
      · ext <;> simp [e]
  have h1 : ∫ t in unitCornerSimplex (n + 1), g t =
      ∫ p in S, g (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
    have hmp_eq := hmp.setIntegral_image_emb e.measurableEmbedding (fun p ↦ g (e.symm p))
      (unitCornerSimplex (n + 1))
    simp only [MeasurableEquiv.symm_apply_apply] at hmp_eq
    rw [← hmp_eq]; exact setIntegral_congr_fun hS_meas fun p _ ↦ by rw [he_symm]
  have hgS : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons p.1 p.2)) S
      (volume.prod volume) := by
    have hcomp : (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons p.1 p.2)) = fun p ↦ g (e.symm p) :=
      funext fun p ↦ by rw [he_symm]
    have hiff := (hmp.restrict_preimage_emb e.measurableEmbedding S).integrable_comp_emb
      e.measurableEmbedding (g := fun p ↦ g (e.symm p))
    have hcomp2 : ((fun p ↦ g (e.symm p)) ∘ ⇑e) = g := funext fun x ↦ by simp
    rw [hcomp2, e.preimage_image] at hiff
    rw [hcomp]; exact hiff.mp hg
  rw [h1, ← integral_indicator hS_meas,
    integral_prod_symm _ ((integrable_indicator_iff hS_meas).mpr hgS)]
  have houter : (fun u : Fin n → ℝ ↦
      ∫ s : ℝ, S.indicator (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons p.1 p.2)) (s, u)) =
      (unitCornerSimplex n).indicator (fun u : Fin n → ℝ ↦
        ∫ s in Icc (0 : ℝ) (1 - ∑ i, u i), g (Fin.cons s u)) := by
    funext u; by_cases hu : u ∈ unitCornerSimplex n
    · rw [Set.indicator_of_mem hu, ← integral_indicator measurableSet_Icc]
      congr 1; funext s; by_cases hs : s ∈ Icc (0 : ℝ) (1 - ∑ i, u i)
      · have hmem : (s, u) ∈ S := (hS_mem s u).mpr ⟨hu, hs⟩
        simp [hmem, hs]
      · have hmem : (s, u) ∉ S := fun h ↦ hs ((hS_mem s u).mp h).2
        simp [hmem, hs]
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun s : ℝ ↦
          S.indicator (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons p.1 p.2)) (s, u)) = 0 := by
        funext s
        have hmem : (s, u) ∉ S := fun h ↦ hu ((hS_mem s u).mp h).1
        simp [hmem]
      simp [hzero]
  rw [houter, integral_indicator (measurableSet_unitCornerSimplex n)]

/-- **Feynman–Warren Standard Simplex Barycentric Integral**: for `n : ℕ` and positive vertex
weights `0 < b₀` and `∀ i, 0 < b i`, integrating `((b₀ + ∑ i, (b i - b₀) * t i) ^ (n + 1))⁻¹` over
the unit corner `n`-simplex yields `((n.factorial : ℝ) * b₀ * ∏ i, b i)⁻¹`. -/
theorem stdSimplexBarycentricIntegral_eq {n : ℕ} {b₀ : ℝ} {b : Fin n → ℝ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    ∫ t in unitCornerSimplex n, ((b₀ + ∑ i, (b i - b₀) * t i) ^ (n + 1))⁻¹ =
      ((n.factorial : ℝ) * b₀ * ∏ i, b i)⁻¹ := by
  induction n generalizing b₀ with
  | zero =>
    have huniv : unitCornerSimplex 0 = Set.univ := by ext t; simp [unitCornerSimplex]
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 :=
      Measure.pi_univ (μ := fun _ : Fin 0 ↦ (volume : Measure ℝ)) |>.trans (by simp)
    rw [huniv]; simp [Measure.real_def, hvol]
  | succ n ih =>
    let b' : Fin n → ℝ := fun i ↦ b i.succ
    have hb' : ∀ i, 0 < b' i := fun i ↦ hb i.succ
    have hne_case : ∀ {c₀ : ℝ}, 0 < c₀ → c₀ ≠ b₀ →
        ∫ t in unitCornerSimplex (n + 1),
          ((b₀ + ∑ j, ((Fin.cons c₀ b' : Fin (n + 1) → ℝ) j - b₀) * t j) ^ (n + 2))⁻¹ =
          (((n + 1).factorial : ℝ) * b₀ * (c₀ * ∏ i, b' i))⁻¹ := by
      intro c₀ hc₀ hc_ne
      let cb : Fin (n + 1) → ℝ := Fin.cons c₀ b'
      have hcb : ∀ j, 0 < cb j := fun j ↦ Fin.cases hc₀ hb' j
      rw [setIntegral_succ_slice (integrableOn_barycentric_inv_pow hb₀ hcb)]
      let fA : (Fin n → ℝ) → ℝ := fun u ↦ ((b₀ + ∑ i, (b' i - b₀) * u i) ^ (n + 1))⁻¹
      let fB : (Fin n → ℝ) → ℝ := fun u ↦ ((c₀ + ∑ i, (b' i - c₀) * u i) ^ (n + 1))⁻¹
      have hcongr : EqOn (fun u : Fin n → ℝ ↦
          ∫ s in Icc (0 : ℝ) (1 - ∑ i, u i),
            ((b₀ + ∑ j, (cb j - b₀) * (Fin.cons s u : Fin (n + 1) → ℝ) j) ^ (n + 2))⁻¹)
          (fun u ↦ (((n + 1 : ℝ) * (c₀ - b₀))⁻¹) * (fA u - fB u)) (unitCornerSimplex n) := by
        intro u hu
        have hrew : ∀ s : ℝ, b₀ + ∑ j, (cb j - b₀) * (Fin.cons s u : Fin (n + 1) → ℝ) j =
            (b₀ + ∑ i, (b' i - b₀) * u i) + (c₀ - b₀) * s := fun s ↦ by
          rw [Fin.sum_univ_succ]; simp [cb, b']; ring
        simp_rw [hrew]
        have hpos_slice : ∀ s ∈ Icc (0 : ℝ) (1 - ∑ i, u i),
            0 < (b₀ + ∑ i, (b' i - b₀) * u i) + (c₀ - b₀) * s := fun s hs ↦ by
          have hmem : (Fin.cons s u : Fin (n + 1) → ℝ) ∈ unitCornerSimplex (n + 1) :=
            ⟨fun j ↦ Fin.cases hs.1 hu.1 j, by rw [Fin.sum_univ_succ]; simp; linarith [hs.2]⟩
          obtain ⟨m, hm_pos, hm₀, hmb⟩ := exists_pos_lower_bound hb₀ hcb
          linarith [barycentric_ge_of_mem_unitCornerSimplex hmem hm₀ hmb, hrew s]
        rw [slice_intervalIntegral_inv_pow n (sub_ne_zero.mpr hc_ne) (sub_nonneg.mpr hu.2)
          hpos_slice]
        have hB_eq : (b₀ + ∑ i, (b' i - b₀) * u i) + (c₀ - b₀) * (1 - ∑ i, u i) =
            c₀ + ∑ i, (b' i - c₀) * u i := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        simp [fA, fB, hB_eq]
      rw [setIntegral_congr_fun (measurableSet_unitCornerSimplex n) hcongr, integral_const_mul,
        integral_sub (integrableOn_barycentric_inv_pow hb₀ hb')
          (integrableOn_barycentric_inv_pow hc₀ hb'), ih hb₀ hb', ih hc₀ hb']
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero n
      have hsub : c₀ - b₀ ≠ 0 := sub_ne_zero.mpr hc_ne
      have hprod : (∏ i, b' i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hb' i).ne'
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hfac, hn1, hsub, hb₀.ne', hc₀.ne', hprod]
    by_cases h0 : b 0 ≠ b₀
    · have hcons : (Fin.cons (b 0) b' : Fin (n + 1) → ℝ) = b := by
        ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
      simpa [hcons, Fin.prod_univ_succ, b'] using hne_case (hb 0) h0
    · push Not at h0
      obtain ⟨m, hm_pos, hm₀, hmb⟩ := exists_pos_lower_bound hb₀ hb
      let cseq : ℕ → ℝ := fun k ↦ b₀ + ((k : ℝ) + 1)⁻¹
      let cbseq : ℕ → Fin (n + 1) → ℝ := fun k ↦ Fin.cons (cseq k) b'
      let F : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k t ↦
        ((b₀ + ∑ j, (cbseq k j - b₀) * t j) ^ (n + 2))⁻¹
      let f : (Fin (n + 1) → ℝ) → ℝ := fun t ↦
        ((b₀ + ∑ j, (b j - b₀) * t j) ^ (n + 2))⁻¹
      have hcseq_pos : ∀ k, 0 < cseq k := fun k ↦ by dsimp [cseq]; positivity
      have hcseq_ne : ∀ k, cseq k ≠ b₀ := fun k ↦ by
        have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        dsimp [cseq]; linarith
      have hcseq_tendsto : Tendsto cseq atTop (𝓝 b₀) := by
        rw [show (𝓝 b₀) = 𝓝 (b₀ + 0) by simp]
        exact tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hF_meas : ∀ k, AEStronglyMeasurable (F k)
          (volume.restrict (unitCornerSimplex (n + 1))) := fun k ↦
        (integrableOn_barycentric_inv_pow hb₀ (fun j ↦ Fin.cases (hcseq_pos k) hb' j)).1
      have hbound_int : Integrable (fun _ : Fin (n + 1) → ℝ ↦ ((m ^ (n + 2))⁻¹ : ℝ))
          (volume.restrict (unitCornerSimplex (n + 1))) :=
        integrableOn_const (isCompact_unitCornerSimplex (n + 1)).measure_lt_top.ne
      have hF_bound : ∀ k, ∀ᵐ t ∂volume.restrict (unitCornerSimplex (n + 1)),
          ‖F k t‖ ≤ (m ^ (n + 2))⁻¹ := by
        intro k; rw [ae_restrict_iff' (measurableSet_unitCornerSimplex (n + 1))]
        refine Eventually.of_forall fun t ht ↦ ?_
        have hmb_k : ∀ j, m ≤ cbseq k j := fun j ↦ Fin.cases (by
          have : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
          simp only [cbseq, cseq, Fin.cons_zero]; linarith) (fun i ↦ hmb i.succ) j
        have hden := barycentric_ge_of_mem_unitCornerSimplex ht hm₀ hmb_k
        have hpos_den : 0 < b₀ + ∑ j, (cbseq k j - b₀) * t j := lt_of_lt_of_le hm_pos hden
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
        exact inv_anti₀ (pow_pos hm_pos (n + 2)) (pow_le_pow_left₀ hm_pos.le hden (n + 2))
      have hF_lim : ∀ᵐ t ∂volume.restrict (unitCornerSimplex (n + 1)),
          Tendsto (fun k ↦ F k t) atTop (𝓝 (f t)) := by
        rw [ae_restrict_iff' (measurableSet_unitCornerSimplex (n + 1))]
        refine Eventually.of_forall fun t ht ↦ ?_
        have hrew_k : ∀ k, b₀ + ∑ j, (cbseq k j - b₀) * t j =
            (cseq k - b₀) * t 0 + (b₀ + ∑ i, (b' i - b₀) * t i.succ) := fun k ↦ by
          rw [Fin.sum_univ_succ]; simp [cbseq, b']; ring
        have hrew_b : b₀ + ∑ j, (b j - b₀) * t j =
            (b₀ - b₀) * t 0 + (b₀ + ∑ i, (b' i - b₀) * t i.succ) := by
          rw [Fin.sum_univ_succ, h0]; simp [b']
        have hinner : Tendsto (fun k ↦ b₀ + ∑ j, (cbseq k j - b₀) * t j)
            atTop (𝓝 (b₀ + ∑ j, (b j - b₀) * t j)) := by
          simp_rw [hrew_k, hrew_b]
          exact ((hcseq_tendsto.sub tendsto_const_nhds).mul tendsto_const_nhds).add
            tendsto_const_nhds
        exact (hinner.pow (n + 2)).inv₀ (pow_ne_zero (n + 2) (lt_of_lt_of_le hm_pos
          (barycentric_ge_of_mem_unitCornerSimplex ht hm₀ hmb)).ne')
      have hint_lim := tendsto_integral_of_dominated_convergence _ hF_meas hbound_int
        hF_bound hF_lim
      have hrhs_eq : ∀ k, ∫ t in unitCornerSimplex (n + 1), F k t =
          (((n + 1).factorial : ℝ) * b₀ * (cseq k * ∏ i, b' i))⁻¹ :=
        fun k ↦ hne_case (hcseq_pos k) (hcseq_ne k)
      simp_rw [hrhs_eq] at hint_lim
      have hrhs_lim : Tendsto
          (fun k ↦ (((n + 1).factorial : ℝ) * b₀ * (cseq k * ∏ i, b' i))⁻¹) atTop
          (𝓝 ((((n + 1).factorial : ℝ) * b₀ * ∏ j, b j)⁻¹)) := by
        have hprod_eq : b₀ * ∏ i, b' i = ∏ j, b j := by rw [Fin.prod_univ_succ, h0]
        rw [← hprod_eq]
        have hnz : ((n + 1).factorial : ℝ) * b₀ * (b₀ * ∏ i, b' i) ≠ 0 := by
          have hfac : ((n + 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
          have hp : (∏ i, b' i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hb' i).ne'
          positivity
        exact (tendsto_const_nhds.mul (hcseq_tendsto.mul tendsto_const_nhds)).inv₀ hnz
      exact tendsto_nhds_unique hint_lim hrhs_lim

/-- Integer-power (`zpow`) reformulation of `Convex.stdSimplexBarycentricIntegral_eq`. -/
theorem stdSimplexBarycentricIntegral_zpow_eq {n : ℕ} {b₀ : ℝ} {b : Fin n → ℝ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    ∫ t in unitCornerSimplex n, (b₀ + ∑ i, (b i - b₀) * t i) ^ (-((n + 1 : ℕ) : ℤ)) =
      ((n.factorial : ℝ) * b₀ * ∏ i, b i)⁻¹ := by
  simp_rw [zpow_neg, zpow_natCast]; exact stdSimplexBarycentricIntegral_eq hb₀ hb

/-- The Lebesgue volume of the unit corner `n`-simplex in `Fin n → ℝ` is `(n !)⁻¹`. -/
theorem volume_real_unitCornerSimplex (n : ℕ) :
    MeasureTheory.volume.real (unitCornerSimplex n) = (n.factorial : ℝ)⁻¹ := by
  simpa [setIntegral_const] using
    stdSimplexBarycentricIntegral_eq (n := n) (b₀ := 1) (b := fun _ ↦ 1) zero_lt_one
      fun _ ↦ zero_lt_one

/-! ### 2. General Euclidean simplex barycentric integral -/

section EuclideanSimplex

/-- In an `n`-dimensional real inner product space, the convex hull of at most `n` points lies in
a proper affine subspace and therefore has Lebesgue volume zero. -/
theorem volume_convexHull_eq_zero_of_card_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {s : Finset E} (hs : s.card ≤ n) :
    MeasureTheory.volume (convexHull ℝ (s : Set E)) = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let D : Finset E := (s.erase x₀).image (· - x₀)
  let W : Submodule ℝ E := Submodule.span ℝ (D : Set E)
  have hcard_D : D.card < n := by
    have h1 : D.card ≤ (s.erase x₀).card := Finset.card_image_le
    have h2 : (s.erase x₀).card = s.card - 1 := Finset.card_erase_of_mem hx₀
    have h3 : 0 < s.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    omega
  have hW_lt : Module.finrank ℝ W < Module.finrank ℝ E := by
    have hle : Module.finrank ℝ W ≤ D.card := finrank_span_finset_le_card D
    omega
  have hW_ne : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hW_lt; exact lt_irrefl _ hW_lt
  let A : AffineSubspace ℝ E := AffineSubspace.mk' x₀ W
  have hA_ne : A ≠ ⊤ := fun htop ↦ hW_ne (by
    simpa [A, AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction htop)
  have hsub_s : (s : Set E) ⊆ (A : Set E) := by
    intro y hy
    rcases eq_or_ne y x₀ with rfl | hne
    · exact AffineSubspace.self_mem_mk' y W
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem (· - x₀) (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hy⟩)))
  exact measure_mono_null (convexHull_min hsub_s A.convex)
    (Measure.addHaar_affineSubspace volume A hA_ne)

/-- Real-valued Lebesgue volume version of `Convex.volume_convexHull_eq_zero_of_card_le`. -/
theorem volume_real_convexHull_eq_zero_of_card_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {s : Finset E} (hs : s.card ≤ n) :
    MeasureTheory.volume.real (convexHull ℝ (s : Set E)) = 0 := by
  rw [Measure.real_def, volume_convexHull_eq_zero_of_card_le hn hs, ENNReal.toReal_zero]

/-- Any Bochner set integral over the convex hull of at most `n` points in an `n`-dimensional
real inner product space vanishes. -/
theorem setIntegral_convexHull_eq_zero_of_card_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {s : Finset E} (hs : s.card ≤ n) (f : E → F) :
    ∫ y in convexHull ℝ (s : Set E), f y = 0 := by
  simp [Measure.restrict_eq_zero.mpr (volume_convexHull_eq_zero_of_card_le hn hs)]

private lemma image_unitCornerSimplex_eq_convexHull_range {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} (p : Fin (n + 1) → E) :
    (fun t : Fin n → ℝ ↦ p 0 + ∑ i : Fin n, t i • (p i.succ - p 0)) '' unitCornerSimplex n =
      convexHull ℝ (Set.range p) := by
  classical
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, t i) t
    have hw₀ : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w j :=
      fun j _ ↦ Fin.cases (sub_nonneg.mpr ht.2) ht.1 j
    have hw₁ : ∑ j, w j = 1 := by rw [Fin.sum_univ_succ]; simp [w]
    have hmem := (convex_convexHull ℝ (Set.range p)).sum_mem hw₀ hw₁ fun j _ ↦
      subset_convexHull ℝ (Set.range p) ⟨j, rfl⟩
    have heq : ∑ j, w j • p j = p 0 + ∑ i : Fin n, t i • (p i.succ - p 0) := by
      rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ, sub_smul, smul_sub,
        one_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]; abel
    simpa [heq] using hmem
  · let C : Set E := {y | ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∑ j, w j • p j = y}
    have hrange : Set.range p ⊆ C := by
      rintro _ ⟨j₀, rfl⟩
      exact ⟨Pi.single j₀ 1, fun j ↦ by by_cases hj : j = j₀ <;> simp [hj], by simp, by simp⟩
    have hconv : Convex ℝ C := by
      rintro _ ⟨w₁, hw₁0, hw₁s, rfl⟩ _ ⟨w₂, hw₂0, hw₂s, rfl⟩ a b ha hb hab
      refine ⟨fun j ↦ a * w₁ j + b * w₂ j,
        fun j ↦ add_nonneg (mul_nonneg ha (hw₁0 j)) (mul_nonneg hb (hw₂0 j)), ?_, ?_⟩
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁s, hw₂s]; linarith
      · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    intro y hy
    obtain ⟨w, hw0, hws, rfl⟩ := convexHull_min hrange hconv hy
    let t : Fin n → ℝ := fun i ↦ w i.succ
    have hw_zero : w 0 = 1 - ∑ i, t i := by rw [Fin.sum_univ_succ] at hws; dsimp [t]; linarith
    refine ⟨t, ⟨fun i ↦ hw0 i.succ, by linarith [hw0 0]⟩, ?_⟩
    rw [Fin.sum_univ_succ, hw_zero]
    simp only [t, sub_smul, smul_sub, one_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]; abel

private lemma exists_haar_factor_simplex_chart {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {p : Fin (n + 1) → E}
    (hp_indep : AffineIndependent ℝ p) :
    ∃ (c : ℝ) (Φ : (Fin n → ℝ) ≃ᵐ E), 0 < c ∧
      (∀ t : Fin n → ℝ, Φ t = p 0 + ∑ i : Fin n, t i • (p i.succ - p 0)) ∧
      Φ '' unitCornerSimplex n = convexHull ℝ (Set.range p) ∧
      MeasureTheory.volume.real (convexHull ℝ (Set.range p)) = c * (n.factorial : ℝ)⁻¹ ∧
      ∀ g : E → ℝ, ∫ y in convexHull ℝ (Set.range p), g y =
        c * ∫ t in unitCornerSimplex n, g (Φ t) := by
  have hlin_sub := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hp_indep
  let emb : Fin n → {j : Fin (n + 1) // j ≠ 0} := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
  have hlin : LinearIndependent ℝ (fun i : Fin n ↦ p i.succ - p 0) :=
    hlin_sub.comp emb fun _ _ h ↦ Fin.succ_injective _ (Subtype.ext_iff.mp h)
  let bE : Module.Basis (Fin n) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin n ↦ p i.succ - p 0) hlin (by simp [hn])
  let eL : (Fin n → ℝ) ≃L[ℝ] E := bE.equivFun.symm.toContinuousLinearEquiv
  have heL_apply : ∀ t : Fin n → ℝ, eL t = ∑ i : Fin n, t i • (p i.succ - p 0) := fun t ↦ by
    change bE.equivFun.symm t = _; rw [Module.Basis.equivFun_symm_apply]; simp [bE]
  let Φ : (Fin n → ℝ) ≃ᵐ E := (eL.toHomeomorph.trans (Homeomorph.addLeft (p 0))).toMeasurableEquiv
  have hΦ_apply : ∀ t : Fin n → ℝ, Φ t = p 0 + ∑ i : Fin n, t i • (p i.succ - p 0) :=
    fun t ↦ (congrArg (p 0 + ·) (heL_apply t))
  have hΦ_img : Φ '' unitCornerSimplex n = convexHull ℝ (Set.range p) := by
    rw [show (Φ : (Fin n → ℝ) → E) = _ from funext hΦ_apply,
      image_unitCornerSimplex_eq_convexHull_range]
  let μ₁ : Measure E := Measure.map eL (volume : Measure (Fin n → ℝ))
  have hμ₁_haar : μ₁.IsAddHaarMeasure :=
    eL.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map volume eL.continuous eL.symm.continuous
  have hmap_Φ : Measure.map Φ (volume : Measure (Fin n → ℝ)) = μ₁ := by
    rw [show (Φ : (Fin n → ℝ) → E) = (p 0 + ·) ∘ eL from rfl,
      ← Measure.map_map (by fun_prop) eL.continuous.measurable]
    exact map_add_left_eq_self μ₁ (p 0)
  let c₀ : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure E) μ₁
  have hvol_eq : (volume : Measure E) = c₀ • Measure.map Φ volume := by
    rw [hmap_Φ]; exact Measure.isAddLeftInvariant_eq_smul (volume : Measure E) μ₁
  have hc₀_pos : 0 < (c₀ : ℝ) := by
    by_contra! hle
    have hc0 : c₀ = 0 := NNReal.eq (le_antisymm hle c₀.coe_nonneg)
    have hvol0 : (volume : Measure E) Set.univ = 0 := by rw [hvol_eq, hc0]; simp
    exact (IsOpen.measure_pos volume isOpen_univ Set.univ_nonempty).ne' hvol0
  refine ⟨(c₀ : ℝ), Φ, hc₀_pos, hΦ_apply, hΦ_img, ?_, ?_⟩
  · rw [← hΦ_img, Measure.real_def, hvol_eq, smul_apply, MeasurableEquiv.map_apply,
      Φ.preimage_image, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, ← Measure.real_def,
      volume_real_unitCornerSimplex]
  · intro g
    rw [← hΦ_img, hvol_eq, Measure.restrict_smul, integral_smul_nnreal_measure,
      setIntegral_map_equiv Φ g (Φ '' unitCornerSimplex n), Φ.preimage_image, NNReal.smul_def,
      smul_eq_mul]

/-- The convex hull of `n + 1` affinely independent points in an `n`-dimensional real inner product
space has strictly positive Lebesgue volume. -/
theorem volume_real_convexHull_pos_of_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {s : Finset E} (hs_card : s.card = n + 1)
    (hs_indep : AffineIndependent ℝ ((↑) : s → E)) :
    0 < MeasureTheory.volume.real (convexHull ℝ (s : Set E)) := by
  let e_idx : Fin (n + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  let p : Fin (n + 1) → E := fun j ↦ (e_idx j : E)
  have hp_indep : AffineIndependent ℝ p := hs_indep.comp_embedding e_idx.toEmbedding
  have hp_range : Set.range p = (s : Set E) := by
    ext x; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e_idx j).2, fun hx ↦ ⟨e_idx.symm ⟨x, hx⟩, by simp [p]⟩⟩
  obtain ⟨c, -, hc_pos, -, -, hvol, -⟩ := exists_haar_factor_simplex_chart hn hp_indep
  rw [← hp_range, hvol]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- **Feynman–Warren Euclidean Simplex Barycentric Integral**: for any affinely independent finite
point set `s : Finset E` in an `n`-dimensional real inner product space `E` and any `a₀ : ℝ`,
`ξ : E` such that `a₀ + ⟪v, ξ⟫ > 0` for all `v ∈ s`, the integral of `((a₀ + ⟪y, ξ⟫) ^ (n + 1))⁻¹`
over `convexHull ℝ (s : Set E)` equals
`volume.real (convexHull ℝ (s : Set E)) / ∏ v ∈ s, (a₀ + ⟪v, ξ⟫)`. When `s.card ≤ n`, both sides
vanish; when `s.card = n + 1`, both sides are strictly positive. -/
theorem simplexBarycentricIntegral_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {s : Finset E}
    (hs_indep : AffineIndependent ℝ ((↑) : s → E)) {a₀ : ℝ} {ξ : E}
    (hpos : ∀ v ∈ s, 0 < a₀ + ⟪v, ξ⟫) :
    ∫ y in convexHull ℝ (s : Set E), ((a₀ + ⟪y, ξ⟫) ^ (n + 1))⁻¹ =
      MeasureTheory.volume.real (convexHull ℝ (s : Set E)) / ∏ v ∈ s, (a₀ + ⟪v, ξ⟫) := by
  have hcard_le : s.card ≤ n + 1 := by
    have h1 := hs_indep.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    simp only [Fintype.card_coe] at h1; omega
  rcases Nat.lt_or_eq_of_le hcard_le with hlt | hs_card
  · have hle : s.card ≤ n := Nat.lt_succ_iff.mp hlt
    rw [setIntegral_convexHull_eq_zero_of_card_le hn hle,
      volume_real_convexHull_eq_zero_of_card_le hn hle, zero_div]
  · let e_idx : Fin (n + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
    let p : Fin (n + 1) → E := fun j ↦ (e_idx j : E)
    have hp_indep : AffineIndependent ℝ p := hs_indep.comp_embedding e_idx.toEmbedding
    have hp_range : Set.range p = (s : Set E) := by
      ext x; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e_idx j).2, fun hx ↦ ⟨e_idx.symm ⟨x, hx⟩, by simp [p]⟩⟩
    obtain ⟨c, Φ, -, hΦ_apply, -, hvol, hint⟩ := exists_haar_factor_simplex_chart hn hp_indep
    rw [← hp_range, hint, hvol]
    let b₀ : ℝ := a₀ + ⟪p 0, ξ⟫
    let b : Fin n → ℝ := fun i ↦ a₀ + ⟪p i.succ, ξ⟫
    have hinner_eq : ∀ t : Fin n → ℝ, a₀ + ⟪Φ t, ξ⟫ = b₀ + ∑ i, (b i - b₀) * t i := by
      intro t; rw [hΦ_apply, inner_add_left, sum_inner]
      simp_rw [inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial,
        mul_comm (t _) _]
      dsimp [b₀, b]; ring_nf
    simp_rw [hinner_eq]
    rw [stdSimplexBarycentricIntegral_eq (hpos (p 0) (e_idx 0).2)
      fun i ↦ hpos (p i.succ) (e_idx i.succ).2]
    have hprod : b₀ * ∏ i, b i = ∏ v ∈ s, (a₀ + ⟪v, ξ⟫) := by
      rw [← Fin.prod_univ_succ fun j ↦ a₀ + ⟪p j, ξ⟫]
      exact (Equiv.prod_comp e_idx fun v : s ↦ a₀ + ⟪(v : E), ξ⟫).trans
        (Finset.prod_coe_sort s fun v ↦ a₀ + ⟪v, ξ⟫)
    rw [mul_assoc, hprod, mul_inv]; ring

/-- Formulation of `Convex.simplexBarycentricIntegral_eq` for `Affine.Simplex ℝ E n` via
`s.closedInterior` and `s.volume`. -/
theorem simplexBarycentricIntegral_closedInterior_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (s : Affine.Simplex ℝ E n)
    {a₀ : ℝ} {ξ : E} (hpos : ∀ i : Fin (n + 1), 0 < a₀ + ⟪s.points i, ξ⟫) :
    ∫ y in s.closedInterior, ((a₀ + ⟪y, ξ⟫) ^ (n + 1))⁻¹ =
      s.volume / ∏ i : Fin (n + 1), (a₀ + ⟪s.points i, ξ⟫) := by
  classical
  let fs : Finset E := Finset.univ.image s.points
  have hfs_coe : (fs : Set E) = Set.range s.points := by simp [fs]
  let idx : fs → Fin (n + 1) := fun v ↦ (Finset.mem_image.mp v.2).choose
  have hidx_spec : ∀ v : fs, s.points (idx v) = (v : E) :=
    fun v ↦ (Finset.mem_image.mp v.2).choose_spec.2
  let emb : fs ↪ Fin (n + 1) :=
    ⟨idx, fun v₁ v₂ h ↦ Subtype.ext (by rw [← hidx_spec v₁, ← hidx_spec v₂, h])⟩
  have hfs_indep : AffineIndependent ℝ ((↑) : fs → E) := by
    rw [show ((↑) : fs → E) = s.points ∘ emb from funext fun v ↦ (hidx_spec v).symm]
    exact s.independent.comp_embedding emb
  have hfs_pos : ∀ v ∈ fs, 0 < a₀ + ⟪v, ξ⟫ := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩; exact hpos i
  have hprod : ∏ v ∈ fs, (a₀ + ⟪v, ξ⟫) = ∏ i : Fin (n + 1), (a₀ + ⟪s.points i, ξ⟫) :=
    Finset.prod_image fun i _ j _ hij ↦ s.independent.injective hij
  rw [← s.convexHull_eq_closedInterior, ← hfs_coe,
    simplexBarycentricIntegral_eq hn hfs_indep hfs_pos,
    hfs_coe, s.convexHull_eq_closedInterior, ← s.volume_eq_volume_real_closedInterior hn, hprod]

end EuclideanSimplex

/-! ### 3. Warren's adjoint polynomial and triangulation-independence -/

/-- Homogeneous polar linear form `X₀ + ∑_{i < n} v_i X_{i+1}` in `MvPolynomial (Fin (n + 1)) ℝ`
associated to a point `v ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polarLinearForm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.X 0 + ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i.succ

theorem polarLinearForm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    polarLinearForm v =
      MvPolynomial.X 0 + ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i.succ := by
  rfl

@[simp, grind =]
theorem eval_polarLinearForm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval x (polarLinearForm v) = x 0 + ∑ i : Fin n, v i * x i.succ := by
  simp [polarLinearForm]

/-- Inner-product expression for `MvPolynomial.eval x (polarLinearForm v)`. -/
theorem eval_polarLinearForm_eq_add_inner {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval x (polarLinearForm v) =
      x 0 + ⟪v, (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x i.succ)⟫ := by
  rw [eval_polarLinearForm, PiLp.inner_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- For every `v ∈ EuclideanSpace ℝ (Fin n)`, `polarLinearForm v` is homogeneous of degree `1`. -/
theorem isHomogeneous_polarLinearForm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (polarLinearForm v).IsHomogeneous 1 := by
  rw [polarLinearForm_def]
  exact (MvPolynomial.isHomogeneous_X ℝ 0).add
    (MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X (v i) i.succ)

/-- **Warren's Adjoint Polynomial** (Warren 1996, *Adv. Comput. Math.* 6) associated to a finite
vertex superset `V : Finset (EuclideanSpace ℝ (Fin n))` and a geometric simplicial complex `K` in
`EuclideanSpace ℝ (Fin n)`: when `K.facets` is finite,
`∑_{s ∈ K.facets} vol(conv(s)) · ∏_{v ∈ V \ s} polarLinearForm v`, and `0` otherwise. -/
noncomputable def warrenAdjointPoly {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) :
    MvPolynomial (Fin (n + 1)) ℝ := by
  classical
  exact if hfin : K.facets.Finite then
    ∑ s ∈ hfin.toFinset,
      MvPolynomial.C
        (MeasureTheory.volume.real (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))))) *
        ∏ v ∈ V \ s, polarLinearForm v
  else 0

/-- Evaluates `Convex.warrenAdjointPoly` into its defining facet sum under explicit decidability. -/
theorem warrenAdjointPoly_def {n : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    [Decidable K.facets.Finite] :
    warrenAdjointPoly V K =
      if hfin : K.facets.Finite then
        ∑ s ∈ hfin.toFinset,
          MvPolynomial.C
            (MeasureTheory.volume.real (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))))) *
            ∏ v ∈ V \ s, polarLinearForm v
      else 0 := by
  unfold warrenAdjointPoly
  split_ifs with hfin
  · refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
    exact Finset.prod_congr (by ext v; simp) fun _ _ ↦ rfl
  · rfl

/-- When `K.facets` is infinite, `warrenAdjointPoly V K` is `0` by definition. -/
theorem warrenAdjointPoly_eq_zero_of_not_finite {n : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (h : ¬ K.facets.Finite) : warrenAdjointPoly V K = 0 := by
  classical
  rw [warrenAdjointPoly_def]
  simp [h]

/-- Explicit facet-sum expansion of `Convex.warrenAdjointPoly` avoiding `toFinset` and
`DecidableEq` obligations via an explicit facet finset `T` and vertex-complement family `compl`. -/
theorem warrenAdjointPoly_eq_sum_of_compl {n : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (T : Finset (Finset (EuclideanSpace ℝ (Fin n))))
    (compl : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hT : (T : Set (Finset (EuclideanSpace ℝ (Fin n)))) = K.facets)
    (hcompl : ∀ s ∈ T, (compl s : Set (EuclideanSpace ℝ (Fin n))) = (V : Set _) \ (s : Set _)) :
    warrenAdjointPoly V K =
      ∑ s ∈ T,
        MvPolynomial.C
          (MeasureTheory.volume.real (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))))) *
          ∏ v ∈ compl s, polarLinearForm v := by
  classical
  have hfin : K.facets.Finite := by rw [← hT]; exact T.finite_toSet
  rw [warrenAdjointPoly_def]; simp only [hfin, ↓reduceDIte]
  rw [show hfin.toFinset = T by ext s; simp [← hT]]
  refine Finset.sum_congr rfl fun s hs ↦ congrArg _ ?_
  rw [show compl s = V \ s by ext v; simpa using Set.ext_iff.mp (hcompl s hs) v]

private lemma setIntegral_biUnion_finset_aeDisjoint {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ι : Type*} (T : Finset ι)
    {s : ι → Set X} {f : X → E} (hs : ∀ i ∈ T, MeasurableSet (s i))
    (hd : Set.Pairwise (T : Set ι) (AEDisjoint μ on s))
    (hf : ∀ i ∈ T, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ T, s i, f x ∂μ = ∑ i ∈ T, ∫ x in s i, f x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' ha ih =>
    have hs_T' : ∀ i ∈ T', MeasurableSet (s i) := fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have hf_T' : ∀ i ∈ T', IntegrableOn f (s i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hd_T' : Set.Pairwise (T' : Set ι) (AEDisjoint μ on s) :=
      hd.mono (Finset.coe_subset.mpr (Finset.subset_insert a T'))
    have hae : AEDisjoint μ (s a) (⋃ i ∈ T', s i) := by
      change μ (s a ∩ ⋃ i ∈ T', s i) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff T'.finite_toSet.countable).mpr fun i hi ↦
        hd (Finset.mem_coe.mpr (Finset.mem_insert_self a T'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert,
      setIntegral_union₀ hae (Finset.measurableSet_biUnion T' hs_T').nullMeasurableSet
        (hf a (Finset.mem_insert_self a T')) (integrableOn_finset_iUnion.mpr hf_T'),
      Finset.sum_insert ha, ih hs_T' hd_T' hf_T']

private lemma space_eq_biUnion_facets_of_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.space = ⋃ s ∈ K.facets, convexHull ℝ (s : Set E) := by
  classical
  refine Subset.antisymm ?_ (iUnion₂_mono' fun s hs ↦ ⟨s, K.facets_subset hs, Subset.rfl⟩)
  rintro x hx; rw [Geometry.SimplicialComplex.mem_space_iff] at hx
  rcases hx with ⟨s, hs, hxs⟩
  let S : Finset (Finset E) := hK.toFinset.filter (s ⊆ ·)
  obtain ⟨t, htS, htmax⟩ := Finset.exists_max_image S Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hs, Subset.rfl⟩⟩
  rcases Finset.mem_filter.mp htS with ⟨ht_fin, hst⟩
  have ht_facet : t ∈ K.facets := by
    rw [Geometry.SimplicialComplex.mem_facets]
    refine ⟨hK.mem_toFinset.mp ht_fin, fun u hu htu ↦ ?_⟩
    exact Finset.eq_of_subset_of_card_le htu
      (htmax u (Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hu, hst.trans htu⟩))
  exact mem_biUnion ht_facet (convexHull_mono hst hxs)

private lemma subset_of_mem_faces_of_vertices_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {V : Finset E}
    (hV : K.vertices ⊆ (V : Set E)) {s : Finset E} (hs : s ∈ K.faces) : s ⊆ V := fun v hv ↦
  Finset.mem_coe.mp (hV (by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact subset_biUnion_of_mem hs hv))

private lemma aeDisjoint_facets_convexHull {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) :
    Set.Pairwise K.facets
      (AEDisjoint volume on fun s : Finset (EuclideanSpace ℝ (Fin n)) ↦
        convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  intro s₁ hs₁ s₂ hs₂ hne
  change volume (convexHull ℝ (s₁ : Set (EuclideanSpace ℝ (Fin n))) ∩
    convexHull ℝ (s₂ : Set (EuclideanSpace ℝ (Fin n)))) = 0
  rw [K.convexHull_inter_convexHull hs₁.1 hs₂.1, ← Finset.coe_inter]
  have hs₁_le : s₁.card ≤ n + 1 := by
    have h1 := (K.indep hs₁.1).card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s₁ → (EuclideanSpace ℝ (Fin n))))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_coe] at h1; omega
  have hnot_sub : ¬ s₁ ⊆ s₂ := fun hsub ↦ hne (hs₁.2 hs₂.1 hsub)
  have hinter_lt : (s₁ ∩ s₂).card < s₁.card := Finset.card_lt_card
    ⟨Finset.inter_subset_left, fun h ↦ hnot_sub (h.trans Finset.inter_subset_right)⟩
  exact volume_convexHull_eq_zero_of_card_le finrank_euclideanSpace_fin (by omega)

private lemma polar_pos_on_convexHull {n : ℕ} {s : Finset (EuclideanSpace ℝ (Fin n))}
    {x : Fin (n + 1) → ℝ} (hpos : ∀ v ∈ s, 0 < x 0 + ∑ i : Fin n, v i * x i.succ) :
    ∀ y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))),
      0 < x 0 + ∑ i : Fin n, y i * x i.succ := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | 0 < x 0 + ∑ i : Fin n, y i * x i.succ} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hy₁' : 0 < x 0 + ∑ i : Fin n, y₁ i * x i.succ := hy₁
    have hy₂' : 0 < x 0 + ∑ i : Fin n, y₂ i * x i.succ := hy₂
    have heq : x 0 + ∑ i : Fin n, (a • y₁ + b • y₂) i * x i.succ =
        a * (x 0 + ∑ i : Fin n, y₁ i * x i.succ) +
        b * (x 0 + ∑ i : Fin n, y₂ i * x i.succ) := by
      conv_lhs => rw [show x 0 = (a + b) * x 0 by rw [hab, one_mul]]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    change 0 < x 0 + ∑ i : Fin n, (a • y₁ + b • y₂) i * x i.succ
    rw [heq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy₂'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hy₁') (mul_nonneg hb hy₂'.le)
  exact convexHull_min (fun v hv ↦ hpos v (Finset.mem_coe.mp hv)) hconv

/-- **Warren's Integral Representation**: if a finite geometric simplicial complex `K` triangulates
`Q ⊆ EuclideanSpace ℝ (Fin n)` with vertices in `V`, then for every `x : Fin (n + 1) → ℝ` on which
all vertex linear forms `x 0 + ∑ i, v i * x i.succ` (`v ∈ V`) are strictly positive,
`eval x (warrenAdjointPoly V K)` equals `(∏ v ∈ V, (x 0 + ∑ i, v i * x i.succ))` times the global
integral `∫ y in Q, ((x 0 + ∑ i, y i * x i.succ) ^ (n + 1))⁻¹`. -/
theorem eval_warrenAdjointPoly_eq_mul_integral {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin n))}
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    (hK : K.faces.Finite) (hspace : K.space = Q)
    (hV : K.vertices ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    {x : Fin (n + 1) → ℝ}
    (hpos : ∀ v ∈ V, 0 < x 0 + ∑ i : Fin n, v i * x i.succ) :
    MvPolynomial.eval x (warrenAdjointPoly V K) =
      (∏ v ∈ V, (x 0 + ∑ i : Fin n, v i * x i.succ)) *
        ∫ y in Q, ((x 0 + ∑ i : Fin n, y i * x i.succ) ^ (n + 1))⁻¹ := by
  classical
  have hfin : K.facets.Finite := hK.subset K.facets_subset
  let T := hfin.toFinset
  let ξ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x i.succ)
  have hξ : ∀ y : EuclideanSpace ℝ (Fin n),
      x 0 + ∑ i : Fin n, y i * x i.succ = x 0 + ⟪y, ξ⟫ := by
    intro y
    rw [PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ξ, mul_comm]
  have hQ_union : Q = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hspace, space_eq_biUnion_facets_of_finite hK]; simp [T]
  have hmeas : ∀ s ∈ T, MeasurableSet (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun s _ ↦ (s.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
  have hint_s : ∀ s ∈ T, IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ((x 0 + ∑ i : Fin n, y i * x i.succ) ^ (n + 1))⁻¹)
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) volume := fun s hs ↦ by
    have hsV :=
      subset_of_mem_faces_of_vertices_subset hV (K.facets_subset (hfin.mem_toFinset.mp hs))
    have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
        (x 0 + ∑ i : Fin n, y i * x i.succ) ^ (n + 1) := by fun_prop
    exact (ContinuousOn.inv₀ hc1.continuousOn fun y hy ↦
      pow_ne_zero (n + 1) (polar_pos_on_convexHull (fun v hv ↦ hpos v (hsV hv)) y hy).ne'
      ).integrableOn_compact (s.finite_toSet.isCompact_convexHull ℝ)
  have hpair : Set.Pairwise (T : Set (Finset (EuclideanSpace ℝ (Fin n))))
      (AEDisjoint volume on fun s ↦ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [hfin.coe_toFinset]; exact aeDisjoint_facets_convexHull K
  rw [hQ_union, setIntegral_biUnion_finset_aeDisjoint T hmeas hpair hint_s, Finset.mul_sum,
    warrenAdjointPoly_def]
  simp only [hfin, ↓reduceDIte, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_faces : s ∈ K.faces := K.facets_subset (hfin.mem_toFinset.mp hs)
  have hsV : s ⊆ V := subset_of_mem_faces_of_vertices_subset hV hs_faces
  simp_rw [hξ]
  have hs_pos : ∀ v ∈ s, 0 < x 0 + ⟪v, ξ⟫ := fun v hv ↦ by rw [← hξ]; exact hpos v (hsV hv)
  rw [simplexBarycentricIntegral_eq finrank_euclideanSpace_fin (K.indep hs_faces) hs_pos]
  have hprod_split := (Finset.prod_sdiff hsV (f := fun v ↦ x 0 + ⟪v, ξ⟫)).symm
  have hprod_ne : (∏ v ∈ s, (x 0 + ⟪v, ξ⟫)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ (hs_pos v hv).ne'
  simp only [map_mul, MvPolynomial.eval_C, map_prod, eval_polarLinearForm, hξ]
  rw [hprod_split]; field_simp [hprod_ne]

/-- **Warren's Triangulation-Independence Theorem** (Warren 1996, *Adv. Comput. Math.* 6,
Theorem 4): if `K₁` and `K₂` are any two finite geometric simplicial complexes in
`EuclideanSpace ℝ (Fin n)` with the same underlying space `K₁.space = K₂.space` whose vertices lie
in a common finite vertex set `V`, then `warrenAdjointPoly V K₁ = warrenAdjointPoly V K₂`. -/
theorem warrenAdjointPoly_eq_of_triangulation {n : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K₁ K₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK₁ : K₁.faces.Finite) (hK₂ : K₂.faces.Finite)
    (hspace : K₁.space = K₂.space)
    (hV₁ : K₁.vertices ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    (hV₂ : K₂.vertices ⊆ (V : Set (EuclideanSpace ℝ (Fin n)))) :
    warrenAdjointPoly V K₁ = warrenAdjointPoly V K₂ := by
  let M : ℝ := 1 + ∑ v ∈ V, ∑ i : Fin n, |v i|
  let box : Fin (n + 1) → Set ℝ := Fin.cons (Ioi M) (fun _ ↦ Ioo (-1 : ℝ) 1)
  have hinf : ∀ j : Fin (n + 1), (box j).Infinite := fun j ↦ Fin.cases
    (by simpa [box] using Set.Ioi_infinite M)
    (fun _ ↦ by simpa [box] using Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)) j
  refine MvPolynomial.funext_set box hinf fun x hx ↦ ?_
  have hx0 : M < x 0 := by simpa [box] using hx 0 (Set.mem_univ 0)
  have hxi : ∀ i : Fin n, |x i.succ| ≤ 1 := fun i ↦ by
    have hmem : x i.succ ∈ Ioo (-1 : ℝ) 1 := by simpa [box] using hx i.succ (Set.mem_univ i.succ)
    exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩
  have hpos : ∀ v ∈ V, 0 < x 0 + ∑ i : Fin n, v i * x i.succ := fun v hv ↦ by
    have h1 : ∑ i : Fin n, |v i * x i.succ| ≤ ∑ i : Fin n, |v i| :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxi i)
    have h2 : ∑ i : Fin n, |v i| ≤ ∑ w ∈ V, ∑ i : Fin n, |w i| :=
      Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)) hv
    have hneg : -(∑ i : Fin n, |v i * x i.succ|) ≤ ∑ i : Fin n, v i * x i.succ := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ ↦ neg_abs_le _
    dsimp [M] at hx0; linarith
  rw [eval_warrenAdjointPoly_eq_mul_integral hK₁ rfl hV₁ hpos,
    eval_warrenAdjointPoly_eq_mul_integral hK₂ hspace.symm hV₂ hpos]

/-- When `n + 1 ≤ V.card`, `K.faces` is finite, and `K.vertices ⊆ V`, Warren's adjoint polynomial
`warrenAdjointPoly V K` is homogeneous of degree `V.card - (n + 1)` (with no purity assumption on
lower-dimensional facets, whose `n`-volumes vanish). -/
theorem isHomogeneous_warrenAdjointPoly {n : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite)
    (hV : K.vertices ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    (hcard : n + 1 ≤ V.card) :
    (warrenAdjointPoly V K).IsHomogeneous (V.card - (n + 1)) := by
  classical
  have _ := hcard
  have hfin : K.facets.Finite := hK.subset K.facets_subset
  rw [warrenAdjointPoly_def]; simp only [hfin, ↓reduceDIte]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_faces : s ∈ K.faces := K.facets_subset (hfin.mem_toFinset.mp hs)
  have hsV : s ⊆ V := subset_of_mem_faces_of_vertices_subset hV hs_faces
  have hs_le : s.card ≤ n + 1 := by
    have h1 := (K.indep hs_faces).card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → (EuclideanSpace ℝ (Fin n))))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_coe] at h1; omega
  rcases Nat.lt_or_eq_of_le hs_le with hlt | heq
  · rw [volume_real_convexHull_eq_zero_of_card_le finrank_euclideanSpace_fin
      (Nat.lt_succ_iff.mp hlt), map_zero, zero_mul]
    exact MvPolynomial.isHomogeneous_zero (Fin (n + 1)) ℝ _
  · refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    have hdeg : ∑ _v ∈ V \ s, 1 = V.card - (n + 1) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsV, heq]
    rw [← hdeg]
    exact MvPolynomial.IsHomogeneous.prod (V \ s) polarLinearForm (fun _ ↦ 1)
      fun v _ ↦ isHomogeneous_polarLinearForm v

/-- Evaluating `warrenAdjointPoly V K` at `(1, 0, …, 0)` recovers the Euclidean volume of the
triangulated region `Q = K.space`. -/
theorem eval_origin_warrenAdjointPoly {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hspace : K.space = Q)
    (hV : K.vertices ⊆ (V : Set (EuclideanSpace ℝ (Fin n)))) :
    MvPolynomial.eval (Fin.cons 1 0) (warrenAdjointPoly V K) = MeasureTheory.volume.real Q := by
  have hpos : ∀ v ∈ V, 0 < (Fin.cons 1 (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) 0 +
      ∑ i : Fin n, v i * (Fin.cons 1 (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) i.succ := fun _ _ ↦ by
    simp
  rw [eval_warrenAdjointPoly_eq_mul_integral hK hspace hV hpos]; simp

/-- If `K` is a finite triangulation of `Q ⊆ EuclideanSpace ℝ (Fin n)` with vertices in `V` and
nonempty interior `(interior Q).Nonempty`, then `0 < volume.real Q` and
`warrenAdjointPoly V K ≠ 0`. -/
theorem warrenAdjointPoly_ne_zero {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hspace : K.space = Q)
    (hV : K.vertices ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    (hint : (interior Q).Nonempty) :
    0 < MeasureTheory.volume.real Q ∧ warrenAdjointPoly V K ≠ 0 := by
  have hfin : K.facets.Finite := hK.subset K.facets_subset
  have hQ_compact : IsCompact Q := by
    rw [← hspace, space_eq_biUnion_facets_of_finite hK]
    exact hfin.isCompact_biUnion fun s _ ↦ (s.finite_toSet.isCompact_convexHull ℝ)
  have hvol_pos : 0 < volume Q :=
    (IsOpen.measure_pos volume isOpen_interior hint).trans_le (measure_mono interior_subset)
  have hreal_pos : 0 < MeasureTheory.volume.real Q :=
    ENNReal.toReal_pos hvol_pos.ne' hQ_compact.measure_lt_top.ne
  refine ⟨hreal_pos, fun hzero ↦ ?_⟩
  have heval := eval_origin_warrenAdjointPoly V K hK hspace hV
  rw [hzero, map_zero] at heval; linarith

/-! ### 4. Planar unit-square diagonal triangulation witness -/

section UnitSquareWitness

private noncomputable def sqPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

private lemma sqPt_zero (a b : ℝ) : sqPt a b 0 = a := rfl

private lemma sqPt_one (a b : ℝ) : sqPt a b 1 = b := rfl

/-- Closed unit square `[0, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1}

/-- Four corners `{(0,0), (1,0), (0,1), (1,1)}` of the unit square in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitSquareVertices : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {sqPt 0 0, sqPt 1 0, sqPt 0 1, sqPt 1 1}

private lemma sqPt_00_ne_10 : sqPt 0 0 ≠ sqPt 1 0 := fun h ↦ by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; norm_num [sqPt_zero] at this

private lemma sqPt_00_ne_01 : sqPt 0 0 ≠ sqPt 0 1 := fun h ↦ by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h; norm_num [sqPt_one] at this

private lemma sqPt_00_ne_11 : sqPt 0 0 ≠ sqPt 1 1 := fun h ↦ by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; norm_num [sqPt_zero] at this

private lemma sqPt_10_ne_01 : sqPt 1 0 ≠ sqPt 0 1 := fun h ↦ by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; norm_num [sqPt_zero] at this

private lemma sqPt_10_ne_11 : sqPt 1 0 ≠ sqPt 1 1 := fun h ↦ by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h; norm_num [sqPt_one] at this

private lemma sqPt_01_ne_11 : sqPt 0 1 ≠ sqPt 1 1 := fun h ↦ by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; norm_num [sqPt_zero] at this

private lemma sq_affineIndep (a b c : EuclideanSpace ℝ (Fin 2))
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) ≠ 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0, Fintype.linearIndependent_iff]
  intro g hg i
  let j₁ : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
  let j₂ : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  have h1 : g j₁ • (b - a) + g j₂ • (c - a) = 0 := by
    have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {j₁, j₂} := by decide
    have hsum : (∑ j : {j : Fin 3 // j ≠ 0}, g j • (![a, b, c] j -ᵥ a)) =
        g j₁ • (b - a) + g j₂ • (c - a) := by
      rw [huniv, Finset.sum_pair (by decide)]; simp [j₁, j₂, vsub_eq_sub]
    rwa [← hsum]
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h1
  have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply] at hx hy
  have hg1 : g j₁ = 0 := (mul_eq_zero.mp (by
    linear_combination (c 1 - a 1) * hx - (c 0 - a 0) * hy)).resolve_left hdet
  have hg2 : g j₂ = 0 := (mul_eq_zero.mp (by
    linear_combination -(b 1 - a 1) * hx + (b 0 - a 0) * hy)).resolve_left hdet
  rcases i with ⟨k, hk⟩; fin_cases k
  · contradiction
  · exact hg1
  · exact hg2

private lemma affineIndependent_of_subset_triple (a b c : EuclideanSpace ℝ (Fin 2))
    (hind : AffineIndependent ℝ ![a, b, c])
    {s : Finset (EuclideanSpace ℝ (Fin 2))} (hs : (s : Set _) ⊆ {a, b, c}) :
    AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 2)) := by
  classical
  have hmem : ∀ v : s, ∃ i : Fin 3, ![a, b, c] i = v := fun v ↦ by
    rcases hs v.2 with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  let idx : s → Fin 3 := fun v ↦ (hmem v).choose
  have hidx : ∀ v : s, ![a, b, c] (idx v) = (v : EuclideanSpace ℝ (Fin 2)) :=
    fun v ↦ (hmem v).choose_spec
  let emb : s ↪ Fin 3 :=
    ⟨idx, fun v₁ v₂ h ↦ Subtype.ext (by rw [← hidx v₁, ← hidx v₂, h])⟩
  rw [show ((↑) : s → EuclideanSpace ℝ (Fin 2)) = ![a, b, c] ∘ emb from
    funext fun v ↦ (hidx v).symm]
  exact hind.comp_embedding emb

private lemma mem_convexHull_triple_iff (a b c y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
        t₀ • a + t₁ • b + t₂ • c = y := by
  have hset : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = Set.range ![a, b, c] := by
    ext x; constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hset]; constructor
  · intro hy
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, c]
    have hy' : y ∈ (fun t : Fin 2 → ℝ ↦ p 0 + ∑ i : Fin 2, t i • (p i.succ - p 0)) ''
        unitCornerSimplex 2 := by rwa [image_unitCornerSimplex_eq_convexHull_range]
    rcases hy' with ⟨t, ht, rfl⟩
    refine ⟨1 - (t 0 + t 1), t 0, t 1, ?_, ht.1 0, ht.1 1, by ring, ?_⟩
    · have := Fin.sum_univ_two t; linarith [ht.2]
    · ext k; simp [p, Fin.sum_univ_two]; ring
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, rfl⟩
    let w : Fin 3 → ℝ := ![t₀, t₁, t₂]
    have hw₀ : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j :=
      fun j _ ↦ by fin_cases j <;> assumption
    have hw₁ : ∑ j : Fin 3, w j = 1 := by simpa [w, Fin.sum_univ_three, add_assoc] using hsum
    have hmem := (convex_convexHull ℝ (Set.range ![a, b, c])).sum_mem hw₀ hw₁ fun j _ ↦
      subset_convexHull ℝ (Set.range ![a, b, c]) ⟨j, rfl⟩
    have heq : ∑ j : Fin 3, w j • ![a, b, c] j = t₀ • a + t₁ • b + t₂ • c := by
      simp [w, Fin.sum_univ_three, add_assoc]
    rwa [← heq]

private lemma mem_convexHull_lower_tri (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ convexHull ℝ ({sqPt 0 0, sqPt 1 0, sqPt 1 1} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ 1 := by
  rw [mem_convexHull_triple_iff]; constructor
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sqPt_zero, sqPt_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨1 - y 0, y 0 - y 1, y 1, by linarith, by linarith, h0, by ring, ?_⟩
    ext k; fin_cases k <;> simp [sqPt_zero, sqPt_one]

private lemma mem_convexHull_upper_tri (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ convexHull ℝ ({sqPt 0 0, sqPt 0 1, sqPt 1 1} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ 1 := by
  rw [mem_convexHull_triple_iff]; constructor
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sqPt_zero, sqPt_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨1 - y 1, y 1 - y 0, y 0, by linarith, by linarith, h0, by ring, ?_⟩
    ext k; fin_cases k <;> simp [sqPt_zero, sqPt_one]

private lemma mem_convexHull_sw_tri (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ convexHull ℝ ({sqPt 0 0, sqPt 1 0, sqPt 0 1} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 := by
  rw [mem_convexHull_triple_iff]; constructor
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sqPt_zero, sqPt_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨1 - (y 0 + y 1), y 0, y 1, by linarith, h0, h1, by ring, ?_⟩
    ext k; fin_cases k <;> simp [sqPt_zero, sqPt_one]

private lemma mem_convexHull_ne_tri (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ convexHull ℝ ({sqPt 1 0, sqPt 0 1, sqPt 1 1} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0 + y 1 := by
  rw [mem_convexHull_triple_iff]; constructor
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sqPt_zero, sqPt_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨1 - y 1, 1 - y 0, y 0 + y 1 - 1, by linarith, by linarith, by linarith, by ring, ?_⟩
    ext k; fin_cases k <;> simp [sqPt_zero, sqPt_one]

private lemma convexHull_inter_sub_of_subset_affIndep {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {F : Finset E} (hF : AffineIndependent ℝ ((↑) : F → E))
    {s t : Finset E} (hs : s ⊆ F) (ht : t ⊆ F) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
  have hind : AffineIndependent ℝ ((↑) : (s ∪ t : Finset E) → E) :=
    hF.mono (Finset.coe_subset.mpr (Finset.union_subset hs ht))
  have h := AffineIndependent.convexHull_inter (R := ℝ) (s := s ∪ t) hind
    Finset.subset_union_left Finset.subset_union_right
  rw [← Finset.coe_inter s t] at h
  exact h.symm.subset

private lemma convexHull_inter_two_facets_pair
    {F₁ F₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hF₁ : AffineIndependent ℝ ((↑) : F₁ → EuclideanSpace ℝ (Fin 2)))
    (hF₂ : AffineIndependent ℝ ((↑) : F₂ → EuclideanSpace ℝ (Fin 2)))
    (h12 : convexHull ℝ (F₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (F₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((F₁ ∩ F₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))))
    {s t : Finset (EuclideanSpace ℝ (Fin 2))}
    (hs : s ⊆ F₁ ∨ s ⊆ F₂) (ht : t ⊆ F₁ ∨ t ⊆ F₂) :
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (t : Set _)) := by
  classical
  have hcross : ∀ {a b : Finset (EuclideanSpace ℝ (Fin 2))}, a ⊆ F₁ → b ⊆ F₂ →
      convexHull ℝ (a : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (b : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ ((a ∩ b : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a b ha hb y ⟨hya, hyb⟩
    have hyF : y ∈ convexHull ℝ ((F₁ ∩ F₂ : Finset _) : Set _) :=
      h12 ⟨convexHull_mono (Finset.coe_subset.mpr ha) hya,
        convexHull_mono (Finset.coe_subset.mpr hb) hyb⟩
    have hy_a := convexHull_inter_sub_of_subset_affIndep hF₁ ha Finset.inter_subset_left ⟨hya, hyF⟩
    have hy_b := convexHull_inter_sub_of_subset_affIndep hF₂ Finset.inter_subset_right hb ⟨hyF, hyb⟩
    have hsub₁ : a ∩ (F₁ ∩ F₂) ⊆ F₁ := Finset.inter_subset_left.trans ha
    have hsub₂ : (F₁ ∩ F₂) ∩ b ⊆ F₁ := Finset.inter_subset_left.trans Finset.inter_subset_left
    have hy_ab := convexHull_inter_sub_of_subset_affIndep hF₁ hsub₁ hsub₂ ⟨hy_a, hy_b⟩
    refine convexHull_mono (Finset.coe_subset.mpr fun z hz ↦ ?_) hy_ab
    simp only [Finset.mem_inter] at hz ⊢; exact ⟨hz.1.1, hz.2.2⟩
  rw [← Finset.coe_inter]
  rcases hs with hs₁ | hs₂ <;> rcases ht with ht₁ | ht₂
  · exact convexHull_inter_sub_of_subset_affIndep hF₁ hs₁ ht₁
  · exact hcross hs₁ ht₂
  · rw [Set.inter_comm]
    have h := hcross ht₁ hs₂
    rwa [Finset.inter_comm] at h
  · exact convexHull_inter_sub_of_subset_affIndep hF₂ hs₂ ht₂

private lemma twoFacet_down_closed (F₁ F₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsLowerSet {s : Finset (EuclideanSpace ℝ (Fin 2)) | s ⊆ F₁ ∨ s ⊆ F₂} :=
  fun _ _ hts hs ↦ hs.elim (fun h ↦ Or.inl (hts.trans h)) fun h ↦ Or.inr (hts.trans h)

private noncomputable def twoFacetComplex
    {F₁ F₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hind₁ : AffineIndependent ℝ ((↑) : F₁ → EuclideanSpace ℝ (Fin 2)))
    (hind₂ : AffineIndependent ℝ ((↑) : F₂ → EuclideanSpace ℝ (Fin 2)))
    (h12 : convexHull ℝ (F₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (F₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((F₁ ∩ F₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Geometry.SimplicialComplex.ofErase {s | s ⊆ F₁ ∨ s ⊆ F₂}
    (fun _ hs ↦ hs.elim (fun h ↦ hind₁.mono (Finset.coe_subset.mpr h))
      fun h ↦ hind₂.mono (Finset.coe_subset.mpr h))
    (twoFacet_down_closed F₁ F₂)
    (fun _ hs _ ht ↦ convexHull_inter_two_facets_pair hind₁ hind₂ h12 hs ht)

private lemma twoFacetComplex_mem_faces_iff
    {F₁ F₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    {hind₁ : AffineIndependent ℝ ((↑) : F₁ → EuclideanSpace ℝ (Fin 2))}
    {hind₂ : AffineIndependent ℝ ((↑) : F₂ → EuclideanSpace ℝ (Fin 2))}
    {h12 : convexHull ℝ (F₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (F₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((F₁ ∩ F₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))}
    {s : Finset (EuclideanSpace ℝ (Fin 2))} :
    s ∈ (twoFacetComplex hind₁ hind₂ h12).faces ↔ (s ⊆ F₁ ∨ s ⊆ F₂) ∧ s ≠ ∅ := by
  unfold twoFacetComplex
  rw [Geometry.SimplicialComplex.ofErase_faces]
  simp

private lemma twoFacetComplex_faces_finite_and_vertices_subset
    {F₁ F₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hind₁ : AffineIndependent ℝ ((↑) : F₁ → EuclideanSpace ℝ (Fin 2)))
    (hind₂ : AffineIndependent ℝ ((↑) : F₂ → EuclideanSpace ℝ (Fin 2)))
    (h12 : convexHull ℝ (F₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (F₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((F₁ ∩ F₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))))
    (hF₁V : F₁ ⊆ unitSquareVertices) (hF₂V : F₂ ⊆ unitSquareVertices) :
    (twoFacetComplex hind₁ hind₂ h12).faces.Finite ∧
    (twoFacetComplex hind₁ hind₂ h12).vertices ⊆
      (unitSquareVertices : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  refine ⟨(F₁.powerset ∪ F₂.powerset).finite_toSet.subset fun s hs ↦ ?_, fun v hv ↦ ?_⟩
  · rw [twoFacetComplex_mem_faces_iff] at hs
    rcases hs.1 with h | h
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_powerset.mpr h))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_powerset.mpr h))
  · rw [Geometry.SimplicialComplex.mem_vertices, twoFacetComplex_mem_faces_iff] at hv
    rcases hv.1 with h | h
    · exact Finset.mem_coe.mpr (hF₁V (h (Finset.mem_singleton_self v)))
    · exact Finset.mem_coe.mpr (hF₂V (h (Finset.mem_singleton_self v)))

private noncomputable def sqF₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
  by classical exact {sqPt 0 0, sqPt 1 0, sqPt 1 1}

private noncomputable def sqF₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
  by classical exact {sqPt 0 0, sqPt 0 1, sqPt 1 1}

private noncomputable def sqG₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
  by classical exact {sqPt 0 0, sqPt 1 0, sqPt 0 1}

private noncomputable def sqG₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
  by classical exact {sqPt 1 0, sqPt 0 1, sqPt 1 1}

private lemma sqF₁_indep : AffineIndependent ℝ ((↑) : sqF₁ → EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_of_subset_triple (sqPt 0 0) (sqPt 1 0) (sqPt 1 1)
    (sq_affineIndep _ _ _ (by norm_num [sqPt_zero, sqPt_one])) (by simp [sqF₁])

private lemma sqF₂_indep : AffineIndependent ℝ ((↑) : sqF₂ → EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_of_subset_triple (sqPt 0 0) (sqPt 0 1) (sqPt 1 1)
    (sq_affineIndep _ _ _ (by norm_num [sqPt_zero, sqPt_one])) (by simp [sqF₂])

private lemma sqG₁_indep : AffineIndependent ℝ ((↑) : sqG₁ → EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_of_subset_triple (sqPt 0 0) (sqPt 1 0) (sqPt 0 1)
    (sq_affineIndep _ _ _ (by norm_num [sqPt_zero, sqPt_one])) (by simp [sqG₁])

private lemma sqG₂_indep : AffineIndependent ℝ ((↑) : sqG₂ → EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_of_subset_triple (sqPt 1 0) (sqPt 0 1) (sqPt 1 1)
    (sq_affineIndep _ _ _ (by norm_num [sqPt_zero, sqPt_one])) (by simp [sqG₂])

private lemma sqF_inter :
    convexHull ℝ (sqF₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (sqF₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((sqF₁ ∩ sqF₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  intro y ⟨hy₁, hy₂⟩
  have h₁ := (mem_convexHull_lower_tri y).mp (by simpa [sqF₁] using hy₁)
  have h₂ := (mem_convexHull_upper_tri y).mp (by simpa [sqF₂] using hy₂)
  have hy_eq : y 0 = y 1 := le_antisymm h₂.2.1 h₁.2.1
  have hseg : y ∈ segment ℝ (sqPt 0 0) (sqPt 1 1) := by
    rw [segment_eq_image]
    exact ⟨y 0, ⟨h₂.1, h₁.2.2⟩, by ext k; fin_cases k <;> simp [sqPt_zero, sqPt_one, hy_eq]⟩
  rw [← convexHull_pair] at hseg
  refine convexHull_mono (fun z hz ↦ ?_) hseg
  rcases hz with rfl | rfl <;> simp [sqF₁, sqF₂]

private lemma sqG_inter :
    convexHull ℝ (sqG₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (sqG₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ((sqG₁ ∩ sqG₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  intro y ⟨hy₁, hy₂⟩
  have h₁ := (mem_convexHull_sw_tri y).mp (by simpa [sqG₁] using hy₁)
  have h₂ := (mem_convexHull_ne_tri y).mp (by simpa [sqG₂] using hy₂)
  have hy_sum : y 0 + y 1 = 1 := le_antisymm h₁.2.2 h₂.2.2
  have hseg : y ∈ segment ℝ (sqPt 1 0) (sqPt 0 1) := by
    rw [segment_eq_image]
    refine ⟨y 1, ⟨h₁.2.1, by linarith [h₁.1, hy_sum]⟩, ?_⟩
    ext k; fin_cases k <;> simp [sqPt_zero, sqPt_one]; linarith
  rw [← convexHull_pair] at hseg
  refine convexHull_mono (fun z hz ↦ ?_) hseg
  rcases hz with rfl | rfl <;> simp [sqG₁, sqG₂]

/-- First diagonal triangulation of `[0, 1]^2` into `{(0,0), (1,0), (1,1)}` and
`{(0,0), (0,1), (1,1)}` along the main diagonal `x = y`. -/
noncomputable def unitSquareDiagComplex₁ :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  twoFacetComplex sqF₁_indep sqF₂_indep sqF_inter

/-- Second diagonal triangulation of `[0, 1]^2` into `{(0,0), (1,0), (0,1)}` and
`{(1,0), (0,1), (1,1)}` along the anti-diagonal `x + y = 1`. -/
noncomputable def unitSquareDiagComplex₂ :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) :=
  twoFacetComplex sqG₁_indep sqG₂_indep sqG_inter

/-- On the unit square `[0, 1]^2`, the two diagonal triangulations `unitSquareDiagComplex₁` and
`unitSquareDiagComplex₂` yield the same nonzero homogeneous degree-1 Warren adjoint polynomial. -/
theorem warrenAdjointPoly_unitSquare_diag_eq_and_ne_zero :
    warrenAdjointPoly unitSquareVertices unitSquareDiagComplex₁ =
      warrenAdjointPoly unitSquareVertices unitSquareDiagComplex₂ ∧
    (warrenAdjointPoly unitSquareVertices unitSquareDiagComplex₁).IsHomogeneous 1 ∧
    warrenAdjointPoly unitSquareVertices unitSquareDiagComplex₁ ≠ 0 := by
  classical
  have hFV₁ : sqF₁ ⊆ unitSquareVertices := by simp [sqF₁, unitSquareVertices]
  have hFV₂ : sqF₂ ⊆ unitSquareVertices := by simp [sqF₂, unitSquareVertices]
  have hGV₁ : sqG₁ ⊆ unitSquareVertices := by simp [sqG₁, unitSquareVertices]
  have hGV₂ : sqG₂ ⊆ unitSquareVertices := by simp [sqG₂, unitSquareVertices]
  have ⟨hK₁_fin, hV₁⟩ :=
    twoFacetComplex_faces_finite_and_vertices_subset sqF₁_indep sqF₂_indep sqF_inter hFV₁ hFV₂
  have ⟨hK₂_fin, hV₂⟩ :=
    twoFacetComplex_faces_finite_and_vertices_subset sqG₁_indep sqG₂_indep sqG_inter hGV₁ hGV₂
  have hs₁ : unitSquareDiagComplex₁.space = unitSquareSet := by
    ext y; rw [Geometry.SimplicialComplex.mem_space_iff]; constructor
    · rintro ⟨s, hs, hys⟩
      rw [unitSquareDiagComplex₁, twoFacetComplex_mem_faces_iff] at hs
      rcases hs.1 with h | h
      · have h' := (mem_convexHull_lower_tri y).mp
          (by simpa [sqF₁] using convexHull_mono (Finset.coe_subset.mpr h) hys)
        exact ⟨⟨by linarith, h'.2.2⟩, ⟨h'.1, by linarith⟩⟩
      · have h' := (mem_convexHull_upper_tri y).mp
          (by simpa [sqF₂] using convexHull_mono (Finset.coe_subset.mpr h) hys)
        exact ⟨⟨h'.1, by linarith⟩, ⟨by linarith, h'.2.2⟩⟩
    · rintro ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩
      by_cases hle : y 1 ≤ y 0
      · exact ⟨sqF₁, twoFacetComplex_mem_faces_iff.mpr ⟨Or.inl Subset.rfl, by simp [sqF₁]⟩,
          by simpa [sqF₁] using (mem_convexHull_lower_tri y).mpr ⟨hy1a, hle, hy0b⟩⟩
      · exact ⟨sqF₂, twoFacetComplex_mem_faces_iff.mpr ⟨Or.inr Subset.rfl, by simp [sqF₂]⟩,
          by simpa [sqF₂] using (mem_convexHull_upper_tri y).mpr ⟨hy0a, le_of_not_ge hle, hy1b⟩⟩
  have hs₂ : unitSquareDiagComplex₂.space = unitSquareSet := by
    ext y; rw [Geometry.SimplicialComplex.mem_space_iff]; constructor
    · rintro ⟨s, hs, hys⟩
      rw [unitSquareDiagComplex₂, twoFacetComplex_mem_faces_iff] at hs
      rcases hs.1 with h | h
      · have h' := (mem_convexHull_sw_tri y).mp
          (by simpa [sqG₁] using convexHull_mono (Finset.coe_subset.mpr h) hys)
        exact ⟨⟨h'.1, by linarith⟩, ⟨h'.2.1, by linarith⟩⟩
      · have h' := (mem_convexHull_ne_tri y).mp
          (by simpa [sqG₂] using convexHull_mono (Finset.coe_subset.mpr h) hys)
        exact ⟨⟨by linarith, h'.1⟩, ⟨by linarith, h'.2.1⟩⟩
    · rintro ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩
      by_cases hle : y 0 + y 1 ≤ 1
      · exact ⟨sqG₁, twoFacetComplex_mem_faces_iff.mpr ⟨Or.inl Subset.rfl, by simp [sqG₁]⟩,
          by simpa [sqG₁] using (mem_convexHull_sw_tri y).mpr ⟨hy0a, hy1a, hle⟩⟩
      · exact ⟨sqG₂, twoFacetComplex_mem_faces_iff.mpr ⟨Or.inr Subset.rfl, by simp [sqG₂]⟩,
          by simpa [sqG₂] using (mem_convexHull_ne_tri y).mpr ⟨hy0b, hy1b, le_of_not_ge hle⟩⟩
  have hcard : unitSquareVertices.card = 4 := by
    dsimp [unitSquareVertices]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using sqPt_01_ne_11
    · simp [sqPt_10_ne_01, sqPt_10_ne_11]
    · simp [sqPt_00_ne_10, sqPt_00_ne_01, sqPt_00_ne_11]
  have hint : (interior unitSquareSet).Nonempty := by
    have hball : Metric.ball (sqPt (1 / 2) (1 / 2)) (1 / 2) ⊆ unitSquareSet := by
      intro p hp
      have hk : ∀ k : Fin 2, |p k - (1 / 2 : ℝ)| < 1 / 2 := fun k ↦ by
        have hle := (PiLp.norm_apply_le (p - sqPt (1 / 2) (1 / 2)) k).trans_lt hp
        fin_cases k
        · simpa [Real.norm_eq_abs, sqPt_zero] using hle
        · simpa [Real.norm_eq_abs, sqPt_one] using hle
      have hk0 := abs_lt.mp (hk 0)
      have hk1 := abs_lt.mp (hk 1)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨sqPt (1 / 2) (1 / 2), interior_maximal hball Metric.isOpen_ball ?_⟩
    simp [Metric.mem_ball]
  have heq := warrenAdjointPoly_eq_of_triangulation unitSquareVertices unitSquareDiagComplex₁
    unitSquareDiagComplex₂ hK₁_fin hK₂_fin (hs₁.trans hs₂.symm) hV₁ hV₂
  have hhom := isHomogeneous_warrenAdjointPoly unitSquareVertices unitSquareDiagComplex₁
    hK₁_fin hV₁ (by omega)
  have hne := (warrenAdjointPoly_ne_zero unitSquareVertices unitSquareDiagComplex₁
    hK₁_fin hs₁ hV₁ hint).2
  exact ⟨heq, by simpa [hcard] using hhom, hne⟩

end UnitSquareWitness

end Convex
