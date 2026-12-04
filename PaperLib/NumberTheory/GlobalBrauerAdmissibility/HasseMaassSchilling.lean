module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalNormPolynomial
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Global.Approximation.SInteger

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation

/-!
# Strong Approximation, Archimedean Positivity, and the Hasse–Maass–Schilling Theorem

This module proves weak and strong approximation lemmas across finite and archimedean places of a
number field `K`, establishes real-place positivity of reduced norms in ramified central simple
`K`-algebras, and proves the **Hasse–Maass–Schilling reduced norm theorem** together with
**Eichler's integral refinement** when `deg K A ≠ 2` or `A` splits at an archimedean place.

## Main declarations

* `Algebra.exists_weak_approx_finite_and_infinite`: simultaneous approximation in `K` at finitely
  many finite places and all archimedean places.
* `Algebra.exists_approx_away_from_infinitePlace`: strong approximation in `𝓞 K` at finitely many
  finite places and all archimedean places away from one chosen `w₀ : InfinitePlace K`.
* `Algebra.infiniteInvAt_mk_eq_zero_iff_isSplittingField`,
  `Algebra.finiteInvAt_mk_eq_zero_iff_isSplittingField`,
  `Algebra.reducedNorm_nonneg_of_not_isSplittingField_real`,
  `Algebra.reducedNorm_pos_of_not_isSplittingField_real`: Hasse-invariant splitting criteria and
  positivity of reduced norms at ramified real places.
* `Algebra.exists_reducedNorm_eq_iff_of_ne_zero`, `Algebra.exists_reducedNorm_eq_iff`,
  `Algebra.mem_range_reducedNormUnits_iff`: Hasse–Maass–Schilling reduced norm theorem.
* `Algebra.exists_monic_int_irreducible_splitting`,
  `Algebra.exists_isIntegral_and_reducedNorm_eq_iff`: Eichler's integral reduced norm refinement.
* `Algebra.exists_reducedNorm_eq_two_quaternion_rat`,
  `Algebra.not_exists_reducedNorm_eq_neg_one_quaternion_rat`: witnesses on `ℍ[ℚ]`.
-/

public section

open Polynomial Module IsDedekindDomain NumberField
open TauCeti TauCeti.Algebra TauCeti.BrauerGroup
open scoped TensorProduct _root_.Quaternion AdicCompletionExtension
open scoped WithZero NNReal ValuativeRel nonZeroDivisors IntermediateField

namespace Algebra

/-! ### 1. Weak and strong approximation across finite and archimedean places -/

section Approximation

private noncomputable def intToLocalInt {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 𝓞 K →+* 𝒪[v.adicCompletion K] :=
  (algebraMap (𝓞 K) (v.adicCompletion K)).codRestrict 𝒪[v.adicCompletion K]
    v.algebraMap_mem_integer_adicCompletion

@[simp]
private theorem coe_intToLocalInt {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    (intToLocalInt v r : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) r :=
  (rfl)

private theorem exists_pos_nat_mem_ideal {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : ∃ m : ℕ, 0 < m ∧ (m : 𝓞 K) ∈ I :=
  ⟨I.absNorm, by rw [Ideal.absNorm_of_ne_bot hI]; exact Ring.HasFiniteQuotients.cardQuot_pos I hI,
    Ideal.absNorm_mem I⟩

private theorem intToLocalInt_mem_maximalIdeal_pow_of_mem_prod {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {N : ℕ} {x : 𝓞 K}
    (hx : x ∈ ∏ v ∈ S, v.asIdeal ^ N) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    intToLocalInt v x ∈ 𝓂[v.adicCompletion K] ^ N := by
  have hxv : x ∈ v.asIdeal ^ N :=
    Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun u ↦ u.asIdeal ^ N) hv) hx
  rw [v.mem_maximalIdeal_integer_pow_iff, coe_intToLocalInt]
  exact (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K)).mp hxv

private theorem exists_int_forall_sub_mem_maximalIdeal_pow {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (α : ∀ v : HeightOneSpectrum (𝓞 K), 𝒪[v.adicCompletion K]) (N : ℕ) :
    ∃ b₀ : 𝓞 K, ∀ v ∈ S, intToLocalInt v b₀ - α v ∈ 𝓂[v.adicCompletion K] ^ N := by
  let x : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K :=
    fun v ↦ v.integerEquivAdicCompletionIntegers (α v)
  obtain ⟨b₀, hb₀⟩ := HeightOneSpectrum.exists_forall_valued_sub_le (K := K) S x (fun _ ↦ N)
  refine ⟨b₀, fun v hv ↦ ?_⟩
  rw [v.mem_maximalIdeal_integer_pow_iff, AddSubgroupClass.coe_sub, coe_intToLocalInt,
    Valuation.map_sub_swap]
  have h := hb₀ v hv
  rwa [v.coe_integerEquivAdicCompletionIntegers] at h

/-- **Weak approximation at finitely many finite places and all archimedean places**: for any finite
set `S` of nonzero prime ideals of `𝓞 K`, local integral targets `α v ∈ 𝒪[K_v]`, precision `N : ℕ`,
and `δ > 0`, there exists `b ∈ K` that is `v`-integral on `S`, congruent to `α v` modulo `𝓂[K_v]^N`
on `S`, and satisfies `w b < δ` at every infinite place `w` of `K`. -/
theorem exists_weak_approx_finite_and_infinite (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (α : ∀ v : HeightOneSpectrum (𝓞 K), 𝒪[v.adicCompletion K])
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : K) (hb : ∀ v ∈ S, algebraMap K (v.adicCompletion K) b ∈ 𝒪[v.adicCompletion K]),
      (∀ v (hv : v ∈ S),
        (⟨algebraMap K (v.adicCompletion K) b, hb v hv⟩ : 𝒪[v.adicCompletion K]) - α v ∈
          𝓂[v.adicCompletion K] ^ N) ∧
      ∀ w : InfinitePlace K, w b < δ := by
  classical
  let N' : ℕ := max N 1
  have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.one_pos (le_max_right N 1)
  have hN_le : N ≤ N' := le_max_left N 1
  obtain ⟨b₀, hb₀⟩ := exists_int_forall_sub_mem_maximalIdeal_pow S α N'
  let I : Ideal (𝓞 K) := ∏ v ∈ S, v.asIdeal ^ N'
  have hI_ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero N' v.ne_bot
  obtain ⟨m_nat, hm_pos, hm_mem⟩ := exists_pos_nat_mem_ideal hI_ne
  let B_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w (b₀ : K)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (B_sup / δ))
  let D : ℕ := 1 + k * m_nat
  have hD_pos : 0 < D := by positivity
  let b : K := (b₀ : K) / (D : K)
  have hkm_I : ((k * m_nat : ℕ) : 𝓞 K) ∈ I := by
    rw [Nat.cast_mul]; exact I.mul_mem_left _ hm_mem
  have hkm_mem : ∀ v ∈ S, intToLocalInt v ((k * m_nat : ℕ) : 𝓞 K) ∈
      𝓂[v.adicCompletion K] ^ N' := fun v hv ↦
    intToLocalInt_mem_maximalIdeal_pow_of_mem_prod hkm_I hv
  have hD_unit : ∀ v ∈ S, IsUnit (D : 𝒪[v.adicCompletion K]) := fun v hv ↦ by
    rw [v.isUnit_natCast_integer_adicCompletion_iff]
    intro hD_mem
    have hkm_v : ((k * m_nat : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.pow_le_self hN'_pos.ne'
      (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun u ↦ u.asIdeal ^ N') hv) hkm_I)
    have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
      have hD1 : (D : 𝓞 K) - ((k * m_nat : ℕ) : 𝓞 K) = 1 := by push_cast [D]; ring
      rw [← hD1]; exact sub_mem hD_mem hkm_v
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hb_int : ∀ v ∈ S, algebraMap K (v.adicCompletion K) b ∈ 𝒪[v.adicCompletion K] := by
    intro v hv
    let uD : 𝒪[v.adicCompletion K]ˣ := (hD_unit v hv).unit
    have huD_coe : ((uD : 𝒪[v.adicCompletion K]) : v.adicCompletion K) =
        (D : v.adicCompletion K) := by simp [uD]
    have hu_inv : (((uD⁻¹ : 𝒪[v.adicCompletion K]ˣ) : 𝒪[v.adicCompletion K]) :
        v.adicCompletion K) = ((uD : 𝒪[v.adicCompletion K]) : v.adicCompletion K)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by exact_mod_cast uD.mul_inv)
    have hb_eq : algebraMap K (v.adicCompletion K) b =
        ((intToLocalInt v b₀ * ↑(uD⁻¹) : 𝒪[v.adicCompletion K]) : v.adicCompletion K) := by
      change algebraMap K (v.adicCompletion K) ((b₀ : K) / (D : K)) = _
      rw [map_div₀, map_natCast, div_eq_mul_inv, Subring.coe_mul, hu_inv, huD_coe,
        coe_intToLocalInt]
      rfl
    rw [hb_eq]; exact Subtype.prop _
  refine ⟨b, hb_int, fun v hv ↦ ?_, fun w ↦ ?_⟩
  · let uD : 𝒪[v.adicCompletion K]ˣ := (hD_unit v hv).unit
    let bv : 𝒪[v.adicCompletion K] := ⟨algebraMap K (v.adicCompletion K) b, hb_int v hv⟩
    let zv : 𝒪[v.adicCompletion K] := intToLocalInt v ((k * m_nat : ℕ) : 𝓞 K)
    have hbv_mul : bv * (uD : 𝒪[v.adicCompletion K]) = intToLocalInt v b₀ := by
      apply Subtype.ext
      rw [Subring.coe_mul, coe_intToLocalInt]
      have huD_eq : ((uD : 𝒪[v.adicCompletion K]) : v.adicCompletion K) =
          algebraMap K (v.adicCompletion K) (D : K) := by simp [uD]
      have huD_ne : algebraMap K (v.adicCompletion K) (D : K) ≠ 0 := by
        rw [map_natCast]; exact Nat.cast_ne_zero.mpr hD_pos.ne'
      change algebraMap K (v.adicCompletion K) ((b₀ : K) / (D : K)) *
        ((uD : 𝒪[v.adicCompletion K]) : v.adicCompletion K) =
        algebraMap (𝓞 K) (v.adicCompletion K) b₀
      rw [map_div₀, huD_eq, div_mul_cancel₀ _ huD_ne]; rfl
    have huD_1 : (uD : 𝒪[v.adicCompletion K]) = 1 + zv := by
      have h1 : (uD : 𝒪[v.adicCompletion K]) = (D : 𝒪[v.adicCompletion K]) := IsUnit.unit_spec _
      rw [h1, show (D : 𝒪[v.adicCompletion K]) = intToLocalInt v (D : 𝓞 K) by simp]
      change intToLocalInt v ((1 + k * m_nat : ℕ) : 𝓞 K) = 1 + zv
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    have hdiff1 : bv - intToLocalInt v b₀ = -(bv * zv) := by rw [← hbv_mul, huD_1]; ring
    have hmem_diff1 : bv - intToLocalInt v b₀ ∈ 𝓂[v.adicCompletion K] ^ N' := by
      rw [hdiff1]; exact neg_mem (Ideal.mul_mem_left _ _ (hkm_mem v hv))
    exact Ideal.pow_le_pow_right hN_le
      (by simpa only [sub_add_sub_cancel] using add_mem hmem_diff1 (hb₀ v hv))
  · have hwD : w (D : K) = (D : ℝ) := by
      rw [← InfinitePlace.norm_embedding_eq w (D : K), map_natCast, Complex.norm_natCast]
    have hwb₀ : w (b₀ : K) ≤ B_sup :=
      Finset.le_sup' (fun u : InfinitePlace K ↦ u (b₀ : K)) (Finset.mem_univ w)
    have hB_lt : B_sup < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hk)
    have hD_gt : (k : ℝ) < (D : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m_nat : ℝ) := by exact_mod_cast hm_pos
      have : (k : ℝ) ≤ (k : ℝ) * (m_nat : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg k) hm1
      push_cast [D]; linarith
    rw [show b = (b₀ : K) / (D : K) from rfl, map_div₀, hwD,
      div_lt_iff₀ (by exact_mod_cast hD_pos : (0 : ℝ) < (D : ℝ))]
    nlinarith

/-- **Strong approximation in `𝓞 K` away from one archimedean place**: given `w₀ : InfinitePlace K`,
a finite set `S` of nonzero prime ideals of `𝓞 K`, local integral targets `α v ∈ 𝒪[K_v]`, precision
`N : ℕ`, and `δ > 0`, there exists `b ∈ 𝓞 K` satisfying `b - α v ∈ 𝓂[K_v]^N` for all `v ∈ S` and
`w b < δ` for every archimedean place `w ≠ w₀`. -/
theorem exists_approx_away_from_infinitePlace (K : Type*) [Field K] [NumberField K]
    (w₀ : InfinitePlace K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (α : ∀ v : HeightOneSpectrum (𝓞 K), 𝒪[v.adicCompletion K])
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : 𝓞 K,
      (∀ v ∈ S,
        (⟨algebraMap (𝓞 K) (v.adicCompletion K) b,
          v.algebraMap_mem_integer_adicCompletion b⟩ : 𝒪[v.adicCompletion K]) - α v ∈
          𝓂[v.adicCompletion K] ^ N) ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) < δ := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_int_forall_sub_mem_maximalIdeal_pow S α N
  let I : Ideal (𝓞 K) := ∏ v ∈ S, v.asIdeal ^ N
  have hI_ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero N v.ne_bot
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne)
  let A_lat : ℝ := ∑ i, ‖mixedEmbedding.latticeBasis K i‖
  have hA1_pos : 0 < A_lat + 1 := by
    have : 0 ≤ A_lat := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let ε : ℝ := δ / (A_lat + 1)
  have hε_pos : 0 < ε := div_pos hδ hA1_pos
  let ε_nn : ℝ≥0 := ⟨ε, hε_pos.le⟩
  have hε_ne : ε_nn ≠ 0 := fun h ↦ hε_pos.ne' (congrArg NNReal.toReal h)
  let M_nn : ℝ≥0 := (mixedEmbedding.minkowskiBound K J).toNNReal + 1
  obtain ⟨g, hg_ne, hg_prod⟩ := mixedEmbedding.adjust_f (K := K) (f := fun _ ↦ ε_nn) (w₁ := w₀)
    M_nn (fun _ _ ↦ hε_ne)
  have hvol : mixedEmbedding.minkowskiBound K J <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT K g) := by
    rw [mixedEmbedding.convexBodyLT_volume, hg_prod]
    have htop := (mixedEmbedding.minkowskiBound_lt_top K J).ne
    have hlt1 : mixedEmbedding.minkowskiBound K J < (M_nn : ENNReal) := by
      rw [← ENNReal.coe_toNNReal htop]; exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    have hfac : (1 : ENNReal) ≤ (mixedEmbedding.convexBodyLTFactor K : ENNReal) :=
      ENNReal.coe_le_coe.mpr (mixedEmbedding.one_le_convexBodyLTFactor K)
    exact hlt1.trans_le (by simpa using mul_le_mul_of_nonneg_right hfac zero_le)
  obtain ⟨q_K, hq_mem, hq_ne, hq_lt⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt K J hvol
  obtain ⟨q, hqI, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hq_mem
  obtain ⟨ω, hω⟩ := NumberField.exists_integer_forall_infinitePlace_add_le
    fun _ : InfinitePlace K ↦ (b₀ : K) / (q : K)
  refine ⟨b₀ + q * ω, fun v hv ↦ ?_, fun w hw_ne ↦ ?_⟩
  · change intToLocalInt v (b₀ + q * ω) - α v ∈ 𝓂[v.adicCompletion K] ^ N
    have hqω_mem : intToLocalInt v (q * ω) ∈ 𝓂[v.adicCompletion K] ^ N :=
      intToLocalInt_mem_maximalIdeal_pow_of_mem_prod (I.mul_mem_right ω hqI) hv
    have heq : intToLocalInt v (b₀ + q * ω) - α v =
        (intToLocalInt v b₀ - α v) + intToLocalInt v (q * ω) := by rw [map_add]; ring
    rw [heq]; exact add_mem (hb₀ v hv) hqω_mem
  · have hqw_lt : w (q : K) < ε := by
      have h1 := hq_lt w
      rw [hg_ne w hw_ne] at h1
      exact h1
    have hqw_pos : 0 < w (q : K) := AbsoluteValue.pos w.1 hq_ne
    have hω_lt : w ((ω : K) + (b₀ : K) / (q : K)) < A_lat + 1 :=
      (hω w).trans_lt (lt_add_one A_lat)
    have hdecomp : ((b₀ + q * ω : 𝓞 K) : K) = (q : K) * ((ω : K) + (b₀ : K) / (q : K)) := by
      push_cast; field_simp [hq_ne]; ring
    rw [hdecomp, map_mul]
    calc w (q : K) * w ((ω : K) + (b₀ : K) / (q : K))
        < w (q : K) * (A_lat + 1) := mul_lt_mul_of_pos_left hω_lt hqw_pos
      _ < ε * (A_lat + 1) := mul_lt_mul_of_pos_right hqw_lt hA1_pos
      _ = δ := div_mul_cancel₀ δ hA1_pos.ne'

end Approximation

/-! ### 2. Archimedean splitting invariants and real positivity of reduced norms -/

section ArchimedeanPositivity

private theorem exists_mul_self_quaternion_real (q : ℍ[ℝ]) : ∃ s : ℍ[ℝ], s * s = q := by
  by_cases him : q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0
  · obtain ⟨hb, hc, hd⟩ := him
    rcases le_or_gt 0 q.re with ha | ha
    · refine ⟨⟨Real.sqrt q.re, 0, 0, 0⟩, ?_⟩
      ext <;> simp [hb, hc, hd, Real.mul_self_sqrt ha]
    · refine ⟨⟨0, Real.sqrt (-q.re), 0, 0⟩, ?_⟩
      ext <;> simp [hb, hc, hd, Real.mul_self_sqrt (neg_nonneg.mpr ha.le)]
  · have him_pos : 0 < q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      by_contra hle
      exact him ⟨by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
        by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
        by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]⟩
    let n : ℝ := Real.sqrt (q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2))
    have hn_sq : n ^ 2 = q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) :=
      Real.sq_sqrt (by positivity)
    have hn_nonneg : 0 ≤ n := Real.sqrt_nonneg _
    have hn_gt_neg : -q.re < n := by
      by_cases hr : 0 ≤ -q.re
      · have : (-q.re) ^ 2 < n ^ 2 := by linarith
        nlinarith
      · linarith
    have hu_sq_pos : 0 < (n + q.re) / 2 := by linarith
    let u : ℝ := Real.sqrt ((n + q.re) / 2)
    have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr hu_sq_pos).ne'
    have hu_sq : u ^ 2 = (n + q.re) / 2 := Real.sq_sqrt hu_sq_pos.le
    refine ⟨⟨u, q.imI / (2 * u), q.imJ / (2 * u), q.imK / (2 * u)⟩, ?_⟩
    have him_eq : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 2 * u ^ 2 * (n - q.re) := by
      rw [hu_sq]; linarith
    ext
    · simp only [_root_.QuaternionAlgebra.re_mul, zero_mul, neg_mul, one_mul, add_zero,
        sub_neg_eq_add]
      field_simp [hu_ne]; nlinarith [him_eq, hu_sq]
    · simp only [_root_.QuaternionAlgebra.imI_mul]; field_simp [hu_ne]; ring
    · simp only [_root_.QuaternionAlgebra.imJ_mul]; field_simp [hu_ne]; ring
    · simp only [_root_.QuaternionAlgebra.imK_mul]; field_simp [hu_ne]; ring

private theorem transvection_isUnit_and_reducedNorm_pos {r : ℕ} [NeZero r] {i j : Fin r}
    (hij : i ≠ j) (c : ℍ[ℝ]) :
    IsUnit (1 + Matrix.single i j c : Matrix (Fin r) (Fin r) ℍ[ℝ]) ∧
      0 < reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) (1 + Matrix.single i j c) := by
  have hmul_zero (a b : ℍ[ℝ]) :
      (Matrix.single i j a : Matrix (Fin r) (Fin r) ℍ[ℝ]) * Matrix.single i j b = 0 := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : i = u ∧ j = x
    · obtain ⟨_, rfl⟩ := h1; simp [hij]
    · simp [h1]
  have hmul_trans (a b : ℍ[ℝ]) :
      (1 + Matrix.single i j a : Matrix (Fin r) (Fin r) ℍ[ℝ]) * (1 + Matrix.single i j b) =
        1 + Matrix.single i j (a + b) := by
    rw [add_mul, one_mul, mul_add, mul_one, hmul_zero, add_zero, add_assoc,
      add_comm (Matrix.single i j b), Matrix.single_add]
  have hunit : IsUnit (1 + Matrix.single i j c : Matrix (Fin r) (Fin r) ℍ[ℝ]) := by
    refine ⟨⟨1 + Matrix.single i j c, 1 + Matrix.single i j (-c), ?_, ?_⟩, rfl⟩
    · rw [hmul_trans, add_neg_cancel, Matrix.single_zero, add_zero]
    · rw [hmul_trans, neg_add_cancel, Matrix.single_zero, add_zero]
  have hsq : (1 + Matrix.single i j ((2⁻¹ : ℝ) • c) : Matrix (Fin r) (Fin r) ℍ[ℝ]) *
      (1 + Matrix.single i j ((2⁻¹ : ℝ) • c)) = 1 + Matrix.single i j c := by
    rw [hmul_trans, ← add_smul]; norm_num
  have hne : reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) (1 + Matrix.single i j c) ≠ 0 :=
    (isUnit_iff_reducedNorm_ne_zero ℝ _).mp hunit
  have hnonneg : 0 ≤ reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) (1 + Matrix.single i j c) := by
    rw [← hsq, map_mul]; exact mul_self_nonneg _
  exact ⟨hunit, lt_of_le_of_ne hnonneg hne.symm⟩

private theorem clear_col_below {r k : ℕ} [NeZero r] {k' : Fin r} (hk' : k'.1 = k)
    (S : Finset (Fin r)) (hS : ∀ i ∈ S, k < i.1)
    (M : Matrix (Fin r) (Fin r) ℍ[ℝ]) (hM_unit : IsUnit M) (ha : M k' k' ≠ 0)
    (hprev : ∀ i : Fin r, i.1 < k → ∀ j : Fin r, j ≠ i → M i j = 0 ∧ M j i = 0) :
    ∃ (M' : Matrix (Fin r) (Fin r) ℍ[ℝ]) (p : ℝ),
      IsUnit M' ∧ 0 < p ∧
      reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) M' =
        p * reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) M ∧
      M' k' = M k' ∧
      (∀ i ∈ S, M' i k' = 0) ∧
      ∀ i : Fin r, i.1 < k → ∀ j : Fin r, j ≠ i → M' i j = 0 ∧ M' j i = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨M, 1, hM_unit, one_pos, (one_mul _).symm, rfl, by simp, hprev⟩
  | insert i₀ S hi₀ ih =>
    have hi₀_gt : k < i₀.1 := hS i₀ (Finset.mem_insert_self i₀ S)
    obtain ⟨M₁, p₁, hM₁_u, hp₁, hn₁, hrow₁, hzero₁, hprev₁⟩ :=
      ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hi₀_ne_k' : i₀ ≠ k' := fun h ↦ by omega
    have ha₁ : M₁ k' k' ≠ 0 := by rwa [congrFun hrow₁ k']
    let c : ℍ[ℝ] := -(M₁ i₀ k') * (M₁ k' k')⁻¹
    let T : Matrix (Fin r) (Fin r) ℍ[ℝ] := 1 + Matrix.single i₀ k' c
    obtain ⟨hTu, hTp⟩ := transvection_isUnit_and_reducedNorm_pos hi₀_ne_k' c
    let M₂ := T * M₁
    have hentry (u v : Fin r) : M₂ u v = M₁ u v + if u = i₀ then c * M₁ k' v else 0 := by
      simp only [M₂, T, Matrix.add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
        Matrix.single_apply]
      congr 1
      by_cases hu : u = i₀
      · subst hu
        rw [ite_eq_left rfl, Finset.sum_eq_single k']
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      · rw [ite_eq_right hu]; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hu]
    refine ⟨M₂, reducedNorm ℝ _ T * p₁, hTu.mul hM₁_u, mul_pos hTp hp₁, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, hn₁, mul_assoc]
    · funext v; rw [hentry k' v, ite_eq_right hi₀_ne_k'.symm, add_zero]; exact congrFun hrow₁ v
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi_eq | hiS
      · rw [hi_eq, hentry i₀ k', ite_eq_left rfl]
        simp [c, mul_assoc, inv_mul_cancel₀ ha₁]
      · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS)
        rw [hentry i k', ite_eq_right hne, add_zero]; exact hzero₁ i hiS
    · intro i hik j hij
      have hi_ne_i₀ : i ≠ i₀ := fun h ↦ by omega
      have hik' : k' ≠ i := fun h ↦ by omega
      refine ⟨?_, ?_⟩
      · rw [hentry i j, ite_eq_right hi_ne_i₀, add_zero]; exact (hprev₁ i hik j hij).1
      · rw [hentry j i, (hprev₁ i hik k' hik').2, mul_zero, ite_self, add_zero]
        exact (hprev₁ i hik j hij).2

private theorem clear_row_right {r : ℕ} [NeZero r] (k' : Fin r)
    (S : Finset (Fin r)) (hS : k' ∉ S)
    (M : Matrix (Fin r) (Fin r) ℍ[ℝ]) (hM_unit : IsUnit M) (ha : M k' k' ≠ 0)
    (hcol : ∀ i : Fin r, i ≠ k' → M i k' = 0) :
    ∃ (M' : Matrix (Fin r) (Fin r) ℍ[ℝ]) (p : ℝ),
      IsUnit M' ∧ 0 < p ∧
      reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) M' =
        p * reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) M ∧
      (∀ i : Fin r, i ≠ k' → M' i = M i) ∧
      M' k' k' = M k' k' ∧
      (∀ j : Fin r, j ∉ S → M' k' j = M k' j) ∧
      ∀ j ∈ S, M' k' j = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨M, 1, hM_unit, one_pos, (one_mul _).symm, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, by simp⟩
  | insert j₀ S hj₀ ih =>
    have hk'_ne_j₀ : k' ≠ j₀ := fun h ↦ hS (h ▸ Finset.mem_insert_self j₀ S)
    obtain ⟨M₁, p₁, hM₁_u, hp₁, hn₁, hrows₁, hkk₁, hkeep₁, hzero₁⟩ :=
      ih fun h ↦ hS (Finset.mem_insert_of_mem h)
    have ha₁ : M₁ k' k' ≠ 0 := hkk₁ ▸ ha
    have hcol₁ : ∀ i : Fin r, i ≠ k' → M₁ i k' = 0 := fun i hi ↦ by
      rw [congrFun (hrows₁ i hi) k']; exact hcol i hi
    let c : ℍ[ℝ] := -(M₁ k' k')⁻¹ * M₁ k' j₀
    let T : Matrix (Fin r) (Fin r) ℍ[ℝ] := 1 + Matrix.single k' j₀ c
    obtain ⟨hTu, hTp⟩ := transvection_isUnit_and_reducedNorm_pos hk'_ne_j₀ c
    let M₂ := M₁ * T
    have hentry (u v : Fin r) : M₂ u v = M₁ u v + if v = j₀ then M₁ u k' * c else 0 := by
      simp only [M₂, T, Matrix.mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
        Matrix.single_apply]
      congr 1
      by_cases hv : v = j₀
      · subst hv
        rw [ite_eq_left rfl, Finset.sum_eq_single k']
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      · rw [ite_eq_right hv]; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hv]
    refine ⟨M₂, p₁ * reducedNorm ℝ _ T, hM₁_u.mul hTu, mul_pos hp₁ hTp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, hn₁]; ring
    · intro i hi; funext v
      rw [hentry i v, hcol₁ i hi, zero_mul, ite_self, add_zero]
      exact congrFun (hrows₁ i hi) v
    · rw [hentry k' k', ite_eq_right hk'_ne_j₀, add_zero, hkk₁]
    · intro j hj
      have hj_ne : j ≠ j₀ := fun h ↦ hj (h ▸ Finset.mem_insert_self j₀ S)
      have hj_notS : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [hentry k' j, ite_eq_right hj_ne, add_zero, hkeep₁ j hj_notS]
    · intro j hj
      rcases Finset.mem_insert.mp hj with hj_eq | hjS
      · rw [hj_eq, hentry k' j₀, ite_eq_left rfl]
        simp [c, ← mul_assoc, mul_inv_cancel₀ ha₁]
      · have hj_ne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjS)
        rw [hentry k' j, ite_eq_right hj_ne, add_zero, hzero₁ j hjS]

private theorem reducedNorm_matrix_quaternion_real_nonneg {r : ℕ} [NeZero r]
    (M : Matrix (Fin r) (Fin r) ℍ[ℝ]) :
    0 ≤ reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) M := by
  classical
  by_cases hM_unit : IsUnit M
  · suffices ∀ (d k : ℕ), k ≤ r → r - k = d → ∀ N : Matrix (Fin r) (Fin r) ℍ[ℝ], IsUnit N →
        (∀ i : Fin r, i.1 < k → ∀ j : Fin r, j ≠ i → N i j = 0 ∧ N j i = 0) →
        0 ≤ reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) N by
      exact this r 0 (Nat.zero_le r) (Nat.sub_zero r) M hM_unit
        (fun i hi ↦ absurd hi (Nat.not_lt_zero _))
    intro d
    induction d with
    | zero =>
      intro k hk hsub N _ hprev
      have hkr : k = r := by omega
      have hdiag : N = Matrix.diagonal fun i ↦ N i i := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · rw [Matrix.diagonal_apply_ne _ hij]; exact (hprev i (hkr ▸ i.2) j (Ne.symm hij)).1
      choose s hs using fun i : Fin r ↦ exists_mul_self_quaternion_real (N i i)
      have hsq : Matrix.diagonal (fun i ↦ N i i) = Matrix.diagonal s * Matrix.diagonal s := by
        rw [Matrix.diagonal_mul_diagonal]
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [hs i]
        · simp [hij]
      rw [hdiag, hsq, map_mul]; exact mul_self_nonneg _
    | succ d ih =>
      intro k hk hsub N hNu hprev
      have hlt : k < r := by omega
      let k' : Fin r := ⟨k, hlt⟩
      have hcol_nz : ∃ i₀ : Fin r, N i₀ k' ≠ 0 := by
        obtain ⟨uN, huN⟩ := hNu
        by_contra hall; push Not at hall
        have h1 : ((↑uN⁻¹ : Matrix (Fin r) (Fin r) ℍ[ℝ]) * N) k' k' = 1 := by
          rw [← huN, Units.inv_mul]; simp
        simp only [Matrix.mul_apply, hall, mul_zero, Finset.sum_const_zero, zero_ne_one] at h1
      obtain ⟨i₀, hi₀_nz⟩ := hcol_nz
      have hi₀_ge : k ≤ i₀.1 := by
        by_contra hlt_i₀; push Not at hlt_i₀
        have hk'_ne : k' ≠ i₀ := fun h ↦ by have : k = i₀.1 := congrArg Fin.val h; omega
        exact hi₀_nz (hprev i₀ hlt_i₀ k' hk'_ne).1
      have hstep1 : ∃ (N₁ : Matrix (Fin r) (Fin r) ℍ[ℝ]) (p₁ : ℝ), IsUnit N₁ ∧ 0 < p₁ ∧
          reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) N₁ =
            p₁ * reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) N ∧
          N₁ k' k' ≠ 0 ∧
          ∀ i : Fin r, i.1 < k → ∀ j : Fin r, j ≠ i → N₁ i j = 0 ∧ N₁ j i = 0 := by
        by_cases hkk : N k' k' ≠ 0
        · exact ⟨N, 1, hNu, one_pos, (one_mul _).symm, hkk, hprev⟩
        · push Not at hkk
          have hk'_ne_i₀ : k' ≠ i₀ := fun h ↦ hi₀_nz (h ▸ hkk)
          let T : Matrix (Fin r) (Fin r) ℍ[ℝ] := 1 + Matrix.single k' i₀ 1
          obtain ⟨hTu, hTp⟩ := transvection_isUnit_and_reducedNorm_pos hk'_ne_i₀ 1
          let N₁ : Matrix (Fin r) (Fin r) ℍ[ℝ] := T * N
          have hentry (u v : Fin r) : N₁ u v = N u v + if u = k' then N i₀ v else 0 := by
            simp only [N₁, T, Matrix.add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
              Matrix.single_apply]
            congr 1
            by_cases hu : u = k'
            · subst hu
              rw [ite_eq_left rfl, Finset.sum_eq_single i₀]
              · simp
              · intro b _ hb; simp [hb.symm]
              · simp
            · rw [ite_eq_right hu]; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hu]
          refine ⟨N₁, reducedNorm ℝ _ T, hTu.mul hNu, hTp, map_mul _ T N, ?_, ?_⟩
          · rw [hentry k' k', ite_eq_left rfl, hkk, zero_add]; exact hi₀_nz
          · intro i hik j hij
            have hi_ne_k' : i ≠ k' := fun h ↦ by have : i.1 = k := congrArg Fin.val h; omega
            have hi₀_ne_i : i₀ ≠ i := fun h ↦ by omega
            refine ⟨?_, ?_⟩
            · rw [hentry i j, ite_eq_right hi_ne_k', add_zero]; exact (hprev i hik j hij).1
            · rw [hentry j i, (hprev i hik i₀ hi₀_ne_i).2, ite_self, add_zero]
              exact (hprev i hik j hij).2
      obtain ⟨N₁, p₁, hN₁u, hp₁, hn₁, ha₁, hprev₁⟩ := hstep1
      let S_gt : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ k < i.1
      obtain ⟨N₂, p₂, hN₂u, hp₂, hn₂, hrow₂, hzero₂, hprev₂⟩ :=
        clear_col_below (k' := k') rfl S_gt (fun i hi ↦ (Finset.mem_filter.mp hi).2) N₁ hN₁u ha₁
          hprev₁
      have ha₂ : N₂ k' k' ≠ 0 := by rwa [congrFun hrow₂ k']
      have hcol₂ : ∀ i : Fin r, i ≠ k' → N₂ i k' = 0 := fun i hi ↦ by
        rcases lt_trichotomy i.1 k with hik | hik | hik
        · exact (hprev₂ i hik k' hi.symm).1
        · exact absurd (Fin.ext hik) hi
        · exact hzero₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)
      have hk'_not_Sgt : k' ∉ S_gt := fun h ↦ (lt_irrefl k) (Finset.mem_filter.mp h).2
      obtain ⟨N₃, p₃, hN₃u, hp₃, hn₃, hrows₃, _, hkeep₃, hzero₃⟩ :=
        clear_row_right k' S_gt hk'_not_Sgt N₂ hN₂u ha₂ hcol₂
      have hprev₃ : ∀ i : Fin r, i.1 < k + 1 → ∀ j : Fin r, j ≠ i →
          N₃ i j = 0 ∧ N₃ j i = 0 := by
        intro i hi_lt j hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hik | hik
        · have hi_ne_k' : i ≠ k' := fun h ↦ by have : i.1 = k := congrArg Fin.val h; omega
          refine ⟨?_, ?_⟩
          · rw [congrFun (hrows₃ i hi_ne_k') j]; exact (hprev₂ i hik j hij).1
          · by_cases hjk' : j = k'
            · subst hjk'
              have hi_not_Sgt : i ∉ S_gt := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
              rw [hkeep₃ i hi_not_Sgt]; exact (hprev₂ i hik k' hi_ne_k'.symm).2
            · rw [congrFun (hrows₃ j hjk') i]; exact (hprev₂ i hik j hij).2
        · have hik' : i = k' := Fin.ext hik
          subst hik'
          refine ⟨?_, ?_⟩
          · rcases lt_trichotomy j.1 k with hjk | hjk | hjk
            · have hj_not_Sgt : j ∉ S_gt := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
              rw [hkeep₃ j hj_not_Sgt]; exact (hprev₂ j hjk k' hij.symm).2
            · exact absurd (Fin.ext hjk) hij
            · exact hzero₃ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
          · rw [congrFun (hrows₃ j hij) k']; exact hcol₂ j hij
      have hN₃_nonneg := ih (k + 1) (by omega) (by omega) N₃ hN₃u hprev₃
      have hrel : reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) N₃ =
          (p₃ * p₂ * p₁) * reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) N := by
        rw [hn₃, hn₂, hn₁]; ring
      have hp_pos : 0 < p₃ * p₂ * p₁ := mul_pos (mul_pos hp₃ hp₂) hp₁
      nlinarith
  · rw [((not_iff_comm.mp (isUnit_iff_reducedNorm_ne_zero ℝ M).symm).mp hM_unit)]

/-- **Archimedean Hasse-invariant splitting criterion**: at any infinite place `w` of `K`,
`infiniteInvAt K w` vanishes on `[A]` if and only if `w.Completion` splits `A`. -/
theorem infiniteInvAt_mk_eq_zero_iff_isSplittingField (K : Type) [Field K]
    (w : InfinitePlace K) (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] :
    infiniteInvAt K w (Additive.ofMul (BrauerGroup.mk (CSA.of K A))) = 0 ↔
      IsSplittingField K A w.Completion := by
  rw [infiniteInvAt_ofMul_eq_zero_iff, ← MonoidHom.mem_ker,
    mk_mem_ker_baseChange_iff_isSplittingField]

/-- **Nonarchimedean Hasse-invariant splitting criterion**: at any finite place `v` of `K`,
`finiteInvAt K v` vanishes on `[A]` if and only if `v.adicCompletion K` splits `A`. -/
theorem finiteInvAt_mk_eq_zero_iff_isSplittingField (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] :
    finiteInvAt K v (Additive.ofMul (BrauerGroup.mk (CSA.of K A))) = 0 ↔
      IsSplittingField K A (v.adicCompletion K) := by
  rw [finiteInvAt_ofMul_eq_zero_iff, ← MonoidHom.mem_ker,
    mk_mem_ker_baseChange_iff_isSplittingField]

/-- **Real nonnegativity of reduced norms at ramified real places**: if `w` is a real infinite place
of `K` at which `w.Completion` does not split `A`, then `0 ≤ σ_w (reducedNorm K A x)` for every
`x : A`. -/
theorem reducedNorm_nonneg_of_not_isSplittingField_real (K : Type) [Field K]
    {w : InfinitePlace K} (hw : w.IsReal) (A : Type) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hnsplit : ¬ IsSplittingField K A w.Completion) (x : A) :
    0 ≤ w.embedding_of_isReal hw (reducedNorm K A x) := by
  classical
  have hne1_w : baseChange K w.Completion (BrauerGroup.mk (CSA.of K A)) ≠ 1 :=
    fun h1 ↦ hnsplit ((mk_mem_ker_baseChange_iff_isSplittingField K w.Completion).mp h1)
  let e : w.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let _ : _root_.Algebra w.Completion ℝ := e.toRingHom.toAlgebra
  let _ : _root_.Module w.Completion ℝ := _root_.Algebra.toModule
  let _ : SMul w.Completion ℝ := _root_.Algebra.toSMul
  let _ : _root_.Algebra ℝ w.Completion := e.symm.toRingHom.toAlgebra
  let _ : _root_.Module ℝ w.Completion := _root_.Algebra.toModule
  let _ : SMul ℝ w.Completion := _root_.Algebra.toSMul
  have _ : IsScalarTower w.Completion ℝ w.Completion :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (e.symm_apply_apply z).symm
  have _ : IsScalarTower ℝ w.Completion ℝ :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (e.apply_symm_apply z).symm
  let _ : _root_.Algebra K ℝ := (w.embedding_of_isReal hw).toAlgebra
  let _ : _root_.Module K ℝ := _root_.Algebra.toModule
  let _ : SMul K ℝ := _root_.Algebra.toSMul
  have _ : IsScalarTower K w.Completion ℝ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    symm
    rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
      _root_.Algebra.algebraMap_self_apply]
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (WithAbs.toAbs w.1 c : w.Completion) = _
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]; rfl
  let yH : BrauerGroup w.Completion := baseChange ℝ w.Completion (BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]))
  have hyH_map : baseChange w.Completion ℝ yH = BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) := by
    have hcomp := DFunLike.congr_fun (baseChange_comp ℝ w.Completion ℝ)
      (BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]))
    simp only [MonoidHom.comp_apply, baseChange_self, MonoidHom.id_apply] at hcomp
    exact hcomp
  have hyH_ne1 : yH ≠ 1 := fun h1 ↦ by
    have hidx := PaperLib.BrauerGroup.index_mk_real_quaternion
    rw [← hyH_map, h1, map_one, PaperLib.BrauerGroup.index_one] at hidx
    norm_num at hidx
  have heq_w : baseChange K w.Completion (BrauerGroup.mk (CSA.of K A)) = yH := by
    apply Additive.ofMul.injective
    apply archimedeanInv_injective w
    rw [archimedeanInv_apply_eq_ite, archimedeanInv_apply_eq_ite,
      ite_eq_right (ofMul_eq_zero.not.mpr hne1_w), ite_eq_right (ofMul_eq_zero.not.mpr hyH_ne1)]
  have heq_R : BrauerGroup.mk (CSA.of ℝ (ℝ ⊗[K] A)) = BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) := by
    have h1 := baseChange_mk K ℝ (CSA.of K A)
    have hcomp := DFunLike.congr_fun (baseChange_comp K w.Completion ℝ)
      (BrauerGroup.mk (CSA.of K A))
    rw [← h1, ← hcomp, MonoidHom.comp_apply, heq_w, hyH_map]
  obtain ⟨r, hr, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨eMat⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℝ (ℝ ⊗[K] A)
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin; let _ := hr
  have hmk_D : BrauerGroup.mk (CSA.of ℝ D) = BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) := by
    have hm1 : BrauerGroup.mk (CSA.of ℝ (ℝ ⊗[K] A)) = BrauerGroup.mk (CSA.matrix (CSA.of ℝ D) r) :=
      mk_eq_mk_of_algEquiv eMat
    rw [mk_matrix (K := ℝ) (CSA.of ℝ D) r] at hm1
    exact hm1.symm.trans heq_R
  obtain ⟨eDH⟩ := nonempty_algEquiv_of_mk_eq_mk hmk_D
  let Φ : ℝ ⊗[K] A ≃ₐ[ℝ] Matrix (Fin r) (Fin r) ℍ[ℝ] := eMat.trans eDH.mapMatrix
  have hnorm_eq : w.embedding_of_isReal hw (reducedNorm K A x) =
      reducedNorm ℝ (Matrix (Fin r) (Fin r) ℍ[ℝ]) (Φ (1 ⊗ₜ[K] x)) := by
    change algebraMap K ℝ (reducedNorm K A x) = _
    rw [← reducedNorm_includeRight K ℝ x, ← reducedNorm_algEquiv ℝ Φ (1 ⊗ₜ[K] x)]
  rw [hnorm_eq]
  exact reducedNorm_matrix_quaternion_real_nonneg (Φ (1 ⊗ₜ[K] x))

/-- **Strict real positivity of reduced norms of units at ramified real places**: if `w` is a real
infinite place of `K` at which `w.Completion` does not split `A`, and `reducedNorm K A x ≠ 0`
(equivalently `IsUnit x`), then `0 < σ_w (reducedNorm K A x)`. -/
theorem reducedNorm_pos_of_not_isSplittingField_real (K : Type) [Field K]
    {w : InfinitePlace K} (hw : w.IsReal) (A : Type) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hnsplit : ¬ IsSplittingField K A w.Completion) {x : A}
    (hx : reducedNorm K A x ≠ 0) :
    0 < w.embedding_of_isReal hw (reducedNorm K A x) :=
  lt_of_le_of_ne (reducedNorm_nonneg_of_not_isSplittingField_real K hw A hnsplit x)
    ((map_ne_zero_iff (w.embedding_of_isReal hw) (w.embedding_of_isReal hw).injective).mpr hx).symm

end ArchimedeanPositivity

/-! ### 3. The Hasse–Maass–Schilling reduced norm theorem -/

section HasseMaassSchilling

private theorem eval_pos_of_even_of_small_coeffs {n : ℕ} (heven : Even n) (hn2 : 2 ≤ n)
    {m_w : ℝ} (hm_pos : 0 < m_w) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Ico 1 n, |c i| ≤ min 1 m_w / (2 * (n : ℝ))) (t : ℝ) :
    0 < t ^ n + (∑ i ∈ Finset.Ico 1 n, c i * t ^ i) + m_w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hcard : ((Finset.Ico 1 n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le n 1
  rcases le_or_gt |t| 1 with ht1 | ht1
  · have hsum_abs : |∑ i ∈ Finset.Ico 1 n, c i * t ^ i| ≤ m_w / 2 := by
      calc |∑ i ∈ Finset.Ico 1 n, c i * t ^ i|
          ≤ ∑ i ∈ Finset.Ico 1 n, |c i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Ico 1 n, (m_w / (2 * (n : ℝ))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul, abs_pow]
            have hpow : |t| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
            have hci : |c i| ≤ m_w / (2 * (n : ℝ)) :=
              (hc i hi).trans (div_le_div_of_nonneg_right (min_le_right 1 m_w) h2n_pos.le)
            nlinarith [abs_nonneg (c i)]
        _ = ((Finset.Ico 1 n).card : ℝ) * (m_w / (2 * (n : ℝ))) := by simp
        _ ≤ (n : ℝ) * (m_w / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = m_w / 2 := by field_simp [hn_pos.ne']
    linarith [heven.pow_nonneg t, neg_le_of_abs_le hsum_abs]
  · have htn_eq : |t| ^ n = t ^ n := by rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg t)]
    have htn_pos : 0 < t ^ n := by rw [← htn_eq]; exact pow_pos (by linarith) n
    have hsum_abs : |∑ i ∈ Finset.Ico 1 n, c i * t ^ i| ≤ t ^ n / 2 := by
      calc |∑ i ∈ Finset.Ico 1 n, c i * t ^ i|
          ≤ ∑ i ∈ Finset.Ico 1 n, |c i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Ico 1 n, (1 / (2 * (n : ℝ))) * |t| ^ n := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul, abs_pow]
            have hpow : |t| ^ i ≤ |t| ^ n := pow_le_pow_right₀ ht1.le (Finset.mem_Ico.mp hi).2.le
            have hci : |c i| ≤ 1 / (2 * (n : ℝ)) :=
              (hc i hi).trans (div_le_div_of_nonneg_right (min_le_left 1 m_w) h2n_pos.le)
            exact mul_le_mul hci hpow (pow_nonneg (abs_nonneg t) i) (by positivity)
        _ = ((Finset.Ico 1 n).card : ℝ) * ((1 / (2 * (n : ℝ))) * t ^ n) := by simp [htn_eq]
        _ ≤ (n : ℝ) * ((1 / (2 * (n : ℝ))) * t ^ n) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = t ^ n / 2 := by field_simp [hn_pos.ne']
    linarith [neg_le_of_abs_le hsum_abs]

private theorem isSplittingField_adjoinRoot_of_local (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A]
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ClassFieldTheory.brauerSupport K
      (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K A)))) ⊆ S)
    {g : K[X]} (hg_mon : g.Monic) (hg_deg : g.natDegree = deg K A) (hg_irr : Irreducible g)
    (hg_fin : ∀ v ∈ S, Irreducible (g.map (algebraMap K (v.adicCompletion K))))
    (hg_inf : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      ¬ IsSplittingField K A w.Completion →
        ∀ t : ℝ, (g.map (w.embedding_of_isReal hw)).eval t ≠ 0) :
    let _ : Fact (Irreducible g) := ⟨hg_irr⟩
    IsSplittingField K A (AdjoinRoot g) := by
  classical
  let _ : Fact (Irreducible g) := ⟨hg_irr⟩
  let L := AdjoinRoot g
  have _ : FiniteDimensional K L := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite K L
  rw [← mk_mem_ker_baseChange_iff_isSplittingField, MonoidHom.mem_ker,
    baseChange_eq_one_iff_forall_places K L (BrauerGroup.mk (CSA.of K A))]
  refine ⟨fun v u _ ↦ ?_, fun w u _ hw hram ↦ ?_⟩
  · by_cases hv : v ∈ S
    · let F := v.adicCompletion K; let E := u.adicCompletion L
      let β : E := algebraMap L E (AdjoinRoot.root g)
      have haeval : aeval β (g.map (algebraMap K F)) = 0 := by
        dsimp [β]
        rw [aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq K F E,
          IsScalarTower.algebraMap_eq K L E, ← Polynomial.eval₂_map]
        have hroot := Polynomial.hom_eval₂ (g.map (algebraMap K L)) (RingHom.id L)
          (algebraMap L E) (AdjoinRoot.root g)
        rw [RingHom.comp_id] at hroot
        rw [← hroot, Polynomial.eval₂_map, RingHom.id_comp,
          show eval₂ (algebraMap K L) (AdjoinRoot.root g) g = 0 from AdjoinRoot.eval₂_root g,
          map_zero]
      have hmin : minpoly F β = g.map (algebraMap K F) :=
        (minpoly.eq_of_irreducible_of_monic (hg_fin v hv) haeval (hg_mon.map _)).symm
      have hdegβ : finrank F F⟮β⟯ = deg K A := by
        rw [_root_.IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin,
          hg_mon.natDegree_map, hg_deg]
      have hdvd_deg :
          PaperLib.BrauerGroup.index (baseChange K F (BrauerGroup.mk (CSA.of K A))) ∣ deg K A :=
        by
        rw [baseChange_mk, PaperLib.BrauerGroup.index_mk, ← deg_baseChange K F A]
        exact index_dvd_deg F (F ⊗[K] A)
      exact hdvd_deg.trans ⟨finrank F⟮β⟯ E, by rw [← hdegβ, finrank_mul_finrank F F⟮β⟯ E]⟩
    · have hv0 : finiteInvAt K v (Additive.ofMul (BrauerGroup.mk (CSA.of K A))) = 0 := by
        rw [finiteInvAt_apply]
        exact ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K fun hm ↦ hv (hS hm)
      rw [(finiteInvAt_ofMul_eq_zero_iff K v _).mp hv0, PaperLib.BrauerGroup.index_one]
      exact one_dvd _
  · rcases u.isReal_or_isComplex with hu | hu
    · exfalso
      have hnsplit : ¬ IsSplittingField K A w.Completion := by
        rwa [← infiniteInvAt_mk_eq_zero_iff_isSplittingField]
      have hcomap : u.comap (algebraMap K L) = w := InfinitePlace.LiesOver.comap_eq u w
      have hcomp_emb : (u.embedding_of_isReal hu).comp (algebraMap K L) =
          w.embedding_of_isReal hw := by
        ext c; subst hcomap
        rw [RingHom.comp_apply, InfinitePlace.embedding_of_isReal_comap, RingHom.comp_apply]
      let t : ℝ := u.embedding_of_isReal hu (AdjoinRoot.root g)
      have heval0 : (g.map (w.embedding_of_isReal hw)).eval t = 0 := by
        dsimp [t]
        rw [← hcomp_emb, ← Polynomial.map_map, Polynomial.eval_map]
        have hroot := Polynomial.hom_eval₂ (g.map (algebraMap K L)) (RingHom.id L)
          (u.embedding_of_isReal hu) (AdjoinRoot.root g)
        rw [RingHom.comp_id] at hroot
        rw [← hroot, Polynomial.eval₂_map, RingHom.id_comp,
          show eval₂ (algebraMap K L) (AdjoinRoot.root g) g = 0 from AdjoinRoot.eval₂_root g,
          map_zero]
      exact hg_inf w hw hnsplit t heval0
    · exact hu

private theorem reducedNorm_adjoinRoot_eq (K : Type) [Field K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] {m : K} {g : K[X]}
    (hg_mon : g.Monic) (hg_deg : g.natDegree = deg K A) (hg_c0 : g.coeff 0 = (-1) ^ deg K A * m)
    (hg_irr : Irreducible g)
    (hsplit : let _ : Fact (Irreducible g) := ⟨hg_irr⟩; IsSplittingField K A (AdjoinRoot g)) :
    let _ : Fact (Irreducible g) := ⟨hg_irr⟩
    ∃ ι : AdjoinRoot g →ₐ[K] A, reducedNorm K A (ι (AdjoinRoot.root g)) = m := by
  let _ : Fact (Irreducible g) := ⟨hg_irr⟩
  let L := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
  have hfinL : finrank K L = deg K A := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hg_deg]
  have _ : FiniteDimensional K L := pb.finite
  obtain ⟨ι⟩ := nonempty_algHom_of_finrank_eq_deg_of_isSplittingField K L A hfinL hsplit
  refine ⟨ι, ?_⟩
  rw [reducedNorm_algHom_maximalSubfield K ι hfinL (AdjoinRoot.root g)]
  have hpb_gen : pb.gen = AdjoinRoot.root g := AdjoinRoot.powerBasis_gen hg_irr.ne_zero
  have hpb_dim : pb.dim = deg K A := by rw [AdjoinRoot.powerBasis_dim, hg_deg]
  have hmin : minpoly K (AdjoinRoot.root g) = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root g) hg_mon).symm
  have hnorm_pb := _root_.Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [hpb_gen, hpb_dim, hmin, hg_c0] at hnorm_pb
  rw [hnorm_pb, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private noncomputable def mkMonicPoly {R : Type*} [CommRing R] (n : ℕ) (b : ℕ → R) (c₀ : R) :
    R[X] :=
  X ^ n + (∑ i ∈ Finset.Ico 1 n, C (b i) * X ^ i) + C c₀

private theorem sum_coeff_eq {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, Finset.sum_insert ha, ih]

private theorem mkMonicPoly_coeff {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (b : ℕ → R) (c₀ : R) :
    (mkMonicPoly n b c₀).coeff n = 1 ∧
      (∀ j : ℕ, n < j → (mkMonicPoly n b c₀).coeff j = 0) ∧
      (mkMonicPoly n b c₀).coeff 0 = c₀ ∧
      ∀ i ∈ Finset.Ico 1 n, (mkMonicPoly n b c₀).coeff i = b i := by
  have hsum_ge (j : ℕ) (hj : n ≤ j) :
      (∑ i ∈ Finset.Ico 1 n, C (b i) * X ^ i : R[X]).coeff j = 0 := by
    rw [sum_coeff_eq]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := by have := (Finset.mem_Ico.mp hi).2; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij.symm]
  refine ⟨?_, fun j hj ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_add, hsum_ge n le_rfl]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, show n ≠ 0 by omega]
  · rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_add, hsum_ge j hj.le]
    simp [Polynomial.coeff_X_pow, hj.ne', Polynomial.coeff_C, show j ≠ 0 by omega]
  · have hsum0 : (∑ i ∈ Finset.Ico 1 n, C (b i) * X ^ i : R[X]).coeff 0 = 0 := by
      rw [sum_coeff_eq]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [Polynomial.coeff_X_pow, hi0.symm]
    rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_add, hsum0]
    simp [Polynomial.coeff_X_pow, show 0 ≠ n by omega]
  · obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
    have hsum_i : (∑ k ∈ Finset.Ico 1 n, C (b k) * X ^ k : R[X]).coeff i = b i := by
      rw [sum_coeff_eq, Finset.sum_eq_single i]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk.symm]
      · intro hnot; exact absurd hi hnot
    rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_add, hsum_i]
    simp [Polynomial.coeff_X_pow, hin.ne, Polynomial.coeff_C, show i ≠ 0 by omega]

private theorem mkMonicPoly_natDegree_and_monic {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) (b : ℕ → R) (c₀ : R) :
    (mkMonicPoly n b c₀).natDegree = n ∧ (mkMonicPoly n b c₀).Monic := by
  obtain ⟨hcn, hgt, _, _⟩ := mkMonicPoly_coeff hn b c₀
  have hdeg : (mkMonicPoly n b c₀).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt) (by rw [hcn]; exact one_ne_zero)
  exact ⟨hdeg, by rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hcn]⟩

private theorem mkMonicPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (b : ℕ → R) (c₀ : R) :
    (mkMonicPoly n b c₀).map f = mkMonicPoly n (fun i ↦ f (b i)) (f c₀) := by
  simp [mkMonicPoly, Polynomial.map_sum]

private theorem mkMonicPoly_eval {R : Type*} [CommRing R] (n : ℕ) (b : ℕ → R) (c₀ t : R) :
    (mkMonicPoly n b c₀).eval t = t ^ n + (∑ i ∈ Finset.Ico 1 n, b i * t ^ i) + c₀ := by
  have hsum : (∑ i ∈ Finset.Ico 1 n, C (b i) * X ^ i : R[X]).eval t =
      ∑ i ∈ Finset.Ico 1 n, b i * t ^ i := by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp
  simp [mkMonicPoly, hsum]

private theorem intToLocalInt_sign_mul_ne_zero {K : Type*} [Field K] [NumberField K]
    (n : ℕ) {m₀ : 𝓞 K} (hm₀ : (m₀ : K) ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    intToLocalInt v ((-1 : 𝓞 K) ^ n * m₀) ≠ 0 := fun h0 ↦ by
  have h0v : (intToLocalInt v ((-1 : 𝓞 K) ^ n * m₀) : v.adicCompletion K) = 0 :=
    congrArg Subtype.val h0
  rw [coe_intToLocalInt, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)] at h0v
  have hcK : (((-1 : 𝓞 K) ^ n * m₀ : 𝓞 K) : K) = 0 :=
    (algebraMap K (v.adicCompletion K)).injective (h0v.trans (map_zero _).symm)
  have hmK : (-1 : K) ^ n * (m₀ : K) = 0 := by push_cast at hcK; exact hcK
  exact hm₀ ((mul_eq_zero.mp hmK).resolve_left (pow_ne_zero n (by norm_num : (-1 : K) ≠ 0)))

private theorem even_deg_of_not_isSplittingField_infinitePlace (K : Type) [Field K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] (w : InfinitePlace K) (hnsplit : ¬ IsSplittingField K A w.Completion) :
    Even (deg K A) := by
  have hidx2 :
      PaperLib.BrauerGroup.index (baseChange K w.Completion (BrauerGroup.mk (CSA.of K A))) = 2 := by
    rcases index_eq_one_or_two_of_infinitePlace w
      (baseChange K w.Completion (BrauerGroup.mk (CSA.of K A))) with h1 | h2
    · exfalso
      rw [PaperLib.BrauerGroup.index_eq_one_iff, ← MonoidHom.mem_ker,
        mk_mem_ker_baseChange_iff_isSplittingField] at h1
      exact hnsplit h1
    · exact h2
  refine even_iff_two_dvd.mpr ?_
  rw [← hidx2, baseChange_mk, PaperLib.BrauerGroup.index_mk, ← deg_baseChange K w.Completion A]
  exact index_dvd_deg w.Completion (w.Completion ⊗[K] A)

private theorem exists_reducedNorm_of_int_mem (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] {m₀ : 𝓞 K} (hm₀ : (m₀ : K) ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      ¬ IsSplittingField K A w.Completion → 0 < w.embedding_of_isReal hw (m₀ : K)) :
    ∃ x : A, reducedNorm K A x = (m₀ : K) := by
  classical
  set n := deg K A
  have hn_pos : 0 < n := deg_pos K A
  by_cases hn1 : n = 1
  · refine ⟨algebraMap K A (m₀ : K), ?_⟩
    rw [reducedNorm_algebraMap, show deg K A = 1 from hn1, pow_one]
  have hn2 : 2 ≤ n := by omega
  let S_ram := ClassFieldTheory.brauerSupport K
    (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K A))))
  let v₀ : HeightOneSpectrum (𝓞 K) := Classical.arbitrary _
  let S : Finset (HeightOneSpectrum (𝓞 K)) := insert v₀ S_ram
  let c₀ : 𝓞 K := (-1 : 𝓞 K) ^ n * m₀
  choose f_loc hf_mon hf_deg hf_c0 hf_irr using fun v : HeightOneSpectrum (𝓞 K) ↦
    exists_monic_irreducible_natDegree_eq_and_coeff_zero_eq (v.adicCompletion K) hn_pos
      (intToLocalInt_sign_mul_ne_zero n hm₀ v)
  choose T_loc hT_loc using fun v : HeightOneSpectrum (𝓞 K) ↦
    exists_irreducible_perturbation_bound (v.adicCompletion K) (f_loc v) (hf_mon v) (hf_irr v)
  let N : ℕ := S.sup T_loc + 1
  let W_ram : Finset {w : InfinitePlace K // w.IsReal} :=
    Finset.univ.filter fun w ↦ ¬ IsSplittingField K A w.1.Completion
  let m_min : ℝ := if hW : W_ram.Nonempty then
      W_ram.inf' hW fun w ↦ w.1.embedding_of_isReal w.2 (m₀ : K) else 1
  have hm_min_pos : 0 < m_min := by
    dsimp [m_min]; split_ifs with hW
    · rw [Finset.lt_inf'_iff]; exact fun w hw ↦ hpos w.1 w.2 (Finset.mem_filter.mp hw).2
    · exact one_pos
  let δ : ℝ := min 1 m_min / (2 * (n : ℝ))
  have hδ_pos : 0 < δ := div_pos (lt_min one_pos hm_min_pos) (by positivity)
  choose b hb_int hb_close hb_inf using fun i : ℕ ↦
    exists_weak_approx_finite_and_infinite K S (fun v ↦ (f_loc v).coeff i) N hδ_pos
  let g : K[X] := mkMonicPoly n b (c₀ : K)
  obtain ⟨hg_deg, hg_mon⟩ := mkMonicPoly_natDegree_and_monic hn_pos b (c₀ : K)
  obtain ⟨_, _, hg_c0, _⟩ := mkMonicPoly_coeff hn_pos b (c₀ : K)
  have hg_local_irr : ∀ v ∈ S, Irreducible (g.map (algebraMap K (v.adicCompletion K))) := by
    intro v hv
    let bv_int : ℕ → 𝒪[v.adicCompletion K] := fun i ↦
      ⟨algebraMap K (v.adicCompletion K) (b i), hb_int i v hv⟩
    let gv : 𝒪[v.adicCompletion K][X] := mkMonicPoly n bv_int (intToLocalInt v c₀)
    obtain ⟨hgv_deg, hgv_mon⟩ := mkMonicPoly_natDegree_and_monic hn_pos bv_int
      (intToLocalInt v c₀)
    obtain ⟨hgv_cn, hgv_gt, hgv_c0, hgv_ci⟩ := mkMonicPoly_coeff hn_pos bv_int
      (intToLocalInt v c₀)
    have hgv_map : gv.map (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K)) =
        g.map (algebraMap K (v.adicCompletion K)) := by
      rw [mkMonicPoly_map, show g = mkMonicPoly n b (c₀ : K) from rfl, mkMonicPoly_map]
      simp only [mkMonicPoly]; rfl
    rw [← hgv_map]
    refine hT_loc v gv hgv_mon (hgv_deg.trans (hf_deg v).symm) fun i ↦ ?_
    refine Ideal.pow_le_pow_right ((Finset.le_sup hv).trans (Nat.le_succ _)) ?_
    rcases lt_trichotomy i n with hin | rfl | hin
    · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [hgv_c0, hf_c0 v, sub_self]; exact zero_mem _
      · rw [hgv_ci i (Finset.mem_Ico.mpr ⟨hi_pos, hin⟩)]; exact hb_close i v hv
    · rw [hgv_cn, show (f_loc v).coeff n = 1 by
        rw [← hf_deg v]; exact (hf_mon v).leadingCoeff, sub_self]
      exact zero_mem _
    · rw [hgv_gt i hin, Polynomial.coeff_eq_zero_of_natDegree_lt ((hf_deg v).trans_lt hin),
        sub_self]
      exact zero_mem _
  have hg_irr : Irreducible g :=
    Polynomial.Monic.irreducible_of_irreducible_map (algebraMap K (v₀.adicCompletion K)) g hg_mon
      (hg_local_irr v₀ (Finset.mem_insert_self v₀ S_ram))
  have hg_inf : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      ¬ IsSplittingField K A w.Completion →
      ∀ t : ℝ, (g.map (w.embedding_of_isReal hw)).eval t ≠ 0 := by
    intro w hw hnsplit t
    have heven : Even n := even_deg_of_not_isSplittingField_infinitePlace K A w hnsplit
    have hc₀_real : w.embedding_of_isReal hw (c₀ : K) = w.embedding_of_isReal hw (m₀ : K) := by
      have h1 : (c₀ : K) = (-1 : K) ^ n * (m₀ : K) := by push_cast [c₀]; rfl
      rw [h1, map_mul, map_pow, map_neg, map_one, heven.neg_one_pow, one_mul]
    have hm_le : m_min ≤ w.embedding_of_isReal hw (m₀ : K) := by
      have hw_mem : (⟨w, hw⟩ : {u : InfinitePlace K // u.IsReal}) ∈ W_ram :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsplit⟩
      dsimp [m_min]; rw [dite_eq_left ⟨⟨w, hw⟩, hw_mem⟩]; exact Finset.inf'_le _ hw_mem
    have hbw_le : ∀ i ∈ Finset.Ico 1 n,
        |w.embedding_of_isReal hw (b i)| ≤
          min 1 (w.embedding_of_isReal hw (m₀ : K)) / (2 * (n : ℝ)) := fun i _ ↦ by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw (b i)]
      exact (hb_inf i w).le.trans
        (div_le_div_of_nonneg_right (min_le_min le_rfl hm_le) (by positivity))
    rw [show g = mkMonicPoly n b (c₀ : K) from rfl, mkMonicPoly_map, mkMonicPoly_eval, hc₀_real]
    exact (eval_pos_of_even_of_small_coeffs heven hn2 (hpos w hw hnsplit) hbw_le t).ne'
  have hsplit := isSplittingField_adjoinRoot_of_local K A (Finset.subset_insert v₀ S_ram)
    hg_mon hg_deg hg_irr hg_local_irr hg_inf
  have hc₀_K : (c₀ : K) = (-1) ^ deg K A * (m₀ : K) := by push_cast [c₀, n]; rfl
  obtain ⟨ι, hnorm⟩ := reducedNorm_adjoinRoot_eq K A hg_mon hg_deg (hg_c0.trans hc₀_K) hg_irr hsplit
  exact ⟨ι (AdjoinRoot.root g), hnorm⟩

/-- **Hasse–Maass–Schilling reduced norm theorem (nonzero elements)**: a nonzero element `m ∈ K` is
the reduced norm of an element of `A` if and only if `0 < σ_w(m)` at every real infinite place `w`
of `K` at which `w.Completion` does not split `A`. -/
theorem exists_reducedNorm_eq_iff_of_ne_zero (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] {m : K} (hm : m ≠ 0) :
    (∃ x : A, reducedNorm K A x = m) ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal),
        ¬ IsSplittingField K A w.Completion → 0 < w.embedding_of_isReal hw m := by
  refine ⟨fun ⟨x, hx⟩ w hw hnsplit ↦ ?_, fun hpos ↦ ?_⟩
  · rw [← hx]; exact reducedNorm_pos_of_not_isSplittingField_real K hw A hnsplit (hx ▸ hm)
  · obtain ⟨⟨a₀, s₀⟩, hm_frac⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ m
    have hs₀_ne : (s₀ : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero s₀.2
    obtain ⟨d, hd_pos, hd_mem⟩ :=
      exists_pos_nat_mem_ideal (Ideal.span_singleton_eq_bot.not.mpr hs₀_ne)
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp hd_mem
    have hd_K_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let μ₀ : 𝓞 K := a₀ * q₀
    have hdm : (d : K) * m = (μ₀ : K) := by
      have hs_eq : (d : K) = ((s₀ : 𝓞 K) : K) * (q₀ : K) := by exact_mod_cast hq₀
      have hm_mul : m * ((s₀ : 𝓞 K) : K) = (a₀ : K) := by
        dsimp only at hm_frac
        have hspec := IsLocalization.mk'_spec' K a₀ s₀
        rw [hm_frac, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap]
          at hspec
        exact (mul_comm m _).trans hspec
      calc (d : K) * m = (m * ((s₀ : 𝓞 K) : K)) * (q₀ : K) := by rw [hs_eq]; ring
        _ = (a₀ : K) * (q₀ : K) := by rw [hm_mul]
        _ = (μ₀ : K) := by push_cast [μ₀]; rfl
    let n := deg K A
    have hn_pos : 0 < n := deg_pos K A
    let m₀ : 𝓞 K := (d : 𝓞 K) ^ (n - 1) * μ₀
    have hm₀_K : (m₀ : K) = (d : K) ^ n * m := by
      have hpow : (d : K) ^ n = (d : K) ^ (n - 1) * (d : K) := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      calc (m₀ : K) = (d : K) ^ (n - 1) * ((d : K) * m) := by push_cast [m₀]; rw [hdm]
        _ = (d : K) ^ n * m := by rw [hpow]; ring
    have hm₀_ne : (m₀ : K) ≠ 0 := by rw [hm₀_K]; exact mul_ne_zero (pow_ne_zero n hd_K_ne) hm
    have hm₀_pos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
        ¬ IsSplittingField K A w.Completion → 0 < w.embedding_of_isReal hw (m₀ : K) := by
      intro w hw hnsplit
      rw [hm₀_K, map_mul, map_pow, map_natCast]
      exact mul_pos (pow_pos (by exact_mod_cast hd_pos) n) (hpos w hw hnsplit)
    obtain ⟨y, hy⟩ := exists_reducedNorm_of_int_mem K A hm₀_ne hm₀_pos
    refine ⟨((d : K)⁻¹) • y, ?_⟩
    rw [reducedNorm_smul, hy, hm₀_K, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hd_K_ne)]

/-- **Hasse–Maass–Schilling reduced norm theorem**: an arbitrary element `m ∈ K` is a reduced norm
in `A` if and only if `0 ≤ σ_w(m)` at every real infinite place `w` of `K` at which `w.Completion`
does not split `A`. -/
theorem exists_reducedNorm_eq_iff (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] (m : K) :
    (∃ x : A, reducedNorm K A x = m) ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal),
        ¬ IsSplittingField K A w.Completion → 0 ≤ w.embedding_of_isReal hw m := by
  by_cases hm : m = 0
  · subst hm; exact ⟨fun _ _ _ _ ↦ by simp, fun _ ↦ ⟨0, map_zero _⟩⟩
  · rw [exists_reducedNorm_eq_iff_of_ne_zero K A hm]
    refine forall_congr' fun w ↦ forall_congr' fun hw ↦ imp_congr_right fun _ ↦ ?_
    have hne : w.embedding_of_isReal hw m ≠ 0 :=
      (map_ne_zero_iff (w.embedding_of_isReal hw) (w.embedding_of_isReal hw).injective).mpr hm
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne.symm⟩

/-- **Hasse–Maass–Schilling unit norm theorem**: a unit `m : Kˣ` lies in the image of
`reducedNormUnits K A : Aˣ →* Kˣ` if and only if `0 < σ_w(m)` at every real infinite place `w` of
`K` at which `w.Completion` does not split `A`. -/
theorem mem_range_reducedNormUnits_iff (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] (m : Kˣ) :
    m ∈ MonoidHom.range (reducedNormUnits K A) ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal),
        ¬ IsSplittingField K A w.Completion → 0 < w.embedding_of_isReal hw (m : K) := by
  rw [← exists_reducedNorm_eq_iff_of_ne_zero K A m.ne_zero]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u : A), by rw [← val_reducedNormUnits, hu]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  have hxu : IsUnit x := (isUnit_iff_reducedNorm_ne_zero K x).mpr (hx ▸ m.ne_zero)
  exact ⟨hxu.unit, Units.ext (by rw [val_reducedNormUnits, IsUnit.unit_spec, hx])⟩

end HasseMaassSchilling

/-! ### 4. Eichler's integral Hasse–Maass–Schilling refinement -/

section IntegralRefinement

private theorem exists_quad_bound_for_even_deg_ge_four {n : ℕ} (heven : Even n) (hn4 : 4 ≤ n)
    {m_w : ℝ} (hm_pos : 0 < m_w) (c : ℕ → ℝ) :
    ∃ B_min : ℝ, 0 ≤ B_min ∧ ∀ b₂ : ℝ, B_min < b₂ → ∀ t : ℝ,
      0 < t ^ n + (∑ i ∈ (Finset.Ico 1 n).erase 2, c i * t ^ i) + b₂ * t ^ 2 + m_w := by
  let I' : Finset ℕ := (Finset.Ico 1 n).erase 2
  let C_sum : ℝ := ∑ i ∈ I', |c i|
  have hC_nonneg : 0 ≤ C_sum := Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
  let R : ℝ := C_sum + 1
  have hR_ge1 : 1 ≤ R := by linarith
  let δ : ℝ := min 1 (m_w / (2 * R))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hm_pos (by linarith))
  let B_min : ℝ := C_sum * R ^ n / δ ^ 2
  have hB_nonneg : 0 ≤ B_min := div_nonneg (mul_nonneg hC_nonneg (by positivity)) (by positivity)
  refine ⟨B_min, hB_nonneg, fun b₂ hb₂ t ↦ ?_⟩
  have hb₂_pos : 0 < b₂ := lt_of_le_of_lt hB_nonneg hb₂
  have htn_nonneg : 0 ≤ t ^ n := heven.pow_nonneg t
  rcases lt_or_ge R |t| with htR | htR
  · have ht1 : 1 ≤ |t| := hR_ge1.trans htR.le
    have htn_eq : |t| ^ n = t ^ n := by rw [← abs_pow, abs_of_nonneg htn_nonneg]
    have hsum_le : |∑ i ∈ I', c i * t ^ i| ≤ C_sum * |t| ^ (n - 1) := by
      calc |∑ i ∈ I', c i * t ^ i|
          ≤ ∑ i ∈ I', |c i| * |t| ^ i :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul, abs_pow])
        _ ≤ ∑ i ∈ I', |c i| * |t| ^ (n - 1) := Finset.sum_le_sum fun i hi ↦ by
            have hi_lt : i < n := (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).2
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (abs_nonneg _)
        _ = C_sum * |t| ^ (n - 1) := by rw [← Finset.sum_mul]
    have hdom : C_sum * |t| ^ (n - 1) < t ^ n := by
      have hlt_mul : C_sum * |t| ^ (n - 1) < |t| * |t| ^ (n - 1) :=
        mul_lt_mul_of_pos_right (by dsimp [R] at htR; linarith) (pow_pos (by linarith) (n - 1))
      rwa [← pow_succ', Nat.sub_add_cancel (by omega), htn_eq] at hlt_mul
    linarith [neg_le_of_abs_le hsum_le, mul_nonneg hb₂_pos.le (sq_nonneg t)]
  · rcases le_or_gt |t| δ with htδ | htδ
    · have ht1 : |t| ≤ 1 := htδ.trans (min_le_left _ _)
      have hsum_le : |∑ i ∈ I', c i * t ^ i| ≤ m_w / 2 := by
        calc |∑ i ∈ I', c i * t ^ i|
            ≤ ∑ i ∈ I', |c i| * |t| ^ i :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul, abs_pow])
          _ ≤ ∑ i ∈ I', |c i| * δ := Finset.sum_le_sum fun i hi ↦ by
              have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).1
              have hti := pow_le_pow_of_le_one (abs_nonneg t) ht1 hi1
              rw [pow_one] at hti
              exact mul_le_mul_of_nonneg_left (hti.trans htδ) (abs_nonneg _)
          _ = C_sum * δ := by rw [← Finset.sum_mul]
          _ ≤ C_sum * (m_w / (2 * R)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nonneg
          _ ≤ R * (m_w / (2 * R)) :=
              mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (by positivity)
          _ = m_w / 2 := by field_simp [(show (0 : ℝ) < R by linarith).ne']
      linarith [neg_le_of_abs_le hsum_le, mul_nonneg hb₂_pos.le (sq_nonneg t)]
    · have hsum_le : |∑ i ∈ I', c i * t ^ i| ≤ C_sum * R ^ n := by
        calc |∑ i ∈ I', c i * t ^ i|
            ≤ ∑ i ∈ I', |c i| * |t| ^ i :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul, abs_pow])
          _ ≤ ∑ i ∈ I', |c i| * R ^ n := Finset.sum_le_sum fun i hi ↦ by
              have hi_le : i ≤ n := (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).2.le
              exact mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (abs_nonneg t) htR i).trans (pow_le_pow_right₀ hR_ge1 hi_le))
                (abs_nonneg _)
          _ = C_sum * R ^ n := by rw [← Finset.sum_mul]
      have ht2_ge : δ ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hδ_pos.le htδ.le 2
      have hquad_gt : C_sum * R ^ n < b₂ * t ^ 2 :=
        ((div_lt_iff₀ (pow_pos hδ_pos 2)).mp hb₂).trans_le
          (mul_le_mul_of_nonneg_left ht2_ge hb₂_pos.le)
      linarith [neg_le_of_abs_le hsum_le]

/-- **Eichler's monic integral splitting-polynomial theorem**: if either `deg K A ≠ 2` or there
exists an archimedean place `w₀` of `K` at which `w₀.Completion` splits `A`, then for every nonzero
`m₀ ∈ 𝓞 K` positive at every ramified real place of `A`, there exists a monic `g : (𝓞 K)[X]` of
degree `deg K A` with `g.coeff 0 = (-1)^(deg K A) * m₀` whose image in `K[X]` is irreducible and
whose root extension splits `A`. -/
theorem exists_monic_int_irreducible_splitting (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A]
    (hE : deg K A ≠ 2 ∨ ∃ w₀ : InfinitePlace K, IsSplittingField K A w₀.Completion)
    {m₀ : 𝓞 K} (hm₀ : (m₀ : K) ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      ¬ IsSplittingField K A w.Completion → 0 < w.embedding_of_isReal hw (m₀ : K)) :
    ∃ (g : (𝓞 K)[X]) (hg_irr : Irreducible (g.map (algebraMap (𝓞 K) K))),
      g.Monic ∧ g.natDegree = deg K A ∧ g.coeff 0 = (-1) ^ deg K A * m₀ ∧
      let _ : Fact (Irreducible (g.map (algebraMap (𝓞 K) K))) := ⟨hg_irr⟩
      IsSplittingField K A (AdjoinRoot (g.map (algebraMap (𝓞 K) K))) := by
  classical
  set n := deg K A
  have hn_pos : 0 < n := deg_pos K A
  by_cases hn1 : n = 1
  · let g : (𝓞 K)[X] := X - C m₀
    have hg_irr : Irreducible (g.map (algebraMap (𝓞 K) K)) := by
      simp only [g, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.irreducible_X_sub_C (m₀ : K)
    have hsplitK : IsSplittingField K A K :=
      (isSplittingField_self_iff_index_eq_one K A).mpr <| by
        have := index_le_deg K A; have := index_pos K A; omega
    refine ⟨g, hg_irr, monic_X_sub_C m₀, by rw [natDegree_X_sub_C, hn1], by simp [g, hn1], ?_⟩
    let _ : Fact (Irreducible (g.map (algebraMap (𝓞 K) K))) := ⟨hg_irr⟩
    exact IsSplittingField.of_isScalarTower K A K hsplitK _
  have hn2 : 2 ≤ n := by omega
  let S_ram := ClassFieldTheory.brauerSupport K
    (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K A))))
  let v₀ : HeightOneSpectrum (𝓞 K) := Classical.arbitrary _
  let S : Finset (HeightOneSpectrum (𝓞 K)) := insert v₀ S_ram
  let c₀ : 𝓞 K := (-1 : 𝓞 K) ^ n * m₀
  choose f_loc hf_mon hf_deg hf_c0 hf_irr using fun v : HeightOneSpectrum (𝓞 K) ↦
    exists_monic_irreducible_natDegree_eq_and_coeff_zero_eq (v.adicCompletion K) hn_pos
      (intToLocalInt_sign_mul_ne_zero n hm₀ v)
  choose T_loc hT_loc using fun v : HeightOneSpectrum (𝓞 K) ↦
    exists_irreducible_perturbation_bound (v.adicCompletion K) (f_loc v) (hf_mon v) (hf_irr v)
  let N : ℕ := S.sup T_loc + 1
  have hbuild_local_irr (b : ℕ → 𝓞 K)
      (hb_close : ∀ i ∈ Finset.Ico 1 n, ∀ v ∈ S,
        intToLocalInt v (b i) - (f_loc v).coeff i ∈ 𝓂[v.adicCompletion K] ^ N) :
      ∀ v ∈ S, Irreducible
        (((mkMonicPoly n b c₀).map (algebraMap (𝓞 K) K)).map
          (algebraMap K (v.adicCompletion K))) := by
    intro v hv
    let bv_int : ℕ → 𝒪[v.adicCompletion K] := fun i ↦ intToLocalInt v (b i)
    let gv : 𝒪[v.adicCompletion K][X] := mkMonicPoly n bv_int (intToLocalInt v c₀)
    obtain ⟨hgv_deg, hgv_mon⟩ := mkMonicPoly_natDegree_and_monic hn_pos bv_int
      (intToLocalInt v c₀)
    obtain ⟨hgv_cn, hgv_gt, hgv_c0, hgv_ci⟩ := mkMonicPoly_coeff hn_pos bv_int
      (intToLocalInt v c₀)
    have hgv_map : gv.map (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K)) =
        ((mkMonicPoly n b c₀).map (algebraMap (𝓞 K) K)).map
          (algebraMap K (v.adicCompletion K)) := by
      rw [mkMonicPoly_map, mkMonicPoly_map, mkMonicPoly_map]
      simp only [mkMonicPoly, bv_int]; rfl
    rw [← hgv_map]
    refine hT_loc v gv hgv_mon (hgv_deg.trans (hf_deg v).symm) fun i ↦ ?_
    refine Ideal.pow_le_pow_right ((Finset.le_sup hv).trans (Nat.le_succ _)) ?_
    rcases lt_trichotomy i n with hin | rfl | hin
    · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [hgv_c0, hf_c0 v, sub_self]; exact zero_mem _
      · rw [hgv_ci i (Finset.mem_Ico.mpr ⟨hi_pos, hin⟩)]
        exact hb_close i (Finset.mem_Ico.mpr ⟨hi_pos, hin⟩) v hv
    · rw [hgv_cn, show (f_loc v).coeff n = 1 by
        rw [← hf_deg v]; exact (hf_mon v).leadingCoeff, sub_self]
      exact zero_mem _
    · rw [hgv_gt i hin, Polynomial.coeff_eq_zero_of_natDegree_lt ((hf_deg v).trans_lt hin),
        sub_self]
      exact zero_mem _
  by_cases hsplit_some : ∃ w₀ : InfinitePlace K, IsSplittingField K A w₀.Completion
  · obtain ⟨w₀, hw₀_split⟩ := hsplit_some
    let W_ram : Finset {w : InfinitePlace K // w.IsReal} :=
      Finset.univ.filter fun w ↦ ¬ IsSplittingField K A w.1.Completion
    let m_min : ℝ := if hW : W_ram.Nonempty then
        W_ram.inf' hW fun w ↦ w.1.embedding_of_isReal w.2 (m₀ : K) else 1
    have hm_min_pos : 0 < m_min := by
      dsimp [m_min]; split_ifs with hW
      · rw [Finset.lt_inf'_iff]; exact fun w hw ↦ hpos w.1 w.2 (Finset.mem_filter.mp hw).2
      · exact one_pos
    let δ : ℝ := min 1 m_min / (2 * (n : ℝ))
    have hδ_pos : 0 < δ := div_pos (lt_min one_pos hm_min_pos) (by positivity)
    choose b hb_close hb_inf using fun i : ℕ ↦
      exists_approx_away_from_infinitePlace K w₀ S (fun v ↦ (f_loc v).coeff i) N hδ_pos
    let g : (𝓞 K)[X] := mkMonicPoly n b c₀
    obtain ⟨hg_deg, hg_mon⟩ := mkMonicPoly_natDegree_and_monic hn_pos b c₀
    obtain ⟨_, _, hg_c0, _⟩ := mkMonicPoly_coeff hn_pos b c₀
    have hg_loc := hbuild_local_irr b (fun i _ v hv ↦ hb_close i v hv)
    let gK : K[X] := g.map (algebraMap (𝓞 K) K)
    have hgK_mon : gK.Monic := hg_mon.map _
    have hgK_deg : gK.natDegree = n := by rw [hg_mon.natDegree_map, hg_deg]
    have hgK_irr : Irreducible gK :=
      Polynomial.Monic.irreducible_of_irreducible_map (algebraMap K (v₀.adicCompletion K)) gK
        hgK_mon (hg_loc v₀ (Finset.mem_insert_self v₀ S_ram))
    have hgK_inf : ∀ (w : InfinitePlace K) (hw : w.IsReal),
        ¬ IsSplittingField K A w.Completion →
        ∀ t : ℝ, (gK.map (w.embedding_of_isReal hw)).eval t ≠ 0 := by
      intro w hw hnsplit t
      have hw_ne : w ≠ w₀ := fun h ↦ hnsplit (h ▸ hw₀_split)
      have heven : Even n := even_deg_of_not_isSplittingField_infinitePlace K A w hnsplit
      have hc₀_real : w.embedding_of_isReal hw (c₀ : K) = w.embedding_of_isReal hw (m₀ : K) := by
        have h1 : (c₀ : K) = (-1 : K) ^ n * (m₀ : K) := by push_cast [c₀]; rfl
        rw [h1, map_mul, map_pow, map_neg, map_one, heven.neg_one_pow, one_mul]
      have hm_le : m_min ≤ w.embedding_of_isReal hw (m₀ : K) := by
        have hw_mem : (⟨w, hw⟩ : {u : InfinitePlace K // u.IsReal}) ∈ W_ram :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsplit⟩
        dsimp [m_min]; rw [dite_eq_left ⟨⟨w, hw⟩, hw_mem⟩]; exact Finset.inf'_le _ hw_mem
      have hbw_le : ∀ i ∈ Finset.Ico 1 n,
          |w.embedding_of_isReal hw ((b i : 𝓞 K) : K)| ≤
            min 1 (w.embedding_of_isReal hw (m₀ : K)) / (2 * (n : ℝ)) := fun i _ ↦ by
        rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw ((b i : 𝓞 K) : K)]
        exact (hb_inf i w hw_ne).le.trans
          (div_le_div_of_nonneg_right (min_le_min le_rfl hm_le) (by positivity))
      rw [show gK = mkMonicPoly n (fun i ↦ ((b i : 𝓞 K) : K)) (c₀ : K) from
        mkMonicPoly_map (algebraMap (𝓞 K) K) n b c₀, mkMonicPoly_map, mkMonicPoly_eval, hc₀_real]
      exact (eval_pos_of_even_of_small_coeffs heven hn2 (hpos w hw hnsplit) hbw_le t).ne'
    exact ⟨g, hgK_irr, hg_mon, hg_deg, hg_c0,
      isSplittingField_adjoinRoot_of_local K A (Finset.subset_insert v₀ S_ram) hgK_mon hgK_deg
        hgK_irr hg_loc hgK_inf⟩
  · have hn_ne2 : n ≠ 2 := hE.resolve_right hsplit_some
    obtain ⟨w_any⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hnsplit_all : ∀ w : InfinitePlace K, ¬ IsSplittingField K A w.Completion :=
      fun w hw ↦ hsplit_some ⟨w, hw⟩
    have heven : Even n := even_deg_of_not_isSplittingField_infinitePlace K A w_any
      (hnsplit_all w_any)
    have hn4 : 4 ≤ n := by obtain ⟨r, hr⟩ := heven; omega
    choose b₀ hb₀_close using fun i : ℕ ↦
      exists_int_forall_sub_mem_maximalIdeal_pow S (fun v ↦ (f_loc v).coeff i) N
    let I : Ideal (𝓞 K) := ∏ v ∈ S, v.asIdeal ^ N
    have hI_ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero N v.ne_bot
    obtain ⟨m_nat, hm_pos, hm_mem⟩ := exists_pos_nat_mem_ideal hI_ne
    choose Bw _ hBw_spec using fun w : {u : InfinitePlace K // u.IsReal} ↦
      exists_quad_bound_for_even_deg_ge_four heven hn4 (hpos w.1 w.2 (hnsplit_all w.1))
        (fun i ↦ w.1.embedding_of_isReal w.2 ((b₀ i : 𝓞 K) : K))
    let B_shift : ℝ :=
      if hR : (Finset.univ : Finset {u : InfinitePlace K // u.IsReal}).Nonempty then
        Finset.univ.sup' hR fun w ↦ Bw w - w.1.embedding_of_isReal w.2 ((b₀ 2 : 𝓞 K) : K)
      else 0
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 B_shift)
    let b : ℕ → 𝓞 K := Function.update b₀ 2 (b₀ 2 + (k * m_nat : ℕ))
    have hb_close : ∀ i ∈ Finset.Ico 1 n, ∀ v ∈ S,
        intToLocalInt v (b i) - (f_loc v).coeff i ∈ 𝓂[v.adicCompletion K] ^ N := by
      intro i _ v hv
      by_cases hi2 : i = 2
      · subst hi2
        have hkm : intToLocalInt v ((k * m_nat : ℕ) : 𝓞 K) ∈ 𝓂[v.adicCompletion K] ^ N :=
          intToLocalInt_mem_maximalIdeal_pow_of_mem_prod
            (by rw [Nat.cast_mul]; exact I.mul_mem_left _ hm_mem) hv
        have heq : intToLocalInt v (b 2) - (f_loc v).coeff 2 =
            (intToLocalInt v (b₀ 2) - (f_loc v).coeff 2) +
              intToLocalInt v ((k * m_nat : ℕ) : 𝓞 K) := by
          simp only [b, Function.update_self, map_add]; ring
        rw [heq]; exact add_mem (hb₀_close 2 v hv) hkm
      · simp only [b, Function.update_of_ne hi2]; exact hb₀_close i v hv
    let g : (𝓞 K)[X] := mkMonicPoly n b c₀
    obtain ⟨hg_deg, hg_mon⟩ := mkMonicPoly_natDegree_and_monic hn_pos b c₀
    obtain ⟨_, _, hg_c0, _⟩ := mkMonicPoly_coeff hn_pos b c₀
    have hg_loc := hbuild_local_irr b hb_close
    let gK : K[X] := g.map (algebraMap (𝓞 K) K)
    have hgK_mon : gK.Monic := hg_mon.map _
    have hgK_deg : gK.natDegree = n := by rw [hg_mon.natDegree_map, hg_deg]
    have hgK_irr : Irreducible gK :=
      Polynomial.Monic.irreducible_of_irreducible_map (algebraMap K (v₀.adicCompletion K)) gK
        hgK_mon (hg_loc v₀ (Finset.mem_insert_self v₀ S_ram))
    have hgK_inf : ∀ (w : InfinitePlace K) (hw : w.IsReal),
        ¬ IsSplittingField K A w.Completion →
        ∀ t : ℝ, (gK.map (w.embedding_of_isReal hw)).eval t ≠ 0 := by
      intro w hw _ t
      let wr : {u : InfinitePlace K // u.IsReal} := ⟨w, hw⟩
      have hshift_le : Bw wr - w.embedding_of_isReal hw ((b₀ 2 : 𝓞 K) : K) ≤ B_shift := by
        dsimp [B_shift]; rw [dite_eq_left ⟨wr, Finset.mem_univ wr⟩]
        exact Finset.le_sup' (fun u : {u : InfinitePlace K // u.IsReal} ↦
          Bw u - u.1.embedding_of_isReal u.2 ((b₀ 2 : 𝓞 K) : K)) (Finset.mem_univ wr)
      have hk_gt : B_shift < (k : ℝ) := (le_max_right 0 B_shift).trans_lt hk
      have hkm_ge : (k : ℝ) ≤ (k : ℝ) * (m_nat : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg k) (by exact_mod_cast hm_pos)
      have hb₂_gt : Bw wr < w.embedding_of_isReal hw ((b 2 : 𝓞 K) : K) := by
        have hb2_val : w.embedding_of_isReal hw ((b 2 : 𝓞 K) : K) =
            w.embedding_of_isReal hw ((b₀ 2 : 𝓞 K) : K) + (k : ℝ) * (m_nat : ℝ) := by simp [b]
        rw [hb2_val]; linarith
      have hc₀_real : w.embedding_of_isReal hw (c₀ : K) = w.embedding_of_isReal hw (m₀ : K) := by
        have h1 : (c₀ : K) = (-1 : K) ^ n * (m₀ : K) := by push_cast [c₀]; rfl
        rw [h1, map_mul, map_pow, map_neg, map_one, heven.neg_one_pow, one_mul]
      have h2_mem : 2 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsum_split : (∑ i ∈ Finset.Ico 1 n,
          w.embedding_of_isReal hw ((b i : 𝓞 K) : K) * t ^ i) =
          (∑ i ∈ (Finset.Ico 1 n).erase 2,
            w.embedding_of_isReal hw ((b₀ i : 𝓞 K) : K) * t ^ i) +
          w.embedding_of_isReal hw ((b 2 : 𝓞 K) : K) * t ^ 2 := by
        rw [← Finset.sum_erase_add _ _ h2_mem]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [b, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [show gK = mkMonicPoly n (fun i ↦ ((b i : 𝓞 K) : K)) (c₀ : K) from
        mkMonicPoly_map (algebraMap (𝓞 K) K) n b c₀, mkMonicPoly_map, mkMonicPoly_eval,
        hc₀_real, hsum_split, ← add_assoc]
      exact (hBw_spec wr (w.embedding_of_isReal hw ((b 2 : 𝓞 K) : K)) hb₂_gt t).ne'
    exact ⟨g, hgK_irr, hg_mon, hg_deg, hg_c0,
      isSplittingField_adjoinRoot_of_local K A (Finset.subset_insert v₀ S_ram) hgK_mon hgK_deg
        hgK_irr hg_loc hgK_inf⟩

/-- **Eichler's integral Hasse–Maass–Schilling refinement**: if either `deg K A ≠ 2` or there exists
an archimedean place `w₀` of `K` at which `w₀.Completion` splits `A`, then an algebraic integer
`m₀ ∈ 𝓞 K` is the reduced norm of an `𝓞 K`-integral element of `A` if and only if `m₀` is a reduced
norm in `A`. -/
theorem exists_isIntegral_and_reducedNorm_eq_iff (K : Type) [Field K] [NumberField K]
    (A : Type) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A]
    (hE : deg K A ≠ 2 ∨ ∃ w₀ : InfinitePlace K, IsSplittingField K A w₀.Completion)
    (m₀ : 𝓞 K) :
    (∃ x : A, IsIntegral (𝓞 K) x ∧ reducedNorm K A x = (m₀ : K)) ↔
      ∃ x : A, reducedNorm K A x = (m₀ : K) := by
  refine ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun hm ↦ ?_⟩
  by_cases hm0 : (m₀ : K) = 0
  · exact ⟨0, isIntegral_zero, by rw [map_zero, hm0]⟩
  · have hpos := (exists_reducedNorm_eq_iff_of_ne_zero K A hm0).mp hm
    obtain ⟨g, hg_irr, hg_mon, hg_deg, hg_c0, hsplit⟩ :=
      exists_monic_int_irreducible_splitting K A hE hm0 hpos
    let gK : K[X] := g.map (algebraMap (𝓞 K) K)
    have hgK_mon : gK.Monic := hg_mon.map _
    have hgK_deg : gK.natDegree = deg K A := by rw [hg_mon.natDegree_map, hg_deg]
    have hgK_c0 : gK.coeff 0 = (-1) ^ deg K A * (m₀ : K) := by
      rw [Polynomial.coeff_map, hg_c0]; push_cast; rfl
    let _ : Fact (Irreducible gK) := ⟨hg_irr⟩
    obtain ⟨ι, hnorm⟩ := reducedNorm_adjoinRoot_eq K A hgK_mon hgK_deg hgK_c0 hg_irr hsplit
    refine ⟨ι (AdjoinRoot.root gK), ⟨g, hg_mon, ?_⟩, hnorm⟩
    have hcomp : (algebraMap (𝓞 K) A) =
        ι.toRingHom.comp ((algebraMap K (AdjoinRoot gK)).comp (algebraMap (𝓞 K) K)) := by
      ext r
      change algebraMap (𝓞 K) A r = ι (algebraMap K (AdjoinRoot gK) (algebraMap (𝓞 K) K r))
      rw [ι.commutes]; rfl
    have hhom := Polynomial.hom_eval₂ g
      ((algebraMap K (AdjoinRoot gK)).comp (algebraMap (𝓞 K) K)) ι.toRingHom (AdjoinRoot.root gK)
    rw [hcomp]
    change eval₂ (ι.toRingHom.comp ((algebraMap K (AdjoinRoot gK)).comp (algebraMap (𝓞 K) K)))
      (ι.toRingHom (AdjoinRoot.root gK)) g = 0
    rw [← hhom, ← Polynomial.eval₂_map, show g.map (algebraMap (𝓞 K) K) = gK from rfl,
      show eval₂ (algebraMap K (AdjoinRoot gK)) (AdjoinRoot.root gK) gK = 0 from
        AdjoinRoot.eval₂_root gK,
      map_zero]

end IntegralRefinement

/-! ### 5. Intended-domain witnesses on Hamilton's rational quaternion algebra `ℍ[ℚ]` -/

section Witnesses

/-- Intended-domain positive witness: `2` is a reduced norm in Hamilton's rational quaternion
algebra `ℍ[ℚ]`. -/
theorem exists_reducedNorm_eq_two_quaternion_rat :
    ∃ q : ℍ[ℚ], reducedNorm ℚ ℍ[ℚ] q = 2 :=
  ⟨⟨1, 1, 0, 0⟩, by
    rw [reducedNorm_quaternionAlgebra]
    norm_num [QuaternionAlgebra.normForm_apply_coordinates]⟩

/-- Intended-domain negative witness: `-1` is not a reduced norm in Hamilton's rational quaternion
algebra `ℍ[ℚ]` (which fails to split at the unique real archimedean place of `ℚ`). -/
theorem not_exists_reducedNorm_eq_neg_one_quaternion_rat :
    ¬ ∃ q : ℍ[ℚ], reducedNorm ℚ ℍ[ℚ] q = -1 := by
  rintro ⟨q, hq⟩
  rw [reducedNorm_quaternionAlgebra, QuaternionAlgebra.normForm_apply_coordinates] at hq
  nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

end Witnesses

end Algebra
