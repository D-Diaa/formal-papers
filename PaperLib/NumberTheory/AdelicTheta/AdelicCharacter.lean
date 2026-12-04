/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicHarmonic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import Mathlib.Analysis.Complex.Circle

/-!
# Global Adelic Additive Characters and Trace-Dual Lattices

This module constructs the canonical global additive character `adelicChar K` on the adele ring
`AdeleRing (𝓞 K) K` of a number field `K`:

* `infAdeleChar K`: the Archimedean additive character `x ↦ exp (2πi · Tr_{K_∞/ℝ}(x))` on
  `InfiniteAdeleRing K`.
* `traceDualIdeal K I` and `differentInv K`: the trace-dual fractional ideal `I^∨` and inverse
  different `𝔡⁻¹`.
* `finAdeleChar K`: the finite-adelic additive character `a ↦ exp (-2πi · Tr_{K/ℚ}(q))` for a
  global approximation `a - q ∈ finiteIdealSubgroup K (differentInv K)`.
* `integral_finAdeleChar_finiteIdealSubgroup`: exact dual-ideal character orthogonality.
* `finAdeleHaar_mul_traceDualIdeal` and
  `two_pow_nrComplexPlaces_mul_finAdeleHaar_eq_covolume_inv`: dual covolume normalization.
* `adelicChar K` and `adelicChar_algebraMap`: the global additive character, trivial on `K`.
-/

@[expose] public section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
open scoped ENNReal NNReal Pointwise nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

variable (K : Type*) [Field K] [NumberField K]

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealAC :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexAC :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

private lemma sqrt_natAbs_discr_pos_ac :
    0 < Real.sqrt ((NumberField.discr K).natAbs : ℝ) := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)

private lemma absNorm_pos_real_ac (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
  have hpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero))
  exact_mod_cast hpos

/-! ### 1. Infinite-adele additive character -/

/-- The canonical additive character on `InfiniteAdeleRing K`, given by
`x ↦ exp (2πi · mixedInner (e x) (traceToEuclidean 1))`. -/
noncomputable def infAdeleChar (x : InfiniteAdeleRing K) : ℂ :=
  (Real.fourierChar
    (TauCeti.NumberField.mixedEmbedding.mixedInner K
      (InfiniteAdeleRing.ringEquiv_mixedSpace K x)
      (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K 1)) : ℂ)

private lemma mixedInner_mul_traceToEuclidean_one (u v : mixedSpace K) :
    TauCeti.NumberField.mixedEmbedding.mixedInner K (u * v)
      (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K 1) =
    TauCeti.NumberField.mixedEmbedding.mixedInner K u
      (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K v) := by
  rw [TauCeti.NumberField.mixedEmbedding.mixedInner_def,
    TauCeti.NumberField.mixedEmbedding.mixedInner_def]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [TauCeti.NumberField.mixedEmbedding.traceToEuclidean_apply_isReal]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Prod.snd_mul, Pi.mul_apply,
      TauCeti.NumberField.mixedEmbedding.traceToEuclidean_apply_isComplex,
      Prod.snd_one, Pi.one_apply, map_one, mul_one, map_mul, Complex.conj_ofNat,
      Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- `infAdeleChar K` converts addition into multiplication. -/
theorem infAdeleChar_add (x y : InfiniteAdeleRing K) :
    infAdeleChar K (x + y) = infAdeleChar K x * infAdeleChar K y := by
  simp only [infAdeleChar, map_add, ← TauCeti.NumberField.mixedEmbedding.mixedInnerBilin_apply,
    LinearMap.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- `infAdeleChar K` maps `0` to `1`. -/
theorem infAdeleChar_zero : infAdeleChar K 0 = 1 := by
  simp only [infAdeleChar, map_zero, ← TauCeti.NumberField.mixedEmbedding.mixedInnerBilin_apply,
    LinearMap.zero_apply, AddChar.map_zero_eq_one, Circle.coe_one]

/-- `infAdeleChar K` maps negation to multiplicative inversion. -/
theorem infAdeleChar_neg (x : InfiniteAdeleRing K) :
    infAdeleChar K (-x) = (infAdeleChar K x)⁻¹ := by
  simp only [infAdeleChar, map_neg, ← TauCeti.NumberField.mixedEmbedding.mixedInnerBilin_apply,
    LinearMap.neg_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    ← Complex.inv_eq_conj (Circle.norm_coe _)]

/-- Every value of `infAdeleChar K` has complex norm `1`. -/
theorem norm_infAdeleChar (x : InfiniteAdeleRing K) : ‖infAdeleChar K x‖ = 1 :=
  Circle.norm_coe _

/-- The Archimedean additive character `infAdeleChar K` is continuous. -/
theorem continuous_infAdeleChar : Continuous (infAdeleChar K) := by
  have hbil : Continuous fun u : mixedSpace K ↦
      TauCeti.NumberField.mixedEmbedding.mixedInner K u
        (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K 1) := by
    have heq : (fun u : mixedSpace K ↦
        TauCeti.NumberField.mixedEmbedding.mixedInner K u
          (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K 1)) =
        ⇑((TauCeti.NumberField.mixedEmbedding.mixedInnerBilin K).flip
          (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K 1)) := by
      ext u
      simp [TauCeti.NumberField.mixedEmbedding.mixedInnerBilin_apply]
    rw [heq]
    exact LinearMap.continuous_of_finiteDimensional _
  exact continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (hbil.comp (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K)))

/-- Evaluation of `infAdeleChar K` on a product `x * y` via `mixedInner` and
`traceToEuclidean`. -/
theorem infAdeleChar_mul (x y : InfiniteAdeleRing K) :
    infAdeleChar K (x * y) =
      (Real.fourierChar
        (TauCeti.NumberField.mixedEmbedding.mixedInner K
          (InfiniteAdeleRing.ringEquiv_mixedSpace K x)
          (TauCeti.NumberField.mixedEmbedding.traceToEuclidean K
            (InfiniteAdeleRing.ringEquiv_mixedSpace K y))) : ℂ) := by
  simp only [infAdeleChar, map_mul, mixedInner_mul_traceToEuclidean_one]

/-- On diagonal field elements `q : K`, `infAdeleChar K` evaluates to
`Real.fourierChar (Algebra.trace ℚ K q : ℝ)`. -/
theorem infAdeleChar_algebraMap (q : K) :
    infAdeleChar K (algebraMap K (InfiniteAdeleRing K) q) =
      (Real.fourierChar (Algebra.trace ℚ K q : ℝ) : ℂ) := by
  have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K (InfiniteAdeleRing K) q) =
      mixedEmbedding K q :=
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (K := K) (x := q)).symm
  have h2 : (1 : mixedSpace K) = mixedEmbedding K 1 := (map_one (mixedEmbedding K)).symm
  rw [infAdeleChar, h1, h2,
    TauCeti.NumberField.mixedEmbedding.mixedInner_mixedEmbedding_traceToEuclidean, mul_one]

/-! ### 2. Trace dual fractional ideal and inverse different -/

/-- The trace dual `I^∨ = FractionalIdeal.dual ℤ ℚ I` of an invertible fractional ideal `I`,
as a unit of `FractionalIdeal (𝓞 K)⁰ K`. -/
noncomputable def traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)

/-- Coercion of `traceDualIdeal K I` to `FractionalIdeal (𝓞 K)⁰ K`. -/
@[simp]
theorem coe_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Units.val_mk0 _

/-- The inverse different fractional ideal `𝔡⁻¹ = FractionalIdeal.dual ℤ ℚ 1`. -/
noncomputable def differentInv : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  traceDualIdeal K 1

/-- Coercion of `differentInv K` to `FractionalIdeal (𝓞 K)⁰ K`. -/
theorem coe_differentInv :
    (differentInv K : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
  coe_traceDualIdeal K 1

/-- Factorization of the trace dual fractional ideal as `differentInv K * I⁻¹`. -/
theorem traceDualIdeal_eq_differentInv_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceDualIdeal K I = differentInv K * I⁻¹ := by
  apply Units.ext
  rw [coe_traceDualIdeal, Units.val_mul, coe_differentInv, Units.val_inv_eq_inv_val]
  exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)

/-- Trace dualization is an involution on invertible fractional ideals. -/
theorem traceDualIdeal_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceDualIdeal K (traceDualIdeal K I) = I := by
  apply Units.ext
  rw [coe_traceDualIdeal, coe_traceDualIdeal, FractionalIdeal.dual_dual]

private lemma absNorm_differentInv :
    FractionalIdeal.absNorm (differentInv K : FractionalIdeal (𝓞 K)⁰ K) =
      ((NumberField.discr K).natAbs : ℚ)⁻¹ := by
  have hdiff : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      (differentInv K : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [coe_differentInv]
    exact coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
  have hinv : (differentInv K : FractionalIdeal (𝓞 K)⁰ K) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [hdiff, inv_inv]
  rw [hinv, map_inv₀, FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal K (𝓞 K)]

/-! ### 3. Finite-adele additive character -/

/-- Every finite adele can be approximated by a global element of `K` modulo the inverse different
adele lattice. -/
theorem exists_sub_algebraMap_mem_differentInv (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ q : K, a - algebraMap K (FiniteAdeleRing (𝓞 K) K) q ∈
      finiteIdealSubgroup K (differentInv K) := by
  have hopen : IsOpen (a +ᵥ (finiteIdealSubgroup K (differentInv K) :
      Set (FiniteAdeleRing (𝓞 K) K))) :=
    (isOpen_finiteIdealSubgroup K (differentInv K)).vadd a
  have hne : (a +ᵥ (finiteIdealSubgroup K (differentInv K) :
      Set (FiniteAdeleRing (𝓞 K) K))).Nonempty :=
    ⟨a, 0, (finiteIdealSubgroup K (differentInv K)).zero_mem, by simp⟩
  obtain ⟨q, z, hz, hza⟩ := (FiniteAdeleRing.denseRange_algebraMap (𝓞 K) K).exists_mem_open
    hopen hne
  refine ⟨q, ?_⟩
  have hsub : a - algebraMap K (FiniteAdeleRing (𝓞 K) K) q = -z := by
    have hza' : a + z = algebraMap K (FiniteAdeleRing (𝓞 K) K) q := hza
    rw [← hza']
    abel
  rw [hsub]
  exact (finiteIdealSubgroup K (differentInv K)).neg_mem hz

private lemma fourierChar_int_eq_one (n : ℤ) : (Real.fourierChar (n : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  have harg :
      (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩

private lemma trace_mem_int_of_mem_differentInv {q : K}
    (hq : q ∈ (differentInv K : FractionalIdeal (𝓞 K)⁰ K)) :
    ∃ n : ℤ, Algebra.trace ℚ K q = n := by
  rw [coe_differentInv, FractionalIdeal.mem_dual one_ne_zero] at hq
  obtain ⟨n, hn⟩ := hq 1 (FractionalIdeal.one_mem_one _)
  refine ⟨n, ?_⟩
  simpa [Algebra.traceForm_apply] using hn.symm

/-- The canonical additive character on `FiniteAdeleRing (𝓞 K) K`: given `a`, choose `q : K` with
`a - q ∈ finiteIdealSubgroup K (differentInv K)` and evaluate `Real.fourierChar (-Tr_{K/ℚ}(q))`. -/
noncomputable def finAdeleChar (a : FiniteAdeleRing (𝓞 K) K) : ℂ :=
  (Real.fourierChar (-(Algebra.trace ℚ K
    (exists_sub_algebraMap_mem_differentInv K a).choose : ℝ)) : ℂ)

/-- Characterization of `finAdeleChar K`: it equals `Real.fourierChar (-Tr(q))` for any `q : K`
approximating `a` modulo `finiteIdealSubgroup K (differentInv K)`. -/
theorem finAdeleChar_eq_of_sub_mem {a : FiniteAdeleRing (𝓞 K) K} {q : K}
    (hq : a - algebraMap K (FiniteAdeleRing (𝓞 K) K) q ∈
      finiteIdealSubgroup K (differentInv K)) :
    finAdeleChar K a = (Real.fourierChar (-(Algebra.trace ℚ K q : ℝ)) : ℂ) := by
  set q₀ : K := (exists_sub_algebraMap_mem_differentInv K a).choose
  have hq₀ : a - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ ∈
      finiteIdealSubgroup K (differentInv K) :=
    (exists_sub_algebraMap_mem_differentInv K a).choose_spec
  have hdiff_adele : algebraMap K (FiniteAdeleRing (𝓞 K) K) (q - q₀) ∈
      finiteIdealSubgroup K (differentInv K) := by
    have heq : algebraMap K (FiniteAdeleRing (𝓞 K) K) (q - q₀) =
        (a - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) -
          (a - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) := by
      rw [map_sub]
      abel
    rw [heq]
    exact (finiteIdealSubgroup K (differentInv K)).sub_mem hq₀ hq
  have hdiff_K : q - q₀ ∈ (differentInv K : FractionalIdeal (𝓞 K)⁰ K) :=
    (algebraMap_mem_finiteIdealSubgroup_iff K (q - q₀) (differentInv K)).mp hdiff_adele
  obtain ⟨n, hn⟩ := trace_mem_int_of_mem_differentInv K hdiff_K
  have htr : (-(Algebra.trace ℚ K q₀ : ℝ)) = (-(Algebra.trace ℚ K q : ℝ)) + (n : ℝ) := by
    have hsub : Algebra.trace ℚ K q - Algebra.trace ℚ K q₀ = n := by
      rw [← map_sub, hn]
    have hsubR : (Algebra.trace ℚ K q : ℝ) - (Algebra.trace ℚ K q₀ : ℝ) = (n : ℝ) := by
      exact_mod_cast hsub
    linarith
  rw [finAdeleChar, show (exists_sub_algebraMap_mem_differentInv K a).choose = q₀ from rfl,
    htr, AddChar.map_add_eq_mul, Circle.coe_mul, fourierChar_int_eq_one, mul_one]

/-- `finAdeleChar K` converts addition into multiplication. -/
theorem finAdeleChar_add (a b : FiniteAdeleRing (𝓞 K) K) :
    finAdeleChar K (a + b) = finAdeleChar K a * finAdeleChar K b := by
  obtain ⟨p, hp⟩ := exists_sub_algebraMap_mem_differentInv K a
  obtain ⟨q, hq⟩ := exists_sub_algebraMap_mem_differentInv K b
  have hpq : (a + b) - algebraMap K (FiniteAdeleRing (𝓞 K) K) (p + q) ∈
      finiteIdealSubgroup K (differentInv K) := by
    have heq : (a + b) - algebraMap K (FiniteAdeleRing (𝓞 K) K) (p + q) =
        (a - algebraMap K (FiniteAdeleRing (𝓞 K) K) p) +
          (b - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) := by
      rw [map_add]
      abel
    rw [heq]
    exact (finiteIdealSubgroup K (differentInv K)).add_mem hp hq
  rw [finAdeleChar_eq_of_sub_mem K hpq, finAdeleChar_eq_of_sub_mem K hp,
    finAdeleChar_eq_of_sub_mem K hq, map_add, Rat.cast_add, neg_add, AddChar.map_add_eq_mul,
    Circle.coe_mul]

/-- `finAdeleChar K` maps `0` to `1`. -/
theorem finAdeleChar_zero : finAdeleChar K 0 = 1 := by
  have h0 : (0 : FiniteAdeleRing (𝓞 K) K) - algebraMap K (FiniteAdeleRing (𝓞 K) K) 0 ∈
      finiteIdealSubgroup K (differentInv K) := by
    simp
  rw [finAdeleChar_eq_of_sub_mem K h0, map_zero, Rat.cast_zero, neg_zero,
    AddChar.map_zero_eq_one, Circle.coe_one]

/-- `finAdeleChar K` maps negation to multiplicative inversion. -/
theorem finAdeleChar_neg (a : FiniteAdeleRing (𝓞 K) K) :
    finAdeleChar K (-a) = (finAdeleChar K a)⁻¹ := by
  have h := finAdeleChar_add K a (-a)
  rw [add_neg_cancel, finAdeleChar_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Every value of `finAdeleChar K` has complex norm `1`. -/
theorem norm_finAdeleChar (a : FiniteAdeleRing (𝓞 K) K) : ‖finAdeleChar K a‖ = 1 :=
  Circle.norm_coe _

/-- `finAdeleChar K` is trivial on the inverse-different adele lattice. -/
theorem finAdeleChar_eq_one_of_mem {a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ finiteIdealSubgroup K (differentInv K)) :
    finAdeleChar K a = 1 := by
  have h0 : a - algebraMap K (FiniteAdeleRing (𝓞 K) K) 0 ∈
      finiteIdealSubgroup K (differentInv K) := by
    simpa using ha
  rw [finAdeleChar_eq_of_sub_mem K h0, map_zero, Rat.cast_zero, neg_zero,
    AddChar.map_zero_eq_one, Circle.coe_one]

/-- The finite-adelic additive character `finAdeleChar K` is continuous. -/
theorem continuous_finAdeleChar : Continuous (finAdeleChar K) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  have hU : a +ᵥ (finiteIdealSubgroup K (differentInv K) : Set (FiniteAdeleRing (𝓞 K) K)) ∈
      𝓝 a :=
    ((isOpen_finiteIdealSubgroup K (differentInv K)).vadd a).mem_nhds
      ⟨0, (finiteIdealSubgroup K (differentInv K)).zero_mem, by simp⟩
  have hconst : ∀ᶠ b in 𝓝 a, finAdeleChar K b = finAdeleChar K a := by
    filter_upwards [hU] with b hb
    rcases hb with ⟨z, hz, rfl⟩
    change finAdeleChar K (a + z) = finAdeleChar K a
    rw [finAdeleChar_add, finAdeleChar_eq_one_of_mem K hz, mul_one]
  exact continuousAt_const.congr (hconst.mono fun _ h ↦ h.symm)

/-- On diagonal field elements `q : K`, `finAdeleChar K` evaluates to
`Real.fourierChar (-Algebra.trace ℚ K q : ℝ)`. -/
theorem finAdeleChar_algebraMap (q : K) :
    finAdeleChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) =
      (Real.fourierChar (-(Algebra.trace ℚ K q : ℝ)) : ℂ) := by
  apply finAdeleChar_eq_of_sub_mem K
  rw [sub_self]
  exact (finiteIdealSubgroup K (differentInv K)).zero_mem

private lemma mem_finiteIdealSubgroup_traceDualIdeal_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : FiniteAdeleRing (𝓞 K) K) :
    (∀ x ∈ finiteIdealSubgroup K I, finAdeleChar K (-(x * y)) = 1) ↔
      y ∈ finiteIdealSubgroup K (traceDualIdeal K I) := by
  constructor
  · intro hy
    have hopen : IsOpen (y +ᵥ (finiteIdealSubgroup K (traceDualIdeal K I) :
        Set (FiniteAdeleRing (𝓞 K) K))) :=
      (isOpen_finiteIdealSubgroup K (traceDualIdeal K I)).vadd y
    obtain ⟨q, z, hz, hzy⟩ := (FiniteAdeleRing.denseRange_algebraMap (𝓞 K) K).exists_mem_open
      hopen ⟨y, 0, (finiteIdealSubgroup K (traceDualIdeal K I)).zero_mem, by simp⟩
    have hy_sub : y - algebraMap K (FiniteAdeleRing (𝓞 K) K) q ∈
        finiteIdealSubgroup K (traceDualIdeal K I) := by
      have heq : y - algebraMap K (FiniteAdeleRing (𝓞 K) K) q = -z := by
        have hzy' : y + z = algebraMap K (FiniteAdeleRing (𝓞 K) K) q := hzy
        rw [← hzy']
        abel
      rw [heq]
      exact (finiteIdealSubgroup K (traceDualIdeal K I)).neg_mem hz
    suffices hq : q ∈ (traceDualIdeal K I : Set K) by
      have hq_adele : algebraMap K (FiniteAdeleRing (𝓞 K) K) q ∈
          finiteIdealSubgroup K (traceDualIdeal K I) :=
        (algebraMap_mem_finiteIdealSubgroup_iff K q (traceDualIdeal K I)).mpr hq
      have hy_eq : y = (y - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) +
          algebraMap K (FiniteAdeleRing (𝓞 K) K) q := by abel
      rw [hy_eq]
      exact (finiteIdealSubgroup K (traceDualIdeal K I)).add_mem hy_sub hq_adele
    rw [SetLike.mem_coe, coe_traceDualIdeal, FractionalIdeal.mem_dual I.ne_zero]
    intro a ha
    have ha_adele : algebraMap K (FiniteAdeleRing (𝓞 K) K) a ∈ finiteIdealSubgroup K I :=
      (algebraMap_mem_finiteIdealSubgroup_iff K a I).mpr ha
    have hprod_sub : algebraMap K (FiniteAdeleRing (𝓞 K) K) a *
        (y - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) ∈
        finiteIdealSubgroup K (differentInv K) := by
      rw [mem_finiteIdealSubgroup]
      intro v
      rw [FiniteAdeleRing.mul_apply, map_mul]
      have h1 := (mem_finiteIdealSubgroup K).mp ha_adele v
      have h2 := (mem_finiteIdealSubgroup K).mp hy_sub v
      refine (mul_le_mul' h1 h2).trans_eq ?_
      rw [← WithZero.exp_add, ← neg_add, traceDualIdeal_eq_differentInv_mul_inv K I,
        Units.val_mul, Units.val_inv_eq_inv_val,
        FractionalIdeal.count_mul K v (Units.ne_zero _) (inv_ne_zero I.ne_zero),
        FractionalIdeal.count_inv K v (I : FractionalIdeal (𝓞 K)⁰ K)]
      ring_nf
    have hchar_aq :
        finAdeleChar K (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) (a * q))) = 1 := by
      have hdecomp : -(algebraMap K (FiniteAdeleRing (𝓞 K) K) a * y) =
          -(algebraMap K (FiniteAdeleRing (𝓞 K) K) (a * q)) +
            (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) a *
              (y - algebraMap K (FiniteAdeleRing (𝓞 K) K) q))) := by
        rw [map_mul]
        ring
      have h1 := hy _ ha_adele
      rw [hdecomp, finAdeleChar_add, finAdeleChar_eq_one_of_mem K
        ((finiteIdealSubgroup K (differentInv K)).neg_mem hprod_sub), mul_one] at h1
      exact h1
    rw [← map_neg, finAdeleChar_algebraMap] at hchar_aq
    have htr_neg : -(Algebra.trace ℚ K (-(a * q)) : ℝ) = (Algebra.trace ℚ K (a * q) : ℝ) := by
      rw [map_neg, Rat.cast_neg, neg_neg]
    rw [htr_neg, Real.fourierChar_apply, Complex.exp_eq_one_iff] at hchar_aq
    obtain ⟨n, hn⟩ := hchar_aq
    have htr_eq : (Algebra.trace ℚ K (a * q) : ℂ) = (n : ℂ) := by
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_right_cancel₀ h2piI
      have hn' : (↑(2 * Real.pi * (Algebra.trace ℚ K (a * q) : ℝ)) : ℂ) * Complex.I =
          (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      push_cast at hn' ⊢
      linear_combination hn'
    have htr_rat : Algebra.trace ℚ K (a * q) = n := by
      exact_mod_cast htr_eq
    refine ⟨n, ?_⟩
    rw [Algebra.traceForm_apply, mul_comm q a, htr_rat]
    simp
  · intro hy x hx
    refine finAdeleChar_eq_one_of_mem K ((finiteIdealSubgroup K (differentInv K)).neg_mem ?_)
    rw [mem_finiteIdealSubgroup]
    intro v
    rw [FiniteAdeleRing.mul_apply, map_mul]
    have h1 := (mem_finiteIdealSubgroup K).mp hx v
    have h2 := (mem_finiteIdealSubgroup K).mp hy v
    refine (mul_le_mul' h1 h2).trans_eq ?_
    rw [← WithZero.exp_add, ← neg_add, traceDualIdeal_eq_differentInv_mul_inv K I,
      Units.val_mul, Units.val_inv_eq_inv_val,
      FractionalIdeal.count_mul K v (Units.ne_zero _) (inv_ne_zero I.ne_zero),
      FractionalIdeal.count_inv K v (I : FractionalIdeal (𝓞 K)⁰ K)]
    ring_nf

/-- **Exact Dual-Ideal Orthogonality**: the integral of `x ↦ finAdeleChar K (-(x * y))` over
`finiteIdealSubgroup K I` equals the measure of `finiteIdealSubgroup K I` if `y` belongs to the
trace dual lattice `finiteIdealSubgroup K (traceDualIdeal K I)`, and `0` otherwise. -/
theorem integral_finAdeleChar_finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : FiniteAdeleRing (𝓞 K) K) :
    ∫ x in (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)),
        finAdeleChar K (-(x * y)) ∂(finAdeleHaar K) =
      @ite ℂ (y ∈ finiteIdealSubgroup K (traceDualIdeal K I)) (Classical.propDecidable _)
        ((finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).toReal : ℂ)
        0 := by
  set L := finiteIdealSubgroup K I
  have hL_meas : MeasurableSet (L : Set (FiniteAdeleRing (𝓞 K) K)) :=
    measurableSet_finiteIdealSubgroup K I
  by_cases hy : y ∈ finiteIdealSubgroup K (traceDualIdeal K I)
  · simp only [hy, ↓reduceIte]
    have hcongr : ∀ x ∈ (L : Set (FiniteAdeleRing (𝓞 K) K)),
        finAdeleChar K (-(x * y)) = 1 :=
      (mem_finiteIdealSubgroup_traceDualIdeal_iff K I y).mpr hy
    rw [setIntegral_congr_fun hL_meas hcongr, setIntegral_const, Measure.real_def,
      Complex.real_smul, mul_one]
  · simp only [hy, ↓reduceIte]
    have hnot := mt (mem_finiteIdealSubgroup_traceDualIdeal_iff K I y).mp hy
    push Not at hnot
    obtain ⟨u, huL, huy_ne⟩ := hnot
    set S : ℂ := ∫ x in (L : Set (FiniteAdeleRing (𝓞 K) K)),
      finAdeleChar K (-(x * y)) ∂(finAdeleHaar K)
    have hshift : finAdeleChar K (-(u * y)) * S = S := by
      dsimp only [S]
      rw [← integral_const_mul]
      simp_rw [show ∀ x : FiniteAdeleRing (𝓞 K) K,
          finAdeleChar K (-(u * y)) * finAdeleChar K (-(x * y)) =
            finAdeleChar K (-((x + u) * y)) from fun x ↦ by
        rw [← finAdeleChar_add]
        congr 1
        ring]
      rw [← integral_indicator hL_meas, ← integral_indicator hL_meas]
      have hind_shift (x : FiniteAdeleRing (𝓞 K) K) :
          (L : Set (FiniteAdeleRing (𝓞 K) K)).indicator
            (fun z ↦ finAdeleChar K (-((z + u) * y))) x =
          (L : Set (FiniteAdeleRing (𝓞 K) K)).indicator
            (fun z ↦ finAdeleChar K (-(z * y))) (x + u) := by
        have hmem_iff : x ∈ L ↔ x + u ∈ L :=
          ⟨fun hx ↦ L.add_mem hx huL, fun hxu ↦ by simpa using L.sub_mem hxu huL⟩
        by_cases hx : x ∈ L <;> simp [hx, hmem_iff.mp, mt hmem_iff.mpr]
      simp_rw [hind_shift]
      exact integral_add_right_eq_self
        ((L : Set (FiniteAdeleRing (𝓞 K) K)).indicator fun z ↦ finAdeleChar K (-(z * y))) u
    exact (mul_eq_zero.mp (show (finAdeleChar K (-(u * y)) - 1) * S = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr huy_ne)

/-- **Dual-Ideal Measure Product**: the product of the `finAdeleHaar K`-measures of
`finiteIdealSubgroup K I` and `finiteIdealSubgroup K (traceDualIdeal K I)` is `1`. -/
theorem finAdeleHaar_mul_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).toReal *
      (finAdeleHaar K (finiteIdealSubgroup K (traceDualIdeal K I) :
        Set (FiniteAdeleRing (𝓞 K) K))).toReal = 1 := by
  have hsqrt_pos := sqrt_natAbs_discr_pos_ac K
  have hI_pos := absNorm_pos_real_ac K I
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hdual_norm :
      ((FractionalIdeal.absNorm
        (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      ((NumberField.discr K).natAbs : ℝ)⁻¹ *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
    rw [traceDualIdeal_eq_differentInv_mul_inv K I, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, map_inv₀, absNorm_differentInv K]
    push_cast
    rfl
  rw [finAdeleHaar_finiteIdealSubgroup K I,
    finAdeleHaar_finiteIdealSubgroup K (traceDualIdeal K I),
    finAdeleHaar_integralAdeles K,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hI_pos.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hsqrt_pos.le),
    hdual_norm,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg (inv_nonneg.mpr hD_pos.le)
      (inv_nonneg.mpr hI_pos.le))),
    mul_inv, inv_inv, inv_inv]
  field_simp [hI_pos.ne', hsqrt_pos.ne']
  exact (Real.sq_sqrt hD_pos.le).symm

/-- **Covolume Bridge**: `(2 ^ r₂) * finAdeleHaar K (finiteIdealSubgroup K I) = covol(σ(I))⁻¹`. -/
theorem two_pow_nrComplexPlaces_mul_finAdeleHaar_eq_covolume_inv
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (2 ^ nrComplexPlaces K : ℝ) *
      (finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).toReal =
      (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I))⁻¹ := by
  have hI_pos := absNorm_pos_real_ac K I
  have hsqrt_pos := sqrt_natAbs_discr_pos_ac K
  have hdiscr : (|(NumberField.discr K : ℝ)|) = ((NumberField.discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [finAdeleHaar_finiteIdealSubgroup K I, finAdeleHaar_integralAdeles K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hI_pos.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hsqrt_pos.le),
    NumberField.mixedEmbedding.covolume_idealLattice, hdiscr, inv_pow]
  field_simp [hI_pos.ne', hsqrt_pos.ne']

/-! ### 4. Global adelic additive character -/

/-- The canonical global additive character on `AdeleRing (𝓞 K) K`, defined as the product of
`infAdeleChar K` and `finAdeleChar K`. -/
noncomputable def adelicChar (x : AdeleRing (𝓞 K) K) : ℂ :=
  infAdeleChar K x.1 * finAdeleChar K x.2

/-- `adelicChar K` converts addition into multiplication. -/
theorem adelicChar_add (x y : AdeleRing (𝓞 K) K) :
    adelicChar K (x + y) = adelicChar K x * adelicChar K y := by
  change infAdeleChar K (x.1 + y.1) * finAdeleChar K (x.2 + y.2) = _
  rw [infAdeleChar_add, finAdeleChar_add]
  simp only [adelicChar]
  ring

/-- `adelicChar K` maps `0` to `1`. -/
theorem adelicChar_zero : adelicChar K 0 = 1 := by
  change infAdeleChar K 0 * finAdeleChar K 0 = 1
  rw [infAdeleChar_zero, finAdeleChar_zero, mul_one]

/-- `adelicChar K` maps negation to multiplicative inversion. -/
theorem adelicChar_neg (x : AdeleRing (𝓞 K) K) :
    adelicChar K (-x) = (adelicChar K x)⁻¹ := by
  change infAdeleChar K (-x.1) * finAdeleChar K (-x.2) = _
  rw [infAdeleChar_neg, finAdeleChar_neg, ← mul_inv]
  rfl

/-- Every value of `adelicChar K` has complex norm `1`. -/
theorem norm_adelicChar (x : AdeleRing (𝓞 K) K) : ‖adelicChar K x‖ = 1 := by
  rw [adelicChar, norm_mul, norm_infAdeleChar, norm_finAdeleChar, mul_one]

/-- The global adelic additive character `adelicChar K` is continuous. -/
theorem continuous_adelicChar : Continuous (adelicChar K) :=
  ((continuous_infAdeleChar K).comp continuous_fst).mul
    ((continuous_finAdeleChar K).comp continuous_snd)

/-- The canonical global additive character is trivial on the diagonal copy of `K` in
`AdeleRing (𝓞 K) K`. -/
theorem adelicChar_algebraMap (q : K) :
    adelicChar K (algebraMap K (AdeleRing (𝓞 K) K) q) = 1 := by
  rw [adelicChar, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def,
    infAdeleChar_algebraMap, finAdeleChar_algebraMap, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one]

end NumberField.AdelicTheta.Global
