/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Lebesgue Nullity of Zero Sets of Nonzero Real Multivariate Polynomials

This module establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
that the zero locus `{x : Fin m → ℝ | MvPolynomial.eval x P = 0}` of any nonzero real multivariate
polynomial `P : MvPolynomial (Fin m) ℝ` has `m`-dimensional Lebesgue measure zero, together with
countable-union, finite-dimensional inner product space, and `RCLike` / complex coordinate-space
extensions.

The proof proceeds by induction on the number of variables `m`:
- For `m = 0`, `MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)` identifies `P ≠ 0` with a nonzero scalar
  `c : ℝ`, so its zero set in `Fin 0 → ℝ` is empty.
- For `m + 1`, splitting off the zeroth variable via `MvPolynomial.finSuccEquiv ℝ m` yields a
  nonzero univariate polynomial `Q : Polynomial (MvPolynomial (Fin m) ℝ)` whose leading coefficient
  is nonzero. By the induction hypothesis, `Q.leadingCoeff` vanishes only on a Lebesgue-null set in
  `Fin m → ℝ`; off this null set, specializing `Q` at `s : Fin m → ℝ` produces a nonzero univariate
  polynomial over `ℝ`, whose root set is finite and hence has `1`-dimensional Lebesgue measure zero.
  Applying `MeasurePreserving` of `MeasurableEquiv.piFinSuccAbove` at index `0` and Tonelli's
  theorem (`Measure.prod_apply_symm`) concludes the induction.

Transfer to any finite-dimensional real inner product space `E` equipped with an `ℝ`-linear
equivalence `e : E ≃ₗ[ℝ] (Fin m → ℝ)` follows from uniqueness of additive Haar measure
(`Measure.isAddLeftInvariant_eq_smul`). Specializing to `Fin l → 𝕜` for an `RCLike` field `𝕜` with
`(RCLike.I : 𝕜) ≠ 0` (in particular `𝕜 = ℂ`) yields Lebesgue nullity of real-polynomial zero sets
in real and imaginary coordinates.

## Main definitions

- `MeasureTheory.realCoordsPiRCLike`: canonical `ℝ`-linear equivalence
  `(Fin l → 𝕜) ≃ₗ[ℝ] (Fin (l + l) → ℝ)` splitting each coordinate into real and imaginary parts
  for an `RCLike` field `𝕜` with `(RCLike.I : 𝕜) ≠ 0`.
- `MeasureTheory.realCoordsPiComplex`: specialization of `MeasureTheory.realCoordsPiRCLike` to `ℂ`.

## Main results

- `MeasureTheory.volume_zeroSet_mvPolynomial_eq_zero`: Lebesgue nullity of the zero locus of any
  nonzero `P : MvPolynomial (Fin m) ℝ`.
- `MeasureTheory.ae_eval_mvPolynomial_ne_zero`: almost-everywhere nonvanishing of a nonzero real
  multivariate polynomial on `Fin m → ℝ`.
- `MeasureTheory.volume_iUnion_zeroSet_mvPolynomial_eq_zero`: Lebesgue nullity of countable unions
  of zero sets of nonzero real multivariate polynomials.
- `MeasureTheory.volume_preimage_zeroSet_mvPolynomial_eq_zero`: pullback along any `ℝ`-linear
  equivalence `e : E ≃ₗ[ℝ] (Fin m → ℝ)` from a finite-dimensional real inner product space `E`.
- `MeasureTheory.volume_zeroSet_rclike_pi_eq_zero`,
  `MeasureTheory.volume_zeroSet_complex_pi_eq_zero`: Lebesgue nullity of real-polynomial zero sets
  in real and imaginary coordinates on `Fin l → 𝕜` and `Fin l → ℂ`.
- `MeasureTheory.volume_zeroSet_mvPolynomial_zero_sharpness`,
  `MeasureTheory.volume_zeroSet_rclike_real_sharpness`: hypothesis-sharpness results showing that
  `P ≠ 0` and `(RCLike.I : 𝕜) ≠ 0` cannot be omitted.

## References

- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1969 (reprint 1996), §2.6.5,
  `doi:10.1007/978-3-642-62010-2`.
- V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
- R. Caron and T. Traynor, "The Zero Set of a Polynomial", 2005,
  `doi:10.13140/rg.2.1.4432.8169`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

section RealEuclidean

private lemma volume_zeroSet_mvPolynomial_zero {P : MvPolynomial (Fin 0) ℝ} (hP : P ≠ 0) :
    volume {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = 0 := by
  have hc : P.coeff 0 ≠ 0 := by
    simpa using (map_ne_zero_iff _ (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective).mpr hP
  have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
    simpa [MvPolynomial.isEmptyAlgEquiv_symm_apply] using
      ((MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).symm_apply_apply P).symm
  have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
    ext x
    rw [hP_eq]
    simp [hc]
  rw [hempty, measure_empty]

private lemma measurableSet_zeroSet_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    MeasurableSet {x : Fin m → ℝ | MvPolynomial.eval x P = 0} :=
  (isClosed_singleton.preimage (MvPolynomial.continuous_eval (p := P))).measurableSet

private lemma volume_slice_zeroSet_eq_zero {m : ℕ} {P : MvPolynomial (Fin (m + 1)) ℝ}
    {s : Fin m → ℝ}
    (hs : MvPolynomial.eval s (MvPolynomial.finSuccEquiv ℝ m P).leadingCoeff ≠ 0) :
    volume {y : ℝ | MvPolynomial.eval (Fin.cons y s) P = 0} = 0 := by
  let Q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
  let qs : Polynomial ℝ := Polynomial.map (MvPolynomial.eval s) Q
  have hqs_ne : qs ≠ 0 := by
    intro h0
    have hcoeff : qs.coeff Q.natDegree = 0 := by simp [h0]
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hcoeff
    exact hs hcoeff
  have hsub : {y : ℝ | MvPolynomial.eval (Fin.cons y s) P = 0} =
      {y : ℝ | qs.IsRoot y} := by
    ext y
    simp [qs, Q, Polynomial.IsRoot.def, MvPolynomial.eval_eq_eval_mv_eval']
  rw [hsub]
  exact (Polynomial.finite_setOfPred_isRoot hqs_ne).measure_zero volume

/-- The zero locus `{x : Fin m → ℝ | MvPolynomial.eval x P = 0}` of any nonzero multivariate
polynomial `P : MvPolynomial (Fin m) ℝ` has `m`-dimensional Lebesgue measure zero. -/
theorem volume_zeroSet_mvPolynomial_eq_zero :
    ∀ {m : ℕ} {P : MvPolynomial (Fin m) ℝ}, P ≠ 0 →
      volume {x : Fin m → ℝ | MvPolynomial.eval x P = 0} = 0
  | 0, _, hP => volume_zeroSet_mvPolynomial_zero hP
  | m + 1, P, hP => by
    -- Step 1: Split off the zeroth variable; its leading coefficient is nonzero.
    let Q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
    have hQ : Q ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ m).injective).mpr hP
    have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    -- Step 2: Reduce to a Tonelli integral over `s : Fin m → ℝ`.
    let Z : Set (Fin (m + 1) → ℝ) := {x | MvPolynomial.eval x P = 0}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hpre_meas : MeasurableSet (e.symm ⁻¹' Z) :=
      e.symm.measurable (measurableSet_zeroSet_mvPolynomial P)
    have hvolZ : volume Z = (volume.prod volume) (e.symm ⁻¹' Z) := by
      rw [← hmp.map_eq, MeasurableEquiv.map_apply]
      congr 1
      ext x
      simp
    rw [show {x : Fin (m + 1) → ℝ | MvPolynomial.eval x P = 0} = Z from rfl,
      hvolZ, Measure.prod_apply_symm hpre_meas]
    -- Step 3: Apply the induction hypothesis to `Q.leadingCoeff` and root-finiteness on slices.
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ s : Fin m → ℝ, MvPolynomial.eval s Q.leadingCoeff ≠ 0 := by
      rw [ae_iff]
      simpa using volume_zeroSet_mvPolynomial_eq_zero hlead
    filter_upwards [hae] with s hs
    have hslice : (fun y : ℝ ↦ (y, s)) ⁻¹' (e.symm ⁻¹' Z) =
        {y : ℝ | MvPolynomial.eval (Fin.cons y s) P = 0} := by
      ext y
      simp [Z, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hslice]
    exact volume_slice_zeroSet_eq_zero hs

/-- A nonzero multivariate polynomial `P : MvPolynomial (Fin m) ℝ` is nonzero almost everywhere
with respect to Lebesgue measure on `Fin m → ℝ`. -/
theorem ae_eval_mvPolynomial_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0) :
    ∀ᵐ x : Fin m → ℝ, MvPolynomial.eval x P ≠ 0 := by
  rw [ae_iff]
  simpa using volume_zeroSet_mvPolynomial_eq_zero hP

/-- Any countable (and in particular finite) union of zero sets of nonzero real multivariate
polynomials on `Fin m → ℝ` has `m`-dimensional Lebesgue measure zero. -/
theorem volume_iUnion_zeroSet_mvPolynomial_eq_zero {ι : Type*} [Countable ι] {m : ℕ}
    {P : ι → MvPolynomial (Fin m) ℝ} (hP : ∀ i, P i ≠ 0) :
    volume (⋃ i, {x : Fin m → ℝ | MvPolynomial.eval x (P i) = 0}) = 0 :=
  measure_iUnion_null fun i ↦ volume_zeroSet_mvPolynomial_eq_zero (hP i)

end RealEuclidean

section InnerProductAndRCLike

private lemma volume_preimage_zeroSet_mvPolynomial_eq_zero_of_isAddHaarMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] {m : ℕ}
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0) :
    volume {v : E | MvPolynomial.eval (e v) P = 0} = 0 := by
  let eCL : E ≃L[ℝ] (Fin m → ℝ) := e.toContinuousLinearEquiv
  have heCL : Measure.IsAddHaarMeasure ((volume : Measure E).map eCL) :=
    eCL.isAddHaarMeasure_map (volume : Measure E)
  have hsmul : ((volume : Measure E).map eCL) =
      Measure.addHaarScalarFactor ((volume : Measure E).map eCL)
        (volume : Measure (Fin m → ℝ)) • (volume : Measure (Fin m → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let Z : Set (Fin m → ℝ) := {x | MvPolynomial.eval x P = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_zeroSet_mvPolynomial P
  have hmap : ((volume : Measure E).map eCL) Z = volume (eCL ⁻¹' Z) :=
    Measure.map_apply eCL.continuous.measurable hZ_meas
  rw [hsmul] at hmap
  change (Measure.map (⇑eCL) volume).addHaarScalarFactor volume * volume Z =
    volume (⇑eCL ⁻¹' Z) at hmap
  rw [volume_zeroSet_mvPolynomial_eq_zero hP, mul_zero] at hmap
  simpa [Z, eCL] using hmap.symm

/-- If `E` is a finite-dimensional real inner product space equipped with an `ℝ`-linear
equivalence `e : E ≃ₗ[ℝ] (Fin m → ℝ)`, then the pullback `{v : E | MvPolynomial.eval (e v) P = 0}`
of the zero set of any nonzero polynomial `P : MvPolynomial (Fin m) ℝ` has zero canonical Lebesgue
measure in `E`. -/
theorem volume_preimage_zeroSet_mvPolynomial_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0) :
    volume {v : E | MvPolynomial.eval (e v) P = 0} = 0 :=
  volume_preimage_zeroSet_mvPolynomial_eq_zero_of_isAddHaarMeasure e hP

/-- The canonical `ℝ`-linear equivalence `(Fin l → 𝕜) ≃ₗ[ℝ] (Fin (l + l) → ℝ)` splitting each
coordinate of `c : Fin l → 𝕜` into its real part (`Fin.castAdd l i`) and imaginary part
(`Fin.natAdd l i`), for any `RCLike` field `𝕜` with `(RCLike.I : 𝕜) ≠ 0`. -/
@[expose]
noncomputable def realCoordsPiRCLike (𝕜 : Type*) [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) (l : ℕ) :
    (Fin l → 𝕜) ≃ₗ[ℝ] (Fin (l + l) → ℝ) where
  toFun c := Fin.addCases (fun i ↦ RCLike.re (c i)) (fun i ↦ RCLike.im (c i))
  map_add' c₁ c₂ := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [Fin.addCases_left, Pi.add_apply, map_add]
    · simp only [Fin.addCases_right, Pi.add_apply, map_add]
  map_smul' r c := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [Fin.addCases_left, Pi.smul_apply, RCLike.smul_re, RingHom.id_apply, smul_eq_mul]
    · simp only [Fin.addCases_right, Pi.smul_apply, RCLike.smul_im, RingHom.id_apply, smul_eq_mul]
  invFun x i := (x (Fin.castAdd l i) : 𝕜) + (x (Fin.natAdd l i) : 𝕜) * RCLike.I
  left_inv c := by
    ext i
    simp only [Fin.addCases_left, Fin.addCases_right, RCLike.re_add_im]
  right_inv x := by
    have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [Fin.addCases_left, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul,
        RCLike.I_re, mul_zero, add_zero]
    · simp only [Fin.addCases_right, map_add, RCLike.ofReal_im, RCLike.im_ofReal_mul,
        himI, mul_one, zero_add]

/-- Coordinate formula for `MeasureTheory.realCoordsPiRCLike`. -/
theorem realCoordsPiRCLike_apply {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) (l : ℕ)
    (c : Fin l → 𝕜) (k : Fin (l + l)) :
    realCoordsPiRCLike 𝕜 hI l c k =
      Fin.addCases (fun i ↦ RCLike.re (c i)) (fun i ↦ RCLike.im (c i)) k :=
  rfl

@[simp]
theorem realCoordsPiRCLike_apply_castAdd {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) (l : ℕ)
    (c : Fin l → 𝕜) (i : Fin l) :
    realCoordsPiRCLike 𝕜 hI l c (Fin.castAdd l i) = RCLike.re (c i) := by
  simp only [realCoordsPiRCLike_apply, Fin.addCases_left]

@[simp]
theorem realCoordsPiRCLike_apply_natAdd {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) (l : ℕ)
    (c : Fin l → 𝕜) (i : Fin l) :
    realCoordsPiRCLike 𝕜 hI l c (i.addNat l) = RCLike.im (c i) := by
  simp only [realCoordsPiRCLike_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_right]

@[simp]
theorem realCoordsPiRCLike_symm_apply {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) (l : ℕ)
    (x : Fin (l + l) → ℝ) (i : Fin l) :
    (realCoordsPiRCLike 𝕜 hI l).symm x i =
      (x (Fin.castAdd l i) : 𝕜) + (x (Fin.natAdd l i) : 𝕜) * RCLike.I :=
  rfl

/-- For any `RCLike` field `𝕜` equipped with an additive Haar measure and `(RCLike.I : 𝕜) ≠ 0`,
and any nonzero polynomial `P : MvPolynomial (Fin (l + l)) ℝ`, the zero locus
`{c : Fin l → 𝕜 | MvPolynomial.eval (realCoordsPiRCLike 𝕜 hI l c) P = 0}` has zero canonical
Lebesgue measure in `Fin l → 𝕜`. -/
theorem volume_zeroSet_rclike_pi_eq_zero {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜]
    [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume : Measure 𝕜)]
    (hI : (RCLike.I : 𝕜) ≠ 0) {l : ℕ} {P : MvPolynomial (Fin (l + l)) ℝ} (hP : P ≠ 0) :
    volume {c : Fin l → 𝕜 | MvPolynomial.eval (realCoordsPiRCLike 𝕜 hI l c) P = 0} = 0 :=
  volume_preimage_zeroSet_mvPolynomial_eq_zero_of_isAddHaarMeasure
    (realCoordsPiRCLike 𝕜 hI l) hP

/-- The canonical `ℝ`-linear equivalence `(Fin l → ℂ) ≃ₗ[ℝ] (Fin (l + l) → ℝ)` splitting each
complex coordinate into its real and imaginary parts. -/
@[expose]
noncomputable def realCoordsPiComplex (l : ℕ) : (Fin l → ℂ) ≃ₗ[ℝ] (Fin (l + l) → ℝ) :=
  realCoordsPiRCLike ℂ Complex.I_ne_zero l

@[simp]
theorem realCoordsPiComplex_apply_castAdd (l : ℕ) (c : Fin l → ℂ) (i : Fin l) :
    realCoordsPiComplex l c (Fin.castAdd l i) = (c i).re :=
  realCoordsPiRCLike_apply_castAdd Complex.I_ne_zero l c i

@[simp]
theorem realCoordsPiComplex_apply_natAdd (l : ℕ) (c : Fin l → ℂ) (i : Fin l) :
    realCoordsPiComplex l c (i.addNat l) = (c i).im :=
  realCoordsPiRCLike_apply_natAdd Complex.I_ne_zero l c i

/-- For any nonzero real multivariate polynomial `P : MvPolynomial (Fin (l + l)) ℝ`, the set of
complex vectors `c : Fin l → ℂ` on whose real and imaginary coordinates `P` vanishes has zero
Lebesgue measure. -/
theorem volume_zeroSet_complex_pi_eq_zero {l : ℕ} {P : MvPolynomial (Fin (l + l)) ℝ}
    (hP : P ≠ 0) :
    volume {c : Fin l → ℂ | MvPolynomial.eval (realCoordsPiComplex l c) P = 0} = 0 :=
  volume_zeroSet_rclike_pi_eq_zero Complex.I_ne_zero hP

end InnerProductAndRCLike

section Witnesses

/-- Non-vacuity witness on `Fin 2 → ℝ`: the unit-circle polynomial
`P = X 0 ^ 2 + X 1 ^ 2 - 1` is nonzero and its zero locus has `2`-dimensional Lebesgue measure
zero. -/
theorem volume_zeroSet_mvPolynomial_nonvacuous_witness :
    let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    P ≠ 0 ∧ volume {x : Fin 2 → ℝ | MvPolynomial.eval x P = 0} = 0 := by
  intro P
  have hP : P ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h0
    simp [P] at heval
  exact ⟨hP, volume_zeroSet_mvPolynomial_eq_zero hP⟩

/-- Sharpness witness showing that the nonvanishing hypothesis `P ≠ 0` cannot be omitted: for
`P = 0 : MvPolynomial (Fin 1) ℝ`, the zero set is all of `Fin 1 → ℝ`, which has infinite
Lebesgue measure. -/
theorem volume_zeroSet_mvPolynomial_zero_sharpness :
    volume {x : Fin 1 → ℝ | MvPolynomial.eval x (0 : MvPolynomial (Fin 1) ℝ) = 0} = ⊤ := by
  simp

/-- Sharpness witness showing that the non-realness hypothesis `(RCLike.I : 𝕜) ≠ 0` in
`MeasureTheory.volume_zeroSet_rclike_pi_eq_zero` cannot be omitted: when `𝕜 = ℝ` and `l = 1`,
the nonzero polynomial `X 1 : MvPolynomial (Fin 2) ℝ` evaluates to `RCLike.im (c 0) = 0` for
every `c : Fin 1 → ℝ`, so its zero set has infinite Lebesgue measure. -/
theorem volume_zeroSet_rclike_real_sharpness :
    let P : MvPolynomial (Fin (1 + 1)) ℝ := MvPolynomial.X 1
    let coords : (Fin 1 → ℝ) → (Fin (1 + 1) → ℝ) := fun c k ↦
      Sum.elim (fun i ↦ RCLike.re (c i)) (fun i ↦ RCLike.im (c i)) (finSumFinEquiv.symm k)
    P ≠ 0 ∧ volume {c : Fin 1 → ℝ | MvPolynomial.eval (coords c) P = 0} = ⊤ := by
  intro P coords
  have hP : P ≠ 0 := MvPolynomial.X_ne_zero 1
  have huniv : {c : Fin 1 → ℝ | MvPolynomial.eval (coords c) P = 0} = univ := by
    ext c
    have h1 : (1 : Fin (1 + 1)) = finSumFinEquiv (Sum.inr 0) := rfl
    simp [P, coords, h1]
  exact ⟨hP, by simp [huniv]⟩

end Witnesses

end MeasureTheory
