module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusIsometry.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Extreme
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Hilbert Conjugations and Definiteness of Invertibility-Preserving Maps on Self-Adjoint Operators

This module establishes the first half of the Li–Rodman–Šemrl classification of continuous
`ℝ`-linear invertibility-preserving bijections on the space `selfAdjoint (H →L[ℂ] H)` of bounded
self-adjoint operators on a complex Hilbert space `H`:

1. **Existence of Hilbert conjugations**: every complex Hilbert space `H` admits a conjugate-linear
   isometric involution `J : H ≃ₗᵢ⋆[ℂ] H` (`∀ x, J (J x) = x`), constructed by conjugating
   coordinates in a Hilbert basis `exists_hilbertBasis ℂ H`.
2. **Definiteness of the image of the identity**: if
   `Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)` satisfies
   `IsUnit (A : H →L[ℂ] H) → IsUnit (Ψ A : H →L[ℂ] H)` for all `A`, then `Ψ 1` is either strictly
   positive or strictly negative (`IsStrictlyPositive (Ψ 1)` or `IsStrictlyPositive (-(Ψ 1))`).
   The proof rules out indefinite preimages of strictly positive operators via a Borel spectral
   perturbation to an invertible indefinite operator `A₁ = R * J * R`, followed by a symmetry
   anticommutator perturbation `J + t • W`.
3. **Reduction to unital order isomorphisms**: when `Φ 1 = 1` and `Φ` preserves invertibility in
   the forward direction, `Φ` automatically preserves and reflects the Loewner positive cone
   (`0 ≤ (Φ A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H)`), via spectral positivity in the forward
   direction and connectedness of `[0, 1]` combined with definiteness in the backward direction.

## Main declarations

- `ContinuousLinearMap.exists_hilbertConjugation`: existence of an involutive antiunitary
  `J : H ≃ₗᵢ⋆[ℂ] H` on any complex Hilbert space `H`.
- `ContinuousLinearMap.isStrictlyPositive_or_neg_of_invertibilityPreserver`: definiteness of
  `Ψ 1` for any continuous `ℝ`-linear bijection on `selfAdjoint (H →L[ℂ] H)` preserving
  invertibility in one direction.
- `ContinuousLinearMap.nonneg_iff_of_unital_invertibilityPreserver`: every unital continuous
  `ℝ`-linear bijection on `selfAdjoint (H →L[ℂ] H)` preserving invertibility in one direction is
  an order isomorphism.
- `ContinuousLinearMap.exists_jordan_star_aut_of_selfAdjoint_orderIso`: complexification of a
  unital continuous `ℝ`-linear order isomorphism on `selfAdjoint (H →L[ℂ] H)` to a `ℂ`-linear,
  adjoint- and positivity-preserving Jordan `*-`automorphism of `H →L[ℂ] H`.

## Source correspondence

- Li–Rodman–Šemrl (2003), *Linear maps on selfadjoint operators preserving invertibility, positive
  definiteness, numerical range*, Canad. Math. Bull. 46(2), 216–228, Theorem 6 (first reduction).
-/

public section

open scoped InnerProductSpace ComplexConjugate ENNReal Topology
open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne)

namespace ContinuousLinearMap

/-! ### Hilbert Conjugations -/

section HilbertConjugation

/-- Coordinatewise complex conjugation on `ℓ²(ι, ℂ)` as an involutive antiunitary equivalence. -/
private noncomputable def lpTwoConj (ι : Type*) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  let toFun : lp (fun _ : ι ↦ ℂ) 2 → lp (fun _ : ι ↦ ℂ) 2 := fun x ↦
    ⟨fun i ↦ conj (x i), by
      change Memℓp (fun i ↦ conj (x i)) 2
      have hx : Memℓp (fun i ↦ (x i : ℂ)) 2 := x.2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
      simpa only [RCLike.norm_conj] using hx⟩
  let lin : lp (fun _ : ι ↦ ℂ) 2 →ₗ⋆[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := toFun
      map_add' := fun x y ↦ by ext i; exact map_add (starRingEnd ℂ) (x i) (y i)
      map_smul' := fun c x ↦ by ext i; simp [toFun] }
  have hinv : Function.Involutive lin := fun x ↦ by ext i; simp [lin, toFun]
  { LinearEquiv.ofInvolutive lin hinv with
    norm_map' := fun x ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      congr 1; congr 1; ext i; simp [lin, toFun] }

private lemma lpTwoConj_apply (ι : Type*) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (lpTwoConj ι x) i = conj (x i) :=
  rfl

/-- Every complex Hilbert space admits a Hilbert conjugation, i.e., a conjugate-linear isometric
involution `J : H ≃ₗᵢ⋆[ℂ] H` satisfying `J (J x) = x` for all `x : H`. -/
theorem exists_hilbertConjugation (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ J : H ≃ₗᵢ⋆[ℂ] H, ∀ x : H, J (J x) = x := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  let J : H ≃ₗᵢ⋆[ℂ] H := (b.repr.trans (lpTwoConj w)).trans b.repr.symm
  refine ⟨J, fun x ↦ ?_⟩
  change b.repr.symm (lpTwoConj w (b.repr (b.repr.symm (lpTwoConj w (b.repr x))))) = x
  rw [b.repr.apply_symm_apply]
  have hcc : lpTwoConj w (lpTwoConj w (b.repr x)) = b.repr x := by
    ext i; simp only [lpTwoConj_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hcc, b.repr.symm_apply_apply]

end HilbertConjugation

/-! ### Definiteness and Order-Isomorphism Reduction -/

section Definiteness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `x * x` is a unit in a monoid, then `x` itself is a unit (no Dedekind-finiteness needed). -/
private lemma isUnit_of_mul_self_isUnit {M : Type*} [Monoid M] {x : M} (hx : IsUnit (x * x)) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  have hcomm : Commute x (u : M) := by
    change x * (u : M) = (u : M) * x
    rw [hu, mul_assoc]
  have hcomm_inv : Commute x (↑u⁻¹ : M) := hcomm.units_inv_right
  refine isUnit_iff_exists.mpr ⟨x * (↑u⁻¹ : M), ?_, ?_⟩
  · rw [← mul_assoc, ← hu, Units.mul_inv]
  · rw [hcomm_inv.eq, mul_assoc, ← hu, Units.inv_mul]

omit [CompleteSpace H] in
/-- Nonzero real scalar multiples of units in `H →L[ℂ] H` are units. -/
private lemma isUnit_real_smul {c : ℝ} {X : H →L[ℂ] H} (hc : c ≠ 0) (hX : IsUnit X) :
    IsUnit (c • X) := by
  obtain ⟨u, rfl⟩ := hX
  refine isUnit_iff_exists.mpr ⟨c⁻¹ • (↑u⁻¹ : H →L[ℂ] H), ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]

/-- A self-adjoint operator `B` within distance `δ` of an operator `A ≥ δ • 1` is strictly
positive. -/
private lemma isStrictlyPositive_of_norm_sub_lt {A B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) {δ : ℝ} (hδ : algebraMap ℝ (H →L[ℂ] H) δ ≤ A)
    (hdist : ‖B - A‖ < δ) : IsStrictlyPositive B := by
  have hδ0 : 0 ≤ δ := by linarith [norm_nonneg (B - A)]
  have hA_nonneg : 0 ≤ A := by
    refine le_trans ?_ hδ
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hδ0 zero_le_one
  have hBA_sa : IsSelfAdjoint (B - A) := hB.sub (IsSelfAdjoint.of_nonneg hA_nonneg)
  have h1 : -(algebraMap ℝ (H →L[ℂ] H) ‖B - A‖) ≤ B - A :=
    hBA_sa.neg_algebraMap_norm_le_self
  have h2 : algebraMap ℝ (H →L[ℂ] H) (δ - ‖B - A‖) ≤ B := by
    have hsub : algebraMap ℝ (H →L[ℂ] H) (δ - ‖B - A‖) =
        algebraMap ℝ (H →L[ℂ] H) δ + -(algebraMap ℝ (H →L[ℂ] H) ‖B - A‖) := by
      rw [map_sub, sub_eq_add_neg]
    rw [hsub]
    calc algebraMap ℝ (H →L[ℂ] H) δ + -(algebraMap ℝ (H →L[ℂ] H) ‖B - A‖)
        ≤ A + (B - A) := add_le_add hδ h1
      _ = B := add_sub_cancel A B
  have hpos : 0 < δ - ‖B - A‖ := sub_pos.mpr hdist
  have hsp : IsStrictlyPositive (algebraMap ℝ (H →L[ℂ] H) (δ - ‖B - A‖)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isStrictlyPositive_one.smul hpos
  exact hsp.of_le h2

/-- If `A` is a self-adjoint operator on a complex Hilbert space, then every complex spectral value
`z ∈ spectrum ℂ A` is real (`z.im = 0`). -/
private lemma im_eq_zero_of_mem_spectrum_of_isSelfAdjoint {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.im = 0 := by
  have h := hA.spectrumRestricts
  obtain ⟨r, -, hr⟩ := Set.mem_image _ _ _ |>.mp (h.algebraMap_image ▸ hz)
  rw [← hr]
  exact Complex.ofReal_im r

/-- Borel spectral perturbation of an indefinite self-adjoint operator: for any `ε > 0`, there
exist a self-adjoint symmetry `J` (`J * J = 1`), an invertible self-adjoint `R`, and unit vectors
`u, v` with `⟪u, v⟫ = 0`, `J u = u`, `J v = -v`, such that `‖R * J * R - A‖ ≤ ε`. -/
private lemma exists_borel_symmetry_factorization [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {a b : ℝ} (ha : a ∈ spectrum ℝ A) (ha_pos : 0 < a)
    (hb : b ∈ spectrum ℝ A) (hb_neg : b < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J R : H →L[ℂ] H) (u v : H),
      IsSelfAdjoint J ∧ J * J = 1 ∧
      IsSelfAdjoint R ∧ IsUnit R ∧
      ‖R * J * R - A‖ ≤ ε ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 ∧ J u = u ∧ J v = -v := by
  have : IsStarNormal A := hA.isStarNormal
  have hre_meas : Measurable (fun z : spectrum ℂ A ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp continuous_subtype_val.measurable
  -- Define the real perturbation `f_ε(x) = max x ε` for `x ≥ 0` and `min x (-ε)` for `x < 0`.
  let gReal : ℝ → ℝ := fun x ↦ if 0 ≤ x then max x ε else min x (-ε)
  have hgReal_meas : Measurable gReal := by
    refine Measurable.ite measurableSet_Ici ?_ ?_
    · exact measurable_id.max measurable_const
    · exact measurable_id.min measurable_const
  have hgReal_abs_ge : ∀ x : ℝ, ε ≤ |gReal x| := fun x ↦ by
    dsimp only [gReal]
    split_ifs with hx
    · rw [abs_of_nonneg (le_trans hε.le (le_max_right x ε))]
      exact le_max_right x ε
    · rw [abs_of_nonpos (le_trans (min_le_right x (-ε)) (by linarith))]
      linarith [min_le_right x (-ε)]
  have hgReal_sub_le : ∀ x : ℝ, |gReal x - x| ≤ ε := fun x ↦ by
    dsimp only [gReal]
    split_ifs with hx
    · by_cases hxe : x ≤ ε
      · rw [max_eq_right hxe, abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left (le_of_not_ge hxe), sub_self, abs_zero]; exact hε.le
    · push Not at hx
      by_cases hxe : -ε ≤ x
      · rw [min_eq_right hxe, abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_left (le_of_not_ge hxe), sub_self, abs_zero]; exact hε.le
  -- Bound on `‖z‖` over the compact spectrum of `A`.
  have hspec_bdd : ∀ z : spectrum ℂ A, |(z : ℂ).re| ≤ ‖A‖ := fun z ↦
    (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)
  have hgReal_bdd : ∀ z : spectrum ℂ A, |gReal (z : ℂ).re| ≤ ‖A‖ + ε := fun z ↦ by
    have h1 := hgReal_sub_le (z : ℂ).re
    have h2 := hspec_bdd z
    have htri : |gReal (z : ℂ).re| ≤ |gReal (z : ℂ).re - (z : ℂ).re| + |(z : ℂ).re| := by
      simpa only [sub_add_cancel] using abs_add_le (gReal (z : ℂ).re - (z : ℂ).re) (z : ℂ).re
    linarith
  -- Construct bounded Borel symbols `fSym` (perturbed value), `sSym` (sign), `rSym` (`√|f_ε|`),
  -- and `rInvSym` (`(√|f_ε|)⁻¹`).
  let fSym : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofFunction (fun z ↦ (gReal (z : ℂ).re : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hgReal_meas.comp hre_meas))
      ⟨‖A‖ + ε, by linarith [norm_nonneg A], fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hgReal_bdd z⟩
  let Bpos : Set (spectrum ℂ A) := {z | 0 ≤ (z : ℂ).re}
  let Bneg : Set (spectrum ℂ A) := {z | (z : ℂ).re < 0}
  have hBpos_meas : MeasurableSet Bpos := measurableSet_Ici.preimage hre_meas
  have hBneg_meas : MeasurableSet Bneg := measurableSet_Iio.preimage hre_meas
  let sSym : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.indicator Bpos hBpos_meas 1 -
      TauCeti.BoundedBorelFunction.indicator Bneg hBneg_meas 1
  let rSym : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofFunction (fun z ↦ (Real.sqrt |gReal (z : ℂ).re| : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp
          (hgReal_meas.comp hre_meas))))
      ⟨Real.sqrt (‖A‖ + ε), Real.sqrt_nonneg _, fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hgReal_bdd z)⟩
  let rInvSym : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
    TauCeti.BoundedBorelFunction.ofFunction
      (fun z ↦ (((Real.sqrt |gReal (z : ℂ).re|)⁻¹ : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (measurable_inv.comp (Real.continuous_sqrt.measurable.comp
          (continuous_abs.measurable.comp (hgReal_meas.comp hre_meas)))))
      ⟨(Real.sqrt ε)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _), fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (hgReal_abs_ge _))⟩
  -- Operator definitions via Borel calculus.
  let Ppos : H →L[ℂ] H := A.spectralPVM.proj Bpos hBpos_meas
  let Pneg : H →L[ℂ] H := A.spectralPVM.proj Bneg hBneg_meas
  let J : H →L[ℂ] H := A.borelCalculus sSym
  let R : H →L[ℂ] H := A.borelCalculus rSym
  have hJ_eq : J = Ppos - Pneg := by
    simp only [J, sSym, map_sub, ContinuousLinearMap.borelCalculus_indicator, Ppos, Pneg]
  -- Algebraic identities on symbols.
  have hsSym_val : ∀ z : spectrum ℂ A, sSym z = if 0 ≤ (z : ℂ).re then 1 else -1 := fun z ↦ by
    by_cases hx : 0 ≤ (z : ℂ).re
    · have h1 : z ∈ Bpos := hx
      have h2 : z ∉ Bneg := not_lt.mpr hx
      simp [sSym, h1, h2, hx]
    · have h1 : z ∉ Bpos := hx
      have h2 : z ∈ Bneg := lt_of_not_ge hx
      simp [sSym, h1, h2, hx]
  have hsSym_star : star sSym = sSym := by
    ext z; rw [TauCeti.BoundedBorelFunction.star_apply, hsSym_val]
    split_ifs <;> simp
  have hsSym_sq : sSym * sSym = 1 := by
    ext z; rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.one_apply,
      hsSym_val]
    split_ifs <;> simp
  have hrSym_star : star rSym = rSym := by
    ext z; simp [rSym]
  have hrSym_mul_inv : rSym * rInvSym = 1 := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.one_apply,
      rSym, rInvSym, TauCeti.BoundedBorelFunction.ofFunction_apply]
    have hne : Real.sqrt |gReal (z : ℂ).re| ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hε (hgReal_abs_ge _))).ne'
    exact_mod_cast mul_inv_cancel₀ hne
  have hrSym_inv_mul : rInvSym * rSym = 1 := by rw [mul_comm, hrSym_mul_inv]
  have hrjr : rSym * sSym * rSym = fSym := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.mul_apply, rSym, fSym,
      TauCeti.BoundedBorelFunction.ofFunction_apply, hsSym_val]
    have hsq : Real.sqrt |gReal (z : ℂ).re| * Real.sqrt |gReal (z : ℂ).re| =
        |gReal (z : ℂ).re| := Real.mul_self_sqrt (abs_nonneg _)
    split_ifs with hx
    · have hnn : 0 ≤ gReal (z : ℂ).re := by
        simp only [gReal, hx, ↓reduceIte]; exact le_trans hε.le (le_max_right _ _)
      rw [mul_one, ← Complex.ofReal_mul, hsq, abs_of_nonneg hnn]
    · have hnp : gReal (z : ℂ).re ≤ 0 := by
        simp only [gReal, hx, ↓reduceIte]; exact le_trans (min_le_right _ _) (by linarith)
      rw [mul_neg_one, ← Complex.ofReal_neg, ← Complex.ofReal_mul, neg_mul, hsq,
        abs_of_nonpos hnp, neg_neg]
  -- Transfer symbol identities to operators.
  have hJ_sa : IsSelfAdjoint J := by
    rw [IsSelfAdjoint, ← map_star, hsSym_star]
  have hJ_sq : J * J = 1 := by
    rw [← map_mul, hsSym_sq, map_one]
  have hR_sa : IsSelfAdjoint R := by
    rw [IsSelfAdjoint, ← map_star, hrSym_star]
  have hR_unit : IsUnit R :=
    isUnit_iff_exists.mpr ⟨A.borelCalculus rInvSym,
      by rw [← map_mul, hrSym_mul_inv, map_one],
      by rw [← map_mul, hrSym_inv_mul, map_one]⟩
  have hRJR_norm : ‖R * J * R - A‖ ≤ ε := by
    have hRJR : R * J * R = A.borelCalculus fSym := by
      simp only [R, J, ← map_mul, hrjr]
    let idSym : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
      TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ A))
    have hsub : R * J * R - A = A.borelCalculus (fSym - idSym) := by
      rw [map_sub, ← hRJR, A.borelCalculus_restrict_id]
    rw [hsub]
    refine A.norm_borelCalculus_le hε.le fun z ↦ ?_
    rw [TauCeti.BoundedBorelFunction.sub_apply]
    have him : (z : ℂ).im = 0 := im_eq_zero_of_mem_spectrum_of_isSelfAdjoint hA z.2
    have hz_eq : (z : ℂ) = ((z : ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    simp only [fSym, idSym, TauCeti.BoundedBorelFunction.ofFunction_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply]
    rw [hz_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hgReal_sub_le (z : ℂ).re
  -- Show `Ppos ≠ 0` and `Pneg ≠ 0` via open subsets of the spectrum containing `a > 0` and `b < 0`.
  have hPpos_ne : Ppos ≠ 0 := by
    let Upos : Set (spectrum ℂ A) := {z | 0 < (z : ℂ).re}
    have hUpos_open : IsOpen Upos :=
      isOpen_Ioi.preimage (Complex.continuous_re.comp continuous_subtype_val)
    have ha_mem : (a : ℂ) ∈ spectrum ℂ A := spectrum.algebraMap_mem ℂ ha
    have hUpos_ne : Upos.Nonempty := ⟨⟨(a : ℂ), ha_mem⟩, by simpa [Upos] using ha_pos⟩
    have hPU_ne : A.spectralPVM.proj Upos hUpos_open.measurableSet ≠ 0 :=
      A.spectralPVM_proj_ne_zero hUpos_open hUpos_ne
    intro h0
    apply hPU_ne
    have hsub : Upos ∩ Bpos = Upos :=
      Set.inter_eq_left.mpr fun z (hz : 0 < (z : ℂ).re) ↦ le_of_lt hz
    calc A.spectralPVM.proj Upos hUpos_open.measurableSet
        = A.spectralPVM.proj (Upos ∩ Bpos) (hUpos_open.measurableSet.inter hBpos_meas) :=
          A.spectralPVM.proj_congr hsub.symm _ _
      _ = A.spectralPVM.proj Upos hUpos_open.measurableSet * Ppos :=
          (A.spectralPVM.proj_inter Upos Bpos hUpos_open.measurableSet hBpos_meas).symm
      _ = 0 := by rw [h0, mul_zero]
  have hPneg_ne : Pneg ≠ 0 := by
    have hBneg_open : IsOpen Bneg :=
      isOpen_Iio.preimage (Complex.continuous_re.comp continuous_subtype_val)
    have hb_mem : (b : ℂ) ∈ spectrum ℂ A := spectrum.algebraMap_mem ℂ hb
    have hBneg_ne : Bneg.Nonempty := ⟨⟨(b : ℂ), hb_mem⟩, by simpa [Bneg] using hb_neg⟩
    exact A.spectralPVM_proj_ne_zero hBneg_open hBneg_ne
  -- Pick unit vectors `u ∈ range Ppos` and `v ∈ range Pneg`.
  obtain ⟨u₀, hu₀⟩ : ∃ x : H, Ppos x ≠ 0 := by
    by_contra hall; push Not at hall; exact hPpos_ne (ext hall)
  obtain ⟨v₀, hv₀⟩ : ∃ x : H, Pneg x ≠ 0 := by
    by_contra hall; push Not at hall; exact hPneg_ne (ext hall)
  let u : H := (‖Ppos u₀‖⁻¹ : ℂ) • Ppos u₀
  let v : H := (‖Pneg v₀‖⁻¹ : ℂ) • Pneg v₀
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hPpos_u : Ppos u = u := by
    simp only [u, map_smul]; congr 1
    exact congrArg (fun T : H →L[ℂ] H ↦ T u₀) (A.spectralPVM.proj_idem Bpos hBpos_meas)
  have hPneg_v : Pneg v = v := by
    simp only [v, map_smul]; congr 1
    exact congrArg (fun T : H →L[ℂ] H ↦ T v₀) (A.spectralPVM.proj_idem Bneg hBneg_meas)
  have hP_orth : Ppos * Pneg = 0 := by
    rw [A.spectralPVM.proj_inter,
      A.spectralPVM.proj_congr (show Bpos ∩ Bneg = ∅ by
        ext z; simp only [Bpos, Bneg, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and, not_lt]; exact id) _ MeasurableSet.empty,
      A.spectralPVM.proj_empty]
  have hP_orth' : Pneg * Ppos = 0 := by
    have := congrArg star hP_orth
    rwa [star_mul, star_zero, (A.spectralPVM.isSelfAdjoint_proj Bpos hBpos_meas).star_eq,
      (A.spectralPVM.isSelfAdjoint_proj Bneg hBneg_meas).star_eq] at this
  have huv_orth : ⟪u, v⟫_ℂ = 0 := by
    rw [← hPpos_u, ← hPneg_v,
      (A.spectralPVM.isSelfAdjoint_proj Bpos hBpos_meas).isSymmetric.apply_clm u (Pneg v)]
    have h0 : Ppos (Pneg v) = 0 := by
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T v) hP_orth
    rw [h0, inner_zero_right]
  have hJu : J u = u := by
    have h0 : Pneg u = 0 := by
      rw [← hPpos_u]
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T u) hP_orth'
    rw [hJ_eq, sub_apply, hPpos_u, h0, sub_zero]
  have hJv : J v = -v := by
    have h0 : Ppos v = 0 := by
      rw [← hPneg_v]
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T v) hP_orth
    rw [hJ_eq, sub_apply, h0, hPneg_v, zero_sub]
  exact ⟨J, R, u, v, hJ_sa, hJ_sq, hR_sa, hR_unit, hRJR_norm, hu_norm, hv_norm, huv_orth, hJu, hJv⟩

/-- If a continuous `ℝ`-linear bijection `Ψ` on `selfAdjoint (H →L[ℂ] H)` preserves invertibility
in the forward direction and sends `A₀` to a strictly positive operator, then `A₀` is semidefinite
(`0 ≤ A₀` or `A₀ ≤ 0`). -/
private lemma semidefinite_of_map_isStrictlyPositive
    (Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (hΨ : ∀ A : selfAdjoint (H →L[ℂ] H),
      IsUnit (A : H →L[ℂ] H) → IsUnit (Ψ A : H →L[ℂ] H))
    (A₀ : selfAdjoint (H →L[ℂ] H))
    (hA₀ : IsStrictlyPositive (Ψ A₀ : H →L[ℂ] H)) :
    0 ≤ (A₀ : H →L[ℂ] H) ∨ (A₀ : H →L[ℂ] H) ≤ 0 := by
  by_cases hH : Subsingleton H
  · exact Or.inl (by simp [Subsingleton.elim (A₀ : H →L[ℂ] H) 0])
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
  have : Nontrivial (H →L[ℂ] H) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact ⟨⟨1, 0, fun h ↦ hx (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T x) h)⟩⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot_pos, hnot_neg⟩ := hnot
  -- Indefiniteness yields positive and negative real spectral values of `A₀`.
  have hA₀_sa : IsSelfAdjoint (A₀ : H →L[ℂ] H) := A₀.2
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (A₀ : H →L[ℂ] H) hA₀_sa] at hnot_pos
  push Not at hnot_pos
  obtain ⟨b, hb_mem, hb_neg⟩ := hnot_pos
  have hneg_not : ¬ (0 ≤ -(A₀ : H →L[ℂ] H)) := fun h ↦ hnot_neg (neg_nonneg.mp h)
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (-(A₀ : H →L[ℂ] H))
    hA₀_sa.neg] at hneg_not
  push Not at hneg_not
  obtain ⟨a', ha'_mem, ha'_neg⟩ := hneg_not
  have ha_mem : -a' ∈ spectrum ℝ (A₀ : H →L[ℂ] H) := by
    intro hu
    apply ha'_mem
    change IsUnit (algebraMap ℝ (H →L[ℂ] H) (-a') - (A₀ : H →L[ℂ] H)) at hu
    change IsUnit (algebraMap ℝ (H →L[ℂ] H) a' - -(A₀ : H →L[ℂ] H))
    have heq : algebraMap ℝ (H →L[ℂ] H) a' - -(A₀ : H →L[ℂ] H) =
        -(algebraMap ℝ (H →L[ℂ] H) (-a') - (A₀ : H →L[ℂ] H)) := by
      rw [map_neg, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg, neg_neg]
    rw [heq]
    exact hu.neg
  have ha_pos : 0 < -a' := neg_pos.mpr ha'_neg
  -- Strict positivity of `Ψ A₀` gives a lower bound `δ • 1 ≤ Ψ A₀` (`δ > 0`).
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    (CFC.exists_pos_algebraMap_le_iff (Ψ A₀ : H →L[ℂ] H) (Ψ A₀).2).mpr
      (fun x hx ↦ hA₀.spectrum_pos hx)
  -- Continuity of `Ψ` yields `ε > 0` keeping `Ψ A₁` strictly positive whenever `‖A₁ - A₀‖ ≤ ε`.
  have hcont : ContinuousAt Ψ A₀ := Ψ.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont δ hδ_pos
  let ε : ℝ := η / 2
  have hε_pos : 0 < ε := half_pos hη_pos
  -- Borel spectral perturbation produces `J`, `R`, `u`, `v` with `‖R * J * R - A₀‖ ≤ ε`.
  obtain ⟨J, R, u, v, hJ_sa, hJ_sq, hR_sa, hR_unit, hRJR_norm, hu_norm, hv_norm, huv_orth,
    hJu, hJv⟩ := exists_borel_symmetry_factorization hA₀_sa ha_mem ha_pos hb_mem hb_neg hε_pos
  have hRJR_sa : IsSelfAdjoint (R * J * R) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hR_sa.star_eq, hJ_sa.star_eq, mul_assoc]
  let A₁ : selfAdjoint (H →L[ℂ] H) := ⟨R * J * R, hRJR_sa⟩
  have hA₁_dist : dist A₁ A₀ < η := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hRJR_norm.trans_lt (half_lt_self hη_pos)
  have hΨA₁_pos : IsStrictlyPositive (Ψ A₁ : H →L[ℂ] H) := by
    have hdist : ‖(Ψ A₁ : H →L[ℂ] H) - (Ψ A₀ : H →L[ℂ] H)‖ < δ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hη hA₁_dist
    exact isStrictlyPositive_of_norm_sub_lt (Ψ A₁).2 hδ_le hdist
  -- Normalize by `S := (Ψ A₁)^{-1/2}` and `R` so `J ↦ 1`.
  let S : H →L[ℂ] H := (Ψ A₁ : H →L[ℂ] H) ^ (-(1 / 2) : ℝ)
  have hS_pos : IsStrictlyPositive S := IsStrictlyPositive.rpow (Ψ A₁ : H →L[ℂ] H) _ hΨA₁_pos
  have hS_sa : IsSelfAdjoint S := hS_pos.isSelfAdjoint
  have hS_unit : IsUnit S := hS_pos.isUnit
  have hS_conj : S * (Ψ A₁ : H →L[ℂ] H) * S = 1 :=
    CFC.conjugate_rpow_neg_one_half (Ψ A₁ : H →L[ℂ] H) hΨA₁_pos
  -- Build the self-adjoint rank-two anticommuting operator `W = rankOne u v + rankOne v u`.
  let W : H →L[ℂ] H := rankOne ℂ u v + rankOne ℂ v u
  have hW_sa : IsSelfAdjoint W := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add, adjoint_rankOne,
      adjoint_rankOne, add_comm]
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have hv_inner : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    have hWv := congrArg (fun T : H →L[ℂ] H ↦ T v) h0
    simp only [W, add_apply, rankOne_apply, hv_inner, one_smul, huv_orth, zero_smul, add_zero,
      zero_apply] at hWv
    rw [hWv, norm_zero] at hu_norm
    norm_num at hu_norm
  have hJW_anti : J * W + W * J = 0 := by
    ext z
    simp only [add_apply, mul_def, comp_apply, W, rankOne_apply, map_add, map_smul, hJu, hJv,
      smul_neg, zero_apply]
    have h1 : ⟪v, J z⟫_ℂ = -⟪v, z⟫_ℂ := by
      rw [← hJ_sa.isSymmetric.apply_clm v z, hJv, inner_neg_left]
    have h2 : ⟪u, J z⟫_ℂ = ⟪u, z⟫_ℂ := by
      rw [← hJ_sa.isSymmetric.apply_clm u z, hJu]
    rw [h1, h2, neg_smul]
    abel
  -- For every `t : ℝ`, `(J + t • W)^2 = 1 + t^2 • (W * W)` is strictly positive, hence `J + t • W`
  -- is a unit.
  have hJW_unit : ∀ t : ℝ, IsUnit (J + (t : ℝ) • W) := fun t ↦ by
    have hsq : (J + (t : ℝ) • W) * (J + (t : ℝ) • W) = 1 + (t ^ 2 : ℝ) • (W * W) := by
      calc (J + (t : ℝ) • W) * (J + (t : ℝ) • W)
          = J * J + (t : ℝ) • (J * W + W * J) + (t * t : ℝ) • (W * W) := by
              rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
                mul_smul_comm, smul_smul, smul_add]
              abel
        _ = 1 + (t ^ 2 : ℝ) • (W * W) := by rw [hJ_sq, hJW_anti, smul_zero, add_zero, sq]
    have hWW_nonneg : 0 ≤ W * W := by
      simpa [hW_sa.star_eq] using star_mul_self_nonneg W
    have hsp : IsStrictlyPositive ((J + (t : ℝ) • W) * (J + (t : ℝ) • W)) := by
      rw [hsq]
      exact isStrictlyPositive_one.add_nonneg (smul_nonneg (sq_nonneg t) hWW_nonneg)
    exact isUnit_of_mul_self_isUnit hsp.isUnit
  -- Image `B := S * Ψ(R * W * R) * S` must have `1 + t • B` a unit for all `t : ℝ`.
  have hRWR_sa : IsSelfAdjoint (R * W * R) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hR_sa.star_eq, hW_sa.star_eq, mul_assoc]
  let W_sa : selfAdjoint (H →L[ℂ] H) := ⟨R * W * R, hRWR_sa⟩
  let B : H →L[ℂ] H := S * (Ψ W_sa : H →L[ℂ] H) * S
  have hB_sa : IsSelfAdjoint B := by
    rw [IsSelfAdjoint, star_mul, star_mul, hS_sa.star_eq, (Ψ W_sa).2.star_eq, ← mul_assoc]
  have h1tB_unit : ∀ t : ℝ, IsUnit (1 + t • B) := fun t ↦ by
    have hcomb_eq : ((A₁ + t • W_sa : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) =
        R * (J + t • W) * R := by
      rw [AddSubgroup.coe_add, selfAdjoint.val_smul]
      change R * J * R + t • (R * W * R) = R * (J + t • W) * R
      symm
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    have hcomb_unit : IsUnit ((A₁ + t • W_sa : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) := by
      rw [hcomb_eq]
      exact (hR_unit.mul (hJW_unit t)).mul hR_unit
    have hΨcomb_unit : IsUnit (Ψ (A₁ + t • W_sa) : H →L[ℂ] H) := hΨ _ hcomb_unit
    have hconj_eq : S * (Ψ (A₁ + t • W_sa) : H →L[ℂ] H) * S = 1 + t • B := by
      rw [map_add, map_smul, AddSubgroup.coe_add, selfAdjoint.val_smul, mul_add, add_mul, hS_conj,
        mul_smul_comm, smul_mul_assoc]
    rw [← hconj_eq]
    exact (hS_unit.mul hΨcomb_unit).mul hS_unit
  -- Hence `spectrum ℝ B ⊆ {0}`, forcing `B = 0`, contradicting `W ≠ 0`.
  have hspec_zero : ∀ r ∈ spectrum ℝ B, r = 0 := fun r hr ↦ by
    by_contra hr0
    have hu1 : IsUnit (1 + (-r⁻¹) • B) := h1tB_unit (-r⁻¹)
    have hscale : (r : ℝ) • (1 + (-r⁻¹) • B) = algebraMap ℝ (H →L[ℂ] H) r - B := by
      rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hr0, neg_one_smul, ← sub_eq_add_neg,
        Algebra.algebraMap_eq_smul_one]
    have hu2 : IsUnit (algebraMap ℝ (H →L[ℂ] H) r - B) := by
      rw [← hscale]
      exact isUnit_real_smul hr0 hu1
    exact hr hu2
  have hB_zero : B = 0 := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum B hB_sa with h | h
    · exact norm_eq_zero.mp (hspec_zero _ h)
    · exact norm_eq_zero.mp (neg_eq_zero.mp (hspec_zero _ h))
  -- Cancel `S` (a unit), `Ψ` (injective), and `R` (a unit) to get `W = 0`.
  have hΨW_zero : (Ψ W_sa : H →L[ℂ] H) = 0 := by
    have h1 : S * ((Ψ W_sa : H →L[ℂ] H) * S) = 0 := by simpa only [B, mul_assoc] using hB_zero
    have h2 : (Ψ W_sa : H →L[ℂ] H) * S = 0 := hS_unit.mul_right_eq_zero.mp h1
    exact hS_unit.mul_left_eq_zero.mp h2
  have hW_sa_zero : W_sa = 0 := Ψ.injective (Subtype.ext (by rw [hΨW_zero, Ψ.map_zero]; rfl))
  have hRWR_zero : R * W * R = 0 := congrArg Subtype.val hW_sa_zero
  have hRW_zero : R * W = 0 := hR_unit.mul_left_eq_zero.mp hRWR_zero
  exact hW_ne (hR_unit.mul_right_eq_zero.mp hRW_zero)

/-- Helper: if `Ψ.symm 1 ≥ 0` and `Ψ` preserves invertibility in one direction, then `Ψ 1` is
strictly positive. -/
private lemma isStrictlyPositive_map_one_of_symm_one_nonneg
    (Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (hΨ : ∀ A : selfAdjoint (H →L[ℂ] H),
      IsUnit (A : H →L[ℂ] H) → IsUnit (Ψ A : H →L[ℂ] H))
    (h0 : 0 ≤ (Ψ.symm 1 : H →L[ℂ] H)) :
    IsStrictlyPositive (Ψ 1 : H →L[ℂ] H) := by
  rw [StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) (Ψ 1 : H →L[ℂ] H) (Ψ 1).2]
  intro r hr
  by_contra hr_le
  push Not at hr_le
  have h1r_pos : 0 < 1 - r := by linarith
  let s : ℝ := (1 - r)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr h1r_pos
  have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1ms_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs_le
  let As : selfAdjoint (H →L[ℂ] H) := (1 - s) • Ψ.symm 1 + s • (1 : selfAdjoint (H →L[ℂ] H))
  have hAs_sp : IsStrictlyPositive (As : H →L[ℂ] H) :=
    (isStrictlyPositive_one.smul hs_pos).nonneg_add (smul_nonneg h1ms_nonneg h0)
  have hΨAs_unit : IsUnit (Ψ As : H →L[ℂ] H) := hΨ As hAs_sp.isUnit
  have hΨAs_eq : (Ψ As : H →L[ℂ] H) = (-s) • (algebraMap ℝ (H →L[ℂ] H) r - (Ψ 1 : H →L[ℂ] H)) := by
    have hcoeff : 1 - s = (-s) * r := by
      dsimp only [s]
      field_simp [h1r_pos.ne']
      ring
    simp only [As, map_add, map_smul, Ψ.apply_symm_apply, AddSubgroup.coe_add, selfAdjoint.val_smul,
      selfAdjoint.val_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, ← hcoeff,
      neg_smul, sub_neg_eq_add]
  rw [hΨAs_eq] at hΨAs_unit
  have hres_unit : IsUnit (algebraMap ℝ (H →L[ℂ] H) r - (Ψ 1 : H →L[ℂ] H)) := by
    have hinv := isUnit_real_smul (inv_ne_zero (neg_ne_zero.mpr hs_pos.ne')) hΨAs_unit
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hs_pos.ne'), one_smul] at hinv
  exact hr hres_unit

/-- **Definiteness of `Ψ 1`**: for any continuous `ℝ`-linear bijection `Ψ` on
`selfAdjoint (H →L[ℂ] H)` preserving invertibility in the forward direction, `Ψ 1` is either
strictly positive or strictly negative. -/
theorem isStrictlyPositive_or_neg_of_invertibilityPreserver
    (Ψ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (hΨ : ∀ A : selfAdjoint (H →L[ℂ] H),
      IsUnit (A : H →L[ℂ] H) → IsUnit (Ψ A : H →L[ℂ] H)) :
    IsStrictlyPositive (Ψ 1 : H →L[ℂ] H) ∨ IsStrictlyPositive (-(Ψ 1 : H →L[ℂ] H)) := by
  have h1_sp : IsStrictlyPositive (Ψ (Ψ.symm 1) : H →L[ℂ] H) := by
    rw [Ψ.apply_symm_apply, selfAdjoint.val_one]
    exact isStrictlyPositive_one
  rcases semidefinite_of_map_isStrictlyPositive Ψ hΨ (Ψ.symm 1) h1_sp with hpos | hneg
  · exact Or.inl (isStrictlyPositive_map_one_of_symm_one_nonneg Ψ hΨ hpos)
  · right
    let Ψneg : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H) :=
      { toFun := fun A ↦ -(Ψ A)
        invFun := fun B ↦ -(Ψ.symm B)
        map_add' := fun A B ↦ by rw [Ψ.map_add, neg_add]
        map_smul' := fun r A ↦ Subtype.ext <| by
          change -(Ψ (r • A) : H →L[ℂ] H) = r • -(Ψ A : H →L[ℂ] H)
          rw [Ψ.map_smul, selfAdjoint.val_smul, smul_neg]
        left_inv := fun A ↦ by dsimp only; rw [Ψ.symm.map_neg, Ψ.symm_apply_apply, neg_neg]
        right_inv := fun B ↦ by dsimp only; rw [Ψ.map_neg, Ψ.apply_symm_apply, neg_neg]
        continuous_toFun := Ψ.continuous.neg
        continuous_invFun := Ψ.symm.continuous.neg }
    have hΨneg : ∀ A : selfAdjoint (H →L[ℂ] H),
        IsUnit (A : H →L[ℂ] H) → IsUnit (Ψneg A : H →L[ℂ] H) := fun A hA ↦ by
      change IsUnit (-(Ψ A : H →L[ℂ] H))
      exact (hΨ A hA).neg
    have hsymm_nonneg : 0 ≤ (Ψneg.symm 1 : H →L[ℂ] H) := by
      change 0 ≤ (-(Ψ.symm 1) : H →L[ℂ] H)
      exact neg_nonneg.mpr hneg
    simpa [Ψneg] using isStrictlyPositive_map_one_of_symm_one_nonneg Ψneg hΨneg hsymm_nonneg

/-- The positive cone `{A : H →L[ℂ] H | 0 ≤ A}` is closed in the operator norm topology. -/
private lemma isClosed_nonneg_clm : IsClosed {A : H →L[ℂ] H | 0 ≤ A} := by
  have heq : {A : H →L[ℂ] H | 0 ≤ A} =
      {A : H →L[ℂ] H | A.adjoint = A} ∩ ⋂ x : H, {A : H →L[ℂ] H | 0 ≤ (⟪x, A x⟫_ℂ).re} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, nonneg_iff_isPositive]
    constructor
    · intro hA
      exact ⟨hA.isSelfAdjoint.adjoint_eq, fun x ↦ hA.re_inner_nonneg_right x⟩
    · rintro ⟨hadj, hre⟩
      refine ⟨?_, fun x ↦ ?_⟩
      · intro x y
        change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
        conv_rhs => rw [← hadj]
        exact (adjoint_inner_right A x y).symm
      · change 0 ≤ RCLike.re ⟪A x, x⟫_ℂ
        rw [← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re]
        exact hre x
  rw [heq]
  refine IsClosed.inter (isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id)
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  exact Complex.continuous_re.comp
    (continuous_const.inner ((ContinuousLinearMap.apply ℂ H x).continuous))

/-- **Order-isomorphism reduction**: every unital continuous `ℝ`-linear bijection
`Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)` preserving invertibility in one
direction preserves and reflects the Loewner positive cone. -/
theorem nonneg_iff_of_unital_invertibilityPreserver
    (Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (h1 : Φ 1 = 1)
    (hΦ : ∀ A : selfAdjoint (H →L[ℂ] H),
      IsUnit (A : H →L[ℂ] H) → IsUnit (Φ A : H →L[ℂ] H))
    (A : selfAdjoint (H →L[ℂ] H)) :
    0 ≤ (Φ A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H) := by
  constructor
  · intro hΦA
    by_cases hH : Subsingleton H
    · simp [Subsingleton.elim (A : H →L[ℂ] H) 0]
    have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    have : Nontrivial (H →L[ℂ] H) := by
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact ⟨⟨1, 0, fun h ↦ hx (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T x) h)⟩⟩
    -- Show `0 ≤ A + δ • 1` for every `δ > 0` by connectedness of `[0, 1]`.
    have hshift : ∀ δ : ℝ, 0 < δ → 0 ≤ (A : H →L[ℂ] H) + δ • (1 : H →L[ℂ] H) := fun δ hδ ↦ by
      let Aδ : selfAdjoint (H →L[ℂ] H) := A + δ • (1 : selfAdjoint (H →L[ℂ] H))
      let γ : ℝ → selfAdjoint (H →L[ℂ] H) :=
        fun t ↦ (1 - t) • (1 : selfAdjoint (H →L[ℂ] H)) + t • Aδ
      have hγ_cont : Continuous (fun t : ℝ ↦ (γ t : H →L[ℂ] H)) := by
        refine Continuous.add ?_ ?_
        · exact ((continuous_const.sub continuous_id).smul continuous_const)
        · exact (continuous_id.smul continuous_const)
      have hΦAδ_sp : IsStrictlyPositive (Φ Aδ : H →L[ℂ] H) := by
        have heq : (Φ Aδ : H →L[ℂ] H) = (Φ A : H →L[ℂ] H) + δ • (1 : H →L[ℂ] H) := by
          simp only [Aδ, Φ.map_add, Φ.map_smul, h1, AddSubgroup.coe_add, selfAdjoint.val_smul,
            selfAdjoint.val_one]
        rw [heq]
        exact (isStrictlyPositive_one.smul hδ).nonneg_add hΦA
      have hγ_semi : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (0 ≤ (γ t : H →L[ℂ] H) ∨ (γ t : H →L[ℂ] H) ≤ 0) ∧ (γ t : H →L[ℂ] H) ≠ 0 := fun t ht ↦ by
        have hΦγ_sp : IsStrictlyPositive (Φ (γ t) : H →L[ℂ] H) := by
          have heq : (Φ (γ t) : H →L[ℂ] H) =
              (1 - t) • (1 : H →L[ℂ] H) + t • (Φ Aδ : H →L[ℂ] H) := by
            simp only [γ, Φ.map_add, Φ.map_smul, h1, AddSubgroup.coe_add, selfAdjoint.val_smul,
              selfAdjoint.val_one]
          rw [heq]
          by_cases ht0 : t = 0
          · rw [ht0, sub_zero, one_smul, zero_smul, add_zero]
            exact isStrictlyPositive_one
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            exact (hΦAδ_sp.smul ht_pos).nonneg_add (smul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
        refine ⟨semidefinite_of_map_isStrictlyPositive Φ hΦ (γ t) hΦγ_sp, fun h0 ↦ ?_⟩
        have hγ0 : γ t = 0 := Subtype.ext h0
        have hΦ0 : (Φ (γ t) : H →L[ℂ] H) = 0 := by rw [hγ0, Φ.map_zero]; rfl
        rw [hΦ0] at hΦγ_sp
        exact not_isUnit_zero hΦγ_sp.isUnit
      let Spos : Set ℝ := {t | 0 ≤ (γ t : H →L[ℂ] H)}
      let Sneg : Set ℝ := {t | (γ t : H →L[ℂ] H) ≤ 0}
      have hSpos_closed : IsClosed Spos := isClosed_nonneg_clm.preimage hγ_cont
      have hSneg_closed : IsClosed Sneg := by
        have : Sneg = (fun t ↦ -(γ t : H →L[ℂ] H)) ⁻¹' {B : H →L[ℂ] H | 0 ≤ B} := by
          ext t; simp [Sneg]
        rw [this]
        exact isClosed_nonneg_clm.preimage hγ_cont.neg
      have hcover : Set.Icc (0 : ℝ) 1 ⊆ Spos ∪ Sneg := fun t ht ↦ (hγ_semi t ht).1
      have hdisj : Set.Icc (0 : ℝ) 1 ∩ (Spos ∩ Sneg) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht h1' h2'
        exact (hγ_semi t ht).2 (le_antisymm h2' h1')
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ Spos := by
        rcases (isPreconnected_iff_subset_of_disjoint_closed.mp
          (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))) Spos Sneg hSpos_closed hSneg_closed
          hcover hdisj with h | h
        · exact h
        · exfalso
          have h0 : ((1 - (0 : ℝ)) • (1 : selfAdjoint (H →L[ℂ] H)) + (0 : ℝ) • Aδ : H →L[ℂ] H) ≤
              0 := h ⟨le_rfl, zero_le_one⟩
          rw [AddSubgroup.coe_add, selfAdjoint.val_smul, sub_zero, one_smul,
            zero_smul, add_zero, selfAdjoint.val_one] at h0
          exact one_ne_zero (le_antisymm h0 zero_le_one)
      have h1mem : 0 ≤ ((1 - (1 : ℝ)) • (1 : selfAdjoint (H →L[ℂ] H)) + (1 : ℝ) • Aδ :
          H →L[ℂ] H) := hsub ⟨zero_le_one, le_rfl⟩
      dsimp only [Aδ] at h1mem
      rw [AddSubgroup.coe_add, selfAdjoint.val_smul, sub_self, zero_smul, zero_add,
        one_smul, selfAdjoint.val_one] at h1mem
      exact h1mem
    -- Let `δ → 0+` via `isClosed_nonneg_clm`.
    have htend :
        Filter.Tendsto (fun n : ℕ ↦ (A : H →L[ℂ] H) + (1 / ((n : ℝ) + 1)) • (1 : H →L[ℂ] H))
          Filter.atTop (𝓝 ((A : H →L[ℂ] H) + (0 : ℝ) • (1 : H →L[ℂ] H))) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at htend
    exact isClosed_nonneg_clm.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n ↦ hshift _ (by positivity))
  · intro hA
    rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (Φ A : H →L[ℂ] H) (Φ A).2]
    intro r hr
    by_contra hr_neg
    push Not at hr_neg
    have hmr_pos : 0 < -r := neg_pos.mpr hr_neg
    let B : selfAdjoint (H →L[ℂ] H) := A + (-r) • (1 : selfAdjoint (H →L[ℂ] H))
    have hB_sp : IsStrictlyPositive (B : H →L[ℂ] H) :=
      (isStrictlyPositive_one.smul hmr_pos).nonneg_add hA
    have hΦB_unit : IsUnit (Φ B : H →L[ℂ] H) := hΦ B hB_sp.isUnit
    have hΦB_eq : (Φ B : H →L[ℂ] H) = -(algebraMap ℝ (H →L[ℂ] H) r - (Φ A : H →L[ℂ] H)) := by
      dsimp only [B]
      rw [Φ.map_add, Φ.map_smul, h1, AddSubgroup.coe_add, selfAdjoint.val_smul,
        selfAdjoint.val_one, Algebra.algebraMap_eq_smul_one, neg_smul, neg_sub, sub_eq_add_neg,
        add_comm]
    rw [hΦB_eq] at hΦB_unit
    have hres_unit : IsUnit (algebraMap ℝ (H →L[ℂ] H) r - (Φ A : H →L[ℂ] H)) := by
      simpa only [neg_neg] using hΦB_unit.neg
    exact hr hres_unit

end Definiteness

/-! ### Complexification of Order Isomorphisms to Jordan `*-`Automorphisms -/

section JordanExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real part `2⁻¹ • (A + A†)` in `selfAdjoint (H →L[ℂ] H)`. -/
private noncomputable def realPartSA (A : H →L[ℂ] H) : selfAdjoint (H →L[ℂ] H) :=
  ⟨((2 : ℂ)⁻¹) • (A + A.adjoint), by
    change star (((2 : ℂ)⁻¹) • (A + A.adjoint)) = ((2 : ℂ)⁻¹) • (A + A.adjoint)
    rw [star_eq_adjoint, map_smulₛₗ, map_add, adjoint_adjoint]
    simp only [map_inv₀, map_ofNat, add_comm]⟩

/-- Imaginary part `(-2⁻¹ * I) • (A - A†)` in `selfAdjoint (H →L[ℂ] H)`. -/
private noncomputable def imagPartSA (A : H →L[ℂ] H) : selfAdjoint (H →L[ℂ] H) :=
  ⟨(-(2 : ℂ)⁻¹ * Complex.I) • (A - A.adjoint), by
    change star ((-(2 : ℂ)⁻¹ * Complex.I) • (A - A.adjoint)) =
      (-(2 : ℂ)⁻¹ * Complex.I) • (A - A.adjoint)
    rw [star_eq_adjoint, map_smulₛₗ, map_sub, adjoint_adjoint]
    simp only [map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I, mul_neg]
    rw [← neg_sub A A.adjoint, smul_neg, ← neg_smul, neg_neg]⟩

private lemma realPartSA_add_I_smul_imagPartSA (A : H →L[ℂ] H) :
    (realPartSA A : H →L[ℂ] H) + Complex.I • (imagPartSA A : H →L[ℂ] H) = A := by
  have hI : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
    linear_combination -(2 : ℂ)⁻¹ * Complex.I_mul_I
  ext x; simp only [realPartSA, imagPartSA, add_apply, smul_apply, sub_apply, smul_smul, hI,
    smul_add, smul_sub]; module

private lemma realPartSA_imagPartSA_of_sa (G K : selfAdjoint (H →L[ℂ] H)) :
    realPartSA ((G : H →L[ℂ] H) + Complex.I • (K : H →L[ℂ] H)) = G ∧
    imagPartSA ((G : H →L[ℂ] H) + Complex.I • (K : H →L[ℂ] H)) = K := by
  have hadj : ((G : H →L[ℂ] H) + Complex.I • (K : H →L[ℂ] H)).adjoint =
      (G : H →L[ℂ] H) - Complex.I • (K : H →L[ℂ] H) := by
    rw [map_add, map_smulₛₗ, Complex.conj_I, G.2.adjoint_eq, K.2.adjoint_eq, neg_smul,
      sub_eq_add_neg]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · change ((2 : ℂ)⁻¹) • (_ + _) = _; rw [hadj]; ext x
    simp only [smul_apply, add_apply, sub_apply]; module
  · change (-(2 : ℂ)⁻¹ * Complex.I) • (_ - _) = _; rw [hadj]
    have hI2 : (-(2 : ℂ)⁻¹ * Complex.I) * ((2 : ℂ) * Complex.I) = 1 := by
      linear_combination -Complex.I_mul_I
    ext x; simp only [smul_apply, sub_apply, add_apply]
    rw [show (G : H →L[ℂ] H) x + Complex.I • (K : H →L[ℂ] H) x -
        ((G : H →L[ℂ] H) x - Complex.I • (K : H →L[ℂ] H) x) =
        ((2 : ℂ) * Complex.I) • (K : H →L[ℂ] H) x by rw [mul_smul, two_smul]; abel,
      smul_smul, hI2, one_smul]

/-- Complexification of a continuous `ℝ`-linear equivalence on `selfAdjoint (H →L[ℂ] H)`. -/
private noncomputable def complexifySelfAdjointEquiv
    (Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H)) :
    (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) :=
  let toFun : (H →L[ℂ] H) → (H →L[ℂ] H) := fun A ↦
    (Φ (realPartSA A) : H →L[ℂ] H) + Complex.I • (Φ (imagPartSA A) : H →L[ℂ] H)
  let invFun : (H →L[ℂ] H) → (H →L[ℂ] H) := fun B ↦
    (Φ.symm (realPartSA B) : H →L[ℂ] H) + Complex.I • (Φ.symm (imagPartSA B) : H →L[ℂ] H)
  { toFun := toFun, invFun := invFun
    map_add' := fun A B ↦ by
      have hre : realPartSA (A + B) = realPartSA A + realPartSA B := Subtype.ext <| by
        change ((2 : ℂ)⁻¹) • (A + B + (A + B).adjoint) =
          ((2 : ℂ)⁻¹) • (A + A.adjoint) + ((2 : ℂ)⁻¹) • (B + B.adjoint)
        rw [map_add, ← smul_add]; congr 1; abel
      have him : imagPartSA (A + B) = imagPartSA A + imagPartSA B := Subtype.ext <| by
        change (-(2 : ℂ)⁻¹ * Complex.I) • (A + B - (A + B).adjoint) =
          (-(2 : ℂ)⁻¹ * Complex.I) • (A - A.adjoint) + (-(2 : ℂ)⁻¹ * Complex.I) • (B - B.adjoint)
        rw [map_add, ← smul_add]; congr 1; abel
      simp only [toFun, hre, him, Φ.map_add, AddSubgroup.coe_add, smul_add]; abel
    map_smul' := fun r A ↦ by
      have hadj : (r • A).adjoint = r • A.adjoint := by
        change ((r : ℂ) • A).adjoint = (r : ℂ) • A.adjoint; rw [map_smulₛₗ, Complex.conj_ofReal]
      have hre : realPartSA (r • A) = r • realPartSA A := Subtype.ext <| by
        change ((2 : ℂ)⁻¹) • (r • A + (r • A).adjoint) = r • (((2 : ℂ)⁻¹) • (A + A.adjoint))
        rw [hadj, ← smul_add, smul_comm]
      have him : imagPartSA (r • A) = r • imagPartSA A := Subtype.ext <| by
        change (-(2 : ℂ)⁻¹ * Complex.I) • (r • A - (r • A).adjoint) =
          r • ((-(2 : ℂ)⁻¹ * Complex.I) • (A - A.adjoint))
        rw [hadj, ← smul_sub, smul_comm]
      simp only [toFun, hre, him, Φ.map_smul, selfAdjoint.val_smul, RingHom.id_apply, smul_add,
        smul_comm Complex.I r]
    left_inv := fun A ↦ by
      dsimp only [toFun, invFun]
      rw [(realPartSA_imagPartSA_of_sa _ _).1, (realPartSA_imagPartSA_of_sa _ _).2,
        Φ.symm_apply_apply, Φ.symm_apply_apply, realPartSA_add_I_smul_imagPartSA]
    right_inv := fun B ↦ by
      dsimp only [toFun, invFun]
      rw [(realPartSA_imagPartSA_of_sa _ _).1, (realPartSA_imagPartSA_of_sa _ _).2,
        Φ.apply_symm_apply, Φ.apply_symm_apply, realPartSA_add_I_smul_imagPartSA] }

private lemma complexifySelfAdjointEquiv_apply_sa
    (Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (A : selfAdjoint (H →L[ℂ] H)) :
    complexifySelfAdjointEquiv Φ (A : H →L[ℂ] H) = (Φ A : H →L[ℂ] H) := by
  have h0 : (A : H →L[ℂ] H) =
      (A : H →L[ℂ] H) + Complex.I • ((0 : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) := by simp
  change (Φ (realPartSA (A : H →L[ℂ] H)) : H →L[ℂ] H) +
      Complex.I • (Φ (imagPartSA (A : H →L[ℂ] H)) : H →L[ℂ] H) = (Φ A : H →L[ℂ] H)
  conv_lhs => rw [h0]
  rw [(realPartSA_imagPartSA_of_sa _ _).1, (realPartSA_imagPartSA_of_sa _ _).2, Φ.map_zero]; simp

/-- Two orthogonal projections `P, Q` satisfy `P * Q = 0` iff `P + Q ≤ 1`. -/
private lemma isStarProjection_mul_eq_zero_iff {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ P + Q ≤ 1 := by
  constructor
  · intro hPQ
    have hQP : Q * P = 0 := by
      have := congrArg star hPQ
      rwa [star_mul, star_zero, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at this
    rw [← sub_nonneg, nonneg_iff_isPositive]
    refine IsPositive.of_isStarProjection
      ⟨by change (1 - (P + Q)) * (1 - (P + Q)) = 1 - (P + Q)
          calc (1 - (P + Q)) * (1 - (P + Q))
              = 1 - 2 • P - 2 • Q + P * P + P * Q + Q * P + Q * Q := by noncomm_ring
            _ = 1 - (P + Q) := by rw [hP.isIdempotentElem, hQ.isIdempotentElem, hPQ, hQP]; abel,
       (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub (hP.isSelfAdjoint.add hQ.isSelfAdjoint)⟩
  · intro h1PQ
    rw [← sub_nonneg, nonneg_iff_isPositive] at h1PQ; ext x
    have hQx : (1 - Q) (Q x) = 0 := by
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x)
        (show (1 - Q) * Q = 0 by rw [sub_mul, one_mul, hQ.isIdempotentElem, sub_self])
    have hnn := h1PQ.re_inner_nonneg_right (Q x)
    rw [show (1 - (P + Q)) (Q x) = (1 - Q) (Q x) - P (Q x) by simp [sub_eq_add_neg]; abel,
      hQx, zero_sub, inner_neg_right, RCLike.re_to_complex, Complex.neg_re] at hnn
    have hnorm : (⟪Q x, P (Q x)⟫_ℂ).re = ‖P (Q x)‖ ^ 2 := by
      have hP2 : P (P (Q x)) = P (Q x) :=
        congrArg (fun T : H →L[ℂ] H ↦ T (Q x)) hP.isIdempotentElem
      conv_lhs => rw [← hP2, ← hP.isSelfAdjoint.isSymmetric.apply_clm]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (P (Q x))
    rw [hnorm] at hnn
    simpa [mul_def] using norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

omit [CompleteSpace H] in
/-- Squaring a finite linear combination of mutually orthogonal idempotents. -/
private lemma finset_sum_orth_idem_sq {s : Finset ℂ} (P : ℂ → (H →L[ℂ] H))
    (hidem : ∀ c ∈ s, P c * P c = P c)
    (horth : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → P c₁ * P c₂ = 0) :
    (∑ c ∈ s, c • P c) * (∑ c ∈ s, c • P c) = ∑ c ∈ s, (c * c) • P c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single c₁]
  · rw [smul_mul_smul_comm, hidem c₁ hc₁]
  · intro c₂ hc₂ hne; rw [smul_mul_smul_comm, horth c₁ hc₁ c₂ hc₂ hne.symm, smul_zero]
  · intro hc₁'; exact absurd hc₁ hc₁'

/-- Every unital continuous `ℝ`-linear order isomorphism `Φ` on `selfAdjoint (H →L[ℂ] H)` extends
by `ℂ`-linearity to a `ℂ`-linear, adjoint-, positivity-, and projection-preserving Jordan
`*-`automorphism `Ψ` of `H →L[ℂ] H`. -/
theorem exists_jordan_star_aut_of_selfAdjoint_orderIso
    (Φ : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H))
    (h1 : Φ 1 = 1)
    (hord : ∀ A : selfAdjoint (H →L[ℂ] H), 0 ≤ (Φ A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H)) :
    ∃ Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H),
      (∀ A : selfAdjoint (H →L[ℂ] H), Ψ (A : H →L[ℂ] H) = (Φ A : H →L[ℂ] H)) ∧
      (∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A) ∧
      (∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint) ∧
      (∀ A : H →L[ℂ] H, 0 ≤ Ψ A ↔ 0 ≤ A) ∧
      (∀ P : H →L[ℂ] H, IsStarProjection (Ψ P) ↔ IsStarProjection P) ∧
      (∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A) := by
  let Ψ := complexifySelfAdjointEquiv Φ
  have hΨ_sa : ∀ A : selfAdjoint (H →L[ℂ] H), Ψ (A : H →L[ℂ] H) = (Φ A : H →L[ℂ] H) :=
    complexifySelfAdjointEquiv_apply_sa Φ
  have hΨ1 : Ψ 1 = 1 := by
    have h := hΨ_sa (1 : selfAdjoint (H →L[ℂ] H))
    rwa [selfAdjoint.val_one, h1, selfAdjoint.val_one] at h
  have hcont : Continuous Ψ := by
    have hre : Continuous (realPartSA (H := H)) := continuous_induced_rng.mpr <|
      (continuous_const (y := ((2 : ℂ)⁻¹))).smul
        (continuous_id.add ContinuousLinearMap.adjoint.continuous)
    have him : Continuous (imagPartSA (H := H)) := continuous_induced_rng.mpr <|
      (continuous_const (y := (-(2 : ℂ)⁻¹ * Complex.I))).smul
        (continuous_id.sub ContinuousLinearMap.adjoint.continuous)
    exact (continuous_subtype_val.comp (Φ.continuous.comp hre)).add
      ((continuous_const (y := Complex.I)).smul
        (continuous_subtype_val.comp (Φ.continuous.comp him)))
  have hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A := fun c A ↦ by
    have hI : ∀ B : H →L[ℂ] H, Ψ (Complex.I • B) = Complex.I • Ψ B := fun B ↦ by
      have hsplit : Complex.I • B =
          ((-(imagPartSA B) : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) +
            Complex.I • (realPartSA B : H →L[ℂ] H) := by
        conv_lhs => rw [← realPartSA_add_I_smul_imagPartSA B]
        rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]; rfl
      change (Φ (realPartSA (Complex.I • B)) : H →L[ℂ] H) +
          Complex.I • (Φ (imagPartSA (Complex.I • B)) : H →L[ℂ] H) =
        Complex.I • ((Φ (realPartSA B) : H →L[ℂ] H) +
          Complex.I • (Φ (imagPartSA B) : H →L[ℂ] H))
      rw [hsplit, (realPartSA_imagPartSA_of_sa _ _).1, (realPartSA_imagPartSA_of_sa _ _).2,
        Φ.map_neg, AddSubgroup.coe_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
        add_comm]
    have hdec : ∀ B : H →L[ℂ] H, c • B = c.re • B + c.im • (Complex.I • B) := fun B ↦ by
      change c • B = (c.re : ℂ) • B + (c.im : ℂ) • (Complex.I • B)
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [hdec A, map_add, map_smul, map_smul, hI A, ← hdec]
  have hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint := fun A ↦ by
    have hsplit : A.adjoint = (realPartSA A : H →L[ℂ] H) +
        Complex.I • ((-(imagPartSA A) : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) := by
      have h := congrArg ContinuousLinearMap.adjoint (realPartSA_add_I_smul_imagPartSA A).symm
      rw [map_add, map_smulₛₗ, Complex.conj_I, (realPartSA A).2.adjoint_eq,
        (imagPartSA A).2.adjoint_eq, neg_smul, ← smul_neg] at h
      exact h
    change (Φ (realPartSA A.adjoint) : H →L[ℂ] H) +
        Complex.I • (Φ (imagPartSA A.adjoint) : H →L[ℂ] H) =
      ((Φ (realPartSA A) : H →L[ℂ] H) + Complex.I • (Φ (imagPartSA A) : H →L[ℂ] H)).adjoint
    rw [hsplit, (realPartSA_imagPartSA_of_sa _ _).1, (realPartSA_imagPartSA_of_sa _ _).2,
      Φ.map_neg, AddSubgroup.coe_neg, smul_neg, map_add, map_smulₛₗ, Complex.conj_I,
      (Φ (realPartSA A)).2.adjoint_eq, (Φ (imagPartSA A)).2.adjoint_eq, neg_smul]
  have hpos : ∀ A : H →L[ℂ] H, 0 ≤ Ψ A ↔ 0 ≤ A := fun A ↦ by
    refine ⟨fun hΦA ↦ ?_, fun hA ↦ ?_⟩
    · have hA_sa : IsSelfAdjoint A := by
        change star A = A; rw [star_eq_adjoint]
        exact Ψ.injective (by rw [hadj, (IsSelfAdjoint.of_nonneg hΦA).adjoint_eq])
      let Asa : selfAdjoint (H →L[ℂ] H) := ⟨A, hA_sa⟩
      rw [show A = (Asa : H →L[ℂ] H) from rfl, hΨ_sa] at hΦA; exact (hord Asa).mp hΦA
    · let Asa : selfAdjoint (H →L[ℂ] H) := ⟨A, IsSelfAdjoint.of_nonneg hA⟩
      change 0 ≤ Ψ (Asa : H →L[ℂ] H); rw [hΨ_sa]; exact (hord Asa).mpr hA
  have hIcc_eq : {x : H →L[ℂ] H | 0 ≤ x} ∩ Metric.closedBall 0 1 = Set.Icc (0 : H →L[ℂ] H) 1 := by
    ext x
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      CStarAlgebra.mem_Icc_iff_norm_le_one]
  have hmem_Icc : ∀ A : H →L[ℂ] H,
      Ψ A ∈ Set.Icc (0 : H →L[ℂ] H) 1 ↔ A ∈ Set.Icc (0 : H →L[ℂ] H) 1 := fun A ↦ by
    rw [Set.mem_Icc, Set.mem_Icc, hpos A]
    refine and_congr_right fun _ ↦ ?_
    calc Ψ A ≤ 1 ↔ 0 ≤ 1 - Ψ A := sub_nonneg.symm
      _ ↔ 0 ≤ Ψ (1 - A) := by rw [map_sub, hΨ1]
      _ ↔ 0 ≤ 1 - A := hpos (1 - A)
      _ ↔ A ≤ 1 := sub_nonneg
  have hproj : ∀ P : H →L[ℂ] H, IsStarProjection (Ψ P) ↔ IsStarProjection P := fun P ↦ by
    rw [isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall,
      isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall, hIcc_eq]
    simp only [mem_extremePoints_iff_left, hmem_Icc]
    refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ⟨t, s, ht, hs, hts, hlin⟩ ↦
      Ψ.injective (h (Ψ a) ((hmem_Icc a).mpr ha) (Ψ b) ((hmem_Icc b).mpr hb)
        ⟨t, s, ht, hs, hts, by rw [← map_smul, ← map_smul, ← map_add, hlin]⟩),
      fun h a ha b hb ⟨t, s, ht, hs, hts, hlin⟩ ↦ ?_⟩
    have ha' : Ψ.symm a ∈ Set.Icc (0 : H →L[ℂ] H) 1 := by rwa [← hmem_Icc, Ψ.apply_symm_apply]
    have hb' : Ψ.symm b ∈ Set.Icc (0 : H →L[ℂ] H) 1 := by rwa [← hmem_Icc, Ψ.apply_symm_apply]
    have hlin' : t • Ψ.symm a + s • Ψ.symm b = P := Ψ.injective <| by
      rw [map_add, map_smul, map_smul, Ψ.apply_symm_apply, Ψ.apply_symm_apply, hlin]
    rw [← Ψ.apply_symm_apply a, h (Ψ.symm a) ha' (Ψ.symm b) hb' ⟨t, s, ht, hs, hts, hlin'⟩]
  have horth : ∀ {P Q : H →L[ℂ] H}, IsStarProjection P → IsStarProjection Q →
      P * Q = 0 → Ψ P * Ψ Q = 0 := fun hP hQ hPQ ↦ by
    rw [isStarProjection_mul_eq_zero_iff ((hproj _).mpr hP) ((hproj _).mpr hQ),
      ← sub_nonneg, ← hΨ1, ← map_add, ← map_sub, hpos, sub_nonneg]
    exact (isStarProjection_mul_eq_zero_iff hP hQ).mp hPQ
  have hsq_sa : ∀ A : H →L[ℂ] H, IsSelfAdjoint A → Ψ (A * A) = Ψ A * Ψ A := fun A hA ↦ by
    have : IsStarNormal A := hA.isStarNormal
    have hBorel : ∀ f : TauCeti.BoundedBorelFunction (spectrum ℂ A),
        Ψ (A.borelCalculus f * A.borelCalculus f) =
          Ψ (A.borelCalculus f) * Ψ (A.borelCalculus f) := fun f ↦ by
      induction f using TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
      | hp =>
        have hbc : Continuous A.borelCalculus := by
          rw [← A.integral_spectralPVM]; exact A.spectralPVM.continuous_integral
        exact isClosed_eq (hcont.comp (hbc.mul hbc)) ((hcont.comp hbc).mul (hcont.comp hbc))
      | ih s =>
        rw [← A.integral_spectralPVM, A.spectralPVM.integral_ofSimpleFunc s]
        let PVM := A.spectralPVM
        let Pf : ℂ → (H →L[ℂ] H) := fun c ↦ PVM.proj (s ⁻¹' {c}) (s.measurableSet_fiber c)
        have hP_proj : ∀ c ∈ s.range, IsStarProjection (Pf c) :=
          fun c _ ↦ ⟨PVM.proj_idem _ _, PVM.isSelfAdjoint_proj _ _⟩
        have hP_orth : ∀ c₁ ∈ s.range, ∀ c₂ ∈ s.range, c₁ ≠ c₂ → Pf c₁ * Pf c₂ = 0 :=
          fun c₁ _ c₂ _ hne ↦ by
            rw [PVM.proj_inter, PVM.proj_congr (show s ⁻¹' {c₁} ∩ s ⁻¹' {c₂} = ∅ by
              ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              exact fun h1' h2' ↦ hne (h1'.symm.trans h2')) _ MeasurableSet.empty, PVM.proj_empty]
        have hL := finset_sum_orth_idem_sq Pf (fun c hc ↦ (hP_proj c hc).isIdempotentElem) hP_orth
        have hR := finset_sum_orth_idem_sq (fun c ↦ Ψ (Pf c))
          (fun c hc ↦ ((hproj _).mpr (hP_proj c hc)).isIdempotentElem)
          (fun c₁ hc₁ c₂ hc₂ hne ↦ horth (hP_proj c₁ hc₁) (hP_proj c₂ hc₂)
            (hP_orth c₁ hc₁ c₂ hc₂ hne))
        simp_rw [map_sum, hsmul] at hR ⊢
        rw [hL, map_sum, hR]; exact Finset.sum_congr rfl fun c _ ↦ hsmul (c * c) _
    simpa [A.borelCalculus_restrict_id] using hBorel (TauCeti.BoundedBorelFunction.ofContinuousMap
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)))
  have hpol : ∀ {X Y : H →L[ℂ] H}, Ψ (X * X) = Ψ X * Ψ X → Ψ (Y * Y) = Ψ Y * Ψ Y →
      Ψ ((X + Y) * (X + Y)) = Ψ (X + Y) * Ψ (X + Y) →
      Ψ (X * Y + Y * X) = Ψ X * Ψ Y + Ψ Y * Ψ X := fun {X Y} hX hY hXY ↦ by
    have hL : Ψ ((X + Y) * (X + Y)) = Ψ X * Ψ X + Ψ Y * Ψ Y + Ψ (X * Y + Y * X) := by
      rw [show (X + Y) * (X + Y) = X * X + Y * Y + (X * Y + Y * X) by noncomm_ring,
        map_add, map_add, hX, hY]
    have hR : Ψ (X + Y) * Ψ (X + Y) = Ψ X * Ψ X + Ψ Y * Ψ Y + (Ψ X * Ψ Y + Ψ Y * Ψ X) := by
      rw [map_add]; noncomm_ring
    exact add_left_cancel (hL.symm.trans (hXY.trans hR))
  have hsq_all : ∀ A : H →L[ℂ] H, Ψ (A * A) = Ψ A * Ψ A := fun A ↦ by
    obtain ⟨G, K, hG, hK, hA_eq, _⟩ := exists_isSelfAdjoint_cartesian_decomp A
    have hGK := hpol (hsq_sa G hG) (hsq_sa K hK) (hsq_sa (G + K) (hG.add hK))
    have hexp : ∀ X Y : H →L[ℂ] H, (X + Complex.I • Y) * (X + Complex.I • Y) =
        X * X - Y * Y + Complex.I • (X * Y + Y * X) := fun X Y ↦ by
      rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]; abel
    rw [hA_eq, hexp G K, map_add, map_sub, hsmul, hsq_sa G hG, hsq_sa K hK, hGK, map_add, hsmul,
      hexp (Ψ G) (Ψ K)]
  exact ⟨Ψ, hΨ_sa, hsmul, hadj, hpos, hproj,
    fun A B ↦ hpol (hsq_all A) (hsq_all B) (hsq_all (A + B))⟩

end JordanExtension

end ContinuousLinearMap
