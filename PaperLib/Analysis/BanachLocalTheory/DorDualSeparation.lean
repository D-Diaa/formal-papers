module

public import PaperLib.Analysis.NormedSpace.PrimaryLp
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Dual Separation and Weak-* Compactness for Dor's Disjointness Lemma

This module establishes the Hahn--Banach separation and weak-* compactness step of L. E. Dor's
disjointness lemma in `MeasureTheory.lpUnitInterval ℝ 1` (`L¹([0, 1]; ℝ)`):

1. **The dual witness set `MeasureTheory.dorDualSet`**: for a family `f : ι → lpUnitInterval ℝ 1`
   and `θ : ℝ`, `dorDualSet f θ` consists of families `φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1)` of
   nonnegative sub-Markov functionals (`0 ≤ φ i x` and `∑ i ∈ s, φ i x ≤ ∫₀¹ x` for `x ≥ 0` a.e.)
   satisfying `θ² ≤ φ i |f i|` for all `i`.
2. **Convexity and weak-* compactness**: `MeasureTheory.dorDualSet_convex` and
   `MeasureTheory.dorDualSet_isCompact` show that `dorDualSet f θ` is convex and compact in the
   product weak-* topology.
3. **Nonemptiness via Hahn--Banach separation**: for `‖f i‖₁ ≤ 1` and `θ > 0` satisfying the
   `ℓ¹`-lower bound `θ ∑ |aᵢ| ≤ ‖∑ aᵢ fᵢ‖₁`, `MeasureTheory.dorDualSet_fin_nonempty` separates
   `{y | ∫₀¹ maxᵢ yᵢ(t)⁺ dt < θ²}` from the convex hull of `{eⱼ ⊗ |fⱼ|}` to construct a finite
   witness, and `MeasureTheory.dorDualSet_nat_nonempty` extends it to `ι = ℕ` by intersecting
   nested weak-* compact approximations.

## Main declarations

- `MeasureTheory.dorDualSet`, `MeasureTheory.dorDualSet_def`, `MeasureTheory.dorDualSet_convex`,
  `MeasureTheory.dorDualSet_isCompact`: dual sub-Markov witness set and its convexity and weak-*
  compactness.
- `MeasureTheory.dorDualSet_fin_nonempty`, `MeasureTheory.dorDualSet_nat_nonempty`: existence of
  dual witnesses for finite and countable `ℓ¹`-sequences in `MeasureTheory.lpUnitInterval ℝ 1`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

section DorHelpers

private abbrev μIcc : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem μIcc_univ : μIcc Set.univ = 1 := by
  simp [μIcc, Real.volume_Icc]

private instance instIsProbabilityMeasureμIcc : IsProbabilityMeasure μIcc :=
  ⟨μIcc_univ⟩

/-! ### Section 1: `L¹[0, 1]` lattice, integral, and Cauchy--Schwarz helpers -/

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μIcc) :
    Integrable (fun t ↦ ∑ i ∈ s, g i t) μIcc := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s', g j t) = fun t ↦ g i t + ∑ j ∈ s', g j t := by
      ext t; exact Finset.sum_insert hi
    rw [heq]
    exact (hg i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μIcc) :
    ∫ t, (∑ i ∈ s, g i t) ∂μIcc = ∑ i ∈ s, ∫ t, g i t ∂μIcc := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s', g j t) = fun t ↦ g i t + ∑ j ∈ s', g j t := by
      ext t; exact Finset.sum_insert hi
    rw [heq, integral_add (hg i (Finset.mem_insert_self i s'))
      (integrable_sum_finset s' g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma integral_abs_coeFn_eq_norm (x : lpUnitInterval ℝ 1) :
    ∫ t, |(x : ℝ → ℝ) t| ∂μIcc = ‖x‖ := by
  simpa [Real.norm_eq_abs] using (L1.norm_eq_integral_norm x).symm

private lemma coeFn_abs_ae (x : lpUnitInterval ℝ 1) :
    ((|x| : lpUnitInterval ℝ 1) : ℝ → ℝ) =ᵐ[μIcc] fun t ↦ |(x : ℝ → ℝ) t| := by
  dsimp [μIcc]; exact Lp.coeFn_abs x

private lemma integral_coeFn_abs_eq_norm (x : lpUnitInterval ℝ 1) :
    ∫ t, ((|x| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc = ‖x‖ := by
  rw [integral_congr_ae (coeFn_abs_ae x), integral_abs_coeFn_eq_norm]

private lemma coeFn_abs_nonneg (x : lpUnitInterval ℝ 1) :
    (0 : ℝ → ℝ) ≤ᵐ[μIcc] ((|x| : lpUnitInterval ℝ 1) : ℝ → ℝ) := by
  filter_upwards [coeFn_abs_ae x] with t ht
  rw [Pi.zero_apply, ht]
  exact abs_nonneg _

private lemma coeFn_posPart_nonneg (x : lpUnitInterval ℝ 1) :
    (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑(x ⊔ 0) := by
  filter_upwards [Lp.coeFn_sup x 0, Lp.coeFn_zero ℝ 1 μIcc] with t ht h0
  rw [Pi.zero_apply, ht, Pi.sup_apply, h0, Pi.zero_apply]
  exact le_max_right _ _

private lemma posPart_sub_negPart (x : lpUnitInterval ℝ 1) :
    (x ⊔ 0) - ((-x) ⊔ 0) = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (x ⊔ 0) ((-x) ⊔ 0), Lp.coeFn_sup x 0,
    Lp.coeFn_sup (-x) 0, Lp.coeFn_neg x, Lp.coeFn_zero ℝ 1 μIcc]
    with t hsub hsup1 hsup2 hneg h0
  rw [hsub, Pi.sub_apply, hsup1, hsup2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
    Pi.zero_apply]
  exact max_zero_sub_max_neg_zero_eq_self (x t)

private lemma posPart_add_negPart (x : lpUnitInterval ℝ 1) :
    (x ⊔ 0) + ((-x) ⊔ 0) = |x| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (x ⊔ 0) ((-x) ⊔ 0), Lp.coeFn_sup x 0,
    Lp.coeFn_sup (-x) 0, Lp.coeFn_neg x, Lp.coeFn_zero ℝ 1 μIcc, coeFn_abs_ae x]
    with t hadd hsup1 hsup2 hneg h0 habs_t
  rw [hadd, Pi.add_apply, hsup1, hsup2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
    Pi.zero_apply, habs_t]
  rcases le_total (x t) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]

private lemma integrable_sqrt_mul_sqrt {u v : ℝ → ℝ} (hu : Integrable u μIcc)
    (hv : Integrable v μIcc) : Integrable (fun t ↦ √(u t) * √(v t)) μIcc := by
  have hmeas : AEStronglyMeasurable (fun t ↦ √(u t) * √(v t)) μIcc :=
    (hu.aestronglyMeasurable.aemeasurable.sqrt.mul
      hv.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  refine (hu.norm.add hv.norm).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  have hsq : 0 ≤ (√(u t) - √(v t)) ^ 2 := sq_nonneg _
  have h2 : 2 * (√(u t) * √(v t)) ≤ √(u t) ^ 2 + √(v t) ^ 2 := by linarith
  have hsu : √(u t) ^ 2 ≤ ‖u t‖ := by
    rcases le_total 0 (u t) with h | h
    · rw [Real.sq_sqrt h, Real.norm_of_nonneg h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, sq, mul_zero]; exact norm_nonneg _
  have hsv : √(v t) ^ 2 ≤ ‖v t‖ := by
    rcases le_total 0 (v t) with h | h
    · rw [Real.sq_sqrt h, Real.norm_of_nonneg h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, sq, mul_zero]; exact norm_nonneg _
  have hnn : 0 ≤ √(u t) * √(v t) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Pi.add_apply, Real.norm_of_nonneg hnn]
  linarith

private lemma integral_sqrt_mul_sqrt_sq_le {u v : ℝ → ℝ} (hu : Integrable u μIcc)
    (hv : Integrable v μIcc) (hu0 : 0 ≤ᵐ[μIcc] u) (hv0 : 0 ≤ᵐ[μIcc] v) :
    (∫ t, √(u t) * √(v t) ∂μIcc) ^ 2 ≤ (∫ t, u t ∂μIcc) * (∫ t, v t ∂μIcc) := by
  set A := ∫ t, u t ∂μIcc
  set B := ∫ t, v t ∂μIcc
  have hA0 : 0 ≤ A := integral_nonneg_of_ae hu0
  have hB0 : 0 ≤ B := integral_nonneg_of_ae hv0
  have h0_le : 0 ≤ ∫ t, √(u t) * √(v t) ∂μIcc :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hz : (∫ a : ℝ, (0 : ℝ → ℝ) a ∂μIcc) = 0 := integral_zero _ _
  rcases eq_or_lt_of_le hA0 with hA | hA_pos
  · have hu_zero : u =ᵐ[μIcc] 0 := (integral_eq_zero_iff_of_nonneg_ae hu0 hu).1 hA.symm
    have hprod : (fun t ↦ √(u t) * √(v t)) =ᵐ[μIcc] 0 := by
      filter_upwards [hu_zero] with t ht; simp [ht]
    rw [integral_congr_ae hprod, hz, zero_pow two_ne_zero]
    exact mul_nonneg hA0 hB0
  · rcases eq_or_lt_of_le hB0 with hB | hB_pos
    · have hv_zero : v =ᵐ[μIcc] 0 := (integral_eq_zero_iff_of_nonneg_ae hv0 hv).1 hB.symm
      have hprod : (fun t ↦ √(u t) * √(v t)) =ᵐ[μIcc] 0 := by
        filter_upwards [hv_zero] with t ht; simp [ht]
      rw [integral_congr_ae hprod, hz, zero_pow two_ne_zero]
      exact mul_nonneg hA0 hB0
    · set c : ℝ := √(B / A)
      have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hB_pos hA_pos)
      have hpt : (fun t ↦ 2 * (√(u t) * √(v t))) ≤ᵐ[μIcc] fun t ↦ c * u t + c⁻¹ * v t := by
        filter_upwards [hu0, hv0] with t hut hvt
        have hsq : 0 ≤ (√c * √(u t) - √(c⁻¹) * √(v t)) ^ 2 := sq_nonneg _
        have hc3 : √c * √(c⁻¹) = 1 := by
          rw [← Real.sqrt_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', Real.sqrt_one]
        have hcalc : (√c * √(u t) - √(c⁻¹) * √(v t)) ^ 2 =
            c * u t + c⁻¹ * v t - 2 * (√(u t) * √(v t)) := by
          calc (√c * √(u t) - √(c⁻¹) * √(v t)) ^ 2
              = √c ^ 2 * √(u t) ^ 2 + √(c⁻¹) ^ 2 * √(v t) ^ 2 -
                  2 * (√c * √(c⁻¹)) * (√(u t) * √(v t)) := by ring
            _ = c * u t + c⁻¹ * v t - 2 * (√(u t) * √(v t)) := by
                rw [Real.sq_sqrt hc_pos.le, Real.sq_sqrt (inv_nonneg.2 hc_pos.le), hc3,
                  Real.sq_sqrt hut, Real.sq_sqrt hvt, mul_one]
        linarith
      have hle_int : ∫ t, 2 * (√(u t) * √(v t)) ∂μIcc ≤ ∫ t, (c * u t + c⁻¹ * v t) ∂μIcc :=
        integral_mono_ae ((integrable_sqrt_mul_sqrt hu hv).const_mul 2)
          ((hu.const_mul c).add (hv.const_mul c⁻¹)) hpt
      rw [integral_const_mul, integral_add (hu.const_mul c) (hv.const_mul c⁻¹),
        integral_const_mul, integral_const_mul] at hle_int
      have hc_sq : c ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB0 hA0)
      have h1 : c * A = √(A * B) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
        rw [mul_pow, hc_sq, Real.sq_sqrt (by positivity)]; field_simp [hA_pos.ne']
      have h2 : c⁻¹ * B = √(A * B) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
        rw [mul_pow, inv_pow, hc_sq, Real.sq_sqrt (by positivity)]
        field_simp [hA_pos.ne', hB_pos.ne']
      have hle : ∫ t, √(u t) * √(v t) ∂μIcc ≤ √(A * B) := by linarith
      calc (∫ t, √(u t) * √(v t) ∂μIcc) ^ 2 ≤ √(A * B) ^ 2 :=
            pow_le_pow_left₀ h0_le hle 2
        _ = A * B := Real.sq_sqrt (mul_nonneg hA0 hB0)

private lemma expect_abs_sum_units_le_sqrt_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    (𝔼 ε : Fin n → ℤˣ, |∑ i, (ε i : ℝ) * v i|) ≤ √(∑ i, v i ^ 2) := by
  have h12 : TauCeti.rademacherMomentKhintchine 1 v ≤ TauCeti.rademacherSecondMoment v :=
    TauCeti.rademacherMoment_one_le_rademacherSecondMoment v
  have hlhs : TauCeti.rademacherMomentKhintchine 1 v =
      𝔼 ε : Fin n → ℤˣ, |∑ i, (ε i : ℝ) * v i| := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine expect_congr rfl fun ε _ ↦ ?_
    rw [Real.rpow_one, Real.norm_eq_abs]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  have hrhs : TauCeti.rademacherSecondMoment v = √(∑ i, v i ^ 2) := by
    rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℝ v]
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, v i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (WithLp.toLp 2 v)
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  simpa [hlhs, hrhs] using h12

end DorHelpers

/-! ### Section 2: The dual compact convex set `dorDualSet` -/

section DorDualSet

/-- The dual sub-Markov witness set `dorDualSet f θ` in `ι → WeakDual ℝ (lpUnitInterval ℝ 1)`
associated to `f : ι → lpUnitInterval ℝ 1` and `θ : ℝ`: families `(φᵢ)` of nonnegative
functionals satisfying `∑ i ∈ s, φᵢ(x) ≤ ∫₀¹ x` for nonnegative `x ∈ L¹[0, 1]` and
`θ² ≤ φᵢ(|fᵢ|)` for every `i`. -/
def dorDualSet {ι : Type*} (f : ι → lpUnitInterval ℝ 1) (θ : ℝ) :
    Set (ι → WeakDual ℝ (lpUnitInterval ℝ 1)) :=
  {φ | (∀ i (x : lpUnitInterval ℝ 1),
      (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] ⇑x → 0 ≤ φ i x) ∧
    (∀ (s : Finset ι) (x : lpUnitInterval ℝ 1),
      (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] ⇑x →
        ∑ i ∈ s, φ i x ≤ ∫ t, (x : ℝ → ℝ) t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    (∀ i, θ ^ 2 ≤ φ i |f i|)}

/-- Definitional equality for `MeasureTheory.dorDualSet`. -/
theorem dorDualSet_def {ι : Type*} (f : ι → lpUnitInterval ℝ 1) (θ : ℝ) :
    dorDualSet f θ =
      {φ | (∀ i (x : lpUnitInterval ℝ 1),
          (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] ⇑x → 0 ≤ φ i x) ∧
        (∀ (s : Finset ι) (x : lpUnitInterval ℝ 1),
          (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] ⇑x →
            ∑ i ∈ s, φ i x ≤
              ∫ t, (x : ℝ → ℝ) t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
        (∀ i, θ ^ 2 ≤ φ i |f i|)} :=
  rfl

/-- `MeasureTheory.dorDualSet f θ` is convex. -/
theorem dorDualSet_convex {ι : Type*} (f : ι → lpUnitInterval ℝ 1) (θ : ℝ) :
    Convex ℝ (dorDualSet f θ) := by
  rintro φ₁ ⟨h1a, h1b, h1c⟩ φ₂ ⟨h2a, h2b, h2c⟩ a b ha hb hab
  refine ⟨fun i x hx ↦ ?_, fun s x hx ↦ ?_, fun i ↦ ?_⟩
  · change 0 ≤ a * φ₁ i x + b * φ₂ i x
    exact add_nonneg (mul_nonneg ha (h1a i x hx)) (mul_nonneg hb (h2a i x hx))
  · have hterm : ∀ i, (a • φ₁ + b • φ₂) i x = a * φ₁ i x + b * φ₂ i x := fun _ ↦ rfl
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ i ∈ s, φ₁ i x + b * ∑ i ∈ s, φ₂ i x
        ≤ a * ∫ t, (x : ℝ → ℝ) t ∂μIcc + b * ∫ t, (x : ℝ → ℝ) t ∂μIcc := by
          gcongr
          · exact h1b s x hx
          · exact h2b s x hx
      _ = (a + b) * ∫ t, (x : ℝ → ℝ) t ∂μIcc := by ring
      _ = ∫ t, (x : ℝ → ℝ) t ∂μIcc := by rw [hab, one_mul]
  · change θ ^ 2 ≤ a * φ₁ i |f i| + b * φ₂ i |f i|
    calc θ ^ 2 = a * θ ^ 2 + b * θ ^ 2 := by rw [← add_mul, hab, one_mul]
      _ ≤ a * φ₁ i |f i| + b * φ₂ i |f i| := by
          gcongr
          · exact h1c i
          · exact h2c i

private lemma dorDualSet_opNorm_le_one {ι : Type*} (f : ι → lpUnitInterval ℝ 1) (θ : ℝ)
    {φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1)} (hφ : φ ∈ dorDualSet f θ) (i : ι) :
    ‖WeakDual.toStrongDual (φ i)‖ ≤ 1 := by
  rcases hφ with ⟨hpos, hsum, _⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let xPos := x ⊔ 0
  let xNeg := (-x) ⊔ 0
  have h1 : 0 ≤ φ i xPos := hpos i xPos (coeFn_posPart_nonneg x)
  have h2 : 0 ≤ φ i xNeg := hpos i xNeg (coeFn_posPart_nonneg (-x))
  have hval : WeakDual.toStrongDual (φ i) x = φ i xPos - φ i xNeg := by
    rw [WeakDual.toStrongDual_apply]
    conv_lhs => rw [← posPart_sub_negPart x]
    exact map_sub (φ i) xPos xNeg
  rw [hval, Real.norm_eq_abs]
  calc |φ i xPos - φ i xNeg| ≤ |φ i xPos| + |φ i xNeg| := abs_sub _ _
    _ = φ i xPos + φ i xNeg := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
    _ = φ i |x| := by rw [← map_add (φ i) xPos xNeg, posPart_add_negPart x]
    _ = ∑ j ∈ ({i} : Finset ι), φ j |x| := (Finset.sum_singleton _ _).symm
    _ ≤ ∫ t, ((|x| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc := hsum {i} |x| (coeFn_abs_nonneg x)
    _ = ‖x‖ := integral_coeFn_abs_eq_norm x

private lemma dorDualSet_isClosed {ι : Type*} (f : ι → lpUnitInterval ℝ 1) (θ : ℝ) :
    IsClosed (dorDualSet f θ) := by
  have heval : ∀ (i : ι) (x : lpUnitInterval ℝ 1),
      Continuous fun φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1) ↦ φ i x :=
    fun i x ↦ (WeakDual.eval_continuous x).comp (continuous_apply i)
  have h1 : IsClosed
      {φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1) |
        ∀ i (x : lpUnitInterval ℝ 1), (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x → 0 ≤ φ i x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (heval i x)
  have h2 : IsClosed
      {φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1) |
        ∀ (s : Finset ι) (x : lpUnitInterval ℝ 1), (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x →
          ∑ i ∈ s, φ i x ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun s ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1) ↦ ∑ i ∈ s, φ i x := by
      classical
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert i s' hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (heval i x).add ih
    exact isClosed_le hcont continuous_const
  have h3 : IsClosed
      {φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1) | ∀ i, θ ^ 2 ≤ φ i |f i|} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (heval i |f i|)
  exact h1.inter (h2.inter h3)

/-- `MeasureTheory.dorDualSet f θ` is compact in the product weak-* topology. -/
theorem dorDualSet_isCompact {ι : Type*} (f : ι → lpUnitInterval ℝ 1) (θ : ℝ) :
    IsCompact (dorDualSet f θ) := by
  let B : Set (WeakDual ℝ (lpUnitInterval ℝ 1)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hbox : IsCompact (Set.univ.pi fun _ : ι ↦ B) :=
    isCompact_univ_pi fun _ ↦ WeakDual.isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset (dorDualSet_isClosed f θ) fun φ hφ i _ ↦ ?_
  simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact dorDualSet_opNorm_le_one f θ hφ i

end DorDualSet

/-! ### Section 3: Hahn--Banach separation for finite `n` and compactness extension to `ℕ` -/

section SeparationAndExtension

private def singleLp (n : ℕ) (i : Fin n) :
    lpUnitInterval ℝ 1 →L[ℝ] (Fin n → lpUnitInterval ℝ 1) :=
  LinearMap.mkContinuous
    { toFun := fun x : lpUnitInterval ℝ 1 ↦ Pi.single i x
      map_add' := fun x y ↦ by
        ext j; by_cases h : j = i <;> simp [h]
      map_smul' := fun c x ↦ by
        ext j; by_cases h : j = i <;> simp [h] }
    1
    fun x ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h]

private lemma singleLp_apply {n : ℕ} (i : Fin n) (x : lpUnitInterval ℝ 1) :
    singleLp n i x = Pi.single i x := by
  simp [singleLp]

private def supPosFun {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y : Fin n → lpUnitInterval ℝ 1) (t : ℝ) : ℝ :=
  Finset.univ.sup' hn fun i ↦ max ((y i : ℝ → ℝ) t) 0

private lemma supPosFun_nonneg {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y : Fin n → lpUnitInterval ℝ 1) (t : ℝ) :
    0 ≤ supPosFun hn y t := by
  obtain ⟨i₀, hi₀⟩ := hn
  exact le_trans (le_max_right _ _) (Finset.le_sup' (fun i ↦ max ((y i : ℝ → ℝ) t) 0) hi₀)

private lemma supPosFun_le_sum_abs {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y : Fin n → lpUnitInterval ℝ 1) (t : ℝ) :
    supPosFun hn y t ≤ ∑ i : Fin n, |(y i : ℝ → ℝ) t| := by
  refine Finset.sup'_le hn _ fun i _ ↦ ?_
  calc max ((y i : ℝ → ℝ) t) 0 ≤ |(y i : ℝ → ℝ) t| := max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ ∑ j : Fin n, |(y j : ℝ → ℝ) t| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg ((y j : ℝ → ℝ) t)) (Finset.mem_univ i)

private lemma aestronglyMeasurable_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μIcc) :
    AEStronglyMeasurable (fun t ↦ s.sup' hs fun i ↦ g i t) μIcc := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert i s' hi ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg i (Finset.mem_singleton_self i)
    · have heq : (fun t ↦ (insert i s').sup' hs fun j ↦ g j t) =
          fun t ↦ g i t ⊔ s'.sup' hs' fun j ↦ g j t := by
        ext t; exact Finset.sup'_insert hs' (fun j ↦ g j t)
      rw [heq]
      exact (hg i (Finset.mem_insert_self i s')).sup
        (ih hs' fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integrable_supPosFun {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y : Fin n → lpUnitInterval ℝ 1) : Integrable (supPosFun hn y) μIcc := by
  have hmeas : AEStronglyMeasurable (supPosFun hn y) μIcc :=
    aestronglyMeasurable_sup' Finset.univ hn (fun i t ↦ max ((y i : ℝ → ℝ) t) 0) fun i _ ↦
      (Lp.aestronglyMeasurable (y i)).sup aestronglyMeasurable_const
  have hdom : Integrable (fun t ↦ ∑ i : Fin n, |(y i : ℝ → ℝ) t|) μIcc :=
    integrable_sum_finset Finset.univ _ fun i _ ↦ (L1.integrable_coeFn (y i)).norm
  refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (supPosFun_nonneg hn y t)]
  exact supPosFun_le_sum_abs hn y t

private def dorSublinear {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y : Fin n → lpUnitInterval ℝ 1) : ℝ :=
  ∫ t, supPosFun hn y t ∂μIcc

private lemma dorSublinear_zero {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty) :
    dorSublinear hn 0 = 0 := by
  have hae : supPosFun hn (0 : Fin n → lpUnitInterval ℝ 1) =ᵐ[μIcc] 0 := by
    have h0 : ∀ᵐ t ∂μIcc, ∀ i : Fin n, ((0 : lpUnitInterval ℝ 1) : ℝ → ℝ) t = 0 :=
      ae_all_iff.2 fun _ ↦ Lp.coeFn_zero ℝ 1 μIcc
    filter_upwards [h0] with t _
    simp [supPosFun]
  have hz : (∫ a : ℝ, (0 : ℝ → ℝ) a ∂μIcc) = 0 := integral_zero _ _
  rw [dorSublinear, integral_congr_ae hae, hz]

private lemma dorSublinear_le_sum_norm {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y : Fin n → lpUnitInterval ℝ 1) : dorSublinear hn y ≤ ∑ i : Fin n, ‖y i‖ := by
  have hdom : Integrable (fun t ↦ ∑ i : Fin n, |(y i : ℝ → ℝ) t|) μIcc :=
    integrable_sum_finset Finset.univ _ fun i _ ↦ (L1.integrable_coeFn (y i)).norm
  calc dorSublinear hn y ≤ ∫ t, ∑ i : Fin n, |(y i : ℝ → ℝ) t| ∂μIcc :=
        integral_mono (integrable_supPosFun hn y) hdom (supPosFun_le_sum_abs hn y)
    _ = ∑ i : Fin n, ∫ t, |(y i : ℝ → ℝ) t| ∂μIcc :=
        integral_sum_finset Finset.univ _ fun i _ ↦ (L1.integrable_coeFn (y i)).norm
    _ = ∑ i : Fin n, ‖y i‖ :=
        Finset.sum_congr rfl fun i _ ↦ integral_abs_coeFn_eq_norm (y i)

private lemma dorSublinear_add_le {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (y z : Fin n → lpUnitInterval ℝ 1) :
    dorSublinear hn (y + z) ≤ dorSublinear hn y + dorSublinear hn z := by
  have hadd : ∀ᵐ t ∂μIcc, ∀ i : Fin n, ((y + z) i : ℝ → ℝ) t = (y i : ℝ → ℝ) t + (z i : ℝ → ℝ) t :=
    ae_all_iff.2 fun i ↦ Lp.coeFn_add (y i) (z i)
  have hpt : supPosFun hn (y + z) ≤ᵐ[μIcc] fun t ↦ supPosFun hn y t + supPosFun hn z t := by
    filter_upwards [hadd] with t ht
    refine Finset.sup'_le hn _ fun i _ ↦ ?_
    rw [ht i]
    have hmax : max ((y i : ℝ → ℝ) t + (z i : ℝ → ℝ) t) 0 ≤
        max ((y i : ℝ → ℝ) t) 0 + max ((z i : ℝ → ℝ) t) 0 := by
      rcases le_total ((y i : ℝ → ℝ) t) 0 with hy | hy <;>
        rcases le_total ((z i : ℝ → ℝ) t) 0 with hz | hz <;>
        simp [hy, hz] <;> linarith
    have hy_le : max ((y i : ℝ → ℝ) t) 0 ≤ supPosFun hn y t :=
      Finset.le_sup' (fun j ↦ max ((y j : ℝ → ℝ) t) 0) (Finset.mem_univ i)
    have hz_le : max ((z i : ℝ → ℝ) t) 0 ≤ supPosFun hn z t :=
      Finset.le_sup' (fun j ↦ max ((z j : ℝ → ℝ) t) 0) (Finset.mem_univ i)
    linarith
  calc dorSublinear hn (y + z)
      ≤ ∫ t, (supPosFun hn y t + supPosFun hn z t) ∂μIcc :=
        integral_mono_ae (integrable_supPosFun hn (y + z))
          ((integrable_supPosFun hn y).add (integrable_supPosFun hn z)) hpt
    _ = dorSublinear hn y + dorSublinear hn z :=
        integral_add (integrable_supPosFun hn y) (integrable_supPosFun hn z)

private lemma dorSublinear_smul_of_nonneg {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (y : Fin n → lpUnitInterval ℝ 1) :
    dorSublinear hn (c • y) = c * dorSublinear hn y := by
  have hsm : ∀ᵐ t ∂μIcc, ∀ i : Fin n, ((c • y) i : ℝ → ℝ) t = c * (y i : ℝ → ℝ) t :=
    ae_all_iff.2 fun i ↦ Lp.coeFn_smul c (y i)
  have hae : supPosFun hn (c • y) =ᵐ[μIcc] fun t ↦ c * supPosFun hn y t := by
    filter_upwards [hsm] with t ht
    apply le_antisymm
    · refine Finset.sup'_le hn _ fun i _ ↦ ?_
      rw [ht i]
      exact max_le
        (mul_le_mul_of_nonneg_left
          ((le_max_left _ _).trans
            (Finset.le_sup' (fun j ↦ max ((y j : ℝ → ℝ) t) 0) (Finset.mem_univ i))) hc)
        (mul_nonneg hc (supPosFun_nonneg hn y t))
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · rw [zero_mul]
        exact supPosFun_nonneg hn ((0 : ℝ) • y) t
      · rw [← le_div_iff₀' hc_pos]
        refine Finset.sup'_le hn _ fun i _ ↦ ?_
        rw [le_div_iff₀' hc_pos]
        have hmul_max : c * max ((y i : ℝ → ℝ) t) 0 = max (c * (y i : ℝ → ℝ) t) 0 := by
          rw [mul_max_of_nonneg ((y i : ℝ → ℝ) t) (0 : ℝ) hc, mul_zero]
        rw [hmul_max, ← ht i]
        exact Finset.le_sup' (fun j ↦ max (((c • y) j : ℝ → ℝ) t) 0) (Finset.mem_univ i)
  rw [dorSublinear]
  change ∫ t, supPosFun hn (c • y) t ∂μIcc = c * ∫ t, supPosFun hn y t ∂μIcc
  rw [integral_congr_ae hae, integral_const_mul]

private lemma dorSublinear_continuous {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty) :
    Continuous (dorSublinear hn) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / (n + 1 : ℝ), by positivity, fun z hzy ↦ ?_⟩
  have h1 : dorSublinear hn z - dorSublinear hn y ≤ ∑ i : Fin n, ‖z i - y i‖ := by
    have hadd := dorSublinear_add_le hn (z - y) y
    rw [sub_add_cancel] at hadd
    exact (sub_le_iff_le_add.2 hadd).trans (dorSublinear_le_sum_norm hn (z - y))
  have h2 : dorSublinear hn y - dorSublinear hn z ≤ ∑ i : Fin n, ‖y i - z i‖ := by
    have hadd := dorSublinear_add_le hn (y - z) z
    rw [sub_add_cancel] at hadd
    exact (sub_le_iff_le_add.2 hadd).trans (dorSublinear_le_sum_norm hn (y - z))
  have hsum : ∑ i : Fin n, ‖z i - y i‖ = ∑ i : Fin n, ‖y i - z i‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (z i) (y i)
  have hle_n : ∑ i : Fin n, ‖z i - y i‖ ≤ (n : ℝ) * dist z y := by
    calc ∑ i : Fin n, ‖z i - y i‖
        ≤ ∑ _i : Fin n, ‖z - y‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm (z - y) i
      _ = (n : ℝ) * dist z y := by simp [dist_eq_norm]
  have hdist : dist (dorSublinear hn z) (dorSublinear hn y) ≤ (n : ℝ) * dist z y := by
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨h1.trans hle_n, h2.trans (hsum ▸ hle_n)⟩
  have hn_lt : (n : ℝ) * dist z y < ε := by
    calc (n : ℝ) * dist z y ≤ (n : ℝ) * (ε / (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hzy.le (Nat.cast_nonneg n)
      _ < (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact lt_of_le_of_lt hdist hn_lt

private lemma dorSublinear_const_of_nonneg {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    {x : lpUnitInterval ℝ 1} (hx : (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x) :
    dorSublinear hn (fun _ ↦ x) = ∫ t, (x : ℝ → ℝ) t ∂μIcc := by
  have hae : supPosFun hn (fun _ : Fin n ↦ x) =ᵐ[μIcc] ⇑x := by
    filter_upwards [hx] with t ht
    have hxt : (0 : ℝ) ≤ (x : ℝ → ℝ) t := ht
    obtain ⟨i₀, hi₀⟩ := id hn
    refine le_antisymm (Finset.sup'_le hn _ fun _ _ ↦ (max_eq_left hxt).le) ?_
    calc (x : ℝ → ℝ) t = max ((x : ℝ → ℝ) t) 0 := (max_eq_left hxt).symm
      _ ≤ supPosFun hn (fun _ : Fin n ↦ x) t :=
          Finset.le_sup' (fun _ ↦ max ((x : ℝ → ℝ) t) 0) hi₀
  rw [dorSublinear, integral_congr_ae hae]

private lemma dorSublinear_neg_single_of_nonneg {n : ℕ}
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (i : Fin n) {x : lpUnitInterval ℝ 1}
    (hx : (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x) :
    dorSublinear hn (-Pi.single i x) = 0 := by
  let y : Fin n → lpUnitInterval ℝ 1 := -Pi.single i x
  have hneg : ⇑(-x) =ᵐ[μIcc] fun t ↦ -((x : ℝ → ℝ) t) := Lp.coeFn_neg x
  have hzero : ⇑(0 : lpUnitInterval ℝ 1) =ᵐ[μIcc] 0 := Lp.coeFn_zero ℝ 1 μIcc
  have hae : supPosFun hn y =ᵐ[μIcc] 0 := by
    filter_upwards [hx, hneg, hzero] with t hxt hnt h0t
    have hxt' : (0 : ℝ) ≤ (x : ℝ → ℝ) t := hxt
    rw [Pi.zero_apply]
    dsimp [supPosFun]
    refine le_antisymm (Finset.sup'_le hn _ fun j _ ↦ ?_) ?_
    · by_cases hij : j = i
      · have hyj : y j = -x := by simp [y, hij]
        rw [hyj, hnt]
        exact max_le (neg_nonpos.2 hxt') le_rfl
      · have hyj : y j = 0 := by simp [y, hij]
        rw [hyj, h0t, Pi.zero_apply, max_self]
    · exact le_trans (le_max_right ((y i : ℝ → ℝ) t) 0)
        (Finset.le_sup' (fun j ↦ max ((y j : ℝ → ℝ) t) 0) (Finset.mem_univ i))
  have hz : (∫ a : ℝ, (0 : ℝ → ℝ) a ∂μIcc) = 0 := integral_zero _ _
  rw [dorSublinear]
  change ∫ t, supPosFun hn y t ∂μIcc = 0
  rw [integral_congr_ae hae, hz]

private lemma dorSublinear_ge_of_convexComb {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (f : Fin n → lpUnitInterval ℝ 1) {θ : ℝ} (hθ : 0 < θ) (hf_norm : ∀ i, ‖f i‖ ≤ 1)
    (hf_l1 : ∀ a : Fin n → ℝ, θ * ∑ i, |a i| ≤ ‖∑ i, a i • f i‖)
    {b : Fin n → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∑ i, b i = 1) :
    θ ^ 2 ≤ dorSublinear hn (fun i ↦ b i • |f i|) := by
  have h_eps : ∀ ε : Fin n → ℤˣ,
      θ ≤ ∫ t, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)| ∂μIcc := by
    intro ε
    have hnorm_sum : ∑ i : Fin n, |(ε i : ℝ) * b i| = 1 := by
      calc ∑ i : Fin n, |(ε i : ℝ) * b i|
          = ∑ i : Fin n, |(ε i : ℝ)| * |b i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ = ∑ i : Fin n, b i := Finset.sum_congr rfl fun i _ ↦ by
            have habs_eps : |(ε i : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
            rw [habs_eps, one_mul, abs_of_nonneg (hb0 i)]
        _ = 1 := hb1
    have hl := hf_l1 fun i ↦ (ε i : ℝ) * b i
    rw [hnorm_sum, mul_one] at hl
    have hae : ⇑(∑ i : Fin n, ((ε i : ℝ) * b i) • f i) =ᵐ[μIcc]
        fun t ↦ ∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t) := by
      have hfin : ∀ᵐ t ∂μIcc, ∀ i : Fin n,
          ((((ε i : ℝ) * b i) • f i : lpUnitInterval ℝ 1) : ℝ → ℝ) t =
            (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t) := by
        rw [ae_all_iff]
        intro i
        filter_upwards [Lp.coeFn_smul ((ε i : ℝ) * b i) (f i)] with t ht
        rw [ht]
        exact mul_assoc _ _ _
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i ↦ ((ε i : ℝ) * b i) • f i), hfin] with t ht1 ht2
      rw [ht1]
      exact Finset.sum_congr rfl fun i _ ↦ ht2 i
    have hnorm_eq : ‖∑ i : Fin n, ((ε i : ℝ) * b i) • f i‖ =
        ∫ t, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)| ∂μIcc := by
      rw [← integral_abs_coeFn_eq_norm]
      exact integral_congr_ae (hae.mono fun t ht ↦ congrArg abs ht)
    exact hnorm_eq ▸ hl
  have hint_eps : ∀ ε : Fin n → ℤˣ,
      Integrable (fun t ↦ |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)|) μIcc := fun ε ↦
    (integrable_sum_finset Finset.univ _ fun i _ ↦
      ((L1.integrable_coeFn (f i)).const_mul (b i)).const_mul (ε i : ℝ)).norm
  have havg : θ ≤ ∫ t, (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)|)
      ∂μIcc := by
    have hexp_ge : θ ≤ 𝔼 ε : Fin n → ℤˣ,
        ∫ t, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)| ∂μIcc := by
      rw [← Finset.expect_const
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin n → ℤˣ)).Nonempty) θ]
      exact Finset.expect_le_expect fun ε _ ↦ h_eps ε
    have hswap : (𝔼 ε : Fin n → ℤˣ,
        ∫ t, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)| ∂μIcc) =
        ∫ t, (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)|) ∂μIcc := by
      simp only [Fintype.expect_eq_sum_div_card]
      rw [← integral_sum_finset Finset.univ _ fun ε _ ↦ hint_eps ε, integral_div]
    exact hswap ▸ hexp_ge
  let u : ℝ → ℝ := supPosFun hn fun i ↦ b i • |f i|
  let v : ℝ → ℝ := fun t ↦ ∑ i : Fin n, b i * |(f i : ℝ → ℝ) t|
  have hu_int : Integrable u μIcc := integrable_supPosFun hn fun i ↦ b i • |f i|
  have hv_int : Integrable v μIcc :=
    integrable_sum_finset Finset.univ _ fun i _ ↦ (L1.integrable_coeFn (f i)).norm.const_mul (b i)
  have hae_u : ∀ᵐ t ∂μIcc, u t = Finset.univ.sup' hn fun i ↦ b i * |(f i : ℝ → ℝ) t| := by
    have hcoord : ∀ᵐ t ∂μIcc, ∀ i : Fin n,
        ((b i • |f i| : lpUnitInterval ℝ 1) : ℝ → ℝ) t = b i * |(f i : ℝ → ℝ) t| := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (b i) |f i|, coeFn_abs_ae (f i)] with t h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hcoord] with t ht
    simp only [u, supPosFun]
    refine Finset.sup'_congr hn rfl fun i _ ↦ ?_
    rw [ht i, max_eq_left (mul_nonneg (hb0 i) (abs_nonneg _))]
  have hpt : (fun t ↦ 𝔼 ε : Fin n → ℤˣ,
      |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)|) ≤ᵐ[μIcc]
      fun t ↦ √(u t) * √(v t) := by
    filter_upwards [hae_u] with t ht
    have h1 := expect_abs_sum_units_le_sqrt_sum_sq fun i ↦ b i * (f i : ℝ → ℝ) t
    have hsq_eq : ∑ i : Fin n, (b i * (f i : ℝ → ℝ) t) ^ 2 =
        ∑ i : Fin n, (b i * |(f i : ℝ → ℝ) t|) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_pow, sq_abs]
    have hsum_sq : ∑ i : Fin n, (b i * |(f i : ℝ → ℝ) t|) ^ 2 ≤ u t * v t := by
      calc ∑ i : Fin n, (b i * |(f i : ℝ → ℝ) t|) ^ 2
          = ∑ i : Fin n, (b i * |(f i : ℝ → ℝ) t|) * (b i * |(f i : ℝ → ℝ) t|) :=
            Finset.sum_congr rfl fun i _ ↦ sq _
        _ ≤ ∑ i : Fin n, u t * (b i * |(f i : ℝ → ℝ) t|) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (ht ▸ Finset.le_sup' (fun j ↦ b j * |(f j : ℝ → ℝ) t|) (Finset.mem_univ i))
              (mul_nonneg (hb0 i) (abs_nonneg _))
        _ = u t * v t := by rw [← Finset.mul_sum]
    calc (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)|)
        ≤ √(∑ i : Fin n, (b i * |(f i : ℝ → ℝ) t|) ^ 2) := hsq_eq ▸ h1
      _ ≤ √(u t * v t) := Real.sqrt_le_sqrt hsum_sq
      _ = √(u t) * √(v t) := Real.sqrt_mul (supPosFun_nonneg hn _ t) (v t)
  have hint_exp : Integrable
      (fun t ↦ 𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, (ε i : ℝ) * (b i * (f i : ℝ → ℝ) t)|) μIcc := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (integrable_sum_finset Finset.univ _ fun ε _ ↦ hint_eps ε).div_const _
  have hθ_le : θ ≤ ∫ t, √(u t) * √(v t) ∂μIcc :=
    havg.trans (integral_mono_ae hint_exp (integrable_sqrt_mul_sqrt hu_int hv_int) hpt)
  have hcs := integral_sqrt_mul_sqrt_sq_le hu_int hv_int
    (Eventually.of_forall (supPosFun_nonneg hn _))
    (Eventually.of_forall fun t ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb0 i) (abs_nonneg _))
  have hv_int_le : ∫ t, v t ∂μIcc ≤ 1 := by
    calc ∫ t, v t ∂μIcc
        = ∑ i : Fin n, ∫ t, b i * |(f i : ℝ → ℝ) t| ∂μIcc :=
          integral_sum_finset Finset.univ _ fun i _ ↦ (L1.integrable_coeFn (f i)).norm.const_mul _
      _ = ∑ i : Fin n, b i * ‖f i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, integral_abs_coeFn_eq_norm]
      _ ≤ ∑ i : Fin n, b i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf_norm i) (hb0 i)
      _ = 1 := by simp [hb1]
  calc θ ^ 2 ≤ (∫ t, √(u t) * √(v t) ∂μIcc) ^ 2 := pow_le_pow_left₀ hθ.le hθ_le 2
    _ ≤ (∫ t, u t ∂μIcc) * (∫ t, v t ∂μIcc) := hcs
    _ ≤ (∫ t, u t ∂μIcc) * 1 := mul_le_mul_of_nonneg_left hv_int_le
        (integral_nonneg (supPosFun_nonneg hn _))
    _ = dorSublinear hn fun i ↦ b i • |f i| := mul_one _

private lemma convex_dorSublinear_lt {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (r : ℝ) : Convex ℝ {y : Fin n → lpUnitInterval ℝ 1 | dorSublinear hn y < r} := by
  intro y hy z hz a b ha hb hab
  change dorSublinear hn (a • y + b • z) < r
  have hy' : dorSublinear hn y < r := hy
  have hz' : dorSublinear hn z < r := hz
  calc dorSublinear hn (a • y + b • z)
      ≤ dorSublinear hn (a • y) + dorSublinear hn (b • z) := dorSublinear_add_le hn _ _
    _ = a * dorSublinear hn y + b * dorSublinear hn z := by
        rw [dorSublinear_smul_of_nonneg hn ha, dorSublinear_smul_of_nonneg hn hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simpa using hz'
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · rw [add_zero] at hab; subst hab; simpa using hy'
          · exact add_lt_add (mul_lt_mul_of_pos_left hy' ha_pos)
              (mul_lt_mul_of_pos_left hz' hb_pos)
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma convexHull_single_abs_subset {n : ℕ} (f : Fin n → lpUnitInterval ℝ 1) :
    convexHull ℝ (Set.range fun j : Fin n ↦ Pi.single j |f j|) ⊆
      {y | ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧ y = fun i ↦ b i • |f i|} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, fun i ↦ ?_, by simp, ?_⟩
    · by_cases h : i = j <;> simp [h]
    · ext i; by_cases h : i = j <;> simp [h]
  · rintro y₁ ⟨b₁, hb₁0, hb₁1, rfl⟩ y₂ ⟨b₂, hb₂0, hb₂1, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * b₁ i + b * b₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (hb₁0 i)) (mul_nonneg hb (hb₂0 i)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb₁1, hb₂1, mul_one]; exact hab
    · ext i; simp [add_smul, mul_smul]

private lemma sep_single_nonneg {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    {Λ : (Fin n → lpUnitInterval ℝ 1) →L[ℝ] ℝ} {u θ : ℝ} (hθ : 0 < θ)
    (hΛU : ∀ y, dorSublinear hn y < θ ^ 2 → Λ y < u) (hu : 0 < u)
    (i : Fin n) {x : lpUnitInterval ℝ 1} (hx : (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x) :
    0 ≤ Λ (Pi.single i x) := by
  by_contra hlt
  push Not at hlt
  have hpos_neg : 0 < -Λ (Pi.single i x) := neg_pos.2 hlt
  let r : ℝ := (u + 1) / (-Λ (Pi.single i x))
  have hr : 0 < r := div_pos (by linarith) hpos_neg
  have hr_lt : dorSublinear hn (r • (-Pi.single i x)) < θ ^ 2 := by
    rw [dorSublinear_smul_of_nonneg hn hr.le, dorSublinear_neg_single_of_nonneg hn i hx, mul_zero]
    exact sq_pos_of_pos hθ
  have hlt_u := hΛU _ hr_lt
  rw [map_smul, map_neg, smul_eq_mul, mul_neg, ← mul_neg] at hlt_u
  have heq : r * (-Λ (Pi.single i x)) = u + 1 := div_mul_cancel₀ (u + 1) hpos_neg.ne'
  linarith

private lemma sep_const_le {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    {Λ : (Fin n → lpUnitInterval ℝ 1) →L[ℝ] ℝ} {u θ : ℝ} (hθ : 0 < θ)
    (hΛU : ∀ y, dorSublinear hn y < θ ^ 2 → Λ y < u) (hu : 0 < u)
    {x : lpUnitInterval ℝ 1} (hx : (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x) :
    (θ ^ 2 / u) * Λ (fun _ ↦ x) ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc := by
  have hI : 0 ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc := integral_nonneg_of_ae hx
  rcases eq_or_lt_of_le hI with hI0 | hI_pos
  · have hle0 : Λ (fun _ ↦ x) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      let r : ℝ := (u + 1) / Λ (fun _ ↦ x)
      have hr : 0 < r := div_pos (by linarith) hgt
      have hr_lt : dorSublinear hn (r • (fun _ : Fin n ↦ x)) < θ ^ 2 := by
        rw [dorSublinear_smul_of_nonneg hn hr.le, dorSublinear_const_of_nonneg hn hx, ← hI0,
          mul_zero]
        positivity
      have hlt_u := hΛU _ hr_lt
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hgt.ne'] at hlt_u
      linarith
    calc (θ ^ 2 / u) * Λ (fun _ ↦ x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg θ) hu.le) hle0
      _ = ∫ t, (x : ℝ → ℝ) t ∂μIcc := hI0
  · have hle : ∀ s' : ℝ, 0 < s' → s' < θ ^ 2 →
        (s' / u) * Λ (fun _ ↦ x) ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc := by
      intro s' hs'0 hs'
      let r : ℝ := s' / ∫ t, (x : ℝ → ℝ) t ∂μIcc
      have hr_lt : dorSublinear hn (r • (fun _ : Fin n ↦ x)) < θ ^ 2 := by
        rw [dorSublinear_smul_of_nonneg hn (div_nonneg hs'0.le hI_pos.le),
          dorSublinear_const_of_nonneg hn hx, div_mul_cancel₀ s' hI_pos.ne']
        exact hs'
      have hlt_u := hΛU _ hr_lt
      rw [map_smul, smul_eq_mul] at hlt_u
      have hmul : s' * Λ (fun _ ↦ x) ≤ u * ∫ t, (x : ℝ → ℝ) t ∂μIcc := by
        have h1 : (s' / ∫ t, (x : ℝ → ℝ) t ∂μIcc) * Λ (fun _ ↦ x) < u := hlt_u
        calc s' * Λ (fun _ ↦ x)
            = ((s' / ∫ t, (x : ℝ → ℝ) t ∂μIcc) * Λ (fun _ ↦ x)) *
                ∫ t, (x : ℝ → ℝ) t ∂μIcc := by field_simp [hI_pos.ne']
          _ ≤ u * ∫ t, (x : ℝ → ℝ) t ∂μIcc := mul_le_mul_of_nonneg_right h1.le hI_pos.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hu]
      linarith
    by_contra hgt
    push Not at hgt
    have hΛ_pos : 0 < Λ (fun _ ↦ x) := by
      by_contra hle0
      push Not at hle0
      have h1 : (θ ^ 2 / u) * Λ (fun _ ↦ x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg θ) hu.le) hle0
      linarith
    let diff := (θ ^ 2 / u) * Λ (fun _ ↦ x) - ∫ t, (x : ℝ → ℝ) t ∂μIcc
    have hdiff : 0 < diff := sub_pos.2 hgt
    let ε := min (θ ^ 2 / 2) (diff * u / (2 * Λ (fun _ ↦ x)))
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_lt : ε < θ ^ 2 := (min_le_left _ _).trans_lt (by linarith [sq_pos_of_pos hθ])
    have hbound := hle (θ ^ 2 - ε) (sub_pos.2 hε_lt) (sub_lt_self _ hε0)
    have hε_le : ε ≤ diff * u / (2 * Λ (fun _ ↦ x)) := min_le_right _ _
    have hε_mul : (ε / u) * Λ (fun _ ↦ x) ≤ diff / 2 := by
      calc (ε / u) * Λ (fun _ ↦ x)
          ≤ ((diff * u / (2 * Λ (fun _ ↦ x))) / u) * Λ (fun _ ↦ x) := by gcongr
        _ = diff / 2 := by field_simp [hu.ne', hΛ_pos.ne']
    have hcomb : ((θ ^ 2 - ε) / u) * Λ (fun _ ↦ x) =
        (θ ^ 2 / u) * Λ (fun _ ↦ x) - (ε / u) * Λ (fun _ ↦ x) := by ring
    linarith

/-- **Finite Hahn--Banach dual witness existence**: for any finite family
`f : Fin n → lpUnitInterval ℝ 1` (`n ≥ 1`) with `‖f i‖₁ ≤ 1` and `θ > 0` satisfying
`θ ∑ |aᵢ| ≤ ‖∑ aᵢ fᵢ‖₁`, the dual witness set `MeasureTheory.dorDualSet f θ` is nonempty. -/
theorem dorDualSet_fin_nonempty {n : ℕ} [NeZero n] (f : Fin n → lpUnitInterval ℝ 1)
    {θ : ℝ} (hθ : 0 < θ) (hf_norm : ∀ i, ‖f i‖ ≤ 1)
    (hf_l1 : ∀ a : Fin n → ℝ, θ * ∑ i, |a i| ≤ ‖∑ i, a i • f i‖) :
    (dorDualSet f θ).Nonempty := by
  let hn : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have hdisj : Disjoint {y : Fin n → lpUnitInterval ℝ 1 | dorSublinear hn y < θ ^ 2}
      (convexHull ℝ (Set.range fun j : Fin n ↦ Pi.single j |f j|)) := by
    rw [Set.disjoint_left]
    intro y hyU hyC
    obtain ⟨b, hb0, hb1, rfl⟩ := convexHull_single_abs_subset f hyC
    exact not_lt.2 (dorSublinear_ge_of_convexComb hn f hθ hf_norm hf_l1 hb0 hb1) hyU
  obtain ⟨Λ, u, hΛU, hΛC⟩ := geometric_hahn_banach_open
    (convex_dorSublinear_lt hn (θ ^ 2)) (isOpen_lt (dorSublinear_continuous hn) continuous_const)
    (convex_convexHull ℝ _) hdisj
  have h0U : dorSublinear hn 0 < θ ^ 2 := by rw [dorSublinear_zero hn]; positivity
  have hu_pos : 0 < u := by simpa only [map_zero] using hΛU 0 h0U
  let φ : Fin n → WeakDual ℝ (lpUnitInterval ℝ 1) :=
    fun i ↦ StrongDual.toWeakDual ((θ ^ 2 / u) • (Λ.comp (singleLp n i)))
  have hφ_eval : ∀ i (x : lpUnitInterval ℝ 1), φ i x = (θ ^ 2 / u) * Λ (Pi.single i x) := by
    intro i x
    simp only [φ, StrongDual.toWeakDual_apply, smul_apply,
      ContinuousLinearMap.comp_apply, singleLp_apply, smul_eq_mul]
  refine ⟨φ, fun i x hx ↦ ?_, fun s x hx ↦ ?_, fun i ↦ ?_⟩
  · rw [hφ_eval]
    exact mul_nonneg (div_nonneg (sq_nonneg θ) hu_pos.le)
      (sep_single_nonneg hn hθ hΛU hu_pos i hx)
  · have hpos_le : ∀ i, 0 ≤ φ i x := fun i ↦ by
      rw [hφ_eval]
      exact mul_nonneg (div_nonneg (sq_nonneg θ) hu_pos.le)
        (sep_single_nonneg hn hθ hΛU hu_pos i hx)
    have hsum_single : ∑ i : Fin n, Pi.single i x = (fun _ ↦ x) := by ext i; simp
    calc ∑ i ∈ s, φ i x ≤ ∑ i : Fin n, φ i x := Finset.sum_le_univ_sum_of_nonneg hpos_le
      _ = ∑ i : Fin n, (θ ^ 2 / u) * Λ (Pi.single i x) :=
          Finset.sum_congr rfl fun i _ ↦ hφ_eval i x
      _ = (θ ^ 2 / u) * ∑ i : Fin n, Λ (Pi.single i x) := (Finset.mul_sum _ _ _).symm
      _ = (θ ^ 2 / u) * Λ (∑ i : Fin n, Pi.single i x) := by rw [map_sum]
      _ = (θ ^ 2 / u) * Λ (fun _ ↦ x) := by rw [hsum_single]
      _ ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc := sep_const_le hn hθ hΛU hu_pos hx
  · have hu_le : u ≤ Λ (Pi.single i |f i|) := hΛC _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [hφ_eval]
    calc θ ^ 2 = (θ ^ 2 / u) * u := by field_simp [hu_pos.ne']
      _ ≤ (θ ^ 2 / u) * Λ (Pi.single i |f i|) :=
          mul_le_mul_of_nonneg_left hu_le (div_nonneg (sq_nonneg θ) hu_pos.le)

private def dorDualApprox (f : ℕ → lpUnitInterval ℝ 1) (θ : ℝ) (N : ℕ) :
    Set (ℕ → WeakDual ℝ (lpUnitInterval ℝ 1)) :=
  {φ | (∀ i, φ i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ _) 1) ∧
    (∀ i (x : lpUnitInterval ℝ 1), (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x → 0 ≤ φ i x) ∧
    (∀ (s : Finset ℕ), (∀ i ∈ s, i ≤ N) → ∀ (x : lpUnitInterval ℝ 1),
      (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x → ∑ i ∈ s, φ i x ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc) ∧
    (∀ i ≤ N, θ ^ 2 ≤ φ i |f i|)}

private lemma dorDualApprox_isClosed (f : ℕ → lpUnitInterval ℝ 1) (θ : ℝ) (N : ℕ) :
    IsClosed (dorDualApprox f θ N) := by
  have heval : ∀ (i : ℕ) (x : lpUnitInterval ℝ 1),
      Continuous fun φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) ↦ φ i x :=
    fun i x ↦ (WeakDual.eval_continuous x).comp (continuous_apply i)
  have hcont : ∀ (s : Finset ℕ) (x : lpUnitInterval ℝ 1),
      Continuous fun φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) ↦ ∑ i ∈ s, φ i x := by
    intro s x
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert i s' hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (heval i x).add ih
  have h0 : IsClosed
      {φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) |
        ∀ i, φ i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ _) 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (WeakDual.isClosed_closedBall 0 1).preimage (continuous_apply i)
  have h1 : IsClosed
      {φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) |
        ∀ i (x : lpUnitInterval ℝ 1), (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x → 0 ≤ φ i x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (heval i x)
  have h2 : IsClosed
      {φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) |
        ∀ (s : Finset ℕ), (∀ i ∈ s, i ≤ N) → ∀ (x : lpUnitInterval ℝ 1),
          (0 : ℝ → ℝ) ≤ᵐ[μIcc] ⇑x → ∑ i ∈ s, φ i x ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun _ ↦ isClosed_le (hcont s x) continuous_const
  have h3 : IsClosed
      {φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) | ∀ i ≤ N, θ ^ 2 ≤ φ i |f i|} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (heval i |f i|)
  exact h0.inter (h1.inter (h2.inter h3))

private lemma dorDualApprox_isCompact (f : ℕ → lpUnitInterval ℝ 1) (θ : ℝ) (N : ℕ) :
    IsCompact (dorDualApprox f θ N) := by
  let B : Set (WeakDual ℝ (lpUnitInterval ℝ 1)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hbox : IsCompact (Set.univ.pi fun _ : ℕ ↦ B) :=
    isCompact_univ_pi fun _ ↦ WeakDual.isCompact_closedBall 0 1
  exact hbox.of_isClosed_subset (dorDualApprox_isClosed f θ N) fun _ hφ i _ ↦ hφ.1 i

private lemma dorDualApprox_nonempty (f : ℕ → lpUnitInterval ℝ 1) {θ : ℝ} (hθ : 0 < θ)
    (hf_norm : ∀ i, ‖f i‖ ≤ 1)
    (hf_l1 : ∀ (n : ℕ) (a : Fin n → ℝ), θ * ∑ i, |a i| ≤ ‖∑ i, a i • f i‖) (N : ℕ) :
    (dorDualApprox f θ N).Nonempty := by
  obtain ⟨φ_fin, hpos, hsum, hlb⟩ :=
    dorDualSet_fin_nonempty (fun i : Fin (N + 1) ↦ f i.1) hθ (fun i ↦ hf_norm i.1) (hf_l1 (N + 1))
  let φ : ℕ → WeakDual ℝ (lpUnitInterval ℝ 1) :=
    fun i ↦ if h : i < N + 1 then φ_fin ⟨i, h⟩ else 0
  refine ⟨φ, fun i ↦ ?_, fun i x hx ↦ ?_, fun s hs x hx ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only [φ]; split_ifs with h
    · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact dorDualSet_opNorm_le_one (fun j : Fin (N + 1) ↦ f j.1) θ ⟨hpos, hsum, hlb⟩ ⟨i, h⟩
    · simp
  · dsimp only [φ]; split_ifs with h
    · exact hpos ⟨i, h⟩ x hx
    · exact le_rfl
  · let s' : Finset (Fin (N + 1)) := Finset.univ.filter fun j : Fin (N + 1) ↦ j.1 ∈ s
    have hsum_eq : ∑ i ∈ s, φ i x = ∑ j ∈ s', φ_fin j x := by
      refine Finset.sum_nbij' (fun i ↦ if h : i < N + 1 then ⟨i, h⟩ else ⟨0, Nat.succ_pos N⟩)
        (fun j ↦ j.1) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)
        (fun i hi ↦ ?_)
      · have hlt : i < N + 1 := Nat.lt_succ_of_le (hs i hi)
        rw [dite_eq_left hlt]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      · exact (Finset.mem_filter.1 hj).2
      · have hlt : i < N + 1 := Nat.lt_succ_of_le (hs i hi)
        rw [dite_eq_left hlt]
      · have hlt : j.1 < N + 1 := j.isLt
        rw [dite_eq_left hlt]
      · have hlt : i < N + 1 := Nat.lt_succ_of_le (hs i hi)
        dsimp only [φ]; rw [dite_eq_left hlt, dite_eq_left hlt]
    rw [hsum_eq]
    exact hsum s' x hx
  · have hlt : i < N + 1 := Nat.lt_succ_of_le hi
    dsimp only [φ]; rw [dite_eq_left hlt]
    exact hlb ⟨i, hlt⟩

/-- **Countable weak-* compactness dual witness existence**: for any sequence
`f : ℕ → lpUnitInterval ℝ 1` with `‖f i‖₁ ≤ 1` and `θ > 0` satisfying
`θ ∑_{i < n} |aᵢ| ≤ ‖∑_{i < n} aᵢ fᵢ‖₁` for all `n` and `a`, `MeasureTheory.dorDualSet f θ` is
nonempty. -/
theorem dorDualSet_nat_nonempty (f : ℕ → lpUnitInterval ℝ 1) {θ : ℝ} (hθ : 0 < θ)
    (hf_norm : ∀ i, ‖f i‖ ≤ 1)
    (hf_l1 : ∀ (n : ℕ) (a : Fin n → ℝ), θ * ∑ i, |a i| ≤ ‖∑ i, a i • f i‖) :
    (dorDualSet f θ).Nonempty := by
  have hanti : Antitone (dorDualApprox f θ) := fun M N hMN φ ⟨h0, h1, h2, h3⟩ ↦
    ⟨h0, h1, fun s hs x hx ↦ h2 s (fun i hi ↦ (hs i hi).trans hMN) x hx,
      fun i hi ↦ h3 i (hi.trans hMN)⟩
  have hdir : Directed (· ⊇ ·) (dorDualApprox f θ) :=
    fun M N ↦ ⟨max M N, hanti (le_max_left M N), hanti (le_max_right M N)⟩
  obtain ⟨φ, hφ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (dorDualApprox f θ) hdir (dorDualApprox_nonempty f hθ hf_norm hf_l1)
    (dorDualApprox_isCompact f θ) (dorDualApprox_isClosed f θ)
  rw [Set.mem_iInter] at hφ
  refine ⟨φ, fun i x hx ↦ (hφ 0).2.1 i x hx, fun s x hx ↦ ?_, fun i ↦ (hφ i).2.2.2 i le_rfl⟩
  exact (hφ (s.sup id)).2.2.1 s (fun i hi ↦ Finset.le_sup (f := id) hi) x hx

end SeparationAndExtension

end MeasureTheory

end
