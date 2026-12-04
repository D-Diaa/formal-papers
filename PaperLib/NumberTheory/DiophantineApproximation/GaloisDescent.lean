module

public import PaperLib.NumberTheory.DiophantineApproximation.TwistedReduction
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.FieldTheory.GaloisGroups.Degree
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Compositum Bounds, Ostrowski Classification, Galois Transitivity, and Hyperplane Descent

Provides the algebraic and valuation-theoretic bridge reducing the Evertse–Schlickewei
Quantitative Subspace Theorem over an arbitrary algebraic extension `F / K` to a finite Galois
number field extension `G / K` in the same universe `Type u` as `K`:

- `NumberField.exists_finite_compositum_finrank_le`: forms the compositum `E ≤ F` of a finite
  family of intermediate fields of degree `≤ D` over `K`, with `[E : K] ≤ D ^ I.card`.
- `NumberField.exists_galoisClosure_finrank_le`: embeds any finite extension `E / K` of degree
  `≤ B` (possibly in a different universe `Type v`) into a Galois number field `G : Type u` over
  `K` with `[G : K] ≤ B.factorial`.
- `NumberField.exists_infinitePlace_of_liesOver` and `NumberField.exists_finitePlace_of_liesOver`:
  classifies any real-valued absolute value `w` on `E` lying over an infinite or finite place `v`
  of `K` in terms of a canonical place `w_E : Place E` and its degree-normalized `normAbs`.
- `NumberField.exists_galois_normAbs_eq`: Galois transitivity on `placesAbove K G v`, preserving
  both `normAbs` and `localDeg`.
- `NumberField.exists_galois_lift_infinite` and `NumberField.exists_galois_lift_finite`: lifts an
  absolute value `w` on `E` lying over a place `v` of `K` to a Galois-conjugate family of
  automorphisms `σ u : G ≃ₐ[K] G` matching `normAbs u (σ u (ι y))` on `placesAbove K G v`.
- `NumberField.exists_dual_descent`: descends any nonzero `G`-linear functional on `G ^ n` to a
  nonzero `K`-linear functional vanishing on all `K`-rational zeros of the original functional.
-/

public noncomputable section

universe u v

open Finset Function IsDedekindDomain Module NumberField Set Submodule
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators NumberField Polynomial

namespace NumberField

/-! ### Finite compositum and Galois closure with degree bounds -/

section CompositumGalois

/-- The compositum of a finite family of intermediate fields of `F / K` of degree at most `D` is a
finite-dimensional number field `E` of degree at most `D ^ I.card` over `K`. -/
theorem exists_finite_compositum_finrank_le {K : Type u} {F : Type v}
    [Field K] [NumberField K] [Field F] [Algebra K F]
    {α : Type*} (I : Finset α) (E_sub : α → IntermediateField K F) (D : ℕ)
    (hsub : ∀ i ∈ I, FiniteDimensional K (E_sub i) ∧ Module.finrank K (E_sub i) ≤ D) :
    ∃ E : IntermediateField K F,
      FiniteDimensional K E ∧ NumberField E ∧ Module.finrank K E ≤ D ^ I.card ∧
      ∀ i ∈ I, E_sub i ≤ E := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_, ?_, ?_, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    · exact (IntermediateField.botEquiv (F := K) (E := F)).symm.toLinearEquiv.finiteDimensional
    · have hfinK : FiniteDimensional K (⊥ : IntermediateField K F) :=
        (IntermediateField.botEquiv (F := K) (E := F)).symm.toLinearEquiv.finiteDimensional
      have hchar : CharZero (⊥ : IntermediateField K F) :=
        charZero_of_injective_algebraMap (algebraMap K (⊥ : IntermediateField K F)).injective
      have hfinQ : FiniteDimensional ℚ (⊥ : IntermediateField K F) := Module.Finite.trans K _
      exact ⟨⟩
    · rw [Finset.card_empty, pow_zero, IntermediateField.finrank_bot]
  | insert a s ha ih =>
    obtain ⟨E₁, hfin₁, _, hrk₁, hle₁⟩ :=
      ih fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)
    have hfin_a : FiniteDimensional K (E_sub a) := (hsub a (Finset.mem_insert_self a s)).1
    have hrk_a : Module.finrank K (E_sub a) ≤ D := (hsub a (Finset.mem_insert_self a s)).2
    have hfin_sup : FiniteDimensional K (E_sub a ⊔ E₁ : IntermediateField K F) :=
      IntermediateField.finiteDimensional_sup (E_sub a) E₁
    have hchar_sup : CharZero (E_sub a ⊔ E₁ : IntermediateField K F) :=
      charZero_of_injective_algebraMap
        (algebraMap K (E_sub a ⊔ E₁ : IntermediateField K F)).injective
    have hfinQ_sup : FiniteDimensional ℚ (E_sub a ⊔ E₁ : IntermediateField K F) :=
      Module.Finite.trans K _
    refine ⟨E_sub a ⊔ E₁, hfin_sup, ⟨⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ']
      exact (IntermediateField.finrank_sup_le (E_sub a) E₁).trans
        (Nat.mul_le_mul hrk_a hrk₁)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_sup_left
      · exact (hle₁ i his).trans le_sup_right

/-- Any finite number field extension `E / K` (even in a different universe `Type v`) of degree at
most `B` embeds over `K` into a finite Galois number field `G : Type u` with
`Module.finrank K G ≤ B.factorial`. -/
theorem exists_galoisClosure_finrank_le {K : Type u} {E : Type v}
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    {B : ℕ} (hB : Module.finrank K E ≤ B) :
    ∃ (G : Type u) (_ : Field G) (_ : NumberField G) (_ : Algebra K G) (_ : IsGalois K G)
      (_ : E →ₐ[K] G), Module.finrank K G ≤ B.factorial := by
  have hfinKE : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  let pb : PowerBasis K E := Field.powerBasisOfFiniteOfSeparable K E
  let P : K[X] := minpoly K pb.gen
  let G : Type u := P.SplittingField
  have hNF_G : NumberField G := numberField_splittingField P
  have hfinKG : FiniteDimensional K G := Polynomial.IsSplittingField.finiteDimensional G P
  have hGal_G : IsGalois K G := IsGalois.mk
  have hP_deg : P.natDegree = Module.finrank K E := by
    rw [pb.natDegree_minpoly, pb.finrank]
  have hP_splits : (P.map (algebraMap K G)).Splits := Polynomial.SplittingField.splits P
  have hP_deg_ne : (P.map (algebraMap K G)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K G).injective,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral pb.gen))]
    intro h0
    have hpos : 0 < P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral pb.gen)
    exact hpos.ne' (Nat.cast_injective h0)
  obtain ⟨β, hβ⟩ := hP_splits.exists_eval_eq_zero hP_deg_ne
  have hβ' : Polynomial.aeval β (minpoly K pb.gen) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hβ
  let ι : E →ₐ[K] G := pb.lift β hβ'
  have hdeg_le : Module.finrank K G ≤ B.factorial := by
    have hcard : Nat.card P.Gal = Module.finrank K G := IsGalois.card_aut_eq_finrank K G
    have hdvd : Nat.card P.Gal ∣ P.natDegree.factorial :=
      Polynomial.natCard_gal_dvd_factorial_natDegree P
    rw [← hcard]
    exact (Nat.le_of_dvd (Nat.factorial_pos _) hdvd).trans
      (Nat.factorial_le (hP_deg ▸ hB))
  exact ⟨G, inferInstance, hNF_G, inferInstance, hGal_G, ι, hdeg_le⟩

end CompositumGalois

/-! ### Ostrowski classification of absolute values lying over a place -/

section Ostrowski

/-- Every bounded `ℝ`-algebra embedding from a normed field `A` into `ℂ` with bounded inverse is
an isometry. -/
private theorem norm_eq_of_algEquiv_real_or_complex {A : Type*} [NormedField A]
    [NormedAlgebra ℝ A]
    (h : Nonempty (A ≃ₐ[ℝ] ℝ) ∨ Nonempty (A ≃ₐ[ℝ] ℂ)) :
    ∃ f : A →+* ℂ, ∀ z : A, ‖f z‖ = ‖z‖ := by
  have hbound : ∀ (f : A →+* ℂ) (C₁ C₂ : ℝ),
      (∀ z : A, ‖f z‖ ≤ C₁ * ‖z‖) → (∀ z : A, ‖z‖ ≤ C₂ * ‖f z‖) →
      ∀ z : A, ‖f z‖ = ‖z‖ := by
    intro f C₁ C₂ h1 h2 z
    by_cases hz : z = 0
    · simp [hz]
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hfzn : 0 < ‖f z‖ := norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hz)
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have hr : 1 < ‖f z‖ / ‖z‖ := (one_lt_div hzn).mpr hgt
      obtain ⟨m, hm⟩ :=
        (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr) (C₁ + 1)).exists
      have hpow : (‖f z‖ / ‖z‖) ^ m ≤ C₁ := by
        rw [div_pow, div_le_iff₀ (pow_pos hzn m), ← norm_pow, ← norm_pow, ← map_pow]
        exact h1 (z ^ m)
      linarith
    · by_contra hgt
      push Not at hgt
      have hr : 1 < ‖z‖ / ‖f z‖ := (one_lt_div hfzn).mpr hgt
      obtain ⟨m, hm⟩ :=
        (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr) (C₂ + 1)).exists
      have hpow : (‖z‖ / ‖f z‖) ^ m ≤ C₂ := by
        rw [div_pow, div_le_iff₀ (pow_pos hfzn m), ← norm_pow, ← norm_pow, ← map_pow]
        exact h2 (z ^ m)
      linarith
  rcases h with hR | hC
  · obtain ⟨e⟩ := hR
    have hfin : FiniteDimensional ℝ A := e.symm.toLinearEquiv.finiteDimensional
    let f : A →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.comp e.toLinearMap
    let g : ℂ →ₗ[ℝ] A := e.symm.toLinearMap.comp Complex.reCLM.toLinearMap
    let fC : A →L[ℝ] ℂ := f.toContinuousLinearMap
    let gC : ℂ →L[ℝ] A := g.toContinuousLinearMap
    refine ⟨Complex.ofRealHom.comp e.toRingHom,
      hbound _ ‖fC‖ ‖gC‖ (fun z ↦ ?_) (fun z ↦ ?_)⟩
    · simpa [fC, f] using fC.le_opNorm z
    · calc ‖z‖ = ‖gC (Complex.ofRealHom (e z))‖ := by simp [gC, g]
        _ ≤ ‖gC‖ * ‖(Complex.ofRealHom (e z) : ℂ)‖ :=
          gC.le_opNorm (Complex.ofRealHom (e z))
  · obtain ⟨e⟩ := hC
    have hfin : FiniteDimensional ℝ A := e.symm.toLinearEquiv.finiteDimensional
    let fC : A →L[ℝ] ℂ := e.toLinearMap.toContinuousLinearMap
    let gC : ℂ →L[ℝ] A := e.symm.toLinearMap.toContinuousLinearMap
    refine ⟨e.toRingHom, hbound _ ‖fC‖ ‖gC‖ (fun z ↦ ?_) (fun z ↦ ?_)⟩
    · simpa [fC] using fC.le_opNorm z
    · calc ‖z‖ = ‖gC (e z)‖ := by simp [gC]
        _ ≤ ‖gC‖ * ‖e z‖ := gC.le_opNorm (e z)

/-- Helper: if `w` lies over `v`, then `w (algebraMap K E x) = v x`. -/
private theorem liesOver_apply {K E : Type*} [Field K] [Field E] [Algebra K E]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue E ℝ} (hw : w.LiesOver v) (x : K) :
    w (algebraMap K E x) = v x :=
  congrArg (fun a : AbsoluteValue K ℝ ↦ a x) (AbsoluteValue.LiesOver.under_eq w v)

/-- **Infinite-place Ostrowski classification**: every real-valued absolute value `w` on a number
field `E / K` lying over an infinite place `v` of `K` coincides with an `InfinitePlace E` lying
over `v`, and its degree-normalized absolute value satisfies
`normAbs (Sum.inr w_E) y = (w y ^ v.mult) ^ ((localDeg K (Sum.inr w_E) : ℝ) / [E : ℚ])`. -/
theorem exists_infinitePlace_of_liesOver {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    (v : InfinitePlace K) (w : AbsoluteValue E ℝ) [hw : w.LiesOver v.1] :
    ∃ w_E : InfinitePlace E,
      w_E.comap (algebraMap K E) = v ∧
      (∀ y : E, w y = w_E y) ∧
      (∀ y : E, normAbs (Sum.inr w_E) y =
        (w y ^ v.mult) ^ ((localDeg K (Sum.inr w_E) : ℝ) / Module.finrank ℚ E)) := by
  have hreal_iso : ∃ f : ℝ →+* v.Completion, Isometry f := by
    rcases InfinitePlace.isReal_or_isComplex v with hv | hv
    · exact ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom,
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.isometry⟩
    · exact ⟨(InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toRingHom.comp
          Complex.ofRealHom,
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.isometry.comp
          Complex.isometry_ofReal⟩
  obtain ⟨f, hf_iso⟩ := hreal_iso
  let g : ℝ →+* w.Completion := (AbsoluteValue.Completion.map v.1 w).comp f
  have hg_iso : Isometry g := (AbsoluteValue.Completion.isometry_map v.1 w).comp hf_iso
  have hg_norm (r : ℝ) : ‖g r‖ = ‖r‖ := by
    simpa [dist_zero_right, map_zero] using hg_iso.dist_eq r 0
  let _ : Algebra ℝ w.Completion := g.toAlgebra
  let _ : NormedAlgebra ℝ w.Completion :=
    { norm_smul_le := fun r x ↦ by
        rw [Algebra.smul_def, norm_mul,
          show algebraMap ℝ w.Completion r = g r from rfl, hg_norm] }
  obtain ⟨eC, heC_norm⟩ :=
    norm_eq_of_algEquiv_real_or_complex (NormedAlgebra.Real.nonempty_algEquiv_or w.Completion)
  let toComp : E →+* w.Completion :=
    { toFun := fun y ↦ (WithAbs.toAbs w y : w.Completion)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  let φ : E →+* ℂ := eC.comp toComp
  let w_E : InfinitePlace E := InfinitePlace.mk φ
  have hw_eq (y : E) : w y = w_E y := by
    change w y = ‖φ y‖
    rw [show φ y = eC (toComp y) from rfl, heC_norm,
      show toComp y = (WithAbs.toAbs w y : w.Completion) from rfl,
      AbsoluteValue.Completion.norm_coe]
  have hcomap : w_E.comap (algebraMap K E) = v := by
    ext x
    change w_E (algebraMap K E x) = v x
    rw [← hw_eq, liesOver_apply hw x]
    rfl
  refine ⟨w_E, hcomap, hw_eq, fun y ↦ ?_⟩
  have hmult : v.mult * localDeg K (Sum.inr w_E) = w_E.mult := by
    rw [localDeg_inr, ← hcomap]
    have : w_E.LiesOver (w_E.comap (algebraMap K E)) :=
      InfinitePlace.liesOver_iff_comap_eq.mpr rfl
    let := AbsoluteValue.Completion.algebraOfLiesOver (w_E.comap (algebraMap K E)).1 w_E.1
    exact InfinitePlace.mult_mul_finrank (w_E.comap (algebraMap K E)) w_E
  rw [normAbs_apply, normalizedAbsValue_inr, ← hw_eq y, ← hmult, pow_mul,
    ← Real.rpow_natCast _ (localDeg K (Sum.inr w_E)),
    ← Real.rpow_mul (pow_nonneg (w.nonneg y) _)]
  congr 1
  ring

/-- Every absolute value on a field bounded by `1` on all natural numbers is nonarchimedean. -/
private theorem isNonarchimedean_of_natCast_le_one {E : Type*} [Field E]
    (w : AbsoluteValue E ℝ) (hnat : ∀ m : ℕ, w (m : E) ≤ 1) (a b : E) :
    w (a + b) ≤ max (w a) (w b) := by
  by_cases hM : max (w a) (w b) = 0
  · have ha : w a = 0 := le_antisymm ((le_max_left _ _).trans hM.le) (w.nonneg a)
    have hb : w b = 0 := le_antisymm ((le_max_right _ _).trans hM.le) (w.nonneg b)
    simp [w.eq_zero.mp ha, w.eq_zero.mp hb]
  set M : ℝ := max (w a) (w b)
  have hM_pos : 0 < M := lt_of_le_of_ne (le_trans (w.nonneg a) (le_max_left _ _)) (Ne.symm hM)
  have hpow (m : ℕ) : (w (a + b) / M) ^ m ≤ (m : ℝ) + 1 := by
    rw [div_pow, div_le_iff₀ (pow_pos hM_pos m), ← map_pow, add_pow]
    calc w (∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m - k) * (m.choose k : E))
        ≤ ∑ k ∈ Finset.range (m + 1), w (a ^ k * b ^ (m - k) * (m.choose k : E)) :=
          w.sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (m + 1), M ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [map_mul, map_mul, map_pow, map_pow]
          calc w a ^ k * w b ^ (m - k) * w (m.choose k : E)
              ≤ M ^ k * M ^ (m - k) * 1 := by
                refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (w.nonneg a) (le_max_left _ _) k)
                  (pow_le_pow_left₀ (w.nonneg b) (le_max_right _ _) (m - k))
                  (pow_nonneg (w.nonneg b) _) (pow_nonneg hM_pos.le _)) (hnat _)
                  (w.nonneg _) (mul_nonneg (pow_nonneg hM_pos.le _) (pow_nonneg hM_pos.le _))
            _ = M ^ m := by rw [mul_one, ← pow_add, Nat.add_sub_of_le hkm]
      _ = ((m : ℝ) + 1) * M ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  by_contra hgt
  push Not at hgt
  set t : ℝ := w (a + b) / M - 1
  have ht_pos : 0 < t := sub_pos.mpr ((one_lt_div hM_pos).mpr hgt)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (4 / t ^ 2 + 1))
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    exact_mod_cast this.le
  have hmt : 4 / t ^ 2 + 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hbin : (m.choose 2 : ℝ) * t ^ 2 ≤ (1 + t) ^ m := by
    rw [add_pow]
    have hterm := Finset.single_le_sum
      (f := fun k ↦ (1 : ℝ) ^ k * t ^ (m - k) * (m.choose k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (show m - 2 < m + 1 by omega))
    have hsub : m - (m - 2) = 2 := by omega
    rw [one_pow, one_mul, hsub, Nat.choose_symm hm2] at hterm
    linarith
  have hch : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat_ch : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hcast : (2 * m.choose 2 : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_ch
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)] at hcast
    simpa using hcast
  have hpm : (1 + t) ^ m ≤ (m : ℝ) + 1 := by
    have h1t : 1 + t = w (a + b) / M := by ring
    rw [h1t]
    exact hpow m
  have h2m : 4 * (m : ℝ) < (m : ℝ) * ((m : ℝ) - 1) * t ^ 2 := by
    have h1 : 4 < ((m : ℝ) - 1) * t ^ 2 := by
      have := (div_lt_iff₀ (sq_pos_of_pos ht_pos)).mp (by linarith : 4 / t ^ 2 < (m : ℝ) - 1)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    nlinarith
  have h2bound : (m : ℝ) * ((m : ℝ) - 1) * t ^ 2 ≤ 2 * ((m : ℝ) + 1) := by
    calc (m : ℝ) * ((m : ℝ) - 1) * t ^ 2
        = 2 * ((m.choose 2 : ℝ) * t ^ 2) := by rw [← hch]; ring
      _ ≤ 2 * (1 + t) ^ m := by linarith
      _ ≤ 2 * ((m : ℝ) + 1) := by linarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  linarith

/-- Nonarchimedean bound on a finite sum. -/
private theorem sum_le_of_nonarch {E ι : Type*} [Field E] (w : AbsoluteValue E ℝ)
    (hna : ∀ a b : E, w (a + b) ≤ max (w a) (w b)) (s : Finset ι) (f : ι → E)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, w (f i) ≤ B) :
    w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Finite-place Ostrowski classification**: every real-valued absolute value `w` on a number
field `E / K` lying over a finite place `v` of `K` corresponds to a height-one prime
`w_E : HeightOneSpectrum (𝓞 E)` lying over `FinitePlace.equivHeightOneSpectrum v`, with
`normAbs (Sum.inl w_E) y = w y ^ ((localDeg K (Sum.inl w_E) : ℝ) / [E : ℚ])`. -/
theorem exists_finitePlace_of_liesOver {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    (v : FinitePlace K) (w : AbsoluteValue E ℝ) [hw : w.LiesOver v.1] :
    ∃ w_E : HeightOneSpectrum (𝓞 E),
      w_E.under (𝓞 K) = FinitePlace.equivHeightOneSpectrum v ∧
      ∀ y : E, normAbs (Sum.inl w_E) y =
        w y ^ ((localDeg K (Sum.inl w_E) : ℝ) / Module.finrank ℚ E) := by
  -- Step 1: `w` is bounded by `1` on `ℕ` and `ℤ`, hence nonarchimedean.
  have hnat (m : ℕ) : w (m : E) ≤ 1 := by
    have hmap : (m : E) = algebraMap K E (algebraMap (𝓞 K) K (m : 𝓞 K)) := by simp
    rw [hmap, liesOver_apply hw]
    have hnorm := FinitePlace.norm_le_one K (FinitePlace.equivHeightOneSpectrum v) (m : 𝓞 K)
    rw [← FinitePlace.equivHeightOneSpectrum_symm_apply, Equiv.symm_apply_apply] at hnorm
    exact hnorm
  have hint_cast (z : ℤ) : w (z : E) ≤ 1 := by
    rcases Int.natAbs_eq z with h | h
    · rw [h, Int.cast_natCast]; exact hnat z.natAbs
    · rw [h, Int.cast_neg, Int.cast_natCast, w.map_neg]; exact hnat z.natAbs
  have hna : ∀ a b : E, w (a + b) ≤ max (w a) (w b) := isNonarchimedean_of_natCast_le_one w hnat
  -- Step 2: `w ≤ 1` on `𝓞 E` via integrality over `ℤ`.
  have hring_le_one (a : 𝓞 E) : w (a : E) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp_monic, hp_eval⟩ := a.2
    change Polynomial.eval₂ (algebraMap ℤ E) (a : E) p = 0 at hp_eval
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hd0
      rw [hp1, Polynomial.eval₂_one] at hp_eval
      exact one_ne_zero hp_eval
    have hsum_eq : (a : E) ^ p.natDegree =
        - ∑ i ∈ Finset.range p.natDegree, (p.coeff i : E) * (a : E) ^ i := by
      have h0 : (a : E) ^ p.natDegree +
          ∑ i ∈ Finset.range p.natDegree, (p.coeff i : E) * (a : E) ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp_monic.coeff_natDegree,
          map_one, one_mul, add_comm] at hp_eval
        simpa using hp_eval
      exact eq_neg_of_add_eq_zero_left h0
    have hpow_le : w (a : E) ^ p.natDegree ≤ w (a : E) ^ (p.natDegree - 1) := by
      rw [← map_pow, hsum_eq, w.map_neg]
      refine sum_le_of_nonarch w hna _ _ (pow_nonneg (w.nonneg _) _) fun i hi ↦ ?_
      have hilt : i ≤ p.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      rw [map_mul, map_pow]
      calc w (p.coeff i : E) * w (a : E) ^ i
          ≤ 1 * w (a : E) ^ (p.natDegree - 1) :=
            mul_le_mul (hint_cast _) (pow_le_pow_right₀ hgt.le hilt)
              (pow_nonneg (w.nonneg _) _) zero_le_one
        _ = w (a : E) ^ (p.natDegree - 1) := one_mul _
    have hpow_lt : w (a : E) ^ (p.natDegree - 1) < w (a : E) ^ p.natDegree :=
      pow_lt_pow_right₀ hgt (Nat.sub_lt hdeg_pos Nat.one_pos)
    linarith
  -- Step 3: `P = {a : 𝓞 E | w a < 1}` is a nonzero prime ideal lying over `v`.
  let P : Ideal (𝓞 E) :=
    { carrier := {a : 𝓞 E | w (a : E) < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change w ((a + b : 𝓞 E) : E) < 1
        rw [RingOfIntegers.coe_eq_algebraMap, map_add,
          ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap]
        exact (hna _ _).trans_lt (max_lt ha hb)
      zero_mem' := by change w ((0 : 𝓞 E) : E) < 1; simp
      smul_mem' := fun c {a} ha ↦ by
        change w ((c * a : 𝓞 E) : E) < 1
        rw [RingOfIntegers.coe_eq_algebraMap, map_mul,
          ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, map_mul]
        calc w (c : E) * w (a : E) ≤ 1 * w (a : E) :=
              mul_le_mul_of_nonneg_right (hring_le_one c) (w.nonneg _)
          _ < 1 := by simpa using ha }
  have hP_prime : P.IsPrime := by
    refine ⟨?_, fun {a b} hab ↦ ?_⟩
    · intro htop
      have h1 : (1 : 𝓞 E) ∈ P := htop.symm ▸ Submodule.mem_top
      change w ((1 : 𝓞 E) : E) < 1 at h1
      simp at h1
    · by_contra hnot
      push Not at hnot
      have ha1 : w (a : E) = 1 := le_antisymm (hring_le_one a) (not_lt.mp hnot.1)
      have hb1 : w (b : E) = 1 := le_antisymm (hring_le_one b) (not_lt.mp hnot.2)
      have hab' : w ((a * b : 𝓞 E) : E) < 1 := hab
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul,
        ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        map_mul, ha1, hb1, mul_one] at hab'
      exact lt_irrefl 1 hab'
  let p_K : HeightOneSpectrum (𝓞 K) := FinitePlace.equivHeightOneSpectrum v
  have hP_comap : P.comap (algebraMap (𝓞 K) (𝓞 E)) = p_K.asIdeal := by
    ext a
    simp only [Ideal.mem_comap]
    change w ((algebraMap (𝓞 K) (𝓞 E) a : 𝓞 E) : E) < 1 ↔ a ∈ p_K.asIdeal
    have hmap : ((algebraMap (𝓞 K) (𝓞 E) a : 𝓞 E) : E) = algebraMap K E (a : K) := by
      simp [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    rw [hmap, liesOver_apply hw]
    have hiff := FinitePlace.norm_lt_one_iff_mem K p_K a
    rw [← FinitePlace.equivHeightOneSpectrum_symm_apply, Equiv.symm_apply_apply] at hiff
    exact hiff
  have hP_ne_bot : P ≠ ⊥ := by
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := p_K.asIdeal.exists_mem_ne_zero_of_ne_bot p_K.ne_bot
    intro hbot
    have hmem : algebraMap (𝓞 K) (𝓞 E) x₀ ∈ P := by
      rw [← Ideal.mem_comap, hP_comap]; exact hx₀_mem
    rw [hbot, Ideal.mem_bot] at hmem
    exact hx₀_ne ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 E)) (by simpa using hmem))
  let w_E : HeightOneSpectrum (𝓞 E) := ⟨P, hP_prime, hP_ne_bot⟩
  have hunder : w_E.under (𝓞 K) = p_K := HeightOneSpectrum.ext hP_comap
  -- Step 4: `w u = 1` whenever `w_E.valuation E u = 1`.
  have hw_le_one_of_val (u : E) (hu : w_E.valuation E u ≤ 1) : w u ≤ 1 := by
    obtain ⟨c, d, hcd | hcd⟩ :=
      HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (v := w_E) u
    · have hd_not : d.1 ∉ w_E.asIdeal := d.2
      have hwd : w (d.1 : E) = 1 := le_antisymm (hring_le_one d.1) (not_lt.mp hd_not)
      have hmul : w u * w (d.1 : E) = w (c : E) := by
        rw [← map_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, hcd]
      rw [hwd, mul_one] at hmul
      rw [hmul]
      exact hring_le_one c
    · have hd_not : d.1 ∉ w_E.asIdeal := d.2
      have hvd : w_E.valuation E (algebraMap (𝓞 E) E d.1) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hd_not
      have hc_not : c ∉ w_E.asIdeal := by
        intro hc_mem
        have hvc : w_E.valuation E (algebraMap (𝓞 E) E c) < 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact lt_of_le_of_ne (w_E.intValuation_le_one c)
            (mt HeightOneSpectrum.intValuation_eq_one_iff.mp (not_not.mpr hc_mem))
        have hmul_val := congrArg (w_E.valuation E) hcd
        rw [map_mul, hvd] at hmul_val
        have hlt1 : w_E.valuation E u * w_E.valuation E (algebraMap (𝓞 E) E c) < 1 :=
          (mul_le_of_le_one_left' hu).trans_lt hvc
        exact lt_irrefl 1 (hmul_val ▸ hlt1)
      have hwc : w (c : E) = 1 := le_antisymm (hring_le_one c) (not_lt.mp hc_not)
      have hmul : w u * w (c : E) = w (d.1 : E) := by
        rw [← map_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, hcd]
      rw [hwc, mul_one] at hmul
      rw [hmul]
      exact hring_le_one d.1
  have hw_eq_one_of_val (u : E) (hu : w_E.valuation E u = 1) : w u = 1 := by
    have h1 : w u ≤ 1 := hw_le_one_of_val u hu.le
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    have h2 : w u⁻¹ ≤ 1 := hw_le_one_of_val u⁻¹ (by rw [map_inv₀, hu, inv_one])
    rw [map_inv₀, inv_le_one₀ (w.pos hu_ne)] at h2
    exact le_antisymm h1 h2
  -- Step 5: compare `w` and `v_E` using a uniformizer `π`.
  let v_E : FinitePlace E := FinitePlace.equivHeightOneSpectrum.symm w_E
  obtain ⟨π, hπ⟩ := w_E.valuation_exists_uniformizer E
  have hπ_ne : π ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hvE_eq (y : E) : v_E y = NumberField.HeightOneSpectrum.adicAbv E w_E y := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  have hvE_π_lt : v_E π < 1 := by
    rw [hvE_eq, NumberField.HeightOneSpectrum.adicAbv_def, hπ]
    have h2 : (2 : NNReal) ≤ (w_E.asIdeal.absNorm : NNReal) :=
      NumberField.HeightOneSpectrum.two_le_absNorm_nnreal w_E
    have hgt1 : (1 : ℝ) < (w_E.asIdeal.absNorm : ℝ) := by
      have : (2 : ℝ) ≤ (w_E.asIdeal.absNorm : ℝ) := by exact_mod_cast h2
      linarith
    have hval : ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w_E)
        (WithZero.exp (-1 : ℤ)) : NNReal) : ℝ) = ((w_E.asIdeal.absNorm : ℝ))⁻¹ := by
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      simp
    rw [hval]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hval_div_one (y : E) (hy : y ≠ 0) :
      ∃ k : ℤ, w_E.valuation E (y / π ^ k) = 1 := by
    have hvy_ne : w_E.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
    let k : ℤ := -Multiplicative.toAdd (WithZero.unzero hvy_ne)
    refine ⟨k, ?_⟩
    have hky : w_E.valuation E y = WithZero.exp (-k) := by
      rw [WithZero.exp_eq_coe_ofAdd]
      simp [k]
    rw [map_div₀, map_zpow₀, hky, hπ, WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd,
      ← WithZero.coe_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_neg_one, div_self (by simp)]
  have hw_π_lt : w π < 1 := by
    have hπ_le : w_E.valuation E π ≤ 1 := by
      rw [hπ, WithZero.exp_eq_coe_ofAdd]
      exact WithZero.coe_le_coe.mpr (by decide)
    have hle : w π ≤ 1 := hw_le_one_of_val π hπ_le
    refine lt_of_le_of_ne hle fun h1 ↦ ?_
    obtain ⟨c, hc_mem, hc_ne⟩ := w_E.asIdeal.exists_mem_ne_zero_of_ne_bot w_E.ne_bot
    have hwc_lt : w (c : E) < 1 := hc_mem
    obtain ⟨k, hval_u⟩ := hval_div_one (c : E) (by simpa using hc_ne)
    have hwu : w ((c : E) / π ^ k) = 1 := hw_eq_one_of_val _ hval_u
    rw [map_div₀, map_zpow₀, h1, one_zpow, div_one] at hwu
    linarith
  have hw_π_pos : 0 < w π := w.pos hπ_ne
  have hvE_π_pos : 0 < v_E π := v_E.1.pos hπ_ne
  let α : ℝ := Real.log (w π) / Real.log (v_E π)
  have hα_pos : 0 < α :=
    div_pos_of_neg_of_neg (Real.log_neg hw_π_pos hw_π_lt) (Real.log_neg hvE_π_pos hvE_π_lt)
  have hw_eq_rpow (y : E) : w y = (v_E y) ^ α := by
    by_cases hy : y = 0
    · rw [hy, map_zero, map_zero, Real.zero_rpow hα_pos.ne']
    obtain ⟨k, hval_u⟩ := hval_div_one y hy
    have hwu : w (y / π ^ k) = 1 := hw_eq_one_of_val _ hval_u
    have hwy : w y = w π ^ k := by
      rw [map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero k hw_π_pos.ne')] at hwu
      exact hwu
    have hvEy : v_E y = v_E π ^ k := by
      have hvEu : v_E (y / π ^ k) = 1 := by
        rw [hvE_eq, NumberField.HeightOneSpectrum.adicAbv_def, hval_u, map_one]
        rfl
      rw [map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero k hvE_π_pos.ne')] at hvEu
      exact hvEu
    rw [hwy, hvEy, ← Real.rpow_intCast (v_E π) k, ← Real.rpow_mul hvE_π_pos.le,
      mul_comm (k : ℝ) α, Real.rpow_mul hvE_π_pos.le, Real.rpow_intCast]
    congr 1
    rw [Real.rpow_def_of_pos hvE_π_pos, mul_div_cancel₀ _ (Real.log_neg hvE_π_pos hvE_π_lt).ne,
      Real.exp_log hw_π_pos]
  -- Step 6: pin down `α = 1 / localDeg K (Sum.inl w_E)`.
  have hα_val : α = 1 / (localDeg K (Sum.inl w_E) : ℝ) := by
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := p_K.asIdeal.exists_mem_ne_zero_of_ne_bot p_K.ne_bot
    have hx₀K_ne : (x₀ : K) ≠ 0 := by simpa using hx₀_ne
    have hvx_pos : 0 < v (x₀ : K) := v.1.pos hx₀K_ne
    have hvx_lt : v (x₀ : K) < 1 := by
      have hlt := (FinitePlace.norm_lt_one_iff_mem K p_K x₀).mpr hx₀_mem
      rw [← FinitePlace.equivHeightOneSpectrum_symm_apply, Equiv.symm_apply_apply] at hlt
      exact hlt
    have hvE_alg : v_E (algebraMap K E (x₀ : K)) = v (x₀ : K) ^ localDeg K (Sum.inl w_E) := by
      have _ : w_E.asIdeal.LiesOver (w_E.under (𝓞 K)).asIdeal :=
        (HeightOneSpectrum.under_eq_iff_liesOver (R := 𝓞 K) (B := 𝓞 E)).mp rfl
      have hnav := normalizedAbsValue_inl_algebraMap (w_E.under (𝓞 K)) w_E (x₀ : K)
      rw [normalizedAbsValue_inl, normalizedAbsValue_inl, ← hvE_eq, ← localDeg_inl,
        hunder] at hnav
      have hv_eq : NumberField.HeightOneSpectrum.adicAbv K p_K (x₀ : K) = v (x₀ : K) := by
        rw [← FinitePlace.norm_embedding, ← FinitePlace.equivHeightOneSpectrum_symm_apply,
          Equiv.symm_apply_apply]
      rw [hv_eq] at hnav
      exact hnav
    have heval := hw_eq_rpow (algebraMap K E (x₀ : K))
    rw [liesOver_apply hw, hvE_alg, ← Real.rpow_natCast (v (x₀ : K)),
      ← Real.rpow_mul hvx_pos.le] at heval
    have heval' :
        v (x₀ : K) ^ (1 : ℝ) = v (x₀ : K) ^ ((localDeg K (Sum.inl w_E) : ℝ) * α) := by
      rw [Real.rpow_one]
      exact heval
    have h1 : (1 : ℝ) = (localDeg K (Sum.inl w_E) : ℝ) * α :=
      (Real.rpow_right_inj hvx_pos hvx_lt.ne).mp heval'
    have hloc_ne : (localDeg K (Sum.inl w_E) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (localDeg_pos K (Sum.inl w_E)).ne'
    field_simp [hloc_ne]
    linarith
  refine ⟨w_E, hunder, fun y ↦ ?_⟩
  rw [normAbs_apply, normalizedAbsValue_inl, ← hvE_eq y, hw_eq_rpow y, hα_val,
    ← Real.rpow_mul (apply_nonneg v_E y)]
  congr 1
  have hloc_ne : (localDeg K (Sum.inl w_E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (localDeg_pos K (Sum.inl w_E)).ne'
  field_simp [hloc_ne]

end Ostrowski

/-! ### Galois transitivity on `placesAbove` and local-place lifting -/

section GaloisAction

/-- Every place of a number field admits an element with `0 < normAbs v x` and
`normAbs v x ≠ 1`. -/
private theorem exists_normAbs_pos_ne_one {K : Type*} [Field K] [NumberField K] (v : Place K) :
    ∃ x : K, 0 < normAbs v x ∧ normAbs v x ≠ 1 := by
  cases v with
  | inl p =>
    obtain ⟨a, ha_mem, ha_ne⟩ := p.asIdeal.exists_mem_ne_zero_of_ne_bot p.ne_bot
    refine ⟨(a : K), normAbs_pos _ (by simpa using ha_ne), ?_⟩
    have hvlt : NumberField.HeightOneSpectrum.adicAbv K p (a : K) < 1 := by
      have hlt := (FinitePlace.norm_lt_one_iff_mem K p a).mpr ha_mem
      simpa [FinitePlace.norm_embedding] using hlt
    have hlt : normAbs (Sum.inl p) (a : K) < 1 := by
      rw [normAbs_apply, normalizedAbsValue_inl]
      exact Real.rpow_lt_one ((NumberField.HeightOneSpectrum.adicAbv K p).nonneg _) hvlt
        (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    exact hlt.ne
  | inr w =>
    refine ⟨(2 : K), normAbs_pos _ (by norm_num), ?_⟩
    have hw2 : w (2 : K) = 2 := by
      rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
      norm_num
    have hgt1 : 1 < normAbs (Sum.inr w) (2 : K) := by
      rw [normAbs_apply, normalizedAbsValue_inr, hw2]
      have hpow : (1 : ℝ) < (2 : ℝ) ^ w.mult :=
        one_lt_pow₀ (by norm_num) InfinitePlace.mult_ne_zero
      exact Real.one_lt_rpow hpow (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    exact hgt1.ne'

/-- **Galois transitivity on `placesAbove`**: for a Galois extension `G / K` of number fields and
any two places `u₀, u ∈ placesAbove K G v`, there exists `σ : G ≃ₐ[K] G` such that
`normAbs u (σ z) = normAbs u₀ z` for all `z : G` and `localDeg K u = localDeg K u₀`. -/
theorem exists_galois_normAbs_eq {K G : Type*} [Field K] [NumberField K]
    [Field G] [NumberField G] [Algebra K G] [IsGalois K G]
    {v : Place K} {u₀ u : Place G}
    (hu₀ : u₀ ∈ placesAbove K G v) (hu : u ∈ placesAbove K G v) :
    ∃ σ : G ≃ₐ[K] G,
      (∀ z : G, normAbs u (σ z) = normAbs u₀ z) ∧ localDeg K u = localDeg K u₀ := by
  have hσ_norm : ∃ σ : G ≃ₐ[K] G, ∀ z : G, normAbs u (σ z) = normAbs u₀ z := by
    have hdown : placeDown K u = placeDown K u₀ :=
      (mem_placesAbove.mp hu).trans (mem_placesAbove.mp hu₀).symm
    cases u with
    | inr w =>
      cases u₀ with
      | inl _ => simp [placeDown_inr, placeDown_inl] at hdown
      | inr w₀ =>
        have hcomap : w.comap (algebraMap K G) = w₀.comap (algebraMap K G) := by
          simpa [placeDown_inr] using hdown
        obtain ⟨τ, hτ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hcomap
        refine ⟨τ.symm, fun z ↦ ?_⟩
        have hw_apply : w (τ.symm z) = w₀ z := by
          rw [← hτ]; rfl
        have hw_mult : w.mult = w₀.mult := by
          rw [← hτ]
          by_cases hr : w.IsReal
          · rw [hr.mult_eq_one, ((InfinitePlace.isReal_smul_iff (σ := τ)).mpr hr).mult_eq_one]
          · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hr
            rw [hc.mult_eq_two, ((InfinitePlace.isComplex_smul_iff (σ := τ)).mpr hc).mult_eq_two]
        rw [normAbs_apply, normAbs_apply, normalizedAbsValue_inr, normalizedAbsValue_inr,
          hw_apply, hw_mult]
    | inl p =>
      cases u₀ with
      | inr _ => simp [placeDown_inl, placeDown_inr] at hdown
      | inl p₀ =>
        have hunder : p.under (𝓞 K) = p₀.under (𝓞 K) := by
          simpa [placeDown_inl] using hdown
        let q : Ideal (𝓞 K) := (p₀.under (𝓞 K)).asIdeal
        have _ : p₀.asIdeal.LiesOver q :=
          (HeightOneSpectrum.under_eq_iff_liesOver (R := 𝓞 K) (B := 𝓞 G)).mp rfl
        have _ : p.asIdeal.LiesOver q :=
          (HeightOneSpectrum.under_eq_iff_liesOver (R := 𝓞 K) (B := 𝓞 G)).mp hunder
        obtain ⟨σ, hσ⟩ :=
          Ideal.exists_smul_eq_of_isGaloisGroup q p₀.asIdeal p.asIdeal (G ≃ₐ[K] G)
        let eσ : (𝓞 G) ≃+* (𝓞 G) := RingOfIntegers.mapRingEquiv σ.toRingEquiv
        have heσ_coe (a : 𝓞 G) : ((eσ a : 𝓞 G) : G) = σ (a : G) :=
          RingOfIntegers.mapRingEquiv_apply σ.toRingEquiv a
        have hmap_eq : Ideal.map eσ.toRingHom p₀.asIdeal = p.asIdeal := by
          have hgal : eσ.toRingHom = MulSemiringAction.toRingHom (G ≃ₐ[K] G) (𝓞 G) σ := by
            ext1 a
            apply RingOfIntegers.ext
            change ((eσ a : 𝓞 G) : G) = _
            rw [heσ_coe]
            exact (algebraMap_smul_eq_apply σ a).symm
          rw [hgal, ← Ideal.pointwise_smul_def, hσ]
        have habs : p.asIdeal.absNorm = p₀.asIdeal.absNorm := by
          rw [← hmap_eq]
          exact Ideal.absNorm_map_of_ringEquiv eσ p₀.asIdeal
        have hmult (a : 𝓞 G) (ha : a ≠ 0) :
            multiplicity p.asIdeal (Ideal.span {eσ a}) =
              multiplicity p₀.asIdeal (Ideal.span {a}) := by
          have hdvd_iff (k : ℕ) :
              p.asIdeal ^ k ∣ Ideal.span {eσ a} ↔ p₀.asIdeal ^ k ∣ Ideal.span {a} := by
            have hspan : Ideal.span {eσ a} = Ideal.map eσ.toRingHom (Ideal.span {a}) := by
              rw [Ideal.map_span, Set.image_singleton]
              rfl
            rw [← hmap_eq, ← Ideal.map_pow, hspan]
            constructor
            · rintro ⟨J, hJ⟩
              refine ⟨Ideal.map eσ.symm.toRingHom J, ?_⟩
              have h := congrArg (Ideal.map eσ.symm.toRingHom) hJ
              rw [Ideal.map_mul, Ideal.map_map, Ideal.map_map] at h
              have hcomp : eσ.symm.toRingHom.comp eσ.toRingHom = RingHom.id (𝓞 G) := by
                ext1 x; exact eσ.symm_apply_apply x
              rw [hcomp, Ideal.map_id, Ideal.map_id] at h
              exact h
            · rintro ⟨J, hJ⟩
              exact ⟨Ideal.map eσ.toRingHom J, by rw [hJ, Ideal.map_mul]⟩
          have hf0 : FiniteMultiplicity p₀.asIdeal (Ideal.span {a}) :=
            Ideal.finiteMultiplicity p₀.isPrime.ne_top (mt Ideal.span_singleton_eq_bot.mp ha)
          have hf1 : FiniteMultiplicity p.asIdeal (Ideal.span {eσ a}) :=
            Ideal.finiteMultiplicity p.isPrime.ne_top
              (mt Ideal.span_singleton_eq_bot.mp ((map_ne_zero_iff eσ eσ.injective).mpr ha))
          refine le_antisymm ?_ ?_
          · exact hf0.le_multiplicity_of_pow_dvd
              ((hdvd_iff _).mp (pow_multiplicity_dvd p.asIdeal (Ideal.span {eσ a})))
          · exact hf1.le_multiplicity_of_pow_dvd
              ((hdvd_iff _).mpr (pow_multiplicity_dvd p₀.asIdeal (Ideal.span {a})))
        have hnav_int (a : 𝓞 G) :
            normalizedAbsValue (Sum.inl p) (σ (a : G)) =
              normalizedAbsValue (Sum.inl p₀) (a : G) := by
          by_cases ha : a = 0
          · simp [ha]
          have hea : eσ a ≠ 0 := (map_ne_zero_iff eσ eσ.injective).mpr ha
          rw [← heσ_coe a, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
            normalizedAbsValue_inl_algebraMap_eq_absNorm_zpow p (eσ a) hea,
            normalizedAbsValue_inl_algebraMap_eq_absNorm_zpow p₀ a ha, habs, hmult a ha]
        refine ⟨σ, fun z ↦ ?_⟩
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 G) z
        rw [normAbs_apply, normAbs_apply, map_div₀, map_div₀, map_div₀,
          show algebraMap (𝓞 G) G a = (a : G) from rfl,
          show algebraMap (𝓞 G) G b = (b : G) from rfl, hnav_int a, hnav_int b]
  obtain ⟨σ, hσ⟩ := hσ_norm
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨x, hx_pos, hx_ne1⟩ := exists_normAbs_pos_ne_one v
  have h1 := hσ (algebraMap K G x)
  rw [AlgEquiv.commutes σ x, normAbs_algebraMap K u x, normAbs_algebraMap K u₀ x,
    mem_placesAbove.mp hu, mem_placesAbove.mp hu₀] at h1
  have hexp := (Real.rpow_right_inj hx_pos hx_ne1).mp h1
  have hfin_ne : (Module.finrank K G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := G)).ne'
  have hcast : (localDeg K u : ℝ) = (localDeg K u₀ : ℝ) := by
    field_simp [hfin_ne] at hexp
    exact hexp
  exact_mod_cast hcast

/-- Lifts an absolute value `w` on `E` lying over an infinite place `v` of `K` to a family of
Galois automorphisms `σ u : G ≃ₐ[K] G` matching `normAbs u (σ u (ι y))` at every
`u ∈ placesAbove K G (Sum.inr v)`. -/
theorem exists_galois_lift_infinite {K E G : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field G] [NumberField G]
    [Algebra K E] [Algebra K G] [IsGalois K G] (ι : E →ₐ[K] G)
    (v : InfinitePlace K) (w : AbsoluteValue E ℝ) [w.LiesOver v.1] :
    ∃ σ : Place G → (G ≃ₐ[K] G),
      ∀ u ∈ placesAbove K G (Sum.inr v), ∀ y : E,
        normAbs u (σ u (ι y)) =
          (w y ^ v.mult) ^ ((localDeg K u : ℝ) / Module.finrank ℚ G) := by
  classical
  obtain ⟨w_E, hcomap, _, hnorm_wE⟩ := exists_infinitePlace_of_liesOver v w
  let _ : Algebra E G := ι.toRingHom.toAlgebra
  have _ : IsScalarTower K E G := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  obtain ⟨u₀, hu₀_E⟩ := placesAbove_nonempty E (E := G) (Sum.inr w_E)
  have hu₀_K : u₀ ∈ placesAbove K G (Sum.inr v) := by
    rw [mem_placesAbove, ← placeDown_placeDown (E := E), mem_placesAbove.mp hu₀_E,
      placeDown_inr, hcomap]
  have hfin_eq : (Module.finrank ℚ G : ℝ) = Module.finrank ℚ E * Module.finrank E G := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ E G).symm
  have hnorm_u₀ (y : E) :
      normAbs u₀ (ι y) = (w y ^ v.mult) ^ ((localDeg K u₀ : ℝ) / Module.finrank ℚ G) := by
    have h1 : normAbs u₀ (ι y) =
        normAbs (Sum.inr w_E) y ^ ((localDeg E u₀ : ℝ) / Module.finrank E G) := by
      have h := normAbs_algebraMap E u₀ y
      rw [mem_placesAbove.mp hu₀_E] at h
      exact h
    rw [h1, hnorm_wE y, ← Real.rpow_mul (pow_nonneg (w.nonneg y) _)]
    congr 1
    have hloc : (localDeg K (Sum.inr w_E) : ℝ) * localDeg E u₀ = localDeg K u₀ := by
      have h := localDeg_mul (K := K) (E := E) (F := G) u₀
      rw [mem_placesAbove.mp hu₀_E] at h
      exact_mod_cast h
    rw [hfin_eq, ← hloc]
    ring
  have hex (u : Place G) :
      ∃ τ : G ≃ₐ[K] G, u ∈ placesAbove K G (Sum.inr v) →
        (∀ z : G, normAbs u (τ z) = normAbs u₀ z) ∧ localDeg K u = localDeg K u₀ := by
    by_cases hu : u ∈ placesAbove K G (Sum.inr v)
    · obtain ⟨τ, hτ1, hτ2⟩ := exists_galois_normAbs_eq hu₀_K hu
      exact ⟨τ, fun _ ↦ ⟨hτ1, hτ2⟩⟩
    · exact ⟨AlgEquiv.refl, fun h ↦ (hu h).elim⟩
  choose σ hσ using hex
  refine ⟨σ, fun u hu y ↦ ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hσ u hu
  rw [hσ1 (ι y), hnorm_u₀ y, hσ2]

/-- Lifts an absolute value `w` on `E` lying over a finite place `v` of `K` to a family of Galois
automorphisms `σ u : G ≃ₐ[K] G` matching `normAbs u (σ u (ι y))` at every
`u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v))`. -/
theorem exists_galois_lift_finite {K E G : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field G] [NumberField G]
    [Algebra K E] [Algebra K G] [IsGalois K G] (ι : E →ₐ[K] G)
    (v : FinitePlace K) (w : AbsoluteValue E ℝ) [w.LiesOver v.1] :
    ∃ σ : Place G → (G ≃ₐ[K] G),
      ∀ u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v)), ∀ y : E,
        normAbs u (σ u (ι y)) =
          w y ^ ((localDeg K u : ℝ) / Module.finrank ℚ G) := by
  classical
  obtain ⟨w_E, hunder, hnorm_wE⟩ := exists_finitePlace_of_liesOver v w
  let _ : Algebra E G := ι.toRingHom.toAlgebra
  have _ : IsScalarTower K E G := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  obtain ⟨u₀, hu₀_E⟩ := placesAbove_nonempty E (E := G) (Sum.inl w_E)
  have hu₀_K : u₀ ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v)) := by
    rw [mem_placesAbove, ← placeDown_placeDown (E := E), mem_placesAbove.mp hu₀_E,
      placeDown_inl, hunder]
  have hfin_eq : (Module.finrank ℚ G : ℝ) = Module.finrank ℚ E * Module.finrank E G := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ E G).symm
  have hnorm_u₀ (y : E) :
      normAbs u₀ (ι y) = w y ^ ((localDeg K u₀ : ℝ) / Module.finrank ℚ G) := by
    have h1 : normAbs u₀ (ι y) =
        normAbs (Sum.inl w_E) y ^ ((localDeg E u₀ : ℝ) / Module.finrank E G) := by
      have h := normAbs_algebraMap E u₀ y
      rw [mem_placesAbove.mp hu₀_E] at h
      exact h
    rw [h1, hnorm_wE y, ← Real.rpow_mul (w.nonneg y)]
    congr 1
    have hloc : (localDeg K (Sum.inl w_E) : ℝ) * localDeg E u₀ = localDeg K u₀ := by
      have h := localDeg_mul (K := K) (E := E) (F := G) u₀
      rw [mem_placesAbove.mp hu₀_E] at h
      exact_mod_cast h
    rw [hfin_eq, ← hloc]
    ring
  have hex (u : Place G) :
      ∃ τ : G ≃ₐ[K] G,
        u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v)) →
        (∀ z : G, normAbs u (τ z) = normAbs u₀ z) ∧ localDeg K u = localDeg K u₀ := by
    by_cases hu : u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v))
    · obtain ⟨τ, hτ1, hτ2⟩ := exists_galois_normAbs_eq hu₀_K hu
      exact ⟨τ, fun _ ↦ ⟨hτ1, hτ2⟩⟩
    · exact ⟨AlgEquiv.refl, fun h ↦ (hu h).elim⟩
  choose σ hσ using hex
  refine ⟨σ, fun u hu y ↦ ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hσ u hu
  rw [hσ1 (ι y), hnorm_u₀ y, hσ2]

end GaloisAction

/-! ### Descent of hyperplanes from an extension `G / K` to `K` -/

section DualDescent

/-- Any nonzero `G`-linear functional `φ_G : Module.Dual G (Fin n → G)` descends to a nonzero
`K`-linear functional `φ_K : Module.Dual K (Fin n → K)` vanishing on every `x : Fin n → K`
whose lift `liftVec K G x` lies in `ker φ_G`. -/
theorem exists_dual_descent {K G : Type*} [Field K] [Field G] [Algebra K G] {n : ℕ}
    {φ_G : Module.Dual G (Fin n → G)} (hφ : φ_G ≠ 0) :
    ∃ φ_K : Module.Dual K (Fin n → K), φ_K ≠ 0 ∧
      ∀ x : Fin n → K, φ_G (liftVec K G x) = 0 → φ_K x = 0 := by
  have hex : ∃ i₀ : Fin n, φ_G (Pi.single i₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ
    refine LinearMap.ext fun y ↦ ?_
    rw [show y = ∑ j : Fin n, y j • Pi.single j (1 : G) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, hall]
  obtain ⟨i₀, hi₀⟩ := hex
  let ψ : Module.Dual G (Fin n → G) := (φ_G (Pi.single i₀ 1))⁻¹ • φ_G
  have hψ_one : ψ (Pi.single i₀ 1) = 1 := by
    simp [ψ, inv_mul_cancel₀ hi₀]
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K G)
    (LinearMap.ker_eq_bot.mpr (algebraMap K G).injective)
  have hf1 : f 1 = 1 := by
    have h := LinearMap.congr_fun hf (1 : K)
    simpa using h
  let φ_K : Module.Dual K (Fin n → K) :=
    { toFun := fun x ↦ f (ψ (liftVec K G x))
      map_add' := fun x y ↦ by
        have hadd : liftVec K G (x + y) = liftVec K G x + liftVec K G y := by
          ext j; simp [liftVec_apply]
        rw [hadd, map_add, map_add]
      map_smul' := fun r x ↦ by
        have hsmul : liftVec K G (r • x) = algebraMap K G r • liftVec K G x := by
          ext j; simp [liftVec_apply]
        rw [hsmul, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]
        rfl }
  refine ⟨φ_K, ?_, fun x hx ↦ ?_⟩
  · intro h0
    have hval := LinearMap.congr_fun h0 (Pi.single i₀ 1)
    have hlift : liftVec K G (Pi.single i₀ (1 : K)) = Pi.single i₀ (1 : G) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [liftVec_apply]
      · simp [liftVec_apply, Pi.single_eq_of_ne hj]
    simp only [φ_K, LinearMap.coe_mk, AddHom.coe_mk, hlift, hψ_one, hf1,
      LinearMap.zero_apply] at hval
    exact one_ne_zero hval
  · simp [φ_K, ψ, hx]

end DualDescent

end NumberField
