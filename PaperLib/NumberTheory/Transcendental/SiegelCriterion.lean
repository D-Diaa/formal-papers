/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Degree-Normalized Completion Absolute Values and Siegel's Linear Independence Criterion

This module equips each local completion `v.Completion` of a number field `K` (for `v : Place K`)
with the `[K : ℚ]`-normalized local absolute value `Place.normAbsCompletion v : v.Completion →*₀ ℝ`,
extending `TauCeti.GlobalNumberFields.normAbs`, together with the Archimedean indicator `Place.eps`.
It then proves Siegel's linear independence criterion over arbitrary number fields—in eventual,
`Filter.limsup`, and `Filter.Tendsto` forms—unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a concrete rational witness via Pell
approximations to `√2`.

## Main definitions

* `TauCeti.GlobalNumberFields.Place.eps`: the Archimedean indicator (`0` at finite places, `1` at
  infinite places) on `Place K`.
* `TauCeti.GlobalNumberFields.Place.normAbsCompletion`: the `[K : ℚ]`-normalized multiplicative
  absolute value on `v.Completion` extending `TauCeti.GlobalNumberFields.normAbs v`.

## Main results

* `TauCeti.GlobalNumberFields.Place.normAbsCompletion_coe`: restriction of `Place.normAbsCompletion`
  along `algebraMap K v.Completion` recovers `TauCeti.GlobalNumberFields.normAbs`.
* `TauCeti.GlobalNumberFields.Place.normAbsCompletion_add_le`,
  `TauCeti.GlobalNumberFields.Place.normAbsCompletion_sum_le`,
  `TauCeti.GlobalNumberFields.Place.normAbsCompletion_sum_le_rpow_eps`: triangle and finite-sum
  estimates on `v.Completion` across finite and infinite places.
* `NumberField.linearIndependent_of_matrix_approx`,
  `NumberField.linearIndependent_of_matrix_approx_limsup`,
  `NumberField.linearIndependent_of_matrix_approx_tendsto`: Siegel's linear independence criterion
  over number fields in eventual-bound, `Filter.limsup`, and `Filter.Tendsto` forms.
* `NumberField.linearIndependent_rat_one_sqrt_two_via_siegel`,
  `NumberField.siegelCriterion_rat_joint_witness`: rational Pell witnesses verifying all joint
  hypotheses of `NumberField.linearIndependent_of_matrix_approx`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975.
  doi:10.1017/CBO9780511565977
* S. Lang, *Introduction to Diophantine Approximations*, 2nd ed., Springer, 1995.
  doi:10.1007/978-1-4612-4220-8
* S. David, N. Hirata-Kohno, and M. Kawashima, *Can polylogarithms at algebraic points be linearly
  independent?*, Mosc. J. Comb. Number Theory 9 (2020), no. 4, 389–406.
  doi:10.2140/moscow.2020.9.389

## Tags

Siegel criterion, linear independence, number field, product formula, transcendental number theory
-/

public section

open Filter Function IsDedekindDomain NumberField
open scoped NumberField Topology

namespace TauCeti.GlobalNumberFields

section Eps

variable {K : Type*} [Field K]

/-- Indicator distinguishing Archimedean (`1`) from non-Archimedean (`0`) places of `K`. -/
@[expose] def Place.eps (v : Place K) : ℝ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) v

/-- Definitional equality for `Place.eps`. -/
theorem Place.eps_def (v : Place K) :
    Place.eps v = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) v :=
  rfl

@[simp, grind =]
theorem Place.eps_inl (w : HeightOneSpectrum (𝓞 K)) :
    Place.eps (Sum.inl w : Place K) = 0 :=
  rfl

@[simp, grind =]
theorem Place.eps_inr (w : InfinitePlace K) :
    Place.eps (Sum.inr w : Place K) = 1 :=
  rfl

/-- `Place.eps` is nonnegative at every place. -/
theorem Place.eps_nonneg (v : Place K) : 0 ≤ Place.eps v := by
  cases v <;> simp

/-- `Place.eps` is at most `1` at every place. -/
theorem Place.eps_le_one (v : Place K) : Place.eps v ≤ 1 := by
  cases v <;> simp

end Eps

section LocalCompletionNorm

open scoped WithZero

variable {K : Type*} [Field K] [NumberField K]

private lemma inv_finrank_pos : (0 : ℝ) < (1 : ℝ) / Module.finrank ℚ K := by
  have hpos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  positivity

private lemma mult_div_finrank_pos (w : InfinitePlace K) :
    (0 : ℝ) < (w.mult : ℝ) / Module.finrank ℚ K := by
  have hm : (0 : ℝ) < w.mult := by exact_mod_cast InfinitePlace.mult_pos
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  positivity

private lemma mult_div_finrank_le_one (w : InfinitePlace K) :
    (w.mult : ℝ) / Module.finrank ℚ K ≤ 1 := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_one hd]
  have hle : w.mult ≤ ∑ w' : InfinitePlace K, w'.mult :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  rw [InfinitePlace.sum_mult_eq] at hle
  exact_mod_cast hle

/-- The degree-normalized absolute value on the completion `v.Completion` of a number field `K`
at a place `v : Place K`: `‖x‖ ^ (1 / [K : ℚ])` at a finite place and `‖x‖ ^ (w.mult / [K : ℚ])`
at an infinite place `w`. It extends `TauCeti.GlobalNumberFields.normAbs v` along `algebraMap`. -/
@[expose] noncomputable def Place.normAbsCompletion (v : Place K) : v.Completion →*₀ ℝ :=
  match v with
  | .inl _ =>
    { toFun x := ‖x‖ ^ ((1 : ℝ) / Module.finrank ℚ K)
      map_zero' := by
        rw [norm_zero, Real.zero_rpow (inv_finrank_pos (K := K)).ne']
      map_one' := by simp
      map_mul' x y := by
        rw [norm_mul, Real.mul_rpow (norm_nonneg x) (norm_nonneg y)] }
  | .inr w =>
    { toFun x := ‖x‖ ^ ((w.mult : ℝ) / Module.finrank ℚ K)
      map_zero' := by
        rw [norm_zero, Real.zero_rpow (mult_div_finrank_pos w).ne']
      map_one' := by simp
      map_mul' x y := by
        rw [norm_mul, Real.mul_rpow (norm_nonneg x) (norm_nonneg y)] }

/-- Evaluation of `Place.normAbsCompletion` at a finite place. -/
theorem Place.normAbsCompletion_inl (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) :
    Place.normAbsCompletion (Sum.inl w) x = ‖x‖ ^ ((1 : ℝ) / Module.finrank ℚ K) :=
  rfl

/-- Evaluation of `Place.normAbsCompletion` at an infinite place. -/
theorem Place.normAbsCompletion_inr (w : InfinitePlace K) (x : w.Completion) :
    Place.normAbsCompletion (Sum.inr w) x = ‖x‖ ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
  rfl

/-- Along the canonical embedding `K →+* v.Completion`, `Place.normAbsCompletion v` restricts to
`TauCeti.GlobalNumberFields.normAbs v`. -/
@[simp]
theorem Place.normAbsCompletion_coe (v : Place K) (x : K) :
    Place.normAbsCompletion v (algebraMap K v.Completion x) = normAbs v x := by
  cases v with
  | inl w =>
    rw [normAbsCompletion_inl, normAbs_inl, ← FinitePlace.norm_embedding,
      FinitePlace.embedding_apply, HeightOneSpectrum.algebraMap_adicCompletion]
    rfl
  | inr w =>
    rw [normAbsCompletion_inr, normAbs_inr, AbsoluteValue.Completion.algebraMap_def,
      AbsoluteValue.Completion.norm_coe]
    rfl

/-- `Place.normAbsCompletion` is everywhere nonnegative. -/
theorem Place.normAbsCompletion_nonneg (v : Place K) (x : v.Completion) :
    0 ≤ Place.normAbsCompletion v x := by
  cases v with
  | inl w =>
    rw [normAbsCompletion_inl]
    exact Real.rpow_nonneg (norm_nonneg x) _
  | inr w =>
    rw [normAbsCompletion_inr]
    exact Real.rpow_nonneg (norm_nonneg x) _

/-- `Place.normAbsCompletion v x` vanishes if and only if `x = 0`. -/
theorem Place.normAbsCompletion_eq_zero_iff (v : Place K) {x : v.Completion} :
    Place.normAbsCompletion v x = 0 ↔ x = 0 := by
  cases v with
  | inl w =>
    rw [normAbsCompletion_inl,
      Real.rpow_eq_zero (norm_nonneg x) (inv_finrank_pos (K := K)).ne', norm_eq_zero]
  | inr w =>
    rw [normAbsCompletion_inr, Real.rpow_eq_zero (norm_nonneg x) (mult_div_finrank_pos w).ne',
      norm_eq_zero]

/-- `Place.normAbsCompletion` is strictly positive on nonzero elements. -/
theorem Place.normAbsCompletion_pos (v : Place K) {x : v.Completion} (hx : x ≠ 0) :
    0 < Place.normAbsCompletion v x :=
  (Place.normAbsCompletion_nonneg v x).lt_of_ne'
    (mt (Place.normAbsCompletion_eq_zero_iff v).mp hx)

/-- `Place.normAbsCompletion` is invariant under negation. -/
@[simp]
theorem Place.normAbsCompletion_neg (v : Place K) (x : v.Completion) :
    Place.normAbsCompletion v (-x) = Place.normAbsCompletion v x := by
  cases v with
  | inl w => rw [normAbsCompletion_inl, normAbsCompletion_inl, norm_neg]
  | inr w => rw [normAbsCompletion_inr, normAbsCompletion_inr, norm_neg]

/-- Ultrametric inequality for `Place.normAbsCompletion` at a finite place. -/
theorem Place.normAbsCompletion_inl_add_le_max (w : HeightOneSpectrum (𝓞 K))
    (x y : w.adicCompletion K) :
    Place.normAbsCompletion (Sum.inl w) (x + y) ≤
      max (Place.normAbsCompletion (Sum.inl w) x) (Place.normAbsCompletion (Sum.inl w) y) := by
  rw [normAbsCompletion_inl, normAbsCompletion_inl, normAbsCompletion_inl]
  rcases le_max_iff.mp (Valued.isNonarchimedean_norm (w.adicCompletion K) ℤᵐ⁰ x y) with
    hx | hy
  · exact le_max_of_le_left
      (Real.rpow_le_rpow (norm_nonneg _) hx (inv_finrank_pos (K := K)).le)
  · exact le_max_of_le_right
      (Real.rpow_le_rpow (norm_nonneg _) hy (inv_finrank_pos (K := K)).le)

/-- Archimedean power-triangle inequality for `Place.normAbsCompletion` at an infinite place `w`,
holding because `w.mult / [K : ℚ] ≤ 1`. -/
theorem Place.normAbsCompletion_inr_add_le (w : InfinitePlace K) (x y : w.Completion) :
    Place.normAbsCompletion (Sum.inr w) (x + y) ≤
      Place.normAbsCompletion (Sum.inr w) x + Place.normAbsCompletion (Sum.inr w) y := by
  rw [normAbsCompletion_inr, normAbsCompletion_inr, normAbsCompletion_inr]
  have hp0 : 0 ≤ (w.mult : ℝ) / Module.finrank ℚ K := (mult_div_finrank_pos w).le
  have h1 : ‖x + y‖ ^ ((w.mult : ℝ) / Module.finrank ℚ K) ≤
      (‖x‖ + ‖y‖) ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hp0
  exact h1.trans (Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg y)
    hp0 (mult_div_finrank_le_one w))

/-- Triangle inequality for `Place.normAbsCompletion` at any place `v : Place K`. -/
theorem Place.normAbsCompletion_add_le (v : Place K) (x y : v.Completion) :
    Place.normAbsCompletion v (x + y) ≤
      Place.normAbsCompletion v x + Place.normAbsCompletion v y := by
  cases v with
  | inl w =>
    exact (Place.normAbsCompletion_inl_add_le_max w x y).trans
      (max_le (le_add_of_nonneg_right (Place.normAbsCompletion_nonneg _ _))
        (le_add_of_nonneg_left (Place.normAbsCompletion_nonneg _ _)))
  | inr w => exact Place.normAbsCompletion_inr_add_le w x y

/-- Finite-sum bound for `Place.normAbsCompletion` at a finite place over a nonempty finite index
type. -/
theorem Place.normAbsCompletion_inl_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : HeightOneSpectrum (𝓞 K)) (f : ι → w.adicCompletion K) :
    Place.normAbsCompletion (Sum.inl w) (∑ i, f i) ≤
      ⨆ i, Place.normAbsCompletion (Sum.inl w) (f i) := by
  have hna : IsNonarchimedean (norm : w.adicCompletion K → ℝ) :=
    Valued.isNonarchimedean_norm (w.adicCompletion K) ℤᵐ⁰
  obtain ⟨i₀, -, hi₀⟩ := hna.finset_image_add_of_nonempty f Finset.univ_nonempty
  have hle : Place.normAbsCompletion (Sum.inl w) (∑ i, f i) ≤
      Place.normAbsCompletion (Sum.inl w) (f i₀) := by
    rw [normAbsCompletion_inl, normAbsCompletion_inl]
    exact Real.rpow_le_rpow (norm_nonneg _) hi₀ (inv_finrank_pos (K := K)).le
  exact hle.trans
    (le_ciSup (Finite.bddAbove_range (fun i ↦ Place.normAbsCompletion (Sum.inl w) (f i))) i₀)

/-- Finite-sum bound for `Place.normAbsCompletion` at an infinite place `w` over a nonempty finite
index type, gaining the local power factor `(Fintype.card ι) ^ (w.mult / [K : ℚ])`. -/
theorem Place.normAbsCompletion_inr_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : InfinitePlace K) (f : ι → w.Completion) :
    Place.normAbsCompletion (Sum.inr w) (∑ i, f i) ≤
      (Fintype.card ι : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
        ⨆ i, Place.normAbsCompletion (Sum.inr w) (f i) := by
  rw [normAbsCompletion_inr]
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ ‖f i‖)
  have hnorm_sum : ‖∑ i, f i‖ ≤ (Fintype.card ι : ℝ) * ‖f i₀‖ := by
    calc ‖∑ i, f i‖
        ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖f i₀‖ :=
          Finset.sum_le_sum fun i _ ↦ hi₀ ▸ le_ciSup (Finite.bddAbove_range (fun j ↦ ‖f j‖)) i
      _ = (Fintype.card ι : ℝ) * ‖f i₀‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp0 : 0 ≤ (w.mult : ℝ) / Module.finrank ℚ K := (mult_div_finrank_pos w).le
  have hpow : ‖∑ i, f i‖ ^ ((w.mult : ℝ) / Module.finrank ℚ K) ≤
      (Fintype.card ι : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
        Place.normAbsCompletion (Sum.inr w) (f i₀) := by
    calc ‖∑ i, f i‖ ^ ((w.mult : ℝ) / Module.finrank ℚ K)
        ≤ ((Fintype.card ι : ℝ) * ‖f i₀‖) ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_sum hp0
      _ = (Fintype.card ι : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
            ‖f i₀‖ ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
          Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)
      _ = (Fintype.card ι : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
            Place.normAbsCompletion (Sum.inr w) (f i₀) := by
          rw [← normAbsCompletion_inr w (f i₀)]
  exact hpow.trans <| mul_le_mul_of_nonneg_left
    (le_ciSup (Finite.bddAbove_range (fun i ↦ Place.normAbsCompletion (Sum.inr w) (f i))) i₀)
    (by positivity)

/-- Unified finite-sum bound for `Place.normAbsCompletion` at any place `v : Place K` over a
nonempty finite index type. -/
theorem Place.normAbsCompletion_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : Place K) (f : ι → v.Completion) :
    Place.normAbsCompletion v (∑ i, f i) ≤
      Sum.elim (fun _ ↦ (1 : ℝ))
          (fun w ↦ (Fintype.card ι : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K)) v *
        ⨆ i, Place.normAbsCompletion v (f i) := by
  cases v with
  | inl w =>
    simpa only [Sum.elim_inl, one_mul] using Place.normAbsCompletion_inl_sum_le w f
  | inr w =>
    simpa only [Sum.elim_inr] using Place.normAbsCompletion_inr_sum_le w f

/-- Uniform finite-sum bound for `Place.normAbsCompletion` using `Place.eps v` as the exponent of
`Fintype.card ι`. -/
theorem Place.normAbsCompletion_sum_le_rpow_eps {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : Place K) (f : ι → v.Completion) :
    Place.normAbsCompletion v (∑ i, f i) ≤
      (Fintype.card ι : ℝ) ^ Place.eps v * ⨆ i, Place.normAbsCompletion v (f i) := by
  refine (Place.normAbsCompletion_sum_le v f).trans ?_
  have hsup : 0 ≤ ⨆ i, Place.normAbsCompletion v (f i) :=
    Real.iSup_nonneg fun i ↦ Place.normAbsCompletion_nonneg v (f i)
  refine mul_le_mul_of_nonneg_right ?_ hsup
  cases v with
  | inl w => simp
  | inr w =>
    rw [Sum.elim_inr, Place.eps_inr, Real.rpow_one]
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hcard (mult_div_finrank_le_one w)

end LocalCompletionNorm

end TauCeti.GlobalNumberFields

namespace NumberField

open TauCeti.GlobalNumberFields

section SiegelCriterion

open scoped Matrix

private lemma finprod_exp_eq_exp_finsum {α : Type*} {f : α → ℝ} (hf : HasFiniteSupport f) :
    ∏ᶠ a, Real.exp (f a) = Real.exp (∑ᶠ a, f a) := by
  classical
  have hsupp : mulSupport (fun a ↦ Real.exp (f a)) ⊆ hf.toFinset := by
    intro a ha
    rw [mem_mulSupport, ne_eq, Real.exp_eq_one_iff] at ha
    exact hf.mem_toFinset.mpr ha
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    finsum_eq_sum_of_support_subset _ fun a ha ↦ hf.mem_toFinset.mpr ha, Real.exp_sum]

private lemma exists_col_dot_ne_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (hdet : A.det ≠ 0) {c : ι → K} (hc : c ≠ 0) :
    ∃ ℓ : ι, ∑ i : ι, c i * A i ℓ ≠ 0 := by
  by_contra! hall
  have hmul : Aᵀ *ᵥ c = 0 := by
    ext ℓ
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hall ℓ
  have hunit : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hdet)
  have hc0 : c = 0 := by
    calc c = (1 : Matrix ι ι K) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (Aᵀ⁻¹ * Aᵀ) *ᵥ c := by rw [Matrix.nonsing_inv_mul Aᵀ hunit]
      _ = Aᵀ⁻¹ *ᵥ (Aᵀ *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hc hc0

private noncomputable def placeSumConst {K : Type*} [Field K] [NumberField K]
    (ι : Type*) [Fintype ι] (v : Place K) : ℝ :=
  Sum.elim (fun _ ↦ (1 : ℝ))
    (fun w ↦ (Fintype.card ι : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K)) v

private lemma placeSumConst_nonneg {K : Type*} [Field K] [NumberField K]
    (ι : Type*) [Fintype ι] (v : Place K) : 0 ≤ placeSumConst ι v := by
  cases v <;> simp only [placeSumConst, Sum.elim_inl, Sum.elim_inr] <;> positivity

private lemma placeSumConst_hasFiniteMulSupport {K : Type*} [Field K] [NumberField K]
    (ι : Type*) [Fintype ι] : HasFiniteMulSupport (placeSumConst (K := K) ι) := by
  refine (Set.finite_range (Sum.inr : InfinitePlace K → Place K)).subset ?_
  rintro (w | w) hw
  · exact absurd rfl hw
  · exact ⟨w, rfl⟩

private lemma siegel_D_hasFiniteMulSupport {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {c : Option ι → K} (hc : c ≠ 0) :
    HasFiniteMulSupport (fun v : Place K ↦
      max 1 (placeSumConst (Option ι) v * ⨆ i : Option ι, normAbs v (c i))) := by
  have hK₁_supp := placeSumConst_hasFiniteMulSupport (K := K) (Option ι)
  have hc_supp := hasFiniteMulSupport_iSup_normAbs (K := K) hc
  refine (hK₁_supp.union hc_supp).subset fun v hv ↦ ?_
  by_contra hmem
  simp only [Set.mem_union, mem_mulSupport, not_or, not_not] at hmem
  apply hv
  change max 1 (placeSumConst (Option ι) v * ⨆ i, normAbs v (c i)) = 1
  rw [hmem.1, hmem.2, mul_one, max_self]

private lemma eventually_const_mul_exp_lt_one (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-δ * (n : ℝ)) < 1 := by
  have hpow : Tendsto (fun n : ℕ ↦ (Real.exp (-δ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hmul : Tendsto (fun n : ℕ ↦ C * (Real.exp (-δ)) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  have htend : Tendsto (fun n : ℕ ↦ C * Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) := by
    refine hmul.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-δ), neg_mul]
  exact htend.eventually (gt_mem_nhds one_pos)

variable {K : Type*} [Field K] [NumberField K]

/-- **Siegel's linear independence criterion over number fields** (`Filter.atTop` bound form):
suppose `θ : ι → v₀.Completion` is a finite nonempty family of local numbers at a place `v₀` of
`K`, and `(M n)_{n}` is a sequence of invertible `(Option ι) × (Option ι)` matrices over `K` such
that:
1. the degree-normalized absolute values `normAbs v (M n i ℓ)` at every place `v` are bounded by
   `Real.exp (F v n)` for a finitely supported nonnegative family `F · n`;
2. the linear approximation remainders
   `algebraMap K v₀.Completion (M n none ℓ) * θ j - algebraMap K v₀.Completion (M n (some j) ℓ)`
   at `v₀` decay at rate `Real.exp ((-A + η n) * n)` with `η n → 0`;
3. the non-`v₀` height sum `(∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / n` is eventually at most
   some `B < A`.
Then `1` together with `(θ j)_{j ∈ ι}` is linearly independent over `K`. -/
theorem linearIndependent_of_matrix_approx (v₀ : Place K)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (θ : ι → v₀.Completion) (M : ℕ → Matrix (Option ι) (Option ι) K)
    (F : Place K → ℕ → ℝ) (A : ℝ)
    (hM_det : ∀ᶠ n in atTop, (M n).det ≠ 0)
    (hF_nonneg : ∀ v n, 0 ≤ F v n)
    (hF_supp : ∀ n, HasFiniteSupport (fun v ↦ F v n))
    (hM_bd : ∀ᶠ n in atTop, ∀ v : Place K, ∀ i ℓ : Option ι,
      normAbs v (M n i ℓ) ≤ Real.exp (F v n))
    (hR_bd : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (j : ι) (ℓ : Option ι),
        Place.normAbsCompletion v₀ (algebraMap K v₀.Completion (M n none ℓ) * θ j -
          algebraMap K v₀.Completion (M n (some j) ℓ)) ≤ Real.exp ((-A + η n) * (n : ℝ)))
    (hF_lim : ∃ B < A, ∀ᶠ n in atTop,
      (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / (n : ℝ) ≤ B) :
    LinearIndependent K (fun o : Option ι ↦ o.elim (1 : v₀.Completion) θ) := by
  classical
  -- Step 1: Assume a nontrivial `K`-linear relation and isolate `c none` in `v₀.Completion`.
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hrel, i₀, hi₀⟩ := hdep
  have hc_ne : c ≠ 0 := fun h ↦ hi₀ (congrFun h i₀)
  let φ₀ : K →+* v₀.Completion := algebraMap K v₀.Completion
  have hrel' : φ₀ (c none) = -∑ j : ι, φ₀ (c (some j)) * θ j := by
    rw [Fintype.sum_option] at hrel
    simp only [Option.elim_none, Option.elim_some, Algebra.smul_def, mul_one] at hrel
    exact eq_neg_of_add_eq_zero_left hrel
  -- Step 2: Define the `n`-independent placewise constants `C₀` (at `v₀`) and `D₀` (outside `v₀`).
  let C₀ : ℝ := placeSumConst ι v₀ * ⨆ j : ι, normAbs v₀ (c (some j))
  have hC₀_nonneg : 0 ≤ C₀ := mul_nonneg (placeSumConst_nonneg ι v₀)
    (Real.iSup_nonneg fun j ↦ normAbs_nonneg v₀ (c (some j)))
  let D : Place K → ℝ := fun v ↦
    max 1 (placeSumConst (Option ι) v * ⨆ i : Option ι, normAbs v (c i))
  have hD_supp : HasFiniteMulSupport D := siegel_D_hasFiniteMulSupport hc_ne
  let D₀ : ℝ := ∏ᶠ v : {v : Place K // v ≠ v₀}, D v.1
  have hD₀_nonneg : 0 ≤ D₀ := finprod_nonneg fun _ ↦ zero_le_one.trans (le_max_left 1 _)
  -- Step 3: Choose `n ≥ 1` large enough and a column `ℓ` with nonzero linear combination `x ∈ K`.
  obtain ⟨η, hη_tendsto, hR_ev⟩ := hR_bd
  obtain ⟨B, hBA, hF_ev⟩ := hF_lim
  let δ : ℝ := (A - B) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hη_ev : ∀ᶠ n : ℕ in atTop, η n < δ :=
    hη_tendsto.eventually (gt_mem_nhds hδ)
  have hlt1_ev : ∀ᶠ n : ℕ in atTop, (C₀ * D₀) * Real.exp (-δ * (n : ℝ)) < 1 :=
    eventually_const_mul_exp_lt_one (C₀ * D₀) hδ
  obtain ⟨n, hn1, hdet_n, hM_n, hR_n, hF_n, hη_n, hlt1⟩ :=
    (eventually_ge_atTop 1 |>.and (hM_det.and (hM_bd.and (hR_ev.and
      (hF_ev.and (hη_ev.and hlt1_ev)))))).exists
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨ℓ, hℓ_ne⟩ := exists_col_dot_ne_zero hdet_n hc_ne
  let x : K := ∑ i : Option ι, c i * M n i ℓ
  have hx_ne : x ≠ 0 := hℓ_ne
  -- Step 4: Bound `|x|_{v₀}` via the approximation remainders and `max 1 |x|_v` for `v ≠ v₀`.
  have hx_v₀_eq : φ₀ x =
      -∑ j : ι, φ₀ (c (some j)) * (φ₀ (M n none ℓ) * θ j - φ₀ (M n (some j) ℓ)) := by
    change φ₀ (∑ i : Option ι, c i * M n i ℓ) = _
    rw [Fintype.sum_option, map_add, map_mul, map_sum, hrel']
    simp_rw [map_mul]
    rw [neg_mul, Finset.sum_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hbd_v₀ : normAbs v₀ x ≤ C₀ * Real.exp ((-A + η n) * (n : ℝ)) := by
    rw [← Place.normAbsCompletion_coe, hx_v₀_eq, Place.normAbsCompletion_neg]
    refine (Place.normAbsCompletion_sum_le v₀ _).trans ?_
    change placeSumConst ι v₀ * _ ≤ placeSumConst ι v₀ * _ * _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (placeSumConst_nonneg ι v₀)
    refine ciSup_le fun j ↦ ?_
    rw [map_mul, Place.normAbsCompletion_coe]
    exact mul_le_mul
      (le_ciSup (Finite.bddAbove_range (fun k ↦ normAbs v₀ (c (some k)))) j)
      (hR_n j ℓ) (Place.normAbsCompletion_nonneg _ _)
      (Real.iSup_nonneg fun k ↦ normAbs_nonneg v₀ (c (some k)))
  have hbd_other : ∀ v : {v : Place K // v ≠ v₀},
      max 1 (normAbs v.1 x) ≤ D v.1 * Real.exp (F v.1 n) := by
    intro v
    have hx_v : normAbs v.1 x ≤
        (placeSumConst (Option ι) v.1 * ⨆ i : Option ι, normAbs v.1 (c i)) *
          Real.exp (F v.1 n) := by
      change normAbs v.1 (∑ i : Option ι, c i * M n i ℓ) ≤ _
      rw [← Place.normAbsCompletion_coe, map_sum]
      refine (Place.normAbsCompletion_sum_le v.1 _).trans ?_
      change placeSumConst (Option ι) v.1 * _ ≤ placeSumConst (Option ι) v.1 * _ * _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (placeSumConst_nonneg (Option ι) v.1)
      refine ciSup_le fun i ↦ ?_
      have hcoe : Place.normAbsCompletion v.1 (algebraMap K v.1.Completion (c i * M n i ℓ)) =
          normAbs v.1 (c i) * normAbs v.1 (M n i ℓ) := by
        rw [Place.normAbsCompletion_coe, map_mul]
      exact hcoe.le.trans (mul_le_mul
        (le_ciSup (Finite.bddAbove_range (fun k ↦ normAbs v.1 (c k))) i)
        (hM_n v.1 i ℓ) (normAbs_nonneg _ _)
        (Real.iSup_nonneg fun k ↦ normAbs_nonneg v.1 (c k)))
    refine max_le ?_ (hx_v.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (Real.exp_pos _).le))
    exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (Real.one_le_exp (hF_nonneg v.1 n))
  -- Step 5: Assemble the product formula for `x ≠ 0` and derive `1 ≤ (C₀ * D₀) * exp (-δ n) < 1`.
  have hprod_other : ∏ᶠ v : {v : Place K // v ≠ v₀}, normAbs v.1 x ≤
      D₀ * Real.exp (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) := by
    have hx_supp : HasFiniteMulSupport fun v : {v : Place K // v ≠ v₀} ↦ normAbs v.1 x :=
      (hasFiniteMulSupport_normAbs hx_ne).preimage Subtype.coe_injective.injOn
    have hmax_supp : HasFiniteMulSupport
        fun v : {v : Place K // v ≠ v₀} ↦ max 1 (normAbs v.1 x) :=
      hx_supp.fun_comp (g := max 1) (max_self 1)
    have hD_sub_supp : HasFiniteMulSupport fun v : {v : Place K // v ≠ v₀} ↦ D v.1 :=
      hD_supp.preimage Subtype.coe_injective.injOn
    have hF_sub_supp : HasFiniteSupport fun v : {v : Place K // v ≠ v₀} ↦ F v.1 n :=
      (hF_supp n).preimage Subtype.coe_injective.injOn
    have hE_supp : HasFiniteMulSupport fun v : {v : Place K // v ≠ v₀} ↦ Real.exp (F v.1 n) := by
      refine hF_sub_supp.subset fun v hv ↦ ?_
      rwa [mem_mulSupport, ne_eq, Real.exp_eq_one_iff] at hv
    have hle1 := finprod_le_finprod₀ hx_supp (fun v ↦ normAbs_nonneg v.1 x)
      hmax_supp (fun v ↦ le_max_right 1 (normAbs v.1 x))
    have hle2 := finprod_le_finprod₀ hmax_supp (fun v ↦ zero_le_one.trans (le_max_left 1 _))
      (hD_sub_supp.mul hE_supp) hbd_other
    dsimp only [Pi.mul_apply] at hle2
    rw [finprod_mul_distrib hD_sub_supp hE_supp, finprod_exp_eq_exp_finsum hF_sub_supp] at hle2
    exact hle1.trans hle2
  have hprod_split : normAbs v₀ x * ∏ᶠ v : {v : Place K // v ≠ v₀}, normAbs v.1 x = 1 := by
    rw [finprod_subtype_eq_finprod_cond (f := fun v ↦ normAbs v x) (p := (· ≠ v₀)),
      mul_finprod_cond_ne v₀ (hasFiniteMulSupport_normAbs hx_ne), finprod_normAbs_eq_one hx_ne]
  have hsum_F_le : ∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n ≤ B * (n : ℝ) :=
    (div_le_iff₀ hn_pos).mp hF_n
  have hexp_le : Real.exp ((-A + η n) * (n : ℝ) + ∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) ≤
      Real.exp (-δ * (n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hcoef : -A + η n + B ≤ -δ := by dsimp [δ] at hη_n ⊢; linarith
    nlinarith
  have hcontr : (1 : ℝ) ≤ (C₀ * D₀) * Real.exp (-δ * (n : ℝ)) := by
    calc (1 : ℝ)
        = normAbs v₀ x * ∏ᶠ v : {v : Place K // v ≠ v₀}, normAbs v.1 x := hprod_split.symm
      _ ≤ (C₀ * Real.exp ((-A + η n) * (n : ℝ))) *
            (D₀ * Real.exp (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n)) :=
          mul_le_mul hbd_v₀ hprod_other (finprod_nonneg fun _ ↦ normAbs_nonneg _ _)
            (mul_nonneg hC₀_nonneg (Real.exp_pos _).le)
      _ = (C₀ * D₀) *
            Real.exp ((-A + η n) * (n : ℝ) + ∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
      _ ≤ (C₀ * D₀) * Real.exp (-δ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC₀_nonneg hD₀_nonneg)
  linarith

/-- **Siegel's linear independence criterion over number fields** (`Filter.limsup` form):
generalizes `linearIndependent_of_matrix_approx` by replacing the eventual bound by boundedness
above of `u n := (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / n` together with
`Filter.limsup u Filter.atTop < A`. -/
theorem linearIndependent_of_matrix_approx_limsup (v₀ : Place K)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (θ : ι → v₀.Completion) (M : ℕ → Matrix (Option ι) (Option ι) K)
    (F : Place K → ℕ → ℝ) (A : ℝ)
    (hM_det : ∀ᶠ n in atTop, (M n).det ≠ 0)
    (hF_nonneg : ∀ v n, 0 ≤ F v n)
    (hF_supp : ∀ n, HasFiniteSupport (fun v ↦ F v n))
    (hM_bd : ∀ᶠ n in atTop, ∀ v : Place K, ∀ i ℓ : Option ι,
      normAbs v (M n i ℓ) ≤ Real.exp (F v n))
    (hR_bd : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (j : ι) (ℓ : Option ι),
        Place.normAbsCompletion v₀ (algebraMap K v₀.Completion (M n none ℓ) * θ j -
          algebraMap K v₀.Completion (M n (some j) ℓ)) ≤ Real.exp ((-A + η n) * (n : ℝ)))
    (hF_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / (n : ℝ)))
    (hF_limsup : limsup
      (fun n ↦ (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / (n : ℝ)) atTop < A) :
    LinearIndependent K (fun o : Option ι ↦ o.elim (1 : v₀.Completion) θ) := by
  let u : ℕ → ℝ := fun n ↦ (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / (n : ℝ)
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦
    div_nonneg (finsum_nonneg fun v ↦ hF_nonneg v.1 n) (Nat.cast_nonneg n)
  have hlim_nonneg : 0 ≤ limsup u atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall hu_nonneg).frequently hF_bdd
  let B : ℝ := (limsup u atTop + A) / 2
  have hB_lt : B < A := by dsimp [B]; linarith
  have hlim_lt_B : limsup u atTop < B := by dsimp [B]; linarith [hlim_nonneg]
  have hF_ev : ∀ᶠ n in atTop, u n ≤ B :=
    (eventually_lt_of_limsup_lt hlim_lt_B hF_bdd).mono fun n hn ↦ hn.le
  exact linearIndependent_of_matrix_approx v₀ θ M F A hM_det hF_nonneg hF_supp hM_bd hR_bd
    ⟨B, hB_lt, hF_ev⟩

/-- **Siegel's linear independence criterion over number fields** (`Filter.Tendsto` form):
specializes `linearIndependent_of_matrix_approx` when the non-`v₀` height sum converges to a limit
`L < A`. -/
theorem linearIndependent_of_matrix_approx_tendsto (v₀ : Place K)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (θ : ι → v₀.Completion) (M : ℕ → Matrix (Option ι) (Option ι) K)
    (F : Place K → ℕ → ℝ) (A L : ℝ) (hLA : L < A)
    (hM_det : ∀ᶠ n in atTop, (M n).det ≠ 0)
    (hF_nonneg : ∀ v n, 0 ≤ F v n)
    (hF_supp : ∀ n, HasFiniteSupport (fun v ↦ F v n))
    (hM_bd : ∀ᶠ n in atTop, ∀ v : Place K, ∀ i ℓ : Option ι,
      normAbs v (M n i ℓ) ≤ Real.exp (F v n))
    (hR_bd : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (j : ι) (ℓ : Option ι),
        Place.normAbsCompletion v₀ (algebraMap K v₀.Completion (M n none ℓ) * θ j -
          algebraMap K v₀.Completion (M n (some j) ℓ)) ≤ Real.exp ((-A + η n) * (n : ℝ)))
    (hF_tendsto : Tendsto (fun n ↦ (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / (n : ℝ))
      atTop (𝓝 L)) :
    LinearIndependent K (fun o : Option ι ↦ o.elim (1 : v₀.Completion) θ) := by
  let B : ℝ := (L + A) / 2
  have hB_lt : B < A := by dsimp [B]; linarith
  have hF_ev : ∀ᶠ n in atTop, (∑ᶠ v : {v : Place K // v ≠ v₀}, F v.1 n) / (n : ℝ) ≤ B :=
    (hF_tendsto.eventually (gt_mem_nhds (by dsimp [B]; linarith))).mono fun _ h ↦ h.le
  exact linearIndependent_of_matrix_approx v₀ θ M F A hM_det hF_nonneg hF_supp hM_bd hR_bd
    ⟨B, hB_lt, hF_ev⟩

end SiegelCriterion

section Witness

private def pellPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((pellPair n).1 + 2 * (pellPair n).2, (pellPair n).1 + (pellPair n).2)

private lemma pellPair_nonneg (n : ℕ) : 0 ≤ (pellPair n).1 ∧ 0 ≤ (pellPair n).2 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [pellPair]
    constructor <;> linarith

private lemma pellPair_le_three_pow (n : ℕ) :
    (pellPair n).1 ≤ 3 ^ n ∧ (pellPair n).2 ≤ 3 ^ n := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : (0 : ℤ) ≤ 3 ^ n := by positivity
    simp only [pellPair, pow_succ]
    constructor <;> linarith

private lemma pellPair_norm_eq (n : ℕ) :
    (pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair, pow_succ]
    linarith [show ((pellPair n).1 + 2 * (pellPair n).2) ^ 2 -
        2 * ((pellPair n).1 + (pellPair n).2) ^ 2 =
      -((pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2) by ring]

private lemma pellPair_det_eq (n : ℕ) :
    (pellPair n).2 * (pellPair (n + 1)).1 - (pellPair n).1 * (pellPair (n + 1)).2 =
      -((-1 : ℤ) ^ n) := by
  simp only [pellPair]
  rw [← pellPair_norm_eq n]
  ring

private lemma pellPair_real_diff (n : ℕ) :
    ((pellPair n).2 : ℝ) * Real.sqrt 2 - ((pellPair n).1 : ℝ) = -((1 - Real.sqrt 2) ^ n) := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (((pellPair n).1 : ℝ) + ((pellPair n).2 : ℝ)) * Real.sqrt 2 -
          (((pellPair n).1 : ℝ) + 2 * ((pellPair n).2 : ℝ))
        = (1 - Real.sqrt 2) * (((pellPair n).2 : ℝ) * Real.sqrt 2 - ((pellPair n).1 : ℝ)) := by
          linear_combination ((pellPair n).2 : ℝ) * hsq
      _ = (1 - Real.sqrt 2) * -((1 - Real.sqrt 2) ^ n) := by rw [ih]
      _ = -((1 - Real.sqrt 2) ^ n * (1 - Real.sqrt 2)) := by ring

private lemma abs_one_sub_sqrt_two_le_half : |1 - Real.sqrt 2| ≤ (1 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

private lemma rat_normAbs_intCast_le (w : HeightOneSpectrum (𝓞 ℚ)) (k : ℤ) :
    normAbs (Sum.inl w) (k : ℚ) ≤ 1 := by
  rw [normAbs_inl, Module.finrank_self, Nat.cast_one, div_one, Real.rpow_one]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one ℚ w k

private lemma rat_normAbs_inr_eq (w : InfinitePlace ℚ) (x : ℚ) :
    normAbs (Sum.inr w) x = |(x : ℝ)| := by
  have hreal : w.IsReal := by
    rw [Subsingleton.elim w Rat.infinitePlace]
    exact Rat.isReal_infinitePlace
  rw [normAbs_inr, hreal.mult_eq_one, Module.finrank_self, Nat.cast_one, div_one,
    Real.rpow_one, Rat.infinitePlace_apply, Rat.cast_abs]

private lemma rat_completion_equiv_ratCast
    (e : Rat.infinitePlace.Completion ≃+* ℝ) (q : ℚ) :
    e (algebraMap ℚ Rat.infinitePlace.Completion q) = (q : ℝ) := by
  have h := map_ratCast (e.toRingHom.comp (algebraMap ℚ Rat.infinitePlace.Completion)) q
  simpa only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Function.comp_apply, Rat.cast_id] using h

private lemma rat_normAbsCompletion_eq_abs
    (x : Rat.infinitePlace.Completion) :
    Place.normAbsCompletion (Sum.inr Rat.infinitePlace) x =
      |InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace x| := by
  rw [Place.normAbsCompletion_inr, Rat.isReal_infinitePlace.mult_eq_one, Module.finrank_self,
    Nat.cast_one, div_one, Real.rpow_one]
  let he := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal
    Rat.isReal_infinitePlace)
  calc ‖x‖
      = dist x 0 := (dist_zero_right x).symm
    _ = dist (he x) (he 0) := (he.dist_eq x 0).symm
    _ = |InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace x| := by
        rw [h0, dist_zero_right, Real.norm_eq_abs]; rfl

private def pellMatrix (n : ℕ) : Matrix (Option (Fin 1)) (Option (Fin 1)) ℚ :=
  Matrix.of fun i ℓ ↦
    match i, ℓ with
    | none, none => ((pellPair n).2 : ℚ)
    | none, some _ => ((pellPair (n + 1)).2 : ℚ)
    | some _, none => ((pellPair n).1 : ℚ)
    | some _, some _ => ((pellPair (n + 1)).1 : ℚ)

private lemma pellMatrix_det_ne_zero (n : ℕ) : (pellMatrix n).det ≠ 0 := by
  let e : Fin 2 ≃ Option (Fin 1) :=
    { toFun := fun i ↦ if i = 0 then none else some 0
      invFun := fun o ↦ match o with | none => 0 | some _ => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun o ↦ by
        rcases o with _ | j
        · rfl
        · simp only [Fin.eq_zero j]; rfl }
  have hdet : (pellMatrix n).det =
      ((pellMatrix n).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
  rw [hdet, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, pellMatrix, Matrix.of_apply, e]
  norm_num [Fin.isValue]
  have h := congrArg ((↑) : ℤ → ℚ) (pellPair_det_eq n)
  push_cast at h
  rw [mul_comm ((pellPair (n + 1)).2 : ℚ) ((pellPair n).1 : ℚ), h]
  exact neg_ne_zero.mpr (pow_ne_zero n (by norm_num))

private noncomputable def pellHeight (v : Place ℚ) (n : ℕ) : ℝ := by
  classical
  exact if v = Sum.inr Rat.infinitePlace then ((n + 1 : ℕ) : ℝ) * Real.log 3 else 0

private lemma pellHeight_nonneg (v : Place ℚ) (n : ℕ) : 0 ≤ pellHeight v n := by
  classical
  unfold pellHeight
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  · exact le_rfl

private lemma pellHeight_hasFiniteSupport (n : ℕ) :
    HasFiniteSupport (fun v : Place ℚ ↦ pellHeight v n) := by
  classical
  refine (Set.finite_singleton (Sum.inr Rat.infinitePlace : Place ℚ)).subset fun v hv ↦ ?_
  by_contra hne
  apply hv
  unfold pellHeight
  exact ite_eq_right fun h ↦ absurd h hne

private lemma pellHeight_other_sum_le :
    ∃ B < Real.log 2, ∀ᶠ n in atTop,
      (∑ᶠ v : {v : Place ℚ // v ≠ Sum.inr Rat.infinitePlace}, pellHeight v.1 n) / (n : ℝ) ≤ B := by
  classical
  refine ⟨0, Real.log_pos (by norm_num), Eventually.of_forall fun n ↦ ?_⟩
  have hzero : ∀ v : {v : Place ℚ // v ≠ Sum.inr Rat.infinitePlace}, pellHeight v.1 n = 0 :=
    fun v ↦ by
      unfold pellHeight
      exact ite_eq_right fun h ↦ absurd h v.2
  simp [hzero]

private lemma pellMatrix_entry_bd (n : ℕ) (v : Place ℚ) (i ℓ : Option (Fin 1)) :
    normAbs v (pellMatrix n i ℓ) ≤ Real.exp (pellHeight v n) := by
  classical
  unfold pellHeight
  cases v with
  | inl w =>
    have hnot : (Sum.inl w : Place ℚ) ≠ Sum.inr Rat.infinitePlace := by simp
    have hentry : ∃ k : ℤ, pellMatrix n i ℓ = (k : ℚ) := by
      rcases i with _ | i <;> rcases ℓ with _ | ℓ
      · exact ⟨(pellPair n).2, rfl⟩
      · exact ⟨(pellPair (n + 1)).2, rfl⟩
      · exact ⟨(pellPair n).1, rfl⟩
      · exact ⟨(pellPair (n + 1)).1, rfl⟩
    obtain ⟨k, hk⟩ := hentry
    rw [hk]
    simp only [hnot, ↓reduceIte, Real.exp_zero]
    exact rat_normAbs_intCast_le w k
  | inr w =>
    have hw : w = Rat.infinitePlace := Subsingleton.elim w Rat.infinitePlace
    subst hw
    simp only [↓reduceIte, rat_normAbs_inr_eq, Real.exp_nat_mul]
    rw [Real.exp_log (by norm_num)]
    have hpow_le : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    rcases i with _ | i <;> rcases ℓ with _ | ℓ <;> simp only [pellMatrix, Matrix.of_apply]
    · rw [Rat.cast_intCast, abs_of_nonneg (by exact_mod_cast (pellPair_nonneg n).2)]
      exact (by exact_mod_cast (pellPair_le_three_pow n).2 :
        ((pellPair n).2 : ℝ) ≤ (3 : ℝ) ^ n).trans hpow_le
    · rw [Rat.cast_intCast, abs_of_nonneg (by exact_mod_cast (pellPair_nonneg (n + 1)).2)]
      exact_mod_cast (pellPair_le_three_pow (n + 1)).2
    · rw [Rat.cast_intCast, abs_of_nonneg (by exact_mod_cast (pellPair_nonneg n).1)]
      exact (by exact_mod_cast (pellPair_le_three_pow n).1 :
        ((pellPair n).1 : ℝ) ≤ (3 : ℝ) ^ n).trans hpow_le
    · rw [Rat.cast_intCast, abs_of_nonneg (by exact_mod_cast (pellPair_nonneg (n + 1)).1)]
      exact_mod_cast (pellPair_le_three_pow (n + 1)).1

private lemma pellMatrix_rem_bd (n : ℕ) (j : Fin 1) (ℓ : Option (Fin 1)) :
    Place.normAbsCompletion (Sum.inr Rat.infinitePlace)
        (algebraMap ℚ (Place.Completion (Sum.inr Rat.infinitePlace)) (pellMatrix n none ℓ) *
            ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm
              (Real.sqrt 2)) -
          algebraMap ℚ (Place.Completion (Sum.inr Rat.infinitePlace))
            (pellMatrix n (some j) ℓ)) ≤
      Real.exp ((-Real.log 2 + 0) * (n : ℝ)) := by
  rw [add_zero, neg_mul, Real.exp_neg, mul_comm (Real.log 2) (n : ℝ), Real.exp_nat_mul,
    Real.exp_log (by norm_num), ← inv_pow, rat_normAbsCompletion_eq_abs]
  simp only [map_sub, map_mul, rat_completion_equiv_ratCast, RingEquiv.apply_symm_apply]
  have hhalf : |1 - Real.sqrt 2| ^ n ≤ (2⁻¹ : ℝ) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) (by simpa [one_div] using abs_one_sub_sqrt_two_le_half) n
  have hhalf_succ : |1 - Real.sqrt 2| ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n :=
    (pow_le_pow_of_le_one (abs_nonneg _)
      (abs_one_sub_sqrt_two_le_half.trans (by norm_num)) (Nat.le_succ n)).trans hhalf
  rcases ℓ with _ | ℓ
  · simp only [pellMatrix, Matrix.of_apply, Rat.cast_intCast]
    rw [pellPair_real_diff n, abs_neg, abs_pow]
    exact hhalf
  · simp only [pellMatrix, Matrix.of_apply, Rat.cast_intCast]
    rw [pellPair_real_diff (n + 1), abs_neg, abs_pow]
    exact hhalf_succ

/-- Existential non-vacuity witness verifying joint consistency of all hypotheses of
`linearIndependent_of_matrix_approx` on `K = ℚ` with `0 < A` and `LinearIndependent` conclusion. -/
theorem siegelCriterion_rat_joint_witness :
    ∃ (v₀ : Place ℚ) (θ : Fin 1 → v₀.Completion)
      (M : ℕ → Matrix (Option (Fin 1)) (Option (Fin 1)) ℚ)
      (F : Place ℚ → ℕ → ℝ) (A : ℝ),
      0 < A ∧
      (∀ᶠ n in atTop, (M n).det ≠ 0) ∧
      (∀ v n, 0 ≤ F v n) ∧
      (∀ n, HasFiniteSupport (fun v ↦ F v n)) ∧
      (∀ᶠ n in atTop, ∀ v : Place ℚ, ∀ i ℓ : Option (Fin 1),
        normAbs v (M n i ℓ) ≤ Real.exp (F v n)) ∧
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (j : Fin 1) (ℓ : Option (Fin 1)),
          Place.normAbsCompletion v₀ (algebraMap ℚ v₀.Completion (M n none ℓ) * θ j -
            algebraMap ℚ v₀.Completion (M n (some j) ℓ)) ≤ Real.exp ((-A + η n) * (n : ℝ))) ∧
      (∃ B < A, ∀ᶠ n in atTop,
        (∑ᶠ v : {v : Place ℚ // v ≠ v₀}, F v.1 n) / (n : ℝ) ≤ B) ∧
      LinearIndependent ℚ (fun o : Option (Fin 1) ↦ o.elim (1 : v₀.Completion) θ) := by
  let v₀ : Place ℚ := Sum.inr Rat.infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  let θ : Fin 1 → v₀.Completion := fun _ ↦ e.symm (Real.sqrt 2)
  have hM_det : ∀ᶠ n in atTop, (pellMatrix n).det ≠ 0 :=
    Eventually.of_forall pellMatrix_det_ne_zero
  have hM_bd : ∀ᶠ n in atTop, ∀ v : Place ℚ, ∀ i ℓ : Option (Fin 1),
      normAbs v (pellMatrix n i ℓ) ≤ Real.exp (pellHeight v n) :=
    Eventually.of_forall pellMatrix_entry_bd
  have hR_bd : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (j : Fin 1) (ℓ : Option (Fin 1)),
        Place.normAbsCompletion v₀ (algebraMap ℚ v₀.Completion (pellMatrix n none ℓ) * θ j -
          algebraMap ℚ v₀.Completion (pellMatrix n (some j) ℓ)) ≤
          Real.exp ((-Real.log 2 + η n) * (n : ℝ)) :=
    ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall pellMatrix_rem_bd⟩
  exact ⟨v₀, θ, pellMatrix, pellHeight, Real.log 2, Real.log_pos (by norm_num),
    hM_det, pellHeight_nonneg, pellHeight_hasFiniteSupport, hM_bd, hR_bd, pellHeight_other_sum_le,
    linearIndependent_of_matrix_approx v₀ θ pellMatrix pellHeight (Real.log 2)
      hM_det pellHeight_nonneg pellHeight_hasFiniteSupport hM_bd hR_bd pellHeight_other_sum_le⟩

/-- Concrete nontriviality witness for `linearIndependent_of_matrix_approx` on `K = ℚ`:
at the unique infinite place `Rat.infinitePlace` with Pell convergents for `√2`,
the family `(1, √2)` inside `Rat.infinitePlace.Completion` is `ℚ`-linearly independent. -/
theorem linearIndependent_rat_one_sqrt_two_via_siegel :
    let v₀ : Place ℚ := Sum.inr Rat.infinitePlace
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    let θ : Fin 1 → v₀.Completion := fun _ ↦ e.symm (Real.sqrt 2)
    LinearIndependent ℚ (fun o : Option (Fin 1) ↦ o.elim (1 : v₀.Completion) θ) := by
  intro v₀ e θ
  exact linearIndependent_of_matrix_approx v₀ θ pellMatrix pellHeight (Real.log 2)
    (Eventually.of_forall pellMatrix_det_ne_zero) pellHeight_nonneg pellHeight_hasFiniteSupport
    (Eventually.of_forall pellMatrix_entry_bd)
    ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall pellMatrix_rem_bd⟩
    pellHeight_other_sum_le

end Witness

end NumberField
