/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unit-Cube Decomposition, Exponential Coordinates, and Sharpness for Simplex Beta Integrals

This module proves the unit-cube decomposition of the multivariate simplex Beta integral over
$(0, 1)^n$ and $[0, 1]^n$, derives its exponential-coordinate corollary over $(0, \infty)^n$,
and records concrete evaluations together with endpoint sharpness counterexamples showing
non-integrability in every positive dimension when $a_0 = 0$ or $a_n = 0$.

## Main declarations

* `Complex.simplexBetaCubeIntegrand`, `Complex.simplexBetaCubeIntegrand_def`,
  `Complex.simplexBetaCubeIntegrand_last`, `Complex.integrableOn_Ioo_simplexBetaCubeIntegrand`,
  `Complex.integrableOn_Icc_simplexBetaCubeIntegrand`,
  `Complex.simplexBetaIntegral_eq_sum_unitCube`,
  `Complex.simplexBetaIntegral_eq_sum_unitCube_Icc`: unit-cube decomposition identity on
  $(0, 1)^n$ and $[0, 1]^n$.
* `Complex.integrableOn_Ioi_exp_simplexBeta`, `Complex.sum_integral_Ioi_exp_simplexBeta`:
  exponential-coordinate integrability and Gamma-quotient sum identity on $(0, \infty)^n$.
* `Complex.simplexBetaIntegral_one_one`, `Complex.simplexBetaIntegral_two_one_one`,
  `Complex.not_integrableOn_simplexBetaIntegrand_zero`,
  `Complex.not_integrableOn_simplexBetaIntegrand_last_zero`: concrete evaluations and endpoint
  sharpness counterexamples.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise

namespace Complex

/-! ### Coordinate-splitting helpers -/

/-- Product of `z ^ (f i)` over a finite set when `z ≠ 0`. -/
private lemma prod_cpow_of_ne_zero {ι : Type*} {z : ℂ} (hz : z ≠ 0) (s : Finset ι) (f : ι → ℂ) :
    ∏ i ∈ s, z ^ (f i) = z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, cpow_add _ _ hz]


/-- Scaling a set and argument in `Fin n → ℝ` preserves `IntegrableOn`. -/
private lemma integrableOn_comp_smul_iff {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (f : (Fin n → ℝ) → E) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) {R : ℝ} (hR : R ≠ 0) :
    IntegrableOn (fun x ↦ f (R • x)) s ↔ IntegrableOn f (R • s) := by
  have himg : MeasurableSet (R • s) :=
    (Homeomorph.smul (Units.mk0 R hR)).measurableEmbedding.measurableSet_image.mpr hs
  rw [← integrable_indicator_iff hs, ← integrable_indicator_iff himg,
    ← integrable_comp_smul_iff volume ((R • s).indicator f) hR]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx, smul_mem_smul_set_iff₀ hR]


/-- Splitting `A^(n + 1)` at `Fin.last n` via `piFinSuccAbove` yields `A ×ˢ A^n`. -/
private lemma preimage_piFinSuccAbove_last_pi {n : ℕ} (A : Set ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)) ⁻¹'
        (A ×ˢ Set.pi Set.univ fun _ : Fin n ↦ A) =
      Set.pi Set.univ fun _ : Fin (n + 1) ↦ A := by
  ext t
  simp only [mem_preimage, mem_prod, mem_univ_pi, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.succAbove_last, Fin.forall_fin_succ']
  exact ⟨fun ⟨hl, hi⟩ ↦ ⟨hi, hl⟩, fun ⟨hi, hl⟩ ↦ ⟨hl, hi⟩⟩


/-- Transfer `IntegrableOn` on `U = e ⁻¹' (s ×ˢ t)` to product integrability via
`piFinSuccAbove`. -/
private lemma integrable_prod_piFinSuccAbove {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (k : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → E} {s : Set ℝ} {t : Set (Fin n → ℝ)}
    {U : Set (Fin (n + 1) → ℝ)}
    (hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k) ⁻¹' (s ×ˢ t) = U)
    (hf : IntegrableOn f U) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm p))
      ((volume.restrict s).prod (volume.restrict t)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  rw [show f = (fun p ↦ f (e.symm p)) ∘ e from funext fun x ↦ by simp,
    ← hpre, he.integrableOn_comp_preimage e.measurableEmbedding] at hf
  change Integrable _ (volume.restrict (s ×ˢ t)) at hf
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf


/-- Fubini decomposition over `U = e ⁻¹' (s ×ˢ t)` via `piFinSuccAbove`. -/
private lemma setIntegral_piFinSuccAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (k : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → E} {s : Set ℝ} {t : Set (Fin n → ℝ)}
    {U : Set (Fin (n + 1) → ℝ)} (hU : MeasurableSet U)
    (hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k) ⁻¹' (s ×ˢ t) = U)
    (hf : IntegrableOn f U) :
    ∫ x in U, f x = ∫ y in s, ∫ u in t,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm (y, u)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  rw [setIntegral_congr_fun hU (fun x _ ↦ congrArg f (e.symm_apply_apply x).symm), ← hpre,
    he.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ f (e.symm p)) (s ×ˢ t),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ (integrable_prod_piFinSuccAbove k hpre hf)


/-! ### Unit-cube decomposition of the simplex Beta integral -/

/-- The $q$-th unit-cube simplex Beta integrand on $(0, 1)^n$, obtained by omitting parameter
$a_q$ from the numerator while retaining the full parameter sum $\sum_j a_j$ in the denominator. -/
noncomputable def simplexBetaCubeIntegrand {n : ℕ} (a : Fin (n + 1) → ℂ) (q : Fin (n + 1))
    (t : Fin n → ℝ) : ℂ :=
  (∏ i : Fin n, (t i : ℂ) ^ (a (q.succAbove i) - 1)) /
    (1 + ∑ i : Fin n, (t i : ℂ)) ^ (∑ j : Fin (n + 1), a j)

/-- Definitional unfolding of `Complex.simplexBetaCubeIntegrand`. -/
theorem simplexBetaCubeIntegrand_def {n : ℕ} (a : Fin (n + 1) → ℂ) (q : Fin (n + 1))
    (t : Fin n → ℝ) :
    simplexBetaCubeIntegrand a q t =
      (∏ i : Fin n, (t i : ℂ) ^ (a (q.succAbove i) - 1)) /
        (1 + ∑ i : Fin n, (t i : ℂ)) ^ (∑ j : Fin (n + 1), a j) := rfl

/-- At `q = Fin.last n`, `Complex.simplexBetaCubeIntegrand` coincides with
`Complex.simplexBetaIntegrand`. -/
@[simp, grind =]
theorem simplexBetaCubeIntegrand_last {n : ℕ} (a : Fin (n + 1) → ℂ) (t : Fin n → ℝ) :
    simplexBetaCubeIntegrand a (Fin.last n) t = simplexBetaIntegrand a t := by
  simp [simplexBetaCubeIntegrand, simplexBetaIntegrand_def]

/-- `simplexBetaCubeIntegrand a q` equals `simplexBetaIntegrand` at the reordered parameters
putting `a q` in the last slot. -/
private lemma simplexBetaCubeIntegrand_eq_simplexBetaIntegrand {n : ℕ} (a : Fin (n + 1) → ℂ)
    (q : Fin (n + 1)) :
    simplexBetaCubeIntegrand a q =
      simplexBetaIntegrand (Fin.snoc (fun i : Fin n ↦ a (q.succAbove i)) (a q)) := by
  ext t
  simp only [simplexBetaCubeIntegrand, simplexBetaIntegrand_def, Fin.snoc_castSucc]
  congr 2
  symm
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_comm]
  simp only [Fin.snoc_castSucc]
  rw [← Fin.sum_univ_succAbove a q]

/-- Each unit-cube simplex Beta integrand is integrable on $(0, 1)^n$ whenever every parameter
has positive real part. -/
theorem integrableOn_Ioo_simplexBetaCubeIntegrand {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) (q : Fin (n + 1)) :
    IntegrableOn (simplexBetaCubeIntegrand a q)
      (Set.pi Set.univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
  rw [simplexBetaCubeIntegrand_eq_simplexBetaIntegrand]
  have hb : ∀ j : Fin (n + 1),
      0 < (Fin.snoc (α := fun _ ↦ ℂ) (fun i : Fin n ↦ a (q.succAbove i)) (a q) j).re := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa using ha q
    · simpa using ha (q.succAbove i)
  exact (integrableOn_simplexBetaIntegrand hb).mono_set (Set.pi_mono fun _ _ ↦ Ioo_subset_Ioi_self)

/-- A coordinate hyperplane `{t | t i = c}` in `Fin n → ℝ` has Lebesgue measure zero. -/
private lemma volume_coord_eq_const {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {t : Fin n → ℝ | t i = c} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      rw [show {t : Fin (m + 1) → ℝ | t i = c} = e ⁻¹' ({c} ×ˢ Set.univ) by ext t; simp [e],
        he.measure_preimage
          ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- A diagonal hyperplane `{t | t i = t j}` (`i ≠ j`) in `Fin n → ℝ` has Lebesgue measure zero. -/
private lemma volume_coord_eq_coord {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {t : Fin n → ℝ | t i = t j} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      let A : Set (ℝ × (Fin m → ℝ)) := {p | p.1 = p.2 k}
      have hA_meas : MeasurableSet A :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
      rw [show {t : Fin (m + 1) → ℝ | t i = t j} = e ⁻¹' A by
          ext t; simp [e, A, ← hk, Fin.removeNth_apply],
        he.measure_preimage hA_meas.nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_apply_symm hA_meas]
      simp [show ∀ w : Fin m → ℝ, volume (preimage (Prod.mk · w) A) = 0 from fun w ↦ by
        change volume {x : ℝ | x = w k} = 0; exact Real.volume_singleton]

/-- The open unit cube $(0, 1)^n$ and closed unit cube $[0, 1]^n$ agree almost everywhere under
Lebesgue measure. -/
private lemma univ_pi_Ioo_ae_eq_Icc (n : ℕ) :
    (Set.pi Set.univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Set.pi Set.univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
  rw [ae_eq_set]
  refine ⟨by rw [sdiff_eq_empty.mpr (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self), measure_empty],
    ?_⟩
  have hdiff : (Set.pi Set.univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) \
        (Set.pi Set.univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) ⊆
      ⋃ i : Fin n, ({t : Fin n → ℝ | t i = 0} ∪ {t : Fin n → ℝ | t i = 1}) := by
    intro t ⟨hIcc, hnotIoo⟩
    simp only [mem_univ_pi, mem_Ioo, not_forall, not_and_or, not_lt] at hnotIoo
    obtain ⟨i, hi | hi⟩ := hnotIoo
    · exact mem_iUnion.mpr ⟨i, Or.inl (le_antisymm hi (hIcc i (mem_univ i)).1)⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr (le_antisymm (hIcc i (mem_univ i)).2 hi)⟩
  exact measure_mono_null hdiff (measure_iUnion_null fun i ↦
    measure_union_null (volume_coord_eq_const i 0) (volume_coord_eq_const i 1))

/-- Each unit-cube simplex Beta integrand is integrable on $[0, 1]^n$ whenever every parameter
has positive real part. -/
theorem integrableOn_Icc_simplexBetaCubeIntegrand {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) (q : Fin (n + 1)) :
    IntegrableOn (simplexBetaCubeIntegrand a q)
      (Set.pi Set.univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
  (integrableOn_Ioo_simplexBetaCubeIntegrand ha q).congr_set_ae (univ_pi_Ioo_ae_eq_Icc n).symm

/-- Index compatibility `(k.castSucc).succAbove i.castSucc = (k.succAbove i).castSucc`. -/
private lemma castSucc_succAbove_castSucc {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    (k.castSucc).succAbove i.castSucc = (k.succAbove i).castSucc := by
  by_cases hik : i.castSucc < k
  · have h1 : i.castSucc.castSucc < k.castSucc := hik
    rw [Fin.succAbove_of_castSucc_lt _ _ hik, Fin.succAbove_of_castSucc_lt _ _ h1]
  · have h1 : k.castSucc ≤ i.castSucc.castSucc := not_lt.mp hik
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hik), Fin.succAbove_of_le_castSucc _ _ h1]
    rfl

/-- Index compatibility `(k.castSucc).succAbove (Fin.last m) = Fin.last (m + 1)`. -/
private lemma castSucc_succAbove_last {m : ℕ} (k : Fin (m + 1)) :
    (k.castSucc).succAbove (Fin.last m) = Fin.last (m + 1) := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_last k)]; rfl

/-- Algebraic Jacobian identity relating `simplexBetaCubeIntegrand a k.castSucc` on $(0, 1)^{m+1}$
to `simplexBetaIntegrand a` on $B_k \subseteq (0, \infty)^{m+1}$ under $t_i = v_i / z$,
$t_m = 1 / z$. -/
private lemma inv_pow_mul_simplexBetaCubeIntegrand {m : ℕ} (a : Fin (m + 2) → ℂ)
    (k : Fin (m + 1)) {z : ℝ} (hz : 0 < z) {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) :
    ((z⁻¹ : ℂ) ^ (m + 2)) *
        simplexBetaCubeIntegrand a k.castSucc
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
            (z⁻¹, z⁻¹ • v)) =
      simplexBetaIntegrand a
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).symm (z, v)) := by
  let t : Fin (m + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last m) z⁻¹ (z⁻¹ • v)
  let x : Fin (m + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) k z v
  change ((z⁻¹ : ℂ) ^ (m + 2)) * simplexBetaCubeIntegrand a k.castSucc t =
    simplexBetaIntegrand a x
  have hz_c : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have hzinv_pos : 0 < z⁻¹ := inv_pos.mpr hz
  have hzinv_c : (z⁻¹ : ℂ) ≠ 0 := inv_ne_zero hz_c
  have h1x : 0 ≤ 1 + ∑ j : Fin (m + 1), x j := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
    Fin.succAboveCases k (by simp [x, hz.le]) (fun i ↦ by simp [x, (hv i).le]) j)
  have hden : 1 + ∑ i : Fin (m + 1), (t i : ℂ) =
      (z⁻¹ : ℂ) * (1 + ∑ j : Fin (m + 1), (x j : ℂ)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ (x j : ℂ)) k]
    simp only [t, x, Fin.insertNth_apply_same, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove,
      Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_inv, ← Finset.mul_sum]
    field_simp [hz_c]; ring
  have hden_pow : (1 + ∑ i : Fin (m + 1), (t i : ℂ)) ^ (∑ j : Fin (m + 2), a j) =
      (z⁻¹ : ℂ) ^ (∑ j : Fin (m + 2), a j) *
        (1 + ∑ j : Fin (m + 1), (x j : ℂ)) ^ (∑ j : Fin (m + 2), a j) := by
    rw [hden, ← ofReal_inv,
      show (1 + ∑ j : Fin (m + 1), (x j : ℂ)) = ((1 + ∑ j : Fin (m + 1), x j : ℝ) : ℂ) by
        push_cast; rfl,
      mul_cpow_ofReal_nonneg hzinv_pos.le h1x, ofReal_inv]
  have hnum_t : (∏ i : Fin (m + 1), (t i : ℂ) ^ (a (k.castSucc.succAbove i) - 1)) =
      (z⁻¹ : ℂ) ^ ((∑ i : Fin m, (a (k.succAbove i).castSucc - 1)) +
          (a (Fin.last (m + 1)) - 1)) *
        (∏ i : Fin m, (v i : ℂ) ^ (a (k.succAbove i).castSucc - 1)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [t, Fin.insertNth_apply_same, castSucc_succAbove_last, ofReal_inv]
    have hprod : (∏ i : Fin m, (t i.castSucc : ℂ) ^ (a (k.castSucc.succAbove i.castSucc) - 1)) =
        (∏ i : Fin m, (z⁻¹ : ℂ) ^ (a (k.succAbove i).castSucc - 1)) *
          (∏ i : Fin m, (v i : ℂ) ^ (a (k.succAbove i).castSucc - 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show t i.castSucc = z⁻¹ * v i by simp [t], ofReal_mul, ← ofReal_inv,
        mul_cpow_ofReal_nonneg hzinv_pos.le (hv i).le, castSucc_succAbove_castSucc, ofReal_inv]
    rw [hprod, prod_cpow_of_ne_zero hzinv_c, cpow_add _ _ hzinv_c]; ring
  have hnum_x : (∏ j : Fin (m + 1), (x j : ℂ) ^ (a j.castSucc - 1)) =
      (z : ℂ) ^ (a k.castSucc - 1) *
        (∏ i : Fin m, (v i : ℂ) ^ (a (k.succAbove i).castSucc - 1)) := by
    rw [Fin.prod_univ_succAbove (fun j : Fin (m + 1) ↦ (x j : ℂ) ^ (a j.castSucc - 1)) k]
    simp [x]
  have hpow_z : (z⁻¹ : ℂ) ^ (m + 2) *
        (z⁻¹ : ℂ) ^ ((∑ i : Fin m, (a (k.succAbove i).castSucc - 1)) +
          (a (Fin.last (m + 1)) - 1)) /
        (z⁻¹ : ℂ) ^ (∑ j : Fin (m + 2), a j) =
      (z : ℂ) ^ (a k.castSucc - 1) := by
    have hsum_exp : ((m + 2 : ℕ) : ℂ) +
        (∑ i : Fin m, (a (k.succAbove i).castSucc - 1) + (a (Fin.last (m + 1)) - 1)) -
          ∑ j : Fin (m + 2), a j = -(a k.castSucc - 1) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ a j.castSucc) k]
      simp [Finset.sum_sub_distrib]; ring
    have hzinv_arg : (z⁻¹ : ℂ).arg ≠ Real.pi := by
      rw [← ofReal_inv, arg_ofReal_of_nonneg hzinv_pos.le]; exact Real.pi_ne_zero.symm
    rw [← cpow_natCast, ← cpow_add _ _ hzinv_c, div_eq_mul_inv, ← cpow_neg,
      ← cpow_add _ _ hzinv_c, ← sub_eq_add_neg, hsum_exp, cpow_neg,
      ← inv_cpow _ _ hzinv_arg, inv_inv]
  simp only [simplexBetaCubeIntegrand, simplexBetaIntegrand_def, hnum_t, hden_pow, hnum_x]
  rw [show (z⁻¹ : ℂ) ^ (m + 2) * (((z⁻¹ : ℂ) ^ ((∑ i : Fin m, (a (k.succAbove i).castSucc - 1)) +
          (a (Fin.last (m + 1)) - 1)) *
        (∏ i : Fin m, (v i : ℂ) ^ (a (k.succAbove i).castSucc - 1))) /
        ((z⁻¹ : ℂ) ^ (∑ j : Fin (m + 2), a j) *
          (1 + ∑ j : Fin (m + 1), (x j : ℂ)) ^ (∑ j : Fin (m + 2), a j))) =
      ((z⁻¹ : ℂ) ^ (m + 2) * (z⁻¹ : ℂ) ^ ((∑ i : Fin m, (a (k.succAbove i).castSucc - 1)) +
          (a (Fin.last (m + 1)) - 1)) / (z⁻¹ : ℂ) ^ (∑ j : Fin (m + 2), a j)) *
        ((∏ i : Fin m, (v i : ℂ) ^ (a (k.succAbove i).castSucc - 1)) /
          (1 + ∑ j : Fin (m + 1), (x j : ℂ)) ^ (∑ j : Fin (m + 2), a j)) by ring, hpow_z,
    mul_div_assoc']

/-- Measurability of the open cone $\{x \mid 1 < x_k,\ \forall j \neq k,\ x_j \in (0, x_k)\}$. -/
private lemma measurableSet_cone (m : ℕ) (k : Fin (m + 1)) :
    MeasurableSet {x : Fin (m + 1) → ℝ |
      1 < x k ∧ ∀ j : Fin (m + 1), j ≠ k → x j ∈ Ioo (0 : ℝ) (x k)} := by
  rw [show {x : Fin (m + 1) → ℝ |
      1 < x k ∧ ∀ j : Fin (m + 1), j ≠ k → x j ∈ Ioo (0 : ℝ) (x k)} =
      {x | 1 < x k} ∩ ⋂ j : Fin (m + 1), ⋂ (_ : j ≠ k), ({x | 0 < x j} ∩ {x | x j < x k}) by
    ext x; simp [mem_Ioo]]
  exact (measurableSet_lt measurable_const (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
        (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply k)))

/-- Change of variables sending the `k.castSucc`-th unit-cube integral onto the cone
$B_k = \{x \mid 1 < x_k,\ \forall j \neq k,\ x_j \in (0, x_k)\}$. -/
private lemma integral_unitCube_castSucc_eq_cone {m : ℕ} {a : Fin (m + 2) → ℂ}
    (ha : ∀ j, 0 < (a j).re) (k : Fin (m + 1)) :
    ∫ t in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1),
        simplexBetaCubeIntegrand a k.castSucc t =
      ∫ x in {x : Fin (m + 1) → ℝ |
          1 < x k ∧ ∀ j : Fin (m + 1), j ≠ k → x j ∈ Ioo (0 : ℝ) (x k)},
        simplexBetaIntegrand a x := by
  let U : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (0 : ℝ) 1
  let Um : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (0 : ℝ) 1
  let Bk : Set (Fin (m + 1) → ℝ) :=
    {x | 1 < x k ∧ ∀ j : Fin (m + 1), j ≠ k → x j ∈ Ioo (0 : ℝ) (x k)}
  let eL := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  let eK := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have heK := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hL : ∫ t in U, simplexBetaCubeIntegrand a k.castSucc t =
      ∫ y in Ioo (0 : ℝ) 1,
        ∫ u in Um, simplexBetaCubeIntegrand a k.castSucc (eL.symm (y, u)) :=
    setIntegral_piFinSuccAbove (Fin.last m) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      (preimage_piFinSuccAbove_last_pi (Ioo (0 : ℝ) 1))
      (integrableOn_Ioo_simplexBetaCubeIntegrand ha k.castSucc)
  have hsmul : ∀ (y : ℝ), y ∈ Ioo (0 : ℝ) 1 →
      y • (Set.pi Set.univ fun _ : Fin m ↦ Ioo (0 : ℝ) y⁻¹) = Um := fun y hy ↦ by
    ext u
    simp only [mem_smul_set_iff_inv_smul_mem₀ hy.1.ne', mem_univ_pi, mem_Ioo, Pi.smul_apply,
      smul_eq_mul, Um]
    exact forall_congr' fun _ ↦ by
      rw [mul_pos_iff_of_pos_left (inv_pos.mpr hy.1), inv_mul_lt_iff₀ hy.1,
        mul_inv_cancel₀ hy.1.ne']
  have hinner : ∀ y ∈ Ioo (0 : ℝ) 1,
      ∫ u in Um, simplexBetaCubeIntegrand a k.castSucc (eL.symm (y, u)) =
        (y ^ m : ℝ) • ∫ v in Set.pi Set.univ (fun _ : Fin m ↦ Ioo (0 : ℝ) y⁻¹),
          simplexBetaCubeIntegrand a k.castSucc (eL.symm (y, y • v)) := fun y hy ↦ by
    have hsc := Measure.setIntegral_comp_smul_of_pos volume
      (fun u : Fin m → ℝ ↦ simplexBetaCubeIntegrand a k.castSucc (eL.symm (y, u)))
      (Set.pi Set.univ fun _ : Fin m ↦ Ioo (0 : ℝ) y⁻¹) hy.1
    rw [hsmul y hy, Module.finrank_fin_fun] at hsc
    rw [hsc, smul_smul, mul_inv_cancel₀ (pow_ne_zero m hy.1.ne'), one_smul]
  have himg_inv : (fun z : ℝ ↦ z⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext y
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ ⟨inv_pos.mpr (zero_lt_one.trans hz), inv_lt_one_of_one_lt₀ hz⟩,
      fun ⟨hy0, hy1⟩ ↦ ⟨y⁻¹, (one_lt_inv₀ hy0).mpr hy1, inv_inv y⟩⟩
  have h1d : ∫ y in Ioo (0 : ℝ) 1,
        (y ^ m : ℝ) • ∫ v in Set.pi Set.univ (fun _ : Fin m ↦ Ioo (0 : ℝ) y⁻¹),
          simplexBetaCubeIntegrand a k.castSucc (eL.symm (y, y • v)) =
      ∫ z in Ioi (1 : ℝ),
        ∫ v in Set.pi Set.univ (fun _ : Fin m ↦ Ioo (0 : ℝ) z),
          simplexBetaIntegrand a (eK.symm (z, v)) := by
    rw [← himg_inv, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun z (hz : 1 < z) ↦ (hasDerivAt_inv (zero_lt_one.trans hz).ne').hasDerivWithinAt)
      inv_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 1 < z) ↦ ?_
    simp only [inv_inv, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (z ^ 2)⁻¹), smul_smul]
    rw [show (z ^ 2)⁻¹ * z⁻¹ ^ m = z⁻¹ ^ (m + 2) by rw [← inv_pow, ← pow_add]; ring_nf,
      ← integral_smul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun v hv ↦ ?_
    rw [real_smul, ofReal_pow, ofReal_inv]
    exact inv_pow_mul_simplexBetaCubeIntegrand a k (zero_lt_one.trans hz)
      fun i ↦ (hv i (mem_univ i)).1
  have hBk_meas : MeasurableSet Bk := measurableSet_cone m k
  have hBk_sub : Bk ⊆ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ)) := fun x hx j _ ↦ by
    by_cases hjk : j = k
    · subst hjk; exact zero_lt_one.trans hx.1
    · exact (hx.2 j hjk).1
  have hBk_pre : eK.symm ⁻¹' Bk =
      {p : ℝ × (Fin m → ℝ) | 1 < p.1 ∧ p.2 ∈ Set.pi Set.univ fun _ : Fin m ↦ Ioo (0 : ℝ) p.1} := by
    ext ⟨z, v⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, mem_Ioo, Bk, eK,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    refine ⟨fun ⟨hz, hlt⟩ ↦ ⟨by simpa using hz,
      fun i ↦ by simpa using hlt (k.succAbove i) (Fin.succAbove_ne k i)⟩,
      fun ⟨hz, hv⟩ ↦ ⟨by simpa using hz, fun j hjk ↦ ?_⟩⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
    simpa using hv i
  have hint_prodK : Integrable
      ((eK.symm ⁻¹' Bk).indicator (fun p : ℝ × (Fin m → ℝ) ↦ simplexBetaIntegrand a (eK.symm p)))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff (eK.symm.measurable hBk_meas),
      ← heK.integrableOn_comp_preimage eK.measurableEmbedding,
      show eK ⁻¹' (eK.symm ⁻¹' Bk) = Bk by ext x; simp]
    exact ((integrableOn_simplexBetaIntegrand ha).mono_set hBk_sub).congr_fun
      (fun x _ ↦ by simp [eK]) hBk_meas
  have hR : ∫ x in Bk, simplexBetaIntegrand a x =
      ∫ z in Ioi (1 : ℝ), ∫ v in Set.pi Set.univ (fun _ : Fin m ↦ Ioo (0 : ℝ) z),
        simplexBetaIntegrand a (eK.symm (z, v)) := by
    rw [setIntegral_congr_fun hBk_meas
        (fun x _ ↦ congrArg (simplexBetaIntegrand a) (eK.symm_apply_apply x).symm),
      show Bk = eK ⁻¹' (eK.symm ⁻¹' Bk) by ext x; simp,
      heK.setIntegral_preimage_emb eK.measurableEmbedding
        (fun p ↦ simplexBetaIntegrand a (eK.symm p)) (eK.symm ⁻¹' Bk),
      ← integral_indicator (eK.symm.measurable hBk_meas),
      Measure.volume_eq_prod, integral_prod _ hint_prodK, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : (1 : ℝ) < z
    · rw [indicator_of_mem hz, show (fun v : Fin m → ℝ ↦ (eK.symm ⁻¹' Bk).indicator
            (fun p ↦ simplexBetaIntegrand a (eK.symm p)) (z, v)) =
          (Set.pi Set.univ fun _ : Fin m ↦ Ioo (0 : ℝ) z).indicator
            (fun v ↦ simplexBetaIntegrand a (eK.symm (z, v))) by
          ext v
          by_cases hv : v ∈ Set.pi Set.univ fun _ : Fin m ↦ Ioo (0 : ℝ) z
          · rw [indicator_of_mem (hBk_pre.symm ▸ ⟨hz, hv⟩), indicator_of_mem hv]
          · rw [indicator_of_notMem (mt (fun h ↦ (hBk_pre ▸ h).2) hv), indicator_of_notMem hv],
        integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    · rw [indicator_of_notMem hz, integral_eq_zero_of_ae (.of_forall fun v ↦
        indicator_of_notMem (by rw [hBk_pre]; exact fun ⟨hz1, _⟩ ↦ hz hz1) _)]
  rw [hL, setIntegral_congr_fun measurableSet_Ioo hinner, h1d, hR]

/-- **Unit-cube decomposition of the multivariate simplex Beta integral** over $(0, 1)^n$:
for $a : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$ with $\mathrm{Re}(a_j) > 0$ for all $j$,
$$
  B(a_0, \dots, a_n)
  = \sum_{q=0}^{n} \int_{(0, 1)^n}
      \frac{\prod_{i=0}^{n-1} t_i^{a_{q.\mathrm{succAbove}\, i} - 1}}
           {\left(1 + \sum_{i=0}^{n-1} t_i\right)^{\sum_{j=0}^{n} a_j}}\,\mathrm{d}t.
$$ -/
theorem simplexBetaIntegral_eq_sum_unitCube {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) :
    simplexBetaIntegral a =
      ∑ q : Fin (n + 1),
        ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
          simplexBetaCubeIntegrand a q t := by
  cases n with
  | zero =>
      simp [simplexBetaIntegral_zero, simplexBetaCubeIntegrand, measureReal_def, volume_pi_pi]
  | succ m =>
      let S : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Ioi (0 : ℝ)
      let C : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (0 : ℝ) 1
      let B (q : Fin (m + 1)) : Set (Fin (m + 1) → ℝ) :=
        {t | 1 < t q ∧ ∀ j : Fin (m + 1), j ≠ q → t j ∈ Ioo (0 : ℝ) (t q)}
      have hB_meas : ∀ q, MeasurableSet (B q) := measurableSet_cone m
      have hB_sub_S : ∀ q, B q ⊆ S := fun q t ⟨hq, hj⟩ i _ ↦ by
        by_cases hi : i = q
        · subst hi; exact lt_trans zero_lt_one hq
        · exact (hj i hi).1
      have hC_sub_S : C ⊆ S := Set.pi_mono fun _ _ ↦ Ioo_subset_Ioi_self
      have hae : (C ∪ ⋃ q ∈ (Finset.univ : Finset (Fin (m + 1))), B q) =ᵐ[volume] S := by
        rw [ae_eq_set]
        refine ⟨by rw [sdiff_eq_empty.mpr (union_subset hC_sub_S
          (iUnion₂_subset fun q _ ↦ hB_sub_S q)), measure_empty], ?_⟩
        have hdiff : S \ (C ∪ ⋃ q ∈ (Finset.univ : Finset (Fin (m + 1))), B q) ⊆
            (⋃ i : Fin (m + 1), {t : Fin (m + 1) → ℝ | t i = 1}) ∪
              ⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ (_ : i ≠ j),
                {t : Fin (m + 1) → ℝ | t i = t j} := by
          intro t ⟨htS, htnot⟩
          by_contra hnotbad
          simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnotbad
          obtain ⟨hne1, hneq⟩ := hnotbad
          obtain ⟨q, _, hq_max⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
          rcases lt_or_gt_of_ne (hne1 q) with hlt | hgt
          · exact htnot (Or.inl fun i _ ↦
              ⟨htS i (mem_univ i), lt_of_le_of_lt (hq_max i (Finset.mem_univ i)) hlt⟩)
          · exact htnot (Or.inr (mem_iUnion₂.mpr ⟨q, Finset.mem_univ q, hgt, fun j hj ↦
              ⟨htS j (mem_univ j), lt_of_le_of_ne (hq_max j (Finset.mem_univ j)) (hneq j q hj)⟩⟩))
        exact measure_mono_null hdiff (measure_union_null
          (measure_iUnion_null fun i ↦ volume_coord_eq_const i 1)
          (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
            measure_iUnion_null fun hij ↦ volume_coord_eq_coord hij))
      have hdisj_CB : Disjoint C (⋃ q ∈ (Finset.univ : Finset (Fin (m + 1))), B q) := by
        simp only [Set.disjoint_iUnion_right]
        exact fun q _ ↦ Set.disjoint_left.mpr fun t htC htB ↦
          not_lt_of_gt (htC q (mem_univ q)).2 htB.1
      have hdisj_B : (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).Pairwise
          fun p q ↦ Disjoint (B p) (B q) := fun p _ q _ hpq ↦
        Set.disjoint_left.mpr fun t htP htQ ↦ not_lt_of_gt (htP.2 q hpq.symm).2 (htQ.2 p hpq).2
      have hint_S : IntegrableOn (simplexBetaIntegrand a) S := integrableOn_simplexBetaIntegrand ha
      rw [simplexBetaIntegral_def]
      change ∫ t in S, simplexBetaIntegrand a t = _
      rw [← setIntegral_congr_set hae,
        setIntegral_union hdisj_CB
          (MeasurableSet.biUnion (Finset.univ : Finset (Fin (m + 1))).countable_toSet
            fun q _ ↦ hB_meas q)
          (hint_S.mono_set hC_sub_S) (hint_S.mono_set (iUnion₂_subset fun q _ ↦ hB_sub_S q)),
        integral_biUnion_finset Finset.univ (fun q _ ↦ hB_meas q) hdisj_B
          (fun q _ ↦ hint_S.mono_set (hB_sub_S q)),
        add_comm]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1
      · exact Finset.sum_congr rfl fun q _ ↦ (integral_unitCube_castSucc_eq_cone ha q).symm
      · exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          fun t _ ↦ (simplexBetaCubeIntegrand_last a t).symm

/-- **Unit-cube decomposition of the multivariate simplex Beta integral** over $[0, 1]^n$:
for $a : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$ with $\mathrm{Re}(a_j) > 0$ for all $j$,
$$
  B(a_0, \dots, a_n)
  = \sum_{q=0}^{n} \int_{[0, 1]^n}
      \frac{\prod_{i=0}^{n-1} t_i^{a_{q.\mathrm{succAbove}\, i} - 1}}
           {\left(1 + \sum_{i=0}^{n-1} t_i\right)^{\sum_{j=0}^{n} a_j}}\,\mathrm{d}t.
$$ -/
theorem simplexBetaIntegral_eq_sum_unitCube_Icc {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) :
    simplexBetaIntegral a =
      ∑ q : Fin (n + 1),
        ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1),
          simplexBetaCubeIntegrand a q t := by
  rw [simplexBetaIntegral_eq_sum_unitCube ha]
  refine Finset.sum_congr rfl fun q _ ↦ setIntegral_congr_set (univ_pi_Ioo_ae_eq_Icc n)

/-! ### Exponential-coordinate form on $(0, \infty)^n$ -/

/-- Image and derivative helpers for $s \mapsto e^{-s}$ on $(0, \infty)$. -/
private lemma image_exp_neg_Ioi : (fun s : ℝ ↦ Real.exp (-s)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext t
  exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩,
    fun ⟨ht0, ht1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1),
      by dsimp only; rw [neg_neg, Real.exp_log ht0]⟩⟩

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)

private lemma expNeg_piFinSuccAbove_last {n : ℕ} (y : ℝ) (u : Fin n → ℝ) :
    (fun i ↦ Real.exp (-((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.last n)).symm (y, u) i))) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
        (Real.exp (-y), fun k ↦ Real.exp (-u k)) := by
  ext i; refine Fin.lastCases (by simp) (fun k ↦ by simp) i

private lemma prod_expNeg_piFinSuccAbove_last {n : ℕ} (y : ℝ) (u : Fin n → ℝ) :
    (∏ i : Fin (n + 1), Real.exp (-((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.last n)).symm (y, u) i))) =
      Real.exp (-y) * ∏ k : Fin n, Real.exp (-u k) := by
  rw [Fin.prod_univ_castSucc, mul_comm]; simp

/-- Lebesgue integral transformation under $s \mapsto (e^{-s_i})_i$ from $(0, \infty)^n$ onto
$(0, 1)^n$. -/
private lemma lintegral_Ioi_exp_eq_Ioo {n : ℕ} {g : (Fin n → ℝ) → ENNReal} (hg : Measurable g) :
    (∫⁻ s in Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        ENNReal.ofReal (∏ i : Fin n, Real.exp (-s i)) * g (fun i ↦ Real.exp (-s i))) =
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1), g t := by
  induction n with
  | zero =>
      simp [show (Set.pi Set.univ fun _ : Fin 0 ↦ Ioi (0 : ℝ)) =
        Set.pi Set.univ fun _ : Fin 0 ↦ Ioo (0 : ℝ) 1 by ext; simp,
        show ∀ s : Fin 0 → ℝ, (fun i ↦ Real.exp (-s i)) = s from
          fun s ↦ funext fun i ↦ Fin.elim0 i]
  | succ n ih =>
      let S (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioi (0 : ℝ)
      let C (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (0 : ℝ) 1
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      let E (m : ℕ) (s : Fin m → ℝ) : Fin m → ℝ := fun i ↦ Real.exp (-s i)
      have hmeas_E : Measurable (fun s : Fin (n + 1) → ℝ ↦ E (n + 1) s) :=
        .of_eval fun i ↦ Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg
      have hmeas_p : Measurable fun p : ℝ × (Fin n → ℝ) ↦
          ENNReal.ofReal (∏ i : Fin (n + 1), Real.exp (-(e.symm p i))) *
            g (E (n + 1) (e.symm p)) :=
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun i _ ↦
          Real.continuous_exp.measurable.comp
            ((measurable_pi_apply i).comp e.symm.measurable).neg)).mul
          (hg.comp (hmeas_E.comp e.symm.measurable))
      have hLHS : (∫⁻ s in S (n + 1), ENNReal.ofReal (∏ i, Real.exp (-s i)) * g (E (n + 1) s)) =
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) *
            ∫⁻ u in S n, ENNReal.ofReal (∏ k : Fin n, Real.exp (-u k)) *
              g (e.symm (Real.exp (-y), E n u)) := by
        rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
          (fun s _ ↦ congrArg (fun x ↦ ENNReal.ofReal (∏ i, Real.exp (-x i)) * g (E (n + 1) x))
            (e.symm_apply_apply s).symm)]
        dsimp only [S]
        rw [← preimage_piFinSuccAbove_last_pi (Ioi (0 : ℝ)),
          he.setLIntegral_comp_preimage_emb e.measurableEmbedding
            (fun p ↦ ENNReal.ofReal (∏ i, Real.exp (-(e.symm p i))) * g (E (n + 1) (e.symm p)))
            (Ioi 0 ×ˢ S n),
          Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_p.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun u _ ↦ ?_
        rw [prod_expNeg_piFinSuccAbove_last, show E (n + 1) (e.symm (y, u)) =
          e.symm (Real.exp (-y), E n u) from expNeg_piFinSuccAbove_last y u,
          ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      have hRHS : (∫⁻ t in C (n + 1), g t) =
          ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ u in C n, g (e.symm (y, u)) := by
        rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          (fun t _ ↦ congrArg g (e.symm_apply_apply t).symm)]
        dsimp only [C]
        rw [← preimage_piFinSuccAbove_last_pi (Ioo (0 : ℝ) 1),
          he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun p ↦ g (e.symm p))
            (Ioo 0 1 ×ˢ C n),
          Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod (fun p : ℝ × (Fin n → ℝ) ↦ g (e.symm p))
          (hg.comp e.symm.measurable).aemeasurable
      change (∫⁻ s in S (n + 1), ENNReal.ofReal (∏ i, Real.exp (-s i)) * g (E (n + 1) s)) =
        ∫⁻ t in C (n + 1), g t
      rw [hLHS, hRHS, ← image_exp_neg_Ioi,
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
          (fun y _ ↦ (hasDerivAt_exp_neg y).hasDerivWithinAt)
          (Real.exp_injective.comp neg_injective).injOn]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [abs_neg, abs_of_pos (Real.exp_pos (-y))]
      exact congrArg _
        (ih (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))))

/-- Integrability transfer under $s \mapsto (e^{-s_i})_i$ from $(0, 1)^n$ to $(0, \infty)^n$. -/
private lemma integrableOn_Ioi_exp_of_Ioo {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf_meas : Measurable f)
    (hf : IntegrableOn f (Set.pi Set.univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1)) :
    IntegrableOn
      (fun s : Fin n → ℝ ↦ (∏ i : Fin n, Real.exp (-s i)) • f (fun i ↦ Real.exp (-s i)))
      (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun s : Fin n → ℝ ↦
      (∏ i : Fin n, Real.exp (-s i)) • f (fun i ↦ Real.exp (-s i)) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg).smul
      (hf_meas.comp (.of_eval fun i ↦
        Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ s in Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        ‖(∏ i : Fin n, Real.exp (-s i)) • f (fun i ↦ Real.exp (-s i))‖ₑ) =
      ∫⁻ s in Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        ENNReal.ofReal (∏ i : Fin n, Real.exp (-s i)) * ‖f (fun i ↦ Real.exp (-s i))‖ₑ :=
    setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun s _ ↦ by
      rw [eNorm_smul, Real.eNorm_eq_ofReal (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
  rw [heq, lintegral_Ioi_exp_eq_Ioo hf_meas.eNorm]
  exact hf.2

/-- Bochner integral transformation under $s \mapsto (e^{-s_i})_i$ from $(0, \infty)^n$ onto
$(0, 1)^n$. -/
private lemma integral_Ioi_exp_eq_Ioo {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf_meas : Measurable f)
    (hf : IntegrableOn f (Set.pi Set.univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1)) :
    (∫ s in Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        (∏ i : Fin n, Real.exp (-s i)) • f (fun i ↦ Real.exp (-s i))) =
      ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1), f t := by
  induction n with
  | zero =>
      simp [show (Set.pi Set.univ fun _ : Fin 0 ↦ Ioi (0 : ℝ)) =
        Set.pi Set.univ fun _ : Fin 0 ↦ Ioo (0 : ℝ) 1 by ext; simp,
        show ∀ s : Fin 0 → ℝ, (fun i ↦ Real.exp (-s i)) = s from
          fun s ↦ funext fun i ↦ Fin.elim0 i]
  | succ n ih =>
      let S (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioi (0 : ℝ)
      let C (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (0 : ℝ) 1
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      let E (m : ℕ) (s : Fin m → ℝ) : Fin m → ℝ := fun i ↦ Real.exp (-s i)
      have hint_exp_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          (∏ i : Fin (n + 1), Real.exp (-(e.symm p i))) • f (E (n + 1) (e.symm p)))
          ((volume.restrict (Ioi 0)).prod (volume.restrict (S n))) :=
        integrable_prod_piFinSuccAbove (Fin.last n)
          (preimage_piFinSuccAbove_last_pi (Ioi (0 : ℝ))) (integrableOn_Ioi_exp_of_Ioo hf_meas hf)
      have hLHS : (∫ s in S (n + 1), (∏ i, Real.exp (-s i)) • f (E (n + 1) s)) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-y) •
            ∫ u in S n, (∏ k : Fin n, Real.exp (-u k)) •
              f (e.symm (Real.exp (-y), E n u)) := by
        rw [setIntegral_piFinSuccAbove (Fin.last n)
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
          (preimage_piFinSuccAbove_last_pi (Ioi (0 : ℝ)))
          (integrableOn_Ioi_exp_of_Ioo hf_meas hf)]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [← integral_smul]
        refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun u _ ↦ ?_
        rw [prod_expNeg_piFinSuccAbove_last, mul_smul]
        congr 3
        exact expNeg_piFinSuccAbove_last y u
      have hRHS : (∫ t in C (n + 1), f t) =
          ∫ y in Ioo (0 : ℝ) 1, ∫ u in C n, f (e.symm (y, u)) :=
        setIntegral_piFinSuccAbove (Fin.last n) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          (preimage_piFinSuccAbove_last_pi (Ioo (0 : ℝ) 1)) hf
      change (∫ s in S (n + 1), (∏ i, Real.exp (-s i)) • f (E (n + 1) s)) =
        ∫ t in C (n + 1), f t
      rw [hLHS, hRHS, ← image_exp_neg_Ioi,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun y _ ↦ (hasDerivAt_exp_neg y).hasDerivWithinAt)
          (Real.exp_injective.comp neg_injective).injOn]
      have hae_slice : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
          IntegrableOn (fun u : Fin n → ℝ ↦ f (e.symm (Real.exp (-y), u))) (C n) := by
        filter_upwards [(integrable_prod_iff hint_exp_prod.aestronglyMeasurable).mp
          hint_exp_prod |>.1] with y hy
        have hmeas_y : Measurable (fun u : Fin n → ℝ ↦ f (e.symm (Real.exp (-y), u))) :=
          hf_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, ← lintegral_Ioi_exp_eq_Ioo hmeas_y.eNorm]
        have hy_fin : (∫⁻ u in S n, ‖(∏ i : Fin (n + 1), Real.exp (-(e.symm (y, u) i))) •
            f (E (n + 1) (e.symm (y, u)))‖ₑ) < ⊤ := hy.2
        have hpull : (∫⁻ u in S n, ‖(∏ i : Fin (n + 1), Real.exp (-(e.symm (y, u) i))) •
              f (E (n + 1) (e.symm (y, u)))‖ₑ) =
            ENNReal.ofReal (Real.exp (-y)) *
              ∫⁻ u in S n, ENNReal.ofReal (∏ k : Fin n, Real.exp (-u k)) *
                ‖f (e.symm (Real.exp (-y), E n u))‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
            fun u _ ↦ ?_
          rw [prod_expNeg_piFinSuccAbove_last, eNorm_smul,
            Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
            ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
          congr 2
          exact congrArg (fun x ↦ ‖f x‖ₑ) (expNeg_piFinSuccAbove_last y u)
        rw [hpull] at hy_fin
        have hpos : ENNReal.ofReal (Real.exp (-y)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        exact lt_top_iff_ne_top.mpr fun htop ↦ by
          rw [htop, ENNReal.mul_top hpos] at hy_fin; exact lt_irrefl _ hy_fin
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_slice] with y hy hy0
      rw [abs_neg, abs_of_pos (Real.exp_pos (-y))]
      exact congrArg _
        (ih (hf_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
          (hy hy0))

/-- Algebraic identification of the exponential-coordinate integrand with the pullback of
`simplexBetaCubeIntegrand` under $t_i = e^{-s_i}$. -/
private lemma exp_smul_simplexBetaCubeIntegrand {n : ℕ} (a : Fin (n + 1) → ℂ) (q : Fin (n + 1))
    (s : Fin n → ℝ) :
    (∏ i : Fin n, Real.exp (-s i)) • simplexBetaCubeIntegrand a q (fun i ↦ Real.exp (-s i)) =
      Complex.exp (-∑ i : Fin n, a (q.succAbove i) * (s i : ℂ)) /
        (1 + ∑ i : Fin n, Complex.exp (-(s i : ℂ))) ^ (∑ j : Fin (n + 1), a j) := by
  rw [simplexBetaCubeIntegrand, real_smul, mul_div_assoc', ofReal_prod]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    have hterm (i : Fin n) :
        ((Real.exp (-s i) : ℝ) : ℂ) * ((Real.exp (-s i) : ℝ) : ℂ) ^ (a (q.succAbove i) - 1) =
          Complex.exp (-(a (q.succAbove i) * (s i : ℂ))) := by
      rw [ofReal_exp, ofReal_neg, cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), ← Complex.exp_add]
      congr 1; ring
    simp_rw [hterm, ← Complex.exp_sum, Finset.sum_neg_distrib]
  · congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [ofReal_exp, ofReal_neg]

/-- In exponential coordinates $t_i = e^{-s_i}$, each summand of the unit-cube decomposition is
integrable on $(0, \infty)^n$ whenever every parameter has positive real part. -/
theorem integrableOn_Ioi_exp_simplexBeta {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) (q : Fin (n + 1)) :
    IntegrableOn
      (fun s : Fin n → ℝ ↦
        Complex.exp (-∑ i : Fin n, a (q.succAbove i) * (s i : ℂ)) /
          (1 + ∑ i : Fin n, Complex.exp (-(s i : ℂ))) ^ (∑ j : Fin (n + 1), a j))
      (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  have hmeas_cube : Measurable (simplexBetaCubeIntegrand a q) := by
    rw [simplexBetaCubeIntegrand_eq_simplexBetaIntegrand]; exact measurable_simplexBetaIntegrand _
  exact (integrableOn_Ioi_exp_of_Ioo hmeas_cube
    (integrableOn_Ioo_simplexBetaCubeIntegrand ha q)).congr_fun
    (fun s _ ↦ exp_smul_simplexBetaCubeIntegrand a q s)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)

/-- **Exponential-coordinate simplex Beta identity**: for $a : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$
with $\mathrm{Re}(a_j) > 0$ for all $j$,
$$
  \sum_{q=0}^{n} \int_{(0, \infty)^n}
    \frac{\exp\!\left(-\sum_{i=0}^{n-1} a_{q.\mathrm{succAbove}\, i}\, s_i\right)}
         {\left(1 + \sum_{i=0}^{n-1} e^{-s_i}\right)^{\sum_{j=0}^{n} a_j}}\,\mathrm{d}s
  = \frac{\prod_{j=0}^{n} \Gamma(a_j)}{\Gamma\!\left(\sum_{j=0}^{n} a_j\right)}.
$$ -/
theorem sum_integral_Ioi_exp_simplexBeta {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) :
    (∑ q : Fin (n + 1),
      ∫ s in Set.pi Set.univ (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        Complex.exp (-∑ i : Fin n, a (q.succAbove i) * (s i : ℂ)) /
          (1 + ∑ i : Fin n, Complex.exp (-(s i : ℂ))) ^ (∑ j : Fin (n + 1), a j)) =
      (∏ j : Fin (n + 1), Gamma (a j)) / Gamma (∑ j : Fin (n + 1), a j) := by
  rw [← simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum ha,
    simplexBetaIntegral_eq_sum_unitCube ha]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmeas_cube : Measurable (simplexBetaCubeIntegrand a q) := by
    rw [simplexBetaCubeIntegrand_eq_simplexBetaIntegrand]; exact measurable_simplexBetaIntegrand _
  rw [← integral_Ioi_exp_eq_Ioo hmeas_cube (integrableOn_Ioo_simplexBetaCubeIntegrand ha q)]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    fun s _ ↦ (exp_smul_simplexBetaCubeIntegrand a q s).symm

/-! ### Concrete evaluations and sharpness counterexamples -/

/-- Concrete evaluation in dimension $n = 1$: $B(1, 1) = 1$. -/
theorem simplexBetaIntegral_one_one :
    simplexBetaIntegral (![(1 : ℂ), 1]) = 1 := by
  have ha : ∀ j : Fin 2, 0 < ((![(1 : ℂ), 1]) j).re := by intro j; fin_cases j <;> simp
  rw [simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum ha, Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Gamma_one, one_mul]
  rw [show (1 : ℂ) + 1 = ((1 : ℕ) + 1 : ℂ) by norm_num, Gamma_nat_eq_factorial 1]
  norm_num

/-- Concrete multivariate evaluation in dimension $n = 2$: $B(2, 1, 1) = 1 / 6$. -/
theorem simplexBetaIntegral_two_one_one :
    simplexBetaIntegral (![(2 : ℂ), 1, 1]) = 1 / 6 := by
  have ha : ∀ j : Fin 3, 0 < ((![(2 : ℂ), 1, 1]) j).re := by intro j; fin_cases j <;> simp
  rw [simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum ha, Fin.prod_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Gamma_one, mul_one]
  rw [show (2 : ℂ) = ((1 : ℕ) + 1 : ℂ) by norm_num,
    show (((1 : ℕ) + 1 : ℂ) + 1 + 1) = ((3 : ℕ) + 1 : ℂ) by norm_num,
    Gamma_nat_eq_factorial 1, Gamma_nat_eq_factorial 3]
  norm_num

/-- Uniform upper bound for $d^S$ on $[y, y c]$ by $y^S \max(1, c^S)$, valid for all
$S \in \mathbb{R}$. -/
private lemma rpow_le_mul_max {y d c S : ℝ} (hy : 0 < y) (hy1 : y ≤ d) (hd : d ≤ y * c)
    (hc : 0 ≤ c) : d ^ S ≤ y ^ S * max 1 (c ^ S) := by
  rcases le_or_gt 0 S with hS | hS
  · calc d ^ S ≤ (y * c) ^ S := Real.rpow_le_rpow (hy.le.trans hy1) hd hS
      _ = y ^ S * c ^ S := Real.mul_rpow hy.le hc
      _ ≤ y ^ S * max 1 (c ^ S) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_pos_of_pos hy _).le
  · calc d ^ S ≤ y ^ S := Real.rpow_le_rpow_of_nonpos hy hy1 hS.le
      _ = y ^ S * 1 := (mul_one _).symm
      _ ≤ y ^ S * max 1 (c ^ S) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_pos_of_pos hy _).le

/-- Sharpness at $a_0 = 0$: in any positive dimension $n > 0$, `simplexBetaIntegrand` is not
integrable on $(0, \infty)^n$ whenever $a_0 = 0$. -/
theorem not_integrableOn_simplexBetaIntegrand_zero {n : ℕ} (hn : 0 < n) {a : Fin (n + 1) → ℂ}
    (ha : a 0 = 0) :
    ¬ IntegrableOn (simplexBetaIntegrand a) (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
      intro h
      let Q : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (1 : ℝ) 2
      have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hpre_sub : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Q) ⊆
          Set.pi Set.univ fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ) := fun t ht j _ ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · exact ht.1.1
        · exact zero_lt_one.trans (ht.2 i (mem_univ i)).1
      have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ simplexBetaIntegrand a (e.symm p))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Q)) := by
        have hm := h.mono_set hpre_sub
        rw [show simplexBetaIntegrand a = (fun p ↦ simplexBetaIntegrand a (e.symm p)) ∘ e from
          funext fun t ↦ by simp, he.integrableOn_comp_preimage e.measurableEmbedding] at hm
        change Integrable _ (volume.restrict (Ioo 0 1 ×ˢ Q)) at hm
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
      have hQ_ne : volume.restrict Q ≠ 0 := fun h0 ↦ by
        have hu : volume Q = 0 := by
          simpa [Measure.restrict_apply_univ] using congrFun (congrArg DFunLike.coe h0) univ
        simp [Q, volume_pi_pi] at hu
      obtain ⟨v, hv_int, hvQ⟩ : ∃ v, IntegrableOn
          (fun y : ℝ ↦ simplexBetaIntegrand a (e.symm (y, v))) (Ioo 0 1) ∧ v ∈ Q := by
        by_contra hnone
        exact hQ_ne (ae_eq_bot.mp (Filter.empty_mem_iff_bot.mp (by
          filter_upwards [(hprod.prod_left_ae).and (ae_restrict_mem hQ_meas)] with v hv
          exact hnone ⟨v, hv.1, hv.2⟩)))
      let C₁ : ℝ := ∏ i : Fin m, (v i) ^ ((a i.succ.castSucc).re - 1)
      have hC₁ : 0 < C₁ :=
        Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (zero_lt_one.trans (hvQ i (mem_univ i)).1) _
      let S : ℝ := ∑ j : Fin (m + 2), (a j).re
      let M : ℝ := max 1 ((2 + 2 * (m : ℝ)) ^ S)
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioo 0 1) := by
        refine (hv_int.norm.const_mul (M / C₁)).mono'
          (((continuousOn_inv₀ : ContinuousOn (fun y : ℝ ↦ y⁻¹) {0}ᶜ).mono
            (fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦ hy.1.ne')).aestronglyMeasurable
            measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (0 : ℝ) 1)
        have ht_pos : ∀ j : Fin (m + 1), 0 < e.symm (y, v) j := Fin.cases hy.1 fun i ↦ by
          simpa [e] using zero_lt_one.trans (hvQ i (mem_univ i)).1
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hy.1.le),
          norm_simplexBetaIntegrand a ht_pos, Real.simplexBetaIntegrand_def, Fin.prod_univ_succ,
          Fin.sum_univ_succ]
        have h0 : (e.symm (y, v) 0) ^ ((a (Fin.castSucc 0)).re - 1) = y⁻¹ := by
          simp [e, Fin.castSucc_zero, ha, Real.rpow_neg_one]
        have hprod_v : (∏ i : Fin m, (e.symm (y, v) i.succ) ^ ((a i.succ.castSucc).re - 1)) =
            C₁ := Finset.prod_congr rfl fun i _ ↦ by simp [e]
        have hden_ge : 1 ≤ 1 + e.symm (y, v) 0 + ∑ i : Fin m, e.symm (y, v) i.succ := by
          have hvnn : 0 ≤ ∑ i : Fin m, v i :=
            Finset.sum_nonneg fun i _ ↦ (zero_lt_one.trans (hvQ i (mem_univ i)).1).le
          simpa [e] using by linarith [hy.1.le, hvnn]
        have hden_le : 1 + e.symm (y, v) 0 + ∑ i : Fin m, e.symm (y, v) i.succ ≤
            1 * (2 + 2 * (m : ℝ)) := by
          have hsum_v : ∑ i : Fin m, v i ≤ 2 * (m : ℝ) := by
            simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
              (hvQ i (mem_univ i)).2.le
          simpa [e, add_assoc] using add_le_add (by linarith [hy.2] : 1 + y ≤ 2) hsum_v
        have hden_pow : (1 + e.symm (y, v) 0 + ∑ i : Fin m, e.symm (y, v) i.succ) ^ S ≤ M := by
          simpa only [Real.one_rpow, one_mul] using
            rpow_le_mul_max zero_lt_one hden_ge hden_le (by positivity) (S := S)
        rw [h0, hprod_v, show (∑ j : Fin (m + 2), (a j).re) = S from rfl, ← add_assoc (1 : ℝ)]
        calc y⁻¹ = (M / C₁) * (y⁻¹ * C₁ / M) := by field_simp [hC₁.ne', hM.ne']
          _ ≤ (M / C₁) * (y⁻¹ * C₁ /
              (1 + e.symm (y, v) 0 + ∑ i : Fin m, e.symm (y, v) i.succ) ^ S) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hy.1.le) hC₁.le)
                (Real.rpow_pos_of_pos (by linarith [hden_ge]) S) hden_pow)
              (div_nonneg hM.le hC₁.le)
      have hint : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr
          (hinv.congr_set_ae Ioo_ae_eq_Ioc.symm)
      rw [intervalIntegrable_inv_iff] at hint
      rcases hint with h0 | h0
      · norm_num at h0
      · exact h0 Set.left_mem_uIcc

/-- Sharpness at $a_n = 0$: in any positive dimension $n > 0$, `simplexBetaIntegrand` is not
integrable on $(0, \infty)^n$ whenever $a_n = 0$. -/
theorem not_integrableOn_simplexBetaIntegrand_last_zero {n : ℕ} (hn : 0 < n)
    {a : Fin (n + 1) → ℂ} (ha : a (Fin.last n) = 0) :
    ¬ IntegrableOn (simplexBetaIntegrand a) (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
      intro h
      let Q : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioo (1 : ℝ) 2
      have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
      let Cone : Set (ℝ × (Fin m → ℝ)) :=
        {p | 1 < p.1 ∧ ∀ i : Fin m, p.1 < p.2 i ∧ p.2 i < 2 * p.1}
      have hCone_meas : MeasurableSet Cone := by
        rw [show Cone = {p : ℝ × (Fin m → ℝ) | 1 < p.1} ∩ ⋂ i : Fin m,
            ({p | p.1 < p.2 i} ∩ {p | p.2 i < 2 * p.1}) by ext p; simp [Cone]]
        refine (measurableSet_lt measurable_const measurable_fst).inter
          (MeasurableSet.iInter fun i ↦ ?_)
        have hi : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ p.2 i) :=
          (measurable_pi_apply i).comp
            (measurable_snd : Measurable (Prod.snd : ℝ × (Fin m → ℝ) → Fin m → ℝ))
        exact (measurableSet_lt measurable_fst hi).inter
          (measurableSet_lt hi (measurable_const.mul measurable_fst))
      have hpre_sub : e ⁻¹' Cone ⊆ Set.pi Set.univ fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ) :=
        fun t ht j _ ↦ Fin.lastCases (zero_lt_one.trans ht.1) (fun i ↦
          (zero_lt_one.trans ht.1).trans (by
            simpa [e, Fin.removeNth_apply, Fin.init_def] using (ht.2 i).1)) j
      have hint_Cone : Integrable
          (Cone.indicator fun p : ℝ × (Fin m → ℝ) ↦ simplexBetaIntegrand a (e.symm p))
          (volume.prod volume) := by
        have hm := h.mono_set hpre_sub
        rw [show simplexBetaIntegrand a = (fun p ↦ simplexBetaIntegrand a (e.symm p)) ∘ e from
          funext fun t ↦ by simp, he.integrableOn_comp_preimage e.measurableEmbedding,
          ← integrable_indicator_iff hCone_meas, Measure.volume_eq_prod] at hm
        exact hm
      have hslice_int : IntegrableOn
          (fun y : ℝ ↦ ∫ v : Fin m → ℝ,
            ‖Cone.indicator (fun p ↦ simplexBetaIntegrand a (e.symm p)) (y, v)‖) (Ioi 1) :=
        ((integrable_prod_iff hint_Cone.aestronglyMeasurable).mp hint_Cone).2.integrableOn
      have hslice_ae : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))),
          Integrable (fun v : Fin m → ℝ ↦
            Cone.indicator (fun p ↦ simplexBetaIntegrand a (e.symm p)) (y, v)) :=
        ae_restrict_of_ae ((integrable_prod_iff hint_Cone.aestronglyMeasurable).mp hint_Cone).1
      let S : ℝ := ∑ j : Fin (m + 1), (a j.castSucc).re
      have hS_eq : ∑ j : Fin (m + 2), (a j).re = S := by
        rw [Fin.sum_univ_castSucc, ha, zero_re, add_zero]
      let C₁ : ℝ := ∏ i : Fin m, min 1 ((2 : ℝ) ^ ((a i.castSucc.castSucc).re - 1))
      have hC₁ : 0 < C₁ := Finset.prod_pos fun i _ ↦
        lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
      let M : ℝ := max 1 ((2 + 2 * (m : ℝ)) ^ S)
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hvolQ : volume.real Q = 1 := by simp [Q, measureReal_def, volume_pi_pi]; norm_num
      have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioi 1) := by
        refine (hslice_int.const_mul (M / C₁)).mono'
          (((continuousOn_inv₀ : ContinuousOn (fun y : ℝ ↦ y⁻¹) {0}ᶜ).mono
            (fun y (hy : y ∈ Ioi (1 : ℝ)) ↦ (zero_lt_one.trans hy).ne')).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hslice_ae] with
            y (hy : 1 < y) hy_int
        have hy0 : 0 < y := zero_lt_one.trans hy
        have hind : (fun v : Fin m → ℝ ↦
            ‖Cone.indicator (fun p ↦ simplexBetaIntegrand a (e.symm p)) (y, v)‖) =
            (y • Q).indicator (fun v ↦ ‖simplexBetaIntegrand a (e.symm (y, v))‖) := by
          ext v
          have hmem : (y, v) ∈ Cone ↔ v ∈ y • Q := by
            simp only [Cone, Q, mem_ofPred_eq, hy, true_and, mem_smul_set_iff_inv_smul_mem₀ hy0.ne',
              mem_univ_pi, mem_Ioo, Pi.smul_apply, smul_eq_mul]
            exact forall_congr' fun i ↦ by
              rw [lt_inv_mul_iff₀ hy0, mul_one, inv_mul_lt_iff₀ hy0, mul_comm y 2]
          by_cases hv : v ∈ y • Q
          · simp [indicator_of_mem (hmem.mpr hv), indicator_of_mem hv]
          · simp [indicator_of_notMem (mt hmem.mp hv), indicator_of_notMem hv]
        have hyQ_meas : MeasurableSet (y • Q) :=
          (Homeomorph.smul (Units.mk0 y hy0.ne')).measurableEmbedding.measurableSet_image.mpr
            hQ_meas
        have hint_Q :
            IntegrableOn (fun u : Fin m → ℝ ↦ ‖simplexBetaIntegrand a (e.symm (y, y • u))‖) Q :=
          (integrableOn_comp_smul_iff (fun v ↦ ‖simplexBetaIntegrand a (e.symm (y, v))‖)
            hQ_meas hy0.ne').mpr
            ((integrable_indicator_iff hyQ_meas).mp (by rw [← hind]; exact hy_int.norm))
        have hslice_eq : (∫ v : Fin m → ℝ,
            ‖Cone.indicator (fun p ↦ simplexBetaIntegrand a (e.symm p)) (y, v)‖) =
            (y ^ m : ℝ) * ∫ u in Q, ‖simplexBetaIntegrand a (e.symm (y, y • u))‖ := by
          have hsc := Measure.setIntegral_comp_smul_of_pos volume
            (fun v : Fin m → ℝ ↦ ‖simplexBetaIntegrand a (e.symm (y, v))‖) Q hy0
          rw [Module.finrank_fin_fun, smul_eq_mul,
            eq_inv_mul_iff_mul_eq₀ (pow_ne_zero m hy0.ne')] at hsc
          rw [hind, integral_indicator hyQ_meas, hsc]
        have hlb : ∀ u ∈ Q, (C₁ / M) * y ^ (-(m + 1 : ℝ)) ≤
            ‖simplexBetaIntegrand a (e.symm (y, y • u))‖ := fun u hu ↦ by
          have hu12 : ∀ i : Fin m, 1 < u i ∧ u i < 2 := fun i ↦ hu i (mem_univ i)
          have hpos_pt : ∀ j : Fin (m + 1), 0 < e.symm (y, y • u) j :=
            Fin.lastCases (by simpa [e] using hy0)
              (fun i ↦ by simpa [e] using mul_pos hy0 (zero_lt_one.trans (hu12 i).1))
          rw [norm_simplexBetaIntegrand a hpos_pt, Real.simplexBetaIntegrand_def, hS_eq]
          have hnum : y ^ (S - (m + 1 : ℝ)) * C₁ ≤
              ∏ i : Fin (m + 1), (e.symm (y, y • u) i) ^ ((a i.castSucc).re - 1) := by
            rw [Fin.prod_univ_castSucc]
            have hrest : (∏ i : Fin m, (e.symm (y, y • u) i.castSucc) ^
                  ((a i.castSucc.castSucc).re - 1)) =
                y ^ (∑ i : Fin m, ((a i.castSucc.castSucc).re - 1)) *
                  ∏ i : Fin m, (u i) ^ ((a i.castSucc.castSucc).re - 1) := by
              have hprod_each :
                  (∏ i : Fin m, (e.symm (y, y • u) i.castSucc) ^
                    ((a i.castSucc.castSucc).re - 1)) =
                  (∏ i : Fin m, y ^ ((a i.castSucc.castSucc).re - 1)) *
                    ∏ i : Fin m, (u i) ^ ((a i.castSucc.castSucc).re - 1) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                rw [show e.symm (y, y • u) i.castSucc = y * u i by simp [e],
                  Real.mul_rpow hy0.le (zero_lt_one.trans (hu12 i).1).le]
              rw [hprod_each, Real.rpow_sum_of_pos hy0]
            rw [show (e.symm (y, y • u) (Fin.last m)) ^ ((a (Fin.last m).castSucc).re - 1) =
                y ^ ((a (Fin.last m).castSucc).re - 1) by simp [e],
              hrest, mul_right_comm, ← Real.rpow_add hy0,
              show (∑ i : Fin m, ((a i.castSucc.castSucc).re - 1)) +
                  ((a (Fin.last m).castSucc).re - 1) = S - (m + 1 : ℝ) by
                simp only [S, Fin.sum_univ_castSucc, Finset.sum_sub_distrib, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring]
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
              (fun _ _ ↦ le_min zero_le_one (Real.rpow_pos_of_pos zero_lt_two _).le)
              fun i _ ↦ ?_) (Real.rpow_pos_of_pos hy0 _).le
            rcases le_or_gt 0 ((a i.castSucc.castSucc).re - 1) with hr | hr
            · exact (min_le_left _ _).trans (Real.one_le_rpow (hu12 i).1.le hr)
            · exact (min_le_right _ _).trans
                (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (hu12 i).1) (hu12 i).2.le hr.le)
          have hden_ge : y ≤ 1 + ∑ i : Fin (m + 1), e.symm (y, y • u) i := by
            rw [Fin.sum_univ_castSucc]
            have hnn : 0 ≤ ∑ i : Fin m, y * u i :=
              Finset.sum_nonneg fun i _ ↦ mul_nonneg hy0.le (zero_lt_one.trans (hu12 i).1).le
            simpa [e] using by linarith
          have hden_le : 1 + ∑ i : Fin (m + 1), e.symm (y, y • u) i ≤ y * (2 + 2 * (m : ℝ)) := by
            rw [Fin.sum_univ_castSucc]
            have hsum_u : ∑ i : Fin m, y * u i ≤ y * (2 * (m : ℝ)) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (by
                simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
                  (hu12 i).2.le) hy0.le
            simpa [e] using by linarith
          have hden_pow := rpow_le_mul_max hy0 hden_ge hden_le (by positivity) (S := S)
          have hden_pos : 0 < 1 + ∑ i : Fin (m + 1), e.symm (y, y • u) i := by linarith
          have hpow_split : y ^ (-(m + 1 : ℝ)) = y ^ (S - (m + 1 : ℝ)) * (y ^ S)⁻¹ := by
            rw [← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]; congr 1; ring
          rw [div_eq_mul_inv]
          calc (C₁ / M) * y ^ (-(m + 1 : ℝ)) =
                (y ^ (S - (m + 1 : ℝ)) * C₁) * (y ^ S * M)⁻¹ := by
                  rw [hpow_split, mul_inv]; ring
            _ ≤ (∏ i : Fin (m + 1), (e.symm (y, y • u) i) ^ ((a i.castSucc).re - 1)) *
                  ((1 + ∑ i : Fin (m + 1), e.symm (y, y • u) i) ^ S)⁻¹ :=
              mul_le_mul hnum (inv_anti₀ (Real.rpow_pos_of_pos hden_pos S) hden_pow)
                (inv_nonneg.mpr (mul_pos (Real.rpow_pos_of_pos hy0 S) hM).le)
                (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hpos_pt i) _).le)
        have hmono : (C₁ / M) * y ^ (-(m + 1 : ℝ)) ≤
            ∫ u in Q, ‖simplexBetaIntegrand a (e.symm (y, y • u))‖ := by
          have hsm := setIntegral_mono_on
            (integrableOn_const (hs := by simp [Q, volume_pi_pi])) hint_Q hQ_meas hlb
          simpa [setIntegral_const, smul_eq_mul, hvolQ] using hsm
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hy0.le), hslice_eq]
        have hy_pow : y ^ m * y ^ (-(m + 1 : ℝ)) = y⁻¹ := by
          rw [← Real.rpow_natCast y m, ← Real.rpow_add hy0,
            show (m : ℝ) + -(m + 1 : ℝ) = -1 by ring, Real.rpow_neg_one]
        calc y⁻¹ = (M / C₁) * (y ^ m * ((C₁ / M) * y ^ (-(m + 1 : ℝ)))) := by
                rw [show (M / C₁) * (y ^ m * ((C₁ / M) * y ^ (-(m + 1 : ℝ)))) =
                    (M / C₁ * (C₁ / M)) * (y ^ m * y ^ (-(m + 1 : ℝ))) by ring,
                  hy_pow]
                field_simp [hC₁.ne', hM.ne']
          _ ≤ (M / C₁) * (y ^ m * ∫ u in Q, ‖simplexBetaIntegrand a (e.symm (y, y • u))‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmono (pow_nonneg hy0.le m))
              (div_nonneg hM.le hC₁.le)
      exact not_integrableOn_Ioi_inv hinv

end Complex
