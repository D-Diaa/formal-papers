/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.BernoulliProcess.Concentration

import PaperLib.Probability.Concentration.BernoulliProcess.Interpolation
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Bernoulli Sudakov Minoration and Growth Condition on `ℓ²`

Bernoulli Sudakov minoration and the Bernoulli growth condition on `ℓ²(Λ)` for any countable
coordinate set `Λ`, proved by reduction to finite-dimensional trigonometric interpolation
(`rademacher_pi_sudakov_minoration`) together with Bernoulli concentration and the layer-cake union
bound:

1. **Universal constants**: `bernoulliSudakovConst = 1 / 640000000` (`c_s > 0`) and
   `bernoulliGrowthConst = bernoulliCopyConst` (`C_s = 96 > 0`), valid simultaneously for both
   Sudakov minoration and the growth condition.
2. **Bernoulli Sudakov minoration**: `finset_bernoulli_sudakov_minoration`,
   `finsetBernoulliSup_ge_of_separated`, and `bernoulliSup_ge_of_separated` establish
   `bernoulliSudakovConst * min (a * √(log m)) (a² / β) ≤ b({z¹,...,zᵐ})` whenever
   `‖zᵖ - z^q‖₂ ≥ a` (`p ≠ q`) and `‖zᵖ - z^q‖_∞ ≤ β`.
3. **Bernoulli growth condition**: `bernoulli_growth` combines Sudakov minoration with
   `bernoulli_iSup_concentration` and `integral_sup'_posPart_le_of_gaussian_tail` to yield
   `b(⋃ p, H p) ≥ c_s min(a √(log m), a² / β) - C_s σ √(log m) + inf'_p b(H p)` when
   `H p ⊆ closedBall (z p) σ` and `‖z p‖_∞ ≤ β`.
4. **Sharpness counterexamples on `ℓ²(ℕ)`**: failure without separation and necessity of the
   `a² / β` cap via the orthonormal basis `lp.single 2 p.1 1`.

## Main declarations

* `PaperLib.ProbabilityTheory.bernoulliSudakovConst`, `bernoulliSudakovConst_def`,
  `bernoulliSudakovConst_pos`.
* `PaperLib.ProbabilityTheory.bernoulliGrowthConst`, `bernoulliGrowthConst_def`,
  `bernoulliGrowthConst_eq`, `bernoulliGrowthConst_pos`.
* `PaperLib.ProbabilityTheory.finset_bernoulli_sudakov_minoration`,
  `PaperLib.ProbabilityTheory.finsetBernoulliSup_ge_of_separated`,
  `PaperLib.ProbabilityTheory.bernoulliSup_ge_of_separated`,
  `PaperLib.ProbabilityTheory.bernoulli_growth`.
* `PaperLib.ProbabilityTheory.not_bernoulli_sudakov_without_separation`,
  `PaperLib.ProbabilityTheory.exists_not_bernoulli_sudakov_without_sup_cap`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Universal Constants for Bernoulli Sudakov Minoration and Growth -/

section Constants

/-- Universal constant `c_s = 1 / 640000000` valid simultaneously in Bernoulli Sudakov minoration
and the Bernoulli growth condition. -/
noncomputable def bernoulliSudakovConst : ℝ := 1 / 640000000

/-- Definitional unfolding of `bernoulliSudakovConst`. -/
theorem bernoulliSudakovConst_def : bernoulliSudakovConst = 1 / 640000000 := by
  rfl

/-- Positivity of `bernoulliSudakovConst`. -/
theorem bernoulliSudakovConst_pos : 0 < bernoulliSudakovConst := by
  rw [bernoulliSudakovConst_def]; norm_num

/-- Universal concentration-error constant `C_s = bernoulliCopyConst` (`= 96`) in the Bernoulli
growth condition. -/
noncomputable def bernoulliGrowthConst : ℝ := bernoulliCopyConst

/-- Definitional unfolding of `bernoulliGrowthConst`. -/
theorem bernoulliGrowthConst_def : bernoulliGrowthConst = bernoulliCopyConst := by
  rfl

/-- Exact numerical value `bernoulliGrowthConst = 96`. -/
theorem bernoulliGrowthConst_eq : bernoulliGrowthConst = 96 :=
  bernoulliGrowthConst_def.trans bernoulliCopyConst_eq

/-- Positivity of `bernoulliGrowthConst`. -/
theorem bernoulliGrowthConst_pos : 0 < bernoulliGrowthConst := by
  rw [bernoulliGrowthConst_eq]; norm_num

end Constants

/-! ### 2. Helpers for `ℓ²` Coordinate Projections and `Finset.sup'` Integrability -/

section Helpers

private lemma summable_sq_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    Summable fun i ↦ t i ^ 2 := by
  simpa [Real.rpow_two] using (lp.memℓp t).summable (by norm_num)

private lemma tsum_sq_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    ∑' i, t i ^ 2 = ‖t‖ ^ 2 := by
  simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) t).symm

private lemma lp_finset_sum_apply {ι α : Type*} (s : Finset α)
    (f : α → lp (fun _ : ι ↦ ℝ) 2) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hat]

private lemma integrable_finset_sup'_of_integrable {α B : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Finset B) (hF : F.Nonempty) (f : B → α → ℝ)
    (hi : ∀ t ∈ F, Integrable (f t) μ) :
    Integrable (fun ω ↦ F.sup' hF fun t ↦ f t ω) μ := by
  refine Finset.Nonempty.cons_induction (fun t ht ↦ ht t (Finset.mem_singleton_self t))
    (fun t s hts hs ih hmem ↦ ?_) hF hi
  have heq : (fun ω ↦ (Finset.cons t s hts).sup' (Finset.cons_nonempty hts) fun u ↦ f u ω) =
      fun ω ↦ (f t ω + s.sup' hs (fun u ↦ f u ω) +
        |f t ω - s.sup' hs (fun u ↦ f u ω)|) / 2 := by
    ext ω
    rw [Finset.sup'_cons hs]
    rcases le_total (f t ω) (s.sup' hs fun u ↦ f u ω) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have ih' := ih fun u hu ↦ hmem u (Finset.mem_cons_of_mem hu)
  have ht' := hmem t (Finset.mem_cons_self t s)
  rw [heq]
  exact (((ht'.add ih').add (ht'.sub ih').abs)).div_const 2

private lemma integral_abs_bernoulliRV_le_norm {ι : Type*} [Countable ι]
    (u : lp (fun _ : ι ↦ ℝ) 2) :
    ∫ ω, |bernoulliRV u ω| ∂(rademacherSeqMeasure ι) ≤ ‖u‖ := by
  let c : ℝ := ∫ ω, |bernoulliRV u ω| ∂(rademacherSeqMeasure ι)
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have h1 : Integrable (fun ω ↦ |bernoulliRV u ω|) (rademacherSeqMeasure ι) :=
    (integrable_bernoulliRV u).abs
  have h2 : Integrable (fun ω ↦ bernoulliRV u ω ^ 2) (rademacherSeqMeasure ι) :=
    (memLp_two_bernoulliRV u).integrable_sq
  have hi1 : Integrable (fun ω ↦ bernoulliRV u ω ^ 2 - 2 * c * |bernoulliRV u ω|)
      (rademacherSeqMeasure ι) := h2.sub (h1.const_mul _)
  have hdiff_nn : 0 ≤ ∫ ω, ((bernoulliRV u ω ^ 2 - 2 * c * |bernoulliRV u ω|) + c ^ 2)
      ∂(rademacherSeqMeasure ι) :=
    integral_nonneg fun ω ↦ by
      have : (bernoulliRV u ω ^ 2 - 2 * c * |bernoulliRV u ω|) + c ^ 2 =
          (|bernoulliRV u ω| - c) ^ 2 := by rw [sub_sq, sq_abs]; ring
      rw [this]; exact sq_nonneg _
  rw [integral_add hi1 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    show ∫ ω, bernoulliRV u ω ^ 2 ∂(rademacherSeqMeasure ι) = ‖u‖ ^ 2 by
      simpa only [sub_zero, bernoulliRV_zero] using integral_sq_bernoulliRV_sub u 0] at hdiff_nn
  have hcsq : c ^ 2 ≤ ‖u‖ ^ 2 := by
    change ‖u‖ ^ 2 - 2 * c * c + c ^ 2 ≥ 0 at hdiff_nn; linarith
  nlinarith [norm_nonneg u, hc_nn, hcsq]

private lemma bernoulliRV_finset_sum_ae {ι : Type*} [Countable ι] [DecidableEq ι]
    (I : Finset ι) (z : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV (∑ i ∈ I, z i • lp.single (E := fun _ : ι ↦ ℝ) 2 i (1 : ℝ))
      =ᵐ[rademacherSeqMeasure ι] fun ω ↦ ∑ i ∈ I, z i * ω i := by
  let u : lp (fun _ : ι ↦ ℝ) 2 := ∑ i ∈ I, z i • lp.single (E := fun _ : ι ↦ ℝ) 2 i (1 : ℝ)
  have hu_apply (j : ι) : u j = if j ∈ I then z j else 0 := by
    simp only [u, lp_finset_sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · rw [lp.single_apply_self, mul_one]
      · intro k _ hkj; rw [lp.single_apply_ne _ _ _ hkj.symm, mul_zero]
      · intro h; exact absurd hj h
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hne : j ≠ k := by rintro rfl; exact hj hk
        rw [lp.single_apply_ne _ _ _ hne, mul_zero]
  have hnorm_sq : ‖u‖ ^ 2 - ∑ i ∈ I, u i ^ 2 = 0 := by
    rw [← tsum_sq_lp u]
    have hsum_eq : ∑' i : ι, u i ^ 2 = ∑ i ∈ I, u i ^ 2 := by
      refine tsum_eq_sum fun i hi ↦ ?_
      simp only [hu_apply i, hi, ↓reduceIte, zero_pow two_ne_zero]
    rw [hsum_eq, sub_self]
  have hint0 : ∫ ω, (bernoulliRV u ω - ∑ i ∈ I, u i * ω i) ^ 2 ∂(rademacherSeqMeasure ι) = 0 := by
    rw [integral_sq_bernoulliRV_sub_sum u I, hnorm_sq]
  have hi_sum_sq : Integrable (fun ω : RademacherSeq ι ↦ (∑ i ∈ I, u i * ω i) ^ 2)
      (rademacherSeqMeasure ι) := by
    have hdom : Integrable (fun ω : RademacherSeq ι ↦ (∑ i ∈ I, u i ^ 2) * ∑ i ∈ I, ω i ^ 2)
        (rademacherSeqMeasure ι) :=
      (integrable_finsetSum I fun i _ ↦ integrable_sq_eval_rademacherSeq ι i).const_mul _
    refine hdom.mono' ((Finset.measurable_sum I fun i _ ↦
        (measurable_const_mul (u i)).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.sum_mul_sq_le_sq_mul_sq I u (fun i ↦ ω i)
  have hi_diff_sq :
      Integrable (fun ω : RademacherSeq ι ↦ (bernoulliRV u ω - ∑ i ∈ I, u i * ω i) ^ 2)
        (rademacherSeqMeasure ι) := by
    have hdom := ((memLp_two_bernoulliRV u).integrable_sq.const_mul 2).add (hi_sum_sq.const_mul 2)
    refine hdom.mono' (((measurable_bernoulliRV u).sub (Finset.measurable_sum I fun i _ ↦
        (measurable_const_mul (u i)).comp (measurable_pi_apply i))).pow_const
        2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change _ ≤ 2 * bernoulliRV u ω ^ 2 + 2 * (∑ i ∈ I, u i * ω i) ^ 2
    nlinarith [sq_nonneg (bernoulliRV u ω + ∑ i ∈ I, u i * ω i)]
  have hae0 : ∀ᵐ ω ∂(rademacherSeqMeasure ι), (bernoulliRV u ω - ∑ i ∈ I, u i * ω i) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi_diff_sq).mp hint0
  filter_upwards [hae0] with ω hω
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hω)]
  exact Finset.sum_congr rfl fun i hi ↦ by simp only [hu_apply i, hi, ↓reduceIte]

private lemma exists_nonempty_finset_bernoulliSup_gt {ι : Type*} [Countable ι]
    {S : Set (lp (fun _ : ι ↦ ℝ) 2)} (hSne : S.Nonempty) (hSfin : ennrealBernoulliSup S ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (lp (fun _ : ι ↦ ℝ) 2), F.Nonempty ∧
      (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ S ∧ bernoulliSup S - ε < finsetBernoulliSup F := by
  classical
  obtain ⟨t₀, ht₀⟩ := hSne
  by_cases hsmall : bernoulliSup S < ε
  · refine ⟨{t₀}, Finset.singleton_nonempty t₀, by simpa using ht₀, ?_⟩
    rw [finsetBernoulliSup_singleton]; linarith
  · have hpos : 0 ≤ bernoulliSup S - ε := by linarith
    have hlt : ENNReal.ofReal (bernoulliSup S - ε) < ennrealBernoulliSup S := by
      rw [← ENNReal.ofReal_toReal hSfin, ← bernoulliSup_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [ennrealBernoulliSup_def, lt_iSup_iff] at hlt
    obtain ⟨F₀, hlt'⟩ := hlt
    rw [lt_iSup_iff] at hlt'
    obtain ⟨hF₀S, hF₀lt⟩ := hlt'
    have hgt : bernoulliSup S - ε < finsetBernoulliSup F₀ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos).mp hF₀lt
    refine ⟨insert t₀ F₀, Finset.insert_nonempty t₀ F₀, ?_, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset_iff.mpr ⟨ht₀, hF₀S⟩
    · exact hgt.trans_le (finsetBernoulliSup_mono (Finset.subset_insert t₀ F₀))

end Helpers

/-! ### 3. Bernoulli Sudakov Minoration on `ℓ²(Λ)` -/

section SudakovMinoration

private lemma finset_bernoulli_sudakov_minoration_strong {ι : Type*} [Countable ι] {m : ℕ}
    (hm : 1 ≤ m) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (z : Fin m → lp (fun _ : ι ↦ ℝ) 2)
    (hsep : ∀ p q : Fin m, p ≠ q → a ≤ dist (z p) (z q))
    (hinf : ∀ p q : Fin m, ∀ i : ι, |z p i - z q i| ≤ β) :
    (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
      ∫ ω, Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun p ↦ bernoulliRV (z p) ω)
        ∂(rademacherSeqMeasure ι) := by
  classical
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hRHS_nn : 0 ≤ ∫ ω, Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω)
      ∂(rademacherSeqMeasure ι) := by
    let p₀ : Fin m := ⟨0, hm⟩
    have hi_sup : Integrable (fun ω ↦ Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω))
        (rademacherSeqMeasure ι) :=
      integrable_finset_sup'_of_integrable Finset.univ hne (fun p ω ↦ bernoulliRV (z p) ω)
        fun p _ ↦ integrable_bernoulliRV (z p)
    have hle := integral_mono (integrable_bernoulliRV (z p₀)) hi_sup
      fun ω ↦ Finset.le_sup' (fun p ↦ bernoulliRV (z p) ω) (Finset.mem_univ p₀)
    rwa [integral_bernoulliRV] at hle
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      min_self, mul_zero]
    exact hRHS_nn
  by_cases hm2 : m < 2
  · have hm1 : m = 1 := by omega
    subst hm1
    simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero]
    have h0 : min (0 : ℝ) (a ^ 2 / β) = 0 := min_eq_left (by positivity)
    rw [h0, mul_zero]; exact hRHS_nn
  have hm_ge2 : 2 ≤ m := by omega
  by_cases hratio : a / β ≤ 200000
  · let p₀ : Fin m := ⟨0, hm⟩
    let p₁ : Fin m := ⟨1, hm_ge2⟩
    have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁]
    have hpair_ge : (1 / 4 : ℝ) * a ≤ finsetBernoulliSup {z p₀, z p₁} := by
      have ha4 : (1 / 4 : ℝ) * ‖z p₀ - z p₁‖ ≤ bernoulliSup ({z p₀, z p₁} : Set _) := by
        have h4 := norm_sub_le_four_mul_bernoulliSup_pair (z p₀) (z p₁)
        linarith
      have hdist : a ≤ ‖z p₀ - z p₁‖ := by rw [← dist_eq_norm]; exact hsep p₀ p₁ hp01
      have hset : ({z p₀, z p₁} : Set (lp (fun _ : ι ↦ ℝ) 2)) =
          (({z p₀, z p₁} : Finset (lp (fun _ : ι ↦ ℝ) 2)) : Set _) := by simp
      rw [hset, bernoulliSup_finset] at ha4
      exact (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans ha4
    have hpair_le : finsetBernoulliSup {z p₀, z p₁} ≤
        ∫ ω, Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω) ∂(rademacherSeqMeasure ι) := by
      rw [finsetBernoulliSup_def, dite_eq_left (Finset.insert_nonempty _ _)]
      have hi1 : Integrable (fun ω ↦ ({z p₀, z p₁} : Finset (lp (fun _ : ι ↦ ℝ) 2)).sup'
          (Finset.insert_nonempty _ _) (fun t ↦ bernoulliRV t ω)) (rademacherSeqMeasure ι) :=
        integrable_finset_sup'_of_integrable _ (Finset.insert_nonempty _ _)
          (fun t ω ↦ bernoulliRV t ω) fun t _ ↦ integrable_bernoulliRV t
      have hi2 : Integrable (fun ω ↦ Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω))
          (rademacherSeqMeasure ι) :=
        integrable_finset_sup'_of_integrable Finset.univ hne (fun p ω ↦ bernoulliRV (z p) ω)
          fun p _ ↦ integrable_bernoulliRV (z p)
      refine integral_mono hi1 hi2 fun ω ↦
        Finset.sup'_le (Finset.insert_nonempty _ _) _ fun t ht ↦ ?_
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.le_sup' (fun p ↦ bernoulliRV (z p) ω) (Finset.mem_univ p₀)
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.le_sup' (fun p ↦ bernoulliRV (z p) ω) (Finset.mem_univ p₁)
    have hconst : (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
        (1 / 4 : ℝ) * a := by
      have hmin : min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤ a ^ 2 / β := min_le_right _ _
      have ha_bd : a ^ 2 / β ≤ 200000 * a := by
        rw [show a ^ 2 / β = a * (a / β) by ring]; nlinarith
      calc (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β)
          ≤ (1 / 160000000 : ℝ) * (200000 * a) := by gcongr; exact hmin.trans ha_bd
        _ ≤ (1 / 4 : ℝ) * a := by linarith
    exact hconst.trans (hpair_ge.trans hpair_le)
  have hratio_gt : 200000 < a / β := lt_of_not_ge hratio
  let c2 : ℝ := 1 / 1000000000
  let x : ℝ := c2 * (a / β) ^ 2
  have hx_ge : 40 ≤ x := by dsimp only [x, c2]; nlinarith [hratio_gt]
  have hexp_x_ge : 41 ≤ Real.exp x :=
    (by linarith : (41 : ℝ) ≤ x + 1).trans (Real.add_one_le_exp x)
  let Mcap : ℕ := Nat.floor (Real.exp x)
  have hMcap_ge : 41 ≤ Mcap := Nat.le_floor (by exact_mod_cast hexp_x_ge)
  let m' : ℕ := min m Mcap
  have hm'_ge2 : 2 ≤ m' := le_min hm_ge2 (by omega)
  have hm'_le : m' ≤ m := min_le_left _ _
  have hsqrt_lb : min (Real.sqrt (Real.log m)) ((1 / 50000 : ℝ) * (a / β)) ≤
      Real.sqrt (Real.log m') := by
    by_cases hcase : m ≤ Mcap
    · have : m' = m := min_eq_left hcase; rw [this]; exact min_le_left _ _
    · have hm'_eq : m' = Mcap := min_eq_right (le_of_not_ge hcase)
      have h2m' : Real.exp x ≤ 2 * (m' : ℝ) := by
        have hlt : Real.exp x < (Mcap : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm'_r : (41 : ℝ) ≤ (m' : ℝ) := by rw [hm'_eq]; exact_mod_cast hMcap_ge
        have hm'_cast : (m' : ℝ) = Mcap := congrArg Nat.cast hm'_eq
        linarith
      have hlog_ge : x / 2 ≤ Real.log m' := by
        have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
        have hlog1 : Real.log (Real.exp x) ≤ Real.log (2 * (m' : ℝ)) :=
          Real.log_le_log (Real.exp_pos _) h2m'
        rw [Real.log_exp, Real.log_mul two_ne_zero hm'_pos.ne'] at hlog1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
        linarith
      have hsq : ((1 / 50000 : ℝ) * (a / β)) ^ 2 ≤ Real.log m' := by
        have hx2 : ((1 / 50000 : ℝ) * (a / β)) ^ 2 ≤ x / 2 := by
          dsimp only [x, c2]; nlinarith [sq_nonneg (a / β)]
        exact hx2.trans hlog_ge
      exact (min_le_right _ _).trans (Real.le_sqrt_of_sq_le hsq)
  let idx : Fin m' → Fin m := fun p ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 hm'_le⟩
  let p₀ : Fin m := ⟨0, hm⟩
  let z' : Fin m → lp (fun _ : ι ↦ ℝ) 2 := fun p ↦ z p - z p₀
  have hz'_inf : ∀ p : Fin m, ∀ i : ι, |z' p i| ≤ β := fun p i ↦ by
    simpa only [z', lp.coeFn_sub, Pi.sub_apply] using hinf p p₀ i
  have hz'_sep : ∀ p q : Fin m, p ≠ q → a ≤ dist (z' p) (z' q) := fun p q hpq ↦ by
    simpa only [z', dist_sub_right] using hsep p q hpq
  have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
  have hlogm'_pos : 0 < Real.log m' := Real.log_pos (by exact_mod_cast (by omega : 1 < m'))
  let l : ℝ := 800 * Real.sqrt (Real.log m') / a
  have hl_pos : 0 < l := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hlogm'_pos)) ha_pos
  have hlβ : 12 * (l * β) ^ 2 * Real.exp (4 * l * β) ≤ 1 / 8 := by
    have hm'_le_exp : (m' : ℝ) ≤ Real.exp x :=
      (Nat.cast_le.mpr (min_le_right m Mcap)).trans (Nat.floor_le (Real.exp_pos _).le)
    have hlog_le : Real.log m' ≤ x :=
      (Real.log_le_log hm'_pos hm'_le_exp).trans_eq (Real.log_exp x)
    have hlβ_sq : (l * β) ^ 2 ≤ 64 / 100000 := by
      have h1 : l * β = 800 * (β / a) * Real.sqrt (Real.log m') := by dsimp only [l]; ring
      rw [h1, mul_pow, mul_pow, Real.sq_sqrt hlogm'_pos.le]
      calc 800 ^ 2 * (β / a) ^ 2 * Real.log m'
          ≤ 800 ^ 2 * (β / a) ^ 2 * (c2 * (a / β) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 640000 * c2 := by field_simp; ring
        _ = 64 / 100000 := by dsimp only [c2]; norm_num
    have h4lβ_le1 : 4 * l * β ≤ 1 := by
      have hsq : (4 * l * β) ^ 2 ≤ 1 ^ 2 := by
        calc (4 * l * β) ^ 2 = 16 * (l * β) ^ 2 := by ring
          _ ≤ 16 * (64 / 100000) := by linarith
          _ ≤ 1 ^ 2 := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hexp4_le : Real.exp (4 * l * β) ≤ 3 :=
      (Real.exp_le_exp.mpr h4lβ_le1).trans (by linarith [Real.exp_one_lt_d9])
    calc 12 * (l * β) ^ 2 * Real.exp (4 * l * β)
        ≤ 12 * (64 / 100000) * 3 := mul_le_mul (by linarith) hexp4_le (Real.exp_pos _).le
          (by positivity)
      _ ≤ 1 / 8 := by norm_num
  have hlog_bd : l⁻¹ * Real.log m' ≤ (a * Real.sqrt (Real.log m')) / 800 := by
    have hs := Real.mul_self_sqrt hlogm'_pos.le
    refine le_of_eq ?_
    calc l⁻¹ * Real.log m'
        = (a / (800 * Real.sqrt (Real.log m'))) *
            (Real.sqrt (Real.log m') * Real.sqrt (Real.log m')) := by
          dsimp only [l]; rw [inv_div, hs]
      _ = (a * Real.sqrt (Real.log m')) / 800 := by field_simp
  let ε : ℝ := min (a / 4) ((a * Real.sqrt (Real.log m')) / (3200 * m'))
  have hε_pos : 0 < ε := lt_min (by linarith)
    (div_pos (mul_pos ha_pos (Real.sqrt_pos.mpr hlogm'_pos)) (by positivity))
  have hex_finset (p : Fin m') : ∃ s : Finset ι,
      ‖z' (idx p)‖ ^ 2 - ∑ i ∈ s, z' (idx p) i ^ 2 ≤ ε ^ 2 := by
    have hhas : HasSum (fun i : ι ↦ z' (idx p) i ^ 2) (‖z' (idx p)‖ ^ 2) := by
      rw [← tsum_sq_lp (z' (idx p))]
      exact (summable_sq_lp (z' (idx p))).hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨s, hs⟩ := hhas (ε ^ 2) (sq_pos_of_pos hε_pos)
    refine ⟨s, ?_⟩
    have h1 := hs s Subset.rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  choose s_of hs_of using hex_finset
  let I : Finset ι := Finset.univ.biUnion s_of
  let u : Fin m' → lp (fun _ : ι ↦ ℝ) 2 :=
    fun p ↦ ∑ i ∈ I, z' (idx p) i • lp.single (E := fun _ : ι ↦ ℝ) 2 i (1 : ℝ)
  have hu_apply (p : Fin m') (j : ι) : u p j = if j ∈ I then z' (idx p) j else 0 := by
    simp only [u, lp_finset_sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · rw [lp.single_apply_self, mul_one]
      · intro k _ hkj; rw [lp.single_apply_ne _ _ _ hkj.symm, mul_zero]
      · intro h; exact absurd hj h
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hne : j ≠ k := by rintro rfl; exact hj hk
        rw [lp.single_apply_ne _ _ _ hne, mul_zero]
  have hu_err (p : Fin m') : ‖z' (idx p) - u p‖ ≤ ε := by
    refine le_of_sq_le_sq ?_ hε_pos.le
    rw [← tsum_sq_lp (z' (idx p) - u p)]
    have hsub_sum : ∑' i : ι, (z' (idx p) - u p) i ^ 2 =
        ∑' i : ι, z' (idx p) i ^ 2 - ∑ i ∈ I, z' (idx p) i ^ 2 := by
      have hsplit := (summable_sq_lp (z' (idx p))).sum_add_tsum_compl (s := I)
      have hcompl_eq : (∑' i : ↥((I : Set ι)ᶜ), z' (idx p) i.1 ^ 2) =
          ∑' i : ι, (z' (idx p) - u p) i ^ 2 := by
        rw [← tsum_subtype_eq_of_support_subset (s := ((I : Set ι)ᶜ))
          (f := fun i ↦ (z' (idx p) - u p) i ^ 2) (fun i hi ↦ by
            simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hi ⊢
            intro hiI; apply hi
            simp only [lp.coeFn_sub, Pi.sub_apply, hu_apply p i, hiI, ↓reduceIte, sub_self,
              zero_pow two_ne_zero])]
        refine tsum_congr fun i ↦ ?_
        have hiI : i.1 ∉ I := i.2
        simp only [lp.coeFn_sub, Pi.sub_apply, hu_apply p i.1, hiI, ↓reduceIte, sub_zero]
      rw [← hsplit, ← hcompl_eq, add_sub_cancel_left]
    rw [hsub_sum, tsum_sq_lp (z' (idx p))]
    have hI_ge : ∑ i ∈ s_of p, z' (idx p) i ^ 2 ≤ ∑ i ∈ I, z' (idx p) i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem s_of (Finset.mem_univ p))
        fun _ _ _ ↦ sq_nonneg _
    linarith [hs_of p]
  let d : ℕ := I.card
  let e : Fin d ≃ I := I.equivFin.symm
  let w : Fin m' → Fin d → ℝ := fun p k ↦ z' (idx p) (e k).1
  have hw_inf : ∀ p : Fin m', ∀ k : Fin d, |w p k| ≤ β := fun p k ↦ hz'_inf (idx p) (e k).1
  have hw_dist : ∀ p q : Fin m', euclideanDist d (w p) (w q) = ‖u p - u q‖ := fun p q ↦ by
    rw [euclideanDist_def, ← Real.sqrt_sq (norm_nonneg (u p - u q))]
    congr 1
    rw [← tsum_sq_lp (u p - u q)]
    have htsum : ∑' i : ι, (u p - u q) i ^ 2 = ∑ i ∈ I, (z' (idx p) i - z' (idx q) i) ^ 2 := by
      rw [tsum_eq_sum (s := I) fun i hi ↦ by
        simp only [lp.coeFn_sub, Pi.sub_apply, hu_apply, hi, ↓reduceIte, sub_zero,
          zero_pow two_ne_zero]]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, hu_apply, hi, ↓reduceIte]
    rw [htsum, ← Finset.sum_coe_sort I]
    exact Fintype.sum_equiv e (fun k ↦ (w p k - w q k) ^ 2)
      (fun i ↦ (z' (idx p) i.1 - z' (idx q) i.1) ^ 2) fun _ ↦ rfl
  have hw_sep : ∀ p q : Fin m', p ≠ q → a / 2 ≤ euclideanDist d (w p) (w q) := fun p q hpq ↦ by
    rw [hw_dist p q]
    have hidx_ne : idx p ≠ idx q := fun h ↦
      hpq (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    have hdz : a ≤ ‖z' (idx p) - z' (idx q)‖ := by
      rw [← dist_eq_norm]; exact hz'_sep (idx p) (idx q) hidx_ne
    have htri : ‖z' (idx p) - z' (idx q)‖ ≤
        ‖z' (idx p) - u p‖ + ‖u p - u q‖ + ‖u q - z' (idx q)‖ := by
      have h1 := norm_add_le (z' (idx p) - u p) (u p - u q)
      have h2 := norm_add_le (z' (idx p) - u q) (u q - z' (idx q))
      rw [sub_add_sub_cancel] at h1 h2
      linarith
    have hp_le : ‖z' (idx p) - u p‖ ≤ a / 4 := (hu_err p).trans (min_le_left _ _)
    have hq_le : ‖u q - z' (idx q)‖ ≤ a / 4 := by
      rw [norm_sub_rev]; exact (hu_err q).trans (min_le_left _ _)
    linarith
  have hpi_lb := rademacher_pi_sudakov_minoration hm'_ge2 ha_pos hl_pos w hw_sep hw_inf
    hlβ hlog_bd
  have hne' : (Finset.univ : Finset (Fin m')).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hpi_eq_u :
      (∫ ε : Fin d → ℝ, (Finset.univ.sup' hne' fun p ↦ ∑ k : Fin d, w p k * ε k)
          ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) =
        ∫ ω : RademacherSeq ι, Finset.univ.sup' hne' (fun p ↦ bernoulliRV (u p) ω)
          ∂(rademacherSeqMeasure ι) := by
    let φ1 : RademacherSeq ι → (I → ℝ) := fun ω i ↦ ω i.1
    let φ2 : (I → ℝ) → (Fin d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e.symm
    have hmp1 : MeasurePreserving φ1 (rademacherSeqMeasure ι)
        (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure) :=
      measurePreserving_rademacherSeq_restrict I
    have hmp2 : MeasurePreserving φ2 (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure)
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) :=
      measurePreserving_piCongrLeft (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) e.symm
    have hmp := hmp2.comp hmp1
    have hcont : Continuous (fun ε : Fin d → ℝ ↦
        Finset.univ.sup' hne' fun p ↦ ∑ k : Fin d, w p k * ε k) :=
      Continuous.finset_sup'_apply hne' fun p _ ↦ by fun_prop
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
    have hae_u : ∀ᵐ ω ∂(rademacherSeqMeasure ι), ∀ p : Fin m',
        bernoulliRV (u p) ω = ∑ i ∈ I, z' (idx p) i * ω i :=
      ae_all_iff.mpr fun p ↦ bernoulliRV_finset_sum_ae I (z' (idx p))
    refine integral_congr_ae ?_
    filter_upwards [hae_u] with ω hω
    refine Finset.sup'_congr hne' rfl fun p _ ↦ ?_
    rw [hω p, ← Finset.sum_coe_sort I]
    refine (Fintype.sum_equiv e.symm (fun i ↦ z' (idx p) i.1 * ω i.1)
      (fun k ↦ w p k * (φ2 ∘ φ1) ω k) fun i ↦ ?_).symm
    have hφ2 : (φ2 ∘ φ1) ω (e.symm i) = ω i.1 := by
      dsimp only [Function.comp_apply, φ2, φ1]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp only [w, e.apply_symm_apply, hφ2]
  have hi_u : Integrable (fun ω ↦ Finset.univ.sup' hne' fun p ↦ bernoulliRV (u p) ω)
      (rademacherSeqMeasure ι) :=
    integrable_finset_sup'_of_integrable Finset.univ hne' (fun p ω ↦ bernoulliRV (u p) ω)
      fun p _ ↦ integrable_bernoulliRV (u p)
  have hi_z' : Integrable (fun ω ↦ Finset.univ.sup' hne' fun p ↦ bernoulliRV (z' (idx p)) ω)
      (rademacherSeqMeasure ι) :=
    integrable_finset_sup'_of_integrable Finset.univ hne'
      (fun p ω ↦ bernoulliRV (z' (idx p)) ω) fun p _ ↦ integrable_bernoulliRV (z' (idx p))
  have hcomp_uz :
      (∫ ω, Finset.univ.sup' hne' (fun p ↦ bernoulliRV (u p) ω) ∂(rademacherSeqMeasure ι)) -
        (∫ ω, Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω)
          ∂(rademacherSeqMeasure ι)) ≤
        (a * Real.sqrt (Real.log m')) / 3200 := by
    have hi_sub (p : Fin m') : Integrable (fun ω ↦ |bernoulliRV (u p - z' (idx p)) ω|)
        (rademacherSeqMeasure ι) := (integrable_bernoulliRV _).abs
    have hae_diff : (fun ω ↦ Finset.univ.sup' hne' (fun p ↦ bernoulliRV (u p) ω) -
        Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω)) ≤ᵐ[rademacherSeqMeasure ι]
        fun ω ↦ ∑ p : Fin m', |bernoulliRV (u p - z' (idx p)) ω| := by
      have hae_sub : ∀ᵐ ω ∂(rademacherSeqMeasure ι), ∀ p : Fin m',
          bernoulliRV (u p - z' (idx p)) ω = bernoulliRV (u p) ω - bernoulliRV (z' (idx p)) ω :=
        ae_all_iff.mpr fun p ↦ bernoulliRV_sub_ae (u p) (z' (idx p))
      filter_upwards [hae_sub] with ω hω
      obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' hne' fun p ↦ bernoulliRV (u p) ω
      rw [hq₀]
      have hle : bernoulliRV (u q₀) ω -
          Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω) ≤
          bernoulliRV (u q₀) ω - bernoulliRV (z' (idx q₀)) ω :=
        sub_le_sub_left (Finset.le_sup' (fun p ↦ bernoulliRV (z' (idx p)) ω) (Finset.mem_univ q₀)) _
      refine hle.trans ?_
      rw [← hω q₀]
      exact (le_abs_self _).trans (Finset.single_le_sum
        (f := fun p ↦ |bernoulliRV (u p - z' (idx p)) ω|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q₀))
    calc (∫ ω, Finset.univ.sup' hne' (fun p ↦ bernoulliRV (u p) ω) ∂(rademacherSeqMeasure ι)) -
          (∫ ω, Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω)
            ∂(rademacherSeqMeasure ι))
        = ∫ ω, (Finset.univ.sup' hne' (fun p ↦ bernoulliRV (u p) ω) -
            Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω))
            ∂(rademacherSeqMeasure ι) := (integral_sub hi_u hi_z').symm
      _ ≤ ∫ ω, (∑ p : Fin m', |bernoulliRV (u p - z' (idx p)) ω|) ∂(rademacherSeqMeasure ι) :=
          integral_mono_ae (hi_u.sub hi_z') (integrable_finsetSum Finset.univ fun p _ ↦ hi_sub p)
            hae_diff
      _ = ∑ p : Fin m', ∫ ω, |bernoulliRV (u p - z' (idx p)) ω| ∂(rademacherSeqMeasure ι) :=
          integral_finsetSum Finset.univ fun p _ ↦ hi_sub p
      _ ≤ ∑ _ : Fin m', ε := Finset.sum_le_sum fun p _ ↦
          (integral_abs_bernoulliRV_le_norm (u p - z' (idx p))).trans
            (by rw [norm_sub_rev]; exact hu_err p)
      _ = (m' : ℝ) * ε := by simp
      _ ≤ (m' : ℝ) * ((a * Real.sqrt (Real.log m')) / (3200 * m')) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hm'_pos.le
      _ = (a * Real.sqrt (Real.log m')) / 3200 := by field_simp
  have hz'_mono :
      (∫ ω, Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω)
          ∂(rademacherSeqMeasure ι)) ≤
        ∫ ω, Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω) ∂(rademacherSeqMeasure ι) := by
    have hae_z' : ∀ᵐ ω ∂(rademacherSeqMeasure ι), ∀ p : Fin m,
        bernoulliRV (z' p) ω = bernoulliRV (z p) ω - bernoulliRV (z p₀) ω :=
      ae_all_iff.mpr fun p ↦ bernoulliRV_sub_ae (z p) (z p₀)
    have hae_le :
        (fun ω ↦ Finset.univ.sup' hne' (fun p ↦ bernoulliRV (z' (idx p)) ω))
          ≤ᵐ[rademacherSeqMeasure ι]
          fun ω ↦ Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω) - bernoulliRV (z p₀) ω := by
      filter_upwards [hae_z'] with ω hω
      refine Finset.sup'_le hne' _ fun p _ ↦ ?_
      rw [hω (idx p)]
      exact sub_le_sub_right
        (Finset.le_sup' (fun q ↦ bernoulliRV (z q) ω) (Finset.mem_univ (idx p))) _
    have hi_z : Integrable (fun ω ↦ Finset.univ.sup' hne fun p ↦ bernoulliRV (z p) ω)
        (rademacherSeqMeasure ι) :=
      integrable_finset_sup'_of_integrable Finset.univ hne (fun p ω ↦ bernoulliRV (z p) ω)
        fun p _ ↦ integrable_bernoulliRV (z p)
    refine (integral_mono_ae hi_z' (hi_z.sub (integrable_bernoulliRV (z p₀))) hae_le).trans_eq ?_
    simp_rw [Pi.sub_apply]
    rw [integral_sub hi_z (integrable_bernoulliRV (z p₀)), integral_bernoulliRV, sub_zero]
  have hfinal_m' : (a * Real.sqrt (Real.log m')) / 3200 ≤
      ∫ ω, Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω) ∂(rademacherSeqMeasure ι) := by
    linarith
  have hconst_final : (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
      (a * Real.sqrt (Real.log m')) / 3200 := by
    have hmul : min (a * Real.sqrt (Real.log m)) ((1 / 50000 : ℝ) * (a ^ 2 / β)) ≤
        a * Real.sqrt (Real.log m') := by
      have := mul_le_mul_of_nonneg_left hsqrt_lb ha_pos.le
      rwa [mul_min_of_nonneg _ _ ha_pos.le, show a * ((1 / 50000 : ℝ) * (a / β)) =
        (1 / 50000 : ℝ) * (a ^ 2 / β) by ring] at this
    have hmin_50k : (1 / 50000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
        min (a * Real.sqrt (Real.log m)) ((1 / 50000 : ℝ) * (a ^ 2 / β)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact min_le_min (mul_le_of_le_one_left (mul_nonneg ha_pos.le (Real.sqrt_nonneg _))
        (by norm_num)) le_rfl
    calc (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β)
        = (1 / 3200 : ℝ) * ((1 / 50000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β)) := by
          ring
      _ ≤ (1 / 3200 : ℝ) * (a * Real.sqrt (Real.log m')) :=
          mul_le_mul_of_nonneg_left (hmin_50k.trans hmul) (by norm_num)
      _ = (a * Real.sqrt (Real.log m')) / 3200 := by ring
  exact hconst_final.trans hfinal_m'

/-- **Bernoulli Sudakov Minoration** for `Fin m`-indexed points in `ℓ²(Λ)`: if
`a ≤ dist (z p) (z q)` (`p ≠ q`) and `∀ i, |z p i - z q i| ≤ β`, then
`bernoulliSudakovConst * min (a * √(log m)) (a² / β) ≤ 𝔼[sup'_p X_{z p}]`. -/
theorem finset_bernoulli_sudakov_minoration {ι : Type*} [Countable ι] {m : ℕ} (hm : 1 ≤ m)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (z : Fin m → lp (fun _ : ι ↦ ℝ) 2)
    (hsep : ∀ p q : Fin m, p ≠ q → a ≤ dist (z p) (z q))
    (hinf : ∀ p q : Fin m, ∀ i : ι, |z p i - z q i| ≤ β) :
    bernoulliSudakovConst * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
      ∫ ω, Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun p ↦ bernoulliRV (z p) ω)
        ∂(rademacherSeqMeasure ι) := by
  have hmin_nn : 0 ≤ min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) :=
    le_min (mul_nonneg ha (Real.sqrt_nonneg _)) (by positivity)
  have hc_le : bernoulliSudakovConst ≤ (1 / 160000000 : ℝ) := by
    rw [bernoulliSudakovConst_def]; norm_num
  exact (mul_le_mul_of_nonneg_right hc_le hmin_nn).trans
    (finset_bernoulli_sudakov_minoration_strong hm ha hβ z hsep hinf)

/-- **Bernoulli Sudakov Minoration** on a finite subset `F ⊆ ℓ²(Λ)`: if `F` is `a`-separated in
`ℓ²` and has `ℓ∞`-diameter at most `β`, then
`bernoulliSudakovConst * min (a * √(log F.card)) (a² / β) ≤ finsetBernoulliSup F`. -/
theorem finsetBernoulliSup_ge_of_separated {ι : Type*} [Countable ι]
    (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β)
    (hsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → a ≤ dist s t)
    (hinf : ∀ s ∈ F, ∀ t ∈ F, ∀ i : ι, |s i - t i| ≤ β) :
    bernoulliSudakovConst * min (a * Real.sqrt (Real.log F.card)) (a ^ 2 / β) ≤
      finsetBernoulliSup F := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero,
      finsetBernoulliSup_empty]
    exact mul_nonpos_of_nonneg_of_nonpos bernoulliSudakovConst_pos.le (min_le_left _ _)
  let z : Fin F.card → lp (fun _ : ι ↦ ℝ) 2 := fun p ↦ (F.equivFin.symm p).1
  have hm : 1 ≤ F.card := Finset.card_pos.mpr hF
  have hsud := finset_bernoulli_sudakov_minoration hm ha hβ z
    (fun p q hpq ↦ hsep _ (F.equivFin.symm p).2 _ (F.equivFin.symm q).2
      fun h ↦ hpq (F.equivFin.symm.injective (Subtype.ext h)))
    (fun p q i ↦ hinf _ (F.equivFin.symm p).2 _ (F.equivFin.symm q).2 i)
  refine hsud.trans_eq ?_
  rw [finsetBernoulliSup_def, dite_eq_left hF]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ le_antisymm ?_ ?_)
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    exact Finset.le_sup' (fun t ↦ bernoulliRV t ω) (F.equivFin.symm p).2
  · refine Finset.sup'_le hF _ fun t ht ↦ ?_
    have hmem := Finset.le_sup' (fun p ↦ bernoulliRV (z p) ω) (Finset.mem_univ (F.equivFin ⟨t, ht⟩))
    rwa [show z (F.equivFin ⟨t, ht⟩) = t from by dsimp only [z]; simp] at hmem

/-- **Bernoulli Sudakov Minoration** for `T ⊆ ℓ²(Λ)` with finite `ennrealBernoulliSup T`: any `m`
points in `T` at pairwise `ℓ²`-distance `≥ a` and `ℓ∞`-distance `≤ β` force
`bernoulliSudakovConst * min (a * √(log m)) (a² / β) ≤ bernoulliSup T`. -/
theorem bernoulliSup_ge_of_separated {ι : Type*} [Countable ι]
    {T : Set (lp (fun _ : ι ↦ ℝ) 2)} (hfin : ennrealBernoulliSup T ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β)
    (z : Fin m → lp (fun _ : ι ↦ ℝ) 2) (hzT : ∀ p : Fin m, z p ∈ T)
    (hsep : ∀ p q : Fin m, p ≠ q → a ≤ dist (z p) (z q))
    (hinf : ∀ p q : Fin m, ∀ i : ι, |z p i - z q i| ≤ β) :
    bernoulliSudakovConst * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
      bernoulliSup T := by
  classical
  have hsud := finset_bernoulli_sudakov_minoration hm ha hβ z hsep hinf
  let F : Finset (lp (fun _ : ι ↦ ℝ) 2) := Finset.univ.image z
  have hFT : (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T := by
    rintro x hx; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hzT p
  have hle_F : ∫ ω, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun p ↦ bernoulliRV (z p) ω) ∂(rademacherSeqMeasure ι) ≤ finsetBernoulliSup F := by
    rw [finsetBernoulliSup_def, dite_eq_left (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩ |>.image z)]
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    exact (Finset.sup'_image _ fun t ↦ bernoulliRV t ω).symm
  exact (hsud.trans hle_F).trans (finsetBernoulliSup_le_bernoulliSup hfin hFT)

end SudakovMinoration

/-! ### 4. Bernoulli Growth Condition on `ℓ²(Λ)` -/

section BernoulliGrowth

/-- **Bernoulli Growth Condition**: given centers `z : Fin m → ℓ²(Λ)` (`m ≥ 1`) with
`a ≤ dist (z p) (z q)` (`p ≠ q`) and `‖z p‖_∞ ≤ β`, and nonempty sets `H p ⊆ closedBall (z p) σ`
whose union has finite Bernoulli supremum,
`c_s * min(a * √(log m), a² / β) - C_s * σ * √(log m) + inf'_p b(H p) ≤ b(⋃ p, H p)`. -/
theorem bernoulli_growth {ι : Type*} [Countable ι] {m : ℕ} (hm : 1 ≤ m)
    {a β σ : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (hσ : 0 ≤ σ)
    (z : Fin m → lp (fun _ : ι ↦ ℝ) 2)
    (hsep : ∀ p q : Fin m, p ≠ q → a ≤ dist (z p) (z q))
    (hinf : ∀ p : Fin m, ∀ i : ι, |z p i| ≤ β)
    (H : Fin m → Set (lp (fun _ : ι ↦ ℝ) 2))
    (hHne : ∀ p : Fin m, (H p).Nonempty)
    (hHball : ∀ p : Fin m, H p ⊆ Metric.closedBall (z p) σ)
    (hfin : ennrealBernoulliSup (⋃ p : Fin m, H p) ≠ ⊤) :
    bernoulliSudakovConst * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) -
        bernoulliGrowthConst * σ * Real.sqrt (Real.log m) +
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun p ↦ bernoulliSup (H p)) ≤
      bernoulliSup (⋃ p : Fin m, H p) := by
  classical
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  by_cases hm2 : m < 2
  · have hm1 : m = 1 := by omega
    subst hm1
    simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero,
      show min (0 : ℝ) (a ^ 2 / β) = 0 from min_eq_left (by positivity), sub_zero, zero_add]
    have hinf_le := Finset.inf'_le (fun p : Fin 1 ↦ bernoulliSup (H p)) (Finset.mem_univ 0)
    exact hinf_le.trans (bernoulliSup_mono (Set.subset_iUnion H 0) hfin)
  have hm_ge2 : 2 ≤ m := by omega
  have hsud_half : bernoulliSudakovConst * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
      ∫ ω, Finset.univ.sup' hne (fun p ↦ bernoulliRV (z p) ω) ∂(rademacherSeqMeasure ι) := by
    have hz_diff : ∀ p q : Fin m, ∀ i : ι, |z p i - z q i| ≤ 2 * β := fun p q i ↦
      (abs_sub _ _).trans (by linarith [hinf p i, hinf q i])
    have hsud := finset_bernoulli_sudakov_minoration_strong hm ha (mul_pos zero_lt_two hβ) z
      hsep hz_diff
    have hmin_half : (1 / 2 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
        min (a * Real.sqrt (Real.log m)) (a ^ 2 / (2 * β)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact min_le_min (mul_le_of_le_one_left (mul_nonneg ha (Real.sqrt_nonneg _)) (by norm_num))
        (by rw [show a ^ 2 / (2 * β) = (1 / 2 : ℝ) * (a ^ 2 / β) by ring])
    have hmin_nn : 0 ≤ min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) :=
      le_min (mul_nonneg ha (Real.sqrt_nonneg _)) (by positivity)
    have hc_le : bernoulliSudakovConst * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) ≤
        (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / (2 * β)) := by
      calc bernoulliSudakovConst * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β)
          = (1 / 640000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / β) := by
            rw [bernoulliSudakovConst_def]
        _ ≤ (1 / 160000000 : ℝ) * ((1 / 2 : ℝ) *
            min (a * Real.sqrt (Real.log m)) (a ^ 2 / β)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by norm_num) hmin_nn
        _ ≤ (1 / 160000000 : ℝ) * min (a * Real.sqrt (Real.log m)) (a ^ 2 / (2 * β)) :=
            mul_le_mul_of_nonneg_left hmin_half (by norm_num)
    exact hc_le.trans hsud
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hHfin (p : Fin m) : ennrealBernoulliSup (H p) ≠ ⊤ := fun htop ↦ hfin <|
    top_unique (htop ▸ ennrealBernoulliSup_mono (Set.subset_iUnion H p))
  choose F hF_ne hF_sub hF_gt using
    fun p : Fin m ↦ exists_nonempty_finset_bernoulliSup_gt (hHne p) (hHfin p) hε
  let U : Finset (lp (fun _ : ι ↦ ℝ) 2) := Finset.univ.biUnion F
  have hU_ne : U.Nonempty :=
    (hF_ne ⟨0, hm⟩).mono (Finset.subset_biUnion_of_mem F (Finset.mem_univ _))
  have hU_sub : (U : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ ⋃ p : Fin m, H p := by
    intro t ht
    obtain ⟨p, _, htp⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht)
    exact Set.mem_iUnion.mpr ⟨p, hF_sub p htp⟩
  have hU_le : finsetBernoulliSup U ≤ bernoulliSup (⋃ p : Fin m, H p) :=
    finsetBernoulliSup_le_bernoulliSup hfin hU_sub
  let μ := rademacherSeqMeasure ι
  have hZ_sup_int : Integrable (fun ω ↦ Finset.univ.sup' hne fun p ↦ bernoulliRV (z p) ω) μ :=
    integrable_finset_sup'_of_integrable Finset.univ hne (fun p ω ↦ bernoulliRV (z p) ω)
      fun p _ ↦ integrable_bernoulliRV (z p)
  have hU_sup_int : Integrable (fun ω ↦ U.sup' hU_ne fun t ↦ bernoulliRV t ω) μ :=
    integrable_finset_sup'_of_integrable U hU_ne (fun t ω ↦ bernoulliRV t ω)
      fun t _ ↦ integrable_bernoulliRV t
  let B (p : Fin m) := {t : lp (fun _ : ι ↦ ℝ) 2 // t ∈ F p}
  have hB_count (p : Fin m) : Countable (B p) := Finite.to_countable
  have hB_ne (p : Fin m) : Nonempty (B p) := ⟨⟨(hF_ne p).choose, (hF_ne p).choose_spec⟩⟩
  let S (p : Fin m) (ω : RademacherSeq ι) : ℝ :=
    ⨆ t : B p, ((0 : ℝ) + bernoulliRV (t.1 - z p) ω)
  have hS_eq (p : Fin m) : S p =ᵐ[μ]
      fun ω ↦ (F p).sup' (hF_ne p) (fun t ↦ bernoulliRV t ω) - bernoulliRV (z p) ω := by
    have hae : ∀ᵐ ω ∂μ, ∀ t ∈ F p,
        bernoulliRV (t - z p) ω = bernoulliRV t ω - bernoulliRV (z p) ω :=
      (ae_ball_iff (F p).countable_toSet).mpr fun t _ ↦ bernoulliRV_sub_ae t (z p)
    filter_upwards [hae] with ω hω
    have hbdd : BddAbove (Set.range fun t : B p ↦ (0 : ℝ) + bernoulliRV (t.1 - z p) ω) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm (ciSup_le fun ⟨t, ht⟩ ↦ ?_)
      (sub_le_iff_le_add.mpr (Finset.sup'_le (hF_ne p) _ fun t ht ↦ ?_))
    · rw [zero_add, hω t ht]
      exact sub_le_sub_right (Finset.le_sup' (fun s ↦ bernoulliRV s ω) ht) _
    · have hle := le_ciSup hbdd ⟨t, ht⟩
      dsimp only at hle; rw [zero_add, hω t ht] at hle; linarith
  have hS_int_eq (p : Fin m) : ∫ ω, S p ω ∂μ = finsetBernoulliSup (F p) := by
    have hiF : Integrable (fun ω ↦ (F p).sup' (hF_ne p) fun t ↦ bernoulliRV t ω) μ :=
      integrable_finset_sup'_of_integrable (F p) (hF_ne p) (fun t ω ↦ bernoulliRV t ω)
        fun t _ ↦ integrable_bernoulliRV t
    rw [integral_congr_ae (hS_eq p), integral_sub hiF (integrable_bernoulliRV (z p)),
      integral_bernoulliRV, sub_zero, finsetBernoulliSup_def, dite_eq_left (hF_ne p)]
  have hS_bdd (p : Fin m) : ∀ᵐ ω ∂μ,
      BddAbove (Set.range fun t : B p ↦ (0 : ℝ) + bernoulliRV (t.1 - z p) ω) :=
    ae_of_all _ fun _ ↦ (Set.finite_range _).bddAbove
  have hz_ball (p : Fin m) (t : B p) : ‖t.1 - z p‖ ≤ σ := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp (hHball p (hF_sub p t.2))
  have hS_conc (p : Fin m) := bernoulli_iSup_concentration (B := B p) (fun _ ↦ (0 : ℝ))
    (fun t ↦ t.1 - z p) (hS_bdd p) hσ (hz_ball p)
  let Z (p : Fin m) (ω : RademacherSeq ι) : ℝ := finsetBernoulliSup (F p) - S p ω
  have hZ_meas (p : Fin m) : Measurable (Z p) :=
    measurable_const.sub (measurable_iSup_add_bernoulliRV (B := B p) (fun _ ↦ 0) fun t ↦ t.1 - z p)
  have hZ_int_le : ∫ ω, Finset.univ.sup' hne (fun p ↦ max (Z p ω) 0) ∂μ ≤
      bernoulliGrowthConst * σ * Real.sqrt (Real.log m) := by
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · have hS0 (p : Fin m) (ω : RademacherSeq ι) : S p ω = 0 := by
        dsimp only [S]
        have hz0 (t : B p) : t.1 - z p = 0 := norm_le_zero_iff.mp (hz_ball p t)
        simp_rw [hz0, bernoulliRV_zero, add_zero, ciSup_const]
      have hZ0 (p : Fin m) (ω : RademacherSeq ι) : Z p ω = 0 := by
        have hF0 : finsetBernoulliSup (F p) = 0 := by
          rw [← hS_int_eq p]; simp_rw [hS0 p]; simp
        dsimp only [Z]; rw [hF0, hS0 p, sub_zero]
      simp_rw [hZ0, max_self, Finset.sup'_const, integral_zero, mul_zero, zero_mul, le_rfl]
    · have htail (p : Fin m) (u : ℝ) (hu : 0 < u) :
          μ.real {ω | u ≤ Z p ω} ≤ 2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2)) := by
        have hsub : {ω | u ≤ Z p ω} ⊆ {ω | u ≤ |S p ω - ∫ y, S p y ∂μ|} := fun ω hω ↦ by
          dsimp only [Z, Set.mem_ofPred_eq] at hω ⊢
          rw [hS_int_eq p, abs_sub_comm]
          exact hω.trans (le_abs_self _)
        exact (measureReal_mono hsub).trans ((hS_conc p).2.2 hσ_pos u hu.le)
      have hcard : 2 ≤ Fintype.card (Fin m) := by simpa using hm_ge2
      have hlayer := (integral_sup'_posPart_le_of_gaussian_tail hcard hZ_meas bernoulliConcConst_pos
        hσ_pos htail).2
      have hconst_eq :
          3 * Real.sqrt bernoulliConcConst * σ * Real.sqrt (Real.log (Fintype.card (Fin m))) =
            bernoulliGrowthConst * σ * Real.sqrt (Real.log m) := by
        rw [bernoulliGrowthConst_def, bernoulliCopyConst_def, Fintype.card_fin]
      exact hlayer.trans_eq hconst_eq
  have hmaxZ_int : Integrable (fun ω ↦ Finset.univ.sup' hne fun p ↦ max (Z p ω) 0) μ :=
    integrable_finset_sup'_of_integrable Finset.univ hne (fun p ω ↦ max (Z p ω) 0)
      fun p _ ↦ ((integrable_const _).sub (hS_conc p).1).sup (integrable_const 0)
  let infF : ℝ := Finset.univ.inf' hne fun p ↦ finsetBernoulliSup (F p)
  have hinf_lb : Finset.univ.inf' hne (fun p ↦ bernoulliSup (H p)) - ε ≤ infF :=
    Finset.le_inf' hne _ fun p _ ↦ by
      have hp := Finset.inf'_le (fun q ↦ bernoulliSup (H q)) (Finset.mem_univ p)
      linarith [hF_gt p]
  have hae_pt : (fun ω ↦ infF + Finset.univ.sup' hne fun p ↦ bernoulliRV (z p) ω) ≤ᵐ[μ]
      fun ω ↦ U.sup' hU_ne (fun t ↦ bernoulliRV t ω) +
        Finset.univ.sup' hne (fun p ↦ max (Z p ω) 0) := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ p : Fin m,
        S p ω = (F p).sup' (hF_ne p) (fun t ↦ bernoulliRV t ω) - bernoulliRV (z p) ω :=
      ae_all_iff.mpr fun p ↦ hS_eq p
    filter_upwards [hae_all] with ω hω
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' hne fun p ↦ bernoulliRV (z p) ω
    rw [hp₀]
    have hinf_p : infF ≤ finsetBernoulliSup (F p₀) :=
      Finset.inf'_le (fun p ↦ finsetBernoulliSup (F p)) (Finset.mem_univ p₀)
    have hFp_U : (F p₀).sup' (hF_ne p₀) (fun t ↦ bernoulliRV t ω) ≤
        U.sup' hU_ne (fun t ↦ bernoulliRV t ω) :=
      Finset.sup'_le (hF_ne p₀) _ fun t ht ↦ Finset.le_sup' (fun s ↦ bernoulliRV s ω)
        (Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀, ht⟩)
    have hZp_le : Z p₀ ω ≤ Finset.univ.sup' hne (fun p ↦ max (Z p ω) 0) :=
      (le_max_left _ _).trans (Finset.le_sup' (fun p ↦ max (Z p ω) 0) (Finset.mem_univ p₀))
    have hS_p0 : S p₀ ω = (F p₀).sup' (hF_ne p₀) (fun t ↦ bernoulliRV t ω) - bernoulliRV (z p₀) ω :=
      hω p₀
    dsimp only [Z] at hZp_le
    linarith
  have hint_mono := integral_mono_ae ((integrable_const infF).add hZ_sup_int)
    (hU_sup_int.add hmaxZ_int) hae_pt
  simp_rw [Pi.add_apply] at hint_mono
  rw [integral_add (integrable_const _) hZ_sup_int, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_add hU_sup_int hmaxZ_int] at hint_mono
  have hU_int_eq : ∫ ω, U.sup' hU_ne (fun t ↦ bernoulliRV t ω) ∂μ = finsetBernoulliSup U := by
    rw [finsetBernoulliSup_def, dite_eq_left hU_ne]
  linarith [hU_int_eq]

end BernoulliGrowth

/-! ### 5. Sharpness Counterexamples on `ℓ²(ℕ)` -/

section Witnesses

/-- Sharpness witness showing separation is indispensable in `finset_bernoulli_sudakov_minoration`:
for identical points `z _ = 0` (`m = 2`, `a = 1`, `β = 1`), the expected supremum is `0`, strictly
below `bernoulliSudakovConst * min (√(log 2)) 1`. -/
theorem not_bernoulli_sudakov_without_separation :
    let z : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ 0
    (∀ p q : Fin 2, ∀ i : ℕ, |z p i - z q i| ≤ 1) ∧
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun p ↦ bernoulliRV (z p) ω)
          ∂(rademacherSeqMeasure ℕ) <
        bernoulliSudakovConst * min (1 * Real.sqrt (Real.log (2 : ℕ))) ((1 : ℝ) ^ 2 / 1) := by
  dsimp only
  refine ⟨fun _ _ _ ↦ by simp, ?_⟩
  have hzero : ∫ ω, Finset.univ.sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
      (fun _ : Fin 2 ↦ bernoulliRV (0 : lp (fun _ : ℕ ↦ ℝ) 2) ω)
      ∂(rademacherSeqMeasure ℕ) = 0 := by
    simp [bernoulliRV_zero]
  rw [hzero]
  exact mul_pos bernoulliSudakovConst_pos
    (lt_min (mul_pos zero_lt_one (Real.sqrt_pos.mpr (Real.log_pos (by norm_num)))) (by norm_num))

/-- Sharpness witness showing the `a² / β` cap is indispensable in Bernoulli Sudakov minoration:
for orthonormal basis vectors `z p = lp.single 2 p.1 1` (`a = √2`, `β = 1`), `b ≤ 1` for all `m`,
whereas `c * √2 * √(log m) > 1` for sufficiently large `m`. -/
theorem exists_not_bernoulli_sudakov_without_sup_cap (c : ℝ) (hc : 0 < c) :
    ∃ m : ℕ, 2 ≤ m ∧
      let z : Fin m → lp (fun _ : ℕ ↦ ℝ) 2 := fun p ↦ lp.single 2 p.1 (1 : ℝ)
      (∀ p q : Fin m, p ≠ q → Real.sqrt 2 ≤ dist (z p) (z q)) ∧
        (∀ p q : Fin m, ∀ i : ℕ, |z p i - z q i| ≤ 1) ∧
        bernoulliSup (Set.range z) < c * (Real.sqrt 2 * Real.sqrt (Real.log m)) := by
  classical
  have hlim : Tendsto (fun m : ℕ ↦ c * (Real.sqrt 2 * Real.sqrt (Real.log m))) atTop atTop :=
    (((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop
        (Real.sqrt_pos.mpr zero_lt_two)).const_mul_atTop hc
  obtain ⟨m, hm1, hm2⟩ := ((hlim.eventually (eventually_gt_atTop 1)).and
    (eventually_ge_atTop 2)).exists
  refine ⟨m, hm2, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    rw [dist_eq_norm]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    let diff : lp (fun _ : ℕ ↦ ℝ) 2 :=
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 p.1 (1 : ℝ) - lp.single (E := fun _ : ℕ ↦ ℝ) 2 q.1 (1 : ℝ)
    change 2 ≤ ‖diff‖ ^ 2
    rw [← tsum_sq_lp diff]
    have hval : (p.1 : ℕ) ≠ q.1 := fun h ↦ hpq (Fin.ext h)
    have htsum : ∑' i : ℕ, diff i ^ 2 = ∑ i ∈ ({p.1, q.1} : Finset ℕ), diff i ^ 2 := by
      refine tsum_eq_sum fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [show diff i = (lp.single (E := fun _ : ℕ ↦ ℝ) 2 p.1 (1 : ℝ)) i -
            (lp.single (E := fun _ : ℕ ↦ ℝ) 2 q.1 (1 : ℝ)) i by
            dsimp only [diff]; rw [lp.coeFn_sub, Pi.sub_apply],
        lp.single_apply_ne _ _ _ hi.1, lp.single_apply_ne _ _ _ hi.2, sub_self,
        zero_pow two_ne_zero]
    rw [htsum, Finset.sum_pair hval]
    have hdiff_p : diff p.1 = 1 := by
      dsimp only [diff]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne _ _ _ hval,
        sub_zero]
    have hdiff_q : diff q.1 = -1 := by
      dsimp only [diff]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_ne _ _ _ hval.symm, lp.single_apply_self,
        zero_sub]
    rw [hdiff_p, hdiff_q]
    norm_num
  · intro p q i
    dsimp only
    by_cases hip : i = p.1 <;> by_cases hiq : i = q.1
    · subst hip; rw [hiq, sub_self, abs_zero]; norm_num
    · subst hip; rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hiq]; norm_num
    · subst hiq; rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hip]; norm_num
    · rw [lp.single_apply_ne _ _ _ hip, lp.single_apply_ne _ _ _ hiq]; norm_num
  · let z : Fin m → lp (fun _ : ℕ ↦ ℝ) 2 := fun p ↦ lp.single 2 p.1 (1 : ℝ)
    have hbd : bernoulliSup (Set.range z) ≤ 1 := by
      have hsub := (bernoulliSup_le_of_forall (T := Set.range z) zero_le_one fun F hF ↦ ?_).2
      · exact hsub
      · by_cases hFne : F.Nonempty
        · rw [finsetBernoulliSup_def, dite_eq_left hFne]
          have hae_F : ∀ᵐ ω ∂(rademacherSeqMeasure ℕ), ∀ t ∈ F, bernoulliRV t ω ≤ 1 := by
            refine (ae_ball_iff F.countable_toSet).mpr fun t ht ↦ ?_
            obtain ⟨p, rfl⟩ := hF ht
            have hsingle : z p =
                ∑ i ∈ ({p.1} : Finset ℕ), z p i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ) := by
              ext i
              simp only [z, Finset.sum_singleton, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
              by_cases hip : i = p.1
              · subst hip; rw [lp.single_apply_self, mul_one]
              · rw [lp.single_apply_ne _ _ _ hip, mul_zero]
            have hae_sum := bernoulliRV_finset_sum_ae ({p.1} : Finset ℕ) (z p)
            rw [← hsingle] at hae_sum
            filter_upwards [hae_sum, ae_abs_eval_rademacherSeq_eq_one ℕ p.1] with ω hω1 hω2
            rw [hω1, Finset.sum_singleton]
            dsimp only [z]
            rw [lp.single_apply_self, one_mul]
            exact (le_abs_self _).trans_eq hω2
          have hintF : Integrable (fun ω ↦ F.sup' hFne fun t ↦ bernoulliRV t ω)
              (rademacherSeqMeasure ℕ) :=
            integrable_finset_sup'_of_integrable F hFne (fun t ω ↦ bernoulliRV t ω)
              fun t _ ↦ integrable_bernoulliRV t
          have hae_sup : (fun ω ↦ F.sup' hFne fun t ↦ bernoulliRV t ω) ≤ᵐ[rademacherSeqMeasure ℕ]
              fun _ ↦ (1 : ℝ) := by
            filter_upwards [hae_F] with ω hω
            exact Finset.sup'_le hFne _ hω
          exact (integral_mono_ae hintF (integrable_const _) hae_sup).trans_eq
            (by rw [integral_const, probReal_univ, smul_eq_mul, mul_one])
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, finsetBernoulliSup_empty]; norm_num
    exact hbd.trans_lt hm1

end Witnesses

end PaperLib.ProbabilityTheory
