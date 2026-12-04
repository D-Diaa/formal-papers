module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.MarginalVariation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Walsh Shell Energy Bounds via Generalized Vitali Variation

This module proves the Dick–Pillichshammer upper bound on base-`b` Walsh shell energies
`QMC.walshShellEnergy` in terms of the generalized Vitali variation `QMC.generalizedVitaliVarReal`
of coordinate-subset marginals (`0 < α ≤ 1`), under standard Lean axioms.

## Main declarations

- `QMC.integral_unitCube_eq_sum_bAdicShift`: partitioning `[0, 1]^d` integrals over fine base-`b`
  shift cells `QMC.bAdicShiftPoint`.
- `QMC.walshShellEnergy_le_of_pos_of_generalizedVitaliVar`: shell energy bound
  `σ_ℓ^2(f) ≤ (((b - 1)^3 / b)^d) b^{-2α |ℓ|} V_α(f)^2` when every coordinate `ℓ j > 0`.
- `QMC.walshShellEnergy_le_of_generalizedVitaliVar`: shell energy bound for arbitrary nonzero
  `ℓ : Fin s → ℕ` in terms of the marginal generalized Vitali variation `V_α(f_u)^2` on
  `u = {j | ℓ j ≠ 0}`.
-/

public section

open scoped BigOperators ENNReal BoxIntegral
open MeasureTheory Set Filter
open PaperLib.MeasureTheory

namespace QMC

/-! ### Partitioning `[0, 1]^d` integrals over `b`-adic shift cells -/

private lemma unitCube_measurableSet_seb (s : ℕ) : MeasurableSet (unitCube s) := by
  rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma unitCube_volume_eq_one_seb (s : ℕ) :
    (volume : Measure (Fin s → ℝ)) (unitCube s) = 1 := by
  rw [unitCube_def, volume_pi_pi]; simp

private lemma halfOpenUnitCube_ae_eq_unitCube (s : ℕ) :
    (halfOpenUnitCube s : Set (Fin s → ℝ)) =ᵐ[volume] unitCube s := by
  have hsub : halfOpenUnitCube s ⊆ unitCube s := fun x hx ↦ by
    rw [halfOpenUnitCube_def, Set.mem_pi] at hx
    rw [unitCube_def, Set.mem_pi]
    intro j _; exact Set.Ico_subset_Icc_self (hx j (Set.mem_univ j))
  have hdiff_sub : unitCube s \ halfOpenUnitCube s ⊆
      ⋃ j : Fin s, Set.pi Set.univ (Function.update (fun _ : Fin s ↦ Set.Icc (0 : ℝ) 1) j {1}) := by
    intro x ⟨hcube, hnho⟩
    rw [halfOpenUnitCube_def, Set.mem_pi] at hnho
    rw [unitCube_def, Set.mem_pi] at hcube
    push Not at hnho
    rcases hnho with ⟨j, _, hj⟩
    refine Set.mem_iUnion.2 ⟨j, fun i _ ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Set.mem_singleton_iff]
      have hcc := hcube i (Set.mem_univ i)
      linarith [hcc.2, show ¬ x i < 1 from fun hlt ↦ hj ⟨hcc.1, hlt⟩]
    · simp only [Function.update_of_ne hij]
      exact hcube i (Set.mem_univ i)
  have hnull : (volume : Measure (Fin s → ℝ)) (unitCube s \ halfOpenUnitCube s) = 0 := by
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun j ↦ ?_)
    rw [volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [ae_eq_set, Set.sdiff_eq_empty.2 hsub, measure_empty]
  exact ⟨rfl, hnull⟩

private lemma continuous_bAdicShiftPoint {b d : ℕ} (m c r : Fin d → ℕ) :
    Continuous (bAdicShiftPoint b m c r) :=
  continuous_pi fun j ↦ by
    simp only [bAdicShiftPoint_def]
    exact (continuous_const.add (continuous_apply j)).div_const _

private lemma bAdicShiftPoint_mem_unitCube {b d : ℕ} (hb : 0 < b) {m c r : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) (hc : ∀ j, c j < b ^ (m j - 1)) (hr : ∀ j, r j < b)
    {y : Fin d → ℝ} (hy : y ∈ unitCube d) :
    bAdicShiftPoint b m c r y ∈ unitCube d := by
  rw [unitCube_def, Set.mem_pi] at hy ⊢
  intro j _
  have hyj := hy j (Set.mem_univ j)
  have hpow : b ^ (m j) = b ^ (m j - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (hm j)]
  have hbp : (0 : ℝ) < (b : ℝ) ^ (m j) := by exact_mod_cast pow_pos hb (m j)
  have hle_nat : c j * b + r j + 1 ≤ b ^ (m j) := by
    have : (c j + 1) * b ≤ b ^ (m j - 1) * b := Nat.mul_le_mul_right b (hc j)
    nlinarith [hr j]
  refine ⟨div_nonneg (add_nonneg (by positivity) hyj.1) hbp.le, (div_le_one hbp).2 ?_⟩
  have hleR : ((c j * b + r j + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ (m j) := by exact_mod_cast hle_nat
  push_cast at hleR
  linarith [hyj.2]

private lemma bAdicShiftPoint_mem_cell_coarse {b d : ℕ} (hb : 1 < b) {m : Fin d → ℕ}
    (c : Fin d → ℕ) {r : Fin d → ℕ} (hm : ∀ j, 0 < m j) (hr : ∀ j, r j < b) {y : Fin d → ℝ}
    (hy : y ∈ halfOpenUnitCube d) (j : Fin d) :
    (c j : ℝ) / (b : ℝ) ^ (m j - 1) ≤ bAdicShiftPoint b m c r y j ∧
      bAdicShiftPoint b m c r y j < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) := by
  have hyj : 0 ≤ y j ∧ y j < 1 := by
    simpa [halfOpenUnitCube_def, Set.mem_pi] using hy j (Set.mem_univ j)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hpow : (b : ℝ) ^ (m j) = (b : ℝ) ^ (m j - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel (hm j)]
  have hbm : (0 : ℝ) < (b : ℝ) ^ (m j) := by positivity
  have hbm1 : (0 : ℝ) < (b : ℝ) ^ (m j - 1) := pow_pos hbpos _
  have hr1 : (r j : ℝ) + y j < b := by
    have : (r j + 1 : ℕ) ≤ b := hr j
    have : (r j : ℝ) + 1 ≤ b := by exact_mod_cast this
    linarith [hyj.2]
  have hnonneg : 0 ≤ (r j : ℝ) + y j := add_nonneg (Nat.cast_nonneg _) hyj.1
  rw [bAdicShiftPoint_def]
  constructor
  · rw [div_le_div_iff₀ hbm1 hbm, hpow]; nlinarith [mul_nonneg hbm1.le hnonneg]
  · rw [div_lt_div_iff₀ hbm hbm1, hpow]; push_cast; nlinarith [mul_lt_mul_of_pos_left hr1 hbm1]

private lemma bAdicShiftPoint_mem_cell_fine {b d : ℕ} (hb : 1 < b) (m c r : Fin d → ℕ)
    {y : Fin d → ℝ} (hy : y ∈ halfOpenUnitCube d) (j : Fin d) :
    ((c j * b + r j : ℕ) : ℝ) / (b : ℝ) ^ (m j) ≤ bAdicShiftPoint b m c r y j ∧
      bAdicShiftPoint b m c r y j < ((c j * b + r j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j) := by
  have hyj : 0 ≤ y j ∧ y j < 1 := by
    simpa [halfOpenUnitCube_def, Set.mem_pi] using hy j (Set.mem_univ j)
  have hbm : (0 : ℝ) < (b : ℝ) ^ (m j) := by exact_mod_cast pow_pos (by omega : 0 < b) (m j)
  rw [bAdicShiftPoint_def]; push_cast
  exact ⟨div_le_div_of_nonneg_right (by linarith [hyj.1]) hbm.le,
    div_lt_div_of_pos_right (by linarith [hyj.2]) hbm⟩

private lemma map_scale_add_volume_eq {b d : ℕ} (hb : 0 < b) (n a : Fin d → ℕ) :
    let T : (Fin d → ℝ) → (Fin d → ℝ) := fun y j ↦ ((a j : ℝ) + y j) / (b : ℝ) ^ (n j)
    Measure.map T volume = ((b : ℝ≥0∞) ^ (∑ j : Fin d, n j)) • volume := by
  intro T
  let D : Fin d → ℝ := fun j ↦ ((b : ℝ) ^ (n j))⁻¹
  let s : Fin d → ℝ := fun j ↦ (a j : ℝ) / (b : ℝ) ^ (n j)
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (Matrix.diagonal D)
  have hT_comp : T = (fun z ↦ s + z) ∘ (L : (Fin d → ℝ) → (Fin d → ℝ)) := by
    ext y j
    simp only [T, Function.comp_apply, Pi.add_apply, s, L, Matrix.toLin'_apply,
      Matrix.mulVec_diagonal, D]
    ring
  have hadd_meas : Measurable (fun z : Fin d → ℝ ↦ s + z) :=
    (continuous_const.add continuous_id).measurable
  have hL_meas : Measurable (L : (Fin d → ℝ) → (Fin d → ℝ)) :=
    (continuous_pi fun j ↦ by
      simp only [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      exact continuous_const.mul (continuous_apply j)).measurable
  have hdet_ne : (Matrix.diagonal D).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦
      inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hb.ne'))
  have hdet_inv : |(Matrix.diagonal D).det⁻¹| = (b : ℝ) ^ (∑ j : Fin d, n j) := by
    rw [Matrix.det_diagonal, abs_of_pos (inv_pos.2 (Finset.prod_pos fun j _ ↦
      inv_pos.2 (pow_pos (Nat.cast_pos.2 hb) (n j)))), ← Finset.prod_inv_distrib]
    have hprod : ∏ j : Fin d, (D j)⁻¹ = ∏ j : Fin d, (b : ℝ) ^ (n j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [D]
    rw [hprod, Finset.prod_pow_eq_pow_sum]
  rw [hT_comp, ← Measure.map_map hadd_meas hL_meas,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, hdet_inv,
    ENNReal.ofReal_pow (Nat.cast_nonneg b), ENNReal.ofReal_natCast,
    Measure.map_smul _ hadd_meas.aemeasurable, map_add_left_eq_self]

private lemma setIntegral_elemInterval_eq_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b d : ℕ} (hb : 0 < b) (n a : Fin d → ℕ)
    (ha : ∀ j, a j < b ^ n j) {g : (Fin d → ℝ) → E}
    (hg : IntegrableOn g (unitCube d) volume) :
    ∫ x in elemInterval b d a n, g x =
      ((b : ℝ) ^ (∑ j : Fin d, n j))⁻¹ •
        ∫ y in unitCube d, g (fun j ↦ ((a j : ℝ) + y j) / (b : ℝ) ^ (n j)) := by
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun y j ↦ ((a j : ℝ) + y j) / (b : ℝ) ^ (n j)
  have hT_cont : Continuous T := continuous_pi fun j ↦
    (continuous_const.add (continuous_apply j)).div_const _
  have hpre : T ⁻¹' elemInterval b d a n = halfOpenUnitCube d := by
    ext y
    simp only [Set.mem_preimage, mem_elemInterval, halfOpenUnitCube_def, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Ico, T]
    refine forall_congr' fun j ↦ ?_
    have hbp : (0 : ℝ) < (b : ℝ) ^ (n j) := by exact_mod_cast pow_pos hb (n j)
    rw [div_le_div_iff_of_pos_right hbp, div_lt_div_iff_of_pos_right hbp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmap_res : Measure.map T (volume.restrict (unitCube d)) =
      ((b : ℝ≥0∞) ^ (∑ j : Fin d, n j)) • volume.restrict (elemInterval b d a n) := by
    rw [Measure.restrict_congr_set (halfOpenUnitCube_ae_eq_unitCube d).symm, ← hpre,
      ← Measure.restrict_map hT_cont.measurable (measurableSet_elemInterval b d a n),
      map_scale_add_volume_eq hb n a, Measure.restrict_smul]
  have hcell_int : IntegrableOn g (elemInterval b d a n) volume :=
    hg.mono_set ((elemInterval_subset_halfOpenUnitCube hb ha).trans fun x hx ↦ by
      rw [halfOpenUnitCube_def, Set.mem_pi] at hx
      rw [unitCube_def, Set.mem_pi]
      intro j _; exact Set.Ico_subset_Icc_self (hx j (Set.mem_univ j)))
  have hmap_ae : AEStronglyMeasurable g (Measure.map T (volume.restrict (unitCube d))) := by
    rw [hmap_res]; exact hcell_int.aestronglyMeasurable.smul_measure _
  have hint := integral_map hT_cont.measurable.aemeasurable hmap_ae
  rw [hmap_res, integral_smul_measure] at hint
  have hval := congrArg (((b : ℝ) ^ (∑ j : Fin d, n j))⁻¹ • ·) hint
  have hcast : (((b : ℝ≥0∞) ^ (∑ j : Fin d, n j)).toReal) = (b : ℝ) ^ (∑ j : Fin d, n j) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_natCast]
  have hne : (b : ℝ) ^ (∑ j : Fin d, n j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hb.ne')
  rw [hcast, smul_smul, inv_mul_cancel₀ hne, one_smul] at hval
  have hTg : (fun x ↦ g (T x)) = fun y ↦ g (fun j ↦ ((a j : ℝ) + y j) / (b : ℝ) ^ (n j)) := rfl
  rw [hTg] at hval
  exact hval

/-- Partitioning `[0, 1]^d` integrals over fine base-`b` cells `bAdicShiftPoint b ℓ c r y`. -/
theorem integral_unitCube_eq_sum_bAdicShift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b d : ℕ} (hb : 0 < b) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 0 < ℓ j)
    {g : (Fin d → ℝ) → E} (hg : IntegrableOn g (unitCube d) volume) :
    ∫ x in unitCube d, g x =
      ((b : ℝ) ^ (∑ j : Fin d, ℓ j))⁻¹ •
        ∑ c ∈ Fintype.piFinset (fun j : Fin d ↦ Finset.range (b ^ (ℓ j - 1))),
          ∑ r : Fin d → Fin b,
            ∫ y in unitCube d, g (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) := by
  let Aset := Fintype.piFinset (fun j : Fin d ↦ Finset.range (b ^ ℓ j))
  have hunion : (⋃ a ∈ Aset, elemInterval b d a ℓ) = halfOpenUnitCube d :=
    iUnion_elemInterval_eq_halfOpenUnitCube hb ℓ
  have hdisj : Set.PairwiseDisjoint (Aset : Set (Fin d → ℕ)) (fun a ↦ elemInterval b d a ℓ) :=
    fun _ _ _ _ hne ↦ elemInterval_disjoint hb ℓ hne
  have hbi : ∫ x in unitCube d, g x = ∑ a ∈ Aset, ∫ x in elemInterval b d a ℓ, g x := by
    rw [← setIntegral_congr_set (halfOpenUnitCube_ae_eq_unitCube d), ← hunion]
    exact integral_biUnion_finset Aset (fun a _ ↦ measurableSet_elemInterval b d a ℓ) hdisj
      fun a ha ↦ hg.mono_set ((elemInterval_subset_halfOpenUnitCube hb
        (fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 ha) j))).trans fun x hx ↦ by
        rw [halfOpenUnitCube_def, Set.mem_pi] at hx
        rw [unitCube_def, Set.mem_pi]
        intro j _; exact Set.Ico_subset_Icc_self (hx j (Set.mem_univ j)))
  have hcells : ∑ a ∈ Aset, ∫ x in elemInterval b d a ℓ, g x =
      ((b : ℝ) ^ (∑ j : Fin d, ℓ j))⁻¹ •
        ∑ a ∈ Aset, ∫ y in unitCube d, g (fun j ↦ ((a j : ℝ) + y j) / (b : ℝ) ^ (ℓ j)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a ha ↦
      setIntegral_elemInterval_eq_shift hb ℓ a
        (fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 ha) j)) hg
  rw [hbi, hcells]
  congr 1
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij'
    (fun p : (Fin d → ℕ) × (Fin d → Fin b) ↦ fun j ↦ p.1 j * b + (p.2 j).1)
    (fun a : Fin d → ℕ ↦ (fun j ↦ a j / b, fun j ↦ ⟨a j % b, Nat.mod_lt _ hb⟩))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨c, r⟩ hp
    rcases Finset.mem_product.1 hp with ⟨hc, _⟩
    rw [Fintype.mem_piFinset] at hc ⊢
    intro j
    have hcj := Finset.mem_range.1 (hc j)
    have hpow : b ^ ℓ j = b ^ (ℓ j - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (hℓ j)]
    refine Finset.mem_range.2 ?_
    rw [hpow]
    have hmul : (c j + 1) * b ≤ b ^ (ℓ j - 1) * b := Nat.mul_le_mul_right b hcj
    nlinarith [(r j).isLt]
  · intro a ha
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 ?_,
      Finset.mem_univ _⟩
    have haj := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ha) j)
    have hpow : b ^ ℓ j = b ^ (ℓ j - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (hℓ j)]
    rw [Nat.div_lt_iff_lt_mul hb, ← hpow]
    exact haj
  · rintro ⟨c, r⟩ _
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ Fin.ext ?_)
    · dsimp only
      rw [mul_comm (c j), Nat.mul_add_div hb, Nat.div_eq_of_lt (r j).isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (r j).isLt]
  · intro a _
    ext j; dsimp only; rw [mul_comm]; exact Nat.div_add_mod (a j) b
  · rintro ⟨c, r⟩ _
    refine setIntegral_congr_fun (unitCube_measurableSet_seb d) fun y _ ↦ ?_
    congr 1; ext j; simp [bAdicShiftPoint_def]

/-! ### Discrete finite-difference Walsh orthogonality and Parseval identities -/

private lemma sum_walshRoot_star_pow {b κ : ℕ} (hb : 0 < b) (hκ1 : 1 ≤ κ) (hκb : κ < b) :
    ∑ r : Fin b, star (walshRoot b ^ (κ * r.1)) = 0 := by
  have hnot : ¬ b ∣ κ := Nat.not_dvd_of_pos_of_lt hκ1 hκb
  have h0 : ∑ r ∈ Finset.range b, (walshRoot b ^ κ) ^ r = 0 := by
    rw [sum_walshRoot_pow hb, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hstar := congrArg star h0
  rw [star_sum, star_zero] at hstar
  rw [← hstar, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_mul]

private lemma discrete_rankOne_bAdicDiff_walshRoot {b d : ℕ} (hb : 0 < b) (g : Fin d → Fin b → ℝ)
    {κ : Fin d → ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j < b) :
    (∑ r : Fin d → Fin b,
        ((∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
            ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
              ∏ j : Fin d, g j (if j ∈ u then r j else r' j) : ℝ) : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) =
      ((-b : ℂ) ^ d) *
        ∑ r : Fin d → Fin b, ((∏ j : Fin d, g j (r j) : ℝ) : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1)) := by
  have hinner : ∀ r : Fin d → Fin b,
      (∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
          ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
            ∏ j : Fin d, g j (if j ∈ u then r j else r' j)) =
        ∏ j : Fin d, ((∑ a : Fin b, g j a) - (b : ℝ) * g j (r j)) := by
    intro r
    have halt : ∀ r' : Fin d → Fin b,
        (∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
            ∏ j : Fin d, g j (if j ∈ u then r j else r' j)) =
          ∏ j : Fin d, (g j (r' j) - g j (r j)) := fun r' ↦ by
      have hprod_sub : ∏ j : Fin d, (g j (r' j) - g j (r j)) =
          ∏ j ∈ (Finset.univ : Finset (Fin d)), ((-g j (r j)) + g j (r' j)) :=
        Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [hprod_sub, Finset.prod_add]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsplit : ∏ j : Fin d, g j (if j ∈ u then r j else r' j) =
          (∏ j ∈ u, g j (r j)) * (∏ j ∈ Finset.univ \ u, g j (r' j)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ u), mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
        · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.1 hj).2]
      have hneg : ∏ j ∈ u, (-g j (r j)) = (-1 : ℝ) ^ u.card * ∏ j ∈ u, g j (r j) := by
        rw [show (fun j ↦ -g j (r j)) = fun j ↦ (-1 : ℝ) * g j (r j) from funext fun j ↦ by ring,
          Finset.prod_mul_distrib, Finset.prod_const]
      rw [hsplit, hneg]; ring
    simp_rw [halt]
    have hfilt : (Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j)) =
        Fintype.piFinset fun j : Fin d ↦ Finset.univ.erase (r j) := by
      ext r'; simp [Fintype.mem_piFinset]
    have h1d : ∀ j : Fin d,
        ∑ a ∈ Finset.univ.erase (r j), (g j a - g j (r j)) =
          (∑ a : Fin b, g j a) - (b : ℝ) * g j (r j) := fun j ↦ by
      have her := Finset.sum_erase_eq_sub (s := (Finset.univ : Finset (Fin b)))
        (a := r j) (Finset.mem_univ _) (f := fun a ↦ g j a - g j (r j))
      rw [her, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_self, sub_zero]
    rw [hfilt,
      ← Finset.prod_univ_sum (fun j ↦ Finset.univ.erase (r j)) (fun j a ↦ g j a - g j (r j))]
    exact Finset.prod_congr rfl fun j _ ↦ h1d j
  simp_rw [hinner]
  have hprod_L : (∑ r : Fin d → Fin b,
      ((∏ j : Fin d, ((∑ a : Fin b, g j a) - (b : ℝ) * g j (r j)) : ℝ) : ℂ) *
        ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) =
      ∏ j : Fin d, ∑ a : Fin b,
        (((∑ c : Fin b, g j c) - (b : ℝ) * g j a : ℝ) : ℂ) *
          star (walshRoot b ^ (κ j * a.1)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast [Complex.ofReal_prod]
    exact Finset.prod_mul_distrib.symm
  have hprod_R : (∑ r : Fin d → Fin b,
      ((∏ j : Fin d, g j (r j) : ℝ) : ℂ) *
        ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) =
      ∏ j : Fin d, ∑ a : Fin b, (g j a : ℂ) * star (walshRoot b ^ (κ j * a.1)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast [Complex.ofReal_prod]
    exact Finset.prod_mul_distrib.symm
  have hconst : (-b : ℂ) ^ d = ∏ _j : Fin d, (-b : ℂ) := by simp
  rw [hprod_L, hprod_R, hconst, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_walshRoot_star_pow hb (hκ j).1 (hκ j).2, mul_zero, zero_sub, mul_assoc, ← Finset.mul_sum]
  ring

private noncomputable def bAdicDiffWalshLHS (b d : ℕ) (κ : Fin d → ℕ)
    (φ : (Fin d → Fin b) → ℝ) : ℂ :=
  ∑ r : Fin d → Fin b,
    ((∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
        ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          φ (fun j ↦ if j ∈ u then r j else r' j) : ℝ) : ℂ) *
      ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))

private noncomputable def bAdicDiffWalshRHS (b d : ℕ) (κ : Fin d → ℕ)
    (φ : (Fin d → Fin b) → ℝ) : ℂ :=
  ((-b : ℂ) ^ d) *
    ∑ r : Fin d → Fin b, (φ r : ℂ) *
      ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))

private lemma bAdicDiffWalshLHS_sum {b d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ψ : ι → (Fin d → Fin b) → ℝ) (κ : Fin d → ℕ) :
    bAdicDiffWalshLHS b d κ (fun x ↦ ∑ z ∈ s, c z * ψ z x) =
      ∑ z ∈ s, (c z : ℂ) * bAdicDiffWalshLHS b d κ (ψ z) := by
  dsimp only [bAdicDiffWalshLHS]
  have hr : ∀ r : Fin d → Fin b,
      ((∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
          ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
            ∑ z ∈ s, c z * ψ z (fun j ↦ if j ∈ u then r j else r' j) : ℝ) : ℂ) *
        ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1)) =
      ∑ z ∈ s, (c z : ℂ) *
        (((∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
            ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
              ψ z (fun j ↦ if j ∈ u then r j else r' j) : ℝ) : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) := by
    intro r
    let F := Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j)
    let p : (Fin d → Fin b) → Finset (Fin d) → (Fin d → Fin b) :=
      fun r' u j ↦ if j ∈ u then r j else r' j
    have hreal : (∑ r' ∈ F, ∑ u : Finset (Fin d),
          (-1 : ℝ) ^ u.card * ∑ z ∈ s, c z * ψ z (p r' u)) =
        ∑ z ∈ s, c z * ∑ r' ∈ F, ∑ u : Finset (Fin d),
          (-1 : ℝ) ^ u.card * ψ z (p r' u) := by
      have hstep1 : ∀ r' ∈ F,
          (∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card * ∑ z ∈ s, c z * ψ z (p r' u)) =
            ∑ z ∈ s, c z * ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card * ψ z (p r' u) := by
        intro r' _
        have hu : ∀ u : Finset (Fin d),
            (-1 : ℝ) ^ u.card * ∑ z ∈ s, c z * ψ z (p r' u) =
              ∑ z ∈ s, c z * ((-1 : ℝ) ^ u.card * ψ z (p r' u)) := fun u ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [Finset.sum_congr rfl fun u _ ↦ hu u, Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
    change ((∑ r' ∈ F, ∑ u : Finset (Fin d),
        (-1 : ℝ) ^ u.card * ∑ z ∈ s, c z * ψ z (p r' u) : ℝ) : ℂ) * _ = _
    rw [hreal, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [Complex.ofReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun r _ ↦ hr r, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm

private lemma bAdicDiffWalshRHS_sum {b d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ψ : ι → (Fin d → Fin b) → ℝ) (κ : Fin d → ℕ) :
    bAdicDiffWalshRHS b d κ (fun x ↦ ∑ z ∈ s, c z * ψ z x) =
      ∑ z ∈ s, (c z : ℂ) * bAdicDiffWalshRHS b d κ (ψ z) := by
  dsimp only [bAdicDiffWalshRHS]
  have hr : ∀ r : Fin d → Fin b,
      ((∑ z ∈ s, c z * ψ z r : ℝ) : ℂ) *
        ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1)) =
      ∑ z ∈ s, (c z : ℂ) * ((ψ z r : ℂ) *
        ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) := fun r ↦ by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [Complex.ofReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun r _ ↦ hr r, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.mul_sum]; ring

private lemma discrete_bAdicDiff_walshRoot {b d : ℕ} (hb : 0 < b) (φ : (Fin d → Fin b) → ℝ)
    {κ : Fin d → ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j < b) :
    (∑ r : Fin d → Fin b,
        ((∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
            ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
              φ (fun j ↦ if j ∈ u then r j else r' j) : ℝ) : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) =
      ((-b : ℂ) ^ d) *
        ∑ r : Fin d → Fin b, (φ r : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1)) := by
  classical
  let ψ : (Fin d → Fin b) → (Fin d → Fin b) → ℝ :=
    fun z x ↦ ∏ j : Fin d, if x j = z j then 1 else 0
  let φ' : (Fin d → Fin b) → ℝ := fun x ↦ ∑ z ∈ Finset.univ, φ z * ψ z x
  have hφ : φ = φ' := by
    ext x
    have hchar : ∀ z : Fin d → Fin b, ψ z x = if x = z then 1 else 0 := fun z ↦ by
      dsimp only [ψ]
      rw [Finset.prod_boole]
      by_cases hxz : x = z
      · subst hxz; simp
      · have hex : ∃ j, x j ≠ z j := by
          by_contra h; push Not at h; exact hxz (funext h)
        rcases hex with ⟨j, hj⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hxz),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hj (h j (Finset.mem_univ j)))]
    dsimp only [φ']
    simp_rw [hchar]
    exact ((Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
      (fun z _ hzx ↦ by simp [hzx.symm])).trans (by simp)).symm
  change bAdicDiffWalshLHS b d κ φ = bAdicDiffWalshRHS b d κ φ
  rw [hφ]
  dsimp only [φ']
  rw [bAdicDiffWalshLHS_sum, bAdicDiffWalshRHS_sum]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg ((φ z : ℂ) * ·)
    (discrete_rankOne_bAdicDiff_walshRoot hb (fun j a ↦ if a = z j then 1 else 0) hκ)

private lemma discrete_parseval_walshRoot {b d : ℕ} (hb : 0 < b) (g : (Fin d → Fin b) → ℝ) :
    ∑ κ : Fin d → Fin b,
        ‖∑ r : Fin d → Fin b, (g r : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 =
      ((b : ℝ) ^ d) * ∑ r : Fin d → Fin b, g r ^ 2 := by
  have horth : ∀ r₁ r₂ : Fin d → Fin b,
      (∑ κ : Fin d → Fin b,
        (∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₁ j).1))) *
          star (∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₂ j).1)))) =
        if r₁ = r₂ then ((b : ℂ) ^ d) else 0 := by
    intro r₁ r₂
    have hprod_sum :
        (∑ κ : Fin d → Fin b,
          (∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₁ j).1))) *
            star (∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₂ j).1)))) =
          ∏ j : Fin d, ∑ u : Fin b,
            star (walshRoot b ^ (u.1 * (r₁ j).1)) * walshRoot b ^ (u.1 * (r₂ j).1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [star_star]
    have h1d : ∀ j : Fin d,
        (∑ u : Fin b, star (walshRoot b ^ (u.1 * (r₁ j).1)) * walshRoot b ^ (u.1 * (r₂ j).1)) =
          if r₁ j = r₂ j then (b : ℂ) else 0 := fun j ↦ by
      have hterm : ∀ u : Fin b,
          star (walshRoot b ^ (u.1 * (r₁ j).1)) * walshRoot b ^ (u.1 * (r₂ j).1) =
            (walshRoot b ^ ((r₂ j).1 + (b - (r₁ j).1 % b))) ^ u.1 := fun u ↦ by
        rw [mul_comm u.1 (r₁ j).1, mul_comm u.1 (r₂ j).1, pow_mul, pow_mul, star_pow,
          star_walshRoot_pow hb, ← mul_pow, ← pow_add, add_comm (b - _)]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range, sum_walshRoot_pow hb]
      rw [Nat.mod_eq_of_lt (r₁ j).isLt]
      have hdvd : b ∣ (r₂ j).1 + (b - (r₁ j).1) ↔ r₁ j = r₂ j := by
        have h1 := (r₁ j).isLt; have h2 := (r₂ j).isLt
        constructor
        · rintro ⟨q, hq⟩
          have hpos : 0 < (r₂ j).1 + (b - (r₁ j).1) := by omega
          have hlt2 : (r₂ j).1 + (b - (r₁ j).1) < 2 * b := by omega
          have hq1 : q = 1 := by nlinarith
          subst hq1; exact Fin.ext (by omega)
        · intro heq; rw [heq]; exact ⟨1, by omega⟩
      by_cases heq : r₁ j = r₂ j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hdvd.2 heq)),
          ite_eq_left_of_eq_true _ _ (eq_true heq)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ heq (hdvd.1 h)),
          ite_eq_right_of_eq_false _ _ (eq_false heq)]
    rw [hprod_sum]; simp_rw [h1d]
    by_cases h12 : r₁ = r₂
    · subst h12; simp
    · have hex : ∃ j, r₁ j ≠ r₂ j := by
        by_contra h; push Not at h; exact h12 (funext h)
      rcases hex with ⟨j, hj⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h12)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_of_eq_false _ _ (eq_false hj))
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have hC :
      ((∑ κ : Fin d → Fin b,
          ‖∑ r : Fin d → Fin b, (g r : ℂ) *
            ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 : ℝ) : ℂ) =
        (((b : ℝ) ^ d * ∑ r : Fin d → Fin b, g r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_sq, Finset.sum_mul, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ r₁ : Fin d → Fin b, ∑ κ : Fin d → Fin b, ∑ r₂ : Fin d → Fin b,
          ((g r₁ : ℂ) * ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₁ j).1))) *
            star ((g r₂ : ℂ) * ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₂ j).1)))) =
        ∑ r₁ : Fin d → Fin b, ∑ r₂ : Fin d → Fin b, ((g r₁ : ℂ) * (g r₂ : ℂ)) *
          ∑ κ : Fin d → Fin b,
            (∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₁ j).1))) *
              star (∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r₂ j).1))) := by
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [hswap]
    simp_rw [horth]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have hdiag : (∑ r₂ : Fin d → Fin b, ((g r₁ : ℂ) * (g r₂ : ℂ)) *
        if r₁ = r₂ then ((b : ℂ) ^ d) else 0) = ((b : ℂ) ^ d) * (g r₁ : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single_of_mem r₁ (Finset.mem_univ r₁) (fun r₂ _ hne ↦ by simp [hne.symm])]
      simp [sq]; ring
    rw [hdiag]; push_cast; rfl
  exact Complex.ofReal_injective hC

private lemma discrete_parseval_walshCell {b d : ℕ} (hb : 1 < b) (m : Fin d → ℕ)
    (G : (Fin d → ℕ) → ℂ) :
    let Cset := Fintype.piFinset (fun j : Fin d ↦ Finset.range (b ^ m j))
    ∑ k' ∈ Cset, ‖∑ c ∈ Cset,
        (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) * G c‖ ^ 2 =
      ((b : ℝ) ^ (∑ j : Fin d, m j)) * ∑ c ∈ Cset, ‖G c‖ ^ 2 := by
  intro Cset
  have horth : ∀ c₁ c₂, c₁ ∈ Cset → c₂ ∈ Cset →
      (∑ k' ∈ Cset,
        (∏ j : Fin d, star (walsh b (k' j) ((c₁ j : ℝ) / (b : ℝ) ^ (m j)))) *
          star (∏ j : Fin d, star (walsh b (k' j) ((c₂ j : ℝ) / (b : ℝ) ^ (m j))))) =
        if c₁ = c₂ then ((b ^ (∑ j : Fin d, m j) : ℕ) : ℂ) else 0 := by
    intro c₁ c₂ hc₁ hc₂
    let x₁ : Fin d → ℝ := fun j ↦ (c₁ j : ℝ) / (b : ℝ) ^ (m j)
    let x₂ : Fin d → ℝ := fun j ↦ (c₂ j : ℝ) / (b : ℝ) ^ (m j)
    have hsum_eq :
        (∑ k' ∈ Cset,
          (∏ j : Fin d, star (walsh b (k' j) (x₁ j))) *
            star (∏ j : Fin d, star (walsh b (k' j) (x₂ j)))) =
          ∑ k' ∈ Cset, walshMulti b k' x₂ * star (walshMulti b k' x₁) := by
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [star_prod, walshMulti_def, walshMulti_def, star_prod]
      simp_rw [star_star]; ring
    rw [hsum_eq, sum_walshMulti_dirichletKernel hb m x₂ x₁]
    have hiff : (∀ j : Fin d, ∀ a < m j, realDigit b (x₂ j) a = realDigit b (x₁ j) a) ↔
        c₁ = c₂ := by
      have hc₁j : ∀ j, c₁ j < b ^ m j := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc₁) j)
      have hc₂j : ∀ j, c₂ j < b ^ m j := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc₂) j)
      have hd : ∀ (c : Fin d → ℕ) (hc : ∀ j, c j < b ^ m j) j a, a < m j →
          realDigit b ((c j : ℝ) / (b : ℝ) ^ (m j)) a = digit b (c j) (m j - 1 - a) := by
        intro c _ j a ha
        have hbp : (0 : ℝ) < (b : ℝ) ^ (m j) := by positivity
        exact realDigit_of_mem_cell hb ha le_rfl (div_lt_div_of_pos_right (by norm_cast; omega) hbp)
      constructor
      · intro h; ext j; refine (nat_eq_of_digit_eq hb fun r ↦ ?_).symm
        by_cases hr : r < m j
        · have e1 := hd c₁ hc₁j j (m j - 1 - r) (by omega)
          have e2 := hd c₂ hc₂j j (m j - 1 - r) (by omega)
          rw [show m j - 1 - (m j - 1 - r) = r by omega] at e1 e2
          rw [← e1, ← e2, h j (m j - 1 - r) (by omega)]
        · push Not at hr; have hpow := Nat.pow_le_pow_right (by omega : 0 < b) hr
          rw [digit_eq_zero_of_lt ((hc₂j j).trans_le hpow),
            digit_eq_zero_of_lt ((hc₁j j).trans_le hpow)]
      · rintro rfl j a _; rfl
    by_cases h12 : c₁ = c₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h12)),
        ite_eq_left_of_eq_true _ _ (eq_true h12)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h12 (hiff.1 h)),
        ite_eq_right_of_eq_false _ _ (eq_false h12)]
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have hC :
      ((∑ k' ∈ Cset, ‖∑ c ∈ Cset,
          (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) * G c‖ ^ 2 : ℝ) : ℂ) =
        (((b : ℝ) ^ (∑ j : Fin d, m j) * ∑ c ∈ Cset, ‖G c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_sq, Finset.sum_mul, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ c₁ ∈ Cset, ∑ k' ∈ Cset, ∑ c₂ ∈ Cset,
          ((∏ j : Fin d, star (walsh b (k' j) ((c₁ j : ℝ) / (b : ℝ) ^ (m j)))) * G c₁) *
            star ((∏ j : Fin d, star (walsh b (k' j) ((c₂ j : ℝ) / (b : ℝ) ^ (m j)))) * G c₂)) =
        ∑ c₁ ∈ Cset, ∑ c₂ ∈ Cset, (G c₁ * star (G c₂)) *
          ∑ k' ∈ Cset,
            (∏ j : Fin d, star (walsh b (k' j) ((c₁ j : ℝ) / (b : ℝ) ^ (m j)))) *
              star (∏ j : Fin d, star (walsh b (k' j) ((c₂ j : ℝ) / (b : ℝ) ^ (m j)))) := by
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [star_mul']; ring
    rw [hswap]
    have hdiag : ∀ c₁ ∈ Cset,
        (∑ c₂ ∈ Cset, (G c₁ * star (G c₂)) *
          ∑ k' ∈ Cset,
            (∏ j : Fin d, star (walsh b (k' j) ((c₁ j : ℝ) / (b : ℝ) ^ (m j)))) *
              star (∏ j : Fin d, star (walsh b (k' j) ((c₂ j : ℝ) / (b : ℝ) ^ (m j))))) =
          ((b ^ (∑ j : Fin d, m j) : ℕ) : ℂ) * ((‖G c₁‖ ^ 2 : ℝ) : ℂ) := fun c₁ hc₁ ↦ by
      have hterm : ∀ c₂ ∈ Cset,
          (G c₁ * star (G c₂)) *
            ∑ k' ∈ Cset,
              (∏ j : Fin d, star (walsh b (k' j) ((c₁ j : ℝ) / (b : ℝ) ^ (m j)))) *
                star (∏ j : Fin d, star (walsh b (k' j) ((c₂ j : ℝ) / (b : ℝ) ^ (m j)))) =
            (G c₁ * star (G c₂)) * if c₁ = c₂ then ((b ^ (∑ j : Fin d, m j) : ℕ) : ℂ) else 0 :=
        fun c₂ hc₂ ↦ by rw [horth c₁ c₂ hc₁ hc₂]
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_eq_single_of_mem c₁ hc₁ (fun c₂ _ hne ↦ by simp [hne.symm])]
      simp only [↓reduceIte]
      rw [hnorm_sq (G c₁)]; ring
    rw [Finset.sum_congr rfl hdiag, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c₁ _ ↦ by push_cast; rfl
  exact Complex.ofReal_injective hC

private lemma norm_setIntegral_unitCube_sq_le_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {u : (Fin d → ℝ) → E} (hu : AEStronglyMeasurable u
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d))) {C : ℝ}
    (hbdd : ∀ y ∈ unitCube d, ‖u y‖ ≤ C) :
    ‖∫ y in unitCube d, u y‖ ^ 2 ≤ ∫ y in unitCube d, ‖u y‖ ^ 2 := by
  let ν := (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
  have huniv : ν Set.univ = 1 := by rw [Measure.restrict_apply_univ, unitCube_volume_eq_one_seb]
  have hprob : IsProbabilityMeasure ν := ⟨huniv⟩
  have hmem : MemLp u 2 ν := MemLp.of_bound hu C (ae_restrict_of_forall_mem
    (unitCube_measurableSet_seb d) hbdd)
  have hu_int : Integrable u ν := hmem.integrable one_le_two
  have hu2_int : Integrable (fun y ↦ ‖u y‖ ^ 2) ν := hmem.integrable_norm_pow two_ne_zero
  set μ : ℝ := ∫ y, ‖u y‖ ∂ν
  have hnonneg : 0 ≤ ∫ y, (‖u y‖ - μ) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ y, (‖u y‖ - μ) ^ 2 ∂ν = (∫ y, ‖u y‖ ^ 2 ∂ν) - μ ^ 2 := by
    have hfun : (fun y ↦ (‖u y‖ - μ) ^ 2) =
        fun y ↦ (‖u y‖ ^ 2 - (2 * μ) * ‖u y‖) + μ ^ 2 := funext fun y ↦ by ring
    have hadd : ∫ y, ((‖u y‖ ^ 2 - (2 * μ) * ‖u y‖) + μ ^ 2) ∂ν =
        (∫ y, (‖u y‖ ^ 2 - (2 * μ) * ‖u y‖) ∂ν) + ∫ _, μ ^ 2 ∂ν :=
      integral_add (hu2_int.sub (hu_int.norm.const_mul (2 * μ))) (integrable_const _)
    have hsub : ∫ y, (‖u y‖ ^ 2 - (2 * μ) * ‖u y‖) ∂ν =
        (∫ y, ‖u y‖ ^ 2 ∂ν) - (2 * μ) * μ := by
      rw [integral_sub hu2_int (hu_int.norm.const_mul (2 * μ)), integral_const_mul]
    rw [hfun, hadd, hsub, integral_const, smul_eq_mul, measureReal_def, huniv, ENNReal.toReal_one,
      one_mul]
    ring
  have hcs : μ ^ 2 ≤ ∫ y, ‖u y‖ ^ 2 ∂ν := by linarith [hnonneg, hexp]
  have h1 : ‖∫ y, u y ∂ν‖ ≤ μ := norm_integral_le_integral_norm u
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

private lemma inv_pow_mul_vol_rpow_le {b d L : ℕ} (hb : 1 < b) {α v : ℝ} (_hα0 : 0 < α)
    (hα1 : α ≤ 1) (hv_lo : ((b : ℝ) ^ L)⁻¹ ≤ v)
    (hv_hi : v ≤ ((b : ℝ) - 1) ^ d / (b : ℝ) ^ L) :
    ((b : ℝ) ^ L)⁻¹ * v ^ (2 * α - 1) ≤
      ((b : ℝ) - 1) ^ d * (b : ℝ) ^ (-(2 * α * (L : ℝ))) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := pow_pos hbpos L
  have hb1 : (1 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hbd1 : (1 : ℝ) ≤ ((b : ℝ) - 1) ^ d := one_le_pow₀ hb1
  have hv_pos : 0 < v := (inv_pos.2 hbL_pos).trans_le hv_lo
  have hv_pow_le : v ^ (2 * α - 1) ≤ ((b : ℝ) - 1) ^ d * ((b : ℝ) ^ L) ^ (-(2 * α - 1)) := by
    by_cases hhalf : 1 / 2 ≤ α
    · have hexp_nn : 0 ≤ 2 * α - 1 := by linarith
      have hexp_le1 : 2 * α - 1 ≤ 1 := by linarith
      calc v ^ (2 * α - 1)
          ≤ (((b : ℝ) - 1) ^ d / (b : ℝ) ^ L) ^ (2 * α - 1) :=
            Real.rpow_le_rpow hv_pos.le hv_hi hexp_nn
        _ = (((b : ℝ) - 1) ^ d) ^ (2 * α - 1) * (((b : ℝ) ^ L)⁻¹) ^ (2 * α - 1) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ ((b : ℝ) - 1) ^ d * ((b : ℝ) ^ L) ^ (-(2 * α - 1)) := by
            have h1 : (((b : ℝ) - 1) ^ d) ^ (2 * α - 1) ≤ ((b : ℝ) - 1) ^ d :=
              (Real.rpow_le_rpow_of_exponent_le hbd1 hexp_le1).trans_eq (Real.rpow_one _)
            have h2 : (((b : ℝ) ^ L)⁻¹) ^ (2 * α - 1) = ((b : ℝ) ^ L) ^ (-(2 * α - 1)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_mul hbL_pos.le, neg_one_mul]
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · push Not at hhalf
      have hexp_neg : 2 * α - 1 ≤ 0 := by linarith
      have h1 : v ^ (2 * α - 1) ≤ (((b : ℝ) ^ L)⁻¹) ^ (2 * α - 1) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.2 hbL_pos) hv_lo hexp_neg
      have h2 : (((b : ℝ) ^ L)⁻¹) ^ (2 * α - 1) = ((b : ℝ) ^ L) ^ (-(2 * α - 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hbL_pos.le, neg_one_mul]
      rw [h2] at h1
      calc v ^ (2 * α - 1) ≤ 1 * ((b : ℝ) ^ L) ^ (-(2 * α - 1)) := by rwa [one_mul]
        _ ≤ ((b : ℝ) - 1) ^ d * ((b : ℝ) ^ L) ^ (-(2 * α - 1)) :=
            mul_le_mul_of_nonneg_right hbd1 (by positivity)
  have hcomb : ((b : ℝ) ^ L)⁻¹ * ((b : ℝ) ^ L) ^ (-(2 * α - 1)) =
      (b : ℝ) ^ (-(2 * α * (L : ℝ))) := by
    calc ((b : ℝ) ^ L)⁻¹ * ((b : ℝ) ^ L) ^ (-(2 * α - 1))
        = ((b : ℝ) ^ L) ^ (-1 : ℝ) * ((b : ℝ) ^ L) ^ (-(2 * α - 1)) := by rw [Real.rpow_neg_one]
      _ = ((b : ℝ) ^ L) ^ (-1 + -(2 * α - 1)) := by rw [← Real.rpow_add hbL_pos]
      _ = ((b : ℝ) ^ (L : ℝ)) ^ (-(2 * α)) := by
          rw [Real.rpow_natCast]; congr 1; ring
      _ = (b : ℝ) ^ (-(2 * α * (L : ℝ))) := by
          rw [← Real.rpow_mul hbpos.le]; congr 1; ring
  calc ((b : ℝ) ^ L)⁻¹ * v ^ (2 * α - 1)
      ≤ ((b : ℝ) ^ L)⁻¹ * (((b : ℝ) - 1) ^ d * ((b : ℝ) ^ L) ^ (-(2 * α - 1))) :=
        mul_le_mul_of_nonneg_left hv_pow_le (by positivity)
    _ = ((b : ℝ) - 1) ^ d * (((b : ℝ) ^ L)⁻¹ * ((b : ℝ) ^ L) ^ (-(2 * α - 1))) := by ring
    _ = ((b : ℝ) - 1) ^ d * (b : ℝ) ^ (-(2 * α * (L : ℝ))) := by rw [hcomb]

private lemma walshShellEnergy_le_of_pos_dim_pos {b d : ℕ} (hb : 1 < b) (_hd : 0 < d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 0 < ℓ j)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f (unitCube d))
    (hfin : generalizedVitaliVar α f ≠ ∞) :
    walshShellEnergy b ℓ f ≤
      (((b : ℝ) - 1) ^ 3 / (b : ℝ)) ^ d * (b : ℝ) ^ (-(2 * α * (∑ j : Fin d, ℓ j : ℝ))) *
        generalizedVitaliVarReal α f ^ 2 := by
    classical
    have hbpos : 0 < b := by omega
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hbpos
    have hc_unit : IsCompact (unitCube d) := by
      rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    let m : Fin d → ℕ := fun j ↦ ℓ j - 1
    let L : ℕ := ∑ j : Fin d, ℓ j
    let M : ℕ := ∑ j : Fin d, m j
    have hL_eq : L = M + d := by
      have hsub : ∀ j : Fin d, ℓ j = m j + 1 := fun j ↦ (Nat.sub_add_cancel (hℓ j)).symm
      calc L = ∑ j : Fin d, (m j + 1) := Finset.sum_congr rfl fun j _ ↦ hsub j
        _ = M + d := by simp [M, Finset.sum_add_distrib]
    let Cset := Fintype.piFinset (fun j : Fin d ↦ Finset.range (b ^ m j))
    let Kset := Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico 1 b)
    let Bval : (Fin d → ℕ) → (Fin d → ℝ) → (Fin d → Fin b) → ℝ := fun c y r ↦
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
        ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          f (bAdicShiftPoint b ℓ c (fun j ↦ if j ∈ u then (r j).1 else (r' j).1) y)
    let G : (Fin d → ℕ) → (Fin d → ℕ) → ℂ := fun κ c ↦
      ((-b : ℂ)⁻¹ ^ d) * ∫ y in unitCube d,
        ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
          ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))
    have hf_int : IntegrableOn f (unitCube d) volume := hf.integrableOn_compact hc_unit
    have hcoeff_eq : ∀ κ ∈ Kset, ∀ k' ∈ Cset,
        let k : Fin d → ℕ := fun j ↦ κ j * b ^ m j + k' j
        walshCoeffMulti b k f = ((b : ℝ) ^ L)⁻¹ •
          ∑ c ∈ Cset, (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) *
            G κ c := by
      intro κ hκ k' hk' k
      have hκ_mem : ∀ j, 1 ≤ κ j ∧ κ j < b := fun j ↦
        Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 hκ) j)
      have hk'_lt : ∀ j, k' j < b ^ m j := fun j ↦
        Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk') j)
      have hintegrand : IntegrableOn
          (fun x : Fin d → ℝ ↦ (f x : ℂ) * star (walshMulti b k x)) (unitCube d) volume :=
        Integrable.mono' hf_int.norm
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hf_int.aestronglyMeasurable).mul
            (continuous_star.measurable.comp (measurable_walshMulti b k)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_mul, Complex.norm_real, norm_star, norm_walshMulti, mul_one, Real.norm_eq_abs])
      rw [walshCoeffMulti_def, integral_unitCube_eq_sum_bAdicShift hbpos hℓ hintegrand]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc_lt : ∀ j, c j < b ^ m j := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc) j)
      have hwal_const : ∀ r : Fin d → Fin b, ∀ y ∈ halfOpenUnitCube d,
          star (walshMulti b k (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)) =
            (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) *
              (∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) := by
        intro r y hy
        rw [walshMulti_def, star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 := bAdicShiftPoint_mem_cell_coarse hb c hℓ (fun j ↦ (r j).isLt) hy j
        have h2 := bAdicShiftPoint_mem_cell_fine hb ℓ c (fun j ↦ (r j).1) hy j
        have hpow_m : (b : ℝ) ^ (m j + 1) = (b : ℝ) ^ (ℓ j) := by rw [Nat.sub_add_cancel (hℓ j)]
        rw [show k j = κ j * b ^ m j + k' j from rfl,
          walsh_mul_top_digit hb (hk'_lt j),
          walsh_single_digit_cell hb (hκ_mem j).2 (r j).isLt
            (by simpa [hpow_m] using h2.1) (by simpa [hpow_m] using h2.2),
          walsh_eq_on_cell hb (hk'_lt j) h1.1 h1.2,
          walsh_eq_on_cell hb (hk'_lt j) le_rfl (div_lt_div_of_pos_right
            (by norm_cast; omega) (by positivity)),
          star_mul']
        ring
      have hsum_int :
          ∑ r : Fin d → Fin b, ∫ y in unitCube d,
              (f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) : ℂ) *
                star (walshMulti b k (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)) =
            (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) *
              ∫ y in unitCube d, ∑ r : Fin d → Fin b,
                (f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) : ℂ) *
                  ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1)) := by
        have hint_r : ∀ r : Fin d → Fin b, IntegrableOn
            (fun y ↦ (f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) (unitCube d) volume := by
          intro r
          have hcont_f : ContinuousOn (fun y ↦ f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y))
              (unitCube d) :=
            hf.comp (continuous_bAdicShiftPoint ℓ c _).continuousOn fun y hy ↦
              bAdicShiftPoint_mem_unitCube hbpos hℓ hc_lt (fun j ↦ (r j).isLt) hy
          exact ((Complex.continuous_ofReal.comp_continuousOn hcont_f).mul
            continuousOn_const).integrableOn_compact hc_unit
        have hstep : ∀ r : Fin d → Fin b,
            (∫ y in unitCube d, (f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) : ℂ) *
                star (walshMulti b k (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y))) =
              (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) *
                ∫ y in unitCube d, (f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) : ℂ) *
                  ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1)) := by
          intro r
          rw [← integral_const_mul]
          refine setIntegral_congr_ae (unitCube_measurableSet_seb d) ?_
          filter_upwards [halfOpenUnitCube_ae_eq_unitCube d] with y hy hy_mem
          rw [hwal_const r y (hy.mpr hy_mem)]; ring
        simp_rw [hstep, ← Finset.mul_sum, ← integral_finsetSum _ fun r _ ↦ hint_r r]
      rw [hsum_int]
      congr 1
      have hdisc : ∀ y,
          (∑ r : Fin d → Fin b,
            (f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y) : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) =
          ((-b : ℂ)⁻¹ ^ d) *
            (∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))) := by
        intro y
        have hd0 := (discrete_bAdicDiff_walshRoot hbpos
          (fun r : Fin d → Fin b ↦ f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)) hκ_mem).symm
        have hmul := congrArg (((-b : ℂ)⁻¹ ^ d) * ·) hd0
        have hb0 : (-b : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 hbpos.ne')
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0, one_pow, one_mul] at hmul
        refine hmul.trans (congrArg (((-b : ℂ)⁻¹ ^ d) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_))
        congr 1; congr 1
        refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        congr 3; ext j; by_cases hju : j ∈ u <;> simp [hju]
      simp_rw [hdisc, integral_const_mul]
      rfl
    have hshell_eq : walshShellEnergy b ℓ f =
        ∑ κ ∈ Kset, ∑ k' ∈ Cset,
          ‖walshCoeffMulti b (fun j ↦ κ j * b ^ m j + k' j) f‖ ^ 2 := by
      rw [walshShellEnergy_def, ← Finset.sum_product']
      refine (Finset.sum_nbij'
        (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ fun j ↦ p.1 j * b ^ m j + p.2 j)
        (fun k : Fin d → ℕ ↦ (fun j ↦ k j / b ^ m j, fun j ↦ k j % b ^ m j))
        ?_ ?_ ?_ ?_ ?_).symm
      · rintro ⟨κ, k'⟩ hp
        rcases Finset.mem_product.1 hp with ⟨hκ, hk'⟩
        rw [mem_walshShell hb]
        intro j
        have hκj := Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 hκ) j)
        have hk'j := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk') j)
        have hlo : b ^ m j ≤ κ j * b ^ m j + k' j := by
          have : 1 * b ^ m j ≤ κ j * b ^ m j := Nat.mul_le_mul_right _ hκj.1
          omega
        have hhi : κ j * b ^ m j + k' j < b ^ ℓ j := by
          have hpow : b ^ ℓ j = b * b ^ m j := by
            rw [← Nat.sub_add_cancel (hℓ j), pow_succ']
          rw [hpow]
          have : (κ j + 1) * b ^ m j ≤ b * b ^ m j := Nat.mul_le_mul_right _ hκj.2
          nlinarith
        have hne : κ j * b ^ m j + k' j ≠ 0 := by
          have := pow_pos hbpos (m j); omega
        rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hne)]
        have hlog := (Nat.log_eq_iff (Or.inr ⟨hb, hne⟩)).2 ⟨hlo, by
          rwa [Nat.sub_add_cancel (hℓ j)]⟩
        rw [hlog]; exact Nat.sub_add_cancel (hℓ j)
      · intro k hk
        rw [mem_walshShell hb] at hk
        refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Ico.2 ?_,
          Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 (Nat.mod_lt _ (pow_pos hbpos _))⟩
        have hj := hk j
        have hne : k j ≠ 0 := fun h0 ↦ by have := hℓ j; rw [h0, digitLen_zero] at hj; omega
        rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hne)] at hj
        have hlog : Nat.log b (k j) = m j := by dsimp only [m]; have := hℓ j; omega
        have hbounds := (Nat.log_eq_iff (Or.inr ⟨hb, hne⟩)).1 hlog
        refine ⟨Nat.div_pos hbounds.1 (pow_pos hbpos _),
          (Nat.div_lt_iff_lt_mul (pow_pos hbpos _)).2 ?_⟩
        simpa [pow_succ'] using hbounds.2
      · rintro ⟨κ, k'⟩ hp
        have hk' := Finset.mem_product.1 hp |>.2
        ext j
        · dsimp only
          have hk'j := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk') j)
          rw [mul_comm (κ j), Nat.mul_add_div (pow_pos hbpos _), Nat.div_eq_of_lt hk'j, add_zero]
        · dsimp only
          have hk'j := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk') j)
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk'j]
      · intro k _; ext j; dsimp only; rw [mul_comm]; exact Nat.div_add_mod (k j) (b ^ m j)
      · rintro ⟨κ, k'⟩ _; rfl
    rw [hshell_eq]
    have hstep_κ : ∀ κ ∈ Kset,
        ∑ k' ∈ Cset, ‖walshCoeffMulti b (fun j ↦ κ j * b ^ m j + k' j) f‖ ^ 2 =
          ((b : ℝ) ^ L)⁻¹ ^ 2 * (b : ℝ) ^ M * ∑ c ∈ Cset, ‖G κ c‖ ^ 2 := by
      intro κ hκ
      have hterm : ∀ k' ∈ Cset,
          ‖walshCoeffMulti b (fun j ↦ κ j * b ^ m j + k' j) f‖ ^ 2 =
            ((b : ℝ) ^ L)⁻¹ ^ 2 * ‖∑ c ∈ Cset,
              (∏ j : Fin d, star (walsh b (k' j) ((c j : ℝ) / (b : ℝ) ^ (m j)))) * G κ c‖ ^ 2 := by
        intro k' hk'
        rw [hcoeff_eq κ hκ k' hk', norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, discrete_parseval_walshCell hb m (G κ),
        mul_assoc]
    rw [Finset.sum_congr rfl hstep_κ, ← Finset.mul_sum, Finset.sum_comm]
    have hB_cont : ∀ c ∈ Cset, ∀ r : Fin d → Fin b,
        ContinuousOn (fun y ↦ Bval c y r) (unitCube d) := by
      intro c hc r
      have hc_lt : ∀ j, c j < b ^ m j := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc) j)
      refine continuousOn_finsetSum _ fun r' _ ↦ continuousOn_finsetSum _ fun u _ ↦ ?_
      exact continuousOn_const.mul (hf.comp (continuous_bAdicShiftPoint ℓ c _).continuousOn
        fun y hy ↦ bAdicShiftPoint_mem_unitCube hbpos hℓ hc_lt (fun j ↦ by
          split_ifs <;> [exact (r j).isLt; exact (r' j).isLt]) hy)
    have hB_int : ∀ c ∈ Cset, ∀ r : Fin d → Fin b,
        IntegrableOn (fun y ↦ Bval c y r ^ 2) (unitCube d) volume := fun c hc r ↦
      ((hB_cont c hc r).pow 2).integrableOn_compact hc_unit
    have hG_bound : ∀ c ∈ Cset, ∑ κ ∈ Kset, ‖G κ c‖ ^ 2 ≤
        ((b : ℝ) ^ d)⁻¹ * ((b : ℝ) - 1) ^ d *
          ∫ y in unitCube d, ∑ r : Fin d → Fin b,
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
              (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 := by
      intro c hc
      have hc_lt : ∀ j, c j < b ^ m j := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc) j)
      have hK_le : ∑ κ ∈ Kset, ‖G κ c‖ ^ 2 ≤
          ((b : ℝ) ^ d)⁻¹ ^ 2 * ∑ κ : Fin d → Fin b,
            ‖∫ y in unitCube d, ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 := by
        have hnorm_G : ∀ κ : Fin d → ℕ, ‖G κ c‖ ^ 2 =
            ((b : ℝ) ^ d)⁻¹ ^ 2 * ‖∫ y in unitCube d, ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))‖ ^ 2 := fun κ ↦ by
          dsimp only [G]
          rw [norm_mul, norm_pow, norm_inv, norm_neg, Complex.norm_natCast, inv_pow, mul_pow]
        rw [Finset.sum_congr rfl fun κ _ ↦ hnorm_G κ, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let φ : (Fin d → ℕ) → (Fin d → Fin b) := fun κ j ↦
          if h : κ j < b then ⟨κ j, h⟩ else ⟨0, hbpos⟩
        have hK_eq : ∑ κ ∈ Kset, ‖∫ y in unitCube d, ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ (κ j * (r j).1))‖ ^ 2 =
            ∑ κ' ∈ Kset.image φ, ‖∫ y in unitCube d, ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ ((κ' j).1 * (r j).1))‖ ^ 2 := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun κ hκ ↦ ?_
            have hκb : ∀ j, κ j < b := fun j ↦
              (Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 hκ) j)).2
            congr 2; refine setIntegral_congr_fun (unitCube_measurableSet_seb d) fun y _ ↦ ?_
            refine Finset.sum_congr rfl fun r _ ↦ congrArg (_ * ·)
              (Finset.prod_congr rfl fun j _ ↦ by simp [φ, hκb j])
          · intro κ₁ h₁ κ₂ h₂ heq
            ext j
            have h1j := (Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 h₁) j)).2
            have h2j := (Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 h₂) j)).2
            have hv := congrArg Fin.val (congrFun heq j)
            simpa [φ, h1j, h2j] using hv
        rw [hK_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      have hJ_int : ∀ κ : Fin d → Fin b,
          ‖∫ y in unitCube d, ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 ≤
            ∫ y in unitCube d, ‖∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
              ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 := by
        intro κ
        have hcont : ContinuousOn (fun y ↦ ∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
            ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))) (unitCube d) :=
          continuousOn_finsetSum _ fun r _ ↦
            (Complex.continuous_ofReal.comp_continuousOn (hB_cont c hc r)).mul continuousOn_const
        obtain ⟨C, hC⟩ := hc_unit.exists_bound_of_continuousOn hcont
        exact norm_setIntegral_unitCube_sq_le_of_bound
          (hcont.aestronglyMeasurable (unitCube_measurableSet_seb d)) hC
      have hint_κ : ∀ κ : Fin d → Fin b, IntegrableOn
          (fun y ↦ ‖∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
            ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2)
          (unitCube d) volume := fun κ ↦ by
        have hcont : ContinuousOn (fun y ↦ ‖∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
            ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2) (unitCube d) :=
          ((continuousOn_finsetSum _ fun r _ ↦
            (Complex.continuous_ofReal.comp_continuousOn (hB_cont c hc r)).mul
              continuousOn_const).norm).pow 2
        exact hcont.integrableOn_compact hc_unit
      have hcs_r : ∀ y : Fin d → ℝ, ∀ r : Fin d → Fin b,
          Bval c y r ^ 2 ≤ ((b : ℝ) - 1) ^ d *
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
              (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 := by
        intro y r
        have hfilt : (Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j)).card =
            (b - 1) ^ d := by
          have heq : Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j) =
              Fintype.piFinset fun j : Fin d ↦ Finset.univ.erase (r j) := by
            ext r'; simp [Fintype.mem_piFinset]
          rw [heq, Fintype.card_piFinset]
          simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
        have hcs := sq_sum_le_card_mul_sum_sq
          (s := Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j))
          (f := fun r' ↦ MixedWeakDeriv.alternatingSum f
            (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
            (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y))
        have hB_eq : Bval c y r =
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
              MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y) := by
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [MixedWeakDeriv.alternatingSum_real_eq]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 2; ext j
          simp only [MixedWeakDeriv.boxCorner_apply, bAdicShiftPoint_def]
          split_ifs <;> rfl
        rw [← hB_eq, hfilt, Nat.cast_pow, Nat.cast_sub hbpos, Nat.cast_one] at hcs
        exact hcs
      calc ∑ κ ∈ Kset, ‖G κ c‖ ^ 2
          ≤ ((b : ℝ) ^ d)⁻¹ ^ 2 * ∑ κ : Fin d → Fin b,
              ∫ y in unitCube d, ‖∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
                ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 :=
            hK_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ hJ_int κ)
              (by positivity))
        _ = ((b : ℝ) ^ d)⁻¹ ^ 2 * ∫ y in unitCube d, ∑ κ : Fin d → Fin b,
              ‖∑ r : Fin d → Fin b, (Bval c y r : ℂ) *
                ∏ j : Fin d, star (walshRoot b ^ ((κ j).1 * (r j).1))‖ ^ 2 := by
            rw [← integral_finsetSum _ fun κ _ ↦ hint_κ κ]
        _ = ((b : ℝ) ^ d)⁻¹ ^ 2 * ∫ y in unitCube d, ((b : ℝ) ^ d) * ∑ r : Fin d → Fin b,
              Bval c y r ^ 2 := by
            congr 1
            refine setIntegral_congr_fun (unitCube_measurableSet_seb d) fun y _ ↦ ?_
            exact discrete_parseval_walshRoot hbpos (Bval c y)
        _ = ((b : ℝ) ^ d)⁻¹ * ∫ y in unitCube d, ∑ r : Fin d → Fin b, Bval c y r ^ 2 := by
            have hbd0 : (b : ℝ) ^ d ≠ 0 := pow_ne_zero _ hbR.ne'
            rw [integral_const_mul]; field_simp
        _ ≤ ((b : ℝ) ^ d)⁻¹ * ∫ y in unitCube d, ∑ r : Fin d → Fin b, ((b : ℝ) - 1) ^ d *
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
                (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                  (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_
              (unitCube_measurableSet_seb d) fun y _ ↦ Finset.sum_le_sum fun r _ ↦
                hcs_r y r) (by positivity)
            · exact integrable_finsetSum _ fun r _ ↦ hB_int c hc r
            · refine integrable_finsetSum _ fun r _ ↦
                (integrable_finsetSum _ fun r' _ ↦ ?_).const_mul _
              have halt : ContinuousOn (fun y ↦ ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
                  f (bAdicShiftPoint b ℓ c (fun j ↦ if j ∈ u then (r j).1 else (r' j).1) y))
                  (unitCube d) :=
                continuousOn_finsetSum _ fun u _ ↦ continuousOn_const.mul
                  (hf.comp (continuous_bAdicShiftPoint ℓ c _).continuousOn fun y hy ↦
                    bAdicShiftPoint_mem_unitCube hbpos hℓ hc_lt (fun j ↦ by
                      split_ifs <;> [exact (r j).isLt; exact (r' j).isLt]) hy)
              exact ((halt.congr fun y _ ↦ by
                rw [MixedWeakDeriv.alternatingSum_real_eq]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                congr 2; ext j
                simp only [MixedWeakDeriv.boxCorner_apply, bAdicShiftPoint_def]
                split_ifs <;> rfl).pow 2).integrableOn_compact hc_unit
        _ = ((b : ℝ) ^ d)⁻¹ * ((b : ℝ) - 1) ^ d * ∫ y in unitCube d, ∑ r : Fin d → Fin b,
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
                (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                  (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 := by
            simp_rw [← Finset.mul_sum, integral_const_mul]; ring
    have hint_c : ∀ c ∈ Cset, IntegrableOn (fun y ↦ ∑ r : Fin d → Fin b,
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
          (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
            (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2) (unitCube d) volume := by
      intro c hc
      have hc_lt : ∀ j, c j < b ^ m j := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc) j)
      refine integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun r' _ ↦ ?_
      have halt : ContinuousOn (fun y ↦ ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          f (bAdicShiftPoint b ℓ c (fun j ↦ if j ∈ u then (r j).1 else (r' j).1) y))
          (unitCube d) :=
        continuousOn_finsetSum _ fun u _ ↦ continuousOn_const.mul
          (hf.comp (continuous_bAdicShiftPoint ℓ c _).continuousOn fun y hy ↦
            bAdicShiftPoint_mem_unitCube hbpos hℓ hc_lt (fun j ↦ by
              split_ifs <;> [exact (r j).isLt; exact (r' j).isLt]) hy)
      exact ((halt.congr fun y _ ↦ by
        rw [MixedWeakDeriv.alternatingSum_real_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 2; ext j
        simp only [MixedWeakDeriv.boxCorner_apply, bAdicShiftPoint_def]
        split_ifs <;> rfl).pow 2).integrableOn_compact hc_unit
    have hpt_y : ∀ y ∈ unitCube d,
        ((b : ℝ) ^ L)⁻¹ * ∑ c ∈ Cset, ∑ r : Fin d → Fin b,
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
              (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 ≤
          (b : ℝ) ^ d * ((b : ℝ) - 1) ^ (2 * d) * (b : ℝ) ^ (-(2 * α * (L : ℝ))) *
            generalizedVitaliVarReal α f ^ 2 := by
      intro y hy
      rw [Finset.sum_comm]
      have hrr' : ∀ r : Fin d → Fin b,
          ∀ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
            ((b : ℝ) ^ L)⁻¹ * ∑ c ∈ Cset,
                (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                  (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 ≤
              ((b : ℝ) - 1) ^ d * (b : ℝ) ^ (-(2 * α * (L : ℝ))) *
                generalizedVitaliVarReal α f ^ 2 := by
        intro r r' hr'
        have hne_nat : ∀ j, (r j).1 ≠ (r' j).1 := fun j h ↦
          (Finset.mem_filter.1 hr').2 j (Fin.ext h.symm)
        let π := bAdicBetweenPrepartition hbpos hℓ (fun j ↦ (r j).isLt) (fun j ↦ (r' j).isLt)
          hne_nat hy
        have hsum_c : ((b : ℝ) ^ L)⁻¹ * ∑ c ∈ Cset,
              (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 ≤
            ((b : ℝ) - 1) ^ d * (b : ℝ) ^ (-(2 * α * (L : ℝ))) * vitaliPartitionSumSq α f π := by
          rw [Finset.mul_sum, vitaliPartitionSumSq_def, bAdicBetweenPrepartition_boxes,
            Finset.sum_map, Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          dsimp only [Function.Embedding.coeFn_mk]
          let J := bAdicBetweenBox hbpos ℓ c (fun j ↦ (r j).1) (fun j ↦ (r' j).1) hne_nat y
          set v : ℝ := volume.real (BoxIntegral.Box.Icc J)
          have hv_pos : 0 < v := volume_real_boxIcc_pos J
          have hv_lo := volume_real_bAdicBetweenBox_ge hbpos ℓ c (fun j ↦ (r j).1)
            (fun j ↦ (r' j).1) hne_nat y
          have hv_hi := volume_real_bAdicBetweenBox_le hbpos ℓ c (fun j ↦ (r j).1)
            (fun j ↦ (r' j).1) (fun j ↦ (r j).isLt) (fun j ↦ (r' j).isLt) hne_nat y
          have hbox_eq : (MixedWeakDeriv.alternatingSum f
                (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 =
              v ^ (2 * α - 1) * (v * (|J.alternatingSum f| / v ^ α) ^ 2) := by
            have halt_abs := abs_alternatingSum_bAdicShift_eq hbpos f ℓ c
              (fun j ↦ (r j).1) (fun j ↦ (r' j).1) hne_nat y
            rw [← sq_abs (MixedWeakDeriv.alternatingSum f _ _), halt_abs]
            have hvα : v ^ α ≠ 0 := (Real.rpow_pos_of_pos hv_pos α).ne'
            have hpow_v : v ^ (2 * α - 1) * v / (v ^ α) ^ 2 = 1 := by
              calc v ^ (2 * α - 1) * v / (v ^ α) ^ 2
                  = v ^ (2 * α - 1) * v ^ (1 : ℝ) / (v ^ α) ^ (2 : ℝ) := by simp
                _ = v ^ (2 * α) / v ^ (2 * α) := by
                    rw [← Real.rpow_add hv_pos, ← Real.rpow_mul hv_pos.le,
                      show 2 * α - 1 + 1 = 2 * α by ring, show α * 2 = 2 * α by ring]
                _ = 1 := div_self (Real.rpow_pos_of_pos hv_pos _).ne'
            calc |J.alternatingSum f| ^ 2
                = (v ^ (2 * α - 1) * v / (v ^ α) ^ 2) * |J.alternatingSum f| ^ 2 := by
                  rw [hpow_v, one_mul]
              _ = v ^ (2 * α - 1) * (v * (|J.alternatingSum f| / v ^ α) ^ 2) := by ring
          rw [hbox_eq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (inv_pow_mul_vol_rpow_le hb hα0 hα1 hv_lo hv_hi)
            (mul_nonneg hv_pos.le (sq_nonneg _))
        have hb1 : 0 ≤ (b : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
          linarith
        exact hsum_c.trans (mul_le_mul_of_nonneg_left
          (vitaliPartitionSumSq_le_generalizedVitaliVarReal_sq_of_prepartition α f hfin π)
          (mul_nonneg (pow_nonneg hb1 _) (Real.rpow_nonneg hbR.le _)))
      have hfilt_card : ∀ r : Fin d → Fin b,
          (Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j)).card = (b - 1) ^ d := by
        intro r
        have heq : Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j) =
            Fintype.piFinset fun j : Fin d ↦ Finset.univ.erase (r j) := by
          ext r'; simp [Fintype.mem_piFinset]
        rw [heq, Fintype.card_piFinset]
        simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
      have hswap_rr' : ∑ r : Fin d → Fin b, ∑ c ∈ Cset,
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
              (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 =
          ∑ r : Fin d → Fin b,
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j), ∑ c ∈ Cset,
              (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      rw [hswap_rr', Finset.mul_sum]
      calc ∑ r : Fin d → Fin b, ((b : ℝ) ^ L)⁻¹ *
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j), ∑ c ∈ Cset,
                (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                  (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2
          ≤ ∑ r : Fin d → Fin b,
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
                ((b : ℝ) - 1) ^ d * (b : ℝ) ^ (-(2 * α * (L : ℝ))) *
                  generalizedVitaliVarReal α f ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun r' hr' ↦ hrr' r r' hr'
        _ = (b : ℝ) ^ d * (((b : ℝ) - 1) ^ d * (((b : ℝ) - 1) ^ d *
              (b : ℝ) ^ (-(2 * α * (L : ℝ))) * generalizedVitaliVarReal α f ^ 2)) := by
            rw [Finset.sum_congr rfl fun r _ ↦ by
                rw [Finset.sum_const, hfilt_card r, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_sub hbpos, Nat.cast_one],
              Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        _ = _ := by rw [show 2 * d = d + d by ring, pow_add]; ring
    have hb1_nn : 0 ≤ (b : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
      linarith
    have hpow_comb : ((b : ℝ) ^ L)⁻¹ ^ 2 * (b : ℝ) ^ M *
          (((b : ℝ) ^ d)⁻¹ * ((b : ℝ) - 1) ^ d) * (b : ℝ) ^ L =
        ((b : ℝ) ^ d)⁻¹ ^ 2 * ((b : ℝ) - 1) ^ d := by
      have hpow_L : (b : ℝ) ^ L = (b : ℝ) ^ M * (b : ℝ) ^ d := by rw [hL_eq, pow_add]
      have hbM0 : (b : ℝ) ^ M ≠ 0 := pow_ne_zero _ hbR.ne'
      have hbd0 : (b : ℝ) ^ d ≠ 0 := pow_ne_zero _ hbR.ne'
      rw [hpow_L]; field_simp
    calc ((b : ℝ) ^ L)⁻¹ ^ 2 * (b : ℝ) ^ M * ∑ c ∈ Cset, ∑ κ ∈ Kset, ‖G κ c‖ ^ 2
        ≤ ((b : ℝ) ^ L)⁻¹ ^ 2 * (b : ℝ) ^ M *
            ∑ c ∈ Cset, (((b : ℝ) ^ d)⁻¹ * ((b : ℝ) - 1) ^ d *
              ∫ y in unitCube d, ∑ r : Fin d → Fin b,
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
                  (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                    (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG_bound) (by positivity)
      _ = ((b : ℝ) ^ L)⁻¹ ^ 2 * (b : ℝ) ^ M * (((b : ℝ) ^ d)⁻¹ * ((b : ℝ) - 1) ^ d) *
            ((b : ℝ) ^ L * ∫ y in unitCube d, ((b : ℝ) ^ L)⁻¹ * ∑ c ∈ Cset, ∑ r : Fin d → Fin b,
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
                (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                  (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2) := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ hint_c, integral_const_mul]
          have hbL0 : (b : ℝ) ^ L ≠ 0 := pow_ne_zero _ hbR.ne'
          field_simp
      _ = ((b : ℝ) ^ d)⁻¹ ^ 2 * ((b : ℝ) - 1) ^ d *
            ∫ y in unitCube d, ((b : ℝ) ^ L)⁻¹ * ∑ c ∈ Cset, ∑ r : Fin d → Fin b,
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin d → Fin b ↦ ∀ j, r' j ≠ r j),
                (MixedWeakDeriv.alternatingSum f (bAdicShiftPoint b ℓ c (fun j ↦ (r j).1) y)
                  (bAdicShiftPoint b ℓ c (fun j ↦ (r' j).1) y)) ^ 2 := by
          rw [← mul_assoc, hpow_comb]
      _ ≤ ((b : ℝ) ^ d)⁻¹ ^ 2 * ((b : ℝ) - 1) ^ d *
            ∫ _y in unitCube d, ((b : ℝ) ^ d * ((b : ℝ) - 1) ^ (2 * d) *
              (b : ℝ) ^ (-(2 * α * (L : ℝ))) * generalizedVitaliVarReal α f ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on ?_
              (integrableOn_const (by rw [unitCube_volume_eq_one_seb]; simp))
              (unitCube_measurableSet_seb d) hpt_y)
            (mul_nonneg (by positivity) (pow_nonneg hb1_nn _))
          exact ((integrable_finsetSum _ hint_c).const_mul _)
      _ = (((b : ℝ) - 1) ^ 3 / (b : ℝ)) ^ d * (b : ℝ) ^ (-(2 * α * (∑ j : Fin d, ℓ j : ℝ))) *
            generalizedVitaliVarReal α f ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, unitCube_volume_eq_one_seb,
            ENNReal.toReal_one, one_mul]
          have hbd0 : (b : ℝ) ^ d ≠ 0 := pow_ne_zero _ hbR.ne'
          have hL_cast : (L : ℝ) = ∑ j : Fin d, (ℓ j : ℝ) := Nat.cast_sum _ _
          rw [hL_cast, div_pow, show (((b : ℝ) - 1) ^ 3) ^ d =
              ((b : ℝ) - 1) ^ d * ((b : ℝ) - 1) ^ (2 * d) from by
            rw [← pow_mul, ← pow_add, show d + 2 * d = 3 * d by ring]]
          field_simp

/-- Dick–Pillichshammer shell energy upper bound for positive precision coordinates `∀ j, 0 < ℓ j`
and `0 < α ≤ 1`. -/
theorem walshShellEnergy_le_of_pos_of_generalizedVitaliVar {b d : ℕ} (hb : 1 < b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 0 < ℓ j)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f (unitCube d))
    (hfin : generalizedVitaliVar α f ≠ ∞) :
    walshShellEnergy b ℓ f ≤
      (((b : ℝ) - 1) ^ 3 / (b : ℝ)) ^ d * (b : ℝ) ^ (-(2 * α * (∑ j : Fin d, ℓ j : ℝ))) *
        generalizedVitaliVarReal α f ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hℓ0 : ℓ = 0 := funext fun j ↦ j.elim0
    subst hℓ0
    rw [walshShellEnergy_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, neg_zero, Real.rpow_zero,
      pow_zero, one_mul]
    have h0 : ∫ x in unitCube 0, f x = (unitBox 0).alternatingSum f := by
      have hconst : (fun x : Fin 0 → ℝ ↦ f x) = fun _ ↦ f 0 := funext fun x ↦ by
        congr 1; ext j; exact j.elim0
      rw [hconst, setIntegral_const, smul_eq_mul, measureReal_def, unitCube_volume_eq_one_seb,
        ENNReal.toReal_one, one_mul, BoxIntegral.Box.alternatingSum_def,
        MixedWeakDeriv.alternatingSum_zero_dim]
    rw [h0, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_alternatingSum_unitBox_le_generalizedVitaliVarReal α f hfin) 2
  · exact walshShellEnergy_le_of_pos_dim_pos hb hd hα0 hα1 hℓ hf hfin

/-- Dick–Pillichshammer shell energy bound for arbitrary nonzero `ℓ : Fin s → ℕ` (`0 < α ≤ 1`),
expressed via the generalized Vitali variation of the coordinate marginal on
`u = Finset.univ.filter (fun j ↦ ℓ j ≠ 0)`. -/
theorem walshShellEnergy_le_of_generalizedVitaliVar {b s : ℕ} (hb : 1 < b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ℓ : Fin s → ℕ} (hℓ : ℓ ≠ 0)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hfin : generalizedVitaliVar α (unitCubeMarginal
      (Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0) f) ≠ ∞) :
    let u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
    walshShellEnergy b ℓ f ≤
      (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s *
        (b : ℝ) ^ (-(2 * α * (∑ j : Fin s, ℓ j : ℝ))) *
        generalizedVitaliVarReal α (unitCubeMarginal u f) ^ 2 := by
  intro u
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hℓ
  simp only [Pi.zero_apply] at hj₀
  have hu_pos : 0 < u.card := Finset.card_pos.2 ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩⟩
  have hc_unit : IsCompact (unitCube s) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf_int : IntegrableOn f (unitCube s) volume := hf.integrableOn_compact hc_unit
  let ℓu : Fin u.card → ℕ := fun i ↦ ℓ (coordSplitEquiv u (Sum.inl i))
  have hℓu_pos : ∀ i : Fin u.card, 0 < ℓu i := fun i ↦
    Nat.pos_of_ne_zero (Finset.mem_filter.1 (coordSplitEquiv_inl_mem u i)).2
  have hsum_eq : (∑ i : Fin u.card, (ℓu i : ℝ)) = ∑ j : Fin s, (ℓ j : ℝ) := by
    have hsplit := Fintype.sum_equiv (coordSplitEquiv u) (fun x ↦ (ℓ (coordSplitEquiv u x) : ℝ))
      (fun j ↦ (ℓ j : ℝ)) fun _ ↦ rfl
    rw [← hsplit, Fintype.sum_sum_type]
    have hright : ∑ j : Fin uᶜ.card, (ℓ (coordSplitEquiv u (Sum.inr j)) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_contra hne
        exact coordSplitEquiv_inr_notMem u j
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.cast_ne_zero.1 hne⟩)
    rw [hright, add_zero]
  have hbound := walshShellEnergy_le_of_pos_dim_pos hb hu_pos hα0 hα1 hℓu_pos
    (continuousOn_unitCubeMarginal u hf) hfin
  rw [← walshShellEnergy_eq_unitCubeMarginal hb ℓ hf_int, hsum_eq] at hbound
  have hbase_le : (((b : ℝ) - 1) ^ 3 / (b : ℝ)) ^ u.card ≤
      (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ s := by
    have h1 : (1 : ℝ) ≤ max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ)) := le_max_left _ _
    have h0 : 0 ≤ ((b : ℝ) - 1) ^ 3 / (b : ℝ) := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      exact div_nonneg (pow_nonneg (by linarith) 3) (by linarith)
    have hpow1 : (((b : ℝ) - 1) ^ 3 / (b : ℝ)) ^ u.card ≤
        (max 1 (((b : ℝ) - 1) ^ 3 / (b : ℝ))) ^ u.card :=
      pow_le_pow_left₀ h0 (le_max_right _ _) u.card
    have hu_le : u.card ≤ s := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)
    exact hpow1.trans (pow_le_pow_right₀ h1 hu_le)
  refine hbound.trans ?_
  have hnonneg : 0 ≤ (b : ℝ) ^ (-(2 * α * (∑ j : Fin s, ℓ j : ℝ))) *
      generalizedVitaliVarReal α (unitCubeMarginal u f) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _) (sq_nonneg _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbase_le hnonneg

end QMC
