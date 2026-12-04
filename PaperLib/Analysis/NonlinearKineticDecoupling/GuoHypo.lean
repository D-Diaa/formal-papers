/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypoCombine

/-!
# Hypocoercive Energy Estimates for Regular Approximate Boltzmann Solutions

This module combines the microscopic energy identity (`GuoDiss`) with the macroscopic
hypocoercivity differential inequality (`GuoHypoCombine`) to prove:
1. Norm equivalence between `hypoEnergy` and `phaseNormSq` using `phaseZeroNormSq` so that
   the macroscopic parameter `η` depends only on the `β = 0` weight `μ 0 = 1`.
2. Conserved-moment propagation along `IsGuoApproxPdeSolOn` and macroscopic Poincaré closure.
3. Hierarchical weight selection `μ : ℕ → ℝ` for the microscopic dissipation levels.
4. Global-in-time `H^N` small-data exponential decay and inductive tame `H^m` energy estimates.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section EnergyNormEquivalence

/-- Weighted microscopic Sobolev energy
`∑_{|α|+|β|≤m} μ(|β|) ‖∂_x^α ∂_v^β H‖_{L^2}^2`. -/
noncomputable def microEnergy (d m : ℕ) (μ : ℕ → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d m,
    μ (∑ i, p.2 i) *
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2

@[simp]
lemma microEnergy_def (d m : ℕ) (μ : ℕ → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    microEnergy d m μ H =
      ∑ p ∈ phaseMultiIndices d m,
        μ (∑ i, p.2 i) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := rfl

/-- Total hypocoercive Lyapunov functional `microEnergy + η * macroHypoFunc`. -/
noncomputable def hypoEnergy (d m : ℕ) (μ : ℕ → ℝ) (η : ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  microEnergy d m μ H + η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H

@[simp]
lemma hypoEnergy_def (d m : ℕ) (μ : ℕ → ℝ) (η : ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    hypoEnergy d m μ η H =
      microEnergy d m μ H + η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H := rfl

lemma phaseZeroNormSq_le_microEnergy {d m : ℕ} {μ : ℕ → ℝ}
    (hμ₀ : μ 0 = 1) (hμ_nn : ∀ k ≤ m, 0 ≤ μ k)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseZeroNormSq d m H ≤ microEnergy d m μ H := by
  rw [phaseZeroNormSq_def, microEnergy_def]
  have heq : (∑ α ∈ torusMultiIndices d m,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv α 0 H q.1 q.2) ^ 2) =
      ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ p.2 = 0),
        μ (∑ i, p.2 i) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := by
    refine Finset.sum_bij (fun α _ ↦ (α, 0)) ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter, mem_phaseMultiIndices]
      exact ⟨by simpa using mem_torusMultiIndices.mp hα, rfl⟩
    · intro α₁ _ α₂ _ h; exact (Prod.mk.inj h).1
    · intro p hp
      rw [Finset.mem_filter, mem_phaseMultiIndices] at hp
      refine ⟨p.1, mem_torusMultiIndices.mpr (by omega), Prod.ext rfl hp.2.symm⟩
    · intro α _
      simp only [Pi.zero_apply, Finset.sum_const_zero, hμ₀, one_mul]
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ ?_
  have hp_ord : ∑ i, p.2 i ≤ m := by
    have := mem_phaseMultiIndices.mp hp
    omega
  exact mul_nonneg (hμ_nn _ hp_ord) (integral_nonneg fun _ ↦ sq_nonneg _)

lemma microEnergy_bounds {d m : ℕ} {μ : ℕ → ℝ} {μmin μmax : ℝ}
    (hmin : ∀ k ≤ m, μmin ≤ μ k) (hmax : ∀ k ≤ m, μ k ≤ μmax)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    μmin * phaseNormSq d m H ≤ microEnergy d m μ H ∧
      microEnergy d m μ H ≤ μmax * phaseNormSq d m H := by
  rw [microEnergy_def, phaseNormSq_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun p hp ↦ ?_, Finset.sum_le_sum fun p hp ↦ ?_⟩
  · have hp_ord : ∑ i, p.2 i ≤ m := by have := mem_phaseMultiIndices.mp hp; omega
    exact mul_le_mul_of_nonneg_right (hmin _ hp_ord) (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hp_ord : ∑ i, p.2 i ≤ m := by have := mem_phaseMultiIndices.mp hp; omega
    exact mul_le_mul_of_nonneg_right (hmax _ hp_ord) (integral_nonneg fun _ ↦ sq_nonneg _)

lemma hypoEnergy_equiv {d m : ℕ} (_hm : 1 ≤ m) {μ : ℕ → ℝ} {μmin μmax η Ceq : ℝ}
    (hμ₀ : μ 0 = 1) (hmin_pos : 0 < μmin)
    (hmin : ∀ k ≤ m, μmin ≤ μ k) (hmax : ∀ k ≤ m, μ k ≤ μmax)
    (hη_nn : 0 ≤ η) (hCeq_nn : 0 ≤ Ceq) (hη_bd : η * Ceq ≤ 1 / 2)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (_hH_sm : IsPhaseSmooth d m H)
    (_hH_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume))
    (hmacro : |macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H| ≤
      Ceq * phaseZeroNormSq d m H) :
    (1 / 2 : ℝ) * μmin * phaseNormSq d m H ≤ hypoEnergy d m μ η H ∧
      hypoEnergy d m μ η H ≤ (μmax + η * Ceq) * phaseNormSq d m H := by
  have hμ_nn : ∀ k ≤ m, 0 ≤ μ k := fun k hk ↦ hmin_pos.le.trans (hmin k hk)
  have hmicro := microEnergy_bounds hmin hmax H
  have hzero_le : phaseZeroNormSq d m H ≤ microEnergy d m μ H :=
    phaseZeroNormSq_le_microEnergy hμ₀ hμ_nn H
  have habs : |η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H| ≤
      (1 / 2 : ℝ) * phaseZeroNormSq d m H := by
    rw [abs_mul, abs_of_nonneg hη_nn]
    calc η * |macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H|
        ≤ η * (Ceq * phaseZeroNormSq d m H) := mul_le_mul_of_nonneg_left hmacro hη_nn
      _ = (η * Ceq) * phaseZeroNormSq d m H := by ring
      _ ≤ (1 / 2 : ℝ) * phaseZeroNormSq d m H :=
          mul_le_mul_of_nonneg_right hη_bd (phaseZeroNormSq_nonneg d m H)
  have hlow : (1 / 2 : ℝ) * μmin * phaseNormSq d m H ≤ hypoEnergy d m μ η H := by
    have hab := (abs_le.mp habs).1
    have hsplit : hypoEnergy d m μ η H =
        (1 / 2 : ℝ) * microEnergy d m μ H +
          ((1 / 2 : ℝ) * microEnergy d m μ H +
            η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H) := by
      rw [hypoEnergy_def]; ring
    rw [hsplit]
    have h1 : (1 / 2 : ℝ) * (μmin * phaseNormSq d m H) ≤
        (1 / 2 : ℝ) * microEnergy d m μ H :=
      mul_le_mul_of_nonneg_left hmicro.1 (by norm_num)
    have h2 : 0 ≤ (1 / 2 : ℝ) * microEnergy d m μ H +
        η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H := by linarith
    linarith
  have hhigh : hypoEnergy d m μ η H ≤ (μmax + η * Ceq) * phaseNormSq d m H := by
    rw [hypoEnergy_def]
    have hab := (abs_le.mp (show |η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H| ≤
        η * Ceq * phaseZeroNormSq d m H by
      rw [abs_mul, abs_of_nonneg hη_nn, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmacro hη_nn)).2
    have hz_le_p := phaseZeroNormSq_le_phaseNormSq d m H
    have hηC : 0 ≤ η * Ceq := mul_nonneg hη_nn hCeq_nn
    calc microEnergy d m μ H + η * macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) H
        ≤ μmax * phaseNormSq d m H + η * Ceq * phaseZeroNormSq d m H := add_le_add hmicro.2 hab
      _ ≤ μmax * phaseNormSq d m H + η * Ceq * phaseNormSq d m H :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_le_p hηC)
      _ = (μmax + η * Ceq) * phaseNormSq d m H := by ring
  exact ⟨hlow, hhigh⟩

end EnergyNormEquivalence

section ConservedMoments

lemma zero_moments_of_isVillaniGuoInitialPerturbation {d N : ℕ} (hd : 2 ≤ d)
    {δN : ℝ} {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₀ : IsVillaniGuoInitialPerturbation N δN h₀) :
    ∀ j : Fin (d + 2),
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h₀ q.1 q.2 * guoBasis d j q.2) = 0 := by
  obtain ⟨ha0, hb0, hc0⟩ := conserved_moments_zero_of_isVillaniGuoInitialPerturbation hd hh₀
  have hh_sm : IsPhaseSmooth d (0 + (d + 3) : ℕ) h₀ := fun x₀ ↦
    (hh₀.2.1 x₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh_bdd := HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top (N := 0 + (d + 3))
    le_rfl hh_sm (hh₀.2.2.2.2.2.2.2.2.1 (0 + (d + 3)))
  intro j
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h₀ q.1 q.2 * guoBasis d j q.2) (volume.prod volume) :=
    integrable_phase_mul_guoBasis (hh_bdd.of_le (by omega)) j
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  by_cases hj0 : j.1 = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    exact ha0
  · by_cases hjd : j.1 ≤ d
    · let i : Fin d := ⟨j.1 - 1, by omega⟩
      have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hj']
      exact hb0 i
    · have hj_last : j = ⟨d + 1, by omega⟩ :=
        Fin.ext (by have hlt : (j : ℕ) < d + 2 := j.isLt; dsimp; omega)
      rw [hj_last]
      exact hc0

lemma macro_integrals_zero_of_isGuoApproxPdeSolOn {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ) {Mθ : ℝ}
    (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h)
    (h0 : ∀ j : Fin (d + 2),
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h 0 q.1 q.2 * guoBasis d j q.2) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ x : UnitAddTorus (Fin d), macroA d (h t) x) = 0 ∧
      (∀ i : Fin d, (∫ x : UnitAddTorus (Fin d), macroB d (h t) i x) = 0) ∧
      (∫ x : UnitAddTorus (Fin d), macroC d (h t) x) = 0 := by
  have hcons := fun j ↦
    conserved_moments_zero_of_pde hd hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad hs h0 ht j
  have hrew : ∀ j : Fin (d + 2),
      (∫ x : UnitAddTorus (Fin d), macroPairing d (h t) (guoBasis d j) x) = 0 := by
    intro j
    have hint := integrable_phase_mul_guoBasis (hs.hasPhaseBoundedDerivs ht 0) j
    have heq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h t q.1 q.2 * guoBasis d j q.2) =
        ∫ x : UnitAddTorus (Fin d), macroPairing d (h t) (guoBasis d j) x := by
      rw [Measure.volume_eq_prod, integral_prod _ hint]
      rfl
    rw [← heq, hcons j]
  exact ⟨hrew 0, fun i ↦ hrew ⟨i.1 + 1, by omega⟩, hrew ⟨d + 1, by omega⟩⟩

lemma phaseMacroNormSq_le_macroGradTotal_of_sol {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ) {Mθ : ℝ}
    (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (hθ_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h)
    (h0 : ∀ j : Fin (d + 2),
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h 0 q.1 q.2 * guoBasis d j q.2) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    phaseMacroNormSq d m (h t) ≤
      ((torusMultiIndices d m).card : ℝ) * max 1 (4 * Real.pi ^ 2)⁻¹ *
        macroGradTotal d m (h t) := by
  obtain ⟨ha0, hb0, hc0⟩ :=
    macro_integrals_zero_of_isGuoApproxPdeSolOn hd hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad hs h0 ht
  exact (phaseMacroNormSq_le_macroGrad hd hm
    (hs.hasPhaseBoundedDerivs ht (m + 1)) ha0 hb0 hc0).trans_eq
    (by rw [macroGradTotal_def])

end ConservedMoments

section MicroEnergyHierarchy

/-- Microscopic collision dissipation at velocity-derivative order `k`. -/
noncomputable def levelDiss (d m : ℕ) (γ : ℝ) (b : ℝ → ℝ) (k : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  if k = 0 then phaseZeroDissSq d γ b m H
  else ∑ p ∈ phaseMultiIndices d m,
    if ∑ i, p.2 i = k then
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
    else 0

lemma levelDiss_nonneg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m k : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ levelDiss d m γ b k H := by
  rw [levelDiss]
  split_ifs
  · exact phaseZeroDissSq_nonneg hd hγ₀ hγ₁ hb m H
  · obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
      (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
    refine Finset.sum_nonneg fun p _ ↦ ?_
    split_ifs
    · exact integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)
    · exact le_rfl

lemma phaseDissSq_eq_sum_levelDiss (d m : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseDissSq d γ b m H = ∑ k ∈ Finset.range (m + 1), levelDiss d m γ b k H := by
  have hsplit : ∑ k ∈ Finset.range (m + 1), levelDiss d m γ b k H =
      levelDiss d m γ b 0 H +
        ∑ k ∈ Finset.Icc 1 m, levelDiss d m γ b k H := by
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
  rw [hsplit]
  have h0 : levelDiss d m γ b 0 H = phaseZeroDissSq d γ b m H := by simp [levelDiss]
  rw [h0, phaseDissSq_def, phaseZeroDissSq_def]
  congr 1
  have hk_ne0 : ∀ k ∈ Finset.Icc 1 m, k ≠ 0 := fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).1; omega
  have hIcc : ∑ k ∈ Finset.Icc 1 m, levelDiss d m γ b k H =
      ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ phaseMultiIndices d m,
        if ∑ i, p.2 i = k then
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
        else 0 := Finset.sum_congr rfl fun k hk ↦ by simp [levelDiss, hk_ne0 k hk]
  rw [hIcc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ord : ∑ i, p.2 i ≤ m := by have := mem_phaseMultiIndices.mp hp; omega
  by_cases h1 : 1 ≤ ∑ i, p.2 i
  · simp only [h1, ↓reduceIte]
    rw [Finset.sum_ite_eq_of_mem]
    exact Finset.mem_Icc.mpr ⟨h1, hp_ord⟩
  · simp only [h1, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hne : ∑ i, p.2 i ≠ k := by omega
    rw [ite_eq_right fun h0 ↦ absurd h0 hne]

private lemma integral_nu_torus_sq_le_zeroDiss {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ CP : ℝ, 0 ≤ CP ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d m H → HasPhaseNuNorm d γ b m H →
        ∀ {α : Fin d → ℕ}, ∑ i, α i ≤ m →
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv α 0 H q.1 q.2) ^ 2) ≤
            2 * phaseZeroDissSq d γ b m H + 2 * CP * phaseMacroNormSq d m H := by
  obtain ⟨CP, hCP_nn, hCP⟩ := guoNuNormSq_guoMacroProj_le_sq hd hγ₀ hγ₁ hb
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  refine ⟨CP, hCP_nn, fun {H} hH_sm hH_nu {α} hα ↦ ?_⟩
  have hα_ord : ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ m := by simpa using hα
  have hα_ord' :
      ((0 + ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i : ℕ) : WithTop ℕ∞) ≤ m := by
    norm_cast; omega
  let Hα := phasePartialDeriv α 0 H
  have hsm_α : IsPhaseSmooth d 0 Hα :=
    IsPhaseSmooth.phasePartialDeriv_smooth α 0 (hH_sm.of_le hα_ord')
  have hf_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (Hα q.1 q.2) ^ 2) (volume.prod volume) :=
    hH_nu (α, 0) (mem_phaseMultiIndices.mpr hα_ord)
  have hf_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Hα q.1 q.2) ^ 2) (volume.prod volume) :=
    hH_nu.integrable_sq hd hγ₀ hγ₁ hb hH_sm hα_ord
  have hP_sm : StronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoMacroProj d (Hα q.1) q.2) := by
    have hterm : ∀ j : Fin (d + 2), StronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (∫ w, Hα q.1 w * guoBasis d j w) * guoBasis d j q.2) := fun j ↦ by
      have hm0 : StronglyMeasurable
          (Function.uncurry (fun x w ↦ Hα x w * guoBasis d j w)) :=
        hsm_α.continuous.stronglyMeasurable.mul
          ((measurable_guoBasis d j).stronglyMeasurable.comp_measurable measurable_snd)
      exact hm0.integral_prod_right'.comp_measurable measurable_fst |>.mul
        ((measurable_guoBasis d j).stronglyMeasurable.comp_measurable measurable_snd)
    have hP_eq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoMacroProj d (Hα q.1) q.2) =
        ∑ j : Fin (d + 2), fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (∫ w, Hα q.1 w * guoBasis d j w) * guoBasis d j q.2 := by
      ext q; rw [Finset.sum_apply]; rfl
    rw [hP_eq]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ hterm j
  have hnu_sm : StronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2) :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁
      b).continuous.measurable.stronglyMeasurable).comp_measurable measurable_snd
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), guoNuMem d γ b (Hα x) :=
    hH_nu.ae_guoNuMem hH_sm hα_ord
  have hP_sq_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoMacroProj d (Hα q.1) q.2) ^ 2) (volume.prod volume) := by
    have hae_P : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
        Integrable (fun v ↦ (guoMacroProj d (Hα x) v) ^ 2) volume ∧
        (∫ v, (guoMacroProj d (Hα x) v) ^ 2) ≤ ∫ v, (Hα x v) ^ 2 := by
      filter_upwards [hae_nu] with x hx
      have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb (Hα x)
      have hP_l2 := hP_nu.mem_l2 hd hγ₀ hγ₁ hb
      have hH_l2 := hx.mem_l2 hd hγ₀ hγ₁ hb
      have hsub_l2 := (hx.sub hd hγ₀ hγ₁ hb hP_nu).mem_l2 hd hγ₀ hγ₁ hb
      have hcr_int := integrable_mul_of_sq_integrable (hx.1.sub hP_nu.1) hP_nu.1 hsub_l2 hP_l2
      have hb_int : ∀ j : Fin (d + 2), Integrable (fun v ↦ Hα x v * guoBasis d j v) volume :=
        fun j ↦ integrable_mul_of_sq_integrable hx.1
          (measurable_guoBasis d j).aestronglyMeasurable hH_l2
          ((guoNuMem_guoBasis hd hγ₀ hγ₁ hb j).mem_l2 hd hγ₀ hγ₁ hb)
      have hcr0 := integral_sub_guoMacroProj_mul_guoMacroProj (g := Hα x) hd hb_int
      have hid : (fun v ↦ (Hα x v) ^ 2) = fun v ↦
          ((Hα x v - guoMacroProj d (Hα x) v) ^ 2 + (guoMacroProj d (Hα x) v) ^ 2) +
            2 * ((Hα x v - guoMacroProj d (Hα x) v) * guoMacroProj d (Hα x) v) := by
        ext v; ring
      have hpy : (∫ v, (Hα x v) ^ 2) =
          (∫ v, (Hα x v - guoMacroProj d (Hα x) v) ^ 2) +
            ∫ v, (guoMacroProj d (Hα x) v) ^ 2 := by
        dsimp only [Pi.sub_apply] at hsub_l2 hcr_int
        have hsum12 : Integrable (fun v ↦
            (Hα x v - guoMacroProj d (Hα x) v) ^ 2 + (guoMacroProj d (Hα x) v) ^ 2) volume :=
          hsub_l2.add hP_l2
        have hcr2 : Integrable (fun v ↦
            2 * ((Hα x v - guoMacroProj d (Hα x) v) * guoMacroProj d (Hα x) v)) volume :=
          hcr_int.const_mul 2
        rw [hid, integral_add hsum12 hcr2, integral_add hsub_l2 hP_l2,
          integral_const_mul, hcr0, mul_zero, add_zero]
      exact ⟨hP_l2, by
        linarith [integral_nonneg (μ := volume) fun v ↦
          sq_nonneg (Hα x v - guoMacroProj d (Hα x) v)]⟩
    have hae_m : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoMacroProj d (Hα q.1) q.2) ^ 2) (volume.prod volume) :=
      (hP_sm.pow 2).aestronglyMeasurable
    rw [integrable_prod_iff hae_m]
    refine ⟨hae_P.mono fun _ hx ↦ hx.1, (hf_l2.integral_prod_left).mono'
      hae_m.norm.integral_prod_right' ?_⟩
    filter_upwards [hae_P] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))]
    exact hx.2
  have hP_nu_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2) (volume.prod volume) := by
    have hae_m : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2)
        (volume.prod volume) :=
      (hnu_sm.mul (hP_sm.pow 2)).aestronglyMeasurable
    rw [integrable_prod_iff hae_m]
    have hae_x : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
        Integrable (fun v ↦ guoCollisionFreq d γ b v * (guoMacroProj d (Hα x) v) ^ 2) volume ∧
        (∫ v, ‖guoCollisionFreq d γ b v * (guoMacroProj d (Hα x) v) ^ 2‖) ≤
          CP * ∫ v, (guoMacroProj d (Hα x) v) ^ 2 := by
      filter_upwards [hae_nu] with x _
      have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb (Hα x)
      refine ⟨hP_nu.2, ?_⟩
      have hne : (∫ v, ‖guoCollisionFreq d γ b v * (guoMacroProj d (Hα x) v) ^ 2‖) =
          guoNuNormSq d γ b (guoMacroProj d (Hα x)) := by
        rw [guoNuNormSq_def]
        exact integral_congr_ae (.of_forall fun v ↦
          Real.norm_of_nonneg (mul_nonneg (hν_nn v) (sq_nonneg _)))
      rw [hne]; exact hCP (Hα x)
    refine ⟨hae_x.mono fun _ hx ↦ hx.1, (hP_sq_int.integral_prod_left.const_mul CP).mono'
      hae_m.norm.integral_prod_right' ?_⟩
    filter_upwards [hae_x] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hx.2
  have hrem_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2)
      (volume.prod volume) := by
    have hae_m : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2)
        (volume.prod volume) :=
      (hnu_sm.mul ((hsm_α.continuous.stronglyMeasurable.sub hP_sm).pow 2)).aestronglyMeasurable
    refine ((hf_nu.const_mul 2).add (hP_nu_int.const_mul 2)).mono' hae_m (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _))]
    have hsq : (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2 ≤
        2 * (Hα q.1 q.2) ^ 2 + 2 * (guoMacroProj d (Hα q.1) q.2) ^ 2 := by
      nlinarith [sq_nonneg (Hα q.1 q.2 + guoMacroProj d (Hα q.1) q.2)]
    dsimp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left hsq (hν_nn q.2)).trans_eq (by ring)
  have hpt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (Hα q.1 q.2) ^ 2 ≤
        2 * (guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2) +
          2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2) := fun q ↦ by
    have hsq : (Hα q.1 q.2) ^ 2 ≤ 2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2 +
        2 * (guoMacroProj d (Hα q.1) q.2) ^ 2 := by
      nlinarith [sq_nonneg (Hα q.1 q.2 - 2 * guoMacroProj d (Hα q.1) q.2)]
    exact (mul_le_mul_of_nonneg_left hsq (hν_nn q.2)).trans_eq (by ring)
  have hmono : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (Hα q.1 q.2) ^ 2) ≤
      2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2) +
        2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2 := by
    rw [Measure.volume_eq_prod]
    have h1 := integral_mono hf_nu ((hrem_int.const_mul 2).add (hP_nu_int.const_mul 2)) hpt
    have h2 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (2 * (guoCollisionFreq d γ b q.2 *
                (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2) +
            2 * (guoCollisionFreq d γ b q.2 *
                (guoMacroProj d (Hα q.1) q.2) ^ 2)) ∂volume.prod volume) =
        2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2 ∂volume.prod volume) +
          2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (guoMacroProj d (Hα q.1) q.2) ^ 2 ∂volume.prod volume := by
      rw [integral_add (hrem_int.const_mul 2) (hP_nu_int.const_mul 2),
        integral_const_mul, integral_const_mul]
    exact h1.trans_eq h2
  have hP_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2) ≤
      CP * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (Hα q.1) q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hP_nu_int, integral_prod _ hP_sq_int,
      ← integral_const_mul]
    refine integral_mono hP_nu_int.integral_prod_left
      (hP_sq_int.integral_prod_left.const_mul CP) fun x ↦ hCP (Hα x)
  have hrem_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2) ≤
      phaseZeroDissSq d γ b m H := by
    rw [phaseZeroDissSq_def]
    exact Finset.single_le_sum (f := fun α' : Fin d → ℕ ↦
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α' 0 H q.1 q.2 -
              guoMacroProj d (phasePartialDeriv α' 0 H q.1) q.2) ^ 2)
      (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _))
      (mem_torusMultiIndices.mpr hα)
  have hM_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (Hα q.1) q.2) ^ 2) ≤ phaseMacroNormSq d m H := by
    rw [phaseMacroNormSq_def]
    exact Finset.single_le_sum (f := fun α' : Fin d → ℕ ↦
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoMacroProj d (phasePartialDeriv α' 0 H q.1) q.2) ^ 2)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (mem_torusMultiIndices.mpr hα)
  have hP_le2 : CP * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (Hα q.1) q.2) ^ 2) ≤ CP * phaseMacroNormSq d m H :=
    mul_le_mul_of_nonneg_left hM_le hCP_nn
  linarith [hmono, hP_le, hrem_le, hP_le2]

/-- Linear transport-and-$L$ microscopic pairing for multi-index `p`. -/
noncomputable def microLinTerm (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (p : (Fin d → ℕ) × (Fin d → ℕ))
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  2 * (-(∑ i : Fin d, (p.2 i : ℝ) *
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv (p.1 + Pi.single i 1)
            (fun r ↦ if r = i then p.2 r - 1 else p.2 r) H q.1 q.2 *
          phasePartialDeriv p.1 p.2 H q.1 q.2) -
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      phasePartialDeriv p.1 p.2 (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 *
        phasePartialDeriv p.1 p.2 H q.1 q.2)
/-- Nonlinear $\Gamma_\theta$ microscopic pairing for multi-index `p`. -/
noncomputable def microGamTerm (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (p : (Fin d → ℕ) × (Fin d → ℕ))
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
      phasePartialDeriv p.1 p.2 H q.1 q.2

lemma microGamTerm_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (p : (Fin d → ℕ) × (Fin d → ℕ))
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    microGamTerm d γ b θ p H = 2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
        phasePartialDeriv p.1 p.2 H q.1 q.2 := rfl

lemma hasDerivWithinAt_microEnergy {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ) {Mθ : ℝ}
    (hθ_bd : ∀ w, |θ w| ≤ Mθ) {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (μ : ℕ → ℝ) :
    HasDerivWithinAt (fun s ↦ microEnergy d m μ (h s))
      (∑ p ∈ phaseMultiIndices d m, μ (∑ i, p.2 i) * microLinTerm d γ b p (h t) +
        ∑ p ∈ phaseMultiIndices d m, μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t))
      (Set.Icc (0 : ℝ) T) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ p ∈ phaseMultiIndices d m, μ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
      (∑ p ∈ phaseMultiIndices d m, μ (∑ i, p.2 i) *
        (microLinTerm d γ b p (h t) + microGamTerm d γ b θ p (h t)))
      (Set.Icc (0 : ℝ) T) t := by
    refine HasDerivWithinAt.fun_sum fun p _ ↦ ?_
    have hd_p := integral_phasePartialDeriv_sq_deriv_eq
      hd hγ₀ hγ₁ hb hθ_m hθ_bd hs ht p.1 p.2
    have hd_eq : 2 * (-(∑ i : Fin d, (p.2 i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (p.1 + Pi.single i 1)
                (fun k ↦ if k = i then p.2 k - 1 else p.2 k) (h t) q.1 q.2 *
              phasePartialDeriv p.1 p.2 (h t) q.1 q.2)
        - (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoLinearL d γ b (h t y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 (h t) q.1 q.2)
        + (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2
                (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 (h t) q.1 q.2)) =
        microLinTerm d γ b p (h t) + microGamTerm d γ b θ p (h t) := by
      dsimp only [microLinTerm, microGamTerm]; ring
    exact (hd_p.congr_deriv hd_eq).const_mul (μ (∑ i, p.2 i))
  refine hsum.congr_deriv ?_
  simp only [mul_add, Finset.sum_add_distrib]

private lemma level_deriv_linear_bound_zero {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ : ℝ} {T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        IsGuoApproxPdeSolOn d γ b θ T h →
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
          (∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = 0),
              microLinTerm d γ b p (h t)) ≤
            -(2 * c₀) * levelDiss d m γ b 0 (h t) := by
  obtain ⟨c₀, hc₀, hcoer⟩ := coercive_guoLinearL_phasePartialDeriv_torus hd hγ₀ hγ₁ hb
  refine ⟨c₀, hc₀, fun {_ _ _ h} _ _ hs {t} ht ↦ ?_⟩
  have hh_sm := hs.smooth t ht
  have hh_fin := hs.enorm_fin t ht
  have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
  have hbij : (∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = 0),
        microLinTerm d γ b p (h t)) =
      ∑ α ∈ torusMultiIndices d m, microLinTerm d γ b (α, 0) (h t) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_phaseMultiIndices] at hp
      exact mem_torusMultiIndices.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.2 = 0 :=
        funext fun i ↦ Finset.sum_eq_zero_iff.mp hp₁.2 i (Finset.mem_univ i)
      have h2 : p₂.2 = 0 :=
        funext fun i ↦ Finset.sum_eq_zero_iff.mp hp₂.2 i (Finset.mem_univ i)
      exact Prod.ext heq (h1.trans h2.symm)
    · intro α hα
      refine ⟨(α, 0), ?_, rfl⟩
      rw [Finset.mem_filter, mem_phaseMultiIndices]
      exact ⟨by simpa using mem_torusMultiIndices.mp hα, by simp⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have h1 : p.2 = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp hp.2 i (Finset.mem_univ i)
      exact congrArg (fun q ↦ microLinTerm d γ b q (h t)) (Prod.ext rfl h1)
  rw [hbij, levelDiss]
  simp only [↓reduceIte, phaseZeroDissSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_le : ∑ i, α i ≤ m := mem_torusMultiIndices.mp hα
  have hc := (hcoer α m hα_le hh_sm hh_fin hh_nu).2
  have hzero : microLinTerm d γ b (α, 0) (h t) =
      -(2 : ℝ) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (h t y) w) q.1 q.2 *
          phasePartialDeriv α 0 (h t) q.1 q.2 := by
    simp only [microLinTerm, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      neg_zero, zero_sub]
    ring
  rw [hzero]
  linarith

private lemma level_deriv_linear_bound_pos {d m : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (hk1 : 1 ≤ k) (_hkm : k ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_diss C_macro : ℝ, 0 ≤ C_diss ∧ 0 ≤ C_macro ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ : ℝ} {T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        IsGuoApproxPdeSolOn d γ b θ T h →
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
          (∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
              microLinTerm d γ b p (h t)) ≤
            -(1 / 2 : ℝ) * levelDiss d m γ b k (h t) +
              C_diss * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
              C_macro * phaseMacroNormSq d m (h t) := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  obtain ⟨CP, hCP_nn, hCP⟩ := integral_nu_torus_sq_le_zeroDiss hd hγ₀ hγ₁ hb
  have hper : ∀ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
      ∃ C_dp C_mp : ℝ, 0 ≤ C_dp ∧ 0 ≤ C_mp ∧
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ : ℝ} {T : ℝ}
          {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable θ → (∀ w, |θ w| ≤ Mθ) →
          IsGuoApproxPdeSolOn d γ b θ T h →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
            microLinTerm d γ b p (h t) ≤
              -(1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  guoCollisionFreq d γ b q.2 *
                    (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
                C_dp * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
                C_mp * phaseMacroNormSq d m (h t) := by
    intro p hp
    have hp_ord : ∑ i, p.1 i + ∑ i, p.2 i ≤ m :=
      mem_phaseMultiIndices.mp (Finset.mem_filter.mp hp).1
    have hp_k : ∑ i, p.2 i = k := (Finset.mem_filter.mp hp).2
    have hβ_pos : 1 ≤ ∑ i, p.2 i := by omega
    obtain ⟨Cβ, hCβ_nn, hcoer⟩ :=
      coercive_guoLinearL_phasePartialDeriv hd hγ₀ hγ₁ hb p.2 hβ_pos
    let S_lt := (velMultiIndices d (∑ i, p.2 i)).filter (fun β' ↦ ∑ i, β' i < ∑ i, p.2 i)
    let C_comm_i : Fin d → ℝ := fun i ↦
      if p.2 i = 0 then 0 else 2 * (d : ℝ) * (p.2 i : ℝ) ^ 2 / ν₀ ^ 2
    let C_comm_sum : ℝ := ∑ i : Fin d, C_comm_i i
    let C_dp : ℝ := 2 * C_comm_sum + 4 * Cβ * (S_lt.card : ℝ)
    let C_mp : ℝ := 2 * C_comm_sum * CP + 4 * Cβ * (S_lt.card : ℝ) * CP
    have hCci_nn : ∀ i, 0 ≤ C_comm_i i := fun i ↦ by
      dsimp only [C_comm_i]; split_ifs <;> positivity
    have hCcs_nn : 0 ≤ C_comm_sum := Finset.sum_nonneg fun i _ ↦ hCci_nn i
    refine ⟨C_dp, C_mp, by positivity, by positivity, fun {_ _ _ h} _ _ hs {t} ht ↦ ?_⟩
    have hh_sm := hs.smooth t ht
    have hh_fin := hs.enorm_fin t ht
    have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
    have hν_ge : ∀ v : EuclideanSpace ℝ (Fin d),
        ν₀ ≤ guoCollisionFreq d γ b v := fun v ↦ by
      have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
        Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
      calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
        _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left h1 hν₀.le
        _ ≤ guoCollisionFreq d γ b v := (hbd v).1
    have hν_int_le : ∀ {α' β' : Fin d → ℕ}, ∑ i, α' i + ∑ i, β' i ≤ m →
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2) ≤
        ν₀⁻¹ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2 := by
      intro α' β' hord
      have h1 := hs.integrable_sq ht α' β'
      have h2 := hh_nu (α', β') (mem_phaseMultiIndices.mpr hord)
      rw [← integral_const_mul]
      refine integral_mono h1 (h2.const_mul ν₀⁻¹) fun q ↦ ?_
      calc (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2
          = ν₀⁻¹ * (ν₀ * (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2) := by
            field_simp [hν₀.ne']
        _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2) := by
            gcongr; exact hν_ge q.2
    have hsub_le : ∀ {α' β' : Fin d → ℕ},
        ∑ i, α' i + ∑ i, β' i ≤ m → ∑ i, β' i < k →
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2) ≤
        2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
          2 * CP * phaseMacroNormSq d m (h t) := by
      intro α' β' hord hlt
      by_cases hbz : ∑ i, β' i = 0
      · have hb0 : β' = 0 :=
          funext fun i ↦ Finset.sum_eq_zero_iff.mp hbz i (Finset.mem_univ i)
        subst hb0
        have hα' : ∑ i, α' i ≤ m := by simpa using hord
        have hle := hCP (hh_sm.of_infty) hh_nu hα'
        have h0_le : phaseZeroDissSq d γ b m (h t) ≤
            ∑ j ∈ Finset.range k, levelDiss d m γ b j (h t) := by
          have hmem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          have h0eq : phaseZeroDissSq d γ b m (h t) = levelDiss d m γ b 0 (h t) := by
            simp [levelDiss]
          rw [h0eq]
          exact Finset.single_le_sum
            (fun j _ ↦ levelDiss_nonneg hd hγ₀ hγ₁ hb m j (h t)) hmem
        linarith
      · have hmem : (∑ i, β' i) ∈ Finset.range k := Finset.mem_range.mpr hlt
        have hle_lvl : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2) ≤
            levelDiss d m γ b (∑ i, β' i) (h t) := by
          rw [levelDiss]
          simp only [hbz, ↓reduceIte]
          have hpmem : (α', β') ∈ phaseMultiIndices d m := mem_phaseMultiIndices.mpr hord
          have hterm_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2) =
              if ∑ i, β' i = ∑ i, β' i then
                ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  guoCollisionFreq d γ b q.2 * (phasePartialDeriv α' β' (h t) q.1 q.2) ^ 2
              else 0 := by simp only [↓reduceIte]
          rw [hterm_eq]
          exact Finset.single_le_sum (f := fun q : (Fin d → ℕ) × (Fin d → ℕ) ↦
              if ∑ i, q.2 i = ∑ i, β' i then
                ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  guoCollisionFreq d γ b z.2 * (phasePartialDeriv q.1 q.2 (h t) z.1 z.2) ^ 2
              else 0)
            (fun q _ ↦ by
              split_ifs
              · exact integral_nonneg fun z ↦
                  mul_nonneg ((hν₀.le.trans (hν_ge z.2))) (sq_nonneg _)
              · exact le_rfl) hpmem
        have hle_sum : levelDiss d m γ b (∑ i, β' i) (h t) ≤
            ∑ j ∈ Finset.range k, levelDiss d m γ b j (h t) :=
          Finset.single_le_sum (fun j _ ↦ levelDiss_nonneg hd hγ₀ hγ₁ hb m j (h t)) hmem
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, levelDiss d m γ b j (h t) :=
          Finset.sum_nonneg fun j _ ↦ levelDiss_nonneg hd hγ₀ hγ₁ hb m j (h t)
        have hm_nn : 0 ≤ 2 * CP * phaseMacroNormSq d m (h t) :=
          mul_nonneg (mul_nonneg (by norm_num) hCP_nn) (phaseMacroNormSq_nonneg d m (h t))
        linarith
    have hL := hcoer p.1 m hp_ord hh_sm hh_fin hh_nu
    have hL_sum : (∑ β' ∈ S_lt, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 β' (h t) q.1 q.2) ^ 2) ≤
        (S_lt.card : ℝ) * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
          2 * CP * phaseMacroNormSq d m (h t)) := by
      calc (∑ β' ∈ S_lt, _)
          ≤ ∑ _β' ∈ S_lt, (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
              2 * CP * phaseMacroNormSq d m (h t)) := by
            refine Finset.sum_le_sum fun β' hβ' ↦ hsub_le ?_ ?_
            · have hle := mem_velMultiIndices.mp (Finset.mem_filter.mp hβ').1
              omega
            · have hlt := (Finset.mem_filter.mp hβ').2
              omega
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcomm_i : ∀ i : Fin d,
        2 * (p.2 i : ℝ) * |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv (p.1 + Pi.single i 1)
              (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
            phasePartialDeriv p.1 p.2 (h t) q.1 q.2| ≤
        (1 / (2 * (d : ℝ))) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
          C_comm_i i * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
            2 * CP * phaseMacroNormSq d m (h t)) := by
      intro i
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      by_cases hpi : p.2 i = 0
      · simp only [hpi, Nat.cast_zero, mul_zero, zero_mul, C_comm_i, ↓reduceIte]
        have hnu_nn : 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2 :=
          integral_nonneg fun q ↦ mul_nonneg (hν₀.le.trans (hν_ge q.2)) (sq_nonneg _)
        positivity
      · let β' : Fin d → ℕ := fun r ↦ if r = i then p.2 r - 1 else p.2 r
        have hβ'_sum : ∑ r, β' r + 1 = ∑ r, p.2 r := by
          have hs1 := Finset.add_sum_erase Finset.univ p.2 (Finset.mem_univ i)
          have hs2 := Finset.add_sum_erase Finset.univ β' (Finset.mem_univ i)
          have hrest : ∑ r ∈ Finset.univ.erase i, β' r =
              ∑ r ∈ Finset.univ.erase i, p.2 r :=
            Finset.sum_congr rfl fun r hr ↦ by simp [β', (Finset.mem_erase.mp hr).1]
          have hbi : β' i = p.2 i - 1 := by simp [β']
          omega
        let α' : Fin d → ℕ := p.1 + Pi.single i 1
        have hα'_sum : ∑ r, α' r = ∑ r, p.1 r + 1 := by
          dsimp only [α']
          simp [Pi.add_apply, Finset.sum_add_distrib]
        have hord' : ∑ r, α' r + ∑ r, β' r ≤ m := by omega
        have hlt' : ∑ r, β' r < k := by omega
        have hm1 : AEStronglyMeasurable (Function.uncurry
            (phasePartialDeriv (p.1 + Pi.single i 1) β' (h t))) (volume.prod volume) :=
          (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) (p.1 + Pi.single i 1) β'
            (hh_sm.of_infty)).continuous.aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (Function.uncurry
            (phasePartialDeriv p.1 p.2 (h t))) (volume.prod volume) :=
          (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
            (hh_sm.of_infty)).continuous.aestronglyMeasurable
        have hsq1 := hs.integrable_sq ht (p.1 + Pi.single i 1) β'
        have hsq2 := hs.integrable_sq ht p.1 p.2
        have hcs := (abs_integral_mul_le_sq_avg hm1 hm2 hsq1 hsq2).2
        let A := ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2
        let B := ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv (p.1 + Pi.single i 1) β' (h t) q.1 q.2) ^ 2
        have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
        have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
        have hA_nu := hν_int_le hp_ord
        have hB_nu := hν_int_le hord'
        have hB_sub := hsub_le hord' hlt'
        let c : ℝ := 2 * (p.2 i : ℝ)
        have hc_nn : 0 ≤ c := by positivity
        have hyoung : c * (Real.sqrt B * Real.sqrt A) ≤
            (ν₀ / (2 * (d : ℝ))) * A + (2 * (d : ℝ) * c ^ 2 / (4 * ν₀)) * B := by
          have hsq : 0 ≤ (Real.sqrt (ν₀ / (2 * (d : ℝ))) * Real.sqrt A -
              Real.sqrt ((d : ℝ) * c ^ 2 / (2 * ν₀)) * Real.sqrt B) ^ 2 := sq_nonneg _
          have hs1 : Real.sqrt (ν₀ / (2 * (d : ℝ))) *
              Real.sqrt ((d : ℝ) * c ^ 2 / (2 * ν₀)) = c / 2 := by
            rw [← Real.sqrt_mul (by positivity)]
            have heq : ν₀ / (2 * (d : ℝ)) * ((d : ℝ) * c ^ 2 / (2 * ν₀)) =
                (c / 2) ^ 2 := by
              field_simp [hν₀.ne', hd_pos.ne']
            rw [heq, Real.sqrt_sq (by linarith)]
          have h1 : (Real.sqrt (ν₀ / (2 * (d : ℝ))) * Real.sqrt A) ^ 2 =
              (ν₀ / (2 * (d : ℝ))) * A := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hA_nn]
          have h2 : (Real.sqrt ((d : ℝ) * c ^ 2 / (2 * ν₀)) * Real.sqrt B) ^ 2 =
              (2 * (d : ℝ) * c ^ 2 / (4 * ν₀)) * B := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB_nn]; ring
          have hexp : (Real.sqrt (ν₀ / (2 * (d : ℝ))) * Real.sqrt A -
                Real.sqrt ((d : ℝ) * c ^ 2 / (2 * ν₀)) * Real.sqrt B) ^ 2 =
              (Real.sqrt (ν₀ / (2 * (d : ℝ))) * Real.sqrt A) ^ 2 -
                2 * ((Real.sqrt (ν₀ / (2 * (d : ℝ))) *
                  Real.sqrt ((d : ℝ) * c ^ 2 / (2 * ν₀))) *
                  (Real.sqrt B * Real.sqrt A)) +
                (Real.sqrt ((d : ℝ) * c ^ 2 / (2 * ν₀)) * Real.sqrt B) ^ 2 := by ring
          rw [hexp, h1, h2, hs1] at hsq
          linarith
        have hCeq : C_comm_i i = (2 * (d : ℝ) * c ^ 2 / (4 * ν₀)) * ν₀⁻¹ := by
          simp only [C_comm_i, hpi, ↓reduceIte, c]; field_simp [hν₀.ne']; ring
        have h1 : c * |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv (p.1 + Pi.single i 1) β' (h t) q.1 q.2 *
                phasePartialDeriv p.1 p.2 (h t) q.1 q.2| ≤
            c * (Real.sqrt B * Real.sqrt A) := mul_le_mul_of_nonneg_left hcs hc_nn
        have h2 : (ν₀ / (2 * (d : ℝ))) * A ≤ (1 / (2 * (d : ℝ))) *
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) := by
          calc (ν₀ / (2 * (d : ℝ))) * A
              ≤ (ν₀ / (2 * (d : ℝ))) * (ν₀⁻¹ *
                  ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) :=
                mul_le_mul_of_nonneg_left hA_nu (by positivity)
            _ = _ := by field_simp [hν₀.ne']
        have h3 : (2 * (d : ℝ) * c ^ 2 / (4 * ν₀)) * B ≤
            C_comm_i i * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
              2 * CP * phaseMacroNormSq d m (h t)) := by
          calc (2 * (d : ℝ) * c ^ 2 / (4 * ν₀)) * B
              ≤ (2 * (d : ℝ) * c ^ 2 / (4 * ν₀)) * (ν₀⁻¹ *
                  ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    guoCollisionFreq d γ b q.2 *
                      (phasePartialDeriv (p.1 + Pi.single i 1) β' (h t) q.1 q.2) ^ 2) :=
                mul_le_mul_of_nonneg_left hB_nu (by positivity)
            _ = C_comm_i i *
                  ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    guoCollisionFreq d γ b q.2 *
                      (phasePartialDeriv (p.1 + Pi.single i 1) β' (h t) q.1 q.2) ^ 2 := by
                rw [hCeq]; ring
            _ ≤ C_comm_i i * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
                  2 * CP * phaseMacroNormSq d m (h t)) :=
                mul_le_mul_of_nonneg_left hB_sub (hCci_nn i)
        exact h1.trans (hyoung.trans (add_le_add h2 h3))
    have hcomm_sum : 2 * -(∑ i : Fin d, (p.2 i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (p.1 + Pi.single i 1)
                (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
              phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ≤
        (1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
          C_comm_sum * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
            2 * CP * phaseMacroNormSq d m (h t)) := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hsum_le : ∑ i : Fin d, 2 * (p.2 i : ℝ) *
            |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv (p.1 + Pi.single i 1)
                  (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
                phasePartialDeriv p.1 p.2 (h t) q.1 q.2| ≤
          (1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
            C_comm_sum * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
              2 * CP * phaseMacroNormSq d m (h t)) := by
        calc (∑ i : Fin d, 2 * (p.2 i : ℝ) *
              |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                phasePartialDeriv (p.1 + Pi.single i 1)
                    (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
                  phasePartialDeriv p.1 p.2 (h t) q.1 q.2|)
            ≤ ∑ i : Fin d, ((1 / (2 * (d : ℝ))) *
                  (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
                C_comm_i i * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
                  2 * CP * phaseMacroNormSq d m (h t))) := Finset.sum_le_sum fun i _ ↦ hcomm_i i
          _ = (d : ℝ) * (1 / (2 * (d : ℝ))) *
                  (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
                C_comm_sum * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
                  2 * CP * phaseMacroNormSq d m (h t)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
          _ = (1 / 2 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  guoCollisionFreq d γ b q.2 *
                    (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
                C_comm_sum * (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
                  2 * CP * phaseMacroNormSq d m (h t)) := by
              field_simp [hd_pos.ne']
      have habs : 2 * -(∑ i : Fin d, (p.2 i : ℝ) *
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv (p.1 + Pi.single i 1)
                  (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
                phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ≤
          ∑ i : Fin d, 2 * (p.2 i : ℝ) *
            |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv (p.1 + Pi.single i 1)
                  (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
                phasePartialDeriv p.1 p.2 (h t) q.1 q.2| := by
        let g : Fin d → ℝ := fun i ↦ (p.2 i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (p.1 + Pi.single i 1)
                (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
              phasePartialDeriv p.1 p.2 (h t) q.1 q.2
        calc 2 * -(∑ i : Fin d, g i)
            ≤ |2 * -(∑ i : Fin d, g i)| := le_abs_self _
          _ = 2 * |∑ i : Fin d, g i| := by
              rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]
          _ ≤ 2 * ∑ i : Fin d, |g i| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
          _ = ∑ i : Fin d, 2 * (p.2 i : ℝ) *
                |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  phasePartialDeriv (p.1 + Pi.single i 1)
                      (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
                    phasePartialDeriv p.1 p.2 (h t) q.1 q.2| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [g]
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact habs.trans hsum_le
    have hsplit_lin : microLinTerm d γ b p (h t) =
        2 * -(∑ i : Fin d, (p.2 i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (p.1 + Pi.single i 1)
                (fun r ↦ if r = i then p.2 r - 1 else p.2 r) (h t) q.1 q.2 *
              phasePartialDeriv p.1 p.2 (h t) q.1 q.2) +
        (-2) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv p.1 p.2 (fun y w ↦ guoLinearL d γ b (h t y) w) q.1 q.2 *
            phasePartialDeriv p.1 p.2 (h t) q.1 q.2 := by
      dsimp only [microLinTerm]; ring
    rw [hsplit_lin]
    have hL2 : (-2) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv p.1 p.2 (fun y w ↦ guoLinearL d γ b (h t y) w) q.1 q.2 *
            phasePartialDeriv p.1 p.2 (h t) q.1 q.2 ≤
        -(∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
          2 * Cβ * ((S_lt.card : ℝ) *
            (2 * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
              2 * CP * phaseMacroNormSq d m (h t))) := by
      have h1 : (-2) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoLinearL d γ b (h t y) w) q.1 q.2 *
            phasePartialDeriv p.1 p.2 (h t) q.1 q.2 ≤
          -(∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
            2 * Cβ * ∑ β' ∈ S_lt,
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 *
                  (phasePartialDeriv p.1 β' (h t) q.1 q.2) ^ 2 := by
        dsimp only [S_lt] at hL ⊢
        linarith
      refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL_sum (by positivity)))
    exact (add_le_add hcomm_sum hL2).trans_eq (by dsimp only [C_dp, C_mp]; ring)
  classical
  let F := (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k)
  choose C_dp C_mp hCdp_nn hCmp_nn hper_spec using fun p : { q // q ∈ F } ↦ hper p.1 p.2
  refine ⟨∑ p ∈ F.attach, C_dp p, ∑ p ∈ F.attach, C_mp p,
    Finset.sum_nonneg fun p _ ↦ hCdp_nn p, Finset.sum_nonneg fun p _ ↦ hCmp_nn p,
    fun {_ _ _ h} hθ_m hθ_bd hs {t} ht ↦ ?_⟩
  rw [← Finset.sum_attach F (fun p ↦ microLinTerm d γ b p (h t))]
  have hsum := Finset.sum_le_sum (s := F.attach) fun p _ ↦
    hper_spec p hθ_m hθ_bd hs ht
  refine hsum.trans_eq ?_
  have hnu_eq : (∑ p ∈ F.attach, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1.1 p.1.2 (h t) q.1 q.2) ^ 2) =
      levelDiss d m γ b k (h t) := by
    rw [Finset.sum_attach F (fun p ↦
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2)]
    rw [levelDiss, ite_eq_right (fun h0 ↦ absurd h0 (by omega)), ← Finset.sum_filter]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, neg_mul,
    Finset.sum_neg_distrib, hnu_eq]

private noncomputable def hypWeightStep (m : ℕ) (c₀ η C_poin : ℝ)
    (C_diss_k C_macro_k : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  let k1 := k + 1
  let macroCap : ℝ := η / (8 * (m : ℝ) * (C_macro_k k1 * C_poin + 1))
  let dissCap : ℝ := (Finset.range k1).inf'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    (fun j ↦ (if j = 0 then c₀ / 2 else (1 / 4) * f j) /
      ((m : ℝ) * (C_diss_k k1 + 1)))
  let wk1 : ℝ := min 1 (min macroCap dissCap)
  fun j ↦ if j = k1 then wk1 else f j

private noncomputable def hypWeightSeq (m : ℕ) (c₀ η C_poin : ℝ)
    (C_diss_k C_macro_k : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, j => hypWeightStep m c₀ η C_poin C_diss_k C_macro_k k
      (hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k k) j

private lemma hypWeightSeq_pos_le {m : ℕ} (hm : 1 ≤ m) {c₀ η C_poin : ℝ}
    (hc₀ : 0 < c₀) (hη : 0 < η) (hCp : 0 ≤ C_poin)
    {C_diss_k C_macro_k : ℕ → ℝ}
    (hCd : ∀ k, 0 ≤ C_diss_k k) (hCm : ∀ k, 0 ≤ C_macro_k k) :
    ∀ n j, 0 < hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k n j ∧
      hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k n j ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  intro n
  induction n with
  | zero => intro j; exact ⟨zero_lt_one, le_rfl⟩
  | succ n ih =>
    intro j
    by_cases hj : j = n + 1
    · rw [hypWeightSeq, hypWeightStep]
      dsimp only
      simp only [hj, ↓reduceIte]
      have hmac_pos : 0 < η / (8 * (m : ℝ) * (C_macro_k (n + 1) * C_poin + 1)) := by
        have := hCm (n + 1); positivity
      have hdis_pos : 0 < (Finset.range (n + 1)).inf'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
          (fun j' ↦ (if j' = 0 then c₀ / 2
            else (1 / 4) * hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k n j') /
            ((m : ℝ) * (C_diss_k (n + 1) + 1))) := by
        refine (Finset.lt_inf'_iff _).mpr fun j' _ ↦ ?_
        have := hCd (n + 1)
        have := (ih j').1
        split_ifs <;> positivity
      exact ⟨lt_min zero_lt_one (lt_min hmac_pos hdis_pos), min_le_left _ _⟩
    · rw [hypWeightSeq, hypWeightStep]
      dsimp only
      simp only [hj, ↓reduceIte]
      exact ih j

private lemma hypWeightSeq_stab (m : ℕ) (c₀ η C_poin : ℝ)
    (C_diss_k C_macro_k : ℕ → ℝ) :
    ∀ n j, j ≤ n →
      hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k n j =
        hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k j j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ n ih =>
    intro j hj
    by_cases hj_eq : j = n + 1
    · subst hj_eq; rfl
    · rw [hypWeightSeq, hypWeightStep]
      dsimp only
      simp only [hj_eq, ↓reduceIte]
      exact ih j (by omega)

lemma exists_hypoEnergy_weights_linear {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (C_diss_macro C_eq_zero : ℝ) (hCdm_nn : 0 ≤ C_diss_macro) (hCeq_nn : 0 ≤ C_eq_zero) :
    ∃ (η μmin μmax c_diss c_macro : ℝ) (μ : ℕ → ℝ),
      0 < η ∧ η * C_eq_zero ≤ 1 / 2 ∧
      μ 0 = 1 ∧ 0 < μmin ∧ (∀ k ≤ m, μmin ≤ μ k ∧ μ k ≤ μmax) ∧
      0 < c_diss ∧ 0 < c_macro ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ : ℝ} {T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
          (∑ p ∈ phaseMultiIndices d m, μ (∑ i, p.2 i) * microLinTerm d γ b p (h t)) +
            η * (-(1 / 4 : ℝ) * macroGradTotal d m (h t) +
              C_diss_macro * phaseZeroDissSq d γ b m (h t)) ≤
          -c_diss * phaseDissSq d γ b m (h t) - c_macro * macroGradTotal d m (h t) := by
  obtain ⟨c₀, hc₀, hlin0⟩ := level_deriv_linear_bound_zero (m := m) hd hγ₀ hγ₁ hb
  have hpos_k : ∀ k : { k : ℕ // 1 ≤ k ∧ k ≤ m }, ∃ C_diss C_macro : ℝ,
      0 ≤ C_diss ∧ 0 ≤ C_macro ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ : ℝ} {T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        IsGuoApproxPdeSolOn d γ b θ T h →
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
          (∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k.1),
              microLinTerm d γ b p (h t)) ≤
            -(1 / 2 : ℝ) * levelDiss d m γ b k.1 (h t) +
              C_diss * (∑ j ∈ Finset.range k.1, levelDiss d m γ b j (h t)) +
              C_macro * phaseMacroNormSq d m (h t) :=
    fun k ↦ level_deriv_linear_bound_pos hd k.1 k.2.1 k.2.2 hγ₀ hγ₁ hb
  classical
  choose C_d C_m hCd_nn hCm_nn hlin_k using hpos_k
  let C_diss_k : ℕ → ℝ := fun k ↦
    if h : 1 ≤ k ∧ k ≤ m then C_d ⟨k, h⟩ else 0
  let C_macro_k : ℕ → ℝ := fun k ↦
    if h : 1 ≤ k ∧ k ≤ m then C_m ⟨k, h⟩ else 0
  have hCd_k_nn : ∀ k, 0 ≤ C_diss_k k := fun k ↦ by
    dsimp only [C_diss_k]; split_ifs with h
    · exact hCd_nn ⟨k, h⟩
    · exact le_rfl
  have hCm_k_nn : ∀ k, 0 ≤ C_macro_k k := fun k ↦ by
    dsimp only [C_macro_k]; split_ifs with h
    · exact hCm_nn ⟨k, h⟩
    · exact le_rfl
  let C_poin : ℝ := ((torusMultiIndices d m).card : ℝ) * max 1 (4 * Real.pi ^ 2)⁻¹
  have hCp_nn : 0 ≤ C_poin := by positivity
  let η : ℝ := min (c₀ / (C_diss_macro + 1)) (1 / (2 * (C_eq_zero + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_diss : η * C_diss_macro ≤ c₀ := by
    calc η * C_diss_macro ≤ (c₀ / (C_diss_macro + 1)) * C_diss_macro :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hCdm_nn
      _ ≤ (c₀ / (C_diss_macro + 1)) * (C_diss_macro + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c₀ := by field_simp [(by linarith : C_diss_macro + 1 ≠ 0)]
  have hη_eq : η * C_eq_zero ≤ 1 / 2 := by
    calc η * C_eq_zero ≤ (1 / (2 * (C_eq_zero + 1))) * C_eq_zero :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hCeq_nn
      _ ≤ (1 / (2 * (C_eq_zero + 1))) * (C_eq_zero + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [(by linarith : C_eq_zero + 1 ≠ 0)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let μ_seq := hypWeightSeq m c₀ η C_poin C_diss_k C_macro_k
  have hμ_pos_le : ∀ n j, 0 < μ_seq n j ∧ μ_seq n j ≤ 1 :=
    hypWeightSeq_pos_le hm hc₀ hη_pos hCp_nn hCd_k_nn hCm_k_nn
  have hμ_stab : ∀ n j, j ≤ n → μ_seq n j = μ_seq j j :=
    hypWeightSeq_stab m c₀ η C_poin C_diss_k C_macro_k
  let μ : ℕ → ℝ := μ_seq m
  have hμ0 : μ 0 = 1 := hμ_stab m 0 (Nat.zero_le m)
  let μmin : ℝ := (Finset.range (m + 1)).inf'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ μ
  have hμmin_pos : 0 < μmin := by
    dsimp only [μmin]
    exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ (hμ_pos_le m j).1
  have hμ_bd : ∀ k ≤ m, μmin ≤ μ k ∧ μ k ≤ (1 : ℝ) := fun k hk ↦
    ⟨Finset.inf'_le μ (Finset.mem_range.mpr (by omega)), (hμ_pos_le m k).2⟩
  have hμ_macro : ∀ k ∈ Finset.Icc 1 m,
      μ k * (C_macro_k k * C_poin) ≤ η / (8 * (m : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hμk_eq : μ (n + 1) = μ_seq (n + 1) (n + 1) := hμ_stab m (n + 1) hkm
    have hle_cap : μ (n + 1) ≤ η / (8 * (m : ℝ) * (C_macro_k (n + 1) * C_poin + 1)) := by
      rw [hμk_eq, show μ_seq (n + 1) (n + 1) =
        hypWeightStep m c₀ η C_poin C_diss_k C_macro_k n (μ_seq n) (n + 1) from rfl,
        hypWeightStep]
      dsimp only
      simp only [↓reduceIte]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hCm := hCm_k_nn (n + 1)
    have hden_pos : 0 < C_macro_k (n + 1) * C_poin + 1 := by positivity
    calc μ (n + 1) * (C_macro_k (n + 1) * C_poin)
        ≤ (η / (8 * (m : ℝ) * (C_macro_k (n + 1) * C_poin + 1))) *
            (C_macro_k (n + 1) * C_poin) :=
          mul_le_mul_of_nonneg_right hle_cap (mul_nonneg hCm hCp_nn)
      _ ≤ (η / (8 * (m : ℝ) * (C_macro_k (n + 1) * C_poin + 1))) *
            (C_macro_k (n + 1) * C_poin + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg hη_pos.le (mul_nonneg (mul_nonneg (by norm_num) hm_pos.le) hden_pos.le))
      _ = η / (8 * (m : ℝ)) := by field_simp [hm_pos.ne', hden_pos.ne']
  have hμ_diss : ∀ k ∈ Finset.Icc 1 m, ∀ j < k,
      μ k * C_diss_k k ≤ (if j = 0 then c₀ / 2 else (1 / 4 : ℝ) * μ j) / (m : ℝ) := by
    intro k hk j hjk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hjn : j ≤ n := by omega
    have hμk_eq : μ (n + 1) = μ_seq (n + 1) (n + 1) := hμ_stab m (n + 1) hkm
    have hμj_eq : μ_seq n j = μ j := (hμ_stab n j hjn).trans (hμ_stab m j (by omega)).symm
    have hle_cap : μ (n + 1) ≤
        (if j = 0 then c₀ / 2 else (1 / 4 : ℝ) * μ j) /
          ((m : ℝ) * (C_diss_k (n + 1) + 1)) := by
      rw [hμk_eq, show μ_seq (n + 1) (n + 1) =
        hypWeightStep m c₀ η C_poin C_diss_k C_macro_k n (μ_seq n) (n + 1) from rfl,
        hypWeightStep]
      dsimp only
      simp only [↓reduceIte]
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr hjk
      have hinf : (Finset.range (n + 1)).inf'
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
            (fun j' ↦ (if j' = 0 then c₀ / 2 else (1 / 4) * μ_seq n j') /
              ((m : ℝ) * (C_diss_k (n + 1) + 1))) ≤
          (if j = 0 then c₀ / 2 else (1 / 4) * μ_seq n j) /
            ((m : ℝ) * (C_diss_k (n + 1) + 1)) :=
        Finset.inf'_le _ hmem
      simpa only [hμj_eq] using hinf
    have hCd := hCd_k_nn (n + 1)
    have hden_pos : 0 < C_diss_k (n + 1) + 1 := by linarith
    have hnum_nn : 0 ≤ (if j = 0 then c₀ / 2 else (1 / 4 : ℝ) * μ j) := by
      have hμj_nn : 0 ≤ μ j := (hμ_pos_le m j).1.le
      split_ifs
      · linarith
      · exact mul_nonneg (by norm_num) hμj_nn
    calc μ (n + 1) * C_diss_k (n + 1)
        ≤ ((if j = 0 then c₀ / 2 else (1 / 4 : ℝ) * μ j) /
            ((m : ℝ) * (C_diss_k (n + 1) + 1))) * C_diss_k (n + 1) :=
          mul_le_mul_of_nonneg_right hle_cap hCd
      _ ≤ ((if j = 0 then c₀ / 2 else (1 / 4 : ℝ) * μ j) /
            ((m : ℝ) * (C_diss_k (n + 1) + 1))) * (C_diss_k (n + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg hnum_nn (mul_nonneg hm_pos.le hden_pos.le))
      _ = (if j = 0 then c₀ / 2 else (1 / 4 : ℝ) * μ j) / (m : ℝ) := by
          field_simp [hm_pos.ne', hden_pos.ne']
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  let c_diss : ℝ := min (c₀ / 2) ((1 / 4 : ℝ) * μmin)
  let c_macro : ℝ := η / 8
  refine ⟨η, μmin, 1, c_diss, c_macro, μ, hη_pos, hη_eq, hμ0, hμmin_pos, hμ_bd,
    lt_min (by linarith) (mul_pos (by norm_num) hμmin_pos),
    by dsimp only [c_macro]; positivity, ?_⟩
  intro θ Mθ T h hθ_m hθ_bd hθ_rad hs h0 t ht
  have hgroup : (∑ p ∈ phaseMultiIndices d m, μ (∑ i, p.2 i) * microLinTerm d γ b p (h t)) =
      ∑ k ∈ Finset.range (m + 1), μ k *
        ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
          microLinTerm d γ b p (h t) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := phaseMultiIndices d m) (t := Finset.range (m + 1))
      (g := fun p ↦ ∑ i, p.2 i)
      (f := fun p ↦ μ (∑ i, p.2 i) * microLinTerm d γ b p (h t))
      (fun p hp ↦ Finset.mem_range.mpr (by have := mem_phaseMultiIndices.mp hp; omega))
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hgroup, hrange, Finset.sum_insert (by simp)]
  have hk0 : μ 0 * ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = 0),
        microLinTerm d γ b p (h t) ≤
      -(2 * c₀) * levelDiss d m γ b 0 (h t) := by
    rw [hμ0, one_mul]
    exact hlin0 hθ_m hθ_bd hs ht
  have hk_pos : ∑ k ∈ Finset.Icc 1 m, μ k *
        ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
          microLinTerm d γ b p (h t) ≤
      ∑ k ∈ Finset.Icc 1 m,
        (-(1 / 2 : ℝ) * μ k * levelDiss d m γ b k (h t) +
          (μ k * C_diss_k k) * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
          (μ k * (C_macro_k k * C_poin)) * macroGradTotal d m (h t)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hμk_nn : 0 ≤ μ k := (hμ_pos_le m k).1.le
    have hstep := hlin_k ⟨k, hk1, hkm⟩ hθ_m hθ_bd hs ht
    have hCd_eq : C_d ⟨k, hk1, hkm⟩ = C_diss_k k := by simp [C_diss_k, hk1, hkm]
    have hCm_eq : C_m ⟨k, hk1, hkm⟩ = C_macro_k k := by simp [C_macro_k, hk1, hkm]
    have hmp := phaseMacroNormSq_le_macroGradTotal_of_sol hd hm hγ₀ hγ₁ hb
      hθ_m hθ_bd hθ_rad hs h0 ht
    have hstep2 : (∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
          microLinTerm d γ b p (h t)) ≤
        -(1 / 2 : ℝ) * levelDiss d m γ b k (h t) +
          C_diss_k k * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
          (C_macro_k k * C_poin) * macroGradTotal d m (h t) := by
      rw [← hCd_eq, ← hCm_eq]
      have hmul : C_m ⟨k, hk1, hkm⟩ * phaseMacroNormSq d m (h t) ≤
          (C_m ⟨k, hk1, hkm⟩ * C_poin) * macroGradTotal d m (h t) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmp (hCm_nn ⟨k, hk1, hkm⟩)
      linarith only [hstep, hmul]
    have hscaled := mul_le_mul_of_nonneg_left hstep2 hμk_nn
    refine hscaled.trans_eq (by ring)
  have hsum_split : (∑ k ∈ Finset.Icc 1 m,
        (-(1 / 2 : ℝ) * μ k * levelDiss d m γ b k (h t) +
          (μ k * C_diss_k k) * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) +
          (μ k * (C_macro_k k * C_poin)) * macroGradTotal d m (h t))) =
      (∑ k ∈ Finset.Icc 1 m, -(1 / 2 : ℝ) * μ k * levelDiss d m γ b k (h t)) +
        (∑ k ∈ Finset.Icc 1 m,
          (μ k * C_diss_k k) * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t))) +
        (∑ k ∈ Finset.Icc 1 m, (μ k * (C_macro_k k * C_poin)) * macroGradTotal d m (h t)) := by
    simp only [Finset.sum_add_distrib]
  have hG_nn : 0 ≤ macroGradTotal d m (h t) := macroGradTotal_nonneg d m (h t)
  have hmacro_sum : (∑ k ∈ Finset.Icc 1 m,
        (μ k * (C_macro_k k * C_poin)) * macroGradTotal d m (h t)) ≤
      (η / 8 : ℝ) * macroGradTotal d m (h t) := by
    calc (∑ k ∈ Finset.Icc 1 m, (μ k * (C_macro_k k * C_poin)) * macroGradTotal d m (h t))
        ≤ ∑ _k ∈ Finset.Icc 1 m, (η / (8 * (m : ℝ))) * macroGradTotal d m (h t) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hμ_macro k hk) hG_nn
      _ = ((Finset.Icc 1 m).card : ℝ) * ((η / (8 * (m : ℝ))) * macroGradTotal d m (h t)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (η / 8 : ℝ) * macroGradTotal d m (h t) := by
          have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
          rw [hcard]
          field_simp [hm_pos.ne']
  have hcross_sum : (∑ k ∈ Finset.Icc 1 m,
        (μ k * C_diss_k k) * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t))) ≤
      (c₀ / 2) * levelDiss d m γ b 0 (h t) +
        ∑ j ∈ Finset.Icc 1 m, ((1 / 4 : ℝ) * μ j) * levelDiss d m γ b j (h t) := by
    have hrew : (∑ k ∈ Finset.Icc 1 m,
          (μ k * C_diss_k k) * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t))) =
        ∑ j ∈ Finset.range (m + 1),
          (∑ k ∈ Finset.Icc 1 m, if j < k then μ k * C_diss_k k else 0) *
            levelDiss d m γ b j (h t) := by
      have h1 : ∀ k ∈ Finset.Icc 1 m,
          (μ k * C_diss_k k) * (∑ j ∈ Finset.range k, levelDiss d m γ b j (h t)) =
          ∑ j ∈ Finset.range (m + 1),
            (if j < k then μ k * C_diss_k k else 0) * levelDiss d m γ b j (h t) := by
        intro k hk
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        rw [Finset.mul_sum]
        have hsub : Finset.range k ⊆ Finset.range (m + 1) :=
          Finset.range_mono (Nat.le_succ_of_le hkm)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_range.mp hj, ↓reduceIte]
        · intro j hj1 hj2
          rw [Finset.mem_range] at hj1 hj2
          simp only [hj2, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hrew, hrange, Finset.sum_insert (by simp)]
    refine add_le_add ?_ (Finset.sum_le_sum fun j hj_mem ↦ ?_)
    · have hD0 : 0 ≤ levelDiss d m γ b 0 (h t) := levelDiss_nonneg hd hγ₀ hγ₁ hb m 0 (h t)
      refine mul_le_mul_of_nonneg_right ?_ hD0
      calc (∑ k ∈ Finset.Icc 1 m, if 0 < k then μ k * C_diss_k k else 0)
          ≤ ∑ _k ∈ Finset.Icc 1 m, (c₀ / 2) / (m : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            split_ifs with h0k
            · simpa using hμ_diss k hk 0 h0k
            · exact div_nonneg (by linarith) hm_pos.le
        _ = ((Finset.Icc 1 m).card : ℝ) * ((c₀ / 2) / (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = c₀ / 2 := by
            have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
            rw [hcard]; field_simp [hm_pos.ne']
    · have hDj : 0 ≤ levelDiss d m γ b j (h t) := levelDiss_nonneg hd hγ₀ hγ₁ hb m j (h t)
      refine mul_le_mul_of_nonneg_right ?_ hDj
      have hj0 : j ≠ 0 := by
        have := (Finset.mem_Icc.mp hj_mem).1; omega
      have hμj_nn : 0 ≤ μ j := (hμ_pos_le m j).1.le
      calc (∑ k ∈ Finset.Icc 1 m, if j < k then μ k * C_diss_k k else 0)
          ≤ ∑ _k ∈ Finset.Icc 1 m, ((1 / 4 : ℝ) * μ j) / (m : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            split_ifs with hjk
            · have hres := hμ_diss k hk j hjk
              simp only [hj0, ↓reduceIte] at hres
              exact hres
            · exact div_nonneg (mul_nonneg (by norm_num) hμj_nn) hm_pos.le
        _ = ((Finset.Icc 1 m).card : ℝ) * (((1 / 4 : ℝ) * μ j) / (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (1 / 4 : ℝ) * μ j := by
            have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
            rw [hcard]; field_simp [hm_pos.ne']
  have hD0_nn : 0 ≤ levelDiss d m γ b 0 (h t) := levelDiss_nonneg hd hγ₀ hγ₁ hb m 0 (h t)
  have hzero_eq : levelDiss d m γ b 0 (h t) = phaseZeroDissSq d γ b m (h t) := by
    simp [levelDiss]
  have hdiss_0 : -(2 * c₀) * levelDiss d m γ b 0 (h t) +
        η * C_diss_macro * phaseZeroDissSq d γ b m (h t) +
        (c₀ / 2) * levelDiss d m γ b 0 (h t) ≤
      -c_diss * levelDiss d m γ b 0 (h t) := by
    rw [← hzero_eq]
    have h1 : η * C_diss_macro * levelDiss d m γ b 0 (h t) ≤
        c₀ * levelDiss d m γ b 0 (h t) :=
      mul_le_mul_of_nonneg_right hη_diss hD0_nn
    have h2 : c_diss ≤ c₀ / 2 := min_le_left _ _
    have h3 : -(c₀ / 2) * levelDiss d m γ b 0 (h t) ≤
        -c_diss * levelDiss d m γ b 0 (h t) := by
      nlinarith
    linarith only [h1, h3]
  have hdiss_pos : (∑ k ∈ Finset.Icc 1 m, -(1 / 2 : ℝ) * μ k * levelDiss d m γ b k (h t)) +
        (∑ j ∈ Finset.Icc 1 m, ((1 / 4 : ℝ) * μ j) * levelDiss d m γ b j (h t)) ≤
      ∑ k ∈ Finset.Icc 1 m, -c_diss * levelDiss d m γ b k (h t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hDk_nn : 0 ≤ levelDiss d m γ b k (h t) := levelDiss_nonneg hd hγ₀ hγ₁ hb m k (h t)
    have hμk_ge : μmin ≤ μ k := (hμ_bd k hkm).1
    have hcd_le : c_diss ≤ (1 / 4 : ℝ) * μmin := min_le_right _ _
    nlinarith
  have hdiss_total : -c_diss * levelDiss d m γ b 0 (h t) +
        (∑ k ∈ Finset.Icc 1 m, -c_diss * levelDiss d m γ b k (h t)) =
      -c_diss * phaseDissSq d γ b m (h t) := by
    rw [phaseDissSq_eq_sum_levelDiss, hrange, Finset.sum_insert (by simp),
      mul_add, Finset.mul_sum]
  have hmacro_total : η * (-(1 / 4 : ℝ) * macroGradTotal d m (h t)) +
        (η / 8 : ℝ) * macroGradTotal d m (h t) =
      -c_macro * macroGradTotal d m (h t) := by
    dsimp only [c_macro]; ring
  rw [hsum_split] at hk_pos
  linarith only [hk0, hk_pos, hmacro_sum, hcross_sum, hdiss_0, hdiss_pos,
    hdiss_total, hmacro_total]

lemma phaseNuNormSq_le_diss_add_macroGrad {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_nu : ℝ, 0 < C_nu ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ : ℝ} {T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
          phaseNuNormSq d γ b m (h t) ≤
            C_nu * (phaseDissSq d γ b m (h t) + macroGradTotal d m (h t)) := by
  obtain ⟨CP, hCP_nn, hCP⟩ := integral_nu_torus_sq_le_zeroDiss (m := m) hd hγ₀ hγ₁ hb
  let C_poin : ℝ := ((torusMultiIndices d m).card : ℝ) * max 1 (4 * Real.pi ^ 2)⁻¹
  let C0 : ℝ := ((torusMultiIndices d m).card : ℝ) * 2
  let C_nu : ℝ := max (1 + C0) (C0 * CP * C_poin)
  have hC0_nn : 0 ≤ C0 := by positivity
  have hCp_nn : 0 ≤ C_poin := by positivity
  have hCnu_pos : 0 < C_nu := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_nu, hCnu_pos, ?_⟩
  intro θ Mθ T h hθ_m hθ_bd hθ_rad hs h0 t ht
  rw [phaseNuNormSq_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := phaseMultiIndices d m) (t := Finset.range (m + 1))
    (g := fun p ↦ ∑ i, p.2 i)
    (f := fun p ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2)
    (fun p hp ↦ Finset.mem_range.mpr (by have := mem_phaseMultiIndices.mp hp; omega))
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hfib, hrange, Finset.sum_insert (by simp)]
  have h0_eq : (∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = 0),
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) =
      ∑ α ∈ torusMultiIndices d m,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α 0 (h t) q.1 q.2) ^ 2 := by
    have hz : ∀ {β : Fin d → ℕ}, ∑ i, β i = 0 → β = 0 := fun hβ ↦
      funext fun i ↦ Finset.sum_eq_zero_iff.mp hβ i (Finset.mem_univ i)
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter, mem_phaseMultiIndices] at hp
      exact mem_torusMultiIndices.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq ((hz hp₁.2).trans (hz hp₂.2).symm)
    · intro α hα; refine ⟨(α, 0), ?_, rfl⟩
      rw [Finset.mem_filter, mem_phaseMultiIndices]
      exact ⟨by simpa using mem_torusMultiIndices.mp hα, by simp⟩
    · intro p hp; rw [Finset.mem_filter] at hp; rw [hz hp.2]
  have hh_sm : IsPhaseSmooth d m (h t) := (hs.smooth t ht).of_infty
  have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
  have h0_le : (∑ α ∈ torusMultiIndices d m,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α 0 (h t) q.1 q.2) ^ 2) ≤
      C0 * phaseZeroDissSq d γ b m (h t) + (C0 * CP) * phaseMacroNormSq d m (h t) :=
    (Finset.sum_le_sum fun α hα ↦
      hCP hh_sm hh_nu (mem_torusMultiIndices.mp hα)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C0]; ring)
  have hpos_le : (∑ k ∈ Finset.Icc 1 m,
        ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) ≤
      phaseDissSq d γ b m (h t) := by
    rw [phaseDissSq_eq_sum_levelDiss, hrange, Finset.sum_insert (by simp)]
    have h0_nn := levelDiss_nonneg hd hγ₀ hγ₁ hb m 0 (h t)
    have heq : ∑ k ∈ Finset.Icc 1 m, levelDiss d m γ b k (h t) = ∑ k ∈ Finset.Icc 1 m,
        ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ ∑ i, p.2 i = k),
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [levelDiss, ite_eq_right fun h0 ↦ absurd h0 hk0, Finset.sum_filter]
    linarith
  have hzd := phaseZeroDissSq_le_phaseDissSq hd hγ₀ hγ₁ hb m (h t)
  have hmp := phaseMacroNormSq_le_macroGradTotal_of_sol hd hm hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad
    hs h0 ht
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (1 + C0) (C0 * CP * C_poin))
    (phaseDissSq_nonneg hd hγ₀ hγ₁ hb m (h t))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 + C0) (C0 * CP * C_poin))
    (macroGradTotal_nonneg d m (h t))
  have h3 := (mul_le_mul_of_nonneg_left hmp (mul_nonneg hC0_nn hCP_nn)).trans_eq (by
    dsimp only [C_poin]; ring :
      (C0 * CP) * (_ * macroGradTotal d m (h t)) = (C0 * CP * C_poin) * macroGradTotal d m (h t))
  have h4 := mul_le_mul_of_nonneg_left hzd hC0_nn
  rw [h0_eq]; linarith only [h0_le, hpos_le, h1, h2, h3, h4]

end MicroEnergyHierarchy
end MeasureTheory
