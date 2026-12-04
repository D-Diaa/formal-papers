module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinBridge
public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinGG
public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinCavity
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedCavity

import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Perturbed Mixed $p$-Spin Cavity Lower Bound

Adapts the mesoscopic block telescope, empirical mixture over `(N, m)` blocks and perturbation
parameters `u`, and weak-$*$ limit extraction (`ae_isWeaklyExchangeable_of_tendsto`,
`ae_measure_closed_eq_one_of_tendsto`, `ae_satisfiesGhirlandaGuerra_of_tendsto`) from
`PerturbedCavity` together with `PSpinBridge.integral_pspinCavityPolyMap_pspinExtOverlapLawAt_le`
and `PSpinCavity.parisiVariationalInf_le_integral_pspinCavityPolyMap_add` to prove the
truncated mixed $p$-spin asymptotic Parisi lower bound
`eventually_parisiVariationalInf_sub_le_canonFreeEnergyK`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped NNReal Topology ENNReal Polynomial

namespace ProbabilityTheory

section PSpinCanonBounds

lemma sum_pspinCoeffZ_eq (β : ℕ → ℝ) (K : ℕ) :
    ∑ k : Fin K, pspinCoeffZ β K k = pSpinCovDeriv (βTrunc K β) 1 := by
  have h := @pspinCovMatZ_eq_pSpinCovDeriv K 1 β (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0
  simp only [Matrix.of_apply, pspinCovMatZ_apply, one_pow, mul_one] at h
  exact h

lemma sum_pspinCoeffY_eq (β : ℕ → ℝ) (K : ℕ) :
    ∑ k : Fin K, pspinCoeffY β K k = pSpinCovTheta (βTrunc K β) 1 := by
  have h := @pspinCovMatY_eq_pSpinCovTheta K 1 β (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0
  simp only [Matrix.of_apply, pspinCovMatY_apply, one_pow, mul_one] at h
  exact h

lemma canonPartitionK_zero (K : ℕ) (β : ℕ → ℝ) (h : ℝ) (x : IdxK 0 K → ℝ) :
    canonPartitionK β h x = 1 := by
  rw [canonPartitionK_def]
  have hsum : ∑ σ : Fin 0 → Bool,
      Real.exp (canonHamiltonianK β σ x + h * ∑ i : Fin 0, isingSpin (σ i)) =
      Real.exp 0 := by
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {default} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun f _ ↦ Subsingleton.elim _ _⟩
    rw [hcard, Finset.sum_singleton]
    congr 1
    have hH : canonHamiltonianK β (default : Fin 0 → Bool) x = 0 := by
      rw [canonHamiltonianK_def, Fintype.sum_sigma]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
    change canonHamiltonianK β (default : Fin 0 → Bool) x +
      h * ∑ i : Fin 0, isingSpin ((default : Fin 0 → Bool) i) = 0
    rw [hH]
    simp
  rw [hsum, Real.exp_zero]

lemma abs_integral_log_canonPartitionK_le (N K : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    |∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K| ≤
      (N : ℝ) * (Real.log (2 * Real.cosh h) +
        (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)) := by
  let C : ℝ := Real.log (2 * Real.cosh h) +
    (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)
  induction N with
  | zero => simp [canonPartitionK_zero]
  | succ N ih =>
    let S (n : ℕ) : ℝ := ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK n K
    have hstep := abs_integral_log_canonPartitionK_succ_sub_le N K β h
    change |S (N + 1) - S N| ≤ C at hstep
    calc |S (N + 1)| = |(S (N + 1) - S N) + S N| := by ring_nf
      _ ≤ |S (N + 1) - S N| + |S N| := abs_add_le _ _
      _ ≤ C + (N : ℝ) * C := add_le_add hstep ih
      _ = ((N + 1 : ℕ) : ℝ) * C := by push_cast; ring

lemma abs_integral_log_canonPartitionK_sub_le (K : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    ∀ m n : ℕ, m ≤ n →
      |(∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK n K) -
        (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK m K)| ≤
        ((n - m : ℕ) : ℝ) * (Real.log (2 * Real.cosh h) +
          (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1))
  | m, n, hmn => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsub : m + d - m = d := by omega
    rw [hsub]
    clear hmn hsub
    let C : ℝ := Real.log (2 * Real.cosh h) +
      (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)
    induction d with
    | zero => simp
    | succ d ih =>
      let S (k : ℕ) : ℝ := ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK k K
      have hstep := abs_integral_log_canonPartitionK_succ_sub_le (m + d) K β h
      change |S (m + d + 1) - S (m + d)| ≤ C at hstep
      calc |S (m + (d + 1)) - S m|
          = |(S (m + d + 1) - S (m + d)) + (S (m + d) - S m)| := by
              rw [Nat.add_assoc]; ring_nf
        _ ≤ |S (m + d + 1) - S (m + d)| + |S (m + d) - S m| := abs_add_le _ _
        _ ≤ C + (d : ℝ) * C := add_le_add hstep ih
        _ = ((d + 1 : ℕ) : ℝ) * C := by push_cast; ring

lemma abs_canonFreeEnergyK_le (N K : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    |canonFreeEnergyK N K β h| ≤
      Real.log (2 * Real.cosh h) +
        (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1) := by
  let C : ℝ := Real.log (2 * Real.cosh h) +
    (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)
  have h1 : 0 ≤ pSpinCovDeriv (βTrunc K β) 1 := by
    rw [pSpinCovDeriv_def]; exact tsum_nonneg fun k ↦ by positivity
  have hcosh : 1 ≤ Real.cosh h := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hpos : 0 < Real.exp h := Real.exp_pos h
    have hsq : 0 ≤ (Real.exp h - 1) ^ 2 := sq_nonneg _
    have h2 : 2 ≤ Real.exp h + (Real.exp h)⁻¹ := by
      have : 2 * Real.exp h ≤ Real.exp h * Real.exp h + 1 := by nlinarith
      calc (2 : ℝ) = (2 * Real.exp h) * (Real.exp h)⁻¹ := by field_simp [hpos.ne']
        _ ≤ (Real.exp h * Real.exp h + 1) * (Real.exp h)⁻¹ :=
          mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hpos.le)
        _ = Real.exp h + (Real.exp h)⁻¹ := by field_simp [hpos.ne']
    linarith
  have hC : 0 ≤ C := add_nonneg
    (Real.log_nonneg (by linarith))
    (add_nonneg (by positivity) (pSpinCovSeries_one_nonneg (βTrunc K β)))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [canonFreeEnergyK_def, canonRandomFreeEnergyK_def] using hC
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hfe : canonFreeEnergyK N K β h =
        (N : ℝ)⁻¹ * ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K := by
      rw [canonFreeEnergyK_def]
      simp_rw [canonRandomFreeEnergyK_def, one_div]
      exact integral_const_mul _ _
    rw [hfe, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C) :=
          mul_le_mul_of_nonneg_left (abs_integral_log_canonPartitionK_le N K β h) (by positivity)
      _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

private lemma ae_pertParamMeasure_abs_le (N : ℕ) :
    ∀ᵐ u ∂pertParamMeasure N, ∀ i : Fin N, |u i| ≤ 3 := by
  have hcoord (i : Fin N) : ∀ᵐ u ∂pertParamMeasure N, u i ∈ Set.Icc (1 : ℝ) 2 := by
    have h1 : ∀ᵐ r : ℝ ∂pertUnifMeasure, r ∈ Set.Icc (1 : ℝ) 2 :=
      ae_restrict_mem measurableSet_Icc
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ pertUnifMeasure) i
    rw [pertParamMeasure_def]
    exact hmp.quasiMeasurePreserving.ae h1
  have hall : ∀ᵐ u ∂pertParamMeasure N, ∀ i : Fin N, u i ∈ Set.Icc (1 : ℝ) 2 := by
    rw [ae_all_iff]
    exact hcoord
  filter_upwards [hall] with u hu i
  exact abs_le.mpr ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩

end PSpinCanonBounds

section PSpinBlockTelescope

private noncomputable def pspinCavBlocksAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, k, target =>
    if 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target then
      k :: pspinCavBlocksAux fuel (k + cavStepSize k) target
    else []

private noncomputable def pspinCavBlocks (k target : ℕ) : List ℕ :=
  pspinCavBlocksAux (target - k + 1) k target

private noncomputable def pspinCavEnd (k : ℕ) (L : List ℕ) : ℕ :=
  match L.getLast? with
  | none => k
  | some x => x + cavStepSize x

private lemma pspinCavBlocksAux_spec (fuel k target : ℕ) (hfuel : target - k < fuel)
    (hkt : k ≤ target) (hpos : ∀ j ≥ k, 1 ≤ cavStepSize j) :
    k ≤ pspinCavEnd k (pspinCavBlocksAux fuel k target) ∧
      pspinCavEnd k (pspinCavBlocksAux fuel k target) ≤ target ∧
      target < pspinCavEnd k (pspinCavBlocksAux fuel k target) +
        cavStepSize (pspinCavEnd k (pspinCavBlocksAux fuel k target)) ∧
      (∀ x ∈ pspinCavBlocksAux fuel k target, k ≤ x ∧ 1 ≤ cavStepSize x) ∧
      ((pspinCavBlocksAux fuel k target).map cavStepSize).sum =
        pspinCavEnd k (pspinCavBlocksAux fuel k target) - k := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold pspinCavBlocksAux
    by_cases hcond : 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target
    · simp only [hcond, and_self, ↓reduceIte]
      have hkt' : k + cavStepSize k ≤ target := hcond.2
      have hfuel' : target - (k + cavStepSize k) < fuel := by omega
      have hpos' : ∀ j ≥ k + cavStepSize k, 1 ≤ cavStepSize j := fun j hj ↦
        hpos j (le_trans (Nat.le_add_right k _) hj)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (k + cavStepSize k) hfuel' hkt' hpos'
      let L' := pspinCavBlocksAux fuel (k + cavStepSize k) target
      have hend_eq : pspinCavEnd k (k :: L') = pspinCavEnd (k + cavStepSize k) L' := by
        cases hL : L' with
        | nil => simp [pspinCavEnd]
        | cons a tl =>
          simp only [pspinCavEnd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)]
          cases hlast : (a :: tl).getLast? <;> simp_all [List.getLast?_eq_none_iff]
      rw [hend_eq]
      refine ⟨le_trans (Nat.le_add_right k _) h1, h2, h3, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨le_rfl, hcond.1⟩
        · exact ⟨le_trans (Nat.le_add_right k _) (h4 x hx').1, (h4 x hx').2⟩
      · rw [List.map_cons, List.sum_cons]
        change cavStepSize k + (L'.map cavStepSize).sum = pspinCavEnd (k + cavStepSize k) L' - k
        rw [h5]
        dsimp only [L']
        omega
    · simp only [hcond, ↓reduceIte]
      have hge1 : 1 ≤ cavStepSize k := hpos k le_rfl
      have hlt : target < k + cavStepSize k := by omega
      simp [pspinCavEnd, hkt, hlt]

private lemma pspinCavBlocksAux_sum_telescope (f : ℕ → ℝ) :
    ∀ (fuel k target : ℕ),
      ((pspinCavBlocksAux fuel k target).map (fun x ↦ f (x + cavStepSize x) - f x)).sum =
        f (pspinCavEnd k (pspinCavBlocksAux fuel k target)) - f k
  | 0, k, target => by simp [pspinCavBlocksAux, pspinCavEnd]
  | fuel + 1, k, target => by
    unfold pspinCavBlocksAux
    by_cases hcond : 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target
    · simp only [hcond, and_self, ↓reduceIte, List.map_cons, List.sum_cons]
      let L' := pspinCavBlocksAux fuel (k + cavStepSize k) target
      have hend_eq : pspinCavEnd k (k :: L') = pspinCavEnd (k + cavStepSize k) L' := by
        cases hL : L' with
        | nil => simp [pspinCavEnd]
        | cons a tl =>
          simp only [pspinCavEnd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)]
          cases hlast : (a :: tl).getLast? <;> simp_all [List.getLast?_eq_none_iff]
      rw [hend_eq, pspinCavBlocksAux_sum_telescope f fuel (k + cavStepSize k) target]
      ring
    · simp only [hcond, ↓reduceIte]
      simp [pspinCavEnd]

private lemma pspinCavBlocks_spec {k target : ℕ} (hkt : k ≤ target)
    (hpos : ∀ j ≥ k, 1 ≤ cavStepSize j) :
    k ≤ pspinCavEnd k (pspinCavBlocks k target) ∧
      pspinCavEnd k (pspinCavBlocks k target) ≤ target ∧
      target - pspinCavEnd k (pspinCavBlocks k target) < cavStepSize target ∧
      (∀ x ∈ pspinCavBlocks k target, k ≤ x ∧ 1 ≤ cavStepSize x) ∧
      ((pspinCavBlocks k target).map cavStepSize).sum =
        pspinCavEnd k (pspinCavBlocks k target) - k := by
  have h := pspinCavBlocksAux_spec (target - k + 1) k target (Nat.lt_succ_self _) hkt hpos
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  have hlt := lt_of_lt_of_le h.2.2.1 (Nat.add_le_add_left (cavStepSize_mono h.2.1) _)
  dsimp only [pspinCavBlocks]
  omega

private lemma pspinCavBlocks_sum_telescope (f : ℕ → ℝ) (k target : ℕ) :
    ((pspinCavBlocks k target).map (fun x ↦ f (x + cavStepSize x) - f x)).sum =
      f (pspinCavEnd k (pspinCavBlocks k target)) - f k :=
  pspinCavBlocksAux_sum_telescope f (target - k + 1) k target

private lemma integrable_u_integral_pspinCavityPolyMap (N m K : ℕ) (β : ℕ → ℝ) (h L : ℝ)
    (Pz Py : ℝ[X]) :
    Integrable (fun u : Fin N → ℝ ↦
      ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
          pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u : Measure OverlapArray))
      (pertParamMeasure N) := by
  have hcont : Continuous (fun u : Fin N → ℝ ↦
      ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
          pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
          Measure OverlapArray)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py)).comp
      (continuous_pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β)
        pspinUnitW pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h))
  refine Integrable.of_bound hcont.aestronglyMeasurable (cavityPolyBound h L Pz Py)
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint_Q : Integrable
      (fun Q ↦ pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q)
      (pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
        pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u : Measure OverlapArray) :=
    (pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py).integrable _
  calc |∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray)|
      ≤ ∫ Q, |pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q|
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun Q ↦ pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q)
          (μ := (pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray))
    _ ≤ ∫ _Q, cavityPolyBound h L Pz Py
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray) :=
        integral_mono hint_Q.abs (integrable_const _)
          (fun Q ↦ abs_pspinCavityPolyMap_le _ _ h L Pz Py Q)
    _ = cavityPolyBound h L Pz Py := by simp [integral_const, probReal_univ]

lemma sum_integral_pspinCavityPolyMap_block_le {N : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ cavStepSize N)
    (K : ℕ) (β : ℕ → ℝ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ x ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval x - Real.log x| < εz)
    (hPy : ∀ x ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval x - Real.log x| < εy) :
    (∑ m ∈ Finset.range (cavStepSize N),
      ∫ u, (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray))
        ∂pertParamMeasure N) ≤
      ((∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + cavStepSize N) K) -
        (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K)) +
      (cavStepSize N : ℝ) *
        (6 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ)) +
          (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / (N : ℝ) +
          ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
            (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
            ((cavStepSize N : ℝ) / (N : ℝ)) +
          (εz + εy +
            4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
            8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1))) := by
  let C1 : ℝ := ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)
  let C2 : ℝ := (∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
    (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))
  let err : ℝ := εz + εy +
    4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
    8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1)
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun k _ ↦ by positivity
  have hC2_nn : 0 ≤ C2 := add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pspinCoeffZ_nonneg β K k) (by positivity))
    (Finset.sum_nonneg fun k _ ↦ by positivity)
  let F (u : Fin N → ℝ) (k : ℕ) : ℝ :=
    ∫ q, Real.log (pspinExtPartition N k K β pspinUnitW (pspinFieldF0 (N + k) h)
      (pertScale N) u q.1 q.2) ∂pspinExtXZMeasure N k K
  have hae_step (u : Fin N → ℝ) (hu : ∀ i : Fin N, |u i| ≤ 3) :
      (∑ m ∈ Finset.range (cavStepSize N),
        ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray)) ≤
        ((∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + cavStepSize N) K) -
          (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K)) +
        (6 * (pertScale N) ^ 2 +
          (cavStepSize N : ℝ) * (C1 / (N : ℝ) + C2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err)) := by
    have hpt (m : ℕ) (hm : m ∈ Finset.range (cavStepSize N)) :
        (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
            ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
              pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
              Measure OverlapArray)) ≤
          (F u (m + 1) - F u m) +
            (C1 / (N : ℝ) + C2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err) := by
      have hbr := integral_pspinCavityPolyMap_pspinExtOverlapLawAt_le hN m K β h u hL hPz hPy
      rw [sum_pspinCoeffZ_eq, sum_pspinCoeffY_eq] at hbr
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hdiv1 : C1 / ((N : ℝ) + (m : ℝ) + 1) ≤ C1 / (N : ℝ) :=
        div_le_div_of_nonneg_left hC1_nn hNpos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hm_le : (m : ℝ) + 1 ≤ (cavStepSize N : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hm : m + 1 ≤ cavStepSize N)
      have hdiv2 : C2 * (((m : ℝ) + 1) / (N : ℝ)) ≤ C2 * ((cavStepSize N : ℝ) / (N : ℝ)) := by
        gcongr
      exact hbr.trans (by dsimp only [F, C1, C2, err]; linarith)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (F u) (cavStepSize N), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
    have hpertM := abs_integral_log_pspinExtPartition_sub_canon_le hN (cavStepSize N) K β h u hu
    have hpert0 := abs_integral_log_pspinExtPartition_sub_canon_le hN 0 K β h u hu
    have hFM : F u (cavStepSize N) ≤
        (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + cavStepSize N) K) +
          3 * (pertScale N) ^ 2 := by
      have heq : (fun σ (_ : Unit) ↦ h * ∑ i : Fin (N + cavStepSize N), isingSpin (σ i)) =
          pspinFieldF0 (N + cavStepSize N) h := rfl
      have hw : (fun _ : Unit ↦ (1 : ℝ)) = pspinUnitW := rfl
      rw [heq, hw] at hpertM
      exact (abs_le.mp hpertM).2 |> fun hle ↦ by dsimp only [F]; linarith
    have hF0 : (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K) -
        3 * (pertScale N) ^ 2 ≤ F u 0 := by
      have heq : (fun σ (_ : Unit) ↦ h * ∑ i : Fin (N + 0), isingSpin (σ i)) =
          pspinFieldF0 (N + 0) h := rfl
      have hw : (fun _ : Unit ↦ (1 : ℝ)) = pspinUnitW := rfl
      rw [heq, hw] at hpert0
      have hle := (abs_le.mp hpert0).1
      change -(3 * (pertScale N) ^ 2) ≤
        F u 0 - ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K at hle
      linarith
    linarith
  have hint_fn (m : ℕ) : Integrable (fun u : Fin N → ℝ ↦
      ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
          pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u : Measure OverlapArray))
      (pertParamMeasure N) :=
    integrable_u_integral_pspinCavityPolyMap N m K β h L Pz Py
  have hint_sum : Integrable (fun u : Fin N → ℝ ↦ ∑ m ∈ Finset.range (cavStepSize N),
      ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
          pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u : Measure OverlapArray))
      (pertParamMeasure N) :=
    integrable_finsetSum _ fun m _ ↦ hint_fn m
  have hae_le : ∀ᵐ u ∂pertParamMeasure N,
      (∑ m ∈ Finset.range (cavStepSize N),
        ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray)) ≤
        ((∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + cavStepSize N) K) -
          (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K)) +
        (6 * (pertScale N) ^ 2 +
          (cavStepSize N : ℝ) * (C1 / (N : ℝ) + C2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err)) := by
    filter_upwards [ae_pertParamMeasure_abs_le N] with u hu
    exact hae_step u hu
  have hmono := integral_mono_ae hint_sum (integrable_const _) hae_le
  rw [integral_finsetSum _ fun m _ ↦ hint_fn m, integral_const, probReal_univ, one_smul] at hmono
  have hMpos : (0 : ℝ) < (cavStepSize N : ℝ) := Nat.cast_pos.mpr hM
  have hscale_eq :
      (cavStepSize N : ℝ) * (6 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ))) =
        6 * (pertScale N) ^ 2 := by
    field_simp [hMpos.ne']
  calc ∑ m ∈ Finset.range (cavStepSize N),
        ∫ u, (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
            Measure OverlapArray))
          ∂pertParamMeasure N
      ≤ ((∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + cavStepSize N) K) -
          (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K)) +
        (6 * (pertScale N) ^ 2 +
          (cavStepSize N : ℝ) *
            (C1 / (N : ℝ) + C2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err)) := hmono
    _ = ((∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + cavStepSize N) K) -
          (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK N K)) +
        (cavStepSize N : ℝ) *
          (6 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ)) +
            C1 / (N : ℝ) + C2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err) := by
        rw [← hscale_eq]; ring

end PSpinBlockTelescope

section PSpinEmpiricalMixture

private noncomputable def pspinCavPairs (L : List ℕ) : List (ℕ × ℕ) :=
  L.flatMap fun x ↦ (List.range (cavStepSize x)).map fun m ↦ (x, m)

private lemma pspinCavPairs_length_eq (L : List ℕ) :
    (pspinCavPairs L).length = (L.map cavStepSize).sum := by
  induction L with
  | nil => simp [pspinCavPairs]
  | cons a tl ih =>
    simp only [pspinCavPairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma mem_pspinCavPairs_iff {L : List ℕ} {p : ℕ × ℕ} :
    p ∈ pspinCavPairs L ↔ p.1 ∈ L ∧ p.2 < cavStepSize p.1 := by
  simp only [pspinCavPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, m, hm, rfl⟩
    exact ⟨hx, hm⟩
  · rintro ⟨hx, hm⟩
    exact ⟨p.1, hx, p.2, hm, rfl⟩

private noncomputable def pspinEmpLawMeas (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (pairs : List (ℕ × ℕ)) : Measure (ProbabilityMeasure OverlapArray) :=
  (pairs.length : ℝ≥0∞)⁻¹ •
    ∑ j : Fin pairs.length,
      (pertParamMeasure pairs[j].1).map
        (pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
          (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
          pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 (pairs[j].1 + pairs[j].2) h))

private lemma isProbabilityMeasure_pspinEmpLawMeas (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    IsProbabilityMeasure (pspinEmpLawMeas K β h pairs) := by
  refine ⟨?_⟩
  rw [pspinEmpLawMeas, smul_apply, smul_eq_mul]
  have hterm (j : Fin pairs.length) :
      ((pertParamMeasure pairs[j].1).map
        (pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
          (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
          pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 (pairs[j].1 + pairs[j].2) h))) Set.univ = 1 := by
    rw [Measure.map_apply
      (continuous_pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K _ _ _ _ _).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)

private noncomputable def pspinEmpLaw (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
  ⟨pspinEmpLawMeas K β h pairs, isProbabilityMeasure_pspinEmpLawMeas K β h hp⟩

private lemma integral_pspinEmpLaw (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length)
    (F : C(ProbabilityMeasure OverlapArray, ℝ)) :
    (∫ μ, F μ ∂(pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray))) =
      (pairs.length : ℝ)⁻¹ *
        ∑ j : Fin pairs.length,
          ∫ u, F (pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
            (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
            pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
            (pspinFieldF0 (pairs[j].1 + pairs[j].2) h) u)
            ∂pertParamMeasure pairs[j].1 := by
  let μj (j : Fin pairs.length) : Measure (ProbabilityMeasure OverlapArray) :=
    (pertParamMeasure pairs[j].1).map
      (pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
        (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
        pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 (pairs[j].1 + pairs[j].2) h))
  have hprobj (j : Fin pairs.length) : IsProbabilityMeasure (μj j) :=
    ⟨by
      dsimp only [μj]
      rw [Measure.map_apply
        (continuous_pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K _ _ _ _ _).measurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨C, hC⟩ :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ F.continuous.continuousOn
  have hintj (j : Fin pairs.length) : Integrable F (μj j) :=
    Integrable.of_bound F.continuous.aestronglyMeasurable C
      (.of_forall fun μ ↦ hC μ (Set.mem_univ μ))
  change (∫ μ, F μ
    ∂((pairs.length : ℝ≥0∞)⁻¹ • ∑ j : Fin pairs.length, μj j)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ ↦ hintj j),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [μj]
  exact integral_map
    (continuous_pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K _ _ _ _ _).measurable.aemeasurable
    F.continuous.aestronglyMeasurable

private lemma pspinEmpLaw_set_eq_one (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length)
    {S : Set (ProbabilityMeasure OverlapArray)} (hS : MeasurableSet S)
    (hmem : ∀ j : Fin pairs.length, ∀ u : Fin pairs[j].1 → ℝ,
      pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
        (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
        pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 (pairs[j].1 + pairs[j].2) h) u ∈ S) :
    (pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray)) S = 1 := by
  change ((pairs.length : ℝ≥0∞)⁻¹ • ∑ j : Fin pairs.length,
    (pertParamMeasure pairs[j].1).map
      (pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
        (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
        pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 (pairs[j].1 + pairs[j].2) h))) S = 1
  rw [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  have hterm (j : Fin pairs.length) :
      ((pertParamMeasure pairs[j].1).map
        (pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
          (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
          pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 (pairs[j].1 + pairs[j].2) h))) S = 1 := by
    rw [Measure.map_apply
      (continuous_pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K _ _ _ _ _).measurable hS]
    have hpre :
        pspinExtOverlapLawAt pairs[j].1 pairs[j].2 K
            (pspinBaseEffTemp (pairs[j].1 + pairs[j].2) β)
            pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
            (pspinFieldF0 (pairs[j].1 + pairs[j].2) h) ⁻¹' S = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ hmem j u
    rw [hpre, measure_univ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)

private lemma sum_map_pspinCavPairs (g : ℕ × ℕ → ℝ) (blk : List ℕ) :
    ((pspinCavPairs blk).map g).sum =
      (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum := by
  have hrange : ∀ a n : ℕ, ((List.range n).map fun m ↦ g (a, m)).sum =
      ∑ m ∈ Finset.range n, g (a, m) := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => simp [List.range_succ, Finset.sum_range_succ, ihn]
  induction blk with
  | nil => simp [pspinCavPairs]
  | cons a tl ih =>
    simp only [pspinCavPairs, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    have h1 : (List.map (g ∘ fun m ↦ (a, m)) (List.range (cavStepSize a))).sum =
        ∑ m ∈ Finset.range (cavStepSize a), g (a, m) := by
      change (List.map (fun m ↦ g (a, m)) (List.range (cavStepSize a))).sum = _
      exact hrange a (cavStepSize a)
    rw [ih, h1]

end PSpinEmpiricalMixture

section PSpinLowerProof

private noncomputable def extendPermP (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun k := if hk : k < n then (σ ⟨k, hk⟩).1 else k
  invFun k := if hk : k < n then (σ.symm ⟨k, hk⟩).1 else k
  left_inv k := by
    by_cases hk : k < n
    · have hs : (σ ⟨k, hk⟩).1 < n := (σ ⟨k, hk⟩).2
      simp [hk, hs]
    · simp [hk]
  right_inv k := by
    by_cases hk : k < n
    · have hs : (σ.symm ⟨k, hk⟩).1 < n := (σ.symm ⟨k, hk⟩).2
      simp [hk, hs]
    · simp [hk]

private lemma finite_support_extendPermP (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    {k | extendPermP n σ k ≠ k}.Finite := by
  refine (Finset.finite_toSet (Finset.range n)).subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hk' : ¬ k < n := hge
  exact hk (by simp [extendPermP, hk'])

private lemma exists_extendPermP_eq {τ : Equiv.Perm ℕ} (hτ : {k | τ k ≠ k}.Finite) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)), τ = extendPermP n σ := by
  obtain ⟨m, hm⟩ := hτ.bddAbove
  let n := m + 1
  have hfix : ∀ k, n ≤ k → τ k = k := fun k hk ↦ by
    by_contra hne
    have hle := hm hne
    omega
  have hlt (k : ℕ) (hk : k < n) : τ k < n := by
    by_contra hge
    have hk' : n ≤ τ k := Nat.le_of_not_lt hge
    have hfix' : τ (τ k) = τ k := hfix (τ k) hk'
    have hkeq : τ k = k := τ.injective hfix'
    omega
  have hsymm_lt (k : ℕ) (hk : k < n) : τ.symm k < n := by
    by_contra hge
    have hk' : n ≤ τ.symm k := Nat.le_of_not_lt hge
    have hfix' : τ (τ.symm k) = τ.symm k := hfix (τ.symm k) hk'
    rw [τ.apply_symm_apply] at hfix'
    omega
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨τ i.1, hlt i.1 i.2⟩
      invFun := fun i ↦ ⟨τ.symm i.1, hsymm_lt i.1 i.2⟩
      left_inv := fun i ↦ Fin.ext (τ.symm_apply_apply i.1)
      right_inv := fun i ↦ Fin.ext (τ.apply_symm_apply i.1) }
  refine ⟨n, σ, Equiv.ext fun k ↦ ?_⟩
  by_cases hk : k < n
  · simp [extendPermP, σ, hk]
  · simp [extendPermP, hk, hfix k (Nat.le_of_not_lt hk)]

private lemma ae_isWeaklyExchangeable_pspinEmpLaw (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    ∀ᵐ μ ∂(pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ := by
  have hwe : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ∀ᵐ μ ∂(pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray)),
        μ.map (permOverlap (extendPermP n σ)) = μ := by
    intro n σ
    let F : Set (ProbabilityMeasure OverlapArray) :=
      {μ | μ.map (permOverlap (extendPermP n σ)) = μ}
    have hFc : IsClosed F := isClosed_eq
      (ProbabilityMeasure.continuous_map (continuous_permOverlap (extendPermP n σ)))
      continuous_id
    refine (mem_ae_iff_prob_eq_one hFc.measurableSet).mpr
      (pspinEmpLaw_set_eq_one K β h hp hFc.measurableSet fun j u ↦ ?_)
    exact isWeaklyExchangeable_iff.mp
      (isReplicaOverlapLaw_iff.mp (isReplicaOverlapLaw_pspinExtOverlapLawAt
        pairs[j].1 pairs[j].2 K _ pspinUnitW pspinUnitW_nonneg sum_pspinUnitW _ u)).1
      (extendPermP n σ) (finite_support_extendPermP n σ)
  have hall : ∀ᵐ μ ∂(pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray)),
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), μ.map (permOverlap (extendPermP n σ)) = μ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact fun σ ↦ hwe n σ
  filter_upwards [hall] with μ hμ
  rw [isWeaklyExchangeable_iff]
  intro τ hτ
  obtain ⟨n, σ, rfl⟩ := exists_extendPermP_eq hτ
  exact hμ n σ

private lemma tendsto_pspinEmpLaw_ghirlandaGuerra (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairsAt : ℕ → List (ℕ × ℕ)} (hp : ∀ s, 0 < (pairsAt s).length)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {N_start : ℕ → ℕ} (hN_start_atTop : Tendsto N_start atTop atTop)
    (hmem_spec : ∀ s (p : ℕ × ℕ), p ∈ pairsAt s → N_start s ≤ p.1 ∧ p.2 ≤ p.1)
    {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Tendsto (fun k ↦
      ∫ μ, |ghirlandaGuerraDefect n μ Ψ f|
        ∂(pspinEmpLaw K β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let Cβ : ℝ := pSpinCovSeries (βTrunc K β) 1
  obtain ⟨N₀, hN₀⟩ :=
    eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_lt.{0} hn Cβ Ψ f hε
  obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hN_start_atTop N₀
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop t₀
  refine ⟨k₀, fun k hk ↦ ?_⟩
  let F_gg : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦ |ghirlandaGuerraDefect n μ Ψ f|,
      (continuous_ghirlandaGuerraDefect_measure Ψ f).abs⟩
  have h_eq := integral_pspinEmpLaw K β h (hp (φ k)) F_gg
  have hnonneg : 0 ≤
      ∫ μ, F_gg μ ∂(pspinEmpLaw K β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray)) := by
    rw [h_eq]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hterm_lt (j : Fin (pairsAt (φ k)).length) :
      (∫ u, F_gg (pspinExtOverlapLawAt (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 K
          (pspinBaseEffTemp ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) β)
          pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) h) u)
        ∂pertParamMeasure (pairsAt (φ k))[j].1) < ε := by
    have hspec := hmem_spec (φ k) _ (List.getElem_mem j.2)
    have hN₀_le : N₀ ≤ (pairsAt (φ k))[j].1 := le_trans (ht₀ _ (hk₀ k hk)) hspec.1
    exact hN₀ _ hN₀_le _ hspec.2 K _
      (pSpinCovSeries_pspinBaseEffTemp_le _ K β) pspinUnitW pspinUnitW_nonneg sum_pspinUnitW _
  have hlt : (∫ μ, F_gg μ
      ∂(pspinEmpLaw K β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray))) < ε := by
    rw [h_eq]
    have hp_posR : (0 : ℝ) < ((pairsAt (φ k)).length : ℝ) :=
      Nat.cast_pos.mpr (hp (φ k))
    have hne : (Finset.univ : Finset (Fin (pairsAt (φ k)).length)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp (φ k)))
    have hsum_lt :
        (∑ j : Fin (pairsAt (φ k)).length,
          ∫ u, F_gg (pspinExtOverlapLawAt (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 K
              (pspinBaseEffTemp ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) β)
              pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
              (pspinFieldF0 ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) h) u)
            ∂pertParamMeasure (pairsAt (φ k))[j].1) <
          ((pairsAt (φ k)).length : ℝ) * ε := by
      calc _ < ∑ _j : Fin (pairsAt (φ k)).length, ε :=
            Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ hterm_lt j)
        _ = ((pairsAt (φ k)).length : ℝ) * ε := by simp
    calc ((pairsAt (φ k)).length : ℝ)⁻¹ * _
        < ((pairsAt (φ k)).length : ℝ)⁻¹ * (((pairsAt (φ k)).length : ℝ) * ε) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hp_posR)
      _ = ε := by field_simp [hp_posR.ne']
  change dist (∫ μ, F_gg μ
    ∂(pspinEmpLaw K β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt

private lemma tendsto_natSqrt_atTopP : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun _n hn ↦ Nat.le_sqrt.mpr hn⟩

private lemma tendsto_natSqrt_div_atTopP :
    Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ ↦ ((Nat.sqrt N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_natSqrt_atTopP)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hsq : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le N
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  calc (Nat.sqrt N : ℝ)
      = ((Nat.sqrt N : ℝ))⁻¹ * ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) := by
        field_simp [hs_pos.ne']
    _ ≤ ((Nat.sqrt N : ℝ))⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hs_pos.le)

private lemma tail_bound_L_pspin (K : ℕ) (β : ℕ → ℝ) (h η : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧
      4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
        8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1) < η / 8 := by
  let VZ := pSpinCovDeriv (βTrunc K β) 1
  let VY := pSpinCovTheta (βTrunc K β) 1
  have hlim : Tendsto (fun L : ℝ ↦
      4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) +
        8 * Real.exp (-L / 2 + 9 / 2 * VY)) atTop (𝓝 0) := by
    have hL : Tendsto (fun L : ℝ ↦ -(L / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h1 :
        Tendsto (fun L : ℝ ↦ 4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ)) atTop (𝓝 0) := by
      have he1 :
          Tendsto (fun L : ℝ ↦ Real.exp (|h| + 9 / 8 * VZ + -(L / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ hL)
      have hmul :
          Tendsto (fun L : ℝ ↦ 4 * Real.exp (|h| + 9 / 8 * VZ + -(L / 2))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul he1
      refine hmul.congr fun L ↦ ?_
      ring_nf
    have h2 :
        Tendsto (fun L : ℝ ↦ 8 * Real.exp (-L / 2 + 9 / 2 * VY)) atTop (𝓝 0) := by
      have he2 :
          Tendsto (fun L : ℝ ↦ Real.exp (-(L / 2) + 9 / 2 * VY)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hL)
      have hmul :
          Tendsto (fun L : ℝ ↦ 8 * Real.exp (-(L / 2) + 9 / 2 * VY)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul he2
      refine hmul.congr fun L ↦ ?_
      rw [neg_div]
    simpa using h1.add h2
  have hev_lt : ∀ᶠ L : ℝ in atTop,
      4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) +
        8 * Real.exp (-L / 2 + 9 / 2 * VY) < η / 8 :=
    (tendsto_order.1 hlim).2 (η / 8) (by positivity)
  obtain ⟨L, hL⟩ := (hev_lt.and (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨L, hL.2, hL.1⟩

private lemma pspinEmpLaw_cavityPolyMap_le (K : ℕ) (β : ℕ → ℝ) {h L εz εy η : ℝ} {Pz Py : ℝ[X]}
    (hL : 0 ≤ L)
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy)
    {N₁ N_s T : ℕ} (hNs_le : N_s + cavStepSize T + 1 ≤ T)
    (hF_le : canonFreeEnergyK T K β h ≤ parisiVariationalInf (βTrunc K β) h - η)
    (hN₁ : ∀ j ≥ N₁, 1 ≤ j ∧ 1 ≤ cavStepSize j ∧
      6 * ((pertScale j) ^ 2 / (cavStepSize j : ℝ)) +
        (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / (j : ℝ) +
        ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
          (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
          ((cavStepSize j : ℝ) / (j : ℝ)) < η / 16)
    (hN1_le : N₁ ≤ N_s)
    (hfe_err :
      2 * (Real.log (2 * Real.cosh h) +
          (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)) *
          (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
        (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) < η / 16)
    (herr_lt :
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
        8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1) < η / 4)
    (hp : 0 < (pspinCavPairs (pspinCavBlocks N_s T)).length) :
    (∫ μ, (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(μ : Measure OverlapArray))
        ∂(pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray))) ≤
      parisiVariationalInf (βTrunc K β) h - (5 / 8) * η := by
  let err : ℝ := εz + εy +
    4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
    8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1)
  let C_fe : ℝ := Real.log (2 * Real.cosh h) +
    (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)
  have h1_nn : 0 ≤ pSpinCovDeriv (βTrunc K β) 1 := by
    rw [pSpinCovDeriv_def]; exact tsum_nonneg fun k ↦ by positivity
  have hcosh : 1 ≤ Real.cosh h := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hpos : 0 < Real.exp h := Real.exp_pos h
    have hsq : 0 ≤ (Real.exp h - 1) ^ 2 := sq_nonneg _
    have h2 : 2 ≤ Real.exp h + (Real.exp h)⁻¹ := by
      have : 2 * Real.exp h ≤ Real.exp h * Real.exp h + 1 := by nlinarith
      calc (2 : ℝ) = (2 * Real.exp h) * (Real.exp h)⁻¹ := by field_simp [hpos.ne']
        _ ≤ (Real.exp h * Real.exp h + 1) * (Real.exp h)⁻¹ :=
          mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hpos.le)
        _ = Real.exp h + (Real.exp h)⁻¹ := by field_simp [hpos.ne']
    linarith
  have hC_fe : 0 ≤ C_fe := add_nonneg
    (Real.log_nonneg (by linarith))
    (add_nonneg (by positivity) (pSpinCovSeries_one_nonneg (βTrunc K β)))
  let F_cav : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦
        ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(μ : Measure OverlapArray),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py)⟩
  let blk := pspinCavBlocks N_s T
  let pairs := pspinCavPairs blk
  let k₁ := pspinCavEnd N_s blk
  have hkt : N_s ≤ T := by omega
  have hpos : ∀ j ≥ N_s, 1 ≤ cavStepSize j := fun j hj ↦ (hN₁ j (le_trans hN1_le hj)).2.1
  have hspec := pspinCavBlocks_spec hkt hpos
  have hk₁_gt : N_s < k₁ := by
    have : 0 < (pspinCavPairs (pspinCavBlocks N_s T)).length := hp
    rw [pspinCavPairs_length_eq, hspec.2.2.2.2] at this
    change N_s < pspinCavEnd N_s (pspinCavBlocks N_s T)
    omega
  have hk₁_sub_pos : (0 : ℝ) < (k₁ : ℝ) - (N_s : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hk₁_gt)
  have hsum_blk (x : ℕ) (hx : x ∈ blk) :
      (∑ m ∈ Finset.range (cavStepSize x),
        ∫ u, F_cav (pspinExtOverlapLawAt x m K (pspinBaseEffTemp (x + m) β) pspinUnitW
          pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (x + m) h) u) ∂pertParamMeasure x) ≤
        ((∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK (x + cavStepSize x) K) -
          (∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK x K)) +
          (cavStepSize x : ℝ) * (η / 16 + err) := by
    have hx₁ : N₁ ≤ x := le_trans hN1_le (hspec.2.2.2.1 x hx).1
    have hN1x := hN₁ x hx₁
    have h1 := sum_integral_pspinCavityPolyMap_block_le hN1x.1 hN1x.2.1 K β h hL hPz hPy
    have h2 :
        (cavStepSize x : ℝ) *
          (6 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
            (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / (x : ℝ) +
            ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
              (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
              ((cavStepSize x : ℝ) / (x : ℝ)) + err) ≤
          (cavStepSize x : ℝ) * (η / 16 + err) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [hN1x.2.2]
    exact h1.trans (add_le_add le_rfl h2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    ∫ u, F_cav (pspinExtOverlapLawAt p.1 p.2 K (pspinBaseEffTemp (p.1 + p.2) β) pspinUnitW
      pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (p.1 + p.2) h) u) ∂pertParamMeasure p.1
  have hsum_list :
      (∑ j : Fin pairs.length, g pairs[j]) =
        (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum := by
    have hfin : (∑ j : Fin pairs.length, g pairs[j]) = (pairs.map g).sum :=
      (List.sum_ofFn).symm.trans (by simp)
    rw [hfin]
    exact sum_map_pspinCavPairs g blk
  have hlist_le :
      (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum ≤
        (blk.map fun x ↦
          ((∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK (x + cavStepSize x) K) -
            (∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK x K)) +
            (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
    have hgen : ∀ l : List ℕ, (∀ x ∈ l,
        (∑ m ∈ Finset.range (cavStepSize x), g (x, m)) ≤
          ((∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK (x + cavStepSize x) K) -
            (∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK x K)) +
            (cavStepSize x : ℝ) * (η / 16 + err)) →
        (l.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum ≤
          (l.map fun x ↦
            ((∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK (x + cavStepSize x) K) -
              (∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK x K)) +
              (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        exact add_le_add (hl a List.mem_cons_self)
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    exact hgen blk hsum_blk
  let S_k (k : ℕ) : ℝ := ∫ q, Real.log (canonPartitionK β h q) ∂canonMeasureK k K
  have hrhs_split :
      (blk.map fun x ↦
        (S_k (x + cavStepSize x) - S_k x) + (cavStepSize x : ℝ) * (η / 16 + err)).sum =
        (S_k k₁ - S_k N_s) + (pairs.length : ℝ) * (η / 16 + err) := by
    have htel := pspinCavBlocks_sum_telescope S_k N_s T
    have hmap_add : ∀ l : List ℕ,
        (l.map fun x ↦ (S_k (x + cavStepSize x) - S_k x) +
            (cavStepSize x : ℝ) * (η / 16 + err)).sum =
          (l.map fun x ↦ S_k (x + cavStepSize x) - S_k x).sum +
            (l.map fun x ↦ (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
      intro l; induction l with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlen : (pairs.length : ℝ) = (blk.map fun x ↦ (cavStepSize x : ℝ)).sum := by
      dsimp only [pairs]; rw [pspinCavPairs_length_eq]
      induction blk with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    have hmul :
        (blk.map fun x ↦ (cavStepSize x : ℝ) * (η / 16 + err)).sum =
          (blk.map fun x ↦ (cavStepSize x : ℝ)).sum * (η / 16 + err) := by
      induction blk with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmap_add blk, hmul, ← hlen]
    change _ = (S_k (pspinCavEnd N_s blk) - S_k N_s) + _
    rw [htel]
  have hlen_eq : (pairs.length : ℝ) = (k₁ : ℝ) - (N_s : ℝ) := by
    have hlenN : pairs.length = k₁ - N_s := by
      dsimp only [pairs]
      rw [pspinCavPairs_length_eq, hspec.2.2.2.2]
    rw [hlenN, Nat.cast_sub hspec.1]
  have hS_T := abs_integral_log_canonPartitionK_sub_le K β h k₁ T hspec.2.1
  have hS_0 := abs_integral_log_canonPartitionK_le N_s K β h
  have hT_pos : 1 ≤ T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_k₁ : (T - k₁ : ℕ) ≤ cavStepSize T := hspec.2.2.1.le
  have hS_T' : |S_k k₁ - S_k T| ≤ (cavStepSize T : ℝ) * C_fe := by
    rw [abs_sub_comm]
    exact hS_T.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT_k₁) hC_fe)
  have hF_abs : |canonFreeEnergyK T K β h| ≤ C_fe := abs_canonFreeEnergyK_le T K β h
  have hS_eq : S_k T = (T : ℝ) * canonFreeEnergyK T K β h := by
    dsimp only [S_k]
    rw [canonFreeEnergyK_def]
    simp_rw [canonRandomFreeEnergyK_def, one_div]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hT_posR.ne', one_mul]
  have hden_ge : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) ≤
      (k₁ : ℝ) - (N_s : ℝ) := by
    have hsub : ((T - k₁ : ℕ) : ℝ) ≤ (cavStepSize T : ℝ) := by exact_mod_cast hT_k₁
    rw [Nat.cast_sub hspec.2.1] at hsub
    have hdiv : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
        (T : ℝ) - ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
      field_simp [hT_posR.ne']
    linarith
  have hdiff_free :
      (S_k k₁ - S_k N_s) / (pairs.length : ℝ) - canonFreeEnergyK T K β h ≤ η / 16 := by
    rw [hlen_eq]
    let den : ℝ := (k₁ : ℝ) - (N_s : ℝ)
    have hden_ne : den ≠ 0 := hk₁_sub_pos.ne'
    have hid : (S_k k₁ - S_k N_s) / den - canonFreeEnergyK T K β h =
        ((S_k k₁ - S_k T) - S_k N_s + ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) *
          canonFreeEnergyK T K β h) / den := by
      have hST : S_k T = (T : ℝ) * canonFreeEnergyK T K β h := hS_eq
      field_simp [hden_ne]
      rw [hST]
      ring
    rw [hid]
    have hsub_le : ((T : ℝ) - (k₁ : ℝ)) ≤ (cavStepSize T : ℝ) := by
      have h1 : ((T - k₁ : ℕ) : ℝ) ≤ (cavStepSize T : ℝ) := by exact_mod_cast hT_k₁
      rwa [Nat.cast_sub hspec.2.1] at h1
    have hnum_le : (S_k k₁ - S_k T) - S_k N_s +
        ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * canonFreeEnergyK T K β h ≤
        2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
      have h1 := (abs_le.mp hS_T').2
      have h2 := (abs_le.mp hS_0).1
      have h3 : ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * canonFreeEnergyK T K β h ≤
          ((N_s : ℝ) + (cavStepSize T : ℝ)) * C_fe := by
        have hn1 : 0 ≤ (N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ)) := by
          have : (k₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hspec.2.1
          linarith [Nat.cast_nonneg (α := ℝ) N_s]
        calc ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * canonFreeEnergyK T K β h
            ≤ ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * C_fe :=
              mul_le_mul_of_nonneg_left (abs_le.mp hF_abs).2 hn1
          _ ≤ ((N_s : ℝ) + (cavStepSize T : ℝ)) * C_fe :=
              mul_le_mul_of_nonneg_right (by linarith) hC_fe
      linarith
    have hden_pos : 0 < (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := by
      have hdiv : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
          (T : ℝ) - ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
        field_simp [hT_posR.ne']
      rw [hdiv]
      have hltR : (N_s : ℝ) + (cavStepSize T : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hNs_le
      linarith
    have hfrac_le :
        (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) / den ≤
          2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := by
      have heq_rhs :
          2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
            (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) /
              ((T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ))) := by
        field_simp [hT_posR.ne']
      rw [heq_rhs]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    calc ((S_k k₁ - S_k T) - S_k N_s + ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) *
            canonFreeEnergyK T K β h) / den
        ≤ (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) / den :=
          div_le_div_of_nonneg_right hnum_le hk₁_sub_pos.le
      _ ≤ 2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := hfrac_le
      _ ≤ η / 16 := hfe_err.le
  change (∫ μ, F_cav μ ∂(pspinEmpLaw K β h hp : Measure (ProbabilityMeasure OverlapArray))) ≤ _
  rw [integral_pspinEmpLaw K β h hp F_cav]
  change (pairs.length : ℝ)⁻¹ * ∑ j : Fin pairs.length, g pairs[j] ≤ _
  rw [hsum_list]
  have htot := hlist_le.trans_eq hrhs_split
  have hp_posR : (0 : ℝ) < (pairs.length : ℝ) := Nat.cast_pos.mpr hp
  calc (pairs.length : ℝ)⁻¹ * _
      ≤ (pairs.length : ℝ)⁻¹ *
          ((S_k k₁ - S_k N_s) + (pairs.length : ℝ) * (η / 16 + err)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hp_posR.le)
    _ = (S_k k₁ - S_k N_s) / (pairs.length : ℝ) + (η / 16 + err) := by
        field_simp [hp_posR.ne']
    _ ≤ (canonFreeEnergyK T K β h + η / 16) + (η / 16 + err) := by linarith
    _ ≤ (parisiVariationalInf (βTrunc K β) h - η) + η / 16 + η / 16 + η / 4 := by
        linarith [hF_le, herr_lt]
    _ = parisiVariationalInf (βTrunc K β) h - (5 / 8) * η := by ring

/-- Truncated mixed $p$-spin asymptotic Parisi lower bound. -/
theorem eventually_parisiVariationalInf_sub_le_canonFreeEnergyK
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (K : ℕ) (h η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      parisiVariationalInf (βTrunc K β) h - η ≤ canonFreeEnergyK N K β h := by
  by_contra hnot
  have hfreq : ∃ᶠ N : ℕ in atTop,
      canonFreeEnergyK N K β h < parisiVariationalInf (βTrunc K β) h - η := by
    simpa only [Filter.not_eventually, not_le] using hnot
  obtain ⟨N_seq, hmono_N, hF_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hF_le : ∀ s, canonFreeEnergyK (N_seq s) K β h ≤ parisiVariationalInf (βTrunc K β) h - η :=
    fun s ↦ (hF_lt s).le
  obtain ⟨L, hL, htail⟩ := tail_bound_L_pspin K β h η hη
  let εz : ℝ := η / 16
  let εy : ℝ := η / 16
  obtain ⟨Pz, Py, hPz, hPy⟩ := exists_cavityPoly_approx h L (by positivity : 0 < εz)
    (by positivity : 0 < εy)
  let err : ℝ := εz + εy +
    4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
    8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1)
  have herr_lt : err < η / 4 := by dsimp only [err, εz, εy]; linarith
  let C1 : ℝ := ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)
  let C2 : ℝ := (∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
    (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))
  let C_fe : ℝ := Real.log (2 * Real.cosh h) +
    (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1)
  have herr_blk_lim :
      Tendsto (fun x : ℕ ↦
        6 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
          C1 / (x : ℝ) + C2 * ((cavStepSize x : ℝ) / (x : ℝ))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℕ ↦ 6 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_pertScale_sq_div_cavStepSize
    have ht2 : Tendsto (fun x : ℕ ↦ C1 / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht3 : Tendsto (fun x : ℕ ↦ C2 * ((cavStepSize x : ℝ) / (x : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_cavStepSize_div_atTop
    simpa only [add_zero] using (ht1.add ht2).add ht3
  have hev_blk : ∀ᶠ x : ℕ in atTop,
      6 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
        C1 / (x : ℝ) + C2 * ((cavStepSize x : ℝ) / (x : ℝ)) < η / 16 :=
    (tendsto_order.1 herr_blk_lim).2 (η / 16) (by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 1).and (eventually_one_le_cavStepSize.and hev_blk))
  let N_start (s : ℕ) : ℕ := max N₁ (Nat.sqrt (N_seq s))
  have hN_start_atTop : Tendsto N_start atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨s₀, hs₀⟩ := tendsto_atTop_atTop.mp
        (tendsto_natSqrt_atTopP.comp hmono_N.tendsto_atTop) B
      exact ⟨s₀, fun s hs ↦ le_trans (hs₀ s hs) (le_max_right _ _)⟩
  have hratio_zero :
      Tendsto (fun s : ℕ ↦
        ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) atTop (𝓝 0) := by
    have hNseq_atTop : Tendsto N_seq atTop atTop := hmono_N.tendsto_atTop
    have h1 : Tendsto (fun s : ℕ ↦
        ((N₁ : ℝ) / (N_seq s : ℝ)) + ((Nat.sqrt (N_seq s) : ℝ) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hNseq_atTop)).add
        (tendsto_natSqrt_div_atTopP.comp hNseq_atTop)
    have h2 : Tendsto (fun s : ℕ ↦ (cavStepSize (N_seq s) : ℝ) / (N_seq s : ℝ))
        atTop (𝓝 0) := tendsto_cavStepSize_div_atTop.comp hNseq_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (.of_forall fun s ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hNs : 1 ≤ N_seq s := le_trans hs (hmono_N.id_le s)
    have hNs_pos : (0 : ℝ) < (N_seq s : ℝ) := Nat.cast_pos.mpr hNs
    have hmax : (N_start s : ℝ) ≤ (N₁ : ℝ) + (Nat.sqrt (N_seq s) : ℝ) := by
      dsimp only [N_start]
      exact_mod_cast Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    rw [add_div]
    refine add_le_add ?_ le_rfl
    rw [← add_div]
    exact div_le_div_of_nonneg_right hmax hNs_pos.le
  have hfe_err_lim :
      Tendsto (fun s : ℕ ↦
        2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) /
          (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by
    have hnum : Tendsto (fun s : ℕ ↦
        2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hratio_zero
    have hden : Tendsto (fun s : ℕ ↦
        1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hratio_zero
    have hdiv : Tendsto (fun s : ℕ ↦
        (2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ))) /
          (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
    rwa [zero_div] at hdiv
  have hev_start_le :
      ∀ᶠ s : ℕ in atTop, N_start s + cavStepSize (N_seq s) + 1 ≤ N_seq s := by
    have hr_lt : ∀ᶠ s : ℕ in atTop,
        ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ) < 1 / 2 :=
      (tendsto_order.1 hratio_zero).2 (1 / 2) (by norm_num)
    refine (hr_lt.and (hmono_N.tendsto_atTop.eventually_ge_atTop 4)).mono fun s ⟨hr, hN4⟩ ↦ ?_
    have hNs_pos : (0 : ℝ) < (N_seq s : ℝ) := by positivity
    rw [div_lt_iff₀ hNs_pos] at hr
    have hleR : (N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ) + 1 ≤ (N_seq s : ℝ) := by
      have hN4' : (4 : ℝ) ≤ (N_seq s : ℝ) := by exact_mod_cast hN4
      linarith
    exact_mod_cast hleR
  have hev_fe_err : ∀ᶠ s : ℕ in atTop,
      2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) /
        (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) < η / 16 :=
    (tendsto_order.1 hfe_err_lim).2 (η / 16) (by positivity)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hev_start_le.and hev_fe_err)
  let pairsAt (s : ℕ) : List (ℕ × ℕ) :=
    pspinCavPairs (pspinCavBlocks (N_start (s + s₀)) (N_seq (s + s₀)))
  have hp_pos (s : ℕ) : 0 < (pairsAt s).length := by
    let t := s + s₀
    have ht_spec := hs₀ t (Nat.le_add_left s₀ s)
    have hpos : ∀ j ≥ N_start t, 1 ≤ cavStepSize j := fun j hj ↦
      (hN₁ j (le_trans (le_max_left _ _) hj)).2.1
    have hspec := pspinCavBlocks_spec (by omega : N_start t ≤ N_seq t) hpos
    rw [pspinCavPairs_length_eq, hspec.2.2.2.2]
    omega
  let Λs (s : ℕ) : ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
    pspinEmpLaw K β h (hp_pos s)
  obtain ⟨Λ_lim, -, φ, hφ_mono, hΛ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact
      (Set.univ : Set (ProbabilityMeasure (ProbabilityMeasure OverlapArray))))
      (fun s ↦ Set.mem_univ (Λs s))
  let F_cav : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦
        ∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
          ∂(μ : Measure OverlapArray),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py)⟩
  let F_cav_b : ProbabilityMeasure OverlapArray →ᵇ ℝ := mkOfCompact F_cav
  have hΛs_bound (s : ℕ) :
      (∫ μ, F_cav μ ∂(Λs s : Measure (ProbabilityMeasure OverlapArray))) ≤
        parisiVariationalInf (βTrunc K β) h - (5 / 8) * η := by
    let t := s + s₀
    have ht := hs₀ t (Nat.le_add_left s₀ s)
    exact pspinEmpLaw_cavityPolyMap_le K β hL hPz hPy ht.1 (hF_le t) hN₁ (le_max_left _ _) ht.2
      herr_lt (hp_pos s)
  have hΛ_lim_le :
      (∫ μ, F_cav μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))) ≤
        parisiVariationalInf (βTrunc K β) h - (5 / 8) * η := by
    have hF_lim :
        Tendsto
          (fun k ↦ ∫ μ, F_cav_b μ ∂(Λs (φ k) : Measure (ProbabilityMeasure OverlapArray)))
          atTop
          (𝓝 (∫ μ, F_cav_b μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_lim) F_cav_b
    exact le_of_tendsto hF_lim (.of_forall fun k ↦ hΛs_bound (φ k))
  have hae_exch : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ :=
    ae_isWeaklyExchangeable_of_tendsto hΛ_lim fun k ↦
      ae_isWeaklyExchangeable_pspinEmpLaw K β h (hp_pos (φ k))
  have hae_psd : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) psdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_psdOverlapCone fun k ↦
      pspinEmpLaw_set_eq_one K β h (hp_pos (φ k))
        (isClosed_prob_eq_one_of_isClosed isClosed_psdOverlapCone).measurableSet
        fun j u ↦ (isReplicaOverlapLaw_iff.mp
          (isReplicaOverlapLaw_pspinExtOverlapLawAt
            (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 K _ pspinUnitW pspinUnitW_nonneg
            sum_pspinUnitW _ u)).2
  have hmem_spec :
      ∀ s (p : ℕ × ℕ), p ∈ pairsAt s → N_start (s + s₀) ≤ p.1 ∧ p.2 ≤ p.1 := by
    intro s p hp_mem
    obtain ⟨hx, hm⟩ := mem_pspinCavPairs_iff.mp hp_mem
    have ht := hs₀ (s + s₀) (Nat.le_add_left s₀ s)
    have hpos : ∀ q ≥ N_start (s + s₀), 1 ≤ cavStepSize q := fun q hq ↦
      (hN₁ q (le_trans (le_max_left _ _) hq)).2.1
    exact ⟨((pspinCavBlocks_spec (by omega) hpos).2.2.2.1 _ hx).1, hm.le.trans (cavStepSize_le _)⟩
  have hae_unit : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_unitPsdOverlapCone fun k ↦
      pspinEmpLaw_set_eq_one K β h (hp_pos (φ k))
        (isClosed_prob_eq_one_of_isClosed isClosed_unitPsdOverlapCone).measurableSet
        fun j u ↦ pspinExtOverlapLawAt_unitPsdOverlapCone_eq_one
          (hN₁ _ (le_trans (le_max_left _ _)
            (hmem_spec (φ k) _ (List.getElem_mem j.2)).1)).1
          (pairsAt (φ k))[j].2 K _ pspinUnitW pspinUnitW_nonneg sum_pspinUnitW _ u
  have hN_start_shift : Tendsto (fun s ↦ N_start (s + s₀)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hN_start_atTop B
      exact ⟨t₀, fun s hs ↦ ht₀ _ (le_trans hs (Nat.le_add_right s s₀))⟩
  have hae_gg : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      SatisfiesGhirlandaGuerra μ :=
    ae_satisfiesGhirlandaGuerra_of_tendsto hΛ_lim fun n hn Ψ f ↦
      tendsto_pspinEmpLaw_ghirlandaGuerra K β h hp_pos hφ_mono hN_start_shift hmem_spec hn Ψ f
  have hae_lower : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      parisiVariationalInf (βTrunc K β) h - err ≤ F_cav μ := by
    filter_upwards [hae_exch, hae_psd, hae_unit, hae_gg] with μ hexch hpsd hunit hgg
    have hlow := parisiVariationalInf_le_integral_pspinCavityPolyMap_add hβ K h hL hPz hPy
      (isReplicaOverlapLaw_iff.mpr ⟨hexch, hpsd⟩) hunit hgg
    change parisiVariationalInf (βTrunc K β) h ≤ F_cav μ + err at hlow
    linarith
  have hbot_le : parisiVariationalInf (βTrunc K β) h - err ≤
      ∫ μ, F_cav μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)) := by
    change _ ≤ ∫ μ, F_cav_b μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))
    have hmono := integral_mono_ae (integrable_const _) (F_cav_b.integrable _) hae_lower
    simpa [integral_const, probReal_univ] using hmono
  linarith

end PSpinLowerProof

end ProbabilityTheory
