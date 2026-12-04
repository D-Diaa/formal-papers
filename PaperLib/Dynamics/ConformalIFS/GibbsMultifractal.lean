module

public import PaperLib.Dynamics.ConformalIFS.GibbsMultifractalEndpoints

import Mathlib.Probability.ProductMeasure

/-!
# Full Lower Pointwise-Dimension Multifractal Formalism for Gibbs Measures on 1D CIFSs

This module completes the Jaerisch–Sumi (2017, *Adv. Math.*) multifractal formalism for the
lower pointwise dimension level sets `lowerPointwiseDimLevelSet ν α` of pushforward measures
`ν = μ.map (fun ω ↦ h.codingMap ω.1)` from zero-pressure Hölder Gibbs probability measures `μ` on
full shifts over finite alphabets (`Nontrivial ι`) to 1D conformal IFS limit sets satisfying the
open set condition on `Icc a b`.

## Main results

1. **Complete Jaerisch–Sumi equality (`Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq`,
   `Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq_of_mem_Icc`)**: combining the sharp
   upper bound, interior lower bound, degenerate-spectrum equality, non-degenerate endpoint lower
   bounds, and empty-spectrum outside `[α₋, α₊]`, for every `α : ℝ`,
   `dimH (lowerPointwiseDimLevelSet ν α) = if α ∈ Icc α₋ α₊ then ENNReal.ofReal (β*(α)) else 0`.
2. **Non-vacuity benchmark (`Dynamics.exists_nondegenerate_gibbs_cifs_multifractal_witness`)**:
   instantiates all hypotheses simultaneously on the middle-third Cantor IFS
   `isConformalIFS_cantor` with an asymmetric `(1/3, 2/3)` Bernoulli zero-pressure Hölder Gibbs
   measure (`birkhoffRatioLower < birkhoffRatioUpper`).

## Main declarations

- `Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq_of_mem_Icc`
- `Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq`
- `Dynamics.exists_nondegenerate_gibbs_cifs_multifractal_witness`
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Dynamics

/-! ### 1. Complete Jaerisch–Sumi Theorem -/

section MainTheorem

/-- **Jaerisch–Sumi multifractal formalism on `[α₋, α₊]`**: for `α ∈ Icc α₋ α₊`,
`dimH (lowerPointwiseDimLevelSet ν α) = ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α)`. -/
theorem dimH_lowerPointwiseDimLevelSet_map_codingMap_eq_of_mem_Icc {ι : Type*} [Fintype ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    dimH (lowerPointwiseDimLevelSet
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) =
      ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hinf_eq := invRatioInf_fullRel_eq_birkhoffRatioLower hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hsup_eq := invRatioSup_fullRel_eq_birkhoffRatioUpper hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hle : birkhoffRatioLower φ ψ ≤ birkhoffRatioUpper φ ψ := by
    rw [← hinf_eq, ← hsup_eq]
    have hnb := invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρm0 hρm1 hφm hψm
      (fun y ↦ (hφ_neg y).2)
    obtain ⟨r, hr⟩ := hnb.1
    exact (csInf_le hnb.2.1 hr).trans (le_csSup hnb.2.2 hr)
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hα_eq : α = birkhoffRatioLower φ ψ := le_antisymm (hα.2.trans heq.symm.le) hα.1
    rw [hα_eq]
    exact (dimH_lowerPointwiseDimLevelSet_map_codingMap_of_birkhoffRatioLower_eq h hμ hψ hρ heq).2.2
  · refine le_antisymm (dimH_lowerPointwiseDimLevelSet_map_codingMap_le h hμ hψ hρ hα) ?_
    rcases eq_or_lt_of_le hα.1 with hlo | hlo
    · exact le_dimH_lowerPointwiseDimLevelSet_map_codingMap_endpoints h hμ hψ hρ hlt
        (Or.inl hlo.symm)
    · rcases eq_or_lt_of_le hα.2 with hhi | hhi
      · exact le_dimH_lowerPointwiseDimLevelSet_map_codingMap_endpoints h hμ hψ hρ hlt
          (Or.inr hhi)
      · exact le_dimH_lowerPointwiseDimLevelSet_map_codingMap_of_mem_Ioo h hμ hψ hρ ⟨hlo, hhi⟩

/-- **Jaerisch–Sumi multifractal formalism for Gibbs pushforwards of 1D conformal IFSs**
(Jaerisch–Sumi, *Adv. Math.* 2017): for every `α : ℝ`,
`dimH (lowerPointwiseDimLevelSet ν α) = if α ∈ Icc α₋ α₊ then ENNReal.ofReal (β*(α)) else 0`. -/
theorem dimH_lowerPointwiseDimLevelSet_map_codingMap_eq {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    dimH (lowerPointwiseDimLevelSet
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) =
      if α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
        (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)
      then ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) else 0 := by
  split_ifs with hα
  · exact dimH_lowerPointwiseDimLevelSet_map_codingMap_eq_of_mem_Icc h hμ hψ hρ hα
  · rw [lowerPointwiseDimLevelSet_map_codingMap_eq_empty_of_notMem_Icc h hμ hψ hρ hα, dimH_empty]

end MainTheorem

/-! ### 2. Non-Degenerate Multifractal Benchmark Witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness: the middle-thirds Cantor IFS `isConformalIFS_cantor`
together with the asymmetric `(1/3, 2/3)` Bernoulli measure satisfies every hypothesis of
`dimH_lowerPointwiseDimLevelSet_map_codingMap_eq` with a strictly non-degenerate spectrum
`birkhoffRatioLower < birkhoffRatioUpper` (`log(2/3)/log(1/3) < 1`). -/
theorem exists_nondegenerate_gibbs_cifs_multifractal_witness :
    ∃ (ψ : OneSidedMarkovSpace (FullRel Bool) → ℝ)
      (μ : Measure (OneSidedMarkovSpace (FullRel Bool))),
      IsOneSidedGibbsMeasure (FullRel Bool) ψ 0 μ ∧
      IsOneSidedHolder (1 / 2 : ℝ) ψ ∧
      birkhoffRatioLower (oneDimGeometricPotential isConformalIFS_cantor) ψ <
        birkhoffRatioUpper (oneDimGeometricPotential isConformalIFS_cantor) ψ ∧
      ∀ α : ℝ, dimH (lowerPointwiseDimLevelSet
        (μ.map (fun ω : OneSidedMarkovSpace (FullRel Bool) ↦
          isConformalIFS_cantor.codingMap ω.1)) α) =
        if α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential isConformalIFS_cantor) ψ)
          (birkhoffRatioUpper (oneDimGeometricPotential isConformalIFS_cantor) ψ)
        then ENNReal.ofReal
          (sftBetaStar (FullRel Bool) (oneDimGeometricPotential isConformalIFS_cantor) ψ α)
        else 0 := by
  classical
  let ψ : OneSidedMarkovSpace (FullRel Bool) → ℝ :=
    fun ω ↦ if ω.1 0 then Real.log (1 / 3) else Real.log (2 / 3)
  let pBool : Measure Bool :=
    (ENNReal.ofReal (1 / 3)) • Measure.dirac true +
      (ENNReal.ofReal (2 / 3)) • Measure.dirac false
  have hpBool_prob : IsProbabilityMeasure pBool := by
    constructor
    simp only [pBool, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ_pi : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ pBool)
  let toMarkov : (ℕ → Bool) → OneSidedMarkovSpace (FullRel Bool) := fun ω ↦ ⟨ω, fun _ ↦ trivial⟩
  have htoMarkov_meas : Measurable toMarkov := Measurable.subtype_mk measurable_id
  let μ : Measure (OneSidedMarkovSpace (FullRel Bool)) := μ_pi.map toMarkov
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let shiftPi : (ℕ → Bool) → (ℕ → Bool) := fun ω n ↦ ω (n + 1)
  have hshiftPi_meas : Measurable shiftPi :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  have hshiftPi_mp : MeasurePreserving shiftPi μ_pi μ_pi := by
    refine ⟨hshiftPi_meas, ?_⟩
    refine Measure.eq_infinitePi (fun _ ↦ pBool) fun s t ht ↦ ?_
    rw [Measure.map_apply hshiftPi_meas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    have hpre : shiftPi ⁻¹' Set.pi (s : Set ℕ) t =
        Set.pi ((s.image (· + 1) : Finset ℕ) : Set ℕ) (fun k ↦ t (k - 1)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Nat.add_sub_cancel, shiftPi]
    rw [hpre, Measure.infinitePi_pi _ (fun k _ ↦ ht (k - 1)),
      Finset.prod_image (fun a _ b _ hab ↦ by omega)]
    rfl
  have hμ_mp : MeasurePreserving (oneSidedMarkovShift (FullRel Bool)) μ μ := by
    refine ⟨measurable_oneSidedMarkovShift (FullRel Bool), ?_⟩
    have hcomm : oneSidedMarkovShift (FullRel Bool) ∘ toMarkov = toMarkov ∘ shiftPi := by
      ext ω n; rfl
    dsimp only [μ]
    rw [Measure.map_map (measurable_oneSidedMarkovShift (FullRel Bool)) htoMarkov_meas, hcomm,
      ← Measure.map_map htoMarkov_meas hshiftPi_meas, hshiftPi_mp.map_eq]
  have hpBool_eval : ∀ b : Bool, pBool {b} = ENNReal.ofReal (if b then 1 / 3 else 2 / 3) := by
    intro b; cases b <;> simp [pBool]
  have hμ_cyl : ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel Bool)),
      μ (oneSidedCylinder (FullRel Bool) (fun j : Fin n ↦ x.1 j.1)) =
        ENNReal.ofReal (Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n x)) := by
    intro n x
    rw [Measure.map_apply htoMarkov_meas (measurableSet_oneSidedCylinder _ _)]
    have hpre : toMarkov ⁻¹' oneSidedCylinder (FullRel Bool) (fun j : Fin n ↦ x.1 j.1) =
        Set.pi (Finset.range n : Set ℕ) (fun j ↦ {x.1 j}) := by
      ext ω; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, toMarkov, Set.mem_pi,
        Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
      exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _)]
    have hexp_eq : Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n x) =
        ∏ j ∈ Finset.range n, (if x.1 j then (1 / 3 : ℝ) else 2 / 3) := by
      rw [birkhoffSum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [ψ, oneSidedMarkovShift_iterate_val_apply]
      cases hxj : x.1 j
      · simp [hxj, Real.exp_log]
      · simp [hxj, Real.exp_neg, Real.exp_log]
    rw [hexp_eq, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by cases x.1 j <;> norm_num)]
    refine Finset.prod_congr rfl fun j _ ↦ hpBool_eval (x.1 j)
  have hμ_gibbs : IsOneSidedGibbsMeasure (FullRel Bool) ψ 0 μ := by
    refine ⟨hμ_prob, hμ_mp, 1, one_pos, 1, one_pos, fun n _ x ↦ ?_⟩
    rw [neg_zero, zero_mul, zero_add, Measure.real_def, hμ_cyl n x,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, div_self (Real.exp_pos _).ne']
    exact ⟨le_rfl, le_rfl⟩
  have hψ_hol : IsOneSidedHolder (1 / 2 : ℝ) ψ := by
    let M₀ : ℝ := max |Real.log (1 / 3)| |Real.log (2 / 3)|
    have hM₀_nn : 0 ≤ M₀ := le_max_of_le_left (abs_nonneg _)
    have hbd_x : ∀ ω : OneSidedMarkovSpace (FullRel Bool), |ψ ω| ≤ M₀ := fun ω ↦ by
      dsimp [ψ]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    refine ⟨by norm_num, ⟨M₀, by rintro _ ⟨x, rfl⟩; exact hbd_x x⟩, ⟨2 * M₀, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    cases n with
    | zero =>
      rw [pow_zero, div_one, oneSidedVar_def]
      refine csSup_le ⟨0, ⟨constOneSidedFull false, constOneSidedFull false,
        fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, by simp⟩⟩ ?_
      rintro r ⟨x, y, _, rfl⟩
      exact (abs_sub _ _).trans (by linarith [hbd_x x, hbd_x y])
    | succ n =>
      have h0 : oneSidedVar (n + 1) ψ = 0 := by
        rw [oneSidedVar_def]
        refine le_antisymm (csSup_le ⟨0, ⟨constOneSidedFull false, constOneSidedFull false,
          fun _ _ ↦ rfl, by simp⟩⟩ ?_) ?_
        · rintro r ⟨x, y, hagr, rfl⟩
          have h0' := hagr 0 (Nat.zero_lt_succ n)
          simp [ψ, h0']
        · exact le_csSup (by
            refine ⟨2 * M₀, ?_⟩
            rintro r ⟨x, y, _, rfl⟩
            exact (abs_sub _ _).trans (by linarith [hbd_x x, hbd_x y]))
            ⟨constOneSidedFull false, constOneSidedFull false, fun _ _ ↦ rfl, by simp⟩
      rw [h0, zero_div]
      linarith
  let φ := oneDimGeometricPotential isConformalIFS_cantor
  have hφ_eq : ∀ ω : OneSidedMarkovSpace (FullRel Bool), φ ω = Real.log (1 / 3) := fun ω ↦ by
    let x₀ := isConformalIFS_cantor.codingMap ((oneSidedMarkovShift (FullRel Bool)) ω).1
    have hd : HasDerivAt (fun x : ℝ ↦ if ω.1 0 then x / 3 + 2 / 3 else x / 3) (1 / 3) x₀ := by
      cases hb : ω.1 0
      · simpa [hb] using (hasDerivAt_id x₀).div_const (3 : ℝ)
      · simpa [hb] using ((hasDerivAt_id x₀).div_const (3 : ℝ)).add_const (2 / 3 : ℝ)
    dsimp only [φ]
    rw [oneDimGeometricPotential_apply, hd.deriv]
    norm_num
  have hlog13_neg : Real.log (1 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hω_false : ∀ n : ℕ, 1 ≤ n →
      birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n (constOneSidedFull false) /
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n (constOneSidedFull false) =
        Real.log (2 / 3) / Real.log (1 / 3) := fun n hn ↦ by
    have h1 : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n (constOneSidedFull false) =
        (n : ℝ) * Real.log (2 / 3) := by
      rw [birkhoffSum]
      simp [ψ, constOneSidedFull_val_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n (constOneSidedFull false) =
        (n : ℝ) * Real.log (1 / 3) := by
      rw [birkhoffSum]; simp [hφ_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h1, h2, mul_div_mul_left _ _ hn_pos]
  have hω_true : ∀ n : ℕ, 1 ≤ n →
      birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n (constOneSidedFull true) /
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n (constOneSidedFull true) = 1 :=
    fun n hn ↦ by
      have h1 : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n (constOneSidedFull true) =
          (n : ℝ) * Real.log (1 / 3) := by
        rw [birkhoffSum]
        simp [ψ, constOneSidedFull_val_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n (constOneSidedFull true) =
          (n : ℝ) * Real.log (1 / 3) := by
        rw [birkhoffSum]; simp [hφ_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1, h2, div_self (mul_ne_zero hn_pos hlog13_neg.ne)]
  have hbdd : ∃ lo hi : ℝ, ∀ y : OneSidedMarkovSpace (FullRel Bool),
      lo ≤ Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y) atTop ∧
      Filter.limsup (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y) atTop ≤ hi := by
    refine ⟨0, 2, fun y ↦ ?_⟩
    have hnonneg : ∀ n ≥ 1, 0 ≤ birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y := fun n hn ↦ by
      have hψ_np : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y ≤ 0 := by
        rw [birkhoffSum]; refine Finset.sum_nonpos fun k _ ↦ ?_
        dsimp [ψ]; split_ifs
        · exact (Real.log_neg (by norm_num) (by norm_num)).le
        · exact (Real.log_neg (by norm_num) (by norm_num)).le
      have hφ_neg : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y < 0 := by
        rw [birkhoffSum, Finset.sum_congr rfl fun k _ ↦ hφ_eq _]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hlog13_neg
      exact div_nonneg_of_nonpos hψ_np hφ_neg.le
    have hle2 : ∀ n ≥ 1, birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y ≤ 2 := fun n hn ↦ by
      have hφ_eq_sum : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y =
          (n : ℝ) * Real.log (1 / 3) := by
        rw [birkhoffSum]; simp [hφ_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn_neg : (n : ℝ) * Real.log (1 / 3) < 0 :=
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hlog13_neg
      have hψ_ge : (n : ℝ) * Real.log (1 / 3) ≤
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y := by
        rw [birkhoffSum]
        have hsum_le : ∑ _ ∈ Finset.range n, Real.log (1 / 3) ≤
            ∑ k ∈ Finset.range n, ψ ((oneSidedMarkovShift (FullRel Bool))^[k] y) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp [ψ]; split_ifs
          · exact le_rfl
          · exact Real.log_le_log (by norm_num) (by norm_num)
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_le
      have hdiv_le1 : birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y ≤ 1 := by
        rw [hφ_eq_sum, div_le_iff_of_neg hn_neg, one_mul]
        exact hψ_ge
      linarith
    exact ⟨le_liminf_of_le
        (isCoboundedUnder_ge_of_eventually_le atTop (eventually_atTop.mpr ⟨1, hle2⟩))
        (eventually_atTop.mpr ⟨1, hnonneg⟩),
      limsup_le_of_le
        (isCoboundedUnder_le_of_eventually_le atTop (eventually_atTop.mpr ⟨1, hnonneg⟩))
        (eventually_atTop.mpr ⟨1, hle2⟩)⟩
  obtain ⟨lo_bd, hi_bd, hbdd_y⟩ := hbdd
  have hlo_le : birkhoffRatioLower φ ψ ≤ Real.log (2 / 3) / Real.log (1 / 3) := by
    rw [birkhoffRatioLower_def]
    have hlim_false : Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n (constOneSidedFull false) /
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n (constOneSidedFull false))
        atTop = Real.log (2 / 3) / Real.log (1 / 3) :=
      Tendsto.liminf_eq (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
        (hω_false n hn).symm⟩))
    have hBddBelow : BddBelow (Set.range fun y : OneSidedMarkovSpace (FullRel Bool) ↦
        Filter.liminf (fun n : ℕ ↦
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
            birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y) atTop) :=
      ⟨lo_bd, by rintro _ ⟨y, rfl⟩; exact (hbdd_y y).1⟩
    exact hlim_false ▸ csInf_le hBddBelow ⟨constOneSidedFull false, rfl⟩
  have hhi_ge : (1 : ℝ) ≤ birkhoffRatioUpper φ ψ := by
    rw [birkhoffRatioUpper_def]
    have hlim_true : Filter.limsup (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n (constOneSidedFull true) /
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n (constOneSidedFull true))
        atTop = 1 :=
      Tendsto.limsup_eq (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
        (hω_true n hn).symm⟩))
    have hBddAbove : BddAbove (Set.range fun y : OneSidedMarkovSpace (FullRel Bool) ↦
        Filter.limsup (fun n : ℕ ↦
          birkhoffSum (oneSidedMarkovShift (FullRel Bool)) ψ n y /
            birkhoffSum (oneSidedMarkovShift (FullRel Bool)) φ n y) atTop) :=
      ⟨hi_bd, by rintro _ ⟨y, rfl⟩; exact (hbdd_y y).2⟩
    exact hlim_true ▸ le_csSup hBddAbove ⟨constOneSidedFull true, rfl⟩
  have hlt_log : Real.log (2 / 3) / Real.log (1 / 3) < 1 := by
    rw [div_lt_one_of_neg hlog13_neg]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨ψ, μ, hμ_gibbs, hψ_hol, (hlo_le.trans_lt hlt_log).trans_le hhi_ge, fun α ↦ ?_⟩
  exact dimH_lowerPointwiseDimLevelSet_map_codingMap_eq isConformalIFS_cantor
    hμ_gibbs hψ_hol ⟨by norm_num, by norm_num⟩ α

end NonVacuity

end Dynamics
