module

public import PaperLib.Analysis.CompressibleEuler.RiemannWave

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Compressible Euler Riemann Solver and Self-Similar Wave Fan

Theory of the classical 1D Riemann problem for the non-isentropic ideal-gas compressible
Euler equations ($\gamma > 1$) on `eulerAdmissibleSet 1`:

1. **Combined 1-wave and 3-wave curves on $(0, \infty)$**: `eulerWaveOneVelocity`,
   `eulerWaveThreeVelocity`, `eulerWaveOneState`, and `eulerWaveThreeState` join the isentropic
   rarefaction branch ($p \le p_0$) to the Lax shock Hugoniot branch ($p > p_0$), with continuity,
   strict monotonicity, and exact limits at $0^+$ (`riemannInvariantOne`, `riemannInvariantThree`)
   and $+\infty$ ($\mp\infty$).
2. **Star-region pressure existence and uniqueness**: `existsUnique_eulerStarPressure1D` under the
   non-vacuum condition $u_R - u_L < 2 a_L / (\gamma - 1) + 2 a_R / (\gamma - 1)$, plus
   single-wave velocity solvability (`existsUnique_eulerWaveOneVelocity_eq`,
   `existsUnique_eulerWaveThreeVelocity_eq`).
3. **Wave predicates, localization, and classical Riemann fan**: `IsEulerOneWave1D`,
   `IsEulerThreeWave1D`, wave-curve equivalences, speed-location predicates
   `IsEulerOneWaveLocatedIn` / `IsEulerThreeWaveLocatedIn`, `ClassicalEulerRiemannFan1D` with
   canonical evaluation `eval`, uniqueness (`starStates_unique`, `eval_eq`), region lemmas, and
   exact solvability (`classicalEulerRiemannFan1D_nonempty_iff`).
4. **Sod shock tube and vacuum-violation witnesses**: complete wave-structure witness for the
   $\gamma = 7 / 5$ Sod shock tube and a vacuum-violation nonexistence witness.

## Main declarations

- `CompressibleEuler.eulerWaveOneVelocity`, `CompressibleEuler.eulerWaveThreeVelocity`,
  `CompressibleEuler.eulerWaveOneState`, `CompressibleEuler.eulerWaveThreeState`,
  `CompressibleEuler.continuousOn_eulerWaveOneVelocity`,
  `CompressibleEuler.continuousOn_eulerWaveThreeVelocity`,
  `CompressibleEuler.strictAntiOn_eulerWaveOneVelocity`,
  `CompressibleEuler.strictMonoOn_eulerWaveThreeVelocity`,
  `CompressibleEuler.tendsto_eulerWaveOneVelocity_zero`,
  `CompressibleEuler.tendsto_eulerWaveOneVelocity_atTop`,
  `CompressibleEuler.tendsto_eulerWaveThreeVelocity_zero`,
  `CompressibleEuler.tendsto_eulerWaveThreeVelocity_atTop`
- `CompressibleEuler.existsUnique_eulerWaveOneVelocity_eq`,
  `CompressibleEuler.existsUnique_eulerWaveThreeVelocity_eq`,
  `CompressibleEuler.existsUnique_eulerStarPressure1D`
- `CompressibleEuler.IsEulerOneWave1D`, `CompressibleEuler.IsEulerThreeWave1D`,
  `CompressibleEuler.isEulerOneWave1D_iff_eulerWaveOneState`,
  `CompressibleEuler.isEulerThreeWave1D_iff_eulerWaveThreeState`,
  `CompressibleEuler.IsEulerOneWaveLocatedIn`, `CompressibleEuler.IsEulerThreeWaveLocatedIn`
- `CompressibleEuler.rarefactionOnePressure`, `CompressibleEuler.rarefactionThreePressure`,
  `CompressibleEuler.eulerRiemannWaveEval`, `CompressibleEuler.ClassicalEulerRiemannFan1D`,
  `CompressibleEuler.ClassicalEulerRiemannFan1D.eval`,
  `CompressibleEuler.ClassicalEulerRiemannFan1D.starStates_unique`,
  `CompressibleEuler.ClassicalEulerRiemannFan1D.eval_eq`,
  `CompressibleEuler.classicalEulerRiemannFan1D_nonempty_iff`
- `CompressibleEuler.sodLeftState`, `CompressibleEuler.sodRightState`,
  `CompressibleEuler.sodShockTube_witness`,
  `CompressibleEuler.not_nonempty_classicalEulerRiemannFan1D_vacuum_witness`
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace CompressibleEuler

/-! ### 1. Combined 1-Wave and 3-Wave Curves on `(0, ∞)` -/

section EulerWaveCurves

/-- Combined 1-wave velocity curve from $\mathbf{U}_L$: 1-rarefaction ($p \le p_L$) and 1-shock
Hugoniot ($p > p_L$). -/
def eulerWaveOneVelocity (γ : ℝ) (Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) : ℝ :=
  if p ≤ eulerPressureOfCons γ Uₗ then
    rarefactionOneVelocity γ Uₗ.1 (velocityOfCons Uₗ 0) (eulerPressureOfCons γ Uₗ) p
  else shockOneVelocity γ Uₗ.1 (velocityOfCons Uₗ 0) (eulerPressureOfCons γ Uₗ) p

/-- Combined 3-wave velocity curve from $\mathbf{U}_R$: 3-rarefaction ($p \le p_R$) and 3-shock
Hugoniot ($p > p_R$). -/
def eulerWaveThreeVelocity (γ : ℝ) (Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) : ℝ :=
  if p ≤ eulerPressureOfCons γ Uᵣ then
    rarefactionThreeVelocity γ Uᵣ.1 (velocityOfCons Uᵣ 0) (eulerPressureOfCons γ Uᵣ) p
  else shockThreeVelocity γ Uᵣ.1 (velocityOfCons Uᵣ 0) (eulerPressureOfCons γ Uᵣ) p

/-- Combined 1-wave conservative state along the 1-wave curve from $\mathbf{U}_L$ at $p$. -/
def eulerWaveOneState (γ : ℝ) (Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if p ≤ eulerPressureOfCons γ Uₗ then rarefactionOneState γ Uₗ p else shockOneState γ Uₗ p

/-- Combined 3-wave conservative state along the 3-wave curve from $\mathbf{U}_R$ at $p$. -/
def eulerWaveThreeState (γ : ℝ) (Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if p ≤ eulerPressureOfCons γ Uᵣ then rarefactionThreeState γ Uᵣ p else shockThreeState γ Uᵣ p

section
variable (γ p : ℝ) (U₀ Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
theorem eulerWaveOneVelocity_def : eulerWaveOneVelocity γ Uₗ p = if p ≤ eulerPressureOfCons γ Uₗ
    then rarefactionOneVelocity γ Uₗ.1 (velocityOfCons Uₗ 0) (eulerPressureOfCons γ Uₗ) p
    else shockOneVelocity γ Uₗ.1 (velocityOfCons Uₗ 0) (eulerPressureOfCons γ Uₗ) p := rfl

theorem eulerWaveThreeVelocity_def : eulerWaveThreeVelocity γ Uᵣ p =
    if p ≤ eulerPressureOfCons γ Uᵣ
    then rarefactionThreeVelocity γ Uᵣ.1 (velocityOfCons Uᵣ 0) (eulerPressureOfCons γ Uᵣ) p
    else shockThreeVelocity γ Uᵣ.1 (velocityOfCons Uᵣ 0) (eulerPressureOfCons γ Uᵣ) p := rfl

theorem eulerWaveOneState_def : eulerWaveOneState γ Uₗ p =
    if p ≤ eulerPressureOfCons γ Uₗ then rarefactionOneState γ Uₗ p else shockOneState γ Uₗ p :=
  rfl

theorem eulerWaveThreeState_def : eulerWaveThreeState γ Uᵣ p =
    if p ≤ eulerPressureOfCons γ Uᵣ then rarefactionThreeState γ Uᵣ p else shockThreeState γ Uᵣ p :=
  rfl

@[simp, grind =] theorem eulerWaveOneVelocity_self :
    eulerWaveOneVelocity γ U₀ (eulerPressureOfCons γ U₀) = velocityOfCons U₀ 0 := by
  rw [eulerWaveOneVelocity_def, ite_eq_left le_rfl, rarefactionOneVelocity_def]
  by_cases hp₀ : eulerPressureOfCons γ U₀ = 0 <;> simp [hp₀]

@[simp, grind =] theorem eulerWaveThreeVelocity_self :
    eulerWaveThreeVelocity γ U₀ (eulerPressureOfCons γ U₀) = velocityOfCons U₀ 0 := by
  rw [eulerWaveThreeVelocity_def, ite_eq_left le_rfl, rarefactionThreeVelocity_def]
  by_cases hp₀ : eulerPressureOfCons γ U₀ = 0 <;> simp [hp₀]

/-- Reflection identity $u_3(p) = 2 u_0 - u_1(p)$ between 3-wave and 1-wave velocities. -/
theorem eulerWaveThreeVelocity_eq_two_mul_sub :
    eulerWaveThreeVelocity γ U₀ p = 2 * velocityOfCons U₀ 0 - eulerWaveOneVelocity γ U₀ p := by
  rw [eulerWaveThreeVelocity_def, eulerWaveOneVelocity_def]; split_ifs
  · rw [rarefactionThreeVelocity_def, rarefactionOneVelocity_def]; ring
  · rw [shockThreeVelocity_def, shockOneVelocity_def]; ring
end

section
variable {γ p : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
theorem eulerWaveOneVelocity_of_le (hp : p ≤ eulerPressureOfCons γ Uₗ) :
    eulerWaveOneVelocity γ Uₗ p = rarefactionOneVelocity γ Uₗ.1 (velocityOfCons Uₗ 0)
      (eulerPressureOfCons γ Uₗ) p := by simp [eulerWaveOneVelocity_def, hp]

theorem eulerWaveOneVelocity_of_gt (hp : eulerPressureOfCons γ Uₗ < p) :
    eulerWaveOneVelocity γ Uₗ p = shockOneVelocity γ Uₗ.1 (velocityOfCons Uₗ 0)
      (eulerPressureOfCons γ Uₗ) p := by simp [eulerWaveOneVelocity_def, not_le.mpr hp]

theorem eulerWaveThreeVelocity_of_le (hp : p ≤ eulerPressureOfCons γ Uᵣ) :
    eulerWaveThreeVelocity γ Uᵣ p = rarefactionThreeVelocity γ Uᵣ.1 (velocityOfCons Uᵣ 0)
      (eulerPressureOfCons γ Uᵣ) p := by simp [eulerWaveThreeVelocity_def, hp]

theorem eulerWaveThreeVelocity_of_gt (hp : eulerPressureOfCons γ Uᵣ < p) :
    eulerWaveThreeVelocity γ Uᵣ p = shockThreeVelocity γ Uᵣ.1 (velocityOfCons Uᵣ 0)
      (eulerPressureOfCons γ Uᵣ) p := by simp [eulerWaveThreeVelocity_def, not_le.mpr hp]

theorem eulerWaveOneState_of_le (hp : p ≤ eulerPressureOfCons γ Uₗ) :
    eulerWaveOneState γ Uₗ p = rarefactionOneState γ Uₗ p := by simp [eulerWaveOneState_def, hp]

theorem eulerWaveOneState_of_gt (hp : eulerPressureOfCons γ Uₗ < p) :
    eulerWaveOneState γ Uₗ p = shockOneState γ Uₗ p := by
  simp [eulerWaveOneState_def, not_le.mpr hp]

theorem eulerWaveThreeState_of_le (hp : p ≤ eulerPressureOfCons γ Uᵣ) :
    eulerWaveThreeState γ Uᵣ p = rarefactionThreeState γ Uᵣ p := by
  simp [eulerWaveThreeState_def, hp]

theorem eulerWaveThreeState_of_gt (hp : eulerPressureOfCons γ Uᵣ < p) :
    eulerWaveThreeState γ Uᵣ p = shockThreeState γ Uᵣ p := by
  simp [eulerWaveThreeState_def, not_le.mpr hp]
end

private lemma rarefaction_fst_ne_zero {γ p : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    rarefactionDensity γ U₀.1 (eulerPressureOfCons γ U₀) p ≠ 0 := by
  rw [rarefactionDensity_def]
  exact (mul_pos hU₀.1 (Real.rpow_pos_of_pos
    (div_pos hp (eulerPressureOfCons_pos hγ hU₀)) (1 / γ))).ne'

private lemma shock_fst_ne_zero {γ p : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    U₀.1 * shockDensityRatio γ (eulerPressureOfCons γ U₀) p ≠ 0 :=
  (mul_pos hU₀.1 (shockDensityRatio_pos hγ (eulerPressureOfCons_pos hγ hU₀) hp)).ne'

/-- At the base pressure, `eulerWaveOneState γ U₀ (eulerPressureOfCons γ U₀) = U₀`. -/
theorem eulerWaveOneState_self {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : γ ≠ 1) (hρ : U₀.1 ≠ 0) (hp₀ : eulerPressureOfCons γ U₀ ≠ 0) :
    eulerWaveOneState γ U₀ (eulerPressureOfCons γ U₀) = U₀ := by
  rw [eulerWaveOneState_of_le le_rfl, rarefactionOneState_def, rarefactionDensity_self hp₀,
    rarefactionOneVelocity_self hp₀]
  simpa only [consToPrim1D_fst, consToPrim1D_snd_fst, consToPrim1D_snd_snd] using
    primToCons1D_consToPrim1D (γ := γ) hγ hρ

/-- At the base pressure, `eulerWaveThreeState γ U₀ (eulerPressureOfCons γ U₀) = U₀`. -/
theorem eulerWaveThreeState_self {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : γ ≠ 1) (hρ : U₀.1 ≠ 0) (hp₀ : eulerPressureOfCons γ U₀ ≠ 0) :
    eulerWaveThreeState γ U₀ (eulerPressureOfCons γ U₀) = U₀ := by
  rw [eulerWaveThreeState_of_le le_rfl, rarefactionThreeState_def, rarefactionDensity_self hp₀,
    rarefactionThreeVelocity_self hp₀]
  simpa only [consToPrim1D_fst, consToPrim1D_snd_fst, consToPrim1D_snd_snd] using
    primToCons1D_consToPrim1D (γ := γ) hγ hρ

section
variable {γ p : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
/-- Physical admissibility of `eulerWaveOneState γ Uₗ p`. -/
theorem eulerWaveOneState_mem_eulerAdmissibleSet (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1)
    (hp : 0 < p) : eulerWaveOneState γ Uₗ p ∈ eulerAdmissibleSet 1 := by
  rw [eulerWaveOneState_def]; split_ifs
  exacts [rarefactionOneState_mem_eulerAdmissibleSet hγ hUₗ hp,
    shockOneState_mem_eulerAdmissibleSet hγ hUₗ hp]

/-- Physical admissibility of `eulerWaveThreeState γ Uᵣ p`. -/
theorem eulerWaveThreeState_mem_eulerAdmissibleSet (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1)
    (hp : 0 < p) : eulerWaveThreeState γ Uᵣ p ∈ eulerAdmissibleSet 1 := by
  rw [eulerWaveThreeState_def]; split_ifs
  exacts [rarefactionThreeState_mem_eulerAdmissibleSet hγ hUᵣ hp,
    shockThreeState_mem_eulerAdmissibleSet hγ hUᵣ hp]

/-- Velocity component of `eulerWaveOneState γ Uₗ p` equals `eulerWaveOneVelocity γ Uₗ p`. -/
theorem velocityOfCons_eulerWaveOneState (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1)
    (hp : 0 < p) : velocityOfCons (eulerWaveOneState γ Uₗ p) 0 = eulerWaveOneVelocity γ Uₗ p := by
  rw [eulerWaveOneState_def, eulerWaveOneVelocity_def]; split_ifs
  · rw [rarefactionOneState_def, velocityOfCons_primToCons1D (rarefaction_fst_ne_zero hγ hUₗ hp)]
  · rw [shockOneState_def, velocityOfCons_primToCons1D (shock_fst_ne_zero hγ hUₗ hp)]

/-- Pressure component of `eulerWaveOneState γ Uₗ p` equals $p$. -/
theorem eulerPressureOfCons_eulerWaveOneState (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1)
    (hp : 0 < p) : eulerPressureOfCons γ (eulerWaveOneState γ Uₗ p) = p := by
  rw [eulerWaveOneState_def]; split_ifs
  · rw [rarefactionOneState_def,
      eulerPressureOfCons_primToCons1D hγ.ne' (rarefaction_fst_ne_zero hγ hUₗ hp)]
  · rw [shockOneState_def,
      eulerPressureOfCons_primToCons1D hγ.ne' (shock_fst_ne_zero hγ hUₗ hp)]

/-- Velocity component of `eulerWaveThreeState γ Uᵣ p` equals `eulerWaveThreeVelocity γ Uᵣ p`. -/
theorem velocityOfCons_eulerWaveThreeState (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1)
    (hp : 0 < p) :
    velocityOfCons (eulerWaveThreeState γ Uᵣ p) 0 = eulerWaveThreeVelocity γ Uᵣ p := by
  rw [eulerWaveThreeState_def, eulerWaveThreeVelocity_def]; split_ifs
  · rw [rarefactionThreeState_def, velocityOfCons_primToCons1D (rarefaction_fst_ne_zero hγ hUᵣ hp)]
  · rw [shockThreeState_def, velocityOfCons_primToCons1D (shock_fst_ne_zero hγ hUᵣ hp)]

/-- Pressure component of `eulerWaveThreeState γ Uᵣ p` equals $p$. -/
theorem eulerPressureOfCons_eulerWaveThreeState (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1)
    (hp : 0 < p) : eulerPressureOfCons γ (eulerWaveThreeState γ Uᵣ p) = p := by
  rw [eulerWaveThreeState_def]; split_ifs
  · rw [rarefactionThreeState_def,
      eulerPressureOfCons_primToCons1D hγ.ne' (rarefaction_fst_ne_zero hγ hUᵣ hp)]
  · rw [shockThreeState_def,
      eulerPressureOfCons_primToCons1D hγ.ne' (shock_fst_ne_zero hγ hUᵣ hp)]
end

private lemma continuousOn_ite_le {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) (hfc : f c = g c) :
    ContinuousOn (fun x ↦ if x ≤ c then f x else g x) (Ioi 0) := by
  intro x hx; rcases lt_trichotomy x c with hlt | rfl | hgt
  · refine (hf x hx).congr_of_eventuallyEq ?_ (by simp [hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy; simp [hy.le]
  · have hle : ContinuousWithinAt (fun y ↦ if y ≤ x then f y else g y) (Iic x) x :=
      ((hf x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt.congr
        (fun y hy ↦ by simp [Set.mem_Iic.1 hy]) (by simp)
    have hge : ContinuousWithinAt (fun y ↦ if y ≤ x then f y else g y) (Ici x) x :=
      ((hg x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt.congr (fun y hy ↦ by
        by_cases h : y ≤ x
        · simp [le_antisymm h (Set.mem_Ici.1 hy), hfc]
        · simp [h]) (by simp [hfc])
    have hu := hle.union hge; rw [Iic_union_Ici] at hu; exact hu.mono (subset_univ _)
  · refine (hg x hx).congr_of_eventuallyEq ?_ (by simp [not_le.2 hgt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy; simp [not_le.2 hy]

/-- Continuity of the combined 1-wave velocity curve on $(0, \infty)$. -/
theorem continuousOn_eulerWaveOneVelocity {γ : ℝ} {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) :
    ContinuousOn (eulerWaveOneVelocity γ Uₗ) (Ioi 0) := by
  set p₀ := eulerPressureOfCons γ Uₗ; set ρ₀ := Uₗ.1; set u₀ := velocityOfCons Uₗ 0
  have hp₀ := eulerPressureOfCons_pos hγ hUₗ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hexp : 0 ≤ (γ - 1) / (2 * γ) := by positivity
  have hr : ContinuousOn (fun p ↦ rarefactionOneVelocity γ ρ₀ u₀ p₀ p) (Ioi 0) := by
    simp only [rarefactionOneVelocity_def]
    refine continuousOn_const.sub (continuousOn_const.mul (ContinuousOn.sub (fun p _ ↦ ?_)
      continuousOn_const))
    exact ((Real.continuousAt_rpow_const (p / p₀) ((γ - 1) / (2 * γ)) (Or.inr hexp)).comp
      (f := fun x ↦ x / p₀) (continuousAt_id.div_const p₀)).continuousWithinAt
  have hs : ContinuousOn (fun p ↦ shockOneVelocity γ ρ₀ u₀ p₀ p) (Ioi 0) := by
    simp only [shockOneVelocity_def]
    refine continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.mul (continuousOn_const.div
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const) fun p hp ↦ ?_)).sqrt)
    have hp_pos : 0 < p := Set.mem_Ioi.mp hp
    exact (by positivity : 0 < (γ + 1) * p + (γ - 1) * p₀).ne'
  exact (continuousOn_ite_le hr hs (by rw [rarefactionOneVelocity_self hp₀.ne',
    shockOneVelocity_self])).congr fun _ _ ↦ rfl

/-- Continuity of the combined 3-wave velocity curve on $(0, \infty)$. -/
theorem continuousOn_eulerWaveThreeVelocity {γ : ℝ} {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) :
    ContinuousOn (eulerWaveThreeVelocity γ Uᵣ) (Ioi 0) :=
  (continuousOn_const.sub (continuousOn_eulerWaveOneVelocity hγ hUᵣ)).congr
    fun p _ ↦ eulerWaveThreeVelocity_eq_two_mul_sub γ p Uᵣ

/-- Strict antitonicity of the combined 1-wave velocity curve on $(0, \infty)$. -/
theorem strictAntiOn_eulerWaveOneVelocity {γ : ℝ} {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) :
    StrictAntiOn (eulerWaveOneVelocity γ Uₗ) (Ioi 0) := by
  set p₀ := eulerPressureOfCons γ Uₗ; set ρ₀ := Uₗ.1
  have hρ₀ : 0 < ρ₀ := hUₗ.1; have hp₀ := eulerPressureOfCons_pos hγ hUₗ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hexp : 0 < (γ - 1) / (2 * γ) := by positivity
  have hcoeff : 0 < 2 * Real.sqrt (γ * p₀ / ρ₀) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))) hγ1
  intro p₁ hp₁ p₂ hp₂ h12
  have hp₁_pos : 0 < p₁ := Set.mem_Ioi.mp hp₁; have hp₂_pos : 0 < p₂ := Set.mem_Ioi.mp hp₂
  by_cases h2 : p₂ ≤ p₀
  · rw [eulerWaveOneVelocity_of_le (h12.le.trans h2), eulerWaveOneVelocity_of_le h2,
      rarefactionOneVelocity_def, rarefactionOneVelocity_def]
    nlinarith [Real.rpow_lt_rpow (div_pos hp₁_pos hp₀).le (div_lt_div_of_pos_right h12 hp₀) hexp]
  · push Not at h2; rw [eulerWaveOneVelocity_of_gt h2]
    by_cases h1 : p₁ ≤ p₀
    · rw [eulerWaveOneVelocity_of_le h1, shockOneVelocity_def, rarefactionOneVelocity_def]
      have hrt : 0 < (p₂ - p₀) * Real.sqrt (1 / ρ₀ * (2 / ((γ + 1) * p₂ + (γ - 1) * p₀))) :=
        mul_pos (sub_pos.mpr h2) (Real.sqrt_pos.mpr (by positivity))
      have hpow_le : (p₁ / p₀) ^ ((γ - 1) / (2 * γ)) ≤ 1 := by
        simpa using Real.rpow_le_one (div_pos hp₁_pos hp₀).le ((div_le_one hp₀).mpr h1) hexp.le
      nlinarith
    · push Not at h1; rw [eulerWaveOneVelocity_of_gt h1, shockOneVelocity_def, shockOneVelocity_def]
      set D₁ := (γ + 1) * p₁ + (γ - 1) * p₀; set D₂ := (γ + 1) * p₂ + (γ - 1) * p₀
      set s₁ := p₁ - p₀; set s₂ := p₂ - p₀
      have hD₁ : 0 < D₁ := by positivity
      have hD₂ : 0 < D₂ := by positivity
      have hs₁ : 0 < s₁ := sub_pos.mpr h1; have hs₂ : 0 < s₂ := sub_pos.mpr h2
      have hsq_lt : (s₁ * Real.sqrt (1 / ρ₀ * (2 / D₁))) ^ 2 <
          (s₂ * Real.sqrt (1 / ρ₀ * (2 / D₂))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          show s₁ ^ 2 * (1 / ρ₀ * (2 / D₁)) = 2 * s₁ ^ 2 / (ρ₀ * D₁) by ring_nf,
          show s₂ ^ 2 * (1 / ρ₀ * (2 / D₂)) = 2 * s₂ ^ 2 / (ρ₀ * D₂) by ring_nf,
          div_lt_div_iff₀ (mul_pos hρ₀ hD₁) (mul_pos hρ₀ hD₂)]
        have hs₁₂ : 0 < s₂ - s₁ := by dsimp [s₁, s₂]; linarith
        have hpos : 0 < (γ + 1) * s₁ * s₂ * (s₂ - s₁) + 2 * γ * p₀ * (s₂ - s₁) * (s₂ + s₁) := by
          positivity
        rw [show D₁ = (γ + 1) * s₁ + 2 * γ * p₀ by dsimp [D₁, s₁]; ring,
          show D₂ = (γ + 1) * s₂ + 2 * γ * p₀ by dsimp [D₂, s₂]; ring]; nlinarith
      have h_abs := sq_lt_sq.mp hsq_lt
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h_abs; linarith

/-- Strict monotonicity of the combined 3-wave velocity curve on $(0, \infty)$. -/
theorem strictMonoOn_eulerWaveThreeVelocity {γ : ℝ} {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) :
    StrictMonoOn (eulerWaveThreeVelocity γ Uᵣ) (Ioi 0) := fun p₁ hp₁ p₂ hp₂ h12 ↦ by
  rw [eulerWaveThreeVelocity_eq_two_mul_sub, eulerWaveThreeVelocity_eq_two_mul_sub]
  linarith [strictAntiOn_eulerWaveOneVelocity hγ hUᵣ hp₁ hp₂ h12]

/-- Vacuum limit ($p \to 0^+$) of the 1-wave velocity curve:
$\lim_{p \to 0^+} u_1(p) = w_1(\mathbf{U}_L)$. -/
theorem tendsto_eulerWaveOneVelocity_zero {γ : ℝ} {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) :
    Tendsto (eulerWaveOneVelocity γ Uₗ) (𝓝[>] 0) (𝓝 (riemannInvariantOne γ Uₗ)) := by
  set p₀ := eulerPressureOfCons γ Uₗ; have hp₀ := eulerPressureOfCons_pos hγ hUₗ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hexp : 0 < (γ - 1) / (2 * γ) := by positivity
  have hrpow : Tendsto (fun p ↦ (p / p₀) ^ ((γ - 1) / (2 * γ))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 / p₀ : ℝ) ^ ((γ - 1) / (2 * γ)) = 0 := by rw [zero_div, Real.zero_rpow hexp.ne']
    have hcont : ContinuousAt (fun p ↦ (p / p₀) ^ ((γ - 1) / (2 * γ))) 0 :=
      (Real.continuousAt_rpow_const (0 / p₀) ((γ - 1) / (2 * γ)) (Or.inr hexp.le)).comp
        (f := fun x ↦ x / p₀) (continuousAt_id.div_const p₀)
    simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun p ↦ velocityOfCons Uₗ 0 -
      (2 * Real.sqrt (γ * p₀ / Uₗ.1) / (γ - 1)) * ((p / p₀) ^ ((γ - 1) / (2 * γ)) - 1))
      (𝓝[>] 0) (𝓝 (velocityOfCons Uₗ 0 -
        (2 * Real.sqrt (γ * p₀ / Uₗ.1) / (γ - 1)) * ((0 : ℝ) - 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (hrpow.sub tendsto_const_nhds))
  rw [show velocityOfCons Uₗ 0 - (2 * Real.sqrt (γ * p₀ / Uₗ.1) / (γ - 1)) * ((0 : ℝ) - 1) =
      riemannInvariantOne γ Uₗ by rw [riemannInvariantOne_def, eulerSoundSpeed_def]; ring] at hsub
  refine hsub.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hp₀)] with p hp
  rw [eulerWaveOneVelocity_of_le hp.le, rarefactionOneVelocity_def]

/-- High-pressure limit ($p \to +\infty$) of the 1-wave velocity curve:
$\lim_{p \to +\infty} u_1(p) = -\infty$. -/
theorem tendsto_eulerWaveOneVelocity_atTop {γ : ℝ} {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) :
    Tendsto (eulerWaveOneVelocity γ Uₗ) atTop atBot := by
  set p₀ := eulerPressureOfCons γ Uₗ
  have hρ₀ : 0 < Uₗ.1 := hUₗ.1; have hp₀ := eulerPressureOfCons_pos hγ hUₗ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hterm : Tendsto
      (fun p ↦ (p - p₀) * Real.sqrt (1 / Uₗ.1 * (2 / ((γ + 1) * p + (γ - 1) * p₀))))
      atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M; set K := max M 0
    refine ⟨max (2 * p₀) (4 * Uₗ.1 * (γ + 1) * K ^ 2), fun p hp ↦ ?_⟩
    have hp2 : 2 * p₀ ≤ p := (le_max_left _ _).trans hp
    have hpK : 4 * Uₗ.1 * (γ + 1) * K ^ 2 ≤ p := (le_max_right _ _).trans hp
    have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp2
    have hD_le : (γ + 1) * p + (γ - 1) * p₀ ≤ 2 * (γ + 1) * p := by nlinarith
    have hD_pos : 0 < (γ + 1) * p + (γ - 1) * p₀ := by positivity
    have hinv : 1 / (Uₗ.1 * (γ + 1) * p) ≤ 1 / Uₗ.1 * (2 / ((γ + 1) * p + (γ - 1) * p₀)) := by
      rw [show 1 / (Uₗ.1 * (γ + 1) * p) = 2 / (Uₗ.1 * (2 * (γ + 1) * p)) by
          field_simp [hρ₀.ne', hγp.ne', hp_pos.ne'],
        show 1 / Uₗ.1 * (2 / ((γ + 1) * p + (γ - 1) * p₀)) =
          2 / (Uₗ.1 * ((γ + 1) * p + (γ - 1) * p₀)) by field_simp [hρ₀.ne', hD_pos.ne']]
      gcongr
    have hsq : K ^ 2 ≤ (p - p₀) ^ 2 * (1 / Uₗ.1 * (2 / ((γ + 1) * p + (γ - 1) * p₀))) := by
      have h1 : K ^ 2 ≤ (p / 2) ^ 2 * (1 / (Uₗ.1 * (γ + 1) * p)) := by
        rw [show (p / 2) ^ 2 * (1 / (Uₗ.1 * (γ + 1) * p)) = p / (4 * Uₗ.1 * (γ + 1)) by
          field_simp [hp_pos.ne', hρ₀.ne', hγp.ne']; ring, le_div_iff₀ (by positivity)]
        linarith
      exact h1.trans (mul_le_mul (sq_le_sq' (by linarith) (by linarith)) hinv (by positivity)
        (by positivity))
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (le_max_right M 0), Real.sqrt_mul (sq_nonneg (p - p₀)),
      Real.sqrt_sq (by linarith)] at hle
    exact (le_max_left M 0).trans hle
  refine (tendsto_atBot_add_const_left atTop (velocityOfCons Uₗ 0)
    (tendsto_neg_atTop_atBot.comp hterm)).congr' ?_
  filter_upwards [eventually_gt_atTop p₀] with p hp
  rw [eulerWaveOneVelocity_of_gt hp, shockOneVelocity_def]
  change velocityOfCons Uₗ 0 + -((p - p₀) * Real.sqrt (1 / Uₗ.1 *
    (2 / ((γ + 1) * p + (γ - 1) * p₀)))) = _; dsimp only [p₀]; ring

/-- Vacuum limit ($p \to 0^+$) of the 3-wave velocity curve:
$\lim_{p \to 0^+} u_3(p) = w_3(\mathbf{U}_R)$. -/
theorem tendsto_eulerWaveThreeVelocity_zero {γ : ℝ} {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) :
    Tendsto (eulerWaveThreeVelocity γ Uᵣ) (𝓝[>] 0) (𝓝 (riemannInvariantThree γ Uᵣ)) := by
  have hsub : Tendsto (fun p ↦ 2 * velocityOfCons Uᵣ 0 - eulerWaveOneVelocity γ Uᵣ p)
      (𝓝[>] 0) (𝓝 (2 * velocityOfCons Uᵣ 0 - riemannInvariantOne γ Uᵣ)) :=
    tendsto_const_nhds.sub (tendsto_eulerWaveOneVelocity_zero hγ hUᵣ)
  rw [show 2 * velocityOfCons Uᵣ 0 - riemannInvariantOne γ Uᵣ = riemannInvariantThree γ Uᵣ by
    rw [riemannInvariantOne_def, riemannInvariantThree_def]; ring] at hsub
  exact hsub.congr fun p ↦ (eulerWaveThreeVelocity_eq_two_mul_sub γ p Uᵣ).symm

/-- High-pressure limit ($p \to +\infty$) of the 3-wave velocity curve:
$\lim_{p \to +\infty} u_3(p) = +\infty$. -/
theorem tendsto_eulerWaveThreeVelocity_atTop {γ : ℝ} {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) :
    Tendsto (eulerWaveThreeVelocity γ Uᵣ) atTop atTop := by
  refine (tendsto_atTop_add_const_left atTop (2 * velocityOfCons Uᵣ 0)
    (tendsto_neg_atBot_atTop.comp (tendsto_eulerWaveOneVelocity_atTop hγ hUᵣ))).congr fun p ↦ ?_
  rw [eulerWaveThreeVelocity_eq_two_mul_sub]; dsimp only [Function.comp_def]; ring

/-- Strict upper bound along the 1-wave curve: $u_1(p) < w_1(\mathbf{U}_L)$ for all $p > 0$. -/
theorem eulerWaveOneVelocity_lt_riemannInvariantOne {γ p : ℝ}
    {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    eulerWaveOneVelocity γ Uₗ p < riemannInvariantOne γ Uₗ := by
  have hp2 : 0 < p / 2 := half_pos hp
  refine (strictAntiOn_eulerWaveOneVelocity hγ hUₗ hp2 hp (half_lt_self hp)).trans_le ?_
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_eulerWaveOneVelocity_zero hγ hUₗ) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hp2)] with q hq0 hq
  exact (strictAntiOn_eulerWaveOneVelocity hγ hUₗ hq0 hp2 hq).le

/-- Strict lower bound along the 3-wave curve: $w_3(\mathbf{U}_R) < u_3(p)$ for all $p > 0$. -/
theorem riemannInvariantThree_lt_eulerWaveThreeVelocity {γ p : ℝ}
    {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    riemannInvariantThree γ Uᵣ < eulerWaveThreeVelocity γ Uᵣ p := by
  have hlt := eulerWaveOneVelocity_lt_riemannInvariantOne hγ hUᵣ hp
  rw [eulerWaveThreeVelocity_eq_two_mul_sub, riemannInvariantThree_def]
  rw [riemannInvariantOne_def] at hlt; linarith

end EulerWaveCurves

/-! ### 2. Star-Region Pressure Existence and Uniqueness -/

section StarRegionExistence

private lemma existsUnique_eq_zero_of_strictAntiOn_nhds_zero {g : ℝ → ℝ} {L : ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_anti : StrictAntiOn g (Ioi 0))
    (hg_zero : Tendsto g (𝓝[>] 0) (𝓝 L)) (hL : 0 < L) (hg_top : Tendsto g atTop atBot) :
    ∃! p > 0, g p = 0 := by
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((hg_zero.eventually (Ioi_mem_nhds hL)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ := ((hg_top.eventually_lt_atBot 0).and (eventually_gt_atTop a)).exists
  obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc' hab.le
    (hg_cont.mono fun _ hx ↦ ha_pos.trans_le hx.1) ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨p, ⟨ha_pos.trans_le hp_mem.1, hp_eq⟩, fun _ hp' ↦
    hg_anti.injOn hp'.1 (ha_pos.trans_le hp_mem.1) (hp'.2.trans hp_eq.symm)⟩

/-- Equivalence between $w_3(\mathbf{U}_R) < w_1(\mathbf{U}_L)$ and the non-vacuum condition. -/
theorem riemannInvariantThree_lt_riemannInvariantOne_iff (γ : ℝ)
    (Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    riemannInvariantThree γ Uᵣ < riemannInvariantOne γ Uₗ ↔
      velocityOfCons Uᵣ 0 - velocityOfCons Uₗ 0 <
        2 * eulerSoundSpeed γ Uₗ / (γ - 1) + 2 * eulerSoundSpeed γ Uᵣ / (γ - 1) := by
  rw [riemannInvariantThree_def, riemannInvariantOne_def]; constructor <;> intro h <;> linarith

/-- Every velocity $u < w_1(\mathbf{U}_L)$ is attained at a unique $p > 0$ along the 1-wave
curve through $\mathbf{U}_L$. -/
theorem existsUnique_eulerWaveOneVelocity_eq {γ : ℝ} {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) {u : ℝ} (hu : u < riemannInvariantOne γ Uₗ) :
    ∃! p > 0, eulerWaveOneVelocity γ Uₗ p = u := by
  simpa [sub_eq_zero] using existsUnique_eq_zero_of_strictAntiOn_nhds_zero
    ((continuousOn_eulerWaveOneVelocity hγ hUₗ).sub continuousOn_const)
    (fun _ ha _ hb hlt ↦ sub_lt_sub_right (strictAntiOn_eulerWaveOneVelocity hγ hUₗ ha hb hlt) u)
    ((tendsto_eulerWaveOneVelocity_zero hγ hUₗ).sub tendsto_const_nhds) (sub_pos.mpr hu)
    (tendsto_atBot_add_const_right atTop (-u) (tendsto_eulerWaveOneVelocity_atTop hγ hUₗ))

/-- Every velocity $u > w_3(\mathbf{U}_R)$ is attained at a unique $p > 0$ along the 3-wave
curve through $\mathbf{U}_R$. -/
theorem existsUnique_eulerWaveThreeVelocity_eq {γ : ℝ} {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) {u : ℝ} (hu : riemannInvariantThree γ Uᵣ < u) :
    ∃! p > 0, eulerWaveThreeVelocity γ Uᵣ p = u := by
  have h1 : 2 * velocityOfCons Uᵣ 0 - u < riemannInvariantOne γ Uᵣ := by
    rw [riemannInvariantThree_def] at hu; rw [riemannInvariantOne_def]; linarith
  obtain ⟨p, ⟨hp, heq⟩, huniq⟩ := existsUnique_eulerWaveOneVelocity_eq hγ hUᵣ h1
  refine ⟨p, ⟨hp, ?_⟩, fun q ⟨hq, hqe⟩ ↦ huniq q ⟨hq, ?_⟩⟩
  · rw [eulerWaveThreeVelocity_eq_two_mul_sub, heq]; ring
  · rw [eulerWaveThreeVelocity_eq_two_mul_sub] at hqe; linarith

/-- **Existence and Uniqueness of Star-Region Pressure for the 1D Compressible Euler Riemann
Problem**: for $\gamma > 1$, $\mathbf{U}_L, \mathbf{U}_R \in \mathcal{G}_1$, and the non-vacuum
condition $u_R - u_L < 2 a_L / (\gamma - 1) + 2 a_R / (\gamma - 1)$, there exists a unique
$p^* > 0$ with $u_1(\mathbf{U}_L, p^*) = u_3(\mathbf{U}_R, p^*)$. -/
theorem existsUnique_eulerStarPressure1D {γ : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1)
    (hnv : velocityOfCons Uᵣ 0 - velocityOfCons Uₗ 0 <
      2 * eulerSoundSpeed γ Uₗ / (γ - 1) + 2 * eulerSoundSpeed γ Uᵣ / (γ - 1)) :
    ∃! pStar > 0, eulerWaveOneVelocity γ Uₗ pStar = eulerWaveThreeVelocity γ Uᵣ pStar := by
  have hw := sub_pos.mpr ((riemannInvariantThree_lt_riemannInvariantOne_iff γ Uₗ Uᵣ).mpr hnv)
  have hg_top : Tendsto
      (fun p ↦ eulerWaveOneVelocity γ Uₗ p - eulerWaveThreeVelocity γ Uᵣ p) atTop atBot := by
    have h1 := tendsto_atBot.mp (tendsto_eulerWaveOneVelocity_atTop hγ hUₗ)
    have h2 := tendsto_atBot.mp
      (tendsto_neg_atTop_atBot.comp (tendsto_eulerWaveThreeVelocity_atTop hγ hUᵣ))
    rw [tendsto_atBot]; intro b
    filter_upwards [h1 (b / 2), h2 (b / 2)] with x hx hy
    change -eulerWaveThreeVelocity γ Uᵣ x ≤ b / 2 at hy; linarith
  simpa [sub_eq_zero] using existsUnique_eq_zero_of_strictAntiOn_nhds_zero
    ((continuousOn_eulerWaveOneVelocity hγ hUₗ).sub (continuousOn_eulerWaveThreeVelocity hγ hUᵣ))
    (fun _ ha _ hb hlt ↦ sub_lt_sub (strictAntiOn_eulerWaveOneVelocity hγ hUₗ ha hb hlt)
      (strictMonoOn_eulerWaveThreeVelocity hγ hUᵣ ha hb hlt))
    ((tendsto_eulerWaveOneVelocity_zero hγ hUₗ).sub (tendsto_eulerWaveThreeVelocity_zero hγ hUᵣ))
    hw hg_top

/-- Necessity of the non-vacuum condition: any positive intersection of the wave curves forces
$w_3(\mathbf{U}_R) < w_1(\mathbf{U}_L)$. -/
theorem riemannInvariantThree_lt_riemannInvariantOne_of_waveEq {γ pStar : ℝ}
    {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1)
    (hp : 0 < pStar) (heq : eulerWaveOneVelocity γ Uₗ pStar = eulerWaveThreeVelocity γ Uᵣ pStar) :
    riemannInvariantThree γ Uᵣ < riemannInvariantOne γ Uₗ := by
  have h1 := eulerWaveOneVelocity_lt_riemannInvariantOne hγ hUₗ hp
  have h3 := riemannInvariantThree_lt_eulerWaveThreeVelocity hγ hUᵣ hp; linarith

end StarRegionExistence

/-! ### 3. Elementary 1-Wave / 3-Wave Predicates and Speed Localization -/

section ElementaryWavesAndLocation

/-- Genuine 1D 1-wave predicate connecting left state $\mathbf{U}_1$ to right state
$\mathbf{U}_2$. -/
def IsEulerOneWave1D (γ : ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
    ((U₁ = U₂) ∨ (∃ σ, IsLaxOneShock1D γ σ U₁ U₂) ∨
      (eulerPressureOfCons γ U₂ < eulerPressureOfCons γ U₁ ∧
        U₂ = rarefactionOneState γ U₁ (eulerPressureOfCons γ U₂)))

/-- Genuine 1D 3-wave predicate connecting left state $\mathbf{U}_1$ to right state
$\mathbf{U}_2$. -/
def IsEulerThreeWave1D (γ : ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
    ((U₁ = U₂) ∨ (∃ σ, IsLaxThreeShock1D γ σ U₁ U₂) ∨
      (eulerPressureOfCons γ U₁ < eulerPressureOfCons γ U₂ ∧
        U₁ = rarefactionThreeState γ U₂ (eulerPressureOfCons γ U₁)))

/-- Speed-localized 1-wave predicate requiring $\sigma \in s$ for shocks and
$[\lambda_1(\mathbf{U}_1), \lambda_1(\mathbf{U}_2)] \subseteq s$ for rarefactions. -/
def IsEulerOneWaveLocatedIn (γ : ℝ) (s : Set ℝ)
    (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  IsEulerOneWave1D γ U₁ U₂ ∧ (∀ σ, IsLaxOneShock1D γ σ U₁ U₂ → σ ∈ s) ∧
    (eulerPressureOfCons γ U₂ < eulerPressureOfCons γ U₁ →
      Icc (eulerCharSpeeds1D γ U₁ 0) (eulerCharSpeeds1D γ U₂ 0) ⊆ s)

/-- Speed-localized 3-wave predicate requiring $\sigma \in s$ for shocks and
$[\lambda_3(\mathbf{U}_1), \lambda_3(\mathbf{U}_2)] \subseteq s$ for rarefactions. -/
def IsEulerThreeWaveLocatedIn (γ : ℝ) (s : Set ℝ)
    (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  IsEulerThreeWave1D γ U₁ U₂ ∧ (∀ σ, IsLaxThreeShock1D γ σ U₁ U₂ → σ ∈ s) ∧
    (eulerPressureOfCons γ U₁ < eulerPressureOfCons γ U₂ →
      Icc (eulerCharSpeeds1D γ U₁ 2) (eulerCharSpeeds1D γ U₂ 2) ⊆ s)

section
variable (γ : ℝ) (s : Set ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
theorem isEulerOneWave1D_def : IsEulerOneWave1D γ U₁ U₂ =
    (U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧ ((U₁ = U₂) ∨
      (∃ σ, IsLaxOneShock1D γ σ U₁ U₂) ∨ (eulerPressureOfCons γ U₂ < eulerPressureOfCons γ U₁ ∧
        U₂ = rarefactionOneState γ U₁ (eulerPressureOfCons γ U₂)))) := rfl

@[simp, grind =] theorem isEulerOneWave1D_iff : IsEulerOneWave1D γ U₁ U₂ ↔
    U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧ ((U₁ = U₂) ∨
      (∃ σ, IsLaxOneShock1D γ σ U₁ U₂) ∨ (eulerPressureOfCons γ U₂ < eulerPressureOfCons γ U₁ ∧
        U₂ = rarefactionOneState γ U₁ (eulerPressureOfCons γ U₂))) := Iff.rfl

theorem isEulerThreeWave1D_def : IsEulerThreeWave1D γ U₁ U₂ =
    (U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧ ((U₁ = U₂) ∨
      (∃ σ, IsLaxThreeShock1D γ σ U₁ U₂) ∨ (eulerPressureOfCons γ U₁ < eulerPressureOfCons γ U₂ ∧
        U₁ = rarefactionThreeState γ U₂ (eulerPressureOfCons γ U₁)))) := rfl

@[simp, grind =] theorem isEulerThreeWave1D_iff : IsEulerThreeWave1D γ U₁ U₂ ↔
    U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧ ((U₁ = U₂) ∨
      (∃ σ, IsLaxThreeShock1D γ σ U₁ U₂) ∨ (eulerPressureOfCons γ U₁ < eulerPressureOfCons γ U₂ ∧
        U₁ = rarefactionThreeState γ U₂ (eulerPressureOfCons γ U₁))) := Iff.rfl

theorem isEulerOneWaveLocatedIn_def : IsEulerOneWaveLocatedIn γ s U₁ U₂ =
    (IsEulerOneWave1D γ U₁ U₂ ∧ (∀ σ, IsLaxOneShock1D γ σ U₁ U₂ → σ ∈ s) ∧
      (eulerPressureOfCons γ U₂ < eulerPressureOfCons γ U₁ →
        Icc (eulerCharSpeeds1D γ U₁ 0) (eulerCharSpeeds1D γ U₂ 0) ⊆ s)) := rfl

@[simp, grind =] theorem isEulerOneWaveLocatedIn_iff : IsEulerOneWaveLocatedIn γ s U₁ U₂ ↔
    IsEulerOneWave1D γ U₁ U₂ ∧ (∀ σ, IsLaxOneShock1D γ σ U₁ U₂ → σ ∈ s) ∧
      (eulerPressureOfCons γ U₂ < eulerPressureOfCons γ U₁ →
        Icc (eulerCharSpeeds1D γ U₁ 0) (eulerCharSpeeds1D γ U₂ 0) ⊆ s) := Iff.rfl

theorem isEulerThreeWaveLocatedIn_def : IsEulerThreeWaveLocatedIn γ s U₁ U₂ =
    (IsEulerThreeWave1D γ U₁ U₂ ∧ (∀ σ, IsLaxThreeShock1D γ σ U₁ U₂ → σ ∈ s) ∧
      (eulerPressureOfCons γ U₁ < eulerPressureOfCons γ U₂ →
        Icc (eulerCharSpeeds1D γ U₁ 2) (eulerCharSpeeds1D γ U₂ 2) ⊆ s)) := rfl

@[simp, grind =] theorem isEulerThreeWaveLocatedIn_iff : IsEulerThreeWaveLocatedIn γ s U₁ U₂ ↔
    IsEulerThreeWave1D γ U₁ U₂ ∧ (∀ σ, IsLaxThreeShock1D γ σ U₁ U₂ → σ ∈ s) ∧
      (eulerPressureOfCons γ U₁ < eulerPressureOfCons γ U₂ →
        Icc (eulerCharSpeeds1D γ U₁ 2) (eulerCharSpeeds1D γ U₂ 2) ⊆ s) := Iff.rfl
end

theorem isEulerOneWave1D_self {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hU₀ : U₀ ∈ eulerAdmissibleSet 1) : IsEulerOneWave1D γ U₀ U₀ := ⟨hU₀, hU₀, Or.inl rfl⟩

theorem isEulerThreeWave1D_self {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hU₀ : U₀ ∈ eulerAdmissibleSet 1) : IsEulerThreeWave1D γ U₀ U₀ := ⟨hU₀, hU₀, Or.inl rfl⟩

/-- Equivalence between `IsEulerOneWave1D γ U₁ U₂` and parametrization along `eulerWaveOneState`
on $(0, \infty)$. -/
theorem isEulerOneWave1D_iff_eulerWaveOneState {γ : ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU₁ : U₁ ∈ eulerAdmissibleSet 1) :
    IsEulerOneWave1D γ U₁ U₂ ↔ ∃ p > 0, U₂ = eulerWaveOneState γ U₁ p := by
  have hp₁ := eulerPressureOfCons_pos hγ hU₁
  constructor
  · rintro ⟨_, hU₂, heq | ⟨σ, hlax⟩ | ⟨hlt, hrare⟩⟩
    · exact ⟨eulerPressureOfCons γ U₁, hp₁,
        by rw [eulerWaveOneState_self hγ.ne' hU₁.1.ne' hp₁.ne', heq]⟩
    · obtain ⟨hlt, _, hst⟩ := eq_shockOneState_of_isLaxOneShock1D hγ hlax
      set p₂ := eulerPressureOfCons γ U₂
      exact ⟨p₂, eulerPressureOfCons_pos hγ hU₂, by rw [eulerWaveOneState_of_gt hlt, hst]⟩
    · set p₂ := eulerPressureOfCons γ U₂
      exact ⟨p₂, eulerPressureOfCons_pos hγ hU₂, by rw [eulerWaveOneState_of_le hlt.le, hrare]⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hU₁, eulerWaveOneState_mem_eulerAdmissibleSet hγ hU₁ hp, ?_⟩
    rcases lt_trichotomy p (eulerPressureOfCons γ U₁) with hlt | rfl | hgt
    · right; right; rw [eulerWaveOneState_of_le hlt.le, rarefactionOneState_def,
        eulerPressureOfCons_primToCons1D hγ.ne' (rarefaction_fst_ne_zero hγ hU₁ hp)]
      exact ⟨hlt, rfl⟩
    · left; exact (eulerWaveOneState_self hγ.ne' hU₁.1.ne' hp₁.ne').symm
    · right; left; rw [eulerWaveOneState_of_gt hgt]
      exact ⟨shockOneSpeed γ U₁ p, isLaxOneShock1D_shockOneState hγ hU₁ hgt⟩

/-- Equivalence between `IsEulerThreeWave1D γ U₁ U₂` and parametrization along
`eulerWaveThreeState` on $(0, \infty)$. -/
theorem isEulerThreeWave1D_iff_eulerWaveThreeState {γ : ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU₂ : U₂ ∈ eulerAdmissibleSet 1) :
    IsEulerThreeWave1D γ U₁ U₂ ↔ ∃ p > 0, U₁ = eulerWaveThreeState γ U₂ p := by
  have hp₂ := eulerPressureOfCons_pos hγ hU₂
  constructor
  · rintro ⟨hU₁, _, heq | ⟨σ, hlax⟩ | ⟨hlt, hrare⟩⟩
    · exact ⟨eulerPressureOfCons γ U₂, hp₂,
        by rw [eulerWaveThreeState_self hγ.ne' hU₂.1.ne' hp₂.ne', heq]⟩
    · obtain ⟨hlt, _, hst⟩ := eq_shockThreeState_of_isLaxThreeShock1D hγ hlax
      set p₁ := eulerPressureOfCons γ U₁
      exact ⟨p₁, eulerPressureOfCons_pos hγ hU₁, by rw [eulerWaveThreeState_of_gt hlt, hst]⟩
    · set p₁ := eulerPressureOfCons γ U₁
      exact ⟨p₁, eulerPressureOfCons_pos hγ hU₁, by rw [eulerWaveThreeState_of_le hlt.le, hrare]⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨eulerWaveThreeState_mem_eulerAdmissibleSet hγ hU₂ hp, hU₂, ?_⟩
    rcases lt_trichotomy p (eulerPressureOfCons γ U₂) with hlt | rfl | hgt
    · right; right; rw [eulerWaveThreeState_of_le hlt.le, rarefactionThreeState_def,
        eulerPressureOfCons_primToCons1D hγ.ne' (rarefaction_fst_ne_zero hγ hU₂ hp)]
      exact ⟨hlt, rfl⟩
    · left; exact eulerWaveThreeState_self hγ.ne' hU₂.1.ne' hp₂.ne'
    · right; left; rw [eulerWaveThreeState_of_gt hgt]
      exact ⟨shockThreeSpeed γ U₂ p, isLaxThreeShock1D_shockThreeState hγ hU₂ hgt⟩

theorem IsEulerOneWaveLocatedIn.mono {γ : ℝ} {s t : Set ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hst : s ⊆ t)
    (h : IsEulerOneWaveLocatedIn γ s U₁ U₂) : IsEulerOneWaveLocatedIn γ t U₁ U₂ :=
  ⟨h.1, fun σ hσ ↦ hst (h.2.1 σ hσ), fun hp ↦ (h.2.2 hp).trans hst⟩

theorem IsEulerThreeWaveLocatedIn.mono {γ : ℝ} {s t : Set ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hst : s ⊆ t)
    (h : IsEulerThreeWaveLocatedIn γ s U₁ U₂) : IsEulerThreeWaveLocatedIn γ t U₁ U₂ :=
  ⟨h.1, fun σ hσ ↦ hst (h.2.1 σ hσ), fun hp ↦ (h.2.2 hp).trans hst⟩

@[grind =] theorem isEulerOneWaveLocatedIn_univ (γ : ℝ)
    (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    IsEulerOneWaveLocatedIn γ univ U₁ U₂ ↔ IsEulerOneWave1D γ U₁ U₂ := by
  simp [isEulerOneWaveLocatedIn_iff]

@[grind =] theorem isEulerThreeWaveLocatedIn_univ (γ : ℝ)
    (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    IsEulerThreeWaveLocatedIn γ univ U₁ U₂ ↔ IsEulerThreeWave1D γ U₁ U₂ := by
  simp [isEulerThreeWaveLocatedIn_iff]

private lemma rh_mass_flux_eq {γ σ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hU₁ : U₁ ∈ eulerAdmissibleSet 1) (hU₂ : U₂ ∈ eulerAdmissibleSet 1)
    (hrh : IsEulerRankineHugoniot1D γ σ U₁ U₂) :
    U₂.1 * (velocityOfCons U₂ 0 - σ) = U₁.1 * (velocityOfCons U₁ 0 - σ) := by
  rw [isEulerRankineHugoniot1D_iff] at hrh
  have hmass : (eulerFlux γ 0 U₂).1 - (eulerFlux γ 0 U₁).1 = σ * (U₂.1 - U₁.1) :=
    congrArg Prod.fst hrh
  rw [eulerFlux_fst, eulerFlux_fst] at hmass
  have hm₁ : U₁.2.1 0 = U₁.1 * velocityOfCons U₁ 0 := by
    rw [velocityOfCons_apply]; field_simp [hU₁.1.ne']
  have hm₂ : U₂.2.1 0 = U₂.1 * velocityOfCons U₂ 0 := by
    rw [velocityOfCons_apply]; field_simp [hU₂.1.ne']
  linear_combination hmass + hm₁ - hm₂

/-- Every Lax 1-shock speed satisfies $\sigma < u(\mathbf{U}_2) < u(\mathbf{U}_1)$. -/
theorem shockOneSpeed_lt_velocity {γ σ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (h : IsLaxOneShock1D γ σ U₁ U₂) :
    σ < velocityOfCons U₂ 0 ∧ σ < velocityOfCons U₁ 0 := by
  rcases h with ⟨hU₁, hU₂, hrh, hlam₁, _⟩
  have ha₁ := eulerSoundSpeed_pos hγ hU₁; rw [eulerCharSpeeds1D_zero] at hlam₁
  have hu₁ : σ < velocityOfCons U₁ 0 := by linarith
  have hpos : 0 < U₂.1 * (velocityOfCons U₂ 0 - σ) := by
    rw [rh_mass_flux_eq hU₁ hU₂ hrh]; exact mul_pos hU₁.1 (sub_pos.mpr hu₁)
  exact ⟨by linarith [pos_of_mul_pos_right hpos hU₂.1.le], hu₁⟩

/-- Every Lax 3-shock speed satisfies $u(\mathbf{U}_1) < \sigma$ and $u(\mathbf{U}_2) < \sigma$. -/
theorem velocity_lt_shockThreeSpeed {γ σ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (h : IsLaxThreeShock1D γ σ U₁ U₂) :
    velocityOfCons U₁ 0 < σ ∧ velocityOfCons U₂ 0 < σ := by
  rcases h with ⟨hU₁, hU₂, hrh, _, hlam₂⟩
  have ha₂ := eulerSoundSpeed_pos hγ hU₂; rw [eulerCharSpeeds1D_two] at hlam₂
  have hu₂ : velocityOfCons U₂ 0 < σ := by linarith
  have hpos : 0 < U₁.1 * (σ - velocityOfCons U₁ 0) := by
    have hmf := rh_mass_flux_eq hU₁ hU₂ hrh
    rw [show U₁.1 * (σ - velocityOfCons U₁ 0) = -(U₁.1 * (velocityOfCons U₁ 0 - σ)) by ring, ← hmf]
    nlinarith [hU₂.1]
  exact ⟨by linarith [pos_of_mul_pos_right hpos hU₁.1.le], hu₂⟩

/-- Every 1-wave from $\mathbf{U}_1$ to $\mathbf{U}_2$ is localized strictly left of
$u(\mathbf{U}_2)$. -/
theorem isEulerOneWaveLocatedIn_Iio_right {γ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (h : IsEulerOneWave1D γ U₁ U₂) :
    IsEulerOneWaveLocatedIn γ (Iio (velocityOfCons U₂ 0)) U₁ U₂ := by
  refine ⟨h, fun σ hσ ↦ (shockOneSpeed_lt_velocity hγ hσ).1, fun _ _ hξ ↦ ?_⟩
  have ha₂ := eulerSoundSpeed_pos hγ h.2.1
  have : eulerCharSpeeds1D γ U₂ 0 = velocityOfCons U₂ 0 - eulerSoundSpeed γ U₂ :=
    eulerCharSpeeds1D_zero γ U₂
  exact mem_Iio.mpr (by linarith [hξ.2])

/-- Every 3-wave from $\mathbf{U}_1$ to $\mathbf{U}_2$ is localized strictly right of
$u(\mathbf{U}_1)$. -/
theorem isEulerThreeWaveLocatedIn_Ioi_left {γ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (h : IsEulerThreeWave1D γ U₁ U₂) :
    IsEulerThreeWaveLocatedIn γ (Ioi (velocityOfCons U₁ 0)) U₁ U₂ := by
  refine ⟨h, fun σ hσ ↦ (velocity_lt_shockThreeSpeed hγ hσ).1, fun _ _ hξ ↦ ?_⟩
  have ha₁ := eulerSoundSpeed_pos hγ h.1
  have : eulerCharSpeeds1D γ U₁ 2 = velocityOfCons U₁ 0 + eulerSoundSpeed γ U₁ :=
    eulerCharSpeeds1D_two γ U₁
  exact mem_Ioi.mpr (by linarith [hξ.1])

/-- Second law of thermodynamics along the 3-shock Hugoniot curve: for $\gamma > 1$,
$\mathbf{U}_0 \in \mathcal{G}_1$, and $p > p_0$, `shockThreeState γ U₀ p` strictly lowers
mathematical specific entropy. -/
theorem idealGasSpecificEntropy_shockThreeState_lt {γ p : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1)
    (hp : eulerPressureOfCons γ U₀ < p) :
    idealGasSpecificEntropy γ (shockThreeState γ U₀ p).1
        (eulerPressureOfCons γ (shockThreeState γ U₀ p)) <
      idealGasSpecificEntropy γ U₀.1 (eulerPressureOfCons γ U₀) := by
  set p₀ := eulerPressureOfCons γ U₀
  have hp₀ : 0 < p₀ := eulerPressureOfCons_pos hγ hU₀; have hp_pos : 0 < p := hp₀.trans hp
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  set M := Real.sqrt (((γ + 1) * p + (γ - 1) * p₀) / (2 * γ * p₀))
  have hM_sq : M ^ 2 = ((γ + 1) * p + (γ - 1) * p₀) / (2 * γ * p₀) := Real.sq_sqrt (by positivity)
  have hM_sq_gt : 1 < M ^ 2 := by rw [hM_sq, one_lt_div (by positivity)]; nlinarith
  have hM : 1 < M := by nlinarith [Real.sqrt_nonneg (((γ + 1) * p + (γ - 1) * p₀) / (2 * γ * p₀))]
  have hP : p₀ * normalShockPressureRatio γ M = p := by
    rw [normalShockPressureRatio_def, hM_sq]; field_simp [hγp.ne', hγ0.ne', hp₀.ne']; ring
  have hR : U₀.1 * normalShockDensityRatio γ M = U₀.1 * shockDensityRatio γ p₀ p := by
    rw [normalShock_hugoniot_eq hγ hM, shockDensityRatio_def,
      show normalShockPressureRatio γ M = p / p₀ from eq_div_of_mul_eq hp₀.ne' (by linarith)]
    field_simp [hp₀.ne']; ring
  rw [shockThreeState_def, primToCons1D_fst,
    eulerPressureOfCons_primToCons1D hγ.ne' (shock_fst_ne_zero hγ hU₀ hp_pos), ← hR, ← hP]
  exact idealGasSpecificEntropy_normalShock_lt hγ hU₀.1 hp₀ hM

end ElementaryWavesAndLocation

/-! ### 4. Classical Self-Similar Riemann Fan and Solution Evaluation -/

section ClassicalRiemannFan

/-- Pressure inside a self-similar 1-rarefaction fan solving $\lambda_1(\mathcal{R}_1(\mathbf{U}_L,
p)) = \xi$. -/
def rarefactionOnePressure (γ : ℝ) (Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ξ : ℝ) : ℝ :=
  eulerPressureOfCons γ Uₗ *
    (((γ - 1) / (γ + 1)) * (riemannInvariantOne γ Uₗ - ξ) / eulerSoundSpeed γ Uₗ) ^
      (2 * γ / (γ - 1))

/-- Pressure inside a self-similar 3-rarefaction fan solving $\lambda_3(\mathcal{R}_3(\mathbf{U}_R,
p)) = \xi$. -/
def rarefactionThreePressure (γ : ℝ) (Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ξ : ℝ) : ℝ :=
  eulerPressureOfCons γ Uᵣ *
    (((γ - 1) / (γ + 1)) * (ξ - riemannInvariantThree γ Uᵣ) / eulerSoundSpeed γ Uᵣ) ^
      (2 * γ / (γ - 1))

theorem rarefactionOnePressure_def (γ : ℝ) (Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ξ : ℝ) :
    rarefactionOnePressure γ Uₗ ξ = eulerPressureOfCons γ Uₗ * (((γ - 1) / (γ + 1)) *
      (riemannInvariantOne γ Uₗ - ξ) / eulerSoundSpeed γ Uₗ) ^ (2 * γ / (γ - 1)) := rfl

theorem rarefactionThreePressure_def (γ : ℝ) (Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ξ : ℝ) :
    rarefactionThreePressure γ Uᵣ ξ = eulerPressureOfCons γ Uᵣ * (((γ - 1) / (γ + 1)) *
      (ξ - riemannInvariantThree γ Uᵣ) / eulerSoundSpeed γ Uᵣ) ^ (2 * γ / (γ - 1)) := rfl

private lemma soundSpeed_rarefactionDensity {γ ρ₀ p₀ p : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hp : 0 < p) :
    Real.sqrt (γ * p / rarefactionDensity γ ρ₀ p₀ p) =
      Real.sqrt (γ * p₀ / ρ₀) * (p / p₀) ^ ((γ - 1) / (2 * γ)) := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ; have hpr : 0 < p / p₀ := div_pos hp hp₀
  have hrad : γ * p / rarefactionDensity γ ρ₀ p₀ p =
      (γ * p₀ / ρ₀) * ((p / p₀) ^ ((γ - 1) / (2 * γ))) ^ 2 := by
    rw [rarefactionDensity_def, ← Real.rpow_natCast ((p / p₀) ^ ((γ - 1) / (2 * γ))) 2,
      ← Real.rpow_mul hpr.le, show (γ - 1) / (2 * γ) * (2 : ℕ) = 1 - 1 / γ by
        push_cast; field_simp [hγ0.ne'], Real.rpow_sub hpr, Real.rpow_one]
    have hpow_ne : (p / p₀) ^ (1 / γ) ≠ 0 := (Real.rpow_pos_of_pos hpr (1 / γ)).ne'
    field_simp [hρ₀.ne', hp₀.ne', hpow_ne]
  rw [hrad, Real.sqrt_mul (div_pos (mul_pos hγ0 hp₀) hρ₀).le,
    Real.sqrt_sq (Real.rpow_nonneg hpr.le _)]

/-- Positivity of `rarefactionOnePressure γ Uₗ ξ` for $\xi < w_1(\mathbf{U}_L)$. -/
theorem rarefactionOnePressure_pos {γ ξ : ℝ} {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) (hξ : ξ < riemannInvariantOne γ Uₗ) :
    0 < rarefactionOnePressure γ Uₗ ξ := by
  have hp₀ := eulerPressureOfCons_pos hγ hUₗ; have ha₀ := eulerSoundSpeed_pos hγ hUₗ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  rw [rarefactionOnePressure_def]
  exact mul_pos hp₀ (Real.rpow_pos_of_pos (div_pos (mul_pos (div_pos hγ1 hγp)
    (sub_pos.mpr hξ)) ha₀) _)

/-- Positivity of `rarefactionThreePressure γ Uᵣ ξ` for $w_3(\mathbf{U}_R) < \xi$. -/
theorem rarefactionThreePressure_pos {γ ξ : ℝ} {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) (hξ : riemannInvariantThree γ Uᵣ < ξ) :
    0 < rarefactionThreePressure γ Uᵣ ξ := by
  have hp₀ := eulerPressureOfCons_pos hγ hUᵣ; have ha₀ := eulerSoundSpeed_pos hγ hUᵣ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  rw [rarefactionThreePressure_def]
  exact mul_pos hp₀ (Real.rpow_pos_of_pos (div_pos (mul_pos (div_pos hγ1 hγp)
    (sub_pos.mpr hξ)) ha₀) _)

private lemma rarefaction_soundSpeed_linear {γ b u : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hb : 0 < b) :
    let p := eulerPressureOfCons γ U₀ * b ^ (2 * γ / (γ - 1))
    eulerSoundSpeed γ (primToCons1D γ (rarefactionDensity γ U₀.1 (eulerPressureOfCons γ U₀) p)
        u p) = eulerSoundSpeed γ U₀ * b := by
  intro p
  have hp₀ := eulerPressureOfCons_pos hγ hU₀; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hp : 0 < p := mul_pos hp₀ (Real.rpow_pos_of_pos hb _)
  rw [eulerSoundSpeed_primToCons1D hγ.ne' (rarefaction_fst_ne_zero hγ hU₀ hp),
    soundSpeed_rarefactionDensity hγ hU₀.1 hp₀ hp, ← eulerSoundSpeed_def]
  dsimp only [p]; rw [mul_div_cancel_left₀ _ hp₀.ne', ← Real.rpow_mul hb.le,
    show 2 * γ / (γ - 1) * ((γ - 1) / (2 * γ)) = 1 by field_simp [hγ1.ne', hγ0.ne'],
    Real.rpow_one]

/-- Exact characteristic inversion along a 1-rarefaction: $\lambda_1(\mathcal{R}_1(\mathbf{U}_L,
p_1(\xi))) = \xi$. -/
theorem charSpeedOne_rarefactionOneState_rarefactionOnePressure {γ ξ : ℝ}
    {Uₗ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1) (hξ : ξ < riemannInvariantOne γ Uₗ) :
    eulerCharSpeeds1D γ (rarefactionOneState γ Uₗ (rarefactionOnePressure γ Uₗ ξ)) 0 = ξ := by
  have ha₀ := eulerSoundSpeed_pos hγ hUₗ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hp := rarefactionOnePressure_pos hγ hUₗ hξ
  have hb : 0 < ((γ - 1) / (γ + 1)) * (riemannInvariantOne γ Uₗ - ξ) /
      eulerSoundSpeed γ Uₗ := div_pos (mul_pos (div_pos hγ1 hγp) (sub_pos.mpr hξ)) ha₀
  have ha_eq : eulerSoundSpeed γ (rarefactionOneState γ Uₗ (rarefactionOnePressure γ Uₗ ξ)) =
      ((γ - 1) / (γ + 1)) * (riemannInvariantOne γ Uₗ - ξ) := by
    rw [rarefactionOneState_def, rarefactionOnePressure_def,
      rarefaction_soundSpeed_linear hγ hUₗ hb, mul_div_cancel₀ _ ha₀.ne']
  have hri := riemannInvariantOne_rarefactionOneState hγ hUₗ hp; rw [riemannInvariantOne_def] at hri
  rw [eulerCharSpeeds1D_zero, show velocityOfCons
      (rarefactionOneState γ Uₗ (rarefactionOnePressure γ Uₗ ξ)) 0 = riemannInvariantOne γ Uₗ -
      2 * eulerSoundSpeed γ (rarefactionOneState γ Uₗ (rarefactionOnePressure γ Uₗ ξ)) / (γ - 1)
    by linarith, ha_eq]
  field_simp [hγ1.ne', hγp.ne']; ring

/-- Exact characteristic inversion along a 3-rarefaction: $\lambda_3(\mathcal{R}_3(\mathbf{U}_R,
p_3(\xi))) = \xi$. -/
theorem charSpeedThree_rarefactionThreeState_rarefactionThreePressure {γ ξ : ℝ}
    {Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) (hξ : riemannInvariantThree γ Uᵣ < ξ) :
    eulerCharSpeeds1D γ (rarefactionThreeState γ Uᵣ (rarefactionThreePressure γ Uᵣ ξ)) 2 = ξ := by
  have ha₀ := eulerSoundSpeed_pos hγ hUᵣ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hp := rarefactionThreePressure_pos hγ hUᵣ hξ
  have hb : 0 < ((γ - 1) / (γ + 1)) * (ξ - riemannInvariantThree γ Uᵣ) /
      eulerSoundSpeed γ Uᵣ := div_pos (mul_pos (div_pos hγ1 hγp) (sub_pos.mpr hξ)) ha₀
  have ha_eq : eulerSoundSpeed γ (rarefactionThreeState γ Uᵣ (rarefactionThreePressure γ Uᵣ ξ)) =
      ((γ - 1) / (γ + 1)) * (ξ - riemannInvariantThree γ Uᵣ) := by
    rw [rarefactionThreeState_def, rarefactionThreePressure_def,
      rarefaction_soundSpeed_linear hγ hUᵣ hb, mul_div_cancel₀ _ ha₀.ne']
  have hri := riemannInvariantThree_rarefactionThreeState hγ hUᵣ hp
  rw [riemannInvariantThree_def] at hri
  rw [eulerCharSpeeds1D_two, show velocityOfCons
      (rarefactionThreeState γ Uᵣ (rarefactionThreePressure γ Uᵣ ξ)) 0 = riemannInvariantThree γ Uᵣ
      + 2 * eulerSoundSpeed γ (rarefactionThreeState γ Uᵣ (rarefactionThreePressure γ Uᵣ ξ)) /
        (γ - 1) by linarith, ha_eq]
  field_simp [hγ1.ne', hγp.ne']; ring

/-- Canonical self-similar state evaluation at ray $\xi = x / t$ determined by
$(\mathbf{U}_L, \mathbf{U}_1^*, \mathbf{U}_3^*, \mathbf{U}_R)$. -/
def eulerRiemannWaveEval (γ : ℝ)
    (Uₗ U₁Star U₃Star Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ξ : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if ξ ≤ velocityOfCons U₁Star 0 then
    if eulerPressureOfCons γ Uₗ < eulerPressureOfCons γ U₁Star then
      if ξ < shockOneSpeed γ Uₗ (eulerPressureOfCons γ U₁Star) then Uₗ else U₁Star
    else if ξ < eulerCharSpeeds1D γ Uₗ 0 then Uₗ
    else if ξ ≤ eulerCharSpeeds1D γ U₁Star 0 then
      rarefactionOneState γ Uₗ (rarefactionOnePressure γ Uₗ ξ)
    else U₁Star
  else
    if eulerPressureOfCons γ Uᵣ < eulerPressureOfCons γ U₃Star then
      if ξ < shockThreeSpeed γ Uᵣ (eulerPressureOfCons γ U₃Star) then U₃Star else Uᵣ
    else if ξ < eulerCharSpeeds1D γ U₃Star 2 then U₃Star
    else if ξ ≤ eulerCharSpeeds1D γ Uᵣ 2 then
      rarefactionThreeState γ Uᵣ (rarefactionThreePressure γ Uᵣ ξ)
    else Uᵣ

theorem eulerRiemannWaveEval_def (γ : ℝ)
    (Uₗ U₁Star U₃Star Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ξ : ℝ) :
    eulerRiemannWaveEval γ Uₗ U₁Star U₃Star Uᵣ ξ =
      if ξ ≤ velocityOfCons U₁Star 0 then
        if eulerPressureOfCons γ Uₗ < eulerPressureOfCons γ U₁Star then
          if ξ < shockOneSpeed γ Uₗ (eulerPressureOfCons γ U₁Star) then Uₗ else U₁Star
        else if ξ < eulerCharSpeeds1D γ Uₗ 0 then Uₗ
        else if ξ ≤ eulerCharSpeeds1D γ U₁Star 0 then
          rarefactionOneState γ Uₗ (rarefactionOnePressure γ Uₗ ξ) else U₁Star
      else
        if eulerPressureOfCons γ Uᵣ < eulerPressureOfCons γ U₃Star then
          if ξ < shockThreeSpeed γ Uᵣ (eulerPressureOfCons γ U₃Star) then U₃Star else Uᵣ
        else if ξ < eulerCharSpeeds1D γ U₃Star 2 then U₃Star
        else if ξ ≤ eulerCharSpeeds1D γ Uᵣ 2 then
          rarefactionThreeState γ Uᵣ (rarefactionThreePressure γ Uᵣ ξ) else Uᵣ := rfl

/-- Classical self-similar 1D compressible Euler Riemann fan connecting $\mathbf{U}_L$ to
$\mathbf{U}_R$ via intermediate star states $\mathbf{U}_1^*, \mathbf{U}_3^*$. -/
@[ext]
structure ClassicalEulerRiemannFan1D (γ : ℝ) (Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) where
  /-- Left intermediate star state behind the 1-wave and left of the contact discontinuity. -/
  U₁Star : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ
  /-- Right intermediate star state right of the contact discontinuity and behind the 3-wave. -/
  U₃Star : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ
  /-- 1-wave admissibility from `Uₗ` to `U₁Star`. -/
  hOneWave : IsEulerOneWave1D γ Uₗ U₁Star
  /-- Contact discontinuity coupling `U₁Star` and `U₃Star`. -/
  hContact : IsEulerContact1D γ U₁Star U₃Star
  /-- 3-wave admissibility from `U₃Star` to `Uᵣ`. -/
  hThreeWave : IsEulerThreeWave1D γ U₃Star Uᵣ

/-- Self-similar wave evaluation $\mathbf{U}(x / t)$ of a `ClassicalEulerRiemannFan1D` at ray
$\xi = x / t$. -/
def ClassicalEulerRiemannFan1D.eval {γ : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) (ξ : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  eulerRiemannWaveEval γ Uₗ fan.U₁Star fan.U₃Star Uᵣ ξ

theorem ClassicalEulerRiemannFan1D.eval_def {γ : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) (ξ : ℝ) :
    fan.eval ξ = eulerRiemannWaveEval γ Uₗ fan.U₁Star fan.U₃Star Uᵣ ξ := rfl

private lemma fan_starPressure_spec {γ : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) :
    ∃ pStar > 0, fan.U₁Star = eulerWaveOneState γ Uₗ pStar ∧
      fan.U₃Star = eulerWaveThreeState γ Uᵣ pStar ∧ eulerPressureOfCons γ fan.U₁Star = pStar ∧
      eulerWaveOneVelocity γ Uₗ pStar = eulerWaveThreeVelocity γ Uᵣ pStar := by
  have hUₗ := fan.hOneWave.1; have hUᵣ := fan.hThreeWave.2.1
  obtain ⟨p₁, hp₁, h1⟩ := (isEulerOneWave1D_iff_eulerWaveOneState hγ hUₗ).mp fan.hOneWave
  obtain ⟨p₃, hp₃, h3⟩ := (isEulerThreeWave1D_iff_eulerWaveThreeState hγ hUᵣ).mp fan.hThreeWave
  have hc := fan.hContact; rw [isEulerContact1D_iff] at hc
  have hp_eq : p₁ = p₃ := by
    have h := hc.2.2.2
    rwa [h1, h3, eulerPressureOfCons_eulerWaveOneState hγ hUₗ hp₁,
      eulerPressureOfCons_eulerWaveThreeState hγ hUᵣ hp₃] at h
  subst hp_eq
  have hv : eulerWaveOneVelocity γ Uₗ p₁ = eulerWaveThreeVelocity γ Uᵣ p₁ := by
    have h := hc.2.2.1
    rwa [h1, h3, velocityOfCons_eulerWaveOneState hγ hUₗ hp₁,
      velocityOfCons_eulerWaveThreeState hγ hUᵣ hp₁] at h
  exact ⟨p₁, hp₁, h1, h3, by rw [h1, eulerPressureOfCons_eulerWaveOneState hγ hUₗ hp₁], hv⟩

section
variable {γ : ℝ} {Uₗ Uᵣ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}

/-- **Uniqueness of Intermediate Star States**: any two `ClassicalEulerRiemannFan1D` solutions
sharing $(\mathbf{U}_L, \mathbf{U}_R)$ for $\gamma > 1$ have identical star states. -/
theorem ClassicalEulerRiemannFan1D.starStates_unique (hγ : 1 < γ)
    (fan₁ fan₂ : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) :
    fan₁.U₁Star = fan₂.U₁Star ∧ fan₁.U₃Star = fan₂.U₃Star := by
  have hUₗ := fan₁.hOneWave.1; have hUᵣ := fan₁.hThreeWave.2.1
  obtain ⟨p, hp, h1₁, h3₁, _, hv₁⟩ := fan_starPressure_spec hγ fan₁
  obtain ⟨q, hq, h1₂, h3₂, _, hv₂⟩ := fan_starPressure_spec hγ fan₂
  have hdiff : StrictAntiOn
      (fun r ↦ eulerWaveOneVelocity γ Uₗ r - eulerWaveThreeVelocity γ Uᵣ r) (Ioi 0) :=
    fun _ ha _ hb hlt ↦ sub_lt_sub (strictAntiOn_eulerWaveOneVelocity hγ hUₗ ha hb hlt)
      (strictMonoOn_eulerWaveThreeVelocity hγ hUᵣ ha hb hlt)
  have hpq : p = q := hdiff.injOn hp hq (by linarith)
  subst hpq; exact ⟨h1₁.trans h1₂.symm, h3₁.trans h3₂.symm⟩

/-- **Uniqueness of Classical Self-Similar Riemann Solutions**: for $\gamma > 1$, any two
`ClassicalEulerRiemannFan1D` solutions sharing $(\mathbf{U}_L, \mathbf{U}_R)$ yield identical
evaluations at every ray $\xi \in \mathbb{R}$. -/
theorem ClassicalEulerRiemannFan1D.eval_eq (hγ : 1 < γ)
    (fan₁ fan₂ : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) (ξ : ℝ) : fan₁.eval ξ = fan₂.eval ξ := by
  rcases fan₁.starStates_unique hγ fan₂ with ⟨h1, h3⟩
  rw [ClassicalEulerRiemannFan1D.eval_def, ClassicalEulerRiemannFan1D.eval_def, h1, h3]

/-- Localization of the 1-wave in a `ClassicalEulerRiemannFan1D` strictly left of $u^*$. -/
theorem ClassicalEulerRiemannFan1D.isEulerOneWaveLocatedIn_Iio (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) :
    IsEulerOneWaveLocatedIn γ (Iio (velocityOfCons fan.U₁Star 0)) Uₗ fan.U₁Star :=
  isEulerOneWaveLocatedIn_Iio_right hγ fan.hOneWave

/-- Localization of the 3-wave in a `ClassicalEulerRiemannFan1D` strictly right of $u^*$. -/
theorem ClassicalEulerRiemannFan1D.isEulerThreeWaveLocatedIn_Ioi (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) :
    IsEulerThreeWaveLocatedIn γ (Ioi (velocityOfCons fan.U₁Star 0)) fan.U₃Star Uᵣ := by
  rw [fan.hContact.2.2.1]; exact isEulerThreeWaveLocatedIn_Ioi_left hγ fan.hThreeWave

private lemma fan_rarefactionOne_xi_lt_w1 {ξ : ℝ} (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ)
    (hnp : ¬ eulerPressureOfCons γ Uₗ < eulerPressureOfCons γ fan.U₁Star)
    (hξ : ξ ≤ eulerCharSpeeds1D γ fan.U₁Star 0) : ξ < riemannInvariantOne γ Uₗ := by
  have hUₗ := fan.hOneWave.1; have hU₁ := fan.hOneWave.2.1
  have ha₁ := eulerSoundSpeed_pos hγ hU₁; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpos : 0 < 2 * eulerSoundSpeed γ fan.U₁Star / (γ - 1) := by positivity
  have hw : riemannInvariantOne γ fan.U₁Star = riemannInvariantOne γ Uₗ := by
    rcases fan.hOneWave.2.2 with heq | ⟨_, hlax⟩ | ⟨_, hrare⟩
    · rw [← heq]
    · exact absurd (eq_shockOneState_of_isLaxOneShock1D hγ hlax).1 hnp
    · rw [hrare]
      exact riemannInvariantOne_rarefactionOneState hγ hUₗ (eulerPressureOfCons_pos hγ hU₁)
  rw [← hw, riemannInvariantOne_def]; rw [eulerCharSpeeds1D_zero] at hξ; linarith

private lemma fan_rarefactionThree_w3_lt_xi {ξ : ℝ} (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ)
    (hnp : ¬ eulerPressureOfCons γ Uᵣ < eulerPressureOfCons γ fan.U₃Star)
    (hξ : eulerCharSpeeds1D γ fan.U₃Star 2 ≤ ξ) : riemannInvariantThree γ Uᵣ < ξ := by
  have hU₃ := fan.hThreeWave.1; have hUᵣ := fan.hThreeWave.2.1
  have ha₃ := eulerSoundSpeed_pos hγ hU₃; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpos : 0 < 2 * eulerSoundSpeed γ fan.U₃Star / (γ - 1) := by positivity
  have hw : riemannInvariantThree γ fan.U₃Star = riemannInvariantThree γ Uᵣ := by
    rcases fan.hThreeWave.2.2 with heq | ⟨_, hlax⟩ | ⟨_, hrare⟩
    · rw [heq]
    · exact absurd (eq_shockThreeState_of_isLaxThreeShock1D hγ hlax).1 hnp
    · rw [hrare]
      exact riemannInvariantThree_rarefactionThreeState hγ hUᵣ (eulerPressureOfCons_pos hγ hU₃)
  rw [← hw, riemannInvariantThree_def]; rw [eulerCharSpeeds1D_two] at hξ; linarith

/-- Every evaluated ray state `fan.eval ξ` lies in `eulerAdmissibleSet 1` for $\gamma > 1$. -/
theorem ClassicalEulerRiemannFan1D.eval_mem_eulerAdmissibleSet (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) (ξ : ℝ) :
    fan.eval ξ ∈ eulerAdmissibleSet 1 := by
  have hUₗ := fan.hOneWave.1; have hU₁ := fan.hOneWave.2.1
  have hU₃ := fan.hThreeWave.1; have hUᵣ := fan.hThreeWave.2.1
  rw [ClassicalEulerRiemannFan1D.eval_def, eulerRiemannWaveEval_def]
  split_ifs with hξ h1 _ h2 h3 _ _ h4 h5
  · exact hUₗ
  · exact hU₁
  · exact hUₗ
  · exact rarefactionOneState_mem_eulerAdmissibleSet hγ hUₗ
      (rarefactionOnePressure_pos hγ hUₗ (fan_rarefactionOne_xi_lt_w1 hγ fan h1 h3))
  · exact hU₁
  · exact hU₃
  · exact hUᵣ
  · exact hU₃
  · exact rarefactionThreeState_mem_eulerAdmissibleSet hγ hUᵣ
      (rarefactionThreePressure_pos hγ hUᵣ
        (fan_rarefactionThree_w3_lt_xi hγ fan ‹_› (not_lt.mp h4)))
  · exact hUᵣ

/-- Left constant region ahead of a 1-shock: `fan.eval ξ = Uₗ` for
$\xi < \sigma_1(\mathbf{U}_L, p_1^*)$. -/
theorem ClassicalEulerRiemannFan1D.eval_eq_left_of_lt_shockOne {ξ : ℝ} (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ)
    (hp : eulerPressureOfCons γ Uₗ < eulerPressureOfCons γ fan.U₁Star)
    (hξ : ξ < shockOneSpeed γ Uₗ (eulerPressureOfCons γ fan.U₁Star)) : fan.eval ξ = Uₗ := by
  have hloc := (fan.isEulerOneWaveLocatedIn_Iio hγ).2.1
    (shockOneSpeed γ Uₗ (eulerPressureOfCons γ fan.U₁Star))
  have hlax : IsLaxOneShock1D γ (shockOneSpeed γ Uₗ (eulerPressureOfCons γ fan.U₁Star))
      Uₗ fan.U₁Star := by
    rcases fan.hOneWave.2.2 with heq | ⟨σ, hs⟩ | ⟨hlt, _⟩
    · exfalso; rw [← heq] at hp; exact lt_irrefl _ hp
    · obtain ⟨_, hσ, _⟩ := eq_shockOneState_of_isLaxOneShock1D hγ hs; rwa [← hσ]
    · exfalso; linarith
  have hle : ξ ≤ velocityOfCons fan.U₁Star 0 := (hξ.trans (mem_Iio.mp (hloc hlax))).le
  rw [ClassicalEulerRiemannFan1D.eval_def, eulerRiemannWaveEval_def, ite_eq_left hle,
    ite_eq_left hp, ite_eq_left hξ]

/-- Right constant region behind a 3-shock: `fan.eval ξ = Uᵣ` for
$\sigma_3(\mathbf{U}_R, p_3^*) \le \xi$. -/
theorem ClassicalEulerRiemannFan1D.eval_eq_right_of_ge_shockThree {ξ : ℝ} (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ)
    (hp : eulerPressureOfCons γ Uᵣ < eulerPressureOfCons γ fan.U₃Star)
    (hξ : shockThreeSpeed γ Uᵣ (eulerPressureOfCons γ fan.U₃Star) ≤ ξ) : fan.eval ξ = Uᵣ := by
  have hloc := (fan.isEulerThreeWaveLocatedIn_Ioi hγ).2.1
    (shockThreeSpeed γ Uᵣ (eulerPressureOfCons γ fan.U₃Star))
  have hlax : IsLaxThreeShock1D γ (shockThreeSpeed γ Uᵣ (eulerPressureOfCons γ fan.U₃Star))
      fan.U₃Star Uᵣ := by
    rcases fan.hThreeWave.2.2 with heq | ⟨σ, hs⟩ | ⟨hlt, _⟩
    · exfalso; rw [heq] at hp; exact lt_irrefl _ hp
    · obtain ⟨_, hσ, _⟩ := eq_shockThreeState_of_isLaxThreeShock1D hγ hs; rwa [← hσ]
    · exfalso; linarith
  have hgt : velocityOfCons fan.U₁Star 0 < ξ := (mem_Ioi.mp (hloc hlax)).trans_le hξ
  rw [ClassicalEulerRiemannFan1D.eval_def, eulerRiemannWaveEval_def,
    ite_eq_right (not_le.mpr hgt), ite_eq_left hp, ite_eq_right (not_lt.mpr hξ)]

/-- Inside a 1-rarefaction fan $\lambda_1(\mathbf{U}_L) \le \xi \le \lambda_1(\mathbf{U}_1^*)$
with $p_1^* < p_L$, $\lambda_1(\mathbf{U}(\xi)) = \xi$ and entropy equals that of $\mathbf{U}_L$. -/
theorem ClassicalEulerRiemannFan1D.eval_rarefactionOne_props {ξ : ℝ} (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ)
    (hp : eulerPressureOfCons γ fan.U₁Star < eulerPressureOfCons γ Uₗ)
    (hξ₁ : eulerCharSpeeds1D γ Uₗ 0 ≤ ξ) (hξ₂ : ξ ≤ eulerCharSpeeds1D γ fan.U₁Star 0) :
    eulerCharSpeeds1D γ (fan.eval ξ) 0 = ξ ∧
      idealGasSpecificEntropy γ (fan.eval ξ).1 (eulerPressureOfCons γ (fan.eval ξ)) =
        idealGasSpecificEntropy γ Uₗ.1 (eulerPressureOfCons γ Uₗ) := by
  have hUₗ := fan.hOneWave.1; have ha₁ := eulerSoundSpeed_pos hγ fan.hOneWave.2.1
  have hξ_le_u : ξ ≤ velocityOfCons fan.U₁Star 0 := by rw [eulerCharSpeeds1D_zero] at hξ₂; linarith
  have hξ_lt_w := fan_rarefactionOne_xi_lt_w1 hγ fan (not_lt.mpr hp.le) hξ₂
  rw [ClassicalEulerRiemannFan1D.eval_def, eulerRiemannWaveEval_def,
    ite_eq_left hξ_le_u, ite_eq_right (not_lt.mpr hp.le), ite_eq_right (not_lt.mpr hξ₁),
    ite_eq_left hξ₂]
  exact ⟨charSpeedOne_rarefactionOneState_rarefactionOnePressure hγ hUₗ hξ_lt_w,
    idealGasSpecificEntropy_rarefactionOneState hγ hUₗ (rarefactionOnePressure_pos hγ hUₗ hξ_lt_w)⟩

/-- Inside a 3-rarefaction fan $\lambda_3(\mathbf{U}_3^*) \le \xi \le \lambda_3(\mathbf{U}_R)$
with $p_3^* < p_R$, $\lambda_3(\mathbf{U}(\xi)) = \xi$ and entropy equals that of $\mathbf{U}_R$. -/
theorem ClassicalEulerRiemannFan1D.eval_rarefactionThree_props {ξ : ℝ} (hγ : 1 < γ)
    (fan : ClassicalEulerRiemannFan1D γ Uₗ Uᵣ)
    (hp : eulerPressureOfCons γ fan.U₃Star < eulerPressureOfCons γ Uᵣ)
    (hξ₁ : eulerCharSpeeds1D γ fan.U₃Star 2 ≤ ξ) (hξ₂ : ξ ≤ eulerCharSpeeds1D γ Uᵣ 2) :
    eulerCharSpeeds1D γ (fan.eval ξ) 2 = ξ ∧
      idealGasSpecificEntropy γ (fan.eval ξ).1 (eulerPressureOfCons γ (fan.eval ξ)) =
        idealGasSpecificEntropy γ Uᵣ.1 (eulerPressureOfCons γ Uᵣ) := by
  have hUᵣ := fan.hThreeWave.2.1; have ha₃ := eulerSoundSpeed_pos hγ fan.hThreeWave.1
  have hξ_gt_u : velocityOfCons fan.U₁Star 0 < ξ := by
    rw [fan.hContact.2.2.1, eulerCharSpeeds1D_two] at *; linarith
  have hξ_gt_w := fan_rarefactionThree_w3_lt_xi hγ fan (not_lt.mpr hp.le) hξ₁
  rw [ClassicalEulerRiemannFan1D.eval_def, eulerRiemannWaveEval_def,
    ite_eq_right (not_le.mpr hξ_gt_u), ite_eq_right (not_lt.mpr hp.le),
    ite_eq_right (not_lt.mpr hξ₁), ite_eq_left hξ₂]
  exact ⟨charSpeedThree_rarefactionThreeState_rarefactionThreePressure hγ hUᵣ hξ_gt_w,
    idealGasSpecificEntropy_rarefactionThreeState hγ hUᵣ
      (rarefactionThreePressure_pos hγ hUᵣ hξ_gt_w)⟩

/-- **Existence of Classical Riemann Fan** under the non-vacuum condition. -/
theorem exists_classicalEulerRiemannFan1D (hγ : 1 < γ) (hUₗ : Uₗ ∈ eulerAdmissibleSet 1)
    (hUᵣ : Uᵣ ∈ eulerAdmissibleSet 1) (hnv : velocityOfCons Uᵣ 0 - velocityOfCons Uₗ 0 <
      2 * eulerSoundSpeed γ Uₗ / (γ - 1) + 2 * eulerSoundSpeed γ Uᵣ / (γ - 1)) :
    Nonempty (ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) := by
  obtain ⟨pStar, ⟨hpStar, hvel⟩, _⟩ := existsUnique_eulerStarPressure1D hγ hUₗ hUᵣ hnv
  have h1 := (isEulerOneWave1D_iff_eulerWaveOneState hγ hUₗ).mpr ⟨pStar, hpStar, rfl⟩
  have h3 := (isEulerThreeWave1D_iff_eulerWaveThreeState hγ hUᵣ).mpr ⟨pStar, hpStar, rfl⟩
  have hc : IsEulerContact1D γ (eulerWaveOneState γ Uₗ pStar) (eulerWaveThreeState γ Uᵣ pStar) := by
    rw [isEulerContact1D_iff]; refine ⟨h1.2.1, h3.1, ?_, ?_⟩
    · rw [velocityOfCons_eulerWaveOneState hγ hUₗ hpStar,
        velocityOfCons_eulerWaveThreeState hγ hUᵣ hpStar, hvel]
    · rw [eulerPressureOfCons_eulerWaveOneState hγ hUₗ hpStar,
        eulerPressureOfCons_eulerWaveThreeState hγ hUᵣ hpStar]
  exact ⟨⟨eulerWaveOneState γ Uₗ pStar, eulerWaveThreeState γ Uᵣ pStar, h1, hc, h3⟩⟩

/-- **Exact Solvability Criterion**: a `ClassicalEulerRiemannFan1D` exists iff
$\mathbf{U}_L, \mathbf{U}_R \in \mathcal{G}_1$ and the non-vacuum condition holds. -/
theorem classicalEulerRiemannFan1D_nonempty_iff (hγ : 1 < γ) :
    Nonempty (ClassicalEulerRiemannFan1D γ Uₗ Uᵣ) ↔
      Uₗ ∈ eulerAdmissibleSet 1 ∧ Uᵣ ∈ eulerAdmissibleSet 1 ∧
        velocityOfCons Uᵣ 0 - velocityOfCons Uₗ 0 <
          2 * eulerSoundSpeed γ Uₗ / (γ - 1) + 2 * eulerSoundSpeed γ Uᵣ / (γ - 1) := by
  constructor
  · rintro ⟨fan⟩; obtain ⟨pStar, hpStar, _, _, _, hv⟩ := fan_starPressure_spec hγ fan
    exact ⟨fan.hOneWave.1, fan.hThreeWave.2.1,
      (riemannInvariantThree_lt_riemannInvariantOne_iff γ Uₗ Uᵣ).mp
        (riemannInvariantThree_lt_riemannInvariantOne_of_waveEq
          hγ fan.hOneWave.1 fan.hThreeWave.2.1 hpStar hv)⟩
  · rintro ⟨hUₗ, hUᵣ, hnv⟩; exact exists_classicalEulerRiemannFan1D hγ hUₗ hUᵣ hnv

end

end ClassicalRiemannFan

/-! ### 5. Sod Shock Tube and Vacuum-Violation Witnesses -/

section RiemannSolverWitnesses

/-- Sod shock tube left initial state ($\gamma = 7 / 5$, $\rho_L = 1$, $u_L = 0$, $p_L = 1$). -/
def sodLeftState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := primToCons1D (7 / 5) 1 0 1

/-- Sod shock tube right initial state ($\gamma = 7 / 5$, $\rho_R = 1 / 8$, $u_R = 0$,
$p_R = 1 / 10$). -/
def sodRightState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := primToCons1D (7 / 5) (1 / 8) 0 (1 / 10)

theorem sodLeftState_def : sodLeftState = primToCons1D (7 / 5) 1 0 1 := rfl

theorem sodRightState_def : sodRightState = primToCons1D (7 / 5) (1 / 8) 0 (1 / 10) := rfl

theorem sodLeftState_mem_eulerAdmissibleSet : sodLeftState ∈ eulerAdmissibleSet 1 :=
  (primToCons1D_mem_eulerAdmissibleSet_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

theorem sodRightState_mem_eulerAdmissibleSet : sodRightState ∈ eulerAdmissibleSet 1 :=
  (primToCons1D_mem_eulerAdmissibleSet_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

private lemma sod_star_bounds
    (fan : ClassicalEulerRiemannFan1D (7 / 5) sodLeftState sodRightState) :
    ∃ p₁ > 0, fan.U₁Star = eulerWaveOneState (7 / 5) sodLeftState p₁ ∧
      fan.U₃Star = eulerWaveThreeState (7 / 5) sodRightState p₁ ∧
      eulerPressureOfCons (7 / 5) fan.U₁Star = p₁ ∧ 1 / 10 < p₁ ∧ p₁ < 1 ∧
      0 < velocityOfCons fan.U₁Star 0 := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hL := sodLeftState_mem_eulerAdmissibleSet; have hR := sodRightState_mem_eulerAdmissibleSet
  have huL : velocityOfCons sodLeftState 0 = 0 := by
    rw [sodLeftState_def, velocityOfCons_primToCons1D one_ne_zero]
  have huR : velocityOfCons sodRightState 0 = 0 := by
    rw [sodRightState_def, velocityOfCons_primToCons1D (by norm_num)]
  have hpL : eulerPressureOfCons (7 / 5) sodLeftState = 1 := by
    rw [sodLeftState_def, eulerPressureOfCons_primToCons1D hγ.ne' one_ne_zero]
  have hpR : eulerPressureOfCons (7 / 5) sodRightState = 1 / 10 := by
    rw [sodRightState_def, eulerPressureOfCons_primToCons1D hγ.ne' (by norm_num)]
  obtain ⟨p₁, hp₁, h1, h3, hpStar_eq, hvel⟩ := fan_starPressure_spec hγ fan
  have hdiff : StrictAntiOn (fun p ↦ eulerWaveOneVelocity (7 / 5) sodLeftState p -
      eulerWaveThreeVelocity (7 / 5) sodRightState p) (Ioi 0) := fun _ ha _ hb hlt ↦
    sub_lt_sub (strictAntiOn_eulerWaveOneVelocity hγ hL ha hb hlt)
      (strictMonoOn_eulerWaveThreeVelocity hγ hR ha hb hlt)
  have hselfL : eulerWaveOneVelocity (7 / 5) sodLeftState 1 = 0 := by
    rw [← hpL, eulerWaveOneVelocity_self, huL]
  have hselfR : eulerWaveThreeVelocity (7 / 5) sodRightState (1 / 10) = 0 := by
    rw [← hpR, eulerWaveThreeVelocity_self, huR]
  have h_at_lo : 0 < eulerWaveOneVelocity (7 / 5) sodLeftState (1 / 10) -
      eulerWaveThreeVelocity (7 / 5) sodRightState (1 / 10) := by
    linarith [strictAntiOn_eulerWaveOneVelocity hγ hL
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1) (by norm_num)]
  have h_at_hi : eulerWaveOneVelocity (7 / 5) sodLeftState 1 -
      eulerWaveThreeVelocity (7 / 5) sodRightState 1 < 0 := by
    linarith [strictMonoOn_eulerWaveThreeVelocity hγ hR
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1) (by norm_num)]
  have hp_lo : 1 / 10 < p₁ := by
    by_contra hle; push Not at hle
    have hge := hdiff.antitoneOn hp₁ (by norm_num : (0 : ℝ) < 1 / 10) hle; linarith
  have hp_hi : p₁ < 1 := by
    by_contra hle; push Not at hle
    have hle' := hdiff.antitoneOn (by norm_num : (0 : ℝ) < 1) hp₁ hle; linarith
  have huStar_pos : 0 < velocityOfCons fan.U₁Star 0 := by
    rw [h1, velocityOfCons_eulerWaveOneState hγ hL hp₁]
    linarith [strictAntiOn_eulerWaveOneVelocity hγ hL hp₁ (by norm_num : (0 : ℝ) < 1) hp_hi]
  exact ⟨p₁, hp₁, h1, h3, hpStar_eq, hp_lo, hp_hi, huStar_pos⟩

/-- Positive Sod shock tube witness ($\gamma = 7 / 5$): Riemann fan exists, $1 / 10 < p^* < 1$,
$u^* > 0$, 1-rarefaction, nontrivial contact discontinuity ($U_1^* \ne U_3^*$), and Lax 3-shock. -/
theorem sodShockTube_witness :
    Nonempty (ClassicalEulerRiemannFan1D (7 / 5) sodLeftState sodRightState) ∧
      ∀ fan : ClassicalEulerRiemannFan1D (7 / 5) sodLeftState sodRightState,
        let pStar := eulerPressureOfCons (7 / 5) fan.U₁Star
        1 / 10 < pStar ∧ pStar < 1 ∧ 0 < velocityOfCons fan.U₁Star 0 ∧
          fan.U₁Star = rarefactionOneState (7 / 5) sodLeftState pStar ∧
          fan.U₁Star ≠ fan.U₃Star ∧
          IsLaxThreeShock1D (7 / 5) (shockThreeSpeed (7 / 5) sodRightState pStar)
            fan.U₃Star sodRightState := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hL := sodLeftState_mem_eulerAdmissibleSet; have hR := sodRightState_mem_eulerAdmissibleSet
  have hpL : eulerPressureOfCons (7 / 5) sodLeftState = 1 := by
    rw [sodLeftState_def, eulerPressureOfCons_primToCons1D hγ.ne' one_ne_zero]
  have hpR : eulerPressureOfCons (7 / 5) sodRightState = 1 / 10 := by
    rw [sodRightState_def, eulerPressureOfCons_primToCons1D hγ.ne' (by norm_num)]
  have hnv : velocityOfCons sodRightState 0 - velocityOfCons sodLeftState 0 <
      2 * eulerSoundSpeed (7 / 5) sodLeftState / (7 / 5 - 1) +
        2 * eulerSoundSpeed (7 / 5) sodRightState / (7 / 5 - 1) := by
    have haL := eulerSoundSpeed_pos hγ hL; have haR := eulerSoundSpeed_pos hγ hR
    have huL : velocityOfCons sodLeftState 0 = 0 := by
      rw [sodLeftState_def, velocityOfCons_primToCons1D one_ne_zero]
    have huR : velocityOfCons sodRightState 0 = 0 := by
      rw [sodRightState_def, velocityOfCons_primToCons1D (by norm_num)]
    rw [huL, huR, sub_zero, show (7 / 5 - 1 : ℝ) = 2 / 5 by norm_num]; positivity
  refine ⟨exists_classicalEulerRiemannFan1D hγ hL hR hnv, fun fan ↦ ?_⟩
  obtain ⟨p₁, hp₁, h1, h3, hpStar_eq, hp_lo, hp_hi, huStar_pos⟩ := sod_star_bounds fan
  have hrare₁ : fan.U₁Star = rarefactionOneState (7 / 5) sodLeftState p₁ := by
    rw [h1, eulerWaveOneState_of_le (hpL ▸ hp_hi.le)]
  have hshock₃ : IsLaxThreeShock1D (7 / 5) (shockThreeSpeed (7 / 5) sodRightState p₁)
      fan.U₃Star sodRightState := by
    rw [h3, eulerWaveThreeState_of_gt (hpR ▸ hp_lo)]
    exact isLaxThreeShock1D_shockThreeState hγ hR (hpR ▸ hp_lo)
  have hne : fan.U₁Star ≠ fan.U₃Star := by
    intro heq
    have hp₁' : eulerPressureOfCons (7 / 5) (rarefactionOneState (7 / 5) sodLeftState p₁) = p₁ := by
      rw [rarefactionOneState_def]
      exact eulerPressureOfCons_primToCons1D hγ.ne' (rarefaction_fst_ne_zero hγ hL hp₁)
    have hs₁ : idealGasSpecificEntropy (7 / 5) fan.U₁Star.1 p₁ =
        idealGasSpecificEntropy (7 / 5) sodLeftState.1 1 := by
      have h0 := idealGasSpecificEntropy_rarefactionOneState hγ hL hp₁
      rw [hp₁', ← hrare₁, hpL] at h0; exact h0
    have hp₃' : eulerPressureOfCons (7 / 5) (shockThreeState (7 / 5) sodRightState p₁) = p₁ := by
      rw [shockThreeState_def]
      exact eulerPressureOfCons_primToCons1D hγ.ne' (shock_fst_ne_zero hγ hR hp₁)
    have hs₃ : idealGasSpecificEntropy (7 / 5) fan.U₃Star.1 p₁ <
        idealGasSpecificEntropy (7 / 5) sodRightState.1 (1 / 10) := by
      have hU₃_eq : fan.U₃Star = shockThreeState (7 / 5) sodRightState p₁ := by
        rw [h3, eulerWaveThreeState_of_gt (hpR ▸ hp_lo)]
      have h0 := idealGasSpecificEntropy_shockThreeState_lt hγ hR (hpR ▸ hp_lo)
      rw [hp₃', ← hU₃_eq, hpR] at h0; exact h0
    have hsRL : idealGasSpecificEntropy (7 / 5) sodRightState.1 (1 / 10) <
        idealGasSpecificEntropy (7 / 5) sodLeftState.1 1 := by
      rw [sodLeftState_def, sodRightState_def, primToCons1D_fst, primToCons1D_fst,
        idealGasSpecificEntropy_def, idealGasSpecificEntropy_def, neg_lt_neg_iff]
      have hpow : (10 : ℝ) < (8 : ℝ) ^ (7 / 5 : ℝ) := lt_of_pow_lt_pow_left₀ 5
        (Real.rpow_nonneg (by norm_num) _) (by
          rw [← Real.rpow_natCast ((8 : ℝ) ^ (7 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
          norm_num)
      have hdenR : (7 / 5 - 1 : ℝ) * (1 / 8 : ℝ) ^ (7 / 5 : ℝ) =
          (2 / 5 : ℝ) / (8 : ℝ) ^ (7 / 5 : ℝ) := by rw [one_div, Real.inv_rpow (by norm_num)]; ring
      exact Real.log_lt_log (by norm_num) (by
        rw [Real.one_rpow, hdenR, div_div_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by norm_num)]
        linarith)
    rw [heq] at hs₁; linarith
  refine ⟨hpStar_eq ▸ hp_lo, hpStar_eq ▸ hp_hi, huStar_pos, ?_, hne, ?_⟩ <;> rwa [hpStar_eq]

/-- Negative vacuum-violation witness: when $u_R - u_L \ge 2 a_L / (\gamma - 1) + 2 a_R /
(\gamma - 1)$, no positive star pressure and no `ClassicalEulerRiemannFan1D` exist. -/
theorem not_nonempty_classicalEulerRiemannFan1D_vacuum_witness :
    let Uₗ := primToCons1D (7 / 5) 1 (-6) (5 / 7)
    let Uᵣ := primToCons1D (7 / 5) 1 6 (5 / 7)
    (¬ ∃ pStar > 0,
        eulerWaveOneVelocity (7 / 5) Uₗ pStar = eulerWaveThreeVelocity (7 / 5) Uᵣ pStar) ∧
      ¬ Nonempty (ClassicalEulerRiemannFan1D (7 / 5) Uₗ Uᵣ) := by
  intro Uₗ Uᵣ; have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hL : Uₗ ∈ eulerAdmissibleSet 1 :=
    (primToCons1D_mem_eulerAdmissibleSet_iff hγ).mpr ⟨by norm_num, by norm_num⟩
  have hR : Uᵣ ∈ eulerAdmissibleSet 1 :=
    (primToCons1D_mem_eulerAdmissibleSet_iff hγ).mpr ⟨by norm_num, by norm_num⟩
  have hviol : ¬ (velocityOfCons Uᵣ 0 - velocityOfCons Uₗ 0 <
      2 * eulerSoundSpeed (7 / 5) Uₗ / (7 / 5 - 1) +
        2 * eulerSoundSpeed (7 / 5) Uᵣ / (7 / 5 - 1)) := by
    rw [velocityOfCons_primToCons1D one_ne_zero, velocityOfCons_primToCons1D one_ne_zero,
      eulerSoundSpeed_primToCons1D hγ.ne' one_ne_zero,
      eulerSoundSpeed_primToCons1D hγ.ne' one_ne_zero]; norm_num
  refine ⟨?_, fun hfan ↦ hviol ((classicalEulerRiemannFan1D_nonempty_iff hγ).mp hfan).2.2⟩
  rintro ⟨pStar, hp, heq⟩
  exact hviol ((riemannInvariantThree_lt_riemannInvariantOne_iff (7 / 5) Uₗ Uᵣ).mp
    (riemannInvariantThree_lt_riemannInvariantOne_of_waveEq hγ hL hR hp heq))

end RiemannSolverWitnesses

end CompressibleEuler

end
