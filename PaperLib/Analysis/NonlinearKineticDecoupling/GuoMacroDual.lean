module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoMacro

/-!
# Macroscopic 13-Moment Dual Test Functions, Transport Pairings, and Torus Korn Inequality

1. Macroscopic dual test functions `dualZetaC`, `dualZetaB`, `dualZetaA` and their `qM` bounds,
   integrability, and `guoNuMem` membership.
2. Orthogonality of `dualZetaC` and `dualZetaB` to `guoBasis`, plus positivity of `kappaC`.
3. Exact transport identities for $\sum_k \langle v_k \partial_{x_k} (P H), \zeta \rangle_v$.
4. Torus integration by parts for `torusOnlyDeriv` and the trace-free torus Korn inequality for
   $d \ge 2$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section DualTestFunctions

/-- Dual test function $\zeta^{(c)}_i(v) = (\|v\|^2 - (d + 2)) v_i \sqrt{\mathcal{M}(v)}$
used to recover $\nabla_x c$. -/
noncomputable def dualZetaC (d : ℕ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖v‖ ^ 2 - ((d : ℝ) + 2)) * v i * Real.sqrt (standardMaxwellian d v)

/-- Dual test function
$\zeta^{(b)}_{ij}(v) = (v_i v_j - \delta_{ij} \|v\|^2 / d) \sqrt{\mathcal{M}(v)}$
used to recover the trace-free symmetric gradient of $b$. -/
noncomputable def dualZetaB (d : ℕ) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (v i * v j - (if i = j then 1 else 0) * (‖v‖ ^ 2 / (d : ℝ))) *
    Real.sqrt (standardMaxwellian d v)

/-- Dual test function $\zeta^{(a)}_i(v) = v_i \sqrt{\mathcal{M}(v)} = \psi_{i+1}(v)$
used to recover $\nabla_x (a + \sqrt{2/d}\, c)$. -/
noncomputable def dualZetaA (d : ℕ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoBasis d ⟨i.1 + 1, by omega⟩ v

@[simp]
lemma dualZetaA_eq {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    dualZetaA d i v = v i * Real.sqrt (standardMaxwellian d v) :=
  guoBasis_coord i v

lemma measurable_dualZetaC (d : ℕ) (i : Fin d) : Measurable (dualZetaC d i) :=
  ((((continuous_norm.pow 2).sub continuous_const).mul
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).mul
    (contDiff_sqrt_standardMaxwellian d).continuous).measurable

lemma measurable_dualZetaB (d : ℕ) (i j : Fin d) : Measurable (dualZetaB d i j) :=
  ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).sub
    (continuous_const.mul ((continuous_norm.pow 2).div_const _))).mul
    (contDiff_sqrt_standardMaxwellian d).continuous).measurable

lemma measurable_dualZetaA (d : ℕ) (i : Fin d) : Measurable (dualZetaA d i) :=
  measurable_guoBasis d ⟨i.1 + 1, by omega⟩

lemma dualZetaC_abs_le_qM (d : ℕ) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin d), |dualZetaC d i v| ≤ C * qM d v := by
  refine abs_le_qM_of_poly_sqrtM 3 ((d : ℝ) + 2) (by positivity) fun v ↦ ?_
  have hM : 0 ≤ Real.sqrt (standardMaxwellian d v) := (sqrt_standardMaxwellian_pos v).le
  dsimp only [dualZetaC]
  rw [abs_mul, abs_mul, abs_of_nonneg hM]
  have h1 : |‖v‖ ^ 2 - ((d : ℝ) + 2)| ≤ ((d : ℝ) + 2) * (1 + ‖v‖) ^ 2 := by
    have hs : |‖v‖ ^ 2 - ((d : ℝ) + 2)| ≤ ‖v‖ ^ 2 + ((d : ℝ) + 2) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)])
    nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) d]
  have h2 : |v i| ≤ 1 + ‖v‖ := (PiLp.norm_apply_le v i).trans (by linarith)
  calc |‖v‖ ^ 2 - ((d : ℝ) + 2)| * |v i| * Real.sqrt (standardMaxwellian d v)
      ≤ (((d : ℝ) + 2) * (1 + ‖v‖) ^ 2) * (1 + ‖v‖) *
          Real.sqrt (standardMaxwellian d v) := by gcongr
    _ = ((d : ℝ) + 2) * (1 + ‖v‖) ^ 3 * Real.sqrt (standardMaxwellian d v) := by ring

lemma dualZetaB_abs_le_qM (d : ℕ) (i j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin d), |dualZetaB d i j v| ≤ C * qM d v := by
  refine abs_le_qM_of_poly_sqrtM 2 2 (by norm_num) fun v ↦ ?_
  have hM : 0 ≤ Real.sqrt (standardMaxwellian d v) := (sqrt_standardMaxwellian_pos v).le
  dsimp only [dualZetaB]
  rw [abs_mul, abs_of_nonneg hM]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have hi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
  have hj : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
  have h1 : |v i * v j| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  have h2 : |(if i = j then (1 : ℝ) else 0) * (‖v‖ ^ 2 / (d : ℝ))| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul]
    have hc : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have hd1 : ‖v‖ ^ 2 / (d : ℝ) ≤ ‖v‖ ^ 2 := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · subst hd0; simp
      · have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        exact div_le_self (sq_nonneg _) hd_ge
    have hpos : 0 ≤ ‖v‖ ^ 2 / (d : ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hpos]
    calc |if i = j then (1 : ℝ) else 0| * (‖v‖ ^ 2 / (d : ℝ))
        ≤ 1 * ‖v‖ ^ 2 := mul_le_mul hc hd1 hpos zero_le_one
      _ = ‖v‖ ^ 2 := one_mul _
  calc |v i * v j - (if i = j then 1 else 0) * (‖v‖ ^ 2 / (d : ℝ))|
      ≤ |v i * v j| +
          |(if i = j then (1 : ℝ) else 0) * (‖v‖ ^ 2 / (d : ℝ))| := abs_sub _ _
    _ ≤ ‖v‖ ^ 2 + ‖v‖ ^ 2 := add_le_add h1 h2
    _ ≤ 2 * (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]

lemma dualZetaA_abs_le_qM (d : ℕ) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d), |dualZetaA d i v| ≤ C * qM d v :=
  guoBasis_abs_le_qM d ⟨i.1 + 1, by omega⟩

lemma integrable_abs_dualZetaC (d : ℕ) (i : Fin d) :
    Integrable (fun v ↦ |dualZetaC d i v|) volume :=
  let ⟨_, _, hbd⟩ := dualZetaC_abs_le_qM d i
  integrable_abs_of_le_qM (measurable_dualZetaC d i).aestronglyMeasurable hbd

lemma integrable_abs_dualZetaB (d : ℕ) (i j : Fin d) :
    Integrable (fun v ↦ |dualZetaB d i j v|) volume :=
  let ⟨_, _, hbd⟩ := dualZetaB_abs_le_qM d i j
  integrable_abs_of_le_qM (measurable_dualZetaB d i j).aestronglyMeasurable hbd

lemma integrable_abs_dualZetaA (d : ℕ) (i : Fin d) :
    Integrable (fun v ↦ |dualZetaA d i v|) volume :=
  let ⟨_, _, hbd⟩ := dualZetaA_abs_le_qM d i
  integrable_abs_of_le_qM (measurable_dualZetaA d i).aestronglyMeasurable hbd

lemma integrable_coord_mul_dualZetaC (d : ℕ) (k i : Fin d) :
    Integrable (fun v ↦ |v k * dualZetaC d i v|) volume :=
  let ⟨_, _, hbd⟩ := dualZetaC_abs_le_qM d i
  integrable_coord_mul_of_le_qM (measurable_dualZetaC d i).aestronglyMeasurable hbd k

lemma integrable_coord_mul_dualZetaB (d : ℕ) (k i j : Fin d) :
    Integrable (fun v ↦ |v k * dualZetaB d i j v|) volume :=
  let ⟨_, _, hbd⟩ := dualZetaB_abs_le_qM d i j
  integrable_coord_mul_of_le_qM (measurable_dualZetaB d i j).aestronglyMeasurable hbd k

lemma integrable_coord_mul_dualZetaA (d : ℕ) (k i : Fin d) :
    Integrable (fun v ↦ |v k * dualZetaA d i v|) volume :=
  let ⟨_, _, hbd⟩ := dualZetaA_abs_le_qM d i
  integrable_coord_mul_of_le_qM (measurable_dualZetaA d i).aestronglyMeasurable hbd k

lemma guoNuMem_dualZetaC {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (i : Fin d) :
    guoNuMem d γ b (dualZetaC d i) :=
  let ⟨_, _, hbd⟩ := dualZetaC_abs_le_qM d i
  guoNuMem_of_le_qM hd hγ₀ hγ₁ hb (measurable_dualZetaC d i).aestronglyMeasurable hbd

lemma guoNuMem_dualZetaB {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (i j : Fin d) :
    guoNuMem d γ b (dualZetaB d i j) :=
  let ⟨_, _, hbd⟩ := dualZetaB_abs_le_qM d i j
  guoNuMem_of_le_qM hd hγ₀ hγ₁ hb (measurable_dualZetaB d i j).aestronglyMeasurable hbd

lemma guoNuMem_dualZetaA {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (i : Fin d) :
    guoNuMem d γ b (dualZetaA d i) :=
  guoNuMem_guoBasis hd hγ₀ hγ₁ hb ⟨i.1 + 1, by omega⟩

end DualTestFunctions

section OrthogonalityAndMoments

lemma integral_guoBasis_mul_dualZetaC {d : ℕ} (j : Fin (d + 2)) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), guoBasis d j v * dualZetaC d i v) = 0 := by
  by_cases hj0 : j.1 = 0
  · have hj' : j = 0 := Fin.ext hj0
    subst hj'
    refine integral_eq_zero_of_flipCoord i fun v ↦ ?_
    have hM : standardMaxwellian d (flipCoordEquivMacro i v) = standardMaxwellian d v := by
      simp [standardMaxwellian_apply, globalMaxwellian_apply,
        (flipCoordEquivMacro i).norm_map]
    have hvi : (flipCoordEquivMacro i v) i = -v i := by
      change (if i = i then -v i else v i) = -v i; simp
    simp only [guoBasis_zero, dualZetaC, (flipCoordEquivMacro i).norm_map, hM, hvi]
    ring
  · by_cases hjd : j.1 ≤ d
    · let m : Fin d := ⟨j.1 - 1, by omega⟩
      have hj' : j = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
      rw [hj']
      by_cases hmi : m = i
      · subst hmi
        have heq : (fun v ↦ guoBasis d ⟨m.1 + 1, by omega⟩ v * dualZetaC d m v) =
            fun v ↦ v m ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v -
              ((d : ℝ) + 2) * (v m ^ 2 * standardMaxwellian d v) := funext fun v ↦ by
          have hM : Real.sqrt (standardMaxwellian d v) *
              Real.sqrt (standardMaxwellian d v) = standardMaxwellian d v :=
            Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
          rw [guoBasis_coord]
          dsimp only [dualZetaC]
          calc (v m * Real.sqrt (standardMaxwellian d v)) *
                ((‖v‖ ^ 2 - ((d : ℝ) + 2)) * v m * Real.sqrt (standardMaxwellian d v))
              = (v m ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2))) *
                  (Real.sqrt (standardMaxwellian d v) *
                    Real.sqrt (standardMaxwellian d v)) := by ring
            _ = _ := by rw [hM]; ring
        have hint1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            v m ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) volume :=
          integrable_poly_mul_standardMaxwellian 2 (C := 1)
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).measurable.pow_const 2).mul
              (continuous_norm.measurable.pow_const 2)) fun v ↦ by
            have h1 : v m ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [← sq_abs (v m)]
              exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v m) 2
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            calc v m ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
        have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            ((d : ℝ) + 2) * (v m ^ 2 * standardMaxwellian d v)) volume :=
          (integrable_poly_mul_standardMaxwellian 1 (C := 1)
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).measurable.pow_const
              2) fun v ↦ by
            have h1 : v m ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [← sq_abs (v m)]
              exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v m) 2
            rw [abs_of_nonneg (sq_nonneg _)]
            linarith).const_mul _
        rw [heq, integral_sub hint1 hint2, integral_coord_sq_norm_sq_standardMaxwellian,
          integral_const_mul]
        have hmm : (∫ v : EuclideanSpace ℝ (Fin d), v m ^ 2 * standardMaxwellian d v) = 1 := by
          simpa [sq] using integral_coord_mul_coord_standardMaxwellian d m m
        rw [hmm]; ring
      · refine integral_eq_zero_of_flipCoord i fun v ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro i v) = standardMaxwellian d v := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro i).norm_map]
        have hvi : (flipCoordEquivMacro i v) i = -v i := by
          change (if i = i then -v i else v i) = -v i; simp
        have hvm : (flipCoordEquivMacro i v) m = v m := by
          change (if m = i then -v m else v m) = v m; simp [hmi]
        simp only [guoBasis_coord, dualZetaC, (flipCoordEquivMacro i).norm_map, hM, hvi, hvm]
        ring
    · have hj_val : j.1 = d + 1 := by have := j.isLt; omega
      have hj' : j = ⟨d + 1, by omega⟩ := Fin.ext hj_val
      rw [hj']
      refine integral_eq_zero_of_flipCoord i fun v ↦ ?_
      have hM : standardMaxwellian d (flipCoordEquivMacro i v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply,
          (flipCoordEquivMacro i).norm_map]
      have hvi : (flipCoordEquivMacro i v) i = -v i := by
        change (if i = i then -v i else v i) = -v i; simp
      simp only [guoBasis_energy, dualZetaC, (flipCoordEquivMacro i).norm_map, hM, hvi]
      ring

lemma integral_guoBasis_mul_dualZetaB {d : ℕ} (hd : 2 ≤ d) (j : Fin (d + 2))
    (i m : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), guoBasis d j v * dualZetaB d i m v) = 0 := by
  by_cases hj0 : j.1 = 0
  · have hj' : j = 0 := Fin.ext hj0
    subst hj'
    by_cases him : i = m
    · subst him
      have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ guoBasis d 0 v * dualZetaB d i i v) =
          fun v ↦ v i ^ 2 * standardMaxwellian d v -
            (d : ℝ)⁻¹ * (‖v‖ ^ 2 * standardMaxwellian d v) := funext fun v ↦ by
        have hM : Real.sqrt (standardMaxwellian d v) *
            Real.sqrt (standardMaxwellian d v) = standardMaxwellian d v :=
          Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
        rw [guoBasis_zero]; dsimp only [dualZetaB]
        calc Real.sqrt (standardMaxwellian d v) *
              ((v i * v i - (if i = i then 1 else 0) * (‖v‖ ^ 2 / (d : ℝ))) *
                Real.sqrt (standardMaxwellian d v))
            = (v i ^ 2 - (d : ℝ)⁻¹ * ‖v‖ ^ 2) *
                (Real.sqrt (standardMaxwellian d v) *
                  Real.sqrt (standardMaxwellian d v)) := by simp; ring
          _ = _ := by rw [hM]; ring
      have hint1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          v i ^ 2 * standardMaxwellian d v) volume :=
        integrable_poly_mul_standardMaxwellian 1 (C := 1)
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const 2) fun v ↦ by
          have h1 : v i ^ 2 ≤ ‖v‖ ^ 2 := by
            rw [← sq_abs (v i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i) 2
          rw [abs_of_nonneg (sq_nonneg _)]; linarith
      have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (d : ℝ)⁻¹ * (‖v‖ ^ 2 * standardMaxwellian d v)) volume :=
        (integrable_poly_mul_standardMaxwellian 1 (C := 1)
          (continuous_norm.measurable.pow_const 2) fun v ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
      rw [heq, integral_sub hint1 hint2, integral_const_mul,
        integral_norm_sq_standardMaxwellian]
      have hii : (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * standardMaxwellian d v) = 1 := by
        simpa [sq] using integral_coord_mul_coord_standardMaxwellian d i i
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hii, inv_mul_cancel₀ hd0, sub_self]
    · refine integral_eq_zero_of_flipCoord i fun v ↦ ?_
      have hM : standardMaxwellian d (flipCoordEquivMacro i v) = standardMaxwellian d v := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply,
          (flipCoordEquivMacro i).norm_map]
      have hvi : (flipCoordEquivMacro i v) i = -v i := by
        change (if i = i then -v i else v i) = -v i; simp
      have hvm : (flipCoordEquivMacro i v) m = v m := by
        change (if m = i then -v m else v m) = v m; simp [Ne.symm him]
      simp only [guoBasis_zero, dualZetaB, (flipCoordEquivMacro i).norm_map, hM, hvi, hvm,
        him, ↓reduceIte]
      ring
  · by_cases hjd : j.1 ≤ d
    · let p : Fin d := ⟨j.1 - 1, by omega⟩
      have hj' : j = ⟨p.1 + 1, by omega⟩ := Fin.ext (by dsimp [p]; omega)
      rw [hj']
      let q : Fin d := if p = i then (if i = m then i else m) else if p = m then i else p
      have hodd : ∀ v : EuclideanSpace ℝ (Fin d),
          (guoBasis d ⟨p.1 + 1, by omega⟩ * dualZetaB d i m)
            (flipCoordEquivMacro q v) =
            -(guoBasis d ⟨p.1 + 1, by omega⟩ v * dualZetaB d i m v) := by
        intro v
        have hM : standardMaxwellian d (flipCoordEquivMacro q v) = standardMaxwellian d v := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro q).norm_map]
        have hcoord : ∀ a : Fin d, (flipCoordEquivMacro q v) a =
            (if q = a then -1 else 1) * v a := fun a ↦ by
          change (if a = q then -v a else v a) = _
          by_cases ha : a = q
          · subst ha; simp
          · have ha' : q ≠ a := Ne.symm ha
            simp [ha, ha']
        dsimp only [Pi.mul_apply, dualZetaB]
        rw [guoBasis_coord, guoBasis_coord, (flipCoordEquivMacro q).norm_map,
          hM, hcoord p, hcoord i, hcoord m]
        by_cases hpi : p = i
        · by_cases him : i = m
          · have hq : q = i := by simp [q, hpi, him]
            rw [hq, hpi, him]; simp only [↓reduceIte]; ring
          · have hq : q = m := by simp [q, hpi, him]
            have hmp : m ≠ p := by rw [hpi]; exact Ne.symm him
            rw [hq]; simp only [↓reduceIte, hmp, him, Ne.symm him]; ring
        · by_cases hpm : p = m
          · by_cases him : i = m
            · exact absurd (hpm.trans him.symm) hpi
            · have hmi : m ≠ i := Ne.symm him
              have hq : q = i := by simp only [q, hpm, hmi, ↓reduceIte]
              rw [hq]; simp only [↓reduceIte, Ne.symm hpi, him]; ring
          · have hq : q = p := by simp only [q, hpi, hpm, ↓reduceIte]
            rw [hq]; simp only [↓reduceIte, hpi, hpm]; ring
      exact integral_eq_zero_of_flipCoord q hodd
    · have hj_val : j.1 = d + 1 := by have := j.isLt; omega
      have hj' : j = ⟨d + 1, by omega⟩ := Fin.ext hj_val
      rw [hj']
      by_cases him : i = m
      · subst him
        have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
              guoBasis d ⟨d + 1, by omega⟩ v * dualZetaB d i i v) =
            fun v ↦ (Real.sqrt (2 * d))⁻¹ *
              ((v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v -
                  (d : ℝ) * (v i ^ 2 * standardMaxwellian d v)) -
                (d : ℝ)⁻¹ * (‖v‖ ^ 4 * standardMaxwellian d v -
                  (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v))) := funext fun v ↦ by
          have hM : Real.sqrt (standardMaxwellian d v) *
              Real.sqrt (standardMaxwellian d v) = standardMaxwellian d v :=
            Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
          rw [guoBasis_energy]; dsimp only [dualZetaB]
          simp only [↓reduceIte, one_mul]
          calc ((‖v‖ ^ 2 - d) / Real.sqrt (2 * d) * Real.sqrt (standardMaxwellian d v)) *
                ((v i * v i - ‖v‖ ^ 2 / d) * Real.sqrt (standardMaxwellian d v))
              = (Real.sqrt (2 * d))⁻¹ *
                  ((‖v‖ ^ 2 - d) * (v i ^ 2 - (d : ℝ)⁻¹ * ‖v‖ ^ 2)) *
                  (Real.sqrt (standardMaxwellian d v) *
                    Real.sqrt (standardMaxwellian d v)) := by ring
            _ = _ := by rw [hM]; ring
        have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) volume :=
          integrable_poly_mul_standardMaxwellian 2 (C := 1)
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const 2).mul
              (continuous_norm.measurable.pow_const 2)) fun v ↦ by
            have h : v i ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [← sq_abs (v i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i) 2
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            calc v i ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right h (sq_nonneg _)
              _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
        have h2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (d : ℝ) * (v i ^ 2 * standardMaxwellian d v)) volume :=
          (integrable_poly_mul_standardMaxwellian 1 (C := 1)
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.pow_const
              2) fun v ↦ by
            have h : v i ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [← sq_abs (v i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i) 2
            rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
        have h3 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            ‖v‖ ^ 4 * standardMaxwellian d v) volume :=
          integrable_poly_mul_standardMaxwellian 2 (C := 1)
            (continuous_norm.measurable.pow_const 4) fun v ↦ by
            rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
            nlinarith [sq_nonneg ‖v‖]
        have h4 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v)) volume :=
          (integrable_poly_mul_standardMaxwellian 1 (C := 1)
            (continuous_norm.measurable.pow_const 2) fun v ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
        have h12 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            v i ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v -
              (d : ℝ) * (v i ^ 2 * standardMaxwellian d v)) volume := h1.sub h2
        have h34 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (d : ℝ)⁻¹ * (‖v‖ ^ 4 * standardMaxwellian d v -
              (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v))) volume :=
          (h3.sub h4).const_mul _
        rw [heq, integral_const_mul, integral_sub h12 h34,
          integral_sub h1 h2, integral_const_mul, integral_const_mul,
          integral_sub h3 h4, integral_const_mul,
          integral_coord_sq_norm_sq_standardMaxwellian,
          integral_norm_pow_four_standardMaxwellian, integral_norm_sq_standardMaxwellian]
        have hii : (∫ v : EuclideanSpace ℝ (Fin d), v i ^ 2 * standardMaxwellian d v) = 1 := by
          simpa [sq] using integral_coord_mul_coord_standardMaxwellian d i i
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hii]; field_simp [hd0]; ring
      · refine integral_eq_zero_of_flipCoord i fun v ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro i v) = standardMaxwellian d v := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro i).norm_map]
        have hvi : (flipCoordEquivMacro i v) i = -v i := by
          change (if i = i then -v i else v i) = -v i; simp
        have hvm : (flipCoordEquivMacro i v) m = v m := by
          change (if m = i then -v m else v m) = v m; simp [Ne.symm him]
        simp only [guoBasis_energy, dualZetaB, (flipCoordEquivMacro i).norm_map, hM, hvi, hvm,
          him, ↓reduceIte]
        ring

lemma macroPairing_guoMacroProj_eq_zero_of_orthog {d : ℕ}
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v)
    (horth : ∀ j : Fin (d + 2), (∫ v, guoBasis d j v * ζ v) = 0)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    macroPairing d (fun y w ↦ guoMacroProj d (H y) w) ζ x = 0 := by
  rw [macroPairing_def]
  have hint_j : ∀ j : Fin (d + 2),
      Integrable (fun w ↦ (macroCoord d j H x * guoBasis d j w) * ζ w) volume := fun j ↦ by
    obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
    have hbase : Integrable
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (|macroCoord d j H x| * (Cj * C)) * qM d w)
        volume := by
      have h0 := (integrable_rpow_norm_qM d 0).const_mul (|macroCoord d j H x| * (Cj * C))
      simpa only [Real.rpow_zero, one_mul] using h0
    refine hbase.mono' (((measurable_guoBasis d j).aestronglyMeasurable.const_mul _).mul
      hζ_meas) (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hCj_nn : 0 ≤ Cj :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d j 0)).trans (hbj 0)) (qM_pos 0)
    have hC_nn : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hbd 0)) (qM_pos 0)
    have h1 : |macroCoord d j H x| * |guoBasis d j w| ≤
        |macroCoord d j H x| * (Cj * qM d w) :=
      mul_le_mul_of_nonneg_left (hbj w) (abs_nonneg _)
    have h2 : |macroCoord d j H x| * |guoBasis d j w| * |ζ w| ≤
        |macroCoord d j H x| * (Cj * qM d w) * (C * qM d w) :=
      mul_le_mul h1 (hbd w) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (mul_nonneg hCj_nn (qM_pos w).le))
    have hq_nn : 0 ≤ |macroCoord d j H x| * (Cj * C) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg hCj_nn hC_nn)
    calc |macroCoord d j H x| * |guoBasis d j w| * |ζ w|
        ≤ |macroCoord d j H x| * (Cj * qM d w) * (C * qM d w) := h2
      _ = (|macroCoord d j H x| * (Cj * C)) * (qM d w * qM d w) := by ring
      _ ≤ (|macroCoord d j H x| * (Cj * C)) * (1 * qM d w) := by
          refine mul_le_mul_of_nonneg_left ?_ hq_nn
          nlinarith [qM_pos w, qM_le_one w]
      _ = (|macroCoord d j H x| * (Cj * C)) * qM d w := by ring
  have heq : (fun w ↦ guoMacroProj d (H x) w * ζ w) =
      fun w ↦ ∑ j : Fin (d + 2), (macroCoord d j H x * guoBasis d j w) * ζ w := by
    ext w
    change (∑ j : Fin (d + 2), macroCoord d j H x * guoBasis d j w) * ζ w = _
    rw [Finset.sum_mul]
  rw [heq, integral_finset_sum_macro Finset.univ fun j _ ↦ hint_j j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hrew : (fun w ↦ (macroCoord d j H x * guoBasis d j w) * ζ w) =
      fun w ↦ macroCoord d j H x * (guoBasis d j w * ζ w) := funext fun w ↦ by ring
  rw [hrew, integral_const_mul, horth j, mul_zero]

lemma abs_macroPairing_le_of_orthog {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v)
    (horth : ∀ j : Fin (d + 2), (∫ v, guoBasis d j v * ζ v) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
        (x : UnitAddTorus (Fin d)),
        guoNuMem d γ b (H x) →
        |macroPairing d H ζ x| ≤
          K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w)) := by
  obtain ⟨ν₀, _, hν₀, _, hν_bd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hζ_l2 : Integrable (fun v ↦ (ζ v) ^ 2) volume := integrable_sq_of_le_qM hζ_meas hbd
  let K : ℝ := Real.sqrt (ν₀⁻¹ * ∫ v, (ζ v) ^ 2)
  refine ⟨K, Real.sqrt_nonneg _, fun H x hHx ↦ ?_⟩
  have hP_nu : guoNuMem d γ b (guoMacroProj d (H x)) := by
    have hsum : (guoMacroProj d (H x)) = fun v ↦
        ∑ j : Fin (d + 2), macroCoord d j H x * guoBasis d j v := rfl
    rw [hsum]
    suffices h : ∀ s : Finset (Fin (d + 2)),
        guoNuMem d γ b (fun v ↦ ∑ j ∈ s, macroCoord d j H x * guoBasis d j v) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨aestronglyMeasurable_zero, ?_⟩
      simp
    | insert j s hj ih =>
      have hj_base := guoNuMem_guoBasis hd hγ₀ hγ₁ hb j
      have hj_nu : guoNuMem d γ b (fun v ↦ macroCoord d j H x * guoBasis d j v) :=
        ⟨hj_base.1.const_mul _,
          (hj_base.2.const_mul ((macroCoord d j H x) ^ 2)).congr (.of_forall fun v ↦ by ring)⟩
      exact (hj_nu.add hd hγ₀ hγ₁ hb ih).congr
        (.of_forall fun v ↦ by simp [Finset.sum_insert hj])
  have hrem_nu : guoNuMem d γ b (fun w ↦ H x w - guoMacroProj d (H x) w) :=
    hHx.sub hd hγ₀ hγ₁ hb hP_nu
  have hζ_nu : guoNuMem d γ b ζ := guoNuMem_of_le_qM hd hγ₀ hγ₁ hb hζ_meas hbd
  have hHxζ_int : Integrable (fun w ↦ H x w * ζ w) volume :=
    hHx.integrable_mul hd hγ₀ hγ₁ hb hζ_nu
  have hPxζ_int : Integrable (fun w ↦ guoMacroProj d (H x) w * ζ w) volume :=
    hP_nu.integrable_mul hd hγ₀ hγ₁ hb hζ_nu
  have hsub_eq : macroPairing d H ζ x =
      ∫ w, (H x w - guoMacroProj d (H x) w) * ζ w := by
    rw [macroPairing_def]
    have h0 := macroPairing_guoMacroProj_eq_zero_of_orthog hζ_meas hbd horth H x
    rw [macroPairing_def] at h0
    have hsub : (fun w ↦ (H x w - guoMacroProj d (H x) w) * ζ w) =
        fun w ↦ H x w * ζ w - guoMacroProj d (H x) w * ζ w := funext fun w ↦ by ring
    rw [hsub, integral_sub hHxζ_int hPxζ_int, h0, sub_zero]
  rw [hsub_eq]
  have hrem_l2 : Integrable (fun w ↦ (H x w - guoMacroProj d (H x) w) ^ 2) volume :=
    hrem_nu.mem_l2 hd hγ₀ hγ₁ hb
  have hremζ_int : Integrable (fun w ↦ (H x w - guoMacroProj d (H x) w) * ζ w) volume :=
    hrem_nu.integrable_mul hd hγ₀ hγ₁ hb hζ_nu
  have hcs := integral_sq_mul_le hrem_l2 hζ_l2 hremζ_int
  have hν_le : ∫ w, (H x w - guoMacroProj d (H x) w) ^ 2 ≤
      ν₀⁻¹ * guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w) := by
    rw [guoNuNormSq_def, ← integral_const_mul]
    refine integral_mono hrem_l2 (hrem_nu.2.const_mul _) fun w ↦ ?_
    have hlow : ν₀ ≤ guoCollisionFreq d γ b w := by
      have hp : 1 ≤ (1 + ‖w‖) ^ γ :=
        Real.one_le_rpow (by linarith [norm_nonneg w]) hγ₀
      calc ν₀ = ν₀ * 1 := (mul_one _).symm
        _ ≤ ν₀ * (1 + ‖w‖) ^ γ := mul_le_mul_of_nonneg_left hp hν₀.le
        _ ≤ guoCollisionFreq d γ b w := (hν_bd w).1
    have hmul := mul_le_mul_of_nonneg_right hlow (sq_nonneg (H x w - guoMacroProj d (H x) w))
    calc (H x w - guoMacroProj d (H x) w) ^ 2
        = ν₀⁻¹ * (ν₀ * (H x w - guoMacroProj d (H x) w) ^ 2) := by
          field_simp [hν₀.ne']
      _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b w * (H x w - guoMacroProj d (H x) w) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hν₀.le)
  have hsq_le : (∫ w, (H x w - guoMacroProj d (H x) w) * ζ w) ^ 2 ≤
      (K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w))) ^ 2 := by
    have hgnn := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (fun w ↦ H x w - guoMacroProj d (H x) w)
    have hζnn : 0 ≤ ∫ v, (ζ v) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    calc (∫ w, (H x w - guoMacroProj d (H x) w) * ζ w) ^ 2
        ≤ (∫ w, (H x w - guoMacroProj d (H x) w) ^ 2) * ∫ v, (ζ v) ^ 2 := hcs
      _ ≤ (ν₀⁻¹ * guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w)) *
            ∫ v, (ζ v) ^ 2 := mul_le_mul_of_nonneg_right hν_le hζnn
      _ = (ν₀⁻¹ * ∫ v, (ζ v) ^ 2) *
            guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w) := by ring
      _ = (K * Real.sqrt
            (guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν₀.le) hζnn),
            Real.sq_sqrt hgnn]
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  calc Real.sqrt ((∫ w, (H x w - guoMacroProj d (H x) w) * ζ w) ^ 2)
      ≤ Real.sqrt
          ((K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w))) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ H x w - guoMacroProj d (H x) w)) :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Strictly positive macroscopic heat-flux constant
$\kappa_c(d) = \int v_0^2 \frac{\|v\|^2 - d}{\sqrt{2d}} (\|v\|^2 - (d+2)) \mathcal{M}(v)\,dv$. -/
noncomputable def kappaC (d : ℕ) : ℝ :=
  if hd : 0 < d then
    ∫ v : EuclideanSpace ℝ (Fin d),
      (v ⟨0, hd⟩) ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
        (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v
  else 0

lemma kappaC_eq_coord {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      v i ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
        (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v) = kappaC d := by
  have hd0 : 0 < d := by omega
  simp only [kappaC, hd0, ↓reduceDIte]
  let U := swapCoordEquivMacro i ⟨0, hd0⟩
  have hmp := measurePreserving_lie_macro U
  have heq : (fun v ↦ (U v) i ^ 2 * ((‖U v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
        (‖U v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d (U v)) =
      fun v ↦ (v ⟨0, hd0⟩) ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
        (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v := funext fun v ↦ by
    have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
      simp [standardMaxwellian_apply, globalMaxwellian_apply, U.norm_map]
    have hUi : (U v) i = v ⟨0, hd0⟩ := by
      change v (Equiv.swap i ⟨0, hd0⟩ i) = v ⟨0, hd0⟩; rw [Equiv.swap_apply_left]
    rw [hUi, U.norm_map, hM]
  rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
    (fun v ↦ v i ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
      (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v), heq]

lemma kappaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < kappaC d := by
  have hd0 : 0 < d := by omega
  simp only [kappaC, hd0, ↓reduceDIte]
  let i0 : Fin d := ⟨0, hd0⟩
  have hint_pos_fn : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v i0 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) *
        Real.sqrt (standardMaxwellian d v)) ^ 2) volume := by
    have heq_fn : (fun v : EuclideanSpace ℝ (Fin d) ↦
          (v i0 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * Real.sqrt (standardMaxwellian d v)) ^ 2) =
        fun v ↦ (v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) ^ 2) *
          standardMaxwellian d v := funext fun v ↦ by
      have hM : (Real.sqrt (standardMaxwellian d v)) ^ 2 = standardMaxwellian d v :=
        Real.sq_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
      calc (v i0 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * Real.sqrt (standardMaxwellian d v)) ^ 2
          = v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) ^ 2 *
              (Real.sqrt (standardMaxwellian d v)) ^ 2 := by ring
        _ = _ := by rw [hM]
    rw [heq_fn]
    refine integrable_poly_mul_standardMaxwellian 3 (C := ((d : ℝ) + 2) ^ 2)
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i0).measurable.pow_const 2).mul
        (((continuous_norm.pow 2).sub continuous_const).measurable.pow_const 2))
      fun v ↦ ?_
    have h1 : v i0 ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs (v i0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i0) 2
    have h2 : (‖v‖ ^ 2 - ((d : ℝ) + 2)) ^ 2 ≤
        ((d : ℝ) + 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 := by
      have ha : |‖v‖ ^ 2 - ((d : ℝ) + 2)| ≤ ((d : ℝ) + 2) * (1 + ‖v‖ ^ 2) := by
        have hs := (abs_sub (‖v‖ ^ 2) ((d : ℝ) + 2)).trans
          (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)])
        nlinarith [sq_nonneg ‖v‖, Nat.cast_nonneg (α := ℝ) d]
      rw [← sq_abs (‖v‖ ^ 2 - ((d : ℝ) + 2))]
      calc |‖v‖ ^ 2 - ((d : ℝ) + 2)| ^ 2
          ≤ (((d : ℝ) + 2) * (1 + ‖v‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = ((d : ℝ) + 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    calc v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) ^ 2
        ≤ ‖v‖ ^ 2 * (((d : ℝ) + 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ ≤ (1 + ‖v‖ ^ 2) *
            (((d : ℝ) + 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2) := by gcongr; linarith
      _ = ((d : ℝ) + 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 3 := by ring
  have hint_orth : (∫ v : EuclideanSpace ℝ (Fin d),
      v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v) = 0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
          v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v) =
        fun v ↦ v i0 ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v -
          ((d : ℝ) + 2) * (v i0 ^ 2 * standardMaxwellian d v) := funext fun v ↦ by ring
    have ha : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        v i0 ^ 2 * ‖v‖ ^ 2 * standardMaxwellian d v) volume :=
      integrable_poly_mul_standardMaxwellian 2 (C := 1)
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i0).measurable.pow_const 2).mul
          (continuous_norm.measurable.pow_const 2)) fun v ↦ by
        have h1 : v i0 ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [← sq_abs (v i0)]
          exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i0) 2
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        calc v i0 ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    have hb0 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ((d : ℝ) + 2) * (v i0 ^ 2 * standardMaxwellian d v)) volume :=
      (integrable_poly_mul_standardMaxwellian 1 (C := 1)
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i0).measurable.pow_const 2) fun v ↦ by
        have h1 : v i0 ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [← sq_abs (v i0)]
          exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i0) 2
        rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
    rw [heq, integral_sub ha hb0, integral_coord_sq_norm_sq_standardMaxwellian,
      integral_const_mul]
    have hii : (∫ v : EuclideanSpace ℝ (Fin d), v i0 ^ 2 * standardMaxwellian d v) = 1 := by
      simpa [sq] using integral_coord_mul_coord_standardMaxwellian d i0 i0
    rw [hii]; ring
  have hrewrite : (∫ v : EuclideanSpace ℝ (Fin d),
        v i0 ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
          (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v) =
      (Real.sqrt (2 * (d : ℝ)))⁻¹ *
        ∫ v : EuclideanSpace ℝ (Fin d),
          (v i0 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * Real.sqrt (standardMaxwellian d v)) ^ 2 := by
    have heq_f : (fun v : EuclideanSpace ℝ (Fin d) ↦
          v i0 ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
            (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v) =
        fun v ↦ (Real.sqrt (2 * (d : ℝ)))⁻¹ *
          ((v i0 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * Real.sqrt (standardMaxwellian d v)) ^ 2 +
            2 * (v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v)) := by
      ext v
      have hM : (Real.sqrt (standardMaxwellian d v)) ^ 2 = standardMaxwellian d v :=
        Real.sq_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
      calc v i0 ^ 2 * ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
            (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v
          = (Real.sqrt (2 * (d : ℝ)))⁻¹ *
              (v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) ^ 2 * standardMaxwellian d v +
                2 * (v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v)) := by
            ring
        _ = _ := by rw [mul_pow, mul_pow, hM]
    have ha' : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        2 * (v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * standardMaxwellian d v)) volume := by
      refine (integrable_poly_mul_standardMaxwellian 2 (C := (d : ℝ) + 2)
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i0).measurable.pow_const 2).mul
          ((continuous_norm.pow 2).sub continuous_const).measurable) fun v ↦ ?_).const_mul 2
      have h1 : v i0 ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs (v i0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v i0) 2
      have ha : |‖v‖ ^ 2 - ((d : ℝ) + 2)| ≤ ‖v‖ ^ 2 + ((d : ℝ) + 2) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)])
      change |v i0 ^ 2 * (‖v‖ ^ 2 - ((d : ℝ) + 2))| ≤
        ((d : ℝ) + 2) * (1 + ‖v‖ ^ 2) ^ 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hsub1 : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
      have hsub2 : ‖v‖ ^ 2 + ((d : ℝ) + 2) ≤ ((d : ℝ) + 2) * (1 + ‖v‖ ^ 2) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith [sq_nonneg ‖v‖]
      calc v i0 ^ 2 * |‖v‖ ^ 2 - ((d : ℝ) + 2)|
          ≤ ‖v‖ ^ 2 * (‖v‖ ^ 2 + ((d : ℝ) + 2)) :=
            mul_le_mul h1 ha (abs_nonneg _) (sq_nonneg _)
        _ ≤ (1 + ‖v‖ ^ 2) * (((d : ℝ) + 2) * (1 + ‖v‖ ^ 2)) :=
            mul_le_mul hsub1 hsub2 (by positivity) (by positivity)
        _ = ((d : ℝ) + 2) * (1 + ‖v‖ ^ 2) ^ 2 := by ring
    rw [heq_f, integral_const_mul, integral_add hint_pos_fn ha', integral_const_mul, hint_orth]
    ring
  rw [hrewrite]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (v i0 * (‖v‖ ^ 2 - ((d : ℝ) + 2)) * Real.sqrt (standardMaxwellian d v)) ^ 2
  have hf_cont : Continuous f :=
    Continuous.pow (Continuous.mul (Continuous.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i0)
      ((continuous_norm.pow 2).sub continuous_const))
      (contDiff_sqrt_standardMaxwellian d).continuous) 2
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have hf_v0 : 0 < f v₀ := by
    have hv0_i : v₀ i0 = 1 := by simp [v₀]
    have hv0_n : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    have hne : (1 : ℝ) - ((d : ℝ) + 2) ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hM : Real.sqrt (standardMaxwellian d v₀) ≠ 0 := (sqrt_standardMaxwellian_pos v₀).ne'
    dsimp only [f]; rw [hv0_i, hv0_n, one_pow]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hne) hM)
  rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun v ↦ sq_nonneg _) hint_pos_fn]
  exact (isOpen_ne_fun hf_cont continuous_const).measure_pos volume ⟨v₀, hf_v0.ne'⟩

end OrthogonalityAndMoments

section TransportPairings

private lemma integrable_coord_guoBasis_mul_of_le_qM {d : ℕ} (c : ℝ)
    (k : Fin d) (l : Fin (d + 2)) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {Cζ : ℝ}
    (hζ_bd : ∀ w, |ζ w| ≤ Cζ * qM d w) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (c * (w k * guoBasis d l w)) * ζ w) volume := by
  obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
  have hCl_nn : 0 ≤ Cl :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
  have hCζ_nn : 0 ≤ Cζ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hζ_bd 0)) (qM_pos 0)
  have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (|c| * (Cl * Cζ)) * ((1 + ‖w‖ ^ 2) ^ (1 : ℝ) * qM d w)) volume :=
    (integrable_rpow_norm_qM d 1).const_mul _
  have hm : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (c * (w k * guoBasis d l w)) * ζ w) volume :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
      (measurable_guoBasis d l).aestronglyMeasurable).const_mul _).mul hζ_meas)
  refine hbase.mono' hm (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hwk : |w k| ≤ (1 + ‖w‖ ^ 2) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (PiLp.norm_apply_le w k).trans (by nlinarith [sq_nonneg (‖w‖ - 1)])
  have h1 : |w k| * |guoBasis d l w| ≤ (1 + ‖w‖ ^ 2) ^ (1 : ℝ) * (Cl * qM d w) :=
    mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity)
  have h2 : |c| * (|w k| * |guoBasis d l w|) * |ζ w| ≤
      |c| * ((1 + ‖w‖ ^ 2) ^ (1 : ℝ) * (Cl * qM d w)) * (Cζ * qM d w) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (hζ_bd w) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hCl_nn (qM_pos w).le)))
  have hq_nn : 0 ≤ (|c| * (Cl * Cζ)) * (1 + ‖w‖ ^ 2) ^ (1 : ℝ) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hCl_nn hCζ_nn)) (by positivity)
  calc |c| * (|w k| * |guoBasis d l w|) * |ζ w|
      ≤ |c| * ((1 + ‖w‖ ^ 2) ^ (1 : ℝ) * (Cl * qM d w)) * (Cζ * qM d w) := h2
    _ = (|c| * (Cl * Cζ)) * (1 + ‖w‖ ^ 2) ^ (1 : ℝ) * (qM d w * qM d w) := by ring
    _ ≤ (|c| * (Cl * Cζ)) * (1 + ‖w‖ ^ 2) ^ (1 : ℝ) * (1 * qM d w) := by
        refine mul_le_mul_of_nonneg_left ?_ hq_nn
        nlinarith [qM_pos w, qM_le_one w]
    _ = _ := by ring

lemma sum_macroPairing_coord_guoMacroProj_dualZetaC {d : ℕ} (hd : 2 ≤ d)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 1 H)
    (i : Fin d) (x : UnitAddTorus (Fin d)) :
    (∑ k : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
        w k * guoMacroProj d (torusDeriv k H x) w * dualZetaC d i w) =
      kappaC d * torusOnlyDeriv i (macroC d H) x := by
  have hcoord : ∀ (k : Fin d) (j : Fin (d + 2)),
      (∫ w : EuclideanSpace ℝ (Fin d), w k * guoBasis d j w * dualZetaC d i w) =
        if j = ⟨d + 1, by omega⟩ ∧ k = i then kappaC d else 0 := fun k j ↦ by
    by_cases hj0 : j.1 = 0
    · have hj' : j = 0 := Fin.ext hj0
      subst hj'
      have hjne : ¬ ((0 : Fin (d + 2)) = ⟨d + 1, by omega⟩ ∧ k = i) := fun h ↦ by
        have := congrArg Fin.val h.1; simp at this
      simp only [hjne, ↓reduceIte]
      by_cases hki : k = i
      · subst hki
        have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
              w k * guoBasis d 0 w * dualZetaC d k w) =
            fun w ↦ w k ^ 2 * ‖w‖ ^ 2 * standardMaxwellian d w -
              ((d : ℝ) + 2) * (w k ^ 2 * standardMaxwellian d w) := funext fun w ↦ by
          have hM : Real.sqrt (standardMaxwellian d w) *
              Real.sqrt (standardMaxwellian d w) = standardMaxwellian d w :=
            Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
          rw [guoBasis_zero]; dsimp only [dualZetaC]
          calc w k * Real.sqrt (standardMaxwellian d w) *
                ((‖w‖ ^ 2 - ((d : ℝ) + 2)) * w k * Real.sqrt (standardMaxwellian d w))
              = (w k ^ 2 * (‖w‖ ^ 2 - ((d : ℝ) + 2))) *
                  (Real.sqrt (standardMaxwellian d w) *
                    Real.sqrt (standardMaxwellian d w)) := by ring
            _ = _ := by rw [hM]; ring
        have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            w k ^ 2 * ‖w‖ ^ 2 * standardMaxwellian d w) volume :=
          integrable_poly_mul_standardMaxwellian 2 (C := 1)
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.pow_const 2).mul
              (continuous_norm.measurable.pow_const 2)) fun w ↦ by
            have h : w k ^ 2 ≤ ‖w‖ ^ 2 := by
              rw [← sq_abs (w k)]
              exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le w k) 2
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            calc w k ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right h (sq_nonneg _)
              _ ≤ 1 * (1 + ‖w‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖w‖]
        have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            ((d : ℝ) + 2) * (w k ^ 2 * standardMaxwellian d w)) volume :=
          (integrable_poly_mul_standardMaxwellian 1 (C := 1)
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.pow_const
              2) fun w ↦ by
            have h : w k ^ 2 ≤ ‖w‖ ^ 2 := by
              rw [← sq_abs (w k)]
              exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le w k) 2
            rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
        rw [heq, integral_sub h1 h2, integral_coord_sq_norm_sq_standardMaxwellian,
          integral_const_mul]
        have hkk : (∫ w : EuclideanSpace ℝ (Fin d), w k ^ 2 * standardMaxwellian d w) = 1 := by
          simpa [sq] using integral_coord_mul_coord_standardMaxwellian d k k
        rw [hkk]; ring
      · refine integral_eq_zero_of_flipCoord i fun w ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro i w) = standardMaxwellian d w := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro i).norm_map]
        have hwi : (flipCoordEquivMacro i w) i = -w i := by
          change (if i = i then -w i else w i) = -w i; simp
        have hwk : (flipCoordEquivMacro i w) k = w k := by
          change (if k = i then -w k else w k) = w k; simp [hki]
        simp only [guoBasis_zero, dualZetaC, (flipCoordEquivMacro i).norm_map, hM, hwi, hwk]
        ring
    · by_cases hjd : j.1 ≤ d
      · let m : Fin d := ⟨j.1 - 1, by omega⟩
        have hj' : j = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [hj']
        have hjne : ¬ ((⟨m.1 + 1, by omega⟩ : Fin (d + 2)) =
            ⟨d + 1, by omega⟩ ∧ k = i) :=
          fun h ↦ by have := congrArg Fin.val h.1; simp at this; omega
        simp only [hjne, ↓reduceIte]
        let q : Fin d := if k = m then i else if k = i then m else if m = i then k else i
        refine integral_eq_zero_of_flipCoord q fun w ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro q w) = standardMaxwellian d w := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro q).norm_map]
        have hcoord : ∀ a : Fin d, (flipCoordEquivMacro q w) a =
            (if q = a then -1 else 1) * w a := fun a ↦ by
          change (if a = q then -w a else w a) = _
          by_cases ha : a = q
          · subst ha; simp
          · have ha' : q ≠ a := Ne.symm ha; simp [ha, ha']
        simp only [guoBasis_coord, dualZetaC, (flipCoordEquivMacro q).norm_map, hM,
          hcoord k, hcoord m, hcoord i]
        have hik : i = k ↔ k = i := eq_comm
        have him : i = m ↔ m = i := eq_comm
        by_cases hkm : k = m <;> by_cases hki : k = i <;> by_cases hmi : m = i
        · simp only [q, hkm, hmi, ↓reduceIte]; ring
        · exact absurd (hkm.symm.trans hki) hmi
        · exact absurd (hkm.trans hmi) hki
        · simp only [q, hkm, hmi, him, ↓reduceIte]; ring
        · exact absurd (hki.trans hmi.symm) hkm
        · simp only [q, hki, hmi, him, ↓reduceIte]; ring
        · simp only [q, hki, hmi, ↓reduceIte]; ring
        · simp only [q, hkm, hki, hmi, hik, him, ↓reduceIte]; ring
      · have hj_val : j.1 = d + 1 := by have := j.isLt; omega
        have hj' : j = ⟨d + 1, by omega⟩ := Fin.ext hj_val
        rw [hj']
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, and_self]
          rw [← kappaC_eq_coord hd k]
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          have hM : Real.sqrt (standardMaxwellian d w) *
              Real.sqrt (standardMaxwellian d w) = standardMaxwellian d w :=
            Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
          dsimp only
          rw [guoBasis_energy]; dsimp only [dualZetaC]
          calc w k * ((‖w‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ)) *
                Real.sqrt (standardMaxwellian d w)) *
                ((‖w‖ ^ 2 - ((d : ℝ) + 2)) * w k * Real.sqrt (standardMaxwellian d w))
              = (w k ^ 2 * ((‖w‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
                  (‖w‖ ^ 2 - ((d : ℝ) + 2))) *
                  (Real.sqrt (standardMaxwellian d w) *
                    Real.sqrt (standardMaxwellian d w)) := by ring
            _ = _ := by rw [hM]
        · simp only [hki, and_false, ↓reduceIte]
          refine integral_eq_zero_of_flipCoord i fun w ↦ ?_
          have hM : standardMaxwellian d (flipCoordEquivMacro i w) = standardMaxwellian d w := by
            simp [standardMaxwellian_apply, globalMaxwellian_apply,
              (flipCoordEquivMacro i).norm_map]
          have hwi : (flipCoordEquivMacro i w) i = -w i := by
            change (if i = i then -w i else w i) = -w i; simp
          have hwk : (flipCoordEquivMacro i w) k = w k := by
            change (if k = i then -w k else w k) = w k; simp [hki]
          simp only [guoBasis_energy, dualZetaC, (flipCoordEquivMacro i).norm_map, hM,
            hwi, hwk]
          ring
  obtain ⟨Cζ, hCζ_nn, hζ_bd⟩ := dualZetaC_abs_le_qM d i
  have hterm_int : ∀ (k : Fin d) (j : Fin (d + 2)),
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (macroCoord d j (torusDeriv k H) x * (w k * guoBasis d j w)) *
          dualZetaC d i w) volume := fun k j ↦
    integrable_coord_guoBasis_mul_of_le_qM _ k j
      (measurable_dualZetaC d i).aestronglyMeasurable hζ_bd
  have hsum_k : ∀ k : Fin d,
      (∫ w : EuclideanSpace ℝ (Fin d),
        w k * guoMacroProj d (torusDeriv k H x) w * dualZetaC d i w) =
      if k = i then kappaC d * macroC d (torusDeriv k H) x else 0 := fun k ↦ by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
          w k * guoMacroProj d (torusDeriv k H x) w * dualZetaC d i w) =
        fun w ↦ ∑ j : Fin (d + 2),
          (macroCoord d j (torusDeriv k H) x * (w k * guoBasis d j w)) *
            dualZetaC d i w := by
      ext w
      change w k * (∑ j : Fin (d + 2),
          macroCoord d j (torusDeriv k H) x * guoBasis d j w) * dualZetaC d i w = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, integral_finset_sum_macro Finset.univ fun j _ ↦ hterm_int k j]
    have hterm : ∀ j : Fin (d + 2),
        (∫ w : EuclideanSpace ℝ (Fin d),
          (macroCoord d j (torusDeriv k H) x * (w k * guoBasis d j w)) *
            dualZetaC d i w) =
          macroCoord d j (torusDeriv k H) x *
            (if j = ⟨d + 1, by omega⟩ ∧ k = i then kappaC d else 0) := fun j ↦ by
      have hr : (fun w ↦ (macroCoord d j (torusDeriv k H) x * (w k * guoBasis d j w)) *
            dualZetaC d i w) =
          fun w ↦ macroCoord d j (torusDeriv k H) x *
            (w k * guoBasis d j w * dualZetaC d i w) := funext fun w ↦ by ring
      rw [hr, integral_const_mul, hcoord k j]
    simp_rw [hterm]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      change macroC d (torusDeriv k H) x * kappaC d = kappaC d * macroC d (torusDeriv k H) x
      ring
    · simp [hki]
  simp_rw [hsum_k]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hmc : macroC d (torusDeriv i H) x = torusOnlyDeriv i (macroC d H) x := by
    have hmp := (macroPairing_contDiff_one hh
      (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
       integrable_abs_of_le_qM (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
         hbd)).2 i x
    exact hmp.symm
  rw [hmc]

lemma sum_macroPairing_coord_guoMacroProj_dualZetaB {d : ℕ} (hd : 2 ≤ d)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 1 H)
    (i j : Fin d) (x : UnitAddTorus (Fin d)) :
    (∑ k : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
        w k * guoMacroProj d (torusDeriv k H x) w * dualZetaB d i j w) =
      torusOnlyDeriv i (macroB d H j) x + torusOnlyDeriv j (macroB d H i) x -
        (if i = j then (2 / (d : ℝ)) *
          ∑ k : Fin d, torusOnlyDeriv k (macroB d H k) x else 0) := by
  have hcoord : ∀ (k : Fin d) (l : Fin (d + 2)),
      (∫ w : EuclideanSpace ℝ (Fin d), w k * guoBasis d l w * dualZetaB d i j w) =
        if hl0 : l.1 = 0 then 0
        else if hld : l.1 ≤ d then
          let m : Fin d := ⟨l.1 - 1, by omega⟩
          (if k = i ∧ m = j then 1 else 0) + (if k = j ∧ m = i then 1 else 0) -
            (if i = j ∧ k = m then (2 / (d : ℝ)) else 0)
        else 0 := fun k l ↦ by
    by_cases hl0 : l.1 = 0
    · obtain rfl : l = 0 := Fin.ext hl0
      simp only [Fin.val_zero, ↓reduceDIte]
      let q : Fin d := if k = i then j else if k = j then i else k
      refine integral_eq_zero_of_flipCoord q fun w ↦ ?_
      have hM : standardMaxwellian d (flipCoordEquivMacro q w) = standardMaxwellian d w := by
        simp [standardMaxwellian_apply, globalMaxwellian_apply,
          (flipCoordEquivMacro q).norm_map]
      have hcoord_w : ∀ a : Fin d, (flipCoordEquivMacro q w) a =
          (if q = a then -1 else 1) * w a := fun a ↦ by
        change (if a = q then -w a else w a) = _
        by_cases ha : a = q
        · subst ha; simp
        · have ha' : q ≠ a := Ne.symm ha; simp [ha, ha']
      simp only [guoBasis_zero, dualZetaB, (flipCoordEquivMacro q).norm_map, hM,
        hcoord_w k, hcoord_w i, hcoord_w j]
      by_cases hki : k = i
      · by_cases hkj : k = j
        · by_cases hij : i = j
          · have hq : q = j := by simp [q, hki]
            rw [hq, hki, hij]; simp only [↓reduceIte]; ring
          · exact absurd (hki.symm.trans hkj) hij
        · by_cases hij : i = j
          · exact absurd (hki.trans hij) hkj
          · have hq : q = j := by simp [q, hki]
            rw [hq, hki]; simp only [↓reduceIte, hij, Ne.symm hij]; ring
      · by_cases hkj : k = j
        · by_cases hij : i = j
          · exact absurd (hkj.trans hij.symm) hki
          · have hq : q = i := by simp [q, hkj]
            rw [hq, hkj]; simp only [↓reduceIte, hij]; ring
        · by_cases hij : i = j
          · have hq : q = k := by simp [q, hki, hkj]
            rw [hq, hij]; simp only [↓reduceIte, hkj]; ring
          · have hq : q = k := by simp [q, hki, hkj]
            rw [hq]; simp only [↓reduceIte, hki, hkj, hij]; ring
    · by_cases hld : l.1 ≤ d
      · let m : Fin d := ⟨l.1 - 1, by omega⟩
        have hl' : l = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [hl']
        have hm0 : (⟨m.1 + 1, by omega⟩ : Fin (d + 2)).1 ≠ 0 := by simp
        have hmd : (⟨m.1 + 1, by omega⟩ : Fin (d + 2)).1 ≤ d := by simp
        have hm_val : (⟨(⟨m.1 + 1, by omega⟩ : Fin (d + 2)).1 - 1, by omega⟩ : Fin d) = m :=
          Fin.ext (by simp)
        simp only [hm0, ↓reduceDIte, hmd, hm_val]
        have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
              w k * guoBasis d ⟨m.1 + 1, by omega⟩ w * dualZetaB d i j w) =
            fun w ↦ w k * w m * w i * w j * standardMaxwellian d w -
              (if i = j then (1 : ℝ) else 0) * (d : ℝ)⁻¹ *
                (w k * w m * ‖w‖ ^ 2 * standardMaxwellian d w) := funext fun w ↦ by
          have hM : Real.sqrt (standardMaxwellian d w) *
              Real.sqrt (standardMaxwellian d w) = standardMaxwellian d w :=
            Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
          rw [guoBasis_coord]; dsimp only [dualZetaB]
          calc w k * (w m * Real.sqrt (standardMaxwellian d w)) *
                ((w i * w j - (if i = j then 1 else 0) * (‖w‖ ^ 2 / (d : ℝ))) *
                  Real.sqrt (standardMaxwellian d w))
              = (w k * w m * w i * w j -
                  (if i = j then (1 : ℝ) else 0) * (d : ℝ)⁻¹ * (w k * w m * ‖w‖ ^ 2)) *
                  (Real.sqrt (standardMaxwellian d w) *
                    Real.sqrt (standardMaxwellian d w)) := by ring
            _ = _ := by rw [hM]; ring
        have hint1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            w k * w m * w i * w j * standardMaxwellian d w) volume :=
          integrable_poly_mul_standardMaxwellian 2 (C := 1)
            ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.mul
              (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).measurable).mul
              (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).mul
              (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable) fun w ↦ by
            have hk : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
            have hm : |w m| ≤ ‖w‖ := PiLp.norm_apply_le w m
            have hi : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i
            have hj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
            rw [abs_mul, abs_mul, abs_mul]
            calc |w k| * |w m| * |w i| * |w j|
                ≤ ‖w‖ * ‖w‖ * ‖w‖ * ‖w‖ := by gcongr
              _ ≤ 1 * (1 + ‖w‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖w‖]
        have hint2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            (if i = j then (1 : ℝ) else 0) * (d : ℝ)⁻¹ *
              (w k * w m * ‖w‖ ^ 2 * standardMaxwellian d w)) volume :=
          (integrable_poly_mul_standardMaxwellian 2 (C := 1)
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.mul
              (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).measurable).mul
              (continuous_norm.measurable.pow_const 2)) fun w ↦ by
            have hk : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
            have hm : |w m| ≤ ‖w‖ := PiLp.norm_apply_le w m
            change |w k * w m * ‖w‖ ^ 2| ≤ 1 * (1 + ‖w‖ ^ 2) ^ 2
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
            calc |w k| * |w m| * ‖w‖ ^ 2 ≤ ‖w‖ * ‖w‖ * ‖w‖ ^ 2 := by gcongr
              _ ≤ 1 * (1 + ‖w‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖w‖]).const_mul _
        have hkm_norm : (∫ w : EuclideanSpace ℝ (Fin d),
            w k * w m * ‖w‖ ^ 2 * standardMaxwellian d w) =
            if k = m then (d : ℝ) + 2 else 0 := by
          by_cases hkm : k = m
          · subst hkm
            simp only [↓reduceIte]
            have heq_sq : (fun w : EuclideanSpace ℝ (Fin d) ↦
                w m * w m * ‖w‖ ^ 2 * standardMaxwellian d w) =
                fun w ↦ w m ^ 2 * ‖w‖ ^ 2 * standardMaxwellian d w := funext fun w ↦ by ring
            rw [heq_sq, integral_coord_sq_norm_sq_standardMaxwellian]
          · simp only [hkm, ↓reduceIte]
            refine integral_eq_zero_of_flipCoord k fun w ↦ ?_
            have hM : standardMaxwellian d (flipCoordEquivMacro k w) = standardMaxwellian d w := by
              simp [standardMaxwellian_apply, globalMaxwellian_apply,
                (flipCoordEquivMacro k).norm_map]
            have hwk : (flipCoordEquivMacro k w) k = -w k := by
              change (if k = k then -w k else w k) = -w k; simp
            have hwm : (flipCoordEquivMacro k w) m = w m := by
              change (if m = k then -w m else w m) = w m; simp [Ne.symm hkm]
            rw [(flipCoordEquivMacro k).norm_map, hM, hwk, hwm]; ring
        rw [heq, integral_sub hint1 hint2, integral_four_coords_standardMaxwellian hd k m i j,
          integral_const_mul, hkm_norm]
        have hd_ne : (d : ℝ) ≠ 0 := by
          have : 0 < d := by omega
          exact Nat.cast_ne_zero.mpr this.ne'
        by_cases hkm : k = m <;> by_cases hij : i = j
        · subst hkm; subst hij
          simp only [↓reduceIte, true_and]
          field_simp [hd_ne]; ring
        · simp [hkm, hij]
        · simp [hkm, hij]
        · simp [hkm, hij]
      · have hl_val : l.1 = d + 1 := by have := l.isLt; omega
        have hl' : l = ⟨d + 1, by omega⟩ := Fin.ext hl_val
        rw [hl']
        have hd0 : (⟨d + 1, by omega⟩ : Fin (d + 2)).1 ≠ 0 := by simp
        have hdd : ¬ ((⟨d + 1, by omega⟩ : Fin (d + 2)).1 ≤ d) := by simp
        simp only [hd0, ↓reduceDIte, hdd]
        let q : Fin d := if i = j then k else if k = i then j else i
        refine integral_eq_zero_of_flipCoord q fun w ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro q w) = standardMaxwellian d w := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro q).norm_map]
        have hcoord_w : ∀ a : Fin d, (flipCoordEquivMacro q w) a =
            (if q = a then -1 else 1) * w a := fun a ↦ by
          change (if a = q then -w a else w a) = _
          by_cases ha : a = q
          · subst ha; simp
          · have ha' : q ≠ a := Ne.symm ha; simp [ha, ha']
        simp only [guoBasis_energy, dualZetaB, (flipCoordEquivMacro q).norm_map, hM,
          hcoord_w k, hcoord_w i, hcoord_w j]
        by_cases hij : i = j
        · have hqk : q = k := by simp [q, hij]
          rw [hqk, hij]
          by_cases hkj : k = j
          · rw [hkj]; simp only [↓reduceIte]; ring
          · simp only [↓reduceIte, hkj]; ring
        · by_cases hki : k = i
          · have hqj : q = j := by simp [q, hij, hki]
            have hjk : j ≠ k := by rw [hki]; exact Ne.symm hij
            rw [hqj]
            simp only [↓reduceIte, hjk, hij, Ne.symm hij]; ring
          · have hqi : q = i := by simp [q, hij, hki]
            have hik : i ≠ k := Ne.symm hki
            rw [hqi]
            simp only [↓reduceIte, hik, hij]; ring
  obtain ⟨Cζ, _, hζ_bd⟩ := dualZetaB_abs_le_qM d i j
  have hterm_int : ∀ (k : Fin d) (l : Fin (d + 2)),
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
          dualZetaB d i j w) volume := fun k l ↦
    integrable_coord_guoBasis_mul_of_le_qM _ k l
      (measurable_dualZetaB d i j).aestronglyMeasurable hζ_bd
  have hsum_k : ∀ k : Fin d,
      (∫ w : EuclideanSpace ℝ (Fin d),
        w k * guoMacroProj d (torusDeriv k H x) w * dualZetaB d i j w) =
      (if k = i then macroB d (torusDeriv k H) j x else 0) +
      (if k = j then macroB d (torusDeriv k H) i x else 0) -
      (if i = j then (2 / (d : ℝ)) * macroB d (torusDeriv k H) k x else 0) := fun k ↦ by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
          w k * guoMacroProj d (torusDeriv k H x) w * dualZetaB d i j w) =
        fun w ↦ ∑ l : Fin (d + 2),
          (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
            dualZetaB d i j w := by
      ext w
      change w k * (∑ l : Fin (d + 2),
          macroCoord d l (torusDeriv k H) x * guoBasis d l w) * dualZetaB d i j w = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq, integral_finset_sum_macro Finset.univ fun l _ ↦ hterm_int k l]
    have hterm : ∀ l : Fin (d + 2),
        (∫ w : EuclideanSpace ℝ (Fin d),
          (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
            dualZetaB d i j w) =
          macroCoord d l (torusDeriv k H) x *
            (if hl0 : l.1 = 0 then 0
             else if hld : l.1 ≤ d then
               let m : Fin d := ⟨l.1 - 1, by omega⟩
               (if k = i ∧ m = j then 1 else 0) + (if k = j ∧ m = i then 1 else 0) -
                 (if i = j ∧ k = m then (2 / (d : ℝ)) else 0)
             else 0) := fun l ↦ by
      have hr : (fun w ↦ (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
            dualZetaB d i j w) =
          fun w ↦ macroCoord d l (torusDeriv k H) x *
            (w k * guoBasis d l w * dualZetaB d i j w) := funext fun w ↦ by ring
      rw [hr, integral_const_mul, hcoord k l]
    simp_rw [hterm]
    rw [Fin.sum_univ_succ]
    have htail : (∑ l : Fin (d + 1),
          macroCoord d l.succ (torusDeriv k H) x *
            (if hl0 : l.succ.1 = 0 then 0
             else if hld : l.succ.1 ≤ d then
               let m : Fin d := ⟨l.succ.1 - 1, by omega⟩
               (if k = i ∧ m = j then 1 else 0) + (if k = j ∧ m = i then 1 else 0) -
                 (if i = j ∧ k = m then (2 / (d : ℝ)) else 0)
             else 0)) =
        (∑ m : Fin d, macroB d (torusDeriv k H) m x *
          ((if k = i ∧ m = j then 1 else 0) + (if k = j ∧ m = i then 1 else 0) -
            (if i = j ∧ k = m then (2 / (d : ℝ)) else 0))) + 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h1 : (Fin.castSucc m).succ.1 ≠ 0 := by simp
        have h2 : (Fin.castSucc m).succ.1 ≤ d := by simp
        have hm' : (⟨(Fin.castSucc m).succ.1 - 1, by omega⟩ : Fin d) = m :=
          Fin.ext (by simp)
        have hidx : (Fin.castSucc m).succ = ⟨m.1 + 1, by omega⟩ := Fin.ext (by simp)
        simp only [h1, ↓reduceDIte, h2]
        rw [hm', hidx]
        rfl
      · have h1 : (Fin.last d).succ.1 ≠ 0 := by simp
        have h2 : ¬ ((Fin.last d).succ.1 ≤ d) := by simp
        simp only [h1, ↓reduceDIte, h2, mul_zero]
    simp only [Fin.val_zero]
    rw [htail, add_zero]
    have hsplit : (∑ m : Fin d, macroB d (torusDeriv k H) m x *
          ((if k = i ∧ m = j then 1 else 0) + (if k = j ∧ m = i then 1 else 0) -
            (if i = j ∧ k = m then (2 / (d : ℝ)) else 0))) =
        (∑ m : Fin d, if m = j then
            (if k = i then macroB d (torusDeriv k H) j x else 0) else 0) +
        (∑ m : Fin d, if m = i then
            (if k = j then macroB d (torusDeriv k H) i x else 0) else 0) -
        (∑ m : Fin d, if m = k then
            (if i = j then (2 / (d : ℝ)) * macroB d (torusDeriv k H) k x else 0) else 0) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hki : k = i <;> by_cases hmj : m = j
          · subst hmj; simp [hki]
          · simp [hki, hmj]
          · simp [hki, hmj]
          · simp [hki, hmj]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hkj : k = j <;> by_cases hmi : m = i
          · subst hmi; simp [hkj]
          · simp [hkj, hmi]
          · simp [hkj, hmi]
          · simp [hkj, hmi]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hij : i = j <;> by_cases hmk : m = k
        · subst hmk; simp [hij]; ring
        · simp [hij, hmk, Ne.symm hmk]
        · simp [hij, hmk]
        · simp [hij, hmk, Ne.symm hmk]
    rw [hsplit]
    simp [Finset.sum_ite_eq']
  simp_rw [hsum_k]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hmb : ∀ (r p : Fin d),
      macroB d (torusDeriv r H) p x = torusOnlyDeriv r (macroB d H p) x := fun r p ↦ by
    have hmp := (macroPairing_contDiff_one hh
      (measurable_guoBasis d ⟨p.1 + 1, by omega⟩).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨p.1 + 1, by omega⟩
       integrable_abs_of_le_qM (measurable_guoBasis d ⟨p.1 + 1, by omega⟩).aestronglyMeasurable
         hbd)).2 r x
    exact hmp.symm
  rw [hmb i j, hmb j i]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, Finset.mul_sum, hmb]
  · simp [hij]

lemma sum_macroPairing_coord_guoMacroProj_dualZetaA {d : ℕ} (hd : 2 ≤ d)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 1 H)
    (i : Fin d) (x : UnitAddTorus (Fin d)) :
    (∑ k : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
        w k * guoMacroProj d (torusDeriv k H x) w * dualZetaA d i w) =
      torusOnlyDeriv i (macroA d H) x +
        Real.sqrt (2 / (d : ℝ)) * torusOnlyDeriv i (macroC d H) x := by
  have hcoord : ∀ (k : Fin d) (l : Fin (d + 2)),
      (∫ w : EuclideanSpace ℝ (Fin d), w k * guoBasis d l w * dualZetaA d i w) =
        if l = 0 ∧ k = i then 1
        else if l = ⟨d + 1, by omega⟩ ∧ k = i then Real.sqrt (2 / (d : ℝ))
        else 0 := fun k l ↦ by
    by_cases hl0 : l.1 = 0
    · have hl' : l = 0 := Fin.ext hl0
      subst hl'
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, and_self]
        have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
              w k * guoBasis d 0 w * dualZetaA d k w) =
            fun w ↦ w k * w k * standardMaxwellian d w := funext fun w ↦ by
          have hM : Real.sqrt (standardMaxwellian d w) *
              Real.sqrt (standardMaxwellian d w) = standardMaxwellian d w :=
            Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
          rw [guoBasis_zero, dualZetaA_eq]
          calc w k * Real.sqrt (standardMaxwellian d w) *
                (w k * Real.sqrt (standardMaxwellian d w))
              = w k * w k * (Real.sqrt (standardMaxwellian d w) *
                  Real.sqrt (standardMaxwellian d w)) := by ring
            _ = w k * w k * standardMaxwellian d w := by rw [hM]
        rw [heq, integral_coord_mul_coord_standardMaxwellian]
        simp
      · simp only [↓reduceIte, hki, and_false]
        refine integral_eq_zero_of_flipCoord i fun w ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro i w) = standardMaxwellian d w := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro i).norm_map]
        have hwi : (flipCoordEquivMacro i w) i = -w i := by
          change (if i = i then -w i else w i) = -w i; simp
        have hwk : (flipCoordEquivMacro i w) k = w k := by
          change (if k = i then -w k else w k) = w k; simp [hki]
        simp only [guoBasis_zero, dualZetaA_eq, hM, hwi, hwk]
        ring
    · by_cases hld : l.1 ≤ d
      · let m : Fin d := ⟨l.1 - 1, by omega⟩
        have hl' : l = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [hl']
        have hjne1 : (⟨m.1 + 1, by omega⟩ : Fin (d + 2)) ≠ 0 := by
          simp [Fin.ext_iff]
        have hjne2 : (⟨m.1 + 1, by omega⟩ : Fin (d + 2)) ≠ ⟨d + 1, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        simp only [hjne1, false_and, ↓reduceIte, hjne2]
        let q : Fin d := if k = m then i else if k = i then m else if m = i then k else i
        refine integral_eq_zero_of_flipCoord q fun w ↦ ?_
        have hM : standardMaxwellian d (flipCoordEquivMacro q w) = standardMaxwellian d w := by
          simp [standardMaxwellian_apply, globalMaxwellian_apply,
            (flipCoordEquivMacro q).norm_map]
        have hcoord_w : ∀ a : Fin d, (flipCoordEquivMacro q w) a =
            (if q = a then -1 else 1) * w a := fun a ↦ by
          change (if a = q then -w a else w a) = _
          by_cases ha : a = q
          · subst ha; simp
          · have ha' : q ≠ a := Ne.symm ha; simp [ha, ha']
        simp only [guoBasis_coord, dualZetaA_eq, hM, hcoord_w k, hcoord_w m, hcoord_w i]
        have hmk : m = k ↔ k = m := eq_comm
        have hik : i = k ↔ k = i := eq_comm
        have him : i = m ↔ m = i := eq_comm
        by_cases hkm : k = m <;> by_cases hki : k = i <;> by_cases hmi : m = i
        · simp only [q, hkm, hmi, ↓reduceIte]; ring
        · exact absurd (hkm.symm.trans hki) hmi
        · exact absurd (hkm.trans hmi) hki
        · simp only [q, hkm, hmi, him, ↓reduceIte]; ring
        · exact absurd (hki.trans hmi.symm) hkm
        · simp only [q, hki, hmi, him, ↓reduceIte]; ring
        · simp only [q, hki, hmi, ↓reduceIte]; ring
        · simp only [q, hkm, hki, hmi, hik, him, ↓reduceIte]; ring
      · have hl_val : l.1 = d + 1 := by have := l.isLt; omega
        have hl' : l = ⟨d + 1, by omega⟩ := Fin.ext hl_val
        rw [hl']
        have hjne1 : (⟨d + 1, by omega⟩ : Fin (d + 2)) ≠ 0 := by
          simp [Fin.ext_iff]
        simp only [hjne1, false_and, ↓reduceIte]
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, and_self]
          have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
                w k * guoBasis d ⟨d + 1, by omega⟩ w * dualZetaA d k w) =
              fun w ↦ (Real.sqrt (2 * (d : ℝ)))⁻¹ *
                (w k ^ 2 * ‖w‖ ^ 2 * standardMaxwellian d w -
                  (d : ℝ) * (w k ^ 2 * standardMaxwellian d w)) := funext fun w ↦ by
            have hM : Real.sqrt (standardMaxwellian d w) *
                Real.sqrt (standardMaxwellian d w) = standardMaxwellian d w :=
              Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos w).le
            rw [guoBasis_energy, dualZetaA_eq]
            calc w k * ((‖w‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ)) *
                  Real.sqrt (standardMaxwellian d w)) *
                  (w k * Real.sqrt (standardMaxwellian d w))
                = (Real.sqrt (2 * (d : ℝ)))⁻¹ * (w k ^ 2 * (‖w‖ ^ 2 - (d : ℝ))) *
                    (Real.sqrt (standardMaxwellian d w) *
                      Real.sqrt (standardMaxwellian d w)) := by ring
              _ = _ := by rw [hM]; ring
          have hint1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
              w k ^ 2 * ‖w‖ ^ 2 * standardMaxwellian d w) volume :=
            integrable_poly_mul_standardMaxwellian 2 (C := 1)
              (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.pow_const 2).mul
                (continuous_norm.measurable.pow_const 2)) fun w ↦ by
              have h1 : w k ^ 2 ≤ ‖w‖ ^ 2 := by
                rw [← sq_abs (w k)]
                exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le w k) 2
              rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
              calc w k ^ 2 * ‖w‖ ^ 2
                  ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
                _ ≤ 1 * (1 + ‖w‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖w‖]
          have hint2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
              (d : ℝ) * (w k ^ 2 * standardMaxwellian d w)) volume :=
            (integrable_poly_mul_standardMaxwellian 1 (C := 1)
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.pow_const
                2) fun w ↦ by
              have h1 : w k ^ 2 ≤ ‖w‖ ^ 2 := by
                rw [← sq_abs (w k)]
                exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le w k) 2
              rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
          rw [heq, integral_const_mul, integral_sub hint1 hint2,
            integral_coord_sq_norm_sq_standardMaxwellian, integral_const_mul]
          have hkk :
              (∫ w : EuclideanSpace ℝ (Fin d), w k ^ 2 * standardMaxwellian d w) = 1 := by
            simpa [sq] using integral_coord_mul_coord_standardMaxwellian d k k
          rw [hkk]
          have hsqrt : (Real.sqrt (2 * (d : ℝ)))⁻¹ * ((d : ℝ) + 2 - (d : ℝ) * 1) =
              Real.sqrt (2 / (d : ℝ)) := by
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
            have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
            have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
            field_simp [hs2, hsd]
            linarith
          exact hsqrt
        · simp only [hki, and_false, ↓reduceIte]
          refine integral_eq_zero_of_flipCoord i fun w ↦ ?_
          have hM : standardMaxwellian d (flipCoordEquivMacro i w) = standardMaxwellian d w := by
            simp [standardMaxwellian_apply, globalMaxwellian_apply,
              (flipCoordEquivMacro i).norm_map]
          have hwi : (flipCoordEquivMacro i w) i = -w i := by
            change (if i = i then -w i else w i) = -w i; simp
          have hwk : (flipCoordEquivMacro i w) k = w k := by
            change (if k = i then -w k else w k) = w k; simp [hki]
          simp only [guoBasis_energy, dualZetaA_eq, (flipCoordEquivMacro i).norm_map, hM, hwi, hwk]
          ring
  obtain ⟨Cζ, _, hζ_bd⟩ := dualZetaA_abs_le_qM d i
  have hterm_int : ∀ (k : Fin d) (l : Fin (d + 2)),
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
          dualZetaA d i w) volume := fun k l ↦
    integrable_coord_guoBasis_mul_of_le_qM _ k l
      (measurable_dualZetaA d i).aestronglyMeasurable hζ_bd
  have hsum_k : ∀ k : Fin d,
      (∫ w : EuclideanSpace ℝ (Fin d),
        w k * guoMacroProj d (torusDeriv k H x) w * dualZetaA d i w) =
      if k = i then macroA d (torusDeriv k H) x +
        Real.sqrt (2 / (d : ℝ)) * macroC d (torusDeriv k H) x else 0 := fun k ↦ by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
          w k * guoMacroProj d (torusDeriv k H x) w * dualZetaA d i w) =
        fun w ↦ ∑ l : Fin (d + 2),
          (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
            dualZetaA d i w := by
      ext w
      change w k * (∑ l : Fin (d + 2),
          macroCoord d l (torusDeriv k H) x * guoBasis d l w) * dualZetaA d i w = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq, integral_finset_sum_macro Finset.univ fun l _ ↦ hterm_int k l]
    have hterm : ∀ l : Fin (d + 2),
        (∫ w : EuclideanSpace ℝ (Fin d),
          (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
            dualZetaA d i w) =
          macroCoord d l (torusDeriv k H) x *
            (if l = 0 ∧ k = i then 1
             else if l = ⟨d + 1, by omega⟩ ∧ k = i then Real.sqrt (2 / (d : ℝ))
             else 0) := fun l ↦ by
      have hr : (fun w ↦ (macroCoord d l (torusDeriv k H) x * (w k * guoBasis d l w)) *
            dualZetaA d i w) =
          fun w ↦ macroCoord d l (torusDeriv k H) x *
            (w k * guoBasis d l w * dualZetaA d i w) := funext fun w ↦ by ring
      rw [hr, integral_const_mul, hcoord k l]
    simp_rw [hterm]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, and_true]
      rw [Fin.sum_univ_succ]
      have htail : (∑ l : Fin (d + 1),
            macroCoord d l.succ (torusDeriv k H) x *
              (if l.succ = 0 then 1
               else if l.succ = ⟨d + 1, by omega⟩ then Real.sqrt (2 / (d : ℝ))
               else 0)) =
          Real.sqrt (2 / (d : ℝ)) * macroC d (torusDeriv k H) x := by
        rw [Fin.sum_univ_castSucc]
        have hsum0 : (∑ l : Fin d,
              macroCoord d (Fin.castSucc l).succ (torusDeriv k H) x *
                (if (Fin.castSucc l).succ = 0 then 1
                 else if (Fin.castSucc l).succ = ⟨d + 1, by omega⟩ then
                   Real.sqrt (2 / (d : ℝ))
                 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have h1 : (Fin.castSucc l).succ ≠ 0 := by simp [Fin.ext_iff]
          have h2 : (Fin.castSucc l).succ ≠ ⟨d + 1, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          simp [h1, h2]
        have hlast : (Fin.last d).succ = ⟨d + 1, by omega⟩ := Fin.ext (by simp)
        rw [hsum0, zero_add]
        simp only [↓reduceIte, hlast]
        change macroC d (torusDeriv k H) x * Real.sqrt (2 / (d : ℝ)) = _
        ring
      rw [htail]
      simp only [↓reduceIte, mul_one]
      rfl
    · simp only [hki, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hsum_k]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hma : macroA d (torusDeriv i H) x = torusOnlyDeriv i (macroA d H) x :=
    ((macroPairing_contDiff_one hh (measurable_guoBasis d 0).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d 0
       integrable_abs_of_le_qM (measurable_guoBasis d 0).aestronglyMeasurable hbd)).2 i x).symm
  have hmc : macroC d (torusDeriv i H) x = torusOnlyDeriv i (macroC d H) x :=
    ((macroPairing_contDiff_one hh
      (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
       integrable_abs_of_le_qM
         (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd)).2 i x).symm
  rw [hma, hmc]

end TransportPairings

end MeasureTheory
