module

public import PaperLib.NumericalAnalysis.FiniteElement.PetrovGalerkinLOD

/-!
# Adaptive PG–LOD for Perturbed Multiscale Problems

This module develops adaptive corrector-reuse Petrov–Galerkin Localized Orthogonal Decomposition
(PG–LOD) for perturbed coercive problems `a` relative to a precomputed reference problem `a_ref`
on real inner product spaces:

1. **A posteriori element perturbation indicators**: `FiniteElement.adaptiveIndicatorSq` and
   `FiniteElement.adaptiveIndicator`, together with upper bounds under local perturbation
   dominance (`FiniteElement.adaptiveIndicator_le_of_bound`) and local corrector perturbation
   bounds (`FiniteElement.energyNorm_localCorrector_sub_ref_le_indicator`).
2. **Adaptive mixed correctors and stiffness matrices**:
   `FiniteElement.adaptiveMixedLocalCorrector`, `FiniteElement.adaptiveMixedCorrector`,
   `FiniteElement.adaptiveMixedMatrix`, matching
   elementwise reference reuse (`E t ≤ tol`) vs. recomputation (`tol < E t`).
3. **Finite-overlap stability and convergence**:
   `FiniteElement.energyNorm_sumLocalCorrector_sub_adaptiveMixed_le`, proving
   `‖(Q_loc - Q̃) w‖_a ≤ √C_ovl * tol * ‖w‖_a` via `FiniteElement.energy_sum_le_overlap_sum`,
   and `FiniteElement.adaptiveMixed_convergence_of_tolerance`, yielding the full
   `O(H + √C_ovl * tol + ε_loc) ‖f‖` convergence estimate.
4. **Non-vacuity witness**: `FiniteElement.exists_adaptiveLOD_witness`.

## References

* F. Hellman and A. Målqvist, *Numerical homogenization of elliptic PDEs with similar
  coefficients*, SIAM J. Multiscale Model. Simul. 17(2):650–674, 2019.
* F. Hellman, T. Keil, and A. Målqvist, *Numerical upscaling of perturbed diffusion problems*,
  SIAM J. Sci. Comput. 42(4):A2014–A2036, 2020.
-/

public section

noncomputable section

namespace FiniteElement

open scoped InnerProductSpace BigOperators

universe u v w z

section AdaptiveIndicators

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Local residual pairing comparing perturbed local forms `(a, a_loc)` against reference local
forms `(a_ref, a_ref_loc)` via `q_ref = localCorrector h_ref ...`:
`(a_loc w z - a_ref_loc w z) - (a q_ref z - a_ref q_ref z)`. -/
def adaptivePerturbationResidual (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (w z : V) : ℝ :=
  let q_ref : V := (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () w : V)
  (a_loc w z - a_ref_loc w z) - (a q_ref z - a_ref q_ref z)

/-- Definitional unfolding of `FiniteElement.adaptivePerturbationResidual`. -/
theorem adaptivePerturbationResidual_def (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (w z : V) :
    adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref w z =
      let q_ref : V :=
        (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () w : V)
      (a_loc w z - a_ref_loc w z) - (a q_ref z - a_ref q_ref z) := by
  rfl

/-- Exact variational identity on `z ∈ W_loc`:
`a (Q_loc w - Q_ref w) z = adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref w z`. -/
theorem apply_localCorrector_sub_ref_eq (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc]
    (h_a : IsCoercive a) (h_ref : IsCoercive a_ref) (w : V) {z : V} (hz : z ∈ W_loc) :
    a ((localCorrector h_a (fun _ : Unit ↦ W_loc) (fun _ ↦ a_loc) () w : V) -
        (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () w : V)) z =
      adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref w z := by
  set q := (localCorrector h_a (fun _ : Unit ↦ W_loc) (fun _ ↦ a_loc) () w : V)
  set q_ref := (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () w : V)
  have hq : a q z = a_loc w z :=
    apply_localCorrector_eq h_a (fun _ : Unit ↦ W_loc) (fun _ ↦ a_loc) () w hz
  have hq_ref : a_ref q_ref z = a_ref_loc w z :=
    apply_localCorrector_eq h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () w hz
  rw [map_sub, sub_apply, hq, adaptivePerturbationResidual_def]
  dsimp only
  rw [hq_ref]
  ring

/-- The set of squared normalized perturbation residuals whose supremum defines
`FiniteElement.adaptiveIndicatorSq`. -/
def adaptiveIndicatorSet (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) : Set ℝ :=
  { r : ℝ | r = 0 ∨ ∃ (w : V_H) (z : W_loc),
    0 < a_loc (w : V) (w : V) ∧ a_loc (w : V) (w : V) ≤ 1 ∧
    0 < a (z : V) (z : V) ∧ a (z : V) (z : V) ≤ 1 ∧
    r = adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w : V) (z : V) ^ 2 }

/-- Squared adaptive element perturbation indicator `E^2_{Q V_H, T}`. -/
def adaptiveIndicatorSq (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) : ℝ :=
  sSup (adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H)

/-- Definitional unfolding of `FiniteElement.adaptiveIndicatorSq`. -/
theorem adaptiveIndicatorSq_def (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) :
    adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H =
      sSup (adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H) := by
  rfl

/-- Adaptive element perturbation indicator `E_{Q V_H, T} = √(E^2_{Q V_H, T})`. -/
def adaptiveIndicator (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) : ℝ :=
  Real.sqrt (adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H)

/-- Definitional unfolding of `FiniteElement.adaptiveIndicator`. -/
theorem adaptiveIndicator_def (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) :
    adaptiveIndicator a a_ref a_loc a_ref_loc W_loc h_ref V_H =
      Real.sqrt (adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H) := by
  rfl

/-- `0` always belongs to `FiniteElement.adaptiveIndicatorSet`. -/
theorem zero_mem_adaptiveIndicatorSet (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) :
    (0 : ℝ) ∈ adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H :=
  Or.inl rfl

/-- Nonnegativity of `FiniteElement.adaptiveIndicatorSq`. -/
@[simp]
theorem adaptiveIndicatorSq_nonneg (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) :
    0 ≤ adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H := by
  rw [adaptiveIndicatorSq_def]
  by_cases hbdd : BddAbove (adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H)
  · exact le_csSup hbdd (zero_mem_adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity of `FiniteElement.adaptiveIndicator`. -/
@[simp]
theorem adaptiveIndicator_nonneg (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) :
    0 ≤ adaptiveIndicator a a_ref a_loc a_ref_loc W_loc h_ref V_H :=
  Real.sqrt_nonneg _

/-- If the local perturbation residual is dominated by `M * energyNorm a_loc w * energyNorm a z`,
then `adaptiveIndicatorSet` is bounded above by `M ^ 2` and `adaptiveIndicator ≤ M`. -/
theorem adaptiveIndicator_le_of_bound (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc] (h_ref : IsCoercive a_ref)
    (V_H : Submodule ℝ V) {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ (w : V_H) (z : W_loc),
      |adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w : V) (z : V)| ≤
        M * energyNorm a_loc (w : V) * energyNorm a (z : V)) :
    BddAbove (adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H) ∧
      adaptiveIndicator a a_ref a_loc a_ref_loc W_loc h_ref V_H ≤ M := by
  have hbdd : BddAbove (adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H) := by
    refine ⟨M ^ 2, ?_⟩
    rintro r (rfl | ⟨w, z, hw0, hw1, hz0, hz1, rfl⟩)
    · exact sq_nonneg M
    · have h1 := hdom w z
      have hEw : energyNorm a_loc (w : V) ≤ 1 := by
        rw [energyNorm_def]
        exact (Real.sqrt_le_sqrt hw1).trans_eq Real.sqrt_one
      have hEz : energyNorm a (z : V) ≤ 1 := by
        rw [energyNorm_def]
        exact (Real.sqrt_le_sqrt hz1).trans_eq Real.sqrt_one
      have h2 : |adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w : V) (z : V)| ≤
          M := by
        calc |adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w : V) (z : V)|
            ≤ M * energyNorm a_loc (w : V) * energyNorm a (z : V) := h1
          _ ≤ M * 1 * 1 := by
              have hnn : 0 ≤ M * energyNorm a_loc (w : V) := mul_nonneg hM (energyNorm_nonneg _ _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hEw hM) hEz
                (energyNorm_nonneg _ _) (by linarith)
          _ = M := by ring
      have hsq : |adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref
          (w : V) (z : V)| ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      simpa only [sq_abs] using hsq
  refine ⟨hbdd, ?_⟩
  rw [adaptiveIndicator_def]
  have hsup' : adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H ≤ M ^ 2 := by
    rw [adaptiveIndicatorSq_def]
    refine csSup_le ⟨0, zero_mem_adaptiveIndicatorSet _ _ _ _ _ _ _⟩ ?_
    rintro r (rfl | ⟨w, z, hw0, hw1, hz0, hz1, rfl⟩)
    · exact sq_nonneg M
    · have h1 := hdom w z
      have hEw : energyNorm a_loc (w : V) ≤ 1 := by
        rw [energyNorm_def]; exact (Real.sqrt_le_sqrt hw1).trans_eq Real.sqrt_one
      have hEz : energyNorm a (z : V) ≤ 1 := by
        rw [energyNorm_def]; exact (Real.sqrt_le_sqrt hz1).trans_eq Real.sqrt_one
      have h2 : |adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref
          (w : V) (z : V)| ≤ M := by
        calc _ ≤ M * energyNorm a_loc (w : V) * energyNorm a (z : V) := h1
          _ ≤ M * 1 * 1 := by
              have hnn : 0 ≤ M * energyNorm a_loc (w : V) := mul_nonneg hM (energyNorm_nonneg _ _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hEw hM) hEz
                (energyNorm_nonneg _ _) (by linarith)
          _ = M := by ring
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
  exact (Real.sqrt_le_sqrt hsup').trans_eq (Real.sqrt_sq hM)

/-- **Local corrector perturbation bound via `adaptiveIndicator`**:
`energyNorm a (Q_{ℓ,T,μ} w - Q^{ref}_{ℓ,T} w) ≤ E_{Q V_H, T} * energyNorm a_loc w`. -/
theorem energyNorm_localCorrector_sub_ref_le_indicator
    (a a_ref a_loc a_ref_loc : V →L[ℝ] V →L[ℝ] ℝ)
    (W_loc : Submodule ℝ V) [CompleteSpace W_loc]
    (h_a : IsCoercive a) (h_ref : IsCoercive a_ref) (V_H : Submodule ℝ V)
    (hbdd : BddAbove (adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H))
    (hloc_psd : ∀ v : V, 0 ≤ a_loc v v)
    (hker : ∀ w : V_H, a_loc (w : V) (w : V) = 0 →
      ∀ z ∈ W_loc, a_loc (w : V) z = 0 ∧ a_ref_loc (w : V) z = 0)
    (w : V_H) :
    energyNorm a ((localCorrector h_a (fun _ : Unit ↦ W_loc) (fun _ ↦ a_loc) () (w : V) : V) -
        (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () (w : V) : V)) ≤
      adaptiveIndicator a a_ref a_loc a_ref_loc W_loc h_ref V_H * energyNorm a_loc (w : V) := by
  set q := localCorrector h_a (fun _ : Unit ↦ W_loc) (fun _ ↦ a_loc) () (w : V)
  set q_ref := localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () (w : V)
  set d : W_loc := ⟨(q : V) - (q_ref : V), W_loc.sub_mem q.2 q_ref.2⟩
  have ha_dd : a (d : V) (d : V) =
      adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w : V) (d : V) :=
    apply_localCorrector_sub_ref_eq a a_ref a_loc a_ref_loc W_loc h_a h_ref (w : V) d.2
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  rcases eq_or_lt_of_le (hloc_psd (w : V)) with hw0 | hwpos
  · have hq0 : q = 0 := by
      refine (eq_localCorrector h_a (fun _ : Unit ↦ W_loc) (fun _ ↦ a_loc) () fun z hz ↦ ?_).symm
      rw [Submodule.coe_zero, map_zero, zero_apply, (hker w hw0.symm z hz).1]
    have hq_ref0 : q_ref = 0 := by
      refine (eq_localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) ()
        fun z hz ↦ ?_).symm
      rw [Submodule.coe_zero, map_zero, zero_apply, (hker w hw0.symm z hz).2]
    change energyNorm a ((q : V) - (q_ref : V)) ≤
      adaptiveIndicator a a_ref a_loc a_ref_loc W_loc h_ref V_H * energyNorm a_loc (w : V)
    rw [hq0, hq_ref0, Submodule.coe_zero, sub_self, energyNorm_zero]
    exact mul_nonneg (adaptiveIndicator_nonneg _ _ _ _ _ _ _) (energyNorm_nonneg _ _)
  · rcases eq_or_lt_of_le (hapsd (d : V)) with hd0 | hdpos
    · have hEn : energyNorm a (d : V) = 0 := by
        rw [energyNorm_def, ← hd0, Real.sqrt_zero]
      change energyNorm a (d : V) ≤ _
      rw [hEn]
      exact mul_nonneg (adaptiveIndicator_nonneg _ _ _ _ _ _ _) (energyNorm_nonneg _ _)
    · set sw : ℝ := energyNorm a_loc (w : V)
      set sd : ℝ := energyNorm a (d : V)
      have hsw_pos : 0 < sw := by
        dsimp only [sw]
        rw [energyNorm_def]
        exact Real.sqrt_pos.mpr hwpos
      have hsd_pos : 0 < sd := by
        dsimp only [sd]
        rw [energyNorm_def]
        exact Real.sqrt_pos.mpr hdpos
      set w' : V_H := sw⁻¹ • w
      set d' : W_loc := sd⁻¹ • d
      have hw'_val : a_loc (w' : V) (w' : V) = 1 := by
        have hcoe : (w' : V) = sw⁻¹ • (w : V) := rfl
        rw [hcoe, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
          ← sq_energyNorm hloc_psd (w : V)]
        change sw⁻¹ * (sw⁻¹ * sw ^ 2) = 1
        field_simp [hsw_pos.ne']
      have hd'_val : a (d' : V) (d' : V) = 1 := by
        have hcoe : (d' : V) = sd⁻¹ • (d : V) := rfl
        rw [hcoe, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
          ← sq_energyNorm hapsd (d : V)]
        change sd⁻¹ * (sd⁻¹ * sd ^ 2) = 1
        field_simp [hsd_pos.ne']
      have hmem : adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref
            (w' : V) (d' : V) ^ 2 ∈
          adaptiveIndicatorSet a a_ref a_loc a_ref_loc W_loc h_ref V_H := by
        refine Or.inr ⟨w', d', by linarith, hw'_val.le, by linarith, hd'_val.le, rfl⟩
      have hsq_le : adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref
            (w' : V) (d' : V) ^ 2 ≤
          adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H := by
        rw [adaptiveIndicatorSq_def]
        exact le_csSup hbdd hmem
      have hres_scale :
          adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w' : V) (d' : V) =
            (sw * sd)⁻¹ *
              adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref (w : V) (d : V) := by
        have hw_c : (w' : V) = sw⁻¹ • (w : V) := rfl
        have hd_c : (d' : V) = sd⁻¹ • (d : V) := rfl
        have hq_ref_lin :
            (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref_loc) () (w' : V) : V) =
              sw⁻¹ • (q_ref : V) := by
          rw [hw_c, map_smul, Submodule.coe_smul]
        rw [adaptivePerturbationResidual_def, adaptivePerturbationResidual_def]
        dsimp only
        rw [hq_ref_lin, hw_c, hd_c]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      have hsq_sd :
          (sd / sw) ^ 2 ≤ adaptiveIndicatorSq a a_ref a_loc a_ref_loc W_loc h_ref V_H := by
        have hnum : adaptivePerturbationResidual a a_ref a_loc a_ref_loc W_loc h_ref
            (w' : V) (d' : V) = sd / sw := by
          rw [hres_scale, ← ha_dd, ← sq_energyNorm hapsd (d : V)]
          change (sw * sd)⁻¹ * sd ^ 2 = sd / sw
          field_simp [hsw_pos.ne', hsd_pos.ne']
        rwa [hnum] at hsq_le
      have hsqrt := Real.sqrt_le_sqrt hsq_sd
      rw [Real.sqrt_sq (div_nonneg hsd_pos.le hsw_pos.le), ← adaptiveIndicator_def] at hsqrt
      change sd ≤ adaptiveIndicator a a_ref a_loc a_ref_loc W_loc h_ref V_H * sw
      exact (div_le_iff₀ hsw_pos).mp hsqrt

end AdaptiveIndicators

section AdaptiveMixedMethod

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Elementwise adaptively updated corrector: reuses `Q^{ref}_{ℓ,t}` when `E t ≤ tol` and
recomputes `Q_{ℓ,t}` otherwise. -/
def adaptiveMixedLocalCorrector {ι_T : Type w}
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ) (t : ι_T) [Decidable (adaptiveIndicator a a_ref (a_loc t)
      (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)] :
    V →L[ℝ] W_loc t :=
  if adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol then
    localCorrector h_ref W_loc a_ref_loc t
  else
    localCorrector h_a W_loc a_loc t

/-- Total adaptively mixed localized corrector `Q̃_{ℓ,μ} = ∑ t, Q̃^t_{ℓ,μ}`. -/
def adaptiveMixedCorrector {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)] :
    V →L[ℝ] V :=
  ∑ t : ι_T, (W_loc t).subtypeL.comp
    (adaptiveMixedLocalCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol t)

/-- Definitional unfolding of `FiniteElement.adaptiveMixedCorrector`. -/
theorem adaptiveMixedCorrector_def {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)] :
    adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol =
      ∑ t : ι_T, (W_loc t).subtypeL.comp
        (adaptiveMixedLocalCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol t) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.adaptiveMixedCorrector`. -/
@[simp]
theorem adaptiveMixedCorrector_apply {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)]
    (w : V) :
    adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol w =
      ∑ t : ι_T,
        (adaptiveMixedLocalCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol t w : V) := by
  simp [adaptiveMixedCorrector_def]

/-- When all patch spaces `W_loc t` lie in `V_f`, `adaptiveMixedCorrector w` lies in `V_f`. -/
theorem adaptiveMixedCorrector_mem {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    {V_f : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    (hsub : ∀ t, W_loc t ≤ V_f)
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)]
    (w : V) :
    adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol w ∈ V_f := by
  rw [adaptiveMixedCorrector_apply]
  exact Submodule.sum_mem V_f fun t _ ↦
    hsub t (adaptiveMixedLocalCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol t w).2

/-- **Adaptively updated mixed stiffness matrix** `K̃_μ`: reuses `K_{T,μ_ref}` when `E t ≤ tol`
and uses `K_{T,μ}` otherwise. -/
def adaptiveMixedMatrix {I : Type*} {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ) (Φ : I → V)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)] :
    Matrix I I ℝ :=
  ∑ t : ι_T,
    if adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol then
      pgLodLocalMatrix a_ref (a_ref_loc t)
        ((W_loc t).subtypeL.comp (localCorrector h_ref W_loc a_ref_loc t)) Φ
    else
      pgLodLocalMatrix a (a_loc t)
        ((W_loc t).subtypeL.comp (localCorrector h_a W_loc a_loc t)) Φ

/-- Definitional unfolding of `FiniteElement.adaptiveMixedMatrix`. -/
theorem adaptiveMixedMatrix_def {I : Type*} {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ) (Φ : I → V)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)] :
    adaptiveMixedMatrix a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol Φ =
      ∑ t : ι_T,
        if adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol then
          pgLodLocalMatrix a_ref (a_ref_loc t)
            ((W_loc t).subtypeL.comp (localCorrector h_ref W_loc a_ref_loc t)) Φ
        else
          pgLodLocalMatrix a (a_loc t)
            ((W_loc t).subtypeL.comp (localCorrector h_a W_loc a_loc t)) Φ := by
  rfl

/-- Splitting `FiniteElement.adaptiveMixedMatrix` into the reused sum over `T_H^{ref}` and the
recomputed sum over `T_H \ T_H^{ref}`. -/
theorem adaptiveMixedMatrix_eq_filter_sum {I : Type*} {ι_T : Type w} [Fintype ι_T]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (tol : ℝ) (Φ : I → V)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)] :
    adaptiveMixedMatrix a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol Φ =
      (∑ t ∈ Finset.univ.filter (fun t ↦
          adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol),
        pgLodLocalMatrix a_ref (a_ref_loc t)
          ((W_loc t).subtypeL.comp (localCorrector h_ref W_loc a_ref_loc t)) Φ) +
      (∑ t ∈ Finset.univ.filter (fun t ↦
          ¬ adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol),
        pgLodLocalMatrix a (a_loc t)
          ((W_loc t).subtypeL.comp (localCorrector h_a W_loc a_loc t)) Φ) := by
  rw [adaptiveMixedMatrix_def, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι_T)
    (fun t ↦ adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := (Finset.mem_filter.mp ht).2
    split_ifs
    rfl
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := (Finset.mem_filter.mp ht).2
    split_ifs
    rfl

/-- **Finite-overlap stability of the adaptive mixed corrector**: under patch overlap bound `C_ovl`
and indicator bounds `E t ≤ tol` on reused elements,
`energyNorm a (sumLocalCorrector w - adaptiveMixedCorrector w) ≤ √C_ovl * tol * energyNorm a w`. -/
theorem energyNorm_sumLocalCorrector_sub_adaptiveMixed_le
    {ι_T : Type w} {ι_K : Type z} [Fintype ι_T] [Fintype ι_K]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (a_cell : ι_K → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum_cell : ∀ u v : V, ∑ k : ι_K, a_cell k u v = a u v)
    (hsym_cell : ∀ k : ι_K, ∀ u v : V, a_cell k u v = a_cell k v u)
    (hpsd_cell : ∀ k : ι_K, ∀ u : V, 0 ≤ a_cell k u u)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum_loc : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hloc_psd : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    (active : ι_K → ι_T → Prop) [DecidableRel active] (C_ovl : ℕ)
    (hcard : ∀ k : ι_K, (Finset.univ.filter (active k)).card ≤ C_ovl)
    (hsupp : ∀ k : ι_K, ∀ t : ι_T, ¬ active k t → ∀ v ∈ W_loc t, ∀ u : V, a_cell k v u = 0)
    (V_H : Submodule ℝ V) (tol : ℝ) (htol : 0 ≤ tol)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)]
    (hbdd : ∀ t : ι_T,
      BddAbove (adaptiveIndicatorSet a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H))
    (hker : ∀ t : ι_T, ∀ w : V_H, a_loc t (w : V) (w : V) = 0 →
      ∀ z ∈ W_loc t, a_loc t (w : V) z = 0 ∧ a_ref_loc t (w : V) z = 0)
    (w : V_H) :
    energyNorm a (sumLocalCorrector h_a W_loc a_loc (w : V) -
        adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol (w : V)) ≤
      Real.sqrt C_ovl * tol * energyNorm a (w : V) := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  let d : ι_T → V := fun t ↦
    (localCorrector h_a W_loc a_loc t (w : V) : V) -
      (adaptiveMixedLocalCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol t (w : V) : V)
  have hd_mem : ∀ t : ι_T, d t ∈ W_loc t := fun t ↦
    (W_loc t).sub_mem (localCorrector h_a W_loc a_loc t (w : V)).2
      (adaptiveMixedLocalCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol t (w : V)).2
  have hsum_d : sumLocalCorrector h_a W_loc a_loc (w : V) -
      adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol (w : V) =
      ∑ t : ι_T, d t := by
    rw [sumLocalCorrector_apply, adaptiveMixedCorrector_apply, ← Finset.sum_sub_distrib]
  have hovl := energy_sum_le_overlap_sum a a_cell hsum_cell hsym_cell hpsd_cell active C_ovl
    hcard d (fun k t hnot u ↦ hsupp k t hnot (d t) (hd_mem t) u)
  have hterm : ∀ t : ι_T, energyNorm a (d t) ^ 2 ≤ tol ^ 2 * a_loc t (w : V) (w : V) := by
    intro t
    dsimp only [d, adaptiveMixedLocalCorrector]
    by_cases hmark : adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol
    · have hloc_eq1 : localCorrector h_a W_loc a_loc t (w : V) =
          localCorrector h_a (fun _ : Unit ↦ W_loc t) (fun _ ↦ a_loc t) () (w : V) :=
        eq_localCorrector h_a (fun _ : Unit ↦ W_loc t) (fun _ ↦ a_loc t) () fun z hz ↦
          apply_localCorrector_eq h_a W_loc a_loc t (w : V) hz
      have hloc_eq2 : localCorrector h_ref W_loc a_ref_loc t (w : V) =
          localCorrector h_ref (fun _ : Unit ↦ W_loc t) (fun _ ↦ a_ref_loc t) () (w : V) :=
        eq_localCorrector h_ref (fun _ : Unit ↦ W_loc t) (fun _ ↦ a_ref_loc t) () fun z hz ↦
          apply_localCorrector_eq h_ref W_loc a_ref_loc t (w : V) hz
      split_ifs
      have hind := energyNorm_localCorrector_sub_ref_le_indicator a a_ref (a_loc t) (a_ref_loc t)
        (W_loc t) h_a h_ref V_H (hbdd t) (hloc_psd t) (hker t) w
      have hle_tol : energyNorm a ((localCorrector h_a W_loc a_loc t (w : V) : V) -
            (localCorrector h_ref W_loc a_ref_loc t (w : V) : V)) ≤
          tol * energyNorm (a_loc t) (w : V) := by
        rw [hloc_eq1, hloc_eq2]
        exact hind.trans (mul_le_mul_of_nonneg_right hmark (energyNorm_nonneg _ _))
      have hsq := pow_le_pow_left₀ (energyNorm_nonneg _ _) hle_tol 2
      rwa [mul_pow, sq_energyNorm (hloc_psd t) (w : V)] at hsq
    · split_ifs
      rw [sub_self, energyNorm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg tol) (hloc_psd t (w : V))
  have hsq_sum : energyNorm a (∑ t : ι_T, d t) ^ 2 ≤
      (Real.sqrt C_ovl * tol * energyNorm a (w : V)) ^ 2 := by
    rw [sq_energyNorm hapsd]
    have h1 : ∑ t : ι_T, a (d t) (d t) ≤ ∑ t : ι_T, tol ^ 2 * a_loc t (w : V) (w : V) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [← sq_energyNorm hapsd (d t)]
      exact hterm t
    have h2 : ∑ t : ι_T, tol ^ 2 * a_loc t (w : V) (w : V) = tol ^ 2 * a (w : V) (w : V) := by
      rw [← Finset.mul_sum, hsum_loc]
    calc a (∑ t : ι_T, d t) (∑ t : ι_T, d t)
        ≤ (C_ovl : ℝ) * ∑ t : ι_T, a (d t) (d t) := hovl
      _ ≤ (C_ovl : ℝ) * (tol ^ 2 * a (w : V) (w : V)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Nat.cast_nonneg C_ovl)
      _ = (Real.sqrt C_ovl * tol * energyNorm a (w : V)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg C_ovl),
            sq_energyNorm hapsd (w : V)]
          ring
  rw [hsum_d]
  have hsqrt := Real.sqrt_le_sqrt hsq_sum
  have hnn : 0 ≤ Real.sqrt C_ovl * tol * energyNorm a (w : V) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) htol) (energyNorm_nonneg _ _)
  rwa [Real.sqrt_sq (energyNorm_nonneg _ _), Real.sqrt_sq hnn] at hsqrt

/-- Total perturbation bound comparing the ideal corrector `idealCorrector h_a V_f` against
the adaptive mixed corrector `adaptiveMixedCorrector` on `V_H`. -/
theorem energyNorm_idealCorrector_sub_adaptiveMixed_le
    {ι_T : Type w} {ι_K : Type z} [Fintype ι_T] [Fintype ι_K]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (hsym : ∀ x y : V, a x y = a y x)
    (a_cell : ι_K → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum_cell : ∀ u v : V, ∑ k : ι_K, a_cell k u v = a u v)
    (hsym_cell : ∀ k : ι_K, ∀ u v : V, a_cell k u v = a_cell k v u)
    (hpsd_cell : ∀ k : ι_K, ∀ u : V, 0 ≤ a_cell k u u)
    (V_H V_f : Submodule ℝ V)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum_loc : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hloc_psd : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    (active : ι_K → ι_T → Prop) [DecidableRel active] (C_ovl : ℕ)
    (hcard : ∀ k : ι_K, (Finset.univ.filter (active k)).card ≤ C_ovl)
    (hsupp : ∀ k : ι_K, ∀ t : ι_T, ¬ active k t → ∀ v ∈ W_loc t, ∀ u : V, a_cell k v u = 0)
    (tol : ℝ) (htol : 0 ≤ tol)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)]
    (hbdd_ind : ∀ t : ι_T,
      BddAbove (adaptiveIndicatorSet a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H))
    (hker : ∀ t : ι_T, ∀ w : V_H, a_loc t (w : V) (w : V) = 0 →
      ∀ z ∈ W_loc t, a_loc t (w : V) z = 0 ∧ a_ref_loc t (w : V) z = 0)
    [CompleteSpace V_f]
    {β ε_loc : ℝ} (hβ : 0 < β) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hpert_loc : ∀ u_H : V_H, energyNorm a
      ((idealCorrector h_a V_f (u_H : V) : V) - sumLocalCorrector h_a W_loc a_loc (u_H : V)) ≤
      ε_loc * ‖(u_H : V)‖)
    (u_H : V_H) :
    energyNorm a
        ((idealCorrector h_a V_f (u_H : V) : V) -
          adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol (u_H : V)) ≤
      (ε_loc + Real.sqrt C_ovl * tol * Real.sqrt β) * ‖(u_H : V)‖ := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set Q_tilde := adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol
  have hsplit : (idealCorrector h_a V_f (u_H : V) : V) - Q_tilde (u_H : V) =
      ((idealCorrector h_a V_f (u_H : V) : V) - sumLocalCorrector h_a W_loc a_loc (u_H : V)) +
      (sumLocalCorrector h_a W_loc a_loc (u_H : V) - Q_tilde (u_H : V)) := by abel
  rw [hsplit]
  have htri := energyNorm_add_le hsym hapsd
    ((idealCorrector h_a V_f (u_H : V) : V) - sumLocalCorrector h_a W_loc a_loc (u_H : V))
    (sumLocalCorrector h_a W_loc a_loc (u_H : V) - Q_tilde (u_H : V))
  have h1 := hpert_loc u_H
  have h2 := energyNorm_sumLocalCorrector_sub_adaptiveMixed_le a a_ref h_a h_ref a_cell
    hsum_cell hsym_cell hpsd_cell W_loc a_loc a_ref_loc hsum_loc hloc_psd active C_ovl
    hcard hsupp V_H tol htol hbdd_ind hker u_H
  have hE_u : energyNorm a (u_H : V) ≤ Real.sqrt β * ‖(u_H : V)‖ :=
    energyNorm_le_sqrt_mul_norm hβ.le hbdd (u_H : V)
  have h2' : energyNorm a (sumLocalCorrector h_a W_loc a_loc (u_H : V) - Q_tilde (u_H : V)) ≤
      (Real.sqrt C_ovl * tol * Real.sqrt β) * ‖(u_H : V)‖ := by
    have hnn : 0 ≤ Real.sqrt C_ovl * tol := mul_nonneg (Real.sqrt_nonneg _) htol
    calc energyNorm a (sumLocalCorrector h_a W_loc a_loc (u_H : V) - Q_tilde (u_H : V))
        ≤ Real.sqrt C_ovl * tol * energyNorm a (u_H : V) := h2
      _ ≤ Real.sqrt C_ovl * tol * (Real.sqrt β * ‖(u_H : V)‖) :=
          mul_le_mul_of_nonneg_left hE_u hnn
      _ = (Real.sqrt C_ovl * tol * Real.sqrt β) * ‖(u_H : V)‖ := by ring
  calc energyNorm a _
      ≤ _ := htri
    _ ≤ ε_loc * ‖(u_H : V)‖ + (Real.sqrt C_ovl * tol * Real.sqrt β) * ‖(u_H : V)‖ :=
        add_le_add h1 h2'
    _ = (ε_loc + Real.sqrt C_ovl * tol * Real.sqrt β) * ‖(u_H : V)‖ := by ring

/-- **Adaptive PG–LOD convergence theorem (`O(H + √C_ovl * tol + ε_loc) ‖f‖`)**: combines
the PG–LOD convergence bound with the finite-overlap adaptive perturbation estimate. -/
theorem adaptiveMixed_convergence_of_tolerance [CompleteSpace V]
    {H : Type v} {ι_T : Type w} {ι_K : Type z}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι_T] [Fintype ι_K]
    (a a_ref : V →L[ℝ] V →L[ℝ] ℝ) (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
    (hsym : ∀ x y : V, a x y = a y x)
    (a_cell : ι_K → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum_cell : ∀ u v : V, ∑ k : ι_K, a_cell k u v = a u v)
    (hsym_cell : ∀ k : ι_K, ∀ u v : V, a_cell k u v = a_cell k v u)
    (hpsd_cell : ∀ k : ι_K, ∀ u : V, 0 ≤ a_cell k u u)
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_H : Submodule ℝ V) [CompleteSpace V_H] [CompleteSpace (V_H.map ι.toLinearMap)]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (hW_sub : ∀ t : ι_T, W_loc t ≤ fineScaleSubmodule ι hι V_H)
    (a_loc a_ref_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum_loc : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hloc_psd : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    (active : ι_K → ι_T → Prop) [DecidableRel active] (C_ovl : ℕ)
    (hcard : ∀ k : ι_K, (Finset.univ.filter (active k)).card ≤ C_ovl)
    (hsupp : ∀ k : ι_K, ∀ t : ι_T, ¬ active k t → ∀ v ∈ W_loc t, ∀ u : V, a_cell k v u = 0)
    (tol : ℝ) (htol : 0 ≤ tol)
    [∀ t, Decidable (adaptiveIndicator a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H ≤ tol)]
    (hbdd_ind : ∀ t : ι_T,
      BddAbove (adaptiveIndicatorSet a a_ref (a_loc t) (a_ref_loc t) (W_loc t) h_ref V_H))
    (hker : ∀ t : ι_T, ∀ w : V_H, a_loc t (w : V) (w : V) = 0 →
      ∀ z ∈ W_loc t, a_loc t (w : V) z = 0 ∧ a_ref_loc t (w : V) z = 0)
    (h_ideal : IsCoercive (pgLodForm a
      ((fineScaleSubmodule ι hι V_H).subtypeL.comp
        (idealCorrector h_a (fineScaleSubmodule ι hι V_H))) V_H))
    {α β α_pg_id C_I C_f H_h ε_loc : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα_id : 0 < α_pg_id)
    (hCI : 0 < C_I) (hCf : 0 ≤ C_f) (hHh : 0 ≤ H_h) (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hcoer_id : ∀ u_H : V_H, α_pg_id * ‖u_H‖ ^ 2 ≤
      pgLodForm a ((fineScaleSubmodule ι hι V_H).subtypeL.comp
        (idealCorrector h_a (fineScaleSubmodule ι hι V_H))) V_H u_H u_H)
    (hstab : ∀ u_H : V_H, ‖(u_H : V)‖ ≤
      C_I * ‖(u_H : V) - (idealCorrector h_a (fineScaleSubmodule ι hι V_H) (u_H : V) : V)‖)
    (hfine : ∀ w ∈ fineScaleSubmodule ι hι V_H, ‖ι w‖ ≤ C_f * H_h * ‖w‖)
    (hpert_loc : ∀ u_H : V_H, energyNorm a
      ((idealCorrector h_a (fineScaleSubmodule ι hι V_H) (u_H : V) : V) -
        sumLocalCorrector h_a W_loc a_loc (u_H : V)) ≤ ε_loc * ‖(u_H : V)‖)
    (hsmall : (ε_loc + Real.sqrt C_ovl * tol * Real.sqrt β) * Real.sqrt β < α / C_I ^ 2)
    (f : H) :
    let Q_tilde := adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol
    let ε_tot := ε_loc + Real.sqrt C_ovl * tol * Real.sqrt β
    let α_pg := α / C_I ^ 2 - ε_tot * Real.sqrt β
    let h_pg := pgLodForm_isCoercive_of_perturbation h_a hsym V_H
      (fineScaleSubmodule ι hι V_H) Q_tilde hα hβ hCI
      (add_nonneg hε_loc (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) htol) (Real.sqrt_nonneg _)))
      hcoer hbdd hstab
      (energyNorm_idealCorrector_sub_adaptiveMixed_le a a_ref h_a h_ref hsym a_cell hsum_cell
        hsym_cell hpsd_cell V_H (fineScaleSubmodule ι hι V_H) W_loc a_loc a_ref_loc hsum_loc
        hloc_psd active C_ovl hcard hsupp tol htol hbdd_ind hker hβ hbdd hpert_loc)
      hsmall
    let u := h_a.solutionOfFunctional (ι.gelfandDual f)
    let u_pg_ms := pgLodMultiscaleSol h_pg (ι.gelfandDual f)
    let C_H_ms := C_f * (C_I + 2) / Real.sqrt α
    let C_eps_ms := (((Real.sqrt β + ε_tot) * Real.sqrt β) / α_pg + 1) * (‖ι‖ / α_pg_id)
    energyNorm a (u - u_pg_ms) ≤ (C_H_ms * H_h + C_eps_ms * ε_tot) * ‖f‖ := by
  set Q_tilde := adaptiveMixedCorrector a a_ref h_a h_ref W_loc a_loc a_ref_loc V_H tol
  set ε_tot := ε_loc + Real.sqrt C_ovl * tol * Real.sqrt β
  have hε_tot : 0 ≤ ε_tot :=
    add_nonneg hε_loc (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) htol) (Real.sqrt_nonneg _))
  have hpert_tilde : ∀ u_H : V_H, energyNorm a
      ((idealCorrector h_a (fineScaleSubmodule ι hι V_H) (u_H : V) : V) - Q_tilde (u_H : V)) ≤
      ε_tot * ‖(u_H : V)‖ :=
    energyNorm_idealCorrector_sub_adaptiveMixed_le a a_ref h_a h_ref hsym a_cell hsum_cell
      hsym_cell hpsd_cell V_H (fineScaleSubmodule ι hι V_H) W_loc a_loc a_ref_loc hsum_loc
      hloc_psd active C_ovl hcard hsupp tol htol hbdd_ind hker hβ hbdd hpert_loc
  let h_pg := pgLodForm_isCoercive_of_perturbation h_a hsym V_H
    (fineScaleSubmodule ι hι V_H) Q_tilde hα hβ hCI hε_tot hcoer hbdd hstab hpert_tilde hsmall
  have hcoer_pg : ∀ u_H : V_H, (α / C_I ^ 2 - ε_tot * Real.sqrt β) * ‖u_H‖ ^ 2 ≤
      pgLodForm a Q_tilde V_H u_H u_H :=
    fun u_H ↦ pgLodForm_coercive_of_perturbation h_a hsym V_H
      (fineScaleSubmodule ι hι V_H) Q_tilde hα hβ hCI hε_tot hcoer hbdd hstab
      hpert_tilde u_H
  have hQ_fine : ∀ u_H : V_H, Q_tilde (u_H : V) ∈ fineScaleSubmodule ι hι V_H := fun u_H ↦
    adaptiveMixedCorrector_mem a a_ref h_a h_ref hW_sub a_loc a_ref_loc V_H tol (u_H : V)
  exact (pgLod_convergence_of_perturbation h_a hsym ι hι V_H Q_tilde h_ideal h_pg hα hβ hα_id
    (sub_pos.mpr hsmall) hCI.le hCf hHh hε_tot hcoer hbdd hcoer_id hcoer_pg hstab
    hfine hpert_tilde hQ_fine f).1

end AdaptiveMixedMethod

section NonVacuityWitness

private def adaptWitnessProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 0

private def adaptWitnessProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 1

private def adaptWitnessBilin (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  adaptWitnessProj0.smulRight adaptWitnessProj0 +
    c • adaptWitnessProj1.smulRight adaptWitnessProj1 +
    adaptWitnessProj0.smulRight adaptWitnessProj1 +
    adaptWitnessProj1.smulRight adaptWitnessProj0

private theorem adaptWitnessBilin_apply (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    adaptWitnessBilin c u v =
      u 0 * v 0 + c * (u 1 * v 1) + u 0 * v 1 + u 1 * v 0 := by
  simp only [adaptWitnessBilin, adaptWitnessProj0, adaptWitnessProj1, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private theorem adaptWitnessBilin_isCoercive_two : IsCoercive (adaptWitnessBilin 2) := by
  refine ⟨1 / 3, by norm_num, fun u ↦ ?_⟩
  rw [adaptWitnessBilin_apply, mul_assoc, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (2 * u 0 + 3 * u 1), sq_nonneg (u 1)]

private theorem adaptWitnessBilin_isCoercive_three : IsCoercive (adaptWitnessBilin 3) := by
  refine ⟨1 / 3, by norm_num, fun u ↦ ?_⟩
  rw [adaptWitnessBilin_apply, mul_assoc, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (2 * u 0 + 3 * u 1), sq_nonneg (u 1)]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: compares `adaptWitnessBilin 3` against
reference `adaptWitnessBilin 2`, yielding a strictly positive adaptive indicator `E > 0`,
recomputed matrix on small `tol`, reused reference corrector on large `tol`, and verification of
`FiniteElement.energyNorm_localCorrector_sub_ref_le_indicator`. -/
theorem exists_adaptiveLOD_witness :
    ∃ (a a_ref : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_a : IsCoercive a) (h_ref : IsCoercive a_ref)
      (V_H W_loc : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : CompleteSpace W_loc),
      0 < adaptiveIndicator a a_ref a a_ref W_loc h_ref V_H ∧
      adaptiveMixedCorrector a a_ref h_a h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a)
        (fun _ ↦ a_ref) V_H 10 (EuclideanSpace.single 0 1) =
          (localCorrector h_ref (fun _ : Unit ↦ W_loc) (fun _ ↦ a_ref) ()
            (EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let V_H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
  let W_loc : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e1}
  have hcomp_W : CompleteSpace W_loc := by
    have : FiniteDimensional ℝ W_loc := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e1)
    exact FiniteDimensional.completeSpace ℝ _
  have ha_sym : ∀ x y : EuclideanSpace ℝ (Fin 2),
      adaptWitnessBilin 3 x y = adaptWitnessBilin 3 y x := by
    intro x y; rw [adaptWitnessBilin_apply, adaptWitnessBilin_apply]; ring
  have hcoer3 : ∀ v : EuclideanSpace ℝ (Fin 2), (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ adaptWitnessBilin 3 v v :=
    fun v ↦ by
      rw [adaptWitnessBilin_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (2 * v 0 + 3 * v 1), sq_nonneg (v 1)]
  have hcoer2 : ∀ v : EuclideanSpace ℝ (Fin 2), (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ adaptWitnessBilin 2 v v :=
    fun v ↦ by
      rw [adaptWitnessBilin_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (2 * v 0 + 3 * v 1), sq_nonneg (v 1)]
  have hdom_witness : ∀ (w : V_H) (z : W_loc),
      |adaptivePerturbationResidual (adaptWitnessBilin 3) (adaptWitnessBilin 2)
        (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two
        (w : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))| ≤
        6 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) *
          energyNorm (adaptWitnessBilin 3) (z : EuclideanSpace ℝ (Fin 2)) := by
    intro w z
    have hinv : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hnorm_w : ‖(w : EuclideanSpace ℝ (Fin 2))‖ ≤
        Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) := by
      have hw := sqrt_mul_norm_le_energyNorm (by norm_num : (0 : ℝ) ≤ 1 / 3) hcoer3
        (w : EuclideanSpace ℝ (Fin 2))
      have h13 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h13] at hw
      calc ‖(w : EuclideanSpace ℝ (Fin 2))‖
          = Real.sqrt 3 * (1 / Real.sqrt 3 * ‖(w : EuclideanSpace ℝ (Fin 2))‖) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) :=
            mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg 3)
    have hnorm_z : ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤
        Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (z : EuclideanSpace ℝ (Fin 2)) := by
      have hz := sqrt_mul_norm_le_energyNorm (by norm_num : (0 : ℝ) ≤ 1 / 3) hcoer3
        (z : EuclideanSpace ℝ (Fin 2))
      have h13 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h13] at hz
      calc ‖(z : EuclideanSpace ℝ (Fin 2))‖
          = Real.sqrt 3 * (1 / Real.sqrt 3 * ‖(z : EuclideanSpace ℝ (Fin 2))‖) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (z : EuclideanSpace ℝ (Fin 2)) :=
            mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg 3)
    set q_ref := (localCorrector adaptWitnessBilin_isCoercive_two (fun _ : Unit ↦ W_loc)
      (fun _ ↦ adaptWitnessBilin 2) () (w : EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2))
    have hq_norm : ‖q_ref‖ ≤ Real.sqrt 3 * energyNorm (adaptWitnessBilin 2) q_ref := by
      have hq := sqrt_mul_norm_le_energyNorm (by norm_num : (0 : ℝ) ≤ 1 / 3) hcoer2 q_ref
      have h13 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h13] at hq
      calc ‖q_ref‖
          = Real.sqrt 3 * (1 / Real.sqrt 3 * ‖q_ref‖) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ Real.sqrt 3 * energyNorm (adaptWitnessBilin 2) q_ref :=
            mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg 3)
    have hq_E2 : energyNorm (adaptWitnessBilin 2) q_ref ≤
        energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) := by
      have hq_id : q_ref = (idealCorrector adaptWitnessBilin_isCoercive_two W_loc
          (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) :=
        congrArg Subtype.val (eq_idealCorrector adaptWitnessBilin_isCoercive_two W_loc fun z hz ↦
          apply_localCorrector_eq adaptWitnessBilin_isCoercive_two (fun _ : Unit ↦ W_loc)
            (fun _ ↦ adaptWitnessBilin 2) () (w : EuclideanSpace ℝ (Fin 2)) hz)
      have hsym2 : ∀ x y : EuclideanSpace ℝ (Fin 2),
          adaptWitnessBilin 2 x y = adaptWitnessBilin 2 y x := fun x y ↦ by
        rw [adaptWitnessBilin_apply, adaptWitnessBilin_apply]; ring
      have hle2 := energyNorm_idealCorrector_le adaptWitnessBilin_isCoercive_two hsym2 W_loc
        (w : EuclideanSpace ℝ (Fin 2))
      have h23 : energyNorm (adaptWitnessBilin 2) (w : EuclideanSpace ℝ (Fin 2)) ≤
          energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) := by
        rw [energyNorm_def, energyNorm_def]
        apply Real.sqrt_le_sqrt
        rw [adaptWitnessBilin_apply, adaptWitnessBilin_apply]
        nlinarith [sq_nonneg ((w : EuclideanSpace ℝ (Fin 2)) 1)]
      exact (hq_id ▸ hle2).trans h23
    have hres_eq : adaptivePerturbationResidual (adaptWitnessBilin 3) (adaptWitnessBilin 2)
        (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two
        (w : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) =
        ((w : EuclideanSpace ℝ (Fin 2)) 1 - q_ref 1) * (z : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [adaptivePerturbationResidual_def]
      dsimp only
      change (adaptWitnessBilin 3 (w : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) -
          adaptWitnessBilin 2 (w : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))) -
          (adaptWitnessBilin 3 q_ref (z : EuclideanSpace ℝ (Fin 2)) -
            adaptWitnessBilin 2 q_ref (z : EuclideanSpace ℝ (Fin 2))) = _
      simp only [adaptWitnessBilin_apply]
      ring
    rw [hres_eq, abs_mul]
    have hw1_le : |(w : EuclideanSpace ℝ (Fin 2)) 1| ≤ ‖(w : EuclideanSpace ℝ (Fin 2))‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (w : EuclideanSpace ℝ (Fin 2)) 1
    have hq1_le : |q_ref 1| ≤ ‖q_ref‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q_ref 1
    have hz1_le : |(z : EuclideanSpace ℝ (Fin 2)) 1| ≤ ‖(z : EuclideanSpace ℝ (Fin 2))‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (z : EuclideanSpace ℝ (Fin 2)) 1
    have h_diff : |(w : EuclideanSpace ℝ (Fin 2)) 1 - q_ref 1| ≤
        2 * Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) := by
      calc |(w : EuclideanSpace ℝ (Fin 2)) 1 - q_ref 1|
          ≤ |(w : EuclideanSpace ℝ (Fin 2)) 1| + |q_ref 1| := abs_sub _ _
        _ ≤ ‖(w : EuclideanSpace ℝ (Fin 2))‖ + ‖q_ref‖ := add_le_add hw1_le hq1_le
        _ ≤ Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) +
              Real.sqrt 3 * energyNorm (adaptWitnessBilin 2) q_ref :=
            add_le_add hnorm_w hq_norm
        _ ≤ Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) +
              Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) :=
            add_le_add (le_rfl) (mul_le_mul_of_nonneg_left hq_E2 (Real.sqrt_nonneg 3))
        _ = 2 * Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) := by
            ring
    have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc |(w : EuclideanSpace ℝ (Fin 2)) 1 - q_ref 1| * |(z : EuclideanSpace ℝ (Fin 2)) 1|
        ≤ (2 * Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2))) *
            (Real.sqrt 3 * energyNorm (adaptWitnessBilin 3) (z : EuclideanSpace ℝ (Fin 2))) :=
          mul_le_mul h_diff (hz1_le.trans hnorm_z) (abs_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 3)) (energyNorm_nonneg _ _))
      _ = 6 * energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) *
            energyNorm (adaptWitnessBilin 3) (z : EuclideanSpace ℝ (Fin 2)) := by
          calc _ = 2 * (Real.sqrt 3 * Real.sqrt 3) *
                energyNorm (adaptWitnessBilin 3) (w : EuclideanSpace ℝ (Fin 2)) *
                energyNorm (adaptWitnessBilin 3) (z : EuclideanSpace ℝ (Fin 2)) := by ring
            _ = _ := by rw [hsqrt3_sq]; ring
  have hle6 := adaptiveIndicator_le_of_bound (adaptWitnessBilin 3) (adaptWitnessBilin 2)
    (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two V_H
    (M := 6) (by norm_num) hdom_witness
  have hbdd_ind := hle6.1
  have hind_le10 : adaptiveIndicator (adaptWitnessBilin 3) (adaptWitnessBilin 2)
      (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two V_H ≤
      10 :=
    hle6.2.trans (by norm_num)
  refine ⟨adaptWitnessBilin 3, adaptWitnessBilin 2, adaptWitnessBilin_isCoercive_three,
    adaptWitnessBilin_isCoercive_two, V_H, W_loc, hcomp_W, ?_, ?_⟩
  · let w0 : V_H := ⟨e0, Submodule.subset_span (Set.mem_singleton e0)⟩
    let z0 : W_loc := ⟨(1 / Real.sqrt 3) • e1,
      W_loc.smul_mem _ (Submodule.subset_span (Set.mem_singleton e1))⟩
    have hw0_val : adaptWitnessBilin 3 (w0 : EuclideanSpace ℝ (Fin 2))
        (w0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
      change adaptWitnessBilin 3 e0 e0 = 1
      simp [adaptWitnessBilin_apply, e0]
    have hz0_val : adaptWitnessBilin 3 (z0 : EuclideanSpace ℝ (Fin 2))
        (z0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
      change adaptWitnessBilin 3 ((1 / Real.sqrt 3) • e1) ((1 / Real.sqrt 3) • e1) = 1
      rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
      have he1_val : adaptWitnessBilin 3 e1 e1 = 3 := by simp [adaptWitnessBilin_apply, e1]
      rw [he1_val]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hsq3]
      nlinarith [hsq3]
    set q0 := (localCorrector adaptWitnessBilin_isCoercive_two (fun _ : Unit ↦ W_loc)
      (fun _ ↦ adaptWitnessBilin 2) () (w0 : EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2))
    have hq0_mem : q0 ∈ W_loc :=
      (localCorrector adaptWitnessBilin_isCoercive_two (fun _ : Unit ↦ W_loc)
        (fun _ ↦ adaptWitnessBilin 2) () (w0 : EuclideanSpace ℝ (Fin 2))).2
    rw [Submodule.mem_span_singleton] at hq0_mem
    rcases hq0_mem with ⟨c, hc⟩
    have hq0_var := apply_localCorrector_eq adaptWitnessBilin_isCoercive_two (fun _ : Unit ↦ W_loc)
      (fun _ ↦ adaptWitnessBilin 2) () e0 (Submodule.subset_span (Set.mem_singleton e1))
    change adaptWitnessBilin 2 q0 e1 = adaptWitnessBilin 2 e0 e1 at hq0_var
    rw [← hc, map_smul, smul_apply, smul_eq_mul, adaptWitnessBilin_apply,
      adaptWitnessBilin_apply] at hq0_var
    have hc_val : c = 1 / 2 := by
      simp [e0, e1] at hq0_var
      linarith
    have hq0_eq : q0 = (1 / 2 : ℝ) • e1 := by rw [← hc, hc_val]
    have hres_sq : 0 < adaptivePerturbationResidual (adaptWitnessBilin 3) (adaptWitnessBilin 2)
        (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two
        (w0 : EuclideanSpace ℝ (Fin 2)) (z0 : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
      rw [adaptivePerturbationResidual_def]
      dsimp only
      change 0 < ((adaptWitnessBilin 3 e0 ((1 / Real.sqrt 3) • e1) -
          adaptWitnessBilin 2 e0 ((1 / Real.sqrt 3) • e1)) -
          (adaptWitnessBilin 3 q0 ((1 / Real.sqrt 3) • e1) -
            adaptWitnessBilin 2 q0 ((1 / Real.sqrt 3) • e1))) ^ 2
      have hval : (adaptWitnessBilin 3 e0 ((1 / Real.sqrt 3) • e1) -
            adaptWitnessBilin 2 e0 ((1 / Real.sqrt 3) • e1)) -
            (adaptWitnessBilin 3 q0 ((1 / Real.sqrt 3) • e1) -
              adaptWitnessBilin 2 q0 ((1 / Real.sqrt 3) • e1)) =
          -(1 / (2 * Real.sqrt 3)) := by
        rw [hq0_eq]
        simp only [adaptWitnessBilin_apply, PiLp.smul_apply, smul_eq_mul, e0, e1]
        norm_num
        ring
      rw [hval, neg_sq]
      exact sq_pos_of_pos (by positivity)
    have hmem : adaptivePerturbationResidual (adaptWitnessBilin 3) (adaptWitnessBilin 2)
        (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two
        (w0 : EuclideanSpace ℝ (Fin 2)) (z0 : EuclideanSpace ℝ (Fin 2)) ^ 2 ∈
        adaptiveIndicatorSet (adaptWitnessBilin 3) (adaptWitnessBilin 2)
          (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two V_H :=
      Or.inr ⟨w0, z0, by linarith, hw0_val.le, by linarith, hz0_val.le, rfl⟩
    have hle_sq : adaptivePerturbationResidual (adaptWitnessBilin 3) (adaptWitnessBilin 2)
        (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two
        (w0 : EuclideanSpace ℝ (Fin 2)) (z0 : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤
        adaptiveIndicatorSq (adaptWitnessBilin 3) (adaptWitnessBilin 2)
          (adaptWitnessBilin 3) (adaptWitnessBilin 2) W_loc adaptWitnessBilin_isCoercive_two
          V_H := by
      rw [adaptiveIndicatorSq_def]
      exact le_csSup hbdd_ind hmem
    rw [adaptiveIndicator_def]
    exact Real.sqrt_pos.mpr (hres_sq.trans_le hle_sq)
  · rw [adaptiveMixedCorrector_apply, Finset.univ_unique, Finset.sum_singleton]
    dsimp only [adaptiveMixedLocalCorrector]
    split_ifs with h
    · rfl
    · exact absurd hind_le10 h

end NonVacuityWitness

end FiniteElement

end

end
