module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HyperbolicOperators

/-!
# Regularized Hyperbolic `H^r` Energy Estimates and Classical `L²` Uniqueness

This module constructs the Friedrichs-mollified hyperbolic operator on `Fin M → H^r(ℝ^d, ℂ)` and
proves:

1. **Regularized spatial operators** (`mollifierLift1CLM`, `mollDerivCLM`, `mollVecCLM`,
   `mollDerivVecCLM`, `regOpCLM`, `regForcing`): continuity on `[0, T]`, inclusion compatibility,
   and uniform-in-`ε` `H^{r - 1}` time-derivative bounds (`exists_uniform_reg_dt_bound`).
2. **Uniform-in-`ε` `H^r` energy estimate (`1 ≤ r`)** (`exists_uniform_reg_energy_constants`):
   produces `(C_E > 0, γ ≥ 0)` independent of `ε > 0`, `u`, and `F` via `BesselCommutator` and
   `hermitian_ibp_bessel`.
3. **Classical `L²` uniqueness** (`unique_classical_solution_core`): proves `[0, T]`-uniqueness
   for any two classical `H^s` (`1 ≤ s`) solutions with matching initial data and forcing.

## Main declarations

* `TauCeti.mollifierLift1CLM`, `TauCeti.mollDerivCLM`, `TauCeti.mollVecCLM`,
  `TauCeti.mollDerivVecCLM`, `TauCeti.IsUniformHyperbolic.regOpCLM`,
  `TauCeti.IsUniformHyperbolic.regForcing`
* `TauCeti.IsUniformHyperbolic.exists_uniform_reg_energy_constants`
* `TauCeti.IsUniformHyperbolic.unique_classical_solution_core`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Set
open BesselPotentialSpace (inclusion besselLineDerivCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv ContDiff Topology

namespace TauCeti

section RegularizedEnergy

variable {d M : ℕ}

/-- Smoothing lift `J_ε : H^r →L[ℂ] H^{r + 1}` (`ε > 0`) obtained from `mollifierLiftCLM`. -/
def mollifierLift1CLM (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r + 1}(CoordinateSpace d, ℂ) :=
  inclusion (show r + 1 ≤ r + 2 by linarith) ∘L mollifierLiftCLM r hε

/-- Regularized coordinate derivative `∂_j J_ε : H^r →L[ℂ] H^r` (`ε > 0`). -/
def mollDerivCLM (r : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r}(CoordinateSpace d, ℂ) :=
  inclusion (show r ≤ r + 1 - 1 by linarith) ∘L
    besselLineDerivCLM (r + 1) (single j (1 : ℝ)) ∘L mollifierLift1CLM r hε

theorem inclusion_mollifierLift1CLM (r : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : H^{r}(CoordinateSpace d, ℂ)) :
    inclusion (show r ≤ r + 1 by linarith) (mollifierLift1CLM r hε u) = mollifierCLM r ε u := by
  have h1 : inclusion (show r ≤ r + 1 by linarith) (mollifierLift1CLM r hε u) =
      inclusion (show r ≤ r + 2 by linarith) (mollifierLiftCLM r hε u) :=
    BesselPotentialSpace.ext (by simp [mollifierLift1CLM])
  rw [h1, inclusion_mollifierLiftCLM]

theorem inclusion_mollDerivCLM_sub_one (r : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (u : H^{r}(CoordinateSpace d, ℂ)) :
    inclusion (sub_le_self r zero_le_one) (mollDerivCLM r hε j u) =
      besselLineDerivCLM r (single j (1 : ℝ)) (mollifierCLM r ε u) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_inclusion, mollDerivCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.toDistr_besselLineDerivCLM,
    BesselPotentialSpace.toDistr_besselLineDerivCLM,
    ← BesselPotentialSpace.toDistr_inclusion (show r ≤ r + 1 by linarith),
    inclusion_mollifierLift1CLM]

theorem norm_inclusion_mollDerivCLM_le (r : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (u : H^{r}(CoordinateSpace d, ℂ)) :
    ‖inclusion (sub_le_self r zero_le_one) (mollDerivCLM r hε j u)‖ ≤ 2 * π * ‖u‖ := by
  rw [inclusion_mollDerivCLM_sub_one]
  have h1 := (besselLineDerivCLM r (single j (1 : ℝ))).le_of_opNorm_le
    (BesselPotentialSpace.norm_besselLineDerivCLM_le r (single j (1 : ℝ))) (mollifierCLM r ε u)
  have hsing : ‖single j (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 j
  rw [hsing, mul_one] at h1
  have h2 := (mollifierCLM r ε).le_of_opNorm_le (norm_mollifierCLM_le_one r ε) u
  rw [one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem inclusion_mollDerivCLM {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (u : H^{r₂}(CoordinateSpace d, ℂ)) :
    inclusion h12 (mollDerivCLM r₂ hε j u) = mollDerivCLM r₁ hε j (inclusion h12 u) := by
  refine BesselPotentialSpace.ext ?_
  simp only [mollDerivCLM, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_besselLineDerivCLM]
  rw [← BesselPotentialSpace.toDistr_inclusion (show r₂ ≤ r₂ + 1 by linarith),
    inclusion_mollifierLift1CLM,
    ← BesselPotentialSpace.toDistr_inclusion (show r₁ ≤ r₁ + 1 by linarith),
    inclusion_mollifierLift1CLM,
    ← BesselPotentialSpace.toDistr_inclusion h12, inclusion_mollifierCLM]

theorem mollDerivCLM_inclusion_succ (r : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (v : H^{r + 1}(CoordinateSpace d, ℂ)) :
    mollDerivCLM r hε j (inclusion (show r ≤ r + 1 by linarith) v) =
      mollifierCLM r ε
        (inclusion (show r ≤ r + 1 - 1 by linarith)
          (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) v)) := by
  refine BesselPotentialSpace.ext ?_
  have hcomm : inclusion (show r ≤ r + 1 - 1 by linarith)
      (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (mollifierCLM (r + 1) ε v)) =
      mollifierCLM r ε (inclusion (show r ≤ r + 1 - 1 by linarith)
        (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) v)) := by
    rw [besselLineDerivCLM_mollifierCLM, inclusion_mollifierCLM]
  rw [← hcomm]
  simp only [mollDerivCLM, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_besselLineDerivCLM]
  rw [← BesselPotentialSpace.toDistr_inclusion (show r ≤ r + 1 by linarith),
    inclusion_mollifierLift1CLM, ← inclusion_mollifierCLM (show r ≤ r + 1 by linarith),
    BesselPotentialSpace.toDistr_inclusion]

/-- Componentwise Friedrichs mollifier on `Fin M → H^r(ℝ^d, ℂ)`. -/
def mollVecCLM (r ε : ℝ) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  ContinuousLinearMap.pi fun α ↦ (mollifierCLM r ε).comp (ContinuousLinearMap.proj α)

@[simp]
theorem mollVecCLM_apply (r ε : ℝ) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    mollVecCLM r ε u α = mollifierCLM r ε (u α) := by
  rfl

/-- Componentwise regularized spatial derivative `∂_j J_ε` on `Fin M → H^r(ℝ^d, ℂ)`. -/
def mollDerivVecCLM (r : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  ContinuousLinearMap.pi fun α ↦ (mollDerivCLM r hε j).comp (ContinuousLinearMap.proj α)

@[simp]
theorem mollDerivVecCLM_apply (r : ℝ) {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    mollDerivVecCLM r hε j u α = mollDerivCLM r hε j (u α) := by
  rfl

variable {T c₀ C₀ : ℝ}
  {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}

/-- Regularized spatial operator
`L_ε(t) u := -A₀(t)⁻¹ (∑_j J_ε (A_j(t) ∂_j J_ε u) + B(t) u)` on `Fin M → H^r` (`r ≥ 0`). -/
def IsUniformHyperbolic.regOpCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  -(h.A₀InvMatCLM hr t ∘L
    ((∑ j : Fin d, mollVecCLM r ε ∘L h.AMatCLM hr j t ∘L mollDerivVecCLM r hε j) +
      h.BMatCLM hr t))

@[simp]
theorem IsUniformHyperbolic.regOpCLM_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    h.regOpCLM hr hε t u =
      -(h.A₀InvMatCLM hr t
        ((∑ j : Fin d, mollVecCLM r ε (h.AMatCLM hr j t (mollDerivVecCLM r hε j u))) +
          h.BMatCLM hr t u)) := by
  simp [IsUniformHyperbolic.regOpCLM]

/-- Regularized ODE forcing `g(t) := A₀(t)⁻¹ F(t)` on `Fin M → H^r` (`r ≥ 0`). -/
def IsUniformHyperbolic.regForcing (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (F : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ)) (t : ℝ) :
    Fin M → H^{r}(CoordinateSpace d, ℂ) :=
  h.A₀InvMatCLM hr t (F t)

@[simp]
theorem IsUniformHyperbolic.regForcing_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (F : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ)) (t : ℝ) :
    h.regForcing hr F t = h.A₀InvMatCLM hr t (F t) := by
  rfl

private lemma continuousOn_clm_comp {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {S : Set ℝ} {f : ℝ → Y →L[ℂ] Z} {g : ℝ → X →L[ℂ] Y}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t ↦ f t ∘L g t) S :=
  ((ContinuousLinearMap.compL ℂ X Y Z).continuous.comp_continuousOn hf).clm_apply hg

theorem IsUniformHyperbolic.continuousOn_regOpCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun t ↦ h.regOpCLM hr hε t) (Icc 0 T) := by
  have hsum : ContinuousOn (fun t ↦ ∑ j : Fin d,
      mollVecCLM r ε ∘L h.AMatCLM hr j t ∘L mollDerivVecCLM r hε j) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ ↦
      continuousOn_clm_comp continuousOn_const
        (continuousOn_clm_comp (h.continuousOn_AMatCLM hr j) continuousOn_const)
  exact (continuousOn_clm_comp (h.continuousOn_A₀InvMatCLM hr)
    (hsum.add (h.continuousOn_BMatCLM hr))).neg

theorem IsUniformHyperbolic.continuousOn_regForcing (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) {F : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ)}
    (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (h.regForcing hr F) (Icc 0 T) :=
  (h.continuousOn_A₀InvMatCLM hr).clm_apply hF

theorem IsUniformHyperbolic.A₀MatCLM_apply_reg_rhs (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (u f : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    h.A₀MatCLM hr t (h.regOpCLM hr hε t u + h.A₀InvMatCLM hr t f) =
      f - h.BMatCLM hr t u -
        ∑ j : Fin d, mollVecCLM r ε (h.AMatCLM hr j t (mollDerivVecCLM r hε j u)) := by
  simp only [IsUniformHyperbolic.regOpCLM, neg_apply, ContinuousLinearMap.comp_apply,
    map_add, map_neg, h.A₀MatCLM_apply_A₀InvMatCLM, add_apply, sum_apply]
  abel

/-- Uniform-in-`ε` `H^{r - 1}` bound on the time derivative of a regularized ODE state (`1 ≤ r`). -/
theorem IsUniformHyperbolic.exists_uniform_reg_dt_bound
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {r : ℝ} (hr1 : 1 ≤ r) :
    ∃ C_dt : ℝ, 0 ≤ C_dt ∧ ∀ {ε : ℝ} (hε : 0 < ε) {t : ℝ}, t ∈ Icc 0 T →
      ∀ (u f : Fin M → H^{r}(CoordinateSpace d, ℂ)) (β : Fin M),
        ‖inclusion (sub_le_self r zero_le_one)
            (h.regOpCLM (zero_le_one.trans hr1) hε t u β +
              h.A₀InvMatCLM (zero_le_one.trans hr1) t f β)‖ ≤
          C_dt * (vecNorm u + vecNorm f) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hr_sub : 0 ≤ r - 1 := sub_nonneg.mpr hr1
  obtain ⟨K, hK0, hK⟩ := h.exists_uniform_coeff_bounds hr_sub
  let C_inner : ℝ := ((d : ℝ) * (M : ℝ) * K * (2 * π) + (M : ℝ) * K + 1)
  have hCi0 : 0 ≤ C_inner := by positivity
  let C_dt : ℝ := (M : ℝ) * K * C_inner
  refine ⟨C_dt, by positivity, fun {ε} hε {t} ht u f β ↦ ?_⟩
  let rhs : Fin M → H^{r}(CoordinateSpace d, ℂ) :=
    f - h.BMatCLM hr0 t u -
      ∑ j : Fin d, mollVecCLM r ε (h.AMatCLM hr0 j t (mollDerivVecCLM r hε j u))
  have hrhs_eq : h.regOpCLM hr0 hε t u + h.A₀InvMatCLM hr0 t f = h.A₀InvMatCLM hr0 t rhs := by
    have h1 := congrArg (h.A₀InvMatCLM hr0 t) (h.A₀MatCLM_apply_reg_rhs hr0 hε t u f)
    rwa [h.A₀InvMatCLM_apply_A₀MatCLM] at h1
  have hinc_eq : inclusion (sub_le_self r zero_le_one)
      (h.regOpCLM hr0 hε t u β + h.A₀InvMatCLM hr0 t f β) =
      ∑ γ : Fin M, h.mulA₀InvCLM hr_sub t β γ (inclusion (sub_le_self r zero_le_one) (rhs γ)) := by
    have hpt := congrArg (fun z : Fin M → H^{r}(CoordinateSpace d, ℂ) ↦ z β) hrhs_eq
    change inclusion (sub_le_self r zero_le_one) ((h.regOpCLM hr0 hε t u + h.A₀InvMatCLM hr0 t f) β)
      = _
    rw [hpt, h.A₀InvMatCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact h.inclusion_mulA₀InvCLM hr_sub (sub_le_self r zero_le_one) t β γ (rhs γ)
  rw [hinc_eq]
  have hrhs_bd : ∀ γ : Fin M,
      ‖inclusion (sub_le_self r zero_le_one) (rhs γ)‖ ≤ C_inner * (vecNorm u + vecNorm f) := by
    intro γ
    have h1 : ‖inclusion (sub_le_self r zero_le_one) (f γ)‖ ≤ vecNorm f :=
      (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans (norm_apply_le_vecNorm f γ)
    have h2 : ‖inclusion (sub_le_self r zero_le_one) (h.BMatCLM hr0 t u γ)‖ ≤
        (M : ℝ) * K * vecNorm u := by
      rw [h.BMatCLM_apply, map_sum]
      calc ‖∑ α : Fin M, inclusion (sub_le_self r zero_le_one) (h.mulBCLM hr0 t γ α (u α))‖
          ≤ ∑ α : Fin M, ‖inclusion (sub_le_self r zero_le_one) (h.mulBCLM hr0 t γ α (u α))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _α : Fin M, K * vecNorm u := Finset.sum_le_sum fun α _ ↦ by
            rw [h.inclusion_mulBCLM hr_sub (sub_le_self r zero_le_one)]
            refine ((h.mulBCLM hr_sub t γ α).le_of_opNorm_le (hK t ht γ α).2.2.1 _).trans ?_
            exact mul_le_mul_of_nonneg_left
              ((BesselPotentialSpace.norm_inclusion_apply_le _ _).trans (norm_apply_le_vecNorm u α))
              hK0
        _ = (M : ℝ) * K * vecNorm u := by simp [mul_assoc]
    have h3 : ‖inclusion (sub_le_self r zero_le_one)
          ((∑ j : Fin d, mollVecCLM r ε (h.AMatCLM hr0 j t (mollDerivVecCLM r hε j u))) γ)‖ ≤
        (d : ℝ) * (M : ℝ) * K * (2 * π) * vecNorm u := by
      rw [Finset.sum_apply, map_sum]
      calc ‖∑ j : Fin d, inclusion (sub_le_self r zero_le_one)
              (mollifierCLM r ε (h.AMatCLM hr0 j t (mollDerivVecCLM r hε j u) γ))‖
          ≤ ∑ j : Fin d, ‖inclusion (sub_le_self r zero_le_one)
              (mollifierCLM r ε (h.AMatCLM hr0 j t (mollDerivVecCLM r hε j u) γ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, (M : ℝ) * K * (2 * π) * vecNorm u := Finset.sum_le_sum fun j _ ↦ by
            rw [inclusion_mollifierCLM]
            have hm := (mollifierCLM (r - 1) ε).le_of_opNorm_le
              (norm_mollifierCLM_le_one (r - 1) ε)
              (inclusion (sub_le_self r zero_le_one)
                (h.AMatCLM hr0 j t (mollDerivVecCLM r hε j u) γ))
            rw [one_mul] at hm
            refine hm.trans ?_
            rw [h.AMatCLM_apply, map_sum]
            calc ‖∑ α : Fin M, inclusion (sub_le_self r zero_le_one)
                    (h.mulACLM hr0 j t γ α (mollDerivCLM r hε j (u α)))‖
                ≤ ∑ α : Fin M, ‖inclusion (sub_le_self r zero_le_one)
                    (h.mulACLM hr0 j t γ α (mollDerivCLM r hε j (u α)))‖ := norm_sum_le _ _
              _ ≤ ∑ _α : Fin M, K * (2 * π * vecNorm u) := Finset.sum_le_sum fun α _ ↦ by
                  rw [h.inclusion_mulACLM hr_sub (sub_le_self r zero_le_one)]
                  refine ((h.mulACLM hr_sub j t γ α).le_of_opNorm_le
                    ((hK t ht γ α).2.2.2.2.2.2 j).1 _).trans ?_
                  refine mul_le_mul_of_nonneg_left ?_ hK0
                  exact (norm_inclusion_mollDerivCLM_le r hε j (u α)).trans
                    (mul_le_mul_of_nonneg_left (norm_apply_le_vecNorm u α) (by positivity))
              _ = (M : ℝ) * K * (2 * π) * vecNorm u := by simp; ring
        _ = (d : ℝ) * (M : ℝ) * K * (2 * π) * vecNorm u := by simp; ring
    have hsplit : inclusion (sub_le_self r zero_le_one) (rhs γ) =
        inclusion (sub_le_self r zero_le_one) (f γ) -
          inclusion (sub_le_self r zero_le_one) (h.BMatCLM hr0 t u γ) -
          inclusion (sub_le_self r zero_le_one)
            ((∑ j : Fin d, mollVecCLM r ε (h.AMatCLM hr0 j t (mollDerivVecCLM r hε j u))) γ) := by
      simp [rhs, map_sub]
    rw [hsplit]
    have htri : ∀ x y z : H^{r - 1}(CoordinateSpace d, ℂ), ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
      fun x y z ↦ (norm_sub_le (x - y) z).trans (add_le_add (norm_sub_le x y) le_rfl)
    have htot := (htri _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
    have hnn_u := vecNorm_nonneg u
    have hnn_f := vecNorm_nonneg f
    have hdmK : 0 ≤ (d : ℝ) * (M : ℝ) * K * (2 * π) + (M : ℝ) * K := by positivity
    dsimp only [C_inner]
    nlinarith
  calc ‖∑ γ : Fin M, h.mulA₀InvCLM hr_sub t β γ (inclusion (sub_le_self r zero_le_one) (rhs γ))‖
      ≤ ∑ γ : Fin M,
          ‖h.mulA₀InvCLM hr_sub t β γ (inclusion (sub_le_self r zero_le_one) (rhs γ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _γ : Fin M, K * (C_inner * (vecNorm u + vecNorm f)) := Finset.sum_le_sum fun γ _ ↦
        ((h.mulA₀InvCLM hr_sub t β γ).le_of_opNorm_le (hK t ht β γ).2.1 _).trans
          (mul_le_mul_of_nonneg_left (hrhs_bd γ) hK0)
    _ = C_dt * (vecNorm u + vecNorm f) := by simp [C_dt, mul_assoc]

private lemma slice_A_tg_mem (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (j : Fin d) {t : ℝ} (ht : t ∈ Icc 0 T) (α β : Fin M) :
    (fun x ↦ A j t x α β).HasTemperateGrowth := by
  have h1 := slice_tg h.hT (h.bdd_A j α β) t
  rwa [clampT_of_mem h.hT ht] at h1

private lemma slice_A_bd0_mem (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (j : Fin d) {t : ℝ} (ht : t ∈ Icc 0 T) (α β : Fin M) :
    ∃ C, ∀ x, ‖A j t x α β‖ ≤ C := by
  obtain ⟨C, hC⟩ := slice_bd0 h.hT (h.bdd_A j α β) t
  exact ⟨C, fun x ↦ by simpa [clampT_of_mem h.hT ht] using hC x⟩

private lemma mulAL2_eq_slice_mem (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (j : Fin d) {t : ℝ} (ht : t ∈ Icc 0 T) (α β : Fin M) :
    h.mulAL2 j t α β = scalarMulL2 (fun x ↦ A j t x α β)
      (slice_A_tg_mem h j ht α β).1.continuous (slice_A_bd0_mem h j ht α β) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [h.coeFn_mulAL2 j t α β f,
    coeFn_scalarMulL2 (fun x ↦ A j t x α β) _ _ f] with x h1 h2
  rw [h1, h2, clampT_of_mem h.hT ht]

private lemma sum_inner_mulDtA₀L2_le (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r K_op : ℝ} (hK_op0 : 0 ≤ K_op) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hK : ∀ α β, ‖h.mulDtA₀L2 ht α β‖ ≤ K_op) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    (∑ α : Fin M, ∑ β : Fin M, (⟪(u α).toLp, h.mulDtA₀L2 ht α β (u β).toLp⟫_ℂ).re) ≤
      (M : ℝ) * K_op * vecNorm u ^ 2 := by
  calc ∑ α : Fin M, ∑ β : Fin M, (⟪(u α).toLp, h.mulDtA₀L2 ht α β (u β).toLp⟫_ℂ).re
      ≤ ∑ α : Fin M, ∑ β : Fin M, K_op * (‖u α‖ * ‖u β‖) :=
        Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ by
          refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
          have h1 := (h.mulDtA₀L2 ht α β).le_of_opNorm_le (hK α β) (u β).toLp
          rw [BesselPotentialSpace.norm_toLp_eq] at h1 ⊢
          nlinarith [norm_nonneg (u α)]
    _ = K_op * ∑ α : Fin M, ∑ β : Fin M, ‖u α‖ * ‖u β‖ := by simp_rw [← Finset.mul_sum]
    _ ≤ K_op * ((M : ℝ) * vecNorm u * vecNorm u) :=
        mul_le_mul_of_nonneg_left (sum_sum_mul_le_mul_vecNorm u u) hK_op0
    _ = (M : ℝ) * K_op * vecNorm u ^ 2 := by ring

private lemma reg_energy_flux_bound (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r K_op C_comm ε : ℝ} (hr0 : 0 ≤ r) (hK_op0 : 0 ≤ K_op) (hC_comm0 : 0 ≤ C_comm)
    (hε : 0 < ε) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (j : Fin d)
    (hdA : ∀ α β x, ‖fderiv ℝ (fun y ↦ A j τ y α β) x (single j (1 : ℝ))‖ ≤ K_op)
    (hcomm : ∀ α β (v : H^{r}(CoordinateSpace d, ℂ)),
      ‖(h.mulACLM hr0 j τ α β v).toLp - h.mulAL2 j τ α β v.toLp‖ ≤
        C_comm * ‖inclusion (sub_le_self r zero_le_one) v‖)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    -(2 * ∑ α : Fin M, (⟪(u α).toLp,
        (mollifierCLM r ε (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j u) α)).toLp⟫_ℂ).re) ≤
      (2 * (M : ℝ) * C_comm * (2 * π) + (M : ℝ) * K_op) * vecNorm u ^ 2 := by
  let w : Fin M → H^{r + 1}(CoordinateSpace d, ℂ) := fun α ↦ mollifierLift1CLM r hε (u α)
  have hw_inc : ∀ α, inclusion (show r ≤ r + 1 by linarith) (w α) =
      mollifierCLM r ε (u α) := fun α ↦ inclusion_mollifierLift1CLM r hε (u α)
  have hw_der : ∀ β, inclusion (show r ≤ r + 1 - 1 by linarith)
        (besselLineDerivCLM (r + 1) (single j (1 : ℝ)) (w β)) =
      mollDerivCLM r hε j (u β) := fun _ ↦ rfl
  have hmove : ∀ α : Fin M,
      (⟪(u α).toLp,
        (mollifierCLM r ε (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j u) α)).toLp⟫_ℂ).re =
      (∑ β : Fin M, (⟪(mollifierCLM r ε (u α)).toLp,
        h.mulAL2 j τ α β (mollDerivCLM r hε j (u β)).toLp⟫_ℂ).re) +
      (∑ β : Fin M, (⟪(mollifierCLM r ε (u α)).toLp,
        (h.mulACLM hr0 j τ α β (mollDerivCLM r hε j (u β))).toLp -
          h.mulAL2 j τ α β (mollDerivCLM r hε j (u β)).toLp⟫_ℂ).re) := fun α ↦ by
    rw [toLp_mollifierCLM, ← adjoint_mollifierL2, ← toLp_mollifierCLM]
    have halp : (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j u) α).toLp =
        ∑ β : Fin M, (h.mulACLM hr0 j τ α β (mollDerivCLM r hε j (u β))).toLp := by
      rw [h.AMatCLM_apply, ← BesselPotentialSpace.toLpₗᵢ_apply, map_sum]
      simp_rw [BesselPotentialSpace.toLpₗᵢ_apply, mollDerivVecCLM_apply]
    rw [halp, inner_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [inner_sub_right, Complex.sub_re]
    ring
  simp_rw [hmove, Finset.sum_add_distrib]
  let Md : Fin M → Fin M →
      (Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace d))) := fun α β ↦
    scalarMulL2 (fun x ↦ fderiv ℝ (fun y ↦ A j τ y α β) x (single j (1 : ℝ)))
      (Function.HasTemperateGrowth.fderiv_apply
        (slice_A_tg_mem h j hτ α β) (single j (1 : ℝ))).1.continuous
      ⟨K_op, fun x ↦ hdA α β x⟩
  have hibp := hermitian_ibp_bessel r j (A := A j τ) (h.hA_herm j τ hτ)
    (slice_A_tg_mem h j hτ) (slice_A_bd0_mem h j hτ) (fun α β ↦ ⟨K_op, fun x ↦ hdA α β x⟩) w
  have hmain_eq : 2 * ∑ α : Fin M, ∑ β : Fin M,
        (⟪(mollifierCLM r ε (u α)).toLp,
          h.mulAL2 j τ α β (mollDerivCLM r hε j (u β)).toLp⟫_ℂ).re =
      -(∑ α : Fin M, ∑ β : Fin M,
        (⟪(mollifierCLM r ε (u α)).toLp, Md α β (mollifierCLM r ε (u β)).toLp⟫_ℂ).re) := by
    simpa only [hw_inc, hw_der, mulAL2_eq_slice_mem h j hτ, Md] using hibp
  have hdiv_est : (∑ α : Fin M, ∑ β : Fin M,
        (⟪(mollifierCLM r ε (u α)).toLp, Md α β (mollifierCLM r ε (u β)).toLp⟫_ℂ).re) ≤
      (M : ℝ) * K_op * vecNorm u ^ 2 := by
    calc ∑ α : Fin M, ∑ β : Fin M,
            (⟪(mollifierCLM r ε (u α)).toLp, Md α β (mollifierCLM r ε (u β)).toLp⟫_ℂ).re
        ≤ ∑ α : Fin M, ∑ β : Fin M, K_op * (‖u α‖ * ‖u β‖) :=
          Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ by
            have h1 := (Complex.re_le_norm _).trans
              (norm_inner_le_norm (mollifierCLM r ε (u α)).toLp
                (Md α β (mollifierCLM r ε (u β)).toLp))
            have h2 := (Md α β).le_of_opNorm_le
              (norm_scalarMulL2_le _ _ hK_op0 fun x ↦ hdA α β x)
              (mollifierCLM r ε (u β)).toLp
            have hm1 := (mollifierCLM r ε).le_of_opNorm_le (norm_mollifierCLM_le_one r ε) (u α)
            have hm2 := (mollifierCLM r ε).le_of_opNorm_le (norm_mollifierCLM_le_one r ε) (u β)
            rw [BesselPotentialSpace.norm_toLp_eq] at h1 h2
            rw [one_mul] at hm1 hm2
            refine h1.trans ((mul_le_mul hm1 (h2.trans (mul_le_mul_of_nonneg_left hm2 hK_op0))
              (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
      _ = K_op * ∑ α : Fin M, ∑ β : Fin M, ‖u α‖ * ‖u β‖ := by simp_rw [← Finset.mul_sum]
      _ ≤ K_op * ((M : ℝ) * vecNorm u * vecNorm u) :=
          mul_le_mul_of_nonneg_left (sum_sum_mul_le_mul_vecNorm u u) hK_op0
      _ = (M : ℝ) * K_op * vecNorm u ^ 2 := by ring
  have hcomm_j : -(∑ α : Fin M, ∑ β : Fin M, (⟪(mollifierCLM r ε (u α)).toLp,
        (h.mulACLM hr0 j τ α β (mollDerivCLM r hε j (u β))).toLp -
          h.mulAL2 j τ α β (mollDerivCLM r hε j (u β)).toLp⟫_ℂ).re) ≤
      (M : ℝ) * C_comm * (2 * π) * vecNorm u ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ α : Fin M, -(∑ β : Fin M, (⟪(mollifierCLM r ε (u α)).toLp,
            (h.mulACLM hr0 j τ α β (mollDerivCLM r hε j (u β))).toLp -
              h.mulAL2 j τ α β (mollDerivCLM r hε j (u β)).toLp⟫_ℂ).re)
        ≤ ∑ α : Fin M, ∑ β : Fin M, (C_comm * (2 * π)) * (‖u α‖ * ‖u β‖) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [← Complex.neg_re]
          have h1 := ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans
            (norm_inner_le_norm (mollifierCLM r ε (u α)).toLp
              ((h.mulACLM hr0 j τ α β (mollDerivCLM r hε j (u β))).toLp -
                h.mulAL2 j τ α β (mollDerivCLM r hε j (u β)).toLp))
          rw [BesselPotentialSpace.norm_toLp_eq] at h1
          have hm1 := (mollifierCLM r ε).le_of_opNorm_le (norm_mollifierCLM_le_one r ε) (u α)
          rw [one_mul] at hm1
          have h2 := hcomm α β (mollDerivCLM r hε j (u β))
          have h3 := norm_inclusion_mollDerivCLM_le r hε j (u β)
          refine h1.trans ((mul_le_mul hm1 (h2.trans (mul_le_mul_of_nonneg_left h3 hC_comm0))
            (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
      _ = (C_comm * (2 * π)) * ∑ α : Fin M, ∑ β : Fin M, ‖u α‖ * ‖u β‖ := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (C_comm * (2 * π)) * ((M : ℝ) * vecNorm u * vecNorm u) :=
          mul_le_mul_of_nonneg_left (sum_sum_mul_le_mul_vecNorm u u) (by positivity)
      _ = (M : ℝ) * C_comm * (2 * π) * vecNorm u ^ 2 := by ring
  linarith only [hmain_eq, hdiv_est, hcomm_j]

/-- **Uniform-in-`ε` `H^r` energy estimate (`1 ≤ r`) for the Friedrichs-mollified hyperbolic ODE**:
there exist `C_E > 0` and `γ ≥ 0`, independent of `ε > 0`, `u`, and `F`, such that every `C¹`
solution on `[0, T]` of `∂_t u = regOpCLM u + regForcing F` satisfies
`vecNorm (u t) ≤ C_E * exp (γ * t) * (vecNorm (u 0) + ∫ τ in 0..t, vecNorm (F τ))`. -/
theorem IsUniformHyperbolic.exists_uniform_reg_energy_constants
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {r : ℝ} (hr1 : 1 ≤ r) :
    ∃ (C_E γ : ℝ), 0 < C_E ∧ 0 ≤ γ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) {u F : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ)},
        ContinuousOn u (Icc 0 T) → ContinuousOn F (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u
          (h.regOpCLM (zero_le_one.trans hr1) hε t (u t) +
            h.regForcing (zero_le_one.trans hr1) F t) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, vecNorm (u t) ≤
          C_E * exp (γ * t) * (vecNorm (u 0) + ∫ τ in (0 : ℝ)..t, vecNorm (F τ)) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  obtain ⟨K_op, hK_op0, hK_op⟩ := h.exists_uniform_coeff_bounds hr0
  obtain ⟨C_comm, hC_comm0, hC_comm⟩ := h.exists_uniform_commutator_bounds hr0
  obtain ⟨C_dt, hC_dt0, hC_dt⟩ := h.exists_uniform_reg_dt_bound hr1
  let C_u : ℝ := (M : ℝ) * K_op + 2 * (M : ℝ) * (M : ℝ) * C_comm * C_dt +
    2 * (M : ℝ) * K_op + 2 * (d : ℝ) * (M : ℝ) * C_comm * (2 * π) + (d : ℝ) * (M : ℝ) * K_op
  let C_f : ℝ := 2 + 2 * (M : ℝ) * (M : ℝ) * C_comm * C_dt
  have hCu0 : 0 ≤ C_u := by positivity
  have hCf0 : 0 ≤ C_f := by positivity
  let γ : ℝ := (C_u / c₀) / 2
  let K_g : ℝ := (C_f / √c₀) / 2
  have hc₀_pos : 0 < c₀ := h.hc₀
  have hγ0 : 0 ≤ γ := by positivity
  have hKg0 : 0 ≤ K_g := by positivity
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le h.hc₀ h.hc₀C₀
  let C_E : ℝ := max (√C₀) K_g / √c₀
  have hCE_pos : 0 < C_E := div_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hC₀_pos) (le_max_left _ _))
    (Real.sqrt_pos.mpr h.hc₀)
  refine ⟨C_E, γ, hCE_pos, hγ0, fun {ε} hε {u F} _hu_cont hF_cont hu_deriv t ht ↦ ?_⟩
  let du : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ) := fun τ ↦
    h.regOpCLM hr0 hε τ (u τ) + h.regForcing hr0 F τ
  let E : ℝ → ℝ := fun τ ↦ weightedEnergy h r τ (u τ)
  let E' : ℝ → ℝ := fun τ ↦
    if hτ : τ ∈ Icc 0 T then
      (∑ α : Fin M, ∑ β : Fin M, (⟪(u τ α).toLp, h.mulDtA₀L2 hτ α β (u τ β).toLp⟫_ℂ).re) +
        2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(u τ α).toLp, h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re
    else 0
  have hE_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt E (E' τ) (Icc 0 T) τ := fun τ hτ ↦ by
    have hdu_pt : ∀ α : Fin M, HasDerivWithinAt (fun σ ↦ u σ α) (du τ α) (Icc 0 T) τ := fun α ↦ by
      let pr := ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin M ↦ H^{r}(CoordinateSpace d, ℂ)) α
      exact pr.hasFDerivAt.comp_hasDerivWithinAt τ (hu_deriv τ hτ)
    simpa only [E, E', dite_eq_left hτ] using hasDerivWithinAt_weightedEnergy h r hτ hdu_pt
  have hE_cont : ContinuousOn E (Icc 0 T) := fun τ hτ ↦ (hE_deriv τ hτ).continuousWithinAt
  have hE_ineq : ∀ τ ∈ Icc 0 T, E' τ ≤ 2 * γ * E τ + 2 * K_g * √(E τ) * vecNorm (F τ) := by
    intro τ hτ
    simp only [E', dite_eq_left hτ]
    have hdt_est := sum_inner_mulDtA₀L2_le h hK_op0 hτ
      (fun α β ↦ (hK_op τ hτ α β).2.2.2.2.2.1) (u τ)
    have hsplit_A₀ : ∀ α : Fin M,
        (∑ β : Fin M, (⟪(u τ α).toLp, h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re) =
        (⟪(u τ α).toLp, (h.A₀MatCLM hr0 τ (du τ) α).toLp⟫_ℂ).re -
          ∑ β : Fin M, (⟪(u τ α).toLp,
            (h.mulA₀CLM hr0 τ α β (du τ β)).toLp - h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re := by
      intro α
      have hlp_sum : (h.A₀MatCLM hr0 τ (du τ) α).toLp =
          ∑ β : Fin M, (h.mulA₀CLM hr0 τ α β (du τ β)).toLp := by
        rw [h.A₀MatCLM_apply, ← BesselPotentialSpace.toLpₗᵢ_apply, map_sum]
        simp_rw [BesselPotentialSpace.toLpₗᵢ_apply]
      rw [hlp_sum, inner_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [inner_sub_right, Complex.sub_re]
      ring
    have hA₀_comm_est : -(∑ α : Fin M, ∑ β : Fin M, (⟪(u τ α).toLp,
          (h.mulA₀CLM hr0 τ α β (du τ β)).toLp - h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re) ≤
        (M : ℝ) * (M : ℝ) * C_comm * C_dt *
          (vecNorm (u τ) ^ 2 + vecNorm (u τ) * vecNorm (F τ)) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ α : Fin M, -(∑ β : Fin M, (⟪(u τ α).toLp,
              (h.mulA₀CLM hr0 τ α β (du τ β)).toLp - h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re)
          ≤ ∑ α : Fin M, ∑ β : Fin M,
              vecNorm (u τ) * (C_comm * (C_dt * (vecNorm (u τ) + vecNorm (F τ)))) := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun β _ ↦ ?_
            have h1 : -(⟪(u τ α).toLp, (h.mulA₀CLM hr0 τ α β (du τ β)).toLp -
                h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re ≤
                ‖(u τ α).toLp‖ * ‖(h.mulA₀CLM hr0 τ α β (du τ β)).toLp -
                  h.mulA₀L2 τ α β (du τ β).toLp‖ := by
              rw [← Complex.neg_re]
              exact ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans (norm_inner_le_norm _ _)
            rw [BesselPotentialSpace.norm_toLp_eq] at h1
            have h2 := (hC_comm τ hτ α β (du τ β)).1
            have h3 := hC_dt hε hτ (u τ) (F τ) β
            refine h1.trans (mul_le_mul (norm_apply_le_vecNorm (u τ) α)
              (h2.trans (mul_le_mul_of_nonneg_left h3 hC_comm0)) (norm_nonneg _)
              (vecNorm_nonneg _))
        _ = (M : ℝ) * (M : ℝ) * C_comm * C_dt *
              (vecNorm (u τ) ^ 2 + vecNorm (u τ) * vecNorm (F τ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hrhs_pde := h.A₀MatCLM_apply_reg_rhs hr0 hε τ (u τ) (F τ)
    have hA₀_du_split : (∑ α : Fin M, (⟪(u τ α).toLp, (h.A₀MatCLM hr0 τ (du τ) α).toLp⟫_ℂ).re) =
        (∑ α : Fin M, (⟪(u τ α).toLp, (F τ α).toLp⟫_ℂ).re) -
        (∑ α : Fin M, (⟪(u τ α).toLp, (h.BMatCLM hr0 τ (u τ) α).toLp⟫_ℂ).re) -
        ∑ j : Fin d, ∑ α : Fin M, (⟪(u τ α).toLp,
          (mollifierCLM r ε (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j (u τ)) α)).toLp⟫_ℂ).re := by
      have hpt : ∀ α : Fin M,
          (h.A₀MatCLM hr0 τ (du τ) α).toLp =
            (F τ α).toLp - (h.BMatCLM hr0 τ (u τ) α).toLp -
              ∑ j : Fin d, (mollifierCLM r ε
                (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j (u τ)) α)).toLp := fun α ↦ by
        have ha := congrArg (fun z : Fin M → H^{r}(CoordinateSpace d, ℂ) ↦ (z α).toLp) hrhs_pde
        change (h.A₀MatCLM hr0 τ (du τ) α).toLp = _ at ha
        rw [ha]
        simp only [Pi.sub_apply, Finset.sum_apply, mollVecCLM_apply,
          ← BesselPotentialSpace.toLpₗᵢ_apply, map_sub, map_sum]
      simp_rw [hpt, inner_sub_right, inner_sum, Complex.sub_re, Complex.re_sum,
        Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
    have hF_est : (∑ α : Fin M, (⟪(u τ α).toLp, (F τ α).toLp⟫_ℂ).re) ≤
        vecNorm (u τ) * vecNorm (F τ) := by
      refine (Finset.sum_le_sum fun α _ ↦ ?_).trans (sum_mul_le_vecNorm_mul (u τ) (F τ))
      have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (u τ α).toLp (F τ α).toLp)
      rwa [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq] at h1
    have hB_est : -(∑ α : Fin M, (⟪(u τ α).toLp, (h.BMatCLM hr0 τ (u τ) α).toLp⟫_ℂ).re) ≤
        (M : ℝ) * K_op * vecNorm (u τ) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      have hblp : ∀ α, (h.BMatCLM hr0 τ (u τ) α).toLp =
          ∑ β : Fin M, (h.mulBCLM hr0 τ α β (u τ β)).toLp := fun α ↦ by
        rw [h.BMatCLM_apply, ← BesselPotentialSpace.toLpₗᵢ_apply, map_sum]
        simp_rw [BesselPotentialSpace.toLpₗᵢ_apply]
      simp_rw [hblp, inner_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
      calc ∑ α : Fin M, ∑ β : Fin M, -(⟪(u τ α).toLp, (h.mulBCLM hr0 τ α β (u τ β)).toLp⟫_ℂ).re
          ≤ ∑ α : Fin M, ∑ β : Fin M, K_op * (‖u τ α‖ * ‖u τ β‖) :=
            Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ by
              rw [← Complex.neg_re]
              have h1 := ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans
                (norm_inner_le_norm (u τ α).toLp (h.mulBCLM hr0 τ α β (u τ β)).toLp)
              rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq] at h1
              have h2 := (h.mulBCLM hr0 τ α β).le_of_opNorm_le (hK_op τ hτ α β).2.2.1 (u τ β)
              nlinarith [norm_nonneg (u τ α)]
        _ = K_op * ∑ α : Fin M, ∑ β : Fin M, ‖u τ α‖ * ‖u τ β‖ := by simp_rw [← Finset.mul_sum]
        _ ≤ K_op * ((M : ℝ) * vecNorm (u τ) * vecNorm (u τ)) :=
            mul_le_mul_of_nonneg_left (sum_sum_mul_le_mul_vecNorm (u τ) (u τ)) hK_op0
        _ = (M : ℝ) * K_op * vecNorm (u τ) ^ 2 := by ring
    have hA_tot : -(2 * ∑ j : Fin d, ∑ α : Fin M, (⟪(u τ α).toLp,
          (mollifierCLM r ε (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j (u τ)) α)).toLp⟫_ℂ).re) ≤
        (2 * (d : ℝ) * (M : ℝ) * C_comm * (2 * π) + (d : ℝ) * (M : ℝ) * K_op) *
          vecNorm (u τ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      calc ∑ j : Fin d, -(2 * ∑ α : Fin M, (⟪(u τ α).toLp,
              (mollifierCLM r ε (h.AMatCLM hr0 j τ (mollDerivVecCLM r hε j (u τ)) α)).toLp⟫_ℂ).re)
          ≤ ∑ _j : Fin d, (2 * (M : ℝ) * C_comm * (2 * π) + (M : ℝ) * K_op) * vecNorm (u τ) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              reg_energy_flux_bound h hr0 hK_op0 hC_comm0 hε hτ j
                (fun α β x ↦ ((hK_op τ hτ α β).2.2.2.2.2.2 j).2.2 x)
                (fun α β v ↦ (hC_comm τ hτ α β v).2 j) (u τ)
        _ = (2 * (d : ℝ) * (M : ℝ) * C_comm * (2 * π) + (d : ℝ) * (M : ℝ) * K_op) *
              vecNorm (u τ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsum_all : (∑ α : Fin M, ∑ β : Fin M,
          (⟪(u τ α).toLp, h.mulDtA₀L2 hτ α β (u τ β).toLp⟫_ℂ).re) +
        2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(u τ α).toLp, h.mulA₀L2 τ α β (du τ β).toLp⟫_ℂ).re ≤
        C_u * vecNorm (u τ) ^ 2 + C_f * vecNorm (u τ) * vecNorm (F τ) := by
      simp_rw [hsplit_A₀, Finset.sum_sub_distrib]
      rw [hA₀_du_split]
      dsimp only [C_u, C_f]
      linarith only [hdt_est, hA₀_comm_est, hF_est, hB_est, hA_tot]
    have hcoerc : c₀ * vecNorm (u τ) ^ 2 ≤ E τ := le_weightedEnergy h r τ (u τ)
    have hsq_le : vecNorm (u τ) ^ 2 ≤ E τ / c₀ := (le_div_iff₀' h.hc₀).mpr hcoerc
    have hnorm_le : vecNorm (u τ) ≤ √(E τ) / √c₀ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h.hc₀)]
      calc vecNorm (u τ) * √c₀
          = √((vecNorm (u τ) * √c₀) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (vecNorm_nonneg _) (Real.sqrt_nonneg _))).symm
        _ = √(c₀ * vecNorm (u τ) ^ 2) := by
            congr 1; rw [mul_pow, Real.sq_sqrt h.hc₀.le]; ring
        _ ≤ √(E τ) := Real.sqrt_le_sqrt hcoerc
    have h1 : C_u * vecNorm (u τ) ^ 2 ≤ 2 * γ * E τ :=
      (mul_le_mul_of_nonneg_left hsq_le hCu0).trans_eq (by dsimp only [γ]; ring)
    have h2 : C_f * vecNorm (u τ) * vecNorm (F τ) ≤ 2 * K_g * √(E τ) * vecNorm (F τ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le hCf0)
        (vecNorm_nonneg (F τ))).trans_eq (by dsimp only [K_g]; ring)
    exact hsum_all.trans (add_le_add h1 h2)
  have hgron := sqrt_gronwall_of_hasDerivWithinAt h.hT hγ0 hKg0
    (fun τ _ ↦ weightedEnergy_nonneg h r τ (u τ)) (fun τ _ ↦ vecNorm_nonneg (F τ))
    hE_cont (continuousOn_vecNorm hF_cont) hE_deriv hE_ineq ht
  have hlow : √c₀ * vecNorm (u t) ≤ √(E t) := by
    calc √c₀ * vecNorm (u t)
        = √((√c₀ * vecNorm (u t)) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))).symm
      _ = √(c₀ * vecNorm (u t) ^ 2) := by
          congr 1; rw [mul_pow, Real.sq_sqrt h.hc₀.le]
      _ ≤ √(E t) := Real.sqrt_le_sqrt (le_weightedEnergy h r t (u t))
  have hup0 : √(E 0) ≤ √C₀ * vecNorm (u 0) := by
    calc √(E 0) ≤ √(C₀ * vecNorm (u 0) ^ 2) := Real.sqrt_le_sqrt (weightedEnergy_le h r 0 (u 0))
      _ = √C₀ * √(vecNorm (u 0) ^ 2) := Real.sqrt_mul hC₀_pos.le _
      _ = √C₀ * vecNorm (u 0) := by rw [Real.sqrt_sq (vecNorm_nonneg _)]
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, vecNorm (F τ) :=
    intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ vecNorm_nonneg (F τ)
  have hcomb : √(E 0) + K_g * ∫ τ in (0 : ℝ)..t, vecNorm (F τ) ≤
      max (√C₀) K_g * (vecNorm (u 0) + ∫ τ in (0 : ℝ)..t, vecNorm (F τ)) := by
    have h1 : √(E 0) ≤ max (√C₀) K_g * vecNorm (u 0) :=
      hup0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecNorm_nonneg _))
    have h2 : K_g * ∫ τ in (0 : ℝ)..t, vecNorm (F τ) ≤
        max (√C₀) K_g * ∫ τ in (0 : ℝ)..t, vecNorm (F τ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hint_nn
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hdiv : vecNorm (u t) ≤ √(E t) / √c₀ := (le_div_iff₀' (Real.sqrt_pos.mpr h.hc₀)).mpr hlow
  calc vecNorm (u t)
      ≤ √(E t) / √c₀ := hdiv
    _ ≤ (exp (γ * t) * (√(E 0) + K_g * ∫ τ in (0 : ℝ)..t, vecNorm (F τ))) / √c₀ :=
        div_le_div_of_nonneg_right hgron (Real.sqrt_nonneg c₀)
    _ ≤ (exp (γ * t) *
          (max (√C₀) K_g * (vecNorm (u 0) + ∫ τ in (0 : ℝ)..t, vecNorm (F τ)))) / √c₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le)
          (Real.sqrt_nonneg c₀)
    _ = C_E * exp (γ * t) * (vecNorm (u 0) + ∫ τ in (0 : ℝ)..t, vecNorm (F τ)) := by
        dsimp only [C_E]; ring

private lemma coeFn_sum_lp {ι : Type*} (s' : Finset ι)
    (g : ι → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((∑ i ∈ s', g i : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume] fun x ↦ ∑ i ∈ s', (g i : _ → ℂ) x := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | insert a s'' ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s'', g i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma unique_L2_pde_diff (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s t : ℝ} (hs : 1 ≤ s) (ht : t ∈ Icc 0 T)
    {F U V : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU dtV : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)} (α : Fin M)
    (hU_pde : ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtU β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F α)).toLp : _ → ℂ) x)
    (hV_pde : ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtV β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (V β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (V β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F α)).toLp : _ → ℂ) x) :
    (∑ β : Fin M, h.mulA₀L2 t α β (inclusion (sub_nonneg.mpr hs) (dtV β - dtU β)).toLp) =
      -(∑ j : Fin d, ∑ β : Fin M, h.mulAL2 j t α β
          (inclusion (sub_nonneg.mpr hs)
            (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp) -
      ∑ β : Fin M, h.mulBL2 t α β (inclusion (zero_le_one.trans hs) (V β - U β)).toLp := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  refine Lp.ext ?_
  have hsub_lp : ∀ {r' : ℝ} (hr' : 0 ≤ r') (x y : H^{r'}(CoordinateSpace d, ℂ)),
      ((inclusion hr' (x - y)).toLp : _ → ℂ) =ᵐ[volume]
        fun z ↦ ((inclusion hr' x).toLp : _ → ℂ) z - ((inclusion hr' y).toLp : _ → ℂ) z := by
    intro r' hr' x y
    rw [map_sub, ← BesselPotentialSpace.toLpₗᵢ_apply, map_sub]
    filter_upwards [Lp.coeFn_sub ((toLpₗᵢ (CoordinateSpace d) ℂ 0 2) (inclusion hr' x))
      ((toLpₗᵢ (CoordinateSpace d) ℂ 0 2) (inclusion hr' y))] with z hz
    simpa only [Pi.sub_apply, BesselPotentialSpace.toLpₗᵢ_apply] using hz
  have hsub_deriv : ∀ (j : Fin d) (β : Fin M),
      ((inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp : _ → ℂ)
        =ᵐ[volume] fun z ↦
          ((inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β))).toLp : _ → ℂ) z -
          ((inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (U β))).toLp : _ → ℂ) z :=
    fun j β ↦ by
      rw [map_sub]
      exact hsub_lp hs_sub _ _
  filter_upwards [hU_pde, hV_pde,
    coeFn_sum_lp Finset.univ (fun β ↦ h.mulA₀L2 t α β (inclusion hs_sub (dtV β - dtU β)).toLp),
    Lp.coeFn_sub
      (-(∑ j : Fin d, ∑ β : Fin M, h.mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp))
      (∑ β : Fin M, h.mulBL2 t α β (inclusion hs0 (V β - U β)).toLp),
    Lp.coeFn_neg (∑ j : Fin d, ∑ β : Fin M, h.mulAL2 j t α β
      (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp),
    coeFn_sum_lp Finset.univ (fun j : Fin d ↦ ∑ β : Fin M, h.mulAL2 j t α β
      (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp),
    eventually_all.mpr fun j : Fin d ↦ coeFn_sum_lp Finset.univ (fun β : Fin M ↦
      h.mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp),
    coeFn_sum_lp Finset.univ (fun β ↦ h.mulBL2 t α β (inclusion hs0 (V β - U β)).toLp),
    eventually_all.mpr fun β : Fin M ↦
      h.coeFn_mulA₀L2 t α β (inclusion hs_sub (dtV β - dtU β)).toLp,
    eventually_all.mpr fun j : Fin d ↦ eventually_all.mpr fun β : Fin M ↦
      h.coeFn_mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp,
    eventually_all.mpr fun β : Fin M ↦ h.coeFn_mulBL2 t α β (inclusion hs0 (V β - U β)).toLp,
    eventually_all.mpr fun β : Fin M ↦ hsub_lp hs_sub (dtV β) (dtU β),
    eventually_all.mpr fun j : Fin d ↦ eventually_all.mpr fun β : Fin M ↦ hsub_deriv j β,
    eventually_all.mpr fun β : Fin M ↦ hsub_lp hs0 (V β) (U β)] with x
    hUp hVp h1 h2 h3 h4 h5 h6 hA0c hAjc hBc hdt_sub hd_sub hw_sub
  rw [h1, h2, Pi.sub_apply, h3, Pi.neg_apply, h4, h6]
  have hsum1 : (∑ β : Fin M, (h.mulA₀L2 t α β (inclusion hs_sub (dtV β - dtU β)).toLp : _ → ℂ) x) =
      (∑ β, A₀ t x α β * ((inclusion hs_sub (dtV β)).toLp : _ → ℂ) x) -
      (∑ β, A₀ t x α β * ((inclusion hs_sub (dtU β)).toLp : _ → ℂ) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hA0c β, clampT_of_mem h.hT ht, hdt_sub β]
    ring
  have hsum2 : (∑ j : Fin d, ((∑ β : Fin M, h.mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (V β - U β))).toLp :
        Lp ℂ 2 volume) : _ → ℂ) x) =
      (∑ j, ∑ β, A j t x α β * ((inclusion hs_sub
        (besselLineDerivCLM s (single j (1 : ℝ)) (V β))).toLp : _ → ℂ) x) -
      (∑ j, ∑ β, A j t x α β * ((inclusion hs_sub
        (besselLineDerivCLM s (single j (1 : ℝ)) (U β))).toLp : _ → ℂ) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h5 j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hAjc j β, clampT_of_mem h.hT ht, hd_sub j β]
    ring
  have hsum3 : (∑ β : Fin M, (h.mulBL2 t α β (inclusion hs0 (V β - U β)).toLp : _ → ℂ) x) =
      (∑ β, B t x α β * ((inclusion hs0 (V β)).toLp : _ → ℂ) x) -
      (∑ β, B t x α β * ((inclusion hs0 (U β)).toLp : _ → ℂ) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hBc β, clampT_of_mem h.hT ht, hw_sub β]
    ring
  rw [hsum1, hsum2, hsum3]
  linear_combination hVp - hUp

private lemma unique_flux_bound (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s K_op t : ℝ} (hs : 1 ≤ s) (hK_op0 : 0 ≤ K_op) (ht : t ∈ Icc 0 T) (j : Fin d)
    (hdA : ∀ α β x, ‖fderiv ℝ (fun y ↦ A j t y α β) x (single j (1 : ℝ))‖ ≤ K_op)
    (W : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    -(2 * ∑ α : Fin M, ∑ β : Fin M,
        (⟪(inclusion (zero_le_one.trans hs) (W α)).toLp, h.mulAL2 j t α β
          (inclusion (sub_nonneg.mpr hs)
            (besselLineDerivCLM s (single j (1 : ℝ)) (W β))).toLp⟫_ℂ).re) ≤
      (M : ℝ) * K_op * vecNorm (fun α ↦ inclusion (zero_le_one.trans hs) (W α)) ^ 2 := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  let w0 : Fin M → H^{(0 : ℝ)}(CoordinateSpace d, ℂ) := fun α ↦ inclusion hs0 (W α)
  let w1 : Fin M → H^{(0 : ℝ) + 1}(CoordinateSpace d, ℂ) :=
    fun α ↦ BesselPotentialSpace.inclusion (show (0 : ℝ) + 1 ≤ s by linarith) (W α)
  have hw1_inc : ∀ α,
      BesselPotentialSpace.inclusion (show (0 : ℝ) ≤ 0 + 1 by norm_num) (w1 α) = w0 α :=
    fun α ↦ BesselPotentialSpace.ext (by
      dsimp only [w1, w0]
      rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_inclusion])
  have hw1_der : ∀ β,
      BesselPotentialSpace.inclusion (show (0 : ℝ) ≤ 0 + 1 - 1 by norm_num)
        (besselLineDerivCLM ((0 : ℝ) + 1) (single j (1 : ℝ)) (w1 β)) =
      BesselPotentialSpace.inclusion hs_sub
        (besselLineDerivCLM s (single j (1 : ℝ)) (W β)) := fun β ↦
    BesselPotentialSpace.ext (by
      dsimp only [w1]
      rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_besselLineDerivCLM,
        BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_besselLineDerivCLM])
  let Md : Fin M → Fin M →
      (Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace d))) := fun α β ↦
    scalarMulL2 (fun x ↦ fderiv ℝ (fun y ↦ A j t y α β) x (single j (1 : ℝ)))
      (Function.HasTemperateGrowth.fderiv_apply
        (slice_A_tg_mem h j ht α β) (single j (1 : ℝ))).1.continuous
      ⟨K_op, fun x ↦ hdA α β x⟩
  have hibp := hermitian_ibp_bessel 0 j (A := A j t) (h.hA_herm j t ht)
    (slice_A_tg_mem h j ht) (slice_A_bd0_mem h j ht) (fun α β ↦ ⟨K_op, fun x ↦ hdA α β x⟩) w1
  have hmain : -(2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 α).toLp, h.mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W β))).toLp⟫_ℂ).re) =
      ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 α).toLp, Md α β (w0 β).toLp⟫_ℂ).re := by
    have h1 : 2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 α).toLp, h.mulAL2 j t α β
          (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W β))).toLp⟫_ℂ).re =
        -(∑ α : Fin M, ∑ β : Fin M, (⟪(w0 α).toLp, Md α β (w0 β).toLp⟫_ℂ).re) := by
      simpa only [hw1_inc, hw1_der, mulAL2_eq_slice_mem h j ht, Md] using hibp
    linarith only [h1]
  rw [show (fun α ↦ inclusion hs0 (W α)) = w0 from rfl, hmain]
  calc ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 α).toLp, Md α β (w0 β).toLp⟫_ℂ).re
      ≤ ∑ α : Fin M, ∑ β : Fin M, K_op * (‖w0 α‖ * ‖w0 β‖) :=
        Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ by
          have h1 := (Complex.re_le_norm _).trans
            (norm_inner_le_norm (w0 α).toLp (Md α β (w0 β).toLp))
          have h2 := (Md α β).le_of_opNorm_le
            (norm_scalarMulL2_le _ _ hK_op0 fun x ↦ hdA α β x) (w0 β).toLp
          rw [BesselPotentialSpace.norm_toLp_eq] at h1 h2
          nlinarith [norm_nonneg (w0 α)]
    _ = K_op * ∑ α : Fin M, ∑ β : Fin M, ‖w0 α‖ * ‖w0 β‖ := by simp_rw [← Finset.mul_sum]
    _ ≤ K_op * ((M : ℝ) * vecNorm w0 * vecNorm w0) :=
        mul_le_mul_of_nonneg_left (sum_sum_mul_le_mul_vecNorm w0 w0) hK_op0
    _ = (M : ℝ) * K_op * vecNorm w0 ^ 2 := by ring

/-- **Classical `L²` uniqueness on `[0, T]`**: if two classical `H^s` (`1 ≤ s`) solutions `U, V`
of the same linear symmetric hyperbolic Cauchy problem agree at `t = 0`, then `V t = U t` for all
`t ∈ [0, T]`. -/
theorem IsUniformHyperbolic.unique_classical_solution_core
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {s : ℝ} (hs : 1 ≤ s)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {F U V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU dtV : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hU_d : ∀ t ∈ Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
        (dtU t α) (Icc 0 T) t)
    (hV_d : ∀ t ∈ Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (V τ α))
        (dtV t α) (Icc 0 T) t)
    (hU0 : U 0 = U₀) (hV0 : V 0 = U₀)
    (hU_pde : ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtU t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x)
    (hV_pde : ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtV t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (V t β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (V t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x) :
    ∀ t ∈ Icc 0 T, V t = U t := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  let W : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun t α ↦ V t α - U t α
  let dtW : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun t α ↦ dtV t α - dtU t α
  let w0 : ℝ → Fin M → H^{(0 : ℝ)}(CoordinateSpace d, ℂ) := fun t α ↦ inclusion hs0 (W t α)
  let dw0 : ℝ → Fin M → H^{(0 : ℝ)}(CoordinateSpace d, ℂ) := fun t α ↦ inclusion hs_sub (dtW t α)
  obtain ⟨K_op, hK_op0, hK_op⟩ := h.exists_uniform_coeff_bounds (r := 0) le_rfl
  let C_u : ℝ := (M : ℝ) * K_op + 2 * (M : ℝ) * K_op + (d : ℝ) * (M : ℝ) * K_op
  have hCu0 : 0 ≤ C_u := by positivity
  let γ : ℝ := (C_u / c₀) / 2
  have hc₀_pos : 0 < c₀ := h.hc₀
  have hγ0 : 0 ≤ γ := by positivity
  let E : ℝ → ℝ := fun t ↦ weightedEnergy h 0 t (w0 t)
  let E' : ℝ → ℝ := fun t ↦
    if ht : t ∈ Icc 0 T then
      (∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulDtA₀L2 ht α β (w0 t β).toLp⟫_ℂ).re) +
        2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulA₀L2 t α β (dw0 t β).toLp⟫_ℂ).re
    else 0
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t := fun t ht ↦ by
    have hd_w0 : ∀ α : Fin M, HasDerivWithinAt (fun τ ↦ w0 τ α) (dw0 t α) (Icc 0 T) t := fun α ↦ by
      have hsub := (hV_d t ht α).sub (hU_d t ht α)
      let inc0 : H^{s - 1}(CoordinateSpace d, ℂ) →L[ℝ] H^{(0 : ℝ)}(CoordinateSpace d, ℂ) :=
        (BesselPotentialSpace.inclusion hs_sub).restrictScalars ℝ
      have hcomp := inc0.hasFDerivAt.comp_hasDerivWithinAt t hsub
      have heq : ∀ τ, w0 τ α =
          inc0 (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (V τ α) -
            BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (U τ α)) := fun τ ↦ by
        change inclusion hs0 (V τ α - U τ α) =
          inclusion hs_sub (inclusion (sub_le_self s zero_le_one) (V τ α) -
            inclusion (sub_le_self s zero_le_one) (U τ α))
        rw [map_sub, map_sub]
        congr 1 <;> exact BesselPotentialSpace.ext (by
          simp only [BesselPotentialSpace.toDistr_inclusion])
      exact hcomp.congr (fun τ _ ↦ heq τ) (heq t)
    simpa only [E, E', dite_eq_left ht] using hasDerivWithinAt_weightedEnergy h 0 ht hd_w0
  have hE_cont : ContinuousOn E (Icc 0 T) := fun t ht ↦ (hE_deriv t ht).continuousWithinAt
  have hE_ineq : ∀ t ∈ Icc 0 T, E' t ≤ 2 * γ * E t + 2 * 0 * √(E t) * 0 := by
    intro t ht
    simp only [E', dite_eq_left ht, mul_zero, zero_mul, add_zero]
    have hL2_eq : ∀ α : Fin M,
        (∑ β : Fin M, h.mulA₀L2 t α β (dw0 t β).toLp) =
          -(∑ j : Fin d, ∑ β : Fin M, h.mulAL2 j t α β
              (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W t β))).toLp) -
          ∑ β : Fin M, h.mulBL2 t α β (w0 t β).toLp := fun α ↦
      unique_L2_pde_diff h hs ht α (hU_pde t ht α) (hV_pde t ht α)
    have hdt_est := sum_inner_mulDtA₀L2_le h hK_op0 ht
      (fun α β ↦ (hK_op t ht α β).2.2.2.2.2.1) (w0 t)
    have hsplit : (∑ α : Fin M, ∑ β : Fin M,
          (⟪(w0 t α).toLp, h.mulA₀L2 t α β (dw0 t β).toLp⟫_ℂ).re) =
        -(∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp,
          h.mulAL2 j t α β
            (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W t β))).toLp⟫_ℂ).re) -
        ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulBL2 t α β (w0 t β).toLp⟫_ℂ).re := by
      have ha : ∀ α : Fin M,
          (∑ β : Fin M, (⟪(w0 t α).toLp, h.mulA₀L2 t α β (dw0 t β).toLp⟫_ℂ).re) =
          -(∑ j : Fin d, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulAL2 j t α β
              (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W t β))).toLp⟫_ℂ).re) -
          ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulBL2 t α β (w0 t β).toLp⟫_ℂ).re := fun α ↦ by
        rw [← Complex.re_sum, ← inner_sum, hL2_eq α, inner_sub_right, inner_neg_right,
          inner_sum, inner_sum, Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.re_sum]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum, Complex.re_sum]
      simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 2
      rw [Finset.sum_comm]
    have hB_est : -(∑ α : Fin M, ∑ β : Fin M,
          (⟪(w0 t α).toLp, h.mulBL2 t α β (w0 t β).toLp⟫_ℂ).re) ≤
        (M : ℝ) * K_op * vecNorm (w0 t) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ α : Fin M, -(∑ β : Fin M, (⟪(w0 t α).toLp, h.mulBL2 t α β (w0 t β).toLp⟫_ℂ).re)
          ≤ ∑ α : Fin M, ∑ β : Fin M, K_op * (‖w0 t α‖ * ‖w0 t β‖) :=
            Finset.sum_le_sum fun α _ ↦ by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun β _ ↦ ?_
              rw [← Complex.neg_re]
              have h1 := ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans
                (norm_inner_le_norm (w0 t α).toLp (h.mulBL2 t α β (w0 t β).toLp))
              have h2 := (h.mulBL2 t α β).le_of_opNorm_le (hK_op t ht α β).2.2.2.2.1 (w0 t β).toLp
              rw [BesselPotentialSpace.norm_toLp_eq] at h1 h2
              nlinarith [norm_nonneg (w0 t α)]
        _ = K_op * ∑ α : Fin M, ∑ β : Fin M, ‖w0 t α‖ * ‖w0 t β‖ := by simp_rw [← Finset.mul_sum]
        _ ≤ K_op * ((M : ℝ) * vecNorm (w0 t) * vecNorm (w0 t)) :=
            mul_le_mul_of_nonneg_left (sum_sum_mul_le_mul_vecNorm (w0 t) (w0 t)) hK_op0
        _ = (M : ℝ) * K_op * vecNorm (w0 t) ^ 2 := by ring
    have hA_tot : -(2 * ∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulAL2 j t α β
          (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W t β))).toLp⟫_ℂ).re) ≤
        (d : ℝ) * (M : ℝ) * K_op * vecNorm (w0 t) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      calc ∑ j : Fin d, -(2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulAL2 j t α β
              (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (W t β))).toLp⟫_ℂ).re)
          ≤ ∑ _j : Fin d, (M : ℝ) * K_op * vecNorm (w0 t) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              unique_flux_bound h hs hK_op0 ht j
                (fun α β x ↦ ((hK_op t ht α β).2.2.2.2.2.2 j).2.2 x) (W t)
        _ = (d : ℝ) * (M : ℝ) * K_op * vecNorm (w0 t) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsum_all : (∑ α : Fin M, ∑ β : Fin M,
          (⟪(w0 t α).toLp, h.mulDtA₀L2 ht α β (w0 t β).toLp⟫_ℂ).re) +
        2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(w0 t α).toLp, h.mulA₀L2 t α β (dw0 t β).toLp⟫_ℂ).re ≤
        C_u * vecNorm (w0 t) ^ 2 := by
      rw [hsplit]
      dsimp only [C_u]
      linarith only [hdt_est, hB_est, hA_tot]
    have hcoerc : c₀ * vecNorm (w0 t) ^ 2 ≤ E t := le_weightedEnergy h 0 t (w0 t)
    have hsq_le : vecNorm (w0 t) ^ 2 ≤ E t / c₀ := (le_div_iff₀' h.hc₀).mpr hcoerc
    exact hsum_all.trans
      ((mul_le_mul_of_nonneg_left hsq_le hCu0).trans_eq (by dsimp only [γ]; ring))
  intro t ht
  have hgron := sqrt_gronwall_of_hasDerivWithinAt h.hT hγ0 le_rfl
    (fun τ _ ↦ weightedEnergy_nonneg h 0 τ (w0 τ)) (fun _ _ ↦ le_rfl)
    hE_cont continuousOn_const hE_deriv hE_ineq ht
  have hE0 : E 0 = 0 := by
    have hW0 : ∀ α, (w0 0 α).toLp = 0 := fun α ↦ by
      have hw : w0 0 α = 0 := by
        dsimp only [w0, W]
        rw [hV0, hU0, sub_self, map_zero]
      rw [hw, ← BesselPotentialSpace.toLpₗᵢ_apply, map_zero]
    simp only [E, weightedEnergy_apply, hW0, map_zero, inner_zero_right, Complex.zero_re,
      Finset.sum_const_zero]
  change √(E t) ≤ exp (γ * t) * (√(E 0) + 0 * ∫ τ in (0 : ℝ)..t, 0) at hgron
  rw [hE0, Real.sqrt_zero, zero_mul, add_zero, mul_zero] at hgron
  have hEt0 : E t = 0 := by
    have hnn := weightedEnergy_nonneg h 0 t (w0 t)
    have hsq : √(E t) = 0 := le_antisymm hgron (Real.sqrt_nonneg _)
    calc E t = √(E t) ^ 2 := (Real.sq_sqrt hnn).symm
      _ = 0 := by rw [hsq]; norm_num
  have hcoerc : c₀ * vecNorm (w0 t) ^ 2 ≤ 0 := (le_weightedEnergy h 0 t (w0 t)).trans_eq hEt0
  have hvn0 : vecNorm (w0 t) = 0 := by
    have hsq0 : vecNorm (w0 t) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcoerc h.hc₀
    have heq0 : vecNorm (w0 t) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sq_eq_zero_iff.mp heq0
  funext α
  have hn0 : ‖w0 t α‖ = 0 :=
    le_antisymm ((norm_apply_le_vecNorm (w0 t) α).trans_eq hvn0) (norm_nonneg _)
  have hw0_zero : inclusion hs0 (W t α) = 0 := norm_eq_zero.mp hn0
  have hW_zero : W t α = 0 :=
    BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs0 (by rw [hw0_zero, map_zero])
  exact sub_eq_zero.mp hW_zero

end RegularizedEnergy

end TauCeti

end

end
