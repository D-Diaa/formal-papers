module

public import PaperLib.Analysis.PDE.ImpedanceMaxwellForms

/-!
# Variational Formulation, Stability, and Galerkin Consistency for Impedance Maxwell

Defines the continuous conjugate-linear right-hand side functional, variational and good-sign
solution predicates, frequency-dependent and algebraic stability predicates, Galerkin discretization
and consistency factor, and explicit unit-ball witnesses on
`MeasureTheory.impedanceMaxwellSubmodule`, proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.impedanceMaxwellRHS`, `MeasureTheory.norm_impedanceMaxwellRHS_le`:
  continuous conjugate-linear right-hand side functional and wavenumber-weighted dual bound.
* `MeasureTheory.IsImpedanceMaxwellSolution`,
  `MeasureTheory.im_self_of_isImpedanceMaxwellSolution`,
  `MeasureTheory.IsImpedanceMaxwellGoodSignSolution`:
  variational solution predicate, diagonal imaginary-part identity, and good-sign predicate.
* `MeasureTheory.HasImpedanceMaxwellStability`, `MeasureTheory.HasImpedanceMaxwellStability.mono`,
  `MeasureTheory.HasAlgebraicMaxwellStability`,
  `MeasureTheory.HasAlgebraicMaxwellStability.mono_const`:
  single-wavenumber and algebraic high-frequency stability predicates and monotonicity.
* `MeasureTheory.galerkinConsistencyFactor`, `MeasureTheory.galerkinConsistencyFactor_zero`,
  `MeasureTheory.galerkinConsistencyFactor_nonneg`,
  `MeasureTheory.galerkinConsistencyFactor_le_two`,
  `MeasureTheory.IsImpedanceMaxwellGalerkinSolution`:
  Galerkin consistency factor and discrete variational formulation.
* `MeasureTheory.exists_isImpedanceMaxwellSolution_zero_ball3`,
  `MeasureTheory.not_isImpedanceMaxwellSolution_const_e0_zero_rhs_ball3`,
  `MeasureTheory.not_hasAlgebraicMaxwellStability_nonpos_const`:
  positive and negative witnesses on $B(0, 1)$ under standard Lean axioms.
-/

public section

noncomputable section

namespace MeasureTheory

open scoped InnerProductSpace

/-! ### 1. Right-Hand Side Functional and Variational Solutions -/

section VariationalSolutions

variable {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}

/-- Continuous conjugate-linear right-hand side functional
$\ell_{j, g_T}(v) = \langle \pi_{\mathrm{field}} v, j \rangle_{L^2(\Omega)} +
\langle \pi_{\mathrm{tr}} v, g_T \rangle_{L^2(\partial\Omega)}$. -/
def impedanceMaxwellRHS (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) :
    impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ :=
  ((innerSL ℂ).comp (impedanceMaxwellFieldCLM hbdd D)).flip j +
    ((innerSL ℂ).comp (impedanceMaxwellTraceCLM hbdd D)).flip gT

/-- Unfolding of `impedanceMaxwellRHS`. -/
lemma impedanceMaxwellRHS_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) :
    impedanceMaxwellRHS hbdd D j gT =
      ((innerSL ℂ).comp (impedanceMaxwellFieldCLM hbdd D)).flip j +
        ((innerSL ℂ).comp (impedanceMaxwellTraceCLM hbdd D)).flip gT := by rfl

/-- Pointwise evaluation of `impedanceMaxwellRHS`. -/
@[simp, grind =] lemma impedanceMaxwellRHS_apply (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))
    (v : impedanceMaxwellSubmodule hbdd D) :
    impedanceMaxwellRHS hbdd D j gT v =
      ⟪impedanceMaxwellFieldCLM hbdd D v, j⟫_ℂ +
        ⟪impedanceMaxwellTraceCLM hbdd D v, gT⟫_ℂ := by rfl

private lemma impedanceMassNorm_le_impedanceEnergyNorm (k : ℝ)
    (u : impedanceMaxwellSubmodule hbdd D) :
    impedanceMassNorm k u ≤ impedanceEnergyNorm k u := by
  rw [impedanceMassNorm_apply, impedanceEnergyNorm_apply, impedanceEnergyNormSq_apply]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma abs_mul_norm_field_le_impedanceEnergyNorm (k : ℝ)
    (u : impedanceMaxwellSubmodule hbdd D) :
    |k| * ‖impedanceMaxwellFieldCLM hbdd D u‖ ≤ impedanceEnergyNorm k u :=
  (abs_mul_norm_field_le_impedanceMassNorm k u).trans
    (impedanceMassNorm_le_impedanceEnergyNorm k u)

private lemma sqrt_abs_mul_norm_trace_le_impedanceEnergyNorm (k : ℝ)
    (u : impedanceMaxwellSubmodule hbdd D) :
    Real.sqrt |k| * ‖impedanceMaxwellTraceCLM hbdd D u‖ ≤ impedanceEnergyNorm k u := by
  rw [impedanceEnergyNorm_apply,
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg |k|) (norm_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg k), impedanceEnergyNormSq_apply, impedanceMassNormSq_apply]
  exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg k) (sq_nonneg _))).trans
    (le_add_of_nonneg_left (sq_nonneg _))

/-- Wavenumber-weighted energy dual bound for `impedanceMaxwellRHS` when $|k| \ge 1$. -/
theorem norm_impedanceMaxwellRHS_le (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    {k : ℝ} (hk : 1 ≤ |k|) (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))
    (v : impedanceMaxwellSubmodule hbdd D) :
    ‖impedanceMaxwellRHS hbdd D j gT v‖ ≤
      (‖j‖ / |k| + ‖gT‖ / Real.sqrt |k|) * impedanceEnergyNorm k v := by
  have hk_pos : 0 < |k| := zero_lt_one.trans_le hk
  have hsq_pos : 0 < Real.sqrt |k| := Real.sqrt_pos.mpr hk_pos
  have hf : ‖impedanceMaxwellFieldCLM hbdd D v‖ ≤ impedanceEnergyNorm k v / |k| := by
    rw [le_div_iff₀ hk_pos, mul_comm]; exact abs_mul_norm_field_le_impedanceEnergyNorm k v
  have ht : ‖impedanceMaxwellTraceCLM hbdd D v‖ ≤ impedanceEnergyNorm k v / Real.sqrt |k| := by
    rw [le_div_iff₀ hsq_pos, mul_comm]; exact sqrt_abs_mul_norm_trace_le_impedanceEnergyNorm k v
  calc ‖impedanceMaxwellRHS hbdd D j gT v‖
    _ = ‖⟪impedanceMaxwellFieldCLM hbdd D v, j⟫_ℂ +
          ⟪impedanceMaxwellTraceCLM hbdd D v, gT⟫_ℂ‖ := by rw [impedanceMaxwellRHS_apply]
    _ ≤ ‖⟪impedanceMaxwellFieldCLM hbdd D v, j⟫_ℂ‖ +
          ‖⟪impedanceMaxwellTraceCLM hbdd D v, gT⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖impedanceMaxwellFieldCLM hbdd D v‖ * ‖j‖ +
          ‖impedanceMaxwellTraceCLM hbdd D v‖ * ‖gT‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (impedanceEnergyNorm k v / |k|) * ‖j‖ +
          (impedanceEnergyNorm k v / Real.sqrt |k|) * ‖gT‖ := by gcongr
    _ = (‖j‖ / |k| + ‖gT‖ / Real.sqrt |k|) * impedanceEnergyNorm k v := by ring

/-- Variational solution predicate $A_k(E, v) = \ell_{j, g_T}(v)$. -/
def IsImpedanceMaxwellSolution (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k : ℝ)
    (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))
    (E : impedanceMaxwellSubmodule hbdd D) : Prop :=
  ∀ v, impedanceMaxwellForm hbdd D k E v = impedanceMaxwellRHS hbdd D j gT v

/-- Unfolding of `IsImpedanceMaxwellSolution`. -/
lemma isImpedanceMaxwellSolution_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))
    (E : impedanceMaxwellSubmodule hbdd D) :
    IsImpedanceMaxwellSolution hbdd D k j gT E =
      ∀ v, impedanceMaxwellForm hbdd D k E v = impedanceMaxwellRHS hbdd D j gT v := by rfl

/-- Characterization of `IsImpedanceMaxwellSolution`. -/
@[simp, grind =] lemma isImpedanceMaxwellSolution_iff (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))
    (E : impedanceMaxwellSubmodule hbdd D) :
    IsImpedanceMaxwellSolution hbdd D k j gT E ↔
      ∀ v, impedanceMaxwellForm hbdd D k E v = impedanceMaxwellRHS hbdd D j gT v := Iff.rfl

/-- Diagonal imaginary-part boundary identity for variational impedance Maxwell solutions. -/
theorem im_self_of_isImpedanceMaxwellSolution {hbdd : Bornology.IsBounded Ω}
    {D : GaussGreenBundle 3} {k : ℝ} {j : Lp Vec3C 2 (volume.restrict Ω)}
    {gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))}
    {E : impedanceMaxwellSubmodule hbdd D}
    (hE : IsImpedanceMaxwellSolution hbdd D k j gT E) :
    -k * ‖impedanceMaxwellTraceCLM hbdd D E‖ ^ 2 =
      (⟪impedanceMaxwellFieldCLM hbdd D E, j⟫_ℂ +
        ⟪impedanceMaxwellTraceCLM hbdd D E, gT⟫_ℂ).im := by
  rw [← im_impedanceMaxwellForm_self hbdd D k E, hE E, impedanceMaxwellRHS_apply]

/-- Variational solution predicate $A_k^+(E, v) = \varphi(v)$ for the good-sign form. -/
def IsImpedanceMaxwellGoodSignSolution (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k : ℝ) (φ : impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ)
    (E : impedanceMaxwellSubmodule hbdd D) : Prop :=
  ∀ v, impedanceMaxwellGoodSignForm hbdd D k E v = φ v

/-- Unfolding of `IsImpedanceMaxwellGoodSignSolution`. -/
lemma isImpedanceMaxwellGoodSignSolution_def (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (φ : impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ)
    (E : impedanceMaxwellSubmodule hbdd D) :
    IsImpedanceMaxwellGoodSignSolution hbdd D k φ E =
      ∀ v, impedanceMaxwellGoodSignForm hbdd D k E v = φ v := by rfl

/-- Characterization of `IsImpedanceMaxwellGoodSignSolution`. -/
@[simp, grind =] lemma isImpedanceMaxwellGoodSignSolution_iff (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) (φ : impedanceMaxwellSubmodule hbdd D →L⋆[ℂ] ℂ)
    (E : impedanceMaxwellSubmodule hbdd D) :
    IsImpedanceMaxwellGoodSignSolution hbdd D k φ E ↔
      ∀ v, impedanceMaxwellGoodSignForm hbdd D k E v = φ v := Iff.rfl

end VariationalSolutions

/-! ### 2. Frequency-Dependent and Algebraic Stability Predicates -/

section StabilityPredicates

variable {Ω : Set Euclid3}

/-- Single-wavenumber a priori energy stability predicate at wavenumber $k$. -/
def HasImpedanceMaxwellStability (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k cOmega cImp : ℝ) : Prop :=
  ∀ (j : Lp Vec3C 2 (volume.restrict Ω)) (gT : tangentialBoundaryL2Submodule Ω D)
    (E : impedanceMaxwellSubmodule hbdd D),
    IsImpedanceMaxwellSolution hbdd D k j
      (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) E →
    impedanceEnergyNorm k E ≤
      cOmega * ‖j‖ +
        cImp * ‖(gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))‖

/-- Unfolding of `HasImpedanceMaxwellStability`. -/
lemma hasImpedanceMaxwellStability_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k cOmega cImp : ℝ) :
    HasImpedanceMaxwellStability hbdd D k cOmega cImp =
      ∀ (j : Lp Vec3C 2 (volume.restrict Ω)) (gT : tangentialBoundaryL2Submodule Ω D)
        (E : impedanceMaxwellSubmodule hbdd D),
        IsImpedanceMaxwellSolution hbdd D k j
          (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) E →
        impedanceEnergyNorm k E ≤
          cOmega * ‖j‖ +
            cImp * ‖(gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))‖ := by rfl

/-- Characterization of `HasImpedanceMaxwellStability`. -/
@[simp, grind =] lemma hasImpedanceMaxwellStability_iff (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k cOmega cImp : ℝ) :
    HasImpedanceMaxwellStability hbdd D k cOmega cImp ↔
      ∀ (j : Lp Vec3C 2 (volume.restrict Ω)) (gT : tangentialBoundaryL2Submodule Ω D)
        (E : impedanceMaxwellSubmodule hbdd D),
        IsImpedanceMaxwellSolution hbdd D k j
          (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) E →
        impedanceEnergyNorm k E ≤
          cOmega * ‖j‖ +
            cImp * ‖(gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω)))‖ := Iff.rfl

/-- Monotonicity of `HasImpedanceMaxwellStability` in the stability constants. -/
theorem HasImpedanceMaxwellStability.mono {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3}
    {k cOmega cOmega' cImp cImp' : ℝ}
    (h : HasImpedanceMaxwellStability hbdd D k cOmega cImp)
    (hOmega : cOmega ≤ cOmega') (hImp : cImp ≤ cImp') :
    HasImpedanceMaxwellStability hbdd D k cOmega' cImp' := by
  intro j gT E hE; refine (h j gT E hE).trans ?_; gcongr

/-- Algebraic high-frequency stability predicate with threshold $k_0 > 0$, exponent
$\theta \in \mathbb{R}$, and constant $C_{\mathrm{stab}} > 0$. -/
def HasAlgebraicMaxwellStability (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k₀ θ Cstab : ℝ) (cOmega cImp : ℝ → ℝ) : Prop :=
  0 < k₀ ∧ 0 < Cstab ∧ ∀ k : ℝ, k₀ ≤ |k| →
    cOmega k ≤ Cstab * |k| ^ θ ∧
    cImp k ≤ Cstab * |k| ^ θ ∧
    HasImpedanceMaxwellStability hbdd D k (cOmega k) (cImp k)

/-- Unfolding of `HasAlgebraicMaxwellStability`. -/
lemma hasAlgebraicMaxwellStability_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (k₀ θ Cstab : ℝ) (cOmega cImp : ℝ → ℝ) :
    HasAlgebraicMaxwellStability hbdd D k₀ θ Cstab cOmega cImp =
      (0 < k₀ ∧ 0 < Cstab ∧ ∀ k : ℝ, k₀ ≤ |k| →
        cOmega k ≤ Cstab * |k| ^ θ ∧
        cImp k ≤ Cstab * |k| ^ θ ∧
        HasImpedanceMaxwellStability hbdd D k (cOmega k) (cImp k)) := by rfl

/-- Characterization of `HasAlgebraicMaxwellStability`. -/
@[simp, grind =] lemma hasAlgebraicMaxwellStability_iff (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k₀ θ Cstab : ℝ) (cOmega cImp : ℝ → ℝ) :
    HasAlgebraicMaxwellStability hbdd D k₀ θ Cstab cOmega cImp ↔
      0 < k₀ ∧ 0 < Cstab ∧ ∀ k : ℝ, k₀ ≤ |k| →
        cOmega k ≤ Cstab * |k| ^ θ ∧
        cImp k ≤ Cstab * |k| ^ θ ∧
        HasImpedanceMaxwellStability hbdd D k (cOmega k) (cImp k) := Iff.rfl

/-- Monotonicity of `HasAlgebraicMaxwellStability` in the leading constant $C_{\mathrm{stab}}$. -/
theorem HasAlgebraicMaxwellStability.mono_const {hbdd : Bornology.IsBounded Ω}
    {D : GaussGreenBundle 3} {k₀ θ Cstab Cstab' : ℝ} {cOmega cImp : ℝ → ℝ}
    (h : HasAlgebraicMaxwellStability hbdd D k₀ θ Cstab cOmega cImp)
    (hC : Cstab ≤ Cstab') :
    HasAlgebraicMaxwellStability hbdd D k₀ θ Cstab' cOmega cImp := by
  refine ⟨h.1, lt_of_lt_of_le h.2.1 hC, fun k hk ↦ ?_⟩
  rcases h.2.2 k hk with ⟨hOmega, hImp, hstab⟩
  have hrpow : 0 ≤ |k| ^ θ := Real.rpow_nonneg (abs_nonneg k) θ
  exact ⟨hOmega.trans (mul_le_mul_of_nonneg_right hC hrpow),
    hImp.trans (mul_le_mul_of_nonneg_right hC hrpow), hstab⟩

end StabilityPredicates

/-! ### 3. Galerkin Consistency Factor and Discrete Variational Formulation -/

section GalerkinDiscretization

variable {Ω : Set Euclid3}

/-- Galerkin consistency factor measuring discrete mass-form coupling against nonzero test fields
in $X_h \subseteq \mathbf{X}_{\mathrm{imp}}(\Omega, D)$. -/
def galerkinConsistencyFactor (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ)
    (w : impedanceMaxwellSubmodule hbdd D) : ℝ := by
  classical
  exact if w = 0 then 0
    else sSup ((fun vh : Xh ↦
      2 * ‖impedanceMassForm hbdd D k w vh‖ /
        (impedanceEnergyNorm k w *
          impedanceEnergyNorm k (vh : impedanceMaxwellSubmodule hbdd D))) ''
      {vh : Xh | (vh : impedanceMaxwellSubmodule hbdd D) ≠ 0})

/-- Function-level unfolding of `galerkinConsistencyFactor`. -/
lemma galerkinConsistencyFactor_def (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ) :
    galerkinConsistencyFactor hbdd D Xh k = fun w ↦ by
      classical
      exact if w = 0 then 0
        else sSup ((fun vh : Xh ↦
          2 * ‖impedanceMassForm hbdd D k w vh‖ /
            (impedanceEnergyNorm k w *
              impedanceEnergyNorm k (vh : impedanceMaxwellSubmodule hbdd D))) ''
          {vh : Xh | (vh : impedanceMaxwellSubmodule hbdd D) ≠ 0}) := by rfl

/-- Pointwise evaluation of `galerkinConsistencyFactor`. -/
@[simp, grind =] lemma galerkinConsistencyFactor_apply (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ)
    (w : impedanceMaxwellSubmodule hbdd D) :
    galerkinConsistencyFactor hbdd D Xh k w = by
      classical
      exact if w = 0 then 0
        else sSup ((fun vh : Xh ↦
          2 * ‖impedanceMassForm hbdd D k w vh‖ /
            (impedanceEnergyNorm k w *
              impedanceEnergyNorm k (vh : impedanceMaxwellSubmodule hbdd D))) ''
          {vh : Xh | (vh : impedanceMaxwellSubmodule hbdd D) ≠ 0}) := by rfl

/-- Vanishing of `galerkinConsistencyFactor` at $w = 0$. -/
theorem galerkinConsistencyFactor_zero (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ) :
    galerkinConsistencyFactor hbdd D Xh k 0 = 0 := by
  classical
  rw [galerkinConsistencyFactor_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Nonnegativity of `galerkinConsistencyFactor`. -/
theorem galerkinConsistencyFactor_nonneg (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ)
    (w : impedanceMaxwellSubmodule hbdd D) :
    0 ≤ galerkinConsistencyFactor hbdd D Xh k w := by
  classical
  rw [galerkinConsistencyFactor_apply]
  split_ifs
  · exact le_rfl
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨vh, _, rfl⟩
    exact div_nonneg (by positivity) (mul_nonneg (impedanceEnergyNorm_nonneg k w)
      (impedanceEnergyNorm_nonneg k (vh : impedanceMaxwellSubmodule hbdd D)))

/-- Sharp upper bound `galerkinConsistencyFactor hbdd D Xh k w ≤ 2` whenever $|k| \ge 1$. -/
theorem galerkinConsistencyFactor_le_two (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) {k : ℝ} (hk : 1 ≤ |k|)
    (w : impedanceMaxwellSubmodule hbdd D) :
    galerkinConsistencyFactor hbdd D Xh k w ≤ 2 := by
  classical
  rw [galerkinConsistencyFactor_apply]
  split_ifs with hw
  · norm_num
  · refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨vh, hvh, rfl⟩
    have hw_pos : 0 < impedanceEnergyNorm k w :=
      lt_of_lt_of_le (norm_pos_iff.mpr hw) (norm_le_impedanceEnergyNorm hk w)
    have hv_pos : 0 < impedanceEnergyNorm k (vh : impedanceMaxwellSubmodule hbdd D) :=
      lt_of_lt_of_le (norm_pos_iff.mpr hvh)
        (norm_le_impedanceEnergyNorm hk (vh : impedanceMaxwellSubmodule hbdd D))
    have hmul : impedanceMassNorm k w *
        impedanceMassNorm k (vh : impedanceMaxwellSubmodule hbdd D) ≤
        impedanceEnergyNorm k w *
          impedanceEnergyNorm k (vh : impedanceMaxwellSubmodule hbdd D) :=
      mul_le_mul (impedanceMassNorm_le_impedanceEnergyNorm k w)
        (impedanceMassNorm_le_impedanceEnergyNorm k _)
        (impedanceMassNorm_nonneg _ _) (impedanceEnergyNorm_nonneg _ _)
    have hbound : 2 * ‖impedanceMassForm hbdd D k w vh‖ ≤
        2 * (impedanceEnergyNorm k w *
          impedanceEnergyNorm k (vh : impedanceMaxwellSubmodule hbdd D)) :=
      (mul_le_mul_of_nonneg_left (norm_impedanceMassForm_le hbdd D k w vh) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hmul (by norm_num))
    exact (div_le_iff₀ (mul_pos hw_pos hv_pos)).mpr hbound

/-- Discrete Galerkin variational solution predicate on $X_h \subseteq
\mathbf{X}_{\mathrm{imp}}(\Omega, D)$. -/
def IsImpedanceMaxwellGalerkinSolution (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3)
    (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ)
    (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) (Eh : Xh) : Prop :=
  ∀ vh : Xh, impedanceMaxwellForm hbdd D k Eh vh = impedanceMaxwellRHS hbdd D j gT vh

/-- Unfolding of `IsImpedanceMaxwellGalerkinSolution`. -/
lemma isImpedanceMaxwellGalerkinSolution_def (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ)
    (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) (Eh : Xh) :
    IsImpedanceMaxwellGalerkinSolution hbdd D Xh k j gT Eh =
      ∀ vh : Xh, impedanceMaxwellForm hbdd D k Eh vh =
        impedanceMaxwellRHS hbdd D j gT vh := by rfl

/-- Characterization of `IsImpedanceMaxwellGalerkinSolution`. -/
@[simp, grind =] lemma isImpedanceMaxwellGalerkinSolution_iff (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (Xh : Submodule ℂ (impedanceMaxwellSubmodule hbdd D)) (k : ℝ)
    (j : Lp Vec3C 2 (volume.restrict Ω))
    (gT : Lp Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))) (Eh : Xh) :
    IsImpedanceMaxwellGalerkinSolution hbdd D Xh k j gT Eh ↔
      ∀ vh : Xh, impedanceMaxwellForm hbdd D k Eh vh =
        impedanceMaxwellRHS hbdd D j gT vh := Iff.rfl

end GalerkinDiscretization

/-! ### 4. Concrete Positive and Negative Witnesses on the Unit $3$-Ball -/

section BallWitnesses

open Metric

private lemma rhs_zero_aux {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (vf : E) (vt : F) :
    ⟪vf, (0 : E)⟫_ℂ + ⟪vt, (0 : F)⟫_ℂ = 0 := by simp only [inner_zero_right, add_zero]

private lemma form_self_of_curl_zero_of_trace_zero_aux {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (k : ℝ) {uc uf : E} {ut : F} (huc : uc = 0) (hut : ut = 0) :
    ⟪uc, uc⟫_ℂ - (k : ℂ) ^ 2 * ⟪uf, uf⟫_ℂ - Complex.I * (k : ℂ) * ⟪ut, ut⟫_ℂ =
      -((k : ℂ) ^ 2 * ⟪uf, uf⟫_ℂ) := by
  subst huc hut; simp only [inner_zero_left, mul_zero, sub_zero, zero_sub]

private lemma isImpedanceMaxwellSolution_zero {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (D : GaussGreenBundle 3) (k : ℝ) : IsImpedanceMaxwellSolution hbdd D k 0 0 0 := by
  rw [isImpedanceMaxwellSolution_iff]
  intro v
  have hlhs : impedanceMaxwellForm hbdd D k 0 v = 0 := by
    rw [ContinuousLinearMap.map_zero, zero_apply]
  exact hlhs.trans ((impedanceMaxwellRHS_apply hbdd D 0 0 v).trans (rhs_zero_aux _ _)).symm

/-- Positive solution witness on $B(0, 1)$: the zero field solves the homogeneous impedance
Maxwell variational problem for every wavenumber $k \in \mathbb{R}$. -/
theorem exists_isImpedanceMaxwellSolution_zero_ball3 (k : ℝ) :
    IsImpedanceMaxwellSolution (Ω := ball (0 : Euclid3) 1) isBounded_ball
      (ballGaussGreenBundle3 0 1) k 0 0 0 :=
  isImpedanceMaxwellSolution_zero isBounded_ball (ballGaussGreenBundle3 0 1) k

private lemma not_isImpedanceMaxwellSolution_of_curl_eq_zero_of_field_ne_zero
    {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω} {D : GaussGreenBundle 3} {k : ℝ}
    (hk : k ≠ 0) {u : impedanceMaxwellSubmodule hbdd D}
    (hcurl : impedanceMaxwellCurlCLM hbdd D u = 0)
    (hfield : impedanceMaxwellFieldCLM hbdd D u ≠ 0) :
    ¬ IsImpedanceMaxwellSolution hbdd D k 0 0 u := by
  intro hsol
  have him : -k * ‖impedanceMaxwellTraceCLM hbdd D u‖ ^ 2 = 0 :=
    (im_self_of_isImpedanceMaxwellSolution hsol).trans (congrArg Complex.im (rhs_zero_aux _ _))
  have htr_norm : ‖impedanceMaxwellTraceCLM hbdd D u‖ = 0 := by
    rcases mul_eq_zero.mp him with hk0 | hnorm
    · exact False.elim (hk (neg_eq_zero.mp hk0))
    · exact sq_eq_zero_iff.mp hnorm
  have htr : impedanceMaxwellTraceCLM hbdd D u = 0 := norm_eq_zero.mp htr_norm
  have huu : impedanceMaxwellForm hbdd D k u u = 0 :=
    (hsol u).trans ((impedanceMaxwellRHS_apply hbdd D 0 0 u).trans (rhs_zero_aux _ _))
  have hform : impedanceMaxwellForm hbdd D k u u =
      -((k : ℂ) ^ 2 * ⟪impedanceMaxwellFieldCLM hbdd D u,
        impedanceMaxwellFieldCLM hbdd D u⟫_ℂ) :=
    (impedanceMaxwellForm_apply hbdd D k u u).trans
      (form_self_of_curl_zero_of_trace_zero_aux k hcurl htr)
  have hprod : (k : ℂ) ^ 2 * ⟪impedanceMaxwellFieldCLM hbdd D u,
      impedanceMaxwellFieldCLM hbdd D u⟫_ℂ = 0 := neg_eq_zero.mp (hform.symm.trans huu)
  rcases mul_eq_zero.mp hprod with hk2_zero | hinner
  · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk) hk2_zero
  · exact hfield (inner_self_eq_zero.mp hinner)

/-- Negative solution witness on $B(0, 1)$: for $k \ne 0$, the nonzero curl-free witness from
`exists_nonzero_curlFree_mem_impedanceMaxwellSubmodule_ball3` does not solve the homogeneous
impedance Maxwell variational problem. -/
theorem not_isImpedanceMaxwellSolution_const_e0_zero_rhs_ball3 {k : ℝ} (hk : k ≠ 0) :
    let u := exists_nonzero_curlFree_mem_impedanceMaxwellSubmodule_ball3.choose
    ¬ IsImpedanceMaxwellSolution isBounded_ball (ballGaussGreenBundle3 0 1) k 0 0 u := by
  intro u
  have hu := exists_nonzero_curlFree_mem_impedanceMaxwellSubmodule_ball3.choose_spec
  exact not_isImpedanceMaxwellSolution_of_curl_eq_zero_of_field_ne_zero hk hu.2 hu.1

/-- Negative stability witness: `HasAlgebraicMaxwellStability` fails whenever
$C_{\mathrm{stab}} \le 0$. -/
theorem not_hasAlgebraicMaxwellStability_nonpos_const {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (D : GaussGreenBundle 3) (k₀ θ : ℝ) {Cstab : ℝ}
    (hC : Cstab ≤ 0) (cOmega cImp : ℝ → ℝ) :
    ¬ HasAlgebraicMaxwellStability hbdd D k₀ θ Cstab cOmega cImp :=
  fun h ↦ not_lt_of_ge hC h.2.1

end BallWitnesses

end MeasureTheory
