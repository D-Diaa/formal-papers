module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.Dynamics.Teichmuller.PeriodCoordinate
public import PaperLib.NumberTheory.NumberField.TotallyRealBounded
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Trace Fields of $\mathrm{SL}(2, \mathbb{R})$ Subgroups, Total Reality, and Period Scaling

Reusable (under standard Lean axioms) algebraic and geometric infrastructure for Veech groups and
Fuchsian subgroups
of $\mathrm{SL}(2, \mathbb{R})$:

1. **Trace fields & element classification** (`traceField`, `IsParabolicSL2`, `IsHyperbolicSL2`,
   `AreTransverseParabolicsSL2`): monotonicity, conjugation invariance, bridges to
   `Matrix.IsParabolic` / `Matrix.IsHyperbolic`, unique parabolic eigenlines, distinct real
   hyperbolic eigenvalues $\lambda, \lambda^{-1}$ ($|\lambda| > 1$), and generation of a
   hyperbolic element by any two transverse parabolics.
2. **Hubert–Lanneau / Thurston–Veech total reality** (`isReal_root_charpoly_diag_mul_transpose`,
   `isTotallyReal_closure_of_root_real_poly`, `isTotallyReal_traceField_of_thurstonVeech`):
   real (and nonnegative) characteristic roots of $\mathrm{diag}(d_1) A \mathrm{diag}(d_2)
   A^{\mathsf{T}}$, totally real simple extensions and subfields, and total reality of trace
   fields bounded by an eigenvalue extension of a rational weighted intersection matrix.
3. **Unit-area normalization & lattice containment** (`unitAreaDiagMatrix`,
   `riemannBilinearArea_mem_subfield`, `exists_pos_int_denom_of_fg_subfield_periods`,
   `exists_unitArea_scaledGaussianLattice_of_subfield_periods`):
   subfield membership of Riemann bilinear area, unit-area diagonal scaling
   $\mathrm{diag}(\mathrm{area}^{-1}, 1)$, and common positive integer denominators clearing
   any finitely generated period subgroup $\Lambda \le K + i K$ into
   $N^{-1}(\mathcal{O}_K + i \mathcal{O}_K)$.
4. **Concrete `[Nontrivial]` witnesses**: transverse shears in `Dynamics.specialLinearIntSubgroup 2`
   ($\mathrm{SL}(2, \mathbb{Z})$), trace field $\mathbb{Q}$, quadratic totally real field
   $\mathbb{Q}((3 + \sqrt{5})/2)$, and non-transverse shear powers generating a non-hyperbolic
   cyclic subgroup.

## Main declarations

- `Dynamics.traceField`, `Dynamics.traceField_def`, `Dynamics.trace_mem_traceField`,
  `Dynamics.traceField_mono`, `Dynamics.traceField_conj`, `Dynamics.traceField_conj_gl`,
  `Dynamics.traceField_bot`, `Dynamics.isTotallyReal_bot_subfield`
- `Dynamics.IsParabolicSL2`, `Dynamics.IsHyperbolicSL2`, `Dynamics.AreTransverseParabolicsSL2`,
  `Dynamics.isParabolicSL2_iff_matrix_isParabolic`,
  `Dynamics.isHyperbolicSL2_iff_matrix_isHyperbolic`,
  `Dynamics.IsParabolicSL2.exists_unique_eigenline`, `Dynamics.IsHyperbolicSL2.exists_eigenvalues`,
  `Dynamics.exists_isHyperbolicSL2_of_transverse_parabolics`
- `Dynamics.isReal_root_charpoly_diag_mul_transpose`,
  `Dynamics.nonneg_root_charpoly_diag_mul_transpose`,
  `Dynamics.isReal_root_charpoly_diag_mul_transpose_rat`,
  `Dynamics.numberField_adjoin_of_aeval_eq_zero`, `Dynamics.isTotallyReal_adjoin_of_root_real_poly`,
  `Dynamics.isTotallyReal_closure_of_root_real_poly`, `Dynamics.numberField_of_le_subfield`,
  `Dynamics.isTotallyReal_of_le_subfield`, `Dynamics.isTotallyReal_traceField_of_thurstonVeech`,
  `Dynamics.isTotallyReal_traceField_of_thurstonVeech_eigenvalue`
- `Dynamics.riemannBilinearArea_mem_subfield`, `Dynamics.unitAreaDiagMatrix`,
  `Dynamics.det_unitAreaDiagMatrix_pos`, `Dynamics.det_unitAreaDiagMatrix_mul`,
  `Dynamics.matTwoRealAct_unitAreaDiagMatrix_mem_subfield`,
  `Dynamics.riemannBilinearArea_unitAreaDiagMatrix`,
  `Dynamics.exists_pos_int_mul_mem_ringOfIntegers`,
  `Dynamics.exists_pos_int_denom_of_fg_subfield_periods`,
  `Dynamics.exists_pos_int_denom_of_fin_subfield_periods`,
  `Dynamics.exists_unitArea_scaledGaussianLattice_of_subfield_periods`,
  `Dynamics.exists_unitArea_riemann_scaledGaussianLattice`
- `Dynamics.sl2ShearUpper`, `Dynamics.sl2ShearLower`,
  `Dynamics.sl2ShearUpper_mem_specialLinearIntSubgroup`,
  `Dynamics.sl2ShearLower_mem_specialLinearIntSubgroup`,
  `Dynamics.areTransverseParabolicsSL2_sl2ShearUpper_sl2ShearLower`,
  `Dynamics.isHyperbolicSL2_sl2ShearUpper_mul_sl2ShearLower`,
  `Dynamics.traceField_specialLinearIntSubgroup_two_eq_bot`,
  `Dynamics.isTotallyReal_closure_golden_eigenvalue`,
  `Dynamics.not_areTransverseParabolicsSL2_sl2ShearUpper_sq`,
  `Dynamics.not_isHyperbolicSL2_of_mem_zpowers_sl2ShearUpper`
-/

@[expose] public section

open scoped Matrix MatrixGroups NumberField

namespace Dynamics

/-! ### 1. Trace fields of subgroups of `SL(2, ℝ)` -/

/-- The trace field $k_\Gamma = \mathbb{Q}(\mathrm{tr}\,\Gamma) \le \mathbb{R}$ of a subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$. -/
noncomputable def traceField (Γ : Subgroup SL(2, ℝ)) : Subfield ℝ :=
  Subfield.closure (Set.range fun g : Γ ↦ Matrix.trace (g.1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Definitional unfolding of `Dynamics.traceField`. -/
lemma traceField_def (Γ : Subgroup SL(2, ℝ)) :
    traceField Γ =
      Subfield.closure (Set.range fun g : Γ ↦ Matrix.trace (g.1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

/-- The trace of every element `g ∈ Γ` belongs to `Dynamics.traceField Γ`. -/
@[simp] lemma trace_mem_traceField {Γ : Subgroup SL(2, ℝ)} {g : SL(2, ℝ)} (hg : g ∈ Γ) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ traceField Γ :=
  Subfield.subset_closure ⟨⟨g, hg⟩, rfl⟩

/-- Monotonicity of `Dynamics.traceField` with respect to subgroup inclusion. -/
theorem traceField_mono {Γ₁ Γ₂ : Subgroup SL(2, ℝ)} (h : Γ₁ ≤ Γ₂) : traceField Γ₁ ≤ traceField Γ₂ :=
  Subfield.closure_le.mpr (by rintro _ ⟨⟨g, hg⟩, rfl⟩; exact trace_mem_traceField (h hg))

private lemma trace_conj_sl2 (h g : SL(2, ℝ)) :
    Matrix.trace ((h * g * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.trace g.1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]; rw [Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul]

/-- Conjugation by `h ∈ SL(2, ℝ)` preserves `Dynamics.traceField`. -/
@[simp] theorem traceField_conj (Γ : Subgroup SL(2, ℝ)) (h : SL(2, ℝ)) :
    traceField (Γ.map (↑(MulAut.conj h) : SL(2, ℝ) →* SL(2, ℝ))) = traceField Γ := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
  · rintro _ ⟨⟨_, g, hg, rfl⟩, rfl⟩
    change Matrix.trace ((h * g * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ traceField Γ
    rw [trace_conj_sl2]; exact trace_mem_traceField hg
  · rintro _ ⟨⟨g, hg⟩, rfl⟩; dsimp only; rw [← trace_conj_sl2 h g]
    exact trace_mem_traceField (show h * g * h⁻¹ ∈ Γ.map (↑(MulAut.conj h) : SL(2, ℝ) →* SL(2, ℝ))
      from ⟨g, hg, rfl⟩)

/-- Conjugation of an `SL(2, ℝ)` subgroup by any `h : GL (Fin 2) ℝ` preserves the trace field. -/
theorem traceField_conj_gl (Γ : Subgroup SL(2, ℝ)) (h : GL (Fin 2) ℝ) :
    Subfield.closure (Set.range fun g : Γ ↦
      Matrix.trace (h.1 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) * h.1⁻¹)) = traceField Γ := by
  have htr : ∀ g : Γ, Matrix.trace (h.1 * (g.1 : Matrix (Fin 2) (Fin 2) ℝ) * h.1⁻¹) =
      Matrix.trace (g.1 : Matrix (Fin 2) (Fin 2) ℝ) := fun g ↦ by
    rw [Matrix.trace_mul_cycle,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), Matrix.one_mul]
  simp only [traceField_def, htr]

/-- The trivial subgroup of `SL(2, ℝ)` has trace field `⊥` ($\mathbb{Q}$). -/
@[simp] theorem traceField_bot : traceField (⊥ : Subgroup SL(2, ℝ)) = ⊥ := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) bot_le; rintro _ ⟨⟨g, hg⟩, rfl⟩; dsimp only
  rw [Subgroup.mem_bot.mp hg, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_fin_two]
  simpa using Subfield.add_mem (⊥ : Subfield ℝ) (Subfield.one_mem _) (Subfield.one_mem _)

/-- The prime subfield `⊥ : Subfield K` of any characteristic-zero field `K` is a totally real
number field (`NumberField (⊥ : Subfield K) ∧ NumberField.IsTotallyReal (⊥ : Subfield K)`). -/
theorem isTotallyReal_bot_subfield (K : Type*) [Field K] [CharZero K] :
    NumberField (⊥ : Subfield K) ∧ NumberField.IsTotallyReal (⊥ : Subfield K) :=
  ⟨inferInstance, inferInstance⟩

/-! ### 2. Parabolic and hyperbolic elements of `SL(2, ℝ)` -/

/-- An element $g \in \mathrm{SL}(2, \mathbb{R})$ is *parabolic* if $g \ne \pm I$ and
$|\mathrm{tr}(g)| = 2$. -/
def IsParabolicSL2 (g : SL(2, ℝ)) : Prop :=
  g ≠ 1 ∧ g ≠ -1 ∧ |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| = 2

lemma isParabolicSL2_def (g : SL(2, ℝ)) :
    IsParabolicSL2 g = (g ≠ 1 ∧ g ≠ -1 ∧ |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| = 2) := rfl

@[simp, grind =] lemma isParabolicSL2_iff (g : SL(2, ℝ)) :
    IsParabolicSL2 g ↔ g ≠ 1 ∧ g ≠ -1 ∧ |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| = 2 := Iff.rfl

/-- An element $g \in \mathrm{SL}(2, \mathbb{R})$ is *hyperbolic* if $|\mathrm{tr}(g)| > 2$. -/
def IsHyperbolicSL2 (g : SL(2, ℝ)) : Prop :=
  2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)|

lemma isHyperbolicSL2_def (g : SL(2, ℝ)) :
    IsHyperbolicSL2 g = (2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)|) := rfl

@[simp, grind =] lemma isHyperbolicSL2_iff (g : SL(2, ℝ)) :
    IsHyperbolicSL2 g ↔ 2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| := Iff.rfl

/-- Bridge from `Dynamics.IsParabolicSL2` to Mathlib's `Matrix.IsParabolic`. -/
theorem isParabolicSL2_iff_matrix_isParabolic (g : SL(2, ℝ)) :
    IsParabolicSL2 g ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic := by
  have habs : (g : Matrix (Fin 2) (Fin 2) ℝ).discr = 0 ↔ |Matrix.trace g.1| = 2 := by
    rw [Matrix.discr_fin_two, g.prop, mul_one, sub_eq_zero]
    exact ⟨fun h ↦ by nlinarith [sq_abs (Matrix.trace g.1), abs_nonneg (Matrix.trace g.1)],
      fun h ↦ by rw [← sq_abs, h]; norm_num⟩
  have hscal : (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.range (Matrix.scalar (Fin 2)) ↔
      g = 1 ∨ g = -1 := by
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨1, by simp [h]⟩)
      (fun h ↦ ⟨-1, by subst h; ext i j; fin_cases i <;> fin_cases j <;> simp⟩)⟩
    rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by
      simpa [g.prop, Matrix.det_diagonal, sq] using congr_arg Matrix.det hc) with rfl | rfl
    · exact Or.inl (by ext i j; simpa using congr_fun (congr_fun hc.symm i) j)
    · exact Or.inr (by ext i j; have h' := congr_fun (congr_fun hc.symm i) j
                       fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar_apply] using h')
  rw [isParabolicSL2_iff, Matrix.IsParabolic, habs, hscal, not_or, and_assoc]

/-- Bridge from `Dynamics.IsHyperbolicSL2` to Mathlib's `Matrix.IsHyperbolic`. -/
theorem isHyperbolicSL2_iff_matrix_isHyperbolic (g : SL(2, ℝ)) :
    IsHyperbolicSL2 g ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  rw [isHyperbolicSL2_iff, Matrix.IsHyperbolic, Matrix.discr_fin_two, g.prop, mul_one, sub_pos,
    ← sq_abs]
  exact ⟨fun h ↦ by nlinarith [abs_nonneg (Matrix.trace g.1)],
    fun h ↦ by nlinarith [abs_nonneg (Matrix.trace g.1)]⟩

/-- Conjugation invariance of `Dynamics.IsParabolicSL2`. -/
theorem isParabolicSL2_conj_iff (h g : SL(2, ℝ)) :
    IsParabolicSL2 (h * g * h⁻¹) ↔ IsParabolicSL2 g := by
  rw [isParabolicSL2_iff_matrix_isParabolic, isParabolicSL2_iff_matrix_isParabolic]
  let hGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL h
  rw [show ((h * g * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = hGL.val * g.1 * hGL.val⁻¹ by
    simp only [Matrix.SpecialLinearGroup.coe_mul, (Matrix.inv_eq_right_inv (show h.1 * (h⁻¹).1 = 1
      by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one])).symm]; rfl]
  exact Matrix.isParabolic_conj_iff hGL

/-- Conjugation invariance of `Dynamics.IsHyperbolicSL2`. -/
theorem isHyperbolicSL2_conj_iff (h g : SL(2, ℝ)) :
    IsHyperbolicSL2 (h * g * h⁻¹) ↔ IsHyperbolicSL2 g := by
  rw [isHyperbolicSL2_iff, isHyperbolicSL2_iff, trace_conj_sl2]

/-- Negation invariance of `Dynamics.IsParabolicSL2`. -/
theorem isParabolicSL2_neg_iff (g : SL(2, ℝ)) : IsParabolicSL2 (-g) ↔ IsParabolicSL2 g := by
  rw [isParabolicSL2_iff_matrix_isParabolic, isParabolicSL2_iff_matrix_isParabolic]
  exact Matrix.isParabolic_neg_iff

/-- Negation invariance of `Dynamics.IsHyperbolicSL2`. -/
theorem isHyperbolicSL2_neg_iff (g : SL(2, ℝ)) : IsHyperbolicSL2 (-g) ↔ IsHyperbolicSL2 g := by
  rw [isHyperbolicSL2_iff, isHyperbolicSL2_iff]
  change 2 < |Matrix.trace (-g.1)| ↔ 2 < |Matrix.trace g.1|; rw [Matrix.trace_neg, abs_neg]

private lemma trace_inv_sl2 (g : SL(2, ℝ)) :
    Matrix.trace ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.trace g.1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.adjugate_fin_two]; simp [add_comm]

/-- Inversion invariance of `Dynamics.IsParabolicSL2`. -/
theorem isParabolicSL2_inv_iff (g : SL(2, ℝ)) : IsParabolicSL2 g⁻¹ ↔ IsParabolicSL2 g := by
  have hneg : g⁻¹ = -1 ↔ g = -1 := ⟨fun h ↦ by rw [← inv_inv g, h]; simp, fun h ↦ by simp [h]⟩
  simp only [isParabolicSL2_iff, trace_inv_sl2, ne_eq, inv_eq_one, hneg]

/-- Inversion invariance of `Dynamics.IsHyperbolicSL2`. -/
theorem isHyperbolicSL2_inv_iff (g : SL(2, ℝ)) : IsHyperbolicSL2 g⁻¹ ↔ IsHyperbolicSL2 g := by
  rw [isHyperbolicSL2_iff, isHyperbolicSL2_iff, trace_inv_sl2]

private lemma exists_smul_of_cross_eq {v w : Fin 2 → ℝ} (hv : v ≠ 0)
    (hcross : v 0 * w 1 = v 1 * w 0) : ∃ t : ℝ, w = t • v ∧ (w ≠ 0 → t ≠ 0) := by
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨w 0 / v 0, by
      ext i; fin_cases i
      · simp [smul_eq_mul, div_mul_cancel₀ _ hv0]
      · change w 1 = w 0 / v 0 * v 1; apply mul_left_cancel₀ hv0; rw [hcross]; field_simp,
      fun hw ht ↦ hw (by
        have hw0 : w 0 = 0 := (div_eq_zero_iff.mp ht).resolve_right hv0
        have hw1 : w 1 = 0 := (mul_eq_zero.mp (by rwa [hw0, mul_zero] at hcross)).resolve_left hv0
        ext i; fin_cases i <;> simp [hw0, hw1])⟩
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
    have hw0 : w 0 = 0 :=
      (mul_eq_zero.mp (by rw [hv0, zero_mul] at hcross; exact hcross.symm)).resolve_left hv1
    refine ⟨w 1 / v 1, by
      ext i; fin_cases i
      · change w 0 = w 1 / v 1 * v 0; simp [hw0, hv0]
      · change w 1 = w 1 / v 1 * v 1; rw [div_mul_cancel₀ _ hv1],
      fun hw ht ↦ hw (by
        have hw1 : w 1 = 0 := (div_eq_zero_iff.mp ht).resolve_right hv1
        ext i; fin_cases i <;> simp [hw0, hw1])⟩

private lemma parabolic_decomp {g : SL(2, ℝ)} (hg : IsParabolicSL2 g) :
    ∃ ε : ℝ, ∃ N : Matrix (Fin 2) (Fin 2) ℝ,
      ε ^ 2 = 1 ∧ g.1 = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N ∧
      N ≠ 0 ∧ N ^ 2 = 0 ∧ Matrix.trace N = 0 := by
  obtain ⟨a, N, hEq, hN0, hN2⟩ :=
    Matrix.isParabolic_iff_exists.mp ((isParabolicSL2_iff_matrix_isParabolic g).mp hg)
  have htrN : Matrix.trace N = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hN2⟩).eq_zero
  have htr : Matrix.trace g.1 = 2 * a := by
    rw [hEq, Matrix.trace_add, htrN, add_zero, Matrix.scalar_apply, Matrix.trace_diagonal]; simp
  exact ⟨a, N, by nlinarith [show (2 * a) ^ 2 = 4 by rw [← htr, ← sq_abs, hg.2.2]; norm_num],
    by simpa [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul] using hEq, hN0, hN2, htrN⟩

private lemma nilpotent_nonzero_col {N : Matrix (Fin 2) (Fin 2) ℝ} (hN0 : N ≠ 0) (hN2 : N ^ 2 = 0) :
    ((fun i ↦ N i 0) ≠ 0 ∧ N.mulVec (fun i ↦ N i 0) = 0) ∨
      ((fun i ↦ N i 1) ≠ 0 ∧ N.mulVec (fun i ↦ N i 1) = 0) := by
  have hcol : ∀ j : Fin 2, N.mulVec (fun i ↦ N i j) = 0 := fun j ↦ by
    ext i; simpa [sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using
      congr_fun (congr_fun hN2 i) j
  by_cases hc0 : (fun i : Fin 2 ↦ N i 0) ≠ 0
  · exact Or.inl ⟨hc0, hcol 0⟩
  · exact Or.inr ⟨fun h1 ↦ hN0 (by
      ext i j; fin_cases j; exacts [congr_fun (not_not.mp hc0) i, congr_fun h1 i]), hcol 1⟩

/-- Every parabolic element of `SL(2, ℝ)` has a unique eigenline in $\mathbb{R}^2$, with
eigenvalue $\varepsilon = \mathrm{tr}(g) / 2 \in \{\pm 1\}$. -/
theorem IsParabolicSL2.exists_unique_eigenline {g : SL(2, ℝ)} (hg : IsParabolicSL2 g) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ g.1.mulVec v = (Matrix.trace g.1 / 2) • v ∧
      ∀ w : Fin 2 → ℝ, w ≠ 0 → (∃ μ : ℝ, g.1.mulVec w = μ • w) →
        ∃ t : ℝ, t ≠ 0 ∧ w = t • v := by
  obtain ⟨ε, N, _, hEq, hN0, hN2, htrN⟩ := parabolic_decomp hg
  have hε_eq : ε = Matrix.trace g.1 / 2 := by
    linarith [show Matrix.trace g.1 = 2 * ε by
      rw [hEq, Matrix.trace_add, htrN, add_zero, Matrix.trace_smul, Matrix.trace_one]
      simp [smul_eq_mul]; ring]
  have hN11 : N 0 0 + N 1 1 = 0 := by rwa [← Matrix.trace_fin_two]
  have hcol_eig : ∀ (j : Fin 2), (fun i ↦ N i j) ≠ 0 → N.mulVec (fun i ↦ N i j) = 0 →
      (∀ w : Fin 2 → ℝ, N.mulVec w = 0 → N 0 j * w 1 = N 1 j * w 0) →
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ g.1.mulVec v = (Matrix.trace g.1 / 2) • v ∧
        ∀ w : Fin 2 → ℝ, w ≠ 0 → (∃ μ : ℝ, g.1.mulVec w = μ • w) →
          ∃ t : ℝ, t ≠ 0 ∧ w = t • v := fun j hv0 hNv hcross_fn ↦ by
    refine ⟨fun i ↦ N i j, hv0, by
      rw [← hε_eq, hEq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, add_zero],
      fun w hw0 ⟨μ, hgw⟩ ↦ ?_⟩
    have hNw_eq : N.mulVec w = (μ - ε) • w := by
      have h1 : g.1.mulVec w = ε • w + N.mulVec w := by
        rw [hEq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [sub_smul]; exact eq_sub_of_add_eq' (h1.symm.trans hgw)
    have hN2w : ((μ - ε) ^ 2) • w = 0 := by
      rw [sq, mul_smul, ← hNw_eq, ← Matrix.mulVec_smul, ← hNw_eq, Matrix.mulVec_mulVec, ← sq, hN2,
        Matrix.zero_mulVec]
    have hNw : N.mulVec w = 0 := by
      rw [hNw_eq, show μ - ε = 0 by
        exact sq_eq_zero_iff.mp ((smul_eq_zero.mp hN2w).resolve_right hw0), zero_smul]
    obtain ⟨t, ht, ht0⟩ := exists_smul_of_cross_eq hv0 (hcross_fn w hNw); exact ⟨t, ht0 hw0, ht⟩
  rcases nilpotent_nonzero_col hN0 hN2 with ⟨hv0, hNv⟩ | ⟨hv0, hNv⟩
  · exact hcol_eig 0 hv0 hNv fun w hNw ↦ by
      linear_combination w 1 * hN11 - (by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hNw 1 :
        N 1 0 * w 0 + N 1 1 * w 1 = 0)
  · exact hcol_eig 1 hv0 hNv fun w hNw ↦ by
      linear_combination (by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hNw 0 :
        N 0 0 * w 0 + N 0 1 * w 1 = 0) - w 0 * hN11

/-- Every hyperbolic element $g \in \mathrm{SL}(2, \mathbb{R})$ has distinct real eigenvalues
$\lambda, \lambda^{-1}$ with $|\lambda| > 1$ and corresponding nonzero eigenvectors in
$\mathbb{R}^2$. -/
theorem IsHyperbolicSL2.exists_eigenvalues {g : SL(2, ℝ)} (hg : IsHyperbolicSL2 g) :
    ∃ lam : ℝ, 1 < |lam| ∧ lam ≠ lam⁻¹ ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ g.1.mulVec v = lam • v) ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ g.1.mulVec w = lam⁻¹ • w) := by
  set t : ℝ := Matrix.trace g.1; have ht : 2 < |t| := hg
  have hdisc : 0 < t ^ 2 - 4 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  set s : ℝ := Real.sqrt (t ^ 2 - 4); have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt hdisc.le
  set lam : ℝ := if 0 ≤ t then (t + s) / 2 else (t - s) / 2
  have hlam_eq : lam ^ 2 - t * lam + 1 = 0 := by
    by_cases ht0 : 0 ≤ t <;> simp only [lam, ht0, ↓reduceIte] <;> nlinarith [hs_sq]
  have hlam_abs : 1 < |lam| := by
    by_cases ht0 : 0 ≤ t
    · have : 1 < lam := by simp only [lam, ht0, ↓reduceIte]; linarith [abs_of_nonneg ht0 ▸ ht]
      rwa [abs_of_pos (by linarith)]
    · push Not at ht0
      have : lam < -1 := by simp only [lam, ht0.not_ge, ↓reduceIte]; linarith [abs_of_neg ht0 ▸ ht]
      rw [abs_of_neg (by linarith)]; linarith
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlam_abs; linarith
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun heq ↦ by
    nlinarith [abs_nonneg lam, show |lam| * |lam| = 1 by
      rw [← abs_mul]; nth_rw 2 [heq]; rw [mul_inv_cancel₀ hlam_ne, abs_one]]
  have heig : ∀ μ : ℝ, μ ^ 2 - t * μ + 1 = 0 →
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ g.1.mulVec v = μ • v := fun μ hμ ↦ by
    have hdet0 : (g.1 - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      have hdet1 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 :=
        (Matrix.det_fin_two g.1).symm.trans g.prop
      rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; norm_num; linear_combination hμ + hdet1 + μ * Matrix.trace_fin_two g.1
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact ⟨v, hv0, by rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hv⟩
  have hinv_eq : (lam⁻¹) ^ 2 - t * lam⁻¹ + 1 = 0 :=
    (mul_eq_zero.mp ((by field_simp [hlam_ne]; ring :
      lam ^ 2 * ((lam⁻¹) ^ 2 - t * lam⁻¹ + 1) = lam ^ 2 - t * lam + 1).trans hlam_eq)).resolve_left
      (pow_ne_zero 2 hlam_ne)
  exact ⟨lam, hlam_abs, hlam_ne_inv, heig lam hlam_eq, heig lam⁻¹ hinv_eq⟩

/-- Two parabolic elements $p, q \in \mathrm{SL}(2, \mathbb{R})$ are *transverse* if they do not
share a common eigenline in $\mathbb{R}^2$. -/
def AreTransverseParabolicsSL2 (p q : SL(2, ℝ)) : Prop :=
  IsParabolicSL2 p ∧ IsParabolicSL2 q ∧
    ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (∃ μ : ℝ, p.1.mulVec v = μ • v) ∧ (∃ ν : ℝ, q.1.mulVec v = ν • v)

lemma areTransverseParabolicsSL2_def (p q : SL(2, ℝ)) :
    AreTransverseParabolicsSL2 p q = (IsParabolicSL2 p ∧ IsParabolicSL2 q ∧
      ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (∃ μ : ℝ, p.1.mulVec v = μ • v) ∧
        (∃ ν : ℝ, q.1.mulVec v = ν • v)) := rfl

@[simp, grind =] lemma areTransverseParabolicsSL2_iff (p q : SL(2, ℝ)) :
    AreTransverseParabolicsSL2 p q ↔ IsParabolicSL2 p ∧ IsParabolicSL2 q ∧
      ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (∃ μ : ℝ, p.1.mulVec v = μ • v) ∧
        (∃ ν : ℝ, q.1.mulVec v = ν • v) := Iff.rfl

/-- Symmetry of `Dynamics.AreTransverseParabolicsSL2`. -/
theorem AreTransverseParabolicsSL2.symm {p q : SL(2, ℝ)} (h : AreTransverseParabolicsSL2 p q) :
    AreTransverseParabolicsSL2 q p :=
  ⟨h.2.1, h.1, fun ⟨v, hv0, hqv, hpv⟩ ↦ h.2.2 ⟨v, hv0, hpv, hqv⟩⟩

private lemma exists_eigenvector_of_trace_nilpotent_mul_eq_zero {M Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hM0 : M ≠ 0) (hM2 : M ^ 2 = 0) (htrMQ : Matrix.trace (M * Q) = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = 0 ∧ ∃ ν : ℝ, Q.mulVec v = ν • v := by
  have htrM : M 0 0 + M 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]; exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hM2⟩).eq_zero
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    rw [← Matrix.det_fin_two]; exact (pow_eq_zero_iff two_ne_zero).mp <| by
      have h := congr_arg Matrix.det hM2; rwa [Matrix.det_pow, Matrix.det_zero] at h
  have htrQ : M 0 0 * Q 0 0 + M 0 1 * Q 1 0 + M 1 0 * Q 0 1 + M 1 1 * Q 1 1 = 0 := by
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, add_assoc] using htrMQ
  rcases nilpotent_nonzero_col hM0 hM2 with ⟨hc0, hM0_col⟩ | ⟨hc1, hM1_col⟩
  · obtain ⟨ν, hν, _⟩ := exists_smul_of_cross_eq (w := Q.mulVec (fun i ↦ M i 0)) hc0 (by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -M 1 0 * htrQ - Q 1 0 * hdetM + (M 0 0 * Q 1 0 + M 1 0 * Q 1 1) * htrM)
    exact ⟨fun i ↦ M i 0, hc0, hM0_col, ν, hν⟩
  · obtain ⟨ν, hν, _⟩ := exists_smul_of_cross_eq (w := Q.mulVec (fun i ↦ M i 1)) hc1 (by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination M 0 1 * htrQ + Q 0 1 * hdetM - (M 0 1 * Q 0 0 + M 1 1 * Q 0 1) * htrM)
    exact ⟨fun i ↦ M i 1, hc1, hM1_col, ν, hν⟩

private lemma zpow_unipotent_eq {p : SL(2, ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : p.1 = 1 + M) (hM2 : M ^ 2 = 0) (n : ℤ) : (p ^ n).1 = 1 + (n : ℝ) • M := by
  have hMM : M * M = 0 := by rwa [← sq]
  have hstep : ∀ (q : SL(2, ℝ)) (c : ℝ), q.1 = 1 + c • M →
      ∀ k : ℕ, (q ^ k).1 = 1 + (k : ℝ) • (c • M) := fun q c hq k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hq, add_mul, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hMM, smul_zero, add_zero]
      push_cast; rw [add_smul, one_smul, add_assoc]
  have hinv : (p⁻¹).1 = 1 + (-1 : ℝ) • M := by
    have h1 : p.1 * (1 + (-1 : ℝ) • M) = 1 := by
      rw [neg_smul, one_smul, ← sub_eq_add_neg, hp, add_mul, mul_sub, mul_sub, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one, hMM]; abel
    have h3 : (p⁻¹).1 * p.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc (p⁻¹).1 = (p⁻¹).1 * (p.1 * (1 + (-1 : ℝ) • M)) := by rw [h1, Matrix.mul_one]
      _ = 1 + (-1 : ℝ) • M := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  cases n with
  | ofNat k => simpa [one_smul] using hstep p 1 (by simpa using hp) k
  | negSucc k =>
    rw [show p ^ Int.negSucc k = (p⁻¹) ^ (k + 1) by rw [zpow_negSucc, inv_pow],
      hstep p⁻¹ (-1) hinv (k + 1), smul_smul]; congr 2; push_cast; ring

/-- **Two transverse parabolics generate a hyperbolic element**: if $p, q \in \Gamma \le
\mathrm{SL}(2, \mathbb{R})$ are transverse parabolic elements, then there exists $n \in \mathbb{Z}$
such that $p^{2n} q \in \Gamma$ is hyperbolic. -/
theorem exists_isHyperbolicSL2_of_transverse_parabolics {Γ : Subgroup SL(2, ℝ)}
    {p q : SL(2, ℝ)} (hp : p ∈ Γ) (hq : q ∈ Γ) (htrans : AreTransverseParabolicsSL2 p q) :
    ∃ n : ℤ, p ^ (2 * n) * q ∈ Γ ∧ IsHyperbolicSL2 (p ^ (2 * n) * q) := by
  obtain ⟨ε, N, hε2, hpEq, hN0, hN2, _⟩ := parabolic_decomp htrans.1
  set M : Matrix (Fin 2) (Fin 2) ℝ := (2 * ε) • N
  have h2ε : 2 * ε ≠ 0 := fun h0 ↦ by rw [show ε = 0 by linarith] at hε2; norm_num at hε2
  have hM2 : M ^ 2 = 0 := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, ← sq, hN2, smul_zero, smul_zero]
  have hp2 : (p ^ 2).1 = 1 + M := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, hpEq]; simp only [add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, show N * N = 0 by rwa [← sq], add_zero,
      smul_smul, show ε * ε = 1 by rwa [← sq], one_smul, add_assoc, M]; rw [← add_smul, ← two_mul]
  have htrMq_ne : Matrix.trace (M * q.1) ≠ 0 := fun hzero ↦ by
    obtain ⟨v, hv0, hMv, ν, hqv⟩ :=
      exists_eigenvector_of_trace_nilpotent_mul_eq_zero (smul_ne_zero h2ε hN0) hM2 hzero
    have hNv : N.mulVec v = 0 := (smul_eq_zero.mp (by rwa [← Matrix.smul_mulVec])).resolve_left h2ε
    exact htrans.2.2 ⟨v, hv0, ⟨ε, by
      rw [hpEq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, add_zero]⟩, ⟨ν, hqv⟩⟩
  set c : ℝ := Matrix.trace (M * q.1)
  obtain ⟨m, hm⟩ := exists_int_gt ((2 + |Matrix.trace q.1|) / |c|)
  set n : ℤ := if 0 < c then m else -m
  have hnc : 2 + |Matrix.trace q.1| < (n : ℝ) * c := by
    have hmul_lt := (div_lt_iff₀ (abs_pos.mpr htrMq_ne)).mp hm
    by_cases hc0 : 0 < c
    · simp only [n, hc0, ↓reduceIte]; rwa [abs_of_pos hc0] at hmul_lt
    · simp only [n, hc0, ↓reduceIte, Int.cast_neg]
      rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hc0) htrMq_ne)] at hmul_lt; linarith
  have htr_n : Matrix.trace ((p ^ (2 * n) * q).1) = Matrix.trace q.1 + (n : ℝ) * c := by
    rw [show p ^ (2 * n) = (p ^ 2) ^ n by rw [← zpow_natCast p 2, ← zpow_mul]; simp,
      Matrix.SpecialLinearGroup.coe_mul, zpow_unipotent_eq hp2 hM2 n,
      add_mul, Matrix.one_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨n, Γ.mul_mem (Γ.zpow_mem hp (2 * n)) hq, (isHyperbolicSL2_iff _).mpr ?_⟩
  have htri := abs_add_le (Matrix.trace q.1 + (n : ℝ) * c) (-Matrix.trace q.1)
  rw [htr_n]; rw [show Matrix.trace q.1 + (n : ℝ) * c + -Matrix.trace q.1 = (n : ℝ) * c by ring,
    abs_neg] at htri; linarith [le_abs_self ((n : ℝ) * c)]

/-! ### 3. Hubert–Lanneau / Thurston–Veech total reality -/

/-- Characteristic-polynomial identity between `diag(d₁) * A * diag(d₂) * Aᵀ` and its symmetric
conjugate `diag(√d₁) * A * diag(d₂) * Aᵀ * diag(√d₁)` when `d₁ ≥ 0`. -/
theorem charpoly_diag_mul_transpose_eq_symm {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℝ}
    (hd₁ : ∀ i, 0 ≤ d₁ i) (d₂ : Fin k₂ → ℝ) (A : Matrix (Fin k₁) (Fin k₂) ℝ) :
    (Matrix.diagonal d₁ * A * Matrix.diagonal d₂ * Aᵀ).charpoly =
      (Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * A * Matrix.diagonal d₂ * Aᵀ *
        Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i))).charpoly := by
  have hdiag : Matrix.diagonal d₁ = Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact (Real.mul_self_sqrt (hd₁ i)).symm
  rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.charpoly_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The symmetrized matrix `diag(s₁) * A * diag(d₂) * Aᵀ * diag(s₁)` is real Hermitian. -/
theorem isHermitian_symm_diag_mul_transpose {k₁ k₂ : ℕ} (s₁ : Fin k₁ → ℝ) (d₂ : Fin k₂ → ℝ)
    (A : Matrix (Fin k₁) (Fin k₂) ℝ) :
    (Matrix.diagonal s₁ * A * Matrix.diagonal d₂ * Aᵀ * Matrix.diagonal s₁).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Real-spectrum theorem**: every complex root of the characteristic polynomial of
$\mathrm{diag}(d_1) A \mathrm{diag}(d_2) A^{\mathsf{T}}$ ($d_1 \ge 0$) is real. -/
theorem isReal_root_charpoly_diag_mul_transpose {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℝ}
    (hd₁ : ∀ i, 0 ≤ d₁ i) (d₂ : Fin k₂ → ℝ) (A : Matrix (Fin k₁) (Fin k₂) ℝ)
    {z : ℂ} (hz : Polynomial.aeval z
      (Matrix.diagonal d₁ * A * Matrix.diagonal d₂ * Aᵀ).charpoly = 0) : z.im = 0 := by
  have hS := isHermitian_symm_diag_mul_transpose (fun i ↦ Real.sqrt (d₁ i)) d₂ A
  rw [charpoly_diag_mul_transpose_eq_symm hd₁ d₂ A, hS.charpoly_eq, map_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    sub_eq_zero] at hi; rw [hi, Complex.ofReal_im]

/-- When both $d_1 \ge 0$ and $d_2 \ge 0$, every complex root of the characteristic polynomial of
$\mathrm{diag}(d_1) A \mathrm{diag}(d_2) A^{\mathsf{T}}$ is real and nonnegative. -/
theorem nonneg_root_charpoly_diag_mul_transpose {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℝ} {d₂ : Fin k₂ → ℝ}
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j) (A : Matrix (Fin k₁) (Fin k₂) ℝ)
    {z : ℂ} (hz : Polynomial.aeval z
      (Matrix.diagonal d₁ * A * Matrix.diagonal d₂ * Aᵀ).charpoly = 0) :
    z.im = 0 ∧ 0 ≤ z.re := by
  set B : Matrix (Fin k₁) (Fin k₂) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * A * Matrix.diagonal (fun j ↦ Real.sqrt (d₂ j))
  have hS_psd : (Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * A * Matrix.diagonal d₂ * Aᵀ *
      Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i))).PosSemidef := by
    have hd₂_eq : Matrix.diagonal d₂ = Matrix.diagonal (fun j ↦ Real.sqrt (d₂ j)) *
        Matrix.diagonal (fun j ↦ Real.sqrt (d₂ j)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; exact (Real.mul_self_sqrt (hd₂ j)).symm
    have hS_eq : Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * A * Matrix.diagonal d₂ * Aᵀ *
        Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) = B * Bᴴ := by
      simp only [B, hd₂_eq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    exact hS_eq ▸ Matrix.posSemidef_self_mul_conjTranspose B
  rw [charpoly_diag_mul_transpose_eq_symm hd₁ d₂ A, hS_psd.isHermitian.charpoly_eq, map_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    sub_eq_zero] at hi; rw [hi, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hS_psd.eigenvalues_nonneg i⟩

/-- Rational-matrix real-spectrum theorem: for $q_1 \ge 0$, every complex root of the
characteristic polynomial of $\mathrm{diag}(q_1) A \mathrm{diag}(q_2) A^{\mathsf{T}}$ over
$\mathbb{Q}$ is real. -/
theorem isReal_root_charpoly_diag_mul_transpose_rat {k₁ k₂ : ℕ} {q₁ : Fin k₁ → ℚ}
    (hq₁ : ∀ i, 0 ≤ q₁ i) (q₂ : Fin k₂ → ℚ) (A : Matrix (Fin k₁) (Fin k₂) ℚ)
    {z : ℂ} (hz : Polynomial.aeval z
      (Matrix.diagonal q₁ * A * Matrix.diagonal q₂ * Aᵀ).charpoly = 0) : z.im = 0 := by
  set Mq : Matrix (Fin k₁) (Fin k₁) ℚ := Matrix.diagonal q₁ * A * Matrix.diagonal q₂ * Aᵀ
  have hz' : Polynomial.aeval z (Mq.map (algebraMap ℚ ℝ)).charpoly = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.aeval_map_algebraMap]
  have hmap : Mq.map (algebraMap ℚ ℝ) = Matrix.diagonal (fun i ↦ (q₁ i : ℝ)) *
      A.map (algebraMap ℚ ℝ) * Matrix.diagonal (fun j ↦ (q₂ j : ℝ)) * (A.map (algebraMap ℚ ℝ))ᵀ :=
    by simp only [Mq, Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.transpose_map]; rfl
  exact isReal_root_charpoly_diag_mul_transpose
    (fun i ↦ Rat.cast_nonneg.mpr (hq₁ i)) _ (A.map (algebraMap ℚ ℝ)) (hmap ▸ hz')

/-- The simple intermediate field `IntermediateField.adjoin ℚ {α}` of an algebraic real number
`α : ℝ` is a `NumberField`. -/
theorem numberField_adjoin_of_aeval_eq_zero {α : ℝ} {f : Polynomial ℚ} (hf : f ≠ 0)
    (hα : Polynomial.aeval α f = 0) : NumberField (IntermediateField.adjoin ℚ ({α} : Set ℝ)) := by
  have _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set ℝ)) :=
    IntermediateField.adjoin.finiteDimensional (IsAlgebraic.isIntegral ⟨f, hf, hα⟩)
  exact NumberField.mk

/-- **Totally real simple-extension criterion**: if `α : ℝ` is a root of a polynomial
`f : Polynomial ℚ` whose complex roots are all real, then `IntermediateField.adjoin ℚ {α}` is
totally real. -/
theorem isTotallyReal_adjoin_of_root_real_poly {α : ℝ} {f : Polynomial ℚ}
    (hα : Polynomial.aeval α f = 0) (hreal : ∀ z : ℂ, Polynomial.aeval z f = 0 → z.im = 0) :
    NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({α} : Set ℝ)) := by
  let K := IntermediateField.adjoin ℚ ({α} : Set ℝ)
  have hmem : α ∈ K := IntermediateField.mem_adjoin_simple_self ℚ α
  have hαK : Polynomial.aeval (⟨α, hmem⟩ : K) f = 0 :=
    Subtype.ext ((Polynomial.aeval_algHom_apply K.val (⟨α, hmem⟩ : K) f).symm.trans hα)
  refine ⟨fun w ↦ ?_⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  set φ : K →+* ℂ := w.embedding
  have hφ_α : starRingEnd ℂ (φ ⟨α, hmem⟩) = φ ⟨α, hmem⟩ := Complex.conj_eq_iff_im.mpr
    (hreal _ (by simpa [hαK] using Polynomial.aeval_algHom_apply φ.toRatAlgHom (⟨α, hmem⟩ : K) f))
  let E : IntermediateField ℚ ℝ :=
    (((starRingEnd ℂ).comp φ).eqLocusField φ |>.map K.val.toRingHom).toIntermediateField
      (fun q ↦ ⟨q, by change starRingEnd ℂ (φ (q : K)) = φ (q : K); simp, rfl⟩)
  exact RingHom.ext fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := (IntermediateField.adjoin_simple_le_iff (K := E)).mpr
      ⟨⟨α, hmem⟩, hφ_α, rfl⟩ x.2
    exact (show y = x from Subtype.ext hyx) ▸ hy

private lemma subfieldClosure_eq_adjoin_toSubfield (α : ℝ) :
    Subfield.closure ({α} : Set ℝ) = (IntermediateField.adjoin ℚ ({α} : Set ℝ)).toSubfield := by
  refine le_antisymm (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr
    (IntermediateField.mem_adjoin_simple_self ℚ α))) fun x hx ↦
    (IntermediateField.adjoin_simple_le_iff
      (K := (Subfield.closure ({α} : Set ℝ)).toIntermediateField fun q ↦
        SubfieldClass.ratCast_mem _ q)).mpr
      (Subfield.subset_closure (Set.mem_singleton α)) hx

private def subfieldClosureEquivAdjoin (α : ℝ) :
    Subfield.closure ({α} : Set ℝ) ≃+* IntermediateField.adjoin ℚ ({α} : Set ℝ) where
  toFun x := ⟨x.1, (SetLike.ext_iff.mp (subfieldClosure_eq_adjoin_toSubfield α) x.1).mp x.2⟩
  invFun x := ⟨x.1, (SetLike.ext_iff.mp (subfieldClosure_eq_adjoin_toSubfield α) x.1).mpr x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- `Subfield.closure {α}` is a `NumberField` whenever `α : ℝ` is algebraic over `ℚ`. -/
theorem numberField_closure_of_aeval_eq_zero {α : ℝ} {f : Polynomial ℚ} (hf : f ≠ 0)
    (hα : Polynomial.aeval α f = 0) : NumberField (Subfield.closure ({α} : Set ℝ)) :=
  have := numberField_adjoin_of_aeval_eq_zero hf hα
  NumberField.of_ringEquiv _ _ (subfieldClosureEquivAdjoin α).symm

/-- `Subfield.closure {α}` is totally real whenever `α : ℝ` is a root of a rational polynomial
whose complex roots are all real. -/
theorem isTotallyReal_closure_of_root_real_poly {α : ℝ} {f : Polynomial ℚ}
    (hα : Polynomial.aeval α f = 0) (hreal : ∀ z : ℂ, Polynomial.aeval z f = 0 → z.im = 0) :
    NumberField.IsTotallyReal (Subfield.closure ({α} : Set ℝ)) :=
  have := isTotallyReal_adjoin_of_root_real_poly hα hreal
  NumberField.IsTotallyReal.ofRingEquiv (subfieldClosureEquivAdjoin α).symm

/-- Any subfield `K₁ ≤ K₂` of a number field `K₂ : Subfield ℝ` is a `NumberField`. -/
theorem numberField_of_le_subfield {K₁ K₂ : Subfield ℝ} (hle : K₁ ≤ K₂) [NumberField K₂] :
    NumberField K₁ :=
  NumberField.of_ringEquiv _ _ (Subfield.inclusion hle).rangeRestrictFieldEquiv.symm

/-- Any subfield `K₁ ≤ K₂` of a totally real number field `K₂ : Subfield ℝ` is totally real. -/
theorem isTotallyReal_of_le_subfield {K₁ K₂ : Subfield ℝ} (hle : K₁ ≤ K₂)
    [NumberField K₂] [NumberField.IsTotallyReal K₂] : NumberField.IsTotallyReal K₁ := by
  let incl : K₁ →+* K₂ := Subfield.inclusion hle
  let _ : Algebra.IsAlgebraic incl.fieldRange K₂ := Algebra.IsAlgebraic.of_finite _ K₂
  exact NumberField.IsTotallyReal.ofRingEquiv incl.rangeRestrictFieldEquiv.symm

/-- **Hubert–Lanneau / Thurston–Veech Total Reality Theorem**: if the trace field of
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$ is contained in $\mathbb{Q}(\alpha)$, where $\alpha \in
\mathbb{R}$ is a root of the characteristic polynomial of $\mathrm{diag}(q_1) A \mathrm{diag}(q_2)
A^{\mathsf{T}}$ ($q_1 \ge 0$), then `traceField Γ` is a totally real number field. -/
theorem isTotallyReal_traceField_of_thurstonVeech {Γ : Subgroup SL(2, ℝ)} {k₁ k₂ : ℕ}
    {q₁ : Fin k₁ → ℚ} (hq₁ : ∀ i, 0 ≤ q₁ i) (q₂ : Fin k₂ → ℚ)
    (A : Matrix (Fin k₁) (Fin k₂) ℚ) {α : ℝ}
    (hα : Polynomial.aeval α (Matrix.diagonal q₁ * A * Matrix.diagonal q₂ * Aᵀ).charpoly = 0)
    (hle : traceField Γ ≤ Subfield.closure ({α} : Set ℝ)) :
    NumberField (traceField Γ) ∧ NumberField.IsTotallyReal (traceField Γ) := by
  have := numberField_closure_of_aeval_eq_zero (Matrix.charpoly_monic _).ne_zero hα
  have := isTotallyReal_closure_of_root_real_poly hα
    (fun _ hz ↦ isReal_root_charpoly_diag_mul_transpose_rat hq₁ q₂ A hz)
  exact ⟨numberField_of_le_subfield hle, isTotallyReal_of_le_subfield hle⟩

private lemma aeval_charpoly_eq_zero_of_mulVec_eq_smul {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {α : ℝ} {v : Fin k → ℝ} (hv : v ≠ 0) (heig : M.mulVec v = α • v) :
    Polynomial.aeval α M.charpoly = 0 := by
  rw [Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.scalar_apply, heig]; ext i; simp⟩

/-- Eigenvector formulation of `Dynamics.isTotallyReal_traceField_of_thurstonVeech`. -/
theorem isTotallyReal_traceField_of_thurstonVeech_eigenvalue {Γ : Subgroup SL(2, ℝ)} {k₁ k₂ : ℕ}
    {q₁ : Fin k₁ → ℚ} (hq₁ : ∀ i, 0 ≤ q₁ i) (q₂ : Fin k₂ → ℚ)
    (A : Matrix (Fin k₁) (Fin k₂) ℚ) {α : ℝ} {v : Fin k₁ → ℝ} (hv : v ≠ 0)
    (heig : ((Matrix.diagonal q₁ * A * Matrix.diagonal q₂ * Aᵀ).map (algebraMap ℚ ℝ)).mulVec v =
      α • v)
    (hle : traceField Γ ≤ Subfield.closure ({α} : Set ℝ)) :
    NumberField (traceField Γ) ∧ NumberField.IsTotallyReal (traceField Γ) :=
  isTotallyReal_traceField_of_thurstonVeech hq₁ q₂ A (by
    have h1 := aeval_charpoly_eq_zero_of_mulVec_eq_smul hv heig
    rwa [Matrix.charpoly_map, Polynomial.aeval_map_algebraMap] at h1) hle

/-! ### 4. Unit-area diagonal normalization and common-denominator lattice containment -/

/-- If all absolute periods $A_j, B_j$ lie in $K + i K$ for a subfield $K \le \mathbb{R}$, then the
symplectic Riemann bilinear area lies in $K$. -/
theorem riemannBilinearArea_mem_subfield {ι : Type*} [Fintype ι] (K : Subfield ℝ) (A B : ι → ℂ)
    (hA : ∀ j, (A j).re ∈ K ∧ (A j).im ∈ K) (hB : ∀ j, (B j).re ∈ K ∧ (B j).im ∈ K) :
    riemannBilinearArea A B ∈ K := by
  rw [riemannBilinearArea_eq_re_im]
  exact K.sum_mem fun j _ ↦ K.sub_mem (K.mul_mem (hA j).1 (hB j).2) (K.mul_mem (hA j).2 (hB j).1)

/-- The diagonal matrix $\mathrm{diag}(\mathrm{area}^{-1}, 1) \in M_2(\mathbb{R})$ normalizing a
flat surface of area $\mathrm{area} > 0$ to unit area. -/
noncomputable def unitAreaDiagMatrix (area : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![area⁻¹, 1]

lemma unitAreaDiagMatrix_def (area : ℝ) : unitAreaDiagMatrix area = Matrix.diagonal ![area⁻¹, 1] :=
  rfl

@[simp, grind =] lemma unitAreaDiagMatrix_zero_zero (area : ℝ) :
    unitAreaDiagMatrix area 0 0 = area⁻¹ := by simp [unitAreaDiagMatrix]

@[simp, grind =] lemma unitAreaDiagMatrix_zero_one (area : ℝ) : unitAreaDiagMatrix area 0 1 = 0 :=
  by simp [unitAreaDiagMatrix]

@[simp, grind =] lemma unitAreaDiagMatrix_one_zero (area : ℝ) : unitAreaDiagMatrix area 1 0 = 0 :=
  by simp [unitAreaDiagMatrix]

@[simp, grind =] lemma unitAreaDiagMatrix_one_one (area : ℝ) : unitAreaDiagMatrix area 1 1 = 1 :=
  by simp [unitAreaDiagMatrix]

@[simp, grind =] lemma det_unitAreaDiagMatrix (area : ℝ) : (unitAreaDiagMatrix area).det = area⁻¹ :=
  by rw [Matrix.det_fin_two]; simp

/-- Positivity of the determinant of `Dynamics.unitAreaDiagMatrix` when `0 < area`. -/
theorem det_unitAreaDiagMatrix_pos {area : ℝ} (harea : 0 < area) :
    0 < (unitAreaDiagMatrix area).det := by rw [det_unitAreaDiagMatrix]; exact inv_pos.mpr harea

/-- Determinant normalization `(unitAreaDiagMatrix area).det * area = 1` for `area ≠ 0`. -/
theorem det_unitAreaDiagMatrix_mul {area : ℝ} (harea : area ≠ 0) :
    (unitAreaDiagMatrix area).det * area = 1 := by
  rw [det_unitAreaDiagMatrix]; exact inv_mul_cancel₀ harea

/-- Real part of `matTwoRealAct (unitAreaDiagMatrix area) z`. -/
@[grind =] lemma matTwoRealAct_unitAreaDiagMatrix_re (area : ℝ) (z : ℂ) :
    (matTwoRealAct (unitAreaDiagMatrix area) z).re = area⁻¹ * z.re := by simp [matTwoRealAct_re]

/-- Imaginary part of `matTwoRealAct (unitAreaDiagMatrix area) z`. -/
@[grind =] lemma matTwoRealAct_unitAreaDiagMatrix_im (area : ℝ) (z : ℂ) :
    (matTwoRealAct (unitAreaDiagMatrix area) z).im = z.im := by simp [matTwoRealAct_im]

/-- If `area ∈ K` and `z ∈ K + i K`, then `matTwoRealAct (unitAreaDiagMatrix area) z ∈ K + i K`. -/
theorem matTwoRealAct_unitAreaDiagMatrix_mem_subfield {K : Subfield ℝ} {area : ℝ}
    (harea : area ∈ K) {z : ℂ} (hz : z.re ∈ K ∧ z.im ∈ K) :
    (matTwoRealAct (unitAreaDiagMatrix area) z).re ∈ K ∧
      (matTwoRealAct (unitAreaDiagMatrix area) z).im ∈ K := by
  rw [matTwoRealAct_unitAreaDiagMatrix_re, matTwoRealAct_unitAreaDiagMatrix_im]
  exact ⟨K.mul_mem (K.inv_mem harea) hz.1, hz.2⟩

/-- Applying `unitAreaDiagMatrix (riemannBilinearArea A B)` rescales a nonzero Riemann bilinear
area to `1`. -/
theorem riemannBilinearArea_unitAreaDiagMatrix {ι : Type*} [Fintype ι] {A B : ι → ℂ}
    (harea : riemannBilinearArea A B ≠ 0) :
    riemannBilinearArea
        (fun j ↦ matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) (A j))
        (fun j ↦ matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) (B j)) = 1 := by
  have h := riemannBilinearArea_smul_matrix (unitAreaDiagMatrix (riemannBilinearArea A B)) A B
  change riemannBilinearArea
      (fun j ↦ matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) (A j))
      (fun j ↦ matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) (B j)) =
      (unitAreaDiagMatrix (riemannBilinearArea A B)).det * riemannBilinearArea A B at h
  rw [h, det_unitAreaDiagMatrix_mul harea]

/-- Every element of a number field `K` becomes an algebraic integer after multiplication by a
positive integer `N > 0`. -/
theorem exists_pos_int_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ N : ℤ, 0 < N ∧ ∃ a : 𝓞 K, (N : K) * x = (a : K) := by
  obtain ⟨⟨b, n, hn, rfl⟩, a, ha⟩ := IsLocalization.exists_integer_multiple
    (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) x
  have hmul : (n : K) * x = (a : K) :=
    (show ((algebraMap ℤ (𝓞 K) n) : 𝓞 K) • x = (n : K) * x by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]; simp).symm.trans ha.symm
  rcases lt_or_gt_of_ne (mem_nonZeroDivisors_iff_ne_zero.mp hn) with hneg | hpos
  · exact ⟨-n, neg_pos.mpr hneg, -a, by push_cast; rw [neg_mul, hmul]⟩
  · exact ⟨n, hpos, a, hmul⟩

/-- A finite set of elements in a number field `K` admits a single positive integer common
denominator clearing every element into `𝓞 K`. -/
theorem exists_pos_int_mul_mem_ringOfIntegers_finset {K : Type*} [Field K] [NumberField K]
    (s : Finset K) : ∃ N : ℤ, 0 < N ∧ ∀ x ∈ s, ∃ a : 𝓞 K, (N : K) * x = (a : K) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | insert y t _ ih =>
    obtain ⟨N₁, hN₁, a₁, ha₁⟩ := exists_pos_int_mul_mem_ringOfIntegers y
    obtain ⟨N₂, hN₂, ht⟩ := ih
    refine ⟨N₁ * N₂, mul_pos hN₁ hN₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact ⟨(N₂ : 𝓞 K) * a₁, by push_cast; rw [mul_comm (N₁ : K), mul_assoc, ha₁]; simp⟩
    · obtain ⟨a₂, ha₂⟩ := ht x hxt
      exact ⟨(N₁ : 𝓞 K) * a₂, by push_cast; rw [mul_assoc, ha₂]; simp⟩

/-- **Common-denominator theorem for finitely generated subgroups of $K + i K$**: for any number
field $K \le \mathbb{R}$ and finitely generated $\Lambda \le \mathbb{C}$ contained in $K + i K$,
there exists $N > 0$ such that every $z \in \Lambda$ has $N \cdot \mathrm{Re}(z), N \cdot
\mathrm{Im}(z) \in \mathcal{O}_K$. -/
theorem exists_pos_int_denom_of_fg_subfield_periods {K : Subfield ℝ} [NumberField K]
    {Λ : AddSubgroup ℂ} (hfg : Λ.FG) (hΛ : ∀ z ∈ Λ, z.re ∈ K ∧ z.im ∈ K) :
    ∃ N : ℤ, 0 < N ∧ ∀ z ∈ Λ, ∃ a b : 𝓞 K,
      (N : ℝ) * z.re = ((a : K) : ℝ) ∧ (N : ℝ) * z.im = ((b : K) : ℝ) := by
  classical
  obtain ⟨Sset, hSset, hSfin⟩ := (AddSubgroup.fg_iff Λ).mp hfg
  let S : Finset ℂ := hSfin.toFinset
  have hS_sub : ∀ z ∈ S, z ∈ Λ := fun z hz ↦
    hSset ▸ AddSubgroup.subset_closure (hSfin.mem_toFinset.mp hz)
  let gens : Finset K :=
    S.attach.image (fun z ↦ (⟨z.1.re, (hΛ z.1 (hS_sub z.1 z.2)).1⟩ : K)) ∪
    S.attach.image (fun z ↦ (⟨z.1.im, (hΛ z.1 (hS_sub z.1 z.2)).2⟩ : K))
  obtain ⟨N, hN_pos, hN_clear⟩ := exists_pos_int_mul_mem_ringOfIntegers_finset gens
  let H : AddSubgroup ℂ :=
    { carrier := {z : ℂ | ∃ a b : 𝓞 K,
        (N : ℝ) * z.re = ((a : K) : ℝ) ∧ (N : ℝ) * z.im = ((b : K) : ℝ)}
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      add_mem' := fun ⟨ax, bx, hxr, hxi⟩ ⟨ay, by_, hyr, hyi⟩ ↦ ⟨ax + ay, bx + by_,
        by simp only [Complex.add_re, mul_add, hxr, hyr]; push_cast; rfl,
        by simp only [Complex.add_im, mul_add, hxi, hyi]; push_cast; rfl⟩
      neg_mem' := fun ⟨ax, bx, hxr, hxi⟩ ↦ ⟨-ax, -bx,
        by simp only [Complex.neg_re, mul_neg, hxr]; push_cast; rfl,
        by simp only [Complex.neg_im, mul_neg, hxi]; push_cast; rfl⟩ }
  refine ⟨N, hN_pos, fun z hz ↦ (hSset ▸ (AddSubgroup.closure_le H).mpr (fun z hz ↦ ?_)) hz⟩
  have hzS : z ∈ S := hSfin.mem_toFinset.mpr hz
  obtain ⟨a, ha⟩ := hN_clear _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨⟨z, hzS⟩, Finset.mem_attach _ _, rfl⟩))
  obtain ⟨b, hb⟩ := hN_clear _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨z, hzS⟩, Finset.mem_attach _ _, rfl⟩))
  exact ⟨a, b, by simpa using congr_arg Subtype.val ha, by simpa using congr_arg Subtype.val hb⟩

/-- Tuple specialization of `Dynamics.exists_pos_int_denom_of_fg_subfield_periods`. -/
theorem exists_pos_int_denom_of_fin_subfield_periods {K : Subfield ℝ} [NumberField K] {d : ℕ}
    (v : Fin d → ℂ) (hv : ∀ j, (v j).re ∈ K ∧ (v j).im ∈ K) :
    ∃ N : ℤ, 0 < N ∧ ∀ c : Fin d → ℤ, ∃ a b : 𝓞 K,
      (N : ℝ) * (∑ j : Fin d, (c j : ℂ) * v j).re = ((a : K) : ℝ) ∧
      (N : ℝ) * (∑ j : Fin d, (c j : ℂ) * v j).im = ((b : K) : ℝ) := by
  let Λ : AddSubgroup ℂ := AddSubgroup.closure (Set.range v)
  let SubK : AddSubgroup ℂ :=
    { carrier := {z : ℂ | z.re ∈ K ∧ z.im ∈ K}, zero_mem' := ⟨K.zero_mem, K.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨K.add_mem hx.1 hy.1, K.add_mem hx.2 hy.2⟩
      neg_mem' := fun hx ↦ ⟨K.neg_mem hx.1, K.neg_mem hx.2⟩ }
  obtain ⟨N, hN, hclear⟩ := exists_pos_int_denom_of_fg_subfield_periods
    ((AddSubgroup.fg_iff Λ).mpr ⟨Set.range v, rfl, Set.finite_range v⟩)
    (fun _ hz ↦ ((AddSubgroup.closure_le SubK).mpr (by rintro _ ⟨j, rfl⟩; exact hv j)) hz)
  refine ⟨N, hN, fun c ↦ hclear _ (Λ.sum_mem fun j _ ↦ ?_)⟩
  rw [show (c j : ℂ) * v j = c j • v j by simp [zsmul_eq_mul]]
  exact Λ.zsmul_mem (AddSubgroup.subset_closure ⟨j, rfl⟩) (c j)

/-- **Unit-area scaled Gaussian lattice containment**: for a number field $K \le \mathbb{R}$,
finitely generated $\Lambda \le K + i K$, and positive $\mathrm{area} \in K$,
$M = \mathrm{diag}(\mathrm{area}^{-1}, 1)$ has $\det(M) > 0$, $\det(M) \cdot \mathrm{area} = 1$,
and maps $\Lambda$ into $N^{-1}(\mathcal{O}_K + i \mathcal{O}_K)$ for some integer $N > 0$. -/
theorem exists_unitArea_scaledGaussianLattice_of_subfield_periods {K : Subfield ℝ} [NumberField K]
    {Λ : AddSubgroup ℂ} (hfg : Λ.FG) (hΛ : ∀ z ∈ Λ, z.re ∈ K ∧ z.im ∈ K)
    {area : ℝ} (harea_pos : 0 < area) (harea_mem : area ∈ K) :
    0 < (unitAreaDiagMatrix area).det ∧ (unitAreaDiagMatrix area).det * area = 1 ∧
    ∃ N : ℤ, 0 < N ∧ ∀ z ∈ Λ, ∃ a b : 𝓞 K,
      (matTwoRealAct (unitAreaDiagMatrix area) z).re = (N : ℝ)⁻¹ * ((a : K) : ℝ) ∧
      (matTwoRealAct (unitAreaDiagMatrix area) z).im = (N : ℝ)⁻¹ * ((b : K) : ℝ) := by
  let f : ℂ →+ ℂ := (matTwoRealAct (unitAreaDiagMatrix area)).toAddMonoidHom
  let Λ' : AddSubgroup ℂ := Λ.map f
  have hfg' : Λ'.FG := by
    obtain ⟨S, rfl, hSfin⟩ := (AddSubgroup.fg_iff Λ).mp hfg
    exact (AddSubgroup.fg_iff Λ').mpr ⟨f '' S, (f.map_closure S).symm, hSfin.image f⟩
  obtain ⟨N, hN_pos, hN_clear⟩ := exists_pos_int_denom_of_fg_subfield_periods hfg' (by
    rintro _ ⟨z, hz, rfl⟩; exact matTwoRealAct_unitAreaDiagMatrix_mem_subfield harea_mem (hΛ z hz))
  have hN_ne : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hN_pos)
  refine ⟨det_unitAreaDiagMatrix_pos harea_pos, det_unitAreaDiagMatrix_mul harea_pos.ne',
    N, hN_pos, fun z hz ↦ ?_⟩
  obtain ⟨a, b, ha, hb⟩ := hN_clear (matTwoRealAct (unitAreaDiagMatrix area) z) ⟨z, hz, rfl⟩
  exact ⟨a, b, by rw [← ha, inv_mul_cancel_left₀ hN_ne], by rw [← hb, inv_mul_cancel_left₀ hN_ne]⟩

/-- Combined symplectic-area specialization of
`Dynamics.exists_unitArea_scaledGaussianLattice_of_subfield_periods`. -/
theorem exists_unitArea_riemann_scaledGaussianLattice {K : Subfield ℝ} [NumberField K]
    {g : ℕ} {A B : Fin g → ℂ} {Λ : AddSubgroup ℂ} (hfg : Λ.FG)
    (hΛ : ∀ z ∈ Λ, z.re ∈ K ∧ z.im ∈ K) (hA : ∀ j, A j ∈ Λ) (hB : ∀ j, B j ∈ Λ)
    (harea_pos : 0 < riemannBilinearArea A B) :
    riemannBilinearArea
        (fun j ↦ matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) (A j))
        (fun j ↦ matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) (B j)) = 1 ∧
    ∃ N : ℤ, 0 < N ∧ ∀ z ∈ Λ, ∃ a b : 𝓞 K,
      (matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) z).re =
        (N : ℝ)⁻¹ * ((a : K) : ℝ) ∧
      (matTwoRealAct (unitAreaDiagMatrix (riemannBilinearArea A B)) z).im =
        (N : ℝ)⁻¹ * ((b : K) : ℝ) := by
  obtain ⟨_, _, N, hN_pos, hN⟩ := exists_unitArea_scaledGaussianLattice_of_subfield_periods hfg hΛ
    harea_pos (riemannBilinearArea_mem_subfield K A B (fun j ↦ hΛ _ (hA j)) (fun j ↦ hΛ _ (hB j)))
  exact ⟨riemannBilinearArea_unitAreaDiagMatrix harea_pos.ne', N, hN_pos, hN⟩

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

/-- The standard upper-triangular unit shear $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$. -/
def sl2ShearUpper : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; simp⟩

/-- Entry evaluation of `Dynamics.sl2ShearUpper`. -/
@[simp, grind =] lemma sl2ShearUpper_val_apply (i j : Fin 2) :
    sl2ShearUpper.1 i j =
      match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- The standard lower-triangular unit shear $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$. -/
def sl2ShearLower : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; simp⟩

/-- Entry evaluation of `Dynamics.sl2ShearLower`. -/
@[simp, grind =] lemma sl2ShearLower_val_apply (i j : Fin 2) :
    sl2ShearLower.1 i j =
      match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1 := rfl

/-- The identity matrix in `SL(2, ℝ)` is not parabolic. -/
theorem not_isParabolicSL2_one : ¬ IsParabolicSL2 (1 : SL(2, ℝ)) := fun h ↦ h.1 rfl

/-- `-1` in `SL(2, ℝ)` is not parabolic. -/
theorem not_isParabolicSL2_neg_one : ¬ IsParabolicSL2 (-1 : SL(2, ℝ)) := fun h ↦ h.2.1 rfl

/-- The identity matrix in `SL(2, ℝ)` is not hyperbolic. -/
theorem not_isHyperbolicSL2_one : ¬ IsHyperbolicSL2 (1 : SL(2, ℝ)) := by
  rw [isHyperbolicSL2_iff]; simp

/-- `sl2ShearUpper` is parabolic. -/
theorem isParabolicSL2_sl2ShearUpper : IsParabolicSL2 sl2ShearUpper :=
  ⟨fun h ↦ by simpa [sl2ShearUpper] using congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1,
   fun h ↦ by have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
              norm_num [sl2ShearUpper] at this,
   by simp [sl2ShearUpper, Matrix.trace_fin_two]; norm_num⟩

/-- `sl2ShearLower` is parabolic. -/
theorem isParabolicSL2_sl2ShearLower : IsParabolicSL2 sl2ShearLower :=
  ⟨fun h ↦ by simpa [sl2ShearLower] using congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0,
   fun h ↦ by have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
              norm_num [sl2ShearLower] at this,
   by simp [sl2ShearLower, Matrix.trace_fin_two]; norm_num⟩

/-- Positive witness: `sl2ShearUpper` and `sl2ShearLower` are transverse parabolic elements of
`SL(2, ℝ)`. -/
theorem areTransverseParabolicsSL2_sl2ShearUpper_sl2ShearLower :
    AreTransverseParabolicsSL2 sl2ShearUpper sl2ShearLower := by
  refine ⟨isParabolicSL2_sl2ShearUpper, isParabolicSL2_sl2ShearLower, fun ⟨v, hv0, hμ, hν⟩ ↦ ?_⟩
  obtain ⟨u, _, _, hu⟩ := isParabolicSL2_sl2ShearUpper.exists_unique_eigenline
  obtain ⟨t₁, ht₁, rfl⟩ := hu v hv0 hμ
  obtain ⟨t₂, _, ht₂⟩ := hu ![1, 0] (fun h ↦ by simpa using congr_fun h 0) ⟨1, by
    ext i; fin_cases i <;> simp [sl2ShearUpper, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨w, _, _, hw⟩ := isParabolicSL2_sl2ShearLower.exists_unique_eigenline
  obtain ⟨s₁, _, hs₁⟩ := hw (t₁ • u) hv0 hν
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := hw ![0, 1] (fun h ↦ by simpa using congr_fun h 1) ⟨1, by
    ext i; fin_cases i <;> simp [sl2ShearLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have h0 : s₂ * t₁ = 0 := by
    simpa using congr_fun (show (s₂ * t₁) • (![1, 0] : Fin 2 → ℝ) = (t₂ * s₁) • ![0, 1] by
      rw [mul_smul, mul_smul, ht₂, smul_comm t₁ t₂, hs₁, smul_comm s₂ t₂, hs₂_eq,
        smul_comm s₂ s₁]) 0
  exact ht₁ ((mul_eq_zero.mp h0).resolve_left hs₂)

/-- Positive witness: `sl2ShearUpper * sl2ShearLower` is hyperbolic (with trace `3 > 2`). -/
theorem isHyperbolicSL2_sl2ShearUpper_mul_sl2ShearLower :
    IsHyperbolicSL2 (sl2ShearUpper * sl2ShearLower) := by
  rw [isHyperbolicSL2_iff, show Matrix.trace ((sl2ShearUpper * sl2ShearLower : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = 3 by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two]
    simp [sl2ShearUpper, sl2ShearLower, Matrix.mul_apply, Fin.sum_univ_two]; norm_num]
  norm_num

private lemma mem_specialLinearIntSubgroup_two_of_eq (g : SL(2, ℝ)) (A : SL(2, ℤ))
    (h : ∀ i j, (A.1 i j : ℝ) = g.1 i j) : g ∈ specialLinearIntSubgroup 2 :=
  (mem_specialLinearIntSubgroup_iff _).mpr ⟨A, Subtype.ext (Matrix.ext fun i j ↦ by
    simpa [Matrix.SpecialLinearGroup.map_apply_coe] using h i j)⟩

/-- `sl2ShearUpper` belongs to `Dynamics.specialLinearIntSubgroup 2`. -/
theorem sl2ShearUpper_mem_specialLinearIntSubgroup : sl2ShearUpper ∈ specialLinearIntSubgroup 2 :=
  mem_specialLinearIntSubgroup_two_of_eq sl2ShearUpper
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1,
      by decide⟩ (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sl2ShearUpper])

/-- `sl2ShearLower` belongs to `Dynamics.specialLinearIntSubgroup 2`. -/
theorem sl2ShearLower_mem_specialLinearIntSubgroup : sl2ShearLower ∈ specialLinearIntSubgroup 2 :=
  mem_specialLinearIntSubgroup_two_of_eq sl2ShearLower
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1,
      by decide⟩ (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sl2ShearLower])

/-- The trace field of `Dynamics.specialLinearIntSubgroup 2` ($\mathrm{SL}(2, \mathbb{Z})$) is
`⊥` ($\mathbb{Q}$). -/
theorem traceField_specialLinearIntSubgroup_two_eq_bot :
    traceField (specialLinearIntSubgroup 2) = ⊥ := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) bot_le; rintro _ ⟨⟨g, hg⟩, rfl⟩; dsimp only
  obtain ⟨A, rfl⟩ := (mem_specialLinearIntSubgroup_iff g).mp hg
  rw [show Matrix.trace ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = ((Matrix.trace A.1 : ℤ) : ℝ) by simp [Matrix.trace_fin_two]]
  exact Subfield.intCast_mem _ _

/-- Positive quadratic totally-real witness via Hubert–Lanneau: $A = \begin{pmatrix} 1 & 1 \\
1 & 0 \end{pmatrix}$ yields eigenvalue $\alpha = (3 + \sqrt{5})/2$ of $A A^{\mathsf{T}}$, so
$\mathbb{Q}(\alpha) \le \mathbb{R}$ is a totally real number field. -/
theorem isTotallyReal_closure_golden_eigenvalue :
    NumberField (Subfield.closure ({(3 + Real.sqrt 5) / 2} : Set ℝ)) ∧
    NumberField.IsTotallyReal (Subfield.closure ({(3 + Real.sqrt 5) / 2} : Set ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  let q : Fin 2 → ℚ := ![1, 1]
  have hq : ∀ i : Fin 2, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  set α : ℝ := (3 + Real.sqrt 5) / 2; set v : Fin 2 → ℝ := ![(1 + Real.sqrt 5) / 2, 1]
  have heig : ((Matrix.diagonal q * A * Matrix.diagonal q * Aᵀ).map (algebraMap ℚ ℝ)).mulVec v =
      α • v := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i <;>
    · simp only [A, q, α, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; nlinarith [hsq5]
  have hα : Polynomial.aeval α (Matrix.diagonal q * A * Matrix.diagonal q * Aᵀ).charpoly = 0 := by
    have h1 := aeval_charpoly_eq_zero_of_mulVec_eq_smul
      (fun h0 ↦ by simpa [v] using congr_fun h0 1) heig
    rwa [Matrix.charpoly_map, Polynomial.aeval_map_algebraMap] at h1
  exact ⟨numberField_closure_of_aeval_eq_zero (Matrix.charpoly_monic _).ne_zero hα,
    isTotallyReal_closure_of_root_real_poly hα
      (fun _ hz ↦ isReal_root_charpoly_diag_mul_transpose_rat hq q A hz)⟩

/-- Negative witness: `sl2ShearUpper` and `sl2ShearUpper ^ 2` are both parabolic but NOT
transverse (they share the eigenvector `![1, 0]`). -/
theorem not_areTransverseParabolicsSL2_sl2ShearUpper_sq :
    IsParabolicSL2 (sl2ShearUpper ^ 2) ∧
    ¬ AreTransverseParabolicsSL2 sl2ShearUpper (sl2ShearUpper ^ 2) := by
  have hsq : (sl2ShearUpper ^ 2).1 = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1 := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2ShearUpper, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_, by rw [hsq]; simp [Matrix.trace_fin_two]; norm_num⟩,
    fun htrans ↦ htrans.2.2 ⟨![1, 0], fun h0 ↦ by simpa using congr_fun h0 0, ⟨1, by
      ext i; fin_cases i <;> simp [sl2ShearUpper, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      ⟨1, by rw [hsq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩⟩
  · have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1; rw [hsq] at this; norm_num at this
  · have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; rw [hsq] at this; norm_num at this

/-- Negative witness: the cyclic subgroup generated by `sl2ShearUpper` contains no hyperbolic
elements. -/
theorem not_isHyperbolicSL2_of_mem_zpowers_sl2ShearUpper :
    ∀ g ∈ Subgroup.zpowers sl2ShearUpper, ¬ IsHyperbolicSL2 g := by
  rintro _ ⟨n, rfl⟩
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0
  have hp : sl2ShearUpper.1 = 1 + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ShearUpper, N]
  have hN2 : N ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  rw [isHyperbolicSL2_iff, zpow_unipotent_eq hp hN2 n]; simp [N, Matrix.trace_fin_two]

end Dynamics
