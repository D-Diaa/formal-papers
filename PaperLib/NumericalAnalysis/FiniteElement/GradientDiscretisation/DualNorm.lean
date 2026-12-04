module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientDiscretisation.Basic

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Discrete Dual Norm, Discrete Poisson Operator, and Weighted Energy Norms

Dual-norm and energy-norm infrastructure for spatial gradient discretisations
`PaperLib.NumericalAnalysis.GradientDiscretisation` (Droniou–Eymard–Gallouët–Guichard–Herbin,
*The Gradient Discretisation Method*, Springer 2018, Chapter 4, Definition 4.15 & Eq. (4.29)):

1. **Discrete dual norm (`dualNorm`)**:
   $\|f\|_{*, \mathcal{D}} = \sup \bigl(\{0\} \cup \{ \langle f, \Pi_{\mathcal{D}} w \rangle_{L^2}
   \mid \|\nabla_{\mathcal{D}} w\|_{L^2(\Theta)^d} = 1 \}\bigr)$,
   satisfying the norm axioms, the Poincaré bound $\|f\|_{*, \mathcal{D}} \le
   C_{\mathcal{D}} \|f\|$, the duality pairing inequality
   $|\langle f, \Pi_{\mathcal{D}} w \rangle| \le
   \|f\|_{*, \mathcal{D}} \|\nabla_{\mathcal{D}} w\|$, and definiteness on
   $\mathrm{im}(\Pi_{\mathcal{D}})$.
2. **Discrete Poisson operator (`discretePoisson`)**: via Fréchet–Riesz representation on
   `GradSpace D`, for each $f \in L^2(\Theta)$ there exists a unique $G \in D.X$ solving
   $\langle \nabla_{\mathcal{D}} G, \nabla_{\mathcal{D}} \psi \rangle =
   \langle f, \Pi_{\mathcal{D}} \psi \rangle$ for all $\psi \in D.X$, satisfying linearity,
   $\|\nabla_{\mathcal{D}} G\|_{L^2(\Theta)^d} = \|f\|_{*, \mathcal{D}}$, and
   $\langle f, \Pi_{\mathcal{D}} G \rangle = \|f\|_{*, \mathcal{D}}^2$.
3. **Weighted energy norm (`weightedEnergyNorm`)**:
   $\|v\|_{\alpha, \beta} = \sqrt{\alpha \|\Pi_{\mathcal{D}} v\|^2 +
   \beta \|\nabla_{\mathcal{D}} v\|^2}$
   with triangle inequality, definiteness for $\alpha \ge 0, \beta > 0$, and component bounds.

## Main definitions

- `PaperLib.NumericalAnalysis.GradientDiscretisation.dualNorm`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.discretePoisson`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.weightedEnergyNorm`

## Main results

- `PaperLib.NumericalAnalysis.GradientDiscretisation.dualNorm_nonneg`, `dualNorm_smul`,
  `dualNorm_add_le`, `dualNorm_le_poincareConst_mul_norm`,
  `abs_inner_reconstruct_le_dualNorm_mul_norm_grad`, `dualNorm_eq_sSup_inner`,
  `dualNorm_reconstruct_eq_zero_iff`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.existsUnique_discretePoisson`,
  `discretePoisson_spec`, `discretePoisson_unique`, `norm_grad_discretePoisson`,
  `inner_reconstruct_discretePoisson`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.weightedEnergyNorm_sq`,
  `weightedEnergyNorm_eq_zero_iff`, `weightedEnergyNorm_add_le`,
  `norm_grad_le_of_weightedEnergyNorm`, `norm_reconstruct_le_of_weightedEnergyNorm`

## References

- Jérôme Droniou, Robert Eymard, Thierry Gallouët, Cindy Guichard, and Raphaèle Herbin,
  *The Gradient Discretisation Method*, Springer, 2018. DOI `10.1007/978-3-319-79042-8`.
- Robert Eymard, Thierry Gallouët, and Raphaèle Herbin, *Discretization of heterogeneous and
  anisotropic diffusion problems on general nonconforming meshes SUSHI*, IMA J. Numer. Anal. 30
  (2010), 1009–1043. DOI `10.1093/imanum/drn084`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.NumericalAnalysis.GradientDiscretisation

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (D : GradientDiscretisation d Θ)

/-! ### 1. Discrete Dual Norm -/

section DualNorm

/-- Discrete dual norm
$\|f\|_{*, \mathcal{D}} = \sup \bigl(\{0\} \cup \{ \langle f, \Pi_{\mathcal{D}} w \rangle_{L^2}
\mid \|\nabla_{\mathcal{D}} w\|_{L^2(\Theta)^d} = 1 \}\bigr)$. -/
def dualNorm (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ w : D.X, ‖D.grad w‖ = 1 ∧ r = ⟪f, D.reconstruct w⟫_ℝ })

/-- Definitional unfolding of `GradientDiscretisation.dualNorm`. -/
theorem dualNorm_def (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm f =
      sSup ({0} ∪ { r : ℝ | ∃ w : D.X, ‖D.grad w‖ = 1 ∧ r = ⟪f, D.reconstruct w⟫_ℝ }) := by
  rfl

private lemma bddAbove_dualNormSet
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    BddAbove ({0} ∪ { r : ℝ | ∃ w : D.X, ‖D.grad w‖ = 1 ∧ r = ⟪f, D.reconstruct w⟫_ℝ }) := by
  refine ⟨D.poincareConst * ‖f‖, ?_⟩
  rintro r (rfl | ⟨w, hw, rfl⟩)
  · exact mul_nonneg D.poincareConst_nonneg (norm_nonneg _)
  · calc
      ⟪f, D.reconstruct w⟫_ℝ ≤ |⟪f, D.reconstruct w⟫_ℝ| := le_abs_self _
      _ ≤ ‖f‖ * ‖D.reconstruct w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f‖ * (D.poincareConst * ‖D.grad w‖) :=
        mul_le_mul_of_nonneg_left (D.norm_reconstruct_le w) (norm_nonneg _)
      _ = D.poincareConst * ‖f‖ := by rw [hw, mul_one, mul_comm]

/-- Nonnegativity of `D.dualNorm`. -/
theorem dualNorm_nonneg (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    0 ≤ D.dualNorm f := by
  rw [dualNorm_def]
  exact le_csSup (D.bddAbove_dualNormSet f) (Or.inl rfl)

/-- `D.dualNorm 0 = 0`. -/
@[simp, grind =]
theorem dualNorm_zero : D.dualNorm 0 = 0 := by
  rw [dualNorm_def]
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ ?_)
    (le_csSup (D.bddAbove_dualNormSet 0) (Or.inl rfl))
  rintro r (rfl | ⟨w, _, rfl⟩)
  · exact le_rfl
  · simp

/-- Sign invariance `D.dualNorm (-f) = D.dualNorm f`. -/
@[simp, grind =]
theorem dualNorm_neg (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm (-f) = D.dualNorm f := by
  rw [dualNorm_def, dualNorm_def]
  congr 1
  ext r
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨-w, by simpa using hw, ?_⟩
      simp
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨-w, by simpa using hw, ?_⟩
      simp

private lemma dualNorm_pos_smul {c : ℝ} (hc : 0 < c)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm (c • f) = c * D.dualNorm f := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w, hw, rfl⟩)
    · exact mul_nonneg hc.le (D.dualNorm_nonneg f)
    · rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left
        (by rw [dualNorm_def]; exact le_csSup (D.bddAbove_dualNormSet f) (Or.inr ⟨w, hw, rfl⟩))
        hc.le
  · rw [← le_div_iff₀' hc, dualNorm_def]
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w, hw, rfl⟩)
    · exact div_nonneg (D.dualNorm_nonneg (c • f)) hc.le
    · rw [le_div_iff₀' hc, ← real_inner_smul_left, dualNorm_def]
      exact le_csSup (D.bddAbove_dualNormSet (c • f)) (Or.inr ⟨w, hw, rfl⟩)

/-- Positive homogeneity `D.dualNorm (c • f) = |c| * D.dualNorm f`. -/
@[simp, grind =]
theorem dualNorm_smul (c : ℝ) (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm (c • f) = |c| * D.dualNorm f := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [abs_of_neg hc, show c • f = -((-c) • f) by rw [neg_smul, neg_neg], dualNorm_neg,
      D.dualNorm_pos_smul (neg_pos.mpr hc)]
  · simp
  · rw [abs_of_pos hc, D.dualNorm_pos_smul hc]

/-- Triangle inequality for `D.dualNorm`. -/
theorem dualNorm_add_le (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm (f + g) ≤ D.dualNorm f + D.dualNorm g := by
  rw [dualNorm_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨w, hw, rfl⟩)
  · exact add_nonneg (D.dualNorm_nonneg f) (D.dualNorm_nonneg g)
  · rw [inner_add_left]
    refine add_le_add ?_ ?_
    · rw [dualNorm_def]; exact le_csSup (D.bddAbove_dualNormSet f) (Or.inr ⟨w, hw, rfl⟩)
    · rw [dualNorm_def]; exact le_csSup (D.bddAbove_dualNormSet g) (Or.inr ⟨w, hw, rfl⟩)

/-- Subadditivity of `D.dualNorm` for differences. -/
theorem dualNorm_sub_le (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm (f - g) ≤ D.dualNorm f + D.dualNorm g := by
  rw [sub_eq_add_neg]
  simpa only [dualNorm_neg] using D.dualNorm_add_le f (-g)

/-- Comparison between the discrete dual norm and the $L^2$ norm via `D.poincareConst`:
`D.dualNorm f ≤ D.poincareConst * ‖f‖`. -/
theorem dualNorm_le_poincareConst_mul_norm
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm f ≤ D.poincareConst * ‖f‖ := by
  rw [dualNorm_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨w, hw, rfl⟩)
  · exact mul_nonneg D.poincareConst_nonneg (norm_nonneg _)
  · calc
      ⟪f, D.reconstruct w⟫_ℝ ≤ |⟪f, D.reconstruct w⟫_ℝ| := le_abs_self _
      _ ≤ ‖f‖ * ‖D.reconstruct w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f‖ * (D.poincareConst * ‖D.grad w‖) :=
        mul_le_mul_of_nonneg_left (D.norm_reconstruct_le w) (norm_nonneg _)
      _ = D.poincareConst * ‖f‖ := by rw [hw, mul_one, mul_comm]

/-- Duality pairing inequality:
`|⟪f, D.reconstruct w⟫_ℝ| ≤ D.dualNorm f * ‖D.grad w‖`. -/
theorem abs_inner_reconstruct_le_dualNorm_mul_norm_grad
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) (w : D.X) :
    |⟪f, D.reconstruct w⟫_ℝ| ≤ D.dualNorm f * ‖D.grad w‖ := by
  by_cases hw : D.grad w = 0
  · have hw0 : w = 0 := D.grad_injective (hw.trans D.grad.map_zero.symm)
    simp [hw0]
  · have hpos : 0 < ‖D.grad w‖ := norm_pos_iff.mpr hw
    set u : D.X := (‖D.grad w‖)⁻¹ • w
    have hu : ‖D.grad u‖ = 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hnu : ‖D.grad (-u)‖ = 1 := by simpa using hu
    have h1 : ⟪f, D.reconstruct u⟫_ℝ ≤ D.dualNorm f := by
      rw [dualNorm_def]
      exact le_csSup (D.bddAbove_dualNormSet f) (Or.inr ⟨u, hu, rfl⟩)
    have h2 : -⟪f, D.reconstruct u⟫_ℝ ≤ D.dualNorm f := by
      rw [← inner_neg_right, ← D.reconstruct.map_neg, dualNorm_def]
      exact le_csSup (D.bddAbove_dualNormSet f) (Or.inr ⟨-u, hnu, rfl⟩)
    have habs : |⟪f, D.reconstruct u⟫_ℝ| ≤ D.dualNorm f := abs_le.mpr ⟨neg_le.mp h2, h1⟩
    have hscale : |⟪f, D.reconstruct u⟫_ℝ| = |⟪f, D.reconstruct w⟫_ℝ| / ‖D.grad w‖ := by
      rw [map_smul, real_inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        div_eq_inv_mul]
    rw [hscale, div_le_iff₀ hpos] at habs
    exact habs

/-- When `D.X` is nontrivial, the `{0}` guard in `D.dualNorm` is redundant:
`D.dualNorm f = sSup { r : ℝ | ∃ w : D.X, ‖D.grad w‖ = 1 ∧ r = ⟪f, D.reconstruct w⟫_ℝ }`. -/
theorem dualNorm_eq_sSup_inner [Nontrivial D.X]
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.dualNorm f =
      sSup { r : ℝ | ∃ w : D.X, ‖D.grad w‖ = 1 ∧ r = ⟪f, D.reconstruct w⟫_ℝ } := by
  let T : Set ℝ := { r : ℝ | ∃ w : D.X, ‖D.grad w‖ = 1 ∧ r = ⟪f, D.reconstruct w⟫_ℝ }
  have hT_bdd : BddAbove T := (D.bddAbove_dualNormSet f).mono Set.subset_union_right
  obtain ⟨v, hv⟩ := exists_ne (0 : D.X)
  have hgv : D.grad v ≠ 0 := fun h0 ↦ hv (D.grad_injective (h0.trans D.grad.map_zero.symm))
  have hpos : 0 < ‖D.grad v‖ := norm_pos_iff.mpr hgv
  set u : D.X := (‖D.grad v‖)⁻¹ • v
  have hu : ‖D.grad u‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hT_ne : T.Nonempty := ⟨⟪f, D.reconstruct u⟫_ℝ, u, hu, rfl⟩
  have h0_le : 0 ≤ sSup T := by
    rcases le_total 0 ⟪f, D.reconstruct u⟫_ℝ with hle | hge
    · exact hle.trans (le_csSup hT_bdd ⟨u, hu, rfl⟩)
    · have hneg_mem : -⟪f, D.reconstruct u⟫_ℝ ∈ T :=
        ⟨-u, by simpa using hu, by simp⟩
      exact (neg_nonneg.mpr hge).trans (le_csSup hT_bdd hneg_mem)
  rw [dualNorm_def]
  refine le_antisymm ?_ (csSup_le_csSup (D.bddAbove_dualNormSet f) hT_ne Set.subset_union_right)
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | hr)
  · exact h0_le
  · exact le_csSup hT_bdd hr

/-- Definiteness of `D.dualNorm` on `im(D.reconstruct)`:
`D.dualNorm (D.reconstruct v) = 0 ↔ D.reconstruct v = 0`. -/
@[simp, grind =]
theorem dualNorm_reconstruct_eq_zero_iff (v : D.X) :
    D.dualNorm (D.reconstruct v) = 0 ↔ D.reconstruct v = 0 := by
  constructor
  · intro h
    have hsq : ‖D.reconstruct v‖ ^ 2 ≤ 0 := by
      calc
        ‖D.reconstruct v‖ ^ 2 = ⟪D.reconstruct v, D.reconstruct v⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ ≤ |⟪D.reconstruct v, D.reconstruct v⟫_ℝ| := le_abs_self _
        _ ≤ D.dualNorm (D.reconstruct v) * ‖D.grad v‖ :=
          D.abs_inner_reconstruct_le_dualNorm_mul_norm_grad (D.reconstruct v) v
        _ = 0 := by rw [h, zero_mul]
    have hnorm0 : ‖D.reconstruct v‖ = 0 := by
      nlinarith [norm_nonneg (D.reconstruct v)]
    exact norm_eq_zero.mp hnorm0
  · intro h
    rw [h, dualNorm_zero]

/-- Strict positivity of `D.dualNorm (D.reconstruct v)` iff `D.reconstruct v ≠ 0`. -/
theorem dualNorm_reconstruct_pos_iff (v : D.X) :
    0 < D.dualNorm (D.reconstruct v) ↔ D.reconstruct v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [D.dualNorm_nonneg, true_and, ne_eq, D.dualNorm_reconstruct_eq_zero_iff]

end DualNorm

/-! ### 2. Discrete Poisson Operator -/

section DiscretePoisson

/-- Existence and uniqueness of the discrete Poisson solution `G : D.X` solving
`⟪D.grad G, D.grad ψ⟫_ℝ = ⟪f, D.reconstruct ψ⟫_ℝ` for all `ψ : D.X`. -/
theorem existsUnique_discretePoisson
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    ∃! G : D.X, ∀ ψ : D.X, ⟪D.grad G, D.grad ψ⟫_ℝ = ⟪f, D.reconstruct ψ⟫_ℝ := by
  let ℓ : StrongDual ℝ (GradSpace D) := (innerSL ℝ f).comp D.reconstructCLM
  let Gspace : GradSpace D := (InnerProductSpace.toDual ℝ (GradSpace D)).symm ℓ
  refine ⟨Gspace.toX, fun ψ ↦ ?_, ?_⟩
  · have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := GradSpace D)
      (y := ℓ) (x := D.toGradSpace ψ)
    simp only [inner_gradSpace_eq, toGradSpace_apply, ℓ,
      ContinuousLinearMap.comp_apply, reconstructCLM_apply, innerSL_apply_apply] at h
    exact h
  · intro G' hG'
    apply D.grad_injective
    rw [← sub_eq_zero, ← map_sub]
    have hzero : ‖D.grad (G' - Gspace.toX)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        ⟪D.grad (G' - Gspace.toX), D.grad (G' - Gspace.toX)⟫_ℝ
            = ⟪D.grad G' - D.grad Gspace.toX, D.grad (G' - Gspace.toX)⟫_ℝ := by rw [map_sub]
        _ = ⟪D.grad G', D.grad (G' - Gspace.toX)⟫_ℝ -
              ⟪D.grad Gspace.toX, D.grad (G' - Gspace.toX)⟫_ℝ := inner_sub_left _ _ _
        _ = ⟪f, D.reconstruct (G' - Gspace.toX)⟫_ℝ -
              ⟪Gspace, D.toGradSpace (G' - Gspace.toX)⟫_ℝ := by
            rw [hG', D.inner_gradSpace_eq, D.toGradSpace_apply, GradSpace.toX_ofX]
        _ = 0 := by
          have hG : ⟪Gspace, D.toGradSpace (G' - Gspace.toX)⟫_ℝ =
              ℓ (D.toGradSpace (G' - Gspace.toX)) := InnerProductSpace.toDual_symm_apply
          rw [hG]
          simp [ℓ]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- The discrete Poisson operator sending `f : L²(Θ)` to the unique `G : D.X` satisfying
`⟪D.grad G, D.grad ψ⟫_ℝ = ⟪f, D.reconstruct ψ⟫_ℝ` for all `ψ : D.X`. -/
def discretePoisson (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) : D.X :=
  ((InnerProductSpace.toDual ℝ (GradSpace D)).symm
    ((innerSL ℝ f).comp D.reconstructCLM)).toX

/-- Variational equation defining `D.discretePoisson f`:
`⟪D.grad (D.discretePoisson f), D.grad ψ⟫_ℝ = ⟪f, D.reconstruct ψ⟫_ℝ`. -/
@[simp, grind =]
theorem discretePoisson_spec (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ))
    (ψ : D.X) :
    ⟪D.grad (D.discretePoisson f), D.grad ψ⟫_ℝ = ⟪f, D.reconstruct ψ⟫_ℝ := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := GradSpace D)
    (y := (innerSL ℝ f).comp D.reconstructCLM) (x := D.toGradSpace ψ)
  simp only [inner_gradSpace_eq, toGradSpace_apply,
    ContinuousLinearMap.comp_apply, reconstructCLM_apply, innerSL_apply_apply] at h
  exact h

/-- Uniqueness characterization of `D.discretePoisson f`. -/
theorem discretePoisson_unique {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)}
    {G : D.X} (hG : ∀ ψ : D.X, ⟪D.grad G, D.grad ψ⟫_ℝ = ⟪f, D.reconstruct ψ⟫_ℝ) :
    G = D.discretePoisson f :=
  (D.existsUnique_discretePoisson f).unique hG (D.discretePoisson_spec f)

/-- `D.discretePoisson 0 = 0`. -/
@[simp, grind =]
theorem discretePoisson_zero : D.discretePoisson 0 = 0 :=
  (D.discretePoisson_unique fun ψ ↦ by simp).symm

/-- Additivity of `D.discretePoisson`. -/
theorem discretePoisson_add (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.discretePoisson (f + g) = D.discretePoisson f + D.discretePoisson g := by
  refine (D.discretePoisson_unique fun ψ ↦ ?_).symm
  rw [map_add, inner_add_left, discretePoisson_spec, discretePoisson_spec, inner_add_left]

/-- Real homogeneity of `D.discretePoisson`. -/
theorem discretePoisson_smul (c : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.discretePoisson (c • f) = c • D.discretePoisson f := by
  refine (D.discretePoisson_unique fun ψ ↦ ?_).symm
  rw [map_smul, real_inner_smul_left, discretePoisson_spec, real_inner_smul_left]

/-- Negation of `D.discretePoisson`. -/
@[simp, grind =]
theorem discretePoisson_neg (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.discretePoisson (-f) = -D.discretePoisson f := by
  simpa using D.discretePoisson_smul (-1) f

/-- Subtraction of `D.discretePoisson`. -/
theorem discretePoisson_sub (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    D.discretePoisson (f - g) = D.discretePoisson f - D.discretePoisson g := by
  rw [sub_eq_add_neg, D.discretePoisson_add, D.discretePoisson_neg, ← sub_eq_add_neg]

/-- Exact isometry between the discrete Poisson gradient norm and the discrete dual norm:
`‖D.grad (D.discretePoisson f)‖ = D.dualNorm f`. -/
theorem norm_grad_discretePoisson (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    ‖D.grad (D.discretePoisson f)‖ = D.dualNorm f := by
  set G := D.discretePoisson f
  refine le_antisymm ?_ ?_
  · by_cases hG : ‖D.grad G‖ = 0
    · rw [hG]
      exact D.dualNorm_nonneg f
    · have hpos : 0 < ‖D.grad G‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG)
      have hsq : ‖D.grad G‖ * ‖D.grad G‖ ≤ D.dualNorm f * ‖D.grad G‖ := by
        calc
          ‖D.grad G‖ * ‖D.grad G‖ = ‖D.grad G‖ ^ 2 := (sq _).symm
          _ = ⟪D.grad G, D.grad G⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪f, D.reconstruct G⟫_ℝ := D.discretePoisson_spec f G
          _ ≤ |⟪f, D.reconstruct G⟫_ℝ| := le_abs_self _
          _ ≤ D.dualNorm f * ‖D.grad G‖ :=
            D.abs_inner_reconstruct_le_dualNorm_mul_norm_grad f G
      exact le_of_mul_le_mul_right hsq hpos
  · rw [dualNorm_def]
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w, hw, rfl⟩)
    · exact norm_nonneg _
    · calc
        ⟪f, D.reconstruct w⟫_ℝ = ⟪D.grad G, D.grad w⟫_ℝ := (D.discretePoisson_spec f w).symm
        _ ≤ |⟪D.grad G, D.grad w⟫_ℝ| := le_abs_self _
        _ ≤ ‖D.grad G‖ * ‖D.grad w‖ := abs_real_inner_le_norm _ _
        _ = ‖D.grad G‖ := by rw [hw, mul_one]

/-- Exact duality pairing identity at the discrete Poisson solution:
`⟪f, D.reconstruct (D.discretePoisson f)⟫_ℝ = (D.dualNorm f) ^ 2`. -/
theorem inner_reconstruct_discretePoisson
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)) :
    ⟪f, D.reconstruct (D.discretePoisson f)⟫_ℝ = (D.dualNorm f) ^ 2 := by
  rw [← D.discretePoisson_spec f (D.discretePoisson f), real_inner_self_eq_norm_sq,
    D.norm_grad_discretePoisson f]

end DiscretePoisson

/-! ### 3. Weighted Energy Norm -/

section WeightedEnergyNorm

/-- Weighted $X$-energy norm
$\|v\|_{\alpha, \beta} = \sqrt{\alpha \|\Pi_{\mathcal{D}} v\|^2 +
\beta \|\nabla_{\mathcal{D}} v\|^2}$. -/
def weightedEnergyNorm (α β : ℝ) (v : D.X) : ℝ :=
  Real.sqrt (α * ‖D.reconstruct v‖ ^ 2 + β * ‖D.grad v‖ ^ 2)

/-- Definitional unfolding of `GradientDiscretisation.weightedEnergyNorm`. -/
theorem weightedEnergyNorm_def (α β : ℝ) (v : D.X) :
    D.weightedEnergyNorm α β v =
      Real.sqrt (α * ‖D.reconstruct v‖ ^ 2 + β * ‖D.grad v‖ ^ 2) := by
  rfl

/-- Nonnegativity of `D.weightedEnergyNorm`. -/
theorem weightedEnergyNorm_nonneg (α β : ℝ) (v : D.X) : 0 ≤ D.weightedEnergyNorm α β v :=
  Real.sqrt_nonneg _

/-- Squared identity for `D.weightedEnergyNorm` when `0 ≤ α` and `0 ≤ β`. -/
theorem weightedEnergyNorm_sq {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (v : D.X) :
    D.weightedEnergyNorm α β v ^ 2 = α * ‖D.reconstruct v‖ ^ 2 + β * ‖D.grad v‖ ^ 2 := by
  rw [weightedEnergyNorm_def, Real.sq_sqrt (by positivity)]

/-- Definiteness of `D.weightedEnergyNorm` when `0 ≤ α` and `0 < β`:
`D.weightedEnergyNorm α β v = 0 ↔ v = 0`. -/
theorem weightedEnergyNorm_eq_zero_iff {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (v : D.X) :
    D.weightedEnergyNorm α β v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [weightedEnergyNorm_def, Real.sqrt_eq_zero (by positivity)] at h
    have hbeta_nonpos : β * ‖D.grad v‖ ^ 2 ≤ 0 := by
      have h1 : 0 ≤ α * ‖D.reconstruct v‖ ^ 2 := by positivity
      linarith
    have hgrad_sq : ‖D.grad v‖ ^ 2 = 0 := by
      have hge : 0 ≤ β * ‖D.grad v‖ ^ 2 := by positivity
      exact (mul_eq_zero.mp (le_antisymm hbeta_nonpos hge)).resolve_left hβ.ne'
    exact D.grad_injective
      ((norm_eq_zero.mp (sq_eq_zero_iff.mp hgrad_sq)).trans D.grad.map_zero.symm)
  · rintro rfl
    simp [weightedEnergyNorm_def]

/-- `D.weightedEnergyNorm α β 0 = 0`. -/
@[simp, grind =]
theorem weightedEnergyNorm_zero (α β : ℝ) : D.weightedEnergyNorm α β 0 = 0 := by
  simp [weightedEnergyNorm_def]

/-- Sign invariance `D.weightedEnergyNorm α β (-v) = D.weightedEnergyNorm α β v`. -/
@[simp, grind =]
theorem weightedEnergyNorm_neg (α β : ℝ) (v : D.X) :
    D.weightedEnergyNorm α β (-v) = D.weightedEnergyNorm α β v := by
  simp [weightedEnergyNorm_def]

/-- Positive homogeneity
`D.weightedEnergyNorm α β (c • v) = |c| * D.weightedEnergyNorm α β v`. -/
@[simp, grind =]
theorem weightedEnergyNorm_smul (α β c : ℝ) (v : D.X) :
    D.weightedEnergyNorm α β (c • v) = |c| * D.weightedEnergyNorm α β v := by
  rw [weightedEnergyNorm_def, weightedEnergyNorm_def, map_smul, map_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  have hfac : α * (c ^ 2 * ‖D.reconstruct v‖ ^ 2) + β * (c ^ 2 * ‖D.grad v‖ ^ 2) =
      c ^ 2 * (α * ‖D.reconstruct v‖ ^ 2 + β * ‖D.grad v‖ ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `D.weightedEnergyNorm` when `0 ≤ α` and `0 ≤ β`. -/
theorem weightedEnergyNorm_add_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (u v : D.X) :
    D.weightedEnergyNorm α β (u + v) ≤ D.weightedEnergyNorm α β u + D.weightedEnergyNorm α β v := by
  have hcs : α * ‖D.reconstruct u‖ * ‖D.reconstruct v‖ + β * ‖D.grad u‖ * ‖D.grad v‖ ≤
      D.weightedEnergyNorm α β u * D.weightedEnergyNorm α β v := by
    have hdiff : (α * ‖D.reconstruct u‖ ^ 2 + β * ‖D.grad u‖ ^ 2) *
        (α * ‖D.reconstruct v‖ ^ 2 + β * ‖D.grad v‖ ^ 2) -
        (α * ‖D.reconstruct u‖ * ‖D.reconstruct v‖ + β * ‖D.grad u‖ * ‖D.grad v‖) ^ 2 =
        α * β * (‖D.reconstruct u‖ * ‖D.grad v‖ - ‖D.grad u‖ * ‖D.reconstruct v‖) ^ 2 := by
      ring
    have hsq : (α * ‖D.reconstruct u‖ * ‖D.reconstruct v‖ + β * ‖D.grad u‖ * ‖D.grad v‖) ^ 2 ≤
        (α * ‖D.reconstruct u‖ ^ 2 + β * ‖D.grad u‖ ^ 2) *
          (α * ‖D.reconstruct v‖ ^ 2 + β * ‖D.grad v‖ ^ 2) :=
      sub_nonneg.mp (hdiff.symm ▸ by positivity)
    rw [← D.weightedEnergyNorm_sq hα hβ u, ← D.weightedEnergyNorm_sq hα hβ v, ← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (D.weightedEnergyNorm_nonneg _ _ _)
      (D.weightedEnergyNorm_nonneg _ _ _))
  have hrec : ‖D.reconstruct (u + v)‖ ^ 2 ≤
      ‖D.reconstruct u‖ ^ 2 + 2 * (‖D.reconstruct u‖ * ‖D.reconstruct v‖) +
        ‖D.reconstruct v‖ ^ 2 := by
    rw [map_add, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (D.reconstruct v)]
    nlinarith [real_inner_le_norm (D.reconstruct u) (D.reconstruct v),
      real_inner_comm (D.reconstruct u) (D.reconstruct v)]
  have hgrad : ‖D.grad (u + v)‖ ^ 2 ≤
      ‖D.grad u‖ ^ 2 + 2 * (‖D.grad u‖ * ‖D.grad v‖) + ‖D.grad v‖ ^ 2 := by
    rw [map_add, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (D.grad v)]
    nlinarith [real_inner_le_norm (D.grad u) (D.grad v),
      real_inner_comm (D.grad u) (D.grad v)]
  have hsq_sum : D.weightedEnergyNorm α β (u + v) ^ 2 ≤
      (D.weightedEnergyNorm α β u + D.weightedEnergyNorm α β v) ^ 2 := by
    rw [D.weightedEnergyNorm_sq hα hβ (u + v), add_pow_two,
      D.weightedEnergyNorm_sq hα hβ u, D.weightedEnergyNorm_sq hα hβ v]
    nlinarith [mul_le_mul_of_nonneg_left hrec hα, mul_le_mul_of_nonneg_left hgrad hβ]
  exact le_of_sq_le_sq hsq_sum (add_nonneg (D.weightedEnergyNorm_nonneg _ _ _)
    (D.weightedEnergyNorm_nonneg _ _ _))

/-- Control of `‖D.grad v‖` by `D.weightedEnergyNorm α β v` when `0 ≤ α` and `0 < β`. -/
theorem norm_grad_le_of_weightedEnergyNorm {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (v : D.X) :
    ‖D.grad v‖ ≤ D.weightedEnergyNorm α β v / Real.sqrt β := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hβ), weightedEnergyNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hβ.le]
  nlinarith [sq_nonneg ‖D.reconstruct v‖]

/-- Control of `‖D.reconstruct v‖` by `D.weightedEnergyNorm α β v` when `0 < α` and `0 ≤ β`. -/
theorem norm_reconstruct_le_of_weightedEnergyNorm {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (v : D.X) :
    ‖D.reconstruct v‖ ≤ D.weightedEnergyNorm α β v / Real.sqrt α := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hα), weightedEnergyNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hα.le]
  nlinarith [sq_nonneg ‖D.grad v‖]

end WeightedEnergyNorm

end PaperLib.NumericalAnalysis.GradientDiscretisation
