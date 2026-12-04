module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Compound-Positive Weights and Demailly–Hörmander Estimate Predicates

Foundational weight predicates and curvature quadratic form continuity for the Demailly–Hörmander
compound-matrix weighted `L²` `∂̄`-existence theorem on pseudoconvex domains
`D ⊆ EuclideanSpace ℂ (Fin n)`.

## Main declarations

* `Complex.IsSmoothCompoundPosWeightOn` (`_def`, `_iff`, `.mono`, `.add_psh`): smooth
  `q`-compound positive plurisubharmonic weights on `D ⊆ ℂ^n`.
* `Complex.IsAdmissibleHormanderWeightOn` (`_def`, `_iff`): admissible continuous plurisubharmonic
  weights approximated by pseudoconvex exhaustions with integrable curvature majorant `B`.
* `Complex.DemaillyHormanderEstimateAt` (`_def`, `_iff`): domain- and degree-specific
  Demailly–Hörmander weighted `L²` `∂̄`-estimate predicate.
* `Complex.weightedCurvatureQuad_deg_one_eq`, `Complex.continuousOn_weightedCurvatureQuad`:
  degree-`(0, 1)` reduction and continuity of the compound curvature quadratic form.
-/

@[expose] public section

open ComplexConjugate Filter MeasureTheory Metric Set TauCeti
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex

/-! ### Smooth Compound-Positive Weights, Admissible Weights, and Estimate Predicate -/

section WeightDefinitions

variable {n q : ℕ}

/-- A real-valued weight `ρ : ℂ^n → ℝ` is a *smooth `q`-compound positive plurisubharmonic weight*
on `D ⊆ ℂ^n` if `ρ` is `C²` on `D`, plurisubharmonic on `D`, and satisfies
`Complex.IsCompoundPosDef n q ρ z` at every `z ∈ D`. -/
def IsSmoothCompoundPosWeightOn {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℂ (Fin n)))
    (ρ : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 ρ D ∧ IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D ∧
    ∀ z ∈ D, IsCompoundPosDef n q ρ z

/-- Explicit unfolding of `Complex.IsSmoothCompoundPosWeightOn`. -/
theorem isSmoothCompoundPosWeightOn_def (q : ℕ) (D : Set (EuclideanSpace ℂ (Fin n)))
    (ρ : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsSmoothCompoundPosWeightOn q D ρ =
      (ContDiffOn ℝ 2 ρ D ∧ IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D ∧
        ∀ z ∈ D, IsCompoundPosDef n q ρ z) := rfl

/-- Characterization of `Complex.IsSmoothCompoundPosWeightOn`. -/
@[simp, grind =]
theorem isSmoothCompoundPosWeightOn_iff {D : Set (EuclideanSpace ℂ (Fin n))}
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} :
    IsSmoothCompoundPosWeightOn q D ρ ↔
      ContDiffOn ℝ 2 ρ D ∧ IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D ∧
        ∀ z ∈ D, IsCompoundPosDef n q ρ z := Iff.rfl

/-- Restriction of a smooth `q`-compound positive plurisubharmonic weight to a subset. -/
theorem IsSmoothCompoundPosWeightOn.mono {D₁ D₂ : Set (EuclideanSpace ℂ (Fin n))}
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : IsSmoothCompoundPosWeightOn q D₂ ρ)
    (hsub : D₁ ⊆ D₂) : IsSmoothCompoundPosWeightOn q D₁ ρ :=
  ⟨hρ.1.mono hsub, hρ.2.1.mono hsub, fun z hz ↦ hρ.2.2 z (hsub hz)⟩

/-- Adding a `C²` plurisubharmonic weight on an open set `D` preserves
`Complex.IsSmoothCompoundPosWeightOn`. -/
theorem IsSmoothCompoundPosWeightOn.add_psh {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {ρ₁ ρ₂ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ₁ : IsSmoothCompoundPosWeightOn q D ρ₁)
    (hρ₂_c2 : ContDiffOn ℝ 2 ρ₂ D)
    (hρ₂_psh : IsPlurisubharmonicOn (fun z ↦ (ρ₂ z : EReal)) D) :
    IsSmoothCompoundPosWeightOn q D (ρ₁ + ρ₂) :=
  ⟨hρ₁.1.add hρ₂_c2,
    (hρ₁.2.1.add hρ₂_psh).congr fun _ _ ↦ (EReal.coe_add _ _).symm,
    fun z hz ↦ isCompoundPosDef_add_psh hD hρ₁.1 hρ₂_c2 hρ₂_psh hz (hρ₁.2.2 z hz)⟩

/-- A continuous plurisubharmonic weight `ρ : ℂ^n → ℝ` on `D ⊆ ℂ^n` is *admissible at degree `q`
with integrable curvature majorant `B`* for a `(0, q)`-form `v` if `B ≥ 0` is integrable on `D`
and there exist an increasing pseudoconvex exhaustion `D_k ↑ D` and smooth `q`-compound positive
plurisubharmonic weights `ρ_k` on `D_k` converging pointwise to `ρ` on `D`, locally uniformly
bounded above on compact subsets of `D`, and satisfying
`weightedCurvatureQuad (ρ_k) v z * Real.exp (-ρ_k z) ≤ B z` on `D_k`. -/
def IsAdmissibleHormanderWeightOn {n : ℕ} (q : ℕ) (D : Set (EuclideanSpace ℂ (Fin n)))
    (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n q)
    (B : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  ContinuousOn ρ D ∧ IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D ∧
    IntegrableOn B D volume ∧ (∀ z ∈ D, 0 ≤ B z) ∧
    ∃ (D_seq : ℕ → Set (EuclideanSpace ℂ (Fin n)))
      (ρ_seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ),
      (∀ k, IsPseudoconvex (D_seq k) ∧ D_seq k ⊆ D) ∧
      Monotone D_seq ∧ (⋃ k, D_seq k) = D ∧
      (∀ k, IsSmoothCompoundPosWeightOn q (D_seq k) (ρ_seq k)) ∧
      (∀ z ∈ D, Tendsto (fun k ↦ ρ_seq k z) atTop (𝓝 (ρ z))) ∧
      (∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ρ_seq k z ≤ M) ∧
      ∀ k, ∀ z ∈ D_seq k, weightedCurvatureQuad (ρ_seq k) v z * Real.exp (-ρ_seq k z) ≤ B z

/-- Explicit unfolding of `Complex.IsAdmissibleHormanderWeightOn`. -/
theorem isAdmissibleHormanderWeightOn_def (q : ℕ) (D : Set (EuclideanSpace ℂ (Fin n)))
    (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n q)
    (B : EuclideanSpace ℂ (Fin n) → ℝ) :
    IsAdmissibleHormanderWeightOn q D ρ v B =
      (ContinuousOn ρ D ∧ IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D ∧
        IntegrableOn B D volume ∧ (∀ z ∈ D, 0 ≤ B z) ∧
        ∃ (D_seq : ℕ → Set (EuclideanSpace ℂ (Fin n)))
          (ρ_seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ),
          (∀ k, IsPseudoconvex (D_seq k) ∧ D_seq k ⊆ D) ∧
          Monotone D_seq ∧ (⋃ k, D_seq k) = D ∧
          (∀ k, IsSmoothCompoundPosWeightOn q (D_seq k) (ρ_seq k)) ∧
          (∀ z ∈ D, Tendsto (fun k ↦ ρ_seq k z) atTop (𝓝 (ρ z))) ∧
          (∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ρ_seq k z ≤ M) ∧
          ∀ k, ∀ z ∈ D_seq k,
            weightedCurvatureQuad (ρ_seq k) v z * Real.exp (-ρ_seq k z) ≤ B z) := rfl

/-- Characterization of `Complex.IsAdmissibleHormanderWeightOn`. -/
@[simp, grind =]
theorem isAdmissibleHormanderWeightOn_iff {D : Set (EuclideanSpace ℂ (Fin n))}
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} {v : DolbeaultForm n q}
    {B : EuclideanSpace ℂ (Fin n) → ℝ} :
    IsAdmissibleHormanderWeightOn q D ρ v B ↔
      ContinuousOn ρ D ∧ IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D ∧
        IntegrableOn B D volume ∧ (∀ z ∈ D, 0 ≤ B z) ∧
        ∃ (D_seq : ℕ → Set (EuclideanSpace ℂ (Fin n)))
          (ρ_seq : ℕ → EuclideanSpace ℂ (Fin n) → ℝ),
          (∀ k, IsPseudoconvex (D_seq k) ∧ D_seq k ⊆ D) ∧
          Monotone D_seq ∧ (⋃ k, D_seq k) = D ∧
          (∀ k, IsSmoothCompoundPosWeightOn q (D_seq k) (ρ_seq k)) ∧
          (∀ z ∈ D, Tendsto (fun k ↦ ρ_seq k z) atTop (𝓝 (ρ z))) ∧
          (∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ρ_seq k z ≤ M) ∧
          ∀ k, ∀ z ∈ D_seq k,
            weightedCurvatureQuad (ρ_seq k) v z * Real.exp (-ρ_seq k z) ≤ B z := Iff.rfl

/-- Domain-and-degree-specific Demailly–Hörmander compound-matrix weighted `L²` `∂̄`-estimate on
`D ⊆ ℂ^n` at bidegree `(0, q + 1)` with constant `C > 0`, combining both smooth
`(q + 1)`-compound positive plurisubharmonic weights and admissible continuous plurisubharmonic
exhaustion weights. -/
def DemaillyHormanderEstimateAt (n q : ℕ) (D : Set (EuclideanSpace ℂ (Fin n))) (C : ℝ) : Prop :=
  0 < C ∧
    (∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
      IsSmoothCompoundPosWeightOn (q + 1) D ρ →
      IsClosedDolbeaultFormOn D v →
      IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume →
      ∃ u : DolbeaultForm n q,
        IsDbarSolutionOn D v u ∧
        IntegrableOn (weightedL2Density ρ u) D volume ∧
        ∫ z in D, weightedL2Density ρ u z ≤
          C * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) ∧
    (∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1))
      (B : EuclideanSpace ℂ (Fin n) → ℝ),
      IsAdmissibleHormanderWeightOn (q + 1) D ρ v B →
      IsClosedDolbeaultFormOn D v →
      ∃ u : DolbeaultForm n q,
        IsDbarSolutionOn D v u ∧
        IntegrableOn (weightedL2Density ρ u) D volume ∧
        ∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, B z)

/-- Explicit unfolding of `Complex.DemaillyHormanderEstimateAt`. -/
theorem demaillyHormanderEstimateAt_def (n q : ℕ) (D : Set (EuclideanSpace ℂ (Fin n))) (C : ℝ) :
    DemaillyHormanderEstimateAt n q D C =
      (0 < C ∧
        (∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
          IsSmoothCompoundPosWeightOn (q + 1) D ρ →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) ∧
        (∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1))
          (B : EuclideanSpace ℂ (Fin n) → ℝ),
          IsAdmissibleHormanderWeightOn (q + 1) D ρ v B →
          IsClosedDolbeaultFormOn D v →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, B z)) := rfl

/-- Characterization of `Complex.DemaillyHormanderEstimateAt`. -/
theorem demaillyHormanderEstimateAt_iff {D : Set (EuclideanSpace ℂ (Fin n))} {C : ℝ} :
    DemaillyHormanderEstimateAt n q D C ↔
      0 < C ∧
        (∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
          IsSmoothCompoundPosWeightOn (q + 1) D ρ →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) ∧
        (∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1))
          (B : EuclideanSpace ℂ (Fin n) → ℝ),
          IsAdmissibleHormanderWeightOn (q + 1) D ρ v B →
          IsClosedDolbeaultFormOn D v →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, B z) := Iff.rfl

end WeightDefinitions

/-! ### Curvature Degree-One Reduction and Continuity -/

section CurvatureContinuity

variable {n q : ℕ}

/-- Canonical bijection `Fin n ≃ (Fin 1 ↪o Fin n)` induced by `Complex.singleOrderEmb`. -/
private def singleOrderEmbEquiv (n : ℕ) : Fin n ≃ (Fin 1 ↪o Fin n) where
  toFun := singleOrderEmb
  invFun I := I 0
  left_inv _ := rfl
  right_inv I := singleOrderEmb_apply_zero I

/-- At bidegree `(0, 1)`, `Complex.weightedCurvatureQuad` reduces directly to the inverse of the
complex Hessian `Complex.leviMatrix`. -/
theorem weightedCurvatureQuad_deg_one_eq (ρ : EuclideanSpace ℂ (Fin n) → ℝ)
    (v : DolbeaultForm n 1) (z : EuclideanSpace ℂ (Fin n)) :
    weightedCurvatureQuad ρ v z =
      (star (fun j : Fin n ↦ v (singleOrderEmb j) z) ⬝ᵥ
        ((leviMatrix ρ z)⁻¹ *ᵥ (fun j : Fin n ↦ v (singleOrderEmb j) z))).re := by
  let e := singleOrderEmbEquiv n
  have hcomp : compoundCurvatureMatrix (q := 1) ρ z =
      Matrix.reindex e e (leviMatrix ρ z) := by
    ext I J
    change compoundCurvatureMatrix (q := 1) ρ z I J = leviMatrix ρ z (I 0) (J 0)
    simpa only [singleOrderEmb_apply_zero] using compoundCurvatureMatrix_one_deg ρ z (I 0) (J 0)
  rw [weightedCurvatureQuad_apply, hcomp, Matrix.inv_reindex]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ rfl

private lemma continuousAt_leviMatrix_entry {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : ContDiffOn ℝ 2 ρ D)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ D) (i j : Fin n) :
    ContinuousAt (fun z ↦ leviMatrix ρ z i j) z₀ := by
  have hc_hess : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ ρ) z) z₀ :=
    (((hρ.fderiv_of_isOpen hD (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_of_isOpen hD
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).continuousAt (hD.mem_nhds hz₀)
  have heval (u w : EuclideanSpace ℂ (Fin n)) :
      ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ ρ) z u w) z₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt).comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) u).continuous.continuousAt)
        |>.comp hc_hess)
  have hre : ContinuousAt (fun z ↦ (leviMatrix ρ z i j).re) z₀ := by
    simp only [leviMatrix_apply, TauCeti.re_leviForm_apply]
    exact ((heval _ _).add (heval _ _)).div_const 4
  have him : ContinuousAt (fun z ↦ (leviMatrix ρ z i j).im) z₀ := by
    simp only [leviMatrix_apply, TauCeti.im_leviForm_apply]
    exact ((heval _ _).sub (heval _ _)).div_const 4
  have heq : (fun z ↦ leviMatrix ρ z i j) =
      fun z ↦ ((leviMatrix ρ z i j).re : ℂ) + ((leviMatrix ρ z i j).im : ℂ) * I := by
    ext z; exact (Complex.re_add_im _).symm
  rw [heq]
  exact (Complex.continuous_ofReal.continuousAt.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)

/-- Continuity of `Complex.weightedCurvatureQuad ρ v` on an open set `D` for a `C²`
`(q + 1)`-compound positive weight `ρ` and a `C¹` `(0, q + 1)`-form `v`. -/
theorem continuousOn_weightedCurvatureQuad {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ_c2 : ContDiffOn ℝ 2 ρ D)
    (hρ_pos : ∀ z ∈ D, IsCompoundPosDef n (q + 1) ρ z)
    {v : DolbeaultForm n (q + 1)} (hv : ∀ I : Fin (q + 1) ↪o Fin n, ContinuousOn (v I) D) :
    ContinuousOn (weightedCurvatureQuad ρ v) D := by
  intro z₀ hz₀
  let M : EuclideanSpace ℂ (Fin n) →
      Matrix (Fin (q + 1) ↪o Fin n) (Fin (q + 1) ↪o Fin n) ℂ :=
    fun z ↦ compoundCurvatureMatrix (q := q + 1) ρ z
  have hc_M (I J : Fin (q + 1) ↪o Fin n) : ContinuousAt (fun z ↦ M z I J) z₀ := by
    simp only [M, compoundCurvatureMatrix_apply, additiveCompound_succ_apply]
    refine tendsto_finsetSum Finset.univ fun r _ ↦ tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    split_ifs
    · exact continuousAt_const.mul (continuousAt_leviMatrix_entry hD hρ_c2 hz₀ (I r) (J s))
    · exact continuousAt_const
  have hdet_ne : (M z₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isCompoundPosDef_iff.mp (hρ_pos z₀ hz₀)).isUnit).ne_zero
  have hc_det : ContinuousAt (fun z ↦ (M z).det) z₀ := by
    simp only [Matrix.det_apply]
    refine tendsto_finsetSum Finset.univ fun π _ ↦ ?_
    exact (tendsto_finsetProd Finset.univ fun I _ ↦ hc_M (π I) I).const_smul (Equiv.Perm.sign π)
  have hc_adj (I J : Fin (q + 1) ↪o Fin n) : ContinuousAt (fun z ↦ (M z).adjugate I J) z₀ := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine tendsto_finsetSum Finset.univ fun π _ ↦ ?_
    have hpr : ContinuousAt (fun z ↦ ∏ K, (M z).updateRow J (Pi.single I 1) (π K) K) z₀ :=
      tendsto_finsetProd Finset.univ fun K _ ↦ by
        by_cases hKJ : π K = J
        · simp only [Matrix.updateRow_self, hKJ]; exact continuousAt_const
        · simp only [Matrix.updateRow_ne hKJ]; exact hc_M _ _
    exact hpr.const_smul (Equiv.Perm.sign π)
  have hc_inv (I J : Fin (q + 1) ↪o Fin n) : ContinuousAt (fun z ↦ (M z)⁻¹ I J) z₀ := by
    have hev : (fun z ↦ (M z)⁻¹ I J) =ᶠ[𝓝 z₀] fun z ↦ ((M z).det)⁻¹ * (M z).adjugate I J := by
      filter_upwards [hc_det.eventually_ne hdet_ne] with z hdz
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact ((hc_det.inv₀ hdet_ne).mul (hc_adj I J)).congr hev.symm
  have hfn : weightedCurvatureQuad ρ v = fun z ↦
      (∑ I : Fin (q + 1) ↪o Fin n, ∑ J : Fin (q + 1) ↪o Fin n,
        conj (v I z) * ((M z)⁻¹ I J * v J z)).re := by
    ext z
    simp only [weightedCurvatureQuad_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum, M]
  have hc_q : ContinuousAt (weightedCurvatureQuad ρ v) z₀ := by
    rw [hfn]
    exact Complex.continuous_re.continuousAt.comp <|
      tendsto_finsetSum Finset.univ fun I _ ↦ tendsto_finsetSum Finset.univ fun J _ ↦
        (Complex.continuous_conj.continuousAt.comp ((hv I).continuousAt (hD.mem_nhds hz₀))).mul
          ((hc_inv I J).mul ((hv J).continuousAt (hD.mem_nhds hz₀)))
  exact hc_q.continuousWithinAt

end CurvatureContinuity

end Complex
