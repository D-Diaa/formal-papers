module

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.OperatorMonotone

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# The Hansen–Pedersen Operator Jensen Inequality and Contractive Characterizations

Isometric, unital Kraus, convex-combination, and contractive operator Jensen inequalities of
Hansen and Pedersen on complete Hilbert spaces over `RCLike` scalars, multi-way `List.TFAE`
characterizations of `PaperLib.ContinuousLinearMap.OperatorConvexOn` and
`OperatorConvexOn 𝕜 I f ∧ f 0 ≤ 0`, equivalence with
`PaperLib.ContinuousLinearMap.IsOperatorConvexOn`, and contractive counterexamples.

## Main declarations

- `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_adjoint_comp_le_of_isometry`,
  `PaperLib.ContinuousLinearMap.OperatorConcaveOn.le_cfc_adjoint_comp_of_isometry`: isometric
  operator Jensen inequalities $f(V^* X V) \le V^* f(X) V$ and $V^* f(X) V \le f(V^* X V)$ for
  $V^* V = 1$.
- `PaperLib.ContinuousLinearMap.isSelfAdjoint_sum_adjoint_comp`,
  `PaperLib.ContinuousLinearMap.spectrum_sum_adjoint_comp_subset`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_sum_adjoint_comp_le`,
  `PaperLib.ContinuousLinearMap.OperatorConcaveOn.le_cfc_sum_adjoint_comp`: unital Kraus operator
  Jensen inequalities for $\sum_i A_i^* A_i = 1$.
- `PaperLib.ContinuousLinearMap.operatorConvexOn_tfae`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_iff_forall_isometry`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_iff_forall_kraus`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_convex_combo_le`,
  `PaperLib.ContinuousLinearMap.OperatorConcaveOn.le_cfc_convex_combo`,
  `PaperLib.ContinuousLinearMap.isOperatorConvexOn_iff_operatorConvexOn`: five-way unital
  equivalence, general convex combinations $(1 - v) A + v B$, and bridge to
  `IsOperatorConvexOn.{u}`.
- `PaperLib.ContinuousLinearMap.spectrum_sum_adjoint_comp_subset_of_le_one`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_sum_adjoint_comp_le_of_le_one`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_adjoint_comp_le_of_contraction`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_adjoint_comp_le_of_opNorm_le_one`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_and_nonpos_tfae`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_and_nonpos_iff_contraction`: contractive
  Hansen–Pedersen theorem and six-way equivalence when $0 \in I$.
- `PaperLib.ContinuousLinearMap.lt_shifted_inv_contraction`,
  `PaperLib.ContinuousLinearMap.not_contractive_jensen_shifted_inv_sub`,
  `PaperLib.ContinuousLinearMap.lt_neg_log_contraction`,
  `PaperLib.ContinuousLinearMap.not_contractive_jensen_neg_log`: sharpness counterexamples showing
  necessity of $f(0) \le 0$ and $0 \in I$.

## References

- F. Hansen and G. K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*,
  Math. Ann. 258 (1982), 229–241.
- F. Hansen and G. K. Pedersen, *Jensen's operator inequality*, Bull. London Math. Soc. 35 (2003),
  553–564.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Chapter V.
-/

public section

noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace PaperLib

namespace ContinuousLinearMap

section LocalHelpers
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

private lemma spectrum_zero_subset {R : Type*} [Ring R] [Algebra ℝ R] :
    spectrum ℝ (0 : R) ⊆ {0} := fun r hr ↦ by
  by_contra hne; apply hr
  change IsUnit (algebraMap ℝ R r - 0)
  rw [sub_zero]; exact (IsUnit.mk0 r hne).map (algebraMap ℝ R)

private lemma conj_adjoint_mono {S T : H →L[𝕜] H} (hST : S ≤ T) (V : K →L[𝕜] H) :
    V.adjoint ∘L S ∘L V ≤ V.adjoint ∘L T ∘L V := by
  rw [ContinuousLinearMap.le_def] at hST ⊢
  have hsub : V.adjoint ∘L T ∘L V - V.adjoint ∘L S ∘L V = V.adjoint ∘L (T - S) ∘L V := by
    ext x; simp only [sub_apply, comp_apply, map_sub]
  exact hsub ▸ hST.adjoint_conj V

private lemma le_iff_re_inner_le_rclike {S T : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) : S ≤ T ↔ ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [ContinuousLinearMap.le_def, isPositive_def']
  simp only [hT.sub hS, true_and, reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, sub_nonneg]

omit [CompleteSpace H] in
private lemma re_inner_le_of_le_op {S T : H →L[𝕜] H} (hST : S ≤ T) (x : H) :
    RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  simpa only [sub_apply, inner_sub_left, map_sub, sub_nonneg] using
    (ContinuousLinearMap.le_def.mp hST).re_inner_nonneg_left x

omit [CompleteSpace H] in
private lemma re_inner_algebraMap_apply [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    (r : ℝ) (x : H) : RCLike.re ⟪algebraMap ℝ (H →L[𝕜] H) r x, x⟫_𝕜 = r * ‖x‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul 𝕜 r (1 : H →L[𝕜] H),
    smul_apply, one_apply_eq_self, inner_smul_left, RCLike.algebraMap_eq_ofReal,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

private lemma isSelfAdjoint_adjoint_comp_rclike (V : K →L[𝕜] H) {X : H →L[𝕜] H}
    (hX : IsSelfAdjoint X) : IsSelfAdjoint (V.adjoint ∘L X ∘L V) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hX.adjoint_eq, comp_assoc]

private lemma subtypeL_adjoint_comp_subtypeL (F : Submodule 𝕜 H) [CompleteSpace F] :
    F.subtypeL.adjoint ∘L F.subtypeL = 1 := by
  ext1 u; apply ext_inner_right 𝕜; intro v
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self]; rfl

private lemma conjStarAlgEquiv_mono (e : H ≃ₗᵢ[𝕜] K) {S T : H →L[𝕜] H} (hST : S ≤ T) :
    e.conjStarAlgEquiv S ≤ e.conjStarAlgEquiv T := by
  have heq : ∀ Z : H →L[𝕜] H, e.conjStarAlgEquiv Z =
      (e.symm : K →L[𝕜] H).adjoint ∘L Z ∘L (e.symm : K →L[𝕜] H) := fun _ ↦ by
    rw [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]; rfl
  exact heq S ▸ heq T ▸ conj_adjoint_mono hST (e.symm : K →L[𝕜] H)

private lemma conjStarAlgEquiv_le_iff (e : H ≃ₗᵢ[𝕜] K) {S T : H →L[𝕜] H} :
    e.conjStarAlgEquiv S ≤ e.conjStarAlgEquiv T ↔ S ≤ T :=
  ⟨fun h ↦ e.conjStarAlgEquiv.symm_apply_apply S ▸ e.conjStarAlgEquiv.symm_apply_apply T ▸
    conjStarAlgEquiv_mono e.symm h, conjStarAlgEquiv_mono e⟩

private lemma spectrum_conjStarAlgEquiv [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    (e : H ≃ₗᵢ[𝕜] K) (A : H →L[𝕜] H) : spectrum ℝ (e.conjStarAlgEquiv A) = spectrum ℝ A :=
  AlgEquiv.spectrum_eq (e.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) A

private lemma cfc_conjStarAlgEquiv [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    (e : H ≃ₗᵢ[𝕜] K) (g : ℝ → ℝ) (A : H →L[𝕜] H) :
    cfc g (e.conjStarAlgEquiv A) = e.conjStarAlgEquiv (cfc g A) := by
  by_cases h : IsSelfAdjoint A ∧ ContinuousOn g (spectrum ℝ A)
  · exact (StarAlgHom.map_cfc (e.conjStarAlgEquiv.toStarAlgHom.restrictScalars ℝ) g A h.2
      e.continuous_conjStarAlgEquiv h.1 (h.1.map e.conjStarAlgEquiv)).symm
  · have h' : ¬ (IsSelfAdjoint (e.conjStarAlgEquiv A) ∧
        ContinuousOn g (spectrum ℝ (e.conjStarAlgEquiv A))) := fun ⟨h1, h2⟩ ↦
      h ⟨e.conjStarAlgEquiv.symm_apply_apply A ▸ h1.map e.conjStarAlgEquiv.symm,
        spectrum_conjStarAlgEquiv e A ▸ h2⟩
    rw [cfc_apply_of_not_and A h, cfc_apply_of_not_and _ h', map_zero]

private lemma isSelfAdjoint_conjStarAlgEquiv (e : H ≃ₗᵢ[𝕜] K) {A : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (e.conjStarAlgEquiv A) :=
  hA.map e.conjStarAlgEquiv

private lemma conjStarAlgEquiv_adjoint (e : H ≃ₗᵢ[𝕜] K) (Z : H →L[𝕜] H) :
    (e.conjStarAlgEquiv Z).adjoint = e.conjStarAlgEquiv Z.adjoint := by
  rw [← star_eq_adjoint, ← star_eq_adjoint]; exact (map_star e.conjStarAlgEquiv Z).symm

private lemma conjStarAlgEquiv_comp (e : H ≃ₗᵢ[𝕜] K) (Z W : H →L[𝕜] H) :
    e.conjStarAlgEquiv (Z ∘L W) = e.conjStarAlgEquiv Z ∘L e.conjStarAlgEquiv W :=
  map_mul e.conjStarAlgEquiv Z W

private lemma adjoint_coe_lie (e : H ≃ₗᵢ[𝕜] K) :
    (e.toLinearIsometry.toContinuousLinearMap).adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap :=
  LinearIsometryEquiv.adjoint_eq_symm e
end LocalHelpers

/-! ### Unital Hansen–Pedersen operator Jensen inequalities and equivalences -/

section UnitalJensen

section BlockDiagHelpers
variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]

private lemma blockOp_diag_algebraMap
    [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]
    [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]
    [Algebra ℝ (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    [IsScalarTower ℝ 𝕜 (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))] (r : ℝ) :
    blockOp (algebraMap ℝ (E₁ →L[𝕜] E₁) r) 0 0 (algebraMap ℝ (E₂ →L[𝕜] E₂) r) =
      algebraMap ℝ (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul 𝕜 r (1 : E₁ →L[𝕜] E₁),
    ← IsScalarTower.algebraMap_smul 𝕜 r (1 : E₂ →L[𝕜] E₂),
    ← IsScalarTower.algebraMap_smul 𝕜 r (1 : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)),
    ← blockOp_one, ← blockOp_smul]
  simp only [smul_zero]

private lemma spectrum_blockOp_diag_eq
    [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]
    [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]
    [Algebra ℝ (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    [IsScalarTower ℝ 𝕜 (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    (T₁ : E₁ →L[𝕜] E₁) (T₂ : E₂ →L[𝕜] E₂) :
    spectrum ℝ (blockOp T₁ 0 0 T₂) = spectrum ℝ T₁ ∪ spectrum ℝ T₂ := by
  ext r
  have hsub : algebraMap ℝ _ r - blockOp T₁ 0 0 T₂ =
      blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂) := by
    rw [← blockOp_diag_algebraMap r, ← blockOp_sub]; simp only [sub_self]
  constructor
  · intro hr; by_contra hnot
    obtain ⟨h₁, h₂⟩ := not_or.mp hnot
    have hu₁ : IsUnit (algebraMap ℝ _ r - T₁) := of_not_not h₁
    have hu₂ : IsUnit (algebraMap ℝ _ r - T₂) := of_not_not h₂
    have hmulR1 : (algebraMap ℝ _ r - T₁) * ↑hu₁.unit⁻¹ = 1 := by
      nth_rw 1 [← hu₁.unit_spec]; exact hu₁.unit.mul_inv
    have hmulR2 : (algebraMap ℝ _ r - T₂) * ↑hu₂.unit⁻¹ = 1 := by
      nth_rw 1 [← hu₂.unit_spec]; exact hu₂.unit.mul_inv
    have hmulL1 : ↑hu₁.unit⁻¹ * (algebraMap ℝ _ r - T₁) = 1 := by
      nth_rw 2 [← hu₁.unit_spec]; exact hu₁.unit.inv_mul
    have hmulL2 : ↑hu₂.unit⁻¹ * (algebraMap ℝ _ r - T₂) = 1 := by
      nth_rw 2 [← hu₂.unit_spec]; exact hu₂.unit.inv_mul
    have hu_blk : IsUnit (blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂)) :=
      ⟨⟨blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂),
        blockOp (↑hu₁.unit⁻¹) 0 0 (↑hu₂.unit⁻¹),
        by rw [blockOp_mul_blockOp]; simp only [comp_zero, zero_comp, add_zero, zero_add]
           rw [← mul_def, ← mul_def, hmulR1, hmulR2, blockOp_one],
        by rw [blockOp_mul_blockOp]; simp only [comp_zero, zero_comp, add_zero, zero_add]
           rw [← mul_def, ← mul_def, hmulL1, hmulL2, blockOp_one]⟩, rfl⟩
    refine hr ?_
    change IsUnit (algebraMap ℝ _ r - blockOp T₁ 0 0 T₂)
    rwa [hsub]
  · rintro (hr | hr) ⟨u, hu⟩
    · apply hr; let W := (↑u⁻¹ : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))
      have h1 : blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂) * W = 1 :=
        hsub ▸ hu ▸ u.val_inv
      have h2 : W * blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂) = 1 :=
        hsub ▸ hu ▸ u.inv_val
      rw [← blockOp_blockEntries (M := W), blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff]
        at h1 h2
      exact ⟨⟨_, W.blockEntry11, by simpa [mul_def] using h1.1,
        by simpa [mul_def] using h2.1⟩, rfl⟩
    · apply hr; let W := (↑u⁻¹ : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))
      have h1 : blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂) * W = 1 :=
        hsub ▸ hu ▸ u.val_inv
      have h2 : W * blockOp (algebraMap ℝ _ r - T₁) 0 0 (algebraMap ℝ _ r - T₂) = 1 :=
        hsub ▸ hu ▸ u.inv_val
      rw [← blockOp_blockEntries (M := W), blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff]
        at h1 h2
      exact ⟨⟨_, W.blockEntry22, by simpa [mul_def] using h1.2.2.2,
        by simpa [mul_def] using h2.2.2.2⟩, rfl⟩

private lemma cfc_blockOp_diag [CompleteSpace E₁] [CompleteSpace E₂]
    [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]
    [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]
    [Algebra ℝ (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    [IsScalarTower ℝ 𝕜 (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    {I : Set ℝ} {f : ℝ → ℝ} (hfc : ContinuousOn f I)
    {T₁ : E₁ →L[𝕜] E₁} {T₂ : E₂ →L[𝕜] E₂} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hsp₁ : spectrum ℝ T₁ ⊆ I) (hsp₂ : spectrum ℝ T₂ ⊆ I) :
    cfc f (blockOp T₁ 0 0 T₂) = blockOp (cfc f T₁) 0 0 (cfc f T₂) := by
  open scoped ContinuousFunctionalCalculus in
  have hdiag : IsSelfAdjoint (blockOp T₁ 0 0 T₂) :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hT₁, hT₂, by simp⟩
  have hsp_eq := spectrum_blockOp_diag_eq T₁ T₂
  have hs₁ : spectrum ℝ T₁ ⊆ spectrum ℝ (blockOp T₁ 0 0 T₂) := hsp_eq ▸ Set.subset_union_left
  have hs₂ : spectrum ℝ T₂ ⊆ spectrum ℝ (blockOp T₁ 0 0 T₂) := hsp_eq ▸ Set.subset_union_right
  set s := spectrum ℝ (blockOp T₁ 0 0 T₂)
  let ψ : C(s, ℝ) →⋆ₐ[ℝ] (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) :=
    { toFun g := blockOp (cfcHomSuperset hT₁ hs₁ g) 0 0 (cfcHomSuperset hT₂ hs₂ g)
      map_one' := by simp only [map_one, blockOp_one]
      map_mul' g₁ g₂ := by
        rw [map_mul, map_mul, blockOp_mul_blockOp]
        simp only [comp_zero, zero_comp, add_zero, zero_add, mul_def]
      map_zero' := by simp only [map_zero, blockOp_zero]
      map_add' g₁ g₂ := by simp only [map_add, ← blockOp_add, add_zero]
      commutes' r := by simp only [AlgHomClass.commutes, blockOp_diag_algebraMap]
      map_star' g := by simp only [map_star, star_eq_adjoint, adjoint_blockOp, map_zero] }
  have hcont : Continuous ψ := by
    rw [Metric.continuous_iff]; intro g ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuous_iff.mp (cfcHomSuperset_continuous hT₁ hs₁) g
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuous_iff.mp (cfcHomSuperset_continuous hT₂ hs₂) g
      (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g' hg' ↦ ?_⟩
    have hd₁ := hb₁ g' (lt_of_lt_of_le hg' (min_le_left _ _))
    have hd₂ := hb₂ g' (lt_of_lt_of_le hg' (min_le_right _ _))
    rw [dist_eq_norm] at hd₁ hd₂ ⊢
    have hsub : ψ g' - ψ g = blockOp (cfcHomSuperset hT₁ hs₁ g' - cfcHomSuperset hT₁ hs₁ g) 0 0
        (cfcHomSuperset hT₂ hs₂ g' - cfcHomSuperset hT₂ hs₂ g) := by
      dsimp [ψ]; rw [← blockOp_sub]; simp only [sub_self]
    rw [hsub]
    linarith [opNorm_blockOp_le (A := cfcHomSuperset hT₁ hs₁ g' - cfcHomSuperset hT₁ hs₁ g)
      (B := (0 : E₂ →L[𝕜] E₁)) (C := (0 : E₁ →L[𝕜] E₂))
      (D := cfcHomSuperset hT₂ hs₂ g' - cfcHomSuperset hT₂ hs₂ g),
      norm_zero (E := E₂ →L[𝕜] E₁), norm_zero (E := E₁ →L[𝕜] E₂)]
  have hid : ψ (.restrict s (.id ℝ)) = blockOp T₁ 0 0 T₂ := by
    dsimp [ψ]; rw [cfcHomSuperset_id, cfcHomSuperset_id]
  have heq := cfcHom_eq_of_continuous_of_map_id hdiag ψ hcont hid
  have hsp_diag : spectrum ℝ (blockOp T₁ 0 0 T₂) ⊆ I :=
    (spectrum_blockOp_diag_eq T₁ T₂).trans_subset (Set.union_subset hsp₁ hsp₂)
  rw [cfc_apply f (blockOp T₁ 0 0 T₂) hdiag (hfc.mono hsp_diag),
    cfc_apply f T₁ hT₁ (hfc.mono hsp₁), cfc_apply f T₂ hT₂ (hfc.mono hsp₂), heq]; rfl
end BlockDiagHelpers

section PiLpDiagHelpers
variable {𝕜 ι H K : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

private def diagConst (T : ι → H →L[𝕜] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦ T i ∘L PiLp.proj 2 (fun _ : ι ↦ H) i

private def colConst (A : ι → K →L[𝕜] H) : K →L[𝕜] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi A

private lemma adjoint_diagConst (T : ι → H →L[𝕜] H) :
    (diagConst T).adjoint = diagConst fun i ↦ (T i).adjoint := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ adjoint_inner_left _ _ _

private lemma isSelfAdjoint_diagConst {T : ι → H →L[𝕜] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) : IsSelfAdjoint (diagConst T) := by
  rw [isSelfAdjoint_iff', adjoint_diagConst]; congr 1; funext i; exact (hT i).adjoint_eq

private lemma colConst_adjoint_apply (A : ι → K →L[𝕜] H)
    (y : PiLp 2 (fun _ : ι ↦ H)) : (colConst A).adjoint y = ∑ i, (A i).adjoint (y i) := by
  apply ext_inner_right 𝕜; intro k
  rw [adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ (adjoint_inner_left (A i) k (y i)).symm

private lemma colConst_adjoint_comp_colConst (A : ι → K →L[𝕜] H) :
    (colConst A).adjoint ∘L colConst A = ∑ i, (A i).adjoint ∘L A i := by
  ext k; simp only [comp_apply, colConst_adjoint_apply, sum_apply]; rfl

private lemma colConst_adjoint_comp_diagConst (T : ι → H →L[𝕜] H)
    (A : ι → K →L[𝕜] H) :
    (colConst A).adjoint ∘L diagConst T ∘L colConst A = ∑ i, (A i).adjoint ∘L T i ∘L A i := by
  ext k; simp only [comp_apply, colConst_adjoint_apply, sum_apply]; rfl

omit [CompleteSpace H] in
private lemma opNorm_diagConst_le (T : ι → H →L[𝕜] H) :
    ‖diagConst T‖ ≤ ∑ i, ‖T i‖ := by
  refine opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ norm_nonneg (T i)) fun y ↦ ?_
  set C := ∑ i, ‖T i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ norm_nonneg (T i)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg y))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ‖T i (y i)‖ ≤ C * ‖y i‖ := ((T i).le_opNorm (y i)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ norm_nonneg (T j))
      (Finset.mem_univ i)) (norm_nonneg (y i)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow C ‖y i‖ 2)

private lemma cfc_diagConst_and_spectrum {I : Set ℝ} {f : ℝ → ℝ} (hfc : ContinuousOn f I)
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    [Algebra ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H))]
    [IsScalarTower ℝ 𝕜 (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H))]
    {T : ι → H →L[𝕜] H} (hT : ∀ i, IsSelfAdjoint (T i)) (hsp : ∀ i, spectrum ℝ (T i) ⊆ I) :
    cfc f (diagConst T) = diagConst (fun i ↦ cfc f (T i)) ∧ spectrum ℝ (diagConst T) ⊆ I := by
  open scoped ContinuousFunctionalCalculus in
  have hdiag_alg : ∀ r : ℝ, diagConst (fun _ : ι ↦ algebraMap ℝ (H →L[𝕜] H) r) =
      algebraMap ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) r := fun r ↦ by
    ext y j
    change ((algebraMap ℝ (H →L[𝕜] H) r) (y.ofLp j)) =
      ((algebraMap ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) r) y).ofLp j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← IsScalarTower.algebraMap_smul 𝕜 r (1 : H →L[𝕜] H),
      ← IsScalarTower.algebraMap_smul 𝕜 r (1 : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)),
      smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, PiLp.smul_apply]
  have hs : ∀ j, spectrum ℝ (T j) ⊆ spectrum ℝ (diagConst T) := fun j r hr hmem ↦ hr <| by
    classical
    obtain ⟨u, hu⟩ := hmem
    let incl : H →L[𝕜] PiLp 2 (fun _ : ι ↦ H) := colConst fun i ↦ if i = j then 1 else 0
    let pr : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] H := PiLp.proj 2 (fun _ : ι ↦ H) j
    have hu_eq : (u : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) =
        diagConst fun i ↦ algebraMap ℝ _ r - T i := by rw [hu, ← hdiag_alg r]; rfl
    let w : H →L[𝕜] H := pr ∘L (↑u⁻¹ : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) ∘L incl
    refine ⟨⟨algebraMap ℝ _ r - T j, w, ?_, ?_⟩, rfl⟩
    · ext v
      have h1 := congrArg (fun z : PiLp 2 (fun _ : ι ↦ H) ↦ z j)
        (DFunLike.congr_fun u.val_inv (incl v))
      simpa [w, pr, incl, colConst, diagConst, hu_eq, mul_def] using h1
    · ext v
      have hcomm : diagConst (fun i ↦ algebraMap ℝ _ r - T i) (incl v) =
          incl ((algebraMap ℝ _ r - T j) v) := by
        ext i; change (algebraMap ℝ _ r - T i) ((if i = j then (1 : H →L[𝕜] H) else 0) v) =
          (if i = j then (1 : H →L[𝕜] H) else 0) ((algebraMap ℝ _ r - T j) v)
        split_ifs with h; · subst h; rfl
        · simp
      let uinv : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H) := ↑u⁻¹
      have hincl : pr (incl v) = v := by simp [pr, incl, colConst]
      have h2 : (pr ∘L uinv ∘L (u : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) ∘L incl)
          v = v := by
        have h := congrArg (fun z : PiLp 2 (fun _ : ι ↦ H) ↦ z.ofLp j)
          (DFunLike.congr_fun u.inv_val (incl v))
        change (uinv ((u : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) (incl v))).ofLp j =
          (incl v).ofLp j at h
        change pr (uinv ((u : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) (incl v))) = v
        exact h.trans hincl
      change (pr ∘L uinv ∘L (u : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) ∘L incl)
        v = v at h2
      rw [hu_eq, comp_apply, comp_apply, comp_apply, hcomm] at h2
      exact h2
  have hdiag_sp : spectrum ℝ (diagConst T) ⊆ I := fun r hr ↦ by
    by_contra hnot
    have hu : ∀ i, IsUnit (algebraMap ℝ (H →L[𝕜] H) r - T i) := fun i ↦
      of_not_not fun hi ↦ hnot (hsp i hi)
    refine hr ⟨⟨diagConst (fun i ↦ algebraMap ℝ _ r - T i),
      diagConst (fun i ↦ ↑(hu i).unit⁻¹), ?_, ?_⟩, ?_⟩
    · ext y i; exact DFunLike.congr_fun (hu i).unit.val_inv (y i)
    · ext y i; exact DFunLike.congr_fun (hu i).unit.inv_val (y i)
    · rw [← hdiag_alg r]; rfl
  refine ⟨?_, hdiag_sp⟩
  have hdiag : IsSelfAdjoint (diagConst T) := isSelfAdjoint_diagConst hT
  set s := spectrum ℝ (diagConst T)
  let ψ : C(s, ℝ) →⋆ₐ[ℝ] (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) :=
    { toFun g := diagConst fun i ↦ cfcHomSuperset (hT i) (hs i) g
      map_one' := by ext y i; simp [diagConst]
      map_mul' g₁ g₂ := by ext y i; simp [diagConst, mul_def]
      map_zero' := by ext y i; simp [diagConst]
      map_add' g₁ g₂ := by ext y i; simp [diagConst]
      commutes' r := by simp only [AlgHomClass.commutes, hdiag_alg]
      map_star' g := by
        rw [star_eq_adjoint, adjoint_diagConst]; congr 1; funext i
        rw [← star_eq_adjoint, ← map_star] }
  have hcont : Continuous ψ := by
    rw [Metric.continuous_iff]; intro g ε hε
    have hc : ∀ i, ∀ᶠ g' in nhds g,
        ‖cfcHomSuperset (hT i) (hs i) g' - cfcHomSuperset (hT i) (hs i) g‖ <
          ε / (Fintype.card ι + 1) := fun i ↦ by
      have hball := (Metric.tendsto_nhds.mp ((cfcHomSuperset_continuous (hT i) (hs i)).tendsto g))
        (ε / (Fintype.card ι + 1)) (div_pos hε (by positivity))
      exact hball.mono fun g' h ↦ by simpa only [dist_eq_norm] using h
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr hc)
    refine ⟨δ, hδ, fun g' hg' ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : ψ g' - ψ g =
        diagConst fun i ↦ cfcHomSuperset (hT i) (hs i) g' - cfcHomSuperset (hT i) (hs i) g := rfl
    rw [hsub]
    calc ‖diagConst fun i ↦ cfcHomSuperset (hT i) (hs i) g' - cfcHomSuperset (hT i) (hs i) g‖
        ≤ ∑ i : ι, ‖cfcHomSuperset (hT i) (hs i) g' - cfcHomSuperset (hT i) (hs i) g‖ :=
          opNorm_diagConst_le _
      _ ≤ ∑ _i : ι, ε / (Fintype.card ι + 1) := Finset.sum_le_sum fun i _ ↦ (hb hg' i).le
      _ < ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
            div_lt_iff₀ (by positivity)]; linarith
  have hid : ψ (.restrict s (.id ℝ)) = diagConst T := by
    ext y i; change cfcHomSuperset (hT i) (hs i) (.restrict s (.id ℝ)) (y i) = T i (y i)
    rw [cfcHomSuperset_id]
  have heq := cfcHom_eq_of_continuous_of_map_id hdiag ψ hcont hid
  rw [cfc_apply f (diagConst T) hdiag (hfc.mono hdiag_sp), heq]
  ext y i
  change cfcHomSuperset (hT i) (hs i) _ (y i) = cfc f (T i) (y i)
  rw [cfc_apply f (T i) (hT i) (hfc.mono (hsp i))]; rfl

end PiLpDiagHelpers

/-- **Hansen–Pedersen Isometric Operator Jensen Inequality**: for continuous operator convex $f$
on convex $I \subseteq \mathbb{R}$, an isometry $V \colon K \to H$ ($V^* V = 1$), and self-adjoint
$X \in \mathcal{B}(H)$ with $\sigma_{\mathbb{R}}(X) \subseteq I$, $f(V^* X V) \le V^* f(X) V$. -/
theorem OperatorConvexOn.cfc_adjoint_comp_le_of_isometry {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn 𝕜 I f) (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) {V : K →L[𝕜] H} (hV : V.adjoint ∘L V = 1) {X : H →L[𝕜] H}
    (hX : IsSelfAdjoint X) (hspX : spectrum ℝ X ⊆ I) :
    cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V := by
  let P : H →L[𝕜] H := V ∘L V.adjoint
  let Q : H →L[𝕜] H := 1 - P
  let U : H →L[𝕜] H := P - Q
  have hPV : P ∘L V = V := by dsimp [P]; rw [comp_assoc, hV, one_def, comp_id]
  have hVP : V.adjoint ∘L P = V.adjoint := by dsimp [P]; rw [← comp_assoc, hV, one_def, id_comp]
  have hQV : Q ∘L V = 0 := by dsimp [Q]; rw [sub_comp, one_def, id_comp, hPV, sub_self]
  have hVQ : V.adjoint ∘L Q = 0 := by dsimp [Q]; rw [comp_sub, one_def, comp_id, hVP, sub_self]
  have hPP : P * P = P := by
    rw [mul_def]; dsimp [P]; rw [comp_assoc, ← comp_assoc V.adjoint, hV, one_def, id_comp]
  have hPQ : P * Q = 0 := by dsimp [Q]; rw [mul_sub, mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by dsimp [Q]; rw [sub_mul, one_mul, hPP, sub_self]
  have hQQ : Q * Q = Q := by
    dsimp [Q]; rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hPsa : IsSelfAdjoint P := by
    dsimp [P]; rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
  have hQsa : IsSelfAdjoint Q := (IsSelfAdjoint.one _).sub hPsa
  have hUsa : IsSelfAdjoint U := hPsa.sub hQsa
  have hUU : U ∘L U = 1 := by
    have hmul : (P - Q) * (P - Q) = P + Q := by
      rw [sub_mul, mul_sub]; nth_rw 2 [mul_sub]; rw [hPP, hPQ, hQP, hQQ]
      simp only [sub_zero, zero_sub, sub_neg_eq_add]
    rw [← mul_def]; change (P - Q) * (P - Q) = 1; rw [hmul]; dsimp [Q]; abel
  let eU : H ≃ₗᵢ[𝕜] H :=
    { toFun := U
      invFun := U
      left_inv := fun x ↦ DFunLike.congr_fun hUU x
      right_inv := fun x ↦ DFunLike.congr_fun hUU x
      map_add' := U.map_add
      map_smul' := U.map_smul
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖U x‖ ^ 2 = ‖x‖ ^ 2
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
        exact congrArg RCLike.re (by rw [← adjoint_inner_left, ← comp_apply, hUsa.adjoint_eq,
          hUU, one_apply_eq_self]) }
  have hpinch : ∀ S : H →L[𝕜] H,
      (2⁻¹ : ℝ) • (S + eU.conjStarAlgEquiv S) = P ∘L S ∘L P + Q ∘L S ∘L Q := fun S ↦ by
    have h1 : P + Q = 1 := by dsimp [Q]; abel
    have hS : S = (P + Q) * S * (P + Q) := by rw [h1, one_mul, mul_one]
    have hUS : eU.conjStarAlgEquiv S = (P - Q) * S * (P - Q) := rfl
    have hsum : S + eU.conjStarAlgEquiv S = (2 : ℝ) • (P ∘L S ∘L P + Q ∘L S ∘L Q) := by
      rw [two_smul, hUS]; nth_rw 1 [hS]
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_def]; abel
    rw [hsum, smul_smul]; norm_num
  have hmid := hf.cfc_midpoint_le hfc hX (hX.map eU.conjStarAlgEquiv) hspX
    ((spectrum_conjStarAlgEquiv eU X).trans_subset hspX)
  rw [cfc_conjStarAlgEquiv eU f X, hpinch X, hpinch (cfc f X)] at hmid
  have hconj := conj_adjoint_mono hmid V
  have hrhs : V.adjoint ∘L (P ∘L cfc f X ∘L P + Q ∘L cfc f X ∘L Q) ∘L V =
      V.adjoint ∘L cfc f X ∘L V := by
    have hlin : V.adjoint ∘L (P ∘L cfc f X ∘L P + Q ∘L cfc f X ∘L Q) ∘L V =
        (V.adjoint ∘L P) ∘L cfc f X ∘L (P ∘L V) + (V.adjoint ∘L Q) ∘L cfc f X ∘L (Q ∘L V) := by
      ext k; simp only [add_apply, comp_apply, map_add]
    rw [hlin, hVP, hPV, hVQ, hQV, comp_zero, zero_comp, add_zero]
  rw [hrhs] at hconj
  let N : Submodule 𝕜 H := LinearMap.ker V.adjoint.toLinearMap
  have : CompleteSpace N := (isClosed_singleton.preimage V.adjoint.continuous).completeSpace_coe
  let : Algebra ℝ (N →L[𝕜] N) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (N →L[𝕜] N) := realIsScalarTower
  let : Algebra ℝ (WithLp 2 (K × N) →L[𝕜] WithLp 2 (K × N)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (WithLp 2 (K × N) →L[𝕜] WithLp 2 (K × N)) := realIsScalarTower
  have hQmem : ∀ h : H, Q h ∈ N := fun h ↦ DFunLike.congr_fun hVQ h
  have hPz : ∀ z : N, P (z : H) = 0 := fun z ↦ by
    change V (V.adjoint (z : H)) = 0; rw [show V.adjoint (z : H) = 0 from z.2, map_zero]
  have hQz : ∀ z : N, Q (z : H) = (z : H) := fun z ↦ by
    dsimp [Q]; rw [sub_apply, one_apply_eq_self, hPz z, sub_zero]
  let wFwd : WithLp 2 (K × N) →L[𝕜] H :=
    V ∘L WithLp.fstL 2 𝕜 K N + N.subtypeL ∘L WithLp.sndL 2 𝕜 K N
  let wInv : H →L[𝕜] WithLp 2 (K × N) :=
    WithLp.inlL 2 𝕜 K N ∘L V.adjoint + WithLp.inrL 2 𝕜 K N ∘L Q.codRestrict N hQmem
  have hw_li : Function.LeftInverse wInv wFwd := fun p ↦ by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · have h1 : V.adjoint (V p.fst) = p.fst := by rw [← comp_apply, hV, one_apply_eq_self]
      have h2 : V.adjoint (N.subtypeL p.snd) = 0 := p.snd.2
      change (wInv (wFwd p)).ofLp.1 = p.fst
      rw [show wInv (wFwd p) = WithLp.inlL 2 𝕜 K N (V.adjoint (wFwd p)) +
            WithLp.inrL 2 𝕜 K N ((Q.codRestrict N hQmem) (wFwd p)) from rfl,
        WithLp.ofLp_add, Prod.fst_add, WithLp.inlL_apply, WithLp.inrL_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, add_zero, show wFwd p = V p.fst + N.subtypeL p.snd from rfl, map_add,
        h1, h2, add_zero]
    · apply Subtype.ext
      have h1 : Q (V p.fst) = 0 := by rw [← comp_apply, hQV, zero_apply]
      have h2 : Q (N.subtypeL p.snd) = (p.snd : H) := hQz p.snd
      change ((wInv (wFwd p)).ofLp.2 : H) = (p.snd : H)
      rw [show wInv (wFwd p) = WithLp.inlL 2 𝕜 K N (V.adjoint (wFwd p)) +
            WithLp.inrL 2 𝕜 K N ((Q.codRestrict N hQmem) (wFwd p)) from rfl,
        WithLp.ofLp_add, Prod.snd_add, WithLp.inlL_apply, WithLp.inrL_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, zero_add, coe_codRestrict_apply,
        show wFwd p = V p.fst + N.subtypeL p.snd from rfl, map_add, h1, h2, zero_add]
  have hw_ri : Function.RightInverse wInv wFwd := fun h ↦ by
    dsimp [wFwd, wInv]
    simp only [add_apply, comp_apply, map_add, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.inlL_apply, WithLp.inrL_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, add_zero,
      zero_add, Submodule.coe_subtypeL, Submodule.coe_subtype, coe_codRestrict_apply]
    exact show P h + (1 - P) h = h by simp
  let W : WithLp 2 (K × N) ≃ₗᵢ[𝕜] H :=
    { toFun := wFwd
      invFun := wInv
      left_inv := hw_li
      right_inv := hw_ri
      map_add' := wFwd.map_add
      map_smul' := wFwd.map_smul
      norm_map' := fun p ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have horth : ⟪V p.fst, (p.snd : H)⟫_𝕜 = 0 := by
          rw [← adjoint_inner_right, show V.adjoint (p.snd : H) = 0 from p.snd.2, inner_zero_right]
        have hVk : ‖V p.fst‖ ^ 2 = ‖p.fst‖ ^ 2 := by
          rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
            InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), ← adjoint_inner_right]
          exact congrArg RCLike.re (by rw [show V.adjoint (V p.fst) = (V.adjoint ∘L V) p.fst
            from rfl, hV, one_apply_eq_self])
        change ‖V p.fst + (p.snd : H)‖ ^ 2 = ‖p‖ ^ 2
        rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero, hVk,
          WithLp.prod_norm_sq_eq_of_L2]; rfl }
  have hNadj : ∀ h : H, N.subtypeL.adjoint h = ⟨Q h, hQmem h⟩ := fun h ↦ by
    apply ext_inner_right 𝕜; intro z; rw [adjoint_inner_left]
    change ⟪h, (z : H)⟫_𝕜 = ⟪Q h, (z : H)⟫_𝕜
    rw [← hQsa.adjoint_eq, adjoint_inner_left, hQz z]
  have hW_diag : W.symm.conjStarAlgEquiv (P ∘L X ∘L P + Q ∘L X ∘L Q) =
      blockOp (V.adjoint ∘L X ∘L V) 0 0 (N.subtypeL.adjoint ∘L X ∘L N.subtypeL) := by
    ext p; apply WithLp.ofLp_injective 2
    have hWp : W p = V p.fst + (p.snd : H) := rfl
    have hPW : P (W p) = V p.fst := by
      rw [hWp, map_add, show P (V p.fst) = (P ∘L V) p.fst from rfl, hPV, hPz p.snd, add_zero]
    have hQW : Q (W p) = (p.snd : H) := by
      rw [hWp, map_add, show Q (V p.fst) = (Q ∘L V) p.fst from rfl, hQV, zero_apply, hQz p.snd,
        zero_add]
    have hXP : P (X (P (W p))) = P (X (V p.fst)) := by rw [hPW]
    have hXQ : Q (X (Q (W p))) = Q (X (p.snd : H)) := by rw [hQW]
    have hsub : (P ∘L X ∘L P + Q ∘L X ∘L Q) (W p) = P (X (V p.fst)) + Q (X (p.snd : H)) := by
      change P (X (P (W p))) + Q (X (Q (W p))) = P (X (V p.fst)) + Q (X (p.snd : H))
      rw [hXP, hXQ]
    have hcalc : (W.symm.conjStarAlgEquiv (P ∘L X ∘L P + Q ∘L X ∘L Q) p).ofLp =
        (wInv (P (X (V p.fst)) + Q (X (p.snd : H)))).ofLp := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, LinearIsometryEquiv.symm_symm,
        comp_apply, comp_apply, show (W : WithLp 2 (K × N) →L[𝕜] H) p = W p from rfl, hsub]; rfl
    rw [hcalc]
    have h1 : (wInv (P (X (V p.fst)) + Q (X (p.snd : H)))).ofLp.1 =
        (V.adjoint ∘L X ∘L V) p.fst := by
      change V.adjoint (P (X (V p.fst)) + Q (X (p.snd : H))) + 0 = (V.adjoint ∘L X ∘L V) p.fst
      rw [add_zero, map_add, show V.adjoint (P _) = (V.adjoint ∘L P) _ from rfl, hVP,
        show V.adjoint (Q _) = (V.adjoint ∘L Q) _ from rfl, hVQ, zero_apply, add_zero]; rfl
    have h2 : (wInv (P (X (V p.fst)) + Q (X (p.snd : H)))).ofLp.2 =
        (N.subtypeL.adjoint ∘L X ∘L N.subtypeL) p.snd := by
      ext; change (0 : H) + Q (P (X (V p.fst)) + Q (X (p.snd : H))) =
        ((N.subtypeL.adjoint ∘L X ∘L N.subtypeL) p.snd : H)
      rw [zero_add, map_add, show Q (P _) = (Q * P) _ from rfl, hQP, zero_apply,
        show Q (Q _) = (Q * Q) _ from rfl, hQQ, zero_add, comp_apply, comp_apply, hNadj]; rfl
    exact Prod.ext (h1.trans (add_zero _).symm) (h2.trans (zero_add _).symm)
  have hVW : V = (W : WithLp 2 (K × N) →L[𝕜] H) ∘L WithLp.inlL 2 𝕜 K N := by
    ext k; change V k = V k + (0 : H); exact (add_zero _).symm
  have hVW_adj : V.adjoint = WithLp.fstL 2 𝕜 K N ∘L (W.symm : H →L[𝕜] WithLp 2 (K × N)) := by
    rw [hVW, adjoint_comp, WithLp.adjoint_inlL, LinearIsometryEquiv.adjoint_eq_symm]
  have hlhs : V.adjoint ∘L cfc f (P ∘L X ∘L P + Q ∘L X ∘L Q) ∘L V =
      cfc f (V.adjoint ∘L X ∘L V) := by
    have hcomp : V.adjoint ∘L cfc f (P ∘L X ∘L P + Q ∘L X ∘L Q) ∘L V =
        (W.symm.conjStarAlgEquiv (cfc f (P ∘L X ∘L P + Q ∘L X ∘L Q))).blockEntry11 := by
      rw [blockEntry11_def, LinearIsometryEquiv.conjStarAlgEquiv_apply,
        LinearIsometryEquiv.symm_symm, hVW_adj, hVW]; ext k; rfl
    rw [hcomp, ← cfc_conjStarAlgEquiv W.symm, hW_diag,
      cfc_blockOp_diag hfc (isSelfAdjoint_adjoint_comp_rclike V hX)
        (isSelfAdjoint_adjoint_comp_rclike N.subtypeL hX)
        (spectrum_adjoint_comp_subset_of_isometry hI hV hX hspX)
        (spectrum_adjoint_comp_subset_of_isometry hI (subtypeL_adjoint_comp_subtypeL N) hX hspX),
      blockEntry11_blockOp]
  rwa [hlhs] at hconj

/-- Concave isometric Hansen–Pedersen inequality: $V^* f(X) V \le f(V^* X V)$ for $V^* V = 1$. -/
theorem OperatorConcaveOn.le_cfc_adjoint_comp_of_isometry {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConcaveOn 𝕜 I f) (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) {V : K →L[𝕜] H} (hV : V.adjoint ∘L V = 1) {X : H →L[𝕜] H}
    (hX : IsSelfAdjoint X) (hspX : spectrum ℝ X ⊆ I) :
    V.adjoint ∘L cfc f X ∘L V ≤ cfc f (V.adjoint ∘L X ∘L V) := by
  simpa only [Pi.neg_def, cfc_neg, neg_comp, comp_neg, neg_le_neg_iff] using
    hf.neg.cfc_adjoint_comp_le_of_isometry hI hfc.neg hV hX hspX

/-- Finite Kraus sums $\sum_i A_i^* X_i A_i$ of self-adjoint operators are self-adjoint. -/
theorem isSelfAdjoint_sum_adjoint_comp {𝕜 H K ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : ι → K →L[𝕜] H) {X : ι → H →L[𝕜] H} (hX : ∀ i, IsSelfAdjoint (X i)) :
    IsSelfAdjoint (∑ i, (A i).adjoint ∘L X i ∘L A i) := by
  rw [isSelfAdjoint_iff', map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isSelfAdjoint_adjoint_comp_rclike (A i) (hX i)).adjoint_eq

/-- Unital Kraus combinations ($\sum_i A_i^* A_i = 1$) preserve spectral containment in convex
sets $I \subseteq \mathbb{R}$. -/
theorem spectrum_sum_adjoint_comp_subset {𝕜 H K ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} (hI : Convex ℝ I) {A : ι → K →L[𝕜] H} (hA : ∑ i, (A i).adjoint ∘L A i = 1)
    {X : ι → H →L[𝕜] H} (hX : ∀ i, IsSelfAdjoint (X i)) (hsp : ∀ i, spectrum ℝ (X i) ⊆ I) :
    spectrum ℝ (∑ i, (A i).adjoint ∘L X i ∘L A i) ⊆ I := by
  let : Algebra ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) :=
    realIsScalarTower
  obtain ⟨-, hspD⟩ := cfc_diagConst_and_spectrum (f := id) continuous_id.continuousOn hX hsp
  rw [← colConst_adjoint_comp_diagConst X A]
  exact spectrum_adjoint_comp_subset_of_isometry hI ((colConst_adjoint_comp_colConst A).trans hA)
    (isSelfAdjoint_diagConst hX) hspD

/-- **Hansen–Pedersen Unital Kraus Operator Jensen Inequality**: for continuous operator convex $f$
on convex $I$ and $\sum_i A_i^* A_i = 1$, $f(\sum_i A_i^* X_i A_i) \le \sum_i A_i^* f(X_i) A_i$. -/
theorem OperatorConvexOn.cfc_sum_adjoint_comp_le {𝕜 H K ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn 𝕜 I f) (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) {A : ι → K →L[𝕜] H} (hA : ∑ i, (A i).adjoint ∘L A i = 1)
    {X : ι → H →L[𝕜] H} (hX : ∀ i, IsSelfAdjoint (X i)) (hsp : ∀ i, spectrum ℝ (X i) ⊆ I) :
    cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤ ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i := by
  let : Algebra ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) :=
    realIsScalarTower
  obtain ⟨hcfcD, hspD⟩ := cfc_diagConst_and_spectrum hfc hX hsp
  rw [← colConst_adjoint_comp_diagConst X A,
    ← colConst_adjoint_comp_diagConst (fun i ↦ cfc f (X i)) A, ← hcfcD]
  exact hf.cfc_adjoint_comp_le_of_isometry hI hfc ((colConst_adjoint_comp_colConst A).trans hA)
    (isSelfAdjoint_diagConst hX) hspD

/-- Concave unital Kraus operator Jensen inequality for $\sum_i A_i^* A_i = 1$. -/
theorem OperatorConcaveOn.le_cfc_sum_adjoint_comp {𝕜 H K ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConcaveOn 𝕜 I f) (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) {A : ι → K →L[𝕜] H} (hA : ∑ i, (A i).adjoint ∘L A i = 1)
    {X : ι → H →L[𝕜] H} (hX : ∀ i, IsSelfAdjoint (X i)) (hsp : ∀ i, spectrum ℝ (X i) ⊆ I) :
    ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i ≤ cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) := by
  simpa only [Pi.neg_def, cfc_neg, neg_comp, comp_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    using hf.neg.cfc_sum_adjoint_comp_le hI hfc.neg hA hX hsp

private lemma two_scalar_kraus_eq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let W : Fin 2 → H →L[𝕜] H :=
      ![algebraMap ℝ 𝕜 (Real.sqrt (1 - v)) • (1 : H →L[𝕜] H),
        algebraMap ℝ 𝕜 (Real.sqrt v) • (1 : H →L[𝕜] H)]
    ∑ i, (W i).adjoint ∘L W i = 1 ∧
      ∀ Y₀ Y₁ : H →L[𝕜] H,
        ∑ i, (W i).adjoint ∘L (![Y₀, Y₁] i) ∘L W i = (1 - v) • Y₀ + v • Y₁ := by
  intro W
  have hsq : ∀ {w : ℝ}, 0 ≤ w → ∀ Z : H →L[𝕜] H,
      (algebraMap ℝ 𝕜 (Real.sqrt w) • (1 : H →L[𝕜] H)).adjoint ∘L Z ∘L
        (algebraMap ℝ 𝕜 (Real.sqrt w) • (1 : H →L[𝕜] H)) = w • Z := fun {w} hw Z ↦ by
    rw [map_smulₛₗ, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, ← RCLike.algebraMap_eq_ofReal,
      adjoint_one, smul_comp, comp_smul, one_def, id_comp, comp_id, smul_smul, ← map_mul,
      Real.mul_self_sqrt hw, IsScalarTower.algebraMap_smul]
  refine ⟨?_, fun Y₀ Y₁ ↦ ?_⟩
  · rw [Fin.sum_univ_two]
    have h0 := hsq (sub_nonneg.mpr hv1) 1
    have h1 := hsq hv0 1
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomp : ∀ K₀ : H →L[𝕜] H, K₀.adjoint ∘L K₀ = K₀.adjoint ∘L (1 : H →L[𝕜] H) ∘L K₀ :=
      fun _ ↦ by rw [one_def, id_comp]
    rw [hcomp, hcomp, h0, h1, ← add_smul, sub_add_cancel, one_smul]
  · rw [Fin.sum_univ_two]
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one,
      hsq (sub_nonneg.mpr hv1) Y₀, hsq hv0 Y₁]

/-- Operator convexity extends from midpoints to arbitrary convex combinations $(1 - v) A + v B$
($v \in [0, 1]$) on any complete Hilbert space over `𝕜`. -/
theorem OperatorConvexOn.cfc_convex_combo_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn 𝕜 I f)
    (hI : Convex ℝ I) (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    cfc f ((1 - v) • A + v • B) ≤ (1 - v) • cfc f A + v • cfc f B := by
  obtain ⟨hW, hY⟩ := two_scalar_kraus_eq (𝕜 := 𝕜) (H := H) hv0 hv1
  have hstep := hf.cfc_sum_adjoint_comp_le hI hfc hW (X := ![A, B])
    (Fin.forall_fin_two.mpr ⟨hA, hB⟩) (Fin.forall_fin_two.mpr ⟨hspA, hspB⟩)
  have hrhs : (∑ i : Fin 2,
      (![algebraMap ℝ 𝕜 (Real.sqrt (1 - v)) • (1 : H →L[𝕜] H),
        algebraMap ℝ 𝕜 (Real.sqrt v) • (1 : H →L[𝕜] H)] i).adjoint ∘L cfc f (![A, B] i) ∘L
      ![algebraMap ℝ 𝕜 (Real.sqrt (1 - v)) • (1 : H →L[𝕜] H),
        algebraMap ℝ 𝕜 (Real.sqrt v) • (1 : H →L[𝕜] H)] i) =
      (1 - v) • cfc f A + v • cfc f B := by
    rw [← hY (cfc f A) (cfc f B)]
    exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
  rwa [hY A B, hrhs] at hstep

/-- Operator concavity extends from midpoints to arbitrary convex combinations $(1 - v) A + v B$
($v \in [0, 1]$) on any complete Hilbert space over `𝕜`. -/
theorem OperatorConcaveOn.le_cfc_convex_combo {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConcaveOn 𝕜 I f)
    (hI : Convex ℝ I) (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - v) • cfc f A + v • cfc f B ≤ cfc f ((1 - v) • A + v • B) := by
  simpa only [Pi.neg_def, cfc_neg, smul_neg, ← neg_add, neg_le_neg_iff] using
    hf.neg.cfc_convex_combo_le hI hfc.neg hA hB hspA hspB hv0 hv1

private lemma cfc_midpoint_le_of_euclidean_isometry {𝕜 K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] [FiniteDimensional 𝕜 K]
    [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] {I : Set ℝ} {f : ℝ → ℝ}
    (hfc : ContinuousOn f I)
    (hiso : ∀ (d m : ℕ) (X : EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m))
      (V : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin m)),
      V.adjoint ∘L V = 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
        cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V)
    {A B : K →L[𝕜] K} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B) := by
  let M := WithLp 2 (K × K)
  let : Algebra ℝ (M →L[𝕜] M) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (M →L[𝕜] M) := realIsScalarTower
  let c : 𝕜 := algebraMap ℝ 𝕜 (Real.sqrt 2)⁻¹
  have hc_conj : starRingEnd 𝕜 c = c := by
    simp [c, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have hc_sq : c * c = algebraMap ℝ 𝕜 2⁻¹ := by
    dsimp [c]; rw [← map_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  let V : K →L[𝕜] M := c • (WithLp.inlL 2 𝕜 K K + WithLp.inrL 2 𝕜 K K)
  have hVadj : V.adjoint = c • (WithLp.fstL 2 𝕜 K K + WithLp.sndL 2 𝕜 K K) := by
    dsimp [V]; rw [map_smulₛₗ, hc_conj, map_add, WithLp.adjoint_inlL, WithLp.adjoint_inrL]
  have hVV : V.adjoint ∘L V = 1 := by
    rw [hVadj]; ext1 k; dsimp only [V]
    simp only [comp_apply, smul_apply, add_apply, map_smul, map_add, one_apply_eq_self]
    rw [show WithLp.fstL 2 𝕜 K K ((WithLp.inlL 2 𝕜 K K) k) = k from rfl,
      show WithLp.fstL 2 𝕜 K K ((WithLp.inrL 2 𝕜 K K) k) = 0 from rfl,
      show WithLp.sndL 2 𝕜 K K ((WithLp.inlL 2 𝕜 K K) k) = 0 from rfl,
      show WithLp.sndL 2 𝕜 K K ((WithLp.inrL 2 𝕜 K K) k) = k from rfl,
      add_zero, zero_add, ← smul_add, smul_smul, hc_sq, ← two_smul 𝕜 k, smul_smul,
      ← map_ofNat (algebraMap ℝ 𝕜) 2, ← map_mul]
    norm_num
  have hcomp_diag : ∀ S T : K →L[𝕜] K,
      V.adjoint ∘L blockOp S 0 0 T ∘L V = (2⁻¹ : ℝ) • (S + T) := fun S T ↦ by
    rw [hVadj, ← IsScalarTower.algebraMap_smul 𝕜 (2⁻¹ : ℝ) (S + T)]; ext1 k; dsimp only [V]
    simp only [comp_apply, smul_apply, add_apply, map_smul, map_add]
    rw [show WithLp.fstL 2 𝕜 K K ((S.blockOp 0 0 T) ((WithLp.inlL 2 𝕜 K K) k)) = S k from by
        simp [blockOp_apply, WithLp.inlL_apply],
      show WithLp.fstL 2 𝕜 K K ((S.blockOp 0 0 T) ((WithLp.inrL 2 𝕜 K K) k)) = 0 from by
        simp [blockOp_apply, WithLp.inrL_apply],
      show WithLp.sndL 2 𝕜 K K ((S.blockOp 0 0 T) ((WithLp.inlL 2 𝕜 K K) k)) = 0 from by
        simp [blockOp_apply, WithLp.inlL_apply],
      show WithLp.sndL 2 𝕜 K K ((S.blockOp 0 0 T) ((WithLp.inrL 2 𝕜 K K) k)) = T k from by
        simp [blockOp_apply, WithLp.inrL_apply],
      add_zero, zero_add, ← smul_add, smul_smul, hc_sq]
  obtain ⟨dK, ⟨eK⟩⟩ : ∃ dK : ℕ, Nonempty (K ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin dK)) :=
    ⟨Module.finrank 𝕜 K, ⟨(stdOrthonormalBasis 𝕜 K).repr⟩⟩
  obtain ⟨mM, ⟨eM⟩⟩ : ∃ mM : ℕ, Nonempty (M ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin mM)) :=
    ⟨Module.finrank 𝕜 M, ⟨(stdOrthonormalBasis 𝕜 M).repr⟩⟩
  let X_E := eM.conjStarAlgEquiv (blockOp A 0 0 B)
  let V_E : EuclideanSpace 𝕜 (Fin dK) →L[𝕜] EuclideanSpace 𝕜 (Fin mM) :=
    eM.toLinearIsometry.toContinuousLinearMap ∘L V ∘L
      eK.symm.toLinearIsometry.toContinuousLinearMap
  have hVE_adj : V_E.adjoint =
      eK.toLinearIsometry.toContinuousLinearMap ∘L V.adjoint ∘L
        eM.symm.toLinearIsometry.toContinuousLinearMap := by
    dsimp [V_E]
    rw [adjoint_comp, adjoint_comp, adjoint_coe_lie, adjoint_coe_lie,
      LinearIsometryEquiv.symm_symm, comp_assoc]
  have hVE_iso : V_E.adjoint ∘L V_E = 1 := by
    rw [hVE_adj]; ext1 u
    have h1 := congrArg eK (DFunLike.congr_fun hVV (eK.symm u))
    change eK (V.adjoint (eM.symm (eM (V (eK.symm u))))) = u
    rw [eM.symm_apply_apply]
    simpa only [comp_apply, one_apply_eq_self, eK.apply_symm_apply] using h1
  have hsaM : IsSelfAdjoint (blockOp A 0 0 B) :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hA, hB, by simp⟩
  have hspM : spectrum ℝ (blockOp A 0 0 B) ⊆ I :=
    (spectrum_blockOp_diag_eq A B).trans_subset (Set.union_subset hspA hspB)
  have hstep := hiso dK mM X_E V_E hVE_iso (isSelfAdjoint_conjStarAlgEquiv eM hsaM)
    ((spectrum_conjStarAlgEquiv eM _).trans_subset hspM)
  have hconj_eq : ∀ Z : M →L[𝕜] M,
      V_E.adjoint ∘L eM.conjStarAlgEquiv Z ∘L V_E =
        eK.conjStarAlgEquiv (V.adjoint ∘L Z ∘L V) := fun Z ↦ by
    rw [hVE_adj]; ext1 u
    change eK (V.adjoint (eM.symm (eM (Z (eM.symm (eM (V (eK.symm u)))))))) =
      eK (V.adjoint (Z (V (eK.symm u))))
    rw [eM.symm_apply_apply, eM.symm_apply_apply]
  rw [hconj_eq, cfc_conjStarAlgEquiv eM, hconj_eq, cfc_blockOp_diag hfc hA hB hspA hspB,
    hcomp_diag A B, hcomp_diag (cfc f A) (cfc f B), cfc_conjStarAlgEquiv eK,
    conjStarAlgEquiv_le_iff eK] at hstep
  exact hstep

private lemma operatorConvexOn_of_euclidean_isometry {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ}
    {f : ℝ → ℝ} (hI : Convex ℝ I) (hfc : ContinuousOn f I)
    (hiso : ∀ (d m : ℕ) (X : EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m))
      (V : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin m)),
      V.adjoint ∘L V = 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
        cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V) :
    OperatorConvexOn 𝕜 I f :=
  (operatorConvexOn_iff_midpoint hI hfc).mpr fun _ _ _ hA hB hspA hspB ↦
    cfc_midpoint_le_of_euclidean_isometry hfc hiso hA hB hspA hspB

universe u in
/-- **Hansen–Pedersen Five-Way Unital Equivalence Theorem**: equivalence of midpoint operator
convexity, same-space unital Kraus Jensen, two-space unital Kraus Jensen, arbitrary-Hilbert-space
isometric Jensen, and Euclidean-space isometric Jensen. -/
theorem operatorConvexOn_tfae {𝕜 : Type u} [RCLike 𝕜] {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hfc : ContinuousOn f I) :
    List.TFAE
      [OperatorConvexOn 𝕜 I f,
        ∀ (n : ℕ), 1 ≤ n → ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
          [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          (X A : Fin n → H →L[𝕜] H),
          ∑ i, (A i).adjoint ∘L A i = 1 → (∀ i, IsSelfAdjoint (X i)) →
            (∀ i, spectrum ℝ (X i) ⊆ I) →
              cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤
                ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i,
        ∀ (n : ℕ), 1 ≤ n → ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
          [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
          [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
          (X : Fin n → H →L[𝕜] H) (A : Fin n → K →L[𝕜] H),
          ∑ i, (A i).adjoint ∘L A i = 1 → (∀ i, IsSelfAdjoint (X i)) →
            (∀ i, spectrum ℝ (X i) ⊆ I) →
              cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤
                ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i,
        ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
          [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
          [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
          (X : H →L[𝕜] H) (V : K →L[𝕜] H),
          V.adjoint ∘L V = 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
            cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V,
        ∀ (d m : ℕ) (X : EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m))
          (V : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin m)),
          V.adjoint ∘L V = 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
            cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V] := by
  tfae_have 1 → 3 := fun hf n _ H K _ _ _ _ _ _ _ _ _ _ X A hA hX hsp ↦
    hf.cfc_sum_adjoint_comp_le hI hfc hA hX hsp
  tfae_have 3 → 2 := fun h n hn H _ _ _ _ _ X A hA hX hsp ↦ h n hn X A hA hX hsp
  tfae_have 2 → 1 := by
    intro h; rw [operatorConvexOn_iff_midpoint hI hfc]; intro d A B hA hB hspA hspB
    obtain ⟨hW, hY⟩ := two_scalar_kraus_eq (𝕜 := 𝕜) (H := EuclideanSpace 𝕜 (Fin d))
      (v := 2⁻¹) (by norm_num) (by norm_num)
    have hstep := h 2 (by norm_num) ![A, B] _ hW
      (Fin.forall_fin_two.mpr ⟨hA, hB⟩) (Fin.forall_fin_two.mpr ⟨hspA, hspB⟩)
    have hrhs : (∑ i : Fin 2,
        (![algebraMap ℝ 𝕜 (Real.sqrt (1 - 2⁻¹)) •
            (1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
          algebraMap ℝ 𝕜 (Real.sqrt 2⁻¹) •
            (1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))] i).adjoint ∘L
          cfc f (![A, B] i) ∘L
        ![algebraMap ℝ 𝕜 (Real.sqrt (1 - 2⁻¹)) •
            (1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
          algebraMap ℝ 𝕜 (Real.sqrt 2⁻¹) •
            (1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))] i) =
        (1 - (2⁻¹ : ℝ)) • cfc f A + (2⁻¹ : ℝ) • cfc f B := by
      rw [← hY (cfc f A) (cfc f B)]
      exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
    have h12 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    rw [hY A B, hrhs, h12, ← smul_add (2⁻¹ : ℝ)] at hstep
    exact hstep.trans_eq (smul_add (2⁻¹ : ℝ) (cfc f A) (cfc f B)).symm
  tfae_have 3 → 4 := fun h H K _ _ _ _ _ _ _ _ _ _ X V hV hX hsp ↦ by
    simpa only [Fin.sum_univ_one] using
      h 1 le_rfl (fun _ ↦ X) (fun _ ↦ V) (by simpa only [Fin.sum_univ_one] using hV)
        (fun _ ↦ hX) (fun _ ↦ hsp)
  tfae_have 4 → 5 := fun h d m X V hV hX hsp ↦ h X V hV hX hsp
  tfae_have 5 → 1 := fun h ↦ operatorConvexOn_of_euclidean_isometry hI hfc h
  tfae_finish

universe u in
/-- Characterization of `OperatorConvexOn` via arbitrary-Hilbert-space isometries $V^* V = 1$. -/
theorem operatorConvexOn_iff_forall_isometry {𝕜 : Type u} [RCLike 𝕜] {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hfc : ContinuousOn f I) :
    OperatorConvexOn 𝕜 I f ↔
      ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
        [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
        [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
        [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
        (X : H →L[𝕜] H) (V : K →L[𝕜] H),
        V.adjoint ∘L V = 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
          cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V :=
  (operatorConvexOn_tfae hI hfc).out 1 4

universe u in
/-- Characterization of `OperatorConvexOn` via unital Kraus families $\sum_i A_i^* A_i = 1$. -/
theorem operatorConvexOn_iff_forall_kraus {𝕜 : Type u} [RCLike 𝕜] {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hfc : ContinuousOn f I) :
    OperatorConvexOn 𝕜 I f ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
        [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
        [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
        (X : Fin n → H →L[𝕜] H) (A : Fin n → K →L[𝕜] H),
        ∑ i, (A i).adjoint ∘L A i = 1 → (∀ i, IsSelfAdjoint (X i)) →
          (∀ i, spectrum ℝ (X i) ⊆ I) →
            cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤
              ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i :=
  (operatorConvexOn_tfae hI hfc).out 1 3

universe u in
/-- Equivalence between arbitrary-universe complex operator convexity `IsOperatorConvexOn.{u} I f`
and `ContinuousOn f I ∧ OperatorConvexOn ℂ I f` on any convex set $I \subseteq \mathbb{R}$. -/
theorem isOperatorConvexOn_iff_operatorConvexOn {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) :
    IsOperatorConvexOn.{u} I f ↔ ContinuousOn f I ∧ OperatorConvexOn ℂ I f := by
  refine ⟨fun hf ↦ ⟨hf.continuousOn,
      (operatorConvexOn_iff_midpoint hI hf.continuousOn).mpr fun d A B hA hB hspA hspB ↦ ?_⟩,
    fun ⟨hfc, hf⟩ ↦ isOperatorConvexOn_iff.mpr ⟨hfc, fun E _ _ _ A B hA hB hsA hsB v hv0 hv1 ↦
      hf.cfc_convex_combo_le hI hfc hA hB hsA hsB hv0.le hv1.le⟩⟩
  let Eu : Type u := PiLp 2 (fun _ : ULift.{u} (Fin d) ↦ ℂ)
  let e : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] Eu :=
    { toFun x := WithLp.toLp 2 (fun i : ULift.{u} (Fin d) ↦ x.ofLp i.down)
      invFun y := WithLp.toLp 2 (fun j : Fin d ↦ y.ofLp (ULift.up j))
      left_inv x := rfl
      right_inv y := rfl
      map_add' x y := rfl
      map_smul' c x := rfl
      norm_map' x := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Equiv.ulift.sum_comp (fun j : Fin d ↦ ‖x.ofLp j‖ ^ 2) }
  have hconj_smul : ∀ (r : ℝ) (Z : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      e.conjStarAlgEquiv (r • Z) = r • e.conjStarAlgEquiv Z := fun r Z ↦ by
    rw [← IsScalarTower.algebraMap_smul ℂ r Z,
      ← IsScalarTower.algebraMap_smul ℂ r (e.conjStarAlgEquiv Z), map_smul]
  have hstep := hf.apply_le (isSelfAdjoint_conjStarAlgEquiv e hA)
    (isSelfAdjoint_conjStarAlgEquiv e hB)
    ((spectrum_conjStarAlgEquiv e A).trans_subset hspA)
    ((spectrum_conjStarAlgEquiv e B).trans_subset hspB) (v := 2⁻¹) (by norm_num) (by norm_num)
  have h12 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [h12, ← smul_add, ← smul_add, cfc_conjStarAlgEquiv e f A, cfc_conjStarAlgEquiv e f B,
    ← map_add, ← map_add, ← hconj_smul, ← hconj_smul, cfc_conjStarAlgEquiv e,
    conjStarAlgEquiv_le_iff e] at hstep
  exact hstep
end UnitalJensen

/-! ### Contractive Hansen–Pedersen theorem and six-way equivalence -/

section ContractiveJensen

private lemma single_contraction_dilation {𝕜 P K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup P] [InnerProductSpace 𝕜 P] [CompleteSpace P] [Algebra ℝ (P →L[𝕜] P)]
    [IsScalarTower ℝ 𝕜 (P →L[𝕜] P)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    [Algebra ℝ (WithLp 2 (P × K) →L[𝕜] WithLp 2 (P × K))]
    [IsScalarTower ℝ 𝕜 (WithLp 2 (P × K) →L[𝕜] WithLp 2 (P × K))]
    {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) {C : K →L[𝕜] P} {B : K →L[𝕜] K}
    (hBB : B.adjoint ∘L B = 1 - C.adjoint ∘L C)
    {Y : P →L[𝕜] P} (hY : IsSelfAdjoint Y) (hspY : spectrum ℝ Y ⊆ I) :
    let V : K →L[𝕜] WithLp 2 (P × K) :=
      WithLp.inlL 2 𝕜 P K ∘L C + WithLp.inrL 2 𝕜 P K ∘L B
    let Xtilde : WithLp 2 (P × K) →L[𝕜] WithLp 2 (P × K) := blockOp Y 0 0 0
    V.adjoint ∘L V = 1 ∧ IsSelfAdjoint Xtilde ∧ spectrum ℝ Xtilde ⊆ I ∧
      V.adjoint ∘L Xtilde ∘L V = C.adjoint ∘L Y ∘L C ∧
      ∀ g : ℝ → ℝ, ContinuousOn g I →
        V.adjoint ∘L cfc g Xtilde ∘L V =
          C.adjoint ∘L cfc g Y ∘L C + B.adjoint ∘L cfc g (0 : K →L[𝕜] K) ∘L B := by
  intro V Xtilde
  have hVadj : V.adjoint =
      C.adjoint ∘L WithLp.fstL 2 𝕜 P K + B.adjoint ∘L WithLp.sndL 2 𝕜 P K := by
    dsimp [V]; rw [map_add, adjoint_comp, adjoint_comp, WithLp.adjoint_inlL, WithLp.adjoint_inrL]
  have hVV : V.adjoint ∘L V = 1 := by
    rw [hVadj]
    have hexp : (C.adjoint ∘L WithLp.fstL 2 𝕜 P K + B.adjoint ∘L WithLp.sndL 2 𝕜 P K) ∘L
        (WithLp.inlL 2 𝕜 P K ∘L C + WithLp.inrL 2 𝕜 P K ∘L B) =
        C.adjoint ∘L C + B.adjoint ∘L B := by
      ext k; simp only [add_apply, comp_apply, map_add, WithLp.fstL_apply, WithLp.sndL_apply,
        WithLp.inlL_apply, WithLp.inrL_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, add_zero,
        zero_add]
    rw [hexp, hBB, add_sub_cancel]
  have hsp0K : spectrum ℝ (0 : K →L[𝕜] K) ⊆ I :=
    spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0)
  have hXsa : IsSelfAdjoint Xtilde :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hY, IsSelfAdjoint.zero _, by simp⟩
  have hXsp : spectrum ℝ Xtilde ⊆ I :=
    (spectrum_blockOp_diag_eq _ _).trans_subset (Set.union_subset hspY hsp0K)
  have hconj_block : ∀ (S : P →L[𝕜] P) (T : K →L[𝕜] K),
      V.adjoint ∘L blockOp S 0 0 T ∘L V = C.adjoint ∘L S ∘L C + B.adjoint ∘L T ∘L B := fun S T ↦ by
    rw [hVadj]; ext k
    simp only [V, add_apply, comp_apply, map_add, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.inlL_apply, WithLp.inrL_apply, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      zero_apply, map_zero, add_zero, zero_add]
  refine ⟨hVV, hXsa, hXsp, ?_, fun g hgc ↦ ?_⟩
  · rw [hconj_block, zero_comp, comp_zero, add_zero]
  · rw [cfc_blockOp_diag hgc hY (IsSelfAdjoint.zero _) hspY hsp0K, hconj_block]

private lemma sqrt_one_sub_adjoint_comp {𝕜 P K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup P] [InnerProductSpace 𝕜 P] [CompleteSpace P]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {C : K →L[𝕜] P} (hC : C.adjoint ∘L C ≤ 1) :
    (CFC.sqrt (1 - C.adjoint ∘L C)).adjoint ∘L CFC.sqrt (1 - C.adjoint ∘L C) =
      1 - C.adjoint ∘L C := by
  have h0 : 0 ≤ CFC.sqrt (1 - C.adjoint ∘L C) := CFC.sqrt_nonneg _
  rw [(nonneg_iff_isPositive.mp h0).isSelfAdjoint.adjoint_eq, ← mul_def,
    CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hC)]

private lemma spectrum_adjoint_comp_subset_of_contraction {𝕜 P K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup P] [InnerProductSpace 𝕜 P] [CompleteSpace P] [Algebra ℝ (P →L[𝕜] P)]
    [IsScalarTower ℝ 𝕜 (P →L[𝕜] P)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {C : K →L[𝕜] P} (hC : C.adjoint ∘L C ≤ 1)
    {Y : P →L[𝕜] P} (hY : IsSelfAdjoint Y) (hspY : spectrum ℝ Y ⊆ I) :
    spectrum ℝ (C.adjoint ∘L Y ∘L C) ⊆ I := by
  let : Algebra ℝ (WithLp 2 (P × K) →L[𝕜] WithLp 2 (P × K)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (WithLp 2 (P × K) →L[𝕜] WithLp 2 (P × K)) := realIsScalarTower
  obtain ⟨hV, hXsa, hXsp, hsum, -⟩ :=
    single_contraction_dilation h0 (sqrt_one_sub_adjoint_comp hC) hY hspY
  exact hsum ▸ spectrum_adjoint_comp_subset_of_isometry hI hV hXsa hXsp

/-- Single-contraction Hansen–Pedersen inequality: $f(A^* X A) \le A^* f(X) A$ for $A^* A \le 1$,
$0 \in I$, and $f(0) \le 0$. -/
theorem OperatorConvexOn.cfc_adjoint_comp_le_of_contraction {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn 𝕜 I f) (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hfc : ContinuousOn f I) (hf0 : f 0 ≤ 0) {A : K →L[𝕜] H} (hA : A.adjoint ∘L A ≤ 1)
    {X : H →L[𝕜] H} (hX : IsSelfAdjoint X) (hspX : spectrum ℝ X ⊆ I) :
    cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A := by
  let : Algebra ℝ (WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K)) := realIsScalarTower
  obtain ⟨hV, hXsa, hXsp, hsum, hcfc⟩ :=
    single_contraction_dilation h0 (sqrt_one_sub_adjoint_comp hA) hX hspX
  have hdil := hf.cfc_adjoint_comp_le_of_isometry hI hfc hV hXsa hXsp
  rw [hsum, hcfc f hfc] at hdil
  have h0le : cfc f (0 : K →L[𝕜] K) ≤ 0 :=
    cfc_nonpos f 0 fun t ht ↦ (Set.mem_singleton_iff.mp (spectrum_zero_subset ht)) ▸ hf0
  have hB0 : (CFC.sqrt (1 - A.adjoint ∘L A)).adjoint ∘L cfc f (0 : K →L[𝕜] K) ∘L
      CFC.sqrt (1 - A.adjoint ∘L A) ≤ 0 := by
    simpa only [comp_zero, zero_comp] using conj_adjoint_mono h0le _
  exact hdil.trans (add_le_of_nonpos_right hB0)

/-- Contractive Kraus combinations ($\sum_i A_i^* A_i \le 1$) preserve spectral containment in
convex sets $I \subseteq \mathbb{R}$ containing $0$. -/
theorem spectrum_sum_adjoint_comp_subset_of_le_one {𝕜 H K ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {A : ι → K →L[𝕜] H}
    (hA : ∑ i, (A i).adjoint ∘L A i ≤ 1) {X : ι → H →L[𝕜] H} (hX : ∀ i, IsSelfAdjoint (X i))
    (hsp : ∀ i, spectrum ℝ (X i) ⊆ I) :
    spectrum ℝ (∑ i, (A i).adjoint ∘L X i ∘L A i) ⊆ I := by
  let : Algebra ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) :=
    realIsScalarTower
  obtain ⟨-, hspD⟩ := cfc_diagConst_and_spectrum (f := id) continuous_id.continuousOn hX hsp
  rw [← colConst_adjoint_comp_diagConst X A]
  exact spectrum_adjoint_comp_subset_of_contraction hI h0
    ((colConst_adjoint_comp_colConst A).trans_le hA) (isSelfAdjoint_diagConst hX) hspD

/-- **Contractive Hansen–Pedersen Operator Jensen Inequality**: if $0 \in I$, $f$ is continuous
and operator convex on convex $I$, $f(0) \le 0$, and $\sum_i A_i^* A_i \le 1$, then
$f(\sum_i A_i^* X_i A_i) \le \sum_i A_i^* f(X_i) A_i$. -/
theorem OperatorConvexOn.cfc_sum_adjoint_comp_le_of_le_one {𝕜 H K ι : Type*} [RCLike 𝕜]
    [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn 𝕜 I f) (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hfc : ContinuousOn f I) (hf0 : f 0 ≤ 0) {A : ι → K →L[𝕜] H}
    (hA : ∑ i, (A i).adjoint ∘L A i ≤ 1) {X : ι → H →L[𝕜] H} (hX : ∀ i, IsSelfAdjoint (X i))
    (hsp : ∀ i, spectrum ℝ (X i) ⊆ I) :
    cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤ ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i := by
  let : Algebra ℝ (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H)) :=
    realIsScalarTower
  obtain ⟨hcfcD, hspD⟩ := cfc_diagConst_and_spectrum hfc hX hsp
  rw [← colConst_adjoint_comp_diagConst X A,
    ← colConst_adjoint_comp_diagConst (fun i ↦ cfc f (X i)) A, ← hcfcD]
  exact hf.cfc_adjoint_comp_le_of_contraction hI h0 hfc hf0
    ((colConst_adjoint_comp_colConst A).trans_le hA) (isSelfAdjoint_diagConst hX) hspD

/-- Operator-norm form of the contractive Hansen–Pedersen inequality for $\|A\| \le 1$. -/
theorem OperatorConvexOn.cfc_adjoint_comp_le_of_opNorm_le_one {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn 𝕜 I f) (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hfc : ContinuousOn f I) (hf0 : f 0 ≤ 0) {A : K →L[𝕜] H} (hA : ‖A‖ ≤ 1)
    {X : H →L[𝕜] H} (hX : IsSelfAdjoint X) (hspX : spectrum ℝ X ⊆ I) :
    cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A := by
  refine hf.cfc_adjoint_comp_le_of_contraction hI h0 hfc hf0 ?_ hX hspX
  rw [le_iff_re_inner_le_rclike (isPositive_adjoint_comp_self A).isSelfAdjoint
    (IsSelfAdjoint.one _)]
  intro k; rw [comp_apply, adjoint_inner_left, one_apply_eq_self, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((A.le_opNorm k).trans (by nlinarith [norm_nonneg k])) 2

private lemma cfc_isometry_le_of_euclidean_contraction_aux {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁] [FiniteDimensional 𝕜 E₁]
    [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] [FiniteDimensional 𝕜 E₂]
    [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]
    [Algebra ℝ (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    [IsScalarTower ℝ 𝕜 (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂))]
    {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hfc : ContinuousOn f I)
    (h : ∀ (d : ℕ) (X A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      A.adjoint ∘L A ≤ 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
        cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A)
    {X : E₂ →L[𝕜] E₂} {V : E₁ →L[𝕜] E₂} (hV : V.adjoint ∘L V = 1)
    (hX : IsSelfAdjoint X) (hsp : spectrum ℝ X ⊆ I) :
    cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V := by
  let M := WithLp 2 (E₁ × E₂)
  let Xtilde : M →L[𝕜] M := blockOp 0 0 0 X
  let Atilde : M →L[𝕜] M := blockOp 0 0 V 0
  have hAtilde_adj : Atilde.adjoint = blockOp 0 V.adjoint 0 0 := by
    dsimp [Atilde]; rw [adjoint_blockOp, map_zero, map_zero, map_zero]
  have hAtilde_le : Atilde.adjoint ∘L Atilde ≤ 1 := by
    rw [hAtilde_adj]; dsimp [Atilde]; rw [← mul_def, blockOp_mul_blockOp]
    simp only [comp_zero, zero_comp, add_zero, zero_add, hV]
    rw [le_iff_re_inner_le_rclike
      (isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.one _, IsSelfAdjoint.zero _, by simp⟩)
      (IsSelfAdjoint.one _)]
    intro p
    rw [one_apply_eq_self, ← inner_conj_symm, RCLike.conj_re, inner_blockOp_apply,
      WithLp.prod_inner_apply]
    simp only [one_apply_eq_self, zero_apply, inner_zero_right, map_add, add_zero]
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    have hfst : p.fst = p.ofLp.1 := rfl
    rw [hfst]; linarith [sq_nonneg ‖p.ofLp.2‖]
  have hsp0₁ : spectrum ℝ (0 : E₁ →L[𝕜] E₁) ⊆ I :=
    spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0)
  have hsp0₂ : spectrum ℝ (0 : E₂ →L[𝕜] E₂) ⊆ I :=
    spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0)
  have hXtilde_sa : IsSelfAdjoint Xtilde :=
    isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.zero _, hX, by simp⟩
  have hXtilde_sp : spectrum ℝ Xtilde ⊆ I :=
    (spectrum_blockOp_diag_eq 0 X).trans_subset (Set.union_subset hsp0₁ hsp)
  obtain ⟨N, ⟨e⟩⟩ : ∃ N : ℕ, Nonempty (M ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N)) :=
    ⟨Module.finrank 𝕜 M, ⟨(stdOrthonormalBasis 𝕜 M).repr⟩⟩
  have hAE_le : (e.conjStarAlgEquiv Atilde).adjoint ∘L e.conjStarAlgEquiv Atilde ≤ 1 := by
    rw [conjStarAlgEquiv_adjoint, ← conjStarAlgEquiv_comp, ← map_one e.conjStarAlgEquiv,
      conjStarAlgEquiv_le_iff]
    exact hAtilde_le
  have hstep := h N (e.conjStarAlgEquiv Xtilde) (e.conjStarAlgEquiv Atilde) hAE_le
    (isSelfAdjoint_conjStarAlgEquiv e hXtilde_sa)
    ((spectrum_conjStarAlgEquiv e Xtilde).trans_subset hXtilde_sp)
  have hpull : cfc f (Atilde.adjoint ∘L Xtilde ∘L Atilde) ≤
      Atilde.adjoint ∘L cfc f Xtilde ∘L Atilde := by
    have h1 : cfc f ((e.conjStarAlgEquiv Atilde).adjoint ∘L
          e.conjStarAlgEquiv Xtilde ∘L e.conjStarAlgEquiv Atilde) =
        e.conjStarAlgEquiv (cfc f (Atilde.adjoint ∘L Xtilde ∘L Atilde)) := by
      rw [conjStarAlgEquiv_adjoint, ← conjStarAlgEquiv_comp, ← conjStarAlgEquiv_comp,
        cfc_conjStarAlgEquiv]
    have h2 : (e.conjStarAlgEquiv Atilde).adjoint ∘L
        cfc f (e.conjStarAlgEquiv Xtilde) ∘L e.conjStarAlgEquiv Atilde =
        e.conjStarAlgEquiv (Atilde.adjoint ∘L cfc f Xtilde ∘L Atilde) := by
      rw [conjStarAlgEquiv_adjoint, cfc_conjStarAlgEquiv, ← conjStarAlgEquiv_comp,
        ← conjStarAlgEquiv_comp]
    rw [h1, h2, conjStarAlgEquiv_le_iff] at hstep
    exact hstep
  have hA_blk : ∀ (S : E₁ →L[𝕜] E₁) (T : E₂ →L[𝕜] E₂),
      Atilde.adjoint ∘L blockOp S 0 0 T ∘L Atilde = blockOp (V.adjoint ∘L T ∘L V) 0 0 0 :=
    fun S T ↦ by
      rw [hAtilde_adj]; dsimp [Atilde]
      rw [← mul_def, ← mul_def, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp only [comp_zero, zero_comp, add_zero, zero_add]
  rw [hA_blk 0 X, cfc_blockOp_diag hfc (IsSelfAdjoint.zero _) hX hsp0₁ hsp, hA_blk,
    cfc_blockOp_diag hfc (isSelfAdjoint_adjoint_comp_rclike V hX) (IsSelfAdjoint.zero _)
      (spectrum_adjoint_comp_subset_of_isometry hI hV hX hsp) hsp0₂] at hpull
  have hsub := conj_adjoint_mono hpull (WithLp.inlL 2 𝕜 E₁ E₂)
  rwa [WithLp.adjoint_inlL, ← blockEntry11_def, ← blockEntry11_def,
    blockEntry11_blockOp, blockEntry11_blockOp] at hsub

private lemma cfc_isometry_le_of_euclidean_contraction {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁] [FiniteDimensional 𝕜 E₁]
    [Algebra ℝ (E₁ →L[𝕜] E₁)] [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] [FiniteDimensional 𝕜 E₂]
    [Algebra ℝ (E₂ →L[𝕜] E₂)] [IsScalarTower ℝ 𝕜 (E₂ →L[𝕜] E₂)]
    {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hfc : ContinuousOn f I)
    (h : ∀ (d : ℕ) (X A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      A.adjoint ∘L A ≤ 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
        cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A)
    {X : E₂ →L[𝕜] E₂} {V : E₁ →L[𝕜] E₂} (hV : V.adjoint ∘L V = 1)
    (hX : IsSelfAdjoint X) (hsp : spectrum ℝ X ⊆ I) :
    cfc f (V.adjoint ∘L X ∘L V) ≤ V.adjoint ∘L cfc f X ∘L V := by
  let : Algebra ℝ (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) := realAlgebra
  have : IsScalarTower ℝ 𝕜 (WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) := realIsScalarTower
  exact cfc_isometry_le_of_euclidean_contraction_aux hI h0 hfc h hV hX hsp

universe u in
/-- **Contractive Hansen–Pedersen Six-Way Equivalence Theorem**: when $I$ is convex and $0 \in I$,
`OperatorConvexOn 𝕜 I f ∧ f 0 ≤ 0` is equivalent to same-space contractive Kraus for all $n \ge 1$,
same-space contractive Kraus for some $n \ge 1$, two-space contractive Kraus for all $n \ge 1$,
two-space single-contraction Jensen, and Euclidean single-contraction Jensen. -/
theorem operatorConvexOn_and_nonpos_tfae {𝕜 : Type u} [RCLike 𝕜] {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hfc : ContinuousOn f I) :
    List.TFAE
      [OperatorConvexOn 𝕜 I f ∧ f 0 ≤ 0,
        ∀ (n : ℕ), 1 ≤ n → ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
          [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          (X A : Fin n → H →L[𝕜] H),
          ∑ i, (A i).adjoint ∘L A i ≤ 1 → (∀ i, IsSelfAdjoint (X i)) →
            (∀ i, spectrum ℝ (X i) ⊆ I) →
              cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤
                ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i,
        ∃ n : ℕ, 1 ≤ n ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
          [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          (X A : Fin n → H →L[𝕜] H),
          ∑ i, (A i).adjoint ∘L A i ≤ 1 → (∀ i, IsSelfAdjoint (X i)) →
            (∀ i, spectrum ℝ (X i) ⊆ I) →
              cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤
                ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i,
        ∀ (n : ℕ), 1 ≤ n → ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
          [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
          [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
          (X : Fin n → H →L[𝕜] H) (A : Fin n → K →L[𝕜] H),
          ∑ i, (A i).adjoint ∘L A i ≤ 1 → (∀ i, IsSelfAdjoint (X i)) →
            (∀ i, spectrum ℝ (X i) ⊆ I) →
              cfc f (∑ i, (A i).adjoint ∘L X i ∘L A i) ≤
                ∑ i, (A i).adjoint ∘L cfc f (X i) ∘L A i,
        ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
          [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
          [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
          [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
          (X : H →L[𝕜] H) (A : K →L[𝕜] H),
          A.adjoint ∘L A ≤ 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
            cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A,
        ∀ (d : ℕ) (X A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
          A.adjoint ∘L A ≤ 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
            cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A] := by
  tfae_have 1 → 4 := fun ⟨hf, hf0⟩ n _ _ _ _ _ _ _ _ _ _ _ _ _ X A hA hX hsp ↦
    hf.cfc_sum_adjoint_comp_le_of_le_one hI h0 hfc hf0 hA hX hsp
  tfae_have 4 → 2 := fun h n hn H _ _ _ _ _ X A hA hX hsp ↦ h n hn X A hA hX hsp
  tfae_have 2 → 3 := fun h ↦ ⟨1, le_rfl, h 1 le_rfl⟩
  tfae_have 3 → 6 := by
    rintro ⟨n, hn, h⟩ d X A hA hX hsp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    let E := EuclideanSpace 𝕜 (Fin d)
    let X' : Fin (k + 1) → E →L[𝕜] E := Fin.cons X (fun _ ↦ 0)
    let A' : Fin (k + 1) → E →L[𝕜] E := Fin.cons A (fun _ ↦ 0)
    have hA' : ∑ i, (A' i).adjoint ∘L A' i ≤ 1 := by
      simpa [A', Fin.sum_univ_succ, map_zero] using hA
    have hX' : ∀ i, IsSelfAdjoint (X' i) :=
      Fin.cases hX (fun _ ↦ IsSelfAdjoint.zero (E →L[𝕜] E))
    have hsp' : ∀ i, spectrum ℝ (X' i) ⊆ I :=
      Fin.cases hsp (fun _ ↦ spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0))
    simpa [X', A', Fin.sum_univ_succ, map_zero] using h X' A' hA' hX' hsp'
  tfae_have 4 → 5 := fun h H K _ _ _ _ _ _ _ _ _ _ X A hA hX hsp ↦ by
    simpa only [Fin.sum_univ_one] using
      h 1 le_rfl (fun _ ↦ X) (fun _ ↦ A) (by simpa only [Fin.sum_univ_one] using hA)
        (fun _ ↦ hX) (fun _ ↦ hsp)
  tfae_have 5 → 6 := fun h d X A hA hX hsp ↦ h X A hA hX hsp
  tfae_have 6 → 1 := by
    intro h
    have hf0 : f 0 ≤ 0 := by
      let E1 := EuclideanSpace 𝕜 (Fin 1)
      have hle := h 1 0 0 (by simp [map_zero]) (IsSelfAdjoint.zero (E1 →L[𝕜] E1))
        (spectrum_zero_subset.trans (Set.singleton_subset_iff.mpr h0))
      simp only [comp_zero, cfc_apply_zero] at hle
      let v : E1 := EuclideanSpace.single 0 1
      have hv : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [v]
      have hx := re_inner_le_of_le_op hle v
      rwa [re_inner_algebraMap_apply, hv, mul_one, zero_apply, inner_zero_left, map_zero] at hx
    exact ⟨operatorConvexOn_of_euclidean_isometry hI hfc fun _ _ _ _ hV hX hsp ↦
      cfc_isometry_le_of_euclidean_contraction hI h0 hfc h hV hX hsp, hf0⟩
  tfae_finish

universe u in
/-- Equivalence between `OperatorConvexOn 𝕜 I f ∧ f 0 ≤ 0` and single-contraction Jensen on $I$
($0 \in I$). -/
theorem operatorConvexOn_and_nonpos_iff_contraction {𝕜 : Type u} [RCLike 𝕜] {I : Set ℝ}
    {f : ℝ → ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hfc : ContinuousOn f I) :
    (OperatorConvexOn 𝕜 I f ∧ f 0 ≤ 0) ↔
      ∀ {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
        [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
        [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
        [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
        (X : H →L[𝕜] H) (A : K →L[𝕜] H),
        A.adjoint ∘L A ≤ 1 → IsSelfAdjoint X → spectrum ℝ X ⊆ I →
          cfc f (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc f X ∘L A :=
  (operatorConvexOn_and_nonpos_tfae hI h0 hfc).out 1 5
end ContractiveJensen

/-! ### Sharpness counterexamples for the contractive Jensen hypotheses -/

section Sharpness
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma spectrum_algebraMap_subset_singleton {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) :
    spectrum ℝ (algebraMap ℝ R r) ⊆ {r} := fun s hs ↦ by
  by_contra hne; apply hs
  change IsUnit (algebraMap ℝ R s - algebraMap ℝ R r)
  rw [← map_sub]
  exact (IsUnit.mk0 (s - r) (sub_ne_zero.mpr hne)).map (algebraMap ℝ R)

private lemma cfc_algebraMap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    (g : ℝ → ℝ) (r : ℝ) :
    cfc g (algebraMap ℝ (E →L[𝕜] E) r) = algebraMap ℝ (E →L[𝕜] E) (g r) := by
  have heq : (spectrum ℝ (algebraMap ℝ (E →L[𝕜] E) r)).EqOn g (fun _ ↦ g r) := fun s hs ↦
    congrArg g (Set.mem_singleton_iff.mp (spectrum_algebraMap_subset_singleton r hs))
  rw [cfc_congr heq, cfc_const (g r) _ (cfc_predicate_algebraMap r)]

private lemma scalar_contraction_data {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let E1 := EuclideanSpace 𝕜 (Fin 1)
    let A : E1 →L[𝕜] E1 := algebraMap ℝ (E1 →L[𝕜] E1) α
    A.adjoint ∘L A ≤ 1 ∧ IsSelfAdjoint (1 : E1 →L[𝕜] E1) ∧
      A.adjoint ∘L (1 : E1 →L[𝕜] E1) ∘L A = algebraMap ℝ (E1 →L[𝕜] E1) (α * 1 * α) ∧
      ∀ g : ℝ → ℝ, g 1 = 0 → A.adjoint ∘L cfc g (1 : E1 →L[𝕜] E1) ∘L A = 0 := by
  intro E1 A
  have hAsa : IsSelfAdjoint A := cfc_predicate_algebraMap α
  have hAA : A.adjoint ∘L A = algebraMap ℝ (E1 →L[𝕜] E1) (α ^ 2) := by
    rw [hAsa.adjoint_eq, ← mul_def, ← map_mul, sq]
  have hAle : A.adjoint ∘L A ≤ 1 := by
    rw [le_iff_re_inner_le_rclike (isPositive_adjoint_comp_self A).isSelfAdjoint
      (IsSelfAdjoint.one _)]
    intro v; rw [hAA, re_inner_algebraMap_apply, one_apply_eq_self, inner_self_eq_norm_sq]
    have hsq : α ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg ‖v‖) hsq
  have hAXA : A.adjoint ∘L (1 : E1 →L[𝕜] E1) ∘L A = algebraMap ℝ (E1 →L[𝕜] E1) (α * 1 * α) := by
    rw [one_def, id_comp, hAA]; congr 1; ring
  refine ⟨hAle, IsSelfAdjoint.one _, hAXA, fun g hg1 ↦ ?_⟩
  have h1alg : (1 : E1 →L[𝕜] E1) = algebraMap ℝ (E1 →L[𝕜] E1) 1 := (map_one _).symm
  rw [h1alg, cfc_algebraMap_eq g 1, hg1, map_zero, zero_comp, comp_zero]

/-- Scalar strict reversal for $t \mapsto (t + \xi)^{-1}$ under strict contractions
$\alpha \in (0, 1)$: $\alpha (x + \xi)^{-1} \alpha < (\alpha x \alpha + \xi)^{-1}$ for all
$\xi > 0$ and $x \ge 0$. -/
theorem lt_shifted_inv_contraction {ξ α x : ℝ} (hξ : 0 < ξ) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) : α * (x + ξ)⁻¹ * α < (α * x * α + ξ)⁻¹ := by
  have hxξ : 0 < x + ξ := by linarith
  have hαxξ : 0 < α * x * α + ξ := by positivity
  have hα2 : α ^ 2 < 1 := by nlinarith
  have hα4 : α ^ 4 < 1 := by nlinarith [sq_nonneg (α ^ 2)]
  have hdiff : 0 < (x + ξ) - α ^ 2 * (α * x * α + ξ) := by
    have heq : (x + ξ) - α ^ 2 * (α * x * α + ξ) = (1 - α ^ 4) * x + (1 - α ^ 2) * ξ := by ring
    rw [heq]; positivity
  rw [show α * (x + ξ)⁻¹ * α = α ^ 2 / (x + ξ) by ring, inv_eq_one_div,
    div_lt_div_iff₀ hxξ hαxξ]
  linarith

/-- Operator counterexample on `EuclideanSpace 𝕜 (Fin 1)` showing that $g_\xi(t) = (t + \xi)^{-1}
- (1 + \xi)^{-1}$ (which is operator convex on $[0, \infty)$ with $g_\xi(0) > 0$) violates the
contractive Jensen inequality for every $\xi > 0$ and $\alpha \in (0, 1)$. -/
theorem not_contractive_jensen_shifted_inv_sub {ξ α : ℝ} (hξ : 0 < ξ) (hα0 : 0 < α)
    (hα1 : α < 1) :
    let E1 := EuclideanSpace 𝕜 (Fin 1)
    let g : ℝ → ℝ := fun t ↦ (t + ξ)⁻¹ - (1 + ξ)⁻¹
    let X : E1 →L[𝕜] E1 := 1
    let A : E1 →L[𝕜] E1 := algebraMap ℝ (E1 →L[𝕜] E1) α
    A.adjoint ∘L A ≤ 1 ∧ IsSelfAdjoint X ∧ spectrum ℝ X ⊆ Set.Ici 0 ∧
      ¬ (cfc g (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc g X ∘L A) := by
  intro E1 g X A
  obtain ⟨hAle, hXsa, hAXA, hArhs⟩ := scalar_contraction_data (𝕜 := 𝕜) hα0 hα1
  have hspX : spectrum ℝ X ⊆ Set.Ici 0 := by
    rw [show X = algebraMap ℝ (E1 →L[𝕜] E1) 1 from (map_one _).symm]
    exact (spectrum_algebraMap_subset_singleton 1).trans (Set.singleton_subset_iff.mpr zero_le_one)
  refine ⟨hAle, hXsa, hspX, fun hle ↦ ?_⟩
  rw [hAXA, cfc_algebraMap_eq g _, hArhs g (sub_self _)] at hle
  let e0 : E1 := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0]
  have hpair := re_inner_le_of_le_op hle e0
  rw [re_inner_algebraMap_apply, he0, mul_one, zero_apply, inner_zero_left, map_zero] at hpair
  have hpos : 0 < g (α * 1 * α) := by
    dsimp [g]
    have hlt : (1 + ξ)⁻¹ < (α * 1 * α + ξ)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by nlinarith)
    linarith
  linarith

/-- Scalar strict reversal for $t \mapsto -\log t$ at $x = 1$ under strict contractions
$\alpha \in (0, 1)$: $-\alpha (\log 1) \alpha < -\log(\alpha \cdot 1 \cdot \alpha)$. -/
theorem lt_neg_log_contraction {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -α * Real.log 1 * α < -Real.log (α * 1 * α) := by
  rw [Real.log_one, mul_zero, zero_mul]
  exact neg_pos.mpr (Real.log_neg (by positivity) (by nlinarith))

/-- Operator counterexample on `EuclideanSpace 𝕜 (Fin 1)` showing that $h(t) = -\log t$ on
$(0, \infty)$ violates the contractive Jensen inequality even when both $X$ and $A^* X A$ have
spectra strictly inside $(0, \infty)$. -/
theorem not_contractive_jensen_neg_log {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let E1 := EuclideanSpace 𝕜 (Fin 1)
    let h : ℝ → ℝ := fun t ↦ -Real.log t
    let X : E1 →L[𝕜] E1 := 1
    let A : E1 →L[𝕜] E1 := algebraMap ℝ (E1 →L[𝕜] E1) α
    A.adjoint ∘L A ≤ 1 ∧ IsSelfAdjoint X ∧ spectrum ℝ X ⊆ Set.Ioi 0 ∧
      spectrum ℝ (A.adjoint ∘L X ∘L A) ⊆ Set.Ioi 0 ∧
      ¬ (cfc h (A.adjoint ∘L X ∘L A) ≤ A.adjoint ∘L cfc h X ∘L A) := by
  intro E1 h X A
  obtain ⟨hAle, hXsa, hAXA, hArhs⟩ := scalar_contraction_data (𝕜 := 𝕜) hα0 hα1
  have hspX : spectrum ℝ X ⊆ Set.Ioi 0 := by
    rw [show X = algebraMap ℝ (E1 →L[𝕜] E1) 1 from (map_one _).symm]
    exact (spectrum_algebraMap_subset_singleton 1).trans (Set.singleton_subset_iff.mpr zero_lt_one)
  have hspAXA : spectrum ℝ (A.adjoint ∘L X ∘L A) ⊆ Set.Ioi 0 := by
    rw [hAXA]
    exact (spectrum_algebraMap_subset_singleton _).trans
      (Set.singleton_subset_iff.mpr (Set.mem_Ioi.mpr (by positivity)))
  refine ⟨hAle, hXsa, hspX, hspAXA, fun hle ↦ ?_⟩
  rw [hAXA, cfc_algebraMap_eq h _, hArhs h (by simp [h])] at hle
  let e0 : E1 := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0]
  have hpair := re_inner_le_of_le_op hle e0
  rw [re_inner_algebraMap_apply, he0, mul_one, zero_apply, inner_zero_left, map_zero] at hpair
  have hpos := lt_neg_log_contraction hα0 hα1
  rw [Real.log_one, mul_zero, zero_mul] at hpos
  dsimp [h] at hpair
  linarith
end Sharpness

end ContinuousLinearMap

end PaperLib
