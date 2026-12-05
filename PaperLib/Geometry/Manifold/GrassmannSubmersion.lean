module

public import PaperLib.Analysis.Matrix.QRSmooth
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.GrassmannProjector
public import PaperLib.Geometry.Manifold.NullSetPullback

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.TangentCone.Seq
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Smooth Embedded Submanifold Geometry of Stiefel and Grassmann Manifolds

This module establishes the $C^\infty$ embedded submanifold structures, intrinsic tangent space
identifications, canonical induced smooth manifold structures, tangent-space continuous linear
equivalences, and quotient submersion geometry of the real Stiefel manifold
`Matrix.stiefelMatrixSet (Fin n) (Fin r)` and real projector Grassmannian
`Matrix.grassmannProjSet n r` (`namespace Matrix`):

1. **Stiefel embedded submanifold**: dimension `Matrix.stiefelDim n r = r * n - r * (r + 1) / 2`,
   $C^\infty$ embedded submanifold structure (`Matrix.isEmbeddedSubmanifold_stiefelMatrixSet`) via
   the upper-triangular entries of $Q \mapsto Q^\top Q - I_r$, intrinsic tangent space equality
   (`Matrix.submanifoldTangentSubspace_stiefelMatrixSet`,
   `Matrix.submanifoldTangentSubspace_stiefelMatrixSet_eq`), and dimension formula
   `Matrix.finrank_stiefelTangentSubspace`.
2. **Grassmann embedded submanifold**: $C^\infty$ embedded submanifold structure of dimension
   $r(n - r)$ (`Matrix.isEmbeddedSubmanifold_grassmannProjSet`) constructed explicitly via rational
   block-graph slice charts around `Matrix.stdGrassmannProj n r` and orthogonal conjugation, plus
   intrinsic tangent space equality (`Matrix.submanifoldTangentSubspace_grassmannProjSet`).
3. **Induced smooth manifolds and tangent isomorphisms**: canonical `ChartedSpace`, `IsManifold`,
   and `Manifold.IsSmoothEmbedding` structures on `↥(stiefelMatrixSet (Fin n) (Fin r))` and
   `↥(grassmannProjSet n r)`, together with continuous linear equivalences
   `Matrix.stiefelTangentCLE` and `Matrix.grassmannTangentCLE`.
4. **Quotient submersion, null-set pullback, descent, and witness**: the surjective $C^\infty$
   submersion `Matrix.stiefelToGrassmann` ($Q \mapsto Q Q^\top$), its differential formula,
   chartwise Haar-null preimage preservation (`Matrix.isNullSet_preimage_stiefelToGrassmann`),
   smooth/local-diffeomorphism quotient descent, and concrete `n = 2, r = 1` witness.

## Main declarations

- `Matrix.stiefelDim`, `Matrix.isEmbeddedSubmanifold_stiefelMatrixSet`,
  `Matrix.submanifoldTangentSubspace_stiefelMatrixSet`,
  `Matrix.submanifoldTangentSubspace_stiefelMatrixSet_eq`,
  `Matrix.finrank_stiefelTangentSubspace`.
- `Matrix.isEmbeddedSubmanifold_grassmannProjSet`,
  `Matrix.submanifoldTangentSubspace_grassmannProjSet`.
- `Matrix.instChartedSpaceStiefelMatrixSet`, `Matrix.instIsManifoldStiefelMatrixSet`,
  `Matrix.isSmoothEmbedding_subtypeVal_stiefelMatrixSet`,
  `Matrix.instChartedSpaceGrassmannProjSet`, `Matrix.instIsManifoldGrassmannProjSet`,
  `Matrix.isSmoothEmbedding_subtypeVal_grassmannProjSet`,
  `Matrix.stiefelTangentCLE`, `Matrix.grassmannTangentCLE`.
- `Matrix.stiefelToGrassmann`, `Matrix.surjective_stiefelToGrassmann`,
  `Matrix.contMDiff_stiefelToGrassmann`,
  `Matrix.coe_grassmannTangentCLE_mfderiv_stiefelToGrassmann`,
  `Matrix.surjective_mfderiv_stiefelToGrassmann`,
  `Matrix.isDiffSubmersionAt_stiefelToGrassmann`,
  `Matrix.isNullSet_preimage_stiefelToGrassmann`,
  `Matrix.contMDiff_grassmann_of_descend`,
  `Matrix.bijective_mfderiv_grassmann_of_descend`,
  `Matrix.grassmannSubmersion_witness_fin2_fin1`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius Topology

/-- Local high-priority Frobenius topological space instance for matrices. -/
noncomputable local instance (priority := 2000) instFrobeniusTopMatrix {m n α : Type*}
    [Fintype m] [Fintype n] [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  let G := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)
  G.toUniformSpace.toTopologicalSpace

namespace Matrix

/-! ### Internal linear/bilinear matrix calculus helpers -/

section Helpers

private lemma frobenius_smul_eq_smul {m p : Type*} [Fintype m] [Fintype p] (c : ℝ)
    (A : Matrix m p ℝ) :
    frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A = c • A := by
  refine ext_inner_right ℝ fun B ↦ ?_
  rw [frobenius_inner_smul_left]
  exact @real_inner_smul_left (Matrix m p ℝ) frobeniusSeminormedAddCommGroup
    frobeniusInnerProductSpace A B c

private noncomputable def mulCLMGen (l m p : Type*) [Fintype l] [Fintype m] [Fintype p] :
    Matrix l m ℝ →L[ℝ] Matrix m p ℝ →L[ℝ] Matrix l p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }

private lemma mulCLMGen_apply {l m p : Type*} [Fintype l] [Fintype m] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix m p ℝ) : mulCLMGen l m p A B = A * B := rfl

private noncomputable def transposeCLMGen (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma transposeCLMGen_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    transposeCLMGen m n A = Aᵀ := rfl

private lemma contDiff_matrix_mul {E l m p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype l] [Fintype m] [Fintype p] {k : ℕ∞ω} {f : E → Matrix l m ℝ} {g : E → Matrix m p ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) : ContDiff ℝ k (fun x ↦ f x * g x) :=
  (mulCLMGen l m p).isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

private lemma contDiff_matrix_transpose {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {k : ℕ∞ω} {f : E → Matrix m n ℝ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x ↦ (f x)ᵀ) :=
  (transposeCLMGen m n).contDiff.comp hf

private lemma contDiffAt_matrix_inv {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [DecidableEq m] {k : ℕ∞ω} {f : E → Matrix m m ℝ} {x : E}
    (hf : ContDiffAt ℝ k f x) (hu : IsUnit (f x)) : ContDiffAt ℝ k (fun y ↦ (f y)⁻¹) x := by
  simpa only [← nonsing_inv_eq_ringInverse] using hf.inverse hu

private lemma hasFDerivAt_matrix_mul {E l m p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype l] [Fintype m] [Fintype p] {f : E → Matrix l m ℝ} {g : E → Matrix m p ℝ}
    {f' : E →L[ℝ] Matrix l m ℝ} {g' : E →L[ℝ] Matrix m p ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (((mulCLMGen l m p).flip (g x)).comp f' + (mulCLMGen l m p (f x)).comp g') x := by
  refine ((mulCLMGen l m p).isBoundedBilinearMap.hasFDerivAt (f x, g x) |>.comp x
    (hf.prodMk hg)).congr_fderiv ?_
  ext v i j
  change (f x * g' v + f' v * g x) i j = (f' v * g x + f x * g' v) i j
  rw [add_comm]

private lemma hasFDerivAt_gram {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin r) ℝ ↦ Xᵀ * X - 1)
      (((mulCLMGen (Fin r) (Fin n) (Fin r)).flip Q).comp (transposeCLMGen (Fin n) (Fin r)) +
        mulCLMGen (Fin r) (Fin n) (Fin r) Qᵀ) Q := by
  refine ((hasFDerivAt_matrix_mul (transposeCLMGen (Fin n) (Fin r)).hasFDerivAt
    (hasFDerivAt_id Q)).sub_const (1 : Matrix (Fin r) (Fin r) ℝ)).congr_fderiv ?_
  ext H i j; rfl

private lemma hasFDerivAt_projOuter {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin r) ℝ ↦ X * Xᵀ)
      ((mulCLMGen (Fin n) (Fin r) (Fin n)).flip Qᵀ +
        (mulCLMGen (Fin n) (Fin r) (Fin n) Q).comp (transposeCLMGen (Fin n) (Fin r))) Q :=
  (hasFDerivAt_matrix_mul (hasFDerivAt_id Q)
    (transposeCLMGen (Fin n) (Fin r)).hasFDerivAt).congr_fderiv (by ext H i j; rfl)

end Helpers

/-! ### 1. Stiefel embedded submanifold and intrinsic tangent subspace -/

section StiefelSubmanifold

/-- Dimension of the real Stiefel manifold $\mathrm{St}(n, r) \subseteq \mathbb{R}^{n \times r}$:
$r n - r(r + 1) / 2$. -/
def stiefelDim (n r : ℕ) : ℕ :=
  r * n - r * (r + 1) / 2

/-- Definitional expansion of `Matrix.stiefelDim`. -/
theorem stiefelDim_def (n r : ℕ) : stiefelDim n r = r * n - r * (r + 1) / 2 := by
  rfl

private abbrev UpperIdx (r : ℕ) : Type := {p : Fin r × Fin r // p.1 ≤ p.2}

private lemma card_upperIdx (r : ℕ) : Fintype.card (UpperIdx r) = r * (r + 1) / 2 := by
  rw [Fintype.card_subtype]
  set S₁ : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  set S₂ : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hswap : S₂ = S₁.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    exact ⟨fun h ↦ ⟨j, i, h, rfl⟩, fun ⟨a, b, hab, heq⟩ ↦ by cases heq; exact hab⟩
  have hcard_eq : S₂.card = S₁.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hunion : S₁ ∪ S₂ = Finset.univ := by ext ⟨i, j⟩; simp [S₁, S₂, le_total]
  have hinter : S₁ ∩ S₂ = Finset.univ.image (fun i : Fin r ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, by rw [le_antisymm h1 h2]⟩, fun ⟨a, ha⟩ ↦ by cases ha; simp⟩
  have hsum := Finset.card_union_add_card_inter S₁ S₂
  rw [hcard_eq, hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fin] at hsum
  have hmul : r * (r + 1) = S₁.card * 2 := by nlinarith
  rw [mul_comm S₁.card 2] at hmul
  exact (Nat.div_eq_of_eq_mul_right zero_lt_two hmul).symm

private noncomputable def upperRestrCLM (r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ →L[ℝ] (UpperIdx r → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M p ↦ M p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma upperRestrCLM_eq_zero_iff_of_isSymm {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsSymm) : upperRestrCLM r M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hij : i ≤ j
  · exact congrFun h ⟨(i, j), hij⟩
  · rw [← hM.apply i j]; exact congrFun h ⟨(j, i), le_of_not_ge hij⟩

private noncomputable def stiefelGramUpper (n r : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    UpperIdx r → ℝ :=
  upperRestrCLM r (Qᵀ * Q - 1)

private lemma preimage_stiefelGramUpper (n r : ℕ) :
    stiefelGramUpper n r ⁻¹' {0} = stiefelMatrixSet (Fin n) (Fin r) := by
  ext Q
  simp only [mem_preimage, mem_singleton_iff, stiefelGramUpper, mem_stiefelMatrixSet_iff,
    isOrthonormalCols_iff]
  have hsymm : (Qᵀ * Q - 1).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_mul, transpose_transpose, transpose_one]
  rw [upperRestrCLM_eq_zero_iff_of_isSymm hsymm, sub_eq_zero]

private lemma contMDiff_stiefelGramUpper (n r : ℕ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ) 𝓘(ℝ, UpperIdx r → ℝ) ∞
      (stiefelGramUpper n r) := by
  refine ContDiff.contMDiff ?_
  exact (upperRestrCLM r).contDiff.comp
    ((contDiff_matrix_mul (contDiff_matrix_transpose contDiff_id) contDiff_id).sub contDiff_const)

private lemma fderiv_stiefelGramUpper_apply {n r : ℕ} (Q H : Matrix (Fin n) (Fin r) ℝ) :
    fderiv ℝ (stiefelGramUpper n r) Q H = upperRestrCLM r (Qᵀ * H + Hᵀ * Q) := by
  have hd : HasFDerivAt (stiefelGramUpper n r)
      ((upperRestrCLM r).comp
        (((mulCLMGen (Fin r) (Fin n) (Fin r)).flip Q).comp (transposeCLMGen (Fin n) (Fin r)) +
          mulCLMGen (Fin r) (Fin n) (Fin r) Qᵀ)) Q :=
    (upperRestrCLM r).hasFDerivAt.comp Q (hasFDerivAt_gram Q)
  rw [hd.fderiv]
  ext p
  change upperRestrCLM r (Hᵀ * Q + Qᵀ * H) p = upperRestrCLM r (Qᵀ * H + Hᵀ * Q) p
  rw [add_comm]

private lemma isRegularValue_stiefelGramUpper (n r : ℕ) :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ) 𝓘(ℝ, UpperIdx r → ℝ)
      (stiefelGramUpper n r) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro Q hQ
  have hQ_mem : Q ∈ stiefelMatrixSet (Fin n) (Fin r) := by
    rwa [← preimage_stiefelGramUpper n r]
  have hQtQ : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ_mem)
  rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
  intro y
  let S : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦ if h : i ≤ j then y ⟨(i, j), h⟩ else y ⟨(j, i), le_of_not_ge h⟩
  have hS_symm : S.IsSymm := Matrix.ext fun i j ↦ by
    simp only [S, transpose_apply, of_apply]
    by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
    · have heq : i = j := le_antisymm hij hji; subst heq; simp
    · simp [hij, hji]
    · simp [hij, hji]
    · omega
  refine ⟨(NormedSpace.fromTangentSpace Q).symm ((2⁻¹ : ℝ) • (Q * S)), ?_⟩
  rw [TauCeti.mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply]
  change fderiv ℝ (stiefelGramUpper n r) Q ((2⁻¹ : ℝ) • (Q * S)) = y
  rw [fderiv_stiefelGramUpper_apply]
  have hval : Qᵀ * ((2⁻¹ : ℝ) • (Q * S)) + ((2⁻¹ : ℝ) • (Q * S))ᵀ * Q = S := by
    rw [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, transpose_mul, hS_symm.eq,
      ← Matrix.mul_assoc Qᵀ Q S, Matrix.mul_assoc S Qᵀ Q, hQtQ, Matrix.one_mul, Matrix.mul_one,
      ← add_smul]
    norm_num
  rw [hval]
  ext ⟨⟨i, j⟩, hij⟩
  change S i j = y ⟨(i, j), hij⟩
  simp [S, hij]

/-- The real Stiefel matrix set `Matrix.stiefelMatrixSet (Fin n) (Fin r)` is a $C^\infty$ embedded
submanifold of `Matrix (Fin n) (Fin r) ℝ` of dimension `Matrix.stiefelDim n r`. -/
theorem isEmbeddedSubmanifold_stiefelMatrixSet (n r : ℕ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ) ∞
      (stiefelDim n r) (stiefelMatrixSet (Fin n) (Fin r)) := by
  have hfin_E : Module.finrank ℝ (Matrix (Fin n) (Fin r) ℝ) = n * r := by
    simp [Module.finrank_matrix]
  by_cases hr : r ≤ n
  · have hfin_F : Module.finrank ℝ (UpperIdx r → ℝ) = r * (r + 1) / 2 := by
      rw [Module.finrank_pi, card_upperIdx]
    have hdim : Module.finrank ℝ (UpperIdx r → ℝ) ≤
        Module.finrank ℝ (Matrix (Fin n) (Fin r) ℝ) := by
      rw [hfin_E, hfin_F]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · refine Nat.div_le_of_le_mul ?_
        have h1 : r + 1 ≤ 2 * n := by omega
        calc r * (r + 1) ≤ r * (2 * n) := Nat.mul_le_mul_left r h1
          _ = 2 * (n * r) := by ring
    have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
    have hint0 : (𝓘(ℝ, UpperIdx r → ℝ)).IsInteriorPoint (0 : UpperIdx r → ℝ) := by
      simp [ModelWithCorners.isInteriorPoint_iff]
    have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue h1le
      (contMDiff_stiefelGramUpper n r) hint0 (isRegularValue_stiefelGramUpper n r) hdim
    rw [preimage_stiefelGramUpper, hfin_E, hfin_F, Nat.mul_comm n r, ← stiefelDim_def] at hsub
    exact hsub
  · have hempty : stiefelMatrixSet (Fin n) (Fin r) = ∅ := by
      ext Q
      simp only [mem_empty_iff_false, iff_false]
      intro hQ
      exact hr (le_of_mem_fullColRankMatrixSet
        (stiefelMatrixSet_subset_fullColRankMatrixSet n r hQ))
    rw [hempty]
    refine Manifold.isEmbeddedSubmanifold_empty _ _ ?_
    rw [hfin_E, stiefelDim_def, Nat.mul_comm n r]
    exact Nat.sub_le _ _

/-- At every `Q ∈ stiefelMatrixSet (Fin n) (Fin r)`, the intrinsic submanifold tangent subspace
mapped via `NormedSpace.fromTangentSpace Q` equals `{H | Qᵀ * H + Hᵀ * Q = 0}`. -/
theorem submanifoldTangentSubspace_stiefelMatrixSet {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
      (stiefelMatrixSet (Fin n) (Fin r)) Q).map
      (NormedSpace.fromTangentSpace Q).toLinearMap : Set (Matrix (Fin n) (Fin r) ℝ)) =
      {H : Matrix (Fin n) (Fin r) ℝ | Qᵀ * H + Hᵀ * Q = 0} := by
  have hQ' : Q ∈ stiefelGramUpper n r ⁻¹' {0} := by rwa [preimage_stiefelGramUpper]
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hint0 : (𝓘(ℝ, UpperIdx r → ℝ)).IsInteriorPoint (0 : UpperIdx r → ℝ) := by
    simp [ModelWithCorners.isInteriorPoint_iff]
  have hker := Manifold.submanifoldTangentSubspace_preimage_regularValue
    (r := ∞) h1le (contMDiff_stiefelGramUpper n r) hint0
    (isRegularValue_stiefelGramUpper n r) hQ'
  rw [preimage_stiefelGramUpper] at hker
  ext H
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, hker, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : fderiv ℝ (stiefelGramUpper n r) Q
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) Q v) = 0 := by
      rw [NormedSpace.fromTangentSpace_apply, ← TauCeti.mvfderiv_eq_fderiv_apply,
        mvfderiv_apply_eq_mfderiv_apply, show mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
          𝓘(ℝ, UpperIdx r → ℝ) (stiefelGramUpper n r) Q v = 0 from hv]
      rfl
    rw [fderiv_stiefelGramUpper_apply] at hv'
    have hsymm : (Qᵀ * NormedSpace.fromTangentSpace Q v +
        (NormedSpace.fromTangentSpace Q v)ᵀ * Q).IsSymm := by
      simp only [IsSymm, transpose_add, transpose_mul, transpose_transpose, add_comm]
    exact (upperRestrCLM_eq_zero_iff_of_isSymm hsymm).mp hv'
  · intro hH
    refine ⟨(NormedSpace.fromTangentSpace Q).symm H, ?_, by simp⟩
    have h0 : fderiv ℝ (stiefelGramUpper n r) Q
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) Q).symm H) = 0 := by
      rw [NormedSpace.fromTangentSpace_symm_apply, fderiv_stiefelGramUpper_apply, hH, map_zero]
    rw [← TauCeti.mvfderiv_eq_fderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at h0
    exact h0

/-- The intrinsic submanifold tangent subspace of `stiefelMatrixSet` mapped via
`NormedSpace.fromTangentSpace Q` agrees as a set with `Matrix.stiefelTangentSubspace`. -/
theorem submanifoldTangentSubspace_stiefelMatrixSet_eq {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
      (stiefelMatrixSet (Fin n) (Fin r)) Q).map
      (NormedSpace.fromTangentSpace Q).toLinearMap : Set (Matrix (Fin n) (Fin r) ℝ)) =
      (stiefelTangentSubspace Q : Set (Matrix (Fin n) (Fin r) ℝ)) := by
  rw [submanifoldTangentSubspace_stiefelMatrixSet hQ, stiefelTangentSubspace_def]
  ext H
  simp [add_comm]

/-- Dimension of `Matrix.stiefelTangentSubspace Q` for
`Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem finrank_stiefelTangentSubspace {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    Module.finrank ℝ (stiefelTangentSubspace Q) = stiefelDim n r := by
  let S₀ := Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
    (stiefelMatrixSet (Fin n) (Fin r)) Q
  let S : Submodule ℝ (Matrix (Fin n) (Fin r) ℝ) :=
    S₀.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) Q).toLinearMap
  have hfin_S : Module.finrank ℝ S = Module.finrank ℝ S₀ :=
    Submodule.equivMapOfInjective (NormedSpace.fromTangentSpace (𝕜 := ℝ) Q).toLinearMap
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) Q).injective S₀ |>.symm.finrank_eq
  have hset : (S : Set (Matrix (Fin n) (Fin r) ℝ)) =
      (stiefelTangentSubspace Q : Set (Matrix (Fin n) (Fin r) ℝ)) :=
    submanifoldTangentSubspace_stiefelMatrixSet_eq hQ
  let e : ↥S ≃ₗ[ℝ] ↥(stiefelTangentSubspace Q) :=
    { toFun := fun v ↦ ⟨v.1, by rw [← SetLike.mem_coe, ← hset]; exact v.2⟩
      invFun := fun w ↦ ⟨w.1, by rw [← SetLike.mem_coe, hset]; exact w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦ Subtype.ext <| by
        change c • v.1 = frobeniusInnerProductSpace.toNormedSpace.toModule.smul c v.1
        exact (frobenius_smul_eq_smul c v.1).symm }
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  rw [← e.finrank_eq, hfin_S]
  exact (isEmbeddedSubmanifold_stiefelMatrixSet n r).finrank_submanifoldTangentSubspace h1le hQ

end StiefelSubmanifold

/-! ### 2. Grassmann embedded submanifold via rational block-graph slice charts -/

section GrassmannSubmanifold

private abbrev BlkMat (r k : ℕ) : Type := Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ

private abbrev BlkTan (r k : ℕ) : Type := Matrix (Fin k) (Fin r) ℝ

private abbrev BlkRes (r k : ℕ) : Type :=
  Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ

private def grassmannBlockSet (r k : ℕ) : Set (BlkMat r k) :=
  {Y : BlkMat r k | Y.IsSymm ∧ Y * Y = Y ∧ Y.trace = (r : ℝ)}

private lemma isUnit_one_add_transpose_mul_self {r k : ℕ} (B : BlkTan r k) :
    IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hv : ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  set v := x - y
  have hdot : dotProduct v (((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B) *ᵥ v) = 0 := by
    rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
  have h1 : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have h2 : 0 ≤ dotProduct (B *ᵥ v) (B *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((B *ᵥ v) i)
  have hv0 : dotProduct v v = 0 := by linarith
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin r)), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hv0
  ext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))

private lemma isSymm_inv_one_add_transpose_mul_self {r k : ℕ} (B : BlkTan r k) :
    (((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹).IsSymm := by
  have hsymm : ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).IsSymm := by
    rw [IsSymm, transpose_add, transpose_one, transpose_mul, transpose_transpose]
  rw [IsSymm, transpose_nonsing_inv, hsymm.eq]

private lemma trace_fromBlocks_eq {r k : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin r) ℝ) (D : Matrix (Fin k) (Fin k) ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private noncomputable def grassmannGraphBlk {r k : ℕ} (B : BlkTan r k) : BlkMat r k :=
  let A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ)

private lemma grassmannGraphBlk_mem {r k : ℕ} (B : BlkTan r k) :
    grassmannGraphBlk B ∈ grassmannBlockSet r k := by
  set A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  have hu : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
  have hAs : A.IsSymm := isSymm_inv_one_add_transpose_mul_self B
  have hmulA : A * (1 + Bᵀ * B) = 1 := nonsing_inv_mul _ hu
  have hABA : A * A + (A * Bᵀ) * (B * A) = A := by
    calc A * A + (A * Bᵀ) * (B * A)
        = (A * (1 + Bᵀ * B)) * A := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = A := by rw [hmulA, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · change (fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ))ᵀ =
      fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ)
    rw [fromBlocks_transpose, hAs.eq]
    congr 1
    · rw [transpose_mul, hAs.eq]
    · rw [transpose_mul, transpose_transpose, hAs.eq]
    · rw [transpose_mul, transpose_mul, transpose_transpose, hAs.eq, Matrix.mul_assoc]
  · rw [grassmannGraphBlk, fromBlocks_multiply]
    have h12 : A * (A * Bᵀ) + (A * Bᵀ) * (B * A * Bᵀ) = A * Bᵀ := by
      calc A * (A * Bᵀ) + (A * Bᵀ) * (B * A * Bᵀ)
          = (A * A + (A * Bᵀ) * (B * A)) * Bᵀ := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = A * Bᵀ := by rw [hABA]
    have h21 : (B * A) * A + (B * A * Bᵀ) * (B * A) = B * A := by
      calc (B * A) * A + (B * A * Bᵀ) * (B * A)
          = B * (A * A + (A * Bᵀ) * (B * A)) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = B * A := by rw [hABA]
    have h22 : (B * A) * (A * Bᵀ) + (B * A * Bᵀ) * (B * A * Bᵀ) = B * A * Bᵀ := by
      calc (B * A) * (A * Bᵀ) + (B * A * Bᵀ) * (B * A * Bᵀ)
          = B * (A * A + (A * Bᵀ) * (B * A)) * Bᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = B * A * Bᵀ := by rw [hABA]
    rw [hABA, h12, h21, h22]
  · rw [grassmannGraphBlk, trace_fromBlocks_eq]
    have htr : (B * A * Bᵀ).trace = (A * (Bᵀ * B)).trace := by
      rw [Matrix.mul_assoc B A Bᵀ, trace_mul_comm B (A * Bᵀ), Matrix.mul_assoc]
    change A.trace + (B * A * Bᵀ).trace = (r : ℝ)
    rw [htr, ← trace_add, ← Matrix.mul_one A, Matrix.mul_assoc A (1 : Matrix (Fin r) (Fin r) ℝ)
      (Bᵀ * B), Matrix.one_mul, ← Matrix.mul_add, hmulA, trace_one, Fintype.card_fin]

private lemma eq_grassmannGraphBlk_of_mem {r k : ℕ} {Y : BlkMat r k}
    (hY : Y ∈ grassmannBlockSet r k) (hu : IsUnit Y.toBlocks₁₁) :
    Y = grassmannGraphBlk (Y.toBlocks₂₁ * Y.toBlocks₁₁⁻¹) := by
  rcases hY with ⟨hYs, hYidem, hYtr⟩
  set Y₁₁ := Y.toBlocks₁₁
  set Y₁₂ := Y.toBlocks₁₂
  set Y₂₁ := Y.toBlocks₂₁
  set Y₂₂ := Y.toBlocks₂₂
  have hY_eq : fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ = Y := fromBlocks_toBlocks Y
  have hdet : IsUnit Y₁₁.det := (isUnit_iff_isUnit_det _).mp hu
  set B : BlkTan r k := Y₂₁ * Y₁₁⁻¹
  have hY₂₁ : Y₂₁ = B * Y₁₁ := by
    simp only [B, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have htr_eq : fromBlocks Y₁₁ᵀ Y₂₁ᵀ Y₁₂ᵀ Y₂₂ᵀ = fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ := by
    rw [← fromBlocks_transpose, hY_eq, hYs.eq]
  have hY₁₁_symm : Y₁₁.IsSymm := (fromBlocks_inj.mp htr_eq).1
  have hY₁₂ : Y₁₂ = Y₁₁ * Bᵀ := by
    have h12 : Y₂₁ᵀ = Y₁₂ := (fromBlocks_inj.mp htr_eq).2.1
    rw [← h12, hY₂₁, transpose_mul, hY₁₁_symm.eq]
  have hY₂₂_symm : Y₂₂.IsSymm := (fromBlocks_inj.mp htr_eq).2.2.2
  have hsq : fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ * fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ =
      fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ := by rw [hY_eq, hYidem]
  rw [fromBlocks_multiply] at hsq
  obtain ⟨hsq11, -, hsq21, hsq22⟩ := fromBlocks_inj.mp hsq
  have hY₁₁_eq : Y₁₁ = (1 + Bᵀ * B)⁻¹ := by
    have h1 : Y₁₁ * (1 + Bᵀ * B) * Y₁₁ = Y₁₁ := by
      calc Y₁₁ * (1 + Bᵀ * B) * Y₁₁
          = Y₁₁ * Y₁₁ + (Y₁₁ * Bᵀ) * (B * Y₁₁) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = Y₁₁ := by rw [← hY₁₂, ← hY₂₁, hsq11]
    have h2 : (1 + Bᵀ * B) * Y₁₁ = 1 := by
      calc (1 + Bᵀ * B) * Y₁₁
          = Y₁₁⁻¹ * (Y₁₁ * (1 + Bᵀ * B) * Y₁₁) := by
            simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = 1 := by rw [h1, nonsing_inv_mul _ hdet]
    have hub : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
    calc Y₁₁ = (1 + Bᵀ * B)⁻¹ * ((1 + Bᵀ * B) * Y₁₁) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hub, Matrix.one_mul]
      _ = (1 + Bᵀ * B)⁻¹ := by rw [h2, Matrix.mul_one]
  set A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  have hG_mem := grassmannGraphBlk_mem B
  have hG_sq := hG_mem.2.1
  rw [grassmannGraphBlk, fromBlocks_multiply] at hG_sq
  obtain ⟨-, -, hG21, hG22⟩ := fromBlocks_inj.mp hG_sq
  set D : Matrix (Fin k) (Fin k) ℝ := Y₂₂ - B * A * Bᵀ
  have hDB : D * B = 0 := by
    have hsub21 : D * (B * A) = 0 := by
      have halg : D * (B * A) =
          (Y₂₁ * Y₁₁ + Y₂₂ * Y₂₁) - ((B * A) * A + (B * A * Bᵀ) * (B * A)) := by
        rw [hY₂₁, hY₁₁_eq]
        ext i j; simp [D, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply]
      rw [halg, hsq21, hG21, hY₂₁, hY₁₁_eq, sub_self]
    have huA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (hY₁₁_eq ▸ hu)
    calc D * B = D * (B * A) * A⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv _ huA, Matrix.mul_one]
      _ = 0 := by rw [hsub21, Matrix.zero_mul]
  have hBA_symm : (B * A * Bᵀ).IsSymm := by
    have hAs : A.IsSymm := isSymm_inv_one_add_transpose_mul_self B
    rw [Matrix.IsSymm, Matrix.mul_assoc, transpose_mul, transpose_mul, hAs.eq, transpose_transpose,
      ← Matrix.mul_assoc]
  have hDs : D.IsSymm := hY₂₂_symm.sub hBA_symm
  have hBtD : Bᵀ * D = 0 := by
    rw [← hDs.eq, ← transpose_mul, hDB, transpose_zero]
  have hDD : D * D = D := by
    have hY₂₂_split : Y₂₂ = B * A * Bᵀ + D := by simp [D]
    have h1 : (B * A * Bᵀ) * D = 0 := by rw [Matrix.mul_assoc, hBtD, Matrix.mul_zero]
    have h2 : D * (B * A * Bᵀ) = 0 := by
      calc D * (B * A * Bᵀ) = (D * B) * (A * Bᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hDB, Matrix.zero_mul]
    have h3 : Y₂₁ * Y₁₂ + Y₂₂ * Y₂₂ = B * A * Bᵀ + D * D := by
      rw [hY₂₁, hY₁₂, hY₁₁_eq, hY₂₂_split, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        h1, h2, add_zero, zero_add, ← add_assoc]
      have hG22' : (B * A) * (A * Bᵀ) + (B * A * Bᵀ) * (B * A * Bᵀ) = B * A * Bᵀ := by
        simpa [A, Matrix.mul_assoc] using hG22
      rw [hG22']
    calc D * D = (B * A * Bᵀ + D * D) - B * A * Bᵀ :=
          (add_sub_cancel_left (B * A * Bᵀ) (D * D)).symm
      _ = Y₂₂ - B * A * Bᵀ := by rw [← h3, hsq22]
      _ = D := rfl
  have hD_tr : D.trace = 0 := by
    have htrG := hG_mem.2.2
    rw [grassmannGraphBlk, trace_fromBlocks_eq] at htrG
    have htrY : Y₁₁.trace + Y₂₂.trace = (r : ℝ) := by
      rw [← trace_fromBlocks_eq Y₁₁ Y₁₂ Y₂₁ Y₂₂, hY_eq, hYtr]
    rw [hY₁₁_eq] at htrY
    simp only [D, trace_sub]
    linarith
  have hD_zero : D = 0 := by
    have hnorm : ‖D‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, hDs.eq, hDD, hD_tr]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hY₂₂ : Y₂₂ = B * A * Bᵀ := sub_eq_zero.mp hD_zero
  rw [← hY_eq, hY₁₁_eq, hY₁₂, hY₂₁, hY₂₂]
  simp only [hY₁₁_eq, grassmannGraphBlk, A]

private noncomputable def toBlocks11CLM (r k : ℕ) : BlkMat r k →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def toBlocks12CLM (r k : ℕ) : BlkMat r k →L[ℝ] Matrix (Fin r) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₁₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def toBlocks21CLM (r k : ℕ) : BlkMat r k →L[ℝ] Matrix (Fin k) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₂₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def toBlocks22CLM (r k : ℕ) : BlkMat r k →L[ℝ] Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₂₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def fromBlocksCLM (r k : ℕ) :
    (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin k) ℝ ×
      Matrix (Fin k) (Fin r) ℝ × Matrix (Fin k) (Fin k) ℝ) →L[ℝ] BlkMat r k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ fromBlocks p.1 p.2.1 p.2.2.1 p.2.2.2
      map_add' := fun p q ↦ by simp [fromBlocks_add]
      map_smul' := fun c p ↦ by simp [fromBlocks_smul] }

private noncomputable def blkChartFun {r k : ℕ} (Y : BlkMat r k) : BlkTan r k × BlkRes r k :=
  let B : BlkTan r k := Y.toBlocks₂₁ * Y.toBlocks₁₁⁻¹
  let A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  (B, (Y.toBlocks₁₁ - A, Y.toBlocks₁₂ - A * Bᵀ, Y.toBlocks₂₂ - B * A * Bᵀ))

private noncomputable def blkChartInv {r k : ℕ} (p : BlkTan r k × BlkRes r k) : BlkMat r k :=
  let B := p.1
  let A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  let M₁₁ := A + p.2.1
  fromBlocks M₁₁ (A * Bᵀ + p.2.2.1) (B * M₁₁) (B * A * Bᵀ + p.2.2.2)

private lemma contDiff_inv_one_add_gram (r k : ℕ) :
    ContDiff ℝ ∞ (fun B : BlkTan r k ↦ ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro B
  have hgram : ContDiff ℝ ∞ (fun X : BlkTan r k ↦ (1 : Matrix (Fin r) (Fin r) ℝ) + Xᵀ * X) :=
    contDiff_const.add (contDiff_matrix_mul (contDiff_matrix_transpose contDiff_id) contDiff_id)
  exact contDiffAt_matrix_inv hgram.contDiffAt (isUnit_one_add_transpose_mul_self B)

private lemma contDiffAt_matrix_mul' {E l m p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype l] [Fintype m] [Fintype p] {f : E → Matrix l m ℝ} {g : E → Matrix m p ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y ↦ f y * g y) x :=
  (mulCLMGen l m p).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.prodMk hg)

private lemma contDiffOn_blkChartFun (r k : ℕ) :
    ContDiffOn ℝ ∞ (blkChartFun (r := r) (k := k)) {Y : BlkMat r k | IsUnit Y.toBlocks₁₁} := by
  intro Y hY
  have h11_inv : ContDiffAt ℝ ∞ (fun Z : BlkMat r k ↦ Z.toBlocks₁₁⁻¹) Y :=
    contDiffAt_matrix_inv (toBlocks11CLM r k).contDiff.contDiffAt hY
  have hB : ContDiffAt ℝ ∞ (fun Z : BlkMat r k ↦ Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) Y :=
    contDiffAt_matrix_mul' (toBlocks21CLM r k).contDiff.contDiffAt h11_inv
  have hA : ContDiffAt ℝ ∞
      (fun Z : BlkMat r k ↦
        ((1 : Matrix (Fin r) (Fin r) ℝ) +
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ * (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹) Y :=
    (contDiff_inv_one_add_gram r k).contDiffAt.comp Y hB
  have hBt : ContDiffAt ℝ ∞ (fun Z : BlkMat r k ↦ (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ) Y :=
    (transposeCLMGen (Fin k) (Fin r)).contDiff.contDiffAt.comp Y hB
  have hABt : ContDiffAt ℝ ∞
      (fun Z : BlkMat r k ↦
        ((1 : Matrix (Fin r) (Fin r) ℝ) +
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ * (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ) Y :=
    contDiffAt_matrix_mul' hA hBt
  have hBA : ContDiffAt ℝ ∞
      (fun Z : BlkMat r k ↦
        (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) *
          ((1 : Matrix (Fin r) (Fin r) ℝ) +
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ * (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹) Y :=
    contDiffAt_matrix_mul' hB hA
  have hBABt : ContDiffAt ℝ ∞
      (fun Z : BlkMat r k ↦
        (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) *
          ((1 : Matrix (Fin r) (Fin r) ℝ) +
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ * (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ) Y :=
    contDiffAt_matrix_mul' hBA hBt
  have htot := hB.prodMk (((toBlocks11CLM r k).contDiff.contDiffAt.sub hA).prodMk
    (((toBlocks12CLM r k).contDiff.contDiffAt.sub hABt).prodMk
      ((toBlocks22CLM r k).contDiff.contDiffAt.sub hBABt)))
  exact htot.contDiffWithinAt

private lemma contDiff_blkChartInv (r k : ℕ) :
    ContDiff ℝ ∞ (blkChartInv (r := r) (k := k)) := by
  have hB : ContDiff ℝ ∞ (fun p : BlkTan r k × BlkRes r k ↦ p.1) := contDiff_fst
  have hBt : ContDiff ℝ ∞ (fun p : BlkTan r k × BlkRes r k ↦ p.1ᵀ) :=
    contDiff_matrix_transpose hB
  have hA : ContDiff ℝ ∞
      (fun p : BlkTan r k × BlkRes r k ↦ ((1 : Matrix (Fin r) (Fin r) ℝ) + p.1ᵀ * p.1)⁻¹) :=
    (contDiff_inv_one_add_gram r k).comp hB
  have hR11 : ContDiff ℝ ∞ (fun p : BlkTan r k × BlkRes r k ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hR12 : ContDiff ℝ ∞ (fun p : BlkTan r k × BlkRes r k ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hR22 : ContDiff ℝ ∞ (fun p : BlkTan r k × BlkRes r k ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hM11 := hA.add hR11
  have hM12 := (contDiff_matrix_mul hA hBt).add hR12
  have hM21 := contDiff_matrix_mul hB hM11
  have hM22 := (contDiff_matrix_mul (contDiff_matrix_mul hB hA) hBt).add hR22
  exact (fromBlocksCLM r k).contDiff.comp (hM11.prodMk (hM12.prodMk (hM21.prodMk hM22)))

private lemma isOpen_isUnit_matrix {m : ℕ} :
    IsOpen {M : Matrix (Fin m) (Fin m) ℝ | IsUnit M} := by
  have heq : {M : Matrix (Fin m) (Fin m) ℝ | IsUnit M} = {M | M.det ≠ 0} := by
    ext M; simp [isUnit_iff_isUnit_det]
  rw [heq]
  have hcd : ContDiff ℝ ∞ (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.det) := by
    refine ContDiff.matrix_det fun i j ↦ ?_
    exact (LinearMap.toContinuousLinearMap
      { toFun := fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).contDiff
  exact isOpen_ne.preimage hcd.continuous

private noncomputable def grassmannBlkSliceChart (r k : ℕ) :
    OpenPartialHomeomorph (BlkMat r k) (BlkTan r k × BlkRes r k) where
  toFun := blkChartFun
  invFun := blkChartInv
  source := {Y : BlkMat r k | IsUnit Y.toBlocks₁₁}
  target := {p : BlkTan r k × BlkRes r k | IsUnit ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)}
  map_source' := fun Y hY ↦ by
    dsimp only [blkChartFun, mem_ofPred_eq]
    rw [add_sub_cancel]
    exact hY
  map_target' := fun p hp ↦ hp
  left_inv' := fun Y hY ↦ by
    have hdet : IsUnit Y.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).mp hY
    dsimp only [blkChartFun, blkChartInv]
    simp only [add_sub_cancel, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
    exact fromBlocks_toBlocks Y
  right_inv' := fun ⟨B, R₁₁, R₁₂, R₂₂⟩ hp ↦ by
    have hdet : IsUnit (((1 + Bᵀ * B)⁻¹ + R₁₁).det) := (isUnit_iff_isUnit_det _).mp hp
    dsimp only [blkChartFun, blkChartInv]
    have hB : B * ((1 + Bᵀ * B)⁻¹ + R₁₁) * ((1 + Bᵀ * B)⁻¹ + R₁₁)⁻¹ = B := by
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    have h11 : (fromBlocks ((1 + Bᵀ * B)⁻¹ + R₁₁) ((1 + Bᵀ * B)⁻¹ * Bᵀ + R₁₂)
        (B * ((1 + Bᵀ * B)⁻¹ + R₁₁)) (B * (1 + Bᵀ * B)⁻¹ * Bᵀ + R₂₂)).toBlocks₁₁ =
        (1 + Bᵀ * B)⁻¹ + R₁₁ := rfl
    have h12 : (fromBlocks ((1 + Bᵀ * B)⁻¹ + R₁₁) ((1 + Bᵀ * B)⁻¹ * Bᵀ + R₁₂)
        (B * ((1 + Bᵀ * B)⁻¹ + R₁₁)) (B * (1 + Bᵀ * B)⁻¹ * Bᵀ + R₂₂)).toBlocks₁₂ =
        (1 + Bᵀ * B)⁻¹ * Bᵀ + R₁₂ := rfl
    have h21 : (fromBlocks ((1 + Bᵀ * B)⁻¹ + R₁₁) ((1 + Bᵀ * B)⁻¹ * Bᵀ + R₁₂)
        (B * ((1 + Bᵀ * B)⁻¹ + R₁₁)) (B * (1 + Bᵀ * B)⁻¹ * Bᵀ + R₂₂)).toBlocks₂₁ =
        B * ((1 + Bᵀ * B)⁻¹ + R₁₁) := rfl
    have h22 : (fromBlocks ((1 + Bᵀ * B)⁻¹ + R₁₁) ((1 + Bᵀ * B)⁻¹ * Bᵀ + R₁₂)
        (B * ((1 + Bᵀ * B)⁻¹ + R₁₁)) (B * (1 + Bᵀ * B)⁻¹ * Bᵀ + R₂₂)).toBlocks₂₂ =
        B * (1 + Bᵀ * B)⁻¹ * Bᵀ + R₂₂ := rfl
    rw [h11, h12, h21, h22, hB]
    simp only [add_sub_cancel_left]
  open_source := isOpen_isUnit_matrix.preimage (toBlocks11CLM r k).continuous
  open_target := isOpen_isUnit_matrix.preimage
    (((contDiff_inv_one_add_gram r k).comp contDiff_fst).add
      (contDiff_fst.comp contDiff_snd)).continuous
  continuousOn_toFun := (contDiffOn_blkChartFun r k).continuousOn
  continuousOn_invFun := (contDiff_blkChartInv r k).continuous.continuousOn

private lemma grassmannBlkSliceChart_isSlice (r k : ℕ) :
    TauCeti.IsSliceChart (grassmannBlkSliceChart r k)
      (Set.univ ×ˢ ({0} : Set (BlkRes r k))) (grassmannBlockSet r k) := by
  refine TauCeti.isSliceChart_iff.2 fun Y hY ↦ ?_
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]
  constructor
  · intro hY_mem
    have heq := eq_grassmannGraphBlk_of_mem hY_mem hY
    set B := Y.toBlocks₂₁ * Y.toBlocks₁₁⁻¹
    have h11 : Y.toBlocks₁₁ = (1 + Bᵀ * B)⁻¹ := by
      simpa [grassmannGraphBlk] using congrArg Matrix.toBlocks₁₁ heq
    have h12 : Y.toBlocks₁₂ = (1 + Bᵀ * B)⁻¹ * Bᵀ := by
      simpa [grassmannGraphBlk] using congrArg Matrix.toBlocks₁₂ heq
    have h22 : Y.toBlocks₂₂ = B * (1 + Bᵀ * B)⁻¹ * Bᵀ := by
      simpa [grassmannGraphBlk] using congrArg Matrix.toBlocks₂₂ heq
    change (Y.toBlocks₁₁ - (1 + Bᵀ * B)⁻¹, Y.toBlocks₁₂ - (1 + Bᵀ * B)⁻¹ * Bᵀ,
      Y.toBlocks₂₂ - B * (1 + Bᵀ * B)⁻¹ * Bᵀ) = (0, 0, 0)
    simp [h11, h12, h22]
  · intro hzero
    have hlinv := (grassmannBlkSliceChart r k).left_inv hY
    have heq : grassmannBlkSliceChart r k Y = ((grassmannBlkSliceChart r k Y).1, 0) :=
      Prod.ext rfl hzero
    rw [heq] at hlinv
    rw [← hlinv]
    change blkChartInv ((grassmannBlkSliceChart r k Y).1, (0, 0, 0)) ∈ grassmannBlockSet r k
    have hinv0 : blkChartInv ((grassmannBlkSliceChart r k Y).1, (0, 0, 0)) =
        grassmannGraphBlk (grassmannBlkSliceChart r k Y).1 := by
      simp [blkChartInv, grassmannGraphBlk]
    rw [hinv0]
    exact grassmannGraphBlk_mem _

private noncomputable def orthBlockEquiv {n r : ℕ} (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] BlkMat r (n - r) :=
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X ↦ Matrix.submatrix (Uᵀ * X * U) σ σ
      invFun := fun Y ↦ U * Matrix.submatrix Y σ.symm σ.symm * Uᵀ
      left_inv := fun X ↦ by
        simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y ↦ by
        dsimp only
        have hmid : Uᵀ * (U * Matrix.submatrix Y σ.symm σ.symm * Uᵀ) * U =
            Matrix.submatrix Y σ.symm σ.symm := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
            Matrix.mul_one]
        rw [hmid]
        simp [Matrix.submatrix_submatrix]
      map_add' := fun X₁ X₂ ↦ by
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        ext i j; simp }

private lemma orthBlockEquiv_stdProj {n r : ℕ} (hr : r ≤ n)
    {P₀ U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hPU : P₀ = U * stdGrassmannProj n r * Uᵀ) :
    orthBlockEquiv hr hU P₀ = fromBlocks 1 0 0 0 := by
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hmid : Uᵀ * P₀ * U = stdGrassmannProj n r := by
    rw [hPU]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, Matrix.mul_one]
  change Matrix.submatrix (Uᵀ * P₀ * U) σ σ = fromBlocks 1 0 0 0
  rw [hmid]
  ext (i | i) (j | j)
  · simp [σ, stdGrassmannProj_apply, finSumFinEquiv_apply_left, Fin.ext_iff, Matrix.one_apply]
  · have hne : (i : ℕ) ≠ r + (j : ℕ) := by omega
    simp [σ, stdGrassmannProj_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.ext_iff, hne]
  · have hne : r + (i : ℕ) ≠ (j : ℕ) := by omega
    simp [σ, stdGrassmannProj_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.ext_iff, hne]
  · have hlt : ¬ r + (i : ℕ) < r := by omega
    simp [σ, stdGrassmannProj_apply, finSumFinEquiv_apply_right, Fin.ext_iff, hlt]

private lemma orthBlockEquiv_mem_iff {n r : ℕ} (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ grassmannProjSet n r ↔ orthBlockEquiv hr hU X ∈ grassmannBlockSet r (n - r) := by
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  let L := orthBlockEquiv hr hU
  have hL_apply : ∀ Z, L Z = Matrix.submatrix (Uᵀ * Z * U) σ σ := fun _ ↦ rfl
  have hL_mul : ∀ A B, L (A * B) = L A * L B := fun A B ↦ by
    have hmid : Uᵀ * (A * B) * U = (Uᵀ * A * U) * (Uᵀ * B * U) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul]
    rw [hL_apply, hL_apply, hL_apply, hmid]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp σ fun m ↦ (Uᵀ * A * U) (σ i) m * (Uᵀ * B * U) m (σ j)).symm
  have hL_tr_mat : ∀ A, (L A)ᵀ = L Aᵀ := fun A ↦ by
    rw [hL_apply, hL_apply]
    ext i j
    simp only [transpose_apply, Matrix.submatrix_apply, Matrix.mul_assoc]
    have h1 : (Uᵀ * (A * U)) (σ j) (σ i) = ((Uᵀ * (A * U))ᵀ) (σ i) (σ j) := rfl
    rw [h1, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hL_trace : ∀ A, (L A).trace = A.trace := fun A ↦ by
    rw [hL_apply]
    have h1 : (Matrix.submatrix (Uᵀ * A * U) σ σ).trace = (Uᵀ * A * U).trace :=
      Equiv.sum_comp σ fun m ↦ (Uᵀ * A * U) m m
    rw [h1, Matrix.trace_mul_comm (Uᵀ * A) U, ← Matrix.mul_assoc U Uᵀ A, hUUt, Matrix.one_mul]
  rw [mem_grassmannProjSet_iff_trace, grassmannBlockSet, mem_ofPred_eq]
  refine ⟨fun ⟨hS, hI, hT⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hS, hI, hT⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [IsSymm, hL_tr_mat, hS.eq]
  · rw [← hL_mul, hI]
  · rw [hL_trace, hT]
  · rw [IsSymm]; exact L.injective (by rw [← hL_tr_mat, hS.eq])
  · exact L.injective (by rw [hL_mul, hI])
  · rw [← hL_trace, hT]

/-- The real projector Grassmannian `Matrix.grassmannProjSet n r` is a $C^\infty$ embedded
submanifold of `Matrix (Fin n) (Fin n) ℝ` of dimension `r * (n - r)`. -/
theorem isEmbeddedSubmanifold_grassmannProjSet (n r : ℕ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (r * (n - r)) (grassmannProjSet n r) := by
  have hfin_E : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n * n := by
    simp [Module.finrank_matrix]
  by_cases hr : r ≤ n
  · set k := n - r
    have hfin_F : Module.finrank ℝ (BlkTan r k) = r * k := by
      simp [BlkTan, Module.finrank_matrix, Nat.mul_comm]
    have hfin_G : Module.finrank ℝ (BlkTan r k) + Module.finrank ℝ (BlkRes r k) =
        Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) := by
      simp only [BlkTan, BlkRes, hfin_E, Module.finrank_prod, Module.finrank_matrix,
        Fintype.card_fin, Module.finrank_self, mul_one]
      have hnk : r + k = n := Nat.add_sub_of_le hr
      nlinarith
    refine Manifold.isEmbeddedSubmanifold_of_sliceCharts hfin_F hfin_G fun P₀ hP₀ ↦ ?_
    obtain ⟨U, hU, hPU⟩ := exists_orth_conj_stdProj_of_mem_grassmannProjSet hP₀
    let L := orthBlockEquiv hr hU
    let e₀ := grassmannBlkSliceChart r k
    let e := L.toHomeomorph.toOpenPartialHomeomorph.trans e₀
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · simp only [e, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage,
        Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph]
      change IsUnit (L P₀).toBlocks₁₁
      rw [orthBlockEquiv_stdProj hr hU hPU]
      change IsUnit (1 : Matrix (Fin r) (Fin r) ℝ)
      exact isUnit_one
    · refine TauCeti.isSliceChart_iff.2 fun X hX ↦ ?_
      simp only [e, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage,
        Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph] at hX
      rw [orthBlockEquiv_mem_iff hr hU X]
      exact (grassmannBlkSliceChart_isSlice r k).mem_iff hX
    · have he_eq : (⇑e : Matrix (Fin n) (Fin n) ℝ → BlkTan r k × BlkRes r k) = e₀ ∘ L := rfl
      rw [he_eq]
      exact ((contDiffOn_blkChartFun r k).comp L.contDiff.contDiffOn fun X hX ↦ by
        simp only [e, OpenPartialHomeomorph.trans_source,
          Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage,
          Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph] at hX
        exact hX).contMDiffOn
    · have hesymm : (⇑e.symm : BlkTan r k × BlkRes r k → Matrix (Fin n) (Fin n) ℝ) =
          L.symm ∘ blkChartInv := rfl
      rw [hesymm]
      exact (L.symm.contDiff.comp (contDiff_blkChartInv r k)).contDiffOn.contMDiffOn
  · have hempty : grassmannProjSet n r = ∅ := by
      rw [← not_nonempty_iff_eq_empty, nonempty_grassmannProjSet_iff]
      exact hr
    rw [hempty]
    refine Manifold.isEmbeddedSubmanifold_empty _ _ ?_
    rw [hfin_E, Nat.sub_eq_zero_of_le (le_of_not_ge hr), Nat.mul_zero]
    exact Nat.zero_le _

/-- At every `P ∈ grassmannProjSet n r`, the intrinsic submanifold tangent subspace mapped via
`NormedSpace.fromTangentSpace P` agrees as a set with `Matrix.grassmannTangentSubspace P`. -/
theorem submanifoldTangentSubspace_grassmannProjSet {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ grassmannProjSet n r) :
    ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (grassmannProjSet n r) P).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) P).toLinearMap : Set (Matrix (Fin n) (Fin n) ℝ)) =
      (grassmannTangentSubspace P : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let S₀ := Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
    (grassmannProjSet n r) P
  let S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    S₀.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) P).toLinearMap
  have hfin_S : Module.finrank ℝ S = Module.finrank ℝ S₀ :=
    Submodule.equivMapOfInjective (NormedSpace.fromTangentSpace (𝕜 := ℝ) P).toLinearMap
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) P).injective S₀ |>.symm.finrank_eq
  let W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    { carrier := {H : Matrix (Fin n) (Fin n) ℝ | H.IsSymm ∧ P * H + H * P = H}
      add_mem' := fun {A B} hA hB ↦ ⟨hA.1.add hB.1, by
        rw [Matrix.mul_add, Matrix.add_mul]
        calc P * A + P * B + (A * P + B * P) = (P * A + A * P) + (P * B + B * P) := by abel
          _ = A + B := by rw [hA.2, hB.2]⟩
      zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
      smul_mem' := fun c {A} hA ↦ ⟨by rw [IsSymm, transpose_smul, hA.1.eq], by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hA.2]⟩ }
  have hcone_sub : tangentConeAt ℝ (grassmannProjSet n r) P ⊆
      (W : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    intro v hv
    rw [mem_tangentConeAt_iff_exists_seq] at hv
    obtain ⟨c, d, hd_lim, hd_mem, hcd_lim⟩ := hv
    have hsymm_ev : ∀ᶠ k in atTop, (c k • d k)ᵀ = c k • d k := by
      filter_upwards [hd_mem] with k hk
      have hdk : (d k)ᵀ = d k := by
        calc (d k)ᵀ = (P + d k)ᵀ - Pᵀ := by rw [transpose_add, add_sub_cancel_left]
          _ = d k := by rw [hk.1.eq, hP.1.eq, add_sub_cancel_left]
      rw [transpose_smul, hdk]
    have hv_symm : v.IsSymm := tendsto_nhds_unique
      (((transposeCLMGen (Fin n) (Fin n)).continuous.tendsto v).comp hcd_lim)
      (hcd_lim.congr' (hsymm_ev.mono fun _ h ↦ h.symm))
    have hidem_ev : ∀ᶠ k in atTop,
        P * (c k • d k) + (c k • d k) * P + (c k • d k) * d k = c k • d k := by
      filter_upwards [hd_mem] with k hk
      have hsq : P * d k + d k * P + d k * d k = d k := by
        have hexp : (P + d k) * (P + d k) = P * P + (P * d k + d k * P + d k * d k) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
        have h1 := hk.2.1
        rw [hexp, hP.2.1] at h1
        exact add_left_cancel h1
      calc P * (c k • d k) + (c k • d k) * P + (c k • d k) * d k
          = c k • (P * d k + d k * P + d k * d k) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_add, smul_add]
        _ = c k • d k := by rw [hsq]
    have hmul_lim : Tendsto (fun k ↦
        P * (c k • d k) + (c k • d k) * P + (c k • d k) * d k) atTop (𝓝 (P * v + v * P)) := by
      have h1 : Tendsto (fun k ↦ P * (c k • d k)) atTop (𝓝 (P * v)) :=
        ((mulCLMGen (Fin n) (Fin n) (Fin n) P).continuous.tendsto v).comp hcd_lim
      have h2 : Tendsto (fun k ↦ (c k • d k) * P) atTop (𝓝 (v * P)) :=
        (((mulCLMGen (Fin n) (Fin n) (Fin n)).flip P).continuous.tendsto v).comp hcd_lim
      have h3 : Tendsto (fun k ↦ (c k • d k) * d k) atTop (𝓝 0) := by
        have h3' :=
          (((mulCLMGen (Fin n) (Fin n) (Fin n)).isBoundedBilinearMap.continuous.tendsto
            (v, 0)).comp (hcd_lim.prodMk_nhds hd_lim))
        have hmul0 : mulCLMGen (Fin n) (Fin n) (Fin n) v 0 = 0 := by simp [mulCLMGen_apply]
        rw [← hmul0]
        exact h3'
      simpa using (h1.add h2).add h3
    exact ⟨hv_symm, tendsto_nhds_unique hmul_lim (hcd_lim.congr' (hidem_ev.mono fun _ h ↦ h.symm))⟩
  have hle : S ≤ W := by
    intro v hv
    rcases hv with ⟨u, hu, rfl⟩
    have h1 := congrArg SetLike.coe
      (Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt
        𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (grassmannProjSet n r) P)
    rw [TauCeti.mtangentConeAt_eq_tangentConeAt] at h1
    dsimp only [S₀] at hu
    rw [h1] at hu
    exact (Submodule.span_le.mpr hcone_sub) hu
  let eW : ↥W ≃ₗ[ℝ] ↥(grassmannTangentSubspace P) :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩, invFun := fun w ↦ ⟨w.1, w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦ Subtype.ext <| by
        change c • v.1 = frobeniusInnerProductSpace.toNormedSpace.toModule.smul c v.1
        exact (frobenius_smul_eq_smul c v.1).symm }
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hfin_eq : Module.finrank ℝ S = Module.finrank ℝ W := by
    rw [hfin_S, (isEmbeddedSubmanifold_grassmannProjSet n r).finrank_submanifoldTangentSubspace
      h1le hP, eW.finrank_eq, finrank_grassmannTangentSubspace hP]
  exact congrArg SetLike.coe (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)

end GrassmannSubmanifold

/-! ### 3. Canonical induced smooth manifold structures and tangent-space CLEs -/

section InducedManifoldsAndTangent

/-- Canonical induced `ChartedSpace` structure on `↥(Matrix.stiefelMatrixSet (Fin n) (Fin r))`
modeled on `Fin (Matrix.stiefelDim n r) → ℝ`. -/
noncomputable instance instChartedSpaceStiefelMatrixSet (n r : ℕ) :
    ChartedSpace (Fin (stiefelDim n r) → ℝ) ↥(stiefelMatrixSet (Fin n) (Fin r)) :=
  (isEmbeddedSubmanifold_stiefelMatrixSet n r).exists_inducedManifold_smoothEmbedding.choose

/-- Canonical $C^\infty$ `IsManifold` structure on `↥(Matrix.stiefelMatrixSet (Fin n) (Fin r))`. -/
instance instIsManifoldStiefelMatrixSet (n r : ℕ) :
    IsManifold 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) ∞ ↥(stiefelMatrixSet (Fin n) (Fin r)) :=
  (isEmbeddedSubmanifold_stiefelMatrixSet n r).exists_inducedManifold_smoothEmbedding.choose_spec.1

/-- The subtype inclusion `↥(stiefelMatrixSet (Fin n) (Fin r)) → Matrix (Fin n) (Fin r) ℝ` is a
$C^\infty$ smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_stiefelMatrixSet (n r : ℕ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (stiefelDim n r) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ) ∞
      (Subtype.val : ↥(stiefelMatrixSet (Fin n) (Fin r)) → Matrix (Fin n) (Fin r) ℝ) :=
  (isEmbeddedSubmanifold_stiefelMatrixSet n r).exists_inducedManifold_smoothEmbedding.choose_spec.2

/-- Canonical induced `ChartedSpace` structure on `↥(Matrix.grassmannProjSet n r)` modeled on
`Fin (r * (n - r)) → ℝ`. -/
noncomputable instance instChartedSpaceGrassmannProjSet (n r : ℕ) :
    ChartedSpace (Fin (r * (n - r)) → ℝ) ↥(grassmannProjSet n r) :=
  (isEmbeddedSubmanifold_grassmannProjSet n r).exists_inducedManifold_smoothEmbedding.choose

/-- Canonical $C^\infty$ `IsManifold` structure on `↥(Matrix.grassmannProjSet n r)`. -/
instance instIsManifoldGrassmannProjSet (n r : ℕ) :
    IsManifold 𝓘(ℝ, Fin (r * (n - r)) → ℝ) ∞ ↥(grassmannProjSet n r) :=
  (isEmbeddedSubmanifold_grassmannProjSet n r).exists_inducedManifold_smoothEmbedding.choose_spec.1

/-- The subtype inclusion `↥(grassmannProjSet n r) → Matrix (Fin n) (Fin n) ℝ` is a $C^\infty$
smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_grassmannProjSet (n r : ℕ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (r * (n - r)) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (Subtype.val : ↥(grassmannProjSet n r) → Matrix (Fin n) (Fin n) ℝ) :=
  (isEmbeddedSubmanifold_grassmannProjSet n r).exists_inducedManifold_smoothEmbedding.choose_spec.2

private lemma mvfderiv_comp_subtypeVal_zero {d : ℕ} {M A B : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : M → A} (hι : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, A) ∞ ι)
    {g : A → B} {g' : A →L[ℝ] B} {x : M} (hg : HasFDerivAt g g' (ι x))
    (hc : ∀ y : M, g (ι y) = 0) (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :
    g' (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι x)
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, A) ι x v)) = 0 := by
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, Fin d → ℝ))
    hg.differentiableAt ((hι x).mdifferentiableAt hne0) v
  have hfun : (g ∘ ι) =ᶠ[𝓝 x] fun _ ↦ (0 : B) := Eventually.of_forall hc
  have hlhs : mvfderiv 𝓘(ℝ, Fin d → ℝ) (g ∘ ι) x v = 0 := by
    rw [hfun.mvfderiv_eq]
    change mvfderiv 𝓘(ℝ, Fin d → ℝ) (fun _ ↦ (0 : B)) x v = 0
    rw [mvfderiv_const, zero_apply]
  rw [hlhs, hg.fderiv, mvfderiv_apply_eq_mfderiv_apply] at hcomp
  exact hcomp.symm

private noncomputable def tangentCLEOfSubmanifold {d : ℕ} {S A : Type*} [TopologicalSpace S]
    [ChartedSpace (Fin d → ℝ) S] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {ι : S → A}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, A) ∞ ι) {x : S} (W : Submodule ℝ A)
    (hdim : Module.finrank ℝ W = d)
    (hmem : ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℝ) x,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι x)
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, A) ι x v) ∈ W) :
    TangentSpace 𝓘(ℝ, Fin d → ℝ) x ≃L[ℝ] ↥W := by
  let L : TangentSpace 𝓘(ℝ, Fin d → ℝ) x →L[ℝ] A :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι x)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, A) ι x)
  let f : TangentSpace 𝓘(ℝ, Fin d → ℝ) x →ₗ[ℝ] ↥W :=
    { toFun := fun v ↦ ⟨L v, hmem v⟩
      map_add' := fun u v ↦ Subtype.ext (L.map_add u v)
      map_smul' := fun c v ↦ Subtype.ext <| L.map_smul c v }
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hinj : Function.Injective f := fun u v huv ↦
    (hι.isImmersion.mfderiv_injective hne0 x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι x)).injective (congrArg Subtype.val huv))
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℝ) x) = Module.finrank ℝ ↥W := by
    change Module.finrank ℝ (Fin d → ℝ) = _; rw [Module.finrank_fin_fun, hdim]
  let e : TangentSpace 𝓘(ℝ, Fin d → ℝ) x ≃ₗ[ℝ] ↥W :=
    LinearEquiv.ofBijective f
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact { e with
    continuous_toFun := L.continuous.subtype_mk _
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma mfderiv_subtypeVal_mem_stiefelTangentSubspace {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r)))
    (v : TangentSpace 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) Q) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) Q.1
      (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
        Subtype.val Q v) ∈ stiefelTangentSubspace Q.1 := by
  have hz := mvfderiv_comp_subtypeVal_zero
    (isSmoothEmbedding_subtypeVal_stiefelMatrixSet n r).contMDiff
    (hasFDerivAt_gram Q.1) (fun y ↦ sub_eq_zero.mpr (isOrthonormalCols_iff.mp
      (mem_stiefelMatrixSet_iff.mp y.2))) v
  rw [mem_stiefelTangentSubspace_iff]
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    transposeCLMGen_apply, mulCLMGen_apply] using hz

/-- Continuous linear equivalence identifying the intrinsic manifold tangent space at
`Q : ↥(stiefelMatrixSet (Fin n) (Fin r))` with `↥(Matrix.stiefelTangentSubspace Q.1)`. -/
noncomputable def stiefelTangentCLE {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r))) :
    TangentSpace 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) Q ≃L[ℝ] ↥(stiefelTangentSubspace Q.1) :=
  let W : Submodule ℝ (Matrix (Fin n) (Fin r) ℝ) :=
    { carrier := {D | Dᵀ * Q.1 + Q.1ᵀ * D = 0}
      add_mem' := fun {A B} hA hB ↦ by
        change (A + B)ᵀ * Q.1 + Q.1ᵀ * (A + B) = 0
        rw [transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc Aᵀ * Q.1 + Bᵀ * Q.1 + (Q.1ᵀ * A + Q.1ᵀ * B) =
            (Aᵀ * Q.1 + Q.1ᵀ * A) + (Bᵀ * Q.1 + Q.1ᵀ * B) := by abel
          _ = 0 := by rw [hA, hB, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {A} hA ↦ by
        change (c • A)ᵀ * Q.1 + Q.1ᵀ * (c • A) = 0
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero] }
  let eW : ↥W ≃ₗ[ℝ] ↥(stiefelTangentSubspace Q.1) :=
    { toFun := fun v ↦ ⟨v.1, mem_stiefelTangentSubspace_iff.mpr v.2⟩
      invFun := fun w ↦ ⟨w.1, mem_stiefelTangentSubspace_iff.mp w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦ Subtype.ext <| by
        change c • v.1 = frobeniusInnerProductSpace.toNormedSpace.toModule.smul c v.1
        exact (frobenius_smul_eq_smul c v.1).symm }
  let e0 := tangentCLEOfSubmanifold (isSmoothEmbedding_subtypeVal_stiefelMatrixSet n r) W
    (eW.finrank_eq.trans (finrank_stiefelTangentSubspace Q.2))
    (fun v ↦ mem_stiefelTangentSubspace_iff.mp (mfderiv_subtypeVal_mem_stiefelTangentSubspace Q v))
  let eW_cle : ↥W ≃L[ℝ] ↥(stiefelTangentSubspace Q.1) :=
    { eW with
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  e0.trans eW_cle

/-- `Matrix.stiefelTangentCLE` acts via `mfderiv Subtype.val`. -/
@[simp]
theorem coe_stiefelTangentCLE_apply {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r)))
    (v : TangentSpace 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) Q) :
    (stiefelTangentCLE Q v : Matrix (Fin n) (Fin r) ℝ) =
      NormedSpace.fromTangentSpace Q.1
        (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
          Subtype.val Q v) := by rfl

private lemma mfderiv_subtypeVal_mem_grassmannTangentSubspace {n r : ℕ}
    (P : ↥(grassmannProjSet n r))
    (v : TangentSpace 𝓘(ℝ, Fin (r * (n - r)) → ℝ) P) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) P.1
      (mfderiv 𝓘(ℝ, Fin (r * (n - r)) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        Subtype.val P v) ∈ grassmannTangentSubspace P.1 := by
  have h1 := mvfderiv_comp_subtypeVal_zero
    (isSmoothEmbedding_subtypeVal_grassmannProjSet n r).contMDiff
    ((transposeCLMGen (Fin n) (Fin n)).hasFDerivAt.sub (hasFDerivAt_id P.1))
    (fun y ↦ sub_eq_zero.mpr y.2.1.eq) v
  have h2 := mvfderiv_comp_subtypeVal_zero
    (isSmoothEmbedding_subtypeVal_grassmannProjSet n r).contMDiff
    ((hasFDerivAt_matrix_mul (hasFDerivAt_id P.1) (hasFDerivAt_id P.1)).sub (hasFDerivAt_id P.1))
    (fun y ↦ sub_eq_zero.mpr y.2.2.1) v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, transposeCLMGen_apply, mulCLMGen_apply] at h1 h2
  refine ⟨sub_eq_zero.mp h1, ?_⟩
  rw [add_comm]
  exact sub_eq_zero.mp h2

/-- Continuous linear equivalence identifying the intrinsic manifold tangent space at
`P : ↥(grassmannProjSet n r)` with `↥(Matrix.grassmannTangentSubspace P.1)`. -/
noncomputable def grassmannTangentCLE {n r : ℕ}
    (P : ↥(grassmannProjSet n r)) :
    TangentSpace 𝓘(ℝ, Fin (r * (n - r)) → ℝ) P ≃L[ℝ] ↥(grassmannTangentSubspace P.1) :=
  let W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    { carrier := {H | H.IsSymm ∧ P.1 * H + H * P.1 = H}
      add_mem' := fun {A B} hA hB ↦ ⟨hA.1.add hB.1, by
        rw [Matrix.mul_add, Matrix.add_mul]
        calc P.1 * A + P.1 * B + (A * P.1 + B * P.1) =
            (P.1 * A + A * P.1) + (P.1 * B + B * P.1) := by abel
          _ = A + B := by rw [hA.2, hB.2]⟩
      zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
      smul_mem' := fun c {A} hA ↦ ⟨by rw [IsSymm, transpose_smul, hA.1.eq], by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hA.2]⟩ }
  let eW : ↥W ≃ₗ[ℝ] ↥(grassmannTangentSubspace P.1) :=
    { toFun := fun v ↦ ⟨v.1, mem_grassmannTangentSubspace_iff.mpr v.2⟩
      invFun := fun w ↦ ⟨w.1, mem_grassmannTangentSubspace_iff.mp w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦ Subtype.ext <| by
        change c • v.1 = frobeniusInnerProductSpace.toNormedSpace.toModule.smul c v.1
        exact (frobenius_smul_eq_smul c v.1).symm }
  let e0 := tangentCLEOfSubmanifold (isSmoothEmbedding_subtypeVal_grassmannProjSet n r) W
    (eW.finrank_eq.trans (finrank_grassmannTangentSubspace P.2))
    (fun v ↦ mem_grassmannTangentSubspace_iff.mp
      (mfderiv_subtypeVal_mem_grassmannTangentSubspace P v))
  let eW_cle : ↥W ≃L[ℝ] ↥(grassmannTangentSubspace P.1) :=
    { eW with
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  e0.trans eW_cle

/-- `Matrix.grassmannTangentCLE` acts via `mfderiv Subtype.val`. -/
@[simp]
theorem coe_grassmannTangentCLE_apply {n r : ℕ}
    (P : ↥(grassmannProjSet n r))
    (v : TangentSpace 𝓘(ℝ, Fin (r * (n - r)) → ℝ) P) :
    (grassmannTangentCLE P v : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.fromTangentSpace P.1
        (mfderiv 𝓘(ℝ, Fin (r * (n - r)) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          Subtype.val P v) := by rfl

end InducedManifoldsAndTangent

/-! ### 4. Stiefel-to-Grassmann quotient submersion, null-set pullback, descent, and witness -/

section SubmersionAndNullPullback

/-- The Stiefel-to-Grassmann projection $\pi(Q) = Q Q^\top$ from
`↥(Matrix.stiefelMatrixSet (Fin n) (Fin r))` to `↥(Matrix.grassmannProjSet n r)`. -/
def stiefelToGrassmann {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r))) : ↥(grassmannProjSet n r) :=
  ⟨Q.1 * Q.1ᵀ, orthonormalProjMat_mem_grassmannProjSet Q.2⟩

/-- Definitional expansion of `Matrix.stiefelToGrassmann`. -/
theorem stiefelToGrassmann_def {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r))) :
    stiefelToGrassmann Q = ⟨Q.1 * Q.1ᵀ, orthonormalProjMat_mem_grassmannProjSet Q.2⟩ := by
  rfl

/-- Underlying ambient matrix of `Matrix.stiefelToGrassmann Q`. -/
@[simp, grind =]
theorem coe_stiefelToGrassmann {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r))) :
    (stiefelToGrassmann Q : Matrix (Fin n) (Fin n) ℝ) = Q.1 * Q.1ᵀ := by
  rfl

/-- `Matrix.stiefelToGrassmann` is surjective for all `n, r : ℕ`. -/
theorem surjective_stiefelToGrassmann (n r : ℕ) :
    Function.Surjective (stiefelToGrassmann (n := n) (r := r)) := by
  intro P
  obtain ⟨Q, hQ, hPQ⟩ := mem_grassmannProjSet_iff_exists_stiefel.mp P.2
  exact ⟨⟨Q, hQ⟩, Subtype.ext hPQ.symm⟩

/-- `Matrix.stiefelToGrassmann` is $C^\infty$ with respect to the canonical embedded submanifold
smooth structures. -/
theorem contMDiff_stiefelToGrassmann (n r : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (r * (n - r)) → ℝ)
      ∞ (stiefelToGrassmann (n := n) (r := r)) := by
  have hF : ContDiff ℝ ∞ (fun X : Matrix (Fin n) (Fin r) ℝ ↦ X * Xᵀ) :=
    contDiff_matrix_mul contDiff_id (contDiff_matrix_transpose contDiff_id)
  exact Manifold.contMDiff_lift_of_isSmoothEmbedding
    (isSmoothEmbedding_subtypeVal_stiefelMatrixSet n r)
    (isSmoothEmbedding_subtypeVal_grassmannProjSet n r)
    (subset_univ _) hF.contDiffOn fun _ hQ ↦ orthonormalProjMat_mem_grassmannProjSet hQ

/-- Differential of `Matrix.stiefelToGrassmann` read through `stiefelTangentCLE` and
`grassmannTangentCLE`: $d\pi_Q(H) = H Q^\top + Q H^\top$. -/
theorem coe_grassmannTangentCLE_mfderiv_stiefelToGrassmann {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r)))
    (v : TangentSpace 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) Q) :
    (grassmannTangentCLE (stiefelToGrassmann Q)
      (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (r * (n - r)) → ℝ)
        stiefelToGrassmann Q v) : Matrix (Fin n) (Fin n) ℝ) =
      (stiefelTangentCLE Q v : Matrix (Fin n) (Fin r) ℝ) * Q.1ᵀ +
        Q.1 * (stiefelTangentCLE Q v : Matrix (Fin n) (Fin r) ℝ)ᵀ := by
  have hF : ContDiff ℝ ∞ (fun X : Matrix (Fin n) (Fin r) ℝ ↦ X * Xᵀ) :=
    contDiff_matrix_mul contDiff_id (contDiff_matrix_transpose contDiff_id)
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  rw [coe_grassmannTangentCLE_apply, coe_stiefelTangentCLE_apply]
  have hint := Manifold.mfderiv_lift_of_isSmoothEmbedding (r := ∞) h1le
    (isSmoothEmbedding_subtypeVal_stiefelMatrixSet n r)
    (isSmoothEmbedding_subtypeVal_grassmannProjSet n r)
    isOpen_univ (subset_univ _) hF.contDiffOn
    (fun _ hQ ↦ orthonormalProjMat_mem_grassmannProjSet hQ) Q v
  have hint' : NormedSpace.fromTangentSpace (stiefelToGrassmann Q).1
      (mfderiv 𝓘(ℝ, Fin (r * (n - r)) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) Subtype.val
        (stiefelToGrassmann Q)
        (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (r * (n - r)) → ℝ)
          stiefelToGrassmann Q v)) =
      fderiv ℝ (fun X : Matrix (Fin n) (Fin r) ℝ ↦ X * Xᵀ) Q.1
        (NormedSpace.fromTangentSpace Q.1
          (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin r) ℝ)
            Subtype.val Q v)) := hint
  rw [hint', (hasFDerivAt_projOuter Q.1).fderiv]
  rfl

/-- At every `Q : ↥(stiefelMatrixSet (Fin n) (Fin r))`, the differential of
`Matrix.stiefelToGrassmann` is surjective (horizontal lift $\Delta Q = \Delta P \cdot Q$). -/
theorem surjective_mfderiv_stiefelToGrassmann {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r))) :
    Function.Surjective
      (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (r * (n - r)) → ℝ)
        stiefelToGrassmann Q) := by
  intro w
  let ΔP := grassmannTangentCLE (stiefelToGrassmann Q) w
  set P : Matrix (Fin n) (Fin n) ℝ := Q.1 * Q.1ᵀ
  have hP : P ∈ grassmannProjSet n r := (stiefelToGrassmann Q).2
  have hQtQ : Q.1ᵀ * Q.1 = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp Q.2)
  have hΔPs : ΔP.1.IsSymm := (mem_grassmannTangentSubspace_iff.mp ΔP.2).1
  have hΔPid : P * ΔP.1 + ΔP.1 * P = ΔP.1 := (mem_grassmannTangentSubspace_iff.mp ΔP.2).2
  have hPΔPP : P * ΔP.1 * P = 0 := mul_tangent_mul_eq_zero hP.2.1 ΔP.2
  let ΔQ : Matrix (Fin n) (Fin r) ℝ := ΔP.1 * Q.1
  have hQtΔQ : Q.1ᵀ * ΔQ = 0 := by
    have hPQ : P * Q.1 = Q.1 := by
      simp only [P, Matrix.mul_assoc, hQtQ, Matrix.mul_one]
    have hQtP : Q.1ᵀ * P = Q.1ᵀ := by
      simp only [P, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    calc Q.1ᵀ * ΔQ = (Q.1ᵀ * P) * ΔP.1 * (P * Q.1) := by
          rw [hQtP, hPQ, Matrix.mul_assoc]
      _ = Q.1ᵀ * (P * ΔP.1 * P) * Q.1 := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPΔPP, Matrix.mul_zero, Matrix.zero_mul]
  have hΔQ_mem : ΔQ ∈ stiefelTangentSubspace Q.1 := by
    rw [mem_stiefelTangentSubspace_iff]
    have htr : ΔQᵀ * Q.1 = 0 := by
      have := congrArg Matrix.transpose hQtΔQ
      simpa only [transpose_mul, transpose_transpose, transpose_zero] using this
    rw [htr, hQtΔQ, add_zero]
  let v := (stiefelTangentCLE Q).symm ⟨ΔQ, hΔQ_mem⟩
  refine ⟨v, (grassmannTangentCLE (stiefelToGrassmann Q)).injective (Subtype.ext ?_)⟩
  rw [coe_grassmannTangentCLE_mfderiv_stiefelToGrassmann]
  have hv : (stiefelTangentCLE Q v : Matrix (Fin n) (Fin r) ℝ) = ΔQ :=
    congrArg Subtype.val ((stiefelTangentCLE Q).apply_symm_apply ⟨ΔQ, hΔQ_mem⟩)
  rw [hv]
  calc ΔQ * Q.1ᵀ + Q.1 * ΔQᵀ
      = ΔP.1 * P + P * ΔP.1 := by
        simp only [ΔQ, P, transpose_mul, hΔPs.eq, Matrix.mul_assoc]
    _ = ΔP.1 := by rw [add_comm, hΔPid]

/-- `Matrix.stiefelToGrassmann` is a differential submersion at every point of
`↥(Matrix.stiefelMatrixSet (Fin n) (Fin r))`. -/
theorem isDiffSubmersionAt_stiefelToGrassmann {n r : ℕ}
    (Q : ↥(stiefelMatrixSet (Fin n) (Fin r))) :
    TauCeti.IsDiffSubmersionAt 𝓘(ℝ, Fin (stiefelDim n r) → ℝ)
      𝓘(ℝ, Fin (r * (n - r)) → ℝ) stiefelToGrassmann Q :=
  TauCeti.isDiffSubmersionAt_iff_isRegularPoint.2
    (TauCeti.isRegularPoint_iff.2 (surjective_mfderiv_stiefelToGrassmann Q))

/-- **Haar-null preimage pullback along `Matrix.stiefelToGrassmann`**: the preimage of any
chartwise Haar-null subset of `↥(grassmannProjSet n r)` is chartwise Haar-null in
`↥(stiefelMatrixSet (Fin n) (Fin r))`. -/
theorem isNullSet_preimage_stiefelToGrassmann {n r : ℕ}
    {S : Set ↥(grassmannProjSet n r)}
    (hS : TauCeti.IsNullSet 𝓘(ℝ, Fin (r * (n - r)) → ℝ) S) :
    TauCeti.IsNullSet 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) (stiefelToGrassmann ⁻¹' S) := by
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have : IsManifold 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 1 ↥(stiefelMatrixSet (Fin n) (Fin r)) :=
    IsManifold.of_le (n := ∞) h1le
  have : IsManifold 𝓘(ℝ, Fin (r * (n - r)) → ℝ) 1 ↥(grassmannProjSet n r) :=
    IsManifold.of_le (n := ∞) h1le
  exact Manifold.isNullSet_preimage_of_isDiffSubmersionAt
    ((contMDiff_stiefelToGrassmann n r).of_le h1le)
    (fun Q ↦ isDiffSubmersionAt_stiefelToGrassmann Q) hS

/-- **Quotient smoothness along `Matrix.stiefelToGrassmann`**: any map
`φ : ↥(grassmannProjSet n r) → ↥(grassmannProjSet n r)` intertwined with a $C^m$ Stiefel map `Φ`
(`m ≤ ∞`) by `stiefelToGrassmann ∘ Φ = φ ∘ stiefelToGrassmann` is $C^m$. -/
theorem contMDiff_grassmann_of_descend {n r : ℕ} {m : ℕ∞ω}
    (hm : m ≤ ∞)
    {Φ : ↥(stiefelMatrixSet (Fin n) (Fin r)) → ↥(stiefelMatrixSet (Fin n) (Fin r))}
    {φ : ↥(grassmannProjSet n r) → ↥(grassmannProjSet n r)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) m Φ)
    (hcomm : stiefelToGrassmann ∘ Φ = φ ∘ stiefelToGrassmann) :
    ContMDiff 𝓘(ℝ, Fin (r * (n - r)) → ℝ) 𝓘(ℝ, Fin (r * (n - r)) → ℝ) m φ := by
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  exact Manifold.contMDiff_of_submersion_descend (r := ∞) h1le hm
    (contMDiff_stiefelToGrassmann n r) (surjective_stiefelToGrassmann n r)
    (fun Q ↦ isDiffSubmersionAt_stiefelToGrassmann Q) hΦ hcomm

/-- **Quotient local-diffeomorphism descent along `Matrix.stiefelToGrassmann`**: if `Φ` is $C^m$
(`1 ≤ m ≤ ∞`) with everywhere surjective differential and descends to `φ` along
`stiefelToGrassmann`, then `mfderiv φ P` is bijective for every `P : ↥(grassmannProjSet n r)`. -/
theorem bijective_mfderiv_grassmann_of_descend {n r : ℕ} {m : ℕ∞ω}
    (hm1 : 1 ≤ m) (hm : m ≤ ∞)
    {Φ : ↥(stiefelMatrixSet (Fin n) (Fin r)) → ↥(stiefelMatrixSet (Fin n) (Fin r))}
    {φ : ↥(grassmannProjSet n r) → ↥(grassmannProjSet n r)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) m Φ)
    (hcomm : stiefelToGrassmann ∘ Φ = φ ∘ stiefelToGrassmann)
    (hΦ_surj : ∀ Q, Function.Surjective
      (mfderiv 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) 𝓘(ℝ, Fin (stiefelDim n r) → ℝ) Φ Q))
    (P : ↥(grassmannProjSet n r)) :
    Function.Bijective
      (mfderiv 𝓘(ℝ, Fin (r * (n - r)) → ℝ) 𝓘(ℝ, Fin (r * (n - r)) → ℝ) φ P) := by
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  obtain ⟨Q, rfl⟩ := surjective_stiefelToGrassmann n r P
  exact Manifold.bijective_mfderiv_of_submersion_descend (r := ∞) h1le hm1 hm
    (contMDiff_stiefelToGrassmann n r) (surjective_stiefelToGrassmann n r)
    (fun Q' ↦ isDiffSubmersionAt_stiefelToGrassmann Q') hΦ hcomm hΦ_surj Q

/-- Concrete `n = 2, r = 1` witness verifying nontriviality, `O(1)` fiber pairing, and Haar-null
preimage pullback for `Matrix.stiefelToGrassmann`. -/
theorem grassmannSubmersion_witness_fin2_fin1 :
    stiefelDim 2 1 = 1 ∧
    ∃ Q₀ Q₀' Q₁ : ↥(stiefelMatrixSet (Fin 2) (Fin 1)),
      Q₀ ≠ Q₀' ∧
      stiefelToGrassmann Q₀ = stiefelToGrassmann Q₀' ∧
      stiefelToGrassmann Q₀ ≠ stiefelToGrassmann Q₁ ∧
      TauCeti.IsNullSet 𝓘(ℝ, Fin (1 * (2 - 1)) → ℝ) ({stiefelToGrassmann Q₀} : Set _) ∧
      TauCeti.IsNullSet 𝓘(ℝ, Fin (stiefelDim 2 1) → ℝ)
        (stiefelToGrassmann ⁻¹' {stiefelToGrassmann Q₀}) := by
  refine ⟨by decide, ?_⟩
  let q₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let q₀' : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
  let q₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  have hq₀ : q₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [q₀, Matrix.mul_apply]
  have hq₀' : q₀' ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [q₀', Matrix.mul_apply, Function.swap]
  have hq₁ : q₁ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [q₁, Matrix.mul_apply]
  let Q₀ : ↥(stiefelMatrixSet (Fin 2) (Fin 1)) := ⟨q₀, hq₀⟩
  let Q₀' : ↥(stiefelMatrixSet (Fin 2) (Fin 1)) := ⟨q₀', hq₀'⟩
  let Q₁ : ↥(stiefelMatrixSet (Fin 2) (Fin 1)) := ⟨q₁, hq₁⟩
  have hne : Q₀ ≠ Q₀' := fun h ↦ by
    have h0 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
    norm_num [Q₀, Q₀', q₀, q₀'] at h0
  have hfib : stiefelToGrassmann Q₀ = stiefelToGrassmann Q₀' :=
    Subtype.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Q₀, Q₀', q₀, q₀', Matrix.mul_apply]
  have hne_proj : stiefelToGrassmann Q₀ ≠ stiefelToGrassmann Q₁ := fun h ↦ by
    have h0 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
    norm_num [Q₀, Q₁, q₀, q₁, Matrix.mul_apply] at h0
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have : IsManifold 𝓘(ℝ, Fin (1 * (2 - 1)) → ℝ) 1 ↥(grassmannProjSet 2 1) :=
    IsManifold.of_le (n := ∞) h1le
  have hnull_pt : TauCeti.IsNullSet 𝓘(ℝ, Fin (1 * (2 - 1)) → ℝ)
      ({stiefelToGrassmann Q₀} : Set ↥(grassmannProjSet 2 1)) :=
    Manifold.isNullSet_of_isEmbeddedSubmanifold_lt
      (Manifold.isEmbeddedSubmanifold_singleton (r := 1) (stiefelToGrassmann Q₀))
      (by simp)
  exact ⟨Q₀, Q₀', Q₁, hne, hfib, hne_proj, hnull_pt,
    isNullSet_preimage_stiefelToGrassmann hnull_pt⟩

end SubmersionAndNullPullback

end Matrix
