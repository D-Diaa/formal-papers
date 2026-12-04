module

public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic
public import TauCeti.RepresentationTheory.Compact.Character.IsotypicProjection
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Compact.MatrixCoefficient
import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient
import TauCeti.RepresentationTheory.Compact.Character.Basic
import TauCeti.RepresentationTheory.Compact.Character.Projection
import TauCeti.RepresentationTheory.Compact.Convolution
import TauCeti.RepresentationTheory.Compact.Orthonormal
import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.Analysis.InnerProductSpace.Parseval
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Peter-Weyl Isotypic Projections and Schur Orthogonality Bridge

This module bridges the finite-dimensional Schur orthogonality relations, matrix-coefficient
orthonormal bases, endomorphism algebra identifications `End(V_π) ≃ₗ[𝕜] M_π`, normalized
character convolution operators, orthogonal projections onto isotypic blocks, and Parseval
energy decompositions for compact topological groups.

All results are proved constructively from the underlying unitary representation and `L²(G)`
Hilbert-space APIs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `RepresentationTheory.PeterWeylCharInterop.schurOrthogonality_matrixCoeffs` and
  `RepresentationTheory.PeterWeylCharInterop.schurOrthogonality_matrixCoeffs_integral`: first
  Schur orthogonality relations for orthonormal-basis matrix coefficients in `L²(G)` and Haar
  integral form.
* `RepresentationTheory.PeterWeylCharInterop.schurOrthogonality_matrixCoeffs_distinct`: second
  Schur orthogonality relation for matrix coefficients of inequivalent irreducible models.
* `RepresentationTheory.PeterWeylCharInterop.norm_sq_matrixCoeffLp_basis`,
  `RepresentationTheory.PeterWeylCharInterop.inner_peterWeylFamily_eq`, and
  `RepresentationTheory.PeterWeylCharInterop.integral_star_character_mul_character_eq_ite`: `L²`
  norm-square and orthogonality identities for matrix coefficients and irreducible characters.
* `RepresentationTheory.PeterWeylCharInterop.isotypicBlock_dim_eq_sq`,
  `RepresentationTheory.PeterWeylCharInterop.coe_endEquivPeterWeylBlock_basis_end_eq`,
  `RepresentationTheory.PeterWeylCharInterop.inner_endEquivPeterWeylBlock_basis_end`, and
  `RepresentationTheory.PeterWeylCharInterop.endEquivPeterWeylBlock_finrank_eq`: dimension formula
  `dim M_π = (dim π)²` and Hilbert-Schmidt matrix-unit bridge for `End(V_π)`.
* `RepresentationTheory.PeterWeylCharInterop.convolutionCLM_character_self`,
  `RepresentationTheory.PeterWeylCharInterop.characterConvolution_idempotent`,
  `RepresentationTheory.PeterWeylCharInterop.characterConvolution_orthogonal`, and
  `RepresentationTheory.PeterWeylCharInterop.characterConvolution_eq_ite`: convolution idempotency
  and mutual orthogonality for normalized irreducible characters.
* `RepresentationTheory.PeterWeylCharInterop.isotypicKernel_continuousConv_self`,
  `RepresentationTheory.PeterWeylCharInterop.isotypicKernel_continuousConv_orthogonal`,
  `RepresentationTheory.PeterWeylCharInterop.isotypicKernel_continuousConv_eq_ite`,
  `convolutionOperator_isotypicKernel_eq_peterWeylBlockAveraging`,
  `RepresentationTheory.PeterWeylCharInterop.peterWeylBlockAveraging_comp_self`,
  `RepresentationTheory.PeterWeylCharInterop.peterWeylBlockAveraging_comp_orthogonal`,
  `RepresentationTheory.PeterWeylCharInterop.peterWeylBlockAveraging_comp_eq_ite`, and
  `RepresentationTheory.PeterWeylCharInterop.convolutionCLM_isotypicKernel_eq_starProjection`:
  idempotency, orthogonality, and orthogonal-projection identification for isotypic kernels and
  block averaging operators.
* `RepresentationTheory.PeterWeylCharInterop.hasSum_isotypicProjection`,
  `RepresentationTheory.PeterWeylCharInterop.hasSum_norm_sq_isotypicProjection`,
  `RepresentationTheory.PeterWeylCharInterop.summable_norm_sq_isotypicProjection`,
  `RepresentationTheory.PeterWeylCharInterop.fourierParseval_isotypicBlocks`,
  `RepresentationTheory.PeterWeylCharInterop.fourierParseval_peterWeylBlockAveraging`,
  `RepresentationTheory.PeterWeylCharInterop.polarizedParseval_isotypicBlocks`,
  `RepresentationTheory.PeterWeylCharInterop.norm_sq_isotypicProjection_eq_sum_peterWeylCoeff`, and
  `RepresentationTheory.PeterWeylCharInterop.tsum_norm_sq_peterWeylCoeff_eq_norm_sq`: Parseval
  energy, vector, and polarized decompositions across isotypic blocks.
* `RepresentationTheory.PeterWeylCharInterop.exists_irrepModel_fourier_witness` and
  `RepresentationTheory.PeterWeylCharInterop.exists_peterWeylBlockAveraging_nontrivial`:
  non-vacuity witnesses on the circle group.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace RepresentationTheory.PeterWeylCharInterop

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem continuousConv_star (f₁ f₂ : C(G, 𝕜)) :
    TauCeti.continuousConv (star f₁) (star f₂) = star (TauCeti.continuousConv f₁ f₂) := by
  ext x
  rw [ContinuousMap.star_apply, TauCeti.continuousConv_apply_eq_integral_mul_inv,
    TauCeti.continuousConv_apply_eq_integral_mul_inv]
  change (∫ y : G, starRingEnd 𝕜 (f₁ (x * y⁻¹)) * starRingEnd 𝕜 (f₂ y) ∂TauCeti.haarProb G) =
    starRingEnd 𝕜 (∫ y : G, f₁ (x * y⁻¹) * f₂ y ∂TauCeti.haarProb G)
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← map_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem isotypicKernel_eq_dim_smul_star_character (model : TauCeti.IrrepModel 𝕜 G) :
    ContRepresentation.isotypicKernel model.rep model.continuous_rep =
      (model.dim : 𝕜) • star (ContRepresentation.character model.rep model.continuous_rep) := by
  ext g
  simp [ContRepresentation.isotypicKernel_apply]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem isotypicKernel_eq_star_dim_smul_character (model : TauCeti.IrrepModel 𝕜 G) :
    ContRepresentation.isotypicKernel model.rep model.continuous_rep =
      star ((model.dim : 𝕜) • ContRepresentation.character model.rep model.continuous_rep) := by
  ext g
  simp [ContRepresentation.isotypicKernel_apply]

private theorem convolutionOperator_comp_convolutionOperator (k₁ k₂ : C(G, 𝕜)) :
    (TauCeti.convolutionOperator k₁).comp (TauCeti.convolutionOperator k₂) =
      TauCeti.convolutionOperator (TauCeti.continuousConv k₁ k₂) := by
  have heq :
      (((TauCeti.convolutionOperator k₁).comp (TauCeti.convolutionOperator k₂) :
          Lp 𝕜 2 (TauCeti.haarProb G) → Lp 𝕜 2 (TauCeti.haarProb G))) =
        TauCeti.convolutionOperator (TauCeti.continuousConv k₁ k₂) := by
    refine (ContinuousMap.toLp_denseRange (E := 𝕜) (p := 2)
      (TauCeti.haarProb G) 𝕜 (by simp)).equalizer
      (((TauCeti.convolutionOperator k₁).comp (TauCeti.convolutionOperator k₂)).continuous)
      ((TauCeti.convolutionOperator (TauCeti.continuousConv k₁ k₂)).continuous)
      (funext fun f ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.convolutionOperator_apply, ← TauCeti.continuousConv_def,
      TauCeti.continuousConv_assoc]
  exact ContinuousLinearMap.ext (congrFun heq)

private theorem coe_isHilbertSum_peterWeylBlock_symm_apply
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) (i : ι) :
    (TauCeti.peterWeylBlock (models i)).starProjection f =
      (((TauCeti.isHilbertSum_peterWeylBlock h).linearIsometryEquiv f i :
          TauCeti.peterWeylBlock (models i)) : Lp 𝕜 2 (TauCeti.haarProb G)) := by
  classical
  set hH := TauCeti.isHilbertSum_peterWeylBlock h
  set w := hH.linearIsometryEquiv f
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (w i).2 fun b hb ↦ ?_
  have hsingle : hH.linearIsometryEquiv.symm
      (lp.single 2 i (⟨b, hb⟩ : TauCeti.peterWeylBlock (models i))) = b := by
    rw [hH.linearIsometryEquiv_symm_apply_single]
    rfl
  have hinner : ⟪f, b⟫_𝕜 = ⟪(w i : Lp 𝕜 2 (TauCeti.haarProb G)), b⟫_𝕜 := by
    calc
      ⟪f, b⟫_𝕜 = ⟪hH.linearIsometryEquiv.symm w,
          hH.linearIsometryEquiv.symm
            (lp.single 2 i (⟨b, hb⟩ : TauCeti.peterWeylBlock (models i)))⟫_𝕜 := by
        rw [hsingle, LinearIsometryEquiv.symm_apply_apply]
      _ = ⟪w, lp.single 2 i (⟨b, hb⟩ : TauCeti.peterWeylBlock (models i))⟫_𝕜 :=
        hH.linearIsometryEquiv.symm.inner_map_map _ _
      _ = ⟪w i, (⟨b, hb⟩ : TauCeti.peterWeylBlock (models i))⟫_𝕜 :=
        lp.inner_single_right i _ w
      _ = ⟪(w i : Lp 𝕜 2 (TauCeti.haarProb G)), b⟫_𝕜 := rfl
  rw [inner_sub_left, hinner, sub_self]

/-! ### Section 1: Schur Matrix-Coefficient Orthogonality & Orthonormal Basis Bridges -/

/-- **First Schur orthogonality relation for model matrix coefficients in `L²(G)`.** For an
irreducible unitary model over an algebraically closed field `𝕜`, the `L²` inner product of
orthonormal-basis matrix coefficients satisfies
`⟪π_{ij}, π_{kl}⟫ = (dim π)⁻¹ δ_{ik} δ_{jl}`. -/
theorem schurOrthogonality_matrixCoeffs [IsAlgClosed 𝕜] (model : TauCeti.IrrepModel 𝕜 G)
    (i j k l : Fin model.dim) :
    ⟪ContRepresentation.matrixCoeffLp model.rep model.continuous_rep
        (model.basis i) (model.basis j),
      ContRepresentation.matrixCoeffLp model.rep model.continuous_rep
        (model.basis k) (model.basis l)⟫_𝕜 =
      (model.dim : 𝕜)⁻¹ *
        ((if i = k then (1 : 𝕜) else 0) * (if j = l then (1 : 𝕜) else 0)) :=
  ContRepresentation.schur_orthogonality_basis model.rep model.continuous_rep
    model.isUnitary model.isIrreducible model.basis j i l k

/-- **Haar integral form of Schur orthogonality.** Expresses the `L²(G)` inner product of
orthonormal-basis matrix coefficients as an explicit integral against the normalized Haar
probability measure on `G`. -/
theorem schurOrthogonality_matrixCoeffs_integral [IsAlgClosed 𝕜]
    (model : TauCeti.IrrepModel 𝕜 G) (i j k l : Fin model.dim) :
    ∫ g : G,
      ContRepresentation.matrixCoeff model.rep model.continuous_rep
        (model.basis k) (model.basis l) g *
      (starRingEnd 𝕜) (ContRepresentation.matrixCoeff model.rep model.continuous_rep
        (model.basis i) (model.basis j) g) ∂(TauCeti.haarProb G) =
      (model.dim : 𝕜)⁻¹ *
        ((if i = k then (1 : 𝕜) else 0) * (if j = l then (1 : 𝕜) else 0)) := by
  simp_rw [ContRepresentation.matrixCoeff_apply]
  rw [← ContRepresentation.inner_matrixCoeffLp model.rep model.continuous_rep
    model.rep model.continuous_rep (model.basis i) (model.basis j)
    (model.basis k) (model.basis l)]
  exact schurOrthogonality_matrixCoeffs model i j k l

/-- **Second Schur orthogonality relation for distinct irreducible models.** Any two `L²(G)`
matrix coefficients coming from inequivalent irreducible models are orthogonal. -/
theorem schurOrthogonality_matrixCoeffs_distinct
    {model model' : TauCeti.IrrepModel 𝕜 G}
    (hne : IsEmpty (_root_.ContRepresentation.Equiv model.rep model'.rep))
    (v w : EuclideanSpace 𝕜 (Fin model.dim))
    (v' w' : EuclideanSpace 𝕜 (Fin model'.dim)) :
    ⟪ContRepresentation.matrixCoeffLp model.rep model.continuous_rep v w,
      ContRepresentation.matrixCoeffLp model'.rep model'.continuous_rep v' w'⟫_𝕜 = 0 :=
  ContRepresentation.schur_orthogonality model.rep model.continuous_rep
    model'.rep model'.continuous_rep model'.isUnitary model.isIrreducible
    model'.isIrreducible hne v w v' w'

/-- **Squared `L²` norm of an unnormalized matrix coefficient.** Each canonical-basis matrix
coefficient of a `d`-dimensional irreducible unitary model has squared `L²(G)` norm equal to
`d⁻¹`. -/
theorem norm_sq_matrixCoeffLp_basis [IsAlgClosed 𝕜] (model : TauCeti.IrrepModel 𝕜 G)
    (i j : Fin model.dim) :
    ‖ContRepresentation.matrixCoeffLp model.rep model.continuous_rep
        (model.basis i) (model.basis j)‖ ^ 2 = (model.dim : ℝ)⁻¹ := by
  rw [@norm_sq_eq_re_inner 𝕜, schurOrthogonality_matrixCoeffs model i j i j]
  simp only [↓reduceIte, mul_one]
  rw [← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, RCLike.ofReal_re]

/-- **Orthonormality of the normalized Peter-Weyl matrix-coefficient family.** For any family of
pairwise inequivalent irreducible models, the `√(dim π) · π_{ab}` family is orthonormal in
`L²(G)` with explicit dependent Kronecker-delta inner products. -/
theorem inner_peterWeylFamily_eq [IsAlgClosed 𝕜] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel 𝕜 G)
    (hne : Pairwise fun i j ↦
      IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (x y : Σ i, Fin (models i).dim × Fin (models i).dim) :
    ⟪TauCeti.peterWeylFamily models x, TauCeti.peterWeylFamily models y⟫_𝕜 =
      if h : x.1 = y.1 then if h ▸ x.2 = y.2 then 1 else 0 else 0 := by
  have horth := (orthonormal_iff_ite.mp
    (TauCeti.ContRepresentation.orthonormal_matrixCoeffLp (fun i ↦ (models i).rep)
      (fun i ↦ (models i).continuous_rep) (fun i ↦ (models i).isUnitary)
      (fun i ↦ (models i).isIrreducible) hne (fun i ↦ (models i).basis))) x y
  rw [← TauCeti.peterWeylFamily_apply models x, ← TauCeti.peterWeylFamily_apply models y] at horth
  rcases x with ⟨i, p⟩
  rcases y with ⟨j, q⟩
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceDIte]
    have heq : ((⟨i, p⟩ : Σ k, Fin (models k).dim × Fin (models k).dim) = ⟨i, q⟩) ↔
        p = q := by
      simp
    simpa [heq] using horth
  · have hne_sig : (⟨i, p⟩ : Σ k, Fin (models k).dim × Fin (models k).dim) ≠ ⟨j, q⟩ :=
      fun h ↦ hij (congrArg Sigma.fst h)
    simpa [hij, hne_sig] using horth

/-- **Character orthogonality in Haar integral form.** For a pairwise inequivalent family of
irreducible models, the Haar integral `∫ conj(χ_i) * χ_j` equals the Kronecker delta `δ_{ij}`. -/
theorem integral_star_character_mul_character_eq_ite [IsAlgClosed 𝕜] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel 𝕜 G)
    (hne : Pairwise fun i j ↦
      IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (i j : ι) :
    ∫ g : G,
      (star (ContRepresentation.character (models i).rep (models i).continuous_rep)) g *
        ContRepresentation.character (models j).rep (models j).continuous_rep g
          ∂(TauCeti.haarProb G) =
      if i = j then 1 else 0 := by
  rw [ContRepresentation.integral_star_character_mul_character]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    exact ContRepresentation.character_orthonormal_self (models i).rep
      (models i).continuous_rep (models i).isIrreducible
  · rw [ite_eq_right hij]
    exact ContRepresentation.character_orthonormal_distinct (models i).rep
      (models i).continuous_rep (models j).rep (models j).continuous_rep
      (fun φ ↦ by
        simp [ContRepresentation.eq_zero_of_isEmpty_equiv (models j).isIrreducible
          (models i).isIrreducible (hne hij.symm) φ])

/-! ### Section 2: Isotypic Block Dimension Formula & `End(V_π)` Identification -/

/-- **Dimension formula for a Peter-Weyl isotypic block.** Over an algebraically closed field
`𝕜`, the isotypic block of an irreducible model `model` has `𝕜`-dimension `(model.dim)²`. -/
theorem isotypicBlock_dim_eq_sq [IsAlgClosed 𝕜] (model : TauCeti.IrrepModel 𝕜 G) :
    Module.finrank 𝕜 (TauCeti.peterWeylBlock model) = model.dim ^ 2 :=
  TauCeti.finrank_peterWeylBlock model

/-- **Matrix-unit identification for `TauCeti.endEquivPeterWeylBlock`.** The linear equivalence
`End(V_π) ≃ₗ[𝕜] M_π` maps the `(i, j)` matrix unit in the canonical basis to the normalized
matrix coefficient `√(dim π) • π_{ij}` in `L²(G)`. -/
theorem coe_endEquivPeterWeylBlock_basis_end_eq [IsAlgClosed 𝕜]
    (model : TauCeti.IrrepModel 𝕜 G) (p : Fin model.dim × Fin model.dim) :
    (TauCeti.endEquivPeterWeylBlock model (Module.Basis.end model.basis.toBasis p) :
        Lp 𝕜 2 (TauCeti.haarProb G)) =
      (Real.sqrt model.dim : 𝕜) •
        ContRepresentation.matrixCoeffLp model.rep model.continuous_rep
          (model.basis p.1) (model.basis p.2) := by
  rw [TauCeti.coe_endEquivPeterWeylBlock_basis_end (fun _ : Unit ↦ model) () p,
    TauCeti.peterWeylFamily_apply]

/-- **Hilbert-Schmidt orthonormality under `TauCeti.endEquivPeterWeylBlock`.** The images of
canonical matrix units of `End(V_π)` form an orthonormal system in `L²(G)`. -/
theorem inner_endEquivPeterWeylBlock_basis_end [IsAlgClosed 𝕜]
    (model : TauCeti.IrrepModel 𝕜 G) (p q : Fin model.dim × Fin model.dim) :
    ⟪(TauCeti.endEquivPeterWeylBlock model (Module.Basis.end model.basis.toBasis p) :
        Lp 𝕜 2 (TauCeti.haarProb G)),
      (TauCeti.endEquivPeterWeylBlock model (Module.Basis.end model.basis.toBasis q) :
        Lp 𝕜 2 (TauCeti.haarProb G))⟫_𝕜 = if p = q then 1 else 0 := by
  rw [TauCeti.coe_endEquivPeterWeylBlock_basis_end (fun _ : Unit ↦ model) () p,
    TauCeti.coe_endEquivPeterWeylBlock_basis_end (fun _ : Unit ↦ model) () q]
  simpa using (orthonormal_iff_ite.mp
    (TauCeti.orthonormal_peterWeylFamily_block (fun _ : Unit ↦ model) ())) p q

/-- **Equality of `𝕜`-dimensions between `End(V_π)` and the Peter-Weyl block.** Over an
algebraically closed field `𝕜`, `Module.finrank 𝕜 (End(V_π)) = Module.finrank 𝕜 M_π`. -/
theorem endEquivPeterWeylBlock_finrank_eq [IsAlgClosed 𝕜]
    (model : TauCeti.IrrepModel 𝕜 G) :
    Module.finrank 𝕜 (Module.End 𝕜 (EuclideanSpace 𝕜 (Fin model.dim))) =
      Module.finrank 𝕜 (TauCeti.peterWeylBlock model) :=
  (TauCeti.endEquivPeterWeylBlock model).finrank_eq

/-! ### Section 3: Normalized Character Convolution Operators, Idempotency & Orthogonality -/

/-- **Self-convolution of an irreducible character via `convolutionCLM`.** Convolving `χ_π`
with its `L²` class reproduces `(dim π)⁻¹ • χ_π`. -/
theorem convolutionCLM_character_self [IsAlgClosed 𝕜] (model : TauCeti.IrrepModel 𝕜 G) :
    TauCeti.convolutionCLM (ContRepresentation.character model.rep model.continuous_rep)
        (ContinuousMap.toLp 2 (TauCeti.haarProb G) 𝕜
          (ContRepresentation.character model.rep model.continuous_rep)) =
      (model.dim : 𝕜)⁻¹ • ContRepresentation.character model.rep model.continuous_rep := by
  rw [← TauCeti.continuousConv_def]
  simpa using ContRepresentation.continuousConv_character_self model.rep model.continuous_rep
    model.isUnitary model.isIrreducible

/-- **Idempotency of normalized character convolution.** For an irreducible unitary model `model`
over an algebraically closed field `𝕜`, `(d_π χ_π) * (d_π χ_π) = d_π χ_π`. -/
theorem characterConvolution_idempotent [IsAlgClosed 𝕜] (model : TauCeti.IrrepModel 𝕜 G) :
    TauCeti.continuousConv
        ((model.dim : 𝕜) • ContRepresentation.character model.rep model.continuous_rep)
        ((model.dim : 𝕜) • ContRepresentation.character model.rep model.continuous_rep) =
      (model.dim : 𝕜) • ContRepresentation.character model.rep model.continuous_rep := by
  simpa using ContRepresentation.continuousConv_finrank_smul_character_self
    model.rep model.continuous_rep model.isUnitary model.isIrreducible

/-- **Mutual orthogonality of normalized character convolutions.** For inequivalent irreducible
models `model` and `model'`, the continuous convolution `(d_π χ_π) * (d_{π'} χ_{π'})` vanishes. -/
theorem characterConvolution_orthogonal {model model' : TauCeti.IrrepModel 𝕜 G}
    (hne : IsEmpty (_root_.ContRepresentation.Equiv model.rep model'.rep)) :
    TauCeti.continuousConv
        ((model.dim : 𝕜) • ContRepresentation.character model.rep model.continuous_rep)
        ((model'.dim : 𝕜) • ContRepresentation.character model'.rep model'.continuous_rep) =
      0 := by
  simpa using ContRepresentation.continuousConv_finrank_smul_character_of_isEmpty_equiv
    model.rep model.continuous_rep model'.rep model'.continuous_rep
    model.isUnitary model'.isUnitary model.isIrreducible model'.isIrreducible hne

/-- **Kronecker-delta convolution algebra law for normalized characters.** Across a pairwise
inequivalent family of irreducible models, `(d_i χ_i) * (d_j χ_j) = δ_{ij} d_i χ_i`. -/
theorem characterConvolution_eq_ite [IsAlgClosed 𝕜] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel 𝕜 G)
    (hne : Pairwise fun i j ↦
      IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (i j : ι) :
    TauCeti.continuousConv
        (((models i).dim : 𝕜) •
          ContRepresentation.character (models i).rep (models i).continuous_rep)
        (((models j).dim : 𝕜) •
          ContRepresentation.character (models j).rep (models j).continuous_rep) =
      if i = j then
        ((models i).dim : 𝕜) •
          ContRepresentation.character (models i).rep (models i).continuous_rep
      else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    exact characterConvolution_idempotent (models i)
  · rw [ite_eq_right hij]
    exact characterConvolution_orthogonal (hne hij)

/-- **Idempotency of the isotypic kernel under continuous convolution.** The normalized
conjugate-character kernel `d_π conj(χ_π)` satisfies `k_π * k_π = k_π`. -/
theorem isotypicKernel_continuousConv_self [IsAlgClosed 𝕜]
    (model : TauCeti.IrrepModel 𝕜 G) :
    TauCeti.continuousConv
        (ContRepresentation.isotypicKernel model.rep model.continuous_rep)
        (ContRepresentation.isotypicKernel model.rep model.continuous_rep) =
      ContRepresentation.isotypicKernel model.rep model.continuous_rep := by
  rw [isotypicKernel_eq_star_dim_smul_character, continuousConv_star,
    characterConvolution_idempotent]

/-- **Mutual orthogonality of isotypic kernels under continuous convolution.** For inequivalent
irreducible models, `k_π * k_{π'} = 0`. -/
theorem isotypicKernel_continuousConv_orthogonal {model model' : TauCeti.IrrepModel 𝕜 G}
    (hne : IsEmpty (_root_.ContRepresentation.Equiv model.rep model'.rep)) :
    TauCeti.continuousConv
        (ContRepresentation.isotypicKernel model.rep model.continuous_rep)
        (ContRepresentation.isotypicKernel model'.rep model'.continuous_rep) = 0 := by
  rw [isotypicKernel_eq_star_dim_smul_character, isotypicKernel_eq_star_dim_smul_character,
    continuousConv_star, characterConvolution_orthogonal hne, star_zero]

/-- **Kronecker-delta convolution law for isotypic kernels.** Across a pairwise inequivalent
family of irreducible models, `k_i * k_j = δ_{ij} k_i`. -/
theorem isotypicKernel_continuousConv_eq_ite [IsAlgClosed 𝕜] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel 𝕜 G)
    (hne : Pairwise fun i j ↦
      IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (i j : ι) :
    TauCeti.continuousConv
        (ContRepresentation.isotypicKernel (models i).rep (models i).continuous_rep)
        (ContRepresentation.isotypicKernel (models j).rep (models j).continuous_rep) =
      if i = j then
        ContRepresentation.isotypicKernel (models i).rep (models i).continuous_rep
      else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    exact isotypicKernel_continuousConv_self (models i)
  · rw [ite_eq_right hij]
    exact isotypicKernel_continuousConv_orthogonal (hne hij)

/-- **Bridge between `convolutionOperator` of `isotypicKernel` and `peterWeylBlockAveraging`.**
Convolution on `L²(G)` with `ContRepresentation.isotypicKernel` coincides with
`TauCeti.peterWeylBlockAveraging`. -/
theorem convolutionOperator_isotypicKernel_eq_peterWeylBlockAveraging
    (model : TauCeti.IrrepModel 𝕜 G) :
    TauCeti.convolutionOperator
        (ContRepresentation.isotypicKernel model.rep model.continuous_rep) =
      TauCeti.peterWeylBlockAveraging model := by
  rw [TauCeti.peterWeylBlockAveraging_def, isotypicKernel_eq_dim_smul_star_character]

/-- **Idempotency of `TauCeti.peterWeylBlockAveraging`.** Over an algebraically closed field `𝕜`,
the block character-averaging operator satisfies `P_π ∘ P_π = P_π`. -/
theorem peterWeylBlockAveraging_comp_self [IsAlgClosed 𝕜]
    (model : TauCeti.IrrepModel 𝕜 G) :
    (TauCeti.peterWeylBlockAveraging model).comp (TauCeti.peterWeylBlockAveraging model) =
      TauCeti.peterWeylBlockAveraging model := by
  rw [← convolutionOperator_isotypicKernel_eq_peterWeylBlockAveraging,
    convolutionOperator_comp_convolutionOperator, isotypicKernel_continuousConv_self]

/-- **Mutual orthogonality of `TauCeti.peterWeylBlockAveraging` operators.** For inequivalent
irreducible models `model` and `model'`, `P_π ∘ P_{π'} = 0` on `L²(G)`. -/
theorem peterWeylBlockAveraging_comp_orthogonal
    {model model' : TauCeti.IrrepModel 𝕜 G}
    (hne : IsEmpty (_root_.ContRepresentation.Equiv model.rep model'.rep)) :
    (TauCeti.peterWeylBlockAveraging model).comp
      (TauCeti.peterWeylBlockAveraging model') = 0 := by
  rw [← convolutionOperator_isotypicKernel_eq_peterWeylBlockAveraging model,
    ← convolutionOperator_isotypicKernel_eq_peterWeylBlockAveraging model',
    convolutionOperator_comp_convolutionOperator, isotypicKernel_continuousConv_orthogonal hne,
    TauCeti.convolutionOperator_zero]

/-- **Kronecker-delta composition law for `TauCeti.peterWeylBlockAveraging`.** Across a pairwise
inequivalent family of irreducible models over an algebraically closed field `𝕜`,
`P_i ∘ P_j = δ_{ij} P_i`. -/
theorem peterWeylBlockAveraging_comp_eq_ite [IsAlgClosed 𝕜] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel 𝕜 G)
    (hne : Pairwise fun i j ↦
      IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (i j : ι) :
    (TauCeti.peterWeylBlockAveraging (models i)).comp
        (TauCeti.peterWeylBlockAveraging (models j)) =
      if i = j then TauCeti.peterWeylBlockAveraging (models i) else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    exact peterWeylBlockAveraging_comp_self (models i)
  · rw [ite_eq_right hij]
    exact peterWeylBlockAveraging_comp_orthogonal (hne hij)

/-- **Identification of isotypic kernel convolution with orthogonal block projection.** For a
skeleton `models` of the unitary dual over an algebraically closed field `𝕜`, embedding the
continuous convolution `convolutionCLM (isotypicKernel (models i)) f` into `L²(G)` equals
`(peterWeylBlock (models i)).starProjection f`. -/
theorem convolutionCLM_isotypicKernel_eq_starProjection [IsAlgClosed 𝕜]
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models) (i : ι)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    ContinuousMap.toLp 2 (TauCeti.haarProb G) 𝕜
        (TauCeti.convolutionCLM
          (ContRepresentation.isotypicKernel (models i).rep (models i).continuous_rep) f) =
      (TauCeti.peterWeylBlock (models i)).starProjection f := by
  rw [← TauCeti.convolutionOperator_apply,
    convolutionOperator_isotypicKernel_eq_peterWeylBlockAveraging,
    TauCeti.peterWeylBlockAveraging_eq_starProjection h i]

/-! ### Section 4: Parseval Energy Decomposition Across Isotypic Blocks -/

/-- **Unconditional vector series decomposition across isotypic blocks.** For any skeleton
`models` of the unitary dual, every `f ∈ L²(G)` is the unconditional sum of its orthogonal
projections onto the Peter-Weyl isotypic blocks. -/
theorem hasSum_isotypicProjection
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    HasSum (fun i : ι ↦
      ((TauCeti.peterWeylBlock (models i)).starProjection f : Lp 𝕜 2 (TauCeti.haarProb G))) f := by
  set hH := TauCeti.isHilbertSum_peterWeylBlock h
  have hs := hH.hasSum_linearIsometryEquiv_symm (hH.linearIsometryEquiv f)
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  refine hs.congr_fun fun i ↦ ?_
  exact coe_isHilbertSum_peterWeylBlock_symm_apply h f i

/-- **Unconditional Parseval energy series across isotypic blocks.** The squared `L²(G)` norms of
the orthogonal projections of `f` onto the Peter-Weyl blocks sum unconditionally to `‖f‖²`. -/
theorem hasSum_norm_sq_isotypicProjection
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    HasSum (fun i : ι ↦ ‖(TauCeti.peterWeylBlock (models i)).starProjection f‖ ^ 2)
      (‖f‖ ^ 2) := by
  set hH := TauCeti.isHilbertSum_peterWeylBlock h
  have hnorm := lp.hasSum_norm (p := 2) (by norm_num) (hH.linearIsometryEquiv f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hnorm
  refine hnorm.congr_fun fun i ↦ ?_
  rw [coe_isHilbertSum_peterWeylBlock_symm_apply h f i]
  rfl

/-- **Summability of isotypic block energies.** The family of squared `L²(G)` norms of the
isotypic projections of `f` is summable. -/
theorem summable_norm_sq_isotypicProjection
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    Summable fun i : ι ↦ ‖(TauCeti.peterWeylBlock (models i)).starProjection f‖ ^ 2 :=
  (hasSum_norm_sq_isotypicProjection h f).summable

/-- **Parseval energy identity across Peter-Weyl isotypic blocks.** For any skeleton `models`
and `f ∈ L²(G)`, `∑' i, ‖P_i f‖² = ‖f‖²`. -/
theorem fourierParseval_isotypicBlocks
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    ∑' i : ι, ‖(TauCeti.peterWeylBlock (models i)).starProjection f‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_norm_sq_isotypicProjection h f).tsum_eq

/-- **Parseval energy identity for character block-averaging operators.** Over an algebraically
closed field `𝕜`, `∑' i, ‖peterWeylBlockAveraging (models i) f‖² = ‖f‖²`. -/
theorem fourierParseval_peterWeylBlockAveraging [IsAlgClosed 𝕜]
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    ∑' i : ι, ‖TauCeti.peterWeylBlockAveraging (models i) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simp_rw [TauCeti.peterWeylBlockAveraging_eq_starProjection h]
  exact fourierParseval_isotypicBlocks h f

/-- **Polarized Parseval identity across isotypic blocks.** For any `f, g ∈ L²(G)` and skeleton
`models`, `∑' i, ⟪P_i f, P_i g⟫ = ⟪f, g⟫`. -/
theorem polarizedParseval_isotypicBlocks
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f g : Lp 𝕜 2 (TauCeti.haarProb G)) :
    ∑' i : ι, ⟪(TauCeti.peterWeylBlock (models i)).starProjection f,
      (TauCeti.peterWeylBlock (models i)).starProjection g⟫_𝕜 = ⟪f, g⟫_𝕜 := by
  set hH := TauCeti.isHilbertSum_peterWeylBlock h
  have htsum : ⟪hH.linearIsometryEquiv f, hH.linearIsometryEquiv g⟫_𝕜 =
      ∑' i : ι, ⟪hH.linearIsometryEquiv f i, hH.linearIsometryEquiv g i⟫_𝕜 :=
    lp.inner_eq_tsum (hH.linearIsometryEquiv f) (hH.linearIsometryEquiv g)
  rw [LinearIsometryEquiv.inner_map_map] at htsum
  rw [htsum]
  refine tsum_congr fun i ↦ ?_
  rw [coe_isHilbertSum_peterWeylBlock_symm_apply h f i,
    coe_isHilbertSum_peterWeylBlock_symm_apply h g i]
  rfl

/-- **Block-wise Parseval formula in terms of Peter-Weyl Fourier coefficients.** For an
algebraically closed field `𝕜`, the squared `L²` norm of the orthogonal projection onto the
`i`-th block equals the finite sum of squared moduli of the Peter-Weyl coefficients in that
block. -/
theorem norm_sq_isotypicProjection_eq_sum_peterWeylCoeff [IsAlgClosed 𝕜]
    (models : ι → TauCeti.IrrepModel 𝕜 G) (i : ι)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    ‖(TauCeti.peterWeylBlock (models i)).starProjection f‖ ^ 2 =
      ∑ p : Fin (models i).dim × Fin (models i).dim,
        ‖TauCeti.peterWeylCoeff models f ⟨i, p⟩‖ ^ 2 := by
  let U := TauCeti.peterWeylBlock (models i)
  let b := TauCeti.peterWeylBlockOrthonormalBasis (models i)
  let u : U := ⟨U.starProjection f, Submodule.starProjection_apply_mem U f⟩
  have hu_norm : ‖U.starProjection f‖ = ‖u‖ := rfl
  rw [hu_norm, ← b.sum_sq_norm_inner_right u]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner : ⟪b p, u⟫_𝕜 = TauCeti.peterWeylCoeff models f ⟨i, p⟩ := by
    calc
      ⟪b p, u⟫_𝕜 = ⟪(b p : Lp 𝕜 2 (TauCeti.haarProb G)), U.starProjection f⟫_𝕜 := rfl
      _ = ⟪TauCeti.peterWeylFamily models ⟨i, p⟩, U.starProjection f⟫_𝕜 := by
        rw [TauCeti.coe_peterWeylBlockOrthonormalBasis models i p]
      _ = ⟪U.starProjection (TauCeti.peterWeylFamily models ⟨i, p⟩), f⟫_𝕜 := by
        simpa using (U.starProjection_isSymmetric
          (TauCeti.peterWeylFamily models ⟨i, p⟩) f).symm
      _ = ⟪TauCeti.peterWeylFamily models ⟨i, p⟩, f⟫_𝕜 := by
        rw [U.starProjection_eq_self_iff.2 (TauCeti.peterWeylFamily_mem_peterWeylBlock models i p)]
      _ = TauCeti.peterWeylCoeff models f ⟨i, p⟩ :=
        (TauCeti.peterWeylCoeff_eq_inner models f ⟨i, p⟩).symm
  rw [hinner]

/-- **Total Parseval identity for Peter-Weyl coefficients.** Over an algebraically closed field
`𝕜`, the sum of squared moduli of all Peter-Weyl coefficients of `f ∈ L²(G)` equals `‖f‖²`. -/
theorem tsum_norm_sq_peterWeylCoeff_eq_norm_sq [IsAlgClosed 𝕜]
    {models : ι → TauCeti.IrrepModel 𝕜 G} (h : TauCeti.IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (TauCeti.haarProb G)) :
    ∑' x : Σ i, Fin (models i).dim × Fin (models i).dim,
        ‖TauCeti.peterWeylCoeff models f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have htsum := (TauCeti.peterWeylBasis h).tsum_norm_sq_inner f
  refine Eq.trans ?_ htsum
  refine tsum_congr fun x ↦ ?_
  rw [TauCeti.coe_peterWeylBasis h, TauCeti.peterWeylCoeff_eq_inner]

/-! ### Section 5: Non-Vacuity Witnesses -/

/-- **Non-vacuity witness on the circle group.** Exhibits an explicit one-dimensional complex
irreducible model on `Multiplicative (AddCircle (1 : ℝ))` whose Peter-Weyl block has complex
dimension `1`. -/
theorem exists_irrepModel_fourier_witness :
    ∃ m : TauCeti.IrrepModel ℂ (Multiplicative (AddCircle (1 : ℝ))),
      m.dim = 1 ∧ Module.finrank ℂ (TauCeti.peterWeylBlock m) = 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨TauCeti.fourierIrrepModel (1 : ℝ) 1, TauCeti.fourierIrrepModel_dim (1 : ℝ) 1, ?_⟩
  rw [isotypicBlock_dim_eq_sq, TauCeti.fourierIrrepModel_dim]
  norm_num

/-- **Non-vacuity witness for block character-averaging operators.** Exhibits a compact
topological group `G` and an irreducible unitary model `m` on `G` whose character averaging
operator `TauCeti.peterWeylBlockAveraging m` is nonzero. -/
theorem exists_peterWeylBlockAveraging_nontrivial :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (m : TauCeti.IrrepModel ℂ G), TauCeti.peterWeylBlockAveraging m ≠ 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let m := TauCeti.fourierIrrepModel (1 : ℝ) 1
  let i0 : Fin m.dim := ⟨0, m.dim_pos⟩
  let v := TauCeti.peterWeylFamily (fun _ : Unit ↦ m) ⟨(), i0, i0⟩
  have hv_norm : ‖v‖ = 1 :=
    (TauCeti.orthonormal_peterWeylFamily_block (fun _ : Unit ↦ m) ()).1 (i0, i0)
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  have hfix : TauCeti.peterWeylBlockAveraging m v = v := by
    simp only [v, TauCeti.peterWeylFamily_apply, map_smul,
      TauCeti.peterWeylBlockAveraging_matrixCoeffLp_self]
  refine ⟨Multiplicative (AddCircle (1 : ℝ)), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, m, fun hzero ↦ ?_⟩
  apply hv_ne
  rw [← hfix, hzero, zero_apply]

end RepresentationTheory.PeterWeylCharInterop
