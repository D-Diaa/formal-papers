module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Explicit Haar Measure on $\mathrm{PGL}_n(\mathbb{R})$ and $\mathrm{PGL}_n(\mathbb{C})$

This module defines archimedean Siegel sets in $\mathrm{GL}_n(\mathbb{K})$ and
$\mathrm{PGL}_n(\mathbb{K})$ (and at infinite places $w$ of a number field $F$), projective group
isomorphisms induced by ring equivalences, and constructs an explicit Borel left Haar measure on
$\mathrm{PGL}_n(\mathbb{K})$ for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and $n \ge 1$.

The explicit Haar measure is constructed directly from product additive Haar measure on
$M_n(\mathbb{K})$ weighted by $|\det X|^{-d_{\mathbb{K}} n}$ restricted to the determinant shell
$D_0 = \{X \in \mathrm{GL}_n(\mathbb{K}) \mid 1 \le |\det X| < 2^n\}$. Its left-invariance follows
from the $\mathbb{Z}$-tiling by scalar powers $2^k I_n$, giving an elementary upper bound by matrix
Lebesgue measure on subsets of $D_0$.

## Main declarations

- `Dynamics.siegelSetGL`, `Dynamics.siegelSetPGL`: archimedean Siegel sets in
  $\mathrm{GL}_n(\mathbb{K})$ and $\mathrm{PGL}_n(\mathbb{K})$ for an `RCLike` field $\mathbb{K}$.
- `Dynamics.pglRingEquiv`, `Dynamics.pglHomeomorphOfRingEquiv`: group and topological group
  isomorphisms $\mathrm{PGL}_n(R) \simeq \mathrm{PGL}_n(S)$ induced by ring isomorphisms.
- `Dynamics.siegelSetPGLInfinitePlace`: archimedean Siegel set in $\mathrm{PGL}_n(F_w)$ at an
  infinite place $w$ of a number field $F$.
- `Dynamics.vecAddHaar`, `Dynamics.matAddHaar`, `Dynamics.detShellGL`, `Dynamics.twoPowScalarGL`:
  product additive Haar measures and determinant fundamental shell.
- `Dynamics.pglExplicitHaar`, `Dynamics.pglExplicitHaar_isHaarMeasure_real`,
  `Dynamics.pglExplicitHaar_isHaarMeasure_complex`, `Dynamics.pglExplicitHaar_le_matAddHaar`:
  explicit Borel left Haar measure on $\mathrm{PGL}_n(\mathbb{K})$ and its matrix-volume upper
  bound.
-/

open Filter Function MeasureTheory NumberField Set Topology
open scoped ENNReal MatrixGroups Pointwise

namespace Dynamics

@[expose] public section

/-! ### 1. Archimedean Siegel sets and projective ring-equivalence transport -/

/-- Archimedean Siegel set in $\mathrm{GL}_n(\mathbb{K})$: invertible matrices $g = u d k$ with
upper unitriangular $u$ having strictly upper-triangular entries bounded by $M$, positive real
diagonal $d$ satisfying $d_i \ge c_0 d_{i+1}$, and unitary/orthogonal $k$. -/
def siegelSetGL (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (c₀ M : ℝ) : Set (GL (Fin n) 𝕜) :=
  { g : GL (Fin n) 𝕜 | ∃ (u : GL (Fin n) 𝕜) (d : Fin n → ℝ) (k : GL (Fin n) 𝕜),
    u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ∧
    (∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M) ∧
    (∀ i, 0 < d i) ∧
    (∀ (i : ℕ) (hi : i + 1 < n),
      c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
    k ∈ unitarySubgroup (GL (Fin n) 𝕜) ∧
    (g : Matrix (Fin n) (Fin n) 𝕜) =
      (u : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
        (k : Matrix (Fin n) (Fin n) 𝕜) }

/-- Unfolding lemma for `siegelSetGL`. -/
lemma siegelSetGL_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (c₀ M : ℝ) :
    siegelSetGL 𝕜 n c₀ M =
      { g : GL (Fin n) 𝕜 | ∃ (u : GL (Fin n) 𝕜) (d : Fin n → ℝ) (k : GL (Fin n) 𝕜),
        u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ∧
        (∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M) ∧
        (∀ i, 0 < d i) ∧
        (∀ (i : ℕ) (hi : i + 1 < n),
          c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        k ∈ unitarySubgroup (GL (Fin n) 𝕜) ∧
        (g : Matrix (Fin n) (Fin n) 𝕜) =
          (u : Matrix (Fin n) (Fin n) 𝕜) *
            Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
            (k : Matrix (Fin n) (Fin n) 𝕜) } := rfl

/-- Projective archimedean Siegel set in $\mathrm{PGL}_n(\mathbb{K})$, defined as the image of
`siegelSetGL 𝕜 n c₀ M` under $\mathrm{GL}_n(\mathbb{K}) \to \mathrm{PGL}_n(\mathbb{K})$. -/
def siegelSetPGL (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (c₀ M : ℝ) : Set PGL(n, 𝕜) :=
  Matrix.ProjGenLinGroup.mk '' siegelSetGL 𝕜 n c₀ M

/-- Unfolding lemma for `siegelSetPGL`. -/
lemma siegelSetPGL_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (c₀ M : ℝ) :
    siegelSetPGL 𝕜 n c₀ M = Matrix.ProjGenLinGroup.mk '' siegelSetGL 𝕜 n c₀ M := rfl

/-- Group isomorphism $\mathrm{PGL}_n(R) \simeq^* \mathrm{PGL}_n(S)$ induced by a ring isomorphism
$e : R \simeq+* S$. -/
def pglRingEquiv {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (e : R ≃+* S) : PGL(n, R) ≃* PGL(n, S) where
  toFun := Matrix.ProjGenLinGroup.map (n := n) (e : R →+* S)
  invFun := Matrix.ProjGenLinGroup.map (n := n) (e.symm : S →+* R)
  left_inv x := by
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (e.symm : S →+* R)
      (Matrix.GeneralLinearGroup.map (e : R →+* S) g)) = Matrix.ProjGenLinGroup.mk g
    congr 1
    ext i j
    simp
  right_inv x := by
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (e : R →+* S)
      (Matrix.GeneralLinearGroup.map (e.symm : S →+* R) g)) = Matrix.ProjGenLinGroup.mk g
    congr 1
    ext i j
    simp
  map_mul' := (Matrix.ProjGenLinGroup.map (n := n) (e : R →+* S)).map_mul

/-- Unfolding lemma for `pglRingEquiv`. -/
@[simp] lemma pglRingEquiv_apply {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (e : R ≃+* S) (x : PGL(n, R)) :
    pglRingEquiv (n := n) e x = Matrix.ProjGenLinGroup.map (n := n) (e : R →+* S) x := rfl

/-- Unfolding lemma for `(pglRingEquiv e).symm`. -/
@[simp] lemma pglRingEquiv_symm_apply {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (e : R ≃+* S) (x : PGL(n, S)) :
    (pglRingEquiv (n := n) e).symm x =
      Matrix.ProjGenLinGroup.map (n := n) (e.symm : S →+* R) x := rfl

/-- Homeomorphism $\mathrm{PGL}_n(R) \simeq_{\mathrm{top}} \mathrm{PGL}_n(S)$ induced by a
bicontinuous ring isomorphism $e : R \simeq+* S$. -/
def pglHomeomorphOfRingEquiv {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalSemiring S]
    (e : R ≃+* S) (he : Continuous e) (hes : Continuous e.symm) : PGL(n, R) ≃ₜ PGL(n, S) where
  toEquiv := (pglRingEquiv (n := n) e).toEquiv
  continuous_toFun := continuous_projGenLinGroup_map (n := n) (f := (e : R →+* S)) he
  continuous_invFun := continuous_projGenLinGroup_map (n := n) (f := (e.symm : S →+* R)) hes

/-- Unfolding lemma for `pglHomeomorphOfRingEquiv`. -/
@[simp] lemma pglHomeomorphOfRingEquiv_apply {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalSemiring S]
    (e : R ≃+* S) (he : Continuous e) (hes : Continuous e.symm) (x : PGL(n, R)) :
    pglHomeomorphOfRingEquiv (n := n) e he hes x = pglRingEquiv (n := n) e x := rfl

/-- Archimedean Siegel set in $\mathrm{PGL}_n(F_w)$ at an infinite place $w$ of a field $F$,
defined via the canonical isometric identification $F_w \simeq \mathbb{R}$ (for real $w$) or
$F_w \simeq \mathbb{C}$ (for complex $w$). -/
noncomputable def siegelSetPGLInfinitePlace {F : Type*} [Field F]
    (w : InfinitePlace F) (n : ℕ) (c₀ M : ℝ) : Set PGL(n, w.Completion) := by
  classical
  exact if hw : w.IsReal then
    (pglRingEquiv (n := Fin n) (InfinitePlace.Completion.ringEquivRealOfIsReal hw)) ⁻¹'
      siegelSetPGL ℝ n c₀ M
  else
    (pglRingEquiv (n := Fin n) (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hw))) ⁻¹'
      siegelSetPGL ℂ n c₀ M

/-- Unfolding lemma for `siegelSetPGLInfinitePlace` at a real place. -/
lemma siegelSetPGLInfinitePlace_of_isReal {F : Type*} [Field F]
    {w : InfinitePlace F} (hw : w.IsReal) (n : ℕ) (c₀ M : ℝ) :
    siegelSetPGLInfinitePlace w n c₀ M =
      (pglRingEquiv (n := Fin n) (InfinitePlace.Completion.ringEquivRealOfIsReal hw)) ⁻¹'
        siegelSetPGL ℝ n c₀ M := by
  classical
  simp [siegelSetPGLInfinitePlace, hw]

/-- Unfolding lemma for `siegelSetPGLInfinitePlace` at a complex place. -/
lemma siegelSetPGLInfinitePlace_of_isComplex {F : Type*} [Field F]
    {w : InfinitePlace F} (hw : w.IsComplex) (n : ℕ) (c₀ M : ℝ) :
    siegelSetPGLInfinitePlace w n c₀ M =
      (pglRingEquiv (n := Fin n) (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)) ⁻¹'
        siegelSetPGL ℂ n c₀ M := by
  classical
  have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [siegelSetPGLInfinitePlace, hnr]

/-! ### 2. Explicit Haar measure on $\mathrm{PGL}_n(\mathbb{K})$ -/

section ExplicitHaar

/-- The coercion `Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜` is an open embedding. -/
theorem isOpenEmbedding_gl_val (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsOpenEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap Units.continuous_val
    Units.val_injective ?_
  intro U hU
  have hcont_inv : ContinuousOn
      (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M.det⁻¹ • M.adjugate)
      {M : Matrix (Fin n) (Fin n) 𝕜 | M.det ≠ 0} :=
    (continuous_id.matrix_det.continuousOn.inv₀ fun _ hM ↦ hM).smul
      continuous_id.matrix_adjugate.continuousOn
  have hcont_embed : ContinuousOn
      (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦
        (M, MulOpposite.op (M.det⁻¹ • M.adjugate)))
      {M : Matrix (Fin n) (Fin n) 𝕜 | M.det ≠ 0} :=
    continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn hcont_inv)
  obtain ⟨V, hV_open, hV_eq⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hU
  have hinv_eq : ∀ g : GL (Fin n) 𝕜,
      ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
        (g : Matrix (Fin n) (Fin n) 𝕜).det⁻¹ • (g : Matrix (Fin n) (Fin n) 𝕜).adjugate := by
    intro g
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hEq_img : Units.val '' U =
      {M : Matrix (Fin n) (Fin n) 𝕜 | M.det ≠ 0} ∩
        (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦
          (M, MulOpposite.op (M.det⁻¹ • M.adjugate))) ⁻¹' V := by
    ext M
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hdet : (g : Matrix (Fin n) (Fin n) 𝕜).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
      refine ⟨hdet, ?_⟩
      have hmem : ((g : Matrix (Fin n) (Fin n) 𝕜),
          MulOpposite.op ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) ∈ V := by
        rw [← hV_eq] at hg
        exact hg
      simpa [hinv_eq g] using hmem
    · rintro ⟨hdet, hMV⟩
      have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨g, rfl⟩ := hu
      refine ⟨g, ?_, rfl⟩
      rw [← hV_eq]
      change ((g : Matrix (Fin n) (Fin n) 𝕜),
        MulOpposite.op ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) ∈ V
      simpa [hinv_eq g] using hMV
  rw [hEq_img]
  exact hcont_embed.isOpen_inter_preimage (isOpen_ne.preimage continuous_id.matrix_det) hV_open

/-- Left multiplication by `g` as a `𝕜`-linear endomorphism of `Matrix (Fin n) (Fin n) 𝕜`. -/
private def leftMulMatLin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (g : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜 where
  toFun X := g * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' c X := by simp

private lemma det_leftMulMatLin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (g : Matrix (Fin n) (Fin n) 𝕜) :
    (leftMulMatLin g).det = g.det ^ n := by
  let e : Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] (Fin n × Fin n → 𝕜) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : (Fin n × Fin n → 𝕜) →ₗ[𝕜] (Fin n × Fin n → 𝕜) :=
    e.toLinearMap.comp ((leftMulMatLin g).comp e.symm.toLinearMap)
  have hconj : (leftMulMatLin g).det = L.det := (LinearMap.det_conj (leftMulMatLin g) e).symm
  rw [hconj, ← LinearMap.det_toMatrix (Pi.basisFun 𝕜 (Fin n × Fin n))]
  have hmat : LinearMap.toMatrix (Pi.basisFun 𝕜 (Fin n × Fin n))
      (Pi.basisFun 𝕜 (Fin n × Fin n)) L = Matrix.blockDiagonal (fun _ : Fin n ↦ g) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.blockDiagonal_apply]
    change (g * Matrix.of (fun i j ↦
        (Pi.single (M := fun _ : Fin n × Fin n ↦ 𝕜) (i₂, j₂) (1 : 𝕜)) (i, j))) i₁ j₁ =
      if j₁ = j₂ then g i₁ i₂ else 0
    rw [Matrix.mul_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i₂]
      · simp [Pi.single_apply]
      · intro b _ hb
        simp [Pi.single_apply, hb]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Pi.single_apply, hj]
  rw [hmat, Matrix.det_blockDiagonal]
  simp

private lemma abs_det_restrictScalars_leftMulMatLin_real {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :
    |((leftMulMatLin g).restrictScalars ℝ).det| = ‖g.det‖ ^ (Module.finrank ℝ ℝ * n) := by
  have h : (leftMulMatLin g).restrictScalars ℝ = leftMulMatLin g := rfl
  rw [h, det_leftMulMatLin, Module.finrank_self, one_mul, Real.norm_eq_abs, abs_pow]

private lemma abs_det_restrictScalars_leftMulMatLin_complex {n : ℕ}
    (g : Matrix (Fin n) (Fin n) ℂ) :
    |((leftMulMatLin g).restrictScalars ℝ).det| = ‖g.det‖ ^ (Module.finrank ℝ ℂ * n) := by
  rw [LinearMap.det_restrictScalars_eq_normSq, det_leftMulMatLin, map_pow,
    Complex.normSq_eq_norm_sq, Complex.finrank_real_complex, abs_of_nonneg (by positivity),
    pow_mul]

/-- Product additive Haar measure on `Fin n → 𝕜` built from `Measure.addHaar` on `𝕜`. -/
noncomputable def vecAddHaar (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (n : ℕ) : Measure (Fin n → 𝕜) :=
  Measure.pi fun _ : Fin n ↦ (Measure.addHaar : Measure 𝕜)

/-- Unfolding lemma for `vecAddHaar`. -/
lemma vecAddHaar_def (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (n : ℕ) :
    vecAddHaar 𝕜 n = Measure.pi fun _ : Fin n ↦ (Measure.addHaar : Measure 𝕜) := rfl

/-- `vecAddHaar 𝕜 n` is $\sigma$-finite. -/
instance instSigmaFinite_vecAddHaar (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) : SigmaFinite (vecAddHaar 𝕜 n) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun _ : Fin n ↦ (Measure.addHaar : Measure 𝕜)))

/-- `vecAddHaar 𝕜 n` is an additive Haar measure on `Fin n → 𝕜`. -/
instance instIsAddHaarMeasure_vecAddHaar (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) : (vecAddHaar 𝕜 n).IsAddHaarMeasure :=
  inferInstanceAs (Measure.pi fun _ : Fin n ↦ (Measure.addHaar : Measure 𝕜)).IsAddHaarMeasure

/-- Product additive Haar measure on `Matrix (Fin n) (Fin n) 𝕜` pushed forward from rows
`Fin n → Fin n → 𝕜`. -/
noncomputable def matAddHaar (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (n : ℕ) : Measure (Matrix (Fin n) (Fin n) 𝕜) :=
  Measure.map (Matrix.of : (Fin n → Fin n → 𝕜) → Matrix (Fin n) (Fin n) 𝕜)
    (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n)

/-- Evaluation of `matAddHaar` on measurable sets via the row product measure. -/
lemma matAddHaar_apply (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (n : ℕ) {s : Set (Matrix (Fin n) (Fin n) 𝕜)} (hs : MeasurableSet s) :
    matAddHaar 𝕜 n s = (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n) (Matrix.of ⁻¹' s) :=
  Measure.map_apply (Matrix.measurable_of (Fin n) (Fin n) 𝕜) hs

/-- `matAddHaar 𝕜 n` is an additive Haar measure on `Matrix (Fin n) (Fin n) 𝕜`. -/
instance instIsAddHaarMeasure_matAddHaar (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) : (matAddHaar 𝕜 n).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  let e : (Fin n → Fin n → 𝕜) ≃+ Matrix (Fin n) (Fin n) 𝕜 :=
    { toFun := Matrix.of
      invFun := Matrix.of.symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous e := continuous_id
  have hcont_symm : Continuous e.symm := continuous_id
  exact e.isAddHaarMeasure_map (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n) hcont hcont_symm

/-- Determinant weight $|\det X|^{-d n}$ on $M_n(\mathbb{K})$. -/
private noncomputable def detWeight (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) 𝕜) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖X.det‖ ^ (Module.finrank ℝ 𝕜 * n))⁻¹)

private lemma measurable_detWeight (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (n : ℕ) : Measurable (detWeight 𝕜 n) :=
  ENNReal.continuous_ofReal.measurable.comp
    ((continuous_norm.comp continuous_id.matrix_det).pow _).measurable.inv

/-- Explicit left-invariant measure on $\mathrm{GL}_n(\mathbb{K})$ pulled back from
$|\det X|^{-d n} \, dX$ on $M_n(\mathbb{K})$. -/
private noncomputable def glExplicitMeasure (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) [MeasurableSpace (GL (Fin n) 𝕜)] : Measure (GL (Fin n) 𝕜) :=
  ((matAddHaar 𝕜 n).withDensity (detWeight 𝕜 n)).comap
    (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)

private lemma glExplicitMeasure_apply {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {n : ℕ} [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    {E : Set (GL (Fin n) 𝕜)} (hE : MeasurableSet E) :
    glExplicitMeasure 𝕜 n E =
      ∫⁻ X in (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) '' E,
        detWeight 𝕜 n X ∂(matAddHaar 𝕜 n) := by
  have hemb : MeasurableEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :=
    (isOpenEmbedding_gl_val 𝕜 n).measurableEmbedding
  rw [glExplicitMeasure,
    Measure.comap_apply _ hemb.injective (fun s hs ↦ hemb.measurableSet_image.mpr hs) _ hE,
    withDensity_apply _ (hemb.measurableSet_image.mpr hE)]

private lemma glExplicitMeasure_preimage_mul {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    (hd : ∀ g : Matrix (Fin n) (Fin n) 𝕜,
      |((leftMulMatLin g).restrictScalars ℝ).det| = ‖g.det‖ ^ (Module.finrank ℝ 𝕜 * n))
    (g : GL (Fin n) 𝕜) {E : Set (GL (Fin n) 𝕜)} (hE : MeasurableSet E) :
    glExplicitMeasure 𝕜 n ((g * ·) ⁻¹' E) = glExplicitMeasure 𝕜 n E := by
  have hemb : MeasurableEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :=
    (isOpenEmbedding_gl_val 𝕜 n).measurableEmbedding
  have hE' : MeasurableSet ((g * ·) ⁻¹' E) := hE.preimage (continuous_const_mul g).measurable
  rw [glExplicitMeasure_apply hE', glExplicitMeasure_apply hE]
  let f : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
    (leftMulMatLin (g : Matrix (Fin n) (Fin n) 𝕜)).restrictScalars ℝ
  let finv : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
    (leftMulMatLin ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).restrictScalars ℝ
  have hf_cont : Continuous f := continuous_const.matrix_mul continuous_id
  have hfg : ∀ X, f (finv X) = X := fun X ↦ by
    change (g : Matrix (Fin n) (Fin n) 𝕜) *
      (((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * X) = X
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hgf : ∀ X, finv (f X) = X := fun X ↦ by
    change ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
      ((g : Matrix (Fin n) (Fin n) 𝕜) * X) = X
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hdet_pos : 0 < ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
    norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))
  have hc_pos : 0 < ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ ^ (Module.finrank ℝ 𝕜 * n) :=
    pow_pos hdet_pos _
  set c : ℝ≥0∞ :=
    ENNReal.ofReal (‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ ^ (Module.finrank ℝ 𝕜 * n))⁻¹
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap : Measure.map f (matAddHaar 𝕜 n) = c • matAddHaar 𝕜 n := by
    let eOf : (Fin n → Fin n → 𝕜) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
      { toFun := Matrix.of
        invFun := Matrix.of.symm
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let finvPi : (Fin n → Fin n → 𝕜) →ₗ[ℝ] (Fin n → Fin n → 𝕜) :=
      eOf.symm.toLinearMap.comp (finv.comp eOf.toLinearMap)
    have hdet_finvPi : finvPi.det = finv.det := LinearMap.det_conj finv eOf.symm
    have hpi_haar : (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure _
    ext s hs
    rw [Measure.map_apply hf_cont.measurable hs, smul_apply, smul_eq_mul]
    rw [matAddHaar_apply 𝕜 n (hs.preimage hf_cont.measurable), matAddHaar_apply 𝕜 n hs]
    have hpre : Matrix.of ⁻¹' (f ⁻¹' s) = finvPi '' (Matrix.of ⁻¹' s) := by
      ext X
      constructor
      · intro hX
        refine ⟨eOf.symm (f (eOf X)), hX, ?_⟩
        change Matrix.of.symm (finv (f (Matrix.of X))) = X
        rw [hgf]; rfl
      · rintro ⟨Y, hY, rfl⟩
        change f (finv (Matrix.of Y)) ∈ s
        rwa [hfg]
    rw [hpre, Measure.addHaar_image_linearMap (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n) finvPi,
      hdet_finvPi, hd]
    have hdetinv : ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det =
        (g : Matrix (Fin n) (Fin n) 𝕜).det⁻¹ := by
      have h1 : (g : Matrix (Fin n) (Fin n) 𝕜).det *
          ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      exact eq_inv_of_mul_eq_one_right h1
    rw [hdetinv, norm_inv, inv_pow]
  have himg : (Units.val '' ((g * ·) ⁻¹' E)) = f ⁻¹' (Units.val '' E) := by
    ext X
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h, hh, rfl⟩
    · rintro ⟨h, hh, hX⟩
      refine ⟨g⁻¹ * h, ?_, ?_⟩
      · simpa [Set.mem_preimage] using hh
      · rw [Units.val_mul, hX]
        exact hgf X
  have hmeasA : MeasurableSet (Units.val '' E) := hemb.measurableSet_image.mpr hE
  have hcalc : c * ∫⁻ Y in Units.val '' E, detWeight 𝕜 n Y ∂(matAddHaar 𝕜 n) =
      ∫⁻ X in f ⁻¹' (Units.val '' E), detWeight 𝕜 n (f X) ∂(matAddHaar 𝕜 n) := by
    calc c * ∫⁻ Y in Units.val '' E, detWeight 𝕜 n Y ∂(matAddHaar 𝕜 n)
        = ∫⁻ Y in Units.val '' E, detWeight 𝕜 n Y ∂(c • matAddHaar 𝕜 n) := by
            rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ Y in Units.val '' E, detWeight 𝕜 n Y ∂(Measure.map f (matAddHaar 𝕜 n)) := by
            rw [hmap]
      _ = ∫⁻ X in f ⁻¹' (Units.val '' E), detWeight 𝕜 n (f X) ∂(matAddHaar 𝕜 n) := by
            rw [setLIntegral_map hmeasA (measurable_detWeight 𝕜 n) hf_cont.measurable]
  have hweight : ∀ X, detWeight 𝕜 n (f X) = c * detWeight 𝕜 n X := fun X ↦ by
    simp only [detWeight, f, LinearMap.coe_restrictScalars, leftMulMatLin, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.det_mul, norm_mul, mul_pow, mul_inv, c]
    rw [ENNReal.ofReal_mul (by positivity)]
  rw [himg]
  have hcalc2 : c * ∫⁻ Y in Units.val '' E, detWeight 𝕜 n Y ∂(matAddHaar 𝕜 n) =
      c * ∫⁻ X in f ⁻¹' (Units.val '' E), detWeight 𝕜 n X ∂(matAddHaar 𝕜 n) := by
    rw [hcalc, ← lintegral_const_mul c (measurable_detWeight 𝕜 n)]
    exact setLIntegral_congr_fun (hmeasA.preimage hf_cont.measurable) fun X _ ↦ hweight X
  exact ((ENNReal.mul_right_inj hc0 hct).mp hcalc2).symm

/-- Scalar power of $2$ in $\mathrm{GL}_n(\mathbb{K})$: $2^k I_n$. -/
noncomputable def twoPowScalarGL (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (k : ℤ) : GL (Fin n) 𝕜 :=
  Matrix.GeneralLinearGroup.scalar (Fin n)
    (Units.mk0 ((2 : 𝕜) ^ k) (zpow_ne_zero k (by norm_num)))

/-- `twoPowScalarGL 𝕜 n k` lies in the center of $\mathrm{GL}_n(\mathbb{K})$. -/
lemma twoPowScalarGL_mem_center (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (k : ℤ) :
    twoPowScalarGL 𝕜 n k ∈ Subgroup.center (GL (Fin n) 𝕜) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨_, rfl⟩

/-- Determinant norm scaling under multiplication by `twoPowScalarGL 𝕜 n k`. -/
lemma norm_det_twoPowScalarGL_mul (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (k : ℤ)
    (g : GL (Fin n) 𝕜) :
    ‖((twoPowScalarGL 𝕜 n k * g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det‖ =
      (2 : ℝ) ^ (k * (n : ℤ)) * ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ := by
  rw [Units.val_mul, Matrix.det_mul, norm_mul]
  congr 1
  have hdet : ((twoPowScalarGL 𝕜 n k : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det =
      ((2 : 𝕜) ^ k) ^ n := by
    simp [twoPowScalarGL, Fintype.card_fin]
  rw [hdet, norm_pow, norm_zpow, RCLike.norm_ofNat, ← zpow_natCast, ← zpow_mul]

/-- Determinant fundamental shell $D_0 = \{g \in \mathrm{GL}_n(\mathbb{K}) \mid
1 \le |\det g| < 2^n\}$. -/
def detShellGL (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Set (GL (Fin n) 𝕜) :=
  { g | 1 ≤ ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ ∧
    ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ < (2 : ℝ) ^ n }

/-- Membership characterization for `detShellGL`. -/
@[simp] lemma mem_detShellGL {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {g : GL (Fin n) 𝕜} :
    g ∈ detShellGL 𝕜 n ↔
      1 ≤ ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ ∧
        ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ < (2 : ℝ) ^ n := Iff.rfl

private lemma measurableSet_detShellGL (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)] :
    MeasurableSet (detShellGL 𝕜 n) := by
  have hcont : Continuous fun g : GL (Fin n) 𝕜 ↦ ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
    continuous_norm.comp (continuous_id.matrix_det.comp Units.continuous_val)
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isOpen_lt hcont continuous_const).measurableSet

/-- Every $g \in \mathrm{GL}_n(\mathbb{K})$ is carried into `detShellGL 𝕜 n` by a unique scalar
power `twoPowScalarGL 𝕜 n k`. -/
lemma detShellGL_partition (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (g : GL (Fin n) 𝕜) :
    ∃! k : ℤ, twoPowScalarGL 𝕜 n k * g ∈ detShellGL 𝕜 n := by
  have hdet_pos : 0 < ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
    norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2
  set k₀ : ℤ := -⌊Real.log ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ / ((n : ℝ) * Real.log 2)⌋
  have hmem : twoPowScalarGL 𝕜 n k₀ * g ∈ detShellGL 𝕜 n := by
    rw [mem_detShellGL, norm_det_twoPowScalarGL_mul]
    set q : ℝ := Real.log ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ / ((n : ℝ) * Real.log 2)
    have hmul1 : (⌊q⌋ : ℝ) * ((n : ℝ) * Real.log 2) ≤
        Real.log ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
      (le_div_iff₀ hden).mp (Int.floor_le q)
    have hmul2 : Real.log ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ <
        ((⌊q⌋ : ℝ) + 1) * ((n : ℝ) * Real.log 2) :=
      (div_lt_iff₀ hden).mp (Int.lt_floor_add_one q)
    have hpow_eq : (2 : ℝ) ^ (k₀ * (n : ℤ)) =
        Real.exp ((k₀ : ℝ) * ((n : ℝ) * Real.log 2)) := by
      rw [← Real.rpow_intCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      ring_nf
    have hdet_eq : ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ =
        Real.exp (Real.log ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖) :=
      (Real.exp_log hdet_pos).symm
    have h2n_eq : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm]
    rw [hpow_eq, hdet_eq, ← Real.exp_add, h2n_eq]
    constructor
    · rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      simp only [k₀, Int.cast_neg]
      linarith
    · apply Real.exp_lt_exp.mpr
      simp only [k₀, Int.cast_neg]
      linarith
  have hcontra : ∀ {a b : ℤ}, a < b →
      1 ≤ (2 : ℝ) ^ (a * (n : ℤ)) * ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ →
      (2 : ℝ) ^ (b * (n : ℤ)) * ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ < (2 : ℝ) ^ n → False := by
    intro a b hab ha hb
    have hle : a + 1 ≤ b := Int.add_one_le_iff.mpr hab
    have hkn : (a : ℤ) * n + n ≤ b * n := by
      have : (a + 1) * (n : ℤ) ≤ b * (n : ℤ) :=
        mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg n)
      linarith
    have hpow : (2 : ℝ) ^ (a * (n : ℤ)) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (b * (n : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
    have hmul : (2 : ℝ) ^ (a * (n : ℤ)) * (2 : ℝ) ^ n * ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ ≤
        (2 : ℝ) ^ (b * (n : ℤ)) * ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
      mul_le_mul_of_nonneg_right hpow hdet_pos.le
    have hmul2 : (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ (a * (n : ℤ)) * (2 : ℝ) ^ n * ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ := by
      have : (2 : ℝ) ^ n * 1 ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (a * (n : ℤ)) *
          ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      linarith
    linarith
  refine ⟨k₀, hmem, fun k hk ↦ ?_⟩
  by_contra hne
  dsimp only at hk
  rw [mem_detShellGL, norm_det_twoPowScalarGL_mul] at hk hmem
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra hlt hk.1 hmem.2
  · exact hcontra hgt hmem.1 hk.2

end ExplicitHaar

end

public section

section ExplicitHaarMeasure

/-- Explicit Borel left Haar measure on $\mathrm{PGL}_n(\mathbb{K})$ defined as the pushforward of
the weighted $\mathrm{GL}_n(\mathbb{K})$ measure restricted to `detShellGL 𝕜 n`. -/
noncomputable def pglExplicitHaar (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) [MeasurableSpace (GL (Fin n) 𝕜)]
    [MeasurableSpace PGL(n, 𝕜)] : Measure PGL(n, 𝕜) :=
  ((glExplicitMeasure 𝕜 n).restrict (detShellGL 𝕜 n)).map
    (Matrix.ProjGenLinGroup.mk (n := Fin n) (R := 𝕜))

private lemma pglExplicitHaar_isMulLeftInvariant {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    [MeasurableSpace PGL(n, 𝕜)] [BorelSpace PGL(n, 𝕜)]
    (hd : ∀ g : Matrix (Fin n) (Fin n) 𝕜,
      |((leftMulMatLin g).restrictScalars ℝ).det| = ‖g.det‖ ^ (Module.finrank ℝ 𝕜 * n)) :
    (pglExplicitHaar 𝕜 n).IsMulLeftInvariant := by
  let π : GL (Fin n) 𝕜 →* PGL(n, 𝕜) := Matrix.ProjGenLinGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨g₀, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective h
  ext E hE
  rw [Measure.map_apply (continuous_const_mul (π g₀)).measurable hE]
  rw [pglExplicitHaar,
    Measure.map_apply hπ_meas (hE.preimage (continuous_const_mul (π g₀)).measurable),
    Measure.map_apply hπ_meas hE,
    Measure.restrict_apply (hπ_meas (hE.preimage (continuous_const_mul (π g₀)).measurable)),
    Measure.restrict_apply (hπ_meas hE)]
  have hpre_eq : π ⁻¹' ((π g₀ * ·) ⁻¹' E) = (g₀ * ·) ⁻¹' (π ⁻¹' E) := by
    ext x
    simp [map_mul]
  rw [hpre_eq]
  have hshift : glExplicitMeasure 𝕜 n ((g₀ * ·) ⁻¹' (π ⁻¹' E) ∩ detShellGL 𝕜 n) =
      glExplicitMeasure 𝕜 n (π ⁻¹' E ∩ ((g₀⁻¹ * ·) ⁻¹' detShellGL 𝕜 n)) := by
    have hset : (g₀ * ·) ⁻¹' (π ⁻¹' E) ∩ detShellGL 𝕜 n =
        (g₀ * ·) ⁻¹' (π ⁻¹' E ∩ ((g₀⁻¹ * ·) ⁻¹' detShellGL 𝕜 n)) := by
      ext x; simp
    rw [hset]
    exact glExplicitMeasure_preimage_mul hd g₀
      ((hπ_meas hE).inter
        ((measurableSet_detShellGL 𝕜 n).preimage (continuous_const_mul g₀⁻¹).measurable))
  rw [hshift]
  set A : Set (GL (Fin n) 𝕜) := π ⁻¹' E
  set D : Set (GL (Fin n) 𝕜) := detShellGL 𝕜 n
  set D' : Set (GL (Fin n) 𝕜) := (g₀⁻¹ * ·) ⁻¹' D
  have hA_meas : MeasurableSet A := hπ_meas hE
  have hD_meas : MeasurableSet D := measurableSet_detShellGL 𝕜 n
  have hD'_meas : MeasurableSet D' := hD_meas.preimage (continuous_const_mul g₀⁻¹).measurable
  have htile : (⋃ k : ℤ, (twoPowScalarGL 𝕜 n k * ·) ⁻¹' D) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact (detShellGL_partition 𝕜 hn x).exists
  have hdisj : Pairwise fun k₁ k₂ : ℤ ↦
      Disjoint ((twoPowScalarGL 𝕜 n k₁ * ·) ⁻¹' D) ((twoPowScalarGL 𝕜 n k₂ * ·) ⁻¹' D) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((detShellGL_partition 𝕜 hn x).unique hx₁ hx₂)
  have hcomm : ∀ (k : ℤ) (x : GL (Fin n) 𝕜),
      g₀⁻¹ * (twoPowScalarGL 𝕜 n k * x) = twoPowScalarGL 𝕜 n k * (g₀⁻¹ * x) := fun k x ↦ by
    have hc := Subgroup.mem_center_iff.mp (twoPowScalarGL_mem_center 𝕜 n k) g₀⁻¹
    rw [← mul_assoc, hc, mul_assoc]
  have htile' : (⋃ k : ℤ, (twoPowScalarGL 𝕜 n k * ·) ⁻¹' D') = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, D']
    obtain ⟨k, hk, -⟩ := detShellGL_partition 𝕜 hn (g₀⁻¹ * x)
    exact ⟨k, by rwa [hcomm]⟩
  have hdisj' : Pairwise fun k₁ k₂ : ℤ ↦
      Disjoint ((twoPowScalarGL 𝕜 n k₁ * ·) ⁻¹' D') ((twoPowScalarGL 𝕜 n k₂ * ·) ⁻¹' D') := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_preimage, Set.mem_preimage, hcomm] at hx₁ hx₂
    exact hne ((detShellGL_partition 𝕜 hn (g₀⁻¹ * x)).unique hx₁ hx₂)
  have hA_inv : ∀ k : ℤ, (twoPowScalarGL 𝕜 n k * ·) ⁻¹' A = A := fun k ↦ by
    ext x
    simp only [Set.mem_preimage, A, map_mul]
    have h1 : π (twoPowScalarGL 𝕜 n k) = 1 :=
      Matrix.ProjGenLinGroup.mk_eq_one.mpr (twoPowScalarGL_mem_center 𝕜 n k)
    rw [h1, one_mul]
  have hinv_scalar : ∀ k : ℤ, (twoPowScalarGL 𝕜 n k)⁻¹ = twoPowScalarGL 𝕜 n (-k) := fun k ↦ by
    apply Units.ext
    ext i j
    simp [twoPowScalarGL, Matrix.GeneralLinearGroup.scalar, zpow_neg]
  calc glExplicitMeasure 𝕜 n (A ∩ D')
      = glExplicitMeasure 𝕜 n (⋃ k : ℤ, A ∩ D' ∩ ((twoPowScalarGL 𝕜 n k * ·) ⁻¹' D)) := by
          rw [← Set.inter_iUnion, htile, Set.inter_univ]
    _ = ∑' k : ℤ, glExplicitMeasure 𝕜 n (A ∩ D' ∩ ((twoPowScalarGL 𝕜 n k * ·) ⁻¹' D)) := by
          refine measure_iUnion (fun k₁ k₂ hne ↦
            (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right)
            fun k ↦ (hA_meas.inter hD'_meas).inter
              (hD_meas.preimage (continuous_const_mul _).measurable)
    _ = ∑' k : ℤ, glExplicitMeasure 𝕜 n (A ∩ ((twoPowScalarGL 𝕜 n (-k) * ·) ⁻¹' D') ∩ D) := by
          refine tsum_congr fun k ↦ ?_
          have hset : A ∩ D' ∩ ((twoPowScalarGL 𝕜 n k * ·) ⁻¹' D) =
              (twoPowScalarGL 𝕜 n k * ·) ⁻¹'
                (A ∩ ((twoPowScalarGL 𝕜 n (-k) * ·) ⁻¹' D') ∩ D) := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_preimage, ← hinv_scalar]
            have hAx : twoPowScalarGL 𝕜 n k * x ∈ A ↔ x ∈ A := by
              rw [← Set.mem_preimage, hA_inv k]
            simp [hAx, inv_mul_cancel_left]
          rw [hset]
          exact glExplicitMeasure_preimage_mul hd (twoPowScalarGL 𝕜 n k)
            ((hA_meas.inter (hD'_meas.preimage (continuous_const_mul _).measurable)).inter hD_meas)
    _ = ∑' k : ℤ, glExplicitMeasure 𝕜 n (A ∩ ((twoPowScalarGL 𝕜 n k * ·) ⁻¹' D') ∩ D) :=
          (Equiv.neg ℤ).tsum_eq fun k ↦
            glExplicitMeasure 𝕜 n (A ∩ ((twoPowScalarGL 𝕜 n k * ·) ⁻¹' D') ∩ D)
    _ = glExplicitMeasure 𝕜 n (⋃ k : ℤ, A ∩ ((twoPowScalarGL 𝕜 n k * ·) ⁻¹' D') ∩ D) := by
          symm
          refine measure_iUnion (fun k₁ k₂ hne ↦
            (hdisj' hne).mono (Set.inter_subset_left.trans Set.inter_subset_right)
              (Set.inter_subset_left.trans Set.inter_subset_right))
            fun k ↦ (hA_meas.inter
              (hD'_meas.preimage (continuous_const_mul _).measurable)).inter hD_meas
    _ = glExplicitMeasure 𝕜 n (A ∩ D) := by
          congr 1
          ext x
          have hx : ∃ k : ℤ, x ∈ (twoPowScalarGL 𝕜 n k * ·) ⁻¹' D' :=
            Set.mem_iUnion.mp (htile' ▸ Set.mem_univ x)
          simp only [Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun ⟨_, ⟨hA, _⟩, hD⟩ ↦ ⟨hA, hD⟩, fun ⟨hA, hD⟩ ↦
            let ⟨k, hk⟩ := hx; ⟨k, ⟨hA, hk⟩, hD⟩⟩

private lemma pglExplicitHaar_isOpenPosMeasure {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    [MeasurableSpace PGL(n, 𝕜)] [BorelSpace PGL(n, 𝕜)] :
    (pglExplicitHaar 𝕜 n).IsOpenPosMeasure := by
  let π : GL (Fin n) 𝕜 →* PGL(n, 𝕜) := Matrix.ProjGenLinGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [pglExplicitHaar, Measure.map_apply hπ_cont.measurable hU.measurableSet,
    Measure.restrict_apply (hU.preimage hπ_cont).measurableSet]
  obtain ⟨y, hyU⟩ := hUne
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective y
  have hdet_pos : 0 < ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
    norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set r : ℝ := ((3 / 2 : ℝ) / ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖) ^ ((n : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  let sr : GL (Fin n) 𝕜 :=
    Matrix.GeneralLinearGroup.scalar (Fin n)
      (Units.mk0 (r : 𝕜) (RCLike.ofReal_ne_zero.mpr hr_pos.ne'))
  have hsr_center : sr ∈ Subgroup.center (GL (Fin n) 𝕜) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨_, rfl⟩
  let g' : GL (Fin n) 𝕜 := sr * g
  have hg'_mem_pre : g' ∈ π ⁻¹' U := by
    change π (sr * g) ∈ U
    rw [map_mul, Matrix.ProjGenLinGroup.mk_eq_one.mpr hsr_center, one_mul]
    exact hyU
  have hg'_det : ‖(g' : Matrix (Fin n) (Fin n) 𝕜).det‖ = 3 / 2 := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul]
    have hsr_det : ‖(sr : Matrix (Fin n) (Fin n) 𝕜).det‖ = r ^ n := by
      have h2 : (sr : Matrix (Fin n) (Fin n) 𝕜).det = (r : 𝕜) ^ n := by
        simp [sr, Fintype.card_fin]
      rw [h2, norm_pow, RCLike.norm_ofReal, abs_of_pos hr_pos]
    rw [hsr_det, ← Real.rpow_natCast r n, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hdet_pos.ne']
  have h2n : (3 / 2 : ℝ) < (2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith [pow_one (2 : ℝ)]
  let V : Set (GL (Fin n) 𝕜) :=
    (π ⁻¹' U) ∩ {x | 1 < ‖(x : Matrix (Fin n) (Fin n) 𝕜).det‖ ∧
      ‖(x : Matrix (Fin n) (Fin n) 𝕜).det‖ < (2 : ℝ) ^ n}
  have hV_open : IsOpen V := by
    have hcont : Continuous fun x : GL (Fin n) 𝕜 ↦ ‖(x : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
      continuous_norm.comp (continuous_id.matrix_det.comp Units.continuous_val)
    exact (hU.preimage hπ_cont).inter ((isOpen_lt continuous_const hcont).inter
      (isOpen_lt hcont continuous_const))
  have hV_sub : V ⊆ π ⁻¹' U ∩ detShellGL 𝕜 n := fun x hx ↦ ⟨hx.1, hx.2.1.le, hx.2.2⟩
  have hV_ne : V.Nonempty :=
    ⟨g', hg'_mem_pre, by rw [hg'_det]; norm_num, by rw [hg'_det]; exact h2n⟩
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hV_sub))
  rw [glExplicitMeasure_apply hV_open.measurableSet]
  have hopen_img : IsOpen ((Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) '' V) :=
    (isOpenEmbedding_gl_val 𝕜 n).isOpenMap V hV_open
  have hne_img : ((Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) '' V).Nonempty :=
    hV_ne.image _
  set δ : ℝ≥0∞ := ENNReal.ofReal ((((2 : ℝ) ^ n) ^ (Module.finrank ℝ 𝕜 * n))⁻¹)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  have hle_wt : ∀ X ∈ (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) '' V,
      δ ≤ detWeight 𝕜 n X := by
    rintro _ ⟨x, hx, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    have hx_pos : 0 < ‖(x : Matrix (Fin n) (Fin n) 𝕜).det‖ := lt_trans zero_lt_one hx.2.1
    apply inv_anti₀ (pow_pos hx_pos _)
    exact pow_le_pow_left₀ (norm_nonneg _) hx.2.2.le _
  calc (0 : ℝ≥0∞) < δ * matAddHaar 𝕜 n (Units.val '' V) :=
        ENNReal.mul_pos hδ_pos.ne' (hopen_img.measure_ne_zero _ hne_img)
    _ = ∫⁻ _ in Units.val '' V, δ ∂(matAddHaar 𝕜 n) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ X in Units.val '' V, detWeight 𝕜 n X ∂(matAddHaar 𝕜 n) :=
        setLIntegral_mono' hopen_img.measurableSet hle_wt

private lemma pglExplicitHaar_isFiniteMeasureOnCompacts {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    [MeasurableSpace PGL(n, 𝕜)] [BorelSpace PGL(n, 𝕜)] :
    IsFiniteMeasureOnCompacts (pglExplicitHaar 𝕜 n) := by
  let π : GL (Fin n) 𝕜 →* PGL(n, 𝕜) := Matrix.ProjGenLinGroup.mk
  have hπ_open : IsOpenQuotientMap π :=
    QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL (Fin n) 𝕜))
  have hLC_mat : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  have hLC_gl : LocallyCompactSpace (GL (Fin n) 𝕜) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  refine ⟨fun K hK ↦ ?_⟩
  have hcov : ∀ x ∈ K, ∃ C : Set (GL (Fin n) 𝕜), IsCompact C ∧ x ∈ π '' interior C := by
    intro x _
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds g
    exact ⟨C, hC_comp, ⟨g, mem_interior_iff_mem_nhds.mpr hC_nhds, rfl⟩⟩
  choose C hC_comp hC_mem using hcov
  have hK_cov : K ⊆ ⋃ x : K, π '' interior (C x.1 x.2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hC_mem x hx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ π '' interior (C x.1 x.2))
    (fun x ↦ hπ_open.isOpenMap _ isOpen_interior) hK_cov
  let C₀ : Set (GL (Fin n) 𝕜) := ⋃ x ∈ t, C x.1 x.2
  have hC₀_comp : IsCompact C₀ := t.isCompact_biUnion fun x _ ↦ hC_comp x.1 x.2
  have hK_sub : K ⊆ π '' C₀ := ht.trans (Set.iUnion₂_subset fun x hx ↦
    Set.image_mono (interior_subset.trans
      (Set.subset_biUnion_of_mem (u := fun y : K ↦ C y.1 y.2) hx)))
  by_cases hC₀_empty : C₀ = ∅
  · have hK_empty : K = ∅ := Set.subset_empty_iff.mp (by simpa [hC₀_empty] using hK_sub)
    simp [hK_empty]
  obtain ⟨g_min, hg_min_mem, hg_min_le⟩ :=
    hC₀_comp.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hC₀_empty)
      (continuous_norm.comp (continuous_id.matrix_det.comp Units.continuous_val)).continuousOn
  set δ : ℝ := ‖(g_min : Matrix (Fin n) (Fin n) 𝕜).det‖
  have hδ_pos : 0 < δ :=
    norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g_min.isUnit))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set R : ℝ := ((2 : ℝ) ^ n / δ) ^ ((n : ℝ)⁻¹)
  let B : Set (Matrix (Fin n) (Fin n) 𝕜) :=
    (fun p : 𝕜 × Matrix (Fin n) (Fin n) 𝕜 ↦ p.1 • p.2) ''
      (Metric.closedBall (0 : 𝕜) R ×ˢ (Units.val '' C₀))
  have hB_comp : IsCompact B :=
    ((isCompact_closedBall (0 : 𝕜) R).prod (hC₀_comp.image Units.continuous_val)).image
      continuous_smul
  have hsub : Units.val '' (π ⁻¹' K ∩ detShellGL 𝕜 n) ⊆ B := by
    rintro _ ⟨g, ⟨hgK, hgD⟩, rfl⟩
    obtain ⟨g₀, hg₀, hπeq⟩ := hK_sub hgK
    obtain ⟨c, hzg⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hπeq
    have hg_eq : (g : Matrix (Fin n) (Fin n) 𝕜) = (c : 𝕜) • (g₀ : Matrix (Fin n) (Fin n) 𝕜) := by
      have h1 := congrArg Units.val hzg.symm
      rw [Units.val_mul] at h1
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simpa [Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, mul_comm] using h2
    have hdet_eq : ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ =
        ‖(c : 𝕜)‖ ^ n * ‖(g₀ : Matrix (Fin n) (Fin n) 𝕜).det‖ := by
      rw [hg_eq, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow]
    have hδ_le : δ ≤ ‖(g₀ : Matrix (Fin n) (Fin n) 𝕜).det‖ := hg_min_le hg₀
    have hc_pow : ‖(c : 𝕜)‖ ^ n ≤ (2 : ℝ) ^ n / δ := by
      rw [le_div_iff₀ hδ_pos]
      calc ‖(c : 𝕜)‖ ^ n * δ ≤ ‖(c : 𝕜)‖ ^ n * ‖(g₀ : Matrix (Fin n) (Fin n) 𝕜).det‖ :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ := hdet_eq.symm
        _ ≤ (2 : ℝ) ^ n := hgD.2.le
    have hc_le : ‖(c : 𝕜)‖ ≤ R := by
      have h1 := Real.rpow_le_rpow (by positivity) hc_pow (inv_nonneg.mpr hn_pos.le)
      rwa [← Real.rpow_natCast ‖(c : 𝕜)‖ n, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h1
    refine ⟨((c : 𝕜), (g₀ : Matrix (Fin n) (Fin n) 𝕜)), ⟨?_, ⟨g₀, hg₀, rfl⟩⟩, hg_eq.symm⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hc_le
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hπ_meas : Measurable π := hπ_open.continuous.measurable
  rw [pglExplicitHaar, Measure.map_apply hπ_meas hK_meas,
    Measure.restrict_apply (hK_meas.preimage hπ_meas),
    glExplicitMeasure_apply ((hK_meas.preimage hπ_meas).inter (measurableSet_detShellGL 𝕜 n))]
  have hwt_le_one : ∀ X ∈ Units.val '' (π ⁻¹' K ∩ detShellGL 𝕜 n), detWeight 𝕜 n X ≤ 1 := by
    rintro _ ⟨g, ⟨_, hgD⟩, rfl⟩
    rw [detWeight, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ hgD.1))
  calc ∫⁻ X in Units.val '' (π ⁻¹' K ∩ detShellGL 𝕜 n), detWeight 𝕜 n X ∂(matAddHaar 𝕜 n)
      ≤ ∫⁻ _ in Units.val '' (π ⁻¹' K ∩ detShellGL 𝕜 n), (1 : ℝ≥0∞) ∂(matAddHaar 𝕜 n) :=
        setLIntegral_mono' ((isOpenEmbedding_gl_val 𝕜 n).measurableEmbedding.measurableSet_image.mpr
          ((hK_meas.preimage hπ_meas).inter (measurableSet_detShellGL 𝕜 n)))
          hwt_le_one
    _ = matAddHaar 𝕜 n (Units.val '' (π ⁻¹' K ∩ detShellGL 𝕜 n)) := by simp
    _ ≤ matAddHaar 𝕜 n B := measure_mono hsub
    _ < ⊤ := hB_comp.measure_lt_top

/-- `pglExplicitHaar ℝ n` is a Borel left Haar measure on $\mathrm{PGL}_n(\mathbb{R})$ for
$n \ge 1$. -/
theorem pglExplicitHaar_isHaarMeasure_real {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)] :
    (pglExplicitHaar ℝ n).IsHaarMeasure :=
  { toIsMulLeftInvariant :=
      pglExplicitHaar_isMulLeftInvariant hn abs_det_restrictScalars_leftMulMatLin_real
    toIsFiniteMeasureOnCompacts := pglExplicitHaar_isFiniteMeasureOnCompacts hn
    toIsOpenPosMeasure := pglExplicitHaar_isOpenPosMeasure hn }

/-- `pglExplicitHaar ℂ n` is a Borel left Haar measure on $\mathrm{PGL}_n(\mathbb{C})$ for
$n \ge 1$. -/
theorem pglExplicitHaar_isHaarMeasure_complex {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)]
    [MeasurableSpace PGL(n, ℂ)] [BorelSpace PGL(n, ℂ)] :
    (pglExplicitHaar ℂ n).IsHaarMeasure :=
  { toIsMulLeftInvariant :=
      pglExplicitHaar_isMulLeftInvariant hn abs_det_restrictScalars_leftMulMatLin_complex
    toIsFiniteMeasureOnCompacts := pglExplicitHaar_isFiniteMeasureOnCompacts hn
    toIsOpenPosMeasure := pglExplicitHaar_isOpenPosMeasure hn }

/-- Upper bound for `pglExplicitHaar 𝕜 n E` by the product matrix additive Haar measure of any
measurable set covering the `detShellGL 𝕜 n` lift of `E`. -/
theorem pglExplicitHaar_le_matAddHaar {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ}
    [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    [MeasurableSpace PGL(n, 𝕜)] [BorelSpace PGL(n, 𝕜)]
    {E : Set PGL(n, 𝕜)} (hE : MeasurableSet E)
    {T : Set (Matrix (Fin n) (Fin n) 𝕜)}
    (hsub : Units.val '' ((Matrix.ProjGenLinGroup.mk (n := Fin n) (R := 𝕜)) ⁻¹' E ∩
      detShellGL 𝕜 n) ⊆ T) :
    pglExplicitHaar 𝕜 n E ≤ matAddHaar 𝕜 n T := by
  let π : GL (Fin n) 𝕜 →* PGL(n, 𝕜) := Matrix.ProjGenLinGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  rw [pglExplicitHaar, Measure.map_apply hπ_meas hE, Measure.restrict_apply (hπ_meas hE),
    glExplicitMeasure_apply ((hπ_meas hE).inter (measurableSet_detShellGL 𝕜 n))]
  have hmeas_img : MeasurableSet (Units.val '' (π ⁻¹' E ∩ detShellGL 𝕜 n)) :=
    (isOpenEmbedding_gl_val 𝕜 n).measurableEmbedding.measurableSet_image.mpr
      ((hπ_meas hE).inter (measurableSet_detShellGL 𝕜 n))
  have hwt : ∀ X ∈ Units.val '' (π ⁻¹' E ∩ detShellGL 𝕜 n), detWeight 𝕜 n X ≤ 1 := by
    rintro _ ⟨g, ⟨_, hgD⟩, rfl⟩
    rw [detWeight, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ hgD.1))
  calc ∫⁻ X in Units.val '' (π ⁻¹' E ∩ detShellGL 𝕜 n), detWeight 𝕜 n X ∂(matAddHaar 𝕜 n)
      ≤ ∫⁻ _ in Units.val '' (π ⁻¹' E ∩ detShellGL 𝕜 n), (1 : ℝ≥0∞) ∂(matAddHaar 𝕜 n) :=
        setLIntegral_mono' hmeas_img hwt
    _ = matAddHaar 𝕜 n (Units.val '' (π ⁻¹' E ∩ detShellGL 𝕜 n)) := by simp
    _ ≤ matAddHaar 𝕜 n T := measure_mono hsub

end ExplicitHaarMeasure

end

end Dynamics
