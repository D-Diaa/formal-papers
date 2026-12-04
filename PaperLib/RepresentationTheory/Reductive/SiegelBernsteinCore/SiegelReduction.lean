module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Real Iwasawa Decomposition, Siegel Reduction, and Mahler's Criterion

This module develops reduction theory for `GL_n(ℝ)` and `SL_n(ℝ)` unconditionally under standard
Lean axioms:

1. **Real Iwasawa (`K · A · N`) decomposition** of `GL (Fin n) ℝ` and `SL (Fin n) ℝ`, built on
   `TauCeti.iwasawaHomeomorph` and `TauCeti.posDiagonalSubgroup`, with continuous and measurable
   projection maps `iwasawaK`, `iwasawaA`, `iwasawaADiag`, and `iwasawaN`, Gram–Schmidt evaluation
   formulas, uniqueness, equivariance, and the `SL (Fin n) ℝ` specialization.
2. **Siegel sets and Hermite–Siegel reduction**: closedness and measurability of Siegel sets
   `S_{t, u}`, primitive integer vector extension to `SL (Fin n) ℤ` (`n ≥ 2`), and the covering
   theorem `S_{t, u} · SL_n(ℤ) = SL_n(ℝ)` (and for `GL_n(ℝ)`) whenever `2 / √3 ≤ t` and
   `1 / 2 ≤ u`.
3. **Mahler's compactness criterion**: characterization of relative compactness in
   `SL_n(ℝ) / SL_n(ℤ)` (equivalently, containment in `K · SL_n(ℤ)` for a compact subset
   `K ⊆ SL_n(ℝ)`) by uniform lower bounds on the Euclidean norms of nonzero lattice vectors.
-/

public section

noncomputable section

open scoped Matrix NNReal ENNReal Pointwise
open Set Filter Topology

/-! ## Section 1: Real Iwasawa Decomposition of `GL_n(ℝ)` and `SL_n(ℝ)` -/

namespace PaperLib.Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup

private theorem map_algebraMap_real_eq {n : ℕ} (a : GL (Fin n) ℝ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) a = a := by
  ext i j; rfl

private theorem posDiagonalSubgroup_le_upperTriangularGroup (n : ℕ) :
    TauCeti.posDiagonalSubgroup (Fin n) ℝ ≤ TauCeti.upperTriangularGroup (Fin n) ℝ := fun g hg ↦ by
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro i j hij
  rw [TauCeti.coe_eq_diagonal_of_mem_posDiagonalSubgroup hg,
    Matrix.diagonal_apply_ne _ (ne_of_gt (show j < i from hij))]

private def posDiagOfPos {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : GL (Fin n) ℝ :=
  TauCeti.diagGL (fun i ↦ Units.mk0 (d i) (hd i).ne')

private theorem coe_posDiagOfPos {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (posDiagOfPos d hd : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := by
  simp [posDiagOfPos, TauCeti.diagGL_coe]

private theorem posDiagOfPos_mem_posDiagonalSubgroup {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    posDiagOfPos d hd ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ :=
  TauCeti.diagGL_mem_posDiagonalSubgroup_iff.mpr hd

private def colVec {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ g i j)

private theorem linearIndependent_colVec {n : ℕ} (g : GL (Fin n) ℝ) :
    LinearIndependent ℝ (colVec (g : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmv : (g : Matrix (Fin n) (Fin n) ℝ).mulVec c = 0 := by
    ext i; simpa [colVec, Matrix.mulVec, dotProduct, mul_comm] using
      congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) hc
  have h0 : c = 0 := by
    simpa [Matrix.mulVec_mulVec] using
      congr_arg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).mulVec hmv
  exact fun i ↦ congr_fun h0 i

private theorem transpose_mul_self_eq_one_of_mem_orthogonalGroup {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Kᵀ * K = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp hK
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private theorem mem_orthogonalGroup_of_transpose_mul_self_eq_one {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ * K = 1) : K ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hK

private theorem gramSchmidtNormed_mat_mem_orthogonalGroup {n : ℕ} (g : GL (Fin n) ℝ) :
    (Matrix.of fun i j ↦
      (InnerProductSpace.gramSchmidtNormed ℝ (colVec (g : Matrix (Fin n) (Fin n) ℝ)) j).ofLp i) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  have hortho := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ)
    (linearIndependent_colVec g)
  apply mem_orthogonalGroup_of_transpose_mul_self_eq_one
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner := (orthonormal_iff_ite.mp hortho) i j
  rw [PiLp.inner_apply] at hinner
  convert hinner using 1
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private def gsOrth {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ (colVec (g : Matrix (Fin n) (Fin n) ℝ)) j).ofLp i
  have hKtK : Kᵀ * K = 1 :=
    transpose_mul_self_eq_one_of_mem_orthogonalGroup (gramSchmidtNormed_mat_mem_orthogonalGroup g)
  ⟨K, Kᵀ, mul_eq_one_comm.mpr hKtK, hKtK⟩

/-- The orthogonal `K`-component in the real Iwasawa decomposition `g = K · A · N` of
`g : GL (Fin n) ℝ`, extracted from `TauCeti.iwasawaHomeomorph`. -/
def iwasawaK {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  (((TauCeti.iwasawaHomeomorph ℝ n).symm g).1 : GL (Fin n) ℝ)

/-- The positive diagonal matrix `A` in `g = K · A · N`, extracted from
`TauCeti.iwasawaHomeomorph`. -/
def iwasawaADiag {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  (((TauCeti.iwasawaHomeomorph ℝ n).symm g).2.1 : GL (Fin n) ℝ)

/-- The positive diagonal entries `iwasawaA g : Fin n → ℝ` in `g = K · A · N`. -/
def iwasawaA {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) : ℝ :=
  (iwasawaADiag g : Matrix (Fin n) (Fin n) ℝ) i i

/-- The upper-unitriangular `N`-component in `g = K · A · N`, extracted from
`TauCeti.iwasawaHomeomorph`. -/
def iwasawaN {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  (((TauCeti.iwasawaHomeomorph ℝ n).symm g).2.2 : GL (Fin n) ℝ)

theorem iwasawaK_mem_orthogonalGroup {n : ℕ} (g : GL (Fin n) ℝ) :
    (iwasawaK g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp
    ((TauCeti.iwasawaHomeomorph ℝ n).symm g).1.2

theorem coe_iwasawaK_inv {n : ℕ} (g : GL (Fin n) ℝ) :
    (((iwasawaK g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (iwasawaK g : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup
    ((TauCeti.iwasawaHomeomorph ℝ n).symm g).1.2

theorem iwasawaADiag_mem_posDiagonalSubgroup {n : ℕ} (g : GL (Fin n) ℝ) :
    iwasawaADiag g ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ :=
  ((TauCeti.iwasawaHomeomorph ℝ n).symm g).2.1.2

@[simp]
theorem coe_iwasawaADiag {n : ℕ} (g : GL (Fin n) ℝ) :
    (iwasawaADiag g : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (iwasawaA g) :=
  TauCeti.coe_eq_diagonal_of_mem_posDiagonalSubgroup (iwasawaADiag_mem_posDiagonalSubgroup g)

@[simp]
theorem iwasawaA_pos {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) : 0 < iwasawaA g i :=
  TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup (iwasawaADiag_mem_posDiagonalSubgroup g) i

theorem iwasawaN_mem_upperUnitriangularGroup {n : ℕ} (g : GL (Fin n) ℝ) :
    iwasawaN g ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
  ((TauCeti.iwasawaHomeomorph ℝ n).symm g).2.2.2

theorem iwasawaN_def {n : ℕ} (g : GL (Fin n) ℝ) :
    iwasawaN g = (iwasawaADiag g)⁻¹ * (iwasawaK g)⁻¹ * g := by
  have h := TauCeti.coe_iwasawaHomeomorph_symm_unitriangular (𝕜 := ℝ) g
  rw [map_algebraMap_real_eq, ← mul_assoc] at h
  exact h

@[simp]
theorem iwasawaK_mul_iwasawaADiag_mul_iwasawaN {n : ℕ} (g : GL (Fin n) ℝ) :
    iwasawaK g * iwasawaADiag g * iwasawaN g = g := by
  have h := (TauCeti.iwasawaHomeomorph ℝ n).apply_symm_apply g
  rw [TauCeti.iwasawaHomeomorph_apply, map_algebraMap_real_eq] at h
  exact h

@[simp]
theorem iwasawaK_mul_iwasawaA_mul_iwasawaN {n : ℕ} (g : GL (Fin n) ℝ) :
    (iwasawaK g : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (iwasawaA g) *
      (iwasawaN g : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ) := by
  have h := congr_arg Units.val (iwasawaK_mul_iwasawaADiag_mul_iwasawaN g)
  rwa [Units.val_mul, Units.val_mul, coe_iwasawaADiag] at h

private theorem gsOrth_inv_mul_apply {n : ℕ} (g : GL (Fin n) ℝ) (i j : Fin n) :
    (((gsOrth g)⁻¹ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVec (g : Matrix (Fin n) (Fin n) ℝ)) i)
        (colVec (g : Matrix (Fin n) (Fin n) ℝ) j) := by
  rw [Units.val_mul, Matrix.mul_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private theorem iwasawaK_eq_gsOrth {n : ℕ} (g : GL (Fin n) ℝ) : iwasawaK g = gsOrth g := by
  have hgs_mem : gsOrth g ∈ unitarySubgroup (GL (Fin n) ℝ) :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr
      (gramSchmidtNormed_mat_mem_orthogonalGroup g)
  refine (TauCeti.iwasawaHomeomorph_symm_unitary_eq_iff g (gsOrth g) hgs_mem).mpr ⟨?_, ?_⟩
  · intro i j hij
    rw [gsOrth_inv_mul_apply]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
    have htri := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular (𝕜 := ℝ) hcard
      (f := colVec (g : Matrix (Fin n) (Fin n) ℝ)) hij
    have hne : InnerProductSpace.gramSchmidtNormed ℝ
        (colVec (g : Matrix (Fin n) (Fin n) ℝ)) i ≠ 0 := fun h0 ↦ by
      have h1 := (InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ)
        (linearIndependent_colVec g)).1 i
      simp [h0] at h1
    dsimp only [id_eq] at htri
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard hne] at htri
    exact htri
  · intro i
    rw [gsOrth_inv_mul_apply, InnerProductSpace.inner_gramSchmidtNormed_eq_norm (𝕜 := ℝ)]
    exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i (linearIndependent_colVec g))

@[simp]
theorem iwasawaK_apply {n : ℕ} (g : GL (Fin n) ℝ) (i j : Fin n) :
    (iwasawaK g : Matrix (Fin n) (Fin n) ℝ) i j =
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ WithLp.toLp 2 (fun r ↦ (g : Matrix (Fin n) (Fin n) ℝ) r k)) j).ofLp i := by
  rw [iwasawaK_eq_gsOrth]; rfl

theorem iwasawaA_def {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    iwasawaA g i = ‖InnerProductSpace.gramSchmidt ℝ
      (fun k ↦ WithLp.toLp 2 (fun r ↦ (g : Matrix (Fin n) (Fin n) ℝ) r k)) i‖ := by
  change (iwasawaADiag g : Matrix (Fin n) (Fin n) ℝ) i i = _
  rw [show (iwasawaADiag g : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun j ↦ RCLike.re (Units.val ((iwasawaK g)⁻¹ * g) j j)) from
    TauCeti.coe_iwasawaHomeomorph_symm_diagonal (𝕜 := ℝ) g,
    Matrix.diagonal_apply_eq, RCLike.re_to_real, iwasawaK_eq_gsOrth, gsOrth_inv_mul_apply,
    InnerProductSpace.inner_gramSchmidtNormed_eq_norm (𝕜 := ℝ)]
  rfl

private theorem continuous_matrix_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
  (_root_.continuous_apply j : Continuous fun f : Fin n → ℝ ↦ f j).comp
    (_root_.continuous_apply i : Continuous fun M : Fin n → Fin n → ℝ ↦ M i)

theorem continuous_iwasawaK {n : ℕ} : Continuous (iwasawaK (n := n)) :=
  continuous_subtype_val.comp (continuous_fst.comp (TauCeti.iwasawaHomeomorph ℝ n).symm.continuous)

theorem continuous_iwasawaADiag {n : ℕ} : Continuous (iwasawaADiag (n := n)) :=
  continuous_subtype_val.comp
    (continuous_fst.comp (continuous_snd.comp (TauCeti.iwasawaHomeomorph ℝ n).symm.continuous))

theorem continuous_iwasawaA {n : ℕ} (i : Fin n) :
    Continuous (fun g : GL (Fin n) ℝ ↦ iwasawaA g i) :=
  (continuous_matrix_entry i i).comp (Units.continuous_val.comp continuous_iwasawaADiag)

theorem continuous_iwasawaN {n : ℕ} : Continuous (iwasawaN (n := n)) :=
  continuous_subtype_val.comp
    (continuous_snd.comp (continuous_snd.comp (TauCeti.iwasawaHomeomorph ℝ n).symm.continuous))

theorem measurable_iwasawaK {n : ℕ} [MeasurableSpace (GL (Fin n) ℝ)]
    [BorelSpace (GL (Fin n) ℝ)] : Measurable (iwasawaK (n := n)) :=
  continuous_iwasawaK.measurable

theorem measurable_iwasawaA {n : ℕ} [MeasurableSpace (GL (Fin n) ℝ)]
    [BorelSpace (GL (Fin n) ℝ)] (i : Fin n) :
    Measurable (fun g : GL (Fin n) ℝ ↦ iwasawaA g i) :=
  (continuous_iwasawaA i).measurable

theorem measurable_iwasawaN {n : ℕ} [MeasurableSpace (GL (Fin n) ℝ)]
    [BorelSpace (GL (Fin n) ℝ)] : Measurable (iwasawaN (n := n)) :=
  continuous_iwasawaN.measurable

theorem iwasawa_eq_of_decomp {n : ℕ} {g k a u : GL (Fin n) ℝ}
    (hk : (k : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (ha : a ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (hmul : k * a * u = g) :
    iwasawaK g = k ∧ iwasawaADiag g = a ∧ iwasawaN g = u := by
  let x : unitarySubgroup (GL (Fin n) ℝ) × TauCeti.posDiagonalSubgroup (Fin n) ℝ ×
      TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
    (⟨k, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr hk⟩, ⟨a, ha⟩, ⟨u, hu⟩)
  have hx : (TauCeti.iwasawaHomeomorph ℝ n).symm g = x :=
    (TauCeti.iwasawaHomeomorph ℝ n).symm_apply_eq.mpr (by
      rw [TauCeti.iwasawaHomeomorph_apply, map_algebraMap_real_eq]; exact hmul.symm)
  exact ⟨congr_arg (fun p ↦ (p.1 : GL (Fin n) ℝ)) hx,
    congr_arg (fun p ↦ (p.2.1 : GL (Fin n) ℝ)) hx,
    congr_arg (fun p ↦ (p.2.2 : GL (Fin n) ℝ)) hx⟩

theorem iwasawa_orthogonal_mul {n : ℕ} {k₀ : GL (Fin n) ℝ}
    (hk₀ : (k₀ : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    iwasawaK (k₀ * g) = k₀ * iwasawaK g ∧
    iwasawaA (k₀ * g) = iwasawaA g ∧ iwasawaN (k₀ * g) = iwasawaN g := by
  have hO : ((k₀ * iwasawaK g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
    simpa [Units.val_mul] using
      (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem hk₀ (iwasawaK_mem_orthogonalGroup g)
  obtain ⟨hK, hAD, hN⟩ := iwasawa_eq_of_decomp hO (iwasawaADiag_mem_posDiagonalSubgroup g)
    (iwasawaN_mem_upperUnitriangularGroup g)
    (by rw [mul_assoc, mul_assoc, ← mul_assoc (iwasawaK g), iwasawaK_mul_iwasawaADiag_mul_iwasawaN])
  refine ⟨hK, funext fun i ↦ ?_, hN⟩
  simpa [coe_iwasawaADiag] using congr_fun (congr_fun
    (congr_arg (fun x : GL (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ)) hAD) i) i

theorem iwasawa_mul_upperUnitriangular {n : ℕ} (g : GL (Fin n) ℝ) {u₀ : GL (Fin n) ℝ}
    (hu₀ : u₀ ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    iwasawaK (g * u₀) = iwasawaK g ∧
    iwasawaA (g * u₀) = iwasawaA g ∧ iwasawaN (g * u₀) = iwasawaN g * u₀ := by
  obtain ⟨hK, hAD, hN⟩ := iwasawa_eq_of_decomp (iwasawaK_mem_orthogonalGroup g)
    (iwasawaADiag_mem_posDiagonalSubgroup g) ((TauCeti.upperUnitriangularGroup (Fin n) ℝ).mul_mem
      (iwasawaN_mem_upperUnitriangularGroup g) hu₀)
    (by rw [← mul_assoc, iwasawaK_mul_iwasawaADiag_mul_iwasawaN])
  refine ⟨hK, funext fun i ↦ ?_, hN⟩
  simpa [coe_iwasawaADiag] using congr_fun (congr_fun
    (congr_arg (fun x : GL (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ)) hAD) i) i

theorem iwasawa_posScalar_mul {n : ℕ} {r : ℝ} (hr : 0 < r) (g : GL (Fin n) ℝ) :
    iwasawaK (scalar (Fin n) (Units.mk0 r hr.ne') * g) = iwasawaK g ∧
    iwasawaA (scalar (Fin n) (Units.mk0 r hr.ne') * g) = (fun i ↦ r * iwasawaA g i) ∧
    iwasawaN (scalar (Fin n) (Units.mk0 r hr.ne') * g) = iwasawaN g := by
  let s := scalar (Fin n) (Units.mk0 r hr.ne')
  have hs_mem : s ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ :=
    TauCeti.mem_posDiagonalSubgroup_iff.mpr ⟨fun _ ↦ r, fun _ ↦ hr, by
      ext i j; by_cases h : i = j <;> simp [s, Matrix.scalar_apply, h]⟩
  have hs_comm : s * iwasawaK g = iwasawaK g * s :=
    (Subgroup.mem_center_iff.mp (TauCeti.scalar_mem_center (ι := Fin n) _) (iwasawaK g)).symm
  have hmul : iwasawaK g * (s * iwasawaADiag g) * iwasawaN g = s * g := by
    calc iwasawaK g * (s * iwasawaADiag g) * iwasawaN g
        = (s * iwasawaK g) * iwasawaADiag g * iwasawaN g := by rw [hs_comm]; group
      _ = s * g := by rw [mul_assoc, mul_assoc, ← mul_assoc (iwasawaK g),
            iwasawaK_mul_iwasawaADiag_mul_iwasawaN]
  obtain ⟨hK, hAD, hN⟩ := iwasawa_eq_of_decomp (iwasawaK_mem_orthogonalGroup g)
    ((TauCeti.posDiagonalSubgroup (Fin n) ℝ).mul_mem hs_mem
      (iwasawaADiag_mem_posDiagonalSubgroup g))
    (iwasawaN_mem_upperUnitriangularGroup g) hmul
  refine ⟨hK, funext fun i ↦ ?_, hN⟩
  simpa [coe_iwasawaADiag, Units.val_mul, s, Matrix.scalar_apply] using congr_fun (congr_fun
    (congr_arg (fun x : GL (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ)) hAD) i) i

end PaperLib.Matrix.GeneralLinearGroup

namespace PaperLib.Matrix.SpecialLinearGroup

open PaperLib _root_.Matrix.SpecialLinearGroup

/-- Real Iwasawa (`SO(n) · A_1 · N`) decomposition of `SL (Fin n) ℝ`. -/
theorem existsUnique_real_iwasawa {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∃! p : Matrix.SpecialLinearGroup (Fin n) ℝ × Matrix.SpecialLinearGroup (Fin n) ℝ ×
        Matrix.SpecialLinearGroup (Fin n) ℝ,
      (p.1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      p.2.1.toGL ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ ∧
      (∏ i : Fin n, (p.2.1 : Matrix (Fin n) (Fin n) ℝ) i i = 1) ∧
      p.2.2.toGL ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ ∧ p.1 * p.2.1 * p.2.2 = g := by
  let gGL := g.toGL; let kGL := Matrix.GeneralLinearGroup.iwasawaK gGL
  let aGL := Matrix.GeneralLinearGroup.iwasawaADiag gGL
  let uGL := Matrix.GeneralLinearGroup.iwasawaN gGL
  have huU := Matrix.GeneralLinearGroup.iwasawaN_mem_upperUnitriangularGroup gGL
  have hdetU : (uGL : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
    (TauCeti.UpperUnitriangularGroup.mem_iff.mp huU).det_eq_one
  have hdetA : (aGL : Matrix (Fin n) (Fin n) ℝ).det =
      ∏ i : Fin n, Matrix.GeneralLinearGroup.iwasawaA gGL i := by
    rw [Matrix.GeneralLinearGroup.coe_iwasawaADiag, Matrix.det_diagonal]
  have hdetA_pos : 0 < (aGL : Matrix (Fin n) (Fin n) ℝ).det :=
    hdetA ▸ Finset.prod_pos fun i _ ↦ Matrix.GeneralLinearGroup.iwasawaA_pos gGL i
  have hdetK_sq : ((kGL : Matrix (Fin n) (Fin n) ℝ).det) ^ 2 = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp
      (Matrix.GeneralLinearGroup.iwasawaK_mem_orthogonalGroup gGL)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using congr_arg Matrix.det h
  have hdet_prod : (kGL : Matrix (Fin n) (Fin n) ℝ).det *
      (aGL : Matrix (Fin n) (Fin n) ℝ).det * (uGL : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have h := congr_arg (fun x : GL (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ))
      (Matrix.GeneralLinearGroup.iwasawaK_mul_iwasawaADiag_mul_iwasawaN gGL)
    rw [Units.val_mul, Units.val_mul] at h
    have hd := congr_arg Matrix.det h; rw [Matrix.det_mul, Matrix.det_mul] at hd
    exact hd.trans g.prop
  have hdetK : (kGL : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [hdetU, mul_one] at hdet_prod
    rcases sq_eq_one_iff.mp hdetK_sq with h | h
    · exact h
    · rw [h] at hdet_prod; linarith
  have hdetA1 : (aGL : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [hdetK, hdetU, one_mul, mul_one] at hdet_prod; exact hdet_prod
  refine ⟨(⟨kGL, hdetK⟩, ⟨aGL, hdetA1⟩, ⟨uGL, hdetU⟩), ?_, ?_⟩
  · refine ⟨⟨Matrix.GeneralLinearGroup.iwasawaK_mem_orthogonalGroup gGL, hdetK⟩, ?_, ?_, ?_, ?_⟩
    · convert Matrix.GeneralLinearGroup.iwasawaADiag_mem_posDiagonalSubgroup gGL using 1
      ext i j; rfl
    · change ∏ i : Fin n, (aGL : Matrix (Fin n) (Fin n) ℝ) i i = 1
      rw [Matrix.GeneralLinearGroup.coe_iwasawaADiag]
      simpa [Matrix.diagonal_apply] using hdetA.symm.trans hdetA1
    · convert huU using 1; ext i j; rfl
    · apply Subtype.ext
      have h := congr_arg (fun x : GL (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ))
        (Matrix.GeneralLinearGroup.iwasawaK_mul_iwasawaADiag_mul_iwasawaN gGL)
      rwa [Units.val_mul, Units.val_mul] at h
  · rintro ⟨k, a, u⟩ ⟨hkSO, haP, _, huU', hmul⟩
    obtain ⟨hK, hA, hU⟩ := Matrix.GeneralLinearGroup.iwasawa_eq_of_decomp hkSO.1 haP huU'
      (by simpa [map_mul, gGL] using congr_arg Matrix.SpecialLinearGroup.toGL hmul)
    exact Prod.ext (Subtype.ext (congr_arg Units.val hK).symm)
      (Prod.ext (Subtype.ext (congr_arg Units.val hA).symm)
        (Subtype.ext (congr_arg Units.val hU).symm))

end PaperLib.Matrix.SpecialLinearGroup

/-! ## Section 2: Siegel Sets and Hermite–Siegel Reduction -/

namespace PaperLib.Matrix.GeneralLinearGroup

open PaperLib _root_.Matrix.GeneralLinearGroup

/-- The Siegel set `S_{t, u}` in `GL (Fin n) ℝ`. -/
def siegelSet (n : ℕ) (t u : ℝ) : Set (GL (Fin n) ℝ) :=
  {g | (∀ i : Fin (n - 1),
          iwasawaA g ⟨i.1, by omega⟩ ≤ t * iwasawaA g ⟨i.1 + 1, by omega⟩) ∧
       (∀ i j : Fin n, i < j → |(iwasawaN g : Matrix (Fin n) (Fin n) ℝ) i j| ≤ u)}

theorem mem_siegelSet_iff {n : ℕ} {t u : ℝ} {g : GL (Fin n) ℝ} :
    g ∈ siegelSet n t u ↔
      (∀ i : Fin (n - 1),
        iwasawaA g ⟨i.1, by omega⟩ ≤ t * iwasawaA g ⟨i.1 + 1, by omega⟩) ∧
      (∀ i j : Fin n, i < j → |(iwasawaN g : Matrix (Fin n) (Fin n) ℝ) i j| ≤ u) := Iff.rfl

theorem isClosed_siegelSet (n : ℕ) (t u : ℝ) : IsClosed (siegelSet n t u) := by
  have hEq : siegelSet n t u =
      (⋂ i : Fin (n - 1), {g : GL (Fin n) ℝ |
        iwasawaA g ⟨i.1, by omega⟩ ≤ t * iwasawaA g ⟨i.1 + 1, by omega⟩}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {g : GL (Fin n) ℝ |
        |(iwasawaN g : Matrix (Fin n) (Fin n) ℝ) i j| ≤ u}) := by
    ext g; simp [siegelSet]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (continuous_iwasawaA _)
    (continuous_const.mul (continuous_iwasawaA _)))
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
  have hval : Continuous (fun g : GL (Fin n) ℝ ↦ (iwasawaN g : Matrix (Fin n) (Fin n) ℝ)) :=
    Units.continuous_val.comp continuous_iwasawaN
  exact isClosed_le (((continuous_matrix_entry i j).comp hval).abs) continuous_const

theorem measurableSet_siegelSet (n : ℕ) (t u : ℝ) [MeasurableSpace (GL (Fin n) ℝ)]
    [BorelSpace (GL (Fin n) ℝ)] : MeasurableSet (siegelSet n t u) :=
  (isClosed_siegelSet n t u).measurableSet

theorem orthogonal_mul_mem_siegelSet {n : ℕ} {t u : ℝ} {k g : GL (Fin n) ℝ}
    (hk : (k : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hg : g ∈ siegelSet n t u) : k * g ∈ siegelSet n t u := by
  obtain ⟨_, hA, hN⟩ := iwasawa_orthogonal_mul hk g
  rw [mem_siegelSet_iff, hA, hN]; exact hg

end PaperLib.Matrix.GeneralLinearGroup

namespace PaperLib.Matrix.SpecialLinearGroup

open PaperLib _root_.Matrix.SpecialLinearGroup

/-- The Siegel set `S_{t, u}` in `SL (Fin n) ℝ`. -/
def siegelSet (n : ℕ) (t u : ℝ) : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
  Matrix.SpecialLinearGroup.toGL ⁻¹' Matrix.GeneralLinearGroup.siegelSet n t u

@[simp]
theorem mem_siegelSet_iff {n : ℕ} {t u : ℝ} {g : Matrix.SpecialLinearGroup (Fin n) ℝ} :
    g ∈ siegelSet n t u ↔ g.toGL ∈ Matrix.GeneralLinearGroup.siegelSet n t u := Iff.rfl

theorem isClosed_siegelSet (n : ℕ) (t u : ℝ) : IsClosed (siegelSet n t u) :=
  (Matrix.GeneralLinearGroup.isClosed_siegelSet n t u).preimage continuous_toGL

theorem measurableSet_siegelSet (n : ℕ) (t u : ℝ)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)] : MeasurableSet (siegelSet n t u) :=
  (isClosed_siegelSet n t u).measurableSet

private def headBlock1 {n : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

private theorem headBlock1_det {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (headBlock1 A).det = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : (headBlock1 A).submatrix Fin.succ Fin.succ = A := by ext i j; rfl
  rw [Fin.succAbove_zero, h0]
  simp [headBlock1]

private def slBlockDiagHead1 {n : ℕ} (γ : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    Matrix.SpecialLinearGroup (Fin (n + 1)) ℤ :=
  ⟨headBlock1 (γ : Matrix (Fin n) (Fin n) ℤ), by rw [headBlock1_det, γ.prop]⟩

private def slBlockDiagTail1 {n : ℕ} (γ : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    Matrix.SpecialLinearGroup (Fin (n + 1)) ℤ :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (γ : Matrix (Fin n) (Fin n) ℤ) 0 0 1), by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, γ.prop, Matrix.det_one, mul_one]⟩

private def slBlockDiagTail2 (m : ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Matrix.SpecialLinearGroup (Fin (m + 2)) ℤ :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0 (M : Matrix (Fin 2) (Fin 2) ℤ)), by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, M.prop, one_mul]⟩

private theorem slBlockDiagTail1_firstCol {n : ℕ} (hn : 0 < n)
    (γ : Matrix.SpecialLinearGroup (Fin n) ℤ) (i : Fin (n + 1)) :
    (slBlockDiagTail1 γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i ⟨0, by omega⟩ =
      if h : i.1 < n then (γ : Matrix (Fin n) (Fin n) ℤ) ⟨i.1, h⟩ ⟨0, hn⟩ else 0 := by
  have h0 : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (n + 1)) = Sum.inl ⟨0, hn⟩ :=
    finSumFinEquiv.injective (by ext; simp)
  simp only [slBlockDiagTail1, Matrix.reindex_apply, Matrix.submatrix_apply, h0]
  split_ifs with hi
  · have hi' : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := finSumFinEquiv.injective (by ext; simp)
    simp [hi']
  · have hi' : finSumFinEquiv.symm i = Sum.inr ⟨0, by omega⟩ :=
      finSumFinEquiv.injective (by ext; simp; omega)
    simp [hi']

private theorem slBlockDiagTail2_mulVec {m : ℕ} (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (w : Fin (m + 2) → ℤ) (i : Fin (m + 2)) :
    (slBlockDiagTail2 m M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ).mulVec w i =
      if i.1 < m then w i
      else if i.1 = m then
        (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * w ⟨m, by omega⟩ +
        (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * w ⟨m + 1, by omega⟩
      else
        (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * w ⟨m, by omega⟩ +
        (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * w ⟨m + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (m + 2),
      (slBlockDiagTail2 m M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) i j * w j =
      ∑ x : Fin m ⊕ Fin 2,
        (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0
          (M : Matrix (Fin 2) (Fin 2) ℤ)) (finSumFinEquiv.symm i) x * w (finSumFinEquiv x) :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j ↦ by simp [slBlockDiagTail2]
  rw [hsum, Fintype.sum_sum_type]
  split_ifs with hi him
  · have hi' : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := finSumFinEquiv.injective (by ext; simp)
    rw [hi']
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact congr_arg w (Fin.ext (by simp))
  · have hi' : finSumFinEquiv.symm i = Sum.inr 0 := finSumFinEquiv.injective (by ext; simp [him])
    rw [hi']; simp [Fin.sum_univ_two, Fin.natAdd]
  · have hi' : finSumFinEquiv.symm i = Sum.inr 1 :=
      finSumFinEquiv.injective (by ext; simp; omega)
    rw [hi']; simp [Fin.sum_univ_two, Fin.natAdd]

private theorem exists_sl2_firstCol_of_gcd_one (a b : ℤ) (h : Int.gcd a b = 1) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a ∧ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = b := by
  refine ⟨⟨!![a, -Int.gcdB a b; b, Int.gcdA a b], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two_of]; have hbez := Int.gcd_eq_gcd_ab a b
  rw [h, Nat.cast_one] at hbez; linarith [mul_comm b (Int.gcdB a b)]

private theorem exists_sl_firstCol_of_gcd_one_add_two :
    ∀ (k : ℕ) (v : Fin (k + 2) → ℤ),
      Finset.univ.gcd (fun i : Fin (k + 2) ↦ (v i).natAbs) = 1 →
      ∃ γ : Matrix.SpecialLinearGroup (Fin (k + 2)) ℤ,
        ∀ i : Fin (k + 2), (γ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ) i 0 = v i
  | 0, v, hv => by
    have hgcd : Int.gcd (v 0) (v 1) = 1 := by
      have : Finset.univ.gcd (fun i : Fin 2 ↦ (v i).natAbs) =
        Nat.gcd (v 0).natAbs (v 1).natAbs := by
        rw [Fin.univ_succ, Finset.gcd_cons]; simp; rfl
      simpa [Int.gcd, this] using hv
    obtain ⟨γ, h0, h1⟩ := exists_sl2_firstCol_of_gcd_one (v 0) (v 1) hgcd
    exact ⟨γ, fun i ↦ by fin_cases i <;> assumption⟩
  | k + 1, v, hv => by
    set a := v ⟨k + 1, by omega⟩; set b := v ⟨k + 2, by omega⟩; set d := Int.gcd a b
    let w : Fin (k + 2) → ℤ := fun i ↦ if h : i.1 < k + 1 then v ⟨i.1, by omega⟩ else (d : ℤ)
    have hw_gcd : Finset.univ.gcd (fun i : Fin (k + 2) ↦ (w i).natAbs) = 1 := by
      apply Nat.eq_one_of_dvd_one; rw [← hv]; refine Finset.dvd_gcd fun i _ ↦ ?_
      have hi_lt : i.1 < k + 3 := i.2
      by_cases hi : i.1 < k + 1
      · rw [← (show (w ⟨i.1, by omega⟩).natAbs = (v i).natAbs by simp only [w, hi, ↓reduceDIte])]
        exact Finset.gcd_dvd (Finset.mem_univ _)
      · have hdvd : Finset.univ.gcd (fun j : Fin (k + 2) ↦ (w j).natAbs) ∣ d := by
          rw [← (show (w ⟨k + 1, by omega⟩).natAbs = d by simp [w])]
          exact Finset.gcd_dvd (Finset.mem_univ _)
        by_cases hia : i.1 = k + 1
        · rw [show v i = a from congr_arg v (Fin.ext hia)]; exact hdvd.trans (Nat.gcd_dvd_left _ _)
        · rw [show v i = b from congr_arg v (Fin.ext (by dsimp; omega))]
          exact hdvd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨γ', hγ'⟩ := exists_sl_firstCol_of_gcd_one_add_two k w hw_gcd
    by_cases hd0 : d = 0
    · have ha0 : a = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hd0).1
      have hb0 : b = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hd0).2
      refine ⟨slBlockDiagTail1 γ', fun i ↦ ?_⟩; have hi_lt : i.1 < k + 3 := i.2
      change (slBlockDiagTail1 γ' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) i ⟨0, by omega⟩ = v i
      rw [slBlockDiagTail1_firstCol (by omega)]; split_ifs with hi
      · rw [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl, hγ']
        by_cases hi' : i.1 < k + 1
        · simp only [w, hi', ↓reduceDIte]
        · simp [w, hd0, show i = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp; omega), a, ha0]
      · rw [show i = ⟨k + 2, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hb0.symm
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      set a' := a / (d : ℤ); set b' := b / (d : ℤ)
      have ha' : (d : ℤ) * a' = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
      have hb' : (d : ℤ) * b' = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
      have hgcd' : Int.gcd a' b' = 1 := by
        have hmul : Int.gcd ((d : ℤ) * a') ((d : ℤ) * b') = d * Int.gcd a' b' := by
          simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
        rw [ha', hb'] at hmul; exact Nat.eq_of_mul_eq_mul_left hdpos (by simpa [d] using hmul.symm)
      obtain ⟨M, hM0, hM1⟩ := exists_sl2_firstCol_of_gcd_one a' b' hgcd'
      let A := slBlockDiagTail1 γ'; let B := slBlockDiagTail2 (k + 1) M
      refine ⟨B * A, fun i ↦ ?_⟩; have hi_lt : i.1 < k + 3 := i.2
      have hmv : ((B * A : Matrix.SpecialLinearGroup (Fin (k + 3)) ℤ) :
          Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) i 0 =
          (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ).mulVec
            (fun j ↦ (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) j 0) i := by
        change ((B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) *
          (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)) i 0 = _
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hcolA : (fun j : Fin (k + 3) ↦ (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) j 0) =
          fun j ↦ if h : j.1 < k + 2 then w ⟨j.1, h⟩ else 0 := by
        ext j; change (slBlockDiagTail1 γ' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) j ⟨0, by omega⟩ =
          _
        rw [slBlockDiagTail1_firstCol (by omega)]; split_ifs with hj
        · exact hγ' ⟨j.1, hj⟩
        · rfl
      rw [hmv, hcolA, slBlockDiagTail2_mulVec]
      by_cases hi : i.1 < k + 1
      · have h1 : i.1 < k + 2 := by omega
        simp only [hi, ↓reduceIte, h1, ↓reduceDIte, w]
      · simp only [hi, ↓reduceIte]
        have h1 : (if h : k + 1 < k + 2 then w ⟨k + 1, h⟩ else 0) = (d : ℤ) := by simp [w]
        have h2 : (if h : k + 2 < k + 2 then w ⟨k + 2, h⟩ else 0) = 0 := by simp
        by_cases him : i.1 = k + 1
        · simp only [him, ↓reduceIte, hM0, h1, h2, mul_zero, add_zero]
          rw [mul_comm, ha']; exact congr_arg v (Fin.ext him.symm)
        · simp only [him, ↓reduceIte, hM1, h1, h2, mul_zero, add_zero]
          rw [mul_comm, hb']; exact congr_arg v (Fin.ext (by dsimp; omega))

/-- Every primitive integer vector `v : Fin n → ℤ` (for `n ≥ 2`) occurs as the first column of an
integer unimodular matrix `γ ∈ SL (Fin n) ℤ`. -/
theorem exists_mulVec_stdBasis_eq_of_gcd_eq_one {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ)
    (hv : Finset.univ.gcd (fun i : Fin n ↦ (v i).natAbs) = 1) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin n) ℤ,
      ∀ i : Fin n, (γ : Matrix (Fin n) (Fin n) ℤ) i ⟨0, by omega⟩ = v i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact exists_sl_firstCol_of_gcd_one_add_two k v hv

end PaperLib.Matrix.SpecialLinearGroup

namespace PaperLib.Matrix.GeneralLinearGroup

open PaperLib _root_.Matrix.GeneralLinearGroup

private theorem norm_orthogonal_mulVec {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (K.mulVec x)‖ = ‖WithLp.toLp 2 x‖ := by
  have hKtK : Kᵀ * K = 1 := transpose_mul_self_eq_one_of_mem_orthogonalGroup hK
  have hsq : ‖WithLp.toLp 2 (K.mulVec x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot : ∀ y : Fin n → ℝ, ∑ i, ‖y i‖ ^ 2 = y ⬝ᵥ y := fun y ↦ by
      simp [dotProduct, Real.norm_eq_abs, sq]
    simp only [hdot]
    calc K.mulVec x ⬝ᵥ K.mulVec x
        = (K.mulVec x ᵥ* K) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = Kᵀ.mulVec (K.mulVec x) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = x ⬝ᵥ Kᵀ.mulVec (K.mulVec x) := dotProduct_comm _ _
      _ = x ⬝ᵥ x := by rw [Matrix.mulVec_mulVec, hKtK, Matrix.one_mulVec]
  nlinarith [norm_nonneg (WithLp.toLp 2 (K.mulVec x)), norm_nonneg (WithLp.toLp 2 x)]

private theorem exists_min_int_vec_norm {m : ℕ} (hm : 0 < m) (g : GL (Fin m) ℝ) :
    ∃ v₀ : Fin m → ℤ, v₀ ≠ 0 ∧ ∀ v : Fin m → ℤ, v ≠ 0 →
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v₀ i : ℝ)))‖ ≤
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖ := by
  let e₀ : Fin m → ℤ := Pi.single ⟨0, hm⟩ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h ⟨0, hm⟩
  let R := ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (e₀ i : ℝ)))‖
  let C : ℝ := ∑ i : Fin m, ∑ j : Fin m, |((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j|
  let M : ℤ := ⌈C * R⌉
  let S : Set (Fin m → ℤ) := {v | v ≠ 0 ∧
    ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖ ≤ R}
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-M) M) := by
    intro v ⟨_, hvR⟩ i _
    let gv : Fin m → ℝ := (g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun k ↦ (v k : ℝ))
    have hmul : (fun k ↦ (v k : ℝ)) =
        ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).mulVec gv := by
      rw [Matrix.mulVec_mulVec]; simp
    have hvi : |(v i : ℝ)| ≤ C * R := by
      rw [congr_fun hmul i, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin m, ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j * gv j|
          ≤ ∑ j : Fin m, |((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j| * R :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((show |gv j| ≤ ‖WithLp.toLp 2 gv‖ by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 gv) j).trans hvR)
                (abs_nonneg _))
        _ = (∑ j : Fin m, |((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j|) * R :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ C * R := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum
              (f := fun r : Fin m ↦ ∑ j : Fin m,
                |((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r j|)
              (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)) (norm_nonneg _)
    have habs := abs_le.mp (hvi.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hS_fin : S.Finite := (Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset hS_sub
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_fin.toFinset.exists_min_image
    (fun v : Fin m → ℤ ↦
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖)
    ⟨e₀, hS_fin.mem_toFinset.mpr ⟨he₀, le_rfl⟩⟩
  obtain ⟨hv₀_ne, hv₀_leR⟩ := hS_fin.mem_toFinset.mp hv₀S
  exact ⟨v₀, hv₀_ne, fun v hv ↦ if hle :
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖ ≤ R then
      hv₀min v (hS_fin.mem_toFinset.mpr ⟨hv, hle⟩)
    else hv₀_leR.trans (le_of_not_ge hle)⟩

private theorem gcd_eq_one_of_min_int_vec_norm {m : ℕ} (g : GL (Fin m) ℝ) {v₀ : Fin m → ℤ}
    (hv₀ : v₀ ≠ 0) (hmin : ∀ v : Fin m → ℤ, v ≠ 0 →
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v₀ i : ℝ)))‖ ≤
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖) :
    Finset.univ.gcd (fun i : Fin m ↦ (v₀ i).natAbs) = 1 := by
  set d := Finset.univ.gcd (fun i : Fin m ↦ (v₀ i).natAbs)
  have hd_ne : d ≠ 0 := fun h0 ↦ hv₀ (funext fun i ↦
    Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd (Finset.mem_univ i))))
  by_contra hd1; have hd_gt : 1 < d := by omega
  let w : Fin m → ℤ := fun i ↦ v₀ i / (d : ℤ)
  have hw_mul : ∀ i : Fin m, (d : ℤ) * w i = v₀ i := fun i ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have hw_ne : w ≠ 0 := fun h0 ↦ hv₀ (funext fun i ↦ by simpa [h0] using (hw_mul i).symm)
  have hvec : (fun i ↦ (v₀ i : ℝ)) = (d : ℝ) • (fun i ↦ (w i : ℝ)) :=
    funext fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast (hw_mul i).symm
  have hnorm_eq :
      ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v₀ i : ℝ)))‖ =
      (d : ℝ) * ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (w i : ℝ)))‖ := by
    rw [hvec, Matrix.mulVec_smul]
    exact (norm_smul (d : ℝ) (WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec
      (fun i ↦ (w i : ℝ))))).trans (by rw [Real.norm_of_nonneg (Nat.cast_nonneg d)])
  have hw_pos : 0 < ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (w i : ℝ)))‖ :=
    norm_pos_iff.mpr fun h0 ↦ hw_ne (funext fun i ↦ by
      have hmv : (g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun j ↦ (w j : ℝ)) = 0 :=
        funext fun j ↦ congr_arg (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp j) h0
      have hwR : (fun j ↦ (w j : ℝ)) = 0 := by
        simpa [Matrix.mulVec_mulVec] using
          congr_arg ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).mulVec hmv
      exact Int.cast_eq_zero.mp (congr_fun hwR i))
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt
  nlinarith [hmin w hw_ne]

private def slTopRowUnitriangular {n : ℕ} (c : Fin (n + 1) → ℤ) :
    Matrix.SpecialLinearGroup (Fin (n + 1)) ℤ :=
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then c j else 0
  have hU : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [M]⟩
    have hi0 : i ≠ 0 := fun h0 ↦ Fin.not_lt_zero j (h0 ▸ hij)
    simp [M, ne_of_gt (show j < i from hij), hi0]
  ⟨M, hU.det_eq_one⟩

private theorem headBlock1_orthogonal {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.SpecialLinearGroup.headBlock1 K ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  have hKtK : Kᵀ * K = 1 := transpose_mul_self_eq_one_of_mem_orthogonalGroup hK
  apply mem_orthogonalGroup_of_transpose_mul_self_eq_one
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.SpecialLinearGroup.headBlock1]
  · simp [Matrix.SpecialLinearGroup.headBlock1, (Fin.succ_ne_zero j').symm]
  · simp [Matrix.SpecialLinearGroup.headBlock1]
  · have h := congr_fun (congr_fun hKtK i') j'; rw [Matrix.mul_apply] at h
    simpa [Matrix.SpecialLinearGroup.headBlock1, Matrix.one_apply] using h

private theorem coe_mapGL_apply {n : ℕ} (γ : Matrix.SpecialLinearGroup (Fin n) ℤ) (i j : Fin n) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      ((γ : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) := by rfl

/-- Hermite–Siegel reduction theorem for `GL (Fin n) ℝ` using `SL (Fin n) ℤ`. -/
theorem exists_mul_sl_int_mem_siegelSet :
    ∀ (n : ℕ) {t u : ℝ}, 2 / Real.sqrt 3 ≤ t → 1 / 2 ≤ u → ∀ g : GL (Fin n) ℝ,
      ∃ γ : Matrix.SpecialLinearGroup (Fin n) ℤ,
        g * Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ siegelSet n t u
  | 0, _, _, _, _, _ => ⟨1, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  | 1, _, _, _, _, _ => ⟨1, ⟨fun i ↦ Fin.elim0 i, fun i j hij ↦ by omega⟩⟩
  | k + 2, t, u, ht, hu, g => by
    let m := k + 2
    obtain ⟨v₀, hv₀_ne, hv₀_min⟩ := exists_min_int_vec_norm (by omega : 0 < m) g
    obtain ⟨γ₁, hγ₁⟩ := Matrix.SpecialLinearGroup.exists_mulVec_stdBasis_eq_of_gcd_eq_one
      (by omega : 2 ≤ m) v₀ (gcd_eq_one_of_min_int_vec_norm g hv₀_ne hv₀_min)
    let g₁ : GL (Fin m) ℝ := g * Matrix.SpecialLinearGroup.mapGL ℝ γ₁
    let k₀ : GL (Fin m) ℝ := iwasawaK g₁
    let r₁ : GL (Fin m) ℝ := k₀⁻¹ * g₁
    have hr₁_eq : r₁ = iwasawaADiag g₁ * iwasawaN g₁ := by
      calc r₁ = k₀⁻¹ * (k₀ * iwasawaADiag g₁ * iwasawaN g₁) := by
            rw [iwasawaK_mul_iwasawaADiag_mul_iwasawaN]
        _ = iwasawaADiag g₁ * iwasawaN g₁ := by group
    have hr₁_U : r₁ ∈ TauCeti.upperTriangularGroup (Fin m) ℝ :=
      hr₁_eq ▸ (TauCeti.upperTriangularGroup (Fin m) ℝ).mul_mem
        (posDiagonalSubgroup_le_upperTriangularGroup m (iwasawaADiag_mem_posDiagonalSubgroup g₁))
        (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
          (iwasawaN_mem_upperUnitriangularGroup g₁))
    have hr₁_diag : ∀ i : Fin m, (r₁ : Matrix (Fin m) (Fin m) ℝ) i i = iwasawaA g₁ i := fun i ↦ by
      rw [hr₁_eq, Units.val_mul, coe_iwasawaADiag, Matrix.diagonal_mul,
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp
          (iwasawaN_mem_upperUnitriangularGroup g₁)).apply_diag i, mul_one]
    let a₀ : ℝ := iwasawaA g₁ 0; have ha₀_pos : 0 < a₀ := iwasawaA_pos g₁ 0
    have hcol0_r₁ : ∀ i : Fin m, (r₁ : Matrix (Fin m) (Fin m) ℝ) i 0 = if i = 0 then a₀ else 0 := by
      intro i; split_ifs with hi
      · subst hi; exact hr₁_diag 0
      · exact (TauCeti.UpperTriangularGroup.mem_iff.mp hr₁_U) (Fin.pos_iff_ne_zero.mpr hi)
    let hM : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ (r₁ : Matrix (Fin m) (Fin m) ℝ) i.succ j.succ
    have hhM_tri : hM.IsUpperTriangular := fun _ _ hij ↦
      (TauCeti.UpperTriangularGroup.mem_iff.mp hr₁_U) (Fin.succ_lt_succ_iff.mpr hij)
    have hhM_det : hM.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hhM_tri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      change (r₁ : Matrix (Fin m) (Fin m) ℝ) i.succ i.succ ≠ 0
      rw [hr₁_diag]; exact (iwasawaA_pos g₁ i.succ).ne'
    let h : GL (Fin (k + 1)) ℝ := Matrix.nonsingInvUnit hM (isUnit_iff_ne_zero.mpr hhM_det)
    obtain ⟨γ₂, hγ₂⟩ := exists_mul_sl_int_mem_siegelSet (k + 1) ht hu h
    let γ₂' : Matrix.SpecialLinearGroup (Fin m) ℤ := Matrix.SpecialLinearGroup.slBlockDiagHead1 γ₂
    let g₂ : GL (Fin m) ℝ := r₁ * Matrix.SpecialLinearGroup.mapGL ℝ γ₂'
    let h' : GL (Fin (k + 1)) ℝ := h * Matrix.SpecialLinearGroup.mapGL ℝ γ₂
    let k' := iwasawaK h'; let a' := iwasawaA h'; let u' := iwasawaN h'
    let K'mat : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.SpecialLinearGroup.headBlock1 (k' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    have hK'_orth : K'mat ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
      headBlock1_orthogonal (iwasawaK_mem_orthogonalGroup h')
    have hK'tK' : K'matᵀ * K'mat = 1 := transpose_mul_self_eq_one_of_mem_orthogonalGroup hK'_orth
    let K' : GL (Fin m) ℝ := ⟨K'mat, K'matᵀ, mul_eq_one_comm.mpr hK'tK', hK'tK'⟩
    let avec : Fin m → ℝ := Fin.cases a₀ a'
    have havec_pos : ∀ i : Fin m, 0 < avec i := Fin.cases ha₀_pos (iwasawaA_pos h')
    let A' : GL (Fin m) ℝ := posDiagOfPos avec havec_pos
    let topRow : Fin (k + 1) → ℝ := fun j ↦ a₀⁻¹ * (g₂ : Matrix (Fin m) (Fin m) ℝ) 0 j.succ
    let U'mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Fin.cases
      (Fin.cases (1 : ℝ) topRow j)
      (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ (u' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i' j') j) i
    have hU'mat_U : U'mat.IsUpperUnitriangular := by
      have hu'_U := TauCeti.UpperUnitriangularGroup.mem_iff.mp
        (iwasawaN_mem_upperUnitriangularGroup h')
      rw [Matrix.isUpperUnitriangular_def]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hlt : j < i := hij; revert hlt
        refine Fin.cases (fun hlt ↦ absurd hlt (Fin.not_lt_zero j)) (fun i' ↦ ?_) i
        refine Fin.cases (fun _ ↦ by simp [U'mat]) (fun j' hlt' ↦ ?_) j
        exact hu'_U.isUpperTriangular (Fin.succ_lt_succ_iff.mp hlt')
      · refine Fin.cases (by simp [U'mat]) (fun i' ↦ by simpa [U'mat] using hu'_U.apply_diag i') i
    let U' : GL (Fin m) ℝ := hU'mat_U.toGL
    have hKAU_eq : K' * A' * U' = g₂ := by
      ext i j; rw [Units.val_mul, Units.val_mul, coe_posDiagOfPos, hU'mat_U.coe_toGL]
      change ((K' : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal avec * U'mat) i j =
        (g₂ : Matrix (Fin m) (Fin m) ℝ) i j
      have hγ₂'_apply : ∀ r l : Fin m,
          ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂' : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r l =
            Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) l)
              (fun r' ↦ Fin.cases (0 : ℝ) (fun l' ↦
                ((γ₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) r' l' : ℝ)) l) r := fun r l ↦ by
        rw [coe_mapGL_apply]
        change ((Matrix.SpecialLinearGroup.headBlock1
          (γ₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) r l : ℤ) : ℝ) = _
        refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun l' ↦ ?_) l <;>
          simp [Matrix.SpecialLinearGroup.headBlock1]
      have hKA : (K' : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal avec =
          Matrix.of fun r l ↦ (K' : Matrix (Fin m) (Fin m) ℝ) r l * avec l := by
        ext r l; rw [Matrix.mul_diagonal]; rfl
      rw [hKA, Matrix.mul_apply]; simp only [Matrix.of_apply]; rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [K', K'mat, Matrix.SpecialLinearGroup.headBlock1, avec, U'mat, Matrix.of_apply,
          Fin.cases_zero, Fin.cases_succ, one_mul, mul_one, zero_mul, Finset.sum_const_zero,
          add_zero]
        rw [show (g₂ : Matrix (Fin m) (Fin m) ℝ) 0 0 =
            ∑ r : Fin m, (r₁ : Matrix (Fin m) (Fin m) ℝ) 0 r *
            ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂' : GL (Fin m) ℝ) :
              Matrix (Fin m) (Fin m) ℝ) r 0 by
          simp [g₂, Units.val_mul, Matrix.mul_apply], Fin.sum_univ_succ]
        simp [hγ₂'_apply, hcol0_r₁]
      · simp [K', K'mat, Matrix.SpecialLinearGroup.headBlock1, avec, U'mat, topRow, ha₀_pos.ne']
      · simp only [K', K'mat, Matrix.SpecialLinearGroup.headBlock1, avec, U'mat, Matrix.of_apply,
          Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        rw [show (g₂ : Matrix (Fin m) (Fin m) ℝ) i'.succ 0 =
            ∑ r : Fin m, (r₁ : Matrix (Fin m) (Fin m) ℝ) i'.succ r *
            ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂' : GL (Fin m) ℝ) :
              Matrix (Fin m) (Fin m) ℝ) r 0 by
          simp [g₂, Units.val_mul, Matrix.mul_apply], Fin.sum_univ_succ]
        simp [hγ₂'_apply, hcol0_r₁]
      · simp only [K', K'mat, Matrix.SpecialLinearGroup.headBlock1, avec, U'mat, Matrix.of_apply,
          Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
        have hij' := congr_fun (congr_fun (iwasawaK_mul_iwasawaA_mul_iwasawaN h') i') j'
        rw [Matrix.mul_apply] at hij'; simp_rw [Matrix.mul_diagonal] at hij'; rw [hij']
        change (h' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i' j' =
          (g₂ : Matrix (Fin m) (Fin m) ℝ) i'.succ j'.succ
        rw [show (g₂ : Matrix (Fin m) (Fin m) ℝ) i'.succ j'.succ =
            ∑ r : Fin m, (r₁ : Matrix (Fin m) (Fin m) ℝ) i'.succ r *
            ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂' : GL (Fin m) ℝ) :
              Matrix (Fin m) (Fin m) ℝ) r j'.succ by
          simp [g₂, Units.val_mul, Matrix.mul_apply], Fin.sum_univ_succ]
        simp only [h', Units.val_mul, Matrix.mul_apply, h, hM, coe_mapGL_apply, hγ₂'_apply,
          Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]; rfl
    obtain ⟨_, hA₂D, hN₂⟩ := iwasawa_eq_of_decomp hK'_orth
      (posDiagOfPos_mem_posDiagonalSubgroup avec havec_pos)
      (TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU'mat_U) hKAU_eq
    have hA₂ : iwasawaA g₂ = avec := funext fun i ↦ by
      simpa [coe_iwasawaADiag, coe_posDiagOfPos] using congr_fun (congr_fun
        (congr_arg (fun x : GL (Fin m) ℝ ↦ (x : Matrix (Fin m) (Fin m) ℝ)) hA₂D) i) i
    let c : Fin m → ℤ := fun j ↦ if j = 0 then 0 else -round ((U' : Matrix (Fin m) (Fin m) ℝ) 0 j)
    let γ₃ : Matrix.SpecialLinearGroup (Fin m) ℤ := slTopRowUnitriangular c
    let u₃ : GL (Fin m) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ₃
    have hu₃_U : u₃ ∈ TauCeti.upperUnitriangularGroup (Fin m) ℝ := by
      rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ by
        change ((γ₃ : Matrix (Fin m) (Fin m) ℤ) i i : ℝ) = 1; simp [γ₃, slTopRowUnitriangular]⟩
      have hi0 : i ≠ 0 := fun h0 ↦ Fin.not_lt_zero j (h0 ▸ hij)
      change ((γ₃ : Matrix (Fin m) (Fin m) ℤ) i j : ℝ) = 0
      simp [γ₃, slTopRowUnitriangular, ne_of_gt (show j < i from hij), hi0]
    let g₃ : GL (Fin m) ℝ := g₂ * u₃
    obtain ⟨_, hA₃, hN₃⟩ := iwasawa_mul_upperUnitriangular g₂ hu₃_U
    have hU'u₃ : ∀ i j : Fin m, ((U' * u₃ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j =
        if i = 0 ∧ j ≠ 0 then (U' : Matrix (Fin m) (Fin m) ℝ) 0 j + (c j : ℝ)
        else (U' : Matrix (Fin m) (Fin m) ℝ) i j := fun i j ↦ by
      rw [Units.val_mul, Matrix.mul_apply]; by_cases hj0 : j = 0
      · subst hj0; rw [Finset.sum_eq_single 0]
        · simp [(TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₃_U).apply_diag 0]
        · intro r _ hr0; rw [(TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₃_U).isUpperTriangular
            (Fin.pos_iff_ne_zero.mpr hr0), mul_zero]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · rw [Finset.sum_eq_add (0 : Fin m) j (Ne.symm hj0) (fun r _ ⟨hr0, hrj⟩ ↦ by
              have : (u₃ : Matrix (Fin m) (Fin m) ℝ) r j = 0 := by
                change ((γ₃ : Matrix (Fin m) (Fin m) ℤ) r j : ℝ) = 0
                simp [γ₃, slTopRowUnitriangular, hrj, hr0]
              rw [this, mul_zero])
            (fun h0 ↦ absurd (Finset.mem_univ 0) h0) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        have hu0j : (u₃ : Matrix (Fin m) (Fin m) ℝ) 0 j = (c j : ℝ) := by
          change ((γ₃ : Matrix (Fin m) (Fin m) ℤ) 0 j : ℝ) = _
          simp [γ₃, slTopRowUnitriangular, Ne.symm hj0]
        rw [hu0j, (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₃_U).apply_diag j, mul_one]
        by_cases hi0 : i = 0
        · subst hi0; simp [hj0, U', U'mat, add_comm]
        · have hUi0 : (U' : Matrix (Fin m) (Fin m) ℝ) i 0 = 0 := by
            rw [show (U' : Matrix (Fin m) (Fin m) ℝ) = U'mat from hU'mat_U.coe_toGL]
            exact hU'mat_U.isUpperTriangular (Fin.pos_iff_ne_zero.mpr hi0)
          simp [hi0, hUi0]
    have hg₃_N : ∀ i j : Fin m, i < j → |(iwasawaN g₃ : Matrix (Fin m) (Fin m) ℝ) i j| ≤ u := by
      intro i j hij; rw [hN₃, hN₂, hU'u₃]; by_cases hi0 : i = 0
      · subst hi0; have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hj0⟩ h]; dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
        have hcast : (U' : Matrix (Fin m) (Fin m) ℝ) 0 j +
            ((-round ((U' : Matrix (Fin m) (Fin m) ℝ) 0 j) : ℤ) : ℝ) =
            (U' : Matrix (Fin m) (Fin m) ℝ) 0 j -
              (round ((U' : Matrix (Fin m) (Fin m) ℝ) 0 j) : ℝ) := by push_cast; ring
        rw [hcast]; exact (abs_sub_round _).trans hu
      · simp only [hi0, false_and, ↓reduceIte]
        obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (fun h0 ↦ Fin.not_lt_zero i'.succ (h0 ▸ hij))
        have hU'ij : (U' : Matrix (Fin m) (Fin m) ℝ) i'.succ j'.succ =
            (u' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i' j' := by simp [U', U'mat]
        rw [hU'ij]; exact hγ₂.2 i' j' (Fin.succ_lt_succ_iff.mp hij)
    let γ : Matrix.SpecialLinearGroup (Fin m) ℤ := γ₁ * γ₂' * γ₃
    have hg₃_eq_k₀ : g₃ = k₀⁻¹ * (g * Matrix.SpecialLinearGroup.mapGL ℝ γ) := by
      simp [g₃, g₂, r₁, g₁, u₃, γ, map_mul, mul_assoc]
    have ha₀_le_a₁ : a₀ ≤ t * a' 0 := by
      let idx1 : Fin m := ⟨1, by omega⟩; let e₁ : Fin m → ℤ := Pi.single idx1 1
      let v₁ : Fin m → ℤ := (γ : Matrix (Fin m) (Fin m) ℤ).mulVec e₁
      let M3 : Matrix (Fin m) (Fin m) ℝ := ((U' * u₃ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
      have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
        have h1 := congr_arg ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin m) ℤ) :
          Matrix (Fin m) (Fin m) ℤ).mulVec h0
        have hinvγ : ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) *
            (γ : Matrix (Fin m) (Fin m) ℤ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [Matrix.mulVec_mulVec, hinvγ, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        simpa [e₁] using congr_fun h1 idx1
      have hnorm_v₀ : ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec
          (fun i ↦ (v₀ i : ℝ)))‖ = a₀ := by
        have hcol_g₁ : (g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v₀ i : ℝ)) =
            fun i ↦ (g₁ : Matrix (Fin m) (Fin m) ℝ) i 0 := by
          ext i; simp only [g₁, Units.val_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ ↦ congr_arg _ ?_
          change (v₀ r : ℝ) = ((γ₁ : Matrix (Fin m) (Fin m) ℤ) r 0 : ℝ)
          exact_mod_cast (hγ₁ r).symm
        rw [hcol_g₁, show a₀ = ‖WithLp.toLp 2 (fun i ↦ (g₁ : Matrix (Fin m) (Fin m) ℝ) i 0)‖ from by
          rw [show a₀ = iwasawaA g₁ 0 from rfl, iwasawaA_def, InnerProductSpace.gramSchmidt_def,
            Finset.sum_eq_zero (fun i hi ↦ (Fin.not_lt_zero i (Finset.mem_Iio.mp hi)).elim),
            sub_zero]]
      have hnorm_v₁ : ‖WithLp.toLp 2 ((g : Matrix (Fin m) (Fin m) ℝ).mulVec
          (fun i ↦ (v₁ i : ℝ)))‖ =
          ‖WithLp.toLp 2 ((A' : Matrix (Fin m) (Fin m) ℝ).mulVec
            (M3.mulVec (Pi.single idx1 (1 : ℝ))))‖ := by
        have h1 : (g : Matrix (Fin m) (Fin m) ℝ).mulVec (fun i ↦ (v₁ i : ℝ)) =
            ((g * Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin m) ℝ) :
              Matrix (Fin m) (Fin m) ℝ).mulVec (Pi.single idx1 (1 : ℝ)) := by
          ext i; rw [Units.val_mul, ← Matrix.mulVec_mulVec]; congr 1; ext j
          change (v₁ j : ℝ) = (((γ : Matrix _ _ ℤ).map (Int.castRingHom ℝ)).mulVec
            (Pi.single idx1 (1 : ℝ))) j
          simp only [v₁, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
          push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r = idx1
          · subst hr; simp [e₁]
          · simp [e₁, Pi.single_eq_of_ne hr]
        have h2 : ((g * Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin m) ℝ) :
            Matrix (Fin m) (Fin m) ℝ) =
            (k₀ : Matrix (Fin m) (Fin m) ℝ) * (g₃ : Matrix (Fin m) (Fin m) ℝ) := by
          have := congr_arg (fun x : GL (Fin m) ℝ ↦ (x : Matrix (Fin m) (Fin m) ℝ))
            (show g * Matrix.SpecialLinearGroup.mapGL ℝ γ = k₀ * g₃ by rw [hg₃_eq_k₀]; group)
          rwa [Units.val_mul] at this
        have h3 : (g₃ : Matrix (Fin m) (Fin m) ℝ) =
            (K' : Matrix (Fin m) (Fin m) ℝ) * ((A' : Matrix (Fin m) (Fin m) ℝ) * M3) := by
          have := congr_arg (fun x : GL (Fin m) ℝ ↦ (x : Matrix (Fin m) (Fin m) ℝ))
            (show g₃ = K' * (A' * (U' * u₃)) by simp [g₃, ← hKAU_eq, mul_assoc])
          rwa [Units.val_mul, Units.val_mul] at this
        rw [h1, h2, ← Matrix.mulVec_mulVec,
          norm_orthogonal_mulVec (iwasawaK_mem_orthogonalGroup g₁),
          h3, ← Matrix.mulVec_mulVec, norm_orthogonal_mulVec hK'_orth, ← Matrix.mulVec_mulVec]
      have hmin₁ := hv₀_min v₁ hv₁_ne; rw [hnorm_v₀, hnorm_v₁] at hmin₁
      have hcol1_sq : ‖WithLp.toLp 2 ((A' : Matrix (Fin m) (Fin m) ℝ).mulVec
          (M3.mulVec (Pi.single idx1 (1 : ℝ))))‖ ^ 2 = (a₀ * M3 0 idx1) ^ 2 + (a' 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ i : Fin m, ((A' : Matrix (Fin m) (Fin m) ℝ).mulVec
            (M3.mulVec (Pi.single idx1 (1 : ℝ)))) i = avec i * M3 i idx1 := fun i ↦ by
          rw [coe_posDiagOfPos, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
          · simp only [Matrix.diagonal_apply_eq]; congr 1
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single idx1]
            · rw [Pi.single_eq_same, mul_one]
            · intro r _ hr; rw [Pi.single_eq_of_ne hr, mul_zero]
            · intro h1; exact absurd (Finset.mem_univ _) h1
          · intro r _ hr; simp [Matrix.diagonal_apply_ne _ hr.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [WithLp.ofLp_toLp, hcoord, Real.norm_eq_abs,
          sq_abs]]
        have hU3 : U' * u₃ ∈ TauCeti.upperUnitriangularGroup (Fin m) ℝ :=
          (TauCeti.upperUnitriangularGroup (Fin m) ℝ).mul_mem
            (TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU'mat_U) hu₃_U
        rw [Finset.sum_eq_add (0 : Fin m) idx1
            (fun h01 ↦ absurd (congr_arg Fin.val h01) (by simp [idx1]))
            (fun r _ ⟨hr0, hr1⟩ ↦ by
              have hlt : idx1 < r := by
                change 1 < r.1
                have hr0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext (by simpa using h))
                have hr1' : r.1 ≠ 1 := fun h ↦ hr1 (Fin.ext h); omega
              have hz : M3 r idx1 = 0 :=
                (TauCeti.UpperUnitriangularGroup.mem_iff.mp hU3).isUpperTriangular hlt
              rw [hz, mul_zero, zero_pow two_ne_zero])
            (fun h0 ↦ absurd (Finset.mem_univ _) h0) (fun h1 ↦ absurd (Finset.mem_univ _) h1)]
        have hdiag : M3 idx1 idx1 = 1 :=
          (TauCeti.UpperUnitriangularGroup.mem_iff.mp hU3).apply_diag idx1
        rw [hdiag, mul_one]; rfl
      have h01_le : |M3 0 idx1| ≤ 1 / 2 := by
        change |((U' * u₃ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) 0 idx1| ≤ 1 / 2
        rw [hU'u₃]
        have h1ne0 : idx1 ≠ 0 := fun h ↦ absurd (congr_arg Fin.val h) (by simp [idx1])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, h1ne0⟩ h]; dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1ne0]
        have hcast : (U' : Matrix (Fin m) (Fin m) ℝ) 0 idx1 +
            ((-round ((U' : Matrix (Fin m) (Fin m) ℝ) 0 idx1) : ℤ) : ℝ) =
            (U' : Matrix (Fin m) (Fin m) ℝ) 0 idx1 -
              (round ((U' : Matrix (Fin m) (Fin m) ℝ) 0 idx1) : ℝ) := by push_cast; ring
        rw [hcast]; exact abs_sub_round _
      have hsq_le : a₀ ^ 2 ≤ (1 / 4) * a₀ ^ 2 + (a' 0) ^ 2 := by
        have h1 := pow_le_pow_left₀ ha₀_pos.le hmin₁ 2; rw [hcol1_sq] at h1
        have h2 : (M3 0 idx1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h01_le 2
        nlinarith [sq_nonneg a₀]
      have ha'0_pos : 0 < a' 0 := iwasawaA_pos h' 0
      have hsq' : a₀ ^ 2 ≤ ((2 / Real.sqrt 3) * a' 0) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith
      have hrat : a₀ ≤ (2 / Real.sqrt 3) * a' 0 := by
        nlinarith [mul_pos (div_pos (by norm_num : (0 : ℝ) < 2)
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))) ha'0_pos]
      exact hrat.trans (mul_le_mul_of_nonneg_right ht ha'0_pos.le)
    have hg₃_mem : g₃ ∈ siegelSet m t u := by
      refine ⟨fun i ↦ ?_, hg₃_N⟩; rw [hA₃, hA₂]
      by_cases hi0 : i.1 = 0
      · rw [show (⟨i.1, by omega⟩ : Fin m) = 0 from Fin.ext hi0,
          show (⟨i.1 + 1, by omega⟩ : Fin m) = Fin.succ 0 from Fin.ext (by simp [hi0, m])]
        exact ha₀_le_a₁
      · let j : Fin k := ⟨i.1 - 1, by omega⟩
        rw [show (⟨i.1, by omega⟩ : Fin m) = Fin.succ ⟨j.1, by omega⟩ from
            Fin.ext (by simp [j]; omega),
          show (⟨i.1 + 1, by omega⟩ : Fin m) = Fin.succ ⟨j.1 + 1, by omega⟩ from
            Fin.ext (by simp [j]; omega)]
        exact hγ₂.1 j
    refine ⟨γ, ?_⟩
    rw [show g * Matrix.SpecialLinearGroup.mapGL ℝ γ = k₀ * g₃ by rw [hg₃_eq_k₀]; group]
    exact orthogonal_mul_mem_siegelSet (iwasawaK_mem_orthogonalGroup g₁) hg₃_mem

/-- Hermite–Siegel covering theorem for `GL (Fin n) ℝ`. -/
theorem siegelSet_mul_int_eq_univ (n : ℕ) {t u : ℝ} (ht : 2 / Real.sqrt 3 ≤ t) (hu : 1 / 2 ≤ u) :
    siegelSet n t u *
      ((Matrix.GeneralLinearGroup.map (n :=
        Fin n) (Int.castRingHom ℝ)).range : Set (GL (Fin n) ℝ)) =
      Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  obtain ⟨γ, hγ⟩ := exists_mul_sl_int_mem_siegelSet n ht hu g
  refine ⟨g * Matrix.SpecialLinearGroup.mapGL ℝ γ, hγ, (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹,
    ⟨(γ⁻¹).toGL, by
      have h1 : map (Int.castRingHom ℝ) (γ⁻¹).toGL = Matrix.SpecialLinearGroup.mapGL ℝ γ⁻¹ := by
        ext i j; rfl
      rw [h1, map_inv]⟩, by group⟩

end PaperLib.Matrix.GeneralLinearGroup

namespace PaperLib.Matrix.SpecialLinearGroup

open PaperLib _root_.Matrix.SpecialLinearGroup

/-- Hermite–Siegel covering theorem for `SL (Fin n) ℝ`. -/
theorem siegelSet_mul_int_eq_univ (n : ℕ) {t u : ℝ} (ht : 2 / Real.sqrt 3 ≤ t) (hu : 1 / 2 ≤ u) :
    siegelSet n t u *
      ((Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range :
        Set (Matrix.SpecialLinearGroup (Fin n) ℝ)) = Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  obtain ⟨γ, hγ⟩ := Matrix.GeneralLinearGroup.exists_mul_sl_int_mem_siegelSet n ht hu g.toGL
  let γR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  refine ⟨g * γR, ?_, γR⁻¹, ⟨γ⁻¹, map_inv _ γ⟩, by group⟩
  rw [mem_siegelSet_iff, map_mul]
  simpa [γR, Matrix.SpecialLinearGroup.mapGL] using hγ

/-! ## Section 3: Mahler's Compactness Criterion -/

/-- For any `g ∈ SL (Fin n) ℝ`, the product of its Iwasawa diagonal entries equals `1`. -/
theorem prod_iwasawaA_eq_one {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∏ i : Fin n, Matrix.GeneralLinearGroup.iwasawaA g.toGL i = 1 := by
  obtain ⟨⟨k, a, u⟩, ⟨hkSO, haP, haProd, huU, hmul⟩, _⟩ := existsUnique_real_iwasawa g
  obtain ⟨_, hA, _⟩ := Matrix.GeneralLinearGroup.iwasawa_eq_of_decomp hkSO.1 haP huU
    (by simpa [map_mul] using congr_arg toGL hmul)
  have hdiag : ∀ i : Fin n,
      Matrix.GeneralLinearGroup.iwasawaA g.toGL i = (a : Matrix (Fin n) (Fin n) ℝ) i i := fun i ↦ by
    simpa [Matrix.GeneralLinearGroup.coe_iwasawaADiag] using congr_fun (congr_fun
      (congr_arg (fun x : GL (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ)) hA) i) i
  simpa [hdiag] using haProd

private theorem abs_entry_le_one_of_orthogonal {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i r : Fin n) : |K i r| ≤ 1 := by
  have hKtK := (Matrix.mem_unitaryGroup_iff').mp hK
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hKtK
  have hr := congr_fun (congr_fun hKtK r) r
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hr
  have hsq : (K i r) ^ 2 ≤ 1 := by
    rw [← hr]; simpa [sq] using Finset.single_le_sum (f := fun l : Fin n ↦ K l r * K l r)
      (fun l _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_abs (K i r)]

private theorem isCompact_siegelSet_bounded {n : ℕ} (c : ℝ) {B : ℝ} (hB : 0 < B) :
    IsCompact {h : Matrix.SpecialLinearGroup (Fin n) ℝ | h ∈ siegelSet n 2 (1 / 2) ∧
      ∀ i : Fin n, c ≤ Matrix.GeneralLinearGroup.iwasawaA h.toGL i ∧
        Matrix.GeneralLinearGroup.iwasawaA h.toGL i ≤ B} := by
  let K : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := {h | h ∈ siegelSet n 2 (1 / 2) ∧
    ∀ i : Fin n, c ≤ Matrix.GeneralLinearGroup.iwasawaA h.toGL i ∧
      Matrix.GeneralLinearGroup.iwasawaA h.toGL i ≤ B}
  have hK_closed : IsClosed K := by
    have hEq : K = siegelSet n 2 (1 / 2) ∩
        (⋂ i : Fin n, {h : Matrix.SpecialLinearGroup (Fin n) ℝ |
          c ≤ Matrix.GeneralLinearGroup.iwasawaA h.toGL i}) ∩
        (⋂ i : Fin n, {h : Matrix.SpecialLinearGroup (Fin n) ℝ |
          Matrix.GeneralLinearGroup.iwasawaA h.toGL i ≤ B}) := by
      ext h; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, K]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i ↦ (h2 i).1⟩, fun i ↦ (h2 i).2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun i ↦ ⟨h2 i, h3 i⟩⟩⟩
    rw [hEq]
    exact ((isClosed_siegelSet n 2 (1 / 2)).inter (isClosed_iInter fun i ↦ isClosed_le
      continuous_const ((Matrix.GeneralLinearGroup.continuous_iwasawaA i).comp
        continuous_toGL))).inter (isClosed_iInter fun i ↦ isClosed_le
          ((Matrix.GeneralLinearGroup.continuous_iwasawaA i).comp continuous_toGL) continuous_const)
  let M : ℝ := (n : ℝ) * B
  have hK_sub : Subtype.val '' K ⊆
      Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-M) M := by
    rintro _ ⟨(h : Matrix.SpecialLinearGroup (Fin n) ℝ), ⟨hS, hAB⟩, rfl⟩ i _ j _
    rw [Set.mem_Icc, ← abs_le]
    have hmul := congr_fun (congr_fun
      (Matrix.GeneralLinearGroup.iwasawaK_mul_iwasawaA_mul_iwasawaN h.toGL) i) j
    rw [Matrix.mul_apply] at hmul; simp_rw [Matrix.mul_diagonal] at hmul
    change |(h.toGL : Matrix (Fin n) (Fin n) ℝ) i j| ≤ M; rw [← hmul]
    have hN1 : ∀ r : Fin n,
        |(Matrix.GeneralLinearGroup.iwasawaN h.toGL : Matrix _ _ ℝ) r j| ≤ 1 := fun r ↦ by
      have hU := TauCeti.UpperUnitriangularGroup.mem_iff.mp
        (Matrix.GeneralLinearGroup.iwasawaN_mem_upperUnitriangularGroup h.toGL)
      rcases lt_trichotomy r j with hlt | rfl | hgt
      · exact (hS.2 r j hlt).trans (by norm_num)
      · rw [hU.apply_diag r, abs_one]
      · rw [hU.isUpperTriangular hgt, abs_zero]; exact zero_le_one
    calc |∑ r : Fin n, (Matrix.GeneralLinearGroup.iwasawaK h.toGL : Matrix _ _ ℝ) i r *
            Matrix.GeneralLinearGroup.iwasawaA h.toGL r *
            (Matrix.GeneralLinearGroup.iwasawaN h.toGL : Matrix _ _ ℝ) r j|
        ≤ ∑ r : Fin n, B := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul, abs_mul, abs_of_pos (Matrix.GeneralLinearGroup.iwasawaA_pos h.toGL r)]
          have h1 := mul_le_mul (abs_entry_le_one_of_orthogonal
            (Matrix.GeneralLinearGroup.iwasawaK_mem_orthogonalGroup h.toGL) i r) (hAB r).2
            (Matrix.GeneralLinearGroup.iwasawaA_pos h.toGL r).le zero_le_one
          rw [one_mul] at h1
          exact (mul_le_mul h1 (hN1 r) (abs_nonneg _) hB.le).trans (by rw [mul_one]))
      _ = M := by simp [M]
  have hS_closed : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      ((hS_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hK_closed) hK_sub)

/-- Forward direction of Mahler's compactness criterion: any subset of `K · SL_n(ℤ)` with `K`
compact admits a uniform positive lower bound on the norms of nonzero lattice vectors. -/
theorem mahler_of_subset_isCompact_mul_int {n : ℕ}
    {Ω K : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)} (hK : IsCompact K)
    (hΩ : Ω ⊆ K * ((Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range :
      Set (Matrix.SpecialLinearGroup (Fin n) ℝ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Ω, ∀ v : Fin n → ℤ, v ≠ 0 →
      ε ≤ ‖WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖ := by
  let f : Matrix.SpecialLinearGroup (Fin n) ℝ → ℝ := fun k ↦
    ∑ i : Fin n, ∑ j : Fin n,
      |((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j|
  have hf : Continuous f := by
    have hinv : Continuous (fun k : Matrix.SpecialLinearGroup (Fin n) ℝ ↦
        ((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_subtype_val.comp continuous_inv
    have hentry : ∀ i j : Fin n, Continuous (fun k : Matrix.SpecialLinearGroup (Fin n) ℝ ↦
        |((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j|) :=
      fun i j ↦ (hinv.matrix_elem i j).abs
    fun_prop
  obtain ⟨C₀, hC₀⟩ := (hK.image hf).bddAbove
  let C : ℝ := max C₀ 1; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun g hg v hv ↦ ?_⟩
  obtain ⟨k, hkK, _, ⟨γ, rfl⟩, hge⟩ := hΩ hg
  have hge' : g = k * map (Int.castRingHom ℝ) γ := hge.symm; subst hge'
  let w : Fin n → ℤ := (γ : Matrix (Fin n) (Fin n) ℤ).mulVec v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by
    have h1 := congr_arg ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ) :
      Matrix (Fin n) (Fin n) ℤ).mulVec h0
    have hinv : ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
        (γ : Matrix (Fin n) (Fin n) ℤ) = 1 := by rw [← coe_mul, inv_mul_cancel, coe_one]
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1)
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by_contra fun h ↦
    hw_ne (funext fun i ↦ by push Not at h; exact h i)
  let gv : Fin n → ℝ := ((k * map (Int.castRingHom ℝ) γ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ).mulVec (fun r ↦ (v r : ℝ))
  have hmul : (fun r ↦ (w r : ℝ)) =
      ((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).mulVec gv := by
    have hinv : ((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        (k : Matrix (Fin n) (Fin n) ℝ) = 1 := by rw [← coe_mul, inv_mul_cancel, coe_one]
    rw [Matrix.mulVec_mulVec, coe_mul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]; ext r
    change (∑ j, (γ : Matrix (Fin n) (Fin n) ℤ) r j * v j : ℤ) =
      ∑ j, ((γ : Matrix (Fin n) (Fin n) ℤ) r j : ℝ) * v j
    push_cast; rfl
  have hcoord : ∀ j : Fin n, |gv j| ≤ ‖WithLp.toLp 2 gv‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 gv) j
  have hbound : |(w i : ℝ)| ≤ C * ‖WithLp.toLp 2 gv‖ := by
    rw [congr_fun hmul i, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, ((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) i j * gv j|
        ≤ ∑ j : Fin n, |((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) i j| * ‖WithLp.toLp 2 gv‖ :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _))
      _ = (∑ j : Fin n, |((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) i j|) * ‖WithLp.toLp 2 gv‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ f k * ‖WithLp.toLp 2 gv‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun r : Fin n ↦ ∑ j : Fin n,
              |((k⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r j|)
            (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)) (norm_nonneg _)
      _ ≤ C * ‖WithLp.toLp 2 gv‖ := mul_le_mul_of_nonneg_right
          ((hC₀ ⟨k, hkK, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
  change C⁻¹ ≤ ‖WithLp.toLp 2 gv‖; rw [inv_le_iff_one_le_mul₀' hC_pos]
  exact (show (1 : ℝ) ≤ |(w i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans hbound

/-- Reverse direction of Mahler's compactness criterion: if nonzero integer vectors have uniformly
bounded-below images under `Ω ⊆ SL (Fin n) ℝ`, then `Ω ⊆ K · SL_n(ℤ)` for a compact `K`. -/
theorem exists_isCompact_mul_int_of_mahler :
    ∀ {n : ℕ} {Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)},
      (∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Ω, ∀ v : Fin n → ℤ, v ≠ 0 →
        ε ≤ ‖WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖) →
      ∃ K : Set (Matrix.SpecialLinearGroup (Fin n) ℝ), IsCompact K ∧
        Ω ⊆ K * ((Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range :
          Set (Matrix.SpecialLinearGroup (Fin n) ℝ))
  | 0, _, _ => ⟨{1}, isCompact_singleton, fun g _ ↦
      ⟨1, rfl, 1, ⟨1, map_one _⟩, by ext i; exact Fin.elim0 i⟩⟩
  | m + 1, Ω, ⟨ε, hε_pos, hε⟩ => by
    let c : ℝ := ε / (2 : ℝ) ^ m; have hc_pos : 0 < c := div_pos hε_pos (pow_pos two_pos m)
    let B : ℝ := (c ^ m)⁻¹
    refine ⟨_, isCompact_siegelSet_bounded c (B := B) (inv_pos.mpr (pow_pos hc_pos m)),
      fun g hg ↦ ?_⟩
    have ht : 2 / Real.sqrt 3 ≤ (2 : ℝ) :=
      div_le_self zero_le_two (Real.one_le_sqrt.mpr (by norm_num))
    obtain ⟨γ, hγ⟩ := Matrix.GeneralLinearGroup.exists_mul_sl_int_mem_siegelSet
      (m + 1) ht le_rfl g.toGL
    let γR := map (Int.castRingHom ℝ) γ; let h := g * γR
    have hhS : h ∈ siegelSet (m + 1) 2 (1 / 2) := by
      rw [mem_siegelSet_iff, map_mul]; simpa [γR, mapGL] using hγ
    have ha0 : ε ≤ Matrix.GeneralLinearGroup.iwasawaA h.toGL 0 := by
      let v : Fin (m + 1) → ℤ := fun i ↦ (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have hmul : (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).mulVec (Pi.single 0 1) = 0 := by
          ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
          · simpa [v] using congr_fun h0 i
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h0'; exact absurd (Finset.mem_univ 0) h0'
        have h1 := congr_arg ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).mulVec hmul
        have hinv : ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) * (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) =
            1 := by rw [← coe_mul, inv_mul_cancel, coe_one]
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        simpa using congr_fun h1 0
      have hcol : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).mulVec (fun i ↦ (v i : ℝ)) =
          fun i ↦ (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i 0 := by
        ext i
        change ∑ r, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i r * (v r : ℝ) =
          ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
            ((γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).map (Int.castRingHom ℝ))) i 0
        simp [Matrix.mul_apply, v]
      have ha0_eq : Matrix.GeneralLinearGroup.iwasawaA h.toGL 0 =
          ‖WithLp.toLp 2 (fun i ↦ (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i 0)‖ := by
        rw [Matrix.GeneralLinearGroup.iwasawaA_def, InnerProductSpace.gramSchmidt_def,
          Finset.sum_eq_zero (fun i hi ↦ (Fin.not_lt_zero i (Finset.mem_Iio.mp hi)).elim),
          sub_zero]; rfl
      rw [ha0_eq, ← hcol]; exact hε g hg v hv_ne
    have hstep : ∀ k (hk : k < m + 1), Matrix.GeneralLinearGroup.iwasawaA h.toGL 0 ≤
        (2 : ℝ) ^ k * Matrix.GeneralLinearGroup.iwasawaA h.toGL ⟨k, hk⟩ := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        calc Matrix.GeneralLinearGroup.iwasawaA h.toGL 0
            ≤ (2 : ℝ) ^ k * Matrix.GeneralLinearGroup.iwasawaA h.toGL ⟨k, by omega⟩ := ih (by omega)
          _ ≤ (2 : ℝ) ^ k * (2 * Matrix.GeneralLinearGroup.iwasawaA h.toGL ⟨k + 1, hk⟩) :=
              mul_le_mul_of_nonneg_left (hhS.1 ⟨k, by omega⟩) (pow_nonneg zero_le_two k)
          _ = (2 : ℝ) ^ (k + 1) * Matrix.GeneralLinearGroup.iwasawaA h.toGL ⟨k + 1, hk⟩ := by
              rw [pow_succ]; ring
    have hc_le : ∀ i : Fin (m + 1), c ≤ Matrix.GeneralLinearGroup.iwasawaA h.toGL i := fun i ↦ by
      rw [div_le_iff₀' (pow_pos two_pos m)]
      exact ha0.trans ((hstep i.1 i.2).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp i.2))
        (Matrix.GeneralLinearGroup.iwasawaA_pos h.toGL i).le))
    have hB_ge : ∀ j : Fin (m + 1), Matrix.GeneralLinearGroup.iwasawaA h.toGL j ≤ B := fun j ↦ by
      have hprod : Matrix.GeneralLinearGroup.iwasawaA h.toGL j *
          ∏ i ∈ Finset.univ.erase j, Matrix.GeneralLinearGroup.iwasawaA h.toGL i = 1 := by
        rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j), prod_iwasawaA_eq_one h]
      have hlow : c ^ m ≤ ∏ i ∈ Finset.univ.erase j,
          Matrix.GeneralLinearGroup.iwasawaA h.toGL i := by
        calc c ^ m = ∏ _i ∈ Finset.univ.erase j, c := by simp
          _ ≤ ∏ i ∈ Finset.univ.erase j, Matrix.GeneralLinearGroup.iwasawaA h.toGL i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) (fun i _ ↦ hc_le i)
      have hmul : Matrix.GeneralLinearGroup.iwasawaA h.toGL j * c ^ m ≤ 1 := by
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left hlow (Matrix.GeneralLinearGroup.iwasawaA_pos h.toGL j).le
      rw [show B = 1 / c ^ m by simp [B, one_div], le_div_iff₀ (pow_pos hc_pos m)]; exact hmul
    exact ⟨h, ⟨hhS, fun i ↦ ⟨hc_le i, hB_ge i⟩⟩, γR⁻¹, ⟨γ⁻¹, map_inv _ γ⟩, by simp [h, mul_assoc]⟩

/-- **Mahler's compactness criterion**: a subset `Ω ⊆ SL (Fin n) ℝ` is contained in `K · SL_n(ℤ)`
for a compact set `K` if and only if nonzero integer lattice vectors have uniformly bounded-below
Euclidean norms under `Ω`. -/
theorem exists_isCompact_mul_int_iff_mahler {n : ℕ}
    (Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)) :
    (∃ K : Set (Matrix.SpecialLinearGroup (Fin n) ℝ), IsCompact K ∧
        Ω ⊆ K * ((Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range :
          Set (Matrix.SpecialLinearGroup (Fin n) ℝ))) ↔
      (∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Ω, ∀ v : Fin n → ℤ, v ≠ 0 →
        ε ≤ ‖WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖) :=
  ⟨fun ⟨_, hK, hΩ⟩ ↦ mahler_of_subset_isCompact_mul_int hK hΩ, exists_isCompact_mul_int_of_mahler⟩

/-- Non-degenerate witness: `siegelSet 2 (2 / √3) (1 / 2)` contains a non-identity element of
`SL (Fin 2) ℝ`. -/
theorem exists_ne_one_mem_siegelSet_two :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      g ≠ 1 ∧ g ∈ siegelSet 2 (2 / Real.sqrt 3) (1 / 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, (1 / 3 : ℝ); 0, 1]
  let g : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨M, by simp [M, Matrix.det_fin_two_of]⟩
  have hU : g.toGL ∈ TauCeti.upperUnitriangularGroup (Fin 2) ℝ := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ by change M i j = 0; fin_cases i <;> fin_cases j <;> simp_all [M],
      fun i ↦ by change M i i = 1; fin_cases i <;> simp [M]⟩
  have hdec := Matrix.GeneralLinearGroup.iwasawa_eq_of_decomp (g := g.toGL) (k := 1) (a := 1)
    (u := g.toGL) (Matrix.orthogonalGroup (Fin 2) ℝ).one_mem
    (TauCeti.posDiagonalSubgroup (Fin 2) ℝ).one_mem hU (by simp)
  have hA : ∀ i : Fin 2, Matrix.GeneralLinearGroup.iwasawaA g.toGL i = 1 := fun i ↦ by
    simpa [Matrix.GeneralLinearGroup.coe_iwasawaADiag] using congr_fun (congr_fun
      (congr_arg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ)) hdec.2.1) i) i
  refine ⟨g, fun h1 ↦ by
    have := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 1; norm_num [g, M] at this,
    ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rw [hA, hA, mul_one]
    have hsq : (1 : ℝ) ≤ (2 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  · rw [hdec.2.2]; change |M i j| ≤ 1 / 2; fin_cases i <;> fin_cases j <;> simp_all [M]; norm_num

end PaperLib.Matrix.SpecialLinearGroup
end
end
