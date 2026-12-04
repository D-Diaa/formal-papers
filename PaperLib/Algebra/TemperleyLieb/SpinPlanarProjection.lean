module

public import PaperLib.Algebra.TemperleyLieb.SpinPlanarAlgebra
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Frobenius Conditional Expectations and Spin Planar Projections

Finite-dimensional Hilbert–Schmidt conditional expectation positivity on matrix $*$-subalgebras and
orthogonal projections onto spin planar subalgebras `Q : SpinPlanarSubalgebra N`:

1. **Frobenius conditional expectations (`matCondExpect`)**:
   - Orthogonal projection onto any unital $*$-subalgebra $S \subseteq M_I(\mathbb{C})$ under the
     Hilbert–Schmidt inner product $\langle A, B \rangle = \mathrm{Tr}(A^* B)$, spectral-projection
     positivity $\mathrm{Re}\,\langle v, E_S(X^* X) v \rangle \ge 0$, and block-matrix lifting
     `blockStarSubalgebra`.
2. **Spin orthogonal projections and planar Haar moment kernels (`spinProj`, `spinHaarKernel`)**:
   - Degreewise orthogonal projections $P_k : \mathcal{S}_N(k) \to \mathcal{S}_N(k)$ onto $Q_k$,
     formal-adjoint tangle intertwining `spinProj_comp_of_adjoint_pair`, cyclic rotation invariance,
     and row/column sum and orthogonality-idempotence identities for
     $H_k(j, i) = (P_k \delta_i)(j)$.

## Main declarations

* `PlanarAlgebra.matCondExpect`, `PlanarAlgebra.matCondExpect_mem`,
  `PlanarAlgebra.eq_matCondExpect_of_mem_of_ortho`,
  `PlanarAlgebra.trace_conjTranspose_mul_matCondExpect`,
  `PlanarAlgebra.isHermitian_matCondExpect_conjTranspose_mul_self`,
  `PlanarAlgebra.re_quad_matCondExpect_conjTranspose_mul_self_nonneg`
* `PlanarAlgebra.blockStarSubalgebra`, `PlanarAlgebra.matCondExpect_blockStarSubalgebra_apply`
* `PlanarAlgebra.spinDelta`, `PlanarAlgebra.spinDelta_apply`, `PlanarAlgebra.spinProj`,
  `PlanarAlgebra.spinProj_mem`, `PlanarAlgebra.spinProj_eq_self_iff`,
  `PlanarAlgebra.sum_star_spinProj_mul`, `PlanarAlgebra.spinProj_comp_of_adjoint_pair`
* `PlanarAlgebra.spinHaarKernel`, `PlanarAlgebra.spinHaarKernel_def`,
  `PlanarAlgebra.spinHaarKernel_of_eq_zero`, `PlanarAlgebra.star_spinHaarKernel`,
  `PlanarAlgebra.spinHaarKernel_rotate`, `PlanarAlgebra.sum_spinHaarKernel_snoc_right`,
  `PlanarAlgebra.sum_spinHaarKernel_snoc_left`, `PlanarAlgebra.spinHaarKernel_snoc_snoc_right`,
  `PlanarAlgebra.spinHaarKernel_snoc_snoc_left`
-/

public section

open Finset PaperLib.PlanarAlgebra
open scoped InnerProductSpace Matrix

namespace PlanarAlgebra

private theorem ite_true_of {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := by
  simp [h]

section MatrixConditionalExpectation

private theorem starProjection_eq_zero_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] {v : E}
    (hv : v ∈ Kᗮ) : K.starProjection v = 0 := by
  let p : E := K.starProjection v
  have hpK : p ∈ K := K.starProjection_apply_mem v
  have hvp : v - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
  have h1 : ⟪p, v⟫_ℂ = 0 := (Submodule.mem_orthogonal K v).mp hv p hpK
  have h2 : ⟪p, v - p⟫_ℂ = 0 := (Submodule.mem_orthogonal K (v - p)).mp hvp p hpK
  rw [inner_sub_right, h1, zero_sub, neg_eq_zero, inner_self_eq_zero] at h2
  exact h2

private theorem inner_starProjection_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (u v : E) :
    ⟪(K.starProjection u : E), v⟫_ℂ = ⟪u, (K.starProjection v : E)⟫_ℂ := by
  let pu : E := K.starProjection u
  let pv : E := K.starProjection v
  have hpu : pu ∈ K := K.starProjection_apply_mem u
  have hpv : pv ∈ K := K.starProjection_apply_mem v
  have h1 : ⟪pu, v - pv⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal K (v - pv)).mp (K.sub_starProjection_mem_orthogonal v) pu hpu
  have h2 : ⟪pv, u - pu⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal K (u - pu)).mp (K.sub_starProjection_mem_orthogonal u) pv hpv
  rw [inner_sub_right, sub_eq_zero] at h1 h2
  have h2' : ⟪u, pv⟫_ℂ = ⟪pu, pv⟫_ℂ := by
    rw [← inner_conj_symm u pv, h2, inner_conj_symm]
  exact h1.trans h2'.symm

private theorem trace_conjTranspose_mul_eq_sum {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    Matrix.trace (Aᴴ * B) = ∑ p : I, ∑ q : I, star (A p q) * B p q := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private noncomputable def matToEucl (I : Type*) :
    Matrix I I ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (I × I) where
  toFun M := WithLp.toLp 2 fun p : I × I ↦ M p.1 p.2
  invFun v := Matrix.of fun a b ↦ (WithLp.ofLp v) (a, b)
  left_inv M := by
    ext a b
    rfl
  right_inv v := by
    ext p
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inner_matToEucl {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    ⟪matToEucl I A, matToEucl I B⟫_ℂ = Matrix.trace (Aᴴ * B) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, trace_conjTranspose_mul_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [matToEucl, LinearEquiv.coe_mk, RCLike.inner_apply, Complex.star_def]
  exact mul_comm (B a b) ((starRingEnd ℂ) (A a b))

private noncomputable def matSubspaceEucl {I : Type*} [Fintype I] [DecidableEq I]
    (S : StarSubalgebra ℂ (Matrix I I ℂ)) : Submodule ℂ (EuclideanSpace ℂ (I × I)) :=
  S.toSubalgebra.toSubmodule.map (matToEucl I).toLinearMap

/-- Frobenius orthogonal projection (`matCondExpect S`) from `Matrix I I ℂ` onto a unital
$*$-subalgebra `S : StarSubalgebra ℂ (Matrix I I ℂ)`. -/
noncomputable def matCondExpect {I : Type*} [Fintype I] [DecidableEq I]
    (S : StarSubalgebra ℂ (Matrix I I ℂ)) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  (matToEucl I).symm.toLinearMap.comp
    ((matSubspaceEucl S).starProjection.toLinearMap.comp (matToEucl I).toLinearMap)

/-- `matCondExpect S X` belongs to `S` for every matrix `X`. -/
theorem matCondExpect_mem {I : Type*} [Fintype I] [DecidableEq I]
    (S : StarSubalgebra ℂ (Matrix I I ℂ)) (X : Matrix I I ℂ) :
    matCondExpect S X ∈ S := by
  have hmem : (matSubspaceEucl S).starProjection (matToEucl I X) ∈ matSubspaceEucl S :=
    (matSubspaceEucl S).starProjection_apply_mem (matToEucl I X)
  rcases hmem with ⟨Y, hY, hEq⟩
  have hsymm : (matToEucl I).symm ((matSubspaceEucl S).starProjection (matToEucl I X)) = Y := by
    rw [← hEq]
    exact (matToEucl I).symm_apply_apply Y
  change (matToEucl I).symm ((matSubspaceEucl S).starProjection (matToEucl I X)) ∈ S
  rwa [hsymm]

/-- Orthogonal characterization of `PlanarAlgebra.matCondExpect`: if `Y ∈ S` satisfies
`Matrix.trace (Bᴴ * (X - Y)) = 0` for every `B ∈ S`, then `matCondExpect S X = Y`. -/
theorem eq_matCondExpect_of_mem_of_ortho {I : Type*} [Fintype I] [DecidableEq I]
    {S : StarSubalgebra ℂ (Matrix I I ℂ)} {X Y : Matrix I I ℂ} (hY : Y ∈ S)
    (horth : ∀ B ∈ S, Matrix.trace (Bᴴ * (X - Y)) = 0) :
    matCondExpect S X = Y := by
  have hY_eucl : matToEucl I Y ∈ matSubspaceEucl S := ⟨Y, hY, rfl⟩
  have hsub_orth : matToEucl I X - matToEucl I Y ∈ (matSubspaceEucl S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro u ⟨B, hB, rfl⟩
    rw [LinearEquiv.coe_coe, ← map_sub, inner_matToEucl]
    exact horth B hB
  have hproj : (matSubspaceEucl S).starProjection (matToEucl I X) = matToEucl I Y := by
    have hdecomp : matToEucl I X = matToEucl I Y + (matToEucl I X - matToEucl I Y) := by
      abel
    rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr hY_eucl,
      starProjection_eq_zero_of_mem_orthogonal (matSubspaceEucl S) hsub_orth, add_zero]
  change (matToEucl I).symm ((matSubspaceEucl S).starProjection (matToEucl I X)) = Y
  rw [hproj]
  exact (matToEucl I).symm_apply_apply Y

/-- Trace characterization of `PlanarAlgebra.matCondExpect`: `Tr(Bᴴ * E_S(X)) = Tr(Bᴴ * X)` for
every `B ∈ S`. -/
theorem trace_conjTranspose_mul_matCondExpect {I : Type*} [Fintype I] [DecidableEq I]
    (S : StarSubalgebra ℂ (Matrix I I ℂ)) (X : Matrix I I ℂ) {B : Matrix I I ℂ} (hB : B ∈ S) :
    Matrix.trace (Bᴴ * matCondExpect S X) = Matrix.trace (Bᴴ * X) := by
  have hB_eucl : matToEucl I B ∈ matSubspaceEucl S := ⟨B, hB, rfl⟩
  have hto : matToEucl I (matCondExpect S X) =
      (matSubspaceEucl S).starProjection (matToEucl I X) :=
    (matToEucl I).apply_symm_apply _
  rw [← inner_matToEucl, ← inner_matToEucl, hto]
  have horth : matToEucl I X - (matSubspaceEucl S).starProjection (matToEucl I X) ∈
      (matSubspaceEucl S)ᗮ :=
    (matSubspaceEucl S).sub_starProjection_mem_orthogonal (matToEucl I X)
  have hz : ⟪matToEucl I B,
      matToEucl I X - (matSubspaceEucl S).starProjection (matToEucl I X)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth (matToEucl I B) hB_eucl
  rw [inner_sub_right, sub_eq_zero] at hz
  exact hz.symm

private theorem matCondExpect_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (S : StarSubalgebra ℂ (Matrix I I ℂ)) (X : Matrix I I ℂ) :
    matCondExpect S Xᴴ = (matCondExpect S X)ᴴ := by
  refine eq_matCondExpect_of_mem_of_ortho ?_ fun B hB ↦ ?_
  · exact star_mem (matCondExpect_mem S X)
  · have hB' : Bᴴ ∈ S := star_mem hB
    have htr := trace_conjTranspose_mul_matCondExpect S X hB'
    rw [Matrix.conjTranspose_conjTranspose] at htr
    have hcycle1 : Matrix.trace (Bᴴ * Xᴴ) = star (Matrix.trace (B * X)) := by
      rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Matrix.trace_mul_comm X B]
    have hcycle2 : Matrix.trace (Bᴴ * (matCondExpect S X)ᴴ) =
        star (Matrix.trace (B * matCondExpect S X)) := by
      rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose,
        Matrix.trace_mul_comm (matCondExpect S X) B]
    rw [mul_sub, Matrix.trace_sub, hcycle1, hcycle2, htr, sub_self]

/-- For every matrix `X`, `matCondExpect S (Xᴴ * X)` is Hermitian. -/
theorem isHermitian_matCondExpect_conjTranspose_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    (S : StarSubalgebra ℂ (Matrix I I ℂ)) (X : Matrix I I ℂ) :
    (matCondExpect S (Xᴴ * X)).IsHermitian := by
  rw [Matrix.IsHermitian, ← matCondExpect_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private theorem trace_conjTranspose_mul_self_re_nonneg {I : Type*} [Fintype I]
    (M : Matrix I I ℂ) :
    0 ≤ (Matrix.trace (Mᴴ * M)).re := by
  rw [← inner_matToEucl]
  exact RCLike.re_to_complex ▸ inner_self_nonneg (𝕜 := ℂ) (x := matToEucl I M)

private theorem conjStarAlgAut_diagonal_prod {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitary (Matrix I I ℂ)) (d : I → ℝ) :
    ∀ (l : List ℝ) (lam0 : ℝ),
      (l.map fun μ : ℝ ↦
        ((Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ •
          ((Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U)
            (Matrix.diagonal (RCLike.ofReal ∘ d)) -
            Complex.ofReal μ • (1 : Matrix I I ℂ)))).prod =
      (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U)
        (Matrix.diagonal fun i ↦
          (l.map fun μ : ℝ ↦
            (Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ *
              (Complex.ofReal (d i) - Complex.ofReal μ)).prod)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, Matrix.diagonal_one, map_one]
  | μ :: l, lam0 => by
    simp only [List.map_cons, List.prod_cons]
    rw [conjStarAlgAut_diagonal_prod U d l lam0]
    let aut := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
    have hfactor :
        (Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ •
            (aut (Matrix.diagonal (RCLike.ofReal ∘ d)) - Complex.ofReal μ • 1) =
          aut (Matrix.diagonal fun i ↦
            (Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ *
              (Complex.ofReal (d i) - Complex.ofReal μ)) := by
      have h1 : Complex.ofReal μ • (1 : Matrix I I ℂ) =
          aut (Matrix.diagonal fun _ ↦ Complex.ofReal μ) := by
        rw [← map_one aut, ← map_smul aut]
        congr 1
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.diagonal_apply_eq]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [h1, ← map_sub, ← map_smul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hfactor, ← map_mul, Matrix.diagonal_mul_diagonal]

/-- **Spectral positivity of Frobenius conditional expectations**: for any unital $*$-subalgebra
`S : StarSubalgebra ℂ (Matrix I I ℂ)`, any matrix `X : Matrix I I ℂ`, and any vector `v : I → ℂ`,
the quadratic form `∑ a, ∑ b, star (v a) * matCondExpect S (Xᴴ * X) a b * v b` has nonnegative
real part. -/
theorem re_quad_matCondExpect_conjTranspose_mul_self_nonneg {I : Type*} [Fintype I]
    [DecidableEq I] (S : StarSubalgebra ℂ (Matrix I I ℂ)) (X : Matrix I I ℂ) (v : I → ℂ) :
    0 ≤ (∑ a : I, ∑ b : I, star (v a) * matCondExpect S (Xᴴ * X) a b * v b).re := by
  let Y := matCondExpect S (Xᴴ * X)
  have hY : Y.IsHermitian := isHermitian_matCondExpect_conjTranspose_mul_self S X
  have hYS : Y ∈ S := matCondExpect_mem S (Xᴴ * X)
  let U := hY.eigenvectorUnitary
  let d := hY.eigenvalues
  have hspec : Y = (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U)
      (Matrix.diagonal (RCLike.ofReal ∘ d)) := hY.spectral_theorem
  have heig_nonneg : ∀ r : I, 0 ≤ d r := by
    intro r
    let lam0 : ℝ := d r
    let others : Finset ℝ := (Finset.univ.image d).erase lam0
    let l : List ℝ := others.toList
    let P : Matrix I I ℂ :=
      (l.map fun μ : ℝ ↦
        ((Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ •
          (Y - Complex.ofReal μ • (1 : Matrix I I ℂ)))).prod
    have hP_mem : P ∈ S := by
      refine Subalgebra.list_prod_mem S.toSubalgebra ?_
      intro M hM
      rcases List.mem_map.mp hM with ⟨μ, _, rfl⟩
      exact S.toSubalgebra.smul_mem
        (S.toSubalgebra.sub_mem hYS (S.toSubalgebra.smul_mem S.toSubalgebra.one_mem _)) _
    let ind : I → ℂ := fun i ↦ if d i = lam0 then 1 else 0
    have hl_eval : ∀ i : I,
        (l.map fun μ : ℝ ↦
          (Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ *
            (Complex.ofReal (d i) - Complex.ofReal μ)).prod = ind i := by
      intro i
      by_cases hi : d i = lam0
      · rw [hi]
        have hones :
            (l.map fun μ : ℝ ↦
              (Complex.ofReal lam0 - Complex.ofReal μ)⁻¹ *
                (Complex.ofReal lam0 - Complex.ofReal μ)) =
              List.replicate l.length (1 : ℂ) := by
          refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
          have hidx : idx < l.length := by simpa using h2
          simp only [List.getElem_map, List.getElem_replicate]
          have hmem_l : l[idx] ∈ others := Finset.mem_toList.mp (List.getElem_mem hidx)
          have hne_r : lam0 ≠ l[idx] := (Finset.mem_erase.mp hmem_l).1.symm
          have hsub_ne : Complex.ofReal lam0 - Complex.ofReal l[idx] ≠ 0 := by
            rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
            exact hne_r
          exact inv_mul_cancel₀ hsub_ne
        dsimp only [ind]
        rw [ite_true_of hi, hones, List.prod_replicate, one_pow]
      · dsimp only [ind]
        rw [ite_false_of hi]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨d i, ?_, ?_⟩)
        · rw [Finset.mem_toList]
          exact Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩
        · rw [sub_self, mul_zero]
    have hP_diag : P = (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U) (Matrix.diagonal ind) := by
      dsimp only [P]
      conv_lhs =>
        enter [1, 1, μ]
        rw [hspec]
      rw [conjStarAlgAut_diagonal_prod U d l lam0]
      congr 2
      ext i
      exact hl_eval i
    have hind_star : star ind = ind := by
      ext i
      dsimp only [Pi.star_apply, ind]
      by_cases hi : d i = lam0
      · simp [hi]
      · simp [hi]
    have hind_mul : ind * ind = ind := by
      ext i
      dsimp only [Pi.mul_apply, ind]
      by_cases hi : d i = lam0
      · simp [hi]
      · simp [hi]
    have hP_herm : Pᴴ = P := by
      change star P = P
      rw [hP_diag, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        hind_star]
    have hP_idem : P * P = P := by
      rw [hP_diag, ← map_mul, Matrix.diagonal_mul_diagonal]
      exact congrArg _ (congrArg Matrix.diagonal hind_mul)
    have hPY : P * Y = Complex.ofReal lam0 • P := by
      rw [hP_diag, hspec, ← map_mul, Matrix.diagonal_mul_diagonal, ← map_smul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, ind, Function.comp_apply,
          smul_eq_mul]
        by_cases hi : d i = lam0
        · rw [ite_true_of hi, hi, one_mul, mul_one]
          rfl
        · rw [ite_false_of hi, zero_mul, mul_zero]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have htr_nonneg : 0 ≤ (Matrix.trace (Pᴴ * Y)).re := by
      rw [trace_conjTranspose_mul_matCondExpect S (Xᴴ * X) hP_mem]
      have hcyc : Matrix.trace (Pᴴ * (Xᴴ * X)) = Matrix.trace ((X * P)ᴴ * (X * P)) := by
        calc Matrix.trace (Pᴴ * (Xᴴ * X))
            = Matrix.trace ((Pᴴ * Pᴴ) * (Xᴴ * X)) := by rw [hP_herm, hP_idem]
          _ = Matrix.trace (Pᴴ * (Pᴴ * (Xᴴ * X))) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace ((Pᴴ * (Xᴴ * X)) * Pᴴ) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((X * P)ᴴ * (X * P)) := by
              rw [Matrix.conjTranspose_mul, hP_herm]
              simp only [Matrix.mul_assoc]
      rw [hcyc]
      exact trace_conjTranspose_mul_self_re_nonneg (X * P)
    rw [hP_herm, hPY, Matrix.trace_smul] at htr_nonneg
    have htrP : Matrix.trace P = ((Finset.univ.filter fun i : I ↦ d i = lam0).card : ℂ) := by
      rw [hP_diag, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        (Unitary.mem_iff.mp U.2).1, one_mul, Matrix.trace_diagonal]
      dsimp only [ind]
      rw [Finset.sum_boole]
    rw [htrP, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re] at htr_nonneg
    have hcard_pos : (0 : ℝ) < ((Finset.univ.filter fun i : I ↦ d i = lam0).card : ℝ) := by
      rw [Nat.cast_pos, Finset.card_pos]
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
    exact nonneg_of_mul_nonneg_left htr_nonneg hcard_pos
  let Umat : Matrix I I ℂ := U.1
  let w : I → ℂ := fun i ↦ ∑ b : I, star (Umat b i) * v b
  have hquad_eq :
      (∑ a : I, ∑ b : I, star (v a) * Y a b * v b) =
        ∑ i : I, Complex.ofReal (d i) * (star (w i) * w i) := by
    have hY_entry : ∀ a b : I,
        Y a b = ∑ i : I, Umat a i * Complex.ofReal (d i) * star (Umat b i) := by
      intro a b
      rw [hspec, Unitary.conjStarAlgAut_apply]
      change ((Umat * Matrix.diagonal (RCLike.ofReal ∘ d) * star Umat : Matrix I I ℂ)) a b = _
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Fintype.sum_eq_single i]
      · simp [Matrix.conjTranspose_apply]
      · intro j hj
        simp [Matrix.diagonal_apply_ne _ hj]
    have hrhs : ∀ i : I,
        Complex.ofReal (d i) * (star (w i) * w i) =
          ∑ a : I, ∑ b : I, star (v a) * (Umat a i * Complex.ofReal (d i) * star (Umat b i)) *
            v b := by
      intro i
      dsimp only [w]
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul, star_star]
      ring
    simp_rw [hY_entry, Finset.mul_sum, Finset.sum_mul, hrhs]
    conv_lhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hquad_eq, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hw_sq : star (w i) * w i = Complex.ofReal (‖w i‖ ^ 2) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [hw_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (heig_nonneg i) (sq_nonneg ‖w i‖)

/-- The unital $*$-subalgebra of `K × K` block matrices over `Matrix (K × I) (K × I) ℂ` whose
`(p, q)` blocks belong to `S : StarSubalgebra ℂ (Matrix I I ℂ)`. -/
def blockStarSubalgebra (K : Type*) [Fintype K] [DecidableEq K]
    {I : Type*} [Fintype I] [DecidableEq I] (S : StarSubalgebra ℂ (Matrix I I ℂ)) :
    StarSubalgebra ℂ (Matrix (K × I) (K × I) ℂ) where
  carrier := {M | ∀ p q : K, (Matrix.of fun a b : I ↦ M (p, a) (q, b)) ∈ S}
  one_mem' p q := by
    by_cases hpq : p = q
    · subst hpq
      have heq : (Matrix.of fun a b : I ↦ (1 : Matrix (K × I) (K × I) ℂ) (p, a) (p, b)) = 1 := by
        ext a b
        simp [Matrix.one_apply]
      rw [heq]
      exact S.one_mem
    · have heq : (Matrix.of fun a b : I ↦ (1 : Matrix (K × I) (K × I) ℂ) (p, a) (q, b)) = 0 := by
        ext a b
        simp [hpq]
      rw [heq]
      exact S.zero_mem
  mul_mem' {M₁ M₂} h₁ h₂ p q := by
    have heq : (Matrix.of fun a b : I ↦ (M₁ * M₂) (p, a) (q, b)) =
        ∑ r : K, (Matrix.of fun a c : I ↦ M₁ (p, a) (r, c)) *
          (Matrix.of fun c b : I ↦ M₂ (r, c) (q, b)) := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    rw [heq]
    exact S.toSubalgebra.sum_mem fun r _ ↦ S.mul_mem (h₁ p r) (h₂ r q)
  zero_mem' _ _ := S.zero_mem
  add_mem' {M₁ M₂} h₁ h₂ p q := S.add_mem (h₁ p q) (h₂ p q)
  algebraMap_mem' c p q := by
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases hpq : p = q
    · subst hpq
      have heq : (Matrix.of fun a b : I ↦
          (c • (1 : Matrix (K × I) (K × I) ℂ)) (p, a) (p, b)) = c • 1 := by
        ext a b
        simp [Matrix.one_apply]
      rw [heq]
      exact S.toSubalgebra.smul_mem S.one_mem c
    · have heq : (Matrix.of fun a b : I ↦
          (c • (1 : Matrix (K × I) (K × I) ℂ)) (p, a) (q, b)) = 0 := by
        ext a b
        simp [hpq]
      rw [heq]
      exact S.zero_mem
  star_mem' {M} hM p q := by
    have heq : (Matrix.of fun a b : I ↦ Mᴴ (p, a) (q, b)) =
        (Matrix.of fun b a : I ↦ M (q, b) (p, a))ᴴ := by
      ext a b
      rfl
    change (Matrix.of fun a b : I ↦ Mᴴ (p, a) (q, b)) ∈ S
    rw [heq]
    exact star_mem (hM q p)

/-- `matCondExpect` on `blockStarSubalgebra K S` acts blockwise via `matCondExpect S`. -/
theorem matCondExpect_blockStarSubalgebra_apply {K I : Type*} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (S : StarSubalgebra ℂ (Matrix I I ℂ))
    (M : Matrix (K × I) (K × I) ℂ) (p q : K) (a b : I) :
    matCondExpect (blockStarSubalgebra K S) M (p, a) (q, b) =
      matCondExpect S (Matrix.of fun a' b' : I ↦ M (p, a') (q, b')) a b := by
  let Y : Matrix (K × I) (K × I) ℂ :=
    Matrix.of fun u w ↦ matCondExpect S (Matrix.of fun a' b' : I ↦ M (u.1, a') (w.1, b')) u.2 w.2
  suffices hEq : matCondExpect (blockStarSubalgebra K S) M = Y by
    rw [hEq]
    rfl
  refine eq_matCondExpect_of_mem_of_ortho ?_ fun B hB ↦ ?_
  · intro u v
    exact matCondExpect_mem S (Matrix.of fun a' b' : I ↦ M (u, a') (v, b'))
  · rw [trace_conjTranspose_mul_eq_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    conv_lhs =>
      enter [2, p₁]
      rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    let Bp : Matrix I I ℂ := Matrix.of fun a' b' ↦ B (p₁, a') (p₂, b')
    let Mp : Matrix I I ℂ := Matrix.of fun a' b' ↦ M (p₁, a') (p₂, b')
    have hBp : Bp ∈ S := hB p₁ p₂
    have hblk :
        (∑ a' : I, ∑ b' : I, star (B (p₁, a') (p₂, b')) * (M - Y) (p₁, a') (p₂, b')) =
          Matrix.trace (Bpᴴ * (Mp - matCondExpect S Mp)) := by
      rw [trace_conjTranspose_mul_eq_sum]
      rfl
    rw [hblk, mul_sub, Matrix.trace_sub, trace_conjTranspose_mul_matCondExpect S Mp hBp, sub_self]

end MatrixConditionalExpectation

section SpinProjectionsAndHaarKernel

private noncomputable def toSpinEucl (N k : ℕ) :
    SpinBox N k ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k → Fin N) where
  toFun x := WithLp.toLp 2 x
  invFun v := WithLp.ofLp v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inner_toSpinEucl {N k : ℕ} (x y : SpinBox N k) :
    ⟪toSpinEucl N k x, toSpinEucl N k y⟫_ℂ = ∑ i : Fin k → Fin N, star (x i) * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm (y i) (star (x i))

/-- Standard Kronecker basis vector `δ_i ∈ SpinBox N k` supported at `i : Fin k → Fin N`. -/
def spinDelta (N k : ℕ) (i : Fin k → Fin N) : SpinBox N k :=
  fun j ↦ if j = i then 1 else 0

/-- Pointwise formula for `PlanarAlgebra.spinDelta`. -/
@[simp]
theorem spinDelta_apply (N k : ℕ) (i j : Fin k → Fin N) :
    spinDelta N k i j = if j = i then 1 else 0 := by
  rfl

private noncomputable def spinSubspaceEucl {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin k → Fin N)) :=
  (Q.space k).map (toSpinEucl N k).toLinearMap

/-- Orthogonal projection `P_k : SpinBox N k →ₗ[ℂ] SpinBox N k` onto `Q.space k`. -/
noncomputable def spinProj {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ) :
    SpinBox N k →ₗ[ℂ] SpinBox N k :=
  (toSpinEucl N k).symm.toLinearMap.comp
    ((spinSubspaceEucl Q k).starProjection.toLinearMap.comp (toSpinEucl N k).toLinearMap)

/-- `spinProj Q k x` belongs to `Q.space k`. -/
theorem spinProj_mem {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ) (x : SpinBox N k) :
    spinProj Q k x ∈ Q.space k := by
  have hmem : (spinSubspaceEucl Q k).starProjection (toSpinEucl N k x) ∈ spinSubspaceEucl Q k :=
    (spinSubspaceEucl Q k).starProjection_apply_mem (toSpinEucl N k x)
  rcases hmem with ⟨y, hy, hEq⟩
  have hsymm : (toSpinEucl N k).symm
      ((spinSubspaceEucl Q k).starProjection (toSpinEucl N k x)) = y := by
    rw [← hEq]
    exact (toSpinEucl N k).symm_apply_apply y
  change (toSpinEucl N k).symm
    ((spinSubspaceEucl Q k).starProjection (toSpinEucl N k x)) ∈ Q.space k
  rwa [hsymm]

/-- `spinProj Q k x = x` holds if and only if `x ∈ Q.space k`. -/
@[simp]
theorem spinProj_eq_self_iff {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ) (x : SpinBox N k) :
    spinProj Q k x = x ↔ x ∈ Q.space k := by
  refine ⟨fun h ↦ h ▸ spinProj_mem Q k x, fun hx ↦ ?_⟩
  have hx_eucl : toSpinEucl N k x ∈ spinSubspaceEucl Q k := ⟨x, hx, rfl⟩
  change (toSpinEucl N k).symm ((spinSubspaceEucl Q k).starProjection (toSpinEucl N k x)) = x
  rw [Submodule.starProjection_eq_self_iff.mpr hx_eucl]
  exact (toSpinEucl N k).symm_apply_apply x

/-- Self-adjointness of `PlanarAlgebra.spinProj` under the standard spin inner product. -/
theorem sum_star_spinProj_mul {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ)
    (x y : SpinBox N k) :
    (∑ j : Fin k → Fin N, star (spinProj Q k x j) * y j) =
      ∑ j : Fin k → Fin N, star (x j) * spinProj Q k y j := by
  rw [← inner_toSpinEucl, ← inner_toSpinEucl]
  have h1 : toSpinEucl N k (spinProj Q k x) =
      (spinSubspaceEucl Q k).starProjection (toSpinEucl N k x) :=
    (toSpinEucl N k).apply_symm_apply _
  have h2 : toSpinEucl N k (spinProj Q k y) =
      (spinSubspaceEucl Q k).starProjection (toSpinEucl N k y) :=
    (toSpinEucl N k).apply_symm_apply _
  rw [h1, h2]
  exact inner_starProjection_comm (spinSubspaceEucl Q k) (toSpinEucl N k x) (toSpinEucl N k y)

/-- **Adjoint-pair intertwining theorem**: if `S : SpinBox N k₁ →ₗ[ℂ] SpinBox N k₂` and
`T : SpinBox N k₂ →ₗ[ℂ] SpinBox N k₁` are formal adjoints that both preserve `Q`, then `S`
intertwines `spinProj Q k₁` with `spinProj Q k₂`. -/
theorem spinProj_comp_of_adjoint_pair {N k₁ k₂ : ℕ} (Q : SpinPlanarSubalgebra N)
    (S : SpinBox N k₁ →ₗ[ℂ] SpinBox N k₂) (T : SpinBox N k₂ →ₗ[ℂ] SpinBox N k₁)
    (hadj : ∀ (y : SpinBox N k₂) (x : SpinBox N k₁),
      (∑ j : Fin k₂ → Fin N, star (y j) * S x j) =
        ∑ i : Fin k₁ → Fin N, star (T y i) * x i)
    (hS : ∀ x ∈ Q.space k₁, S x ∈ Q.space k₂)
    (hT : ∀ y ∈ Q.space k₂, T y ∈ Q.space k₁) :
    (spinProj Q k₂).comp S = S.comp (spinProj Q k₁) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  have hmem1 : S (spinProj Q k₁ x) ∈ Q.space k₂ := hS _ (spinProj_mem Q k₁ x)
  have horth : toSpinEucl N k₂ (S (x - spinProj Q k₁ x)) ∈ (spinSubspaceEucl Q k₂)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro u ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_coe, inner_toSpinEucl, hadj y (x - spinProj Q k₁ x), ← inner_toSpinEucl]
    have hTy : toSpinEucl N k₁ (T y) ∈ spinSubspaceEucl Q k₁ := ⟨T y, hT y hy, rfl⟩
    have hsub : toSpinEucl N k₁ (x - spinProj Q k₁ x) =
        toSpinEucl N k₁ x - (spinSubspaceEucl Q k₁).starProjection (toSpinEucl N k₁ x) := by
      rw [map_sub]
      rfl
    rw [hsub]
    exact (Submodule.mem_orthogonal _ _).mp
      ((spinSubspaceEucl Q k₁).sub_starProjection_mem_orthogonal _) _ hTy
  have hzero : spinProj Q k₂ (S (x - spinProj Q k₁ x)) = 0 := by
    change (toSpinEucl N k₂).symm
      ((spinSubspaceEucl Q k₂).starProjection (toSpinEucl N k₂ (S (x - spinProj Q k₁ x)))) = 0
    rw [starProjection_eq_zero_of_mem_orthogonal (spinSubspaceEucl Q k₂) horth, map_zero]
  have hsplit : x = spinProj Q k₁ x + (x - spinProj Q k₁ x) := by
    abel
  conv_lhs =>
    rw [hsplit]
  rw [map_add, map_add, (spinProj_eq_self_iff Q k₂ _).mpr hmem1, hzero, add_zero]

/-- Planar Haar moment kernel `H_k(j, i) = (P_k δ_i)(j) = ⟪δ_j, P_k δ_i⟫` of `Q`. -/
noncomputable def spinHaarKernel {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ)
    (j i : Fin k → Fin N) : ℂ :=
  spinProj Q k (spinDelta N k i) j

/-- Definitional formula for `PlanarAlgebra.spinHaarKernel`. -/
theorem spinHaarKernel_def {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ)
    (j i : Fin k → Fin N) :
    spinHaarKernel Q k j i = spinProj Q k (spinDelta N k i) j := by
  rfl

private theorem spinHaarKernel_eq_sum_star {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ)
    (j i : Fin k → Fin N) :
    spinHaarKernel Q k j i = ∑ l : Fin k → Fin N, star (spinDelta N k j l) *
      spinProj Q k (spinDelta N k i) l := by
  rw [Fintype.sum_eq_single j]
  · simp [spinDelta_apply, spinHaarKernel_def]
  · intro l hl
    simp [spinDelta_apply, hl]

/-- At degree `k = 0`, `spinHaarKernel Q k j i = 1`. -/
theorem spinHaarKernel_of_eq_zero {N k : ℕ} (Q : SpinPlanarSubalgebra N) (hk : k = 0)
    (j i : Fin k → Fin N) :
    spinHaarKernel Q k j i = 1 := by
  subst hk
  have hu0 : spinDelta N 0 i = spinUnit N 0 := by
    ext l
    have hli : l = i := Subsingleton.elim l i
    rw [spinDelta_apply, ite_true_of hli, spinUnit_apply]
    have hvac : ∀ c, spinPortMatrix l 0 c = spinPortMatrix l 1 c := fun c ↦ Fin.elim0 c
    rw [ite_true_of hvac]
  rw [spinHaarKernel_def, hu0, (spinProj_eq_self_iff Q 0 _).mpr Q.unit0_mem]
  rw [← hu0, spinDelta_apply, ite_true_of (Subsingleton.elim j i)]

/-- Conjugate symmetry `star (H_k(j, i)) = H_k(i, j)` of `PlanarAlgebra.spinHaarKernel`. -/
theorem star_spinHaarKernel {N : ℕ} (Q : SpinPlanarSubalgebra N) (k : ℕ)
    (j i : Fin k → Fin N) :
    star (spinHaarKernel Q k j i) = spinHaarKernel Q k i j := by
  rw [spinHaarKernel_eq_sum_star Q k j i, ← sum_star_spinProj_mul, star_sum]
  rw [Fintype.sum_eq_single i]
  · simp [spinDelta_apply, spinHaarKernel_def]
  · intro l hl
    simp [spinDelta_apply, hl]

private def rotTuple {N m : ℕ} (j : Fin (m + 1) → Fin N) : Fin (m + 1) → Fin N :=
  Fin.snoc (Fin.tail j) (j 0)

private def unrotTuple {N m : ℕ} (j : Fin (m + 1) → Fin N) : Fin (m + 1) → Fin N :=
  Fin.cons (j (Fin.last m)) (Fin.init j)

private theorem unrotTuple_rotTuple {N m : ℕ} (j : Fin (m + 1) → Fin N) :
    unrotTuple (rotTuple j) = j := by
  dsimp only [unrotTuple, rotTuple]
  rw [Fin.snoc_last (α := fun _ ↦ Fin N), Fin.init_snoc (α := fun _ ↦ Fin N)]
  exact Fin.cons_self_tail j

private theorem rotTuple_unrotTuple {N m : ℕ} (j : Fin (m + 1) → Fin N) :
    rotTuple (unrotTuple j) = j := by
  dsimp only [unrotTuple, rotTuple]
  rw [Fin.cons_zero (α := fun _ ↦ Fin N), Fin.tail_cons (α := fun _ ↦ Fin N)]
  exact Fin.snoc_init_self j

private noncomputable def elemSpinRotatePow (k : ℕ) : ℕ → ElemSpinTangle k k
  | 0 => .id k
  | t + 1 => .comp (.rotate k) (elemSpinRotatePow k t)

private theorem eval_elemSpinRotatePow_mem {N k : ℕ} (Q : SpinPlanarSubalgebra N) (t : ℕ)
    {x : SpinBox N k} (hx : x ∈ Q.space k) :
    (elemSpinRotatePow k t).eval N x ∈ Q.space k :=
  Q.tangle_mem (elemSpinRotatePow k t) hx

private theorem spinRotate_pow_eq_unrot {N m : ℕ} (x : SpinBox N (m + 1)) :
    (elemSpinRotatePow (m + 1) m).eval N (spinRotate N (m + 1) x) = x := by
  have hshift : ∀ (r : Fin (m + 1)) (j : Fin (m + 1) → Fin N),
      Fin.cons (α := fun _ ↦ Fin N) (j (Fin.last m)) (Fin.init j) r =
        j ⟨(r.1 + m) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro r j
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨c, rfl⟩
    · simp only [Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega : m < m + 1),
        Fin.cons_zero (α := fun _ ↦ Fin N)]
      rfl
    · simp only [Fin.cons_succ, Fin.init]
      have hmod : (c.1 + 1 + m) % (m + 1) = c.1 := by
        have heq : c.1 + 1 + m = c.1 + (m + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.1 < m + 1)]
      congr 1
      exact Fin.ext hmod.symm
  have hpow : ∀ (t : ℕ) (y : SpinBox N (m + 1)) (j : Fin (m + 1) → Fin N),
      (elemSpinRotatePow (m + 1) t).eval N y j =
        y fun r ↦ j ⟨(r.1 + t * m) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero =>
      intro y j
      simp only [elemSpinRotatePow, ElemSpinTangle.eval_id, LinearMap.id_apply, zero_mul, add_zero]
      congr 1
      funext r
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt r.2).symm
    | succ t ih =>
      intro y j
      rw [elemSpinRotatePow, ElemSpinTangle.eval_comp, LinearMap.comp_apply,
        ElemSpinTangle.eval_rotate, spinRotate_succ_apply, ih]
      congr 1
      funext r
      rw [hshift ⟨(r.1 + t * m) % (m + 1), Nat.mod_lt _ (by omega)⟩ j]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod]
      congr 1
      ring
  ext j
  rw [hpow m (spinRotate N (m + 1) x) j, spinRotate_succ_apply]
  congr 1
  funext r
  rw [hshift r (fun u ↦ j ⟨(u.1 + m * m) % (m + 1), Nat.mod_lt _ (by omega)⟩)]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.mod_add_mod]
  have h1 : r.1 + m + m * m = r.1 + m * (m + 1) := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]

/-- Cyclic rotation invariance of `PlanarAlgebra.spinHaarKernel`: shifting `(j, i)` by moving the
head spin to the tail preserves `spinHaarKernel`. -/
theorem spinHaarKernel_rotate {N m : ℕ} (Q : SpinPlanarSubalgebra N)
    (j i : Fin (m + 1) → Fin N) :
    spinHaarKernel Q (m + 1) (Fin.snoc (Fin.tail j) (j 0)) (Fin.snoc (Fin.tail i) (i 0)) =
      spinHaarKernel Q (m + 1) j i := by
  let S : SpinBox N (m + 1) →ₗ[ℂ] SpinBox N (m + 1) := spinRotate N (m + 1)
  let T : SpinBox N (m + 1) →ₗ[ℂ] SpinBox N (m + 1) := (elemSpinRotatePow (m + 1) m).eval N
  have hTS : ∀ x : SpinBox N (m + 1), T (S x) = x := spinRotate_pow_eq_unrot
  have hS_apply : ∀ (x : SpinBox N (m + 1)) (l : Fin (m + 1) → Fin N),
      S x l = x (unrotTuple l) := fun x l ↦ spinRotate_succ_apply x l
  have hT_apply : ∀ (y : SpinBox N (m + 1)) (l : Fin (m + 1) → Fin N),
      T y l = y (rotTuple l) := by
    intro y l
    have h1 := hTS (fun u ↦ y (rotTuple u))
    have h2 : S (fun u ↦ y (rotTuple u)) = y := by
      ext u
      dsimp only [S]
      rw [spinRotate_succ_apply]
      exact congrArg y (rotTuple_unrotTuple u)
    rw [h2] at h1
    exact congrFun h1 l
  have hadj : ∀ y x : SpinBox N (m + 1),
      (∑ l : Fin (m + 1) → Fin N, star (y l) * S x l) =
        ∑ l' : Fin (m + 1) → Fin N, star (T y l') * x l' := by
    intro y x
    let e : (Fin (m + 1) → Fin N) ≃ (Fin (m + 1) → Fin N) :=
      { toFun := unrotTuple
        invFun := rotTuple
        left_inv := rotTuple_unrotTuple
        right_inv := unrotTuple_rotTuple }
    refine Fintype.sum_equiv e _ _ fun l ↦ ?_
    change star (y l) * S x l = star (T y (unrotTuple l)) * x (unrotTuple l)
    rw [hT_apply, rotTuple_unrotTuple, hS_apply]
  have hS_mem : ∀ x ∈ Q.space (m + 1), S x ∈ Q.space (m + 1) := by
    intro x hx
    have hm := Q.tangle_mem (.rotate (m + 1)) hx
    rwa [ElemSpinTangle.eval_rotate] at hm
  have hcomm := spinProj_comp_of_adjoint_pair Q S T hadj hS_mem
    (fun y hy ↦ eval_elemSpinRotatePow_mem Q m hy)
  have hdelta : S (spinDelta N (m + 1) i) = spinDelta N (m + 1) (rotTuple i) := by
    ext l
    rw [hS_apply, spinDelta_apply, spinDelta_apply]
    have hiff : unrotTuple l = i ↔ l = rotTuple i :=
      ⟨fun h ↦ by rw [← h, rotTuple_unrotTuple], fun h ↦ by rw [h, unrotTuple_rotTuple]⟩
    by_cases h : l = rotTuple i
    · rw [ite_true_of (hiff.mpr h), ite_true_of h]
    · rw [ite_false_of (mt hiff.mp h), ite_false_of h]
  change spinProj Q (m + 1) (spinDelta N (m + 1) (rotTuple i)) (rotTuple j) =
    spinProj Q (m + 1) (spinDelta N (m + 1) i) j
  rw [← hdelta]
  have hval := LinearMap.congr_fun hcomm (spinDelta N (m + 1) i)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hval
  rw [hval, hS_apply, unrotTuple_rotTuple]

private theorem sum_fin_snoc_proj {N m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (m + 1) → Fin N) → M) :
    (∑ i : Fin (m + 1) → Fin N, f i) =
      ∑ i' : Fin m → Fin N, ∑ a : Fin N, f (Fin.snoc i' a) := by
  let e : ((Fin m → Fin N) × Fin N) ≃ (Fin (m + 1) → Fin N) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun i ↦ (Fin.init i, i (Fin.last m))
      left_inv := fun ⟨i', a⟩ ↦
        Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin N) a i')
          (Fin.snoc_last (α := fun _ ↦ Fin N) a i')
      right_inv := fun i ↦ Fin.snoc_init_self i }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ f fun _ ↦ rfl).symm

/-- Right spin-sum identity for `PlanarAlgebra.spinHaarKernel`:
`∑ b, H_{m+1}(snoc j a, snoc i b) = H_m(j, i)`. -/
theorem sum_spinHaarKernel_snoc_right {N m : ℕ} (Q : SpinPlanarSubalgebra N)
    (j i : Fin m → Fin N) (a : Fin N) :
    (∑ b : Fin N, spinHaarKernel Q (m + 1) (Fin.snoc j a) (Fin.snoc i b)) =
      spinHaarKernel Q m j i := by
  have hadj : ∀ (y : SpinBox N (m + 1)) (x : SpinBox N m),
      (∑ l : Fin (m + 1) → Fin N, star (y l) * spinSumExtend N m x l) =
        ∑ l' : Fin m → Fin N, star (spinSumContract N m y l') * x l' := by
    intro y x
    rw [sum_fin_snoc_proj]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    simp only [spinSumExtend_apply, Fin.init_snoc (α := fun _ ↦ Fin N), spinSumContract_apply,
      star_sum, Finset.sum_mul]
  have hS_mem : ∀ x ∈ Q.space m, spinSumExtend N m x ∈ Q.space (m + 1) := by
    intro x hx
    have hm := Q.tangle_mem (.sumExtend m) hx
    rwa [ElemSpinTangle.eval_sumExtend] at hm
  have hT_mem : ∀ y ∈ Q.space (m + 1), spinSumContract N m y ∈ Q.space m := by
    intro y hy
    have hm := Q.tangle_mem (.sumContract m) hy
    rwa [ElemSpinTangle.eval_sumContract] at hm
  have hcomm := spinProj_comp_of_adjoint_pair Q (spinSumExtend N m) (spinSumContract N m)
    hadj hS_mem hT_mem
  have hsum_delta : (∑ b : Fin N, spinDelta N (m + 1) (Fin.snoc i b)) =
      spinSumExtend N m (spinDelta N m i) := by
    ext l
    rw [Finset.sum_apply, spinSumExtend_apply, spinDelta_apply]
    rw [Fintype.sum_eq_single (l (Fin.last m))]
    · simp only [spinDelta_apply]
      have hiff : l = Fin.snoc (α := fun _ ↦ Fin N) i (l (Fin.last m)) ↔ Fin.init l = i := by
        refine ⟨fun h ↦ by rw [h, Fin.init_snoc (α := fun _ ↦ Fin N)], fun h ↦ ?_⟩
        rw [← h]
        exact (Fin.snoc_init_self l).symm
      by_cases h : Fin.init l = i
      · rw [ite_true_of (hiff.mpr h), ite_true_of h]
      · rw [ite_false_of (mt hiff.mp h), ite_false_of h]
    · intro b hb
      have hne : l ≠ Fin.snoc (α := fun _ ↦ Fin N) i b := fun h ↦
        hb ((congrFun h (Fin.last m)).trans (Fin.snoc_last (α := fun _ ↦ Fin N) b i)).symm
      rw [spinDelta_apply, ite_false_of hne]
  have hlin : (∑ b : Fin N, spinHaarKernel Q (m + 1) (Fin.snoc j a) (Fin.snoc i b)) =
      spinProj Q (m + 1) (∑ b : Fin N, spinDelta N (m + 1) (Fin.snoc i b)) (Fin.snoc j a) := by
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hlin, hsum_delta]
  have hval := LinearMap.congr_fun hcomm (spinDelta N m i)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hval
  rw [hval, spinSumExtend_apply, Fin.init_snoc (α := fun _ ↦ Fin N), spinHaarKernel_def]

/-- Left spin-sum identity for `PlanarAlgebra.spinHaarKernel`:
`∑ a, H_{m+1}(snoc j a, snoc i b) = H_m(j, i)`. -/
theorem sum_spinHaarKernel_snoc_left {N m : ℕ} (Q : SpinPlanarSubalgebra N)
    (j i : Fin m → Fin N) (b : Fin N) :
    (∑ a : Fin N, spinHaarKernel Q (m + 1) (Fin.snoc j a) (Fin.snoc i b)) =
      spinHaarKernel Q m j i := by
  apply star_injective
  rw [star_sum]
  simp_rw [star_spinHaarKernel]
  exact sum_spinHaarKernel_snoc_right Q i j b

/-- Right row-orthogonality and idempotence identity for `PlanarAlgebra.spinHaarKernel`. -/
theorem spinHaarKernel_snoc_snoc_right {N m : ℕ} (Q : SpinPlanarSubalgebra N)
    (j i : Fin m → Fin N) (a b c : Fin N) :
    spinHaarKernel Q (m + 2) (Fin.snoc (Fin.snoc j a) a) (Fin.snoc (Fin.snoc i b) c) =
      if b = c then spinHaarKernel Q (m + 1) (Fin.snoc j a) (Fin.snoc i b) else 0 := by
  have hadj : ∀ (y : SpinBox N (m + 1)) (x : SpinBox N (m + 2)),
      (∑ l' : Fin (m + 1) → Fin N, star (y l') * spinDiagContract N m x l') =
        ∑ l : Fin (m + 2) → Fin N, star (spinDupExtend N m y l) * x l := by
    intro y x
    symm
    rw [sum_fin_snoc_proj]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Fintype.sum_eq_single (l' (Fin.last m))]
    · rw [spinDupExtend_apply, Fin.snoc_castSucc (α := fun _ ↦ Fin N),
        Fin.snoc_last (α := fun _ ↦ Fin N), ite_true_of rfl,
        Fin.init_snoc (α := fun _ ↦ Fin N), spinDiagContract_apply]
    · intro d hd
      rw [spinDupExtend_apply, Fin.snoc_castSucc (α := fun _ ↦ Fin N),
        Fin.snoc_last (α := fun _ ↦ Fin N), ite_false_of hd.symm, star_zero,
        zero_mul]
  have hS_mem : ∀ x ∈ Q.space (m + 2), spinDiagContract N m x ∈ Q.space (m + 1) := by
    intro x hx
    have hm := Q.tangle_mem (.diagContract m) hx
    rwa [ElemSpinTangle.eval_diagContract] at hm
  have hT_mem : ∀ y ∈ Q.space (m + 1), spinDupExtend N m y ∈ Q.space (m + 2) := by
    intro y hy
    have hm := Q.tangle_mem (.dupExtend m) hy
    rwa [ElemSpinTangle.eval_dupExtend] at hm
  have hcomm := spinProj_comp_of_adjoint_pair Q (spinDiagContract N m) (spinDupExtend N m)
    hadj hS_mem hT_mem
  have hdup_delta : spinDupExtend N m (spinDelta N (m + 1) (Fin.snoc j a)) =
      spinDelta N (m + 2) (Fin.snoc (Fin.snoc j a) a) := by
    ext l
    rw [spinDupExtend_apply, spinDelta_apply, spinDelta_apply]
    have hiff : (l (Fin.castSucc (Fin.last m)) = l (Fin.last (m + 1)) ∧
        Fin.init l = Fin.snoc j a) ↔ l = Fin.snoc (Fin.snoc j a) a := by
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hlast : l (Fin.last (m + 1)) = a := by
          rw [← h1]
          change (Fin.init l) (Fin.last m) = a
          rw [h2, Fin.snoc_last (α := fun _ ↦ Fin N)]
        rw [← Fin.snoc_init_self l, h2, hlast]
      · rw [h, Fin.init_snoc (α := fun _ ↦ Fin N), Fin.snoc_castSucc (α := fun _ ↦ Fin N),
          Fin.snoc_last (α := fun _ ↦ Fin N), Fin.snoc_last (α := fun _ ↦ Fin N)]
        exact ⟨rfl, rfl⟩
    by_cases h1 : l (Fin.castSucc (Fin.last m)) = l (Fin.last (m + 1))
    · rw [ite_true_of h1]
      by_cases h2 : Fin.init l = Fin.snoc j a
      · rw [ite_true_of h2, ite_true_of (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_false_of h2, ite_false_of (fun h ↦ h2 (hiff.mpr h).2)]
    · rw [ite_false_of h1, ite_false_of (fun h ↦ h1 (hiff.mpr h).1)]
  have hdiag_delta : spinDiagContract N m (spinDelta N (m + 2) (Fin.snoc (Fin.snoc i b) c)) =
      if b = c then spinDelta N (m + 1) (Fin.snoc i b) else 0 := by
    ext l'
    rw [spinDiagContract_apply, spinDelta_apply]
    have hiff : Fin.snoc (α := fun _ ↦ Fin N) l' (l' (Fin.last m)) =
        Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc (α := fun _ ↦ Fin N) i b) c ↔
        b = c ∧ l' = Fin.snoc i b := by
      refine ⟨fun h ↦ ?_, fun ⟨hbc, hl'⟩ ↦ ?_⟩
      · have hinit : l' = Fin.snoc i b := by
          have hi := congrArg Fin.init h
          simpa only [Fin.init_snoc (α := fun _ ↦ Fin N)] using hi
        have hlast : l' (Fin.last m) = c := by
          have hl := congrFun h (Fin.last (m + 1))
          simpa only [Fin.snoc_last (α := fun _ ↦ Fin N)] using hl
        rw [hinit, Fin.snoc_last (α := fun _ ↦ Fin N)] at hlast
        exact ⟨hlast, hinit⟩
      · rw [hl', ← hbc, Fin.snoc_last (α := fun _ ↦ Fin N)]
    by_cases hbc : b = c
    · rw [ite_true_of hbc, spinDelta_apply]
      by_cases hl' : l' = Fin.snoc i b
      · rw [ite_true_of (hiff.mpr ⟨hbc, hl'⟩), ite_true_of hl']
      · rw [ite_false_of (fun h ↦ hl' (hiff.mp h).2), ite_false_of hl']
    · rw [ite_false_of hbc, Pi.zero_apply, ite_false_of (fun h ↦ hbc (hiff.mp h).1)]
  rw [spinHaarKernel_eq_sum_star, ← hdup_delta, ← hadj,
    ← LinearMap.comp_apply (spinDiagContract N m), ← hcomm, LinearMap.comp_apply, hdiag_delta]
  by_cases hbc : b = c
  · rw [ite_true_of hbc, ite_true_of hbc, Fintype.sum_eq_single (Fin.snoc j a)]
    · simp [spinDelta_apply, spinHaarKernel_def]
    · intro l' hl'
      simp [spinDelta_apply, hl']
  · rw [ite_false_of hbc, ite_false_of hbc, map_zero]
    simp

/-- Left column-orthogonality and idempotence identity for `PlanarAlgebra.spinHaarKernel`. -/
theorem spinHaarKernel_snoc_snoc_left {N m : ℕ} (Q : SpinPlanarSubalgebra N)
    (j i : Fin m → Fin N) (a c b : Fin N) :
    spinHaarKernel Q (m + 2) (Fin.snoc (Fin.snoc j a) c) (Fin.snoc (Fin.snoc i b) b) =
      if a = c then spinHaarKernel Q (m + 1) (Fin.snoc j a) (Fin.snoc i b) else 0 := by
  apply star_injective
  rw [star_spinHaarKernel, spinHaarKernel_snoc_snoc_right]
  by_cases hac : a = c
  · rw [ite_true_of hac, ite_true_of hac, star_spinHaarKernel]
  · rw [ite_false_of hac, ite_false_of hac, star_zero]

end SpinProjectionsAndHaarKernel

end PlanarAlgebra
