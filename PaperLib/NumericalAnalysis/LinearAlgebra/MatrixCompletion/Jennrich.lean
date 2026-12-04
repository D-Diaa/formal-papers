module

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Modified Jennrich Simultaneous Diagonalization and Sphere Non-Degeneracy

Deterministic modified Jennrich simultaneous diagonalization for rank-`r` matrix pairs
`(T_u, T_v) = (A D_u B^T, A D_v B^T)` and almost-sure non-degeneracy of independent uniform unit
sphere projections `(u, v) \in \mathbb{S}^{s-1} \times \mathbb{S}^{s-1}` under Kruskal rank at
least `2`:

1. **Deterministic modified Jennrich recovery (`namespace PaperLib.Matrix`)**:
   Given `T_u, T_v \in \mathbb{R}^{n \times n}`, `PaperLib.Matrix.jennrichDecomp` forms
   `M = T_u T_v^+`, extracts the `r` distinct nonzero characteristic roots in sorted order when
   present, picks one nonzero eigenvector per eigenspace for `A_hat`, and solves
   `B_hat = (A_hat^+ T_u)^T`. Under full column rank of `A, B`, nonzero `du, dv`, and distinct
   eigenvalue ratios `du / dv`, `PaperLib.Matrix.jennrichDecomp_spec` proves exact recovery of
   `(A, B)` up to a shared column permutation and nonzero reciprocal column scalings
   `α_j β_j = (du)_{σ(j)}`, and `PaperLib.Matrix.jennrichDecomp_mulVec_injective` preserves full
   column rank.
2. **Almost-sure sphere projection non-degeneracy (`namespace PaperLib.ProbabilityTheory`)**:
   `PaperLib.ProbabilityTheory.jennrichGoodSet` is the Borel-measurable (open) subset of pairs
   `(u, v)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1` for which every `⟨c_j, u⟩ ≠ 0`,
   `⟨c_j, v⟩ ≠ 0`, and all ratios `⟨c_i, u⟩ / ⟨c_i, v⟩` are pairwise distinct. Via the coordinate
   Beta law (`TauCeti.Probability.map_inner_uniformSphereMeasure`) and Fubini's theorem
   (`Measure.prod_apply`), any nonzero vector has a null equator
   (`PaperLib.ProbabilityTheory.uniformSphereMeasure_inner_eq_zero`), and
   `PaperLib.ProbabilityTheory.jennrichGoodSet_measureReal_eq_one_of_two_le_kruskalRank`
   establishes measure `1` whenever `2 ≤ Module.kruskalRank ℝ C_Sᵀ`.
3. **Concrete witnesses and sharpness**:
   Positive `Fin 2` recovery on non-diagonal factors, a sharpness counterexample with equal ratios
   `du = ![2, 2], dv = ![1, 1]` where `M = 2 • 1` has only one distinct nonzero eigenvalue, and a
   rank-deficient `Fin 2 × Fin 3` Kruskal-rank `2` witness for `jennrichGoodSet`.

## Main declarations

- `PaperLib.Matrix.jennrichDecomp`, `PaperLib.Matrix.jennrichDecomp_def`,
  `PaperLib.Matrix.jennrichDecomp_zero_rank`, `PaperLib.Matrix.jennrichDecomp_spec`,
  `PaperLib.Matrix.jennrichDecomp_mulVec_injective`,
  `PaperLib.Matrix.jennrichDecomp_mul_transpose_eq`.
- `PaperLib.ProbabilityTheory.jennrichGoodSet`, `PaperLib.ProbabilityTheory.jennrichGoodSet_def`,
  `PaperLib.ProbabilityTheory.mem_jennrichGoodSet_iff`,
  `PaperLib.ProbabilityTheory.jennrichGoodSet_zero_rank`,
  `PaperLib.ProbabilityTheory.measurableSet_jennrichGoodSet`,
  `PaperLib.ProbabilityTheory.uniformSphereMeasure_inner_eq_zero`,
  `PaperLib.ProbabilityTheory.jennrichGoodSet_measure_compl_eq_zero`,
  `PaperLib.ProbabilityTheory.jennrichGoodSet_measureReal_eq_one`,
  `PaperLib.ProbabilityTheory.jennrichGoodSet_measureReal_eq_one_of_two_le_kruskalRank`.
- `PaperLib.Matrix.exists_jennrichDecomp_recovery_fin_two`,
  `PaperLib.Matrix.exists_jennrichDecomp_equal_ratio_fail_fin_two`,
  `PaperLib.ProbabilityTheory.exists_jennrichGoodSet_measureReal_eq_one_fin_two_three`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Deterministic Modified Jennrich Simultaneous Diagonalization -/

section JennrichDecomp

attribute [local instance 10] Classical.propDecidable

/-- Modified Jennrich simultaneous diagonalization of a matrix pair `(Tu, Tv)` at target rank `r`.
Forms `M := Tu * Tv.pinv`, extracts the set `roots` of nonzero real roots of `M.charpoly`, and
when `roots.card = r`, orders them increasingly as `μ : Fin r → ℝ`, selects one nonzero eigenvector
from each eigenspace `Module.End.eigenspace M.mulVecLin (μ j)` to form `A_hat`, and sets
`B_hat := (A_hat.pinv * Tu)ᵀ`; otherwise returns `(0, 0)`. -/
@[expose] noncomputable def jennrichDecomp {n : ℕ} (r : ℕ) (Tu Tv : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  let M := Tu * Tv.pinv
  let roots := M.charpoly.roots.toFinset.erase 0
  if hcard : roots.card = r then
    let μ : Fin r → ℝ := fun j ↦ (roots.orderIsoOfFin hcard j).1
    let v : Fin r → Fin n → ℝ := fun j ↦
      if hne : Module.End.eigenspace M.mulVecLin (μ j) ≠ ⊥ then
        Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
      else 0
    let A_hat : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ v j i
    (A_hat, (A_hat.pinv * Tu)ᵀ)
  else (0, 0)

/-- Definitional unfolding of `PaperLib.Matrix.jennrichDecomp`. -/
theorem jennrichDecomp_def {n : ℕ} (r : ℕ) (Tu Tv : Matrix (Fin n) (Fin n) ℝ) :
    jennrichDecomp r Tu Tv =
      let M := Tu * Tv.pinv
      let roots := M.charpoly.roots.toFinset.erase 0
      if hcard : roots.card = r then
        let μ : Fin r → ℝ := fun j ↦ (roots.orderIsoOfFin hcard j).1
        let v : Fin r → Fin n → ℝ := fun j ↦
          if hne : Module.End.eigenspace M.mulVecLin (μ j) ≠ ⊥ then
            Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
          else 0
        let A_hat : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ v j i
        (A_hat, (A_hat.pinv * Tu)ᵀ)
      else (0, 0) := rfl

/-- At rank zero, `PaperLib.Matrix.jennrichDecomp` returns `(0, 0)`. -/
@[simp, grind =]
theorem jennrichDecomp_zero_rank {n : ℕ} (Tu Tv : Matrix (Fin n) (Fin n) ℝ) :
    jennrichDecomp 0 Tu Tv = (0, 0) := by
  ext i j <;> exact j.elim0

private lemma mulVec_injective_of_col_perm_mul {n r : ℕ} {A A_hat : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec) (σ : Equiv.Perm (Fin r)) (α : Fin r → ℝ)
    (hα : ∀ j, α j ≠ 0) (hcol : ∀ i j, A_hat i j = A i (σ j) * α j) :
    Function.Injective A_hat.mulVec := by
  intro x y hxy
  have hdiff : A_hat *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  let z : Fin r → ℝ := fun k ↦ α (σ.symm k) * (x (σ.symm k) - y (σ.symm k))
  have hAz : A *ᵥ z = 0 := by
    ext i
    have hi := congrFun hdiff i
    simp only [mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    rw [← Equiv.sum_comp σ (fun k ↦ A i k * z k)]
    simpa only [z, Equiv.symm_apply_apply, Pi.sub_apply, hcol, mul_assoc] using hi
  have hz0 : z = 0 := hA (by simpa only [mulVec_zero] using hAz)
  ext j
  have hj := congrFun hz0 (σ j)
  simp only [z, Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero, hα j, false_or] at hj
  exact sub_eq_zero.mp hj

private lemma mulVec_transpose_injective {n r : ℕ} {B : Matrix (Fin n) (Fin r) ℝ}
    (hB : Function.Injective B.mulVec) : Function.Injective Bᵀ.vecMul := by
  intro x y hxy
  apply hB
  simpa only [vecMul_transpose] using hxy

private lemma roots_erase_zero_eq_image_of_charpoly {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {lam : Fin r → ℝ} (hlam_nz : ∀ j, lam j ≠ 0)
    (hcp : M.charpoly =
      Polynomial.X ^ (n - r) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (lam j))) :
    M.charpoly.roots.toFinset.erase 0 = Finset.univ.image lam := by
  have hcp_ne : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  ext x
  simp only [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hcp_ne,
    Finset.mem_image, Finset.mem_univ, true_and]
  rw [Polynomial.IsRoot, hcp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · rintro ⟨hx0, hmul⟩
    have hpow : x ^ (n - r) ≠ 0 := pow_ne_zero _ hx0
    have hprod : ∏ j : Fin r, (x - lam j) = 0 := (mul_eq_zero.mp hmul).resolve_left hpow
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨hlam_nz j, ?_⟩
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (lam j)))

private lemma eigenspace_mulVecLin_ne_bot {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec) {M : Matrix (Fin n) (Fin n) ℝ} {lam : Fin r → ℝ}
    (hM : M = A * diagonal lam * A.pinv) (k : Fin r) :
    Module.End.eigenspace M.mulVecLin (lam k) ≠ ⊥ := by
  have hAAp : A.pinv * A = 1 := pinv_mul_self_eq_one_of_mulVec_injective hA
  let ak : Fin n → ℝ := A *ᵥ Pi.single k 1
  have hak_ne : ak ≠ 0 := by
    intro h0
    have hpk : Pi.single k (1 : ℝ) = 0 := hA (by simpa only [ak, mulVec_zero] using h0)
    have h1 := congrFun hpk k
    simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h1
  have hak_mem : ak ∈ Module.End.eigenspace M.mulVecLin (lam k) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    calc M *ᵥ (A *ᵥ Pi.single k 1)
        = (A * diagonal lam * (A.pinv * A)) *ᵥ Pi.single k 1 := by
            rw [hM]; simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = A *ᵥ (diagonal lam *ᵥ Pi.single k 1) := by
            rw [hAAp, Matrix.mul_one, mulVec_mulVec]
      _ = A *ᵥ (lam k • Pi.single k 1) := by
            congr 1; ext i; by_cases hi : i = k <;> simp [mulVec_diagonal, hi]
      _ = lam k • ak := by rw [mulVec_smul]
  rw [Submodule.ne_bot_iff]
  exact ⟨ak, hak_mem, hak_ne⟩

private lemma exists_nonzero_col_scale_of_eigenvector {n r : ℕ}
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : Function.Injective A.mulVec)
    {M : Matrix (Fin n) (Fin n) ℝ} {lam : Fin r → ℝ} (hlam_nz : ∀ j, lam j ≠ 0)
    (hlam_inj : Function.Injective lam) (hM : M = A * diagonal lam * A.pinv)
    {k : Fin r} {v : Fin n → ℝ} (hv_mem : v ∈ Module.End.eigenspace M.mulVecLin (lam k))
    (hv_ne : v ≠ 0) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ i, v i = A i k * α := by
  have hAAp : A.pinv * A = 1 := pinv_mul_self_eq_one_of_mulVec_injective hA
  have hv_eig : M *ᵥ v = lam k • v := by
    simpa only [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] using hv_mem
  let w : Fin r → ℝ := (lam k)⁻¹ • ((diagonal lam * A.pinv) *ᵥ v)
  have hAw : A *ᵥ w = v := by
    calc A *ᵥ w
        = (lam k)⁻¹ • ((A * diagonal lam * A.pinv) *ᵥ v) := by
            simp only [w, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
      _ = (lam k)⁻¹ • (lam k • v) := by rw [← hM, hv_eig]
      _ = v := inv_smul_smul₀ (hlam_nz k) v
  have hdiag_w : diagonal lam *ᵥ w = lam k • w := by
    apply hA
    calc A *ᵥ (diagonal lam *ᵥ w)
        = (A * diagonal lam * (A.pinv * A)) *ᵥ w := by
            rw [hAAp, Matrix.mul_one, mulVec_mulVec]
      _ = M *ᵥ (A *ᵥ w) := by rw [hM]; simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = lam k • (A *ᵥ w) := by rw [hAw, hv_eig]
      _ = A *ᵥ (lam k • w) := (mulVec_smul A (lam k) w).symm
  have hw_zero : ∀ m : Fin r, m ≠ k → w m = 0 := by
    intro m hmk
    have hm := congrFun hdiag_w m
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hm
    have hsub : (lam m - lam k) * w m = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hmk (hlam_inj h))
  refine ⟨w k, ?_, fun i ↦ ?_⟩
  · intro hw0
    apply hv_ne
    rw [← hAw]
    have hw_all : w = 0 := funext fun m ↦ by
      by_cases hmk : m = k
      · subst hmk; exact hw0
      · exact hw_zero m hmk
    rw [hw_all, mulVec_zero]
  · rw [← hAw, mulVec, dotProduct]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hw_zero m hmk])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]

/-- **Deterministic recovery theorem for modified Jennrich's algorithm.** If `A, B ∈ ℝ^{n × r}`
have injective column maps (`mulVec`), `du, dv` are pointwise nonzero with pairwise distinct ratios
`du j / dv j`, and `Tu = A * diagonal du * Bᵀ`, `Tv = A * diagonal dv * Bᵀ`, then
`PaperLib.Matrix.jennrichDecomp r Tu Tv` returns `(A_hat, B_hat)` equal to `(A, B)` up to a shared
column permutation `σ : Equiv.Perm (Fin r)` and nonzero column scalings `α, β` satisfying
`α j * β j = du (σ j)`. -/
theorem jennrichDecomp_spec {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    {du dv : Fin r → ℝ} (hdu : ∀ j, du j ≠ 0) (hdv : ∀ j, dv j ≠ 0)
    (hlam : Function.Injective fun j ↦ du j / dv j)
    {Tu Tv : Matrix (Fin n) (Fin n) ℝ}
    (hTu : Tu = A * diagonal du * Bᵀ) (hTv : Tv = A * diagonal dv * Bᵀ) :
    let (A_hat, B_hat) := jennrichDecomp r Tu Tv
    ∃ (σ : Equiv.Perm (Fin r)) (α β : Fin r → ℝ),
      (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧ (∀ j, α j * β j = du (σ j)) ∧
        (∀ i j, A_hat i j = A i (σ j) * α j) ∧ (∀ i j, B_hat i j = B i (σ j) * β j) := by
  let lam : Fin r → ℝ := fun j ↦ du j / dv j
  have hlam_nz : ∀ j, lam j ≠ 0 := fun j ↦ div_ne_zero (hdu j) (hdv j)
  have hrn : r ≤ n := by
    have hle := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) hA
    simpa only [Module.finrank_fin_fun] using hle
  have hB_vec : Function.Injective Bᵀ.vecMul := mulVec_transpose_injective hB
  have hS_dv : IsUnit (diagonal dv) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr (hdv j))
  have hTv_pinv : Tv.pinv = (Bᵀ).pinv * (diagonal dv)⁻¹ * A.pinv := by
    rw [hTv]; exact pinv_mul_mul_of_full_rank hA hS_dv hB_vec
  have hBBp : Bᵀ * (Bᵀ).pinv = 1 := self_mul_pinv_eq_one_of_vecMul_injective hB_vec
  have hAAp : A.pinv * A = 1 := pinv_mul_self_eq_one_of_mulVec_injective hA
  have hdv_inv : (diagonal dv)⁻¹ = diagonal fun j ↦ (dv j)⁻¹ :=
    inv_diagonal_eq_diagonal_inv hdv
  have hdiag_lam : diagonal du * (diagonal dv)⁻¹ = diagonal lam := by
    rw [hdv_inv, diagonal_mul_diagonal]
    simp only [lam, div_eq_mul_inv]
  let M := Tu * Tv.pinv
  have hM : M = A * diagonal lam * A.pinv := by
    calc M = (A * diagonal du * Bᵀ) * ((Bᵀ).pinv * (diagonal dv)⁻¹ * A.pinv) := by
            simp only [M, hTu, hTv_pinv]
      _ = A * diagonal du * (Bᵀ * (Bᵀ).pinv) * (diagonal dv)⁻¹ * A.pinv := by
            simp only [Matrix.mul_assoc]
      _ = A * (diagonal du * (diagonal dv)⁻¹) * A.pinv := by
            rw [hBBp, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A * diagonal lam * A.pinv := by rw [hdiag_lam]
  have hM_cp : M.charpoly =
      Polynomial.X ^ (n - r) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [hM, Matrix.charpoly_mul_comm_of_le (A * diagonal lam) A.pinv (by simpa using hrn)]
    rw [← Matrix.mul_assoc A.pinv A (diagonal lam), hAAp, Matrix.one_mul,
      Matrix.charpoly_diagonal, Fintype.card_fin, Fintype.card_fin]
  let roots := M.charpoly.roots.toFinset.erase 0
  have hroots_eq : roots = Finset.univ.image lam :=
    roots_erase_zero_eq_image_of_charpoly hlam_nz hM_cp
  have hcard : roots.card = r := by
    rw [hroots_eq, Finset.card_image_of_injective _ hlam, Finset.card_univ, Fintype.card_fin]
  let μ : Fin r → ℝ := fun j ↦ (roots.orderIsoOfFin hcard j).1
  have hpre : ∀ j : Fin r, ∃ k : Fin r, lam k = μ j := fun j ↦ by
    have hmem : μ j ∈ Finset.univ.image lam := hroots_eq ▸ (roots.orderIsoOfFin hcard j).2
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hmem
  let σFun : Fin r → Fin r := fun j ↦ Classical.choose (hpre j)
  have hσ_spec : ∀ j : Fin r, lam (σFun j) = μ j := fun j ↦ Classical.choose_spec (hpre j)
  have hμ_inj : Function.Injective μ :=
    Subtype.val_injective.comp (roots.orderIsoOfFin hcard).injective
  have hσ_inj : Function.Injective σFun := fun j₁ j₂ h ↦
    hμ_inj (by rw [← hσ_spec j₁, ← hσ_spec j₂, h])
  let σ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
  have hσ_lam : ∀ j : Fin r, lam (σ j) = μ j := hσ_spec
  let v : Fin r → Fin n → ℝ := fun j ↦
    if hne : Module.End.eigenspace M.mulVecLin (μ j) ≠ ⊥ then
      Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
    else 0
  let A_hat : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ v j i
  have hdecomp : jennrichDecomp r Tu Tv = (A_hat, (A_hat.pinv * Tu)ᵀ) := by
    rw [jennrichDecomp_def]; exact dite_eq_left hcard
  have hv_col : ∀ j : Fin r, ∃ α_j : ℝ, α_j ≠ 0 ∧ ∀ i, A_hat i j = A i (σ j) * α_j := by
    intro j
    have hne : Module.End.eigenspace M.mulVecLin (μ j) ≠ ⊥ := by
      rw [← hσ_lam j]; exact eigenspace_mulVecLin_ne_bot hA hM (σ j)
    have hvj : v j = Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne) :=
      dite_eq_left hne
    have hspec := Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)
    rw [← hvj] at hspec
    have hmem' : v j ∈ Module.End.eigenspace M.mulVecLin (lam (σ j)) := by
      rw [hσ_lam j]; exact hspec.1
    obtain ⟨α_j, hα_nz, hα_eq⟩ :=
      exists_nonzero_col_scale_of_eigenvector hA hlam_nz hlam hM hmem' hspec.2
    exact ⟨α_j, hα_nz, fun i ↦ by simpa only [A_hat, Matrix.of_apply] using hα_eq i⟩
  let α : Fin r → ℝ := fun j ↦ Classical.choose (hv_col j)
  have hα_nz : ∀ j, α j ≠ 0 := fun j ↦ (Classical.choose_spec (hv_col j)).1
  have hA_col : ∀ i j, A_hat i j = A i (σ j) * α j :=
    fun i j ↦ (Classical.choose_spec (hv_col j)).2 i
  have hA_hat_inj : Function.Injective A_hat.mulVec :=
    mulVec_injective_of_col_perm_mul hA σ α hα_nz hA_col
  have hA_hat_pinv : A_hat.pinv * A_hat = 1 :=
    pinv_mul_self_eq_one_of_mulVec_injective hA_hat_inj
  let C : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j k ↦ if σ j = k then (α j)⁻¹ else 0
  have hAC : A = A_hat * C := by
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm k)]
    · simp only [C, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, hA_col, mul_assoc,
        mul_inv_cancel₀ (hα_nz _), mul_one]
    · intro j _ hjk
      have hne : σ j ≠ k := fun h ↦ hjk (by rw [← h, Equiv.symm_apply_apply])
      simp only [C, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hA_hat_Tu : A_hat.pinv * Tu = C * diagonal du * Bᵀ := by
    calc A_hat.pinv * Tu
        = A_hat.pinv * (A_hat * C * diagonal du * Bᵀ) := by rw [hTu, hAC]
      _ = (A_hat.pinv * A_hat) * C * diagonal du * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = C * diagonal du * Bᵀ := by rw [hA_hat_pinv, Matrix.one_mul]
  let β : Fin r → ℝ := fun j ↦ du (σ j) / α j
  have hβ_nz : ∀ j, β j ≠ 0 := fun j ↦ div_ne_zero (hdu (σ j)) (hα_nz j)
  have hαβ : ∀ j, α j * β j = du (σ j) := fun j ↦ mul_div_cancel₀ (du (σ j)) (hα_nz j)
  have hB_col : ∀ i j, (A_hat.pinv * Tu)ᵀ i j = B i (σ j) * β j := by
    intro i j
    rw [transpose_apply, hA_hat_Tu, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [Matrix.mul_apply, C, Matrix.of_apply, diagonal_apply]
      rw [Finset.sum_eq_single (σ j)]
      · simp only [↓reduceIte, transpose_apply, β, div_eq_mul_inv]
        ring
      · intro k _ hk
        simp only [hk, ↓reduceIte, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · intro k _ hk
      have hk' : σ j ≠ k := hk.symm
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      · simp only [zero_mul]
      · intro l _
        by_cases hlk : l = k
        · subst hlk; simp only [C, Matrix.of_apply, hk', ↓reduceIte, zero_mul]
        · simp only [diagonal_apply_ne _ hlk, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [hdecomp]
  exact ⟨σ, α, β, hα_nz, hβ_nz, hαβ, hA_col, hB_col⟩

/-- **Column-rank preservation for modified Jennrich's algorithm.** Under the hypotheses of
`PaperLib.Matrix.jennrichDecomp_spec`, both factor matrices returned by
`PaperLib.Matrix.jennrichDecomp r Tu Tv` have injective `mulVec` maps. -/
theorem jennrichDecomp_mulVec_injective {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    {du dv : Fin r → ℝ} (hdu : ∀ j, du j ≠ 0) (hdv : ∀ j, dv j ≠ 0)
    (hlam : Function.Injective fun j ↦ du j / dv j)
    {Tu Tv : Matrix (Fin n) (Fin n) ℝ}
    (hTu : Tu = A * diagonal du * Bᵀ) (hTv : Tv = A * diagonal dv * Bᵀ) :
    Function.Injective (jennrichDecomp r Tu Tv).1.mulVec ∧
      Function.Injective (jennrichDecomp r Tu Tv).2.mulVec := by
  obtain ⟨σ, α, β, hα, hβ, _, hA_col, hB_col⟩ :=
    jennrichDecomp_spec hA hB hdu hdv hlam hTu hTv
  exact ⟨mulVec_injective_of_col_perm_mul hA σ α hα hA_col,
    mulVec_injective_of_col_perm_mul hB σ β hβ hB_col⟩

/-- **Exact slice reconstruction from modified Jennrich factors.** Under the hypotheses of
`PaperLib.Matrix.jennrichDecomp_spec`,
`(jennrichDecomp r Tu Tv).1 * (jennrichDecomp r Tu Tv).2ᵀ = Tu`. -/
theorem jennrichDecomp_mul_transpose_eq {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    {du dv : Fin r → ℝ} (hdu : ∀ j, du j ≠ 0) (hdv : ∀ j, dv j ≠ 0)
    (hlam : Function.Injective fun j ↦ du j / dv j)
    {Tu Tv : Matrix (Fin n) (Fin n) ℝ}
    (hTu : Tu = A * diagonal du * Bᵀ) (hTv : Tv = A * diagonal dv * Bᵀ) :
    (jennrichDecomp r Tu Tv).1 * (jennrichDecomp r Tu Tv).2ᵀ = Tu := by
  have hspec := jennrichDecomp_spec hA hB hdu hdv hlam hTu hTv
  dsimp only at hspec
  obtain ⟨σ, α, β, _, _, hαβ, hA_col, hB_col⟩ := hspec
  ext i k
  rw [Matrix.mul_apply]
  have hsum : ∑ j : Fin r, (jennrichDecomp r Tu Tv).1 i j * (jennrichDecomp r Tu Tv).2ᵀ j k =
      ∑ j : Fin r, (A * diagonal du) i (σ j) * Bᵀ (σ j) k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transpose_apply, hA_col, hB_col, transpose_apply, mul_diagonal]
    calc (A i (σ j) * α j) * (B k (σ j) * β j)
        = (A i (σ j) * (α j * β j)) * B k (σ j) := by ring
      _ = (A i (σ j) * du (σ j)) * B k (σ j) := by rw [hαβ]
  rw [hsum, Equiv.sum_comp σ (fun l ↦ (A * diagonal du) i l * Bᵀ l k)]
  conv_rhs => rw [hTu]
  rw [Matrix.mul_apply]

end JennrichDecomp

section JennrichWitnesses

private lemma mulVec_injective_upper_fin_two :
    Function.Injective (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]).mulVec := by
  intro x y hxy
  have h1 := congrFun hxy 1
  have h0 := congrFun hxy 0
  simp only [mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h1 h0
  ext i; fin_cases i <;> dsimp <;> linarith

private lemma mulVec_injective_lower_fin_two :
    Function.Injective (Matrix.of ![![(1 : ℝ), 0], ![1, 1]]).mulVec := by
  intro x y hxy
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  simp only [mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0 h1
  ext i; fin_cases i <;> dsimp <;> linarith

/-- Positive `Fin 2` recovery witness for `PaperLib.Matrix.jennrichDecomp` on non-diagonal
full-rank factors `A, B` with `du = ![2, 3]` and `dv = ![1, 5]`. -/
theorem exists_jennrichDecomp_recovery_fin_two :
    ∃ (A B Tu Tv : Matrix (Fin 2) (Fin 2) ℝ) (du dv : Fin 2 → ℝ),
      A 0 1 ≠ 0 ∧ B 1 0 ≠ 0 ∧
      du = ![2, 3] ∧ dv = ![1, 5] ∧
      Tu = A * diagonal du * Bᵀ ∧ Tv = A * diagonal dv * Bᵀ ∧
      let (A_hat, B_hat) := jennrichDecomp 2 Tu Tv
      ∃ (σ : Equiv.Perm (Fin 2)) (α β : Fin 2 → ℝ),
        (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧ (∀ j, α j * β j = du (σ j)) ∧
          (∀ i j, A_hat i j = A i (σ j) * α j) ∧ (∀ i j, B_hat i j = B i (σ j) * β j) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let du : Fin 2 → ℝ := ![2, 3]
  let dv : Fin 2 → ℝ := ![1, 5]
  let Tu : Matrix (Fin 2) (Fin 2) ℝ := A * diagonal du * Bᵀ
  let Tv : Matrix (Fin 2) (Fin 2) ℝ := A * diagonal dv * Bᵀ
  have hdu : ∀ j, du j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [du]
  have hdv : ∀ j, dv j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [dv]
  have hlam : Function.Injective fun j ↦ du j / dv j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [du, dv] at hij ⊢ <;> norm_num at hij
  exact ⟨A, B, Tu, Tv, du, dv, by simp [A], by simp [B], rfl, rfl, rfl, rfl,
    jennrichDecomp_spec mulVec_injective_upper_fin_two mulVec_injective_lower_fin_two
      hdu hdv hlam rfl rfl⟩

/-- Sharpness witness for the distinct-ratio hypothesis of `PaperLib.Matrix.jennrichDecomp_spec`:
on non-diagonal invertible `A, B` with equal ratios `du = ![2, 2]` and `dv = ![1, 1]`,
`Tu * Tv.pinv = (2 : ℝ) • 1` has `2` as its unique nonzero characteristic root (multiplicity `2`,
so `< 2` distinct nonzero eigenvalues), hence `PaperLib.Matrix.jennrichDecomp 2 Tu Tv = (0, 0)`
and permutation-scaled recovery fails. -/
theorem exists_jennrichDecomp_equal_ratio_fail_fin_two :
    ∃ (A B Tu Tv : Matrix (Fin 2) (Fin 2) ℝ) (du dv : Fin 2 → ℝ),
      Function.Injective A.mulVec ∧ Function.Injective B.mulVec ∧
      (∀ j, du j ≠ 0) ∧ (∀ j, dv j ≠ 0) ∧
      du = ![2, 2] ∧ dv = ![1, 1] ∧
      Tu = A * diagonal du * Bᵀ ∧ Tv = A * diagonal dv * Bᵀ ∧
      Tu * Tv.pinv = (2 : ℝ) • 1 ∧
      (∀ μ : ℝ, μ ≠ 0 → ((Tu * Tv.pinv).charpoly.IsRoot μ ↔ μ = 2)) ∧
      jennrichDecomp 2 Tu Tv = (0, 0) ∧
      ¬ (∃ (σ : Equiv.Perm (Fin 2)) (α β : Fin 2 → ℝ),
        (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧ (∀ j, α j * β j = du (σ j)) ∧
          (∀ i j, (jennrichDecomp 2 Tu Tv).1 i j = A i (σ j) * α j) ∧
          (∀ i j, (jennrichDecomp 2 Tu Tv).2 i j = B i (σ j) * β j)) := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let du : Fin 2 → ℝ := ![2, 2]
  let dv : Fin 2 → ℝ := ![1, 1]
  let Tu : Matrix (Fin 2) (Fin 2) ℝ := A * diagonal du * Bᵀ
  let Tv : Matrix (Fin 2) (Fin 2) ℝ := A * diagonal dv * Bᵀ
  have hdu : ∀ j, du j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [du]
  have hdv : ∀ j, dv j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [dv]
  have hdiag_du : diagonal du = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [du]
  have hdiag_dv : diagonal dv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dv]
  have hTv_eq : Tv = A * Bᵀ := by simp only [Tv, hdiag_dv, Matrix.mul_one]
  have hTu_eq : Tu = (2 : ℝ) • Tv := by
    rw [hTv_eq]; simp only [Tu, hdiag_du, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hTv_det : Tv.det = 1 := by
    rw [hTv_eq, Matrix.det_mul, Matrix.det_transpose]
    have hdA : A.det = 1 := by simp [A, Matrix.det_fin_two]
    have hdB : B.det = 1 := by simp [B, Matrix.det_fin_two]
    rw [hdA, hdB, one_mul]
  have hTv_unit : IsUnit Tv :=
    (Matrix.isUnit_iff_isUnit_det Tv).mpr (by rw [hTv_det]; exact isUnit_one)
  have hM : Tu * Tv.pinv = (2 : ℝ) • 1 := by
    rw [hTu_eq, Matrix.IsUnit.pinv_eq_inv hTv_unit, Matrix.smul_mul,
      Tv.mul_nonsing_inv (by rw [hTv_det]; exact isUnit_one)]
  have hcp : (Tu * Tv.pinv).charpoly = (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 := by
    have hdiag2 : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM, hdiag2, Matrix.charpoly_diagonal, Fin.prod_univ_two, sq]
  have hroots : ((Tu * Tv.pinv).charpoly.roots.toFinset.erase 0) = ({2} : Finset ℝ) := by
    have hcp_ne : (Tu * Tv.pinv).charpoly ≠ 0 := (Tu * Tv.pinv).charpoly_monic.ne_zero
    ext x
    simp only [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hcp_ne,
      Finset.mem_singleton]
    rw [Polynomial.IsRoot, hcp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    constructor
    · rintro ⟨_, hx⟩
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · rintro rfl
      exact ⟨by norm_num, by norm_num⟩
  have hcard1 : ((Tu * Tv.pinv).charpoly.roots.toFinset.erase 0).card = 1 := by
    rw [hroots, Finset.card_singleton]
  have hdecomp0 : jennrichDecomp 2 Tu Tv = (0, 0) := by
    rw [jennrichDecomp_def]
    exact dite_eq_right fun hcard ↦ absurd (hcard1.symm.trans hcard) (by norm_num)
  have hroot_iff : ∀ μ : ℝ, μ ≠ 0 → ((Tu * Tv.pinv).charpoly.IsRoot μ ↔ μ = 2) := by
    intro μ _
    rw [Polynomial.IsRoot, hcp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero]
  refine ⟨A, B, Tu, Tv, du, dv, mulVec_injective_upper_fin_two, mulVec_injective_lower_fin_two,
    hdu, hdv, rfl, rfl, rfl, rfl, hM, hroot_iff, hdecomp0, ?_⟩
  rintro ⟨σ, α, _, hα, _, _, hA_col, _⟩
  rw [hdecomp0] at hA_col
  have h0 := hA_col 0 0
  have h1 := hA_col 1 0
  simp only [Matrix.zero_apply] at h0 h1
  have hA0 : A 0 (σ 0) = 0 := (mul_eq_zero.mp h0.symm).resolve_right (hα 0)
  have hA1 : A 1 (σ 0) = 0 := (mul_eq_zero.mp h1.symm).resolve_right (hα 0)
  have hA01 : A 0 (σ 0) = 0 ∧ A 1 (σ 0) = 0 := ⟨hA0, hA1⟩
  generalize hk : σ 0 = k at hA01
  fin_cases k <;> simp [A] at hA01

end JennrichWitnesses

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory MeasureTheory Metric Set TauCeti.Probability
open scoped _root_.Matrix

/-! ### Almost-Sure Non-Degeneracy of Random Sphere Projections -/

section JennrichGoodSet

/-- Good event for random unit-sphere draws `(u, v) ∈ S^{s-1} × S^{s-1}` relative to a matrix
`C_S : Matrix (Fin s) (Fin r) ℝ`: every column `c_j := C_Sᵀ j` has nonzero inner products
`⟨c_j, u⟩ ≠ 0` and `⟨c_j, v⟩ ≠ 0`, and all eigenvalue ratios `⟨c_i, u⟩ / ⟨c_i, v⟩` are pairwise
distinct. -/
@[expose] def jennrichGoodSet {s r : ℕ} (C_S : Matrix (Fin s) (Fin r) ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1) :=
  {uv | (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
    (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
    (∀ i j : Fin r, i ≠ j →
      ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ /
        ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
      ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ /
        ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ)}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.jennrichGoodSet`. -/
theorem jennrichGoodSet_def {s r : ℕ} (C_S : Matrix (Fin s) (Fin r) ℝ) :
    jennrichGoodSet C_S =
      {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
        (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
        (∀ i j : Fin r, i ≠ j →
          ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ /
            ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
          ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ /
            ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ)} := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.jennrichGoodSet`. -/
@[grind =]
theorem mem_jennrichGoodSet_iff {s r : ℕ} (C_S : Matrix (Fin s) (Fin r) ℝ)
    (uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1) :
    uv ∈ jennrichGoodSet C_S ↔
      (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
      (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
      (∀ i j : Fin r, i ≠ j →
        ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ /
          ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
        ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ /
          ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ) := Iff.rfl

/-- At rank `r = 0`, every pair `(u, v)` belongs to
`PaperLib.ProbabilityTheory.jennrichGoodSet`. -/
@[simp, grind =]
theorem jennrichGoodSet_zero_rank {s : ℕ} (C_S : Matrix (Fin s) (Fin 0) ℝ) :
    jennrichGoodSet C_S = Set.univ := by
  ext uv
  simp only [mem_jennrichGoodSet_iff, Set.mem_univ, iff_true]
  exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩

private lemma jennrichGoodSet_eq_mul {s r : ℕ} (C_S : Matrix (Fin s) (Fin r) ℝ) :
    jennrichGoodSet C_S =
      {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
        (∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0) ∧
        (∀ i j : Fin r, i ≠ j →
          ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
            ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
          ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
            ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ)} := by
  ext uv
  rw [mem_jennrichGoodSet_iff]
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hv, hdiv⟩
    refine ⟨hv, fun i j hij hmul ↦ hdiv i j hij ?_⟩
    exact (div_eq_div_iff (hv i) (hv j)).mpr hmul
  · rintro ⟨hv, hmul⟩
    refine ⟨hv, fun i j hij hdiv ↦ hmul i j hij ?_⟩
    exact (div_eq_div_iff (hv i) (hv j)).mp hdiv

/-- `PaperLib.ProbabilityTheory.jennrichGoodSet C_S` is Borel measurable. -/
theorem measurableSet_jennrichGoodSet {s r : ℕ} (C_S : Matrix (Fin s) (Fin r) ℝ) :
    MeasurableSet (jennrichGoodSet C_S) := by
  rw [jennrichGoodSet_eq_mul]
  have h1 : MeasurableSet
      {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        ∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0} := by
    have h_eq :
        {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
          ∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0} =
        ⋂ j : Fin r,
          {uv | ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0} := by
      ext uv; simp
    rw [h_eq]
    refine MeasurableSet.iInter fun j ↦ (isClosed_eq ?_ continuous_const).measurableSet.compl
    exact continuous_const.inner (continuous_subtype_val.comp continuous_fst)
  have h2 : MeasurableSet
      {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        ∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0} := by
    have h_eq :
        {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
          ∀ j : Fin r, ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0} =
        ⋂ j : Fin r,
          {uv | ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0} := by
      ext uv; simp
    rw [h_eq]
    refine MeasurableSet.iInter fun j ↦ (isClosed_eq ?_ continuous_const).measurableSet.compl
    exact continuous_const.inner (continuous_subtype_val.comp continuous_snd)
  have h3 : MeasurableSet
      {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        ∀ i j : Fin r, i ≠ j →
          ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
            ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
          ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
            ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ} := by
    have h_eq :
        {uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
          ∀ i j : Fin r, i ≠ j →
            ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
              ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
            ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
              ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ} =
        ⋂ i : Fin r, ⋂ j : Fin r,
          if i ≠ j then
            {uv | ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
              ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠
              ⟪WithLp.toLp 2 (C_Sᵀ j), (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ *
                ⟪WithLp.toLp 2 (C_Sᵀ i), (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ}
          else Set.univ := by
      ext uv; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; constructor
      · intro h i j
        by_cases hij : i ≠ j
        · rw [ite_eq_left hij]; exact h i j hij
        · rw [ite_eq_right hij]; exact Set.mem_univ _
      · intro h i j hij; have hj := h i j; rw [ite_eq_left hij] at hj; exact hj
    rw [h_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij]
      refine (isClosed_eq ?_ ?_).measurableSet.compl
      · exact (continuous_const.inner (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
      · exact (continuous_const.inner (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
    · rw [ite_eq_right hij]; exact MeasurableSet.univ
  exact h1.inter (h2.inter h3)

/-- In dimension `s ≥ 2`, the hyperplane section `{u | ⟪w, u⟫ = 0}` orthogonal to any nonzero
vector `w : EuclideanSpace ℝ (Fin s)` has uniform sphere measure zero. -/
theorem uniformSphereMeasure_inner_eq_zero {s : ℕ} (hs : 2 ≤ s)
    {w : EuclideanSpace ℝ (Fin s)} (hw : w ≠ 0) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin s))
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        ⟪w, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0} = 0 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) := by
    simpa only [finrank_euclideanSpace_fin] using hs
  have hmeas : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ↦
      ⟪w, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ) := by fun_prop
  have hset :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 |
        ⟪w, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0} =
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1 ↦
        ⟪w, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ) ⁻¹' {0} := rfl
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton 0),
    map_inner_uniformSphereMeasure hd w,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpre : (fun y : ℝ ↦ ‖w‖ * (-1 + 2 * y)) ⁻¹' {0} = {1 / 2} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero, hw_pos.ne', false_or]
    constructor <;> intro hy <;> linarith
  rw [hpre, betaMeasure_eq_withDensity_restrict_Ioo,
    withDensity_apply _ (measurableSet_singleton _)]
  have hsing : (volume.restrict (Ioo (0 : ℝ) 1)) {1 / 2} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
  rw [Measure.restrict_eq_zero.mpr hsing, lintegral_zero_measure]

private lemma toLp_ne_zero {s : ℕ} {x : Fin s → ℝ} (hx : x ≠ 0) :
    WithLp.toLp 2 x ≠ 0 :=
  fun h ↦ hx (congrArg WithLp.ofLp h)

private lemma linear_comb_toLp_ne_zero {s : ℕ} {x y : Fin s → ℝ}
    (hxy : LinearIndependent ℝ ![x, y]) {a b : ℝ} (ha : a ≠ 0) :
    a • WithLp.toLp 2 y - b • WithLp.toLp 2 x ≠ 0 := by
  intro hzero
  have hraw : (-b) • x + a • y = 0 := by
    have h1 := congrArg WithLp.ofLp hzero
    rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, sub_eq_add_neg, add_comm, ← neg_smul] at h1
    exact h1
  exact ha (LinearIndependent.pair_iff.mp hxy (-b) a hraw).2

/-- Almost-sure non-degeneracy (null complement) of `PaperLib.ProbabilityTheory.jennrichGoodSet`
under independent uniform sphere draws `(u, v)` in dimension `s ≥ 2`, assuming nonzero columns and
pairwise linear independence of columns of `C_S`. -/
theorem jennrichGoodSet_measure_compl_eq_zero {s r : ℕ} (hs : 2 ≤ s)
    {C_S : Matrix (Fin s) (Fin r) ℝ} (h_nz : ∀ j, C_Sᵀ j ≠ 0)
    (h_pair : ∀ i j : Fin r, i ≠ j → LinearIndependent ℝ ![C_Sᵀ i, C_Sᵀ j]) :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin s))).prod
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin s)))) (jennrichGoodSet C_S)ᶜ = 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin s))
  let c : Fin r → EuclideanSpace ℝ (Fin s) := fun j ↦ WithLp.toLp 2 (C_Sᵀ j)
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin s)) := by
    have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
    infer_instance
  let E₁ : Fin r → Set (S × S) := fun j ↦ {uv | ⟪c j, (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0}
  let E₂ : Fin r → Set (S × S) := fun j ↦ {uv | ⟪c j, (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0}
  let E₃ : Fin r → Fin r → Set (S × S) := fun i j ↦
    {uv | ⟪c i, (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ * ⟪c j, (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ =
      ⟪c j, (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ * ⟪c i, (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ}
  have hE₁ : ∀ j, (σ.prod σ) (E₁ j) = 0 := fun j ↦ by
    have hprod : E₁ j = {u : S | ⟪c j, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0} ×ˢ Set.univ := by
      ext uv; simp [E₁]
    rw [hprod, Measure.prod_prod,
      uniformSphereMeasure_inner_eq_zero hs (toLp_ne_zero (h_nz j)), zero_mul]
  have hE₂ : ∀ j, (σ.prod σ) (E₂ j) = 0 := fun j ↦ by
    have hprod : E₂ j = Set.univ ×ˢ {v : S | ⟪c j, (v : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0} := by
      ext uv; simp [E₂]
    rw [hprod, Measure.prod_prod,
      uniformSphereMeasure_inner_eq_zero hs (toLp_ne_zero (h_nz j)), mul_zero]
  have hE₃ : ∀ i j : Fin r, i ≠ j → (σ.prod σ) (E₃ i j) = 0 := by
    intro i j hij
    have hE₃_meas : MeasurableSet (E₃ i j) := by
      refine isClosed_eq ?_ ?_ |>.measurableSet
      · exact (continuous_const.inner (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
      · exact (continuous_const.inner (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
    rw [Measure.prod_apply hE₃_meas]
    have hae_u : ∀ᵐ (u : S) ∂σ, ⟪c i, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using
        uniformSphereMeasure_inner_eq_zero hs (toLp_ne_zero (h_nz i))
    have hae_zero : ∀ᵐ (u : S) ∂σ, σ (Prod.mk u ⁻¹' E₃ i j) = 0 := by
      filter_upwards [hae_u] with u hu
      let w_u : EuclideanSpace ℝ (Fin s) :=
        ⟪c i, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ • c j -
          ⟪c j, (u : EuclideanSpace ℝ (Fin s))⟫_ℝ • c i
      have hw_ne : w_u ≠ 0 := linear_comb_toLp_ne_zero (h_pair i j hij) hu
      have hsec : Prod.mk u ⁻¹' E₃ i j =
          {v : S | ⟪w_u, (v : EuclideanSpace ℝ (Fin s))⟫_ℝ = 0} := by
        ext v
        simp only [Set.mem_preimage, E₃, Set.mem_ofPred_eq, w_u, inner_sub_left,
          inner_smul_left, RCLike.conj_to_real, sub_eq_zero]
      rw [hsec]
      exact uniformSphereMeasure_inner_eq_zero hs hw_ne
    rw [lintegral_congr_ae hae_zero, lintegral_zero]
  have hsub : (jennrichGoodSet C_S)ᶜ ⊆
      (⋃ j : Fin r, E₁ j) ∪ (⋃ j : Fin r, E₂ j) ∪
        (⋃ i : Fin r, ⋃ j : Fin r, if i ≠ j then E₃ i j else ∅) := by
    intro uv huv
    rw [jennrichGoodSet_eq_mul] at huv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall, not_not] at huv
    by_cases h1 : ∀ j : Fin r, ⟪c j, (uv.1 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0
    · by_cases h2 : ∀ j : Fin r, ⟪c j, (uv.2 : EuclideanSpace ℝ (Fin s))⟫_ℝ ≠ 0
      · obtain ⟨i, j, hij, heq⟩ := huv h1 h2
        right
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
        rw [ite_eq_left hij]
        exact heq
      · push Not at h2
        obtain ⟨j, hj⟩ := h2
        left; right; exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      left; left; exact Set.mem_iUnion.mpr ⟨j, hj⟩
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact measure_iUnion_null hE₁
  · exact measure_iUnion_null hE₂
  · refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
    split_ifs with hij
    · exact hE₃ i j hij
    · exact measure_empty

/-- Almost-sure (`measureReal = 1`) non-degeneracy of `PaperLib.ProbabilityTheory.jennrichGoodSet`
under independent uniform sphere draws `(u, v)` in dimension `s ≥ 2`, assuming nonzero columns and
pairwise linear independence of columns of `C_S`. -/
theorem jennrichGoodSet_measureReal_eq_one {s r : ℕ} (hs : 2 ≤ s)
    {C_S : Matrix (Fin s) (Fin r) ℝ} (h_nz : ∀ j, C_Sᵀ j ≠ 0)
    (h_pair : ∀ i j : Fin r, i ≠ j → LinearIndependent ℝ ![C_Sᵀ i, C_Sᵀ j]) :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin s))).prod
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin s)))).real (jennrichGoodSet C_S) = 1 := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin s)) := by
    have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
    infer_instance
  let μ := (uniformSphereMeasure (EuclideanSpace ℝ (Fin s))).prod
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin s)))
  have hcompl : μ (jennrichGoodSet C_S)ᶜ = 0 :=
    jennrichGoodSet_measure_compl_eq_zero hs h_nz h_pair
  have hmeas : μ (jennrichGoodSet C_S) = 1 := by
    have h1 := measure_compl (measurableSet_jennrichGoodSet C_S) (measure_ne_top μ _)
    rw [hcompl, measure_univ] at h1
    have hle : μ (jennrichGoodSet C_S) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hge : 1 ≤ μ (jennrichGoodSet C_S) := tsub_eq_zero_iff_le.mp h1.symm
    exact le_antisymm hle hge
  change (μ (jennrichGoodSet C_S)).toReal = 1
  rw [hmeas, ENNReal.toReal_one]

/-- **Kruskal-rank corollary for Jennrich sphere sampling.** Whenever
`2 ≤ Module.kruskalRank ℝ C_Sᵀ`, we automatically have `2 ≤ s`, nonzero columns, and pairwise
linear independence of columns of `C_S`, so `PaperLib.ProbabilityTheory.jennrichGoodSet C_S` has
product uniform sphere measure `1`. -/
theorem jennrichGoodSet_measureReal_eq_one_of_two_le_kruskalRank {s r : ℕ}
    {C_S : Matrix (Fin s) (Fin r) ℝ} (hkr : 2 ≤ Module.kruskalRank ℝ C_Sᵀ) :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin s))).prod
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin s)))).real (jennrichGoodSet C_S) = 1 := by
  have hs : 2 ≤ s := by
    have hle := hkr.trans (Module.kruskalRank_le_finrank_span (C_Sᵀ : Fin r → Fin s → ℝ))
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (C_Sᵀ : Fin r → Fin s → ℝ))) ≤ s := by
      simpa only [Module.finrank_fin_fun] using
        Submodule.finrank_le (Submodule.span ℝ (Set.range (C_Sᵀ : Fin r → Fin s → ℝ)))
    exact hle.trans hfin
  have hr : 2 ≤ Fintype.card (Fin r) :=
    hkr.trans (Module.kruskalRank_le_card (C_Sᵀ : Fin r → Fin s → ℝ))
  obtain ⟨h_nz, h_ncol⟩ :=
    (Module.two_le_kruskalRank_iff hr (u := (C_Sᵀ : Fin r → Fin s → ℝ))).mp hkr
  have h_pair : ∀ i j : Fin r, i ≠ j → LinearIndependent ℝ ![C_Sᵀ i, C_Sᵀ j] := by
    intro i j hij
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, zero_add] at hcd
      exact ⟨rfl, (smul_eq_zero.mp hcd).resolve_right (h_nz j)⟩
    · exfalso
      apply h_ncol i j hij
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c⁻¹ * d), ?_⟩
      have h2 := congrArg (c⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcd)
      rw [inv_smul_smul₀ hc, smul_neg, smul_smul, ← neg_smul] at h2
      exact h2.symm
  exact jennrichGoodSet_measureReal_eq_one hs h_nz h_pair

end JennrichGoodSet

section SphereWitnesses

/-- Concrete `Fin 2 × Fin 3` witness for
`PaperLib.ProbabilityTheory.jennrichGoodSet_measureReal_eq_one_of_two_le_kruskalRank`: the matrix
`C_S = [[1, 0, 1], [0, 1, 1]]` has linearly dependent columns (`r = 3 > s = 2`), yet achieves
`Module.kruskalRank ℝ C_Sᵀ = 2` and therefore `jennrichGoodSet C_S` has measure `1`. -/
theorem exists_jennrichGoodSet_measureReal_eq_one_fin_two_three :
    ∃ C_S : Matrix (Fin 2) (Fin 3) ℝ,
      ¬ LinearIndependent ℝ C_Sᵀ ∧
      Module.kruskalRank ℝ C_Sᵀ = 2 ∧
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).real (jennrichGoodSet C_S) = 1 := by
  let C_S : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  have h_not_li : ¬ LinearIndependent ℝ C_Sᵀ := by
    intro hli
    have h0 := (Fintype.linearIndependent_iff.mp hli ![1, 1, -1] (by
      ext i; fin_cases i <;> simp [C_S, Fin.sum_univ_three])) 0
    norm_num at h0
  have hkr_ge : 2 ≤ Module.kruskalRank ℝ C_Sᵀ := by
    refine (Module.two_le_kruskalRank_iff (by norm_num : 2 ≤ Fintype.card (Fin 3))
      (u := (C_Sᵀ : Fin 3 → Fin 2 → ℝ))).mpr ⟨fun a ↦ ?_, fun a b hab hmem ↦ ?_⟩
    · fin_cases a <;> intro h0
      · have h := congrFun h0 0; simp [C_S] at h
      · have h := congrFun h0 1; simp [C_S] at h
      · have h := congrFun h0 0; simp [C_S] at h
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 := congrFun hc 0
      have hc1 := congrFun hc 1
      fin_cases a <;> fin_cases b <;> simp [C_S] at hab hc0 hc1 <;> linarith
  have hkr_le : Module.kruskalRank ℝ C_Sᵀ ≤ 2 := by
    have h1 := Module.kruskalRank_le_finrank_span (K := ℝ) (C_Sᵀ : Fin 3 → Fin 2 → ℝ)
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range (C_Sᵀ : Fin 3 → Fin 2 → ℝ))) ≤ 2 := by
      simpa only [Module.finrank_fin_fun] using
        Submodule.finrank_le (Submodule.span ℝ (Set.range (C_Sᵀ : Fin 3 → Fin 2 → ℝ)))
    exact h1.trans h2
  exact ⟨C_S, h_not_li, le_antisymm hkr_le hkr_ge,
    jennrichGoodSet_measureReal_eq_one_of_two_le_kruskalRank hkr_ge⟩

end SphereWitnesses

end PaperLib.ProbabilityTheory
