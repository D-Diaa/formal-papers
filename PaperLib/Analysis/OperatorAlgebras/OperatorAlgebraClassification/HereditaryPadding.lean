module

public import PaperLib.Analysis.OperatorAlgebras.OperatorAlgebraClassification.HereditaryMatrix
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheoryIndex
public import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness

/-!
# Quantitative Block-Column Padding and Projection Lifting for Full Hereditary Subalgebras

Establishes the quantitative block-column unitary sandwich estimates, scalar-part unitary
normalization, and projection-lifting reductions powering the Brown–Paschke–Katsura full-hereditary
invariance of `NonUnitalK0` and `NonUnitalK1` in
`PaperLib.Analysis.OperatorAlgebras.OperatorAlgebraClassification.HereditaryKTheory`.

## Main declarations

- `CStarAlgebra.finBlockDiag_map`, `CStarAlgebra.padScalarMat_map_starMap`,
  `CStarAlgebra.padScalarMat_map_fst`: block-diagonal mapping and unitization scalar-padding
  identities.
- `CStarAlgebra.norm_rightIdealColMat_conj_sub_le`: quantitative operator-norm bound between
  conjugation by `squareZeroUnitary (rightIdealColMat N v)` and the raw $M X M^*$ sandwich.
- `CStarAlgebra.NonUnitalK0.map_subtype_surjective_of_isHereditary_isFull`,
  `CStarAlgebra.NonUnitalK0.k0OfProj_eq_of_rightIdeal_sandwich`: surjectivity of full-hereditary
  `NonUnitalK0.map` and the quantitative polar-unitary projection-lifting step for injectivity.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace CStarAlgebra

/-! ### Section 1: Block-Diagonal and Quantitative Sandwich Estimates -/

section SandwichHelpers

/-- Mapping a zero-preserving function across `Matrix.finBlockDiag` distributes blockwise. -/
lemma finBlockDiag_map {R₁ R₂ : Type*} [Zero R₁] [Zero R₂] {m n : ℕ}
    (X : Matrix (Fin m) (Fin m) R₁) (Y : Matrix (Fin n) (Fin n) R₁)
    (f : R₁ → R₂) (hf : f 0 = 0) :
    (Matrix.finBlockDiag X Y).map f = Matrix.finBlockDiag (X.map f) (Y.map f) := by
  refine Matrix.ext fun i j ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_castAdd,
      Matrix.finBlockDiag_castAdd_castAdd, Matrix.map_apply]
  · rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_natAdd,
      Matrix.finBlockDiag_castAdd_natAdd, hf]
  · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_castAdd,
      Matrix.finBlockDiag_natAdd_castAdd, hf]
  · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd,
      Matrix.finBlockDiag_natAdd_natAdd, Matrix.map_apply]

private lemma scalarStarAlgHom_unitization {D : Type*} [NonUnitalCStarAlgebra D] :
    scalarStarAlgHom (Unitization ℂ D) = unitizationInl D :=
  StarAlgHom.ext fun z ↦ by
    rw [scalarStarAlgHom_apply, unitizationInl_apply, Unitization.algebraMap_eq_inl]

/-- `Unitization.starMap φ` fixes scalar-padded matrices `padScalarMat m C`. -/
@[simp] lemma padScalarMat_map_starMap {D₁ D₂ : Type*}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) (m : ℕ) {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    (padScalarMat (R := Unitization ℂ D₁) m C).map (Unitization.starMap φ) =
      padScalarMat (R := Unitization ℂ D₂) m C := by
  refine Matrix.ext fun i j ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
    simp [padScalarMat_def, scalarStarAlgHom_unitization, repBlockDiag_apply,
      Unitization.algebraMap_eq_inl]
  split_ifs <;> simp

/-- `unitizationFst D` maps `padScalarMat m C` over `Unitization ℂ D` to `padScalarMat m C` over
`ℂ`. -/
@[simp] lemma padScalarMat_map_fst {D : Type*} [NonUnitalCStarAlgebra D]
    (m : ℕ) {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    (padScalarMat (R := Unitization ℂ D) m C).map (unitizationFst D) =
      padScalarMat (R := ℂ) m C := by
  refine Matrix.ext fun i j ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
    simp [padScalarMat_def, scalarStarAlgHom_unitization, repBlockDiag_apply]
  split_ifs <;> simp

/-- Quantitative operator-norm bound comparing conjugation of a top-left matrix
`finBlockDiag (Y.map inr) 0` by `squareZeroUnitary (rightIdealColMat N v)` against the raw
sandwich `M * X * star M`. -/
theorem norm_rightIdealColMat_conj_sub_le {D : Type*}
    [NonUnitalCStarAlgebra D]
    {N m : ℕ} (u : Fin m → D) (hu : ‖∑ k : Fin m, star (u k) * u k‖ ≤ 1)
    (Y : Matrix (Fin N) (Fin N) D) {L δ : ℝ} (hL0 : 0 ≤ L) (hδ0 : 0 ≤ δ)
    (hYL : (∑ i : Fin N, ∑ j : Fin N, ‖Y i j‖) ≤ L)
    (hleft : ∀ i j : Fin N, ‖Y i j - (∑ k : Fin m, star (u k) * u k) * Y i j‖ ≤ δ)
    (hright : ∀ i j : Fin N, ‖Y i j - Y i j * (∑ k : Fin m, star (u k) * u k)‖ ≤ δ) :
    let v : Fin m → Unitization ℂ D := fun k ↦ (u k : Unitization ℂ D)
    let M := CStarMatrix.ofMatrix (rightIdealColMat N v)
    let X := CStarMatrix.ofMatrix (Matrix.finBlockDiag
      (Y.map (Unitization.inrNonUnitalStarAlgHom ℂ D))
      (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ D)))
    M * M = 0 ∧ ‖M‖ ≤ 1 ∧
      ‖squareZeroUnitary M * X * star (squareZeroUnitary M) - M * X * star M‖ ≤
        3 * (N : ℝ) * Real.sqrt (L * δ) := by
  intro v M X
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ D)
  let inrD := Unitization.inrNonUnitalStarAlgHom ℂ D
  let c : D := ∑ k : Fin m, star (u k) * u k
  have hsum_v : (∑ k : Fin m, star (v k) * v k) = (c : Unitization ℂ D) := by
    change (∑ k : Fin m, star (inrD (u k)) * inrD (u k)) = inrD c
    simp [c, map_sum, map_mul, map_star]
  have hM2 : M * M = 0 := by
    change e _ * e _ = 0; rw [← map_mul, rightIdealColMat_mul_self, map_zero]
  have hM1 : ‖M‖ ≤ 1 := norm_cstarMatrix_rightIdealColMat_le_one N v
    (by rw [hsum_v, Unitization.norm_inr]; exact hu)
  obtain ⟨hXM_mat, hMsX_mat, _⟩ := rightIdealColMat_conj_topLeft N v (Y.map inrD)
  have hXM : X * M = 0 := by change e _ * e _ = 0; rw [← map_mul, hXM_mat, map_zero]
  have hMsX : star M * X = 0 := by
    change star (e _) * e _ = 0
    rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hMsX_mat, map_zero]
  refine ⟨hM2, hM1, ?_⟩
  have hX_le : ‖X‖ ≤ L := (norm_finBlockDiag_zero_le_sum _).trans
    (le_trans (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
      simp [Unitization.norm_inr]) hYL)
  have hmat : (1 - star M * M) = e (Matrix.finBlockDiag
      (Matrix.diagonal fun _ ↦ (1 : Unitization ℂ D) - (c : Unitization ℂ D)) 1) := by
    change 1 - star (e _) * e _ = _
    rw [← map_star, ← map_mul, ← map_one e, ← map_sub, Matrix.star_eq_conjTranspose,
      conjTranspose_mul_rightIdealColMat]; congr 1
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [Matrix.sub_apply, Matrix.one_apply, Fin.castAdd_inj,
        Matrix.finBlockDiag_castAdd_castAdd, Matrix.diagonal_apply, hsum_v]
      split_ifs <;> simp
    · have hne : Fin.castAdd (m * N) i₁ ≠ Fin.natAdd N j₂ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · have hne : Fin.natAdd N i₂ ≠ Fin.castAdd (m * N) j₁ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · simp [Matrix.one_apply, Fin.natAdd_inj]
  have h1l : ‖(1 - star M * M) * X‖ ≤ (N : ℝ) ^ 2 * δ := by
    have hprod : (1 - star M * M) * X = e (Matrix.finBlockDiag
        (Matrix.of fun i j ↦ ((Y i j - c * Y i j : D) : Unitization ℂ D)) 0) := by
      rw [hmat]; change e _ * e _ = e _; rw [← map_mul]; congr 1
      refine Matrix.ext fun i j ↦
        Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
        · rw [Matrix.mul_apply, Fin.sum_univ_add]
          simp [Matrix.diagonal_apply, sub_mul, Unitization.inr_sub, Unitization.inr_mul]
    rw [hprod]
    calc ‖e (Matrix.finBlockDiag
            (Matrix.of fun i j ↦ ((Y i j - c * Y i j : D) : Unitization ℂ D)) 0)‖
        ≤ ∑ i : Fin N, ∑ j : Fin N, ‖((Y i j - c * Y i j : D) : Unitization ℂ D)‖ :=
          norm_finBlockDiag_zero_le_sum _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, δ := by
          gcongr with i _ j _; rw [Unitization.norm_inr]; exact hleft i j
      _ = (N : ℝ) ^ 2 * δ := by simp [sq, mul_assoc]
  have h1r : ‖X * (1 - star M * M)‖ ≤ (N : ℝ) ^ 2 * δ := by
    have hprod : X * (1 - star M * M) = e (Matrix.finBlockDiag
        (Matrix.of fun i j ↦ ((Y i j - Y i j * c : D) : Unitization ℂ D)) 0) := by
      rw [hmat]; change e _ * e _ = e _; rw [← map_mul]; congr 1
      refine Matrix.ext fun i j ↦
        Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
        · rw [Matrix.mul_apply, Fin.sum_univ_add]
          simp [Matrix.diagonal_apply, mul_sub, Unitization.inr_sub, Unitization.inr_mul]
    rw [hprod]
    calc ‖e (Matrix.finBlockDiag
            (Matrix.of fun i j ↦ ((Y i j - Y i j * c : D) : Unitization ℂ D)) 0)‖
        ≤ ∑ i : Fin N, ∑ j : Fin N, ‖((Y i j - Y i j * c : D) : Unitization ℂ D)‖ :=
          norm_finBlockDiag_zero_le_sum _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, δ := by
          gcongr with i _ j _; rw [Unitization.norm_inr]; exact hright i j
      _ = (N : ℝ) ^ 2 * δ := by simp [sq, mul_assoc]
  have hsq_eq : Real.sqrt ((N : ℝ) ^ 2 * (L * δ)) = (N : ℝ) * Real.sqrt (L * δ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg N)]
  have hsq1 : Real.sqrt (‖X‖ * ‖(1 - star M * M) * X‖) ≤ (N : ℝ) * Real.sqrt (L * δ) :=
    (Real.sqrt_le_sqrt ((mul_le_mul hX_le h1l (norm_nonneg _) hL0).trans_eq (by ring))).trans_eq
      hsq_eq
  have hsq2 : Real.sqrt (‖X * (1 - star M * M)‖ * ‖X‖) ≤ (N : ℝ) * Real.sqrt (L * δ) :=
    (Real.sqrt_le_sqrt ((mul_le_mul h1r hX_le (norm_nonneg _) (by positivity)).trans_eq
      (by ring))).trans_eq hsq_eq
  exact (norm_squareZeroUnitary_conj_sub_le hM2 hM1 hXM hMsX).trans (by linarith)

private lemma isStarProjection_conj_of_star_mul_self {R : Type*} [CStarAlgebra R]
    {u p : R} (hu : star u * u = 1) (hp : IsStarProjection p) :
    IsStarProjection (u * p * star u) := by
  refine ⟨?_, by simp [IsSelfAdjoint, mul_assoc, hp.2.star_eq]⟩
  change (u * p * star u) * (u * p * star u) = u * p * star u
  calc (u * p * star u) * (u * p * star u)
      = u * p * (star u * u) * p * star u := by noncomm_ring
    _ = u * (p * p) * star u := by rw [hu]; noncomm_ring
    _ = u * p * star u := by rw [hp.1.eq]

private lemma norm_le_one_of_isStarProjection {R : Type*} [CStarAlgebra R]
    {p : R} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.2.star_eq, hp.1.eq]
  nlinarith [norm_nonneg p]

private lemma norm_unitary_le_one {R : Type*} [CStarAlgebra R] (u : unitary R) :
    ‖(u : R)‖ ≤ 1 := by
  have h1 : ‖(1 : R)‖ ≤ 1 := norm_le_one_of_isStarProjection (.one R)
  have hsq : ‖(u : R)‖ * ‖(u : R)‖ ≤ 1 := by
    calc ‖(u : R)‖ * ‖(u : R)‖ = ‖star (u : R) * (u : R)‖ := by
          rw [CStarRing.norm_star_mul_self]
      _ = ‖(1 : R)‖ := by rw [(Unitary.mem_iff.mp u.2).1]
      _ ≤ 1 := h1
  nlinarith [norm_nonneg (u : R)]

private lemma norm_conj_sub_le_of_norm_le_one {R : Type*} [NonUnitalCStarAlgebra R]
    {u₁ u₂ q₁ q₂ : R} (hu₁ : ‖u₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1) (hq₁ : ‖q₁‖ ≤ 1) (hq₂ : ‖q₂‖ ≤ 1) :
    ‖u₁ * q₁ * star u₁ - u₂ * q₂ * star u₂‖ ≤ 2 * ‖u₁ - u₂‖ + ‖q₁ - q₂‖ := by
  have hid : u₁ * q₁ * star u₁ - u₂ * q₂ * star u₂ =
      (u₁ - u₂) * q₁ * star u₁ + u₂ * (q₁ - q₂) * star u₁ + u₂ * q₂ * star (u₁ - u₂) := by
    rw [star_sub]; noncomm_ring
  rw [hid]
  have hb1 : ‖(u₁ - u₂) * q₁ * star u₁‖ ≤ ‖u₁ - u₂‖ := by
    have hm1 := norm_mul_le ((u₁ - u₂) * q₁) (star u₁)
    have hm2 := norm_mul_le (u₁ - u₂) q₁
    rw [norm_star] at hm1
    have hq₁u₁ : ‖q₁‖ * ‖u₁‖ ≤ 1 := by nlinarith [norm_nonneg q₁, norm_nonneg u₁]
    nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg q₁, norm_nonneg u₁, norm_nonneg ((u₁ - u₂) * q₁)]
  have hb2 : ‖u₂ * (q₁ - q₂) * star u₁‖ ≤ ‖q₁ - q₂‖ := by
    have hm1 := norm_mul_le (u₂ * (q₁ - q₂)) (star u₁)
    have hm2 := norm_mul_le u₂ (q₁ - q₂)
    rw [norm_star] at hm1
    nlinarith [norm_nonneg u₂, norm_nonneg (q₁ - q₂), norm_nonneg u₁, norm_nonneg (u₂ * (q₁ - q₂))]
  have hb3 : ‖u₂ * q₂ * star (u₁ - u₂)‖ ≤ ‖u₁ - u₂‖ := by
    have hm1 := norm_mul_le (u₂ * q₂) (star (u₁ - u₂))
    have hm2 := norm_mul_le u₂ q₂
    rw [norm_star] at hm1
    have hu₂q₂ : ‖u₂ * q₂‖ ≤ 1 := hm2.trans (by nlinarith [norm_nonneg u₂, norm_nonneg q₂])
    nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (u₂ * q₂)]
  have ha1 := norm_add_le ((u₁ - u₂) * q₁ * star u₁ + u₂ * (q₁ - q₂) * star u₁)
    (u₂ * q₂ * star (u₁ - u₂))
  have ha2 := norm_add_le ((u₁ - u₂) * q₁ * star u₁) (u₂ * (q₁ - q₂) * star u₁)
  linarith

private lemma squareZeroUnitary_conj_padScalarMat {D : Type*} [NonUnitalCStarAlgebra D]
    {N m : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (v : Fin m → Unitization ℂ D)
    (hM2 : CStarMatrix.ofMatrix (rightIdealColMat N v) *
      CStarMatrix.ofMatrix (rightIdealColMat N v) = 0)
    (hM1 : ‖CStarMatrix.ofMatrix (rightIdealColMat N v)‖ ≤ 1) :
    let M := CStarMatrix.ofMatrix (rightIdealColMat N v)
    let S := CStarMatrix.ofMatrix (padScalarMat (R := Unitization ℂ D) m C)
    squareZeroUnitary M * S * star (squareZeroUnitary M) = S := by
  intro M S
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ D)
  obtain ⟨hc1, hc2⟩ := padScalarMat_commute_rightIdealColMat m C v
  refine squareZeroUnitary_conj_of_commute hM2 hM1 ?_ ?_
  · rw [commute_iff_eq]; change e _ * e _ = e _ * e _
    rw [← map_mul, ← map_mul, hc1.eq]
  · rw [commute_iff_eq]; change e _ * star (e _) = star (e _) * e _
    rw [← map_star, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, hc2.eq]

private lemma rightIdealColMat_conj_cstar {D : Type*} [NonUnitalCStarAlgebra D]
    {N m : ℕ} (v : Fin m → Unitization ℂ D) (Y : Matrix (Fin N) (Fin N) D) :
    let M := CStarMatrix.ofMatrix (rightIdealColMat N v)
    let X := CStarMatrix.ofMatrix (Matrix.finBlockDiag
      (Y.map (Unitization.inrNonUnitalStarAlgHom ℂ D))
      (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ D)))
    M * X * star M = CStarMatrix.ofMatrix (Matrix.finBlockDiag 0 (Matrix.of fun idx₁ idx₂ ↦
      v idx₁.divNat * (Y idx₁.modNat idx₂.modNat : Unitization ℂ D) *
        star (v idx₂.divNat))) := by
  intro M X
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ D)
  obtain ⟨_, _, hMXM⟩ :=
    rightIdealColMat_conj_topLeft N v (Y.map (Unitization.inrNonUnitalStarAlgHom ℂ D))
  change e _ * e _ * star (e _) = e _
  rw [← map_star, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, hMXM]
  rfl

private lemma finBlockDiag_unitary_one_props {D : Type*} [NonUnitalCStarAlgebra D]
    {N k : ℕ} {W P : Matrix (Fin N) (Fin N) (Unitization ℂ D)}
    {C : Matrix (Fin N) (Fin N) ℂ} {Z : Matrix (Fin N) (Fin N) D}
    {R : Matrix (Fin k) (Fin k) (Unitization ℂ D)}
    (hW_decomp : W = 1 + Z.map (Unitization.inrNonUnitalStarAlgHom ℂ D))
    (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) (hW_conj : W * P * Wᴴ = C.map (unitizationInl D)) :
    let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + k)) (A := Unitization ℂ D)
    let W_pad := e (Matrix.finBlockDiag W 1)
    W_pad = 1 + e (Matrix.finBlockDiag (Z.map (Unitization.inrNonUnitalStarAlgHom ℂ D)) 0) ∧
    (star W_pad * W_pad = 1 ∧ W_pad * star W_pad = 1) ∧
    W_pad * e (Matrix.finBlockDiag P R) * star W_pad =
      e (Matrix.finBlockDiag (C.map (unitizationInl D)) R) := by
  intro e W_pad
  let W_mat : Matrix (Fin (N + k)) (Fin (N + k)) (Unitization ℂ D) := Matrix.finBlockDiag W 1
  have h1 : W_pad =
      1 + e (Matrix.finBlockDiag (Z.map (Unitization.inrNonUnitalStarAlgHom ℂ D)) 0) := by
    change e W_mat = _; rw [← map_one e, ← map_add]; congr 1
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp [W_mat, hW_decomp, Matrix.one_apply]
    · have hne : Fin.castAdd k i₁ ≠ Fin.natAdd N j₂ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [W_mat, hne]
    · have hne : Fin.natAdd N i₂ ≠ Fin.castAdd k j₁ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [W_mat, hne]
    · simp [W_mat, Matrix.one_apply, Fin.natAdd_inj]
  have h1_block : Matrix.finBlockDiag (1 : Matrix (Fin N) (Fin N) (Unitization ℂ D))
      (1 : Matrix (Fin k) (Fin k) (Unitization ℂ D)) = 1 := by
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp [Matrix.one_apply, Fin.castAdd_inj]
    · have hne : Fin.castAdd k i₁ ≠ Fin.natAdd N j₂ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · have hne : Fin.natAdd N i₂ ≠ Fin.castAdd k j₁ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · simp [Matrix.one_apply, Fin.natAdd_inj]
  have hct : W_matᴴ = Matrix.finBlockDiag Wᴴ 1 := by
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [W_mat, Matrix.conjTranspose_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  refine ⟨h1, ⟨?_, ?_⟩, ?_⟩
  · change star (e W_mat) * e W_mat = 1
    rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hct, finBlockDiag_mul, hW1,
      Matrix.mul_one, h1_block, map_one]
  · change e W_mat * star (e W_mat) = 1
    rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hct, finBlockDiag_mul, hW2,
      Matrix.mul_one, h1_block, map_one]
  · change e W_mat * e _ * star (e W_mat) = e _
    rw [← map_star, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, hct,
      finBlockDiag_mul, finBlockDiag_mul, hW_conj, Matrix.one_mul, Matrix.mul_one]

end SandwichHelpers

/-! ### Section 2: Surjectivity and Projection-Lifting Reductions for `NonUnitalK0` -/

namespace NonUnitalK0
section LiftingReductions

/-- Surjectivity half of full-hereditary `NonUnitalK0` invariance: if $B \subseteq A$ is a
norm-closed full hereditary $C^*$-subalgebra, then `NonUnitalK0.map ι_B` is surjective. -/
theorem map_subtype_surjective_of_isHereditary_isFull {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull) :
    Function.Surjective (NonUnitalK0.map (NonUnitalStarSubalgebraClass.subtype B)) := by
  let ιB : B →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype B
  let φ : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap ιB
  have hφ_inj : Function.Injective φ := Unitization.starMap_injective Subtype.val_injective
  intro g
  obtain ⟨N, r, _, P₀, hP₀, hP₀_fst, hg_val⟩ := NonUnitalK0.exists_standard_rep g
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨0, ?_⟩; rw [map_zero]; apply NonUnitalK0.ext
    rw [val_zero, hg_val, eq_comm, sub_eq_zero]
    refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
    have heq : P₀ = (scalarProjComplex 0 r).map (unitizationInl A) := Matrix.ext fun i ↦ i.elim0
    subst heq; exact StarProjection.murrayVonNeumannEquiv_refl hP₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let C₀ := scalarProjComplex N r
  have hC₀ : IsStarProjection C₀ := isStarProjection_scalarProjComplex N r
  let Y : Matrix (Fin N) (Fin N) A := Matrix.of fun i j ↦ (P₀ i j).snd
  have hP₀_decomp : P₀ = C₀.map (unitizationInl A) +
      Y.map (Unitization.inrNonUnitalStarAlgHom ℂ A) :=
    Matrix.ext fun i j ↦ by
      have hfst : (P₀ i j).fst = C₀ i j := congrFun (congrFun hP₀_fst i) j
      simpa [Y, hfst] using (Unitization.inl_fst_add_inr_snd_eq (P₀ i j)).symm
  let L : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin N, ‖Y i j‖
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let δ : ℝ := 1 / (3600 * (N : ℝ) ^ 2 * L)
  have hδpos : 0 < δ := div_pos zero_lt_one (by positivity)
  obtain ⟨m, _, w, hw_mem, hw_norm, hw_left, hw_right⟩ :=
    exists_rightIdeal_sum_approx hB hfull (fun p : Fin N × Fin N ↦ Y p.1 p.2) hδpos
  have hbound := norm_rightIdealColMat_conj_sub_le w hw_norm.le Y hLpos.le hδpos.le
    (le_add_of_nonneg_left zero_le_one) (fun i j ↦ (hw_left (i, j)).le)
    (fun i j ↦ (hw_right (i, j)).le)
  let vA : Fin m → Unitization ℂ A := fun k ↦ (w k : Unitization ℂ A)
  let eA := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ A)
  let eB := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ B)
  let M : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A) :=
    eA (rightIdealColMat N vA)
  let X : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A) :=
    eA (Matrix.finBlockDiag (Y.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) 0)
  have hUX : ‖squareZeroUnitary M * X * star (squareZeroUnitary M) - M * X * star M‖ ≤ 1 / 20 := by
    refine hbound.2.2.trans ?_
    have hLδ : L * δ = (1 / (60 * (N : ℝ))) ^ 2 := by
      dsimp [δ]; field_simp [hNpos.ne', hLpos.ne']; norm_num
    rw [hLδ, Real.sqrt_sq (by positivity)]; field_simp [hNpos.ne']; norm_num
  let R_A := repBlockDiag m (C₀.map (unitizationInl A))
  have hS₀_A : IsStarProjection (C₀.map (unitizationInl A)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationInl A) hC₀
  have hR_A : IsStarProjection R_A := isStarProjection_repBlockDiag m hS₀_A
  let P_pad : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A) :=
    Matrix.finBlockDiag P₀ R_A
  have hP_pad : IsStarProjection P_pad :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP₀ hR_A
  let S_pad : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A) := padScalarMat m C₀
  have hS_pad_eq : S_pad = Matrix.finBlockDiag (C₀.map (unitizationInl A)) R_A := by
    simp [S_pad, padScalarMat_def, scalarStarAlgHom_unitization, R_A]
  have hS_pad : IsStarProjection S_pad := isStarProjection_padScalarMat m hC₀
  have hP_eq_SX : eA P_pad = eA S_pad + X := by
    rw [← map_add]; congr 1
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [P_pad, hS_pad_eq, hP₀_decomp]
  let U := squareZeroUnitary M
  have hU_unit1 : star U * U = 1 := (isUnitary_squareZeroUnitary hbound.1 hbound.2.1).1
  have hU_S : U * eA S_pad * star U = eA S_pad :=
    squareZeroUnitary_conj_padScalarMat C₀ vA hbound.1 hbound.2.1
  let Q_A := U * eA P_pad * star U
  have hQ_A : IsStarProjection Q_A :=
    isStarProjection_conj_of_star_mul_self hU_unit1 (hP_pad.map eA)
  let T_A := eA S_pad + M * X * star M
  have hX_sa : IsSelfAdjoint X := by
    rw [show X = eA P_pad - eA S_pad from eq_sub_of_add_eq' hP_eq_SX.symm]
    exact (hP_pad.map eA).2.sub (hS_pad.map eA).2
  have hT_A_sa : IsSelfAdjoint T_A :=
    (hS_pad.map eA).2.add (by simp [IsSelfAdjoint, mul_assoc, hX_sa.star_eq])
  have hQT_diff : ‖T_A - Q_A‖ ≤ 1 / 20 := by
    have hsub : T_A - Q_A = -(U * X * star U - M * X * star M) := by
      dsimp [T_A, Q_A]; rw [hP_eq_SX, mul_add, add_mul, hU_S]; abel
    rw [hsub, norm_neg]; exact hUX
  have hQ_A_norm : ‖Q_A‖ ≤ 1 := norm_le_one_of_isStarProjection hQ_A
  have hT_A_near : ‖T_A ^ 2 - T_A‖ < 1 / 4 := by
    have hT_norm : ‖T_A‖ ≤ 21 / 20 := by
      have h0 : ‖T_A‖ ≤ ‖Q_A‖ + ‖T_A - Q_A‖ := by
        simpa only [add_sub_cancel] using norm_add_le Q_A (T_A - Q_A)
      linarith
    have hid : T_A ^ 2 - T_A = (T_A - Q_A) * T_A + Q_A * (T_A - Q_A) - (T_A - Q_A) := by
      calc T_A ^ 2 - T_A = T_A * T_A - T_A - (Q_A * Q_A - Q_A) := by
            rw [sq, hQ_A.1.eq, sub_self, sub_zero]
        _ = (T_A - Q_A) * T_A + Q_A * (T_A - Q_A) - (T_A - Q_A) := by noncomm_ring
    rw [hid]
    have h1 := norm_sub_le ((T_A - Q_A) * T_A + Q_A * (T_A - Q_A)) (T_A - Q_A)
    have h2 := norm_add_le ((T_A - Q_A) * T_A) (Q_A * (T_A - Q_A))
    have h3 := norm_mul_le (T_A - Q_A) T_A
    have h4 := norm_mul_le Q_A (T_A - Q_A)
    nlinarith [norm_nonneg (T_A - Q_A), norm_nonneg T_A, norm_nonneg Q_A]
  let φ_mat := matrixMapStarAlgHom (N + m * N) φ
  have hφ_mat_inj : Function.Injective φ_mat := fun X₁ X₂ h ↦ CStarMatrix.ext fun i j ↦
    hφ_inj (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j)
  let N_B_mat : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) :=
    Matrix.finBlockDiag 0 (Matrix.of fun idx₁ idx₂ ↦
      ((⟨w idx₁.divNat * Y idx₁.modNat idx₂.modNat * star (w idx₂.divNat),
          hB.sandwich_mem_of_mem_associatedRightIdeal
            (hw_mem idx₁.divNat) (hw_mem idx₂.divNat) _⟩ : B) : Unitization ℂ B))
  let S_pad_B : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := padScalarMat m C₀
  have hS_pad_B : IsStarProjection S_pad_B := isStarProjection_padScalarMat m hC₀
  let T_B : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) :=
    eB (S_pad_B + N_B_mat)
  have hφ_TB : φ_mat T_B = T_A := by
    rw [show T_A = eA S_pad + M * X * star M from rfl,
      show M * X * star M = _ from rightIdealColMat_conj_cstar vA Y]
    change φ_mat T_B = eA S_pad + eA _; rw [← map_add]
    refine CStarMatrix.ext fun i j ↦ ?_
    change φ ((S_pad_B + N_B_mat) i j) = (S_pad + _) i j
    rw [Matrix.add_apply, Matrix.add_apply, map_add]
    have hsc := congrFun (congrFun (padScalarMat_map_starMap ιB m C₀) i) j
    simp only [Matrix.map_apply] at hsc
    rw [show S_pad_B i j = padScalarMat (R := Unitization ℂ B) m C₀ i j from rfl, hsc]; congr 1
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [N_B_mat, vA, φ, ιB, Unitization.inr_mul, Unitization.inr_star]
  have hT_B_sa : IsSelfAdjoint T_B := hφ_mat_inj (by rw [map_star, hφ_TB, hT_A_sa.star_eq])
  have hT_B_near : ‖T_B ^ 2 - T_B‖ < 1 / 4 := by
    have hn := NonUnitalStarAlgHom.norm_map φ_mat.toNonUnitalStarAlgHom hφ_mat_inj (T_B ^ 2 - T_B)
    change ‖φ_mat (T_B ^ 2 - T_B)‖ = _ at hn
    rwa [map_sub, map_pow, hφ_TB] at hn ▸ hT_A_near
  let Q_B_cs := nearProjection T_B
  let Q_B : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := eB.symm Q_B_cs
  have hQ_B : IsStarProjection Q_B := (isStarProjection_nearProjection T_B).map eB.symm
  have hQ_B_fst : Q_B.map (unitizationFst B) = padScalarMat (R := ℂ) m C₀ := by
    let fst_mat := matrixMapStarAlgHom (N + m * N) (unitizationFst B)
    have hmap_np : fst_mat Q_B_cs = nearProjection (fst_mat T_B) :=
      map_nearProjection fst_mat hT_B_sa hT_B_near
    have hfst_TB : fst_mat T_B = CStarMatrix.ofMatrix (padScalarMat (R := ℂ) m C₀) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change unitizationFst B ((S_pad_B + N_B_mat) i j) = _
      rw [Matrix.add_apply, map_add]
      have hsc := congrFun (congrFun (padScalarMat_map_fst (D := B) m C₀) i) j
      simp only [Matrix.map_apply] at hsc
      have hn0 : unitizationFst B (N_B_mat i j) = 0 := by
        refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;> simp [N_B_mat]
      rw [show S_pad_B i j = padScalarMat (R := Unitization ℂ B) m C₀ i j from rfl,
        hsc, hn0, add_zero]; rfl
    have hproj_C : IsStarProjection (CStarMatrix.ofMatrix (padScalarMat (R := ℂ) m C₀)) :=
      (isStarProjection_padScalarMat (R := ℂ) m hC₀).map
        (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := ℂ))
    rw [hfst_TB, nearProjection_eq_self_of_isStarProjection hproj_C] at hmap_np
    exact Matrix.ext fun i j ↦
      congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hmap_np) i) j
  let x₀ : NonUnitalK0 B :=
    ⟨StarProjection.k0OfProj Q_B hQ_B - StarProjection.k0OfProj S_pad_B hS_pad_B, by
      change StarProjection.OrderedK0.map (unitizationFst B) _ = 0
      rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj,
        sub_eq_zero]
      refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
      rw [hQ_B_fst, padScalarMat_map_fst]
      exact StarProjection.murrayVonNeumannEquiv_refl
        (isStarProjection_padScalarMat (R := ℂ) m hC₀)⟩
  refine ⟨x₀, NonUnitalK0.ext ?_⟩
  rw [val_map, show x₀.val = StarProjection.k0OfProj Q_B hQ_B -
      StarProjection.k0OfProj S_pad_B hS_pad_B from rfl,
    map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
  have hQB_map_cs : CStarMatrix.ofMatrix (Q_B.map φ) = nearProjection T_A :=
    (CStarMatrix.ext fun _ _ ↦ rfl).trans
      (by rw [← hφ_TB]; exact map_nearProjection φ_mat hT_B_sa hT_B_near)
  have hdist_QA : ‖CStarMatrix.ofMatrix (Q_B.map φ) - CStarMatrix.ofMatrix (eA.symm Q_A)‖ < 1 := by
    rw [hQB_map_cs, show CStarMatrix.ofMatrix (eA.symm Q_A) = Q_A from eA.apply_symm_apply Q_A]
    have hnp := norm_nearProjection_sub_le hT_A_sa hT_A_near
    have htri := norm_sub_le_norm_sub_add_norm_sub (nearProjection T_A) T_A Q_A
    linarith
  have hQB_φ_proj : IsStarProjection (Q_B.map φ) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix φ hQ_B
  have hk0_QB : StarProjection.k0OfProj (Q_B.map φ) hQB_φ_proj =
      StarProjection.k0OfProj P_pad hP_pad := by
    rw [k0OfProj_eq_of_norm_sub_lt_one hQB_φ_proj (hQ_A.map eA.symm) hdist_QA]
    have hU_mat_eq : eA.symm Q_A = (eA.symm U) * P_pad * (eA.symm U)ᴴ := by
      rw [← Matrix.star_eq_conjTranspose]; simp [Q_A, map_mul, map_star]
    have hU_mat1 : (eA.symm U)ᴴ * (eA.symm U) = 1 := by
      rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul, hU_unit1, map_one]
    refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
    simpa only [hU_mat_eq] using mvN_of_unitary_conj hU_mat1 hP_pad
  have hk0_SB : StarProjection.k0OfProj (S_pad_B.map φ)
      (StarProjection.MatrixProjection.isStarProjection_map_matrix φ hS_pad_B) =
      StarProjection.k0OfProj S_pad hS_pad := by
    refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
    rw [show S_pad_B.map φ = S_pad from padScalarMat_map_starMap ιB m C₀]
    exact StarProjection.murrayVonNeumannEquiv_refl hS_pad
  rw [hk0_QB, hk0_SB, hg_val]
  have hSpad_k0 : StarProjection.k0OfProj S_pad hS_pad =
      StarProjection.k0OfProj (Matrix.finBlockDiag (C₀.map (unitizationInl A)) R_A)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS₀_A hR_A) := by
    refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
    rw [hS_pad_eq]
    exact StarProjection.murrayVonNeumannEquiv_refl
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS₀_A hR_A)
  rw [hSpad_k0]
  exact k0OfProj_finBlockDiag_sub_cancel hP₀ hS₀_A hR_A

private lemma rightIdeal_sandwich_Q_dist {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)] (hB : B.IsHereditary)
    {N m : ℕ} {C₀ : Matrix (Fin N) (Fin N) ℂ}
    {P_B : Matrix (Fin N) (Fin N) (Unitization ℂ B)}
    {Y_B : Matrix (Fin N) (Fin N) B}
    (hPB_decomp : P_B = C₀.map (unitizationInl B) +
      Y_B.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
    {e₀ : B} (he₀_sa : star (e₀ : A) = (e₀ : A))
    (he₀_diff : (∑ i : Fin N, ∑ j : Fin N,
      ‖(e₀ : A) * (Y_B i j : A) * (e₀ : A) - (Y_B i j : A)‖) ≤ 1 / 300)
    (w : Fin m → A) (hw_mem : ∀ k, w k ∈ hB.associatedRightIdeal)
    (hbnd_YB :
      let vB : Fin m → Unitization ℂ B :=
        fun k ↦ (⟨w k * (e₀ : A),
          mul_mem_of_mem_associatedRightIdeal_of_mem hB (hw_mem k) e₀.2⟩ : B)
      let M_B := CStarMatrix.ofMatrix (rightIdealColMat N vB)
      let X_YB := CStarMatrix.ofMatrix (Matrix.finBlockDiag
        (Y_B.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
        (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ B)))
      M_B * M_B = 0 ∧ ‖M_B‖ ≤ 1 ∧
        ‖squareZeroUnitary M_B * X_YB * star (squareZeroUnitary M_B) - M_B * X_YB * star M_B‖ ≤
          1 / 300)
    (hbnd_YA :
      let vA : Fin m → Unitization ℂ A := fun k ↦ (w k : Unitization ℂ A)
      let M_A := CStarMatrix.ofMatrix (rightIdealColMat N vA)
      let X_YA := CStarMatrix.ofMatrix (Matrix.finBlockDiag
        ((Y_B.map (NonUnitalStarSubalgebraClass.subtype B)).map
          (Unitization.inrNonUnitalStarAlgHom ℂ A))
        (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
      M_A * M_A = 0 ∧ ‖M_A‖ ≤ 1 ∧
        ‖squareZeroUnitary M_A * X_YA * star (squareZeroUnitary M_A) - M_A * X_YA * star M_A‖ ≤
          1 / 300) :
    let ιB : B →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype B
    let φ : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap ιB
    let φ_mat := matrixMapStarAlgHom (N + m * N) φ
    let eB := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ B)
    let eA := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ A)
    let vB : Fin m → Unitization ℂ B :=
      fun k ↦ ((⟨w k * (e₀ : A),
        mul_mem_of_mem_associatedRightIdeal_of_mem hB (hw_mem k) e₀.2⟩ : B) : Unitization ℂ B)
    let vA : Fin m → Unitization ℂ A := fun k ↦ (w k : Unitization ℂ A)
    let U_B := squareZeroUnitary (CStarMatrix.ofMatrix (rightIdealColMat N vB))
    let U_A := squareZeroUnitary (CStarMatrix.ofMatrix (rightIdealColMat N vA))
    let R_B := repBlockDiag m (C₀.map (unitizationInl B))
    let R_A := repBlockDiag m (C₀.map (unitizationInl A))
    ‖φ_mat (U_B * eB (Matrix.finBlockDiag P_B R_B) * star U_B) -
      U_A * eA (Matrix.finBlockDiag (P_B.map φ) R_A) * star U_A‖ ≤ 1 / 100 := by
  intro ιB φ φ_mat eB eA vB vA U_B U_A R_B R_A
  have hφ_inj : Function.Injective φ := Unitization.starMap_injective Subtype.val_injective
  have hφ_mat_inj : Function.Injective φ_mat := fun X₁ X₂ h ↦ CStarMatrix.ext fun i j ↦
    hφ_inj (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j)
  have hφ_norm (X : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B)) :
      ‖φ_mat X‖ = ‖X‖ :=
    NonUnitalStarAlgHom.norm_map φ_mat.toNonUnitalStarAlgHom hφ_mat_inj X
  let Y_A : Matrix (Fin N) (Fin N) A := Y_B.map ιB
  have hPA_decomp : P_B.map φ = C₀.map (unitizationInl A) +
      Y_A.map (Unitization.inrNonUnitalStarAlgHom ℂ A) :=
    Matrix.ext fun i j ↦ by
      have h := congrArg φ (congrFun (congrFun hPB_decomp i) j)
      simpa [Y_A, φ, map_add, Unitization.starMap_inl, Unitization.starMap_inr,
        Unitization.algebraMap_eq_inl] using h
  let M_B := CStarMatrix.ofMatrix (rightIdealColMat N vB)
  let M_A := CStarMatrix.ofMatrix (rightIdealColMat N vA)
  let X_YB := CStarMatrix.ofMatrix (Matrix.finBlockDiag
    (Y_B.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
    (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ B)))
  let X_YA := CStarMatrix.ofMatrix (Matrix.finBlockDiag
    (Y_A.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
    (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
  let S_pad_B : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := padScalarMat m C₀
  let S_pad_A : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A) := padScalarMat m C₀
  have hS_pad_B_eq : S_pad_B = Matrix.finBlockDiag (C₀.map (unitizationInl B)) R_B := by
    simp [S_pad_B, padScalarMat_def, scalarStarAlgHom_unitization, R_B]
  have hS_pad_A_eq : S_pad_A = Matrix.finBlockDiag (C₀.map (unitizationInl A)) R_A := by
    simp [S_pad_A, padScalarMat_def, scalarStarAlgHom_unitization, R_A]
  have hφ_Spad : φ_mat (eB S_pad_B) = eA S_pad_A :=
    CStarMatrix.ext fun i j ↦ congrFun (congrFun (padScalarMat_map_starMap ιB m C₀) i) j
  have hPB_eq_SX : eB (Matrix.finBlockDiag P_B R_B) = eB S_pad_B + X_YB := by
    change eB _ = eB S_pad_B + eB _; rw [← map_add]; congr 1
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [hS_pad_B_eq, hPB_decomp]
  have hPA_eq_SX : eA (Matrix.finBlockDiag (P_B.map φ) R_A) = eA S_pad_A + X_YA := by
    change eA _ = eA S_pad_A + eA _; rw [← map_add]; congr 1
    refine Matrix.ext fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [hS_pad_A_eq, hPA_decomp]
  have hUB_S : U_B * eB S_pad_B * star U_B = eB S_pad_B :=
    squareZeroUnitary_conj_padScalarMat C₀ vB hbnd_YB.1 hbnd_YB.2.1
  have hUA_S : U_A * eA S_pad_A * star U_A = eA S_pad_A :=
    squareZeroUnitary_conj_padScalarMat C₀ vA hbnd_YA.1 hbnd_YA.2.1
  let Y_e : Matrix (Fin N) (Fin N) A := Matrix.of fun i j ↦ (e₀ : A) * Y_A i j * (e₀ : A)
  let X_Ye := CStarMatrix.ofMatrix (Matrix.finBlockDiag
    (Y_e.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
    (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
  have hφ_MB : φ_mat (M_B * X_YB * star M_B) = M_A * X_Ye * star M_A := by
    rw [rightIdealColMat_conj_cstar vB Y_B, rightIdealColMat_conj_cstar vA Y_e]
    refine CStarMatrix.ext fun i j ↦ ?_
    change φ ((Matrix.finBlockDiag (0 : Matrix (Fin N) (Fin N) (Unitization ℂ B))
        (Matrix.of fun idx₁ idx₂ ↦ vB idx₁.divNat *
          (Y_B idx₁.modNat idx₂.modNat : Unitization ℂ B) * star (vB idx₂.divNat))) i j) =
      (Matrix.finBlockDiag (0 : Matrix (Fin N) (Fin N) (Unitization ℂ A))
        (Matrix.of fun idx₁ idx₂ ↦ vA idx₁.divNat *
          (Y_e idx₁.modNat idx₂.modNat : Unitization ℂ A) * star (vA idx₂.divNat))) i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp
    · simp
    · simp
    · simp only [Matrix.finBlockDiag_natAdd_natAdd, Matrix.of_apply, vB, vA, Y_e, Y_A]
      rw [map_mul, map_mul, map_star]
      simp only [φ, ιB, Unitization.starMap_inr, NonUnitalStarSubalgebraClass.coe_subtype,
        star_mul, Unitization.inr_mul, mul_assoc]
      rw [← Unitization.inr_star, he₀_sa]
      simp [Matrix.map_apply]
  have hmid : ‖M_A * X_Ye * star M_A - M_A * X_YA * star M_A‖ ≤ 1 / 300 := by
    have hid : M_A * X_Ye * star M_A - M_A * X_YA * star M_A =
        M_A * (X_Ye - X_YA) * star M_A := by noncomm_ring
    have hX_diff : X_Ye - X_YA = eA (Matrix.finBlockDiag
        (Matrix.of fun i j ↦ ((Y_e i j - Y_A i j : A) : Unitization ℂ A))
        (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A))) := by
      change eA _ - eA _ = eA _; rw [← map_sub]; congr 1
      refine Matrix.ext fun i j ↦
        Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
        simp [Unitization.inr_sub]
    have hXY_norm : ‖X_Ye - X_YA‖ ≤ 1 / 300 := by
      rw [hX_diff]
      refine (norm_finBlockDiag_zero_le_sum _).trans (le_trans ?_ he₀_diff)
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Matrix.of_apply, Unitization.norm_inr]
      exact le_rfl
    rw [hid]
    have hm1 := norm_mul_le (M_A * (X_Ye - X_YA)) (star M_A)
    have hm2 := norm_mul_le M_A (X_Ye - X_YA)
    rw [norm_star] at hm1
    nlinarith [norm_nonneg M_A, norm_nonneg (X_Ye - X_YA), norm_nonneg (M_A * (X_Ye - X_YA)),
      hbnd_YA.2.1]
  have hQB_exp : U_B * eB (Matrix.finBlockDiag P_B R_B) * star U_B =
      eB S_pad_B + M_B * X_YB * star M_B +
      (U_B * X_YB * star U_B - M_B * X_YB * star M_B) := by
    rw [hPB_eq_SX, mul_add, add_mul, hUB_S]; abel
  have hQA_exp : U_A * eA (Matrix.finBlockDiag (P_B.map φ) R_A) * star U_A =
      eA S_pad_A + M_A * X_YA * star M_A +
      (U_A * X_YA * star U_A - M_A * X_YA * star M_A) := by
    rw [hPA_eq_SX, mul_add, add_mul, hUA_S]; abel
  have hdiff : φ_mat (U_B * eB (Matrix.finBlockDiag P_B R_B) * star U_B) -
      U_A * eA (Matrix.finBlockDiag (P_B.map φ) R_A) * star U_A =
      φ_mat (U_B * X_YB * star U_B - M_B * X_YB * star M_B) +
      (M_A * X_Ye * star M_A - M_A * X_YA * star M_A) -
      (U_A * X_YA * star U_A - M_A * X_YA * star M_A) := by
    rw [hQB_exp, hQA_exp, map_add, map_add, hφ_Spad, hφ_MB]; abel
  rw [hdiff]
  have ha1 := norm_sub_le (φ_mat (U_B * X_YB * star U_B - M_B * X_YB * star M_B) +
    (M_A * X_Ye * star M_A - M_A * X_YA * star M_A))
    (U_A * X_YA * star U_A - M_A * X_YA * star M_A)
  have ha2 := norm_add_le (φ_mat (U_B * X_YB * star U_B - M_B * X_YB * star M_B))
    (M_A * X_Ye * star M_A - M_A * X_YA * star M_A)
  rw [hφ_norm] at ha2
  have herr_YB : ‖U_B * X_YB * star U_B - M_B * X_YB * star M_B‖ ≤ 1 / 300 := hbnd_YB.2.2
  have herr_YA : ‖U_A * X_YA * star U_A - M_A * X_YA * star M_A‖ ≤ 1 / 300 := hbnd_YA.2.2
  linarith

/-- Polar-unitary lifting step for full-hereditary `NonUnitalK0` injectivity: once right-ideal
tuples $w$ in $A$ and $b = w e_0$ in $B$ satisfy the $1/300$ block-column sandwich bounds on $Y_B$,
$Y_A$, and $Z$, the projection $P_B$ represents the same class in `OrderedK0 (Unitization ℂ B)` as
$C_0$. -/
theorem k0OfProj_eq_of_rightIdeal_sandwich {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)] (hB : B.IsHereditary)
    {N m : ℕ} {C₀ : Matrix (Fin N) (Fin N) ℂ} (hC₀ : IsStarProjection C₀)
    {P_B : Matrix (Fin N) (Fin N) (Unitization ℂ B)} (hP_B : IsStarProjection P_B)
    {W : Matrix (Fin N) (Fin N) (Unitization ℂ A)}
    {Y_B : Matrix (Fin N) (Fin N) B} {Z : Matrix (Fin N) (Fin N) A}
    (hPB_decomp : P_B = C₀.map (unitizationInl B) +
      Y_B.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
    (hW_decomp : W = 1 + Z.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
    (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (hW_conj : W * P_B.map (Unitization.starMap (NonUnitalStarSubalgebraClass.subtype B)) * Wᴴ =
      C₀.map (unitizationInl A))
    {e₀ : B} (he₀_sa : star (e₀ : A) = (e₀ : A))
    (he₀_diff : (∑ i : Fin N, ∑ j : Fin N,
      ‖(e₀ : A) * (Y_B i j : A) * (e₀ : A) - (Y_B i j : A)‖) ≤ 1 / 300)
    (w : Fin m → A) (hw_mem : ∀ k, w k ∈ hB.associatedRightIdeal)
    (hbnd_YB :
      let vB : Fin m → Unitization ℂ B :=
        fun k ↦ (⟨w k * (e₀ : A),
          mul_mem_of_mem_associatedRightIdeal_of_mem hB (hw_mem k) e₀.2⟩ : B)
      let M_B := CStarMatrix.ofMatrix (rightIdealColMat N vB)
      let X_YB := CStarMatrix.ofMatrix (Matrix.finBlockDiag
        (Y_B.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
        (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ B)))
      M_B * M_B = 0 ∧ ‖M_B‖ ≤ 1 ∧
        ‖squareZeroUnitary M_B * X_YB * star (squareZeroUnitary M_B) - M_B * X_YB * star M_B‖ ≤
          1 / 300)
    (hbnd_YA :
      let vA : Fin m → Unitization ℂ A := fun k ↦ (w k : Unitization ℂ A)
      let M_A := CStarMatrix.ofMatrix (rightIdealColMat N vA)
      let X_YA := CStarMatrix.ofMatrix (Matrix.finBlockDiag
        ((Y_B.map (NonUnitalStarSubalgebraClass.subtype B)).map
          (Unitization.inrNonUnitalStarAlgHom ℂ A))
        (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
      M_A * M_A = 0 ∧ ‖M_A‖ ≤ 1 ∧
        ‖squareZeroUnitary M_A * X_YA * star (squareZeroUnitary M_A) - M_A * X_YA * star M_A‖ ≤
          1 / 300)
    (herr_Z :
      let vA : Fin m → Unitization ℂ A := fun k ↦ (w k : Unitization ℂ A)
      let M_A := CStarMatrix.ofMatrix (rightIdealColMat N vA)
      let X_Z := CStarMatrix.ofMatrix (Matrix.finBlockDiag
        (Z.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
        (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
      ‖squareZeroUnitary M_A * X_Z * star (squareZeroUnitary M_A) - M_A * X_Z * star M_A‖ ≤
        1 / 300) :
    StarProjection.k0OfProj P_B hP_B =
      StarProjection.k0OfProj (C₀.map (unitizationInl B))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationInl B) hC₀) := by
  let ιB : B →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype B
  let φ : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap ιB
  have hφ_inj : Function.Injective φ := Unitization.starMap_injective Subtype.val_injective
  have hC₀_B : IsStarProjection (C₀.map (unitizationInl B)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationInl B) hC₀
  have hC₀_A : IsStarProjection (C₀.map (unitizationInl A)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationInl A) hC₀
  let eB := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ B)
  let eA := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := Unitization ℂ A)
  let φ_mat := matrixMapStarAlgHom (N + m * N) φ
  have hφ_mat_inj : Function.Injective φ_mat := fun X₁ X₂ h ↦ CStarMatrix.ext fun i j ↦
    hφ_inj (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j)
  have hφ_norm (X : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B)) :
      ‖φ_mat X‖ = ‖X‖ :=
    NonUnitalStarAlgHom.norm_map φ_mat.toNonUnitalStarAlgHom hφ_mat_inj X
  let b : Fin m → B := fun k ↦
    ⟨w k * (e₀ : A), mul_mem_of_mem_associatedRightIdeal_of_mem hB (hw_mem k) e₀.2⟩
  let vB : Fin m → Unitization ℂ B := fun k ↦ (b k : Unitization ℂ B)
  let vA : Fin m → Unitization ℂ A := fun k ↦ (w k : Unitization ℂ A)
  let M_B := CStarMatrix.ofMatrix (rightIdealColMat N vB)
  let M_A := CStarMatrix.ofMatrix (rightIdealColMat N vA)
  let U_B := squareZeroUnitary M_B
  let U_A := squareZeroUnitary M_A
  have hUB_unit := isUnitary_squareZeroUnitary hbnd_YB.1 hbnd_YB.2.1
  have hUA_unit := isUnitary_squareZeroUnitary hbnd_YA.1 hbnd_YA.2.1
  let X_Z := CStarMatrix.ofMatrix (Matrix.finBlockDiag
    (Z.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
    (0 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
  let R_B := repBlockDiag m (C₀.map (unitizationInl B))
  let R_A := repBlockDiag m (C₀.map (unitizationInl A))
  have hR_B : IsStarProjection R_B := isStarProjection_repBlockDiag m hC₀_B
  have hR_A : IsStarProjection R_A := isStarProjection_repBlockDiag m hC₀_A
  let P_pad_B := Matrix.finBlockDiag P_B R_B
  let P_pad_A := Matrix.finBlockDiag (P_B.map φ) R_A
  have hP_pad_B : IsStarProjection P_pad_B :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP_B hR_B
  have hP_pad_A : IsStarProjection P_pad_A :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_map_matrix φ hP_B) hR_A
  let S_pad_B : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := padScalarMat m C₀
  let S_pad_A : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A) := padScalarMat m C₀
  have hS_pad_B : IsStarProjection S_pad_B := isStarProjection_padScalarMat m hC₀
  have hS_pad_B_eq : S_pad_B = Matrix.finBlockDiag (C₀.map (unitizationInl B)) R_B := by
    simp [S_pad_B, padScalarMat_def, scalarStarAlgHom_unitization, R_B]
  have hS_pad_A_eq : S_pad_A = Matrix.finBlockDiag (C₀.map (unitizationInl A)) R_A := by
    simp [S_pad_A, padScalarMat_def, scalarStarAlgHom_unitization, R_A]
  have hφ_Spad : φ_mat (eB S_pad_B) = eA S_pad_A :=
    CStarMatrix.ext fun i j ↦ congrFun (congrFun (padScalarMat_map_starMap ιB m C₀) i) j
  have hUA_S : U_A * eA S_pad_A * star U_A = eA S_pad_A :=
    squareZeroUnitary_conj_padScalarMat C₀ vA hbnd_YA.1 hbnd_YA.2.1
  let Q_B_cs := U_B * eB P_pad_B * star U_B
  let Q_A_cs := U_A * eA P_pad_A * star U_A
  have hQ_dist : ‖φ_mat Q_B_cs - Q_A_cs‖ ≤ 1 / 100 :=
    rightIdeal_sandwich_Q_dist hB hPB_decomp he₀_sa he₀_diff w hw_mem hbnd_YB hbnd_YA
  obtain ⟨hW_pad_eq, hW_pad_unit, hW_pad_conj'⟩ :=
    finBlockDiag_unitary_one_props (R := R_A) hW_decomp hW1 hW2 hW_conj
  let W_pad := eA (Matrix.finBlockDiag W
    (1 : Matrix (Fin (m * N)) (Fin (m * N)) (Unitization ℂ A)))
  have hW_pad_conj : W_pad * eA P_pad_A * star W_pad = eA S_pad_A := by
    simpa only [← hS_pad_A_eq] using hW_pad_conj'
  let u_tar : unitary (CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A)) :=
    ⟨U_A * W_pad * star U_A, Unitary.mem_iff.mpr ⟨by
      calc star (U_A * W_pad * star U_A) * (U_A * W_pad * star U_A)
          = U_A * (star W_pad * ((star U_A * U_A) * W_pad)) * star U_A := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 1 := by rw [hUA_unit.1, one_mul, hW_pad_unit.1, mul_one, hUA_unit.2], by
      calc (U_A * W_pad * star U_A) * star (U_A * W_pad * star U_A)
          = U_A * (W_pad * ((star U_A * U_A) * star W_pad)) * star U_A := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 1 := by rw [hUA_unit.1, one_mul, hW_pad_unit.2, mul_one, hUA_unit.2]⟩⟩
  have hutar_conj : (u_tar : _) * Q_A_cs * star (u_tar : _) = eA S_pad_A := by
    calc (U_A * W_pad * star U_A) * (U_A * eA P_pad_A * star U_A) *
            star (U_A * W_pad * star U_A)
        = U_A * ((W_pad * (star U_A * U_A)) * eA P_pad_A *
            ((star U_A * U_A) * star W_pad)) * star U_A := by
          simp only [star_mul, star_star, mul_assoc]
      _ = U_A * eA S_pad_A * star U_A := by
          rw [hUA_unit.1, mul_one, one_mul, hW_pad_conj]
      _ = eA S_pad_A := hUA_S
  let Z_B_mat : Matrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) :=
    Matrix.finBlockDiag (0 : Matrix (Fin N) (Fin N) (Unitization ℂ B)) (Matrix.of fun idx₁ idx₂ ↦
      ((⟨w idx₁.divNat * Z idx₁.modNat idx₂.modNat * star (w idx₂.divNat),
          hB.sandwich_mem_of_mem_associatedRightIdeal
            (hw_mem idx₁.divNat) (hw_mem idx₂.divNat) _⟩ : B) : Unitization ℂ B))
  let V_B : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := 1 + eB Z_B_mat
  have hφ_VB : φ_mat V_B = 1 + M_A * X_Z * star M_A := by
    rw [map_add, map_one, rightIdealColMat_conj_cstar vA Z]; congr 1
    refine CStarMatrix.ext fun i j ↦ ?_
    change φ (Z_B_mat i j) = Matrix.finBlockDiag
      (0 : Matrix (Fin N) (Fin N) (Unitization ℂ A))
      (Matrix.of fun idx₁ idx₂ ↦ vA idx₁.divNat *
        (Z idx₁.modNat idx₂.modNat : Unitization ℂ A) * star (vA idx₂.divNat)) i j
    rw [← Matrix.map_apply (M := Z_B_mat) (f := φ),
      show Z_B_mat.map φ = Matrix.finBlockDiag _ _ from finBlockDiag_map _ _ φ (map_zero _)]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp
    · simp
    · simp
    · simp only [Matrix.finBlockDiag_natAdd_natAdd, Matrix.map_apply, Matrix.of_apply]
      simp [φ, ιB, vA]
  have hVB_close_le : ‖φ_mat V_B - (u_tar : _)‖ ≤ 1 / 300 := by
    have hW_pad_eq' : W_pad = 1 + X_Z := hW_pad_eq
    have hdiff : φ_mat V_B - (u_tar : _) = -(U_A * X_Z * star U_A - M_A * X_Z * star M_A) := by
      change φ_mat V_B - (U_A * W_pad * star U_A) = _
      rw [hφ_VB, hW_pad_eq', mul_add, add_mul, mul_one, hUA_unit.2]; abel
    rw [hdiff, norm_neg]; exact herr_Z
  have hVB_close : ‖φ_mat V_B - (u_tar : _)‖ < 1 / 4 := hVB_close_le.trans_lt (by norm_num)
  obtain ⟨hφV1', hφV2'⟩ := norm_star_mul_sub_one_lt_of_close_unitary (φ_mat V_B) u_tar hVB_close
  have hφV1 : ‖star (φ_mat V_B) * φ_mat V_B - 1‖ < 1 := hφV1'.trans (by norm_num)
  have hφV2 : ‖φ_mat V_B * star (φ_mat V_B) - 1‖ < 1 := hφV2'.trans (by norm_num)
  have hV1 : ‖star V_B * V_B - 1‖ < 1 := by
    rw [← hφ_norm, map_sub, map_one, map_mul, map_star]; exact hφV1
  have hV2 : ‖V_B * star V_B - 1‖ < 1 := by
    rw [← hφ_norm, map_sub, map_one, map_mul, map_star]; exact hφV2
  obtain ⟨w_B, hw_dist⟩ :
      ∃ w_B : unitary (CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B)),
        ‖φ_mat (w_B : _) - (u_tar : _)‖ ≤ 1 / 60 := by
    refine ⟨polarUnitary V_B hV1 hV2, ?_⟩
    have hmap : φ_mat (polarUnitary V_B hV1 hV2 : _) = (polarUnitary (φ_mat V_B) hφV1 hφV2 : _) :=
      congrArg Subtype.val (map_polarUnitary φ_mat V_B hV1 hV2 hφV1 hφV2)
    rw [hmap]
    exact (norm_polarUnitary_sub_le (φ_mat V_B) u_tar hVB_close hφV1 hφV2).trans (by linarith)
  let w_B_val : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := w_B.1
  let U_tot : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ B) := w_B_val * U_B
  have hwb1 : star w_B_val * w_B_val = 1 := (Unitary.mem_iff.mp w_B.2).1
  have hUtot_unit1 : star U_tot * U_tot = 1 := by
    calc star (w_B_val * U_B) * (w_B_val * U_B)
        = star U_B * (star w_B_val * w_B_val) * U_B := by simp only [star_mul, mul_assoc]
      _ = 1 := by rw [hwb1, mul_one, hUB_unit.1]
  let Q_B'_cs := U_tot * eB P_pad_B * star U_tot
  have hQB'_proj : IsStarProjection Q_B'_cs :=
    isStarProjection_conj_of_star_mul_self hUtot_unit1 (hP_pad_B.map eB)
  have hQB'_dist : ‖Q_B'_cs - eB S_pad_B‖ < 1 := by
    rw [← hφ_norm, map_sub, hφ_Spad, ← hutar_conj, Unitary.coe_star]
    have hQB'_eq : φ_mat Q_B'_cs = φ_mat w_B_val * φ_mat Q_B_cs * star (φ_mat w_B_val) := by
      dsimp [Q_B'_cs, U_tot, Q_B_cs]; simp [map_mul, map_star, mul_assoc]
    rw [hQB'_eq]
    have hu₁ : ‖φ_mat w_B_val‖ ≤ 1 := (hφ_norm w_B_val).trans_le (norm_unitary_le_one w_B)
    have hu₂ : ‖(u_tar : CStarMatrix (Fin (N + m * N)) (Fin (N + m * N)) (Unitization ℂ A))‖ ≤ 1 :=
      norm_unitary_le_one u_tar
    have hq₁ : ‖φ_mat Q_B_cs‖ ≤ 1 := norm_le_one_of_isStarProjection
      ((isStarProjection_conj_of_star_mul_self hUB_unit.1 (hP_pad_B.map eB)).map
        φ_mat.toNonUnitalStarAlgHom)
    have hq₂ : ‖Q_A_cs‖ ≤ 1 := norm_le_one_of_isStarProjection
      (isStarProjection_conj_of_star_mul_self hUA_unit.1 (hP_pad_A.map eA))
    have hbound := norm_conj_sub_le_of_norm_le_one hu₁ hu₂ hq₁ hq₂
    have hsum : 2 * ‖φ_mat w_B_val - (u_tar : _)‖ + ‖φ_mat Q_B_cs - Q_A_cs‖ < 1 := by
      calc 2 * ‖φ_mat w_B_val - (u_tar : _)‖ + ‖φ_mat Q_B_cs - Q_A_cs‖
          ≤ 2 * (1 / 60) + 1 / 100 :=
            add_le_add (mul_le_mul_of_nonneg_left hw_dist (by norm_num)) hQ_dist
        _ < 1 := by norm_num
    exact hbound.trans_lt hsum
  have hQB'_mat_proj : IsStarProjection (eB.symm Q_B'_cs) := hQB'_proj.map eB.symm
  have hk0_pad : StarProjection.k0OfProj P_pad_B hP_pad_B =
      StarProjection.k0OfProj (Matrix.finBlockDiag (C₀.map (unitizationInl B)) R_B)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hC₀_B hR_B) := by
    have h1 : StarProjection.k0OfProj (eB.symm Q_B'_cs) hQB'_mat_proj =
        StarProjection.k0OfProj S_pad_B hS_pad_B := by
      refine k0OfProj_eq_of_norm_sub_lt_one hQB'_mat_proj hS_pad_B ?_
      change ‖eB (eB.symm Q_B'_cs) - eB S_pad_B‖ < 1
      rw [eB.apply_symm_apply]
      exact hQB'_dist
    have h2 : StarProjection.k0OfProj P_pad_B hP_pad_B =
        StarProjection.k0OfProj (eB.symm Q_B'_cs) hQB'_mat_proj := by
      have hmat_eq : eB.symm Q_B'_cs = (eB.symm U_tot) * P_pad_B * (eB.symm U_tot)ᴴ := by
        rw [← Matrix.star_eq_conjTranspose]; simp [Q_B'_cs, map_mul, map_star]
      have hmat1 : (eB.symm U_tot)ᴴ * (eB.symm U_tot) = 1 := by
        rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul, hUtot_unit1, map_one]
      refine (StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_).symm
      simpa only [hmat_eq] using mvN_of_unitary_conj hmat1 hP_pad_B
    refine (h2.trans h1).trans (StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_)
    rw [hS_pad_B_eq]
    exact StarProjection.murrayVonNeumannEquiv_refl
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hC₀_B hR_B)
  exact sub_eq_zero.mp
    ((k0OfProj_finBlockDiag_sub_cancel hP_B hC₀_B hR_B).symm.trans (by rw [hk0_pad, sub_self]))

end LiftingReductions
end NonUnitalK0

end CStarAlgebra

end
