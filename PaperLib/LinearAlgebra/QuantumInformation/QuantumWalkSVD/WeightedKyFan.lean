module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.InnerProductSpace.KyFan

import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Complex Stiefel Frames, Complex Ky Fan Trace Principle, and Weighted Ky Fan Optimization

This module establishes the complex Stiefel manifold `PaperLib.Matrix.complexStiefelSet`, the
complex Hermitian Ky Fan trace inequality and attainment principle, and the weighted Ky Fan
variational framework (`PaperLib.QuantumInformation.weightedBasisDensity`,
`PaperLib.QuantumInformation.weightedSpectralObjective`,
`PaperLib.QuantumInformation.weightedSpectralCost`, and
`PaperLib.QuantumInformation.topSpectralProjector`) for variational quantum singular-value and
spectral subspace recovery.

## Main declarations

- `PaperLib.Matrix.complexStiefelSet`, `PaperLib.Matrix.complexStiefelSet_def`,
  `PaperLib.Matrix.mem_complexStiefelSet_iff`, `PaperLib.Matrix.IsHermitian.conjTranspose_mul_mul`:
  the complex Stiefel manifold `St(ι, κ, ℂ) = {V : Matrix ι κ ℂ | Vᴴ * V = 1}` and Hermitian
  congruence under rectangular frames.
- `PaperLib.Matrix.IsHermitian.re_trace_conjTranspose_mul_le_sum_eigenvalues₀`,
  `PaperLib.Matrix.IsHermitian.exists_mem_complexStiefelSet_re_trace_eq_sum_eigenvalues₀`: complex
  Ky Fan trace upper bound `Re tr(Vᴴ * H * V) ≤ ∑ i : Fin k, λᵢ(H)` over `St(ι, Fin k, ℂ)` and
  exact attainment by the leading `k` columns of `hH.eigenvectorUnitary`.
- `PaperLib.QuantumInformation.weightedBasisDensity`,
  `PaperLib.QuantumInformation.weightedBasisDensity_def`,
  `PaperLib.QuantumInformation.weightedBasisDensity_apply`,
  `PaperLib.QuantumInformation.weightedBasisDensity_isDensityMatrix`: the normalized weighted basis
  density matrix `Φ * diag(q_i / ∑ j, q_j) * Φᴴ` and proof that it is a density matrix when
  `Φ ∈ St(ι, Fin L, ℂ)`, `0 ≤ q`, and `0 < ∑ j, q j`.
- `PaperLib.QuantumInformation.weightedSpectralObjective`,
  `PaperLib.QuantumInformation.weightedSpectralObjective_def`,
  `PaperLib.QuantumInformation.weightedSpectralCost`,
  `PaperLib.QuantumInformation.weightedSpectralCost_def`,
  `PaperLib.QuantumInformation.weightedSpectralCost_eq_sum`,
  `PaperLib.QuantumInformation.weightedSpectralObjective_eq_sum_mul_cost`,
  `PaperLib.QuantumInformation.sum_mul_weightedSpectralCost_eq_objective`: weighted Ky Fan
  objective `L_{ρ, Φ, q}(U)`, normalized trace cost `C_{ρ, Φ, q}(U)`, and their exact scaling
  relation.
- `PaperLib.QuantumInformation.topSpectralProjector`,
  `PaperLib.QuantumInformation.topSpectralProjector_def`,
  `PaperLib.QuantumInformation.topSpectralProjector_apply`,
  `PaperLib.QuantumInformation.weightedSpectralObjective_le_sum_mul_eigenvalues₀`,
  `PaperLib.QuantumInformation.exists_unitary_weightedSpectralObjective_eq`,
  `PaperLib.QuantumInformation.eq_eigenvalues₀_of_weightedSpectralObjective_eq`,
  `PaperLib.QuantumInformation.signalProjector_eq_of_weightedSpectralObjective_eq`,
  `PaperLib.QuantumInformation.range_toEuclideanLin_eq_of_weightedSpectralObjective_eq`,
  `PaperLib.QuantumInformation.isEigenvector_of_weightedSpectralObjective_eq`: global upper bound,
  unitary attainment, individual Rayleigh-quotient recovery for strictly decreasing positive
  weights, top-`L` spectral projector recovery under a spectral gap, and individual eigenvector
  recovery.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace PaperLib.Matrix

section ComplexStiefel

/-- The complex Stiefel manifold `St(ι, κ, ℂ)` of `κ`-frames in `ℂ^ι`, consisting of matrices
`V : Matrix ι κ ℂ` with orthonormal columns (`Vᴴ * V = 1`). -/
@[expose]
def complexStiefelSet (ι κ : Type*) [Fintype ι] [DecidableEq κ] :
    Set (Matrix ι κ ℂ) :=
  {V | Vᴴ * V = 1}

theorem complexStiefelSet_def (ι κ : Type*) [Fintype ι] [DecidableEq κ] :
    complexStiefelSet ι κ = {V : Matrix ι κ ℂ | Vᴴ * V = 1} := rfl

@[simp, grind =]
theorem mem_complexStiefelSet_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (V : Matrix ι κ ℂ) :
    V ∈ complexStiefelSet ι κ ↔ Vᴴ * V = 1 := Iff.rfl

/-- Conjugating a Hermitian matrix `A` on the left by `Bᴴ` and on the right by `B` yields a
Hermitian matrix `Bᴴ * A * B`. -/
theorem IsHermitian.conjTranspose_mul_mul {α m n : Type*} [NonUnitalSemiring α] [StarRing α]
    [Fintype m] {A : Matrix m m α} (hA : A.IsHermitian) (B : Matrix m n α) :
    (Bᴴ * A * B).IsHermitian :=
  _root_.Matrix.isHermitian_conjTranspose_mul_mul B hA

private lemma orthonormal_cols_of_mem_complexStiefelSet {ι κ : Type*} [Fintype ι]
    [DecidableEq κ] {V : Matrix ι κ ℂ} (hV : V ∈ complexStiefelSet ι κ) :
    Orthonormal ℂ (fun j : κ ↦ WithLp.toLp 2 (fun i : ι ↦ V i j)) := by
  rw [mem_complexStiefelSet_iff] at hV
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  have hij := congr_fun (congr_fun hV j₁) j₂
  simpa [EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, mul_comm, Matrix.one_apply] using hij

private lemma inner_toEuclideanLin_col_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (V : Matrix ι κ ℂ) (j : κ) :
    inner ℂ (WithLp.toLp 2 (fun i : ι ↦ V i j))
      (H.toEuclideanLin (WithLp.toLp 2 (fun i : ι ↦ V i j))) =
      (Vᴴ * H * V) j j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma unitary_mul_mem_complexStiefelSet {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (U : Matrix.unitaryGroup ι ℂ) {Φ : Matrix ι κ ℂ}
    (hΦ : Φ ∈ complexStiefelSet ι κ) :
    (U : Matrix ι ι ℂ) * Φ ∈ complexStiefelSet ι κ := by
  rw [mem_complexStiefelSet_iff] at hΦ ⊢
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((U : Matrix ι ι ℂ)ᴴ), hU, Matrix.one_mul, hΦ]

private lemma restrict_cols_mem_complexStiefelSet {ι : Type*} [Fintype ι] {k L : ℕ} (hkL : k ≤ L)
    {V : Matrix ι (Fin L) ℂ} (hV : V ∈ complexStiefelSet ι (Fin L)) :
    Matrix.of (fun r (c : Fin k) ↦ V r (Fin.castLE hkL c)) ∈ complexStiefelSet ι (Fin k) := by
  rw [mem_complexStiefelSet_iff] at hV ⊢
  ext a b
  have hab := congr_fun (congr_fun hV (Fin.castLE hkL a)) (Fin.castLE hkL b)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fin.castLE_inj] using hab

end ComplexStiefel

section ComplexKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def leadingEigenvectorFrame {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) : Matrix ι (Fin k) ℂ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  Matrix.of fun i j ↦ (hH.eigenvectorUnitary : Matrix ι ι ℂ) i (e (Fin.castLE hk j))

private lemma leadingEigenvectorFrame_mem_complexStiefelSet {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    leadingEigenvectorFrame hH hk ∈ complexStiefelSet ι (Fin k) := by
  rw [mem_complexStiefelSet_iff]
  ext a b
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hU :
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hab := congr_fun (congr_fun hU (e (Fin.castLE hk a))) (e (Fin.castLE hk b))
  simpa only [leadingEigenvectorFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Equiv.apply_eq_iff_eq, Fin.castLE_inj, Matrix.of_apply] using hab

private lemma leadingEigenvectorFrame_conjTranspose_mul_mul {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (leadingEigenvectorFrame hH hk)ᴴ * H * leadingEigenvectorFrame hH hk =
      Matrix.diagonal (fun i : Fin k ↦ (hH.eigenvalues₀ (Fin.castLE hk i) : ℂ)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hdiag := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hdiag
  simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at hdiag
  ext a b
  have hab := congr_fun (congr_fun hdiag (e (Fin.castLE hk a))) (e (Fin.castLE hk b))
  have hlhs : ((leadingEigenvectorFrame hH hk)ᴴ * H * leadingEigenvectorFrame hH hk) a b =
      (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * H *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ))
        (e (Fin.castLE hk a)) (e (Fin.castLE hk b))) := by
    simp only [leadingEigenvectorFrame, e, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
  rw [hlhs, hab]
  simp only [Matrix.diagonal_apply, Function.comp_apply, Equiv.apply_eq_iff_eq, Fin.castLE_inj]
  split_ifs with h
  · subst h
    dsimp only [e]
    rw [hH.eigenvalues_apply_equivOfCardEq]
    rfl
  · rfl

private lemma exists_unitary_mul_frame_eq_leadingEigenvectorFrame {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ complexStiefelSet ι (Fin L)) :
    ∃ U : Matrix.unitaryGroup ι ℂ,
      (U : Matrix ι ι ℂ) * Φ = leadingEigenvectorFrame hH hL := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let s : Set (Fin (Fintype.card ι)) := Set.range (Fin.castLE hL)
  let v : Fin (Fintype.card ι) → EuclideanSpace ℂ ι := fun k ↦
    if hk : k.1 < L then WithLp.toLp 2 (fun i ↦ Φ i ⟨k.1, hk⟩) else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [mem_complexStiefelSet_iff] at hΦ
    rw [orthonormal_iff_ite]
    rintro ⟨a, ⟨ja, rfl⟩⟩ ⟨b, ⟨jb, rfl⟩⟩
    have ha : (Fin.castLE hL ja).1 < L := ja.2
    have hb : (Fin.castLE hL jb).1 < L := jb.2
    have hab := congr_fun (congr_fun hΦ ⟨(Fin.castLE hL ja).1, ha⟩) ⟨(Fin.castLE hL jb).1, hb⟩
    simp only [Set.domRestrict_apply, v, dite_eq_left ha, dite_eq_left hb]
    have hinner : dotProduct (fun i ↦ Φ i ⟨(Fin.castLE hL jb).1, hb⟩)
        (star fun i ↦ Φ i ⟨(Fin.castLE hL ja).1, ha⟩) =
        (Φᴴ * Φ) ⟨(Fin.castLE hL ja).1, ha⟩ ⟨(Fin.castLE hL jb).1, hb⟩ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, mul_comm]
    rw [EuclideanSpace.inner_toLp_toLp, hinner, hab]
    simp only [Matrix.one_apply]
    congr 1
    exact propext ⟨fun h ↦ Subtype.ext (Fin.ext (congrArg (@Fin.val L) h)),
      fun h ↦ Fin.ext (congrArg (fun x : s ↦ x.1.1) h)⟩
  obtain ⟨b₀, hb₀⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace.trans (Fintype.card_fin (Fintype.card ι)).symm) hv
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := b₀.reindex e
  let W : Matrix.unitaryGroup ι ℂ :=
    ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨hH.eigenvectorUnitary * star W, ?_⟩
  have hWcol : ∀ (i : ι) (j : Fin L), (W : Matrix ι ι ℂ) i (e (Fin.castLE hL j)) = Φ i j := by
    intro i j
    have hmem : Fin.castLE hL j ∈ s := ⟨j, rfl⟩
    have hb_eq : b (e (Fin.castLE hL j)) = v (Fin.castLE hL j) := by
      simpa [b] using hb₀ (Fin.castLE hL j) hmem
    have hmat : (W : Matrix ι ι ℂ) i (e (Fin.castLE hL j)) =
        ⇑(b (e (Fin.castLE hL j))) i := rfl
    rw [hmat, hb_eq]
    simp [v, j.2]
  ext r j
  calc (((hH.eigenvectorUnitary * star W : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * Φ) r j
      = ∑ k : ι, ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          (star W : Matrix ι ι ℂ)) r k * Φ k j := by
          simp [Matrix.mul_apply]
    _ = ∑ k : ι, ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          (star W : Matrix ι ι ℂ)) r k * (W : Matrix ι ι ℂ) k (e (Fin.castLE hL j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hWcol k j]
    _ = ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          ((star W : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ))) r (e (Fin.castLE hL j)) := by
          rw [← Matrix.mul_apply, Matrix.mul_assoc]
    _ = leadingEigenvectorFrame hH hL r j := by
          rw [Unitary.coe_star_mul_self W, Matrix.mul_one]
          rfl

/-- **Complex Ky Fan trace inequality.** For a Hermitian matrix `H : Matrix ι ι ℂ`, `k ≤ card ι`,
and any complex Stiefel frame `V ∈ complexStiefelSet ι (Fin k)`,
`Re tr(Vᴴ * H * V) ≤ ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i)`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_le_sum_eigenvalues₀
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {V : Matrix ι (Fin k) ℂ} (hV : V ∈ complexStiefelSet ι (Fin k)) :
    RCLike.re (Vᴴ * H * V).trace ≤ ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i) := by
  let w : Fin k → EuclideanSpace ℂ ι := fun j ↦ WithLp.toLp 2 (fun i ↦ V i j)
  have hw : Orthonormal ℂ w := orthonormal_cols_of_mem_complexStiefelSet hV
  have hT : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hky := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace hw
  have htr : RCLike.re (Vᴴ * H * V).trace =
      ∑ j : Fin k, RCLike.re (inner ℂ (H.toEuclideanLin (w j)) (w j)) := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change RCLike.re ((Vᴴ * H * V) j j) = _
    rw [← inner_toEuclideanLin_col_eq V j, ← inner_conj_symm, RCLike.conj_re]
  rw [htr]
  refine hky.trans_eq ?_
  simp only [Fintype.card_fin]
  refine (Finset.sum_bij (fun (i : Fin k) _ ↦ Fin.castLE hk i) (fun i _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- **Complex Ky Fan trace attainment.** For a Hermitian matrix `H : Matrix ι ι ℂ` and `k ≤ card ι`,
the leading `k` columns of `hH.eigenvectorUnitary` lie in `complexStiefelSet ι (Fin k)` and attain
`Re tr(Vᴴ * H * V) = ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i)`. -/
theorem IsHermitian.exists_mem_complexStiefelSet_re_trace_eq_sum_eigenvalues₀
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ V ∈ complexStiefelSet ι (Fin k),
      RCLike.re (Vᴴ * H * V).trace = ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk i) := by
  refine ⟨leadingEigenvectorFrame hH hk, leadingEigenvectorFrame_mem_complexStiefelSet hH hk, ?_⟩
  rw [leadingEigenvectorFrame_conjTranspose_mul_mul hH hk, Matrix.trace_diagonal, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

end ComplexKyFan

end PaperLib.Matrix

namespace PaperLib.QuantumInformation

/-! ### Weighted Basis Density Matrices and Spectral Objectives -/

section WeightedBasisDensity

variable {ι : Type*} {L : ℕ}

/-- Given an orthonormal frame `Φ : Matrix ι (Fin L) ℂ` and weights `q : Fin L → ℝ`, the
*weighted basis density matrix* `Φ * diag(q_i / ∑ j, q_j) * Φᴴ`. -/
@[expose]
noncomputable def weightedBasisDensity (Φ : Matrix ι (Fin L) ℂ) (q : Fin L → ℝ) :
    Matrix ι ι ℂ :=
  Φ * Matrix.diagonal (fun i ↦ (((q i / ∑ j, q j) : ℝ) : ℂ)) * Φᴴ

theorem weightedBasisDensity_def (Φ : Matrix ι (Fin L) ℂ) (q : Fin L → ℝ) :
    weightedBasisDensity Φ q =
      Φ * Matrix.diagonal (fun i ↦ (((q i / ∑ j, q j) : ℝ) : ℂ)) * Φᴴ := rfl

@[simp, grind =]
theorem weightedBasisDensity_apply (Φ : Matrix ι (Fin L) ℂ) (q : Fin L → ℝ) (i j : ι) :
    weightedBasisDensity Φ q i j =
      ∑ k : Fin L, Φ i k * (((q k / ∑ m, q m) : ℝ) : ℂ) * starRingEnd ℂ (Φ j k) := by
  simp [weightedBasisDensity, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]

@[simp]
theorem weightedBasisDensity_zero_left (q : Fin L → ℝ) :
    weightedBasisDensity (0 : Matrix ι (Fin L) ℂ) q = 0 := by
  simp [weightedBasisDensity]

@[simp]
theorem weightedBasisDensity_zero_right (Φ : Matrix ι (Fin L) ℂ) :
    weightedBasisDensity Φ (0 : Fin L → ℝ) = 0 := by
  simp [weightedBasisDensity]

/-- For an orthonormal frame `Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L)` and nonnegative
weights `q : Fin L → ℝ` with positive sum, `weightedBasisDensity Φ q` is a density matrix. -/
theorem weightedBasisDensity_isDensityMatrix [Fintype ι] {Φ : Matrix ι (Fin L) ℂ}
    (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L)) {q : Fin L → ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : 0 < ∑ j, q j) :
    (weightedBasisDensity Φ q).IsDensityMatrix := by
  rw [PaperLib.Matrix.mem_complexStiefelSet_iff] at hΦ
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ Φ
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact RCLike.ofReal_nonneg.mpr (div_nonneg (hq_nonneg i) hq_sum.le)
  · rw [weightedBasisDensity_def, Matrix.trace_conj_of_conjTranspose_mul_self hΦ,
      Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Finset.sum_div,
      div_self hq_sum.ne', Complex.ofReal_one]

end WeightedBasisDensity

section WeightedObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The weighted Ky Fan variational objective
`L_{ρ, Φ, q}(U) = ∑ i, q i * Re ⟨(U * Φ)_i, ρ (U * Φ)_i⟩` for `ρ : Matrix ι ι ℂ`, frame
`Φ : Matrix ι (Fin L) ℂ`, weights `q : Fin L → ℝ`, and unitary `U : Matrix.unitaryGroup ι ℂ`. -/
@[expose]
noncomputable def weightedSpectralObjective (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (q : Fin L → ℝ) (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  ∑ i : Fin L, q i *
    RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) i i)

theorem weightedSpectralObjective_def (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (q : Fin L → ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralObjective ρ Φ q U =
      ∑ i : Fin L, q i *
        RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) i i) := rfl

@[simp]
theorem weightedSpectralObjective_zero_matrix (Φ : Matrix ι (Fin L) ℂ) (q : Fin L → ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralObjective (0 : Matrix ι ι ℂ) Φ q U = 0 := by
  simp [weightedSpectralObjective]

@[simp]
theorem weightedSpectralObjective_zero_frame (ρ : Matrix ι ι ℂ) (q : Fin L → ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralObjective ρ (0 : Matrix ι (Fin L) ℂ) q U = 0 := by
  simp [weightedSpectralObjective]

@[simp]
theorem weightedSpectralObjective_zero_weights (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralObjective ρ Φ (0 : Fin L → ℝ) U = 0 := by
  simp [weightedSpectralObjective]

@[simp]
theorem weightedSpectralObjective_one (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (q : Fin L → ℝ) :
    weightedSpectralObjective ρ Φ q 1 =
      ∑ i : Fin L, q i * RCLike.re ((Φᴴ * ρ * Φ) i i) := by
  simp [weightedSpectralObjective]

/-- The normalized trace cost `C_{ρ, Φ, q}(U) = Re tr(Uᴴ * ρ * U * ρ_f(Φ, q))` associated with
the weighted basis density matrix `weightedBasisDensity Φ q`. -/
@[expose]
noncomputable def weightedSpectralCost (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (q : Fin L → ℝ) (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  RCLike.re ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) * weightedBasisDensity Φ q).trace

theorem weightedSpectralCost_def (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (q : Fin L → ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralCost ρ Φ q U =
      RCLike.re ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) * weightedBasisDensity Φ q).trace :=
  rfl

@[simp]
theorem weightedSpectralCost_zero_matrix (Φ : Matrix ι (Fin L) ℂ) (q : Fin L → ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralCost (0 : Matrix ι ι ℂ) Φ q U = 0 := by
  simp [weightedSpectralCost]

@[simp]
theorem weightedSpectralCost_zero_frame (ρ : Matrix ι ι ℂ) (q : Fin L → ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralCost ρ (0 : Matrix ι (Fin L) ℂ) q U = 0 := by
  simp [weightedSpectralCost]

@[simp]
theorem weightedSpectralCost_zero_weights (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralCost ρ Φ (0 : Fin L → ℝ) U = 0 := by
  simp [weightedSpectralCost]

@[simp]
theorem weightedSpectralCost_one (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ) (q : Fin L → ℝ) :
    weightedSpectralCost ρ Φ q 1 = RCLike.re (ρ * weightedBasisDensity Φ q).trace := by
  simp [weightedSpectralCost]

/-- Entrywise expansion of `weightedSpectralCost` in terms of `(U : Matrix ι ι ℂ) * Φ`. -/
theorem weightedSpectralCost_eq_sum (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    (q : Fin L → ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralCost ρ Φ q U =
      ∑ i : Fin L, (q i / ∑ j, q j) *
        RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) i i) := by
  let D : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun i ↦ (((q i / ∑ j, q j) : ℝ) : ℂ))
  have htr : ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) * weightedBasisDensity Φ q).trace =
      (D * (((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ))).trace := by
    rw [weightedBasisDensity_def]
    calc ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) * (Φ * D * Φᴴ)).trace
        = ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) * (Φ * D) * Φᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Φᴴ * ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ) * (Φ * D))).trace :=
            Matrix.trace_mul_comm _ Φᴴ
      _ = ((Φᴴ * (U : Matrix ι ι ℂ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) * D).trace := by
            simp only [Matrix.mul_assoc]
      _ = (D * (((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ))).trace := by
            rw [Matrix.trace_mul_comm _ D, Matrix.conjTranspose_mul]
  rw [weightedSpectralCost_def, htr, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re ((D * (((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ))) i i) = _
  rw [Matrix.diagonal_mul]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- When `∑ j, q j ≠ 0`, the weighted Ky Fan objective equals `(∑ j, q j)` times the normalized
trace cost `weightedSpectralCost`. -/
theorem weightedSpectralObjective_eq_sum_mul_cost (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    {q : Fin L → ℝ} (hq : ∑ j, q j ≠ 0) (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralObjective ρ Φ q U = (∑ j, q j) * weightedSpectralCost ρ Φ q U := by
  rw [weightedSpectralObjective_def, weightedSpectralCost_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hq]

/-- For any nonnegative weights `q : Fin L → ℝ` (even if `∑ j, q j = 0`),
`(∑ j, q j) * weightedSpectralCost ρ Φ q U = weightedSpectralObjective ρ Φ q U`. -/
theorem sum_mul_weightedSpectralCost_eq_objective (ρ : Matrix ι ι ℂ) (Φ : Matrix ι (Fin L) ℂ)
    {q : Fin L → ℝ} (hq : ∀ i, 0 ≤ q i) (U : Matrix.unitaryGroup ι ℂ) :
    (∑ j, q j) * weightedSpectralCost ρ Φ q U = weightedSpectralObjective ρ Φ q U := by
  by_cases hsum : ∑ j, q j = 0
  · have hq0 : ∀ i, q i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq j).mp hsum i (Finset.mem_univ i)
    simp [weightedSpectralObjective_def, hq0]
  · exact (weightedSpectralObjective_eq_sum_mul_cost ρ Φ hsum U).symm

end WeightedObjective

/-! ### Weighted Ky Fan Maximum Principle and Global Optimality Characterization -/

section WeightedKyFanTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The top-`L` spectral orthogonal projector `∑_{j < L} v_j v_jᴴ` associated with the
decreasing eigenbasis `hρ.eigenvectorBasis` of a Hermitian matrix `ρ`. -/
@[expose]
noncomputable def topSpectralProjector {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {L : ℕ} (hL : L ≤ Fintype.card ι) : Matrix ι ι ℂ :=
  Matrix.of (fun i (j : Fin L) ↦ (hρ.eigenvectorUnitary : Matrix ι ι ℂ) i
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) (Fin.castLE hL j))) *
  (Matrix.of (fun i (j : Fin L) ↦ (hρ.eigenvectorUnitary : Matrix ι ι ℂ) i
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) (Fin.castLE hL j))))ᴴ

theorem topSpectralProjector_def {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {L : ℕ} (hL : L ≤ Fintype.card ι) :
    topSpectralProjector hρ hL =
      Matrix.of (fun i (j : Fin L) ↦ (hρ.eigenvectorUnitary : Matrix ι ι ℂ) i
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) (Fin.castLE hL j))) *
      (Matrix.of (fun i (j : Fin L) ↦ (hρ.eigenvectorUnitary : Matrix ι ι ℂ) i
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) (Fin.castLE hL j))))ᴴ := rfl

@[simp, grind =]
theorem topSpectralProjector_apply {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {L : ℕ} (hL : L ≤ Fintype.card ι) (i k : ι) :
    topSpectralProjector hρ hL i k =
      ∑ j : Fin L,
        (hρ.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) (Fin.castLE hL j))) i *
        starRingEnd ℂ ((hρ.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) (Fin.castLE hL j))) k) := by
  simp [topSpectralProjector, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma partial_sum_diag_le_eigenvalues₀ {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {L : ℕ} (hL : L ≤ Fintype.card ι) {Φ : Matrix ι (Fin L) ℂ}
    (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L)) (U : Matrix.unitaryGroup ι ℂ) :
    ∀ k ≤ L,
      ∑ i ∈ Finset.range k,
        (if hi : i < L then
          RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ *
            ((U : Matrix ι ι ℂ) * Φ)) ⟨i, hi⟩ ⟨i, hi⟩)
        else 0) ≤
      ∑ i ∈ Finset.range k,
        (if hi : i < L then hρ.eigenvalues₀ (Fin.castLE hL ⟨i, hi⟩) else 0) := by
  intro k hkL
  have hk : k ≤ Fintype.card ι := hkL.trans hL
  let W : Matrix ι (Fin L) ℂ := (U : Matrix ι ι ℂ) * Φ
  have hW : W ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L) :=
    PaperLib.Matrix.unitary_mul_mem_complexStiefelSet U hΦ
  let Vk : Matrix ι (Fin k) ℂ := Matrix.of fun r c ↦ W r (Fin.castLE hkL c)
  have hVk : Vk ∈ PaperLib.Matrix.complexStiefelSet ι (Fin k) :=
    PaperLib.Matrix.restrict_cols_mem_complexStiefelSet hkL hW
  have hky := PaperLib.Matrix.IsHermitian.re_trace_conjTranspose_mul_le_sum_eigenvalues₀ hρ hk hVk
  have hlhs : ∑ i ∈ Finset.range k,
      (if hi : i < L then RCLike.re ((Wᴴ * ρ * W) ⟨i, hi⟩ ⟨i, hi⟩) else 0) =
      RCLike.re (Vkᴴ * ρ * Vk).trace := by
    rw [← Fin.sum_univ_eq_sum_range, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcL : (c : ℕ) < L := lt_of_lt_of_le c.2 hkL
    rw [dite_eq_left hcL]
    change RCLike.re ((Wᴴ * ρ * W) ⟨c.1, hcL⟩ ⟨c.1, hcL⟩) = RCLike.re ((Vkᴴ * ρ * Vk) c c)
    congr 1
  have hrhs : ∑ i ∈ Finset.range k,
      (if hi : i < L then hρ.eigenvalues₀ (Fin.castLE hL ⟨i, hi⟩) else 0) =
      ∑ c : Fin k, hρ.eigenvalues₀ (Fin.castLE hk c) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcL : (c : ℕ) < L := lt_of_lt_of_le c.2 hkL
    rw [dite_eq_left hcL]
    exact congrArg hρ.eigenvalues₀ (Fin.ext rfl)
  rw [hlhs, hrhs]
  exact hky

/-- **Weighted Ky Fan maximum principle (upper bound).** For a Hermitian matrix `ρ : Matrix ι ι ℂ`,
`L ≤ card ι`, an orthonormal frame `Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L)`, antitone
nonnegative weights `q : Fin L → ℝ`, and any unitary `U : Matrix.unitaryGroup ι ℂ`,
`weightedSpectralObjective ρ Φ q U ≤ ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)`. -/
theorem weightedSpectralObjective_le_sum_mul_eigenvalues₀
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    {q : Fin L → ℝ} (hq_anti : Antitone q) (hq_nonneg : ∀ i, 0 ≤ q i)
    (U : Matrix.unitaryGroup ι ℂ) :
    weightedSpectralObjective ρ Φ q U ≤ ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i) := by
  let f : ℕ → ℝ := fun i ↦
    if hi : i < L then
      RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) ⟨i, hi⟩ ⟨i, hi⟩)
    else 0
  let g : ℕ → ℝ := fun i ↦
    if hi : i < L then hρ.eigenvalues₀ (Fin.castLE hL ⟨i, hi⟩) else 0
  let w : ℕ → ℝ := fun i ↦ if hi : i < L then q ⟨i, hi⟩ else 0
  have hw : ∀ i, i + 1 < L → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi' : i < L := Nat.lt_of_succ_lt hi
    simp only [w, dite_eq_left hi, dite_eq_left hi']
    exact hq_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hw0 : 0 ≤ w (L - 1) := by
    by_cases hL0 : L = 0
    · subst hL0; simp [w]
    · have hlt : L - 1 < L := Nat.sub_lt (Nat.pos_of_ne_zero hL0) Nat.one_pos
      simp only [w, dite_eq_left hlt]
      exact hq_nonneg _
  have hcross := TauCeti.sum_range_smul_le_sum_range_smul (w := w)
    (partial_sum_diag_le_eigenvalues₀ hρ hL hΦ U) hw hw0
  simp only [smul_eq_mul] at hcross
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ w i * f i),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ w i * g i)] at hcross
  have hlhs : ∑ i : Fin L, w i.1 * f i.1 = weightedSpectralObjective ρ Φ q U := by
    rw [weightedSpectralObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, f, i.2]
  have hrhs : ∑ i : Fin L, w i.1 * g i.1 =
      ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, g, dite_eq_left i.2, Fin.eta]
  linarith

/-- **Weighted Ky Fan maximum principle (attainment).** For any Hermitian matrix
`ρ : Matrix ι ι ℂ`, `L ≤ card ι`, orthonormal frame
`Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L)`, and weights `q : Fin L → ℝ`, there exists
`U : Matrix.unitaryGroup ι ℂ` attaining
`weightedSpectralObjective ρ Φ q U = ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)`. -/
theorem exists_unitary_weightedSpectralObjective_eq
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    (q : Fin L → ℝ) :
    ∃ U : Matrix.unitaryGroup ι ℂ,
      weightedSpectralObjective ρ Φ q U =
        ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i) := by
  obtain ⟨U, hU⟩ := PaperLib.Matrix.exists_unitary_mul_frame_eq_leadingEigenvectorFrame hρ hL hΦ
  refine ⟨U, ?_⟩
  rw [weightedSpectralObjective_def, hU,
    PaperLib.Matrix.leadingEigenvectorFrame_conjTranspose_mul_mul hρ hL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma sum_range_eq_zero_of_antitone_sum_mul_eq_zero {n : ℕ} (hn : 0 < n)
    {d w : ℕ → ℝ} (hd : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, d i)
    (hw_anti : ∀ i, i + 1 < n → w (i + 1) ≤ w i) (hw_last : 0 < w (n - 1))
    (hwd : ∑ i ∈ Finset.range n, w i * d i = 0) :
    ∑ i ∈ Finset.range n, d i = 0 := by
  have hparts := Finset.sum_range_by_parts w d n
  simp only [smul_eq_mul] at hparts
  rw [hwd] at hparts
  have hterm1 : 0 ≤ w (n - 1) * ∑ i ∈ Finset.range n, d i :=
    mul_nonneg hw_last.le (hd n le_rfl)
  have hterm2 : 0 ≤ ∑ i ∈ Finset.range (n - 1),
      (w i - w (i + 1)) * ∑ j ∈ Finset.range (i + 1), d j := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi_lt : i + 1 < n := by
      rw [Finset.mem_range] at hi
      omega
    exact mul_nonneg (sub_nonneg.mpr (hw_anti i hi_lt)) (hd (i + 1) hi_lt.le)
  have hsum_eq : w (n - 1) * ∑ i ∈ Finset.range n, d i +
      ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * ∑ j ∈ Finset.range (i + 1), d j = 0 := by
    have hneg : ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * ∑ j ∈ Finset.range (i + 1), d j =
        - ∑ i ∈ Finset.range (n - 1), (w (i + 1) - w i) * ∑ j ∈ Finset.range (i + 1), d j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hmul0 := (add_eq_zero_iff_of_nonneg hterm1 hterm2).mp hsum_eq |>.1
  exact (mul_eq_zero.mp hmul0).resolve_left hw_last.ne'

private lemma sum_diag_eq_sum_eigenvalues₀_of_weighted_eq
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    {q : Fin L → ℝ} (hq_anti : Antitone q) (hq_pos : ∀ i, 0 < q i)
    {U : Matrix.unitaryGroup ι ℂ}
    (hU : weightedSpectralObjective ρ Φ q U =
      ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)) :
    ∑ i : Fin L,
        RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) i i) =
      ∑ i : Fin L, hρ.eigenvalues₀ (Fin.castLE hL i) := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  let d : ℕ → ℝ := fun i ↦
    if hi : i < L then
      hρ.eigenvalues₀ (Fin.castLE hL ⟨i, hi⟩) -
        RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) ⟨i, hi⟩ ⟨i, hi⟩)
    else 0
  let w : ℕ → ℝ := fun i ↦ if hi : i < L then q ⟨i, hi⟩ else 0
  have hd_nonneg : ∀ k ≤ L, 0 ≤ ∑ i ∈ Finset.range k, d i := fun k hk ↦ by
    have hpart := partial_sum_diag_le_eigenvalues₀ hρ hL hΦ U k hk
    have hsum_sub : ∑ i ∈ Finset.range k, d i =
        (∑ i ∈ Finset.range k,
          if hi : i < L then hρ.eigenvalues₀ (Fin.castLE hL ⟨i, hi⟩) else 0) -
        (∑ i ∈ Finset.range k,
          if hi : i < L then
            RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ *
              ((U : Matrix ι ι ℂ) * Φ)) ⟨i, hi⟩ ⟨i, hi⟩)
          else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i < L <;> simp [d, hi]
    linarith
  have hw_anti : ∀ i, i + 1 < L → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi' : i < L := Nat.lt_of_succ_lt hi
    simp only [w, dite_eq_left hi, dite_eq_left hi']
    exact hq_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hw_last : 0 < w (L - 1) := by
    have hlt : L - 1 < L := Nat.sub_lt hLpos Nat.one_pos
    simp only [w, dite_eq_left hlt]
    exact hq_pos _
  have hwd : ∑ i ∈ Finset.range L, w i * d i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hsub : ∑ i : Fin L, w i.1 * d i.1 =
        (∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)) -
        weightedSpectralObjective ρ Φ q U := by
      rw [weightedSpectralObjective_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, d, dite_eq_left i.2, Fin.eta]
      ring
    linarith
  have hd_sum := sum_range_eq_zero_of_antitone_sum_mul_eq_zero hLpos hd_nonneg hw_anti hw_last hwd
  rw [← Fin.sum_univ_eq_sum_range] at hd_sum
  have hsub : ∑ i : Fin L, d i.1 =
      (∑ i : Fin L, hρ.eigenvalues₀ (Fin.castLE hL i)) -
      (∑ i : Fin L,
        RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) i i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d, dite_eq_left i.2, Fin.eta]
  linarith

/-- **Global optimality characterization (eigenvalue matching).** If `q : Fin L → ℝ` is strictly
antitone and positive, then at any global maximizer `U` of `weightedSpectralObjective ρ Φ q`, every
diagonal Rayleigh quotient `Re ⟨(U * Φ)_i, ρ (U * Φ)_i⟩` equals
`hρ.eigenvalues₀ (Fin.castLE hL i)`. -/
theorem eq_eigenvalues₀_of_weightedSpectralObjective_eq
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    {q : Fin L → ℝ} (hq_strict : StrictAnti q) (hq_pos : ∀ i, 0 < q i)
    {U : Matrix.unitaryGroup ι ℂ}
    (hU : weightedSpectralObjective ρ Φ q U =
      ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)) (i : Fin L) :
    RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) i i) =
      hρ.eigenvalues₀ (Fin.castLE hL i) := by
  let d : ℕ → ℝ := fun j ↦
    if hj : j < L then
      hρ.eigenvalues₀ (Fin.castLE hL ⟨j, hj⟩) -
        RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) ⟨j, hj⟩ ⟨j, hj⟩)
    else 0
  let w : ℕ → ℝ := fun j ↦ if hj : j < L then q ⟨j, hj⟩ else 0
  have hd_nonneg : ∀ k < L, 0 ≤ ∑ j ∈ Finset.range k, d j := fun k hk ↦ by
    have hpart := partial_sum_diag_le_eigenvalues₀ hρ hL hΦ U k hk.le
    have hsum_sub : ∑ j ∈ Finset.range k, d j =
        (∑ j ∈ Finset.range k,
          if hj : j < L then hρ.eigenvalues₀ (Fin.castLE hL ⟨j, hj⟩) else 0) -
        (∑ j ∈ Finset.range k,
          if hj : j < L then
            RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ *
              ((U : Matrix ι ι ℂ) * Φ)) ⟨j, hj⟩ ⟨j, hj⟩)
          else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j < L <;> simp [d, hj]
    linarith
  have hdL : ∑ j ∈ Finset.range L, d j = 0 := by
    have hsum := sum_diag_eq_sum_eigenvalues₀_of_weighted_eq
      hρ hL hΦ hq_strict.antitone hq_pos hU
    rw [← Fin.sum_univ_eq_sum_range]
    have hsub : ∑ j : Fin L, d j.1 =
        (∑ j : Fin L, hρ.eigenvalues₀ (Fin.castLE hL j)) -
        (∑ j : Fin L,
          RCLike.re ((((U : Matrix ι ι ℂ) * Φ)ᴴ * ρ * ((U : Matrix ι ι ℂ) * Φ)) j j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [d, dite_eq_left j.2, Fin.eta]
    linarith
  have hw_strict : ∀ j, j + 1 < L → w (j + 1) < w j := fun j hj ↦ by
    have hj' : j < L := Nat.lt_of_succ_lt hj
    simp only [w, dite_eq_left hj, dite_eq_left hj']
    exact hq_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
  have hwd : ∑ j ∈ Finset.range L, w j * d j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hsub : ∑ j : Fin L, w j.1 * d j.1 =
        (∑ j : Fin L, q j * hρ.eigenvalues₀ (Fin.castLE hL j)) -
        weightedSpectralObjective ρ Φ q U := by
      rw [weightedSpectralObjective_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, d, dite_eq_left j.2, Fin.eta]
      ring
    linarith
  have hzero := TauCeti.sum_range_eq_zero_of_sum_smul_eq_zero (R := ℝ) (M := ℝ)
    hd_nonneg hdL hw_strict hwd
  have h1 := hzero (i.1 + 1) i.2
  have h0 := hzero i.1 i.2.le
  rw [Finset.sum_range_succ, h0, zero_add] at h1
  simp only [d, dite_eq_left i.2, Fin.eta] at h1
  linarith

private lemma re_inner_toEuclideanLin_eq_sum_eigenvalues₀ {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (w : EuclideanSpace ℂ ι) :
    RCLike.re (inner ℂ w (ρ.toEuclideanLin w)) =
      ∑ j : Fin (Fintype.card ι),
        hρ.eigenvalues₀ j *
          ‖inner ℂ (hρ.eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j)) w‖ ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let b : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
    hρ.eigenvectorBasis.reindex e.symm
  have hb_apply : ∀ j, b j = hρ.eigenvectorBasis (e j) := fun j ↦ by simp [b]
  have heig : ∀ j, ρ.toEuclideanLin (b j) = (hρ.eigenvalues₀ j : ℂ) • b j := fun j ↦ by
    rw [hb_apply]
    ext r
    have hmul := congr_fun (hρ.mulVec_eigenvectorBasis (e j)) r
    rw [hρ.eigenvalues_apply_equivOfCardEq j] at hmul
    simpa [Matrix.toLpLin_apply] using hmul
  have hexp : inner ℂ w (ρ.toEuclideanLin w) =
      ∑ j : Fin (Fintype.card ι),
        (hρ.eigenvalues₀ j : ℂ) * (starRingEnd ℂ (inner ℂ (b j) w) * inner ℂ (b j) w) := by
    conv_lhs => rw [← b.sum_repr' w]
    simp only [map_sum, LinearMap.map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, heig, orthonormal_iff_ite.mp b.orthonormal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnorm : starRingEnd ℂ (inner ℂ (b j) w) * inner ℂ (b j) w =
      ((‖inner ℂ (b j) w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [hnorm, ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, hb_apply]
  rfl

private lemma orthogonal_tail_of_sum_diag_eq {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {L : ℕ} (hL : L ≤ Fintype.card ι) {W : Matrix ι (Fin L) ℂ}
    (hW : W ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    (hgap : ∀ (hL0 : 0 < L) (hLt : L < Fintype.card ι),
      hρ.eigenvalues₀ ⟨L, hLt⟩ <
        hρ.eigenvalues₀ (Fin.castLE hL ⟨L - 1, Nat.sub_lt hL0 Nat.one_pos⟩))
    (hsum : ∑ i : Fin L, RCLike.re ((Wᴴ * ρ * W) i i) =
      ∑ i : Fin L, hρ.eigenvalues₀ (Fin.castLE hL i)) :
    ∀ j : Fin (Fintype.card ι), L ≤ (j : ℕ) → ∀ i : Fin L,
      inner ℂ (hρ.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j))
        (WithLp.toLp 2 (fun r ↦ W r i)) = 0 := by
  intro j hj i
  by_cases hL0 : L = 0
  · subst hL0; exact i.elim0
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hLt : L < Fintype.card ι := lt_of_le_of_lt hj j.2
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let w : Fin L → EuclideanSpace ℂ ι := fun k ↦ WithLp.toLp 2 (fun r ↦ W r k)
  have hw : Orthonormal ℂ w := PaperLib.Matrix.orthonormal_cols_of_mem_complexStiefelSet hW
  let b : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
    hρ.eigenvectorBasis.reindex e.symm
  have hb_apply : ∀ m, b m = hρ.eigenvectorBasis (e m) := fun m ↦ by simp [b]
  let c : Fin (Fintype.card ι) → ℝ := fun m ↦ ∑ k : Fin L, ‖inner ℂ (b m) (w k)‖ ^ 2
  have hc_nonneg : ∀ m, 0 ≤ c m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_le_one : ∀ m, c m ≤ 1 := fun m ↦ by
    have hbes := hw.sum_inner_products_le (s := Finset.univ) (b m)
    rw [b.orthonormal.1 m, one_pow] at hbes
    simpa [c, norm_inner_symm] using hbes
  have hc_sum : ∑ m : Fin (Fintype.card ι), c m = (L : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ k : Fin L, ∑ m : Fin (Fintype.card ι), ‖inner ℂ (b m) (w k)‖ ^ 2
        = ∑ k : Fin L, ‖w k‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ b.sum_sq_norm_inner_right (w k)
      _ = ∑ _k : Fin L, (1 : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hw.1 k, one_pow]
      _ = (L : ℝ) := by simp
  have hdiag_exp : ∑ k : Fin L, RCLike.re ((Wᴴ * ρ * W) k k) =
      ∑ m : Fin (Fintype.card ι), hρ.eigenvalues₀ m * c m := by
    have h1 : ∀ k : Fin L, RCLike.re ((Wᴴ * ρ * W) k k) =
        ∑ m : Fin (Fintype.card ι), hρ.eigenvalues₀ m * ‖inner ℂ (b m) (w k)‖ ^ 2 := by
      intro k
      rw [← PaperLib.Matrix.inner_toEuclideanLin_col_eq W k]
      simpa [hb_apply, w] using re_inner_toEuclideanLin_eq_sum_eigenvalues₀ hρ (w k)
    calc ∑ k : Fin L, RCLike.re ((Wᴴ * ρ * W) k k)
        = ∑ k : Fin L, ∑ m : Fin (Fintype.card ι),
            hρ.eigenvalues₀ m * ‖inner ℂ (b m) (w k)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ h1 k
      _ = ∑ m : Fin (Fintype.card ι), ∑ k : Fin L,
            hρ.eigenvalues₀ m * ‖inner ℂ (b m) (w k)‖ ^ 2 := Finset.sum_comm
      _ = ∑ m : Fin (Fintype.card ι), hρ.eigenvalues₀ m * c m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_sum]
  let cutIdx : Fin L := ⟨L - 1, Nat.sub_lt hLpos Nat.one_pos⟩
  let μcut : ℝ := hρ.eigenvalues₀ (Fin.castLE hL cutIdx)
  have hsplit_c : ∑ m : Fin (Fintype.card ι), (hρ.eigenvalues₀ m - μcut) * c m =
      (∑ k : Fin L, (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut) * c (Fin.castLE hL k)) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ)),
        (hρ.eigenvalues₀ m - μcut) * c m) := by
    have huniv : (Finset.univ : Finset (Fin (Fintype.card ι))) =
        (Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ (m : ℕ) < L)) ∪
        (Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ))) := by
      ext m
      simp [lt_or_ge (m : ℕ) L]
    have hdisj : Disjoint
        (Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ (m : ℕ) < L))
        (Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_le_of_gt h1 h2
    conv_lhs => rw [huniv, Finset.sum_union hdisj]
    congr 1
    refine (Finset.sum_bij (fun (k : Fin L) _ ↦ Fin.castLE hL k) (fun k _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hL h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨⟨m.1, hm⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hzero_id : (∑ k : Fin L, (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut) *
        (1 - c (Fin.castLE hL k))) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ)),
        (μcut - hρ.eigenvalues₀ m) * c m) = 0 := by
    have hconst : ∑ _k : Fin L, μcut = ∑ m : Fin (Fintype.card ι), μcut * c m := by
      rw [← Finset.mul_sum, hc_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    have hsub_eq : (∑ k : Fin L, (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut)) -
        (∑ m : Fin (Fintype.card ι), (hρ.eigenvalues₀ m - μcut) * c m) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith [hsum, hdiag_exp, hconst]
    rw [hsplit_c] at hsub_eq
    have h1 : (∑ k : Fin L, (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut)) -
        (∑ k : Fin L, (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut) * c (Fin.castLE hL k)) =
        ∑ k : Fin L, (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut) *
          (1 - c (Fin.castLE hL k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : - (∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ)),
          (hρ.eigenvalues₀ m - μcut) * c m) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ)),
          (μcut - hρ.eigenvalues₀ m) * c m := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hnonneg1 : 0 ≤ ∑ k : Fin L,
      (hρ.eigenvalues₀ (Fin.castLE hL k) - μcut) * (1 - c (Fin.castLE hL k)) := by
    refine Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr (hc_le_one _))
    refine hρ.eigenvalues₀_antitone ?_
    simp only [Fin.le_def, Fin.val_castLE, cutIdx]
    omega
  have hnonneg2 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card ι) ↦ L ≤ (m : ℕ)),
      (μcut - hρ.eigenvalues₀ m) * c m := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine mul_nonneg (sub_nonneg.mpr (hρ.eigenvalues₀_antitone ?_)) (hc_nonneg m)
    simp only [Fin.le_def, Fin.val_castLE, cutIdx]
    omega
  have hsum2_zero := (add_eq_zero_iff_of_nonneg hnonneg1 hnonneg2).mp hzero_id |>.2
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine mul_nonneg (sub_nonneg.mpr (hρ.eigenvalues₀_antitone ?_)) (hc_nonneg m)
    simp only [Fin.le_def, Fin.val_castLE, cutIdx]
    omega).mp hsum2_zero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hgap_pos : 0 < μcut - hρ.eigenvalues₀ j := by
    have hlt_cut : hρ.eigenvalues₀ ⟨L, hLt⟩ < μcut := hgap hLpos hLt
    have hle_L : hρ.eigenvalues₀ j ≤ hρ.eigenvalues₀ ⟨L, hLt⟩ :=
      hρ.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)
    linarith
  have hcj_zero : c j = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hgap_pos.ne'
  have hsq_zero : ‖inner ℂ (b j) (w i)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hcj_zero i (Finset.mem_univ _)
  rw [← hb_apply j]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- **Global optimality characterization (signal projector recovery).** If `q : Fin L → ℝ` is
antitone and positive, and either `L = card ι` or there is a strict spectral gap
`hρ.eigenvalues₀ ⟨L, hLt⟩ < hρ.eigenvalues₀ (Fin.castLE hL ⟨L - 1, _⟩)`, then at any global
maximizer `U` of `weightedSpectralObjective ρ Φ q`, the orthogonal projector
`(U * Φ) * (U * Φ)ᴴ` equals `topSpectralProjector hρ hL`. -/
theorem signalProjector_eq_of_weightedSpectralObjective_eq
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    {q : Fin L → ℝ} (hq_anti : Antitone q) (hq_pos : ∀ i, 0 < q i)
    (hgap : ∀ (hL0 : 0 < L) (hLt : L < Fintype.card ι),
      hρ.eigenvalues₀ ⟨L, hLt⟩ <
        hρ.eigenvalues₀ (Fin.castLE hL ⟨L - 1, Nat.sub_lt hL0 Nat.one_pos⟩))
    {U : Matrix.unitaryGroup ι ℂ}
    (hU : weightedSpectralObjective ρ Φ q U =
      ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)) :
    ((U : Matrix ι ι ℂ) * Φ) * ((U : Matrix ι ι ℂ) * Φ)ᴴ = topSpectralProjector hρ hL := by
  let W : Matrix ι (Fin L) ℂ := (U : Matrix ι ι ℂ) * Φ
  have hW : W ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L) :=
    PaperLib.Matrix.unitary_mul_mem_complexStiefelSet U hΦ
  have hsum := sum_diag_eq_sum_eigenvalues₀_of_weighted_eq hρ hL hΦ hq_anti hq_pos hU
  have horth := orthogonal_tail_of_sum_diag_eq hρ hL hW hgap hsum
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let V : Matrix ι (Fin L) ℂ :=
    Matrix.of fun i j ↦ (hρ.eigenvectorUnitary : Matrix ι ι ℂ) i (e (Fin.castLE hL j))
  let M : Matrix (Fin L) (Fin L) ℂ := Vᴴ * W
  have hW_eq : W = V * M := by
    ext r i
    let b : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
      hρ.eigenvectorBasis.reindex e.symm
    let wi : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun s ↦ W s i)
    have hrepr := congr_fun (congrArg WithLp.ofLp (b.sum_repr' wi)) r
    have huniv : (Finset.univ : Finset (Fin (Fintype.card ι))) =
        (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < L)) ∪
        (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ L ≤ (j : ℕ))) := by
      ext j
      simp [lt_or_ge (j : ℕ) L]
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < L))
        (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ L ≤ (j : ℕ))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_le_of_gt h1 h2
    rw [huniv, Finset.sum_union hdisj] at hrepr
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
    have htail_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ L ≤ (j : ℕ)),
        inner ℂ (b j) wi * (b j) r = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hij : inner ℂ (b j) wi = 0 := by simpa [b, wi] using horth j hj i
      rw [hij, zero_mul]
    rw [htail_zero, add_zero] at hrepr
    have hhead : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < L),
        inner ℂ (b j) wi * (b j) r = (V * M) r i := by
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun (k : Fin L) _ ↦ Fin.castLE hL k) (fun k _ ↦ by simp)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hL h) (fun j hj ↦ ?_) (fun k _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · have hVrk : V r k = (b (Fin.castLE hL k)) r := by
          simp [V, b, e]
        have hMki : M k i = inner ℂ (b (Fin.castLE hL k)) wi := by
          rw [EuclideanSpace.inner_toLp_toLp]
          simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, V, b, e,
            OrthonormalBasis.reindex_apply, Equiv.symm_symm,
            Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, Pi.star_apply,
            RCLike.star_def, Matrix.of_apply]
          refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
        rw [hVrk, hMki, mul_comm]
    exact (hrepr.symm.trans hhead)
  have hM_left : Mᴴ * M = 1 := by
    rw [PaperLib.Matrix.mem_complexStiefelSet_iff] at hW
    calc Mᴴ * M = (Vᴴ * W)ᴴ * (Vᴴ * W) := rfl
      _ = Wᴴ * (V * (Vᴴ * W)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Wᴴ * (V * M) := rfl
      _ = Wᴴ * W := by rw [← hW_eq]
      _ = 1 := hW
  have hM_mem : M ∈ Matrix.unitaryGroup (Fin L) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hM_left)
  have hM_right : M * Mᴴ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self ⟨M, hM_mem⟩
  calc W * Wᴴ = (V * M) * (V * M)ᴴ := by rw [hW_eq]
    _ = V * (M * Mᴴ) * Vᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = V * Vᴴ := by rw [hM_right, Matrix.mul_one]
    _ = topSpectralProjector hρ hL := rfl

/-- Under the hypotheses of `signalProjector_eq_of_weightedSpectralObjective_eq`, the range of
`((U : Matrix ι ι ℂ) * Φ).toEuclideanLin` equals the range of
`(topSpectralProjector hρ hL).toEuclideanLin`. -/
theorem range_toEuclideanLin_eq_of_weightedSpectralObjective_eq
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    {q : Fin L → ℝ} (hq_anti : Antitone q) (hq_pos : ∀ i, 0 < q i)
    (hgap : ∀ (hL0 : 0 < L) (hLt : L < Fintype.card ι),
      hρ.eigenvalues₀ ⟨L, hLt⟩ <
        hρ.eigenvalues₀ (Fin.castLE hL ⟨L - 1, Nat.sub_lt hL0 Nat.one_pos⟩))
    {U : Matrix.unitaryGroup ι ℂ}
    (hU : weightedSpectralObjective ρ Φ q U =
      ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)) :
    LinearMap.range ((U : Matrix ι ι ℂ) * Φ).toEuclideanLin =
      LinearMap.range (topSpectralProjector hρ hL).toEuclideanLin := by
  have hproj := signalProjector_eq_of_weightedSpectralObjective_eq
    hρ hL hΦ hq_anti hq_pos hgap hU
  let W : Matrix ι (Fin L) ℂ := (U : Matrix ι ι ℂ) * Φ
  have hW : Wᴴ * W = 1 := (PaperLib.Matrix.mem_complexStiefelSet_iff W).mp
    (PaperLib.Matrix.unitary_mul_mem_complexStiefelSet U hΦ)
  rw [← hproj]
  ext x
  simp only [LinearMap.mem_range, Matrix.toLpLin_apply]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 (W *ᵥ y.ofLp), ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 (Wᴴ *ᵥ y.ofLp), ?_⟩⟩
  · rw [← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change WithLp.toLp 2 ((W * (Wᴴ * W)) *ᵥ y.ofLp) = WithLp.toLp 2 (W *ᵥ y.ofLp)
    rw [hW, Matrix.mul_one]
  · rw [← hy, Matrix.mulVec_mulVec]

/-- **Global optimality characterization (individual eigenvector recovery).** If `q : Fin L → ℝ`
is strictly antitone and positive, the top `L` eigenvalues of `ρ` are strictly decreasing, and there
is a spectral gap above the remaining eigenvalues when `L < card ι`, then every column
`k ↦ ((U : Matrix ι ι ℂ) * Φ) k i` at a global maximizer `U` is an exact eigenvector of `ρ` with
eigenvalue `hρ.eigenvalues₀ (Fin.castLE hL i)`. -/
theorem isEigenvector_of_weightedSpectralObjective_eq
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {L : ℕ} (hL : L ≤ Fintype.card ι)
    {Φ : Matrix ι (Fin L) ℂ} (hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L))
    {q : Fin L → ℝ} (hq_strict : StrictAnti q) (hq_pos : ∀ i, 0 < q i)
    (hstrict_top : ∀ i j : Fin L, i < j →
      hρ.eigenvalues₀ (Fin.castLE hL j) < hρ.eigenvalues₀ (Fin.castLE hL i))
    (hgap : ∀ (hL0 : 0 < L) (hLt : L < Fintype.card ι),
      hρ.eigenvalues₀ ⟨L, hLt⟩ <
        hρ.eigenvalues₀ (Fin.castLE hL ⟨L - 1, Nat.sub_lt hL0 Nat.one_pos⟩))
    {U : Matrix.unitaryGroup ι ℂ}
    (hU : weightedSpectralObjective ρ Φ q U =
      ∑ i : Fin L, q i * hρ.eigenvalues₀ (Fin.castLE hL i)) (i : Fin L) :
    ρ *ᵥ (fun k ↦ ((U : Matrix ι ι ℂ) * Φ) k i) =
      (hρ.eigenvalues₀ (Fin.castLE hL i) : ℂ) •
        (fun k ↦ ((U : Matrix ι ι ℂ) * Φ) k i) := by
  let W : Matrix ι (Fin L) ℂ := (U : Matrix ι ι ℂ) * Φ
  have hW : W ∈ PaperLib.Matrix.complexStiefelSet ι (Fin L) :=
    PaperLib.Matrix.unitary_mul_mem_complexStiefelSet U hΦ
  have hsum := sum_diag_eq_sum_eigenvalues₀_of_weighted_eq
    hρ hL hΦ hq_strict.antitone hq_pos hU
  have horth_tail := orthogonal_tail_of_sum_diag_eq hρ hL hW hgap hsum
  have heig_diag := eq_eigenvalues₀_of_weightedSpectralObjective_eq
    hρ hL hΦ hq_strict hq_pos hU
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let b : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
    hρ.eigenvectorBasis.reindex e.symm
  let w : Fin L → EuclideanSpace ℂ ι := fun k ↦ WithLp.toLp 2 (fun r ↦ W r k)
  have hw : Orthonormal ℂ w := PaperLib.Matrix.orthonormal_cols_of_mem_complexStiefelSet hW
  have horth_all : ∀ n : ℕ, ∀ hn : n < L, ∀ j : Fin (Fintype.card ι),
      (j : ℕ) ≠ n → inner ℂ (b j) (w ⟨n, hn⟩) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn j hjn
      let idx : Fin L := ⟨n, hn⟩
      have hprev : ∀ m : ℕ, ∀ hm : m < n,
          inner ℂ (b (Fin.castLE hL ⟨m, hm.trans hn⟩)) (w idx) = 0 := by
        intro m hm
        let idxm : Fin L := ⟨m, hm.trans hn⟩
        have hwm_repr :
            w idxm = inner ℂ (b (Fin.castLE hL idxm)) (w idxm) • b (Fin.castLE hL idxm) := by
          conv_lhs => rw [← b.sum_repr' (w idxm)]
          refine Finset.sum_eq_single (Fin.castLE hL idxm) (fun r _ hr ↦ ?_) (fun hmem ↦ ?_)
          · have hrn : (r : ℕ) ≠ m := fun h ↦ hr (Fin.ext h)
            rw [ih m hm (hm.trans hn) r hrn, zero_smul]
          · exact absurd (Finset.mem_univ _) hmem
        have hcoeff_ne : inner ℂ (b (Fin.castLE hL idxm)) (w idxm) ≠ 0 := by
          intro h0
          have hwm0 : w idxm = 0 := by rw [hwm_repr, h0, zero_smul]
          have hnorm1 : ‖w idxm‖ = 1 := hw.1 idxm
          rw [hwm0, norm_zero] at hnorm1
          exact zero_ne_one hnorm1
        have horth_w : inner ℂ (w idxm) (w idx) = 0 := hw.2 (Fin.ne_of_lt hm)
        rw [hwm_repr, inner_smul_left, ← RCLike.star_def] at horth_w
        exact (mul_eq_zero.mp horth_w).resolve_left (star_ne_zero.mpr hcoeff_ne)
      have hdiff_zero : ∑ r : Fin (Fintype.card ι),
          (hρ.eigenvalues₀ (Fin.castLE hL idx) - hρ.eigenvalues₀ r) *
            ‖inner ℂ (b r) (w idx)‖ ^ 2 = 0 := by
        have hexp : RCLike.re ((Wᴴ * ρ * W) idx idx) =
            ∑ r : Fin (Fintype.card ι), hρ.eigenvalues₀ r * ‖inner ℂ (b r) (w idx)‖ ^ 2 := by
          rw [← PaperLib.Matrix.inner_toEuclideanLin_col_eq W idx]
          simpa [b, w] using re_inner_toEuclideanLin_eq_sum_eigenvalues₀ hρ (w idx)
        have hnorm_sum : ∑ r : Fin (Fintype.card ι), ‖inner ℂ (b r) (w idx)‖ ^ 2 = 1 := by
          rw [b.sum_sq_norm_inner_right (w idx), hw.1 idx, one_pow]
        have hconst : ∑ r : Fin (Fintype.card ι),
            hρ.eigenvalues₀ (Fin.castLE hL idx) * ‖inner ℂ (b r) (w idx)‖ ^ 2 =
            hρ.eigenvalues₀ (Fin.castLE hL idx) := by
          rw [← Finset.mul_sum, hnorm_sum, mul_one]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        linarith [heig_diag idx, hexp, hconst]
      have hterms_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin (Fintype.card ι))),
          0 ≤ (hρ.eigenvalues₀ (Fin.castLE hL idx) - hρ.eigenvalues₀ r) *
            ‖inner ℂ (b r) (w idx)‖ ^ 2 := by
        intro r _
        rcases lt_trichotomy (r : ℕ) n with hrn | rfl | hnr
        · have hrL : (r : ℕ) < L := hrn.trans hn
          have hr_eq : r = Fin.castLE hL ⟨r.1, hrL⟩ := Fin.ext rfl
          rw [hr_eq, hprev r.1 hrn]
          simp
        · have hr_eq : r = Fin.castLE hL idx := Fin.ext rfl
          simp [hr_eq]
        · by_cases hrL : (r : ℕ) < L
          · have hlt_eig : hρ.eigenvalues₀ r < hρ.eigenvalues₀ (Fin.castLE hL idx) := by
              have hr_eq : r = Fin.castLE hL ⟨r.1, hrL⟩ := Fin.ext rfl
              rw [hr_eq]
              exact hstrict_top idx ⟨r.1, hrL⟩ hnr
            exact mul_nonneg (sub_nonneg.mpr hlt_eig.le) (sq_nonneg _)
          · have hLle : L ≤ (r : ℕ) := Nat.le_of_not_lt hrL
            have htail : inner ℂ (b r) (w idx) = 0 := by
              simpa [b, w] using horth_tail r hLle idx
            rw [htail]
            simp
      have hj_term := (Finset.sum_eq_zero_iff_of_nonneg hterms_nonneg).mp
        hdiff_zero j (Finset.mem_univ _)
      rcases lt_trichotomy (j : ℕ) n with hjn' | hjn' | hnj
      · have hj_eq : j = Fin.castLE hL ⟨j.1, hjn'.trans hn⟩ := Fin.ext rfl
        rw [hj_eq]
        exact hprev j.1 hjn'
      · exact absurd hjn' hjn
      · by_cases hjL : (j : ℕ) < L
        · have hlt_eig : hρ.eigenvalues₀ j < hρ.eigenvalues₀ (Fin.castLE hL idx) := by
            have hj_eq : j = Fin.castLE hL ⟨j.1, hjL⟩ := Fin.ext rfl
            rw [hj_eq]
            exact hstrict_top idx ⟨j.1, hjL⟩ hnj
          have hpos : 0 < hρ.eigenvalues₀ (Fin.castLE hL idx) - hρ.eigenvalues₀ j :=
            sub_pos.mpr hlt_eig
          have hsq0 : ‖inner ℂ (b j) (w idx)‖ ^ 2 = 0 :=
            (mul_eq_zero.mp hj_term).resolve_left hpos.ne'
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        · exact by simpa [b, w] using horth_tail j (Nat.le_of_not_lt hjL) idx
  have hwi_repr : w i = inner ℂ (b (Fin.castLE hL i)) (w i) • b (Fin.castLE hL i) := by
    conv_lhs => rw [← b.sum_repr' (w i)]
    refine Finset.sum_eq_single (Fin.castLE hL i) (fun r _ hr ↦ ?_) (fun hmem ↦ ?_)
    · have hri : (r : ℕ) ≠ i.1 := fun h ↦ hr (Fin.ext h)
      rw [horth_all i.1 i.2 r hri, zero_smul]
    · exact absurd (Finset.mem_univ _) hmem
  have hvec_eq : (fun k ↦ W k i) =
      inner ℂ (b (Fin.castLE hL i)) (w i) • ⇑(hρ.eigenvectorBasis (e (Fin.castLE hL i))) := by
    ext k
    have hk := congr_fun (congrArg WithLp.ofLp hwi_repr) k
    simpa [w, b, smul_eq_mul] using hk
  ext k
  have hk_mul := congr_fun (hρ.mulVec_eigenvectorBasis (e (Fin.castLE hL i))) k
  rw [hρ.eigenvalues_apply_equivOfCardEq (Fin.castLE hL i)] at hk_mul
  simp only [W, hvec_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul] at hk_mul ⊢
  rw [hk_mul]
  ring

end WeightedKyFanTheorem

/-! ### Concrete Finite-Dimensional Witnesses -/

section Witnesses

private lemma isHermitian_eigenvalues₀_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Antitone d)
    (hD : (Matrix.diagonal fun i : Fin k ↦ (d i : ℂ)).IsHermitian)
    (i : Fin (Fintype.card (Fin k))) :
    hD.eigenvalues₀ i = d (Fin.cast (Fintype.card_fin k) i) := by
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun r ↦ (d r : ℂ)
  let w := (EuclideanSpace.basisFun (Fin k) ℂ).reindex (finCongr (Fintype.card_fin k)).symm
  let μ : Fin (Fintype.card (Fin k)) → ℝ := fun r ↦ d (Fin.cast (Fintype.card_fin k) r)
  have hw : ∀ r, D.toEuclideanLin (w r) = (μ r : ℂ) • w r := fun r ↦ by
    have hs : w r = EuclideanSpace.single (Fin.cast (Fintype.card_fin k) r) (1 : ℂ) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]
    ext a
    simp only [Matrix.toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply,
      smul_eq_mul, D, Matrix.diagonal_mulVec_single, mul_one, Pi.single_apply, μ]
    split_ifs <;> simp
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace w
    (fun _ _ hrs ↦ hd (by simpa only [Fin.le_def, Fin.val_cast] using hrs)) hw
  simpa only [Matrix.IsHermitian.eigenvalues₀, μ] using congrFun heq i

/- Concrete 4-dimensional quantum state witness (`ρ = diag(0.4, 0.3, 0.2, 0.1)`,
`q = ![4, 3, 2, 1]`): `ρ` and `weightedBasisDensity Φ q` are density matrices, `U_opt = 1`
attains the exact weighted Ky Fan maximum `3` (with normalized trace cost `3 / 10`), while
swapping the first two basis vectors yields a strictly smaller objective `29 / 10 < 3`. -/
example :
    ∃ (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : ρ.IsHermitian)
      (Φ : Matrix (Fin 4) (Fin 4) ℂ) (q : Fin 4 → ℝ)
      (U_opt U_sub : Matrix.unitaryGroup (Fin 4) ℂ),
      ρ = Matrix.diagonal (fun i : Fin 4 ↦ ((![0.4, 0.3, 0.2, 0.1] : Fin 4 → ℝ) i : ℂ)) ∧
      q = ![4, 3, 2, 1] ∧
      ρ.IsDensityMatrix ∧
      (∀ i : Fin 4, hρ.eigenvalues₀ i = ![0.4, 0.3, 0.2, 0.1] i) ∧
      Φ ∈ PaperLib.Matrix.complexStiefelSet (Fin 4) (Fin 4) ∧
      StrictAnti q ∧ (∀ i, 0 < q i) ∧
      (weightedBasisDensity Φ q).IsDensityMatrix ∧
      weightedSpectralObjective ρ Φ q U_opt =
        ∑ i : Fin 4, q i * hρ.eigenvalues₀ (Fin.castLE le_rfl i) ∧
      weightedSpectralObjective ρ Φ q U_opt = 3 ∧
      weightedSpectralCost ρ Φ q U_opt = 3 / 10 ∧
      weightedSpectralObjective ρ Φ q U_sub < weightedSpectralObjective ρ Φ q U_opt := by
  let d : Fin 4 → ℝ := ![0.4, 0.3, 0.2, 0.1]
  let ρ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hρ : ρ.IsHermitian := by
    ext i j
    simp only [ρ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  let Φ : Matrix (Fin 4) (Fin 4) ℂ := 1
  let q : Fin 4 → ℝ := ![4, 3, 2, 1]
  let swapMat : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hswap : swapMat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapMat, Matrix.mul_apply, Fin.sum_univ_four]
  let U_sub : Matrix.unitaryGroup (Fin 4) ℂ := ⟨swapMat, hswap⟩
  have hd_anti : Antitone d := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d] <;> norm_num
  have heig : ∀ i : Fin (Fintype.card (Fin 4)),
      hρ.eigenvalues₀ i = d (Fin.cast (Fintype.card_fin 4) i) :=
    isHermitian_eigenvalues₀_diagonal hd_anti hρ
  refine ⟨ρ, hρ, Φ, q, 1, U_sub, rfl, rfl, ?_, fun i ↦ heig i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [RCLike.nonneg_iff]
      fin_cases i <;> simp [d] <;> norm_num
    · simp only [ρ, Matrix.trace_diagonal, Fin.sum_univ_four, d]
      norm_num
  · simp [Φ]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [q] <;> norm_num
  · intro i
    fin_cases i <;> norm_num [q]
  · refine weightedBasisDensity_isDensityMatrix (by simp [Φ]) (fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [q]
    · simp [Fin.sum_univ_four, q]
      norm_num
  · simp only [weightedSpectralObjective_one, Φ, ρ, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heig (Fin.castLE le_rfl i)]
    rfl
  · simp [weightedSpectralObjective_one, Φ, ρ, Fin.sum_univ_four, q, d]
    norm_num
  · simp [weightedSpectralCost_one, Φ, ρ, Fin.sum_univ_four, q, d, Matrix.trace]
    norm_num
  · have hopt : weightedSpectralObjective ρ Φ q 1 = 3 := by
      simp [weightedSpectralObjective_one, Φ, ρ, Fin.sum_univ_four, q, d]
      norm_num
    have hsub : weightedSpectralObjective ρ Φ q U_sub = 29 / 10 := by
      simp [weightedSpectralObjective_def, U_sub, Φ, ρ, swapMat, Fin.sum_univ_four,
        Matrix.mul_apply, Matrix.conjTranspose_apply, q, d]
      norm_num
    linarith

/- Concrete 3-dimensional strict-gap witness (`ρ = diag(3, 2, 0)`, `L = 2 < 3`,
`q = ![2, 1]`, and Pythagorean orthonormal 2-frame `Φ`): `ρ` has a strict spectral gap
`λ₁(ρ) = 2 > 0 = λ₂(ρ)` and distinct top eigenvalues `λ₀(ρ) = 3 > 2 = λ₁(ρ)`. At `U = 1`,
`Φ` already spans the top-2 eigenspace (`(1 * Φ) * (1 * Φ)ᴴ = topSpectralProjector hρ hL`)
yet achieves strictly suboptimal weighted objective `184 / 25 < 8`, whereas the Pythagorean
unitary `U_opt` attains `8`, recovers `topSpectralProjector hρ hL`, and recovers the exact
top-2 eigenvectors of `ρ`. -/
example :
    ∃ (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.IsHermitian)
      (Φ : Matrix (Fin 3) (Fin 2) ℂ) (q : Fin 2 → ℝ)
      (U_opt U_sub : Matrix.unitaryGroup (Fin 3) ℂ),
      ρ = Matrix.diagonal (fun i : Fin 3 ↦ ((![3, 2, 0] : Fin 3 → ℝ) i : ℂ)) ∧
      q = ![2, 1] ∧
      Φ ∈ PaperLib.Matrix.complexStiefelSet (Fin 3) (Fin 2) ∧
      StrictAnti q ∧ (∀ i, 0 < q i) ∧
      hρ.eigenvalues₀ ⟨2, by decide⟩ <
        hρ.eigenvalues₀ (Fin.castLE (by decide : 2 ≤ Fintype.card (Fin 3)) ⟨1, by decide⟩) ∧
      weightedSpectralObjective ρ Φ q U_opt =
        ∑ i : Fin 2, q i *
          hρ.eigenvalues₀ (Fin.castLE (by decide : 2 ≤ Fintype.card (Fin 3)) i) ∧
      weightedSpectralObjective ρ Φ q U_opt = 8 ∧
      weightedSpectralObjective ρ Φ q U_sub < weightedSpectralObjective ρ Φ q U_opt ∧
      ((U_sub : Matrix (Fin 3) (Fin 3) ℂ) * Φ) *
        ((U_sub : Matrix (Fin 3) (Fin 3) ℂ) * Φ)ᴴ =
        topSpectralProjector hρ (by decide : 2 ≤ Fintype.card (Fin 3)) ∧
      ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ) *
        ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ)ᴴ =
        topSpectralProjector hρ (by decide : 2 ≤ Fintype.card (Fin 3)) ∧
      ∀ i : Fin 2,
        ρ *ᵥ (fun k ↦ ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ) k i) =
          (hρ.eigenvalues₀ (Fin.castLE (by decide : 2 ≤ Fintype.card (Fin 3)) i) : ℂ) •
            (fun k ↦ ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ) k i) := by
  let d : Fin 3 → ℝ := ![3, 2, 0]
  let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hρ : ρ.IsHermitian := by
    ext i j
    simp only [ρ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hd_anti : Antitone d := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d]
    norm_num
  have heig : ∀ i : Fin (Fintype.card (Fin 3)),
      hρ.eigenvalues₀ i = d (Fin.cast (Fintype.card_fin 3) i) :=
    isHermitian_eigenvalues₀_diagonal hd_anti hρ
  let Φ : Matrix (Fin 3) (Fin 2) ℂ :=
    !![(3 / 5 : ℂ), 4 / 5; 4 / 5, -(3 / 5); 0, 0]
  have hΦ : Φ ∈ PaperLib.Matrix.complexStiefelSet (Fin 3) (Fin 2) := by
    rw [PaperLib.Matrix.mem_complexStiefelSet_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Φ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        map_div₀, Complex.conj_ofNat]; norm_num)
  let q : Fin 2 → ℝ := ![2, 1]
  have hq_strict : StrictAnti q := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [q]
  have hq_pos : ∀ i : Fin 2, 0 < q i := fun i ↦ by
    fin_cases i <;> norm_num [q]
  let uMat : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(3 / 5 : ℂ), 4 / 5, 0; 4 / 5, -(3 / 5), 0; 0, 0, 1]
  have huMat : uMat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uMat, Matrix.mul_apply, Fin.sum_univ_three, map_div₀, Complex.conj_ofNat]
    all_goals norm_num
  let U_opt : Matrix.unitaryGroup (Fin 3) ℂ := ⟨uMat, huMat⟩
  have hL : 2 ≤ Fintype.card (Fin 3) := by decide
  have hgap : hρ.eigenvalues₀ ⟨2, by decide⟩ <
      hρ.eigenvalues₀ (Fin.castLE hL ⟨1, by decide⟩) := by
    rw [heig, heig]
    simp [d]
  have hopt_val : weightedSpectralObjective ρ Φ q U_opt = 8 := by
    simp [weightedSpectralObjective_def, U_opt, uMat, Φ, ρ, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.conjTranspose_apply, q, d]
    norm_num
  have hopt_eq : weightedSpectralObjective ρ Φ q U_opt =
      ∑ i : Fin 2, q i * hρ.eigenvalues₀ (Fin.castLE hL i) := by
    rw [hopt_val]
    simp only [heig, Fin.sum_univ_two, q, d]
    norm_num
  have hsub_val : weightedSpectralObjective ρ Φ q 1 = 184 / 25 := by
    simp [weightedSpectralObjective_one, Φ, ρ, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.conjTranspose_apply, q, d]
    norm_num
  have hproj_opt : ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ) *
      ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ)ᴴ = topSpectralProjector hρ hL :=
    signalProjector_eq_of_weightedSpectralObjective_eq
      hρ hL hΦ hq_strict.antitone hq_pos (fun _ _ ↦ hgap) hopt_eq
  have hproj_sub : (((1 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Φ) *
      (((1 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Φ)ᴴ =
      topSpectralProjector hρ hL := by
    rw [← hproj_opt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_opt, uMat, Φ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, map_div₀, Complex.conj_ofNat]
    all_goals norm_num
  have heigvec_opt : ∀ i : Fin 2,
      ρ *ᵥ (fun k ↦ ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ) k i) =
        (hρ.eigenvalues₀ (Fin.castLE hL i) : ℂ) •
          (fun k ↦ ((U_opt : Matrix (Fin 3) (Fin 3) ℂ) * Φ) k i) := by
    refine isEigenvector_of_weightedSpectralObjective_eq
      hρ hL hΦ hq_strict hq_pos (fun a b hab ↦ ?_) (fun _ _ ↦ hgap) hopt_eq
    rw [heig, heig]
    fin_cases a <;> fin_cases b <;> simp_all [d]
    norm_num
  exact ⟨ρ, hρ, Φ, q, U_opt, 1, rfl, rfl, hΦ, hq_strict, hq_pos, hgap, hopt_eq, hopt_val,
    by linarith, hproj_sub, hproj_opt, heigvec_opt⟩

end Witnesses

end PaperLib.QuantumInformation
