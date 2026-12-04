/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

/-!
# Consensus Gossip Laplacians, Network Condition Numbers, and Kronecker Range Identities

A real symmetric positive semidefinite matrix $W \in \mathbb{R}^{\iota \times \iota}$ is a
**consensus gossip matrix** (connected graph Laplacian / consensus operator) when its kernel
consists precisely of the constant vectors $\mathrm{span}\{\mathbf{1}\}$. Its **gossip condition
number** $\kappa_W = \lambda_{\max}(W) / \lambda_{\min}^+(W)$ (equal to $1$ on networks of size at
most $1$) governs decentralized communication complexity, while its Kronecker lift
$W \otimes I_E$ on `PiLp 2 (fun _ : ι ↦ E)` has kernel equal to the consensus subspace
$\{u \mid \exists z \in E,\, \forall i,\, u_i = z\}$ and range equal to the zero-sum subspace
$\{r \mid \sum_{i \in \iota} r_i = 0\} = \ker(E_\iota)$ for every real inner product space $E$.

Within PaperLib, all results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.IsConsensusGossipMatrix`: symmetric positive semidefinite matrices `W` satisfying
  `W *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c`.
* `Matrix.gossipConditionNumber`: network spectral condition number
  `largestEigenvalue hW / secondSmallestEigenvalue hW hcard` for `2 ≤ Fintype.card ι` (and `1`
  when `Fintype.card ι ≤ 1` or `¬ W.IsHermitian`).

## Main results

* `Matrix.IsConsensusGossipMatrix.posSemidef`, `Matrix.IsConsensusGossipMatrix.isHermitian`,
  `Matrix.IsConsensusGossipMatrix.isSymm`, `Matrix.IsConsensusGossipMatrix.mulVec_const`,
  `Matrix.IsConsensusGossipMatrix.mulVec_eq_zero_iff`,
  `Matrix.IsConsensusGossipMatrix.eq_of_mulVec_eq_zero`,
  `Matrix.IsConsensusGossipMatrix.consensusProjMatrix_mul`,
  `Matrix.IsConsensusGossipMatrix.mul_consensusProjMatrix`: symmetry, constant-kernel
  identities, and invariance under left and right multiplication by the centering projection
  `Matrix.consensusProjMatrix ι`.
* `Matrix.gossipConditionNumber_of_card_le_one`,
  `Matrix.IsConsensusGossipMatrix.gossipConditionNumber_eq_div`,
  `Matrix.IsConsensusGossipMatrix.one_le_gossipConditionNumber`,
  `Matrix.IsConsensusGossipMatrix.gossipConditionNumber_pos`: spectral condition number
  characterization and positivity (`1 ≤ Matrix.gossipConditionNumber W`).
* `Matrix.IsConsensusGossipMatrix.kronIdMap_const`,
  `Matrix.IsConsensusGossipMatrix.sum_kronIdMap`,
  `Matrix.IsConsensusGossipMatrix.consensusCoord_kronIdMap`,
  `Matrix.IsConsensusGossipMatrix.kronIdMap_eq_zero_iff`,
  `Matrix.IsConsensusGossipMatrix.mem_ker_kronIdMap_iff`,
  `Matrix.IsConsensusGossipMatrix.mem_range_kronIdMap_iff`,
  `Matrix.IsConsensusGossipMatrix.range_kronIdMap_eq_ker_consensusCoord`,
  `Matrix.IsConsensusGossipMatrix.ker_kronIdMap_congr`,
  `Matrix.IsConsensusGossipMatrix.range_kronIdMap_congr`: exact Kronecker kernel and zero-sum
  range identities and graph-weight invariance over arbitrary real inner product spaces `E`.
* `Matrix.isConsensusGossipMatrix_zero_of_subsingleton`,
  `Matrix.isConsensusGossipMatrix_consensusProjMatrix`,
  `Matrix.gossipConditionNumber_consensusProjMatrix`: single-agent zero-matrix and multi-agent
  centering-projection consensus gossip witnesses.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6 (Ch. 4 & Ch. 7: Hermitian spectra, positive semidefinite matrices, and
  Kronecker structures).
* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, Providence, RI, 1997, ISBN 978-0-8218-0315-8,
  doi:10.1090/cbms/092 (Ch. 1: graph Laplacians, constant nullspace, and second smallest
  eigenvalue).

## Tags

graph Laplacian, gossip matrix, consensus projection, Kronecker product, spectral condition number
-/

public section

noncomputable section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Consensus Gossip Matrices and Network Condition Number -/

section ConsensusGossip

variable {ι : Type*} [Fintype ι]

/-- A real symmetric positive semidefinite matrix $W \in \mathbb{R}^{\iota \times \iota}$ whose
nullspace consists precisely of the constant vectors $c \mathbf{1}$. -/
@[expose] def IsConsensusGossipMatrix (W : Matrix ι ι ℝ) : Prop :=
  W.PosSemidef ∧ ∀ x : ι → ℝ, W *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c

/-- Definitional expansion of `Matrix.IsConsensusGossipMatrix`. -/
theorem isConsensusGossipMatrix_def (W : Matrix ι ι ℝ) :
    IsConsensusGossipMatrix W =
      (W.PosSemidef ∧ ∀ x : ι → ℝ, W *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c) := rfl

/-- Characterization of `Matrix.IsConsensusGossipMatrix`. -/
theorem isConsensusGossipMatrix_iff {W : Matrix ι ι ℝ} :
    IsConsensusGossipMatrix W ↔
      W.PosSemidef ∧ ∀ x : ι → ℝ, W *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := Iff.rfl

/-- Network spectral condition number $\kappa_W = \lambda_{\max}(W) / \lambda_{\min}^+(W)$ when
$|\iota| \ge 2$ and $W$ is Hermitian, and $1$ when $|\iota| \le 1$ or $W$ is not Hermitian. -/
@[expose] def gossipConditionNumber [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if hW : W.IsHermitian then
    (if hcard : 2 ≤ Fintype.card ι then
      have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      largestEigenvalue hW / secondSmallestEigenvalue hW hcard
    else 1)
  else 1

/-- Definitional expansion of `Matrix.gossipConditionNumber`. -/
theorem gossipConditionNumber_def [DecidableEq ι] (W : Matrix ι ι ℝ) :
    gossipConditionNumber W = by
      classical
      exact if hW : W.IsHermitian then
        (if hcard : 2 ≤ Fintype.card ι then
          have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
          largestEigenvalue hW / secondSmallestEigenvalue hW hcard
        else 1)
      else 1 := rfl

/-- On networks with at most one agent (`Fintype.card ι ≤ 1`), `gossipConditionNumber W = 1`. -/
theorem gossipConditionNumber_of_card_le_one [DecidableEq ι] (W : Matrix ι ι ℝ)
    (hcard : Fintype.card ι ≤ 1) : gossipConditionNumber W = 1 := by
  classical
  rw [gossipConditionNumber_def]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

namespace IsConsensusGossipMatrix

variable {W : Matrix ι ι ℝ} (hW : IsConsensusGossipMatrix W)
include hW

/-- Every consensus gossip matrix is positive semidefinite. -/
theorem posSemidef : W.PosSemidef := hW.1

/-- Every consensus gossip matrix is Hermitian. -/
theorem isHermitian : W.IsHermitian := hW.1.isHermitian

/-- Every consensus gossip matrix is symmetric (`Wᵀ = W`). -/
theorem isSymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian

/-- Constant vectors lie in the kernel of `W`. -/
@[simp]
theorem mulVec_const (c : ℝ) : W *ᵥ (fun _ ↦ c) = 0 :=
  (hW.2 _).mpr ⟨c, rfl⟩

/-- Exact constant-vector characterization of `W *ᵥ x = 0`. -/
theorem mulVec_eq_zero_iff (x : ι → ℝ) :
    W *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := hW.2 x

/-- Any vector in the kernel of `W` has equal coordinates across all agents. -/
theorem eq_of_mulVec_eq_zero {x : ι → ℝ} (hx : W *ᵥ x = 0) (i j : ι) : x i = x j := by
  obtain ⟨c, rfl⟩ := (hW.2 x).mp hx
  rfl

/-- Left multiplication by the centering projection leaves `W` invariant. -/
theorem consensusProjMatrix_mul [DecidableEq ι] :
    consensusProjMatrix ι * W = W := by
  have hWr : W *ᵥ consensusUnitVec ι = 0 := by
    simpa [consensusUnitVec_def, Pi.smul_def] using
      hW.mulVec_const (Real.sqrt (Fintype.card ι))⁻¹
  rw [consensusProjMatrix_eq_one_sub_vecMulVec, sub_mul, one_mul, vecMulVec_mul,
    ← mulVec_transpose, hW.isSymm, hWr, vecMulVec_zero, sub_zero]

/-- Right multiplication by the centering projection leaves `W` invariant. -/
theorem mul_consensusProjMatrix [DecidableEq ι] :
    W * consensusProjMatrix ι = W := by
  calc W * consensusProjMatrix ι
      = (consensusProjMatrix ι * W)ᵀ := by
          rw [transpose_mul, transpose_consensusProjMatrix, hW.isSymm]
    _ = Wᵀ := by rw [hW.consensusProjMatrix_mul]
    _ = W := hW.isSymm

/-- For `2 ≤ Fintype.card ι`, `gossipConditionNumber W` equals
`largestEigenvalue / secondSmallestEigenvalue`. -/
theorem gossipConditionNumber_eq_div [DecidableEq ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι) :
    gossipConditionNumber W =
      largestEigenvalue hW.isHermitian / secondSmallestEigenvalue hW.isHermitian hcard := by
  classical
  rw [gossipConditionNumber_def, dite_eq_left hW.isHermitian, dite_eq_left hcard]

/-- Every consensus gossip matrix satisfies `1 ≤ gossipConditionNumber W`. -/
theorem one_le_gossipConditionNumber [DecidableEq ι] : 1 ≤ gossipConditionNumber W := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hpos : 0 < secondSmallestEigenvalue hW.isHermitian hcard :=
      secondSmallestEigenvalue_pos hW.posSemidef (hW.mulVec_const 1)
        (fun _ hx ↦ hW.eq_of_mulVec_eq_zero hx) hcard
    have hle : secondSmallestEigenvalue hW.isHermitian hcard ≤ largestEigenvalue hW.isHermitian :=
      secondSmallestEigenvalue_le_largestEigenvalue hW.isHermitian hcard
    rw [hW.gossipConditionNumber_eq_div hcard]
    exact (one_le_div hpos).mpr hle
  · exact (gossipConditionNumber_of_card_le_one W (by omega)).ge

/-- Every consensus gossip matrix has strictly positive network condition number. -/
theorem gossipConditionNumber_pos [DecidableEq ι] : 0 < gossipConditionNumber W :=
  zero_lt_one.trans_le hW.one_le_gossipConditionNumber

end IsConsensusGossipMatrix

end ConsensusGossip

/-! ### 2. Kronecker Consensus Kernel and Zero-Sum Range Identities -/

section KroneckerNetworkIdentities

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace IsConsensusGossipMatrix

variable {W W' : Matrix ι ι ℝ} (hW : IsConsensusGossipMatrix W)
include hW

/-- Constant agent vectors lie in the kernel of `kronIdMap W`. -/
@[simp]
theorem kronIdMap_const (z : E) :
    kronIdMap W (WithLp.toLp 2 fun _ : ι ↦ z) = 0 := by
  ext i
  have hrow : ∑ j : ι, W i j = 0 := by
    simpa [mulVec, dotProduct] using congrFun (hW.mulVec_const 1) i
  simp [kronIdMap_apply, ← Finset.sum_smul, hrow]

/-- Every output of `kronIdMap W` has zero sum across all agents. -/
theorem sum_kronIdMap (u : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, kronIdMap W u i = 0 := by
  simp only [kronIdMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcol : ∑ i : ι, W i j = 0 := by
    have hsym : ∀ i : ι, W i j = W j i := fun i ↦ congrFun (congrFun hW.isSymm j) i
    simpa [hsym, mulVec, dotProduct] using congrFun (hW.mulVec_const 1) j
  rw [← Finset.sum_smul, hcol, zero_smul]

/-- Every output of `kronIdMap W` has zero normalized consensus coordinate. -/
theorem consensusCoord_kronIdMap (u : PiLp 2 fun _ : ι ↦ E) :
    consensusCoord (kronIdMap W u) = 0 := by
  rw [consensusCoord_apply]
  simp only [consensusUnitVec_apply, ← Finset.smul_sum, hW.sum_kronIdMap, smul_zero]

private theorem mul_disagreementBasis_eq {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) :
    W * R = R * (Rᵀ * W * R) := by
  calc W * R = (consensusProjMatrix ι * W) * R := by rw [hW.consensusProjMatrix_mul]
    _ = (R * Rᵀ * W) * R := by rw [hR.mul_transpose]
    _ = R * (Rᵀ * W * R) := by simp only [Matrix.mul_assoc]

private theorem isUnit_det_reducedMatrix {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) :
    IsUnit (Rᵀ * W * R).det :=
  isUnit_iff_ne_zero.mpr
    (posDef_reducedMatrix hW.posSemidef (hW.mulVec_const 1)
      (fun _ hx ↦ hW.eq_of_mulVec_eq_zero hx) hR).det_pos.ne'

private theorem kronIdMap_consensusEmbed (z : E) :
    kronIdMap W (consensusEmbed (ι := ι) z) = 0 := by
  have hconst : consensusEmbed (ι := ι) z =
      WithLp.toLp 2 (fun _ : ι ↦ (Real.sqrt (Fintype.card ι))⁻¹ • z) := by
    ext i
    simp [consensusEmbed_apply]
  rw [hconst]
  exact hW.kronIdMap_const _

/-- **Kronecker consensus kernel identity**: `(W ⊗ I_E) u = 0` if and only if all agent blocks
`u i` are equal to a common vector `z ∈ E`. -/
theorem kronIdMap_eq_zero_iff (u : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap W u = 0 ↔ ∃ z : E, ∀ i : ι, u i = z := by
  classical
  refine ⟨fun hu ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨0, fun i ↦ isEmptyElim i⟩
    | inr _ =>
      -- Step 1: Decompose `u` into consensus and disagreement coordinates on an orthonormal basis.
      obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := ι)
      set M := Rᵀ * W * R
      have hM_unit : IsUnit M.det := hW.isUnit_det_reducedMatrix hR
      have hdecomp := hR.eq_consensusEmbed_add u
      set c₀ : E := consensusCoord u
      have hRw0 : kronIdMap W (kronIdMap R (disagreementCoord R u)) = 0 := by
        have hsplit : kronIdMap W u =
            kronIdMap W (consensusEmbed c₀) +
              kronIdMap W (kronIdMap R (disagreementCoord R u)) := by
          conv_lhs => rw [hdecomp]
          exact map_add _ _ _
        rw [hu, hW.kronIdMap_consensusEmbed, zero_add] at hsplit
        exact hsplit.symm
      -- Step 2: Reduce via `Rᵀ` and invert `M = Rᵀ * W * R` to force `disagreementCoord R u = 0`.
      have hMw0 : kronIdMap M (disagreementCoord R u) = 0 := by
        have hMker := congrArg (kronIdMap (E := E) Rᵀ) hRw0
        rw [← LinearMap.comp_apply, ← kronIdMap_mul, ← LinearMap.comp_apply, ← kronIdMap_mul,
          map_zero] at hMker
        exact hMker
      have hw0 : disagreementCoord R u = 0 := by
        have hdis := congrArg (kronIdMap (E := E) M⁻¹) hMw0
        rw [← LinearMap.comp_apply, ← kronIdMap_mul, Matrix.nonsing_inv_mul M hM_unit,
          kronIdMap_id, LinearMap.id_apply, map_zero] at hdis
        exact hdis
      have hu' : u = consensusEmbed c₀ := by simpa [c₀, hw0] using hdecomp
      refine ⟨(Real.sqrt (Fintype.card ι))⁻¹ • c₀, fun i ↦ ?_⟩
      conv_lhs => rw [hu']
      simp [consensusEmbed_apply]
  · have hu_eq : u = WithLp.toLp 2 (fun _ : ι ↦ z) := by ext i; exact hz i
    rw [hu_eq]
    exact hW.kronIdMap_const z

/-- Submodule membership form of the Kronecker consensus kernel identity. -/
theorem mem_ker_kronIdMap_iff (u : PiLp 2 fun _ : ι ↦ E) :
    u ∈ LinearMap.ker (kronIdMap (E := E) W) ↔ ∃ z : E, ∀ i : ι, u i = z :=
  hW.kronIdMap_eq_zero_iff u

/-- **Kronecker zero-sum range identity**: a block vector $r \in \ell^2_\iota(E)$ lies in
$\mathrm{Range}(W \otimes I_E)$ if and only if $\sum_{i \in \iota} r_i = 0$. -/
theorem mem_range_kronIdMap_iff (r : PiLp 2 fun _ : ι ↦ E) :
    r ∈ LinearMap.range (kronIdMap (E := E) W) ↔ ∑ i : ι, r i = 0 := by
  classical
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ hW.sum_kronIdMap u, fun hsum ↦ ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine ⟨0, ?_⟩
    ext i
    exact isEmptyElim i
  | inr _ =>
    obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := ι)
    set M := Rᵀ * W * R
    have hM_unit : IsUnit M.det := hW.isUnit_det_reducedMatrix hR
    have hcc0 : consensusCoord r = 0 := by
      rw [consensusCoord_apply]
      simp only [consensusUnitVec_apply, ← Finset.smul_sum, hsum, smul_zero]
    have hr_eq : r = kronIdMap R (disagreementCoord R r) := by
      have hdecomp := hR.eq_consensusEmbed_add r
      simpa [hcc0] using hdecomp
    refine ⟨kronIdMap (R * M⁻¹) (disagreementCoord R r), ?_⟩
    have hmul : W * (R * M⁻¹) = R := by
      calc W * (R * M⁻¹) = (W * R) * M⁻¹ := (Matrix.mul_assoc W R M⁻¹).symm
        _ = (R * M) * M⁻¹ := by rw [hW.mul_disagreementBasis_eq hR]
        _ = R * (M * M⁻¹) := Matrix.mul_assoc R M M⁻¹
        _ = R * (1 : Matrix (Fin (Fintype.card ι - 1)) (Fin (Fintype.card ι - 1)) ℝ) := by
            rw [Matrix.mul_nonsing_inv M hM_unit]
        _ = R := Matrix.mul_one R
    rw [← LinearMap.comp_apply, ← kronIdMap_mul, hmul, ← hr_eq]

/-- On a nonempty network, $\mathrm{Range}(W \otimes I_E) = \ker(E_\iota)$ where $E_\iota$ is the
normalized global-sum operator `Matrix.consensusCoord`. -/
theorem range_kronIdMap_eq_ker_consensusCoord [Nonempty ι] :
    LinearMap.range (kronIdMap (E := E) W) =
      LinearMap.ker (consensusCoord (ι := ι) (E := E)).toLinearMap := by
  ext r
  rw [hW.mem_range_kronIdMap_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    consensusCoord_apply]
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_ne : (Real.sqrt (Fintype.card ι))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  simp only [consensusUnitVec_apply, ← Finset.smul_sum, smul_eq_zero, hinv_ne, false_or]

/-- Any two consensus gossip matrices on `ι` induce the exact same Kronecker kernel. -/
theorem ker_kronIdMap_congr (hW' : IsConsensusGossipMatrix W') :
    LinearMap.ker (kronIdMap (E := E) W) = LinearMap.ker (kronIdMap (E := E) W') := by
  ext u
  rw [hW.mem_ker_kronIdMap_iff, hW'.mem_ker_kronIdMap_iff]

/-- Any two consensus gossip matrices on `ι` induce the exact same Kronecker range. -/
theorem range_kronIdMap_congr (hW' : IsConsensusGossipMatrix W') :
    LinearMap.range (kronIdMap (E := E) W) = LinearMap.range (kronIdMap (E := E) W') := by
  ext r
  rw [hW.mem_range_kronIdMap_iff, hW'.mem_range_kronIdMap_iff]

end IsConsensusGossipMatrix

end KroneckerNetworkIdentities

/-! ### 3. Single-Agent and Complete-Graph Witnesses -/

section Witnesses

/-- On a subsingleton agent set (`Fintype.card ι ≤ 1`), the zero matrix is a consensus gossip
matrix. -/
theorem isConsensusGossipMatrix_zero_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] :
    IsConsensusGossipMatrix (0 : Matrix ι ι ℝ) := by
  refine ⟨PosSemidef.zero, fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ zero_mulVec x⟩⟩
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    exact ⟨x i₀, funext fun i ↦ congrArg x (Subsingleton.elim i i₀)⟩

/-- On any finite agent set, the centering projection matrix `Matrix.consensusProjMatrix ι`
is a consensus gossip matrix. -/
theorem isConsensusGossipMatrix_consensusProjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsConsensusGossipMatrix (consensusProjMatrix ι) :=
  ⟨posSemidef_consensusProjMatrix, consensusProjMatrix_mulVec_eq_zero_iff⟩

private theorem eigenvalues₀_consensusProjMatrix_eq_zero_or_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k : Fin (Fintype.card ι)) :
    (isHermitian_consensusProjMatrix (ι := ι)).eigenvalues₀ k = 0 ∨
      (isHermitian_consensusProjMatrix (ι := ι)).eigenvalues₀ k = 1 := by
  let hHerm := isHermitian_consensusProjMatrix (ι := ι)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let bk := hHerm.eigenvectorBasis (e k)
  let μ := hHerm.eigenvalues₀ k
  have heig : consensusProjMatrix ι *ᵥ ⇑bk = μ • ⇑bk := by
    simpa [bk, μ, IsHermitian.eigenvalues, e] using hHerm.mulVec_eigenvectorBasis (e k)
  have hidem : consensusProjMatrix ι *ᵥ (consensusProjMatrix ι *ᵥ ⇑bk) =
      consensusProjMatrix ι *ᵥ ⇑bk := by
    rw [mulVec_mulVec, consensusProjMatrix_mul_self]
  rw [heig, mulVec_smul, heig, smul_smul] at hidem
  have hbk_ne : (⇑bk : ι → ℝ) ≠ 0 := by
    intro h0
    have hsq : ‖bk‖ ^ 2 = 0 := by rw [PiLp.norm_sq_eq_of_L2]; simp [h0]
    rw [hHerm.eigenvectorBasis.orthonormal.1 (e k), one_pow] at hsq
    norm_num at hsq
  have hsub : (μ * μ - μ) • (⇑bk : ι → ℝ) = 0 := by
    rw [sub_smul, hidem, sub_self]
  rcases smul_eq_zero.mp hsub with hpoly | hzero
  · have hmul : μ * (μ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact (hbk_ne hzero).elim

/-- The centering projection matrix on any finite agent set has network condition number
equal to `1`. -/
theorem gossipConditionNumber_consensusProjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    gossipConditionNumber (consensusProjMatrix ι) = 1 := by
  have hCG : IsConsensusGossipMatrix (consensusProjMatrix ι) :=
    isConsensusGossipMatrix_consensusProjMatrix
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    refine le_antisymm ?_ hCG.one_le_gossipConditionNumber
    have hpos : 0 < secondSmallestEigenvalue hCG.isHermitian hcard :=
      secondSmallestEigenvalue_pos hCG.posSemidef (hCG.mulVec_const 1)
        (fun _ hx ↦ hCG.eq_of_mulVec_eq_zero hx) hcard
    have hmax_le : largestEigenvalue hCG.isHermitian ≤ 1 := by
      rcases eigenvalues₀_consensusProjMatrix_eq_zero_or_one (ι := ι) ⟨0, Fintype.card_pos⟩ with
        h0 | h1
      · change hCG.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1
        linarith
      · exact h1.le
    have hmin_ge : 1 ≤ secondSmallestEigenvalue hCG.isHermitian hcard := by
      rcases eigenvalues₀_consensusProjMatrix_eq_zero_or_one (ι := ι)
          ⟨Fintype.card ι - 2, by omega⟩ with h0 | h1
      · have h0' : secondSmallestEigenvalue hCG.isHermitian hcard = 0 := h0
        exact absurd h0' hpos.ne'
      · exact h1.ge
    rw [hCG.gossipConditionNumber_eq_div hcard, div_le_one hpos]
    exact hmax_le.trans hmin_ge
  · exact gossipConditionNumber_of_card_le_one _ (by omega)

end Witnesses

end Matrix
