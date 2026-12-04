module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev-Accelerated Decentralized Gossip Mixing

Spectral gap, positive-semidefinite gossip-mixing matrices over connected undirected graphs,
Chebyshev-accelerated two-step gossip dynamics on `PiLp 2` over any real inner product space `E`,
exact consensus-mean invariance, and accelerated geometric contraction rate in terms of
`Real.sqrt (Matrix.hermitianSpectralGap ...)`.

## Main declarations

* `Matrix.secondLargestEigenvalue`, `Matrix.secondLargestEigenvalue_def`,
  `Matrix.hermitianSpectralGap`, `Matrix.hermitianSpectralGap_def`.
* `Matrix.IsGossipMixing`, `Matrix.isGossipMixing_def`, `Matrix.isGossipMixing_iff`,
  `Matrix.IsGossipMixing.isHermitian`, `Matrix.IsGossipMixing.isSymm`,
  `Matrix.IsGossipMixing.transpose_mulVec_const_one`, `Matrix.IsGossipMixing.of_connected`.
* `Matrix.eigenvalues_mem_Icc_zero_one`, `Matrix.eigenvalues₀_zero_eq_one`,
  `Matrix.secondLargestEigenvalue_nonneg`, `Matrix.secondLargestEigenvalue_lt_one`,
  `Matrix.hermitianSpectralGap_pos`, `Matrix.hermitianSpectralGap_le_one`.
* `Matrix.chebyshevGossipParam`, `Matrix.chebyshevGossipParam_def`,
  `Matrix.chebyshevGossipParam_zero`, `Matrix.chebyshevGossipParam_nonneg`,
  `Matrix.chebyshevGossipParam_lt_one`, `Matrix.accGossipState`,
  `Matrix.accGossipState_zero`, `Matrix.accGossipState_succ`, `Matrix.accGossip`,
  `Matrix.accGossip_def`, `Matrix.accGossip_zero`.
* `Matrix.finiteMean_kronIdMap_eq`, `Matrix.finiteMean_accGossip`,
  `Matrix.norm_accGossip_sub_mean_le`.
* `Matrix.isGossipMixing_finTwo_witness`, `Matrix.isGossipMixing_completeGraph_witness`,
  `Matrix.not_isGossipMixing_one_finTwo`, `Matrix.not_isGossipMixing_neg_eig_finTwo`.
-/

@[expose] public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Spectral Gap and Gossip-Mixing Matrices -/

section SpectralGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second largest eigenvalue `λ₂(W) = eigenvalues₀ 1` of a Hermitian real matrix when
`2 ≤ card ι`, and `0` when `card ι < 2`. -/
noncomputable def secondLargestEigenvalue {W : Matrix ι ι ℝ} (hW : W.IsHermitian) : ℝ :=
  if h : 2 ≤ Fintype.card ι then hW.eigenvalues₀ ⟨1, by omega⟩ else 0

/-- Definitional unfolding lemma for `Matrix.secondLargestEigenvalue`. -/
theorem secondLargestEigenvalue_def {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    secondLargestEigenvalue hW =
      if h : 2 ≤ Fintype.card ι then hW.eigenvalues₀ ⟨1, by omega⟩ else 0 := rfl

/-- Spectral gap `γ(W) = 1 - λ₂(W)` of a Hermitian real matrix (`1` when `card ι < 2`). -/
noncomputable def hermitianSpectralGap {W : Matrix ι ι ℝ} (hW : W.IsHermitian) : ℝ :=
  1 - secondLargestEigenvalue hW

/-- Definitional unfolding lemma for `Matrix.hermitianSpectralGap`. -/
theorem hermitianSpectralGap_def {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    hermitianSpectralGap hW = 1 - secondLargestEigenvalue hW := rfl

/-- A real matrix `W : Matrix ι ι ℝ` is *gossip mixing* when `W` and `1 - W` are positive
semidefinite, `W` fixes constant vectors (`W *ᵥ 1 = 1`), and `ker (1 - W)` consists solely of
constant vectors. -/
class IsGossipMixing (W : Matrix ι ι ℝ) : Prop where
  /-- `W` is symmetric positive semidefinite. -/
  posSemidef : W.PosSemidef
  /-- `1 - W` is symmetric positive semidefinite (eigenvalues of `W` lie below `1`). -/
  one_sub_posSemidef : (1 - W).PosSemidef
  /-- `W` fixes the all-ones vector. -/
  mulVec_const_one : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1
  /-- Every vector in `ker (1 - W)` is constant across `ι`. -/
  ker_one_sub_le_const : ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j

/-- Definitional characterization of `Matrix.IsGossipMixing`. -/
theorem isGossipMixing_def (W : Matrix ι ι ℝ) :
    IsGossipMixing W ↔
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j :=
  ⟨fun h ↦ ⟨h.posSemidef, h.one_sub_posSemidef, h.mulVec_const_one, h.ker_one_sub_le_const⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp, grind =] theorem isGossipMixing_iff (W : Matrix ι ι ℝ) :
    IsGossipMixing W ↔
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j :=
  isGossipMixing_def W

/-- Every gossip-mixing matrix is Hermitian. -/
theorem IsGossipMixing.isHermitian (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] : W.IsHermitian :=
  hW.posSemidef.isHermitian

/-- Every gossip-mixing matrix is symmetric. -/
theorem IsGossipMixing.isSymm (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] : W.IsSymm :=
  isHermitian_iff_isSymm.mp (IsGossipMixing.isHermitian W)

/-- Every gossip-mixing matrix is column-stochastic (`Wᵀ *ᵥ 1 = 1`). -/
theorem IsGossipMixing.transpose_mulVec_const_one (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] :
    Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  rw [(IsGossipMixing.isSymm W).eq, hW.mulVec_const_one]

private lemma dotProduct_one_sub_mulVec_eq {W : Matrix ι ι ℝ} (hWsym : W.IsSymm)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : ι → ℝ) :
    x ⬝ᵥ ((1 - W) *ᵥ x) = (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
  have hrow : ∀ i : ι, ∑ j : ι, W i j = 1 := fun i ↦ by
    have hi := congrFun hW1 i
    simpa [mulVec, dotProduct] using hi
  have hcol : ∀ j : ι, ∑ i : ι, W i j = 1 := fun j ↦ by
    have hsym : ∀ i, W i j = W j i := fun i ↦ congrFun (congrFun hWsym.eq j) i
    simp_rw [hsym]; exact hrow j
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have hxw : x ⬝ᵥ (W *ᵥ x) = ∑ i, x i * ∑ j, W i j * x j := rfl
  have hexp : (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 =
      (1 / 2 : ℝ) * (∑ i, ∑ j, W i j * x i ^ 2 - 2 * ∑ i, x i * ∑ j, W i j * x j +
        ∑ i, ∑ j, W i j * x j ^ 2) := by
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs1 : ∑ i, ∑ j, W i j * x i ^ 2 = ∑ i, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hrow i, one_mul]
  have hs2 : ∑ i, ∑ j, W i j * x j ^ 2 = ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j, one_mul]
  rw [hexp, hs1, hs2, ← hxw, sub_mulVec, one_mulVec, dotProduct_sub, hxx]; ring

/-- Connected graph bridge: any symmetric PSD row-stochastic matrix with nonnegative entries
that are strictly positive along every edge of a connected graph `G` is gossip mixing. -/
theorem IsGossipMixing.of_connected [Nonempty ι] {G : SimpleGraph ι} (hG : G.Connected)
    {W : Matrix ι ι ℝ} (hWsym : W.IsSymm) (hWpsd : W.PosSemidef) (hWnn : ∀ i j, 0 ≤ W i j)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (hWadj : ∀ i j, G.Adj i j → 0 < W i j) :
    IsGossipMixing W := by
  refine ⟨hWpsd, ?_, hW1, fun x hx i j ↦ ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_one.sub (isHermitian_iff_isSymm.mpr hWsym)) fun x ↦ ?_
    rw [star_trivial, dotProduct_one_sub_mulVec_eq hWsym hW1 x]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hWnn a b) (sq_nonneg _))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hWx : W *ᵥ x = x := (sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hx)).symm
    have hstep : ∀ u v : ι, G.Adj u v → x u = x i₀ → x v = x i₀ := fun u v huv hu ↦ by
      have hrow : ∑ k : ι, W u k = 1 := by simpa [mulVec, dotProduct] using congrFun hW1 u
      have hsum : ∑ k : ι, W u k * (x i₀ - x k) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
        calc x i₀ - ∑ k, W u k * x k = x u - (W *ᵥ x) u := by rw [hu]; rfl
          _ = 0 := by rw [congrFun hWx u, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hWnn u k) (sub_nonneg.mpr (hi₀ k (Finset.mem_univ k)))).mp hsum v
          (Finset.mem_univ v)
      exact (mul_eq_zero.mp hterm).elim (fun h0 ↦ absurd h0 (hWadj u v huv).ne')
        fun hd ↦ (sub_eq_zero.mp hd).symm
    have hconst : ∀ v : ι, x v = x i₀ := fun v ↦ by
      obtain ⟨w⟩ := hG.preconnected i₀ v
      suffices ∀ {a b : ι}, G.Walk a b → x a = x i₀ → x b = x i₀ from this w rfl
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons u m t hum _ ih => exact ih (hstep u m hum ha)
    exact (hconst i).trans (hconst j).symm

private lemma eigenvectorBasis_dotProduct_self {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (i : ι) :
    (hW.eigenvectorBasis i : ι → ℝ) ⬝ᵥ ⇑(hW.eigenvectorBasis i) = 1 := by
  have h : ‖hW.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hW.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h; simpa [dotProduct, sq] using h

private lemma dotProduct_mulVec_spectral_real {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (y : ι → ℝ) :
    y ⬝ᵥ (W *ᵥ y) =
      ∑ k, hW.eigenvalues k * ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ =
      star (hW.eigenvectorUnitary : Matrix ι ι ℝ) := by simp [Matrix.star_eq_conjTranspose]
  have hspec : W = (hW.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hW.eigenvalues *
      star (hW.eigenvectorUnitary : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hW.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]
  simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_unitary {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (y : ι → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hW.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ = hW.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
      (star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

/-- Every eigenvalue of a gossip-mixing matrix lies in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_zero_one {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) (i : ι) :
    0 ≤ hW.eigenvalues i ∧ hW.eigenvalues i ≤ 1 := by
  refine ⟨hgm.posSemidef.eigenvalues_nonneg i, ?_⟩
  let v : ι → ℝ := ⇑(hW.eigenvectorBasis i)
  have hnn : 0 ≤ v ⬝ᵥ ((1 - W) *ᵥ v) := by
    simpa [star_trivial] using hgm.one_sub_posSemidef.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hW.mulVec_eigenvectorBasis i, dotProduct_smul,
    smul_eq_mul, eigenvectorBasis_dotProduct_self hW i, mul_one] at hnn
  linarith

/-- On a nonempty finite domain, the top eigenvalue `eigenvalues₀ 0` of a gossip-mixing matrix
equals `1`. -/
theorem eigenvalues₀_zero_eq_one [Nonempty ι] {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) :
    hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heig0 : hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      hW.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by simp [e, IsHermitian.eigenvalues]
  have hle : hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 :=
    heig0 ▸ (eigenvalues_mem_Icc_zero_one hW _).2
  let r := consensusUnitVec ι
  have hWr : W *ᵥ r = r := by
    simpa [r, consensusUnitVec_def, mulVec_smul] using
      congrArg ((Real.sqrt (Fintype.card ι))⁻¹ • ·) hgm.mulVec_const_one
  have hge : 1 ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    calc (1 : ℝ) = r ⬝ᵥ r := consensusUnitVec_dotProduct_self.symm
      _ = r ⬝ᵥ (W *ᵥ r) := by rw [hWr]
      _ = ∑ k, hW.eigenvalues k *
            ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) k) ^ 2 :=
          dotProduct_mulVec_spectral_real hW r
      _ ≤ ∑ k, hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
            ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hW.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)
      _ = hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (r ⬝ᵥ r) := by
          rw [← Finset.mul_sum, ← dotProduct_self_eq_sum_star_unitary hW r]
      _ = hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
          rw [consensusUnitVec_dotProduct_self, mul_one]
  exact le_antisymm hle hge

/-- For any gossip-mixing matrix, `0 ≤ secondLargestEigenvalue`. -/
theorem secondLargestEigenvalue_nonneg {W : Matrix ι ι ℝ} [IsGossipMixing W]
    (hW : W.IsHermitian) :
    0 ≤ secondLargestEigenvalue hW := by
  rw [secondLargestEigenvalue_def]
  split_ifs with hcard
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig : hW.eigenvalues₀ ⟨1, by omega⟩ = hW.eigenvalues (e ⟨1, by omega⟩) := by
      simp [e, IsHermitian.eigenvalues]
    exact heig ▸ (eigenvalues_mem_Icc_zero_one hW _).1
  · exact le_rfl

/-- For any gossip-mixing matrix, `secondLargestEigenvalue < 1` strictly. -/
theorem secondLargestEigenvalue_lt_one {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) :
    secondLargestEigenvalue hW < 1 := by
  rw [secondLargestEigenvalue_def]
  split_ifs with hcard
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig (k : Fin (Fintype.card ι)) : hW.eigenvalues (e k) = hW.eigenvalues₀ k := by
      simp [e, IsHermitian.eigenvalues]
    let idx0 : Fin (Fintype.card ι) := ⟨0, by omega⟩
    let idx1 : Fin (Fintype.card ι) := ⟨1, by omega⟩
    have h0 : hW.eigenvalues₀ idx0 = 1 := eigenvalues₀_zero_eq_one hW
    have hle : hW.eigenvalues₀ idx1 ≤ 1 := h0 ▸ hW.eigenvalues₀_antitone (Fin.zero_le idx1)
    by_contra hge; push Not at hge
    have h1 : hW.eigenvalues₀ idx1 = 1 := le_antisymm hle hge
    let v₀ : ι → ℝ := ⇑(hW.eigenvectorBasis (e idx0))
    let v₁ : ι → ℝ := ⇑(hW.eigenvectorBasis (e idx1))
    have hker0 : (1 - W) *ᵥ v₀ = 0 := by
      rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, heig idx0, h0, one_smul, sub_self]
    have hker1 : (1 - W) *ᵥ v₁ = 0 := by
      rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, heig idx1, h1, one_smul, sub_self]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hc0 : ∀ i, v₀ i = v₀ i₀ := fun i ↦ hgm.ker_one_sub_le_const v₀ hker0 i i₀
    have hc1 : ∀ i, v₁ i = v₁ i₀ := fun i ↦ hgm.ker_one_sub_le_const v₁ hker1 i i₀
    have h01 : v₀ ⬝ᵥ v₁ = 0 := by
      simpa [v₀, v₁, PiLp.inner_apply, dotProduct, mul_comm] using
        hW.eigenvectorBasis.orthonormal.2 (e.injective.ne (by simp [idx0, idx1])).symm
    have hv0 : v₀ ⬝ᵥ v₀ = 1 := eigenvectorBasis_dotProduct_self hW (e idx0)
    have hv1 : v₁ ⬝ᵥ v₁ = 1 := eigenvectorBasis_dotProduct_self hW (e idx1)
    have hmul : (Fintype.card ι : ℝ) * v₀ i₀ * v₁ i₀ = 0 := by
      simpa [dotProduct, hc0, hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        using h01
    have hsq0 : (Fintype.card ι : ℝ) * (v₀ i₀ * v₀ i₀) = 1 := by
      simpa [dotProduct, hc0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv0
    have hsq1 : (Fintype.card ι : ℝ) * (v₁ i₀ * v₁ i₀) = 1 := by
      simpa [dotProduct, hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv1
    rcases mul_eq_zero.mp hmul with h0' | h1'
    · exact (mul_eq_zero.mp h0').elim (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (fun hzv ↦ by simp [hzv] at hsq0)
    · simp [h1'] at hsq1
  · exact zero_lt_one

/-- For any gossip-mixing matrix, the spectral gap is strictly positive
(`0 < hermitianSpectralGap`). -/
theorem hermitianSpectralGap_pos {W : Matrix ι ι ℝ} [IsGossipMixing W] (hW : W.IsHermitian) :
    0 < hermitianSpectralGap hW :=
  sub_pos.mpr (secondLargestEigenvalue_lt_one hW)

/-- For any gossip-mixing matrix, `hermitianSpectralGap ≤ 1`. -/
theorem hermitianSpectralGap_le_one {W : Matrix ι ι ℝ} [IsGossipMixing W] (hW : W.IsHermitian) :
    hermitianSpectralGap hW ≤ 1 :=
  sub_le_self 1 (secondLargestEigenvalue_nonneg hW)

end SpectralGap

/-! ### 2. Chebyshev-Accelerated Gossip Iteration -/

section ChebyshevGossipDef

/-- Optimal Chebyshev momentum parameter `η(λ) = (1 - √(1 - λ²)) / (1 + √(1 - λ²))`. -/
noncomputable def chebyshevGossipParam (lam : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - lam ^ 2)) / (1 + Real.sqrt (1 - lam ^ 2))

/-- Definitional unfolding lemma for `Matrix.chebyshevGossipParam`. -/
theorem chebyshevGossipParam_def (lam : ℝ) :
    chebyshevGossipParam lam =
      (1 - Real.sqrt (1 - lam ^ 2)) / (1 + Real.sqrt (1 - lam ^ 2)) := rfl

@[simp] theorem chebyshevGossipParam_zero : chebyshevGossipParam 0 = 0 := by
  simp [chebyshevGossipParam]

/-- `Matrix.chebyshevGossipParam lam` is nonnegative for every `lam : ℝ`. -/
theorem chebyshevGossipParam_nonneg (lam : ℝ) : 0 ≤ chebyshevGossipParam lam := by
  rw [chebyshevGossipParam_def]
  have hsq : Real.sqrt (1 - lam ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg lam))).trans_eq Real.sqrt_one
  exact div_nonneg (sub_nonneg.mpr hsq) (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- `Matrix.chebyshevGossipParam lam < 1` whenever `|lam| < 1`. -/
theorem chebyshevGossipParam_lt_one {lam : ℝ} (hlam : |lam| < 1) :
    chebyshevGossipParam lam < 1 := by
  rw [chebyshevGossipParam_def]
  have hsq : lam ^ 2 < 1 := by nlinarith [abs_lt.mp hlam]
  have hs : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  rw [div_lt_one (by linarith)]
  linarith

/-- Two-step state sequence `k ↦ (x_{k-1}, x_k)` for Chebyshev-accelerated gossip with step
`(u, v) ↦ (v, (1 + η) • (W ⊗ I_E) v - η • u)` starting from `(Y, Y)`. -/
def accGossipState {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => (Y, Y)
  | k + 1 =>
    let p := accGossipState W η Y k
    (p.2, (1 + η) • kronIdMap W p.2 - η • p.1)

@[simp] theorem accGossipState_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) :
    accGossipState W η Y 0 = (Y, Y) := rfl

@[simp] theorem accGossipState_succ {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (W : Matrix ι ι ℝ) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    accGossipState W η Y (k + 1) =
      ((accGossipState W η Y k).2,
        (1 + η) • kronIdMap W (accGossipState W η Y k).2 - η • (accGossipState W η Y k).1) := rfl

/-- `K`-th iterate of Chebyshev-accelerated decentralized gossip with parameter
`η = chebyshevGossipParam (secondLargestEigenvalue hW)`. -/
noncomputable def accGossip {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  (accGossipState W (chebyshevGossipParam (secondLargestEigenvalue hW)) Y K).2

/-- Definitional unfolding lemma for `Matrix.accGossip`. -/
theorem accGossip_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E)
    (K : ℕ) :
    accGossip W hW Y K =
      (accGossipState W (chebyshevGossipParam (secondLargestEigenvalue hW)) Y K).2 := rfl

@[simp] theorem accGossip_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (Y : PiLp 2 fun _ : ι ↦ E) :
    accGossip W hW Y 0 = Y := rfl

end ChebyshevGossipDef

/-! ### 3. Mean Invariance and Chebyshev Contraction Rate -/

section ChebyshevContraction

section MeanInvariance

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Any column-stochastic matrix (`Wᵀ *ᵥ 1 = 1`) preserves `TauCeti.finiteMean ℝ` under the
Kronecker lift `kronIdMap W`. -/
theorem finiteMean_kronIdMap_eq {W : Matrix ι ι ℝ} (hWT : Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (x : PiLp 2 fun _ : ι ↦ E) :
    TauCeti.finiteMean ℝ (kronIdMap W x) = TauCeti.finiteMean ℝ x := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
  congr 1
  simp only [kronIdMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i : ι, W i j = 1 := by
    simpa [mulVec, dotProduct] using congrFun hWT j
  rw [← Finset.sum_smul, hcol, one_smul]

private lemma finiteMean_accGossipState {W : Matrix ι ι ℝ}
    (hWT : Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    TauCeti.finiteMean ℝ (accGossipState W η Y k).1 = TauCeti.finiteMean ℝ Y ∧
      TauCeti.finiteMean ℝ (accGossipState W η Y k).2 = TauCeti.finiteMean ℝ Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accGossipState_succ]
    refine ⟨ih.2, ?_⟩
    rw [TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [smul_sub, smul_comm (Fintype.card ι : ℝ)⁻¹ (1 + η),
      smul_comm (Fintype.card ι : ℝ)⁻¹ η,
      ← TauCeti.finiteMean_eq_inv_smul_sum, ← TauCeti.finiteMean_eq_inv_smul_sum,
      finiteMean_kronIdMap_eq hWT, ih.2, ih.1, ← sub_smul]
    simp

/-- Every iterate of Chebyshev-accelerated gossip preserves the agent mean
`TauCeti.finiteMean ℝ`. -/
theorem finiteMean_accGossip [DecidableEq ι] {W : Matrix ι ι ℝ} [IsGossipMixing W]
    (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    TauCeti.finiteMean ℝ (accGossip W hW Y K) = TauCeti.finiteMean ℝ Y := by
  rw [accGossip_def]
  exact (finiteMean_accGossipState (IsGossipMixing.transpose_mulVec_const_one W) _ Y K).2

end MeanInvariance

section ScalarChebyshev

private def gossipScalarState (η μ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := gossipScalarState η μ k
    (p.2, (1 + η) * μ * p.2 - η * p.1)

private lemma gossipScalarState_fst_succ (η μ : ℝ) (k : ℕ) :
    (gossipScalarState η μ (k + 1)).1 = (gossipScalarState η μ k).2 := rfl

private lemma gossipScalarState_eq_chebyshevU {lam μ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (k : ℕ) :
    let s := Real.sqrt (1 - lam ^ 2)
    let r := lam / (1 + s)
    let t := μ / lam
    (gossipScalarState (chebyshevGossipParam lam) μ k).2 =
      r ^ k * ((Polynomial.Chebyshev.U ℝ k).eval t -
        r * (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t) := by
  intro s r t
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have h1s : 0 < 1 + s := by linarith
  have hs2 : s ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  have heta : chebyshevGossipParam lam = r ^ 2 := by
    rw [chebyshevGossipParam_def]
    change (1 - s) / (1 + s) = (lam / (1 + s)) ^ 2
    field_simp [h1s.ne']
    nlinarith [hs2]
  have hone_eta : (1 + chebyshevGossipParam lam) * μ = 2 * r * t := by
    rw [heta]
    have hlam_sq : (1 + s) ^ 2 + lam ^ 2 = 2 * (1 + s) := by nlinarith [hs2]
    dsimp only [r, t]
    field_simp [h1s.ne', hlam0.ne']
    rw [hlam_sq]; ring
  induction k using Nat.twoStepInduction with
  | zero => simp [gossipScalarState]
  | one =>
    simp only [gossipScalarState, mul_one, pow_one, Nat.cast_one, sub_self,
      Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    rw [hone_eta, heta]; ring
  | more k ih0 ih1 =>
    have hrec : (gossipScalarState (chebyshevGossipParam lam) μ (k + 2)).2 =
        (1 + chebyshevGossipParam lam) * μ *
          (gossipScalarState (chebyshevGossipParam lam) μ (k + 1)).2 -
          chebyshevGossipParam lam * (gossipScalarState (chebyshevGossipParam lam) μ k).2 := rfl
    rw [hrec, ih1, ih0, hone_eta, heta]
    have hUk1 : (Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval t =
        2 * t * (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval t -
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t := by
      have h := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.U_add_two ℝ k)
      push_cast at h ⊢; simp [mul_assoc] at h ⊢
    have hUk0 : (Polynomial.Chebyshev.U ℝ (((k + 2 : ℕ) : ℤ) - 1)).eval t =
        2 * t * (Polynomial.Chebyshev.U ℝ (((k + 1 : ℕ) : ℤ) - 1)).eval t -
          (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t := by
      have h := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.U_add_two ℝ ((k : ℤ) - 1))
      rw [show ((k : ℤ) - 1) + 2 = ((k + 2 : ℕ) : ℤ) - 1 by omega,
        show ((k : ℤ) - 1) + 1 = ((k + 1 : ℕ) : ℤ) - 1 by omega] at h
      simpa [mul_assoc] using h
    push_cast at hUk1 hUk0 ⊢; rw [hUk1, hUk0]; ring

private lemma abs_chebyshevU_eval_le {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    |(Polynomial.Chebyshev.U ℝ m).eval t| ≤ (m : ℝ) + 1 := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht0, ht1⟩
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht0 ht1
  induction m with
  | zero => simp
  | succ m ih =>
    have hT := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.T_eq_U_sub_X_mul_U ℝ (m + 1))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      add_sub_cancel_right] at hT
    have hU : (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval t =
        (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval t +
          t * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t := by push_cast; linarith
    have hT_le : |(Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval t| ≤ 1 := by
      rw [← hcos, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _
    calc |(Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval t|
        ≤ |(Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval t| +
            |t| * |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t| := by
          rw [hU]; exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ 1 + 1 * ((m : ℝ) + 1) :=
          add_le_add hT_le (mul_le_mul ht_abs ih (abs_nonneg _) zero_le_one)
      _ = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

private lemma abs_a_cos_add_b_sin_le (a b α : ℝ) :
    |a * Real.cos α + b * Real.sin α| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (a * Real.cos α + b * Real.sin α) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a * Real.sin α - b * Real.cos α), Real.cos_sq_add_sin_sq α]
  exact abs_le.mpr (abs_le_of_sq_le_sq'
    (hsq.trans (Real.sq_sqrt (by positivity)).symm.le) (Real.sqrt_nonneg _))

private lemma abs_chebyshev_diff_le {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    |(Polynomial.Chebyshev.U ℝ k).eval t -
        r * (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t| ≤
      Real.sqrt 14 * (2 / (1 + r)) ^ k := by
  have ht_ge_neg1 : -1 ≤ t := by linarith
  have hTU : (Polynomial.Chebyshev.U ℝ k).eval t -
      r * (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t =
      (Polynomial.Chebyshev.T ℝ k).eval t +
        (t - r) * (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t := by
    have h := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.T_eq_U_sub_X_mul_U ℝ k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h
    linarith
  rw [hTU]
  set θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos ht_ge_neg1 ht1
  have hsin_eq : Real.sin θ = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  have hsin_nn : 0 ≤ Real.sin θ := by rw [hsin_eq]; exact Real.sqrt_nonneg _
  have hsin_le_one : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h2_lt_14 : (2 : ℝ) ≤ Real.sqrt 14 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpow_ge_one : (1 : ℝ) ≤ (2 / (1 + r)) ^ k :=
    one_le_pow₀ (by rw [le_div_iff₀ (by linarith)]; linarith)
  by_cases hlow : Real.sin θ ≤ (1 - r) / 2
  · have hsin_sq : 1 - t ^ 2 ≤ ((1 - r) / 2) ^ 2 := by
      have h1 : Real.sin θ ^ 2 = 1 - t ^ 2 := by rw [hsin_eq, Real.sq_sqrt (by nlinarith)]
      rw [← h1]; exact pow_le_pow_left₀ hsin_nn hlow 2
    have h_t_gt_r : r ≤ t := by
      by_contra hlt; push Not at hlt
      have h1t : 1 - t ≤ 1 - t ^ 2 := by nlinarith
      have hsq_lt : ((1 - r) / 2) ^ 2 < (1 - r) / 2 := by nlinarith
      linarith
    have hT_le : |(Polynomial.Chebyshev.T ℝ k).eval t| ≤ 1 := by
      rw [← hcos, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _
    have hU_le : |(Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t| ≤ (k : ℝ) := by
      cases k with
      | zero => simp
      | succ k => simpa using abs_chebyshevU_eval_le ht_ge_neg1 ht1 k
    have htri : |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t +
        (t - r) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t| ≤ 1 + (1 - r) * (k : ℝ) := by
      calc |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t +
              (t - r) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t|
          ≤ |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t| +
              |t - r| * |(Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ 1 + (1 - r) * (k : ℝ) := by
            refine add_le_add hT_le (mul_le_mul ?_ hU_le (abs_nonneg _) (by linarith))
            rw [abs_of_nonneg (by linarith)]; linarith
    have hbern : 1 + (k : ℝ) * ((1 - r) / (1 + r)) ≤ (2 / (1 + r)) ^ k := by
      have heq : 2 / (1 + r) = 1 + (1 - r) / (1 + r) := by
        field_simp [(by linarith : (1 + r) ≠ 0)]; ring
      have hge : (-2 : ℝ) ≤ (1 - r) / (1 + r) := by
        have hpos : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith) (by linarith)
        linarith
      rw [heq]; exact one_add_mul_le_pow hge k
    have h2bern : 1 + (1 - r) * (k : ℝ) ≤ 2 * (2 / (1 + r)) ^ k := by
      have hratio : (1 : ℝ) ≤ 2 / (1 + r) := by rw [le_div_iff₀ (by linarith)]; linarith
      have hk1 : (k : ℝ) * (1 - r) ≤ 2 * ((k : ℝ) * ((1 - r) / (1 + r))) := by
        calc (k : ℝ) * (1 - r) = (k : ℝ) * (1 - r) * 1 := by ring
          _ ≤ (k : ℝ) * (1 - r) * (2 / (1 + r)) :=
              mul_le_mul_of_nonneg_left hratio (mul_nonneg (Nat.cast_nonneg k) (by linarith))
          _ = 2 * ((k : ℝ) * ((1 - r) / (1 + r))) := by ring
      linarith [hbern]
    exact htri.trans (h2bern.trans
      (mul_le_mul_of_nonneg_right h2_lt_14 (pow_nonneg (by positivity) k)))
  · push Not at hlow
    have hsin_pos : 0 < Real.sin θ := lt_of_le_of_lt (by linarith) hlow
    have hT_cos : (Polynomial.Chebyshev.T ℝ k).eval t = Real.cos (k * θ) := by
      rw [← hcos, Polynomial.Chebyshev.T_real_cos]; push_cast; rfl
    have hU_sin : (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t * Real.sin θ =
        Real.sin (k * θ) := by
      have h := Polynomial.Chebyshev.U_real_cos θ ((k : ℤ) - 1)
      rw [hcos] at h; convert h using 2; push_cast; ring
    have hval : (Polynomial.Chebyshev.T ℝ k).eval t +
        (t - r) * (Polynomial.Chebyshev.U ℝ (k - 1 : ℤ)).eval t =
        1 * Real.cos (k * θ) + ((t - r) / Real.sin θ) * Real.sin (k * θ) := by
      rw [hT_cos, ← hU_sin]; field_simp [hsin_pos.ne']
    have hratio_le : |t - r| / Real.sin θ ≤ 2 := by
      rw [div_le_iff₀ hsin_pos]
      by_cases htr : r ≤ t
      · rw [abs_of_nonneg (by linarith)]; linarith
      · push Not at htr; rw [abs_of_neg (by linarith)]
        have hsq_sin : Real.sin θ ^ 2 = 1 - t ^ 2 := by rw [hsin_eq, Real.sq_sqrt (by nlinarith)]
        have h1t : 1 - t ≤ Real.sin θ ^ 2 := by rw [hsq_sin]; nlinarith
        have hsin_sq_le : Real.sin θ ^ 2 ≤ Real.sin θ := by nlinarith
        linarith
    have hsq_ratio : ((t - r) / Real.sin θ) ^ 2 ≤ 4 := by
      have h1 : |(t - r) / Real.sin θ| ≤ 2 := by
        simpa [abs_div, abs_of_pos hsin_pos] using hratio_le
      nlinarith [sq_abs ((t - r) / Real.sin θ), abs_nonneg ((t - r) / Real.sin θ)]
    have hcs := abs_a_cos_add_b_sin_le 1 ((t - r) / Real.sin θ) (k * θ)
    rw [← hval] at hcs
    calc |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t +
            (t - r) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t|
        ≤ Real.sqrt 5 := hcs.trans (Real.sqrt_le_sqrt (by linarith))
      _ ≤ Real.sqrt 14 := Real.sqrt_le_sqrt (by norm_num)
      _ = Real.sqrt 14 * 1 := (mul_one _).symm
      _ ≤ Real.sqrt 14 * (2 / (1 + r)) ^ k :=
          mul_le_mul_of_nonneg_left hpow_ge_one (Real.sqrt_nonneg _)

private lemma chebyshev_rate_le_sqrt_gap {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let r := lam / (1 + Real.sqrt (1 - lam ^ 2))
    0 ≤ 2 * r / (1 + r) ∧
      2 * r / (1 + r) ≤ 1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam) := by
  intro r
  set s : ℝ := Real.sqrt (1 - lam ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr_nn : 0 ≤ r := div_nonneg hlam0 (by linarith)
  have hr_lt_one : r < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  set a : ℝ := Real.sqrt (1 - lam)
  set b : ℝ := Real.sqrt (1 + lam)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 + lam := Real.sq_sqrt (by linarith)
  have hs_ab : s = a * b := by
    dsimp only [s, a, b]; rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have hgap_frac : (1 - r) / (1 + r) = a / b := by
    have h1s_pos : 0 < 1 + s := by linarith
    have hab_pos : 0 < a + b := by linarith
    have hnum : 1 + s - lam = a * (a + b) := by rw [hs_ab]; nlinarith [ha2]
    have hden : 1 + s + lam = b * (a + b) := by rw [hs_ab]; nlinarith [hb2]
    have hr_sub : 1 - r = (1 + s - lam) / (1 + s) := by
      change 1 - lam / (1 + s) = (1 + s - lam) / (1 + s); field_simp [h1s_pos.ne']
    have hr_add : 1 + r = (1 + s + lam) / (1 + s) := by
      change 1 + lam / (1 + s) = (1 + s + lam) / (1 + s); field_simp [h1s_pos.ne']
    rw [hr_sub, hr_add, div_div_div_cancel_right₀ h1s_pos.ne', hnum, hden,
      mul_div_mul_right a b hab_pos.ne']
  have hb_lt_sqrt2 : b < Real.sqrt 2 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcoef : 1 - 1 / Real.sqrt 2 ≤ 1 / Real.sqrt 2 := by
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hge1 : 1 ≤ 2 / Real.sqrt 2 := by rw [le_div_iff₀ hsqrt2_pos]; linarith
    linarith [show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring]
  have hlow : (1 - 1 / Real.sqrt 2) * a ≤ (1 - r) / (1 + r) := by
    calc (1 - 1 / Real.sqrt 2) * a ≤ (1 / Real.sqrt 2) * a :=
          mul_le_mul_of_nonneg_right hcoef ha_pos.le
      _ = a / Real.sqrt 2 := by ring
      _ ≤ a / b := div_le_div_of_nonneg_left ha_pos.le hb_pos hb_lt_sqrt2.le
      _ = (1 - r) / (1 + r) := hgap_frac.symm
  have h1r : 2 * r / (1 + r) = 1 - (1 - r) / (1 + r) := by
    field_simp [(by linarith : (1 + r) ≠ 0)]; ring
  rw [h1r]; linarith

private lemma abs_gossipScalarState_le {lam μ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ lam) (K : ℕ) :
    |(gossipScalarState (chebyshevGossipParam lam) μ K).2| ≤
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam)) ^ K := by
  have hrate := chebyshev_rate_le_sqrt_gap hlam0 hlam1
  have hrhs_nn : 0 ≤ 1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam) := hrate.1.trans hrate.2
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hμ_zero : μ = 0 := le_antisymm hμ1 hμ0
    subst hμ_zero
    cases K with
    | zero =>
      simp only [gossipScalarState, abs_one, pow_zero, mul_one]
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    | succ k =>
      have hk0 : (gossipScalarState (chebyshevGossipParam 0) 0 (k + 1)).2 = 0 := by
        simp [gossipScalarState]
      rw [hk0, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hrhs_nn _)
  · set s : ℝ := Real.sqrt (1 - lam ^ 2)
    set r : ℝ := lam / (1 + s)
    set t : ℝ := μ / lam
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have hr0 : 0 < r := div_pos hlam_pos (by linarith)
    have hr1 : r < 1 := by rw [div_lt_one (by linarith)]; linarith
    have ht0 : 0 ≤ t := div_nonneg hμ0 hlam_pos.le
    have ht1 : t ≤ 1 := (div_le_one hlam_pos).mpr hμ1
    rw [gossipScalarState_eq_chebyshevU hlam_pos hlam1 K, abs_mul,
      abs_of_nonneg (pow_nonneg hr0.le K)]
    calc r ^ K * |(Polynomial.Chebyshev.U ℝ K).eval t -
            r * (Polynomial.Chebyshev.U ℝ (K - 1 : ℤ)).eval t|
        ≤ r ^ K * (Real.sqrt 14 * (2 / (1 + r)) ^ K) :=
          mul_le_mul_of_nonneg_left (abs_chebyshev_diff_le hr0 hr1 ht0 ht1 K)
            (pow_nonneg hr0.le K)
      _ = Real.sqrt 14 * (2 * r / (1 + r)) ^ K := by
          rw [mul_left_comm, ← mul_pow]; congr 2; ring
      _ ≤ Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam)) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrate.1 hrate.2 K) (Real.sqrt_nonneg _)

end ScalarChebyshev

section SpectralLift

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype ι] [DecidableEq ι]

private lemma kronIdMap_eigenvectorUnitary_norm (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (X : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ X‖ = ‖X‖ := by
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  have hUtU_star : U * Uᵀ = 1 := by
    have hus : U * star U = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hus
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_kronIdMap_sq_eq_inner, transpose_transpose,
    hUtU_star, kronIdMap_id, LinearMap.id_apply, real_inner_self_eq_norm_sq]

private lemma kronIdMap_eigenvectorUnitary_mul_W {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (X : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ (kronIdMap W X) i =
      hW.eigenvalues i • kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ X i := by
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  have hspec : W = U * diagonal hW.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using hW.spectral_theorem
  have hsu : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hmat : Uᵀ * W = diagonal hW.eigenvalues * Uᵀ := by
    conv_lhs => rw [hspec]
    calc Uᵀ * (U * diagonal hW.eigenvalues * Uᵀ)
        = (Uᵀ * U) * diagonal hW.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal hW.eigenvalues * Uᵀ := by rw [hsu, one_mul]
  have hlin : kronIdMap Uᵀ (kronIdMap W X) =
      kronIdMap (diagonal hW.eigenvalues) (kronIdMap Uᵀ X) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← kronIdMap_mul, ← kronIdMap_mul, hmat]
  have hi := congrFun (congrArg (fun (y : PiLp 2 fun _ : ι ↦ E) ↦ (y : ι → E)) hlin) i
  simpa [kronIdMap_apply, diagonal_apply, -IsHermitian.eigenvectorUnitary_apply] using hi

private lemma kronIdMap_eigenvectorUnitary_accGossipState {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (η : ℝ) (Z : PiLp 2 fun _ : ι ↦ E) (k : ℕ) (i : ι) :
    kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ (accGossipState W η Z k).1 i =
        (gossipScalarState η (hW.eigenvalues i) k).1 •
          kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ Z i ∧
      kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ (accGossipState W η Z k).2 i =
        (gossipScalarState η (hW.eigenvalues i) k).2 •
          kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ Z i := by
  induction k with
  | zero => simp [gossipScalarState]
  | succ k ih =>
    rw [accGossipState_succ]
    refine ⟨ih.2, ?_⟩
    rw [map_sub, map_smul, map_smul]; simp only [PiLp.sub_apply, PiLp.smul_apply]
    rw [kronIdMap_eigenvectorUnitary_mul_W hW, ih.2, ih.1]
    simp only [gossipScalarState, smul_smul, ← sub_smul]; congr 1; ring

omit [DecidableEq ι] in
private lemma accGossipState_sub_replicate {W : Matrix ι ι ℝ} (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (η : ℝ) (Y : PiLp 2 fun _ : ι ↦ E) (z : E) (k : ℕ) :
    let m : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ z
    accGossipState W η (Y - m) k =
      ((accGossipState W η Y k).1 - m, (accGossipState W η Y k).2 - m) := by
  intro m
  have hm : kronIdMap W m = m := by
    ext i
    have hrow : ∑ j : ι, W i j = 1 := by simpa [mulVec, dotProduct] using congrFun hW1 i
    simp [kronIdMap_apply, m, ← Finset.sum_smul, hrow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accGossipState_succ, accGossipState_succ, ih]
    refine Prod.ext rfl ?_; rw [map_sub, hm]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_sub, add_smul, one_smul]; abel

private lemma spectral_mode_zero_of_eigenvalue_one {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) {Z : PiLp 2 fun _ : ι ↦ E} (hZ : ∑ j : ι, Z j = 0)
    {i : ι} (hi : hW.eigenvalues i = 1) :
    kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ Z i = 0 := by
  let v : ι → ℝ := ⇑(hW.eigenvectorBasis i)
  have hker : (1 - W) *ᵥ v = 0 := by
    rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, hi, one_smul, sub_self]
  have hconst := hgm.ker_one_sub_le_const v hker
  simp only [kronIdMap_apply, transpose_apply, IsHermitian.eigenvectorUnitary_apply]
  calc ∑ j : ι, v j • Z j = ∑ j : ι, v i • Z j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hconst j i]
    _ = v i • ∑ j : ι, Z j := by rw [Finset.smul_sum]
    _ = 0 := by rw [hZ, smul_zero]

/-- Chebyshev-accelerated decentralized gossip converges geometrically in `L²(ι; E)` to the
agent mean `TauCeti.finiteMean ℝ Y` for any real inner product space `E` and any gossip-mixing
matrix `W`, with rate bounded by
`1 - (1 - 1 / √2) * √(hermitianSpectralGap (IsGossipMixing.isHermitian W))`
and constant prefactor `√14`. -/
theorem norm_accGossip_sub_mean_le [Nonempty ι] {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    let yMean : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ Y
    ‖accGossip W hW Y K - yMean‖ ≤
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) *
        Real.sqrt (hermitianSpectralGap (IsGossipMixing.isHermitian W))) ^ K * ‖Y - yMean‖ := by
  intro yMean
  let Z : PiLp 2 fun _ : ι ↦ E := Y - yMean
  have hZ_sum : ∑ j : ι, Z j = 0 := by
    simpa [Z, yMean] using TauCeti.sum_sub_finiteMean (R := ℝ) Y
  have hdiff : accGossip W hW Y K - yMean = accGossip W hW Z K :=
    (congrArg Prod.snd (accGossipState_sub_replicate hgm.mulVec_const_one
      (chebyshevGossipParam (secondLargestEigenvalue hW)) Y (TauCeti.finiteMean ℝ Y) K)).symm
  rw [hdiff]
  set lam : ℝ := secondLargestEigenvalue hW
  set ρ : ℝ :=
    1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (hermitianSpectralGap (IsGossipMixing.isHermitian W))
  have hlam0 : 0 ≤ lam := secondLargestEigenvalue_nonneg hW
  have hlam1 : lam < 1 := secondLargestEigenvalue_lt_one hW
  have hgap_eq : hermitianSpectralGap (IsGossipMixing.isHermitian W) = 1 - lam := rfl
  have hρ_nn : 0 ≤ ρ := by
    have hr := chebyshev_rate_le_sqrt_gap hlam0 hlam1
    dsimp only [ρ]; rw [hgap_eq]; exact hr.1.trans hr.2
  set C : ℝ := Real.sqrt 14 * ρ ^ K
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ_nn K)
  have hsq : ‖accGossip W hW Z K‖ ^ 2 ≤ (C * ‖Z‖) ^ 2 := by
    rw [mul_pow, ← kronIdMap_eigenvectorUnitary_norm W hW (accGossip W hW Z K),
      ← kronIdMap_eigenvectorUnitary_norm W hW Z,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord := (kronIdMap_eigenvectorUnitary_accGossipState hW
      (chebyshevGossipParam lam) Z K i).2
    rw [← accGossip_def] at hcoord
    rw [hcoord, norm_smul, Real.norm_eq_abs, mul_pow]
    by_cases hZi : kronIdMap (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ Z i = 0
    · simp [hZi]
    · have hne1 : hW.eigenvalues i ≠ 1 := fun hi ↦
        hZi (spectral_mode_zero_of_eigenvalue_one hW hZ_sum hi)
      have hμ_bounds := eigenvalues_mem_Icc_zero_one hW i
      have hμ_le_lam : hW.eigenvalues i ≤ lam := by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
        let k := e.symm i
        have heq : hW.eigenvalues i = hW.eigenvalues₀ k := by simp [k, e, IsHermitian.eigenvalues]
        have hk0 : k ≠ ⟨0, Fintype.card_pos⟩ := fun hk ↦ by
          apply hne1; rw [heq, hk, eigenvalues₀_zero_eq_one hW]
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun hk ↦ hk0 (Fin.ext hk))
        have hcard2 : 2 ≤ Fintype.card ι := by omega
        rw [heq, show lam = secondLargestEigenvalue hW from rfl, secondLargestEigenvalue_def]
        split_ifs; exact hW.eigenvalues₀_antitone (Fin.le_def.mpr hk_pos)
      have hsc : |(gossipScalarState (chebyshevGossipParam lam) (hW.eigenvalues i) K).2| ≤ C := by
        simpa [C, ρ, hgap_eq] using abs_gossipScalarState_le hlam0 hlam1 hμ_bounds.1 hμ_le_lam K
      simpa [sq_abs] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsc 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC_nn (norm_nonneg Z))

end SpectralLift

end ChebyshevContraction

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Explicit `Fin 2` positive witness `W = [[4/5, 1/5], [1/5, 4/5]]`: gossip mixing with
`secondLargestEigenvalue = 3/5`, `hermitianSpectralGap = 2/5`, and `chebyshevGossipParam = 1/9`. -/
theorem isGossipMixing_finTwo_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    IsGossipMixing W ∧
      ∀ hW : W.IsHermitian,
        secondLargestEigenvalue hW = 3 / 5 ∧
          hermitianSpectralGap hW = 2 / 5 ∧
          chebyshevGossipParam (secondLargestEigenvalue hW) = 1 / 9 := by
  intro W
  have hsym : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hherm : W.IsHermitian := isHermitian_iff_isSymm.mpr hsym
  have h1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, W] <;> norm_num
  have hpsd : W.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ by
    have hq : star x ⬝ᵥ (W *ᵥ x) =
        3 / 5 * x 0 ^ 2 + 3 / 5 * x 1 ^ 2 + 1 / 5 * (x 0 + x 1) ^ 2 := by
      simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, W]; ring
    rw [hq]; positivity
  have hgm : IsGossipMixing W :=
    IsGossipMixing.of_connected (G := SimpleGraph.completeGraph (Fin 2)) SimpleGraph.connected_top
      hsym hpsd (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W]) h1
      (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [W])
  refine ⟨hgm, fun hW ↦ ?_⟩
  have heig0 : hW.eigenvalues₀ ⟨0, by norm_num⟩ = 1 := eigenvalues₀_zero_eq_one hW
  have htr : W.trace = 8 / 5 := by simp [trace, W]; norm_num
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := (Fin.castOrderIso (Fintype.card_fin 2)).toEquiv
  have hsum_eig : ∑ k : Fin 2, hW.eigenvalues₀ (c.symm k) = W.trace := by
    calc ∑ k : Fin 2, hW.eigenvalues₀ (c.symm k)
        = ∑ k : Fin (Fintype.card (Fin 2)), hW.eigenvalues₀ k := c.symm.sum_comp hW.eigenvalues₀
      _ = ∑ i : Fin 2, hW.eigenvalues i := (e.symm.sum_comp hW.eigenvalues₀).symm
      _ = W.trace := by rw [hW.trace_eq_sum_eigenvalues]; simp
  have heig1 : hW.eigenvalues₀ ⟨1, by norm_num⟩ = 3 / 5 := by
    rw [Fin.sum_univ_two] at hsum_eig
    have hc0 : c.symm 0 = ⟨0, by norm_num⟩ := rfl
    have hc1 : c.symm 1 = ⟨1, by norm_num⟩ := rfl
    rw [hc0, hc1, heig0, htr] at hsum_eig; linarith
  have hsle : secondLargestEigenvalue hW = 3 / 5 := by
    rw [secondLargestEigenvalue_def]; split_ifs with hcard
    · exact heig1
    · exfalso; simp at hcard
  have hgap : hermitianSpectralGap hW = 2 / 5 := by rw [hermitianSpectralGap_def, hsle]; norm_num
  have hparam : chebyshevGossipParam (secondLargestEigenvalue hW) = 1 / 9 := by
    rw [hsle, chebyshevGossipParam_def]
    have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  exact ⟨hsle, hgap, hparam⟩

/-- Positive witness on `Fin 3` via `Matrix.IsGossipMixing.of_connected` for the lazy
complete-graph averaging matrix `W = Matrix.of (fun i j ↦ if i = j then 1/2 else 1/4)`. -/
theorem isGossipMixing_completeGraph_witness :
    IsGossipMixing
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else 1 / 4) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  have hsym : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hpsd : W.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun x ↦ by
      have hq : star x ⬝ᵥ (W *ᵥ x) =
          1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 1 / 4 * (x 0 + x 1 + x 2) ^ 2 := by
        simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, W]; ring
      rw [hq]; positivity
  have h1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, W] <;> norm_num
  exact IsGossipMixing.of_connected (G := SimpleGraph.completeGraph (Fin 3))
    SimpleGraph.connected_top hsym hpsd
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W]) h1
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [W])

/-- Negative sharpness witness: the disconnected identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`
fails `Matrix.IsGossipMixing` because `ker (1 - 1)` contains non-constant vectors. -/
theorem not_isGossipMixing_one_finTwo : ¬ IsGossipMixing (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h0 : (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 0 := by simp
  have hconst := h.ker_one_sub_le_const _ h0 0 1
  simp at hconst

/-- Negative sharpness witness: the symmetric flip matrix `[[0, 1], [1, 0]]` on `Fin 2` fails
`Matrix.IsGossipMixing` because it has a negative eigenvalue `-1` (`¬ W.PosSemidef`). -/
theorem not_isGossipMixing_neg_eig_finTwo :
    ¬ IsGossipMixing (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) := by
  intro h
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hnn : 0 ≤ star x ⬝ᵥ
      ((Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) *ᵥ x) :=
    h.posSemidef.dotProduct_mulVec_nonneg x
  have hval : star x ⬝ᵥ
      ((Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) *ᵥ x) = -2 := by
    simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, x]
    norm_num
  linarith

end Witnesses

end Matrix
