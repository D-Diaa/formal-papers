/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.ConstantRank.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Korevaar–Lewis Constant-Rank Theorem and Principal Minor Calculus

Pure-formalization under standard Lean axioms of the Korevaar–Lewis (1987) constant-rank theorem
for convex `C⁴`
solutions of `Δ w = b(w, ∇w)` with `b(w, ∇w) > 0` and `∂²_t (1/b)(w, ∇w) ≥ 0`, together with the
reusable matrix principal-minor (`sumPrincipalMinors`) and Hessian-rank infrastructure shared with
the level-set constant-rank theorem.

## Main declarations

* `Matrix.sumPrincipalMinors`: the sum of all `r × r` principal minors of a real `n × n` matrix,
  equal to `(-1)^r` times the `(n - r)`-th characteristic polynomial coefficient and to the `r`-th
  elementary symmetric polynomial of the eigenvalues for Hermitian matrices.
* `Matrix.PosSemidef.sumPrincipalMinors_succ_eq_zero_iff_rank_le`: for a positive semidefinite
  matrix, `M.sumPrincipalMinors (k + 1) = 0 ↔ M.rank ≤ k`.
* `TauCeti.PDE.hessianMatrix`, `TauCeti.PDE.hessianRank`: the Hessian matrix and its rank on
  `EuclideanSpace ℝ (Fin n)`.
* `TauCeti.PDE.constant_hessianRank_of_laplacian_eq`: the **Korevaar–Lewis (1987) constant-rank
  theorem** on open preconnected subsets of `EuclideanSpace ℝ (Fin n)`.
* `TauCeti.PDE.isLocallyStronglyConvexOn_of_laplacian_eq_of_exists_posDef`: propagation of positive
  definiteness from a single point to local strong convexity throughout the connected domain.
* `TauCeti.PDE.hessianRank_cylinder_finTwo`, `TauCeti.PDE.hessianRank_half_norm_sq`: rank-1
  cylinder sharpness witness on `ℝ²` and full-rank radial witness on `ℝⁿ`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian Metric RealInnerProductSpace Set Topology

/-! ### 1. Principal minors and eigenvalue symmetric functions -/

namespace Matrix

section SumPrincipalMinors

variable {n : ℕ}

/-- The sum of all `r × r` principal minors of a square matrix `M : Matrix (Fin n) (Fin n) ℝ`,
equal to `(-1)^r` times the `(n - r)`-th coefficient of `M.charpoly` (when `r ≤ n`). -/
def sumPrincipalMinors (r : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard r,
    (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det

theorem sumPrincipalMinors_def (r : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    M.sumPrincipalMinors r = ∑ s ∈ Finset.univ.powersetCard r,
      (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by rfl

@[simp]
theorem sumPrincipalMinors_zero (M : Matrix (Fin n) (Fin n) ℝ) :
    M.sumPrincipalMinors 0 = 1 := by
  simp [sumPrincipalMinors_def]

theorem sumPrincipalMinors_of_gt {r : ℕ} (hr : n < r) (M : Matrix (Fin n) (Fin n) ℝ) :
    M.sumPrincipalMinors r = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ False.elim ?_
  have h1 := (Finset.mem_powersetCard.mp hs).2
  have h2 := Finset.card_le_univ s
  simp only [Fintype.card_fin] at h2; omega

theorem sumPrincipalMinors_eq_charpoly_coeff {r : ℕ} (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.sumPrincipalMinors r = (-1) ^ r * M.charpoly.coeff (n - r) := by
  have h := M.charpoly_coeff_eq_sum_minors r (by simpa using hr)
  simp only [Fintype.card_fin] at h
  rw [sumPrincipalMinors_def, h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

@[simp]
theorem sumPrincipalMinors_one (M : Matrix (Fin n) (Fin n) ℝ) :
    M.sumPrincipalMinors 1 = M.trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sumPrincipalMinors_of_gt (n := 0) (r := 1) Nat.zero_lt_one, trace]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [sumPrincipalMinors_eq_charpoly_coeff hn, pow_one, neg_one_mul,
      M.trace_eq_neg_charpoly_coeff]; simp

theorem sumPrincipalMinors_conj (r : ℕ) (U : Matrix.unitaryGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * M *
        star (U : Matrix (Fin n) (Fin n) ℝ)).sumPrincipalMinors r =
      M.sumPrincipalMinors r := by
  by_cases hr : r ≤ n
  · rw [sumPrincipalMinors_eq_charpoly_coeff hr, sumPrincipalMinors_eq_charpoly_coeff hr]
    congr 2; rw [charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  · rw [sumPrincipalMinors_of_gt (Nat.lt_of_not_le hr),
      sumPrincipalMinors_of_gt (Nat.lt_of_not_le hr)]

theorem sumPrincipalMinors_diagonal (r : ℕ) (d : Fin n → ℝ) :
    (diagonal d).sumPrincipalMinors r =
      ∑ s ∈ Finset.univ.powersetCard r, ∏ i ∈ s, d i := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsub : (diagonal d).submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n) =
      diagonal (fun i : s ↦ d i.1) := by
    ext i j; by_cases hij : i = j <;> simp [diagonal, hij, Subtype.coe_ne_coe.mpr]
  rw [hsub, det_diagonal, Finset.prod_coe_sort]

theorem IsHermitian.sumPrincipalMinors_eq_eigenvalues {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    M.sumPrincipalMinors r =
      ∑ s ∈ Finset.univ.powersetCard r, ∏ i ∈ s, hM.eigenvalues i := by
  conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [sumPrincipalMinors_conj]
  simpa [Function.comp_def] using sumPrincipalMinors_diagonal r hM.eigenvalues

private def sortPerm (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

/-- The eigenvalues of a real symmetric `n × n` matrix arranged in nonincreasing order on
`Fin n`. -/
def IsHermitian.sortedEigenvalues {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    Fin n → ℝ :=
  fun i ↦ hM.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

theorem IsHermitian.antitone_sortedEigenvalues {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Antitone hM.sortedEigenvalues := fun _ _ h ↦
  hM.eigenvalues₀_antitone h

private theorem IsHermitian.sortedEigenvalues_eq_eigenvalues {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (j : Fin n) :
    hM.sortedEigenvalues j = hM.eigenvalues (sortPerm n j) := by
  simp [IsHermitian.sortedEigenvalues, IsHermitian.eigenvalues, sortPerm]

theorem IsHermitian.sumPrincipalMinors_eq_sortedEigenvalues {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    M.sumPrincipalMinors r =
      ∑ s ∈ Finset.univ.powersetCard r, ∏ i ∈ s, hM.sortedEigenvalues i := by
  rw [hM.sumPrincipalMinors_eq_eigenvalues]
  refine Finset.sum_bij (fun s _ ↦ s.map (sortPerm n).symm.toEmbedding)
    (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simpa using (Finset.mem_powersetCard.mp hs).2⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective (sortPerm n).symm.toEmbedding h)
    (fun t ht ↦ ⟨t.map (sortPerm n).toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp ht).2⟩,
      by ext x; simp⟩)
    fun s _ ↦ by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [hM.sortedEigenvalues_eq_eigenvalues]

/-- The orthonormal eigenbasis of a real symmetric `n × n` matrix ordered to match
`IsHermitian.sortedEigenvalues`. -/
def IsHermitian.sortedEigenvectorBasis {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  hM.eigenvectorBasis.reindex (sortPerm n).symm

theorem IsHermitian.mulVec_sortedEigenvectorBasis {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (j : Fin n) :
    M *ᵥ ⇑(hM.sortedEigenvectorBasis j) =
      hM.sortedEigenvalues j • ⇑(hM.sortedEigenvectorBasis j) := by
  simp only [IsHermitian.sortedEigenvectorBasis, OrthonormalBasis.reindex_apply,
    Equiv.symm_symm, hM.mulVec_eigenvectorBasis, hM.sortedEigenvalues_eq_eigenvalues]

theorem PosSemidef.sumPrincipalMinors_nonneg {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (r : ℕ) : 0 ≤ M.sumPrincipalMinors r := by
  rw [hM.isHermitian.sumPrincipalMinors_eq_eigenvalues]
  exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hM.eigenvalues_nonneg i

theorem PosSemidef.sumPrincipalMinors_succ_eq_zero_iff_rank_le {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) :
    M.sumPrincipalMinors (k + 1) = 0 ↔ M.rank ≤ k := by
  rw [hM.isHermitian.sumPrincipalMinors_eq_eigenvalues, hM.isHermitian.rank_eq_card_non_zero_eigs,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      Finset.prod_nonneg fun i _ ↦ hM.eigenvalues_nonneg i, Fintype.card_subtype]
  refine ⟨fun h ↦ ?_, fun hle s hs ↦ ?_⟩
  · by_contra hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_le hgt)
    obtain ⟨i, his, hi0⟩ := Finset.prod_eq_zero_iff.mp
      (h s (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs_card⟩))
    exact (Finset.mem_filter.mp (hs_sub his)).2 hi0
  · rw [Finset.mem_powersetCard] at hs; by_contra hne
    have hsub : s ⊆ Finset.univ.filter fun i : Fin n ↦ hM.isHermitian.eigenvalues i ≠ 0 :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hne (Finset.prod_eq_zero hi h0)⟩
    have := (Finset.card_le_card hsub).trans hle; omega

theorem PosSemidef.sortedEigenvalues_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (i : Fin n) : 0 ≤ hM.1.sortedEigenvalues i := by
  rw [hM.1.sortedEigenvalues_eq_eigenvalues]; exact hM.eigenvalues_nonneg _

theorem PosSemidef.sumPrincipalMinors_pos_of_rank_ge {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {k : ℕ} (hk : k ≤ M.rank) :
    0 < M.sumPrincipalMinors k := by
  by_contra hle
  have h0 : M.sumPrincipalMinors k = 0 :=
    le_antisymm (not_lt.mp hle) (hM.sumPrincipalMinors_nonneg k)
  cases k with
  | zero => simp at h0
  | succ k' =>
    have := (hM.sumPrincipalMinors_succ_eq_zero_iff_rank_le k').mp h0
    omega

theorem PosSemidef.eigenvalue_lower_bound {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {s B : ℝ}
    (hMs : s ≤ M.sumPrincipalMinors k) (hB1 : 1 ≤ B) (hMB : M.trace ≤ B)
    {j : Fin n} (hj : j.val < k) :
    s / ((Nat.choose n k : ℝ) * B ^ (k - 1)) ≤ hM.1.sortedEigenvalues j := by
  have heig_nn := hM.sortedEigenvalues_nonneg
  have htr : ∑ i : Fin n, hM.1.sortedEigenvalues i = M.trace := by
    rw [← sumPrincipalMinors_one, hM.1.sumPrincipalMinors_eq_sortedEigenvalues]
    simp [Finset.powersetCard_one]
  have heig_le_B : ∀ i : Fin n, hM.1.sortedEigenvalues i ≤ B := fun i ↦
    (Finset.single_le_sum (fun r _ ↦ heig_nn r) (Finset.mem_univ i)).trans (htr ▸ hMB)
  let kIdx : Fin n := ⟨k - 1, by omega⟩
  have hanti := hM.1.antitone_sortedEigenvalues
  refine le_trans ?_ (hanti (b := kIdx) (Fin.le_def.mpr (Nat.le_sub_one_of_lt hj)))
  have hterm_le : ∀ t ∈ Finset.univ.powersetCard k,
      ∏ i ∈ t, hM.1.sortedEigenvalues i ≤ hM.1.sortedEigenvalues kIdx * B ^ (k - 1) := by
    intro t ht; rw [Finset.mem_powersetCard] at ht
    have hex : ∃ i₀ ∈ t, k - 1 ≤ i₀.val := by
      by_contra hno; push Not at hno
      have hcard : t.card ≤ (Finset.range (k - 1)).card := by
        rw [← Finset.card_image_of_injective t Fin.val_injective]
        exact Finset.card_le_card fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (hno i hi)
      rw [Finset.card_range, ht.2] at hcard; omega
    obtain ⟨i₀, hi₀t, hi₀_ge⟩ := hex
    rw [← Finset.mul_prod_erase t _ hi₀t]
    refine mul_le_mul (hanti (Fin.mk_le_mk.mpr hi₀_ge)) ?_
      (Finset.prod_nonneg fun i _ ↦ heig_nn i) (heig_nn kIdx)
    calc ∏ i ∈ t.erase i₀, hM.1.sortedEigenvalues i
        ≤ ∏ _i ∈ t.erase i₀, B := Finset.prod_le_prod₀ (fun r _ ↦ heig_nn r) fun r _ ↦ heig_le_B r
      _ = B ^ (k - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hi₀t, ht.2]
  have hsum_le : M.sumPrincipalMinors k ≤
      (Nat.choose n k : ℝ) * (hM.1.sortedEigenvalues kIdx * B ^ (k - 1)) := by
    rw [hM.1.sumPrincipalMinors_eq_sortedEigenvalues]
    calc ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, hM.1.sortedEigenvalues i
        ≤ ∑ _t ∈ Finset.univ.powersetCard k, hM.1.sortedEigenvalues kIdx * B ^ (k - 1) :=
          Finset.sum_le_sum hterm_le
      _ = (Nat.choose n k : ℝ) * (hM.1.sortedEigenvalues kIdx * B ^ (k - 1)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  have hch_pos : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn
  have _hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  rw [div_le_iff₀ (by positivity)]; nlinarith [hMs]

theorem PosSemidef.eigenvalue_upper_bound {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {k : ℕ} (hkn : k < n) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ j : Fin n, j.val < k → c ≤ hM.1.sortedEigenvalues j)
    {i : Fin n} (hi : k ≤ i.val) :
    hM.1.sortedEigenvalues i ≤ M.sumPrincipalMinors (k + 1) / c ^ k := by
  have heig_nn := hM.sortedEigenvalues_nonneg
  let G : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k
  have hiG : i ∉ G := by simp [G, hi]
  have hG_card : G.card = k := by
    rw [← Finset.card_image_of_injective G Fin.val_injective,
      show G.image Fin.val = Finset.range k from by
        ext m; simp only [G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨_j, hj, hjm⟩ ↦ hjm ▸ hj, fun hm ↦ ⟨⟨m, hm.trans hkn⟩, hm, rfl⟩⟩,
      Finset.card_range]
  have hS_mem : insert i G ∈ Finset.univ.powersetCard (k + 1) := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiG, hG_card]⟩
  have hprod_le : ∏ r ∈ insert i G, hM.1.sortedEigenvalues r ≤ M.sumPrincipalMinors (k + 1) := by
    rw [hM.1.sumPrincipalMinors_eq_sortedEigenvalues]
    exact Finset.single_le_sum (f := fun t ↦ ∏ r ∈ t, hM.1.sortedEigenvalues r)
      (fun t _ ↦ Finset.prod_nonneg fun r _ ↦ heig_nn r) hS_mem
  have hprod_ge : hM.1.sortedEigenvalues i * c ^ k ≤
      ∏ r ∈ insert i G, hM.1.sortedEigenvalues r := by
    rw [Finset.prod_insert hiG]; refine mul_le_mul_of_nonneg_left ?_ (heig_nn i)
    calc c ^ k = ∏ _j ∈ G, c := by rw [Finset.prod_const, hG_card]
      _ ≤ ∏ j ∈ G, hM.1.sortedEigenvalues j := by
          gcongr with j hj; exact hlow j (Finset.mem_filter.mp hj).2
  rw [le_div_iff₀ (pow_pos hc k)]; exact hprod_ge.trans hprod_le

/-! ### 1b. Regularity and derivatives of principal minor sums at diagonal matrices -/

/-- `ContDiffAt` regularity of `x ↦ (M x).sumPrincipalMinors r` from entrywise `ContDiffAt`. -/
theorem _root_.ContDiffAt.sumPrincipalMinors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {M : E → Matrix (Fin n) (Fin n) ℝ} {x₀ : E}
    (hM : ∀ i j : Fin n, ContDiffAt ℝ m (fun x ↦ M x i j) x₀) (r : ℕ) :
    ContDiffAt ℝ m (fun x ↦ (M x).sumPrincipalMinors r) x₀ := by
  simp only [sumPrincipalMinors_def, det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffAt.sum fun s _ ↦ ContDiffAt.sum fun σ _ ↦
    contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM (σ i).1 i.1)

/-- Elementary symmetric polynomial of degree `r` on the complement of `S` in `Finset.univ`. -/
def esymmCompl (d : Fin n → ℝ) (S : Finset (Fin n)) (r : ℕ) : ℝ :=
  ∑ J ∈ (Finset.univ \ S).powersetCard r, ∏ i ∈ J, d i

theorem esymmCompl_def (d : Fin n → ℝ) (S : Finset (Fin n)) (r : ℕ) :
    esymmCompl d S r = ∑ J ∈ (Finset.univ \ S).powersetCard r, ∏ i ∈ J, d i := by rfl

theorem esymmCompl_nonneg {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (S : Finset (Fin n)) (r : ℕ) :
    0 ≤ esymmCompl d S r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hd i

private theorem sum_powersetCard_insert_single {α : Type*} [DecidableEq α] {U : Finset α}
    (f : α → ℝ) (g : Finset α → ℝ) (k : ℕ) :
    ∑ s ∈ U.powersetCard (k + 1), ∑ a ∈ s, f a * g (s.erase a) =
      ∑ a ∈ U, f a * ∑ J ∈ (U.erase a).powersetCard k, g J := by
  have h1 : ∀ s ∈ U.powersetCard (k + 1), ∑ a ∈ s, f a * g (s.erase a) =
      ∑ a ∈ U, if a ∈ s then f a * g (s.erase a) else 0 := fun s hs ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hs).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ s.erase a)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
        hs.1.1 (Finset.mem_erase.mp hx).2⟩, by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; simp⟩)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, heq])
    (fun J hJ ↦ by
      rw [Finset.mem_powersetCard] at hJ
      have haJ : a ∉ J := fun h ↦ (Finset.mem_erase.mp (hJ.1 h)).1 rfl
      exact ⟨insert a J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨ha, hJ.1.trans (Finset.erase_subset _ _)⟩,
          by rw [Finset.card_insert_of_notMem haJ, hJ.2]⟩, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert haJ⟩) (fun _ _ ↦ by simp)

private theorem perm_eq_one_of_eqOn_erase {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {a : α} (h : ∀ c ∈ Finset.univ.erase a, σ c = c) : σ = 1 := by
  ext x; by_cases hx : x = a
  · subst hx; by_contra hne
    exact hne (σ.injective (h (σ x) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
  · exact h x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)

private theorem perm_eq_one_or_swap_of_eqOn_erase_erase {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hab : a ≠ b)
    (h : ∀ c ∈ (Finset.univ.erase a).erase b, σ c = c) : σ = 1 ∨ σ = Equiv.swap a b := by
  by_cases ha : σ a = a
  · left; refine perm_eq_one_of_eqOn_erase (a := b) fun c hc ↦ ?_
    rcases eq_or_ne c a with rfl | hca
    · exact ha
    · exact h c (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hc,
        Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩⟩)
  · right
    have hσa : σ a = b := by
      by_contra hne
      exact ha (σ.injective (h (σ a) (Finset.mem_erase.mpr
        ⟨hne, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩)))
    have hσb : σ b = a := by
      by_contra hne
      have hnb : σ b ≠ b := fun hb ↦ hab (σ.injective (hσa.trans hb.symm))
      exact hnb (σ.injective (h (σ b) (Finset.mem_erase.mpr
        ⟨hnb, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩)))
    ext x; rcases eq_or_ne x a with rfl | hxa; · simp [hσa]
    rcases eq_or_ne x b with rfl | hxb; · simp [hσb, Equiv.swap_apply_right]
    simp [h x (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩⟩),
      Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem sum_powersetCard_insert_pair {α : Type*} [DecidableEq α] {U : Finset α}
    (g : α → α → ℝ) (h : Finset α → ℝ) (k : ℕ) :
    ∑ s ∈ U.powersetCard (k + 2), ∑ a ∈ s, ∑ b ∈ s.erase a, g a b * h ((s.erase a).erase b) =
      ∑ a ∈ U, ∑ b ∈ U.erase a, g a b * ∑ J ∈ ((U.erase a).erase b).powersetCard k, h J := by
  have hstep : ∀ s ∈ U.powersetCard (k + 2),
      ∑ a ∈ s, ∑ b ∈ s.erase a, g a b * h ((s.erase a).erase b) =
        ∑ a ∈ U, if a ∈ s then ∑ b ∈ s.erase a, g a b * h ((s.erase a).erase b) else 0 :=
    fun s hs ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hs).1]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.sum_filter]
  have hbij : ∑ s ∈ (U.powersetCard (k + 2)).filter (a ∈ ·),
      ∑ b ∈ s.erase a, g a b * h ((s.erase a).erase b) =
      ∑ J ∈ (U.erase a).powersetCard (k + 1), ∑ b ∈ J, g a b * h (J.erase b) :=
    Finset.sum_bij (fun s _ ↦ s.erase a)
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
        exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
          hs.1.1 (Finset.mem_erase.mp hx).2⟩, by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; simp⟩)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, heq])
      (fun J hJ ↦ by
        rw [Finset.mem_powersetCard] at hJ
        have haJ : a ∉ J := fun h ↦ (Finset.mem_erase.mp (hJ.1 h)).1 rfl
        exact ⟨insert a J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨ha, hJ.1.trans (Finset.erase_subset _ _)⟩,
            by rw [Finset.card_insert_of_notMem haJ, hJ.2]⟩, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert haJ⟩) (fun _ _ ↦ rfl)
  rw [hbij]; exact sum_powersetCard_insert_single (g a) h k

private theorem prod_subtype_erase_eq {s : Finset (Fin n)} (a : s) (d : Fin n → ℝ) :
    ∏ c ∈ Finset.univ.erase a, d c.1 = ∏ c ∈ s.erase a.1, d c :=
  Finset.prod_bij (fun c _ ↦ c.1)
    (fun c hc ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hc).1 (Subtype.ext h), c.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, Finset.mem_of_mem_erase hy⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem prod_subtype_erase_erase_eq {s : Finset (Fin n)} (a b : s) (d : Fin n → ℝ) :
    ∏ c ∈ (Finset.univ.erase a).erase b, d c.1 = ∏ c ∈ (s.erase a.1).erase b.1, d c :=
  Finset.prod_bij (fun c _ ↦ c.1)
    (fun c hc ↦ have h1 := Finset.mem_erase.mp hc; have h2 := Finset.mem_erase.mp h1.2
      Finset.mem_erase.mpr ⟨fun h ↦ h1.1 (Subtype.ext h),
        Finset.mem_erase.mpr ⟨fun h ↦ h2.1 (Subtype.ext h), c.2⟩⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ have h1 := Finset.mem_erase.mp hy; have h2 := Finset.mem_erase.mp h1.2
      ⟨⟨y, Finset.mem_of_mem_erase h1.2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ h1.1 (congrArg Subtype.val h),
          Finset.mem_erase.mpr ⟨fun h ↦ h2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem deriv_det_submatrix_of_diagonal {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hM : ∀ i j : Fin n, ContDiffAt ℝ 1 (fun t ↦ M t i j) 0)
    (hdiag : M 0 = diagonal d) (s : Finset (Fin n)) :
    deriv (fun t ↦ ((M t).submatrix (Subtype.val : s → Fin n) Subtype.val).det) 0 =
      ∑ a ∈ s, deriv (fun t ↦ M t a a) 0 * ∏ c ∈ s.erase a, d c := by
  have hdet_eq : (fun t ↦ ((M t).submatrix (Subtype.val : s → Fin n) Subtype.val).det) =
      fun t ↦ ∑ σ : Equiv.Perm s, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : s, M t (σ i).1 i.1 := by
    ext t; simp [det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm s, HasDerivAt
      (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : s, M t (σ i).1 i.1)
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ a : s, deriv (fun t ↦ M t (σ a).1 a.1) 0 *
        ∏ c ∈ Finset.univ.erase a, M 0 (σ c).1 c.1) 0 := fun σ ↦ by
    refine ((HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦
      ((hM (σ i).1 i.1).differentiableAt (by simp)).hasDerivAt).const_mul _).congr_deriv ?_
    simp only [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [(HasDerivAt.fun_sum fun σ _ ↦ hterm σ).deriv, Finset.sum_eq_single (1 : Equiv.Perm s)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, hdiag, diagonal_apply_eq]
    rw [← Finset.sum_coe_sort s (fun a ↦ deriv (fun t ↦ M t a a) 0 * ∏ c ∈ s.erase a, d c)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [prod_subtype_erase_eq]
  · intro σ _ hσ1; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
    have hnot : ¬ ∀ c ∈ Finset.univ.erase a, σ c = c := fun h ↦ hσ1 (perm_eq_one_of_eqOn_erase h)
    push Not at hnot; obtain ⟨c, hca, hσc⟩ := hnot
    rw [Finset.prod_eq_zero hca
      (by rw [hdiag, diagonal_apply_ne]; exact fun h ↦ hσc (Subtype.ext h)), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- First derivative at `t = 0` of `(M t).sumPrincipalMinors (k + 1)` when `M 0 = diagonal d`. -/
theorem deriv_sumPrincipalMinors_of_diagonal {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hM : ∀ i j : Fin n, ContDiffAt ℝ 1 (fun t ↦ M t i j) 0)
    (hdiag : M 0 = diagonal d) (k : ℕ) :
    deriv (fun t ↦ (M t).sumPrincipalMinors (k + 1)) 0 =
      ∑ a : Fin n, esymmCompl d {a} k * deriv (fun t ↦ M t a a) 0 := by
  have hdiff : ∀ s : Finset (Fin n), DifferentiableAt ℝ
      (fun t ↦ ((M t).submatrix (Subtype.val : s → Fin n) Subtype.val).det) 0 := fun s ↦ by
    simp only [det_apply, Units.smul_def, zsmul_eq_mul]
    exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
      (DifferentiableAt.fun_finsetProd fun i _ ↦ (hM (σ i).1 i.1).differentiableAt (by simp)) _
  simp only [sumPrincipalMinors_def]; rw [deriv_fun_sum (fun s _ ↦ hdiff s)]
  simp_rw [deriv_det_submatrix_of_diagonal hM hdiag]
  rw [sum_powersetCard_insert_single (fun a ↦ deriv (fun t ↦ M t a a) 0) (fun J ↦ ∏ c ∈ J, d c)]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, esymmCompl_def, Finset.sdiff_singleton_eq_erase]

private theorem deriv_deriv_det_submatrix_of_diagonal {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hM : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun t ↦ M t i j) 0)
    (hdiag : M 0 = diagonal d) (s : Finset (Fin n)) :
    deriv (deriv (fun t ↦ ((M t).submatrix (Subtype.val : s → Fin n) Subtype.val).det)) 0 =
      (∑ a ∈ s, deriv (deriv (fun t ↦ M t a a)) 0 * ∏ c ∈ s.erase a, d c) +
        ∑ a ∈ s, ∑ b ∈ s.erase a,
          (deriv (fun t ↦ M t a a) 0 * deriv (fun t ↦ M t b b) 0 -
            deriv (fun t ↦ M t a b) 0 * deriv (fun t ↦ M t b a) 0) *
          ∏ c ∈ (s.erase a).erase b, d c := by
  have hM_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin n, DifferentiableAt ℝ (fun τ ↦ M τ i j) t := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (((hM i j).of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt (by simp)
  have hM'_d : ∀ i j : Fin n,
      HasDerivAt (deriv fun t ↦ M t i j) (deriv (deriv fun t ↦ M t i j) 0) 0 := fun i j ↦
    (((hM i j).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hdet_d1 : deriv (fun t ↦ ((M t).submatrix (Subtype.val : s → Fin n) Subtype.val).det)
      =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ∑ σ : Equiv.Perm s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ a : s, deriv (fun τ ↦ M τ (σ a).1 a.1) t *
          ∏ c ∈ Finset.univ.erase a, M t (σ c).1 c.1 := by
    filter_upwards [hM_ev] with t ht
    rw [show (fun τ ↦ ((M τ).submatrix (Subtype.val : s → Fin n) Subtype.val).det) =
      fun τ ↦ ∑ σ : Equiv.Perm s, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : s, M τ (σ i).1 i.1 from
      funext fun τ ↦ by simp [det_apply, Units.smul_def, zsmul_eq_mul]]
    refine (HasDerivAt.fun_sum fun σ _ ↦ ((HasDerivAt.fun_finsetProd (u := Finset.univ)
      fun i _ ↦ (ht (σ i).1 i.1).hasDerivAt).const_mul _).congr_deriv ?_).deriv
    simp only [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hdet_d1.deriv_eq]
  have hterm : ∀ σ : Equiv.Perm s, HasDerivAt
      (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ a : s, deriv (fun τ ↦ M τ (σ a).1 a.1) t *
        ∏ c ∈ Finset.univ.erase a, M t (σ c).1 c.1)
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ a : s,
        (deriv (deriv fun τ ↦ M τ (σ a).1 a.1) 0 * ∏ c ∈ Finset.univ.erase a, M 0 (σ c).1 c.1 +
          deriv (fun τ ↦ M τ (σ a).1 a.1) 0 *
            ∑ b ∈ Finset.univ.erase a, deriv (fun τ ↦ M τ (σ b).1 b.1) 0 *
              ∏ c ∈ (Finset.univ.erase a).erase b, M 0 (σ c).1 c.1)) 0 := fun σ ↦ by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ (hM'_d (σ a).1 a.1).mul ?_).const_mul _
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ.erase a) fun c _ ↦
      ((hM (σ c).1 c.1).differentiableAt (by simp)).hasDerivAt).congr_deriv ?_
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [(HasDerivAt.fun_sum fun σ _ ↦ hterm σ).deriv]
  simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (1 : Equiv.Perm s)]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq, hdiag, diagonal_apply_eq]
      rw [← Finset.sum_coe_sort s (fun a ↦ deriv (deriv fun t ↦ M t a a) 0 * ∏ c ∈ s.erase a, d c)]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [prod_subtype_erase_eq]
    · intro σ _ hσ1; refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnot : ¬ ∀ c ∈ Finset.univ.erase a, σ c = c := fun h ↦ hσ1 (perm_eq_one_of_eqOn_erase h)
      push Not at hnot; obtain ⟨c, hca, hσc⟩ := hnot
      rw [Finset.prod_eq_zero hca
        (by rw [hdiag, diagonal_apply_ne]; exact fun h ↦ hσc (Subtype.ext h)), mul_zero, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Equiv.Perm s))]
    rw [← Finset.sum_coe_sort s (fun a ↦ ∑ b ∈ s.erase a,
      (deriv (fun t ↦ M t a a) 0 * deriv (fun t ↦ M t b b) 0 -
        deriv (fun t ↦ M t a b) 0 * deriv (fun t ↦ M t b a) 0) *
      ∏ c ∈ (s.erase a).erase b, d c)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpair : ∑ b ∈ Finset.univ.erase a, ∑ σ : Equiv.Perm s,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (deriv (fun τ ↦ M τ (σ a).1 a.1) 0 *
          (deriv (fun τ ↦ M τ (σ b).1 b.1) 0 *
            ∏ c ∈ (Finset.univ.erase a).erase b, M 0 (σ c).1 c.1)) =
        ∑ b ∈ Finset.univ.erase a,
          (deriv (fun t ↦ M t a.1 a.1) 0 * deriv (fun t ↦ M t b.1 b.1) 0 -
            deriv (fun t ↦ M t a.1 b.1) 0 * deriv (fun t ↦ M t b.1 a.1) 0) *
          ∏ c ∈ (s.erase a.1).erase b.1, d c := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      rw [Finset.sum_eq_add (1 : Equiv.Perm s) (Equiv.swap a b)
        (fun h ↦ hab (by simpa using Equiv.congr_fun h a))]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
          id_eq, Equiv.Perm.sign_swap hab, Units.val_neg, Int.cast_neg, neg_mul,
          Equiv.swap_apply_left, Equiv.swap_apply_right, hdiag, diagonal_apply_eq]
        have hprod1 := prod_subtype_erase_erase_eq a b d
        have hprod2 : ∏ c ∈ (Finset.univ.erase a).erase b,
            diagonal d (Equiv.swap a b c).1 c.1 = ∏ c ∈ (s.erase a.1).erase b.1, d c := by
          rw [← hprod1]; refine Finset.prod_congr rfl fun c hc ↦ ?_
          have h1 := Finset.mem_erase.mp hc; have h2 := Finset.mem_erase.mp h1.2
          rw [Equiv.swap_apply_of_ne_of_ne h2.1 h1.1, diagonal_apply_eq]
        rw [hprod1, hprod2]; ring
      · intro σ _ ⟨hσ1, hσswap⟩
        have hnot : ¬ ∀ c ∈ (Finset.univ.erase a).erase b, σ c = c := fun h ↦ by
          rcases perm_eq_one_or_swap_of_eqOn_erase_erase hab h with rfl | rfl <;> contradiction
        push Not at hnot; obtain ⟨c, hc_mem, hσc⟩ := hnot
        rw [Finset.prod_eq_zero hc_mem
          (by rw [hdiag, diagonal_apply_ne]; exact fun h ↦ hσc (Subtype.ext h)),
          mul_zero, mul_zero, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hpair]
    exact Finset.sum_bij (fun b _ ↦ b.1)
      (fun b hb ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, Finset.mem_of_mem_erase hy⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Second derivative at `t = 0` of `(M t).sumPrincipalMinors (k + 1)` when `M 0 = diagonal d`. -/
theorem deriv_deriv_sumPrincipalMinors_of_diagonal {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hM : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun t ↦ M t i j) 0)
    (hdiag : M 0 = diagonal d) (k : ℕ) :
    deriv (deriv (fun t ↦ (M t).sumPrincipalMinors (k + 1))) 0 =
      (∑ a : Fin n, esymmCompl d {a} k * deriv (deriv (fun t ↦ M t a a)) 0) +
        if k = 0 then 0 else
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
            esymmCompl d {a, b} (k - 1) *
              (deriv (fun t ↦ M t a a) 0 * deriv (fun t ↦ M t b b) 0 -
                deriv (fun t ↦ M t a b) 0 * deriv (fun t ↦ M t b a) 0) := by
  have hM_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin n, DifferentiableAt ℝ (fun τ ↦ M τ i j) t := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (((hM i j).of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt (by simp)
  have hd1 : deriv (fun t ↦ (M t).sumPrincipalMinors (k + 1)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ ∑ s ∈ Finset.univ.powersetCard (k + 1),
        deriv (fun τ ↦ ((M τ).submatrix (Subtype.val : s → Fin n) Subtype.val).det) t := by
    refine hM_ev.mono fun t ht ↦ ?_
    simp only [sumPrincipalMinors_def]
    exact deriv_fun_sum fun s _ ↦ by
      simp only [det_apply, Units.smul_def, zsmul_eq_mul]
      exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
        (DifferentiableAt.fun_finsetProd fun i _ ↦ ht (σ i).1 i.1) _
  have hdet_cd : ∀ s : Finset (Fin n), ContDiffAt ℝ 2
      (fun t ↦ ((M t).submatrix (Subtype.val : s → Fin n) Subtype.val).det) 0 := fun s ↦ by
    simp only [det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM (σ i).1 i.1)
  rw [hd1.deriv_eq, deriv_fun_sum fun s _ ↦
    ((hdet_cd s).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)]
  simp_rw [deriv_deriv_det_submatrix_of_diagonal hM hdiag, Finset.sum_add_distrib]
  congr 1
  · rw [sum_powersetCard_insert_single (fun a ↦ deriv (deriv fun t ↦ M t a a) 0)
      (fun J ↦ ∏ c ∈ J, d c)]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_comm, esymmCompl_def, Finset.sdiff_singleton_eq_erase]
  · cases k with
    | zero =>
      simp only [Nat.reduceAdd, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero ?_
      intro b hb
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2
      simp only [Finset.mem_singleton] at ha; subst ha; simp at hb
    | succ k' =>
      simp only [Nat.add_succ_sub_one, add_zero, Nat.succ_ne_zero, ↓reduceIte]
      rw [sum_powersetCard_insert_pair
        (fun a b ↦ deriv (fun t ↦ M t a a) 0 * deriv (fun t ↦ M t b b) 0 -
          deriv (fun t ↦ M t a b) 0 * deriv (fun t ↦ M t b a) 0) (fun J ↦ ∏ c ∈ J, d c)]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_comm, esymmCompl_def, show Finset.univ \ ({a, b} : Finset (Fin n)) =
        (Finset.univ.erase a).erase b from by ext x; simp [and_comm, eq_comm]]

end SumPrincipalMinors

end Matrix

namespace TauCeti

namespace PDE

/-- **Strong minimum principle wrapper for nonnegative `C²` functions.** If `U` is open and
preconnected, `φ ∈ C²(U)` satisfies `0 ≤ φ`, `φ x₀ = 0`, and `Δ φ ≤ C₁ ‖∇φ‖ + C₂ φ` on `U` with
`0 ≤ C₁, C₂`, then `φ` vanishes identically on `U`. -/
theorem eqOn_zero_of_laplacian_le_norm_gradient_add_mul {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hφ_nn : ∀ x ∈ U, 0 ≤ φ x) (hφ0 : φ x₀ = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hineq : ∀ x ∈ U, Δ φ x ≤ C₁ * ‖gradient φ x‖ + C₂ * φ x) :
    EqOn φ (const _ 0) U := by
  let b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if gradient φ x = 0 then 0 else -(C₁ / ‖gradient φ x‖) • gradient φ x
  have hb_bound : ∀ x, ‖b x‖ ≤ C₁ := fun x ↦ by
    by_cases hg : gradient φ x = 0
    · simp [b, hg, hC₁]
    · have hgn : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hg
      simp only [b, hg, ↓reduceIte, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hC₁ hgn.le), div_mul_cancel₀ _ hgn.ne', le_refl]
  have hres := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
    (u := φ) (b := b) (c := fun _ ↦ C₂) hU hx₀ hU_conn
    (fun x hx ↦ hφ.contDiffAt (hU.mem_nhds hx)) (fun _ _ ↦ hC₂)
    (fun _ _ ↦ isBoundedUnder_const)
    (fun _ _ ↦ isBoundedUnder_of_eventually_le (.of_forall hb_bound))
    ?_ hφ0.le (fun x hx ↦ hφ0 ▸ hφ_nn x hx)
  · intro x hx
    simpa [hφ0] using hres hx
  · intro x hx
    have hfd : fderiv ℝ φ x (b x) = -(C₁ * ‖gradient φ x‖) := by
      rw [← inner_gradient_left]
      by_cases hg : gradient φ x = 0
      · simp [b, hg]
      · have hgn : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hg
        simp only [b, hg, ↓reduceIte, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgn.ne']
    linarith [hineq x hx]

/-! ### 2a. Hessian matrix, rank, orthogonal invariance, and calculus helpers -/

section HessianAPI

variable {n : ℕ}

/-- The rank of the Hessian matrix `hessianMatrix w x`. -/
def hessianRank (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (hessianMatrix w x).rank

theorem hessianRank_def (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianRank w x = (hessianMatrix w x).rank := by rfl

theorem hessianRank_le (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianRank w x ≤ n := by
  rw [hessianRank_def, Matrix.rank]
  simpa using Submodule.finrank_le (LinearMap.range (hessianMatrix w x).mulVecLin)

theorem isHermitian_hessianMatrix {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w x) :
    (hessianMatrix w x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hessianMatrix_apply]
  exact (hw.isSymmSndFDerivAt (by simp)).eq _ _

theorem hessianMatrix_dotProduct_mulVec {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n)) :
    dotProduct (z : Fin n → ℝ) ((hessianMatrix w x).mulVec (z : Fin n → ℝ)) =
      fderiv ℝ (fderiv ℝ w) x z z := by
  have hz : z = ∑ i : Fin n, z i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z).symm
  conv_rhs => rw [hz]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, hessianMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem posSemidef_hessianMatrix_iff {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w x) :
    (hessianMatrix w x).PosSemidef ↔
      ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ w) x z z := by
  refine ⟨fun h z ↦ ?_, fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_hessianMatrix hw) fun z ↦ ?_⟩
  · rw [← hessianMatrix_dotProduct_mulVec]; exact h.re_dotProduct_nonneg (z : Fin n → ℝ)
  · let z' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm z
    rw [show z = (z' : Fin n → ℝ) from rfl, star_trivial, hessianMatrix_dotProduct_mulVec]
    exact h z'

theorem posDef_hessianMatrix_iff {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w x) :
    (hessianMatrix w x).PosDef ↔
      ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ w) x z z := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_hessianMatrix hw) fun z hz ↦ ?_⟩
  · rw [← hessianMatrix_dotProduct_mulVec]
    exact h.re_dotProduct_pos fun h0 ↦ hz (by ext i; exact congrFun h0 i)
  · let z' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm z
    have hz' : z' ≠ 0 := fun h0 ↦ hz (by ext i; exact congrArg (fun v ↦ v i) h0)
    rw [show z = (z' : Fin n → ℝ) from rfl, star_trivial, hessianMatrix_dotProduct_mulVec]
    exact h z' hz'

theorem hessianRank_eq_n_iff_posDef {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w x)
    (hconv : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ w) x z z) :
    hessianRank w x = n ↔
      ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ w) x z z := by
  have hpsd := (posSemidef_hessianMatrix_iff hw).mpr hconv
  rw [← posDef_hessianMatrix_iff hw, hpsd.1.posDef_iff_eigenvalues_pos, hessianRank_def,
    hpsd.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  refine ⟨fun h i ↦ ?_, fun h ↦ by simp [Finset.filter_true_of_mem fun j _ ↦ (h j).ne']⟩
  have hfilt := Finset.eq_univ_of_card (Finset.univ.filter fun j ↦ hpsd.1.eigenvalues j ≠ 0)
    (by simpa using h)
  have hm := Finset.mem_univ i; rw [← hfilt] at hm
  exact lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) (Finset.mem_filter.mp hm).2.symm

theorem trace_hessianMatrix {w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    (hessianMatrix w x).trace = Δ w x := by
  rw [Matrix.trace, congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, hessianMatrix_apply, iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- Orthogonal matrix associated to a linear isometry equivalence `l` on
`EuclideanSpace ℝ (Fin n)`. -/
def unitaryOfLinearIsometryEquiv
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
      ((EuclideanSpace.basisFun (Fin n) ℝ).map l).toBasis,
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary
      ((EuclideanSpace.basisFun (Fin n) ℝ).map l)⟩

theorem hessianMatrix_comp_add_isometry {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n))
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w (x + l y)) :
    hessianMatrix (fun z ↦ w (x + l z)) y =
      star (unitaryOfLinearIsometryEquiv l : Matrix (Fin n) (Fin n) ℝ) *
        hessianMatrix w (x + l y) *
        (unitaryOfLinearIsometryEquiv l : Matrix (Fin n) (Fin n) ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (unitaryOfLinearIsometryEquiv l : Matrix (Fin n) (Fin n) ℝ)
  have hU_entry : ∀ a i, U a i = l (EuclideanSpace.single i 1) a := fun a i ↦ by
    simp [U, unitaryOfLinearIsometryEquiv, Module.Basis.toMatrix_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hf_d2 : ∀ i j, fderiv ℝ (fderiv ℝ (fun z ↦ w (x + l z))) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ w) (x + l y)
        (l (EuclideanSpace.single i 1)) (l (EuclideanSpace.single j 1)) := fun i j ↦ by
    have hcomp : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ x + l z) y :=
      contDiffAt_const.add l.toContinuousLinearEquiv.contDiff.contDiffAt
    have hl_fd : ∀ z, HasFDerivAt (fun z ↦ x + l z)
        (l.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) z := fun z ↦
      l.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_add x
    have hl1 : fderiv ℝ (fun z ↦ x + l z) y =
        (l.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := (hl_fd y).fderiv
    have hl2 : fderiv ℝ (fderiv ℝ fun z ↦ x + l z) y = 0 := by
      rw [show fderiv ℝ (fun z ↦ x + l z) = fun _ ↦
        (l.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) from
        funext fun z ↦ (hl_fd z).fderiv, fderiv_const_apply]
    simpa [Function.comp_def, hl1, hl2] using fderiv_fderiv_comp_apply (φ := fun z ↦ x + l z)
      hw hcomp (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  ext i j
  rw [hessianMatrix_apply, hf_d2, Matrix.mul_assoc, Matrix.mul_apply]
  have hexp : ∀ k, l (EuclideanSpace.single k 1) =
      ∑ a : Fin n, U a k • EuclideanSpace.single a (1 : ℝ) := fun k ↦ by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, hU_entry] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (l (EuclideanSpace.single k 1))).symm
  conv_lhs => rw [hexp i, hexp j]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.star_apply, star_trivial, Matrix.mul_apply,
    Finset.mul_sum, hessianMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem sumPrincipalMinors_hessianMatrix_comp_add_isometry
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w (x + l y)) (r : ℕ) :
    (hessianMatrix (fun z ↦ w (x + l z)) y).sumPrincipalMinors r =
      (hessianMatrix w (x + l y)).sumPrincipalMinors r := by
  rw [hessianMatrix_comp_add_isometry x l hw]
  exact Matrix.sumPrincipalMinors_conj r (star (unitaryOfLinearIsometryEquiv l)) _

theorem gradient_comp_add_isometry {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n))
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ φ (x + l z)) y = l.symm (gradient φ (x + l y)) := by
  by_cases hφ : DifferentiableAt ℝ φ (x + l y)
  · apply ext_inner_right ℝ; intro v
    have hfd : HasFDerivAt (fun z ↦ x + l z)
        (l.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) y :=
      l.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_add x
    rw [inner_gradient_left,
      show fderiv ℝ (fun z ↦ φ (x + l z)) y v = fderiv ℝ φ (x + l y) (l v) from by
        change fderiv ℝ (φ ∘ fun z ↦ x + l z) y v = _; rw [(hφ.hasFDerivAt.comp y hfd).fderiv]; rfl,
      ← inner_gradient_left]
    change ⟪gradient φ (x + l y), l v⟫_ℝ = ⟪l.symm (gradient φ (x + l y)), v⟫_ℝ
    rw [← l.inner_map_map (l.symm (gradient φ (x + l y))) v, l.apply_symm_apply]
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ φ (x + l z)) y := fun hc ↦ by
      have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ l.symm (w - x))
          (l.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (x + l y) :=
        l.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (x + l y)
          ((hasFDerivAt_id (x + l y)).sub_const x)
      have hc' : HasFDerivAt (fun z ↦ φ (x + l z)) (fderiv ℝ (fun z ↦ φ (x + l z)) y)
          (l.symm ((x + l y) - x)) := by simpa using hc.hasFDerivAt
      have hinv := (hc'.comp (x + l y) hfd).differentiableAt
      rw [show (fun z ↦ φ (x + l z)) ∘ (fun w ↦ l.symm (w - x)) = φ from by ext z; simp] at hinv
      exact hφ hinv
    simp [gradient, fderiv_zero_of_not_differentiableAt hφ,
      fderiv_zero_of_not_differentiableAt hnot]

theorem laplacian_comp_add_isometry (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    Δ (fun z ↦ φ (x + l z)) y = Δ φ (x + l y) := by
  have h1 : (fun z ↦ φ (x + l z)) = (fun w ↦ φ (w + x)) ∘ l := by ext z; simp [add_comm]
  rw [h1, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    TauCeti.laplacian_comp_add_right, add_comm]

theorem fderiv_fderiv_nonneg_of_convexOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w Ω) (hconv : ConvexOn ℝ Ω w) :
    ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ w) x z z := by
  intro x hx z
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <|
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ x + t • z) 0).eventually
      (show Ω ∈ 𝓝 (x + (0 : ℝ) • z) from by simpa using hΩ.mem_nhds hx)
  let g : ℝ → ℝ := fun t ↦ w (x + t • z)
  have hg_cd : ContDiffOn ℝ 2 g (ball 0 ε) := fun t ht ↦
    ((hw.contDiffAt (hΩ.mem_nhds (hball ht))).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
  have hg_conv : ConvexOn ℝ (ball (0 : ℝ) ε) g := by
    refine ⟨convex_ball 0 ε, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt : x + (a * t₁ + b * t₂) • z = a • (x + t₁ • z) + b • (x + t₂ • z) := by
      calc x + (a * t₁ + b * t₂) • z = (a + b) • x + (a * t₁ + b * t₂) • z := by rw [hab, one_smul]
        _ = a • (x + t₁ • z) + b • (x + t₂ • z) := by module
    simpa [g, smul_eq_mul, hpt] using hconv.2 (hball ht₁) (hball ht₂) ha hb hab
  have hg'_mono : MonotoneOn (deriv g) (ball (0 : ℝ) ε) :=
    hg_conv.monotoneOn_deriv fun t ht ↦
      (hg_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
  have hg'_d : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (((hg_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε))).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (deriv g (0 + t) - deriv g 0) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hε)),
      self_mem_nhdsWithin] with t ht ht_pos
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    simpa [smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht0.le)
      (sub_nonneg.mpr (hg'_mono (mem_ball_self hε) ht ht0.le))
  have hd2_nn : 0 ≤ deriv (deriv g) 0 := ge_of_tendsto hg'_d.tendsto_slope_zero_right hslope
  have h2 := iteratedDeriv_two_comp (f := w) (γ := fun t : ℝ ↦ x + t • z) (t := 0)
    (by simpa using hw.contDiffAt (hΩ.mem_nhds hx))
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hγ1 : deriv (fun t : ℝ ↦ x + t • z) 0 = z := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x).deriv
  have hγ2 : iteratedDeriv 2 (fun t : ℝ ↦ x + t • z) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show (deriv fun t : ℝ ↦ x + t • z) = fun _ ↦ z from
      funext fun s ↦ by simpa using (((hasDerivAt_id s).smul_const z).const_add x).deriv,
      deriv_const]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hγ1, hγ2, map_zero, add_zero, zero_smul,
    add_zero] at h2
  change 0 ≤ deriv (deriv (w ∘ fun t : ℝ ↦ x + t • z)) 0 at hd2_nn
  rwa [← h2]

theorem deriv_deriv_inv_nonneg_iff {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t)
    (hg_pos : 0 < g t) :
    0 ≤ deriv (deriv fun s ↦ (g s)⁻¹) t ↔ g t * deriv (deriv g) t ≤ 2 * (deriv g t) ^ 2 := by
  have hg_ev : ∀ᶠ s in 𝓝 t, g s ≠ 0 ∧ ContDiffAt ℝ 2 g s :=
    (hg.continuousAt.eventually (isOpen_ne.mem_nhds hg_pos.ne')).and (hg.eventually (by simp))
  have hd1 : (deriv fun s ↦ (g s)⁻¹) =ᶠ[𝓝 t] fun s ↦ -(deriv g s) / (g s) ^ 2 := by
    filter_upwards [hg_ev] with s ⟨hs0, hgs⟩
    simpa [neg_div] using ((hgs.differentiableAt (by simp)).hasDerivAt.fun_inv hs0).deriv
  have hd2 : deriv (deriv fun s ↦ (g s)⁻¹) t =
      (2 * (deriv g t) ^ 2 - g t * deriv (deriv g) t) / (g t) ^ 3 := by
    rw [hd1.deriv_eq]
    have hg0 := (hg.differentiableAt (by simp)).hasDerivAt
    have hg1 : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
      ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hden : HasDerivAt (fun s ↦ g s * g s) (2 * g t * deriv g t) t :=
      (hg0.fun_mul hg0).congr_deriv (by ring)
    have hdiv := (hg1.fun_neg.fun_div hden (mul_ne_zero hg_pos.ne' hg_pos.ne')).deriv
    simpa only [sq] using by rw [hdiv]; field_simp [hg_pos.ne']; ring
  rw [hd2, div_nonneg_iff]
  have hgt3 : 0 < (g t) ^ 3 := pow_pos hg_pos 3
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ Or.inl ⟨by linarith, hgt3.le⟩⟩

end HessianAPI

end PDE

end TauCeti

