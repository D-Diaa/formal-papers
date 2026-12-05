module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonTightness

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Tightness with Constants of Tsirelson's Space `T` (Ferenczi–Rosendal Theorem)

This module proves under standard Lean axioms that the canonical unconditional Schauder basis of
`TsirelsonSpace 𝕜` ($\mathcal{T}(\mathbb{K}) = \mathcal{T}^{(1)}(\mathbb{K})$) over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is tight with constants
(`TsirelsonConvexified.isTightWithConstants_one`):

1. **Subsequence $\ell^1$-non-equivalence via reflexivity**:
   no infinite coordinate subsequence of $\mathcal{T}(\mathbb{R})$ dominates the $\ell^1$ norm,
   yielding arbitrarily small convex combinations of basis vectors.
2. **Coordinate-ratio grid quantization and Rademacher square-function reduction**:
   given an embedding of `(unconditionalBasis 𝕜 1).basisSpan (Set.range p)` into the complement of
   $[a_j, b_j]$ with constant $j \ge 1$, kernel vectors in $(a_j + 1)$-dimensional coordinate
   blocks map into $[b_j + 1, \infty)$; partitioning coordinates by normalized grid buckets and
   applying universal $\ell^1_d$-cotype (`Tsirelson.sum_tENorm_le_twelve_mul_tENorm_sum`) together
   with Rademacher moment comparison transfers the Tsirelson norm to an $\ell^1(\ell^2)$ norm with
   uniform constant $C_1 = 8000 j$.
3. **Finitary Kadec–Pełczyński peak-splitting contradiction**:
   on a pre-computed finite hierarchy of admissible blocks $B_0 < B_1 < \dots < B_{N - 1}$,
   separating heavy peak coordinates from bounded bulk coordinates produces pairwise disjoint heavy
   subsets forcing an $\ell^1$ lower bound that contradicts step 1.
4. **Main theorem**:
   combining step 3 with normalized block-basis extraction yields
   `TsirelsonConvexified.isTightWithConstantsIn_basisSpan_one` and
   `TsirelsonConvexified.isTightWithConstants_one`.

## Main declarations

- `TsirelsonConvexified.isTightWithConstantsIn_basisSpan_one`
- `TsirelsonConvexified.isTightWithConstants_one`

## Source correspondence

References: V. Ferenczi and C. Rosendal, *Banach spaces without minimal subspaces*, J. Funct. Anal.
**257** (2009), 149–193, Proposition 4.2 and Example 4.3; P. G. Casazza and T. J. Shura,
*Tsirelson's Space*, Lecture Notes in Math. **1363**, Springer, 1989, Theorem I.14.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Tsirelson lp

namespace TsirelsonConvexified

section SubsequenceL1Failure

private lemma norm_sum_basisVec_congr_norm {ι 𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (s : Finset ι) {φ : ι → ℕ} (hφ : Set.InjOn φ s) {a : ι → 𝕜₁} {b : ι → 𝕜₂}
    (hab : ∀ i ∈ s, ‖a i‖ = ‖b i‖) :
    ‖∑ i ∈ s, a i • basisVec 𝕜₁ 1 (φ i)‖ = ‖∑ i ∈ s, b i • basisVec 𝕜₂ 1 (φ i)‖ := by
  rw [norm_def, norm_def]; congr 1
  have h1 := Tsirelson.convexENorm_rpow_eq_one (p := 1) ⇑(∑ i ∈ s, a i • basisVec 𝕜₁ 1 (φ i))
  have h2 := Tsirelson.convexENorm_rpow_eq_one (p := 1) ⇑(∑ i ∈ s, b i • basisVec 𝕜₂ 1 (φ i))
  simp only [ENNReal.rpow_one, Real.rpow_one] at h1 h2
  rw [h1, h2]; congr 1; ext n; simp only [finset_sum_apply]
  by_cases hex : ∃ i₀ ∈ s, n = φ i₀
  · obtain ⟨i₀, hi₀, rfl⟩ := hex
    rw [Finset.sum_eq_single i₀
          (fun i hi hne ↦ by simp [smul_apply, basisVec_apply, hφ.ne hi₀ hi hne.symm])
          (fun h ↦ absurd hi₀ h),
        Finset.sum_eq_single i₀
          (fun i hi hne ↦ by simp [smul_apply, basisVec_apply, hφ.ne hi₀ hi hne.symm])
          (fun h ↦ absurd hi₀ h)]
    simp [smul_apply, basisVec_apply, hab i₀ hi₀]
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [smul_apply, basisVec_apply, hex i hi],
        Finset.sum_eq_zero fun i hi ↦ by simp [smul_apply, basisVec_apply, hex i hi]]
    simp

private lemma strictMono_l1_iso_false {p : ℕ → ℕ} (hp : StrictMono p) (C : ℝ) (hC : 1 ≤ C)
    (hdom : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ∑ k ∈ s, ‖a k‖ ≤ C * ‖∑ k ∈ s, a k • basisVec ℝ 1 (p k)‖) : False := by
  classical
  let S : Submodule ℝ (TsirelsonSpace ℝ) :=
    { carrier := {x | ∀ n, (∀ k, n ≠ p k) → x n = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy n hn ↦ by simp [hx n hn, hy n hn]
      smul_mem' := fun _ _ hx n hn ↦ by simp [hx n hn] }
  have hS_closed : IsClosed (S : Set (TsirelsonSpace ℝ)) := by
    rw [show (S : Set (TsirelsonSpace ℝ)) =
        ⋂ (n : ℕ) (_ : ∀ k, n ≠ p k), (coordCLM ℝ 1 n) ⁻¹' {0} by ext x; simp [S]]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (coordCLM ℝ 1 _).continuous
  let fwdFun (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), if p k = n then a k else 0
  have hfwd_at (a : ℕ → ℝ) (k : ℕ) : fwdFun a (p k) = a k := by
    dsimp only [fwdFun]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hp.injective.ne hk'])
      (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hp.id_le k))) h)]; simp
  have hfwd_off (a : ℕ → ℝ) {n : ℕ} (hn : ∀ k, n ≠ p k) : fwdFun a n = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [(hn k).symm]
  have hfwd_enorm (a : ℓ^1(ℕ, ℝ)) : Tsirelson.convexENorm 1 (fwdFun a) ≤ ENNReal.ofReal ‖a‖ := by
    have hle := Tsirelson.convexENorm_le_lp (p := 1) (fwdFun a)
    simp only [div_one, ENNReal.rpow_one] at hle
    have hsum : Summable (fun k ↦ ‖a k‖) := by
      simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hnorm_a : ‖a‖ = ∑' k, ‖a k‖ := by
      simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) a
    have htsum : ∑' n, ‖fwdFun a n‖ₑ ≤ ∑' k, ‖a k‖ₑ := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ le_iSup_of_le N ?_
      have hterm (n : ℕ) (hn : n ∈ Finset.range N) :
          ‖fwdFun a n‖ₑ ≤ ∑ k ∈ Finset.range N, if p k = n then ‖a k‖ₑ else 0 := by
        by_cases hex : ∃ k, n = p k
        · obtain ⟨k, rfl⟩ := hex
          have hkN := Finset.mem_range.2 (lt_of_le_of_lt (hp.id_le k) (Finset.mem_range.1 hn))
          rw [hfwd_at, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hp.injective.ne hk'])
            (fun h ↦ absurd hkN h)]; simp
        · push Not at hex; rw [hfwd_off a hex, eNorm_zero]; exact zero_le
      calc ∑ n ∈ Finset.range N, ‖fwdFun a n‖ₑ
          ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
              if p k = n then ‖a k‖ₑ else 0 := Finset.sum_le_sum hterm
        _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
              if p k = n then ‖a k‖ₑ else 0 := Finset.sum_comm
        _ ≤ ∑ k ∈ Finset.range N, ‖a k‖ₑ := Finset.sum_le_sum fun k _ ↦ by
              by_cases hk : p k ∈ Finset.range N
              · rw [Finset.sum_eq_single (p k) (fun _ _ hn ↦ by simp [Ne.symm hn])
                  (fun h ↦ absurd hk h)]; simp
              · rw [Finset.sum_eq_zero fun n hn ↦ by
                    simp [show p k ≠ n from fun h ↦ hk (h ▸ hn)]]; exact zero_le
    exact (hle.trans htsum).trans_eq (by
      rw [tsum_congr fun k ↦ (ofReal_norm (a k)).symm, hnorm_a,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum])
  let fwd : ℓ^1(ℕ, ℝ) →L[ℝ] S := LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨⟨fwdFun a, lt_of_le_of_lt (hfwd_enorm a) ENNReal.ofReal_lt_top⟩,
        fun _ hn ↦ hfwd_off a hn⟩
      map_add' := fun a b ↦ by
        ext n; change fwdFun ⇑(a + b) n = fwdFun ⇑a n + fwdFun ⇑b n
        dsimp only [fwdFun]; simp only [lp.coeFn_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      map_smul' := fun c a ↦ by ext n; simp [fwdFun, Finset.mul_sum, mul_ite] }
    1 (fun a ↦ by
      rw [one_mul]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfwd_enorm a)).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg a)))
  have hmem_l1 (x : S) : Memℓp (fun k ↦ x.1 (p k)) 1 ∧ ∑' k, ‖x.1 (p k)‖ ≤ C * ‖x‖ := by
    have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, ‖x.1 (p k)‖ ≤ C * ‖x‖ := by
      refine (hdom (Finset.range N) (fun k ↦ x.1 (p k))).trans (mul_le_mul_of_nonneg_left
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ ?_) (by linarith))
      rw [finset_sum_apply]
      by_cases hex : ∃ k₀ ∈ Finset.range N, n = p k₀
      · obtain ⟨k₀, hk₀, rfl⟩ := hex
        rw [Finset.sum_eq_single k₀
          (fun k _ hne ↦ by simp [smul_apply, basisVec_apply, hp.injective.ne hne.symm])
          (fun h ↦ absurd hk₀ h)]; simp [smul_apply, basisVec_apply]
      · push Not at hex
        rw [Finset.sum_eq_zero fun k hk ↦ by simp [smul_apply, basisVec_apply, hex k hk],
          norm_zero]; exact norm_nonneg _
    have hsum := summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpartial
    exact ⟨(memℓp_gen_iff (by norm_num)).2 (by simpa using hsum),
      Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hpartial⟩
  let bwd : S →L[ℝ] ℓ^1(ℕ, ℝ) := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x.1 (p k), (hmem_l1 x).1⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    C (fun x ↦ by
      have hnorm : ‖(⟨fun k ↦ x.1 (p k), (hmem_l1 x).1⟩ : ℓ^1(ℕ, ℝ))‖ = ∑' k, ‖x.1 (p k)‖ := by
        simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
          (⟨fun k ↦ x.1 (p k), (hmem_l1 x).1⟩ : ℓ^1(ℕ, ℝ))
      exact hnorm.le.trans (hmem_l1 x).2)
  let e : ℓ^1(ℕ, ℝ) ≃L[ℝ] S := ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun a ↦ by ext k; exact hfwd_at a k)
    (fun x ↦ by
      ext n; by_cases hex : ∃ k, n = p k
      · obtain ⟨k, rfl⟩ := hex; exact hfwd_at _ k
      · push Not at hex; exact (hfwd_off _ hex).trans (x.2 n hex).symm)
  exact lp.not_surjective_inclusionInDoubleDual_one (𝕜 := ℝ) (ι := ℕ)
    ((ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).2
      (S.surjective_inclusionInDoubleDual hS_closed (surjective_inclusionInDoubleDual ℝ 1)))

private lemma exists_finset_l1_ratio_gt_index {p : ℕ → ℕ} (hp : StrictMono p) (M : ℝ) :
    ∃ (s : Finset ℕ) (z : ℕ → ℝ),
      (∀ k ∈ s, 0 ≤ z k) ∧ (∑ k ∈ s, z k) = 1 ∧
      M * ‖∑ k ∈ s, z k • basisVec ℝ 1 (p k)‖ < 1 := by
  let C : ℝ := max M 1
  have hraw : ∃ (s : Finset ℕ) (z : ℕ → ℝ),
      (∀ k ∈ s, 0 ≤ z k) ∧ C * ‖∑ k ∈ s, z k • basisVec ℝ 1 (p k)‖ < ∑ k ∈ s, z k := by
    by_contra hnot; push Not at hnot
    refine strictMono_l1_iso_false hp C (le_max_right M 1) fun s a ↦ ?_
    have hnorm_eq := norm_sum_basisVec_congr_norm s hp.injective.injOn
      (a := fun k ↦ ‖a k‖) (b := a) (fun _ _ ↦ norm_norm _)
    exact hnorm_eq ▸ hnot s (fun k ↦ ‖a k‖) (fun _ _ ↦ norm_nonneg _)
  obtain ⟨s, z, hz, hgt⟩ := hraw
  have hSpos : 0 < ∑ k ∈ s, z k :=
    lt_of_le_of_lt (mul_nonneg (le_trans zero_le_one (le_max_right M 1)) (norm_nonneg _)) hgt
  refine ⟨s, fun k ↦ (∑ j ∈ s, z j)⁻¹ * z k,
    fun k hk ↦ mul_nonneg (inv_nonneg.2 hSpos.le) (hz k hk), ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hSpos.ne']
  · have hsum_smul : ∑ k ∈ s, ((∑ j ∈ s, z j)⁻¹ * z k) • basisVec ℝ 1 (p k) =
        (∑ j ∈ s, z j)⁻¹ • ∑ k ∈ s, z k • basisVec ℝ 1 (p k) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
    rw [hsum_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hSpos.le)]
    have hlt1 : C * ((∑ j ∈ s, z j)⁻¹ * ‖∑ k ∈ s, z k • basisVec ℝ 1 (p k)‖) < 1 := by
      calc C * ((∑ j ∈ s, z j)⁻¹ * ‖∑ k ∈ s, z k • basisVec ℝ 1 (p k)‖)
          = (∑ j ∈ s, z j)⁻¹ * (C * ‖∑ k ∈ s, z k • basisVec ℝ 1 (p k)‖) := by ring
        _ < (∑ j ∈ s, z j)⁻¹ * (∑ j ∈ s, z j) := mul_lt_mul_of_pos_left hgt (inv_pos.2 hSpos)
        _ = 1 := inv_mul_cancel₀ hSpos.ne'
    exact (mul_le_mul_of_nonneg_right (le_max_left M 1)
      (mul_nonneg (inv_nonneg.2 hSpos.le) (norm_nonneg _))).trans_lt hlt1

end SubsequenceL1Failure

section GridAndMoments

private def totGridScalar (L : ℕ) (q : Fin L) : ℝ := -1 + (2 * (q.1 : ℝ) + 1) / (L : ℝ)

private def totGridBucket {L : ℕ} (hL : 1 ≤ L) (x : ℝ) : Fin L :=
  ⟨min (L - 1) ⌊(x + 1) * (L : ℝ) / 2⌋₊, by omega⟩

private lemma abs_sub_totGridScalar_le {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : |x| ≤ 1) :
    |x - totGridScalar L (totGridBucket hL x)| ≤ 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.1 hx
  set u : ℝ := (x + 1) * (L : ℝ) / 2
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hLpos.le) (by norm_num)
  have hu_le : u ≤ (L : ℝ) := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
  set k : ℕ := ⌊u⌋₊
  by_cases hk : k ≤ L - 1
  · have hmin : (totGridBucket hL x).1 = k := Nat.min_eq_right hk
    have hfl_le : (k : ℝ) ≤ u := Nat.floor_le hu_nn
    have hlt_fl : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    rw [totGridScalar, hmin, abs_le]
    have hux : x = -1 + 2 * u / (L : ℝ) := by dsimp only [u]; field_simp [hLpos.ne']; ring
    have hdiff : x - (-1 + (2 * (k : ℝ) + 1) / (L : ℝ)) =
        (2 * u - (2 * (k : ℝ) + 1)) / (L : ℝ) := by rw [hux]; ring
    rw [hdiff]
    exact ⟨by rw [← neg_div, div_le_div_iff_of_pos_right hLpos]; linarith,
      by rw [div_le_div_iff_of_pos_right hLpos]; linarith⟩
  · have hkL : L ≤ k := by omega
    have hmin : (totGridBucket hL x).1 = L - 1 := Nat.min_eq_left (by omega : L - 1 ≤ k)
    have hu_eq : u = (L : ℝ) :=
      le_antisymm hu_le ((Nat.cast_le.2 hkL).trans (Nat.floor_le hu_nn))
    have hx1 : x = 1 := by
      have h2 : (x + 1) * (L : ℝ) / 2 = L := hu_eq
      have : (x + 1) * (L : ℝ) = 2 * (L : ℝ) := by linarith
      nlinarith
    have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
    rw [totGridScalar, hmin, hx1, hLm1]
    have hval : 1 - (-1 + (2 * ((L : ℝ) - 1) + 1) / (L : ℝ)) = 1 / (L : ℝ) := by
      field_simp [hLpos.ne']; ring
    rw [hval, abs_of_pos (div_pos zero_lt_one hLpos)]

private def totGridVal (𝕜 : Type*) [RCLike 𝕜] (L : ℕ) (q : Fin L × Fin L) : 𝕜 :=
  (totGridScalar L q.1 : 𝕜) + (totGridScalar L q.2 : 𝕜) * RCLike.I

private def totRCBucket {𝕜 : Type*} [RCLike 𝕜] {L : ℕ} (hL : 1 ≤ L) (z : 𝕜) :
    Fin L × Fin L :=
  (totGridBucket hL (RCLike.re z), totGridBucket hL (RCLike.im z))

private lemma norm_sub_totGridVal_le {𝕜 : Type*} [RCLike 𝕜] {L : ℕ} (hL : 1 ≤ L)
    {z : 𝕜} (hz : ‖z‖ ≤ 1) :
    ‖z - totGridVal 𝕜 L (totRCBucket hL z)‖ ≤ 2 / (L : ℝ) := by
  have hre : |RCLike.re z| ≤ 1 := (RCLike.abs_re_le_norm z).trans hz
  have him : |RCLike.im z| ≤ 1 := (RCLike.abs_im_le_norm z).trans hz
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases h0 : (RCLike.I : 𝕜) = 0 <;> [simp [h0]; rw [RCLike.norm_I_of_ne_zero h0]]
  set dr : ℝ := RCLike.re z - totGridScalar L (totGridBucket hL (RCLike.re z))
  set di : ℝ := RCLike.im z - totGridScalar L (totGridBucket hL (RCLike.im z))
  have hsplit : z - totGridVal 𝕜 L (totRCBucket hL z) = (dr : 𝕜) + (di : 𝕜) * RCLike.I := by
    have hz_eq : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
    dsimp only [totGridVal, totRCBucket, dr, di]; push_cast; linear_combination hz_eq
  rw [hsplit]
  calc ‖(dr : 𝕜) + (di : 𝕜) * RCLike.I‖ ≤ ‖(dr : 𝕜)‖ + ‖(di : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ = |dr| + |di| * ‖(RCLike.I : 𝕜)‖ := by rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
    _ ≤ 1 / (L : ℝ) + (1 / (L : ℝ)) * 1 := add_le_add (abs_sub_totGridScalar_le hL hre)
        (mul_le_mul (abs_sub_totGridScalar_le hL him) hI (norm_nonneg _)
          (div_nonneg zero_le_one (Nat.cast_nonneg L)))
    _ = 2 / (L : ℝ) := by ring

private lemma norm_le_abs_re_add_abs_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| ∧ |RCLike.re z| + |RCLike.im z| ≤ 2 * ‖z‖ := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases h0 : (RCLike.I : 𝕜) = 0 <;> [simp [h0]; rw [RCLike.norm_I_of_ne_zero h0]]
  refine ⟨?_, by linarith [RCLike.abs_re_le_norm z, RCLike.abs_im_le_norm z]⟩
  calc ‖z‖ = ‖(RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I‖ :=
        congrArg norm (RCLike.re_add_im z).symm
    _ ≤ ‖(RCLike.re z : 𝕜)‖ + ‖(RCLike.im z : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ = |RCLike.re z| + |RCLike.im z| * ‖(RCLike.I : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
    _ ≤ |RCLike.re z| + |RCLike.im z| * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hI (abs_nonneg _))
    _ = |RCLike.re z| + |RCLike.im z| := by ring

private lemma radAvg_abs_khintchine_bounds {M : ℕ} (u : Fin M → ℝ) :
    Tsirelson.radAvg (Finset.univ : Finset (Fin M))
        (fun ε ↦ |∑ i : (Finset.univ : Finset (Fin M)), Tsirelson.boolSgn (ε i) * u i.1|) ≤
      Real.sqrt (∑ m : Fin M, (u m) ^ 2) ∧
    Real.sqrt (∑ m : Fin M, (u m) ^ 2) ≤
      2 * Tsirelson.radAvg (Finset.univ : Finset (Fin M))
        (fun ε ↦ |∑ i : (Finset.univ : Finset (Fin M)), Tsirelson.boolSgn (ε i) * u i.1|) := by
  let A : Finset (Fin M) := Finset.univ
  let Z (ε : A → Bool) : ℝ := ∑ i : A, Tsirelson.boolSgn (ε i) * u i.1
  set S : ℝ := ∑ m : Fin M, (u m) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_coe : (∑ i : A, |u i.1| ^ 2) = S := by simp [A, S, sq_abs]
  have hcard : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  by_cases hS0 : S = 0
  · have hu0 : ∀ m : Fin M, u m = 0 := fun m ↦ sq_eq_zero_iff.1 <| le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)).trans_eq hS0)
      (sq_nonneg _)
    simp [Tsirelson.radAvg_def, hu0, hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    set σ : ℝ := Real.sqrt S
    have hσ_pos : 0 < σ := Real.sqrt_pos.2 hS_pos
    have hσ_sq : σ ^ 2 = S := Real.sq_sqrt hS_nn
    have hrad2 : Tsirelson.radAvg A (fun ε ↦ |Z ε| ^ 2) = S := by
      simpa only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq, hS_coe] using
        Tsirelson.radAvg_norm_sq_eq A (fun i ↦ u i.1)
    have hrad4 : Tsirelson.radAvg A (fun ε ↦ |Z ε| ^ 4) ≤ 3 * S ^ 2 := by
      simpa only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq, hS_coe] using
        Tsirelson.radAvg_norm_four_le A (fun i ↦ u i.1)
    have hsum2 : ∑ ε : A → Bool, |Z ε| ^ 2 = (Fintype.card (A → Bool) : ℝ) * S := by
      rw [Tsirelson.radAvg_def, div_eq_iff hcard.ne'] at hrad2; linarith
    have hsum4 : ∑ ε : A → Bool, |Z ε| ^ 4 ≤ (Fintype.card (A → Bool) : ℝ) * (3 * S ^ 2) := by
      rw [Tsirelson.radAvg_def, div_le_iff₀ hcard] at hrad4; linarith
    constructor
    · rw [Tsirelson.radAvg_def, div_le_iff₀ hcard]
      have hpt (ε : A → Bool) : |Z ε| ≤ σ / 2 + |Z ε| ^ 2 / (2 * σ) := by
        have : 2 * σ * |Z ε| ≤ σ ^ 2 + |Z ε| ^ 2 := by nlinarith [sq_nonneg (|Z ε| - σ)]
        rw [show σ / 2 + |Z ε| ^ 2 / (2 * σ) = (σ ^ 2 + |Z ε| ^ 2) / (2 * σ) by
          field_simp [hσ_pos.ne'], le_div_iff₀ (by positivity)]
        linarith
      calc ∑ ε : A → Bool, |Z ε|
          ≤ ∑ ε : A → Bool, (σ / 2 + |Z ε| ^ 2 / (2 * σ)) := Finset.sum_le_sum fun ε _ ↦ hpt ε
        _ = (Fintype.card (A → Bool) : ℝ) * (σ / 2) +
              (∑ ε : A → Bool, |Z ε| ^ 2) / (2 * σ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Finset.sum_div]
        _ = σ * (Fintype.card (A → Bool) : ℝ) := by
            rw [hsum2, ← hσ_sq]; field_simp [hσ_pos.ne']; ring
    · rw [Tsirelson.radAvg_def, mul_div_assoc', le_div_iff₀ hcard]
      have hpt (ε : A → Bool) :
          (3 / (4 * σ)) * |Z ε| ^ 2 - (1 / (16 * σ ^ 3)) * |Z ε| ^ 4 ≤ |Z ε| := by
        set y : ℝ := |Z ε| / σ
        have hy_nn : 0 ≤ y := div_nonneg (abs_nonneg _) hσ_pos.le
        have hpoly : 0 ≤ y * (y - 2) ^ 2 * (y + 4) := by positivity
        have hy_ineq : (3 / 4 : ℝ) * y ^ 2 - (1 / 16 : ℝ) * y ^ 4 ≤ y := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hy_ineq hσ_pos.le
        have h1 : σ * y = |Z ε| := mul_div_cancel₀ _ hσ_pos.ne'
        have h2 : σ * ((3 / 4 : ℝ) * y ^ 2 - (1 / 16 : ℝ) * y ^ 4) =
            (3 / (4 * σ)) * |Z ε| ^ 2 - (1 / (16 * σ ^ 3)) * |Z ε| ^ 4 := by
          dsimp only [y]; field_simp [hσ_pos.ne']
        linarith
      have hsum_lo :
          (9 / 16 : ℝ) * σ * (Fintype.card (A → Bool) : ℝ) ≤ ∑ ε : A → Bool, |Z ε| := by
        have h1 : (3 / (4 * σ)) * (∑ ε : A → Bool, |Z ε| ^ 2) -
            (1 / (16 * σ ^ 3)) * (∑ ε : A → Bool, |Z ε| ^ 4) ≤ ∑ ε : A → Bool, |Z ε| := by
          calc _ = ∑ ε : A → Bool,
                  ((3 / (4 * σ)) * |Z ε| ^ 2 - (1 / (16 * σ ^ 3)) * |Z ε| ^ 4) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ ∑ ε : A → Bool, |Z ε| := Finset.sum_le_sum fun ε _ ↦ hpt ε
        have hsub4 := mul_le_mul_of_nonneg_left hsum4
          (show (0 : ℝ) ≤ 1 / (16 * σ ^ 3) by positivity)
        have halg : (3 / (4 * σ)) * ((Fintype.card (A → Bool) : ℝ) * S) -
            (1 / (16 * σ ^ 3)) * ((Fintype.card (A → Bool) : ℝ) * (3 * S ^ 2)) =
            (9 / 16 : ℝ) * σ * (Fintype.card (A → Bool) : ℝ) := by
          rw [← hσ_sq]; field_simp [hσ_pos.ne']; ring
        rw [hsum2] at h1; linarith
      dsimp only [Z, A] at hsum_lo
      nlinarith [mul_pos hσ_pos hcard]

private lemma exists_unit_block_mem_ker_low {𝕜 : Type*} [RCLike 𝕜]
    {U : Submodule 𝕜 (TsirelsonSpace 𝕜)} (T : U →L[𝕜] TsirelsonSpace 𝕜)
    {a_j : ℕ} {idx : Fin (a_j + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_mem : ∀ r : Fin (a_j + 1), basisVec 𝕜 1 (idx r) ∈ U) :
    ∃ y : U, ‖y‖ = 1 ∧ (∀ n < a_j, (T y) n = 0) ∧
      ∀ n, n ∉ Finset.Icc (idx 0) (idx (Fin.last a_j)) → (y : TsirelsonSpace 𝕜) n = 0 := by
  let emb : (Fin (a_j + 1) → 𝕜) →ₗ[𝕜] U :=
    { toFun := fun c ↦ ∑ r : Fin (a_j + 1), c r • ⟨basisVec 𝕜 1 (idx r), hidx_mem r⟩
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hemb_inj : Injective emb := fun c₁ c₂ hEq ↦ by
    ext r₀
    have hval := congrFun (congrArg (fun u : U ↦ ⇑(u : TsirelsonSpace 𝕜)) hEq) (idx r₀)
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul,
      finset_sum_apply, smul_apply, basisVec_apply] at hval
    rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by simp [hidx_mono.injective.ne hne.symm])
          (fun h ↦ absurd (Finset.mem_univ r₀) h),
        Finset.sum_eq_single r₀ (fun r _ hne ↦ by simp [hidx_mono.injective.ne hne.symm])
          (fun h ↦ absurd (Finset.mem_univ r₀) h)] at hval
    simpa using hval
  let lowMap : U →ₗ[𝕜] (Fin a_j → 𝕜) :=
    { toFun := fun u i ↦ (T u) i.1
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  have hker_ne : LinearMap.ker (lowMap.comp emb) ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let u₀ : U := emb c
  have hnu₀ : 0 < ‖u₀‖ := norm_pos_iff.2 fun h0 ↦ hc_ne (hemb_inj (by simpa [u₀] using h0))
  let y : U := (((‖u₀‖ : ℝ) : 𝕜)⁻¹) • u₀
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnu₀, inv_mul_cancel₀ hnu₀.ne']
  · intro n hn
    have h0 : (T u₀) n = 0 := congrFun (LinearMap.mem_ker.1 hc_mem) ⟨n, hn⟩
    dsimp only [y]; rw [map_smul, smul_apply, h0, mul_zero]
  · intro n hn
    have hu₀_n : (u₀ : TsirelsonSpace 𝕜) n = 0 := by
      dsimp only [u₀, emb]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul,
        finset_sum_apply, smul_apply, basisVec_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hne : idx r ≠ n := fun h ↦ hn (h ▸ Finset.mem_Icc.2
          ⟨hidx_mono.monotone (Fin.zero_le r), hidx_mono.monotone (Fin.le_last r)⟩)
        rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    dsimp only [y]; rw [Submodule.coe_smul, smul_apply, hu₀_n, mul_zero]

private lemma norm_sum_block_fin_bounds {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {p' q' : ℕ → ℕ} (hpq : ∀ r : ℕ, p' r ≤ q' r ∧ q' r < p' (r + 1))
    {y : Fin M → TsirelsonSpace 𝕜} (hy_norm : ∀ m, ‖y m‖ = 1)
    (hy_supp : ∀ m n, n ∉ Finset.Icc (p' m.1) (q' m.1) → y m n = 0) (a : Fin M → ℝ) :
    7⁻¹ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ ≤ ‖∑ m : Fin M, (a m : 𝕜) • y m‖ ∧
      ‖∑ m : Fin M, (a m : 𝕜) • y m‖ ≤ 109 * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ := by
  have hp'_mono : StrictMono p' :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  let yExt : ℕ → TsirelsonSpace 𝕜 := fun r ↦
    if hr : r < M then y ⟨r, hr⟩ else basisVec 𝕜 1 (p' r)
  have hyExt_norm : ∀ r, ‖yExt r‖ = 1 := fun r ↦ by
    dsimp only [yExt]; split_ifs with hr; · exact hy_norm ⟨r, hr⟩
    exact norm_basisVec 𝕜 1 (p' r)
  have hyExt_supp : ∀ r n, n ∉ Finset.Icc (p' r) (q' r) → yExt r n = 0 := fun r n hn ↦ by
    dsimp only [yExt]; split_ifs with hr; · exact hy_supp ⟨r, hr⟩ n hn
    have hne : n ≠ p' r := fun h ↦ hn (by rw [h]; exact Finset.left_mem_Icc.2 (hpq r).1)
    simp [basisVec_apply, hne]
  let aExt : ℕ → 𝕜 := fun r ↦ if hr : r < M then (a ⟨r, hr⟩ : 𝕜) else 0
  have hb := norm_sum_block_minSupp_bounds hpq hyExt_norm hyExt_supp (Finset.range M) aExt
  simp only [div_one, Real.rpow_one] at hb
  rw [show (1 + 6 : ℝ) = 7 by norm_num, show (1 + 108 : ℝ) = 109 by norm_num] at hb
  have hL : ∑ r ∈ Finset.range M, aExt r • basisVec 𝕜 1 (p' r) =
      ∑ m : Fin M, (a m : 𝕜) • basisVec 𝕜 1 (p' m.1) := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun m _ ↦ by simp [aExt, m.2]
  have hR : ∑ r ∈ Finset.range M, aExt r • yExt r = ∑ m : Fin M, (a m : 𝕜) • y m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [aExt, yExt, m.2]
  have hreal := norm_sum_basisVec_congr_norm (Finset.univ : Finset (Fin M))
    (fun m₁ _ m₂ _ h ↦ Fin.ext (hp'_mono.injective h))
    (a := fun m : Fin M ↦ (a m : 𝕜)) (b := a) (fun m _ ↦ RCLike.norm_ofReal (a m))
  rwa [hL, hR, hreal] at hb

end GridAndMoments

section SquareFunctionTransfer

private lemma tENorm_eq_convexENorm_one (x : ℕ → ℝ) :
    Tsirelson.tENorm x = Tsirelson.convexENorm 1 x := rfl

private lemma exists_l1_l2_representation_of_embed {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → ℕ} (hp : StrictMono p) {j a_j M : ℕ} (hj : 1 ≤ j) (ha_pos : 1 ≤ a_j) (hM : 1 ≤ M)
    (hemb : NormedSpace.EmbedsWithConstant 𝕜
      ((unconditionalBasis 𝕜 1).basisSpan (Set.range p))
      ((unconditionalBasis 𝕜 1).basisSpan
        (Finset.Icc a_j (max a_j (((4 * j * M ^ 2 + 1) ^ 2) ^ M)) : Set ℕ)ᶜ) j) :
    let p' : ℕ → ℕ := fun m ↦ p ((m + 1) * (a_j + 1))
    let L : ℕ := 4 * j * M ^ 2 + 1
    let γ : Type := (Fin M → Fin L × Fin L) × Bool
    ∃ v : Fin M → γ → ℝ, (∀ m r, 0 ≤ v m r) ∧
      ∀ a : Fin M → ℝ,
        (8000 * (j : ℝ))⁻¹ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ ≤
          ∑ r : γ, Real.sqrt (∑ m : Fin M, (a m * v m r) ^ 2) ∧
        ∑ r : γ, Real.sqrt (∑ m : Fin M, (a m * v m r) ^ 2) ≤
          (8000 * (j : ℝ)) * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ := by
  classical
  intro p' L γ
  have hL : 1 ≤ L := by dsimp only [L]; omega
  set d : ℕ := (L ^ 2) ^ M
  have hd : 1 ≤ d := Nat.one_le_pow M (L ^ 2) (by positivity)
  set b_j : ℕ := max a_j d
  let U := (unconditionalBasis 𝕜 1).basisSpan (Set.range p)
  let V := (unconditionalBasis 𝕜 1).basisSpan (Finset.Icc a_j b_j : Set ℕ)ᶜ
  rw [NormedSpace.embedsWithConstant_def] at hemb
  obtain ⟨T, a₀, c₀, ha₀, hc₀, hac₀, hupper, hlower⟩ := hemb
  let T₁ : U →L[𝕜] TsirelsonSpace 𝕜 := (((a₀ : ℝ) : 𝕜)⁻¹) • (V.subtypeL.comp T)
  have hT₁_up (u : U) : ‖T₁ u‖ ≤ ‖u‖ := by
    dsimp only [T₁]; rw [_root_.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ha₀]
    exact (inv_mul_le_iff₀ ha₀).2 (hupper u)
  have hT₁_lo (u : U) : ‖u‖ ≤ (j : ℝ) * ‖T₁ u‖ := by
    dsimp only [T₁]; rw [_root_.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ha₀]
    calc ‖u‖ ≤ c₀ * ‖T u‖ := hlower u
      _ = (a₀ * c₀) * (a₀⁻¹ * ‖T u‖) := by field_simp [ha₀.ne']
      _ ≤ (j : ℝ) * (a₀⁻¹ * ‖(V.subtypeL.comp T) u‖) :=
          mul_le_mul_of_nonneg_right hac₀ (by positivity)
  have hT₁_mid (u : U) {n : ℕ} (hn : n ∈ Finset.Icc a_j b_j) : (T₁ u) n = 0 := by
    have h0 : (T u : TsirelsonSpace 𝕜) n = 0 := by
      simpa [coordCLM_apply] using
        (unconditionalBasis 𝕜 1).coord_eq_zero_of_mem_basisSpan
          (Set.notMem_compl_iff.2 hn) (T u).2
    dsimp only [T₁]
    rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      smul_apply, h0, mul_zero]
  let q' : ℕ → ℕ := fun m ↦ p ((m + 2) * (a_j + 1) - 1)
  have hpq' (r : ℕ) : p' r ≤ q' r ∧ q' r < p' (r + 1) := by
    have hmul : (r + 2) * (a_j + 1) = (r + 1) * (a_j + 1) + (a_j + 1) := by ring
    have hmul2 : (r + 1 + 1) * (a_j + 1) = (r + 2) * (a_j + 1) := rfl
    dsimp only [p', q']; rw [hmul2]; exact ⟨hp.monotone (by omega), hp (by omega)⟩
  have hp'_mono : StrictMono p' :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq' r).1 (hpq' r).2
  have hex_y (m : Fin M) : ∃ y : U, ‖y‖ = 1 ∧ (∀ n < a_j, (T₁ y) n = 0) ∧
      ∀ n, n ∉ Finset.Icc (p' m.1) (q' m.1) → (y : TsirelsonSpace 𝕜) n = 0 := by
    let idx : Fin (a_j + 1) → ℕ := fun r ↦ p ((m.1 + 1) * (a_j + 1) + r.1)
    have hidx_mono : StrictMono idx := fun _ _ hlt ↦ hp (Nat.add_lt_add_left hlt _)
    have hidx_mem (r : Fin (a_j + 1)) : basisVec 𝕜 1 (idx r) ∈ U :=
      (unconditionalBasis_apply 𝕜 1 (idx r)) ▸
        (unconditionalBasis 𝕜 1).basis_mem_basisSpan ⟨_, rfl⟩
    have h0 : idx 0 = p' m.1 := by simp [idx, p']
    have hlast : idx (Fin.last a_j) = q' m.1 := by
      dsimp only [idx, q', Fin.last]; congr 1
      have : (m.1 + 2) * (a_j + 1) = (m.1 + 1) * (a_j + 1) + (a_j + 1) := by ring
      omega
    simpa only [h0, hlast] using exists_unit_block_mem_ker_low T₁ hidx_mono hidx_mem
  choose y hy_norm hy_low hy_supp using hex_y
  have hy_tail (m : Fin M) {n : ℕ} (hn : n < d) : (T₁ (y m)) n = 0 := by
    by_cases hna : n < a_j
    · exact hy_low m n hna
    · exact hT₁_mid (y m) (Finset.mem_Icc.2 ⟨not_lt.1 hna, hn.le.trans (le_max_right a_j d)⟩)
  let β := Fin M → Fin L × Fin L
  have hcard_β : Fintype.card β = d := by
    simp only [β, d, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_two]
  let g : ℕ → ℝ := fun n ↦ ∑ m : Fin M, ‖(T₁ (y m)) n‖
  have hg_nn (n : ℕ) : 0 ≤ g n := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg_tail {n : ℕ} (hn : n < d) : g n = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [hy_tail m hn]
  have hg_enorm : Tsirelson.tENorm g ≤ ENNReal.ofReal (M : ℝ) := by
    calc Tsirelson.tENorm g
        ≤ ∑ m : Fin M, Tsirelson.tENorm (fun n ↦ ‖(T₁ (y m)) n‖) :=
          Tsirelson.tENorm_finset_sum_le _ _
      _ ≤ ∑ _m : Fin M, (1 : ℝ≥0∞) := Finset.sum_le_sum fun m _ ↦ by
          have h1 := Tsirelson.convexENorm_rpow_eq_one (p := 1) ⇑(T₁ (y m))
          simp only [ENNReal.rpow_one, Real.rpow_one] at h1
          rw [tENorm_eq_convexENorm_one, ← h1, ← enorm_eq_convexENorm, ← ofReal_norm]
          simpa using ENNReal.ofReal_le_ofReal ((hT₁_up (y m)).trans_eq (hy_norm m))
      _ = ENNReal.ofReal (M : ℝ) := by simp
  let bucketOf (n : ℕ) : β := fun m ↦
    if g n = 0 then (⟨0, hL⟩, ⟨0, hL⟩)
    else totRCBucket hL ((T₁ (y m)) n / (g n : 𝕜))
  let uSeq (q : β) (n : ℕ) : ℝ := if bucketOf n = q then g n else 0
  have hu_enorm (q : β) : Tsirelson.convexENorm 1 (fun n ↦ (uSeq q n : 𝕜)) < ⊤ := by
    have hle : Tsirelson.convexENorm 1 (fun n ↦ (uSeq q n : 𝕜)) ≤ Tsirelson.tENorm g := by
      have h1 := Tsirelson.convexENorm_rpow_eq_one (p := 1) (fun n : ℕ ↦ (uSeq q n : 𝕜))
      simp only [ENNReal.rpow_one, Real.rpow_one, RCLike.norm_ofReal] at h1
      rw [h1]
      refine Tsirelson.tENorm_mono fun n ↦ ?_
      rw [abs_abs, abs_of_nonneg (hg_nn n)]
      dsimp only [uSeq]; split_ifs <;> [exact (abs_of_nonneg (hg_nn n)).le; simp [hg_nn n]]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hg_enorm ENNReal.ofReal_lt_top)
  let uVec (q : β) : TsirelsonSpace 𝕜 := ⟨fun n ↦ (uSeq q n : 𝕜), hu_enorm q⟩
  have hu_at (q : β) (n : ℕ) : uVec q n = (uSeq q n : 𝕜) := rfl
  let yApprox (m : Fin M) : TsirelsonSpace 𝕜 := ∑ q : β, totGridVal 𝕜 L (q m) • uVec q
  have hyApprox_err (m : Fin M) : ‖T₁ (y m) - yApprox m‖ ≤ (2 / (L : ℝ)) * (M : ℝ) := by
    have hpt (n : ℕ) : ‖(T₁ (y m) - yApprox m) n‖ ≤ (2 / (L : ℝ)) * g n := by
      rw [sub_apply]; dsimp only [yApprox]
      rw [finset_sum_apply, Finset.sum_eq_single (bucketOf n)
        (fun q _ hne ↦ by simp [smul_apply, hu_at, uSeq, hne.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h), smul_apply, hu_at]
      simp only [uSeq, ↓reduceIte]
      have hcoord_le_g : ‖(T₁ (y m)) n‖ ≤ g n :=
        Finset.single_le_sum (f := fun m' : Fin M ↦ ‖(T₁ (y m')) n‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
      by_cases hg0 : g n = 0
      · have h0 : (T₁ (y m)) n = 0 := norm_le_zero_iff.1 (hcoord_le_g.trans_eq hg0)
        simp [h0, hg0]
      · have hg_pos : 0 < g n := lt_of_le_of_ne (hg_nn n) (Ne.symm hg0)
        have hgn0 : (g n : 𝕜) ≠ 0 := mod_cast hg_pos.ne'
        have hb_eq : bucketOf n m = totRCBucket hL ((T₁ (y m)) n / (g n : 𝕜)) := by
          simp [bucketOf, hg0]
        rw [hb_eq]
        have hfactor : (T₁ (y m)) n - totGridVal 𝕜 L
            (totRCBucket hL ((T₁ (y m)) n / (g n : 𝕜))) * (g n : 𝕜) =
            ((T₁ (y m)) n / (g n : 𝕜) -
              totGridVal 𝕜 L (totRCBucket hL ((T₁ (y m)) n / (g n : 𝕜)))) * (g n : 𝕜) := by
          field_simp [hgn0]
        have hrat_le : ‖(T₁ (y m)) n / (g n : 𝕜)‖ ≤ 1 := by
          rw [norm_div, RCLike.norm_ofReal, abs_of_pos hg_pos, div_le_one hg_pos]
          exact hcoord_le_g
        rw [hfactor, norm_mul, RCLike.norm_ofReal, abs_of_pos hg_pos]
        exact mul_le_mul_of_nonneg_right (norm_sub_totGridVal_le hL hrat_le) hg_pos.le
    have henorm : ‖T₁ (y m) - yApprox m‖ₑ ≤ ENNReal.ofReal ((2 / (L : ℝ)) * (M : ℝ)) := by
      rw [enorm_eq_convexENorm]
      have h1 := Tsirelson.convexENorm_rpow_eq_one (p := 1) ⇑(T₁ (y m) - yApprox m)
      simp only [ENNReal.rpow_one, Real.rpow_one] at h1
      rw [h1]
      have hmono : Tsirelson.tENorm (fun n ↦ ‖(T₁ (y m) - yApprox m) n‖) ≤
          Tsirelson.tENorm ((2 / (L : ℝ)) • g) :=
        Tsirelson.tENorm_mono fun n ↦ by
          rw [abs_of_nonneg (norm_nonneg _), Pi.smul_apply, smul_eq_mul,
            abs_of_nonneg (mul_nonneg (by positivity) (hg_nn n))]; exact hpt n
      rw [tENorm_eq_convexENorm_one, tENorm_eq_convexENorm_one, Tsirelson.convexENorm_smul,
        Real.eNorm_eq_ofReal (by positivity)] at hmono
      exact (hmono.trans (mul_le_mul_right hg_enorm _)).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let w (m : Fin M) (r : γ) : ℝ :=
    if r.2 then RCLike.re (totGridVal 𝕜 L (r.1 m)) * ‖uVec r.1‖
    else RCLike.im (totGridVal 𝕜 L (r.1 m)) * ‖uVec r.1‖
  have hw_equiv (a : Fin M → ℝ) :
      (14 * (j : ℝ))⁻¹ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ ≤
          ∑ r : γ, |∑ m : Fin M, a m * w m r| ∧
        ∑ r : γ, |∑ m : Fin M, a m * w m r| ≤
          3924 * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ := by
    let yLin : U := ∑ m : Fin M, (a m : 𝕜) • y m
    let yVal : Fin M → TsirelsonSpace 𝕜 := fun m ↦ (y m : TsirelsonSpace 𝕜)
    have hyLin_eq : (yLin : TsirelsonSpace 𝕜) = ∑ m : Fin M, (a m : 𝕜) • yVal m := by
      ext n; simp [yLin, yVal, finset_sum_apply, smul_apply]
    have hblk := norm_sum_block_fin_bounds hpq' (y := yVal) (fun m ↦ hy_norm m) hy_supp a
    rw [← hyLin_eq, show ‖(yLin : TsirelsonSpace 𝕜)‖ = ‖yLin‖ from rfl] at hblk
    have hdisj_I : Pairwise fun m₁ m₂ : Fin M ↦
        Disjoint (Finset.Icc (p' m₁.1) (q' m₁.1)) (Finset.Icc (p' m₂.1) (q' m₂.1)) := by
      intro m₁ m₂ hne
      rw [Finset.disjoint_left]; intro n hn₁ hn₂; rw [Finset.mem_Icc] at hn₁ hn₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := (hpq' m₁.1).2.trans_le (hp'_mono.monotone (by omega : m₁.1 + 1 ≤ m₂.1)); omega
      · have := (hpq' m₂.1).2.trans_le (hp'_mono.monotone (by omega : m₂.1 + 1 ≤ m₁.1)); omega
    have ha_le (m₀ : Fin M) : |a m₀| ≤ ‖yLin‖ := by
      let P_m := (unconditionalBasis 𝕜 1).proj (Finset.Icc (p' m₀.1) (q' m₀.1))
      have hproj_eq : P_m (yLin : TsirelsonSpace 𝕜) = (a m₀ : 𝕜) • yVal m₀ := by
        ext n; dsimp only [P_m]
        rw [unconditionalBasis_proj_apply, Tsirelson.restrict_apply, hyLin_eq, finset_sum_apply]
        by_cases hn : n ∈ Finset.Icc (p' m₀.1) (q' m₀.1)
        · simp only [hn, ↓reduceIte]
          rw [Finset.sum_eq_single m₀
            (fun m _ hne ↦ by
              simp [yVal, smul_apply, hy_supp m n (Finset.disjoint_right.1 (hdisj_I hne) hn)])
            (fun h ↦ absurd (Finset.mem_univ m₀) h)]
        · simp only [hn, ↓reduceIte, yVal, smul_apply, hy_supp m₀ n hn, mul_zero]
      have hle := ((P_m.le_opNorm (yLin : TsirelsonSpace 𝕜)).trans
        (mul_le_mul_of_nonneg_right (norm_unconditionalBasis_proj_le 𝕜 1 _)
          (norm_nonneg _))).trans_eq (one_mul _)
      rw [hproj_eq, norm_smul, RCLike.norm_ofReal,
        show ‖yVal m₀‖ = ‖y m₀‖ from rfl, hy_norm m₀, mul_one] at hle
      exact hle
    let Za : TsirelsonSpace 𝕜 := ∑ m : Fin M, (a m : 𝕜) • yApprox m
    have hZa_eq : Za = ∑ q : β, (∑ m : Fin M, (a m : 𝕜) * totGridVal 𝕜 L (q m)) • uVec q := by
      dsimp only [Za, yApprox]; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ (mul_smul _ _ _).symm
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have herr_Za : ‖T₁ yLin - Za‖ ≤ (1 / (2 * (j : ℝ))) * ‖yLin‖ := by
      have hsub : T₁ yLin - Za = ∑ m : Fin M, (a m : 𝕜) • (T₁ (y m) - yApprox m) := by
        simp only [yLin, Za, map_sum, map_smul, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub]
      have hstep : 2 * (M : ℝ) ^ 2 / (L : ℝ) ≤ 1 / (2 * (j : ℝ)) := by
        rw [div_le_div_iff₀ hLpos (by positivity)]
        have : 4 * (j : ℝ) * (M : ℝ) ^ 2 ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
        nlinarith
      calc ‖∑ m : Fin M, (a m : 𝕜) • (T₁ (y m) - yApprox m)‖
          ≤ ∑ m : Fin M, ‖(a m : 𝕜) • (T₁ (y m) - yApprox m)‖ := norm_sum_le _ _
        _ ≤ ∑ _m : Fin M, (‖yLin‖ * ((2 / (L : ℝ)) * (M : ℝ))) :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [norm_smul, RCLike.norm_ofReal]
              exact mul_le_mul (ha_le m) (hyApprox_err m) (norm_nonneg _) (norm_nonneg _)
        _ = (2 * (M : ℝ) ^ 2 / (L : ℝ)) * ‖yLin‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (1 / (2 * (j : ℝ))) * ‖yLin‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
    have hZa_lo : (2 * (j : ℝ))⁻¹ * ‖yLin‖ ≤ ‖Za‖ := by
      have h1 : (j : ℝ)⁻¹ * ‖yLin‖ ≤ ‖T₁ yLin‖ := (inv_mul_le_iff₀ hj_pos).2 (hT₁_lo yLin)
      have h2 := norm_sub_norm_le (T₁ yLin) Za
      have h3 : (j : ℝ)⁻¹ - 1 / (2 * (j : ℝ)) = (2 * (j : ℝ))⁻¹ := by field_simp [hj_pos.ne']; ring
      nlinarith [norm_nonneg yLin]
    have hZa_hi : ‖Za‖ ≤ (3 / 2 : ℝ) * ‖yLin‖ := by
      have h1 : 1 / (2 * (j : ℝ)) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith
      have h2 : ‖T₁ yLin - Za‖ ≤ (1 / 2 : ℝ) * ‖yLin‖ :=
        herr_Za.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      linarith [norm_sub_norm_le Za (T₁ yLin), norm_sub_rev (T₁ yLin) Za, hT₁_up yLin]
    let c_q (q : β) : 𝕜 := ∑ m : Fin M, (a m : 𝕜) * totGridVal 𝕜 L (q m)
    have hZ_sum_lo : ‖Za‖ ≤ ∑ q : β, ‖c_q q‖ * ‖uVec q‖ := by
      rw [hZa_eq]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ (norm_smul _ _).le)
    have hZ_sum_hi : ∑ q : β, ‖c_q q‖ * ‖uVec q‖ ≤ 12 * ‖Za‖ := by
      let eqv : Fin d ≃ β := (Fintype.equivFinOfCardEq hcard_β).symm
      let yDisj (i : Fin d) (n : ℕ) : ℝ := ‖c_q (eqv i)‖ * uSeq (eqv i) n
      have h12 := Tsirelson.sum_tENorm_le_twelve_mul_tENorm_sum (y := yDisj) hd
        (fun i n ↦ mul_nonneg (norm_nonneg _)
          (by dsimp only [uSeq]; split_ifs <;> [exact hg_nn n; exact le_rfl]))
        (fun i n hn ↦ by dsimp only [yDisj, uSeq]; rw [hg_tail hn]; split_ifs <;> simp)
      have hsum_coord (n : ℕ) : (∑ i : Fin d, yDisj i n) = ‖Za n‖ := by
        rw [Equiv.sum_comp eqv (fun q : β ↦ ‖c_q q‖ * uSeq q n), hZa_eq, finset_sum_apply,
          Finset.sum_eq_single (bucketOf n) (fun q _ hne ↦ by simp [uSeq, hne.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (bucketOf n)
            (fun q _ hne ↦ by simp [smul_apply, hu_at, uSeq, hne.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          smul_apply, hu_at, norm_mul, RCLike.norm_ofReal]
        dsimp only [c_q, uSeq]; simp [abs_of_nonneg (hg_nn n)]
      have hterm_enorm (i : Fin d) :
          Tsirelson.tENorm (yDisj i) = ENNReal.ofReal (‖c_q (eqv i)‖ * ‖uVec (eqv i)‖) := by
        have h1 : yDisj i = ‖c_q (eqv i)‖ • uSeq (eqv i) := rfl
        have hu1 := Tsirelson.convexENorm_rpow_eq_one (p := 1) ⇑(uVec (eqv i))
        simp only [ENNReal.rpow_one, Real.rpow_one] at hu1
        have hu_abs : (fun n ↦ ‖(uVec (eqv i)) n‖) = uSeq (eqv i) := by
          ext n; change ‖(uSeq (eqv i) n : 𝕜)‖ = uSeq (eqv i) n; rw [RCLike.norm_ofReal]
          dsimp only [uSeq]; split_ifs <;> [exact abs_of_nonneg (hg_nn n); simp]
        rw [tENorm_eq_convexENorm_one, h1, Tsirelson.convexENorm_smul,
          Real.eNorm_eq_ofReal (norm_nonneg _), ← hu_abs, ← hu1, ← enorm_eq_convexENorm,
          ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
      have hZa_enorm : Tsirelson.tENorm (fun n ↦ ∑ i : Fin d, yDisj i n) = ‖Za‖ₑ := by
        have h1 := Tsirelson.convexENorm_rpow_eq_one (p := 1) ⇑Za
        simp only [ENNReal.rpow_one, Real.rpow_one] at h1
        rw [tENorm_eq_convexENorm_one, funext hsum_coord, ← h1, ← enorm_eq_convexENorm]
      rw [← Equiv.sum_comp eqv (fun q : β ↦ ‖c_q q‖ * ‖uVec q‖)]
      simp_rw [hterm_enorm] at h12
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hZa_enorm, ← ofReal_norm,
        show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)] at h12
      exact ((ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.trans_le
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top h12)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hw_split : ∑ r : γ, |∑ m : Fin M, a m * w m r| =
        ∑ q : β, (|RCLike.re (c_q q)| + |RCLike.im (c_q q)|) * ‖uVec q‖ := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fintype.sum_bool]
      have hre : ∑ m : Fin M, a m * w m (q, true) = RCLike.re (c_q q) * ‖uVec q‖ := by
        dsimp only [w, c_q]
        simp only [↓reduceIte, map_sum, RCLike.re_ofReal_mul, Finset.sum_mul, mul_assoc]
      have him : ∑ m : Fin M, a m * w m (q, false) = RCLike.im (c_q q) * ‖uVec q‖ := by
        dsimp only [w, c_q]
        simp only [Bool.false_eq_true, ↓reduceIte, map_sum, RCLike.im_ofReal_mul,
          Finset.sum_mul, mul_assoc]
      rw [hre, him, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), add_mul]
    rw [hw_split]
    have hreim_lo : ∑ q : β, ‖c_q q‖ * ‖uVec q‖ ≤
        ∑ q : β, (|RCLike.re (c_q q)| + |RCLike.im (c_q q)|) * ‖uVec q‖ :=
      Finset.sum_le_sum fun q _ ↦
        mul_le_mul_of_nonneg_right (norm_le_abs_re_add_abs_im (c_q q)).1 (norm_nonneg _)
    have hreim_hi : ∑ q : β, (|RCLike.re (c_q q)| + |RCLike.im (c_q q)|) * ‖uVec q‖ ≤
        2 * ∑ q : β, ‖c_q q‖ * ‖uVec q‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
      calc (|RCLike.re (c_q q)| + |RCLike.im (c_q q)|) * ‖uVec q‖
          ≤ (2 * ‖c_q q‖) * ‖uVec q‖ :=
            mul_le_mul_of_nonneg_right (norm_le_abs_re_add_abs_im (c_q q)).2 (norm_nonneg _)
        _ = 2 * (‖c_q q‖ * ‖uVec q‖) := by ring
    exact ⟨calc (14 * (j : ℝ))⁻¹ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖
          = (2 * (j : ℝ))⁻¹ * (7⁻¹ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖) := by ring
        _ ≤ (2 * (j : ℝ))⁻¹ * ‖yLin‖ := mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ ≤ _ := (hZa_lo.trans hZ_sum_lo).trans hreim_lo,
      by linarith [hblk.2, hZa_hi, hZ_sum_hi, hreim_hi]⟩
  refine ⟨fun m r ↦ |w m r|, fun _ _ ↦ abs_nonneg _, fun a ↦ ?_⟩
  let A_univ : Finset (Fin M) := Finset.univ
  have hcard : (0 : ℝ) < (Fintype.card (A_univ → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A_univ → Bool)
  let aEps (ε : A_univ → Bool) (m : Fin M) : ℝ :=
    Tsirelson.boolSgn (ε ⟨m, Finset.mem_univ m⟩) * a m
  have hnorm_inv (ε : A_univ → Bool) :
      ‖∑ m : Fin M, aEps ε m • basisVec ℝ 1 (p' m.1)‖ =
        ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ :=
    norm_sum_basisVec_congr_norm (Finset.univ : Finset (Fin M))
      (fun m₁ _ m₂ _ h ↦ Fin.ext (hp'_mono.injective h)) (a := aEps ε) (b := a)
      (fun m _ ↦ by simp [aEps, Real.norm_eq_abs])
  set N_bas : ℝ := ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖
  set E_tot : ℝ :=
    (∑ ε : A_univ → Bool, ∑ r : γ, |∑ m : Fin M, aEps ε m * w m r|) /
      (Fintype.card (A_univ → Bool) : ℝ)
  have hE_lo : (14 * (j : ℝ))⁻¹ * N_bas ≤ E_tot := by
    dsimp only [E_tot]
    rw [le_div_iff₀ hcard,
      show (14 * (j : ℝ))⁻¹ * N_bas * (Fintype.card (A_univ → Bool) : ℝ) =
        ∑ _ε : A_univ → Bool, (14 * (j : ℝ))⁻¹ * N_bas by simp [mul_comm]]
    exact Finset.sum_le_sum fun ε _ ↦ hnorm_inv ε ▸ (hw_equiv (aEps ε)).1
  have hE_hi : E_tot ≤ 3924 * N_bas := by
    dsimp only [E_tot]
    rw [div_le_iff₀ hcard,
      show 3924 * N_bas * (Fintype.card (A_univ → Bool) : ℝ) =
        ∑ _ε : A_univ → Bool, 3924 * N_bas by simp [mul_comm]]
    exact Finset.sum_le_sum fun ε _ ↦ hnorm_inv ε ▸ (hw_equiv (aEps ε)).2
  have hE_fub : E_tot = ∑ r : γ, Tsirelson.radAvg A_univ
      (fun ε ↦ |∑ i : A_univ, Tsirelson.boolSgn (ε i) * (a i.1 * w i.1 r)|) := by
    dsimp only [E_tot]; simp_rw [Tsirelson.radAvg_def]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    congr 1
    calc ∑ m : Fin M, aEps ε m * w m r
        = ∑ m ∈ A_univ, Tsirelson.boolSgn (ε ⟨m, Finset.mem_univ m⟩) * (a m * w m r) :=
          Finset.sum_congr rfl fun m _ ↦ by dsimp only [aEps]; ring
      _ = ∑ i : A_univ, Tsirelson.boolSgn (ε i) * (a i.1 * w i.1 r) :=
          (Finset.sum_coe_sort A_univ
            (fun m ↦ Tsirelson.boolSgn (ε ⟨m, Finset.mem_univ m⟩) * (a m * w m r))).symm
  have hsq_eq (r : γ) :
      (∑ m : Fin M, (a m * |w m r|) ^ 2) = ∑ m : Fin M, (a m * w m r) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, mul_pow, sq_abs]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hN_nn : 0 ≤ N_bas := norm_nonneg _
  constructor
  · have h1 : (8000 * (j : ℝ))⁻¹ ≤ (14 * (j : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc (8000 * (j : ℝ))⁻¹ * N_bas
        ≤ (14 * (j : ℝ))⁻¹ * N_bas := mul_le_mul_of_nonneg_right h1 hN_nn
      _ ≤ E_tot := hE_lo
      _ ≤ ∑ r : γ, Real.sqrt (∑ m : Fin M, (a m * |w m r|) ^ 2) := by
          rw [hE_fub]; refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [hsq_eq r]; exact (radAvg_abs_khintchine_bounds (fun m ↦ a m * w m r)).1
  · have hcoef : (7848 : ℝ) ≤ 8000 * (j : ℝ) := by linarith
    calc ∑ r : γ, Real.sqrt (∑ m : Fin M, (a m * |w m r|) ^ 2)
        ≤ ∑ r : γ, 2 * Tsirelson.radAvg A_univ
            (fun ε ↦ |∑ i : A_univ, Tsirelson.boolSgn (ε i) * (a i.1 * w i.1 r)|) :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [hsq_eq r]; exact (radAvg_abs_khintchine_bounds (fun m ↦ a m * w m r)).2
      _ = 2 * E_tot := by rw [← Finset.mul_sum, ← hE_fub]
      _ ≤ 7848 * N_bas := by linarith
      _ ≤ (8000 * (j : ℝ)) * N_bas := mul_le_mul_of_nonneg_right hcoef hN_nn

end SquareFunctionTransfer

section PeakSplitting

private def kpBlockState (C₁ : ℝ) : ℕ → ℕ × ℕ × ℝ × ℝ
  | 0 => let sz : ℕ := ⌈65 * (1 : ℝ) ^ 2 * C₁ ^ 4⌉₊ + 1; (sz, sz, 1, 4 * (sz : ℝ))
  | k + 1 =>
    let prev := kpBlockState C₁ k
    let lam : ℝ := 16 * C₁ ^ 2 * (2 : ℝ) ^ (k + 1) * prev.2.2.2
    let sz : ℕ := ⌈65 * lam ^ 2 * C₁ ^ 4⌉₊ + 1
    (max (prev.1 + prev.2.1) sz, sz, lam, max prev.2.2.2 ((2 : ℝ) ^ (k + 3) * (sz : ℝ)))

private def kpStart (C₁ : ℝ) (k : ℕ) : ℕ := (kpBlockState C₁ k).1

private def kpSz (C₁ : ℝ) (k : ℕ) : ℕ := (kpBlockState C₁ k).2.1

private def kpLam (C₁ : ℝ) (k : ℕ) : ℝ := (kpBlockState C₁ k).2.2.1

private def kpMaxAfter (C₁ : ℝ) (k : ℕ) : ℝ := (kpBlockState C₁ k).2.2.2

private lemma one_le_kpSz (C₁ : ℝ) (k : ℕ) : 1 ≤ kpSz C₁ k := by
  cases k <;> simp [kpSz, kpBlockState]

private lemma kpSz_le_kpStart (C₁ : ℝ) (k : ℕ) : kpSz C₁ k ≤ kpStart C₁ k := by
  cases k <;> [exact le_rfl; exact le_max_right _ _]

private lemma kpEnd_le_kpStart_succ (C₁ : ℝ) (k : ℕ) :
    kpStart C₁ k + kpSz C₁ k ≤ kpStart C₁ (k + 1) := le_max_left _ _

private lemma kpStart_strictMono (C₁ : ℝ) : StrictMono (kpStart C₁) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have := one_le_kpSz C₁ k; have := kpEnd_le_kpStart_succ C₁ k; omega

private lemma kpEnd_mono (C₁ : ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    kpStart C₁ k₁ + kpSz C₁ k₁ ≤ kpStart C₁ k₂ + kpSz C₁ k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((kpEnd_le_kpStart_succ C₁ _).trans (Nat.le_add_right _ _))

private lemma kpLam_pos {C₁ : ℝ} (_hC₁ : 1 ≤ C₁) (k : ℕ) : 0 < kpLam C₁ k := by
  have hmax_pos : ∀ n, 0 < kpMaxAfter C₁ n := fun n ↦ by
    induction n with
    | zero =>
      have : (0 : ℝ) < (kpSz C₁ 0 : ℝ) := by exact_mod_cast one_le_kpSz C₁ 0
      dsimp only [kpMaxAfter, kpBlockState, kpSz]; positivity
    | succ n ih => exact lt_of_lt_of_le ih (le_max_left _ _)
  cases k with
  | zero => dsimp only [kpLam, kpBlockState]; positivity
  | succ k =>
    have hm := hmax_pos k; dsimp only [kpLam, kpBlockState]; exact mul_pos (by positivity) hm

private lemma kpSz_gt_bound {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (k : ℕ) :
    64 * (kpLam C₁ k) ^ 2 * C₁ ^ 4 ≤ (kpSz C₁ k : ℝ) := by
  have hlp := kpLam_pos hC₁ k
  have hnn : 0 ≤ 65 * (kpLam C₁ k) ^ 2 * C₁ ^ 4 := by positivity
  have hceil : 65 * (kpLam C₁ k) ^ 2 * C₁ ^ 4 ≤ (⌈65 * (kpLam C₁ k) ^ 2 * C₁ ^ 4⌉₊ : ℝ) :=
    Nat.le_ceil _
  cases k <;> (dsimp only [kpSz, kpBlockState, kpLam] at hceil ⊢; push_cast; nlinarith)

private lemma kpScale_le_maxAfter (C₁ : ℝ) {i k : ℕ} (hik : i ≤ k) :
    (2 : ℝ) ^ (i + 2) * (kpSz C₁ i : ℝ) ≤ kpMaxAfter C₁ k := by
  induction hik with
  | refl =>
    cases i <;> [(dsimp only [kpMaxAfter, kpSz, kpBlockState]; norm_num); exact le_max_right _ _]
  | step _ ih => exact ih.trans (le_max_left _ _)

private lemma kpScale_mul_div_lam_le {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {k s : ℕ} (hks : k < s) :
    ((2 : ℝ) ^ (k + 1) * (kpSz C₁ k : ℝ)) * (C₁ / kpLam C₁ s) ≤
      (16 * C₁)⁻¹ * (1 / 2 : ℝ) ^ s := by
  cases s with
  | zero => omega
  | succ s' =>
    have hle : (2 : ℝ) ^ (k + 2) * (kpSz C₁ k : ℝ) ≤ kpMaxAfter C₁ s' :=
      kpScale_le_maxAfter C₁ (by omega : k ≤ s')
    have hmax_pos : 0 < kpMaxAfter C₁ s' :=
      lt_of_lt_of_le (by
        have : (0 : ℝ) < (kpSz C₁ k : ℝ) := by exact_mod_cast one_le_kpSz C₁ k
        positivity) hle
    have hlam : kpLam C₁ (s' + 1) = 16 * C₁ ^ 2 * (2 : ℝ) ^ (s' + 1) * kpMaxAfter C₁ s' := rfl
    rw [hlam]
    have h1 : (2 : ℝ) ^ (k + 1) * (kpSz C₁ k : ℝ) ≤ kpMaxAfter C₁ s' := by
      have hp2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by ring
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hle
    calc ((2 : ℝ) ^ (k + 1) * (kpSz C₁ k : ℝ)) *
            (C₁ / (16 * C₁ ^ 2 * (2 : ℝ) ^ (s' + 1) * kpMaxAfter C₁ s'))
        ≤ kpMaxAfter C₁ s' *
            (C₁ / (16 * C₁ ^ 2 * (2 : ℝ) ^ (s' + 1) * kpMaxAfter C₁ s')) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (16 * C₁)⁻¹ * (1 / 2 : ℝ) ^ (s' + 1) := by rw [one_div_pow]; field_simp [hmax_pos.ne']

private lemma sum_half_pow_succ (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma half_le_norm_flat_admissible {p' : ℕ → ℕ} (hp' : StrictMono p')
    {M start sz : ℕ} (hsz : 1 ≤ sz) (hsz_le : sz ≤ start) (hend : start + sz ≤ M) :
    (1 / 2 : ℝ) ≤
      ‖∑ m : Fin M,
        (if start ≤ m.1 ∧ m.1 < start + sz then (sz : ℝ)⁻¹ else 0) •
          basisVec ℝ 1 (p' m.1)‖ := by
  let x := ∑ m : Fin M,
    (if start ≤ m.1 ∧ m.1 < start + sz then (sz : ℝ)⁻¹ else 0) • basisVec ℝ 1 (p' m.1)
  let j : Fin sz → ℕ := fun r ↦ p' (start + r.1)
  have hj_mono : StrictMono j := fun _ _ hlt ↦ hp' (Nat.add_lt_add_left hlt _)
  have hj0 : sz ≤ j ⟨0, hsz⟩ := hsz_le.trans (hp'.id_le start)
  let E : Fin sz → Finset ℕ := fun r ↦ {j r}
  have hE : Tsirelson.IsAdmissible E :=
    (Tsirelson.isAdmissible_iff E).2 ⟨hsz, fun _ ↦ Finset.singleton_nonempty _,
      fun r n hn ↦ by
        rw [Finset.mem_singleton.1 hn]
        exact hj0.trans (hj_mono.monotone (Nat.zero_le r.1 : (⟨0, hsz⟩ : Fin sz) ≤ r)),
      fun hlt a ha b hb ↦ by
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact hj_mono hlt⟩
  let term (k : ℕ) (E' : Fin k → Finset ℕ) : ℝ≥0∞ :=
    ((1 / 2 : ℝ≥0∞) *
      ∑ i : Fin k, (Tsirelson.convexENorm 1 (Tsirelson.restrict (E' i) x)) ^ (1 : ℝ)) ^
        (1 / (1 : ℝ))
  have hstep1 : term sz E ≤ ⨆ (_ : Tsirelson.IsAdmissible E), term sz E :=
    le_iSup (fun _ : Tsirelson.IsAdmissible E ↦ term sz E) hE
  have hstep2 : (⨆ (_ : Tsirelson.IsAdmissible E), term sz E) ≤
      ⨆ (E' : Fin sz → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term sz E' :=
    le_iSup (fun E' : Fin sz → Finset ℕ ↦ ⨆ (_ : Tsirelson.IsAdmissible E'), term sz E') E
  have hstep3 : (⨆ (E' : Fin sz → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term sz E') ≤
      ⨆ (k : ℕ) (E' : Fin k → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term k E' :=
    le_iSup (fun k : ℕ ↦
      ⨆ (E' : Fin k → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term k E') sz
  have hle : (1 / 2 : ℝ≥0∞) *
      ∑ r : Fin sz, Tsirelson.convexENorm 1 (Tsirelson.restrict (E r) x) ≤ ‖x‖ₑ := by
    rw [enorm_eq_convexENorm, Tsirelson.convexENorm_eq (p := 1) x]
    have hchain := (hstep1.trans hstep2).trans hstep3
    dsimp only [term] at hchain
    simpa only [div_one, ENNReal.rpow_one] using hchain.trans (le_max_right _ _)
  have hx_at (r : Fin sz) : x (j r) = (sz : ℝ)⁻¹ := by
    dsimp only [x, j]; rw [finset_sum_apply]
    let m₀ : Fin M := ⟨start + r.1, by omega⟩
    rw [Finset.sum_eq_single m₀
      (fun m _ hne ↦ by
        have hne' : p' (start + r.1) ≠ p' m.1 := hp'.injective.ne (Fin.val_ne_of_ne hne.symm)
        split_ifs <;> simp [smul_apply, basisVec_apply, hne'])
      (fun h ↦ absurd (Finset.mem_univ m₀) h)]
    have hcond : start ≤ m₀.1 ∧ m₀.1 < start + sz := ⟨by dsimp [m₀]; omega, by dsimp [m₀]; omega⟩
    simp [smul_apply, basisVec_apply, m₀, hcond]
  have hcoord : (1 / 2 : ℝ≥0∞) * ∑ _r : Fin sz, ENNReal.ofReal (sz : ℝ)⁻¹ ≤ ‖x‖ₑ := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun r _ ↦ ?_) _).trans hle
    have hrx : Tsirelson.restrict (E r) x (j r) = (sz : ℝ)⁻¹ := by
      rw [Tsirelson.restrict_apply]; simp only [E, Finset.mem_singleton_self, ↓reduceIte, hx_at r]
    have hc := Tsirelson.enorm_coord_le_convexENorm (p := 1) (Tsirelson.restrict (E r) x) (j r)
    rwa [hrx, Real.eNorm_eq_ofReal (by positivity)] at hc
  have hto := ENNReal.toReal_mono eNorm_ne_top hcoord
  have hsz_pos : (0 : ℝ) < (sz : ℝ) := by exact_mod_cast hsz
  rw [ENNReal.toReal_mul, toReal_eNorm,
    show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top] at hto
  simp only [ENNReal.toReal_ofReal (inv_nonneg.2 hsz_pos.le), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hsz_pos.ne', mul_one] at hto
  exact hto

private lemma sqrt_sum_sq_split_le {α : Type*} (s : Finset α) (x y : α → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (horth : ∀ i ∈ s, x i * y i = 0) :
    Real.sqrt (∑ i ∈ s, (x i + y i) ^ 2) ≤ (∑ i ∈ s, x i) + Real.sqrt (∑ i ∈ s, (y i) ^ 2) := by
  have hsum_orth : ∑ i ∈ s, (x i + y i) ^ 2 = ∑ i ∈ s, (x i) ^ 2 + ∑ i ∈ s, (y i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := horth i hi; nlinarith
  have hsum_x_nn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  have hsq_x : ∑ i ∈ s, (x i) ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg hx
  set B : ℝ := Real.sqrt (∑ i ∈ s, (y i) ^ 2)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = ∑ i ∈ s, (y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg hsum_x_nn hB_nn, ?_⟩
  rw [hsum_orth, ← hB_sq]; nlinarith [mul_nonneg hsum_x_nn hB_nn]

private lemma kp_contradiction_of_l1_l2 {γ : Type*} [Fintype γ]
    {p' : ℕ → ℕ} (hp' : StrictMono p') {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    {K_set : Finset ℕ} {z : ℕ → ℝ} (hz_nn : ∀ k ∈ K_set, 0 ≤ z k)
    (hz_sum : ∑ k ∈ K_set, z k = 1)
    (hz_lt : (8 * 109 * C₁ ^ 2 + 1) *
      ‖∑ k ∈ K_set, z k • basisVec ℝ 1 (p' (kpStart C₁ k))‖ < 1)
    {N_blocks M : ℕ} (hN_pos : 1 ≤ N_blocks) (hK_lt : ∀ k ∈ K_set, k < N_blocks)
    (hM_eq : M = kpStart C₁ (N_blocks - 1) + kpSz C₁ (N_blocks - 1))
    {v : Fin M → γ → ℝ} (hv_nn : ∀ m r, 0 ≤ v m r)
    (hv_bounds : ∀ a : Fin M → ℝ,
      C₁⁻¹ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖ ≤
        ∑ r : γ, Real.sqrt (∑ m : Fin M, (a m * v m r) ^ 2) ∧
      ∑ r : γ, Real.sqrt (∑ m : Fin M, (a m * v m r) ^ 2) ≤
        C₁ * ‖∑ m : Fin M, a m • basisVec ℝ 1 (p' m.1)‖) :
    False := by
  classical
  have hcol_le (m₀ : Fin M) : ∑ r : γ, v m₀ r ≤ C₁ := by
    have hup := (hv_bounds (fun m ↦ if m = m₀ then 1 else 0)).2
    have hbas : ∑ m : Fin M, (if m = m₀ then (1 : ℝ) else 0) • basisVec ℝ 1 (p' m.1) =
        basisVec ℝ 1 (p' m₀.1) := by
      rw [Finset.sum_eq_single m₀ (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ m₀) h)]; simp
    have hsq (r : γ) : Real.sqrt (∑ m : Fin M,
        ((if m = m₀ then (1 : ℝ) else 0) * v m r) ^ 2) = v m₀ r := by
      rw [Finset.sum_eq_single m₀ (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ m₀) h)]; simp [Real.sqrt_sq (hv_nn m₀ r)]
    simp_rw [hbas, norm_basisVec, mul_one, hsq] at hup; exact hup
  have hend_le_M (k : Fin N_blocks) : kpStart C₁ k.1 + kpSz C₁ k.1 ≤ M := by
    rw [hM_eq]; exact kpEnd_mono C₁ (by omega : k.1 ≤ N_blocks - 1)
  let B_fin (k : Fin N_blocks) : Finset (Fin M) :=
    (Finset.Ico (kpStart C₁ k.1) (kpStart C₁ k.1 + kpSz C₁ k.1)).attach.map
      ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.1 x.2).2 (hend_le_M k)⟩,
        fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
  have hmem_B_fin (k : Fin N_blocks) (m : Fin M) :
      m ∈ B_fin k ↔ kpStart C₁ k.1 ≤ m.1 ∧ m.1 < kpStart C₁ k.1 + kpSz C₁ k.1 := by
    simp only [B_fin, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ by subst hEq; exact ha, fun hm ↦ ⟨m.1, hm, rfl⟩⟩
  have hcard_B_fin (k : Fin N_blocks) : (B_fin k).card = kpSz C₁ k.1 := by
    simp [B_fin, Nat.card_Ico]
  let Z_norm : ℝ := ∑ k ∈ Finset.range N_blocks, (1 / 2 : ℝ) ^ (k + 1)
  have hZ_eq : Z_norm = 1 - (1 / 2 : ℝ) ^ N_blocks := sum_half_pow_succ N_blocks
  have hZ_pos : 0 < Z_norm := by
    have : (1 / 2 : ℝ) ^ N_blocks ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hN_pos
    linarith
  have hZ_le_one : Z_norm ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2) ^ N_blocks by positivity]
  let mu_k (k : Fin N_blocks) (r : γ) : ℝ := (kpSz C₁ k.1 : ℝ)⁻¹ * ∑ m ∈ B_fin k, v m r
  let mu (r : γ) : ℝ := Z_norm⁻¹ * ∑ k : Fin N_blocks, (1 / 2 : ℝ) ^ (k.1 + 1) * mu_k k r
  have hmu_nn (r : γ) : 0 ≤ mu r :=
    mul_nonneg (inv_nonneg.2 hZ_pos.le) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun m _ ↦ hv_nn m r)))
  have hsum_mu : ∑ r : γ, mu r ≤ C₁ := by
    have hsum_muk (k : Fin N_blocks) : ∑ r : γ, mu_k k r ≤ C₁ := by
      have hsz_pos : (0 : ℝ) < (kpSz C₁ k.1 : ℝ) := by exact_mod_cast one_le_kpSz C₁ k.1
      dsimp only [mu_k]; rw [← Finset.mul_sum, Finset.sum_comm]
      calc (kpSz C₁ k.1 : ℝ)⁻¹ * ∑ m ∈ B_fin k, ∑ r : γ, v m r
          ≤ (kpSz C₁ k.1 : ℝ)⁻¹ * ∑ _m ∈ B_fin k, C₁ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hcol_le m) (by positivity)
        _ = C₁ := by
            rw [Finset.sum_const, hcard_B_fin k, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hsz_pos.ne', one_mul]
    dsimp only [mu]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hZ_fin : ∑ k : Fin N_blocks, (1 / 2 : ℝ) ^ (k.1 + 1) = Z_norm :=
      Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) N_blocks
    calc Z_norm⁻¹ * ∑ k : Fin N_blocks, ∑ r : γ, (1 / 2 : ℝ) ^ (k.1 + 1) * mu_k k r
        = Z_norm⁻¹ * ∑ k : Fin N_blocks, (1 / 2 : ℝ) ^ (k.1 + 1) * (∑ r : γ, mu_k k r) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ Z_norm⁻¹ * ∑ k : Fin N_blocks, (1 / 2 : ℝ) ^ (k.1 + 1) * C₁ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hsum_muk k) (by positivity)) (inv_nonneg.2 hZ_pos.le)
      _ = C₁ := by rw [← Finset.sum_mul, hZ_fin, ← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul]
  have hv_le_mu (k : Fin N_blocks) {m : Fin M} (hm : m ∈ B_fin k) (r : γ) :
      v m r ≤ (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r := by
    have hsz_pos : (0 : ℝ) < (kpSz C₁ k.1 : ℝ) := by exact_mod_cast one_le_kpSz C₁ k.1
    have h1 : v m r ≤ (kpSz C₁ k.1 : ℝ) * mu_k k r := by
      dsimp only [mu_k]; rw [← mul_assoc, mul_inv_cancel₀ hsz_pos.ne', one_mul]
      exact Finset.single_le_sum (f := fun m' : Fin M ↦ v m' r) (fun m' _ ↦ hv_nn m' r) hm
    have h2 : (1 / 2 : ℝ) ^ (k.1 + 1) * mu_k k r ≤ Z_norm * mu r := by
      have hterm : (1 / 2 : ℝ) ^ (k.1 + 1) * mu_k k r ≤
          ∑ k' : Fin N_blocks, (1 / 2 : ℝ) ^ (k'.1 + 1) * mu_k k' r :=
        Finset.single_le_sum (f := fun k' : Fin N_blocks ↦ (1 / 2 : ℝ) ^ (k'.1 + 1) * mu_k k' r)
          (fun k' _ ↦ mul_nonneg (by positivity)
            (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun m' _ ↦ hv_nn m' r)))
          (Finset.mem_univ k)
      have hZ_mul : Z_norm * mu r = ∑ k' : Fin N_blocks, (1 / 2 : ℝ) ^ (k'.1 + 1) * mu_k k' r := by
        dsimp only [mu]; rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
      exact hZ_mul ▸ hterm
    have h3 : Z_norm * mu r ≤ mu r := mul_le_of_le_one_left (hmu_nn r) hZ_le_one
    have hpow : (2 : ℝ) ^ (k.1 + 1) * (1 / 2 : ℝ) ^ (k.1 + 1) = 1 := by rw [← mul_pow]; norm_num
    calc v m r ≤ (kpSz C₁ k.1 : ℝ) * mu_k k r := h1
      _ = (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) *
            ((1 / 2 : ℝ) ^ (k.1 + 1) * mu_k k r) := by
          calc (kpSz C₁ k.1 : ℝ) * mu_k k r
              = ((2 : ℝ) ^ (k.1 + 1) * (1 / 2 : ℝ) ^ (k.1 + 1)) *
                  ((kpSz C₁ k.1 : ℝ) * mu_k k r) := by rw [hpow, one_mul]
            _ = _ := by ring
      _ ≤ (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  let peakSet (k : Fin N_blocks) (m : Fin M) : Finset γ :=
    Finset.univ.filter fun r : γ ↦ kpLam C₁ k.1 * mu r < v m r
  have hex_peak (k : Fin N_blocks) :
      ∃ m ∈ B_fin k, (4 * C₁)⁻¹ ≤ ∑ r ∈ peakSet k m, v m r := by
    let sz := kpSz C₁ k.1
    have hsz1 : 1 ≤ sz := one_le_kpSz C₁ k.1
    have hsz_pos : (0 : ℝ) < (sz : ℝ) := by exact_mod_cast hsz1
    let aFlat (m : Fin M) : ℝ :=
      if kpStart C₁ k.1 ≤ m.1 ∧ m.1 < kpStart C₁ k.1 + sz then (sz : ℝ)⁻¹ else 0
    have hnorm_flat : (1 / 2 : ℝ) ≤ ‖∑ m : Fin M, aFlat m • basisVec ℝ 1 (p' m.1)‖ :=
      half_le_norm_flat_admissible hp' hsz1 (kpSz_le_kpStart C₁ k.1) (hend_le_M k)
    have hlo : (2 * C₁)⁻¹ ≤ ∑ r : γ, Real.sqrt (∑ m : Fin M, (aFlat m * v m r) ^ 2) := by
      calc (2 * C₁)⁻¹ = C₁⁻¹ * (1 / 2 : ℝ) := by ring
        _ ≤ C₁⁻¹ * ‖∑ m : Fin M, aFlat m • basisVec ℝ 1 (p' m.1)‖ :=
            mul_le_mul_of_nonneg_left hnorm_flat (by positivity)
        _ ≤ _ := (hv_bounds aFlat).1
    have hr_bound (r : γ) :
        Real.sqrt (∑ m : Fin M, (aFlat m * v m r) ^ 2) ≤
          ((sz : ℝ)⁻¹ * ∑ m ∈ B_fin k, if r ∈ peakSet k m then v m r else 0) +
            (8 * C₁ ^ 2)⁻¹ * mu r := by
      have hrestrict : (∑ m : Fin M, (aFlat m * v m r) ^ 2) =
          ∑ m ∈ B_fin k, ((sz : ℝ)⁻¹ * v m r) ^ 2 := by
        have hsub_eq : (∑ m ∈ B_fin k, (aFlat m * v m r) ^ 2) =
            ∑ m : Fin M, (aFlat m * v m r) ^ 2 :=
          Finset.sum_subset (Finset.subset_univ (B_fin k)) fun m _ hmnot ↦ by
            have hnot := (hmem_B_fin k m).not.1 hmnot; simp [aFlat, sz, hnot]
        rw [← hsub_eq]
        exact Finset.sum_congr rfl fun m hm ↦ by
          have hc := (hmem_B_fin k m).1 hm; simp [aFlat, sz, hc]
      rw [hrestrict]
      let x (m : Fin M) : ℝ := if r ∈ peakSet k m then (sz : ℝ)⁻¹ * v m r else 0
      let y_b (m : Fin M) : ℝ := if r ∈ peakSet k m then 0 else (sz : ℝ)⁻¹ * v m r
      have hxy (m : Fin M) : (sz : ℝ)⁻¹ * v m r = x m + y_b m := by
        dsimp only [x, y_b]; split_ifs <;> simp
      simp_rw [hxy]
      have hsplit := sqrt_sum_sq_split_le (B_fin k) x y_b
        (fun m _ ↦ by
          dsimp only [x]; split_ifs <;> [exact mul_nonneg (inv_nonneg.2 hsz_pos.le) (hv_nn m r);
            exact le_rfl])
        (fun m _ ↦ by dsimp only [x, y_b]; split_ifs <;> simp)
      have hx_sum : ∑ m ∈ B_fin k, x m =
          (sz : ℝ)⁻¹ * ∑ m ∈ B_fin k, if r ∈ peakSet k m then v m r else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [x]; split_ifs <;> simp
      have hy_sqrt : Real.sqrt (∑ m ∈ B_fin k, (y_b m) ^ 2) ≤ (8 * C₁ ^ 2)⁻¹ * mu r := by
        rw [Real.sqrt_le_iff]; refine ⟨mul_nonneg (by positivity) (hmu_nn r), ?_⟩
        have hy_term (m : Fin M) : (y_b m) ^ 2 ≤ ((sz : ℝ)⁻¹ * kpLam C₁ k.1 * mu r) ^ 2 := by
          dsimp only [y_b]; split_ifs with hp
          · simp [sq_nonneg]
          · have hle : v m r ≤ kpLam C₁ k.1 * mu r := by
              simpa only [peakSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hp
            have hmul : (sz : ℝ)⁻¹ * v m r ≤ (sz : ℝ)⁻¹ * kpLam C₁ k.1 * mu r := by
              linarith [mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hsz_pos.le)]
            exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hsz_pos.le) (hv_nn m r)) hmul 2
        have hsz_gt := kpSz_gt_bound hC₁ k.1
        have hratio : (sz : ℝ)⁻¹ * (kpLam C₁ k.1) ^ 2 ≤ ((8 * C₁ ^ 2)⁻¹) ^ 2 := by
          rw [inv_mul_le_iff₀ hsz_pos]
          calc (kpLam C₁ k.1) ^ 2 =
                (64 * (kpLam C₁ k.1) ^ 2 * C₁ ^ 4) * ((8 * C₁ ^ 2)⁻¹) ^ 2 := by field_simp; ring
            _ ≤ (sz : ℝ) * ((8 * C₁ ^ 2)⁻¹) ^ 2 :=
                mul_le_mul_of_nonneg_right hsz_gt (by positivity)
        calc ∑ m ∈ B_fin k, (y_b m) ^ 2
            ≤ ∑ _m ∈ B_fin k, ((sz : ℝ)⁻¹ * kpLam C₁ k.1 * mu r) ^ 2 :=
              Finset.sum_le_sum fun m _ ↦ hy_term m
          _ = ((sz : ℝ)⁻¹ * (kpLam C₁ k.1) ^ 2) * (mu r) ^ 2 := by
              rw [Finset.sum_const, hcard_B_fin k, nsmul_eq_mul]
              dsimp only [sz]; field_simp [hsz_pos.ne']
          _ ≤ ((8 * C₁ ^ 2)⁻¹) ^ 2 * (mu r) ^ 2 :=
              mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
          _ = ((8 * C₁ ^ 2)⁻¹ * mu r) ^ 2 := by ring
      linarith
    have hsum_r : (2 * C₁)⁻¹ ≤
        ((sz : ℝ)⁻¹ * ∑ m ∈ B_fin k, ∑ r ∈ peakSet k m, v m r) + (8 * C₁)⁻¹ := by
      have h1 : ∑ r : γ, Real.sqrt (∑ m : Fin M, (aFlat m * v m r) ^ 2) ≤
          (sz : ℝ)⁻¹ * (∑ r : γ, ∑ m ∈ B_fin k, if r ∈ peakSet k m then v m r else 0) +
            (8 * C₁ ^ 2)⁻¹ * (∑ r : γ, mu r) := by
        calc _ ≤ ∑ r : γ, (((sz : ℝ)⁻¹ * ∑ m ∈ B_fin k, if r ∈ peakSet k m then v m r else 0) +
                  (8 * C₁ ^ 2)⁻¹ * mu r) := Finset.sum_le_sum fun r _ ↦ hr_bound r
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hswap : (∑ r : γ, ∑ m ∈ B_fin k, if r ∈ peakSet k m then v m r else 0) =
          ∑ m ∈ B_fin k, ∑ r ∈ peakSet k m, v m r := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by simp
      have hmu_term : (8 * C₁ ^ 2)⁻¹ * (∑ r : γ, mu r) ≤ (8 * C₁)⁻¹ := by
        calc (8 * C₁ ^ 2)⁻¹ * (∑ r : γ, mu r) ≤ (8 * C₁ ^ 2)⁻¹ * C₁ :=
              mul_le_mul_of_nonneg_left hsum_mu (by positivity)
          _ = (8 * C₁)⁻¹ := by field_simp
      rw [hswap] at h1; linarith
    have havg : (4 * C₁)⁻¹ ≤ (sz : ℝ)⁻¹ * ∑ m ∈ B_fin k, ∑ r ∈ peakSet k m, v m r := by
      have : (2 * C₁)⁻¹ - (8 * C₁)⁻¹ = 3 * (8 * C₁)⁻¹ := by field_simp; ring
      have : (4 * C₁)⁻¹ = 2 * (8 * C₁)⁻¹ := by field_simp; ring
      have : (0 : ℝ) < (8 * C₁)⁻¹ := by positivity
      linarith
    by_contra hno; push Not at hno
    have hB_ne : (B_fin k).Nonempty := Finset.card_pos.1 (by rw [hcard_B_fin k]; exact hsz1)
    have hlt_sum : ∑ m ∈ B_fin k, ∑ r ∈ peakSet k m, v m r < (sz : ℝ) * (4 * C₁)⁻¹ := by
      calc ∑ m ∈ B_fin k, ∑ r ∈ peakSet k m, v m r
          < ∑ _m ∈ B_fin k, (4 * C₁)⁻¹ := Finset.sum_lt_sum_of_nonempty hB_ne hno
        _ = (sz : ℝ) * (4 * C₁)⁻¹ := by rw [Finset.sum_const, hcard_B_fin k, nsmul_eq_mul]
    have := mul_lt_mul_of_pos_left hlt_sum (inv_pos.2 hsz_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hsz_pos.ne', one_mul] at this; linarith
  choose idx hidx_mem hidx_heavy using hex_peak
  have hpeak_mu (k : Fin N_blocks) :
      ∑ r ∈ peakSet k (idx k), mu r ≤ C₁ / kpLam C₁ k.1 := by
    rw [le_div_iff₀ (kpLam_pos hC₁ k.1), mul_comm, Finset.mul_sum]
    calc ∑ r ∈ peakSet k (idx k), kpLam C₁ k.1 * mu r
        ≤ ∑ r ∈ peakSet k (idx k), v (idx k) r :=
          Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.1 hr).2.le
      _ ≤ ∑ r : γ, v (idx k) r := Finset.sum_le_univ_sum_of_nonneg fun r ↦ hv_nn (idx k) r
      _ ≤ C₁ := hcol_le (idx k)
  let D (k : Fin N_blocks) : Finset γ :=
    peakSet k (idx k) \
      ((Finset.univ.filter fun s : Fin N_blocks ↦ k < s).biUnion fun s ↦ peakSet s (idx s))
  have hD_disj : Pairwise fun k₁ k₂ : Fin N_blocks ↦ Disjoint (D k₁) (D k₂) := by
    intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro r hr₁ hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Finset.mem_sdiff.1 hr₁).2
        (Finset.mem_biUnion.2 ⟨k₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
          (Finset.mem_sdiff.1 hr₂).1⟩)
    · exact (Finset.mem_sdiff.1 hr₂).2
        (Finset.mem_biUnion.2 ⟨k₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩,
          (Finset.mem_sdiff.1 hr₁).1⟩)
  have hD_heavy (k : Fin N_blocks) : (8 * C₁)⁻¹ ≤ ∑ r ∈ D k, v (idx k) r := by
    let tailIdx : Finset (Fin N_blocks) := Finset.univ.filter fun s ↦ k < s
    have hitem_nn (r : γ) (s : Fin N_blocks) :
        0 ≤ if r ∈ peakSet s (idx s) then
          (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r else 0 := by
      split_ifs <;> [exact mul_nonneg (by positivity) (hmu_nn r); exact le_rfl]
    have hpt (r : γ) :
        (if r ∈ peakSet k (idx k) then v (idx k) r else 0) ≤
          (if r ∈ D k then v (idx k) r else 0) +
            ∑ s ∈ tailIdx,
              if r ∈ peakSet s (idx s) then
                (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r else 0 := by
      by_cases hrP : r ∈ peakSet k (idx k)
      · by_cases hrD : r ∈ D k
        · simp only [hrP, hrD, ↓reduceIte]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ hitem_nn r s)
        · simp only [hrP, hrD, ↓reduceIte, zero_add]
          have hmemU : ∃ s ∈ tailIdx, r ∈ peakSet s (idx s) := by
            by_contra hnot; push Not at hnot
            exact hrD (Finset.mem_sdiff.2 ⟨hrP, fun hbi ↦ by
              obtain ⟨s, hs, hrs⟩ := Finset.mem_biUnion.1 hbi; exact hnot s hs hrs⟩)
          obtain ⟨s₀, hs₀, hrs₀⟩ := hmemU
          calc v (idx k) r
              ≤ (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r := hv_le_mu k (hidx_mem k) r
            _ = if r ∈ peakSet s₀ (idx s₀) then
                  (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r else 0 := by simp [hrs₀]
            _ ≤ _ := Finset.single_le_sum (fun s _ ↦ hitem_nn r s) hs₀
      · have hrnotD : r ∉ D k := fun hd ↦ hrP (Finset.mem_sdiff.1 hd).1
        simp only [hrP, hrnotD, ↓reduceIte, zero_add]
        exact Finset.sum_nonneg fun s _ ↦ hitem_nn r s
    have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun (r : γ) _ ↦ hpt r
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_pt
    have hP_eq (S_g : Finset γ) (f : γ → ℝ) :
        (∑ r : γ, if r ∈ S_g then f r else 0) = ∑ r ∈ S_g, f r := by simp
    rw [hP_eq (peakSet k (idx k)), hP_eq (D k)] at hsum_pt
    have htail_le :
        (∑ s ∈ tailIdx, ∑ r : γ,
            if r ∈ peakSet s (idx s) then
              (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r else 0) ≤
          (16 * C₁)⁻¹ := by
      have hs_le (s : Fin N_blocks) (hs : s ∈ tailIdx) :
          (∑ r : γ, if r ∈ peakSet s (idx s) then
              (2 : ℝ) ^ (k.1 + 1) * (kpSz C₁ k.1 : ℝ) * mu r else 0) ≤
            (16 * C₁)⁻¹ * (1 / 2 : ℝ) ^ s.1 := by
        have hks : k.1 < s.1 := (Finset.mem_filter.1 hs).2
        rw [hP_eq (peakSet s (idx s)), ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hpeak_mu s) (by positivity)).trans
          (kpScale_mul_div_lam_le hC₁ hks)
      calc _ ≤ ∑ s ∈ tailIdx, (16 * C₁)⁻¹ * (1 / 2 : ℝ) ^ s.1 := Finset.sum_le_sum hs_le
        _ = (16 * C₁)⁻¹ * ∑ s ∈ tailIdx, (1 / 2 : ℝ) ^ s.1 := (Finset.mul_sum _ _ _).symm
        _ ≤ (16 * C₁)⁻¹ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : ∑ s ∈ tailIdx, (1 / 2 : ℝ) ^ s.1 ≤ Z_norm := by
              calc ∑ s ∈ tailIdx, (1 / 2 : ℝ) ^ s.1
                  = ∑ s ∈ tailIdx, (if 0 < s.1 then (1 / 2 : ℝ) ^ s.1 else 0) :=
                    Finset.sum_congr rfl fun s hs ↦ by
                      have : k.1 < s.1 := (Finset.mem_filter.1 hs).2
                      simp [show 0 < s.1 by omega]
                _ ≤ ∑ s : Fin N_blocks, (if 0 < s.1 then (1 / 2 : ℝ) ^ s.1 else 0) :=
                    Finset.sum_le_univ_sum_of_nonneg fun s ↦ by split_ifs <;> positivity
                _ = ∑ n ∈ Finset.range N_blocks, (if 0 < n then (1 / 2 : ℝ) ^ n else 0) :=
                    Fin.sum_univ_eq_sum_range
                      (fun n ↦ if 0 < n then (1 / 2 : ℝ) ^ n else 0) N_blocks
                _ ≤ Z_norm := by
                    dsimp only [Z_norm]
                    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_blocks ≠ 0)
                    rw [Finset.sum_range_succ', Finset.sum_range_succ _ m]
                    simp only [lt_irrefl, ↓reduceIte, add_zero, Nat.succ_pos']
                    exact le_add_of_nonneg_right (by positivity)
            exact hsub.trans hZ_le_one
        _ = (16 * C₁)⁻¹ := mul_one _
    have : (4 * C₁)⁻¹ - (16 * C₁)⁻¹ = 3 * (16 * C₁)⁻¹ := by field_simp; ring
    have : (8 * C₁)⁻¹ = 2 * (16 * C₁)⁻¹ := by field_simp; ring
    have : (0 : ℝ) < (16 * C₁)⁻¹ := by positivity
    linarith [hidx_heavy k]
  have hidx_inj : Injective idx := fun k₁ k₂ hEq ↦ by
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · have h1 := (hmem_B_fin k₁ (idx k₁)).1 (hidx_mem k₁)
      have h2 := (hmem_B_fin k₂ (idx k₂)).1 (hidx_mem k₂)
      have h3 := (kpEnd_le_kpStart_succ C₁ k₁.1).trans
        ((kpStart_strictMono C₁).monotone (by omega : k₁.1 + 1 ≤ k₂.1))
      rw [hEq] at h1; omega
    · exact Fin.ext heq
    · have h1 := (hmem_B_fin k₁ (idx k₁)).1 (hidx_mem k₁)
      have h2 := (hmem_B_fin k₂ (idx k₂)).1 (hidx_mem k₂)
      have h3 := (kpEnd_le_kpStart_succ C₁ k₂.1).trans
        ((kpStart_strictMono C₁).monotone (by omega : k₂.1 + 1 ≤ k₁.1))
      rw [hEq] at h1; omega
  let K_fin : Finset (Fin N_blocks) := Finset.univ.filter fun k ↦ k.1 ∈ K_set
  let aFin (m : Fin M) : ℝ := ∑ k ∈ K_fin, if m = idx k then z k.1 else 0
  have haFin_at {k : Fin N_blocks} (hk : k ∈ K_fin) : aFin (idx k) = z k.1 := by
    dsimp only [aFin]
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hidx_inj.ne hne.symm])
      (fun h ↦ absurd hk h)]; simp
  have hpt_r (r : γ) :
      (∑ k ∈ K_fin, if r ∈ D k then z k.1 * v (idx k) r else 0) ≤
        Real.sqrt (∑ m : Fin M, (aFin m * v m r) ^ 2) := by
    by_cases hex : ∃ k₀ ∈ K_fin, r ∈ D k₀
    · obtain ⟨k₀, hk₀, hrk₀⟩ := hex
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ by
          simp [show r ∉ D k from Finset.disjoint_left.1 (hD_disj (Ne.symm hne)) hrk₀])
        (fun h ↦ absurd hk₀ h)]
      simp only [hrk₀, ↓reduceIte]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← haFin_at hk₀]
      exact Finset.single_le_sum (f := fun m : Fin M ↦ (aFin m * v m r) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (idx k₀))
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]]; exact Real.sqrt_nonneg _
  have hlo_K : (8 * C₁)⁻¹ ≤ C₁ * ‖∑ m : Fin M, aFin m • basisVec ℝ 1 (p' m.1)‖ := by
    have hsum_r := Finset.sum_le_sum (s := Finset.univ) fun (r : γ) _ ↦ hpt_r r
    rw [Finset.sum_comm] at hsum_r
    have hK_sum1 : ∑ k ∈ K_fin, z k.1 = 1 := by
      rw [← hz_sum]; symm
      exact Finset.sum_bij (fun n hn ↦ ⟨n, hK_lt n hn⟩)
        (fun n hn ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩) (fun _ _ _ _ h ↦ Fin.mk.inj h)
        (fun k hk ↦ ⟨k.1, (Finset.mem_filter.1 hk).2, rfl⟩) (fun _ _ ↦ rfl)
    calc (8 * C₁)⁻¹ = ∑ k ∈ K_fin, z k.1 * (8 * C₁)⁻¹ := by rw [← Finset.sum_mul, hK_sum1, one_mul]
      _ ≤ ∑ k ∈ K_fin, ∑ r : γ, if r ∈ D k then z k.1 * v (idx k) r else 0 :=
            Finset.sum_le_sum fun k hk ↦ by
              have hfilt : (∑ r : γ, if r ∈ D k then z k.1 * v (idx k) r else 0) =
                  z k.1 * ∑ r ∈ D k, v (idx k) r := by
                rw [Finset.mul_sum]; simp
              rw [hfilt]; exact mul_le_mul_of_nonneg_left (hD_heavy k)
                (hz_nn k.1 (Finset.mem_filter.1 hk).2)
      _ ≤ _ := hsum_r.trans (hv_bounds aFin).2
  let pMin_k (k : ℕ) : ℕ := p' (kpStart C₁ k)
  let qMax_k (k : ℕ) : ℕ := p' (kpStart C₁ (k + 1) - 1)
  have hpq_k (k : ℕ) : pMin_k k ≤ qMax_k k ∧ qMax_k k < pMin_k (k + 1) := by
    have := one_le_kpSz C₁ k; have := kpEnd_le_kpStart_succ C₁ k
    exact ⟨hp'.monotone (by omega), hp' (by omega)⟩
  let y_blk (k : ℕ) : TsirelsonSpace ℝ :=
    if hk : k < N_blocks then basisVec ℝ 1 (p' (idx ⟨k, hk⟩).1) else basisVec ℝ 1 (pMin_k k)
  have hy_blk_norm (k : ℕ) : ‖y_blk k‖ = 1 := by
    dsimp only [y_blk]; split_ifs <;> exact norm_basisVec ℝ 1 _
  have hy_blk_supp (k n : ℕ) (hn : n ∉ Finset.Icc (pMin_k k) (qMax_k k)) : y_blk k n = 0 := by
    dsimp only [y_blk]; split_ifs with hk
    · have hm := (hmem_B_fin ⟨k, hk⟩ (idx ⟨k, hk⟩)).1 (hidx_mem ⟨k, hk⟩)
      dsimp only at hm; have := kpEnd_le_kpStart_succ C₁ k
      have hmem : p' (idx ⟨k, hk⟩).1 ∈ Finset.Icc (pMin_k k) (qMax_k k) :=
        Finset.mem_Icc.2 ⟨hp'.monotone hm.1, hp'.monotone (by omega)⟩
      simp [basisVec_apply, show n ≠ p' (idx ⟨k, hk⟩).1 from fun h ↦ hn (h ▸ hmem)]
    · simp [basisVec_apply, show n ≠ pMin_k k from
        fun h ↦ hn (by rw [h]; exact Finset.left_mem_Icc.2 (hpq_k k).1)]
  have haFin_eq : ∑ m : Fin M, aFin m • basisVec ℝ 1 (p' m.1) = ∑ k ∈ K_set, z k • y_blk k := by
    dsimp only [aFin]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
    have h1 : (∑ k ∈ K_fin, ∑ m : Fin M,
        (if m = idx k then z k.1 else 0) • basisVec ℝ 1 (p' m.1)) =
        ∑ k ∈ K_fin, z k.1 • basisVec ℝ 1 (p' (idx k).1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single (idx k) (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [h1]; symm
    exact Finset.sum_bij (fun n hn ↦ ⟨n, hK_lt n hn⟩)
      (fun n hn ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩) (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun k hk ↦ ⟨k.1, (Finset.mem_filter.1 hk).2, rfl⟩)
      (fun n hn ↦ by simp only [y_blk, hK_lt n hn, ↓reduceDIte])
  have hup_109 := (norm_sum_block_minSupp_bounds hpq_k hy_blk_norm hy_blk_supp K_set z).2
  simp only [div_one, Real.rpow_one] at hup_109
  rw [show (1 + 108 : ℝ) = 109 by norm_num, ← haFin_eq] at hup_109
  have h1 : 1 ≤ 8 * C₁ ^ 2 * ‖∑ m : Fin M, aFin m • basisVec ℝ 1 (p' m.1)‖ := by
    have := mul_le_mul_of_nonneg_left hlo_K (show (0 : ℝ) ≤ 8 * C₁ by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at this; nlinarith
  have h2 : 8 * C₁ ^ 2 * ‖∑ m : Fin M, aFin m • basisVec ℝ 1 (p' m.1)‖ ≤
      8 * 109 * C₁ ^ 2 * ‖∑ k ∈ K_set, z k • basisVec ℝ 1 (pMin_k k)‖ := by nlinarith
  dsimp only [pMin_k] at h2
  linarith [norm_nonneg (∑ k ∈ K_set, z k • basisVec ℝ 1 (p' (kpStart C₁ k)))]

end PeakSplitting

section MainTheorem

private def totNextRight (p : ℕ → ℕ) (hp : StrictMono p) (j a_j : ℕ) : ℕ :=
  if _hj : j = 0 then a_j
  else
    let p' : ℕ → ℕ := fun m ↦ p ((m + 1) * (a_j + 1))
    have hp' : StrictMono p' := fun _ _ hlt ↦
      hp (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hlt 1) (Nat.succ_pos a_j))
    let C₁ : ℝ := 8000 * (j : ℝ)
    have hp'' : StrictMono (fun k ↦ p' (kpStart C₁ k)) := hp'.comp (kpStart_strictMono C₁)
    let K_set : Finset ℕ := (exists_finset_l1_ratio_gt_index hp'' (8 * 109 * C₁ ^ 2 + 1)).choose
    let N_blocks : ℕ := K_set.sup id + 1
    let M : ℕ := kpStart C₁ (N_blocks - 1) + kpSz C₁ (N_blocks - 1)
    max a_j (((4 * j * M ^ 2 + 1) ^ 2) ^ M)

private lemma le_totNextRight (p : ℕ → ℕ) (hp : StrictMono p) (j a_j : ℕ) :
    a_j ≤ totNextRight p hp j a_j := by
  dsimp only [totNextRight]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]

private lemma not_embedsWithConstant_totNextRight {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → ℕ} (hp : StrictMono p) {j a_j : ℕ} (ha_pos : 1 ≤ a_j) :
    ¬ NormedSpace.EmbedsWithConstant 𝕜
      ((unconditionalBasis 𝕜 1).basisSpan (Set.range p))
      ((unconditionalBasis 𝕜 1).basisSpan
        (Finset.Icc a_j (totNextRight p hp j a_j) : Set ℕ)ᶜ) j := by
  intro hemb
  by_cases hj0 : j = 0
  · subst hj0
    rw [NormedSpace.embedsWithConstant_def] at hemb
    obtain ⟨_, a₀, c₀, ha₀, hc₀, hac₀, _, _⟩ := hemb
    have := mul_pos ha₀ hc₀; simp at hac₀; linarith
  · have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
    let p' : ℕ → ℕ := fun m ↦ p ((m + 1) * (a_j + 1))
    have hp' : StrictMono p' := fun _ _ hlt ↦
      hp (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hlt 1) (Nat.succ_pos a_j))
    let C₁ : ℝ := 8000 * (j : ℝ)
    have hC₁ : 1 ≤ C₁ := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      dsimp only [C₁]; linarith
    have hp'' : StrictMono (fun k ↦ p' (kpStart C₁ k)) := hp'.comp (kpStart_strictMono C₁)
    let ex := exists_finset_l1_ratio_gt_index hp'' (8 * 109 * C₁ ^ 2 + 1)
    let K_set : Finset ℕ := ex.choose
    let z : ℕ → ℝ := ex.choose_spec.choose
    obtain ⟨hz_nn, hz_sum, hz_lt⟩ := ex.choose_spec.choose_spec
    let N_blocks : ℕ := K_set.sup id + 1
    let M : ℕ := kpStart C₁ (N_blocks - 1) + kpSz C₁ (N_blocks - 1)
    have hM : 1 ≤ M := by have := one_le_kpSz C₁ (N_blocks - 1); dsimp only [M]; omega
    have hright : totNextRight p hp j a_j = max a_j (((4 * j * M ^ 2 + 1) ^ 2) ^ M) := by
      simp only [totNextRight, hj0, ↓reduceDIte, p', C₁, K_set, N_blocks, M]
    rw [hright] at hemb
    obtain ⟨v, hv_nn, hv_bounds⟩ := exists_l1_l2_representation_of_embed hp hj ha_pos hM hemb
    exact kp_contradiction_of_l1_l2 hp' hC₁ hz_nn hz_sum hz_lt (Nat.succ_pos _)
      (fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) rfl hv_nn hv_bounds

/-- For every strictly increasing `p : ℕ → ℕ`, the canonical unconditional Schauder basis of
`TsirelsonSpace 𝕜` is tight with constants in `(unconditionalBasis 𝕜 1).basisSpan (Set.range p)`. -/
theorem isTightWithConstantsIn_basisSpan_one.{u} (𝕜 : Type u) [RCLike 𝕜]
    {p : ℕ → ℕ} (hp : StrictMono p) :
    (unconditionalBasis 𝕜 1).IsTightWithConstantsIn
      ((unconditionalBasis 𝕜 1).basisSpan (Set.range p)) := by
  let a : ℕ → ℕ := Nat.rec 1 fun j a_j ↦ totNextRight p hp j a_j + 1
  have ha_ge1 (j : ℕ) : 1 ≤ a j := by
    induction j with
    | zero => exact le_rfl
    | succ j _ => change 1 ≤ totNextRight p hp j (a j) + 1; omega
  let b (j : ℕ) : ℕ := totNextRight p hp j (a j)
  let I (j : ℕ) : Finset ℕ := Finset.Icc (a j) (b j)
  have hI (j : ℕ) : (I j).Nonempty ∧ ∀ x ∈ I j, ∀ y ∈ I (j + 1), x < y := by
    refine ⟨⟨a j, Finset.mem_Icc.2 ⟨le_rfl, le_totNextRight p hp j (a j)⟩⟩, fun x hx y hy ↦ ?_⟩
    have ha_succ : a (j + 1) = b j + 1 := rfl
    rw [Finset.mem_Icc] at hx hy; omega
  rw [UnconditionalSchauderBasis.isTightWithConstantsIn_def]
  exact ⟨I, hI, fun j ↦ not_embedsWithConstant_totNextRight hp (ha_ge1 j)⟩

/-- **Ferenczi–Rosendal tightness with constants of `TsirelsonSpace 𝕜`.** Over `𝕜 ∈ {ℝ, ℂ}`, the
canonical unconditional Schauder basis of `TsirelsonSpace 𝕜` (`TsirelsonConvexified 𝕜 1`) is
tight with constants. -/
theorem isTightWithConstants_one.{u} (𝕜 : Type u) [RCLike 𝕜] :
    (unconditionalBasis 𝕜 1).IsTightWithConstants := by
  rw [(unconditionalBasis 𝕜 1).isTightWithConstants_iff_forall_closed_submodule]
  intro W hW_closed hW_inf
  obtain ⟨pMin, qMax, y, N, hpq, hy_norm, _, hy_supp, hNW, _, _, ⟨eYN⟩⟩ :=
    (unconditionalBasis 𝕜 1).exists_normalized_block_equiv_submodule hW_closed hW_inf
  have heq := areEquivalentSeq_basisVec_of_block (p := 1) hpq hy_norm
    fun r n hn ↦ by simpa [unconditionalBasis_coord] using hy_supp r n hn
  have heq' : NormedSpace.AreEquivalentSeq 𝕜 y
      (fun r ↦ (unconditionalBasis 𝕜 1) (pMin r)) := by
    simpa only [unconditionalBasis_apply] using heq
  obtain ⟨eUN⟩ := (unconditionalBasis 𝕜 1).basisSpan_range_equiv_of_areEquivalentSeq heq'
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  exact UnconditionalSchauderBasis.isTightWithConstantsIn_of_embedsInto
    (isTightWithConstantsIn_basisSpan_one 𝕜 hp_mono)
    ((NormedSpace.embedsInto_of_continuousLinearEquiv (eUN.trans eYN)).trans
      (NormedSpace.embedsInto_of_le hNW))

end MainTheorem

end TsirelsonConvexified

end
