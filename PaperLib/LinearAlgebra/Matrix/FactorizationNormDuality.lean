/-
Copyright (c) 2026 Formalized Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.Matrix.FactorizationNorm

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Duality, Multiplicativity, Blocky Matrices, and Rank Bounds for $\gamma_2$

This module establishes the deeper structural and duality theorems for the matrix factorization
norm $\gamma_2$ (`PaperLib.Matrix.gamma2`) under standard Lean axioms:

1. **Exact trace-norm duality**: for nonempty index sets,
   $\gamma_2(M) = \max_{\|u\|_2 = \|v\|_2 = 1} \|M \circ (u v^{\top})\|_{\mathrm{tr}}$, proved by
   geometric Hahn--Banach separation of the positive semidefinite factorization cone.
2. **Kronecker multiplicativity and Hadamard submultiplicativity**:
   $\gamma_2(M \otimes N) = \gamma_2(M)\,\gamma_2(N)$ and
   $\gamma_2(M \circ N) \le \gamma_2(M)\,\gamma_2(N)$ (Schur product inequality).
3. **Blocky matrix characterization**: a nonzero $\{0, 1\}$-matrix satisfies $\gamma_2(M) = 1$ if
   and only if it is a blow-up of a partial permutation matrix (`PaperLib.Matrix.IsBlocky`).
4. **Linial--Shraibman rank bound**: $\gamma_2(M) \le \sqrt{\mathrm{rank}(M)}$ for every matrix
   with entries in $[-1, 1]$ (in particular, every Boolean matrix), proved via John's
   maximum-volume ellipsoid on the column space equipped with the $\ell_{\infty}$ norm.

## Main definitions

* `PaperLib.Matrix.IsBlocky`: predicate asserting that a real matrix is a blow-up of a partial
  permutation matrix (indicator of a finite union of row- and column-disjoint rectangles).
* `PaperLib.Matrix.gamma2Dual`: the dual factorization norm
  $\gamma_2^*(N) = \sup_{\|x_i\|_2, \|y_j\|_2 \le 1} |\sum_{i, j} N_{i, j}\langle x_i, y_j\rangle|$.

## Main results

* `PaperLib.Matrix.exists_unit_traceNorm_hadamard_eq_gamma2`: exact trace-norm duality attainment.
* `PaperLib.Matrix.gamma2_kronecker`: $\gamma_2(M \otimes N) = \gamma_2(M)\,\gamma_2(N)$.
* `PaperLib.Matrix.gamma2_hadamard_le`: $\gamma_2(M \circ N) \le \gamma_2(M)\,\gamma_2(N)$.
* `PaperLib.Matrix.gamma2_eq_one_iff_isBlocky`: characterization of nonzero Boolean matrices with
  $\gamma_2(M) = 1$.
* `PaperLib.Matrix.gamma2_le_sqrt_rank_of_abs_le_one` and
  `PaperLib.Matrix.gamma2_le_sqrt_rank_of_boolean`: $\gamma_2(M) \le \sqrt{\mathrm{rank}(M)}$.
* `PaperLib.Matrix.exists_submatrix_gamma2_le_of_traceNorm_le`: dense bounded-$\gamma_2$ submatrix
  extracted from bounded normalized trace norm.
* `PaperLib.Matrix.abs_sum_mul_le_gamma2Dual_mul_gamma2`: Frobenius duality pairing
  $|\langle N, M \rangle| \le \gamma_2^*(N)\,\gamma_2(M)$.

## References

* N. Linial and A. Shraibman, *Lower bounds in communication complexity based on factorization
  norms*, Random Structures & Algorithms **34** (2009), 368--394, doi:10.1002/rsa.20232.
* T. Lee, A. Shraibman, and R. Špalek, *A direct product theorem for discrepancy*, Proceedings of
  the 23rd Annual IEEE Conference on Computational Complexity (2008), 71--80,
  doi:10.1109/CCC.2008.25.
* L. Hambardzumyan, H. Hatami, and P. Hatami, *Dimension-free bounds and structural results in
  communication complexity*, Israel J. Math. **253** (2023), 555--616,
  doi:10.1007/s11856-022-2365-8.

## Tags

factorization norm, gamma2 duality, Schur product, Kronecker product, blocky matrix, John ellipsoid
-/

public section

open scoped BigOperators Matrix Kronecker Matrix.Norms.Elementwise

namespace PaperLib
namespace Matrix

variable {m n m' n' : Type*}

private theorem isClosed_sdpCone [Finite m] [Finite n] [Nonempty m] [Nonempty n] :
    IsClosed {z : (m → ℝ) × (n → ℝ) × (m → n → ℝ) |
      ∃ (X : _root_.Matrix m m ℝ) (Y : _root_.Matrix n n ℝ),
        (_root_.Matrix.fromBlocks X (_root_.Matrix.of z.2.2)
          (_root_.Matrix.of z.2.2)ᵀ Y).PosSemidef ∧
        (∀ i, X i i ≤ z.1 i) ∧ (∀ j, Y j j ≤ z.2.1 j)} := by
  cases nonempty_fintype m; cases nonempty_fintype n
  apply IsSeqClosed.isClosed
  intro z z₀ hz hlim
  choose X Y hG hX hY using hz
  let G : ℕ → (m ⊕ n) → (m ⊕ n) → ℝ :=
    fun k ↦ _root_.Matrix.fromBlocks (X k) (_root_.Matrix.of (z k).2.2)
      (_root_.Matrix.of (z k).2.2)ᵀ (Y k)
  have hp_lim : ∀ i, Filter.Tendsto (fun k ↦ (z k).1 i) Filter.atTop (nhds (z₀.1 i)) :=
    fun i ↦ ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hlim
  have hq_lim : ∀ j, Filter.Tendsto (fun k ↦ (z k).2.1 j) Filter.atTop (nhds (z₀.2.1 j)) :=
    fun j ↦ (show Continuous (fun w : (m → ℝ) × (n → ℝ) × (m → n → ℝ) ↦ w.2.1 j) by
      fun_prop).continuousAt.tendsto.comp hlim
  have hB_lim : ∀ i j, Filter.Tendsto (fun k ↦ (z k).2.2 i j) Filter.atTop (nhds (z₀.2.2 i j)) :=
    fun i j ↦ (show Continuous (fun w : (m → ℝ) × (n → ℝ) × (m → n → ℝ) ↦ w.2.2 i j) by
      fun_prop).continuousAt.tendsto.comp hlim
  have hbdd_p : ∀ i, ∃ R : ℝ, ∀ k, (z k).1 i ≤ R := fun i ↦
    let ⟨R, hR⟩ := (hp_lim i).bddAbove_range; ⟨R, fun k ↦ hR ⟨k, rfl⟩⟩
  have hbdd_q : ∀ j, ∃ R : ℝ, ∀ k, (z k).2.1 j ≤ R := fun j ↦
    let ⟨R, hR⟩ := (hq_lim j).bddAbove_range; ⟨R, fun k ↦ hR ⟨k, rfl⟩⟩
  choose Rp hRp using hbdd_p
  choose Rq hRq using hbdd_q
  let R : ℝ := max 0 (max (Finset.univ.sup' Finset.univ_nonempty Rp)
    (Finset.univ.sup' Finset.univ_nonempty Rq))
  have hdiagR : ∀ k x, G k x x ≤ R := fun k x ↦ match x with
    | Sum.inl i => (hX k i).trans ((hRp i k).trans ((Finset.le_sup' Rp (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))))
    | Sum.inr j => (hY k j).trans ((hRq j k).trans ((Finset.le_sup' Rq (Finset.mem_univ j)).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  let K : Set ((m ⊕ n) → (m ⊕ n) → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨G₀f, _, φ, hφ, hGlim⟩ := hKc.tendsto_subseq fun k x _ y _ ↦
    abs_le.mp (abs_entry_le_of_posSemidef (hG k) (hdiagR k) x y)
  let G₀ : _root_.Matrix (m ⊕ n) (m ⊕ n) ℝ := _root_.Matrix.of G₀f
  have hGe : ∀ x y, Filter.Tendsto (fun k ↦ G (φ k) x y) Filter.atTop (nhds (G₀ x y)) :=
    fun x y ↦ (show Continuous (fun H : (m ⊕ n) → (m ⊕ n) → ℝ ↦ H x y) by
      fun_prop).continuousAt.tendsto.comp hGlim
  have hsym : G₀.IsHermitian := by
    ext x y
    have hxy : ∀ k, G (φ k) y x = G (φ k) x y := fun k ↦ by
      simpa [G] using congr_fun (congr_fun (hG (φ k)).isHermitian x) y
    exact tendsto_nhds_unique (by simpa [hxy] using hGe y x) (hGe x y)
  let X₀ : _root_.Matrix m m ℝ := _root_.Matrix.of fun i i' ↦ G₀ (Sum.inl i) (Sum.inl i')
  let Y₀ : _root_.Matrix n n ℝ := _root_.Matrix.of fun j j' ↦ G₀ (Sum.inr j) (Sum.inr j')
  have hblk : _root_.Matrix.fromBlocks X₀ (_root_.Matrix.of z₀.2.2)
      (_root_.Matrix.of z₀.2.2)ᵀ Y₀ = G₀ := by
    ext (i | j) (i' | j')
    · rfl
    · exact tendsto_nhds_unique ((hB_lim i j').comp hφ.tendsto_atTop) (hGe _ _)
    · have hs' : G₀ (Sum.inr j) (Sum.inl i') = G₀ (Sum.inl i') (Sum.inr j) := by
        simpa using congr_fun (congr_fun hsym (Sum.inl i')) (Sum.inr j)
      exact (tendsto_nhds_unique ((hB_lim i' j).comp hφ.tendsto_atTop)
        (hGe (Sum.inl i') (Sum.inr j))).trans hs'.symm
    · rfl
  have hpsd : G₀.PosSemidef := _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v ↦ by
    have hcont : Continuous (fun H : (m ⊕ n) → (m ⊕ n) → ℝ ↦ ∑ x, v x * ∑ y, H x y * v y) := by
      fun_prop
    refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hGlim)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hvk := (_root_.Matrix.posSemidef_iff_dotProduct_mulVec.mp (hG (φ k))).2 v
    simp only [dotProduct, _root_.Matrix.mulVec, star_trivial] at hvk
    exact hvk⟩
  exact ⟨X₀, Y₀, hblk.symm ▸ hpsd,
    fun i ↦ le_of_tendsto_of_tendsto (hGe (Sum.inl i) (Sum.inl i))
      ((hp_lim i).comp hφ.tendsto_atTop) (Filter.Eventually.of_forall fun k ↦ hX (φ k) i),
    fun j ↦ le_of_tendsto_of_tendsto (hGe (Sum.inr j) (Sum.inr j))
      ((hq_lim j).comp hφ.tendsto_atTop) (Filter.Eventually.of_forall fun k ↦ hY (φ k) j)⟩

/-- Exact trace-norm duality: for nonempty index sets `m` and `n`, there exist Euclidean unit
vectors `u : m → ℝ` and `v : n → ℝ` with
`gamma2 M = traceNorm (hadamard M (vecMulVec u v))`. -/
theorem exists_unit_traceNorm_hadamard_eq_gamma2 [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (M : _root_.Matrix m n ℝ) :
    ∃ (u : m → ℝ) (v : n → ℝ),
      (∑ i, u i ^ 2 = 1) ∧ (∑ j, v j ^ 2 = 1) ∧
      gamma2 M = traceNorm (hadamard M (_root_.Matrix.vecMulVec u v)) := by
  classical
  -- Step 1: Pick a maximizer `(u₀, v₀)` on the compact product of Euclidean unit spheres.
  let Sm : Set (m → ℝ) := {u | ∑ i, u i ^ 2 = 1}
  let Sn : Set (n → ℝ) := {v | ∑ j, v j ^ 2 = 1}
  have hSm_comp : IsCompact Sm :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun u hu i _ ↦ by
        have h : u i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun k ↦ u k ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq hu
        exact ⟨by nlinarith, by nlinarith⟩
  have hSn_comp : IsCompact Sn :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun v hv j _ ↦ by
        have h : v j ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun k ↦ v k ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq hv
        exact ⟨by nlinarith, by nlinarith⟩
  have hSm_ne : Sm.Nonempty := ⟨fun i ↦ if i = Classical.arbitrary m then 1 else 0, by simp [Sm]⟩
  have hSn_ne : Sn.Nonempty := ⟨fun j ↦ if j = Classical.arbitrary n then 1 else 0, by simp [Sn]⟩
  let F : (m → ℝ) × (n → ℝ) → ℝ :=
    fun p ↦ traceNorm (hadamard M (_root_.Matrix.vecMulVec p.1 p.2))
  have hF_cont : Continuous F := by
    refine continuous_traceNorm.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [hadamard_apply, _root_.Matrix.vecMulVec_apply]
    fun_prop
  obtain ⟨⟨u₀, v₀⟩, hmem₀, hmax⟩ :=
    (hSm_comp.prod hSn_comp).exists_isMaxOn (hSm_ne.prod hSn_ne) hF_cont.continuousOn
  have hu₀ : ∑ i, u₀ i ^ 2 = 1 := hmem₀.1
  have hv₀ : ∑ j, v₀ j ^ 2 = 1 := hmem₀.2
  refine ⟨u₀, v₀, hu₀, hv₀, le_antisymm ?_
    (traceNorm_hadamard_vecMulVec_le_gamma2 M hu₀.le hv₀.le)⟩
  -- Step 2: Apply geometric Hahn--Banach separation from the closed convex SDP cone `C`.
  by_contra hlt
  push Not at hlt
  have hFu₀ : F (u₀, v₀) = traceNorm (hadamard M (_root_.Matrix.vecMulVec u₀ v₀)) := rfl
  let t : ℝ := (F (u₀, v₀) + gamma2 M) / 2
  have ht_lt : t < gamma2 M := by change (F (u₀, v₀) + gamma2 M) / 2 < _; linarith
  have hF_lt : F (u₀, v₀) < t := by change _ < (F (u₀, v₀) + gamma2 M) / 2; linarith
  have ht0 : 0 ≤ t := by
    have : 0 ≤ F (u₀, v₀) := traceNorm_nonneg _
    linarith
  let E := (m → ℝ) × (n → ℝ) × (m → n → ℝ)
  let C : Set E := {z | ∃ (X : _root_.Matrix m m ℝ) (Y : _root_.Matrix n n ℝ),
    (_root_.Matrix.fromBlocks X (_root_.Matrix.of z.2.2) (_root_.Matrix.of z.2.2)ᵀ Y).PosSemidef ∧
    (∀ i, X i i ≤ z.1 i) ∧ (∀ j, Y j j ≤ z.2.1 j)}
  have hpsd_smul : ∀ {H : _root_.Matrix (m ⊕ n) (m ⊕ n) ℝ} (hH : H.PosSemidef)
      {c : ℝ} (hc : 0 ≤ c), (c • H).PosSemidef := fun {H} hH {c} hc ↦ by
    rw [_root_.Matrix.posSemidef_iff_dotProduct_mulVec] at hH ⊢
    refine ⟨?_, fun v ↦ ?_⟩
    · ext x y; simpa using congrArg (c * ·) (congr_fun (congr_fun hH.1 x) y)
    · rw [_root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hc (hH.2 v)
  have hC_conv : Convex ℝ C := by
    rintro ⟨p₁, q₁, B₁⟩ ⟨X₁, Y₁, hG₁, hX₁, hY₁⟩ ⟨p₂, q₂, B₂⟩ ⟨X₂, Y₂, hG₂, hX₂, hY₂⟩ a b ha hb _
    refine ⟨a • X₁ + b • X₂, a • Y₁ + b • Y₂, ?_,
      fun i ↦ add_le_add (mul_le_mul_of_nonneg_left (hX₁ i) ha)
        (mul_le_mul_of_nonneg_left (hX₂ i) hb),
      fun j ↦ add_le_add (mul_le_mul_of_nonneg_left (hY₁ j) ha)
        (mul_le_mul_of_nonneg_left (hY₂ j) hb)⟩
    change (_root_.Matrix.fromBlocks (a • X₁ + b • X₂) (_root_.Matrix.of (a • B₁ + b • B₂))
      (_root_.Matrix.of (a • B₁ + b • B₂))ᵀ (a • Y₁ + b • Y₂)).PosSemidef
    have hblk : _root_.Matrix.fromBlocks (a • X₁ + b • X₂) (_root_.Matrix.of (a • B₁ + b • B₂))
        (_root_.Matrix.of (a • B₁ + b • B₂))ᵀ (a • Y₁ + b • Y₂) =
        a • _root_.Matrix.fromBlocks X₁ (_root_.Matrix.of B₁) (_root_.Matrix.of B₁)ᵀ Y₁ +
          b • _root_.Matrix.fromBlocks X₂ (_root_.Matrix.of B₂) (_root_.Matrix.of B₂)ᵀ Y₂ := by
      ext (i | j) (i' | j') <;> simp [Function.swap]
    rw [hblk]; exact (hpsd_smul hG₁ ha).add (hpsd_smul hG₂ hb)
  have hnotmem : ((fun _ : m ↦ t), (fun _ : n ↦ t), (fun i j ↦ M i j)) ∉ C := by
    intro hmem
    obtain ⟨d, U, V, hM, hUV⟩ := (exists_posSemidef_fromBlocks_iff M ht0).mp hmem
    linarith [gamma2_le_of_factorization U V hM]
  obtain ⟨f, s, hfx, hfb⟩ := geometric_hahn_banach_point_closed hC_conv isClosed_sdpCone hnotmem
  have hfC : ∀ z ∈ C, 0 ≤ f z := by
    intro z hz
    by_contra hneg; push Not at hneg
    let r := (|s| + 1) / (-f z)
    have hfzn : f z ≠ 0 := hneg.ne
    have hr : 0 < r := div_pos (by positivity) (by linarith)
    have hrz : r • z ∈ C := by
      rcases z with ⟨p, q, B⟩; rcases hz with ⟨X, Y, hG, hX, hY⟩
      refine ⟨r • X, r • Y, ?_,
        fun i ↦ mul_le_mul_of_nonneg_left (hX i) hr.le,
        fun j ↦ mul_le_mul_of_nonneg_left (hY j) hr.le⟩
      change (_root_.Matrix.fromBlocks (r • X) (_root_.Matrix.of (r • B))
        (_root_.Matrix.of (r • B))ᵀ (r • Y)).PosSemidef
      have hblk : _root_.Matrix.fromBlocks (r • X) (_root_.Matrix.of (r • B))
          (_root_.Matrix.of (r • B))ᵀ (r • Y) =
          r • _root_.Matrix.fromBlocks X (_root_.Matrix.of B) (_root_.Matrix.of B)ᵀ Y := by
        ext (i | j) (i' | j') <;> simp [Function.swap]
      rw [hblk]; exact hpsd_smul hG hr.le
    have h1 := hfb (r • z) hrz
    rw [map_smul, smul_eq_mul] at h1
    have hrf : r * f z = -(|s| + 1) := by
      rw [show r * f z = -((|s| + 1) / (-f z) * (-f z)) by simp only [r]; ring,
        div_mul_cancel₀ _ (neg_ne_zero.mpr hfzn)]
    linarith [neg_abs_le s]
  have hzero_blk : _root_.Matrix.fromBlocks (0 : _root_.Matrix m m ℝ) (0 : _root_.Matrix m n ℝ)
      (0 : _root_.Matrix m n ℝ)ᵀ (0 : _root_.Matrix n n ℝ) = 0 := by
    ext (i | j) (i' | j') <;> simp
  have hs_neg : s < 0 := by
    simpa using hfb 0 ⟨0, 0, hzero_blk ▸ _root_.Matrix.PosSemidef.zero, fun _ ↦ le_rfl,
      fun _ ↦ le_rfl⟩
  -- Step 3: Read off nonnegative weights `(α, β)` and dual operator `Z` of norm at most `1`.
  let α : m → ℝ := fun i ↦ f (Pi.single i 1, 0, 0)
  let β : n → ℝ := fun j ↦ f (0, Pi.single j 1, 0)
  let eMat : m → n → m → n → ℝ := fun i j i' j' ↦ if i' = i ∧ j' = j then 1 else 0
  let W : _root_.Matrix m n ℝ := _root_.Matrix.of fun i j ↦ -f (0, 0, eMat i j)
  have hf_eq : ∀ (p : m → ℝ) (q : n → ℝ) (B : m → n → ℝ), f (p, q, B) =
      (∑ i, α i * p i) + (∑ j, β j * q j) - ∑ i, ∑ j, W i j * B i j := by
    intro p q B
    have hdecomp : ((p, q, B) : E) =
        (∑ i : m, p i • ((Pi.single i 1, 0, 0) : E)) +
        (∑ j : n, q j • ((0, Pi.single j 1, 0) : E)) +
        (∑ i : m, ∑ j : n, B i j • ((0, 0, eMat i j) : E)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · ext j; simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · ext i j
        simp only [Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd,
          Pi.smul_apply, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add, smul_eq_mul,
          eMat, mul_ite, mul_one, mul_zero]
        have hinner_sum : ∀ i' : m,
            (∑ j' : n, if i = i' ∧ j = j' then B i' j' else 0) = if i = i' then B i' j else 0 :=
          fun i' ↦ by by_cases hi : i = i' <;> simp [hi]
        simp [hinner_sum]
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, α, β, W, _root_.Matrix.of_apply]
    have h1 : (∑ i, p i * f (Pi.single i 1, 0, 0)) = ∑ i, f (Pi.single i 1, 0, 0) * p i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ j, q j * f (0, Pi.single j 1, 0)) = ∑ j, f (0, Pi.single j 1, 0) * q j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h3 : (∑ i, ∑ j, -f (0, 0, eMat i j) * B i j) =
        -(∑ i, ∑ j, B i j * f (0, 0, eMat i j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hα : ∀ i, 0 ≤ α i := fun i ↦ hfC (Pi.single i 1, 0, 0)
    ⟨0, 0, hzero_blk ▸ _root_.Matrix.PosSemidef.zero,
      fun i' ↦ by simp only [Pi.single_apply, _root_.Matrix.zero_apply]; split_ifs <;> norm_num,
      fun _ ↦ le_rfl⟩
  have hβ : ∀ j, 0 ≤ β j := fun j ↦ hfC (0, Pi.single j 1, 0)
    ⟨0, 0, hzero_blk ▸ _root_.Matrix.PosSemidef.zero, fun _ ↦ le_rfl,
      fun j' ↦ by simp only [Pi.single_apply, _root_.Matrix.zero_apply]; split_ifs <;> norm_num⟩
  have hquad : ∀ (x : m → ℝ) (y : n → ℝ),
      ∑ i, ∑ j, W i j * x i * y j ≤ (∑ i, α i * x i ^ 2) + (∑ j, β j * y j ^ 2) := by
    intro x y
    let w : _root_.Matrix (m ⊕ n) (Fin 1) ℝ := _root_.Matrix.of fun z _ ↦ Sum.casesOn z x y
    let B := _root_.Matrix.vecMulVec x y
    have hblk : _root_.Matrix.fromBlocks (_root_.Matrix.vecMulVec x x) B Bᵀ
        (_root_.Matrix.vecMulVec y y) = w * wᵀ := by
      ext (i | j) (i' | j') <;>
        simp [w, B, _root_.Matrix.vecMulVec_apply, _root_.Matrix.mul_apply, Function.swap,
          mul_comm]
    have hpsd : (w * wᵀ).PosSemidef := by
      simpa using _root_.Matrix.posSemidef_self_mul_conjTranspose w
    have h0 := hfC ((fun i ↦ x i ^ 2), (fun j ↦ y j ^ 2), fun i j ↦ B i j)
      ⟨_, _, hblk ▸ hpsd, fun i ↦ by simp [_root_.Matrix.vecMulVec_apply, sq],
        fun j ↦ by simp [_root_.Matrix.vecMulVec_apply, sq]⟩
    rw [hf_eq] at h0
    have hWB : (∑ i, ∑ j, W i j * B i j) = ∑ i, ∑ j, W i j * x i * y j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [B, _root_.Matrix.vecMulVec_apply, mul_assoc]
    linarith
  have hbilin : ∀ (x : m → ℝ) (y : n → ℝ),
      ∑ i, ∑ j, W i j * x i * y j ≤
        2 * √(∑ i, α i * x i ^ 2) * √(∑ j, β j * y j ^ 2) := by
    intro x y
    let a := √(∑ i, α i * x i ^ 2)
    let b := √(∑ j, β j * y j ^ 2)
    have ha2 : a ^ 2 = ∑ i, α i * x i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (sq_nonneg _))
    have hb2 : b ^ 2 = ∑ j, β j * y j ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ j) (sq_nonneg _))
    have hscale : ∀ r : ℝ, 0 < r →
        ∑ i, ∑ j, W i j * x i * y j ≤ r ^ 2 * a ^ 2 + b ^ 2 / r ^ 2 := by
      intro r hr
      have hq := hquad (fun i ↦ r * x i) (fun j ↦ y j / r)
      have hl : (∑ i, ∑ j, W i j * (r * x i) * (y j / r)) = ∑ i, ∑ j, W i j * x i * y j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp
      have h1 : (∑ i, α i * (r * x i) ^ 2) = r ^ 2 * a ^ 2 := by
        rw [ha2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ j, β j * (y j / r) ^ 2) = b ^ 2 / r ^ 2 := by
        rw [hb2, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow, mul_div_assoc]
      linarith
    have hε : ∀ ε : ℝ, 0 < ε →
        ∑ i, ∑ j, W i j * x i * y j ≤ 2 * √(a ^ 2 + ε) * √(b ^ 2 + ε) := by
      intro ε hε
      let r := (√(b ^ 2 + ε) / √(a ^ 2 + ε)) ^ ((1 : ℝ) / 2)
      let r0 := √(√(b ^ 2 + ε) / √(a ^ 2 + ε))
      have hA : 0 < √(a ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      have hB : 0 < √(b ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      have hr0 : 0 < r0 := Real.sqrt_pos.mpr (div_pos hB hA)
      have hr0_sq : r0 ^ 2 = √(b ^ 2 + ε) / √(a ^ 2 + ε) := Real.sq_sqrt (div_pos hB hA).le
      calc ∑ i, ∑ j, W i j * x i * y j
          ≤ r0 ^ 2 * a ^ 2 + b ^ 2 / r0 ^ 2 := hscale r0 hr0
        _ ≤ r0 ^ 2 * (a ^ 2 + ε) + (b ^ 2 + ε) / r0 ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
              (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        _ = 2 * √(a ^ 2 + ε) * √(b ^ 2 + ε) := by
            let sA := √(a ^ 2 + ε)
            let sB := √(b ^ 2 + ε)
            have hAsq : a ^ 2 + ε = sA * sA := (Real.mul_self_sqrt (by positivity)).symm
            have hBsq : b ^ 2 + ε = sB * sB := (Real.mul_self_sqrt (by positivity)).symm
            change r0 ^ 2 * (a ^ 2 + ε) + (b ^ 2 + ε) / r0 ^ 2 = 2 * sA * sB
            have hr' : r0 ^ 2 = sB / sA := hr0_sq
            rw [hr', hAsq, hBsq]
            have hsAn : sA ≠ 0 := hA.ne'
            have hsBn : sB ≠ 0 := hB.ne'
            field_simp [hsAn, hsBn]; ring
    have hlim : Filter.Tendsto
        (fun k : ℕ ↦ 2 * √(a ^ 2 + 1 / ((k : ℝ) + 1)) * √(b ^ 2 + 1 / ((k : ℝ) + 1)))
        Filter.atTop (nhds (2 * a * b)) := by
      have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Filter.Tendsto (fun k : ℕ ↦ √(a ^ 2 + 1 / ((k : ℝ) + 1)))
          Filter.atTop (nhds a) := by
        have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := a ^ 2)).add hz)
        rwa [add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)] at ht
      have h2 : Filter.Tendsto (fun k : ℕ ↦ √(b ^ 2 + 1 / ((k : ℝ) + 1)))
          Filter.atTop (nhds b) := by
        have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := b ^ 2)).add hz)
        rwa [add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)] at ht
      exact ((tendsto_const_nhds (x := (2 : ℝ))).mul h1).mul h2
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hε _ (by positivity))
  have hsep : t * ((∑ i, α i) + (∑ j, β j)) < ∑ i, ∑ j, W i j * M i j := by
    have h0 := hfx.trans hs_neg
    rw [hf_eq] at h0
    simp_rw [mul_comm _ t, ← Finset.mul_sum] at h0
    linarith
  have hW_zero_left : ∀ i j, α i = 0 → W i j = 0 := fun i j hi ↦ by
    have h1 := hbilin (Pi.single i 1) (Pi.single j 1)
    have h2 := hbilin (Pi.single i (-1)) (Pi.single j 1)
    simp [Pi.single_apply, hi] at h1 h2; linarith
  have hW_zero_right : ∀ i j, β j = 0 → W i j = 0 := fun i j hj ↦ by
    have h1 := hbilin (Pi.single i 1) (Pi.single j 1)
    have h2 := hbilin (Pi.single i (-1)) (Pi.single j 1)
    simp [Pi.single_apply, hj] at h1 h2; linarith
  have hsumα : 0 < ∑ i, α i := by
    by_contra hle; push Not at hle
    have hall : ∀ i, α i = 0 := fun i ↦
      le_antisymm ((Finset.single_le_sum (fun k _ ↦ hα k) (Finset.mem_univ i)).trans hle) (hα i)
    have hW0 : ∀ i j, W i j = 0 := fun i j ↦ hW_zero_left i j (hall i)
    have hnn : 0 ≤ t * ((∑ i, α i) + (∑ j, β j)) :=
      mul_nonneg ht0 (add_nonneg (Finset.sum_nonneg fun i _ ↦ hα i)
        (Finset.sum_nonneg fun j _ ↦ hβ j))
    simp [hW0] at hsep; linarith
  have hsumβ : 0 < ∑ j, β j := by
    by_contra hle; push Not at hle
    have hall : ∀ j, β j = 0 := fun j ↦
      le_antisymm ((Finset.single_le_sum (fun k _ ↦ hβ k) (Finset.mem_univ j)).trans hle) (hβ j)
    have hW0 : ∀ i j, W i j = 0 := fun i j ↦ hW_zero_right i j (hall j)
    have hnn : 0 ≤ t * ((∑ i, α i) + (∑ j, β j)) :=
      mul_nonneg ht0 (add_nonneg (Finset.sum_nonneg fun i _ ↦ hα i)
        (Finset.sum_nonneg fun j _ ↦ hβ j))
    simp [hW0] at hsep; linarith
  let sA := √(∑ i, α i)
  let sB := √(∑ j, β j)
  have hsA : 0 < sA := Real.sqrt_pos.mpr hsumα
  have hsB : 0 < sB := Real.sqrt_pos.mpr hsumβ
  let u : m → ℝ := fun i ↦ √(α i) / sA
  let v : n → ℝ := fun j ↦ √(β j) / sB
  have hu_mem : u ∈ Sm := by
    change (∑ i, (√(α i) / sA) ^ 2) = 1
    simp only [div_pow, ← Finset.sum_div]
    have hsA2 : sA ^ 2 = ∑ i, α i := Real.sq_sqrt hsumα.le
    have hnum : (∑ i, √(α i) ^ 2) = ∑ i, α i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hα i)
    rw [hnum, hsA2, div_self hsumα.ne']
  have hv_mem : v ∈ Sn := by
    change (∑ j, (√(β j) / sB) ^ 2) = 1
    simp only [div_pow, ← Finset.sum_div]
    have hsB2 : sB ^ 2 = ∑ j, β j := Real.sq_sqrt hsumβ.le
    have hnum : (∑ j, √(β j) ^ 2) = ∑ j, β j :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hβ j)
    rw [hnum, hsB2, div_self hsumβ.ne']
  let Z : _root_.Matrix m n ℝ := _root_.Matrix.of fun i j ↦
    if α i = 0 ∨ β j = 0 then 0 else W i j / (2 * √(α i) * √(β j))
  have hW_eq : ∀ i j, W i j = 2 * sA * sB * Z i j * u i * v j := by
    intro i j
    by_cases h0 : α i = 0 ∨ β j = 0
    · rcases h0 with hi | hj
      · simp [Z, hi, hW_zero_left i j hi]
      · simp [Z, hj, hW_zero_right i j hj]
    · push Not at h0
      have hai : 0 < √(α i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hα i) (Ne.symm h0.1))
      have hbj : 0 < √(β j) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hβ j) (Ne.symm h0.2))
      simp only [Z, _root_.Matrix.of_apply, h0.1, h0.2, or_self, ↓reduceIte, u, v]
      field_simp
  have hZ_op : ∀ (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n),
      ∑ i, ∑ j, Z i j * x i * y j ≤ 1 * ‖x‖ * ‖y‖ := by
    intro x y
    let x' : m → ℝ := fun i ↦ if α i = 0 then 0 else x i / √(α i)
    let y' : n → ℝ := fun j ↦ if β j = 0 then 0 else y j / √(β j)
    have hlhs : 2 * (∑ i, ∑ j, Z i j * x i * y j) = ∑ i, ∑ j, W i j * x' i * y' j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : α i = 0
      · simp [Z, x', hi]
      · by_cases hj : β j = 0
        · simp [Z, y', hj]
        · have hai : √(α i) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hα i) (Ne.symm hi))).ne'
          have hbj : √(β j) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hβ j) (Ne.symm hj))).ne'
          simp only [Z, _root_.Matrix.of_apply, hi, hj, or_self, ↓reduceIte, x', y']
          field_simp
    have hx' : √(∑ i, α i * x' i ^ 2) ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases hi : α i = 0
      · simp [x', hi, sq_nonneg]
      · simp only [x', hi, ↓reduceIte, div_pow, Real.sq_sqrt (hα i), mul_div_cancel₀ _ hi,
          Real.norm_eq_abs, sq_abs, le_rfl]
    have hy' : √(∑ j, β j * y' j ^ 2) ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hj : β j = 0
      · simp [y', hj, sq_nonneg]
      · simp only [y', hj, ↓reduceIte, div_pow, Real.sq_sqrt (hβ j), mul_div_cancel₀ _ hj,
          Real.norm_eq_abs, sq_abs, le_rfl]
    have hprod := mul_le_mul hx' hy' (Real.sqrt_nonneg _) (norm_nonneg x)
    linarith [hbilin x' y']
  have htr_le := frobenius_inner_le_mul_traceNorm Z
    (hadamard M (_root_.Matrix.vecMulVec u v)) hZ_op
  have hWM : (∑ i, ∑ j, W i j * M i j) =
      2 * sA * sB * ∑ i, ∑ j, Z i j * (hadamard M (_root_.Matrix.vecMulVec u v)) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW_eq i j, hadamard_apply, _root_.Matrix.vecMulVec_apply]; ring
  have hamgm : 2 * sA * sB ≤ (∑ i, α i) + (∑ j, β j) := by
    nlinarith [sq_nonneg (sA - sB), Real.sq_sqrt hsumα.le, Real.sq_sqrt hsumβ.le]
  have h1 : 2 * sA * sB * t < 2 * sA * sB * F (u, v) :=
    calc 2 * sA * sB * t ≤ t * ((∑ i, α i) + (∑ j, β j)) := by
          nlinarith [mul_le_mul_of_nonneg_left hamgm ht0]
      _ < ∑ i, ∑ j, W i j * M i j := hsep
      _ = 2 * sA * sB * ∑ i, ∑ j, Z i j * (hadamard M (_root_.Matrix.vecMulVec u v)) i j := hWM
      _ ≤ 2 * sA * sB * F (u, v) :=
          mul_le_mul_of_nonneg_left (by simpa [F] using htr_le) (by positivity)
  have htF : t < F (u, v) := lt_of_mul_lt_mul_left h1 (by positivity)
  have hle_max : F (u, v) ≤ F (u₀, v₀) := hmax ⟨hu_mem, hv_mem⟩
  linarith

/-- Multiplicativity of `gamma2` under Kronecker (tensor) product:
`gamma2 (M ⊗ₖ N) = gamma2 M * gamma2 N`. -/
theorem gamma2_kronecker [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (M : _root_.Matrix m n ℝ) (N : _root_.Matrix m' n' ℝ) :
    gamma2 (M ⊗ₖ N) = gamma2 M * gamma2 N := by
  apply le_antisymm
  · obtain ⟨d₁, U₁, V₁, hM, _, _, hUV₁⟩ := exists_factorization_eq_gamma2 M
    obtain ⟨d₂, U₂, V₂, hN, _, _, hUV₂⟩ := exists_factorization_eq_gamma2 N
    calc gamma2 (M ⊗ₖ N)
        ≤ rowL2Norm (U₁ ⊗ₖ U₂) * colL2Norm (V₁ ⊗ₖ V₂) :=
          gamma2_le_of_factorization _ _ (by rw [hM, hN, _root_.Matrix.mul_kronecker_mul])
      _ ≤ (rowL2Norm U₁ * rowL2Norm U₂) * (colL2Norm V₁ * colL2Norm V₂) :=
          mul_le_mul (rowL2Norm_kronecker_le U₁ U₂) (colL2Norm_kronecker_le V₁ V₂)
            (colL2Norm_nonneg _) (mul_nonneg (rowL2Norm_nonneg _) (rowL2Norm_nonneg _))
      _ = gamma2 M * gamma2 N := by rw [← hUV₁, ← hUV₂]; ring
  · by_cases hm : IsEmpty m
    · rw [show M = 0 by ext i; exact hm.elim i, _root_.Matrix.zero_kronecker, gamma2_zero,
        zero_mul]; exact gamma2_nonneg _
    by_cases hn : IsEmpty n
    · rw [show M = 0 by ext _ j; exact hn.elim j, _root_.Matrix.zero_kronecker, gamma2_zero,
        zero_mul]; exact gamma2_nonneg _
    by_cases hm' : IsEmpty m'
    · rw [show N = 0 by ext i; exact hm'.elim i, _root_.Matrix.kronecker_zero, gamma2_zero,
        mul_zero]; exact gamma2_nonneg _
    by_cases hn' : IsEmpty n'
    · rw [show N = 0 by ext _ j; exact hn'.elim j, _root_.Matrix.kronecker_zero, gamma2_zero,
        mul_zero]; exact gamma2_nonneg _
    have : Nonempty m := not_isEmpty_iff.mp hm
    have : Nonempty n := not_isEmpty_iff.mp hn
    have : Nonempty m' := not_isEmpty_iff.mp hm'
    have : Nonempty n' := not_isEmpty_iff.mp hn'
    obtain ⟨u₁, v₁, hu₁, hv₁, hM⟩ := exists_unit_traceNorm_hadamard_eq_gamma2 M
    obtain ⟨u₂, v₂, hu₂, hv₂, hN⟩ := exists_unit_traceNorm_hadamard_eq_gamma2 N
    let u : m × m' → ℝ := fun p ↦ u₁ p.1 * u₂ p.2
    let v : n × n' → ℝ := fun q ↦ v₁ q.1 * v₂ q.2
    have hu : ∑ p, u p ^ 2 ≤ 1 := by
      have heq : (∑ p : m × m', u p ^ 2) = (∑ i, u₁ i ^ 2) * (∑ i', u₂ i' ^ 2) := by
        simp only [u, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, hu₁, hu₂, mul_one]
    have hv : ∑ q, v q ^ 2 ≤ 1 := by
      have heq : (∑ q : n × n', v q ^ 2) = (∑ j, v₁ j ^ 2) * (∑ j', v₂ j' ^ 2) := by
        simp only [v, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, hv₁, hv₂, mul_one]
    have hhad : hadamard (M ⊗ₖ N) (_root_.Matrix.vecMulVec u v) =
        hadamard M (_root_.Matrix.vecMulVec u₁ v₁) ⊗ₖ
          hadamard N (_root_.Matrix.vecMulVec u₂ v₂) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [u, v, _root_.Matrix.vecMulVec_apply]; ring
    calc gamma2 M * gamma2 N
        = traceNorm (hadamard (M ⊗ₖ N) (_root_.Matrix.vecMulVec u v)) := by
          rw [hhad, traceNorm_kronecker, ← hM, ← hN]
      _ ≤ gamma2 (M ⊗ₖ N) := traceNorm_hadamard_vecMulVec_le_gamma2 (M ⊗ₖ N) hu hv

/-- Schur product submultiplicativity: `gamma2 (hadamard M N) ≤ gamma2 M * gamma2 N`. -/
theorem gamma2_hadamard_le [Fintype m] [Fintype n] (M N : _root_.Matrix m n ℝ) :
    gamma2 (hadamard M N) ≤ gamma2 M * gamma2 N := by
  rw [hadamard_eq_kronecker_submatrix, ← gamma2_kronecker]
  exact gamma2_submatrix_le (M ⊗ₖ N) (fun i ↦ (i, i)) (fun j ↦ (j, j))

/-- A real matrix `M` is *blocky* (a blow-up of a partial permutation matrix) if it is the
`{0, 1}`-indicator of a finite union of pairwise row-disjoint and pairwise column-disjoint
combinatorial rectangles `A r × B r`. -/
def IsBlocky (M : _root_.Matrix m n ℝ) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Set m) (B : Fin k → Set n),
    Pairwise (fun r s ↦ Disjoint (A r) (A s)) ∧
    Pairwise (fun r s ↦ Disjoint (B r) (B s)) ∧
    ∀ i j, (M i j = 1 ∧ ∃ r, i ∈ A r ∧ j ∈ B r) ∨
      (M i j = 0 ∧ ¬ ∃ r, i ∈ A r ∧ j ∈ B r)

/-- Every blocky matrix satisfies `gamma2 M ≤ 1`. -/
theorem IsBlocky.gamma2_le_one [Fintype m] [Fintype n]
    {M : _root_.Matrix m n ℝ} (hM : IsBlocky M) : gamma2 M ≤ 1 := by
  classical
  obtain ⟨k, A, B, hA, hB, hentry⟩ := hM
  let U : _root_.Matrix m (Fin k) ℝ := _root_.Matrix.of fun i r ↦ if i ∈ A r then 1 else 0
  let V : _root_.Matrix (Fin k) n ℝ := _root_.Matrix.of fun r j ↦ if j ∈ B r then 1 else 0
  have hfac : M = U * V := by
    ext i j
    simp only [_root_.Matrix.mul_apply, U, V, _root_.Matrix.of_apply]
    rcases hentry i j with ⟨h1, r, hir, hjr⟩ | ⟨h0, hnone⟩
    · rw [h1, Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r) h)]
      · simp [hir, hjr]
      · simp [Set.disjoint_left.mp (hA hsr.symm) hir]
    · rw [h0]
      exact (Finset.sum_eq_zero fun r _ ↦ by
        by_cases hir : i ∈ A r <;> by_cases hjr : j ∈ B r
        · exact absurd ⟨r, hir, hjr⟩ hnone
        · simp [hjr]
        · simp [hir]
        · simp [hir]).symm
  have hU : rowL2Norm U ≤ 1 := (rowL2Norm_le_iff zero_le_one).mpr fun i ↦ by
    suffices ∑ r : Fin k, U i r ^ 2 ≤ 1 by simpa using Real.sqrt_le_sqrt this
    by_cases hex : ∃ r, i ∈ A r
    · obtain ⟨r, hr⟩ := hex
      rw [Finset.sum_eq_single r
        (fun s _ hsr ↦ by simp [U, Set.disjoint_left.mp (hA hsr.symm) hr])
        (fun h ↦ absurd (Finset.mem_univ r) h)]
      simp [U, hr]
    · push Not at hex; simp [U, hex]
  have hV : colL2Norm V ≤ 1 := (colL2Norm_le_iff zero_le_one).mpr fun j ↦ by
    suffices ∑ r : Fin k, V r j ^ 2 ≤ 1 by simpa using Real.sqrt_le_sqrt this
    by_cases hex : ∃ r, j ∈ B r
    · obtain ⟨r, hr⟩ := hex
      rw [Finset.sum_eq_single r
        (fun s _ hsr ↦ by simp [V, Set.disjoint_left.mp (hB hsr.symm) hr])
        (fun h ↦ absurd (Finset.mem_univ r) h)]
      simp [V, hr]
    · push Not at hex; simp [V, hex]
  calc gamma2 M ≤ rowL2Norm U * colL2Norm V := gamma2_le_of_factorization U V hfac
    _ ≤ 1 * 1 := mul_le_mul hU hV (colL2Norm_nonneg V) zero_le_one
    _ = 1 := one_mul 1

/-- A nonzero `{0, 1}`-valued matrix satisfies `gamma2 M = 1` if and only if it is blocky. -/
theorem gamma2_eq_one_iff_isBlocky [Fintype m] [Fintype n]
    {M : _root_.Matrix m n ℝ} (hbool : ∀ i j, M i j = 0 ∨ M i j = 1) (hne : M ≠ 0) :
    gamma2 M = 1 ↔ IsBlocky M := by
  refine ⟨fun h1 ↦ ?_, fun hB ↦
    le_antisymm hB.gamma2_le_one (one_le_gamma2_of_boolean_ne_zero hbool hne)⟩
  classical
  obtain ⟨d, U, V, hM, hU, hV, _⟩ := exists_factorization_eq_gamma2 M
  rw [h1, Real.sqrt_one] at hU hV
  let u : m → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun r ↦ U i r)
  let v : n → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (fun r ↦ V r j)
  have hu_le : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
    simpa [u, EuclideanSpace.norm_eq] using (sqrt_sum_row_sq_le_rowL2Norm U i).trans hU
  have hv_le : ∀ j, ‖v j‖ ≤ 1 := fun j ↦ by
    simpa [v, EuclideanSpace.norm_eq] using (sqrt_sum_col_sq_le_colL2Norm V j).trans hV
  have hinner : ∀ i j, inner ℝ (u i) (v j) = M i j := fun i j ↦ by
    rw [hM, _root_.Matrix.mul_apply]; simp [u, v, PiLp.inner_apply, mul_comm]
  have heq_of_one : ∀ i j, M i j = 1 → u i = v j ∧ ‖u i‖ = 1 := by
    intro i j hij
    have hnorm : ‖u i - v j‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hinner i j, hij]
      nlinarith [hu_le i, hv_le j, norm_nonneg (u i), norm_nonneg (v j)]
    have hsub : u i = v j :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, show inner ℝ (u i) (u i) = inner ℝ (u i) (v j) by rw [hsub],
        hinner i j, hij]
    exact ⟨hsub, by nlinarith [norm_nonneg (u i)]⟩
  let S : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.filter fun i : m ↦ ∃ j : n, M i j = 1).image u
  let e : Fin S.card ≃ S := (Fintype.equivOfCardEq (by simp)).symm
  refine ⟨S.card, fun r ↦ {i | u i = (e r).1}, fun r ↦ {j | v j = (e r).1},
    fun r s hrs ↦ Set.disjoint_left.mpr fun _ hir his ↦
      hrs (e.injective (Subtype.ext (hir.symm.trans his))),
    fun r s hrs ↦ Set.disjoint_left.mpr fun _ hjr hjs ↦
      hrs (e.injective (Subtype.ext (hjr.symm.trans hjs))), ?_⟩
  intro i j
  rcases hbool i j with hij | hij
  · right; refine ⟨hij, ?_⟩
    rintro ⟨r, hir, hjr⟩
    obtain ⟨i₀, hi₀, hui₀⟩ := Finset.mem_image.mp (e r).2
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi₀).2
    have hn1 : ‖(e r).1‖ = 1 := hui₀ ▸ (heq_of_one i₀ j₀ hj₀).2
    have hM1 : M i j = 1 := by
      rw [← hinner i j, hir, hjr, real_inner_self_eq_norm_sq, hn1, one_pow]
    linarith
  · left
    obtain ⟨huv, _⟩ := heq_of_one i j hij
    have hmem : u i ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij⟩, rfl⟩
    exact ⟨hij, e.symm ⟨u i, hmem⟩, by simp, by simp [huv.symm]⟩

/-- Linial--Shraibman rank bound: if every entry of `M` satisfies `|M i j| ≤ 1`, then
`gamma2 M ≤ √(M.rank)`. -/
theorem gamma2_le_sqrt_rank_of_abs_le_one [Fintype m] [Fintype n]
    {M : _root_.Matrix m n ℝ} (hM : ∀ i j, |M i j| ≤ 1) :
    gamma2 M ≤ √(M.rank : ℝ) := by
  classical
  let F := LinearMap.range M.mulVecLin
  let r := Module.finrank ℝ F
  let E := EuclideanSpace ℝ (Fin r)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [E, r]
  obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ) (E := E) (F := F) hdim
  let colF : n → F := fun j ↦
    ⟨fun i ↦ M i j, Pi.single j 1, by
      ext i; simp [_root_.Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hcol_norm : ∀ j, ‖colF j‖ ≤ 1 := fun j ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hM i j
  let v : n → E := fun j ↦ T.symm (colF j)
  have hv_norm : ∀ j, ‖v j‖ ≤ √(r : ℝ) := fun j ↦ by
    have hop := (T.symm : F →L[ℝ] E).le_opNorm (colF j)
    refine hop.trans ?_
    calc ‖(T.symm : F →L[ℝ] E)‖ * ‖colF j‖
        ≤ √(Module.finrank ℝ E : ℝ) * 1 :=
          mul_le_mul hT.norm_symm_le_sqrt_finrank (hcol_norm j)
            (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = √(r : ℝ) := by simp [E]
  let φ : m → StrongDual ℝ E := fun i ↦
    ((ContinuousLinearMap.proj i : (m → ℝ) →L[ℝ] ℝ).comp F.subtypeL).comp (T : E →L[ℝ] F)
  let u : m → E := fun i ↦ (InnerProductSpace.toDual ℝ E).symm (φ i)
  have hu_norm : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hTx : ‖(T x : m → ℝ)‖ ≤ ‖x‖ := by
      have hop : ‖T x‖ ≤ ‖(T : E →L[ℝ] F)‖ * ‖x‖ := (T : E →L[ℝ] F).le_opNorm x
      exact hop.trans ((mul_le_mul_of_nonneg_right hT.norm_le_one (norm_nonneg x)).trans_eq
        (one_mul _))
    simpa [φ] using (norm_le_pi_norm (T x : m → ℝ) i).trans hTx
  let U : _root_.Matrix m (Fin r) ℝ := _root_.Matrix.of fun i s ↦ u i s
  let V : _root_.Matrix (Fin r) n ℝ := _root_.Matrix.of fun s j ↦ v j s
  have hfac : M = U * V := by
    ext i j
    have h1 : inner ℝ (u i) (v j) = M i j := by
      rw [show inner ℝ (u i) (v j) = φ i (v j) from InnerProductSpace.toDual_symm_apply]
      simp [φ, v, colF]
    rw [← h1, _root_.Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [U, V, _root_.Matrix.of_apply, RCLike.inner_apply, conj_trivial]; ring
  have hU : rowL2Norm U ≤ 1 := (rowL2Norm_le_iff zero_le_one).mpr fun i ↦ by
    have hi := hu_norm i
    rw [EuclideanSpace.norm_eq] at hi
    simpa [U, Real.norm_eq_abs, sq_abs] using hi
  have hV : colL2Norm V ≤ √(r : ℝ) := (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦ by
    have hj := hv_norm j
    rw [EuclideanSpace.norm_eq] at hj
    simpa [V, Real.norm_eq_abs, sq_abs] using hj
  calc gamma2 M ≤ rowL2Norm U * colL2Norm V := gamma2_le_of_factorization U V hfac
    _ ≤ 1 * √(r : ℝ) := mul_le_mul hU hV (colL2Norm_nonneg V) zero_le_one
    _ = √(M.rank : ℝ) := one_mul _

/-- Linial--Shraibman rank bound for `{0, 1}`-valued matrices: `gamma2 M ≤ √(M.rank)`. -/
theorem gamma2_le_sqrt_rank_of_boolean [Fintype m] [Fintype n]
    {M : _root_.Matrix m n ℝ} (hbool : ∀ i j, M i j = 0 ∨ M i j = 1) :
    gamma2 M ≤ √(M.rank : ℝ) :=
  gamma2_le_sqrt_rank_of_abs_le_one fun i j ↦ by rcases hbool i j with h | h <;> simp [h]

private theorem markov_filter_card_ge {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) {ε S₀ τ : ℝ} (hε0 : 0 ≤ ε)
    (hfs : ∑ x, f x ≤ S₀) (hτ0 : 0 ≤ τ) (hτ : ε * (Fintype.card ι : ℝ) * τ = S₀) :
    (1 - ε) * (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter fun x ↦ f x ≤ τ).card : ℝ) := by
  classical
  by_cases hτz : τ = 0
  · have hall : (Finset.univ.filter fun x : ι ↦ f x ≤ τ) = Finset.univ :=
      Finset.filter_eq_self.mpr fun x _ ↦ by
        have hS0 : S₀ = 0 := by rw [← hτ, hτz, mul_zero]
        rw [hτz]
        exact (Finset.single_le_sum (f := f) (fun y _ ↦ hf y) (Finset.mem_univ x)).trans
          (hS0 ▸ hfs)
    rw [hall, Finset.card_univ]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · have hτp : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    set S := Finset.univ.filter fun x : ι ↦ f x ≤ τ
    have hsum_card : (S.card : ℝ) + ((Sᶜ : Finset ι).card : ℝ) = Fintype.card ι := by
      exact_mod_cast Finset.card_add_card_compl S
    have hbad : ((Sᶜ : Finset ι).card : ℝ) * τ ≤ ε * (Fintype.card ι : ℝ) * τ := by
      rw [hτ]
      have hstep : ((Sᶜ : Finset ι).card : ℝ) * τ ≤ ∑ x ∈ Sᶜ, f x := by
        simpa using Finset.card_nsmul_le_sum Sᶜ f τ fun x hx ↦
          le_of_not_ge (by simpa [S] using hx)
      exact hstep.trans ((Finset.sum_le_univ_sum_of_nonneg hf).trans hfs)
    linarith [le_of_mul_le_mul_right hbad hτp]

/-- Submatrix extraction from bounded normalized trace norm: if
`traceNorm M ≤ γ * √(card m * card n)` with `0 ≤ γ`, then for every `ε > 0`, there exist row and
column subsets `A` and `B` with `(1 - ε) * card m ≤ A.card`, `(1 - ε) * card n ≤ B.card`, and
`gamma2 (M.submatrix Subtype.val Subtype.val) ≤ γ / ε`. -/
theorem exists_submatrix_gamma2_le_of_traceNorm_le [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε0 : 0 < ε)
    (htr : traceNorm M ≤ γ * √((Fintype.card m : ℝ) * Fintype.card n)) :
    ∃ (A : Finset m) (B : Finset n),
      (1 - ε) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (1 - ε) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      gamma2 (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤ γ / ε := by
  classical
  by_cases hm0 : Fintype.card m = 0
  · refine ⟨∅, Finset.univ, by simp [hm0], ?_, ?_⟩
    · simp only [Finset.card_univ]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    · rw [show M.submatrix (fun i : (∅ : Finset m) ↦ i.1)
        (fun j : (Finset.univ : Finset n) ↦ j.1) = 0 by
          ext i; exact (Finset.notMem_empty _ i.2).elim, gamma2_zero]
      exact div_nonneg hγ hε0.le
  by_cases hn0 : Fintype.card n = 0
  · refine ⟨Finset.univ, ∅, ?_, by simp [hn0], ?_⟩
    · simp only [Finset.card_univ]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
    · rw [show M.submatrix (fun i : (Finset.univ : Finset m) ↦ i.1)
        (fun j : (∅ : Finset n) ↦ j.1) = 0 by
          ext _ j; exact (Finset.notMem_empty _ j.2).elim, gamma2_zero]
      exact div_nonneg hγ hε0.le
  have hmp : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hnp : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  obtain ⟨v, w, σ, hv, hw, hσ, hsum, hM⟩ := exists_orthonormal_svd M
  let U : _root_.Matrix m (Fin (min (Fintype.card n) (Fintype.card m))) ℝ :=
    _root_.Matrix.of fun i s ↦ √(σ s) * w s i
  let V : _root_.Matrix (Fin (min (Fintype.card n) (Fintype.card m))) n ℝ :=
    _root_.Matrix.of fun s j ↦ √(σ s) * v s j
  have hfac : M = U * V := by
    ext i j; rw [hM i j, _root_.Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hss := Real.mul_self_sqrt (hσ s)
    simp only [U, V, _root_.Matrix.of_apply]
    linear_combination -(w s i * v s j) * hss
  have hUF : (∑ i, ∑ s, U i s ^ 2) = traceNorm M := by
    rw [Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw1 : (∑ i, w s i ^ 2) = 1 := by
      have h1 := hw.1 s
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [show (∑ i, U i s ^ 2) = σ s * ∑ i, w s i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [U, _root_.Matrix.of_apply, mul_pow, Real.sq_sqrt (hσ s)], hw1, mul_one]
  have hVF : (∑ j, ∑ s, V s j ^ 2) = traceNorm M := by
    rw [Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hv1 : (∑ j, v s j ^ 2) = 1 := by
      have h1 := hv.1 s
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [show (∑ j, V s j ^ 2) = σ s * ∑ j, v s j ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [V, _root_.Matrix.of_apply, mul_pow, Real.sq_sqrt (hσ s)], hv1, mul_one]
  let τU : ℝ := (γ / ε) * √((Fintype.card n : ℝ) / Fintype.card m)
  let τV : ℝ := (γ / ε) * √((Fintype.card m : ℝ) / Fintype.card n)
  let A : Finset m := Finset.univ.filter fun i ↦ ∑ s, U i s ^ 2 ≤ τU
  let B : Finset n := Finset.univ.filter fun j ↦ ∑ s, V s j ^ 2 ≤ τV
  have hτU_eq : ε * (Fintype.card m : ℝ) * τU = γ * √((Fintype.card m : ℝ) * Fintype.card n) := by
    have hms : √(Fintype.card m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmp).ne'
    have hdiv : (Fintype.card m : ℝ) * √(Fintype.card n : ℝ) / √(Fintype.card m : ℝ) =
        √((Fintype.card m : ℝ) * Fintype.card n) :=
      (div_eq_iff hms).mpr (by rw [Real.sqrt_mul hmp.le, mul_right_comm, Real.mul_self_sqrt hmp.le])
    calc ε * (Fintype.card m : ℝ) * τU
        = (ε * (γ / ε)) *
            ((Fintype.card m : ℝ) * √(Fintype.card n : ℝ) / √(Fintype.card m : ℝ)) := by
          simp only [τU, Real.sqrt_div hnp.le]; ring
      _ = γ * √((Fintype.card m : ℝ) * Fintype.card n) := by rw [mul_div_cancel₀ _ hε0.ne', hdiv]
  have hτV_eq : ε * (Fintype.card n : ℝ) * τV = γ * √((Fintype.card m : ℝ) * Fintype.card n) := by
    have hns : √(Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
    have hdiv : (Fintype.card n : ℝ) * √(Fintype.card m : ℝ) / √(Fintype.card n : ℝ) =
        √((Fintype.card m : ℝ) * Fintype.card n) :=
      (div_eq_iff hns).mpr
        (by rw [Real.sqrt_mul hmp.le, mul_assoc, Real.mul_self_sqrt hnp.le, mul_comm])
    calc ε * (Fintype.card n : ℝ) * τV
        = (ε * (γ / ε)) *
            ((Fintype.card n : ℝ) * √(Fintype.card m : ℝ) / √(Fintype.card n : ℝ)) := by
          simp only [τV, Real.sqrt_div hmp.le]; ring
      _ = γ * √((Fintype.card m : ℝ) * Fintype.card n) := by rw [mul_div_cancel₀ _ hε0.ne', hdiv]
  refine ⟨A, B,
    markov_filter_card_ge _ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hε0.le
      (hUF.le.trans htr) (by positivity) hτU_eq,
    markov_filter_card_ge _ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hε0.le
      (hVF.le.trans htr) (by positivity) hτV_eq, ?_⟩
  let U' := U.submatrix (fun i : A ↦ i.1) id
  let V' := V.submatrix id (fun j : B ↦ j.1)
  have hU' : rowL2Norm U' ≤ √τU := (rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun i ↦
    Real.sqrt_le_sqrt (Finset.mem_filter.mp i.2).2
  have hV' : colL2Norm V' ≤ √τV := (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦
    Real.sqrt_le_sqrt (Finset.mem_filter.mp j.2).2
  have hτprod : √τU * √τV = γ / ε := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ τU)]
    have h1 : √((Fintype.card n : ℝ) / Fintype.card m) *
        √((Fintype.card m : ℝ) / Fintype.card n) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hnp.le hmp.le), div_mul_div_cancel₀ hmp.ne',
        div_self hnp.ne', Real.sqrt_one]
    rw [show τU * τV = (γ / ε) ^ 2 by
      calc τU * τV = (γ / ε) ^ 2 * (√((Fintype.card n : ℝ) / Fintype.card m) *
            √((Fintype.card m : ℝ) / Fintype.card n)) := by simp only [τU, τV]; ring
        _ = (γ / ε) ^ 2 := by rw [h1, mul_one],
      Real.sqrt_sq (div_nonneg hγ hε0.le)]
  calc gamma2 (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1))
      ≤ rowL2Norm U' * colL2Norm V' :=
        gamma2_le_of_factorization U' V' (by rw [hfac]; ext i j; simp [U', V',
          _root_.Matrix.mul_apply])
    _ ≤ √τU * √τV := mul_le_mul hU' hV' (colL2Norm_nonneg V') (Real.sqrt_nonneg _)
    _ = γ / ε := hτprod

/-- The dual factorization norm `gamma2Dual N` ($\gamma_2^*(N)$) of a finite real matrix `N`,
defined as the supremum of `|∑ i, ∑ j, N i j * ⟪x i, y j⟫|` over all Euclidean dimensions `d`
and all unit-ball vector families `x : m → ℝ^d`, `y : n → ℝ^d`. -/
noncomputable def gamma2Dual [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {s : ℝ |
    ∃ (d : ℕ) (x : m → EuclideanSpace ℝ (Fin d)) (y : n → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖x i‖ ≤ 1) ∧ (∀ j, ‖y j‖ ≤ 1) ∧
      s = |∑ i, ∑ j, N i j * inner ℝ (x i) (y j)|})

private theorem gamma2DualSet_bddAbove [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    BddAbove (insert (0 : ℝ) {s : ℝ |
      ∃ (d : ℕ) (x : m → EuclideanSpace ℝ (Fin d)) (y : n → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖x i‖ ≤ 1) ∧ (∀ j, ‖y j‖ ≤ 1) ∧
        s = |∑ i, ∑ j, N i j * inner ℝ (x i) (y j)|}) := by
  refine ⟨∑ i, ∑ j, |N i j|, ?_⟩
  rintro s (rfl | ⟨d, x, y, hx, hy, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    have hxy : |inner ℝ (x i) (y j)| ≤ 1 :=
      (abs_real_inner_le_norm (x i) (y j)).trans
        (by simpa using mul_le_mul (hx i) (hy j) (norm_nonneg _) zero_le_one)
    simpa using mul_le_mul_of_nonneg_left hxy (abs_nonneg (N i j))

/-- The dual factorization norm `gamma2Dual N` is nonnegative. -/
theorem gamma2Dual_nonneg [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    0 ≤ gamma2Dual N :=
  le_csSup (gamma2DualSet_bddAbove N) (Set.mem_insert 0 _)

/-- Lower bound on `gamma2Dual N` from any pair of unit-ball vector families. -/
theorem abs_sum_inner_le_gamma2Dual [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ)
    {d : ℕ} {x : m → EuclideanSpace ℝ (Fin d)} {y : n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, N i j * inner ℝ (x i) (y j)| ≤ gamma2Dual N :=
  le_csSup (gamma2DualSet_bddAbove N) (Set.mem_insert_of_mem _ ⟨d, x, y, hx, hy, rfl⟩)

/-- Upper-bound characterization of `gamma2Dual N` for nonnegative thresholds. -/
theorem gamma2Dual_le_iff [Fintype m] [Fintype n] {N : _root_.Matrix m n ℝ} {C : ℝ}
    (hC : 0 ≤ C) :
    gamma2Dual N ≤ C ↔
      ∀ (d : ℕ) (x : m → EuclideanSpace ℝ (Fin d)) (y : n → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖x i‖ ≤ 1) → (∀ j, ‖y j‖ ≤ 1) →
        |∑ i, ∑ j, N i j * inner ℝ (x i) (y j)| ≤ C := by
  refine ⟨fun h d x y hx hy ↦ (abs_sum_inner_le_gamma2Dual N hx hy).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro s (rfl | ⟨d, x, y, hx, hy, rfl⟩)
  · exact hC
  · exact h d x y hx hy

/-- Frobenius duality pairing `|∑ i, ∑ j, N i j * M i j| ≤ gamma2Dual N * gamma2 M`. -/
theorem abs_sum_mul_le_gamma2Dual_mul_gamma2 [Fintype m] [Fintype n]
    (N M : _root_.Matrix m n ℝ) :
    |∑ i, ∑ j, N i j * M i j| ≤ gamma2Dual N * gamma2 M := by
  by_cases hM0 : gamma2 M = 0
  · rw [gamma2_eq_zero_iff.mp hM0, gamma2_zero]; simp
  · have hMp : 0 < gamma2 M := lt_of_le_of_ne (gamma2_nonneg M) (Ne.symm hM0)
    obtain ⟨d, U, V, hM, hU, hV, _⟩ := exists_factorization_eq_gamma2 M
    have hs : 0 < √(gamma2 M) := Real.sqrt_pos.mpr hMp
    let x : m → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (√(gamma2 M))⁻¹ • WithLp.toLp 2 (fun r ↦ U i r)
    let y : n → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ (√(gamma2 M))⁻¹ • WithLp.toLp 2 (fun r ↦ V r j)
    have hx : ∀ i, ‖x i‖ ≤ 1 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs]
      simpa [EuclideanSpace.norm_eq] using (sqrt_sum_row_sq_le_rowL2Norm U i).trans hU
    have hy : ∀ j, ‖y j‖ ≤ 1 := fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs]
      simpa [EuclideanSpace.norm_eq] using (sqrt_sum_col_sq_le_colL2Norm V j).trans hV
    have hinner : ∀ i j, inner ℝ (x i) (y j) = M i j / gamma2 M := fun i j ↦ by
      have hMij : M i j = ∑ r, U i r * V r j := by
        simpa [_root_.Matrix.mul_apply] using congr_fun (congr_fun hM i) j
      rw [hMij, div_eq_inv_mul, ← Real.mul_self_sqrt hMp.le, mul_inv_rev, mul_assoc,
        Finset.mul_sum]
      simp only [x, y, inner_smul_left, inner_smul_right, conj_trivial, PiLp.inner_apply,
        RCLike.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change (√(gamma2 M))⁻¹ * ((√(gamma2 M))⁻¹ * (V r j * U i r)) =
          (√(gamma2 M))⁻¹ * ((√(gamma2 M))⁻¹ * (U i r * V r j))
        ring
    have hbound := abs_sum_inner_le_gamma2Dual N hx hy
    have hsum_eq : (∑ i, ∑ j, N i j * inner ℝ (x i) (y j)) =
        (∑ i, ∑ j, N i j * M i j) / gamma2 M := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hinner i j, mul_div_assoc]
    rw [hsum_eq, abs_div, abs_of_pos hMp, div_le_iff₀ hMp] at hbound
    exact hbound

/-- Self-pairing lower bound `∑ i, ∑ j, N i j ^ 2 ≤ gamma2Dual N * gamma2 N`. -/
theorem sum_sq_le_gamma2Dual_mul_gamma2 [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    ∑ i, ∑ j, N i j ^ 2 ≤ gamma2Dual N * gamma2 N := by
  have heq : (∑ i, ∑ j, N i j ^ 2) = ∑ i, ∑ j, N i j * N i j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _
  exact heq ▸ (le_abs_self _).trans (abs_sum_mul_le_gamma2Dual_mul_gamma2 N N)

/-- Non-vacuity check: the `3 × 3` identity matrix is blocky, has `γ₂ = 1`, its `9 × 9` Kronecker
square has `γ₂ = 1`, and its dual norm satisfies `gamma2Dual 1 = 3`. -/
example :
    IsBlocky (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) ∧
      gamma2 ((1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ
        (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ)) = 1 ∧
      gamma2Dual (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) = 3 := by
  have h1 : gamma2 (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) = 1 := gamma2_one
  have hbool : ∀ i j : Fin 3,
      (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) i j = 0 ∨
        (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) i j = 1 := fun i j ↦ by
    by_cases h : i = j <;> simp [_root_.Matrix.one_apply, h]
  have hne : (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0
  refine ⟨(gamma2_eq_one_iff_isBlocky hbool hne).mp h1, by rw [gamma2_kronecker, h1, mul_one],
    le_antisymm ?_ ?_⟩
  · rw [gamma2Dual_le_iff (by norm_num)]
    intro d x y hx hy
    have hdiag : (∑ i : Fin 3, ∑ j : Fin 3,
        (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ) i j * inner ℝ (x i) (y j)) =
        ∑ i : Fin 3, inner ℝ (x i) (y i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [_root_.Matrix.one_apply]
    rw [hdiag]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin 3, |inner ℝ (x i) (y i)|
        ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (abs_real_inner_le_norm (x i) (y i)).trans
            ((mul_le_mul (hx i) (hy i) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      _ = 3 := by norm_num
  · have h3 := sum_sq_le_gamma2Dual_mul_gamma2 (1 : _root_.Matrix (Fin 3) (Fin 3) ℝ)
    rw [h1, mul_one] at h3
    refine le_trans ?_ h3
    simp only [Fin.sum_univ_three, Fin.isValue, _root_.Matrix.one_apply]; norm_num

end Matrix
end PaperLib
