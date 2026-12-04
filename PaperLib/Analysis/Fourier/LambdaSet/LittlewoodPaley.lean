module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.SharpDyadic1D
public import PaperLib.Analysis.Fourier.LambdaSet.RudinCharacterization

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# One-Dimensional Continuous Torus Sharp Dyadic Littlewood–Paley and Dyadic Union Assembly

Transfers the uniform discrete sharp dyadic Littlewood–Paley inequalities on `ZMod (2 * L)`
(`ZMod.sharpLittlewoodPaley_lower_bound_1D`, `ZMod.sharpLittlewoodPaley_upper_bound_1D`) via
one-dimensional Riemann sums to continuous trigonometric polynomials on $[0, 1]$ for all
$1 < p < \infty$, and combines the lower bound with Minkowski's inequality in $L^{p/2}([0, 1])$
for $p > 2$ to assemble global one-dimensional $\Lambda(p)$ bounds across dyadic unions, proved
under standard Lean axioms.

## Main declarations

* `PaperLib.LambdaSet.torusDyadicLPLowerConst`,
  `PaperLib.LambdaSet.torusDyadicLPLowerConst_def`,
  `PaperLib.LambdaSet.torusDyadicLPLowerConst_two`,
  `PaperLib.LambdaSet.torusDyadicLPLowerConst_pos`:
  explicit positive continuous torus sharp dyadic Littlewood–Paley lower constant.
* `PaperLib.LambdaSet.torusLpNorm1D_trigPoly1D_biUnion_le`,
  `PaperLib.LambdaSet.rpow_setIntegral_sum_sq_trigPoly1D_le`:
  two-sided continuous torus sharp dyadic Littlewood–Paley bounds on $[0, 1]$ for $1 < p < \infty$.
* `PaperLib.LambdaSet.isLambdaSet1D_iUnion_dyadic_nat`,
  `PaperLib.LambdaSet.isLambdaSet1D_iUnion_dyadic`,
  `PaperLib.LambdaSet.isLambdaSet1D_powers_of_two`:
  dyadic union $\Lambda(p)$ assembly for $p > 2$ and the Hadamard–Zygmund powers-of-two witness
  for all $0 < p < \infty$.
-/

public section

open scoped BigOperators ENNReal ZMod
open MeasureTheory

namespace PaperLib.LambdaSet

/-! ### 1D continuous torus sharp dyadic Littlewood–Paley inequalities & dyadic union assembly -/

section TorusDyadicLittlewoodPaley

/-- Explicit lower-bound constant for the continuous 1D sharp dyadic Littlewood–Paley inequality on
$[0, 1]$ ($1 < p < \infty$), equal to `ZMod.sharpLPLowerConst p` and depending only on $p$. -/
noncomputable def torusDyadicLPLowerConst (p : ℝ) : ℝ :=
  ZMod.sharpLPLowerConst p

theorem torusDyadicLPLowerConst_def (p : ℝ) :
    torusDyadicLPLowerConst p = ZMod.sharpLPLowerConst p := by rfl

@[simp]
theorem torusDyadicLPLowerConst_two : torusDyadicLPLowerConst 2 = 40 :=
  ZMod.sharpLPLowerConst_two

/-- Strict positivity of `torusDyadicLPLowerConst p` for $1 < p < \infty$. -/
theorem torusDyadicLPLowerConst_pos {p : ℝ} (hp : 1 < p) : 0 < torusDyadicLPLowerConst p :=
  ZMod.sharpLPLowerConst_pos hp

private lemma dyadicBlock_pos_of_two_pow_le {L k : ℕ} (hkL : 2 ^ (k + 1) ≤ L) :
    ZMod.dyadicBlock L ((k : ℤ) + 1) = Finset.Icc ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1) - 1) := by
  rw [ZMod.dyadicBlock_eq_Icc_of_pos L (by omega : (0 : ℤ) < (k : ℤ) + 1),
    show ((k : ℤ) + 1).toNat = k + 1 by omega, Nat.add_sub_cancel]
  have hcast : ((2 ^ (k + 1) : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hkL
  push_cast at hcast
  rw [min_eq_left (by omega)]

private lemma mem_activeDyadicIndices_succ_of_two_pow_le {L k : ℕ} (hkL : 2 ^ (k + 1) ≤ L) :
    ((k : ℤ) + 1) ∈ ZMod.activeDyadicIndices L := by
  rw [ZMod.mem_activeDyadicIndices_iff, dyadicBlock_pos_of_two_pow_le hkL]
  have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
  exact ⟨(2 : ℤ) ^ k, Finset.mem_Icc.2 ⟨le_rfl, by rw [pow_succ']; omega⟩⟩

private noncomputable def zmodTrigSynth (L : ℕ) [NeZero (2 * L)] (B : Finset ℤ) (a : ℤ → ℂ) :
    ZMod (2 * L) → ℂ :=
  ((2 * L : ℕ) : ℂ) • 𝓕⁻ (fun ξ : ZMod (2 * L) ↦
    if ZMod.symmRep L ξ ∈ B then a (ZMod.symmRep L ξ) else 0)

private lemma dft_zmodTrigSynth (L : ℕ) [NeZero (2 * L)] (B : Finset ℤ) (a : ℤ → ℂ)
    (ξ : ZMod (2 * L)) :
    𝓕 (zmodTrigSynth L B a) ξ =
      ((2 * L : ℕ) : ℂ) * (if ZMod.symmRep L ξ ∈ B then a (ZMod.symmRep L ξ) else 0) := by
  unfold zmodTrigSynth
  rw [map_smul, ZMod.dft.apply_symm_apply, Pi.smul_apply, smul_eq_mul]

private lemma zmodTrigSynth_apply_natCast {L : ℕ} [NeZero (2 * L)]
    {B : Finset ℤ} (hB : B ⊆ ZMod.symmInterval L) (a : ℤ → ℂ) (m : ℕ) :
    zmodTrigSynth L B a (m : ZMod (2 * L)) =
      trigPoly1D B a ((m : ℝ) / ((2 * L : ℕ) : ℝ)) := by
  unfold zmodTrigSynth
  rw [Pi.smul_apply, ZMod.invDFT_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne (2 * L))), one_smul,
    ← Finset.sum_subset (Finset.subset_univ (B.image (Int.cast : ℤ → ZMod (2 * L))))]
  · rw [Finset.sum_image (fun x hx y hy hxy ↦
      ZMod.intCast_symmInterval_injOn L (hB hx) (hB hy) hxy), trigPoly1D_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ZMod.symmRep_intCast (hB hj), ite_eq_left hj, smul_eq_mul, mul_comm _ (a j)]
    congr 1
    rw [show ZMod.stdAddChar (N := 2 * L) ((j : ZMod (2 * L)) * (m : ZMod (2 * L))) =
      ZMod.stdAddChar (N := 2 * L) (((j * (m : ℤ) : ℤ) : ZMod (2 * L))) by congr 1; push_cast; rfl,
      ← expTwoPiI_div_natCast_eq_stdAddChar (p := 2 * L)]
    congr 1; push_cast; ring
  · intro ξ _ hnot
    have hnotB : ZMod.symmRep L ξ ∉ B := fun hmem ↦
      hnot (Finset.mem_image.2 ⟨ZMod.symmRep L ξ, hmem, ZMod.intCast_symmRep L ξ⟩)
    simp [hnotB]

private lemma dyadic_grid_lp_bounds {p : ℝ} (hp : 1 < p)
    (K : Finset ℕ) (S : ℕ → Finset ℤ)
    (hS : ∀ k ∈ K, ∀ j ∈ S k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ)) (a : ℤ → ℂ) :
    ∀ᶠ L : ℕ in Filter.atTop,
      ((((2 * L : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * L),
          ‖trigPoly1D (K.biUnion S) a (((m : ℕ) : ℝ) / ((2 * L : ℕ) : ℝ))‖ ^ p) ^ (1 / p) ≤
        torusDyadicLPLowerConst p *
          ((((2 * L : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * L),
            (∑ k ∈ K,
              ‖trigPoly1D (S k) a (((m : ℕ) : ℝ) / ((2 * L : ℕ) : ℝ))‖ ^ 2) ^ (p / 2)) ^
            (1 / p))) ∧
      ((((2 * L : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * L),
          (∑ k ∈ K,
            ‖trigPoly1D (S k) a (((m : ℕ) : ℝ) / ((2 * L : ℕ) : ℝ))‖ ^ 2) ^ (p / 2)) ^
          (1 / p) ≤
        ZMod.sharpLPUpperConst p *
          ((((2 * L : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * L),
            ‖trigPoly1D (K.biUnion S) a (((m : ℕ) : ℝ) / ((2 * L : ℕ) : ℝ))‖ ^ p) ^ (1 / p))) := by
  refine Filter.eventually_atTop.2 ⟨1 + K.sup fun k ↦ 2 ^ (k + 1), fun L hL₀ ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hNe : NeZero (2 * L) := ⟨by omega⟩
  have h2L_pos : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * L by omega)
  have hkL : ∀ k ∈ K, 2 ^ (k + 1) ≤ L := fun k hk ↦ by
    have := Finset.le_sup (f := fun k ↦ 2 ^ (k + 1)) hk; omega
  have hSk_sub_block : ∀ k ∈ K, S k ⊆ ZMod.dyadicBlock L ((k : ℤ) + 1) := fun k hk j hj ↦ by
    rw [dyadicBlock_pos_of_two_pow_le (hkL k hk), Finset.mem_Icc]
    have hb := hS k hk j hj; exact ⟨hb.1, by omega⟩
  have hSk_sub_symm : ∀ k ∈ K, S k ⊆ ZMod.symmInterval L := fun k hk ↦
    (hSk_sub_block k hk).trans (ZMod.dyadicBlock_subset_symmInterval L _)
  let A : Finset ℤ := K.biUnion S
  have hA_sub_symm : A ⊆ ZMod.symmInterval L := fun j hj ↦ by
    rcases Finset.mem_biUnion.1 hj with ⟨k, hk, hjS⟩; exact hSk_sub_symm k hk hjS
  let f : ZMod (2 * L) → ℂ := zmodTrigSynth L A a
  have hproj_on : ∀ k ∈ K, ZMod.sharpDyadicProj L ((k : ℤ) + 1) f = zmodTrigSynth L (S k) a := by
    intro k hk; apply ZMod.dft.injective; ext ξ
    rw [ZMod.dft_sharpDyadicProj_apply hL1, dft_zmodTrigSynth, dft_zmodTrigSynth]
    have hiff : ZMod.symmRep L ξ ∈ ZMod.dyadicBlock L ((k : ℤ) + 1) ∧ ZMod.symmRep L ξ ∈ A ↔
        ZMod.symmRep L ξ ∈ S k :=
      ⟨fun ⟨hbl, hmA⟩ ↦ by
        rcases Finset.mem_biUnion.1 hmA with ⟨k', hk', hjS'⟩
        by_cases hkk : k' = k
        · exact hkk ▸ hjS'
        · exact (Finset.disjoint_left.1
            (ZMod.disjoint_dyadicBlock L (by omega : ((k' : ℤ) + 1) ≠ ((k : ℤ) + 1)))
            (hSk_sub_block k' hk' hjS') hbl).elim,
      fun hjS ↦ ⟨hSk_sub_block k hk hjS, Finset.mem_biUnion.2 ⟨k, hk, hjS⟩⟩⟩
    by_cases hm : ZMod.symmRep L ξ ∈ ZMod.dyadicBlock L ((k : ℤ) + 1)
    · by_cases hmA : ZMod.symmRep L ξ ∈ A
      · simp [hm, hmA, hiff.1 ⟨hm, hmA⟩]
      · simp [hm, hmA, show ZMod.symmRep L ξ ∉ S k from fun hs ↦ hmA (hiff.2 hs).2]
    · simp [hm, show ZMod.symmRep L ξ ∉ S k from fun hs ↦ hm (hiff.2 hs).1]
  have hproj_off : ∀ ℓ : ℤ, (∀ k ∈ K, ℓ ≠ (k : ℤ) + 1) → ZMod.sharpDyadicProj L ℓ f = 0 := by
    intro ℓ hℓ; apply ZMod.dft.injective; ext ξ
    rw [ZMod.dft_sharpDyadicProj_apply hL1, map_zero, Pi.zero_apply, dft_zmodTrigSynth]
    by_cases hm : ZMod.symmRep L ξ ∈ ZMod.dyadicBlock L ℓ
    · have hnotA : ZMod.symmRep L ξ ∉ A := fun hmA ↦ by
        rcases Finset.mem_biUnion.1 hmA with ⟨k, hk, hjS⟩
        exact Finset.disjoint_left.1 (ZMod.disjoint_dyadicBlock L (hℓ k hk))
          hm (hSk_sub_block k hk hjS)
      simp [hm, hnotA]
    · simp [hm]
  let idxEmb : ℕ ↪ ℤ := ⟨fun k : ℕ ↦ (k : ℤ) + 1, fun x y h ↦ by dsimp at h; omega⟩
  have hmap_sub : K.map idxEmb ⊆ ZMod.activeDyadicIndices L := fun ℓ hℓ ↦ by
    rcases Finset.mem_map.1 hℓ with ⟨k, hk, rfl⟩
    exact mem_activeDyadicIndices_succ_of_two_pow_le (hkL k hk)
  have hsq_sum : ∀ x : ZMod (2 * L),
      ∑ ℓ ∈ ZMod.activeDyadicIndices L, ‖ZMod.sharpDyadicProj L ℓ f x‖ ^ 2 =
        ∑ k ∈ K, ‖zmodTrigSynth L (S k) a x‖ ^ 2 := fun x ↦ by
    rw [← Finset.sum_subset hmap_sub, Finset.sum_map]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        change ‖ZMod.sharpDyadicProj L ((k : ℤ) + 1) f x‖ ^ 2 = _; rw [hproj_on k hk]
    · intro ℓ _ hnot
      rw [hproj_off ℓ fun k hk heq ↦ hnot (Finset.mem_map.2 ⟨k, hk, heq.symm⟩)]
      simp
  let e : Fin (2 * L) ≃ ZMod (2 * L) :=
    { toFun := fun m ↦ ((m : ℕ) : ZMod (2 * L))
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun m ↦ Fin.ext (ZMod.val_natCast_of_lt m.isLt)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  have hsum_f : ∑ x : ZMod (2 * L), ‖f x‖ ^ p =
      ∑ m : Fin (2 * L), ‖trigPoly1D A a (((m : ℕ) : ℝ) / ((2 * L : ℕ) : ℝ))‖ ^ p :=
    (Fintype.sum_equiv e _ _ fun m ↦ by
      dsimp [e, f]; rw [zmodTrigSynth_apply_natCast hA_sub_symm a (m : ℕ)]).symm
  have hsum_S : ∑ x : ZMod (2 * L),
        (∑ ℓ ∈ ZMod.activeDyadicIndices L, ‖ZMod.sharpDyadicProj L ℓ f x‖ ^ 2) ^ (p / 2) =
      ∑ m : Fin (2 * L), (∑ k ∈ K,
        ‖trigPoly1D (S k) a (((m : ℕ) : ℝ) / ((2 * L : ℕ) : ℝ))‖ ^ 2) ^ (p / 2) :=
    (Fintype.sum_equiv e _ _ fun m ↦ by
      dsimp [e]; rw [hsq_sum]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [zmodTrigSynth_apply_natCast (hSk_sub_symm k hk) a (m : ℕ)]).symm
  have hlow := ZMod.sharpLittlewoodPaley_lower_bound_1D hL1 hp f
  have hup := ZMod.sharpLittlewoodPaley_upper_bound_1D hL1 hp f
  rw [hsum_f, hsum_S] at hlow hup
  have hfac_nn : 0 ≤ (((2 * L : ℕ) : ℝ)⁻¹) ^ (1 / p) :=
    Real.rpow_nonneg (inv_nonneg.2 h2L_pos.le) _
  refine ⟨?_, ?_⟩
  · rw [Real.mul_rpow (inv_nonneg.2 h2L_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      Real.mul_rpow (inv_nonneg.2 h2L_pos.le) (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      torusDyadicLPLowerConst_def]
    exact (mul_le_mul_of_nonneg_left hlow hfac_nn).trans_eq (by ring)
  · rw [Real.mul_rpow (inv_nonneg.2 h2L_pos.le) (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      Real.mul_rpow (inv_nonneg.2 h2L_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact (mul_le_mul_of_nonneg_left hup hfac_nn).trans_eq (by ring)

/-- **1D continuous torus sharp dyadic Littlewood–Paley lower bound** for trigonometric polynomials:
for every $1 < p < \infty$, finite index set $K \subset \mathbb{N}$, dyadic blocks
$S_k \subseteq [2^k, 2^{k+1}) \cap \mathbb{Z}$, and coefficients $a \colon \mathbb{Z} \to
\mathbb{C}$, $\|P_{\bigcup_{k \in K} S_k, a}^{(1)}\|_{L^p([0, 1])}$ is bounded by
`torusDyadicLPLowerConst p` times the $L^p([0, 1])$ norm of the dyadic square function. -/
theorem torusLpNorm1D_trigPoly1D_biUnion_le {p : ℝ} (hp : 1 < p)
    (K : Finset ℕ) (S : ℕ → Finset ℤ)
    (hS : ∀ k ∈ K, ∀ j ∈ S k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ)) (a : ℤ → ℂ) :
    torusLpNorm1D p (trigPoly1D (K.biUnion S) a) ≤
      torusDyadicLPLowerConst p *
        (∫ θ in Set.Icc (0 : ℝ) 1, (∑ k ∈ K, ‖trigPoly1D (S k) a θ‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2L : Filter.Tendsto (fun L : ℕ ↦ 2 * L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun L ↦ by dsimp; omega) Filter.tendsto_id
  have hcont_lhs : Continuous fun θ : ℝ ↦ ‖trigPoly1D (K.biUnion S) a θ‖ ^ p :=
    (continuous_trigPoly1D _ _).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hcont_rhs : Continuous fun θ : ℝ ↦ (∑ k ∈ K, ‖trigPoly1D (S k) a θ‖ ^ 2) ^ (p / 2) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ ∑ k ∈ K, ‖trigPoly1D (S k) a θ‖ ^ 2).rpow_const
      fun _ ↦ Or.inr (by positivity)
  have ht_lhs := ((tendsto_riemannSum_Icc_zero_one _ hcont_lhs).comp h2L).rpow_const
    (p := 1 / p) (Or.inr (one_div_nonneg.2 hp0.le))
  have ht_rhs := (((tendsto_riemannSum_Icc_zero_one _ hcont_rhs).comp h2L).rpow_const
    (p := 1 / p) (Or.inr (one_div_nonneg.2 hp0.le))).const_mul (torusDyadicLPLowerConst p)
  rw [torusLpNorm1D_def]
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
    ((dyadic_grid_lp_bounds hp K S hS a).mono fun _ h ↦ h.1)

/-- **1D continuous torus sharp dyadic Littlewood–Paley upper bound** for trigonometric polynomials:
for every $1 < p < \infty$, finite index set $K \subset \mathbb{N}$, dyadic blocks
$S_k \subseteq [2^k, 2^{k+1}) \cap \mathbb{Z}$, and coefficients $a \colon \mathbb{Z} \to
\mathbb{C}$, the $L^p([0, 1])$ norm of the dyadic square function is bounded by
`ZMod.sharpLPUpperConst p` times $\|P_{\bigcup_{k \in K} S_k, a}^{(1)}\|_{L^p([0, 1])}$. -/
theorem rpow_setIntegral_sum_sq_trigPoly1D_le {p : ℝ} (hp : 1 < p)
    (K : Finset ℕ) (S : ℕ → Finset ℤ)
    (hS : ∀ k ∈ K, ∀ j ∈ S k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ)) (a : ℤ → ℂ) :
    (∫ θ in Set.Icc (0 : ℝ) 1, (∑ k ∈ K, ‖trigPoly1D (S k) a θ‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      ZMod.sharpLPUpperConst p * torusLpNorm1D p (trigPoly1D (K.biUnion S) a) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2L : Filter.Tendsto (fun L : ℕ ↦ 2 * L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun L ↦ by dsimp; omega) Filter.tendsto_id
  have hcont_lhs : Continuous fun θ : ℝ ↦ (∑ k ∈ K, ‖trigPoly1D (S k) a θ‖ ^ 2) ^ (p / 2) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ ∑ k ∈ K, ‖trigPoly1D (S k) a θ‖ ^ 2).rpow_const
      fun _ ↦ Or.inr (by positivity)
  have hcont_rhs : Continuous fun θ : ℝ ↦ ‖trigPoly1D (K.biUnion S) a θ‖ ^ p :=
    (continuous_trigPoly1D _ _).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have ht_lhs := ((tendsto_riemannSum_Icc_zero_one _ hcont_lhs).comp h2L).rpow_const
    (p := 1 / p) (Or.inr (one_div_nonneg.2 hp0.le))
  have ht_rhs := (((tendsto_riemannSum_Icc_zero_one _ hcont_rhs).comp h2L).rpow_const
    (p := 1 / p) (Or.inr (one_div_nonneg.2 hp0.le))).const_mul (ZMod.sharpLPUpperConst p)
  rw [torusLpNorm1D_def]
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
    ((dyadic_grid_lp_bounds hp K S hS a).mono fun _ h ↦ h.2)

/-- **Dyadic union $\Lambda(p)$ assembly theorem** ($p > 2$, indexed by $k \in \mathbb{N}$): if
each finite block $S_k \subseteq [2^k, 2^{k+1}) \cap \mathbb{Z}$ satisfies a uniform $L^p$–$\ell^2$
bound with constant $B \ge 0$, then $\bigcup_{k \in \mathbb{N}} S_k$ is a 1D $\Lambda(p)$ set. -/
theorem isLambdaSet1D_iUnion_dyadic_nat {p : ℝ} (hp : 2 < p) (S : ℕ → Finset ℤ)
    (hS : ∀ k : ℕ, ∀ j ∈ S k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ))
    (hB : ∃ B ≥ 0, ∀ k : ℕ, ∀ a : ℤ → ℂ,
      torusLpNorm1D p (trigPoly1D (S k) a) ≤ B * Real.sqrt (∑ j ∈ S k, ‖a j‖ ^ 2)) :
    IsLambdaSet1D (⋃ k : ℕ, (S k : Set ℤ)) p := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < p / 2 := by linarith
  have hq0 : 0 < p / 2 := by linarith
  rcases hB with ⟨B, hB_nn, hB⟩
  rw [isLambdaSet1D_iff_l2 hp]
  refine ⟨torusDyadicLPLowerConst p * B,
    mul_nonneg (torusDyadicLPLowerConst_pos hp1).le hB_nn, fun A hA a ↦ ?_⟩
  let K : Finset ℕ := Finset.range (A.sup Int.toNat + 1)
  let S' : ℕ → Finset ℤ := fun k ↦ A ∩ S k
  have hA_eq : A = K.biUnion S' := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, S', K]
    refine ⟨fun hjA ↦ ?_, fun ⟨_, _, hjA, _⟩ ↦ hjA⟩
    rcases Set.mem_iUnion.1 (hA (Finset.mem_coe.2 hjA)) with ⟨k, hjSk⟩
    have hjSk' : j ∈ S k := Finset.mem_coe.1 hjSk
    have hk_le : (k : ℤ) ≤ j :=
      (by exact_mod_cast k.lt_two_pow_self.le : (k : ℤ) ≤ (2 ^ k : ℤ)).trans (hS k j hjSk').1
    have hsup : j.toNat ≤ A.sup Int.toNat := Finset.le_sup hjA
    exact ⟨k, by omega, hjA, hjSk'⟩
  have hS'_dyad : ∀ k ∈ K, ∀ j ∈ S' k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ) :=
    fun k _ j hj ↦ hS k j (Finset.mem_inter.1 hj).2
  have hS'_disj : (K : Set ℕ).PairwiseDisjoint S' := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.2 fun j hj₁ hj₂ ↦ by
      have hb₁ := hS k₁ j (Finset.mem_inter.1 hj₁).2
      have hb₂ := hS k₂ j (Finset.mem_inter.1 hj₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (2 ^ (k₁ + 1) : ℤ) ≤ (2 ^ k₂ : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
        omega
      · have : (2 ^ (k₂ + 1) : ℤ) ≤ (2 ^ k₁ : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
        omega
  have hS'_lp : ∀ k : ℕ,
      torusLpNorm1D p (trigPoly1D (S' k) a) ≤ B * Real.sqrt (∑ j ∈ S' k, ‖a j‖ ^ 2) := fun k ↦ by
    let a' : ℤ → ℂ := fun j ↦ if j ∈ S' k then a j else 0
    have hsub : S' k ⊆ S k := Finset.inter_subset_right
    have htrig : trigPoly1D (S k) a' = trigPoly1D (S' k) a := by
      ext θ; rw [trigPoly1D_def, trigPoly1D_def, ← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [a', hj]
      · intro j _ hnot; simp [a', hnot]
    have hsum : ∑ j ∈ S k, ‖a' j‖ ^ 2 = ∑ j ∈ S' k, ‖a j‖ ^ 2 := by
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [a', hj]
      · intro j _ hnot; simp [a', hnot]
    rw [← htrig, ← hsum]; exact hB k a'
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (p / 2)
  have h1q : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq1.le
  have hq_ne0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let g : ℕ → ℝ → ℝ := fun k θ ↦ ‖trigPoly1D (S' k) a θ‖ ^ 2
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦ (continuous_trigPoly1D (S' k) a).norm.pow 2
  have hg_memLp : ∀ k ∈ K, MemLp (g k) q μ₁ := fun k _ ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont k).continuousOn
    exact MemLp.of_bound (hg_cont k).aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Icc hM)
  have hmink := lpNorm_sum_le (s := K) (f := g) (p := q) (μ := μ₁) hg_memLp h1q
  have hsum_cont : Continuous fun θ : ℝ ↦ ∑ k ∈ K, g k θ := by
    have := hg_cont; fun_prop
  have hLHS_lpNorm : lpNorm (∑ k ∈ K, g k) q μ₁ =
      (∫ θ in Set.Icc (0 : ℝ) 1, (∑ k ∈ K, g k θ) ^ (p / 2)) ^ (2 / p) := by
    rw [show (∑ k ∈ K, g k) = fun θ : ℝ ↦ ∑ k ∈ K, g k θ by ext θ; simp,
      lpNorm_eq_integral_norm_rpow_toReal hq_ne0 hq_top hsum_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, inv_div]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
      by rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hRHS_lpNorm : ∀ k : ℕ,
      lpNorm (g k) q μ₁ = (torusLpNorm1D p (trigPoly1D (S' k) a)) ^ 2 := fun k ↦ by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq_ne0 hq_top (hg_cont k).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, inv_div, torusLpNorm1D_def]
    have hint_eq : ∫ θ in Set.Icc (0 : ℝ) 1, ‖g k θ‖ ^ (p / 2) =
        ∫ θ in Set.Icc (0 : ℝ) 1, ‖trigPoly1D (S' k) a θ‖ ^ p :=
      setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hint_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    congr 1; ring
  have hsq_bound : (∫ θ in Set.Icc (0 : ℝ) 1, (∑ k ∈ K, g k θ) ^ (p / 2)) ^ (2 / p) ≤
      B ^ 2 * ∑ j ∈ A, ‖a j‖ ^ 2 := by
    rw [← hLHS_lpNorm]
    refine hmink.trans ?_
    calc ∑ k ∈ K, lpNorm (g k) q μ₁
      _ = ∑ k ∈ K, (torusLpNorm1D p (trigPoly1D (S' k) a)) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ hRHS_lpNorm k
      _ ≤ ∑ k ∈ K, (B * Real.sqrt (∑ j ∈ S' k, ‖a j‖ ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (torusLpNorm1D_nonneg p _) (hS'_lp k) 2
      _ = B ^ 2 * ∑ k ∈ K, ∑ j ∈ S' k, ‖a j‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      _ = B ^ 2 * ∑ j ∈ A, ‖a j‖ ^ 2 := by
          congr 1; rw [hA_eq, Finset.sum_biUnion hS'_disj]
  have hroot : (∫ θ in Set.Icc (0 : ℝ) 1, (∑ k ∈ K, g k θ) ^ (p / 2)) ^ (1 / p) ≤
      B * Real.sqrt (∑ j ∈ A, ‖a j‖ ^ 2) := by
    have hnn_int : 0 ≤ ∫ θ in Set.Icc (0 : ℝ) 1, (∑ k ∈ K, g k θ) ^ (p / 2) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn_int,
      show 2 / p * (1 / 2) = 1 / p by field_simp [hp0.ne'],
      Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB_nn] at hsqrt
  have hlp := torusLpNorm1D_trigPoly1D_biUnion_le hp1 K S' hS'_dyad a
  rw [← hA_eq] at hlp
  exact hlp.trans <| (mul_le_mul_of_nonneg_left hroot
    (torusDyadicLPLowerConst_pos hp1).le).trans_eq (by ring)

/-- **Dyadic union $\Lambda(p)$ assembly theorem** ($p > 2$): if $S \colon \mathbb{N} \to
\mathrm{Finset}\,\mathbb{Z}$ satisfies $2^k \le j < 2^{k+1}$ for all $k \ge 1$ and $j \in S_k$,
and the blocks $S_k$ ($k \ge 1$) satisfy a uniform $L^p$–$\ell^2$ bound, then
$\bigcup_{k \ge 1} S_k$ is a 1D $\Lambda(p)$ set. -/
theorem isLambdaSet1D_iUnion_dyadic {p : ℝ} (hp : 2 < p) (S : ℕ → Finset ℤ)
    (hS : ∀ k ≥ 1, ∀ j ∈ S k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ))
    (hB : ∃ B ≥ 0, ∀ k ≥ 1, ∀ a : ℤ → ℂ,
      torusLpNorm1D p (trigPoly1D (S k) a) ≤ B * Real.sqrt (∑ j ∈ S k, ‖a j‖ ^ 2)) :
    IsLambdaSet1D (⋃ k ∈ Set.Ici 1, (S k : Set ℤ)) p := by
  have hp0 : 0 < p := by linarith
  rcases hB with ⟨B, hB_nn, hB⟩
  let S₀ : ℕ → Finset ℤ := fun k ↦ if 1 ≤ k then S k else ∅
  have hS₀ : ∀ k : ℕ, ∀ j ∈ S₀ k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ) := fun k j hj ↦ by
    by_cases hk : 1 ≤ k
    · simp only [S₀, hk, ↓reduceIte] at hj; exact hS k hk j hj
    · simp [S₀, hk] at hj
  have hB₀ : ∃ B' ≥ 0, ∀ k : ℕ, ∀ a : ℤ → ℂ,
      torusLpNorm1D p (trigPoly1D (S₀ k) a) ≤ B' * Real.sqrt (∑ j ∈ S₀ k, ‖a j‖ ^ 2) :=
    ⟨B, hB_nn, fun k a ↦ by
      by_cases hk : 1 ≤ k
      · simp only [S₀, hk, ↓reduceIte]; exact hB k hk a
      · simp only [S₀, hk, ↓reduceIte, Finset.sum_empty, Real.sqrt_zero, mul_zero]
        rw [show trigPoly1D ∅ a = 0 by ext θ; simp, torusLpNorm1D_zero hp0]⟩
  have hunion : (⋃ k ∈ Set.Ici 1, (S k : Set ℤ)) = ⋃ k : ℕ, (S₀ k : Set ℤ) := by
    ext j; simp only [Set.mem_iUnion, Set.mem_Ici, S₀]
    exact ⟨fun ⟨k, hk, hj⟩ ↦ ⟨k, by simp [hk, hj]⟩, fun ⟨k, hj⟩ ↦ by
      by_cases hk : 1 ≤ k
      · exact ⟨k, hk, by simpa [hk] using hj⟩
      · simp [hk] at hj⟩
  rw [hunion]
  exact isLambdaSet1D_iUnion_dyadic_nat hp S₀ hS₀ hB₀

/-- Classic Hadamard–Zygmund witness: the lacunary set $\{2^k : k \ge 1\} \subset \mathbb{Z}$ is a
1D $\Lambda(p)$ set for every $0 < p < \infty$. -/
theorem isLambdaSet1D_powers_of_two {p : ℝ} (hp : 0 < p) :
    IsLambdaSet1D {n : ℤ | ∃ k ≥ 1, n = 2 ^ k} p := by
  let r : ℝ := max p 3
  have hr2 : 2 < r := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_right p 3)
  have hr0 : 0 < r := by linarith
  let S : ℕ → Finset ℤ := fun k ↦ {(2 ^ k : ℤ)}
  have hS : ∀ k ≥ 1, ∀ j ∈ S k, (2 ^ k : ℤ) ≤ j ∧ j < (2 ^ (k + 1) : ℤ) := fun k _ j hj ↦ by
    rw [Finset.mem_singleton.1 hj]
    have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    exact ⟨le_rfl, by rw [pow_succ']; omega⟩
  have hB : ∃ B ≥ 0, ∀ k ≥ 1, ∀ a : ℤ → ℂ,
      torusLpNorm1D r (trigPoly1D (S k) a) ≤ B * Real.sqrt (∑ j ∈ S k, ‖a j‖ ^ 2) :=
    ⟨1, zero_le_one, fun k _ a ↦ by
      dsimp [S]
      rw [torusLpNorm1D_trigPoly1D_singleton hr0, Finset.sum_singleton,
        Real.sqrt_sq (norm_nonneg _), one_mul]⟩
  have h_union := isLambdaSet1D_iUnion_dyadic hr2 S hS hB
  rw [show (⋃ k ∈ Set.Ici 1, (S k : Set ℤ)) = {n : ℤ | ∃ k ≥ 1, n = 2 ^ k} by ext n; simp [S]]
    at h_union
  exact h_union.mono_exponent hp (le_max_left p 3)

end TorusDyadicLittlewoodPaley

end PaperLib.LambdaSet
