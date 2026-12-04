/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.Doubling
public import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Geometric Distance Chains in Doubling Metric Spaces

This module formalizes the finite geometric distance-chain principle in metric doubling spaces
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): for every doubling
constant $N \ge 1$, growth ratio $L \ge 1$, and chain length $M \ge 1$, there is an explicit
cardinality threshold `Metric.doublingChainConst N L M` ($\bar{K}(N, L, M)$) such that every
$r$-separated subset $E$ ($r > 0$) of an $N$-doubling pseudometric space — and unconditionally
every subset $E$ of an $N$-doubling metric space — of extended cardinality at least
$\bar{K}(N, L, M)$ contains $M$ distinct points $x_0, x_1, \dots, x_{M-1} \in E$ satisfying
$d(x_{i+1}, x_0) \ge L\, d(x_i, x_0)$ for all $1 \le i \le M - 2$.

We also provide contrapositive upper bounds on `Set.encard` for separated sets avoiding
$L$-geometric chains, concrete positive witnesses on finite integer subsets of $\mathbb{R}$, and a
sharpness counterexample on the unit sphere of $\ell^\infty(\mathbb{N}) = (\mathbb{N} \to_b
\mathbb{R})$ showing that metric doubling cannot be dropped.

## Main definitions

* `Metric.doublingChainExponent`: dyadic exponent $k(L) = \mathrm{clog}_2(\lceil 4L \rceil_+ + 1)
  + 1$ satisfying $4L < 2^{k(L)}$.
* `Metric.doublingChainConst`: explicit cardinality threshold $\bar{K}(N, L, M)$ guaranteeing an
  $M$-point $L$-geometric distance chain in an $N$-doubling space.

## Main results

* `Metric.four_mul_lt_two_pow_doublingChainExponent`, `Metric.monotone_doublingChainExponent`,
  `Metric.doublingChainConst_succ_of_two_le`, `Metric.le_doublingChainConst_of_two_le`,
  `Metric.doublingChainConst_mono_left`, `Metric.doublingChainConst_mono_middle`,
  `Metric.doublingChainConst_mono_right`: arithmetic bounds, recurrence, and monotonicity of
  $k(L)$ and $\bar{K}(N, L, M)$.
* `Metric.IsDoublingWith.exists_chain_dist_mul_le_of_isSeparatedBy`,
  `Metric.IsDoublingWith.exists_chain_dist_mul_le`: geometric distance-chain extraction for
  $r$-separated subsets of $N$-doubling pseudometric spaces and arbitrary subsets of $N$-doubling
  metric spaces.
* `Metric.IsDoublingWith.encard_le_doublingChainConst_sub_one_of_isSeparatedBy`,
  `Metric.IsDoublingWith.encard_le_doublingChainConst_sub_one`: contrapositive `Set.encard`
  upper bounds for sets avoiding $L$-geometric chains.
* `Metric.exists_chain_dist_mul_le_natCast_Iio_real`,
  `Metric.exists_chain_two_mul_natCast_Iio_real`,
  `Metric.exists_isSeparatedBy_one_sphere_not_exists_chain_nat_real`,
  `Metric.exists_isSeparatedBy_one_not_exists_chain_two_mul_nat_real`: positive integer-block
  witnesses on $\mathbb{R}$ and infinite-dimensional sharpness counterexamples on
  $\mathbb{N} \to_b \mathbb{R}$.

## References

* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Universitext, Springer, 2001,
  ISBN 0-387-95104-0, doi:10.1007/978-1-4613-0131-8.
* Yu. Burago, M. Gromov, and G. Perelman, "A. D. Alexandrov spaces with curvature bounded below",
  *Russian Math. Surveys* **47** (1992), no. 2, 1–58.
* A. Lytchak and K. Nagano, "Geodesically complete spaces with an upper curvature bound",
  *Geom. Funct. Anal.* **29** (2019), no. 1, 295–342.

## Tags

metric space, doubling space, geometric distance chain, separated set, covering bound
-/

public section

open Set
open scoped BoundedContinuousFunction ENNReal

namespace Metric

/-! ### Dyadic Exponent and Cardinality Threshold -/

section Constants

/-- Dyadic scale exponent `Nat.clog 2 (⌈4 * L⌉₊ + 1) + 1` chosen so that
`4 * L < 2 ^ doublingChainExponent L` for every `L : ℝ`. -/
@[expose] noncomputable def doublingChainExponent (L : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (4 * L) + 1) + 1

/-- Explicit equational unfolding of `Metric.doublingChainExponent`. -/
lemma doublingChainExponent_def (L : ℝ) :
    doublingChainExponent L = Nat.clog 2 (Nat.ceil (4 * L) + 1) + 1 := rfl

/-- `Metric.doublingChainExponent L` is at least `1` for every `L : ℝ`. -/
lemma one_le_doublingChainExponent (L : ℝ) : 1 ≤ doublingChainExponent L := Nat.le_add_left 1 _

/-- `Metric.doublingChainExponent L` is strictly positive for every `L : ℝ`. -/
lemma doublingChainExponent_pos (L : ℝ) : 0 < doublingChainExponent L :=
  one_le_doublingChainExponent L

/-- Whenever `0 < L`, `Metric.doublingChainExponent L` is at least `2`. -/
lemma two_le_doublingChainExponent {L : ℝ} (hL : 0 < L) : 2 ≤ doublingChainExponent L := by
  have hceil : 1 ≤ Nat.ceil (4 * L) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (4 * L) + 1)
  have hclog : 1 ≤ Nat.clog 2 (Nat.ceil (4 * L) + 1) := by
    by_contra hlt
    rw [show Nat.clog 2 (Nat.ceil (4 * L) + 1) = 0 by omega] at hpow
    omega
  rw [doublingChainExponent_def]
  omega

/-- Strict dyadic domination `4 * L < 2 ^ doublingChainExponent L` for all `L : ℝ`. -/
lemma four_mul_lt_two_pow_doublingChainExponent (L : ℝ) :
    4 * L < (2 : ℝ) ^ doublingChainExponent L := by
  have h1 : 4 * L ≤ (Nat.ceil (4 * L) : ℝ) := Nat.le_ceil (4 * L)
  have h2 : (Nat.ceil (4 * L) : ℝ) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3_nat : Nat.ceil (4 * L) + 1 ≤ 2 ^ doublingChainExponent L :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))
  have h3 : ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ doublingChainExponent L := by
    exact_mod_cast h3_nat
  exact (h1.trans_lt h2).trans_le h3

/-- Non-strict dyadic domination `4 * L ≤ 2 ^ doublingChainExponent L` for all `L : ℝ`. -/
lemma four_mul_le_two_pow_doublingChainExponent (L : ℝ) :
    4 * L ≤ (2 : ℝ) ^ doublingChainExponent L :=
  (four_mul_lt_two_pow_doublingChainExponent L).le

/-- `Metric.doublingChainExponent` is monotone on `ℝ`. -/
lemma monotone_doublingChainExponent : Monotone doublingChainExponent := fun _ _ hL ↦
  Nat.add_le_add_right
    (Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.ceil_mono (by linarith)) 1)) 1

/-- Explicit cardinality threshold guaranteeing an `M`-point `L`-geometric distance chain in any
subset of an `N`-doubling space. -/
@[expose] noncomputable def doublingChainConst (N : ℕ) (L : ℝ) (M : ℕ) : ℕ :=
  if M ≤ 1 then M else 2 * (N ^ doublingChainExponent L) ^ (M - 2)

/-- Explicit equational unfolding of `Metric.doublingChainConst`. -/
lemma doublingChainConst_def (N : ℕ) (L : ℝ) (M : ℕ) :
    doublingChainConst N L M =
      if M ≤ 1 then M else 2 * (N ^ doublingChainExponent L) ^ (M - 2) := rfl

/-- `Metric.doublingChainConst` at chain length `0`. -/
@[simp, grind =]
lemma doublingChainConst_zero (N : ℕ) (L : ℝ) : doublingChainConst N L 0 = 0 := rfl

/-- `Metric.doublingChainConst` at chain length `1`. -/
@[simp, grind =]
lemma doublingChainConst_one (N : ℕ) (L : ℝ) : doublingChainConst N L 1 = 1 := rfl

/-- `Metric.doublingChainConst` at chain length `2`. -/
@[simp, grind =]
lemma doublingChainConst_two (N : ℕ) (L : ℝ) : doublingChainConst N L 2 = 2 := by
  simp [doublingChainConst]

/-- Closed-form formula for `Metric.doublingChainConst N L M` whenever `2 ≤ M`. -/
lemma doublingChainConst_of_two_le {N : ℕ} {L : ℝ} {M : ℕ} (hM : 2 ≤ M) :
    doublingChainConst N L M = 2 * (N ^ doublingChainExponent L) ^ (M - 2) := by
  rw [doublingChainConst_def]
  split_ifs with hle
  · omega
  · rfl

/-- Multiplicative step identity for `Metric.doublingChainConst` at chain lengths `M ≥ 2`. -/
lemma doublingChainConst_succ_of_two_le {N : ℕ} {L : ℝ} {M : ℕ} (hM : 2 ≤ M) :
    doublingChainConst N L (M + 1) =
      N ^ doublingChainExponent L * doublingChainConst N L M := by
  rw [doublingChainConst_of_two_le (by omega), doublingChainConst_of_two_le hM]
  have hsub : M + 1 - 2 = (M - 2) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- When `1 ≤ N` and `1 ≤ M`, `Metric.doublingChainConst N L M` is at least `1`. -/
lemma one_le_doublingChainConst {N : ℕ} (hN : 1 ≤ N) (L : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ doublingChainConst N L M := by
  rw [doublingChainConst_def]
  split_ifs with hle
  · omega
  · have hpow : 1 ≤ (N ^ doublingChainExponent L) ^ (M - 2) :=
      Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hN)
    omega

/-- When `1 ≤ N` and `1 ≤ M`, `Metric.doublingChainConst N L M` is strictly positive. -/
lemma doublingChainConst_pos {N : ℕ} (hN : 1 ≤ N) (L : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    0 < doublingChainConst N L M :=
  one_le_doublingChainConst hN L hM

/-- When `1 ≤ N` and `2 ≤ M`, `Metric.doublingChainConst N L M` is at least `2`. -/
lemma two_le_doublingChainConst {N : ℕ} (hN : 1 ≤ N) (L : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    2 ≤ doublingChainConst N L M := by
  rw [doublingChainConst_of_two_le hM]
  have hpow : 1 ≤ (N ^ doublingChainExponent L) ^ (M - 2) :=
    Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hN)
  omega

/-- For any doubling constant `2 ≤ N`, `M ≤ doublingChainConst N L M`. -/
lemma le_doublingChainConst_of_two_le {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (M : ℕ) :
    M ≤ doublingChainConst N L M := by
  by_cases hM : M ≤ 1
  · rw [doublingChainConst_def]
    split_ifs
    exact le_rfl
  · push Not at hM
    rw [doublingChainConst_of_two_le hM]
    have hC : 2 ≤ N ^ doublingChainExponent L :=
      (pow_one 2).symm.le.trans ((Nat.pow_le_pow_left hN 1).trans
        (Nat.pow_le_pow_right (by omega) (one_le_doublingChainExponent L)))
    have hlin : ∀ t : ℕ, t + 2 ≤ 2 * 2 ^ t := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ]; omega
    exact (show M = (M - 2) + 2 by omega).le.trans
      ((hlin (M - 2)).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hC (M - 2))))

/-- Monotonicity of `Metric.doublingChainConst` in the doubling constant `N`. -/
lemma doublingChainConst_mono_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (L : ℝ) (M : ℕ) :
    doublingChainConst N₁ L M ≤ doublingChainConst N₂ L M := by
  rw [doublingChainConst_def, doublingChainConst_def]
  split_ifs
  · exact le_rfl
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_left hN _) _)

/-- Monotonicity of `Metric.doublingChainConst` in the growth ratio `L`. -/
lemma doublingChainConst_mono_middle (N : ℕ) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) (M : ℕ) :
    doublingChainConst N L₁ M ≤ doublingChainConst N L₂ M := by
  rw [doublingChainConst_def, doublingChainConst_def]
  split_ifs
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [zero_pow (doublingChainExponent_pos L₁).ne', zero_pow (doublingChainExponent_pos L₂).ne']
    · exact Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right hN (monotone_doublingChainExponent hL)) _)

/-- Monotonicity of `Metric.doublingChainConst` in the chain length `M` when `1 ≤ N`. -/
lemma doublingChainConst_mono_right {N : ℕ} (hN : 1 ≤ N) (L : ℝ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    doublingChainConst N L M₁ ≤ doublingChainConst N L M₂ := by
  by_cases hM₂ : M₂ ≤ 1
  · rw [doublingChainConst_def, doublingChainConst_def]
    split_ifs with h₁
    · exact hM
    · omega
  · push Not at hM₂
    by_cases hM₁ : M₁ ≤ 1
    · have heq₁ : doublingChainConst N L M₁ = M₁ := by
        rw [doublingChainConst_def]
        split_ifs
        rfl
      exact heq₁.le.trans ((show M₁ ≤ 2 by omega).trans (two_le_doublingChainConst hN L hM₂))
    · push Not at hM₁
      rw [doublingChainConst_of_two_le hM₁, doublingChainConst_of_two_le hM₂]
      exact Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hN) (Nat.sub_le_sub_right hM 2))

end Constants

/-! ### Main Geometric Distance-Chain Theorems -/

section ChainTheorems

/-- Minimal-radius ball selection on a finite set: if `2 ≤ K ≤ F.card` and distinct elements of `F`
lie at positive distance, there exists a center `c ∈ F`, a positive radius `0 < R`, and a subset
`S ⊆ F` contained in `closedBall c R` of cardinality `K ≤ S.card` such that for every center
`a ∈ F` and smaller radius `r < R`, no subset `T ⊆ F` contained in `closedBall a r` can have
cardinality at least `K`. -/
private lemma exists_min_radius_finset_ball {X : Type*} [PseudoMetricSpace X]
    {F : Finset X} (hsep : ∀ a ∈ F, ∀ b ∈ F, dist a b = 0 → a = b) {K : ℕ} (hK : 2 ≤ K)
    (hcard : K ≤ F.card) :
    ∃ (c : X) (R : ℝ) (S : Finset X), c ∈ F ∧ 0 < R ∧ S ⊆ F ∧
      (∀ y ∈ S, y ∈ closedBall c R) ∧ K ≤ S.card ∧
      ∀ a ∈ F, ∀ r < R, ∀ T : Finset X, T ⊆ F →
        (∀ y ∈ T, y ∈ closedBall a r) → T.card < K := by
  classical
  -- Step 1: minimize `dist b a` over pairs `(a, b) ∈ F × F` whose closed ball holds `≥ K` points.
  let B : X → ℝ → Finset X := fun a r ↦ F.filter (· ∈ closedBall a r)
  let P : Finset (X × X) := (F ×ˢ F).filter fun p ↦ K ≤ (B p.1 (dist p.2 p.1)).card
  have hF_ne : F.Nonempty := Finset.card_pos.mp (show 0 < F.card by omega)
  have hP_ne : P.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hF_ne
    obtain ⟨d₀, hd₀, hmax₀⟩ := Finset.exists_max_image F (fun y ↦ dist y c₀) ⟨c₀, hc₀⟩
    have hB_eq : B c₀ (dist d₀ c₀) = F :=
      Finset.filter_eq_self.mpr fun y hy ↦ mem_closedBall.mpr (hmax₀ y hy)
    refine ⟨(c₀, d₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₀, hd₀⟩, ?_⟩⟩
    rwa [hB_eq]
  obtain ⟨⟨cstar, dstar⟩, hp_mem, hp_min⟩ :=
    Finset.exists_min_image P (fun p ↦ dist p.2 p.1) hP_ne
  rcases Finset.mem_filter.mp hp_mem with ⟨hp_prod, hS_card⟩
  rcases Finset.mem_product.mp hp_prod with ⟨hcstar, -⟩
  dsimp only at hcstar hS_card hp_min
  let R := dist dstar cstar
  let S := B cstar R
  change K ≤ S.card at hS_card
  -- Step 2: deduce `0 < R` since `2 ≤ K ≤ S.card` and distinct points of `F` have `dist > 0`.
  have hR_pos : 0 < R := by
    refine lt_of_le_of_ne dist_nonneg fun hR_zero ↦ ?_
    have hS_sub : S ⊆ {cstar} := fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hyF, hy_ball⟩
      rw [mem_closedBall, ← hR_zero] at hy_ball
      exact Finset.mem_singleton.mpr (hsep y hyF cstar hcstar (le_antisymm hy_ball dist_nonneg))
    have hS_le_one : S.card ≤ 1 := (Finset.card_le_card hS_sub).trans (by simp)
    omega
  -- Step 3: verify that no smaller closed ball centered in `F` captures `≥ K` points of `F`.
  refine ⟨cstar, R, S, hcstar, hR_pos, Finset.filter_subset _ _,
    fun y hy ↦ (Finset.mem_filter.mp hy).2, hS_card, fun a ha r hr T hTF hT_ball ↦ ?_⟩
  have hT_sub_B : T ⊆ B a r := fun y hy ↦ Finset.mem_filter.mpr ⟨hTF hy, hT_ball y hy⟩
  suffices hB_lt : (B a r).card < K from (Finset.card_le_card hT_sub_B).trans_lt hB_lt
  by_contra hge
  push Not at hge
  have hBar_ne : (B a r).Nonempty := Finset.card_pos.mp (show 0 < (B a r).card by omega)
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image (B a r) (fun y ↦ dist y a) hBar_ne
  rcases Finset.mem_filter.mp hb_mem with ⟨hbF, hb_ball⟩
  have hsub_B : B a r ⊆ B a (dist b a) := fun y hy ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, mem_closedBall.mpr (hb_max y hy)⟩
  have hab_P : (a, b) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha, hbF⟩, hge.trans (Finset.card_le_card hsub_B)⟩
  linarith [mem_closedBall.mp hb_ball, hp_min (a, b) hab_P]

/-- Pigeonhole ball-refinement step: in an `N`-doubling pseudometric space, if a nonempty finite set
`S ⊆ closedBall c R` (`0 < R`) satisfies `N ^ k * B ≤ S.card`, then some closed ball of radius
`R / 2 ^ k` contains a subset `S' ⊆ S` of cardinality at least `B`. -/
private lemma exists_subball_finset_card_ge {X : Type*} [PseudoMetricSpace X] {N k B : ℕ}
    (hX : IsDoublingWith N X) {c : X} {R : ℝ} (hR : 0 < R) {S : Finset X}
    (hS_ball : ∀ y ∈ S, y ∈ closedBall c R) (hS_pos : 0 < S.card)
    (hcard : N ^ k * B ≤ S.card) :
    ∃ (w : X) (S' : Finset X), S' ⊆ S ∧ (∀ y ∈ S', y ∈ closedBall w (R / (2 : ℝ) ^ k)) ∧
      B ≤ S'.card := by
  classical
  obtain ⟨W, hW_card, hW_cov⟩ := hX.exists_finset_cover_pow k c hR
  let S' : X → Finset X := fun w ↦ S.filter (· ∈ closedBall w (R / (2 : ℝ) ^ k))
  have hS_sub : S ⊆ W.biUnion S' := fun y hy ↦ by
    rcases mem_iUnion₂.mp (hW_cov (hS_ball y hy)) with ⟨w, hwW, hy_w⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_filter.mpr ⟨hy, hy_w⟩⟩
  have hW_ne : W.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hS_pos
    rcases Finset.mem_biUnion.mp (hS_sub hy₀) with ⟨w₀, hw₀, -⟩
    exact ⟨w₀, hw₀⟩
  have hex_w : ∃ w ∈ W, B ≤ (S' w).card := by
    by_contra h_all
    push Not at h_all
    have hcard_lt : S.card < N ^ k * B := calc
      S.card ≤ (W.biUnion S').card := Finset.card_le_card hS_sub
      _ ≤ ∑ w ∈ W, (S' w).card := Finset.card_biUnion_le
      _ < ∑ _w ∈ W, B := Finset.sum_lt_sum_of_nonempty hW_ne fun w hw ↦ h_all w hw
      _ = W.card * B := by simp
      _ ≤ N ^ k * B := Nat.mul_le_mul_right B hW_card
    omega
  obtain ⟨w, -, hw_card⟩ := hex_w
  exact ⟨w, S' w, Finset.filter_subset _ _, fun y hy ↦ (Finset.mem_filter.mp hy).2, hw_card⟩

/-- Finite-set inductive core: in an `N`-doubling pseudometric space (`1 ≤ N`), every finite set
`F` on which `dist a b = 0 → a = b` and `doublingChainConst N L M ≤ F.card` (`1 ≤ L`, `1 ≤ M`)
contains an injective `M`-point chain whose distances to `x 0` grow by at least a factor of `L` at
each step. -/
private lemma exists_chain_of_finset {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (hX : IsDoublingWith N X) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ {F : Finset X},
      (∀ a ∈ F, ∀ b ∈ F, dist a b = 0 → a = b) →
      doublingChainConst N L M ≤ F.card →
      ∃ x : Fin M → X, Function.Injective x ∧ (∀ i, x i ∈ F) ∧
        ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < M),
          L * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
            dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩) := by
  intro M hM
  induction M with
  | zero => omega
  | succ m ih =>
    intro F hsep hcard
    rcases m with _ | _ | m'
    · -- Base case `M = 1`
      rw [doublingChainConst_one] at hcard
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
      exact ⟨fun _ ↦ a, fun _ _ _ ↦ Fin.ext (by omega), fun _ ↦ ha, fun _ _ _ ↦ by omega⟩
    · -- Base case `M = 2`
      rw [doublingChainConst_two] at hcard
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
      refine ⟨fun i ↦ if i.val = 0 then a else b, ?_, ?_, fun _ _ _ ↦ by omega⟩
      · rintro ⟨_ | ⟨_ | i⟩, hi⟩ ⟨_ | ⟨_ | j⟩, hj⟩ hxy <;>
          first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab | omega
      · intro i
        dsimp only
        split_ifs
        · exact ha
        · exact hb
    · -- Inductive step `m = m' + 2 ≥ 2` to `m + 1`
      classical
      -- Step 1: pick a minimal-radius closed ball `closedBall cstar R` capturing `≥ K` points.
      let m := m' + 2
      have hm : 2 ≤ m := Nat.le_add_left 2 m'
      let k := doublingChainExponent L
      let C := N ^ k
      let K := 2 * C ^ (m - 1)
      have hK_ge_two : 2 ≤ K := by
        have hpow : 1 ≤ C ^ (m - 1) := Nat.one_le_pow (m - 1) C (Nat.one_le_pow k N hN)
        dsimp [K]
        omega
      have hcard_K : K ≤ F.card := by
        have hconst : doublingChainConst N L (m + 1) = K :=
          doublingChainConst_of_two_le (by omega)
        rwa [← hconst]
      obtain ⟨cstar, R, S, -, hR_pos, hS_sub_F, hS_ball, hS_card, hmin_lt⟩ :=
        exists_min_radius_finset_ball hsep hK_ge_two hcard_K
      -- Step 2: refine by doubling + pigeonhole into a sub-ball of radius `R / 2 ^ k`.
      have hS_split : N ^ k * (2 * C ^ (m - 2)) ≤ S.card := by
        have hK_eq : K = N ^ k * (2 * C ^ (m - 2)) := by
          dsimp [K, C]
          rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
          ring
        omega
      obtain ⟨w, S', hS'_sub_S, hS'_ball, hw_card⟩ :=
        exists_subball_finset_card_ge hX hR_pos hS_ball (by omega) hS_split
      -- Step 3: apply the induction hypothesis inside `S'` to obtain an `m`-point chain `y`.
      have hS'_sub_F : S' ⊆ F := hS'_sub_S.trans hS_sub_F
      have hsep_S' : ∀ a ∈ S', ∀ b ∈ S', dist a b = 0 → a = b :=
        fun a ha b hb ↦ hsep a (hS'_sub_F ha) b (hS'_sub_F hb)
      have hconst_m : doublingChainConst N L m ≤ S'.card := by
        rwa [doublingChainConst_of_two_le hm]
      obtain ⟨y, hy_inj, hy_mem, hy_chain⟩ := ih (by omega) hsep_S' hconst_m
      -- Step 4: use radius minimality at `x₀ = y 0` and radius `R / 2` to pick `z ∈ S` outside.
      let x₀ := y ⟨0, by omega⟩
      have hx₀_S' : x₀ ∈ S' := hy_mem ⟨0, by omega⟩
      let T : Finset X := S.filter (· ∈ closedBall x₀ (R / 2))
      have hT_lt : T.card < S.card :=
        (hmin_lt x₀ (hS'_sub_F hx₀_S') (R / 2) (half_lt_self hR_pos) T
          ((Finset.filter_subset _ _).trans hS_sub_F)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)).trans_le hS_card
      obtain ⟨z, hzS, hz_notT⟩ :=
        Finset.not_subset.mp (fun hsub ↦ (Finset.card_le_card hsub).not_gt hT_lt)
      have hzF : z ∈ F := hS_sub_F hzS
      have hz_gt : R / 2 < dist z x₀ := by
        by_contra hle
        push Not at hle
        exact hz_notT (Finset.mem_filter.mpr ⟨hzS, mem_closedBall.mpr hle⟩)
      -- Step 5: bound `L * dist (y j) x₀ ≤ R / 2 < dist z x₀` and append `z` to `y`.
      have hy_dist_le : ∀ j : Fin m, L * dist (y j) x₀ ≤ R / 2 := fun j ↦ by
        have htri : dist (y j) x₀ ≤ 2 * (R / (2 : ℝ) ^ k) := by
          have h1 := mem_closedBall.mp (hS'_ball (y j) (hy_mem j))
          have h2 := mem_closedBall.mp (hS'_ball x₀ hx₀_S')
          linarith [dist_triangle_right (y j) x₀ w]
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h4L : 4 * L ≤ (2 : ℝ) ^ k := four_mul_le_two_pow_doublingChainExponent L
        calc L * dist (y j) x₀
          _ ≤ L * (2 * (R / (2 : ℝ) ^ k)) := mul_le_mul_of_nonneg_left htri (by linarith)
          _ = R * (2 * L / (2 : ℝ) ^ k) := by ring
          _ ≤ R * (1 / 2) := mul_le_mul_of_nonneg_left
              ((div_le_iff₀ h2k_pos).mpr (by linarith)) hR_pos.le
          _ = R / 2 := by ring
      have hy_ne_z : ∀ j : Fin m, y j ≠ z := fun j hj_eq ↦ by
        have hdist_le : dist (y j) x₀ ≤ L * dist (y j) x₀ := by
          simpa using mul_le_mul_of_nonneg_right hL (dist_nonneg (x := y j) (y := x₀))
        have hlt : dist (y j) x₀ < dist z x₀ := (hdist_le.trans (hy_dist_le j)).trans_lt hz_gt
        exact lt_irrefl _ (hj_eq ▸ hlt)
      let x : Fin (m + 1) → X := fun i ↦ if h : i.val < m then y ⟨i.val, h⟩ else z
      have hx_lt : ∀ (t : ℕ) (ht : t < m) (ht1 : t < m + 1), x ⟨t, ht1⟩ = y ⟨t, ht⟩ :=
        fun t ht ht1 ↦ by dsimp only [x]; split_ifs; rfl
      refine ⟨x, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [x] at hij
        split_ifs at hij with hi hj hj'
        · exact Fin.ext (congrArg (fun u : Fin m ↦ u.val) (hy_inj hij))
        · exact absurd hij (hy_ne_z ⟨i.val, hi⟩)
        · exact absurd hij.symm (hy_ne_z ⟨j.val, hj'⟩)
        · exact Fin.ext (by omega)
      · intro i
        dsimp only [x]
        split_ifs with hi
        · exact hS'_sub_F (hy_mem ⟨i.val, hi⟩)
        · exact hzF
      · intro i hi1 hi2
        rw [hx_lt 0 (by omega) (by omega), hx_lt i (by omega) (by omega)]
        by_cases hi_succ : i + 1 < m
        · rw [hx_lt (i + 1) hi_succ hi2]
          exact hy_chain i hi1 hi_succ
        · have hx_last : x ⟨i + 1, hi2⟩ = z := by dsimp only [x]; split_ifs; rfl
          have hi_eq : (⟨i, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_last, hi_eq]
          exact (hy_dist_le ⟨m - 1, by omega⟩).trans hz_gt.le

/-- Extract a finite subset `F` of `E` with `K ≤ F.card` whenever `(K : ℕ∞) ≤ E.encard`. -/
private lemma exists_finset_subset_card_ge {X : Type*} {E : Set X} {K : ℕ}
    (hcard : (K : ℕ∞) ≤ E.encard) :
    ∃ F : Finset X, (F : Set X) ⊆ E ∧ K ≤ F.card := by
  by_cases hE_fin : E.Finite
  · refine ⟨hE_fin.toFinset, by simp, ?_⟩
    rwa [hE_fin.encard_eq_coe_toFinset_card, Nat.cast_le] at hcard
  · obtain ⟨F, hFE, hFcard⟩ := Set.Infinite.exists_subset_card_eq hE_fin K
    exact ⟨F, hFE, hFcard.ge⟩

/-- **Geometric distance-chain lemma for separated sets**: if `X` is an `N`-doubling pseudometric
space (`1 ≤ N`), `1 ≤ L`, `1 ≤ M`, and `E ⊆ X` is an `r`-separated subset (`0 < r`) of extended
cardinality at least `doublingChainConst N L M`, then `E` contains `M` distinct points
`x 0, ..., x (M - 1)` such that `L * dist (x i) (x 0) ≤ dist (x (i + 1)) (x 0)` for every index
`1 ≤ i` with `i + 1 < M`. -/
theorem IsDoublingWith.exists_chain_dist_mul_le_of_isSeparatedBy {X : Type*}
    [PseudoMetricSpace X] {N : ℕ} (hX : IsDoublingWith N X) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 0 < r) {E : Set X} (hE : IsSeparatedBy r E)
    (hcard : (doublingChainConst N L M : ℕ∞) ≤ E.encard) :
    ∃ x : Fin M → X, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < M),
        L * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
          dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩) := by
  obtain ⟨F, hFE, hFcard⟩ := exists_finset_subset_card_ge hcard
  have hsep_F : ∀ a ∈ F, ∀ b ∈ F, dist a b = 0 → a = b := fun a ha b hb hdist ↦ by
    by_contra hne
    linarith [hE (hFE ha) (hFE hb) hne]
  obtain ⟨x, hx_inj, hx_mem, hx_chain⟩ := exists_chain_of_finset hX hN hL hM hsep_F hFcard
  exact ⟨x, hx_inj, fun i ↦ hFE (hx_mem i), hx_chain⟩

/-- **Geometric distance-chain lemma in doubling metric spaces**: if `X` is an `N`-doubling metric
space (`1 ≤ N`), `1 ≤ L`, `1 ≤ M`, and `E ⊆ X` has extended cardinality at least
`doublingChainConst N L M`, then `E` contains `M` distinct points `x 0, ..., x (M - 1)` such that
`L * dist (x i) (x 0) ≤ dist (x (i + 1)) (x 0)` for every `1 ≤ i` with `i + 1 < M`. -/
theorem IsDoublingWith.exists_chain_dist_mul_le {X : Type*} [MetricSpace X] {N : ℕ}
    (hX : IsDoublingWith N X) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L) {M : ℕ} (hM : 1 ≤ M)
    {E : Set X} (hcard : (doublingChainConst N L M : ℕ∞) ≤ E.encard) :
    ∃ x : Fin M → X, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < M),
        L * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
          dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩) := by
  obtain ⟨F, hFE, hFcard⟩ := exists_finset_subset_card_ge hcard
  obtain ⟨x, hx_inj, hx_mem, hx_chain⟩ :=
    exists_chain_of_finset hX hN hL hM (fun _ _ _ _ ↦ dist_eq_zero.mp) hFcard
  exact ⟨x, hx_inj, fun i ↦ hFE (hx_mem i), hx_chain⟩

private lemma encard_le_sub_one_of_lt {X : Type*} {E : Set X} {K : ℕ} (hK : 1 ≤ K)
    (hlt : E.encard < (K : ℕ∞)) : E.encard ≤ ((K - 1 : ℕ) : ℕ∞) := by
  have heq : (K : ℕ∞) = ((K - 1 : ℕ) : ℕ∞) + 1 := by norm_cast; omega
  exact Order.le_of_lt_add_one (heq ▸ hlt)

/-- Contrapositive cardinality bound for separated sets: if `X` is an `N`-doubling pseudometric
space (`1 ≤ N`), `1 ≤ L`, `1 ≤ M`, and `E ⊆ X` is an `r`-separated set (`0 < r`) admitting no
injective `M`-point `L`-geometric chain, then `E.encard ≤ doublingChainConst N L M - 1`. -/
theorem IsDoublingWith.encard_le_doublingChainConst_sub_one_of_isSeparatedBy {X : Type*}
    [PseudoMetricSpace X] {N : ℕ} (hX : IsDoublingWith N X) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L)
    {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 0 < r) {E : Set X} (hE : IsSeparatedBy r E)
    (hno : ¬ ∃ x : Fin M → X, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < M),
        L * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
          dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩)) :
    E.encard ≤ ((doublingChainConst N L M - 1 : ℕ) : ℕ∞) := by
  refine encard_le_sub_one_of_lt (one_le_doublingChainConst hN L hM) ?_
  by_contra hge
  push Not at hge
  exact hno (hX.exists_chain_dist_mul_le_of_isSeparatedBy hN hL hM hr hE hge)

/-- Contrapositive cardinality bound in doubling metric spaces: if `X` is `N`-doubling (`1 ≤ N`),
`1 ≤ L`, `1 ≤ M`, and `E ⊆ X` admits no injective `M`-point `L`-geometric chain, then
`E.encard ≤ doublingChainConst N L M - 1`. -/
theorem IsDoublingWith.encard_le_doublingChainConst_sub_one {X : Type*} [MetricSpace X]
    {N : ℕ} (hX : IsDoublingWith N X) (hN : 1 ≤ N) {L : ℝ} (hL : 1 ≤ L) {M : ℕ} (hM : 1 ≤ M)
    {E : Set X}
    (hno : ¬ ∃ x : Fin M → X, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < M),
        L * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
          dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩)) :
    E.encard ≤ ((doublingChainConst N L M - 1 : ℕ) : ℕ∞) := by
  refine encard_le_sub_one_of_lt (one_le_doublingChainConst hN L hM) ?_
  by_contra hge
  push Not at hge
  exact hno (hX.exists_chain_dist_mul_le hN hL hM hge)

end ChainTheorems

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: for every `1 ≤ L` and `1 ≤ M`, the `1`-separated finite integer set
`Nat.cast '' Set.Iio (doublingChainConst 2 L M) ⊆ ℝ` has cardinality `doublingChainConst 2 L M`
and contains `M` distinct integers forming an `L`-geometric distance chain. -/
theorem exists_chain_dist_mul_le_natCast_Iio_real {L : ℝ} (hL : 1 ≤ L) {M : ℕ} (hM : 1 ≤ M) :
    let E : Set ℝ := (Nat.cast : ℕ → ℝ) '' Set.Iio (doublingChainConst 2 L M)
    IsSeparatedBy 1 E ∧ E.encard = doublingChainConst 2 L M ∧
      ∃ x : Fin M → ℝ, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
        ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < M),
          L * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
            dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩) := by
  intro E
  have hsep : IsSeparatedBy 1 E := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (congrArg Nat.cast h)
    have h_int : (1 : ℤ) ≤ |(a : ℤ) - (b : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hab))
    have h_real : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast h_int
    rwa [Real.dist_eq]
  have hcard : E.encard = doublingChainConst 2 L M := by
    dsimp [E]
    rw [Nat.cast_injective.injOn.encard_image]
    have hIio : Set.Iio (doublingChainConst 2 L M) =
        ((Finset.range (doublingChainConst 2 L M) : Finset ℕ) : Set ℕ) := by ext n; simp
    rw [hIio, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact ⟨hsep, hcard, isDoublingWith_two_real.exists_chain_dist_mul_le (by omega) hL hM hcard.ge⟩

/-- Concrete `L = 2, M = 3` positive witness on `ℝ`: the `1`-separated integer block
`{0, 1, ..., doublingChainConst 2 2 3 - 1} ⊆ ℝ` contains `3` distinct integers `x 0, x 1, x 2`
satisfying `2 * dist (x 1) (x 0) ≤ dist (x 2) (x 0)`. -/
theorem exists_chain_two_mul_natCast_Iio_real :
    ∃ x : Fin 3 → ℝ, Function.Injective x ∧
      (∀ i, x i ∈ (Nat.cast : ℕ → ℝ) '' Set.Iio (doublingChainConst 2 2 3)) ∧
      (2 : ℝ) * dist (x 1) (x 0) ≤ dist (x 2) (x 0) := by
  obtain ⟨-, -, x, hx_inj, hx_mem, hx_chain⟩ :=
    exists_chain_dist_mul_le_natCast_Iio_real (L := 2) (by norm_num) (M := 3) (by omega)
  exact ⟨x, hx_inj, hx_mem, hx_chain 1 le_rfl (by omega)⟩

/-- Sharpness / negative witness on `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`): without metric doubling, the unit sphere
`sphere (0 : ℕ →ᵇ ℝ) 1` contains an infinite `1`-separated subset `E` (`E.encard = ⊤`) in which all
distinct pairs lie at distance `1`, so for every growth factor `1 < L` there exist no `3` distinct
points `x 0, x 1, x 2 ∈ E` with `L * dist (x 1) (x 0) ≤ dist (x 2) (x 0)`. -/
theorem exists_isSeparatedBy_one_sphere_not_exists_chain_nat_real :
    ∃ E : Set (ℕ →ᵇ ℝ),
      E ⊆ sphere (0 : ℕ →ᵇ ℝ) 1 ∧
      E.encard = ⊤ ∧
      IsSeparatedBy 1 E ∧
      ∀ {L : ℝ}, 1 < L →
        ¬ ∃ x : Fin 3 → (ℕ →ᵇ ℝ), Function.Injective x ∧ (∀ i, x i ∈ E) ∧
          L * dist (x 1) (x 0) ≤ dist (x 2) (x 0) := by
  -- Step 1: build the coordinate indicator sequence `e n ∈ sphere 0 1` at unit pairwise distance.
  let e : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = n then (1 : ℝ) else 0) 1 fun a b ↦ by
      by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb]
  have he_apply : ∀ n k : ℕ, e n k = if k = n then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have he_sphere : ∀ n : ℕ, e n ∈ sphere (0 : ℕ →ᵇ ℝ) 1 := fun n ↦ by
    rw [mem_sphere]
    refine le_antisymm ((BoundedContinuousFunction.dist_le zero_le_one).mpr fun k ↦ ?_) ?_
    · rw [he_apply]
      change dist (if k = n then (1 : ℝ) else 0) 0 ≤ 1
      by_cases hk : k = n <;> simp [hk]
    · simpa [he_apply] using BoundedContinuousFunction.dist_coe_le_dist (f := e n) (g := 0) n
  have he_dist_eq : ∀ {m n : ℕ}, m ≠ n → dist (e m) (e n) = 1 := fun {m n} hmn ↦ by
    refine le_antisymm ((BoundedContinuousFunction.dist_le zero_le_one).mpr fun k ↦ ?_) ?_
    · rw [he_apply, he_apply]
      by_cases hkm : k = m <;> by_cases hkn : k = n <;> simp [hkm, hkn, hmn, hmn.symm]
    · simpa [he_apply, hmn] using BoundedContinuousFunction.dist_coe_le_dist (f := e m) (g := e n) m
  have he_inj : Function.Injective e := fun m n hmn ↦ by
    by_contra hne
    have h1 := he_dist_eq hne
    rw [hmn, dist_self] at h1
    linarith
  -- Step 2: deduce `range e` is infinite, `1`-separated, and admits no `L`-chain for `L > 1`.
  refine ⟨range e, by rintro _ ⟨n, rfl⟩; exact he_sphere n,
    (Set.infinite_range_of_injective he_inj).encard_eq, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact (he_dist_eq fun h ↦ hne (congrArg e h)).ge
  · rintro L hL ⟨x, hx_inj, hx_mem, hx_ineq⟩
    obtain ⟨n₀, hn₀⟩ := hx_mem 0
    obtain ⟨n₁, hn₁⟩ := hx_mem 1
    obtain ⟨n₂, hn₂⟩ := hx_mem 2
    have h10 : n₁ ≠ n₀ := fun h ↦
      absurd (hx_inj (show x 1 = x 0 by rw [← hn₁, ← hn₀, h])) (by decide)
    have h20 : n₂ ≠ n₀ := fun h ↦
      absurd (hx_inj (show x 2 = x 0 by rw [← hn₂, ← hn₀, h])) (by decide)
    rw [← hn₀, ← hn₁, ← hn₂, he_dist_eq h10, he_dist_eq h20] at hx_ineq
    linarith

/-- Direct `L = 2, M = 3` sharpness specialization on `ℕ →ᵇ ℝ` matching the exact chain predicate
of `Metric.IsDoublingWith.exists_chain_dist_mul_le_of_isSeparatedBy`. -/
theorem exists_isSeparatedBy_one_not_exists_chain_two_mul_nat_real :
    ∃ E : Set (ℕ →ᵇ ℝ),
      E ⊆ sphere (0 : ℕ →ᵇ ℝ) 1 ∧
      E.encard = ⊤ ∧
      IsSeparatedBy 1 E ∧
      ¬ ∃ x : Fin 3 → (ℕ →ᵇ ℝ), Function.Injective x ∧ (∀ i, x i ∈ E) ∧
        ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < 3),
          (2 : ℝ) * dist (x ⟨i, by omega⟩) (x ⟨0, by omega⟩) ≤
            dist (x ⟨i + 1, hi2⟩) (x ⟨0, by omega⟩) := by
  obtain ⟨E, hE_sph, hE_card, hE_sep, hE_no⟩ :=
    exists_isSeparatedBy_one_sphere_not_exists_chain_nat_real
  refine ⟨E, hE_sph, hE_card, hE_sep, ?_⟩
  rintro ⟨x, hx_inj, hx_mem, hx_chain⟩
  exact hE_no (by norm_num : (1 : ℝ) < 2) ⟨x, hx_inj, hx_mem, hx_chain 1 le_rfl (by omega)⟩

end Witnesses

end Metric
