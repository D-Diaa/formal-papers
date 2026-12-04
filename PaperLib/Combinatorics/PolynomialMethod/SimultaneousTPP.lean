module

public import PaperLib.Combinatorics.PolynomialMethod.ZeroSumDiagonal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Simultaneous Triple Product Property and Bounded-Exponent Obstructions

This module formalizes the Simultaneous Triple Product Property (STPP) in groups and proves the
Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) exponential upper bound for STPP
constructions in finite abelian groups of bounded exponent.

1. **Simultaneous Triple Product Property (`Group.IsSimultaneousTPP`,
   `AddGroup.IsSimultaneousTPP`)**: A family of triples `(A_i, B_i, C_i)_{i ∈ I}` of finite
   subsets of a group `G` satisfies STPP if `a_k a_i⁻¹ b_i b_j⁻¹ c_j c_k⁻¹ = 1` with
   `a_k ∈ A_k`, `a_i ∈ A_i`, `b_i ∈ B_i`, `b_j ∈ B_j`, `c_j ∈ C_j`, `c_k ∈ C_k` forces
   `i = j = k`, `a_k = a_i`, `b_i = b_j`, and `c_j = c_k`. We establish monotonicity, cyclic
   shifting, finite product closure, pushforward under injective homomorphisms, and tensor-power
   closure.
2. **Behrend Diagonal Reduction (`AddCommGroup.exists_diag_zeroSum_of_isSimultaneousTPP`)**:
   Using dyadic size bucketing, a 3-fold cyclic product in `G × G × G`, and
   `Behrend.roth_lower_bound`, any STPP family in a finite abelian group `G` reduces to a
   diagonal zero-sum triple system `u a + v b + w c = 0 ↔ a = b ∧ b = c` in `G × G × G`.
3. **Bounded-Exponent STPP Theorem (`AddCommGroup.exists_exponent_sub_stpp_bound`)**: Applying
   the Behrend diagonal reduction and `AddCommGroup.card_le_three_mul_card_rpow_of_diagZeroSum`
   to `N`-fold tensor powers in `Fin N → G` and letting `N → ∞` yields
   `∑ i ∈ I, (|A_i| |B_i| |C_i|)^(2/3) ≤ |G|^(1 - c_M)`.

## Main declarations

* `Group.IsSimultaneousTPP`, `AddGroup.IsSimultaneousTPP`, `Group.isSimultaneousTPP_def`,
  `AddGroup.isSimultaneousTPP_def`, `Group.isSimultaneousTPP_iff`,
  `AddGroup.isSimultaneousTPP_iff`, `Group.IsSimultaneousTPP.mono`,
  `AddGroup.IsSimultaneousTPP.mono`, `Group.IsSimultaneousTPP.cyclicShift`,
  `AddGroup.IsSimultaneousTPP.cyclicShift`, `Group.IsSimultaneousTPP.prod`,
  `AddGroup.IsSimultaneousTPP.prod`, `Group.IsSimultaneousTPP.map`,
  `AddGroup.IsSimultaneousTPP.map`, `Group.IsSimultaneousTPP.piFin`,
  `AddGroup.IsSimultaneousTPP.piFin`.
* `AddCommGroup.exists_diag_zeroSum_of_isSimultaneousTPP`.
* `AddCommGroup.exists_exponent_sub_stpp_bound`.

## Source correspondence

* Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans (2017), *On cap sets and the
  group-theoretic approach to matrix multiplication*, Discrete Anal. 2017:3.
* Behrend (1946), *On sets of integers which contain no three terms in arithmetical progression*,
  Proc. Nat. Acad. Sci. U.S.A. 32, 331–332 (`Behrend.roth_lower_bound`).
-/

@[expose] public section

/-! ### 1. Simultaneous Triple Product Property -/

section STPP

/-- A family of finite triples `(A i, B i, C i)_{i ∈ I}` in a group `G` satisfies the
*Simultaneous Triple Product Property* (STPP) if whenever `i, j, k ∈ I`, `a_k ∈ A k`, `a_i ∈ A i`,
`b_i ∈ B i`, `b_j ∈ B j`, `c_j ∈ C j`, `c_k ∈ C k`, and
`a_k * a_i⁻¹ * (b_i * b_j⁻¹) * (c_j * c_k⁻¹) = 1`, we have
`i = j`, `j = k`, `a_k = a_i`, `b_i = b_j`, and `c_j = c_k`. -/
@[to_additive /-- A family of finite triples `(A i, B i, C i)_{i ∈ I}` in an additive group `G`
satisfies the *Simultaneous Triple Product Property* (STPP) if whenever `i, j, k ∈ I`,
`a_k ∈ A k`, `a_i ∈ A i`, `b_i ∈ B i`, `b_j ∈ B j`, `c_j ∈ C j`, `c_k ∈ C k`, and
`(a_k + -a_i) + (b_i + -b_j) + (c_j + -c_k) = 0`, we have
`i = j`, `j = k`, `a_k = a_i`, `b_i = b_j`, and `c_j = c_k`. -/]
def Group.IsSimultaneousTPP {G ι : Type*} [Group G] (I : Finset ι)
    (A B C : ι → Finset G) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
    ∀ a_k ∈ A k, ∀ a_i ∈ A i, ∀ b_i ∈ B i, ∀ b_j ∈ B j, ∀ c_j ∈ C j, ∀ c_k ∈ C k,
    a_k * a_i⁻¹ * (b_i * b_j⁻¹) * (c_j * c_k⁻¹) = 1 →
    i = j ∧ j = k ∧ a_k = a_i ∧ b_i = b_j ∧ c_j = c_k

@[to_additive]
theorem Group.isSimultaneousTPP_def {G ι : Type*} [Group G] (I : Finset ι)
    (A B C : ι → Finset G) :
    Group.IsSimultaneousTPP I A B C =
      (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
        ∀ a_k ∈ A k, ∀ a_i ∈ A i, ∀ b_i ∈ B i, ∀ b_j ∈ B j, ∀ c_j ∈ C j, ∀ c_k ∈ C k,
        a_k * a_i⁻¹ * (b_i * b_j⁻¹) * (c_j * c_k⁻¹) = 1 →
        i = j ∧ j = k ∧ a_k = a_i ∧ b_i = b_j ∧ c_j = c_k) :=
  rfl

@[to_additive (attr := simp, grind =)]
theorem Group.isSimultaneousTPP_iff {G ι : Type*} [Group G] (I : Finset ι)
    (A B C : ι → Finset G) :
    Group.IsSimultaneousTPP I A B C ↔
      ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
        ∀ a_k ∈ A k, ∀ a_i ∈ A i, ∀ b_i ∈ B i, ∀ b_j ∈ B j, ∀ c_j ∈ C j, ∀ c_k ∈ C k,
        a_k * a_i⁻¹ * (b_i * b_j⁻¹) * (c_j * c_k⁻¹) = 1 →
        i = j ∧ j = k ∧ a_k = a_i ∧ b_i = b_j ∧ c_j = c_k :=
  Iff.rfl

/-- Restricting the index set or shrinking the component subsets preserves STPP. -/
@[to_additive /-- Restricting the index set or shrinking the component subsets preserves
additive STPP. -/]
theorem Group.IsSimultaneousTPP.mono {G ι : Type*} [Group G]
    {I I' : Finset ι} {A B C A' B' C' : ι → Finset G}
    (h : Group.IsSimultaneousTPP I A B C) (hI : I' ⊆ I)
    (hA : ∀ i ∈ I', A' i ⊆ A i) (hB : ∀ i ∈ I', B' i ⊆ B i) (hC : ∀ i ∈ I', C' i ⊆ C i) :
    Group.IsSimultaneousTPP I' A' B' C' := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  exact h i (hI hi) j (hI hj) k (hI hk)
    a_k (hA k hk hak) a_i (hA i hi hai) b_i (hB i hi hbi) b_j (hB j hj hbj)
    c_j (hC j hj hcj) c_k (hC k hk hck) heq

@[to_additive]
private lemma cyclic_rearrange_mul_eq_one {G : Type*} [Group G] (x y z : G)
    (h : y * z * x = 1) : x * y * z = 1 := by
  calc x * y * z = x * (y * z) * 1 := by rw [mul_assoc, mul_one]
    _ = x * (y * z) * (x * x⁻¹) := by rw [mul_inv_cancel]
    _ = x * (y * z * x) * x⁻¹ := by simp only [mul_assoc]
    _ = 1 := by rw [h, mul_one, mul_inv_cancel]

/-- Cyclic permutation of `(A, B, C)` to `(B, C, A)` preserves STPP in any group. -/
@[to_additive AddGroup.IsSimultaneousTPP.cyclicShift
/-- Cyclic permutation of `(A, B, C)` to `(B, C, A)` preserves additive STPP in
any additive group. -/]
theorem Group.IsSimultaneousTPP.cyclicShift {G ι : Type*} [Group G]
    {I : Finset ι} {A B C : ι → Finset G}
    (h : Group.IsSimultaneousTPP I A B C) :
    Group.IsSimultaneousTPP I B C A := by
  intro i hi j hj k hk b_k hbk b_i hbi c_i hci c_j hcj a_j haj a_k hak heq
  have heq' : a_j * a_k⁻¹ * (b_k * b_i⁻¹) * (c_i * c_j⁻¹) = 1 :=
    cyclic_rearrange_mul_eq_one (a_j * a_k⁻¹) (b_k * b_i⁻¹) (c_i * c_j⁻¹) heq
  obtain ⟨hki, hij, hakj, hbki, hcij⟩ :=
    h k hk i hi j hj a_j haj a_k hak b_k hbk b_i hbi c_i hci c_j hcj heq'
  exact ⟨hij, hij.symm.trans hki.symm, hbki, hcij, hakj⟩

/-- Cartesian products of STPP families satisfy STPP in the product group `G × H`. -/
@[to_additive AddGroup.IsSimultaneousTPP.prod
/-- Cartesian products of additive STPP families satisfy additive STPP in the
product group `G × H`. -/]
theorem Group.IsSimultaneousTPP.prod {G H ι κ : Type*} [Group G] [Group H]
    {I : Finset ι} {J : Finset κ} {A B C : ι → Finset G} {A' B' C' : κ → Finset H}
    (h1 : Group.IsSimultaneousTPP I A B C) (h2 : Group.IsSimultaneousTPP J A' B' C') :
    Group.IsSimultaneousTPP (I ×ˢ J)
      (fun p ↦ A p.1 ×ˢ A' p.2) (fun p ↦ B p.1 ×ˢ B' p.2) (fun p ↦ C p.1 ×ˢ C' p.2) := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  rw [Finset.mem_product] at hi hj hk hak hai hbi hbj hcj hck
  obtain ⟨hij1, hjk1, ha1, hb1, hc1⟩ :=
    h1 i.1 hi.1 j.1 hj.1 k.1 hk.1 a_k.1 hak.1 a_i.1 hai.1 b_i.1 hbi.1 b_j.1 hbj.1
      c_j.1 hcj.1 c_k.1 hck.1 (congrArg Prod.fst heq)
  obtain ⟨hij2, hjk2, ha2, hb2, hc2⟩ :=
    h2 i.2 hi.2 j.2 hj.2 k.2 hk.2 a_k.2 hak.2 a_i.2 hai.2 b_i.2 hbi.2 b_j.2 hbj.2
      c_j.2 hcj.2 c_k.2 hck.2 (congrArg Prod.snd heq)
  exact ⟨Prod.ext hij1 hij2, Prod.ext hjk1 hjk2,
    Prod.ext ha1 ha2, Prod.ext hb1 hb2, Prod.ext hc1 hc2⟩

/-- Pushing forward an STPP family along an injective group homomorphism preserves STPP. -/
@[to_additive /-- Pushing forward an additive STPP family along an injective additive group
homomorphism preserves additive STPP. -/]
theorem Group.IsSimultaneousTPP.map {G H ι : Type*} [Group G] [Group H]
    {I : Finset ι} {A B C : ι → Finset G}
    (h : Group.IsSimultaneousTPP I A B C) (f : G →* H) (hf : Function.Injective f) :
    Group.IsSimultaneousTPP I
      (fun i ↦ (A i).map ⟨f, hf⟩) (fun i ↦ (B i).map ⟨f, hf⟩) (fun i ↦ (C i).map ⟨f, hf⟩) := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  rcases Finset.mem_map.mp hak with ⟨a_k', hak', rfl⟩
  rcases Finset.mem_map.mp hai with ⟨a_i', hai', rfl⟩
  rcases Finset.mem_map.mp hbi with ⟨b_i', hbi', rfl⟩
  rcases Finset.mem_map.mp hbj with ⟨b_j', hbj', rfl⟩
  rcases Finset.mem_map.mp hcj with ⟨c_j', hcj', rfl⟩
  rcases Finset.mem_map.mp hck with ⟨c_k', hck', rfl⟩
  have hpre : f (a_k' * a_i'⁻¹ * (b_i' * b_j'⁻¹) * (c_j' * c_k'⁻¹)) = f 1 := by
    simpa only [Function.Embedding.coeFn_mk, map_mul, map_inv, map_one] using heq
  obtain ⟨hij, hjk, ha, hb, hc⟩ :=
    h i hi j hj k hk a_k' hak' a_i' hai' b_i' hbi' b_j' hbj' c_j' hcj' c_k' hck' (hf hpre)
  exact ⟨hij, hjk, congrArg f ha, congrArg f hb, congrArg f hc⟩

/-- The `N`-fold tensor power of an STPP family in `Fin N → G` satisfies STPP. -/
@[to_additive /-- The `N`-fold tensor power of an additive STPP family in `Fin N → G` satisfies
additive STPP. -/]
theorem Group.IsSimultaneousTPP.piFin {G ι : Type*} [Group G] {N : ℕ}
    {I : Finset ι} {A B C : ι → Finset G}
    (h : Group.IsSimultaneousTPP I A B C) :
    Group.IsSimultaneousTPP (Fintype.piFinset fun _ : Fin N ↦ I)
      (fun p ↦ Fintype.piFinset fun n ↦ A (p n))
      (fun p ↦ Fintype.piFinset fun n ↦ B (p n))
      (fun p ↦ Fintype.piFinset fun n ↦ C (p n)) := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  rw [Fintype.mem_piFinset] at hi hj hk hak hai hbi hbj hcj hck
  have hcoord : ∀ n : Fin N,
      i n = j n ∧ j n = k n ∧ a_k n = a_i n ∧ b_i n = b_j n ∧ c_j n = c_k n := fun n ↦
    h (i n) (hi n) (j n) (hj n) (k n) (hk n)
      (a_k n) (hak n) (a_i n) (hai n) (b_i n) (hbi n) (b_j n) (hbj n)
      (c_j n) (hcj n) (c_k n) (hck n) (congrFun heq n)
  exact ⟨funext fun n ↦ (hcoord n).1, funext fun n ↦ (hcoord n).2.1,
    funext fun n ↦ (hcoord n).2.2.1, funext fun n ↦ (hcoord n).2.2.2.1,
    funext fun n ↦ (hcoord n).2.2.2.2⟩

end STPP

/-! ### 2. Behrend Diagonal Reduction for STPP -/

namespace AddCommGroup

private lemma dyadic_log2_bounds {n k : ℕ} (hn : 0 < n) (hk : Nat.log2 n = k) :
    2 ^ k ≤ n ∧ n < 2 * 2 ^ k := by
  have hlog : Nat.log 2 n = k := by rwa [← Nat.log2_eq_log_two]
  have h1 : 2 ^ k ≤ n := by simpa only [← hlog] using Nat.pow_log_le_self 2 hn.ne'
  have h2 : n < 2 * 2 ^ k := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [hlog, pow_succ, mul_comm] at hlt; exact hlt
  exact ⟨h1, h2⟩

private lemma prod_three_rpow_two_thirds_le {a b c a₀ b₀ c₀ : ℕ}
    (ha : a < 2 * a₀) (hb : b < 2 * b₀) (hc : c < 2 * c₀) :
    ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ (2 / 3 : ℝ) ≤
      4 * ((a₀ * b₀ * c₀ : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  have hnat : a * b * c ≤ 8 * (a₀ * b₀ * c₀) :=
    (Nat.mul_le_mul (Nat.mul_le_mul ha.le hb.le) hc.le).trans_eq (by ring)
  have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  calc ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ (2 / 3 : ℝ)
      ≤ (8 * ((a₀ * b₀ * c₀ : ℕ) : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat) (by norm_num)
    _ = (8 : ℝ) ^ (2 / 3 : ℝ) * ((a₀ * b₀ * c₀ : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ = 4 * ((a₀ * b₀ * c₀ : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by rw [h8]

private lemma behrend_diagonal_real_ineq {B s L m r : ℕ}
    (hL : 1 ≤ L) (hm : m = (L + 2) / 3) (hmG : m ≤ B ^ 3)
    (hr : (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) ≤ (r : ℝ)) :
    ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * ((4 : ℝ) * (s : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤
      576 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 *
        Real.exp (7 * Real.sqrt (Real.log (B : ℝ))) * ((s ^ 3 * m * r : ℕ) : ℝ) := by
  have hm_pos : 1 ≤ m := by rw [hm]; omega
  have hL_le' : (L : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show L ≤ 3 * m by rw [hm]; omega)
  have hL2 : (L : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) m]
  have hrpow3 : ((L : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (L : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]; norm_num
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hlog_le : Real.log (m : ℝ) ≤ 3 * Real.log (B : ℝ) := by
    calc Real.log (m : ℝ) ≤ Real.log ((B : ℝ) ^ 3) :=
          Real.log_le_log hm_real_pos (by exact_mod_cast hmG)
      _ = 3 * Real.log (B : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
  have h4sqrt : 4 * Real.sqrt (Real.log (m : ℝ)) ≤ 7 * Real.sqrt (Real.log (B : ℝ)) := by
    have h1 : Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (3 * Real.log (B : ℝ)) :=
      Real.sqrt_le_sqrt hlog_le
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h34 : 4 * Real.sqrt 3 ≤ 7 := by
      have hsq : (4 * Real.sqrt 3) ^ 2 ≤ 7 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith [Real.sqrt_nonneg (Real.log (B : ℝ))]
  have hm2_le : (m : ℝ) ^ 2 ≤ Real.exp (4 * Real.sqrt (Real.log (m : ℝ))) * ((m * r : ℕ) : ℝ) := by
    have hmul : (m : ℝ) * (m : ℝ) ≤
        (m : ℝ) * (Real.exp (4 * Real.sqrt (Real.log (m : ℝ))) * (r : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hm_real_pos.le
      have hr' := mul_le_mul_of_nonneg_left hr
        (Real.exp_pos (4 * Real.sqrt (Real.log (m : ℝ)))).le
      rwa [← mul_assoc, mul_comm (Real.exp (4 * Real.sqrt (Real.log (m : ℝ)))) (m : ℝ), mul_assoc,
        ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one] at hr'
    push_cast; linarith [sq (m : ℝ)]
  calc ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * ((4 : ℝ) * (s : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) ^ 3
      = 64 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * (s : ℝ) ^ 3 * (L : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, hrpow3]; ring
    _ ≤ 64 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * (s : ℝ) ^ 3 * (9 * (m : ℝ) ^ 2) := by gcongr
    _ = 576 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * (s : ℝ) ^ 3 * (m : ℝ) ^ 2 := by ring
    _ ≤ 576 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * (s : ℝ) ^ 3 *
          (Real.exp (4 * Real.sqrt (Real.log (m : ℝ))) * ((m * r : ℕ) : ℝ)) := by gcongr
    _ ≤ 576 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 * (s : ℝ) ^ 3 *
          (Real.exp (7 * Real.sqrt (Real.log (B : ℝ))) * ((m * r : ℕ) : ℝ)) := by
        gcongr
    _ = 576 * ((Nat.log2 B + 1 : ℕ) : ℝ) ^ 9 *
          Real.exp (7 * Real.sqrt (Real.log (B : ℝ))) * ((s ^ 3 * m * r : ℕ) : ℝ) := by
        push_cast; ring

private lemma behrend_diag_of_uniform_stpp {G ι : Type*} [AddCommGroup G]
    {I' : Finset ι} {A' B' C' : ι → Finset G} {a₀ b₀' c₀ : ℕ}
    (hL_pos : 1 ≤ a₀ * b₀' * c₀)
    (hSTPP' : AddGroup.IsSimultaneousTPP I' A' B' C')
    (hA'_card : ∀ i ∈ I', (A' i).card = a₀)
    (hB'_card : ∀ i ∈ I', (B' i).card = b₀')
    (hC'_card : ∀ i ∈ I', (C' i).card = c₀) :
    ∃ (J : Type) (_ : Fintype J) (u v w : J → G × G × G),
      (∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c) ∧
      Fintype.card J =
        I'.card ^ 3 * ((a₀ * b₀' * c₀ + 2) / 3) * rothNumberNat ((a₀ * b₀' * c₀ + 2) / 3) := by
  classical
  let L : ℕ := a₀ * b₀' * c₀
  let I₃ : Finset (ι × ι × ι) := I' ×ˢ (I' ×ˢ I')
  let A₃ : (ι × ι × ι) → Finset (G × G × G) := fun p ↦ A' p.1 ×ˢ (B' p.2.1 ×ˢ C' p.2.2)
  let B₃ : (ι × ι × ι) → Finset (G × G × G) := fun p ↦ B' p.1 ×ˢ (C' p.2.1 ×ˢ A' p.2.2)
  let C₃ : (ι × ι × ι) → Finset (G × G × G) := fun p ↦ C' p.1 ×ˢ (A' p.2.1 ×ˢ B' p.2.2)
  have hSTPP₃ : AddGroup.IsSimultaneousTPP I₃ A₃ B₃ C₃ :=
    AddGroup.IsSimultaneousTPP.prod hSTPP'
      (AddGroup.IsSimultaneousTPP.prod hSTPP'.cyclicShift hSTPP'.cyclicShift.cyclicShift)
  have hA₃_card : ∀ p ∈ I₃, (A₃ p).card = L := fun p hp ↦ by
    rw [Finset.mem_product] at hp; rcases hp with ⟨hp1, hp23⟩; rw [Finset.mem_product] at hp23
    simp only [A₃, Finset.card_product, hA'_card p.1 hp1,
      hB'_card p.2.1 hp23.1, hC'_card p.2.2 hp23.2, L]; ring
  have hB₃_card : ∀ p ∈ I₃, (B₃ p).card = L := fun p hp ↦ by
    rw [Finset.mem_product] at hp; rcases hp with ⟨hp1, hp23⟩; rw [Finset.mem_product] at hp23
    simp only [B₃, Finset.card_product, hB'_card p.1 hp1,
      hC'_card p.2.1 hp23.1, hA'_card p.2.2 hp23.2, L]; ring
  have hC₃_card : ∀ p ∈ I₃, (C₃ p).card = L := fun p hp ↦ by
    rw [Finset.mem_product] at hp; rcases hp with ⟨hp1, hp23⟩; rw [Finset.mem_product] at hp23
    simp only [C₃, Finset.card_product, hC'_card p.1 hp1,
      hA'_card p.2.1 hp23.1, hB'_card p.2.2 hp23.2, L]; ring
  let m : ℕ := (L + 2) / 3
  have hm_lt_L : 3 * (m - 1) < L := by dsimp [m]; omega
  obtain ⟨R, hR_sub, hR_card, hR_free⟩ := rothNumberNat_spec m
  let s : ℕ := I'.card
  let eI : Fin s ≃ {i // i ∈ I'} := (Fintype.equivFinOfCardEq (Fintype.card_coe I')).symm
  let P_map : Fin s × Fin s × Fin s → ι × ι × ι := fun p ↦
    ((eI p.1).1, (eI p.2.1).1, (eI p.2.2).1)
  have hP_inj : Function.Injective P_map := fun p₁ p₂ hp ↦
    Prod.ext (eI.injective (Subtype.ext (congrArg Prod.fst hp)))
      (Prod.ext (eI.injective (Subtype.ext (congrArg (fun t ↦ t.2.1) hp)))
        (eI.injective (Subtype.ext (congrArg (fun t ↦ t.2.2) hp))))
  have hP_mem : ∀ p : Fin s × Fin s × Fin s, P_map p ∈ I₃ := fun p ↦
    Finset.mem_product.mpr ⟨(eI p.1).2, Finset.mem_product.mpr ⟨(eI p.2.1).2, (eI p.2.2).2⟩⟩
  let eA : ∀ p : Fin s × Fin s × Fin s, Fin L ≃ {g // g ∈ A₃ (P_map p)} := fun p ↦
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hA₃_card (P_map p) (hP_mem p)))).symm
  let eB : ∀ p : Fin s × Fin s × Fin s, Fin L ≃ {g // g ∈ B₃ (P_map p)} := fun p ↦
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hB₃_card (P_map p) (hP_mem p)))).symm
  let eC : ∀ p : Fin s × Fin s × Fin s, Fin L ≃ {g // g ∈ C₃ (P_map p)} := fun p ↦
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hC₃_card (P_map p) (hP_mem p)))).symm
  let J : Type := (Fin s × Fin s × Fin s) × Fin m × {r : ℕ // r ∈ R}
  have hr_lt_m : ∀ r : {r : ℕ // r ∈ R}, r.1 < m := fun r ↦ Finset.mem_range.mp (hR_sub r.2)
  have hx0_lt : ∀ x : Fin m, x.1 < L := fun x ↦ by omega
  have hx1_lt : ∀ (x : Fin m) (r : {r : ℕ // r ∈ R}), x.1 + r.1 < L := fun x r ↦ by
    have := hr_lt_m r; omega
  have hx2_lt : ∀ (x : Fin m) (r : {r : ℕ // r ∈ R}), x.1 + 2 * r.1 < L := fun x r ↦ by
    have := hr_lt_m r; omega
  let u : J → G × G × G := fun ⟨p, x, r⟩ ↦
    (eB p ⟨x.1 + r.1, hx1_lt x r⟩).1 - (eA p ⟨x.1, hx0_lt x⟩).1
  let v : J → G × G × G := fun ⟨p, x, r⟩ ↦
    (eC p ⟨x.1 + 2 * r.1, hx2_lt x r⟩).1 - (eB p ⟨x.1 + r.1, hx1_lt x r⟩).1
  let w : J → G × G × G := fun ⟨p, x, r⟩ ↦
    (eA p ⟨x.1, hx0_lt x⟩).1 - (eC p ⟨x.1 + 2 * r.1, hx2_lt x r⟩).1
  refine ⟨J, inferInstance, u, v, w, ?_, ?_⟩
  · intro a b c
    constructor
    · intro hsum
      rcases a with ⟨p₁, x₁, r₁⟩; rcases b with ⟨p₂, x₂, r₂⟩; rcases c with ⟨p₃, x₃, r₃⟩
      have hstpp_eq :
          (eA p₃ ⟨x₃.1, hx0_lt x₃⟩).1 + -(eA p₁ ⟨x₁.1, hx0_lt x₁⟩).1 +
          ((eB p₁ ⟨x₁.1 + r₁.1, hx1_lt x₁ r₁⟩).1 + -(eB p₂ ⟨x₂.1 + r₂.1, hx1_lt x₂ r₂⟩).1) +
          ((eC p₂ ⟨x₂.1 + 2 * r₂.1, hx2_lt x₂ r₂⟩).1 +
            -(eC p₃ ⟨x₃.1 + 2 * r₃.1, hx2_lt x₃ r₃⟩).1) = 0 := by
        dsimp [u, v, w] at hsum; rw [← hsum]; abel
      obtain ⟨hp12, hp23, ha_eq, hb_eq, hc_eq⟩ := hSTPP₃
        (P_map p₁) (hP_mem p₁) (P_map p₂) (hP_mem p₂) (P_map p₃) (hP_mem p₃)
        (eA p₃ ⟨x₃.1, hx0_lt x₃⟩).1 (eA p₃ ⟨x₃.1, hx0_lt x₃⟩).2
        (eA p₁ ⟨x₁.1, hx0_lt x₁⟩).1 (eA p₁ ⟨x₁.1, hx0_lt x₁⟩).2
        (eB p₁ ⟨x₁.1 + r₁.1, hx1_lt x₁ r₁⟩).1 (eB p₁ ⟨x₁.1 + r₁.1, hx1_lt x₁ r₁⟩).2
        (eB p₂ ⟨x₂.1 + r₂.1, hx1_lt x₂ r₂⟩).1 (eB p₂ ⟨x₂.1 + r₂.1, hx1_lt x₂ r₂⟩).2
        (eC p₂ ⟨x₂.1 + 2 * r₂.1, hx2_lt x₂ r₂⟩).1 (eC p₂ ⟨x₂.1 + 2 * r₂.1, hx2_lt x₂ r₂⟩).2
        (eC p₃ ⟨x₃.1 + 2 * r₃.1, hx2_lt x₃ r₃⟩).1 (eC p₃ ⟨x₃.1 + 2 * r₃.1, hx2_lt x₃ r₃⟩).2
        hstpp_eq
      have hp12' : p₁ = p₂ := hP_inj hp12
      have hp23' : p₂ = p₃ := hP_inj hp23
      subst hp12' hp23'
      have hx31 : x₃.1 = x₁.1 :=
        congrArg (Fin.val : Fin L → ℕ) ((eA p₁).injective (Subtype.ext ha_eq))
      have hx12r : x₁.1 + r₁.1 = x₂.1 + r₂.1 :=
        congrArg (Fin.val : Fin L → ℕ) ((eB p₁).injective (Subtype.ext hb_eq))
      have hx23r : x₂.1 + 2 * r₂.1 = x₃.1 + 2 * r₃.1 :=
        congrArg (Fin.val : Fin L → ℕ) ((eC p₁).injective (Subtype.ext hc_eq))
      have hr_ap : r₁.1 + r₂.1 = r₃.1 + r₃.1 := by omega
      have hr13 : r₁ = r₃ := Subtype.ext (hR_free r₁.2 r₃.2 r₂.2 hr_ap)
      have hr32 : r₃ = r₂ := Subtype.ext (hR_free.eq_right r₁.2 r₃.2 r₂.2 hr_ap)
      subst hr13 hr32
      have hx12 : x₁ = x₂ := Fin.ext (by omega)
      have hx23 : x₂ = x₃ := Fin.ext (by omega)
      exact ⟨Prod.ext rfl (Prod.ext hx12 rfl), Prod.ext rfl (Prod.ext hx23 rfl)⟩
    · rintro ⟨rfl, rfl⟩; rcases a with ⟨p, x, r⟩; dsimp [u, v, w]; abel
  · simp only [J, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hR_card, s, m, L]
    ring

/-- **Behrend Diagonal Reduction for STPP**: any STPP family `(I, A, B, C)` in a finite abelian
group `G` produces a finite index type `J` and maps `u, v, w : J → G × G × G` such that
`u a + v b + w c = 0 ↔ a = b ∧ b = c` and `Fintype.card J` bounds
`(∑ i ∈ I, (|A i| * |B i| * |C i|) ^ (2 / 3)) ^ 3` up to polylogarithmic and
`exp (7 * √(log |G|))` factors. -/
theorem exists_diag_zeroSum_of_isSimultaneousTPP {G ι : Type*} [AddCommGroup G] [Fintype G]
    {I : Finset ι} {A B C : ι → Finset G} (h : AddGroup.IsSimultaneousTPP I A B C) :
    ∃ (J : Type) (_ : Fintype J) (u v w : J → G × G × G),
      (∀ a b c : J, u a + v b + w c = 0 ↔ a = b ∧ b = c) ∧
      (∑ i ∈ I, (((A i).card : ℝ) * ((B i).card : ℝ) * ((C i).card : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 ≤
        576 * ((Nat.log2 (Fintype.card G) + 1 : ℕ) : ℝ) ^ 9 *
          Real.exp (7 * Real.sqrt (Real.log (Fintype.card G : ℝ))) * (Fintype.card J : ℝ) := by
  classical
  let weight : ι → ℝ := fun i ↦
    (((A i).card : ℝ) * ((B i).card : ℝ) * ((C i).card : ℝ)) ^ (2 / 3 : ℝ)
  have hw_nonneg : ∀ i : ι, 0 ≤ weight i := fun i ↦
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) _
  let I₀ : Finset ι :=
    I.filter fun i ↦ (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty
  have hsum_I₀ : ∑ i ∈ I, weight i = ∑ i ∈ I₀, weight i := by
    rw [← Finset.sum_filter_add_sum_filter_not I
      (fun i ↦ (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty) weight]
    have hzero : ∑ i ∈ I.filter (fun i ↦ ¬ ((A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty)),
        weight i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hnot := (Finset.mem_filter.mp hi).2
      dsimp only [weight]
      rcases not_and_or.mp hnot with hA | hBC
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
      · rcases not_and_or.mp hBC with hB | hC
        · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp hC]; simp
    rw [hzero, add_zero]
  by_cases hI₀ : I₀ = ∅
  · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun a ↦ a.elim, ?_⟩
    rw [hsum_I₀, hI₀, Finset.sum_empty]; simp
  have hI₀_ne : I₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI₀
  let Bmax : ℕ := Nat.log2 (Fintype.card G)
  let rng : Finset ℕ := Finset.range (Bmax + 1)
  let Buckets : Finset (ℕ × ℕ × ℕ) := rng ×ˢ (rng ×ˢ rng)
  have hBuckets_ne : Buckets.Nonempty :=
    ⟨(0, 0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩⟩
  let key : ι → ℕ × ℕ × ℕ := fun i ↦
    (Nat.log2 (A i).card, Nat.log2 (B i).card, Nat.log2 (C i).card)
  have hmaps : ∀ i ∈ I₀, key i ∈ Buckets := fun i _ ↦ by
    have hlog : ∀ S : Finset G, Nat.log2 S.card ≤ Bmax := fun S ↦ by
      dsimp only [Bmax]; rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right S.card_le_univ
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlog (A i))),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlog (B i))),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hlog (C i)))⟩⟩
  obtain ⟨b₀, _, hmax_bucket⟩ := Buckets.exists_max_image
    (fun b ↦ ∑ i ∈ I₀.filter (fun i ↦ key i = b), weight i) hBuckets_ne
  let I' : Finset ι := I₀.filter fun i ↦ key i = b₀
  have hmax : ∑ i ∈ I₀, weight i ≤ (Buckets.card : ℝ) * ∑ i ∈ I', weight i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps weight]
    calc ∑ b ∈ Buckets, ∑ i ∈ I₀.filter (fun i ↦ key i = b), weight i
        ≤ ∑ _b ∈ Buckets, ∑ i ∈ I', weight i := Finset.sum_le_sum fun b hb ↦ hmax_bucket b hb
      _ = (Buckets.card : ℝ) * ∑ i ∈ I', weight i := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_pos : 0 < ∑ i ∈ I₀, weight i := by
    obtain ⟨i₀, hi₀⟩ := hI₀_ne
    have hne := (Finset.mem_filter.mp hi₀).2
    have hwi₀ : 0 < weight i₀ := Real.rpow_pos_of_pos (mul_pos (mul_pos
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hne.1))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hne.2.1)))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hne.2.2))) _
    exact lt_of_lt_of_le hwi₀ (Finset.single_le_sum (fun i _ ↦ hw_nonneg i) hi₀)
  have hI'_ne : I'.Nonempty := by
    by_contra hI'_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp hI'_empty, Finset.sum_empty, mul_zero] at hmax
    linarith
  let a₀ : ℕ := 2 ^ b₀.1
  let b₀' : ℕ := 2 ^ b₀.2.1
  let c₀ : ℕ := 2 ^ b₀.2.2
  let L : ℕ := a₀ * b₀' * c₀
  have hA_bds : ∀ i ∈ I', a₀ ≤ (A i).card ∧ (A i).card < 2 * a₀ := fun i hi ↦
    dyadic_log2_bounds (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1)
      (congrArg Prod.fst (Finset.mem_filter.mp hi).2)
  have hB_bds : ∀ i ∈ I', b₀' ≤ (B i).card ∧ (B i).card < 2 * b₀' := fun i hi ↦
    dyadic_log2_bounds
      (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2.1)
      (congrArg (fun p ↦ p.2.1) (Finset.mem_filter.mp hi).2)
  have hC_bds : ∀ i ∈ I', c₀ ≤ (C i).card ∧ (C i).card < 2 * c₀ := fun i hi ↦
    dyadic_log2_bounds
      (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2.2)
      (congrArg (fun p ↦ p.2.2) (Finset.mem_filter.mp hi).2)
  have hL_pos : 1 ≤ L :=
    Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide)))
      (Nat.one_le_pow _ _ (by decide))
  obtain ⟨i₀', hi₀'⟩ := hI'_ne
  have hL_le_G3 : L ≤ (Fintype.card G) ^ 3 := by
    have h1 := (hA_bds i₀' hi₀').1.trans (A i₀').card_le_univ
    have h2 := (hB_bds i₀' hi₀').1.trans (B i₀').card_le_univ
    have h3 := (hC_bds i₀' hi₀').1.trans (C i₀').card_le_univ
    exact (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3).trans_eq (by ring)
  let A' : ι → Finset G := fun i ↦
    if hi : i ∈ I' then (Finset.exists_subset_card_eq (hA_bds i hi).1).choose else ∅
  let B' : ι → Finset G := fun i ↦
    if hi : i ∈ I' then (Finset.exists_subset_card_eq (hB_bds i hi).1).choose else ∅
  let C' : ι → Finset G := fun i ↦
    if hi : i ∈ I' then (Finset.exists_subset_card_eq (hC_bds i hi).1).choose else ∅
  have hA'_spec : ∀ i ∈ I', A' i ⊆ A i ∧ (A' i).card = a₀ := fun i hi ↦ by
    simp only [A', hi, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq (hA_bds i hi).1).choose_spec
  have hB'_spec : ∀ i ∈ I', B' i ⊆ B i ∧ (B' i).card = b₀' := fun i hi ↦ by
    simp only [B', hi, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq (hB_bds i hi).1).choose_spec
  have hC'_spec : ∀ i ∈ I', C' i ⊆ C i ∧ (C' i).card = c₀ := fun i hi ↦ by
    simp only [C', hi, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq (hC_bds i hi).1).choose_spec
  have hSTPP' : AddGroup.IsSimultaneousTPP I' A' B' C' := h.mono
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    (fun i hi ↦ (hA'_spec i hi).1) (fun i hi ↦ (hB'_spec i hi).1) (fun i hi ↦ (hC'_spec i hi).1)
  obtain ⟨J, hJ_fin, u, v, w, hdiag_J, hJ_card⟩ := behrend_diag_of_uniform_stpp hL_pos hSTPP'
    (fun i hi ↦ (hA'_spec i hi).2) (fun i hi ↦ (hB'_spec i hi).2) (fun i hi ↦ (hC'_spec i hi).2)
  refine ⟨J, hJ_fin, u, v, w, hdiag_J, ?_⟩
  have hBuckets_card : (Buckets.card : ℝ) = ((Bmax + 1 : ℕ) : ℝ) ^ 3 := by
    simp [Buckets, rng, Finset.card_product, pow_three]
  have hI'_sum : ∑ i ∈ I', weight i ≤ 4 * (I'.card : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) := by
    calc ∑ i ∈ I', weight i
        ≤ ∑ _i ∈ I', (4 * (L : ℝ) ^ (2 / 3 : ℝ)) :=
          Finset.sum_le_sum fun i hi ↦ prod_three_rpow_two_thirds_le
            (hA_bds i hi).2 (hB_bds i hi).2 (hC_bds i hi).2
      _ = (I'.card : ℝ) * (4 * (L : ℝ) ^ (2 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (I'.card : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) := by ring
  have hsum_le : ∑ i ∈ I, weight i ≤
      ((Bmax + 1 : ℕ) : ℝ) ^ 3 * (4 * (I'.card : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [hsum_I₀]
    calc ∑ i ∈ I₀, weight i
        ≤ (Buckets.card : ℝ) * ∑ i ∈ I', weight i := hmax
      _ = ((Bmax + 1 : ℕ) : ℝ) ^ 3 * ∑ i ∈ I', weight i := by rw [hBuckets_card]
      _ ≤ ((Bmax + 1 : ℕ) : ℝ) ^ 3 * (4 * (I'.card : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
  rw [hJ_card]
  let m : ℕ := (L + 2) / 3
  have hm_le_L : m ≤ L := by dsimp [m]; omega
  calc (∑ i ∈ I, weight i) ^ 3
      ≤ (((Bmax + 1 : ℕ) : ℝ) ^ 3 * (4 * (I'.card : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hw_nonneg i) hsum_le 3
    _ = ((Bmax + 1 : ℕ) : ℝ) ^ 9 * (4 * (I'.card : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
        rw [mul_pow, ← pow_mul]
    _ ≤ 576 * ((Bmax + 1 : ℕ) : ℝ) ^ 9 *
          Real.exp (7 * Real.sqrt (Real.log (Fintype.card G : ℝ))) *
          ((I'.card ^ 3 * m * rothNumberNat m : ℕ) : ℝ) :=
        behrend_diagonal_real_ineq hL_pos rfl (hm_le_L.trans hL_le_G3) Behrend.roth_lower_bound

end AddCommGroup

/-! ### 3. Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) STPP Theorem -/

namespace AddCommGroup

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma real_log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← Real.sq_sqrt hy.le]
    rw [Real.log_pow]; norm_num
  linarith

private lemma subexponential_lt_exponential {G_card : ℕ} (hG : 2 ≤ G_card) {q : ℝ} (hq : 1 < q) :
    ∃ N : ℕ, 1 ≤ N ∧
      1728 * ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ) ^ 9 *
        Real.exp (7 * Real.sqrt (Real.log ((G_card ^ N : ℕ) : ℝ))) < q ^ (3 * N) := by
  have hG_real : (2 : ℝ) ≤ (G_card : ℝ) := by exact_mod_cast hG
  have hlogG_pos : 0 < Real.log (G_card : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < Real.log q := Real.log_pos hq
  let B₁ : ℝ := Real.log 1728
  let K : ℝ := 2 * Real.log (G_card : ℝ) / Real.log 2 + 1
  have hK_pos : 0 < K := by positivity
  let B₂ : ℝ := 18 * Real.sqrt K + 7 * Real.sqrt (Real.log (G_card : ℝ))
  have hB₂_nonneg : 0 ≤ B₂ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((|B₁| + B₂ + 1) / (3 * Real.log q)) ^ 2 + 2)
  let N : ℕ := max N₀ 2
  have hN1 : 1 ≤ N := by omega
  have hN_real : ((|B₁| + B₂ + 1) / (3 * Real.log q)) ^ 2 < (N : ℝ) :=
    lt_of_lt_of_le (lt_trans (lt_add_of_pos_right _ (by norm_num)) hN₀)
      (by exact_mod_cast le_max_left N₀ 2)
  have hsqrt_gt : (|B₁| + B₂ + 1) / (3 * Real.log q) < Real.sqrt (N : ℝ) :=
    Real.lt_sqrt_of_sq_lt hN_real
  have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog2_bound : ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ) ≤ K * (N : ℝ) := by
    have h1 : (Nat.log2 (G_card ^ N) : ℝ) ≤ Real.logb 2 ((G_card ^ N : ℕ) : ℝ) :=
      Real.log2_le_logb _
    rw [Real.logb, Nat.cast_pow, Real.log_pow] at h1
    have h0 : 0 ≤ (N : ℝ) * Real.log (G_card : ℝ) / Real.log 2 := by positivity
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    calc ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ)
        = (Nat.log2 (G_card ^ N) : ℝ) + 1 := by push_cast; ring
      _ ≤ (N : ℝ) * Real.log (G_card : ℝ) / Real.log 2 + 1 := by linarith
      _ ≤ 2 * ((N : ℝ) * Real.log (G_card : ℝ) / Real.log 2) + (N : ℝ) := by linarith
      _ = K * (N : ℝ) := by dsimp [K]; ring
  have hlog_KN : Real.log ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ) ≤
      2 * Real.sqrt K * Real.sqrt (N : ℝ) := by
    have hlpos : (0 : ℝ) < ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ) := by positivity
    calc Real.log ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ)
        ≤ Real.log (K * (N : ℝ)) := Real.log_le_log hlpos hlog2_bound
      _ ≤ 2 * Real.sqrt (K * (N : ℝ)) := real_log_le_two_sqrt (mul_pos hK_pos hN_pos)
      _ = 2 * Real.sqrt K * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul hK_pos.le]; ring
  have hC_pos : 0 < 1728 * ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ) ^ 9 *
      Real.exp (7 * Real.sqrt (Real.log ((G_card ^ N : ℕ) : ℝ))) := by positivity
  have hq_pos : 0 < q ^ (3 * N) := pow_pos (by linarith) _
  refine ⟨N, hN1, ?_⟩
  rw [← Real.log_lt_log_iff hC_pos hq_pos,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_pow]
  have hsqrt_G : Real.sqrt (Real.log ((G_card ^ N : ℕ) : ℝ)) =
      Real.sqrt (Real.log (G_card : ℝ)) * Real.sqrt (N : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (Nat.cast_nonneg N), mul_comm]
  have hlin : B₁ + 9 * Real.log ((Nat.log2 (G_card ^ N) + 1 : ℕ) : ℝ) +
      7 * Real.sqrt (Real.log ((G_card ^ N : ℕ) : ℝ)) ≤ (|B₁| + B₂) * Real.sqrt (N : ℝ) := by
    have hB1_le : B₁ ≤ |B₁| * Real.sqrt (N : ℝ) :=
      (le_abs_self B₁).trans (le_mul_of_one_le_right (abs_nonneg B₁) hsqrt_ge1)
    rw [hsqrt_G]
    dsimp only [B₁, B₂] at hB1_le ⊢
    nlinarith
  have hstrict : (|B₁| + B₂) * Real.sqrt (N : ℝ) < ((3 * N : ℕ) : ℝ) * Real.log q := by
    have h1 : |B₁| + B₂ < (3 * Real.log q) * Real.sqrt (N : ℝ) := by
      have hmul := (div_lt_iff₀ (mul_pos (by norm_num) hδ)).mp hsqrt_gt
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hN_pos)
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    calc (|B₁| + B₂) * Real.sqrt (N : ℝ)
        < (3 * Real.log q) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := h2
      _ = (3 * Real.log q) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = ((3 * N : ℕ) : ℝ) * Real.log q := by rw [hsq]; push_cast; ring
  exact lt_of_le_of_lt hlin hstrict

/-- **Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) Bounded-Exponent STPP Theorem**:
for every `M ≥ 2`, there exists `c ∈ (0, 1)` such that for every finite abelian group `G`
satisfying `∀ g : G, M • g = 0` and every STPP family `(I, A, B, C)` in `G`,
`∑ i ∈ I, (|A i| * |B i| * |C i|) ^ (2 / 3) ≤ |G| ^ (1 - c)`. -/
theorem exists_exponent_sub_stpp_bound (M : ℕ) (hM : 2 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ {G ι : Type*} [AddCommGroup G] [Fintype G],
        (∀ g : G, M • g = 0) →
        ∀ {I : Finset ι} {A B C : ι → Finset G},
          AddGroup.IsSimultaneousTPP I A B C →
          ∑ i ∈ I, (((A i).card : ℝ) * ((B i).card : ℝ) * ((C i).card : ℝ)) ^ (2 / 3 : ℝ) ≤
            (Fintype.card G : ℝ) ^ (1 - c) := by
  obtain ⟨hc_pos, hc_lt1⟩ := stppExponentSaving_pos_lt_one hM
  refine ⟨stppExponentSaving M, hc_pos, hc_lt1, ?_⟩
  intro G ι _ _ hG_exp I A B C hSTPP
  classical
  let weight : ι → ℝ := fun i ↦
    (((A i).card : ℝ) * ((B i).card : ℝ) * ((C i).card : ℝ)) ^ (2 / 3 : ℝ)
  have hw_nonneg : ∀ i : ι, 0 ≤ weight i := fun i ↦
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) _
  let S : ℝ := ∑ i ∈ I, weight i
  by_cases hG1 : Fintype.card G = 1
  · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1.le
    let I₀ := I.filter fun i ↦ (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty
    have hI₀_sub : I₀.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      obtain ⟨ai, hai⟩ := hi'.1
      obtain ⟨bi, hbi⟩ := hi'.2.1
      obtain ⟨bj, hbj⟩ := hj'.2.1
      obtain ⟨cj, hcj⟩ := hj'.2.2
      obtain ⟨aj, haj⟩ := hj'.1
      have h0 : aj + -ai + (bi + -bj) + (cj + -cj) = 0 := Subsingleton.elim _ _
      exact (hSTPP i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        j (Finset.mem_filter.mp hj).1 aj haj ai hai bi hbi bj hbj cj hcj cj hcj h0).1
    have hsum_I₀ : S ≤ 1 := by
      calc S = ∑ i ∈ I₀, weight i := by
            dsimp only [S]
            rw [← Finset.sum_filter_add_sum_filter_not I
              (fun i ↦ (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty) weight]
            have hz : ∑ i ∈ I.filter
                (fun i ↦ ¬ ((A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty)),
                weight i = 0 := Finset.sum_eq_zero fun i hi ↦ by
              dsimp only [weight]
              rcases not_and_or.mp (Finset.mem_filter.mp hi).2 with hA | hBC
              · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
              · rcases not_and_or.mp hBC with hB | hC
                · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp
                · rw [Finset.not_nonempty_iff_eq_empty.mp hC]; simp
            rw [hz, add_zero]
        _ ≤ ∑ _i ∈ I₀, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 : (A i).card ≤ 1 := (A i).card_le_univ.trans_eq hG1
            have h2 : (B i).card ≤ 1 := (B i).card_le_univ.trans_eq hG1
            have h3 : (C i).card ≤ 1 := (C i).card_le_univ.trans_eq hG1
            have hm : ((A i).card : ℝ) * ((B i).card : ℝ) * ((C i).card : ℝ) ≤ 1 := by
              exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
            exact (Real.rpow_le_rpow (by positivity) hm (by norm_num)).trans_eq
              (Real.one_rpow (2 / 3 : ℝ))
        _ = (I₀.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hI₀_sub
    simpa [hG1] using hsum_I₀
  · have hG2 : 2 ≤ Fintype.card G := by have := Fintype.card_pos (α := G); omega
    by_contra hlt
    push Not at hlt
    let target : ℝ := (Fintype.card G : ℝ) ^ (1 - stppExponentSaving M)
    have htarget_pos : 0 < target := Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
    have hq : 1 < S / target := (one_lt_div htarget_pos).mpr hlt
    obtain ⟨N, _, hN_lt⟩ := subexponential_lt_exponential hG2 hq
    let G_N := Fin N → G
    let I_N := Fintype.piFinset fun _ : Fin N ↦ I
    let A_N : (Fin N → ι) → Finset G_N := fun p ↦ Fintype.piFinset fun n ↦ A (p n)
    let B_N : (Fin N → ι) → Finset G_N := fun p ↦ Fintype.piFinset fun n ↦ B (p n)
    let C_N : (Fin N → ι) → Finset G_N := fun p ↦ Fintype.piFinset fun n ↦ C (p n)
    have hSTPP_N : AddGroup.IsSimultaneousTPP I_N A_N B_N C_N := hSTPP.piFin
    obtain ⟨J, _, u, v, w, hdiag_J, hbehrend⟩ := exists_diag_zeroSum_of_isSimultaneousTPP hSTPP_N
    have hSN : ∑ p ∈ I_N, (((A_N p).card : ℝ) * ((B_N p).card : ℝ) * ((C_N p).card : ℝ)) ^
        (2 / 3 : ℝ) = S ^ N := by
      have hterm : ∀ p : Fin N → ι,
          (((A_N p).card : ℝ) * ((B_N p).card : ℝ) * ((C_N p).card : ℝ)) ^ (2 / 3 : ℝ) =
            ∏ n : Fin N, weight (p n) := fun p ↦ by
        dsimp only [A_N, B_N, C_N, G_N]
        simp only [Fintype.card_piFinset, Nat.cast_prod]
        have hmul : (∏ x : Fin N, ((A (p x)).card : ℝ)) *
            (∏ x : Fin N, ((B (p x)).card : ℝ)) * (∏ x : Fin N, ((C (p x)).card : ℝ)) =
            ∏ x : Fin N, (((A (p x)).card : ℝ) * ((B (p x)).card : ℝ) * ((C (p x)).card : ℝ)) := by
          simp_rw [← Finset.prod_mul_distrib]
        rw [hmul]
        exact real_finset_prod_rpow Finset.univ _ (fun n _ ↦ by positivity) (2 / 3 : ℝ)
      simp_rw [hterm]
      exact (Finset.sum_pow' I weight N).symm
    have hGN_exp : ∀ x : G_N × G_N × G_N, M • x = 0 := fun ⟨x₁, x₂, x₃⟩ ↦
      Prod.ext (funext fun n ↦ hG_exp (x₁ n))
        (Prod.ext (funext fun n ↦ hG_exp (x₂ n)) (funext fun n ↦ hG_exp (x₃ n)))
    have hJ_bound := card_le_three_mul_card_rpow_of_diagZeroSum hM hGN_exp u v w hdiag_J
    have hcard_GN3 : (Fintype.card (G_N × G_N × G_N) : ℝ) = ((Fintype.card G : ℝ) ^ N) ^ 3 := by
      simp only [G_N, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      push_cast; ring
    have htarget_pow : (((Fintype.card G : ℝ) ^ N) ^ 3) ^ (1 - stppExponentSaving M) =
        target ^ (3 * N) := by
      have hG_nonneg : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
      rw [← Real.rpow_natCast ((Fintype.card G : ℝ) ^ N) 3,
        ← Real.rpow_natCast (Fintype.card G : ℝ) N,
        ← Real.rpow_mul hG_nonneg, ← Real.rpow_mul hG_nonneg,
        ← Real.rpow_natCast target (3 * N),
        show target = (Fintype.card G : ℝ) ^ (1 - stppExponentSaving M) from rfl,
        ← Real.rpow_mul hG_nonneg]
      congr 1; push_cast; ring
    have hcard_GN : Fintype.card G_N = Fintype.card G ^ N := by simp [G_N, Fintype.card_pi]
    rw [hSN, hcard_GN] at hbehrend
    rw [hcard_GN3, htarget_pow] at hJ_bound
    have hS3N : S ^ (3 * N) ≤ 1728 * ((Nat.log2 (Fintype.card G ^ N) + 1 : ℕ) : ℝ) ^ 9 *
        Real.exp (7 * Real.sqrt (Real.log ((Fintype.card G ^ N : ℕ) : ℝ))) * target ^ (3 * N) := by
      have hpow : (S ^ N) ^ 3 = S ^ (3 * N) := by rw [← pow_mul, mul_comm N 3]
      have hpos : 0 ≤ 576 * ((Nat.log2 (Fintype.card G ^ N) + 1 : ℕ) : ℝ) ^ 9 *
          Real.exp (7 * Real.sqrt (Real.log ((Fintype.card G ^ N : ℕ) : ℝ))) := by positivity
      calc S ^ (3 * N) = (S ^ N) ^ 3 := hpow.symm
        _ ≤ 576 * ((Nat.log2 (Fintype.card G ^ N) + 1 : ℕ) : ℝ) ^ 9 *
              Real.exp (7 * Real.sqrt (Real.log ((Fintype.card G ^ N : ℕ) : ℝ))) *
              (Fintype.card J : ℝ) := hbehrend
        _ ≤ 576 * ((Nat.log2 (Fintype.card G ^ N) + 1 : ℕ) : ℝ) ^ 9 *
              Real.exp (7 * Real.sqrt (Real.log ((Fintype.card G ^ N : ℕ) : ℝ))) *
              (3 * target ^ (3 * N)) := mul_le_mul_of_nonneg_left hJ_bound hpos
        _ = 1728 * ((Nat.log2 (Fintype.card G ^ N) + 1 : ℕ) : ℝ) ^ 9 *
              Real.exp (7 * Real.sqrt (Real.log ((Fintype.card G ^ N : ℕ) : ℝ))) *
              target ^ (3 * N) := by ring
    have hdiv : (S / target) ^ (3 * N) ≤
        1728 * ((Nat.log2 (Fintype.card G ^ N) + 1 : ℕ) : ℝ) ^ 9 *
          Real.exp (7 * Real.sqrt (Real.log ((Fintype.card G ^ N : ℕ) : ℝ))) := by
      rw [div_pow, div_le_iff₀ (pow_pos htarget_pos _)]
      exact hS3N
    linarith

end AddCommGroup

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `AddGroup.IsSimultaneousTPP`: on `ZMod 3` with `I = {0}`,
`A 0 = {0, 1}`, `B 0 = {0}`, `C 0 = {0}` satisfies additive STPP. -/
theorem addGroup_isSimultaneousTPP_zmod3_witness :
    AddGroup.IsSimultaneousTPP ({0} : Finset (Fin 1))
      (fun _ ↦ ({0, 1} : Finset (ZMod 3)))
      (fun _ ↦ ({0} : Finset (ZMod 3)))
      (fun _ ↦ ({0} : Finset (ZMod 3))) := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  rw [Finset.mem_singleton] at hi hj hk hbi hbj hcj hck
  subst hi hj hk hbi hbj hcj hck
  simp only [add_neg_cancel, add_zero] at heq
  exact ⟨rfl, rfl, eq_of_add_neg_eq_zero heq, rfl, rfl⟩

/-- Multi-index positive witness for `AddGroup.IsSimultaneousTPP`: on `ZMod 5` with `I = {0, 1}`,
`A = ![{0}, {0}]`, `B = ![{0}, {1}]`, `C = ![{0}, {2}]` satisfies additive STPP. -/
theorem addGroup_isSimultaneousTPP_zmod5_two_index_witness :
    AddGroup.IsSimultaneousTPP ({0, 1} : Finset (Fin 2))
      (fun _ ↦ ({0} : Finset (ZMod 5)))
      (fun i ↦ ({((i : ℕ) : ZMod 5)} : Finset (ZMod 5)))
      (fun i ↦ ({((2 * (i : ℕ) : ℕ) : ZMod 5)} : Finset (ZMod 5))) := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  rw [Finset.mem_singleton] at hak hai hbi hbj hcj hck
  subst hak hai hbi hbj hcj hck
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (try exact ⟨rfl, rfl, rfl, rfl, rfl⟩) <;>
    exact absurd heq (by decide)

/-- Positive witness for multiplicative `Group.IsSimultaneousTPP` on `Multiplicative (ZMod 3)`. -/
theorem group_isSimultaneousTPP_multiplicative_zmod3_witness :
    Group.IsSimultaneousTPP ({0} : Finset (Fin 1))
      (fun _ ↦ ({1, Multiplicative.ofAdd (1 : ZMod 3)} : Finset (Multiplicative (ZMod 3))))
      (fun _ ↦ ({1} : Finset (Multiplicative (ZMod 3))))
      (fun _ ↦ ({1} : Finset (Multiplicative (ZMod 3)))) := by
  intro i hi j hj k hk a_k hak a_i hai b_i hbi b_j hbj c_j hcj c_k hck heq
  rw [Finset.mem_singleton] at hi hj hk hbi hbj hcj hck
  subst hi hj hk hbi hbj hcj hck
  simp only [mul_inv_cancel, mul_one] at heq
  exact ⟨rfl, rfl, eq_of_mul_inv_eq_one heq, rfl, rfl⟩

/-- Negative witness for `AddGroup.IsSimultaneousTPP`: on `ZMod 3` with `I = {0, 1}` and
`A i = B i = C i = {i}`, the triple `(i, j, k) = (0, 1, 0)` violates `i = j`. -/
theorem not_addGroup_isSimultaneousTPP_overlap_witness :
    ¬ AddGroup.IsSimultaneousTPP ({0, 1} : Finset (Fin 2))
      (fun i ↦ ({((i : ℕ) : ZMod 3)} : Finset (ZMod 3)))
      (fun i ↦ ({((i : ℕ) : ZMod 3)} : Finset (ZMod 3)))
      (fun i ↦ ({((i : ℕ) : ZMod 3)} : Finset (ZMod 3))) := by
  intro h
  have heq : (0 : ZMod 3) + -(0 : ZMod 3) + ((0 : ZMod 3) + -(1 : ZMod 3)) +
      ((1 : ZMod 3) + -(0 : ZMod 3)) = 0 := by decide
  have hij := (h 0 (by simp) 1 (by simp) 0 (by simp)
    0 (by simp) 0 (by simp) 0 (by simp) 1 (by simp) 1 (by simp) 0 (by simp) heq).1
  exact absurd hij (by decide)

end Witnesses
