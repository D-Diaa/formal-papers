module

public import PaperLib.Analysis.BanachLocalTheory.TwoThreeLattice

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Krivine Power-Law Extraction (Link 4)

This module proves **Link 4 (`exists_power_spreadingNorm`)** of Krivine's finite-representability
argument: given a `ζ`-unconditional spreading norm `μ` finitely representable in a Banach space `X`
of cotype `q₁` with upper block growth `μ (constBlock 𝕜 m) ≤ C_α * m ^ α'`, there exist
`p ∈ [1 / α', q₁]` and a `ζ`-unconditional spreading norm `ν` finitely representable in `X`
satisfying the exact power law `ν (indicatorVec 𝕜 S) = |S| ^ (1 / p)` for every `S : Finset ℕ`.

The proof runs Krivine's base-2 `2^a 3^b` lattice interleaving at exponents `γ_j = β - δ_j ↑ β`
(where `β` is the infimal growth exponent of `μ (constBlock 𝕜 m)`), extracts an ultrafilter limit
`ν` satisfying `ν (repBlock 2 n a) = 2^β * ν a` and `ν (repBlock 3 n a) = 3^β * ν a`, and uses
multiplicative `2^c 3^d` sandwiching to deduce the exact power law on all indicator vectors.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

section PowerExtraction

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma nat_cube_le_six_mul_two_pow (m : ℕ) : m ^ 3 ≤ 6 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have h1 : (m + 4 + 1) ^ 3 ≤ 2 * (m + 4) ^ 3 := by
        have hid : 2 * (m + 4) ^ 3 = (m + 4 + 1) ^ 3 + (m ^ 3 + 9 * m ^ 2 + 21 * m + 3) := by ring
        omega
      have hih : (m + 4) ^ 3 ≤ 6 * 2 ^ (m + 4) := ih
      calc (m + 4 + 1) ^ 3 ≤ 2 * (m + 4) ^ 3 := h1
        _ ≤ 2 * (6 * 2 ^ (m + 4)) := Nat.mul_le_mul_left 2 hih
        _ = 6 * 2 ^ (m + 4 + 1) := by rw [pow_succ]; ring

private lemma pow_clog_two_le_two_mul (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have hlt : 1 < m := by omega
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hlt
    have hprev : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self 2 hlt
    have hsplit : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega

private lemma stretchBlock_add {m : ℕ} (hm : 0 < m) (u v : ℕ →₀ 𝕜) :
    stretchBlock m (u + v) = stretchBlock m u + stretchBlock m v := by
  ext k
  simp [stretchBlock_apply hm]

private lemma repBlock_constBlock (k m : ℕ) (hm : 0 < m) :
    repBlock k m (constBlock 𝕜 m) = constBlock 𝕜 (k * m) := by
  ext i
  rw [repBlock_apply (by rw [constBlock_support]) hm, constBlock_apply, constBlock_apply]
  have hiff : i / m < k ↔ i < k * m := Nat.div_lt_iff_lt_mul hm
  have hmod : i % m < m := Nat.mod_lt i hm
  by_cases h : i < k * m
  · have h1 : i / m < k := hiff.2 h
    simp [h, h1, hmod]
  · have h1 : ¬i / m < k := fun hlt ↦ h (hiff.1 hlt)
    simp [h, h1]

/-- Sub-exponential growth of `μ (twoThreeVec L γ (twoThreeLattice L))` from an upper exponent
bound `μ (constBlock m) ≤ B_up * m^(γ + 2 * δ)`. -/
private lemma twoThreeVec_le_subexp (μ : SpreadingNorm 𝕜) {γ δ B_up : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B_up)
    (hup : ∀ m : ℕ, 1 ≤ m → μ (constBlock 𝕜 m) ≤ B_up * (m : ℝ) ^ (γ + 2 * δ)) (L : ℕ) :
    μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) ≤
      B_up * (L : ℝ) ^ 2 * (2 : ℝ) ^ (2 * δ * (L : ℝ)) := by
  have hsum : μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) ≤
      ∑ z ∈ twoThreeLattice L,
        (twoThreeWeight z : ℝ) ^ (-γ) * μ (indicatorVec 𝕜 (twoThreeSlot L z)) := by
    rw [twoThreeVec_eq_sum]
    refine (μ.sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [μ.smul, RCLike.norm_ofReal,
      abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (twoThreeWeight_pos z)) (-γ))]
  have hterm : ∀ z ∈ twoThreeLattice L,
      (twoThreeWeight z : ℝ) ^ (-γ) * μ (indicatorVec 𝕜 (twoThreeSlot L z)) ≤
        B_up * (2 : ℝ) ^ (2 * δ * (L : ℝ)) := by
    intro z hz
    have hw_pos : (0 : ℝ) < (twoThreeWeight z : ℝ) := Nat.cast_pos.2 (twoThreeWeight_pos z)
    rw [μ.indicatorVec_eq_constBlock, twoThreeSlot_card]
    have h1 := hup (twoThreeWeight z) (twoThreeWeight_pos z)
    have h2 : (twoThreeWeight z : ℝ) ^ (-γ) * μ (constBlock 𝕜 (twoThreeWeight z)) ≤
        B_up * (twoThreeWeight z : ℝ) ^ (2 * δ) := by
      calc (twoThreeWeight z : ℝ) ^ (-γ) * μ (constBlock 𝕜 (twoThreeWeight z))
          ≤ (twoThreeWeight z : ℝ) ^ (-γ) * (B_up * (twoThreeWeight z : ℝ) ^ (γ + 2 * δ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hw_pos _).le
        _ = B_up * ((twoThreeWeight z : ℝ) ^ (-γ) * (twoThreeWeight z : ℝ) ^ (γ + 2 * δ)) := by
            ring
        _ = B_up * (twoThreeWeight z : ℝ) ^ (2 * δ) := by
            rw [← Real.rpow_add hw_pos, neg_add_cancel_left]
    have hw_le : (twoThreeWeight z : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (twoThreeLattice_weight_lt hz).le
    have hpow : (twoThreeWeight z : ℝ) ^ (2 * δ) ≤ (2 : ℝ) ^ (2 * δ * (L : ℝ)) := by
      calc (twoThreeWeight z : ℝ) ^ (2 * δ)
          ≤ ((2 : ℝ) ^ L) ^ (2 * δ) :=
            Real.rpow_le_rpow hw_pos.le hw_le (by positivity)
        _ = ((2 : ℝ) ^ (L : ℝ)) ^ (2 * δ) := by rw [Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((L : ℝ) * (2 * δ)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (2 * δ * (L : ℝ)) := by ring_nf
    exact h2.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hcard : ((twoThreeLattice L).card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hsub : twoThreeLattice L ⊆ (range L) ×ˢ (range L) := twoThreeLattice_subset_prod L
    have hle : (twoThreeLattice L).card ≤ L * L := by
      calc (twoThreeLattice L).card ≤ ((range L) ×ˢ (range L)).card := card_le_card hsub
        _ = L * L := by simp
    have hcast : ((twoThreeLattice L).card : ℝ) ≤ ((L * L : ℕ) : ℝ) := Nat.cast_le.2 hle
    simpa [sq] using hcast
  calc μ (twoThreeVec 𝕜 L γ (twoThreeLattice L))
      ≤ ∑ _z ∈ twoThreeLattice L, (B_up * (2 : ℝ) ^ (2 * δ * (L : ℝ))) :=
        hsum.trans (sum_le_sum hterm)
    _ = ((twoThreeLattice L).card : ℝ) * (B_up * (2 : ℝ) ^ (2 * δ * (L : ℝ))) := by simp
    _ ≤ (L : ℝ) ^ 2 * (B_up * (2 : ℝ) ^ (2 * δ * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = B_up * (L : ℝ) ^ 2 * (2 : ℝ) ^ (2 * δ * (L : ℝ)) := by ring

/-- Below the infimal exponent `β`, `μ (twoThreeVec L γ (twoThreeLattice L))` diverges to `+∞`. -/
private lemma twoThreeVec_diverges_below (μ : SpreadingNorm 𝕜) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hnot : ∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B * (m : ℝ) ^ γ < μ (constBlock 𝕜 m)) (R : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → R < μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) := by
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  obtain ⟨m, hm1, hm_gt⟩ := hnot (2 * R')
  set a : ℕ := Nat.clog 2 m
  set w : ℕ := twoThreeWeight (a, 0)
  have hw_eq : w = 2 ^ a := by dsimp [w]; rw [twoThreeWeight_eq]; ring
  have hm_le_w : m ≤ w := by rw [hw_eq]; exact Nat.le_pow_clog (by norm_num) m
  have hw_le_2m : w ≤ 2 * m := by rw [hw_eq]; exact pow_clog_two_le_two_mul m hm1
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.2 (twoThreeWeight_pos (a, 0))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hw_pow_le : (w : ℝ) ^ γ ≤ 2 * (m : ℝ) ^ γ := by
    have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
      calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
        _ = 2 := Real.rpow_one 2
    calc (w : ℝ) ^ γ ≤ ((2 * m : ℕ) : ℝ) ^ γ :=
          Real.rpow_le_rpow hw_pos.le (Nat.cast_le.2 hw_le_2m) hγ0.le
      _ = (2 : ℝ) ^ γ * (m : ℝ) ^ γ := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hm_pos.le]
      _ ≤ 2 * (m : ℝ) ^ γ := mul_le_mul_of_nonneg_right h2γ (Real.rpow_pos_of_pos hm_pos γ).le
  refine ⟨a + 1, by omega, fun L hL ↦ ?_⟩
  have hmem : (a, 0) ∈ twoThreeLattice L := by
    rw [mem_twoThreeLattice_iff]
    change w < 2 ^ L
    rw [hw_eq]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmono : μ (twoThreeVec 𝕜 L γ {(a, 0)}) ≤ μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) :=
    μ.twoThreeVec_mono_subset (singleton_subset_iff.2 hmem) Subset.rfl
  have hsing : μ (twoThreeVec 𝕜 L γ {(a, 0)}) = (w : ℝ) ^ (-γ) * μ (constBlock 𝕜 w) := by
    rw [twoThreeVec_eq_sum, sum_singleton, μ.smul, RCLike.norm_ofReal,
      abs_of_pos (Real.rpow_pos_of_pos hw_pos (-γ)), μ.indicatorVec_eq_constBlock,
      twoThreeSlot_card]
  have hR'_lt : R' < (w : ℝ) ^ (-γ) * μ (constBlock 𝕜 w) := by
    have hblock : μ (constBlock 𝕜 m) ≤ μ (constBlock 𝕜 w) := μ.constBlock_mono hm_le_w
    have h1 : R' * (w : ℝ) ^ γ < μ (constBlock 𝕜 w) := by
      calc R' * (w : ℝ) ^ γ ≤ R' * (2 * (m : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left hw_pow_le hR'.le
        _ = 2 * R' * (m : ℝ) ^ γ := by ring
        _ < μ (constBlock 𝕜 m) := hm_gt
        _ ≤ μ (constBlock 𝕜 w) := hblock
    calc R' = (w : ℝ) ^ (-γ) * (R' * (w : ℝ) ^ γ) := by
          rw [← mul_assoc, mul_comm ((w : ℝ) ^ (-γ)) R', mul_assoc, ← Real.rpow_add hw_pos,
            neg_add_cancel, Real.rpow_zero, mul_one]
      _ < (w : ℝ) ^ (-γ) * μ (constBlock 𝕜 w) :=
          mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hw_pos (-γ))
  exact lt_of_le_of_lt (le_max_left R 1) (hR'_lt.trans_le (hsing ▸ hmono))

/-- For `L = 2 * (r + 1)` with small shell and small edge strips, interleaving with
`twoThreeVec L γ (twoThreeLattice L)` satisfies approximate `2^γ`- and `3^γ`-scaling on `repBlock`.
-/
private lemma interleave_repBlock_approx (μ : SpreadingNorm 𝕜) {γ η : ℝ}
    (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (_hη : 0 < η) {r c d : ℕ} (hr : 1 ≤ r)
    (hcd : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1))
    (hshell : μ (twoThreeVec 𝕜 (2 * (r + 1)) γ
        (twoThreeLattice (2 * (r + 1)) \ twoThreeLattice (2 * r))) ≤
      η * μ (twoThreeVec 𝕜 (2 * (r + 1)) γ (twoThreeLattice (2 * (r + 1)))))
    (hedgeA : μ (twoThreeVec 𝕜 (2 * (r + 1)) γ
        ((twoThreeLattice (2 * (r + 1))).filter (fun z ↦ z.1 < 2))) ≤
      η * μ (twoThreeVec 𝕜 (2 * (r + 1)) γ (twoThreeLattice (2 * (r + 1)))))
    (hedgeB : μ (twoThreeVec 𝕜 (2 * (r + 1)) γ
        ((twoThreeLattice (2 * (r + 1))).filter (fun z ↦ z.2 < 2))) ≤
      η * μ (twoThreeVec 𝕜 (2 * (r + 1)) γ (twoThreeLattice (2 * (r + 1)))))
    {n : ℕ} (hn : 0 < n) {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) :
    let L := 2 * (r + 1)
    let u := twoThreeVec 𝕜 L γ (twoThreeLattice L)
    let hu0 : 0 < μ u := lt_of_lt_of_le one_pos (μ.one_le_twoThreeVec_lattice (by omega) γ)
    let m := 2 ^ c * 3 ^ d
    |μ.interleaveNorm u hu0 (repBlock m n a) - (m : ℝ) ^ γ * μ.interleaveNorm u hu0 a| ≤
      3 * (m : ℝ) * (∑ i ∈ a.support, ‖a i‖) * η := by
  intro L u hu0 m
  have hm : 0 < m := by positivity
  let S_all : Finset (ℕ × ℕ) := twoThreeLattice L
  let S_in : Finset (ℕ × ℕ) := twoThreeLattice (2 * r)
  let shift : ℕ × ℕ → ℕ × ℕ := fun z ↦ (z.1 + c, z.2 + d)
  let S_sh : Finset (ℕ × ℕ) := S_in.image shift
  have hS_in_sub : S_in ⊆ S_all := twoThreeLattice_mono (by omega)
  have hm_le_4 : m ≤ 4 := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [m]
  have hS_sh_sub : S_sh ⊆ S_all := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    rw [mem_twoThreeLattice_iff] at hz ⊢
    have hmul : twoThreeWeight (shift z) = m * twoThreeWeight z := twoThreeWeight_add z c d
    rw [hmul]
    have h4 : 2 ^ L = 4 * 2 ^ (2 * r) := by
      dsimp only [L]; rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
    rw [h4]
    nlinarith
  let u_in : ℕ →₀ 𝕜 := twoThreeVec 𝕜 L γ S_in
  let u_sh : ℕ →₀ 𝕜 := twoThreeVec 𝕜 L γ S_sh
  let u_shell : ℕ →₀ 𝕜 := twoThreeVec 𝕜 L γ (S_all \ S_in)
  let u_rem : ℕ →₀ 𝕜 := twoThreeVec 𝕜 L γ (S_all \ S_sh)
  have hu_split1 : u = u_in + u_shell := (twoThreeVec_add_sdiff L γ hS_in_sub).symm
  have hu_split2 : u = u_sh + u_rem := (twoThreeVec_add_sdiff L γ hS_sh_sub).symm
  have hrem_bound : μ u_rem ≤ 2 * η * μ u := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let E := S_all.filter (fun z ↦ z.1 < 2)
      have hsub : S_all \ S_sh ⊆ E ∪ (S_all \ S_in) := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        rw [mem_union, Finset.mem_sdiff]
        by_cases hw1 : w.1 < 2
        · exact Or.inl (mem_filter.2 ⟨hw.1, hw1⟩)
        · refine Or.inr ⟨hw.1, fun hwin ↦ hw.2 ?_⟩
          have hz_in : (w.1 - 1, w.2) ∈ S_in := by
            rw [mem_twoThreeLattice_iff] at hwin ⊢
            have hrel : twoThreeWeight w = 2 * twoThreeWeight (w.1 - 1, w.2) := by
              have h := twoThreeWeight_add (w.1 - 1, w.2) 1 0
              have hw1' : w.1 - 1 + 1 = w.1 := by omega
              simpa [hw1'] using h
            omega
          exact mem_image.2 ⟨(w.1 - 1, w.2), hz_in, by
            dsimp only [shift]; exact Prod.ext (by omega) (by omega)⟩
      have h1 : μ u_rem ≤ μ (twoThreeVec 𝕜 L γ (E ∪ (S_all \ S_in))) :=
        μ.twoThreeVec_mono_subset hsub (union_subset (filter_subset _ _) sdiff_subset)
      have h2 : μ (twoThreeVec 𝕜 L γ (E ∪ (S_all \ S_in))) ≤
          μ (twoThreeVec 𝕜 L γ E) + μ u_shell := by
        have hsubE : E ⊆ E ∪ (S_all \ S_in) := subset_union_left
        rw [← twoThreeVec_add_sdiff L γ hsubE]
        refine (μ.triangle _ _).trans ?_
        have hdiff : (E ∪ (S_all \ S_in)) \ E ⊆ S_all \ S_in := by
          intro z hz
          rw [Finset.mem_sdiff, mem_union] at hz
          exact hz.1.resolve_left hz.2
        exact add_le_add le_rfl (μ.twoThreeVec_mono_subset hdiff sdiff_subset)
      exact h1.trans (h2.trans (by linarith [hedgeA, hshell]))
    · let E := S_all.filter (fun z ↦ z.2 < 2)
      have hsub : S_all \ S_sh ⊆ E ∪ (S_all \ S_in) := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        rw [mem_union, Finset.mem_sdiff]
        by_cases hw2 : w.2 < 2
        · exact Or.inl (mem_filter.2 ⟨hw.1, hw2⟩)
        · refine Or.inr ⟨hw.1, fun hwin ↦ hw.2 ?_⟩
          have hz_in : (w.1, w.2 - 1) ∈ S_in := by
            rw [mem_twoThreeLattice_iff] at hwin ⊢
            have hrel : twoThreeWeight w = 3 * twoThreeWeight (w.1, w.2 - 1) := by
              have h := twoThreeWeight_add (w.1, w.2 - 1) 0 1
              have hw2' : w.2 - 1 + 1 = w.2 := by omega
              simpa [hw2'] using h
            omega
          exact mem_image.2 ⟨(w.1, w.2 - 1), hz_in, by
            dsimp only [shift]; exact Prod.ext (by omega) (by omega)⟩
      have h1 : μ u_rem ≤ μ (twoThreeVec 𝕜 L γ (E ∪ (S_all \ S_in))) :=
        μ.twoThreeVec_mono_subset hsub (union_subset (filter_subset _ _) sdiff_subset)
      have h2 : μ (twoThreeVec 𝕜 L γ (E ∪ (S_all \ S_in))) ≤
          μ (twoThreeVec 𝕜 L γ E) + μ u_shell := by
        have hsubE : E ⊆ E ∪ (S_all \ S_in) := subset_union_left
        rw [← twoThreeVec_add_sdiff L γ hsubE]
        refine (μ.triangle _ _).trans ?_
        have hdiff : (E ∪ (S_all \ S_in)) \ E ⊆ S_all \ S_in := by
          intro z hz
          rw [Finset.mem_sdiff, mem_union] at hz
          exact hz.1.resolve_left hz.2
        exact add_le_add le_rfl (μ.twoThreeVec_mono_subset hdiff sdiff_subset)
      exact h1.trans (h2.trans (by linarith [hedgeB, hshell]))
  have hrep_supp : (repBlock m n a).support ⊆ range (m * n) := repBlock_support_subset ha hn
  rw [μ.interleaveNorm_apply u hu0 hrep_supp (Nat.mul_pos hm hn),
    μ.interleaveNorm_apply u hu0 ha hn,
    contigBlock_repBlock_eq_stretchBlock ha hm hn]
  have hstep1 : |μ (contigBlock n a (stretchBlock m u)) -
      μ (contigBlock n a (stretchBlock m u_in))| ≤
      (∑ i ∈ a.support, ‖a i‖) * ((m : ℝ) * (η * μ u)) := by
    have hdiff : contigBlock n a (stretchBlock m u) - contigBlock n a (stretchBlock m u_in) =
        contigBlock n a (stretchBlock m u_shell) := by
      rw [hu_split1, stretchBlock_add hm, contigBlock_add_right ha hn, add_sub_cancel_left]
    calc |μ (contigBlock n a (stretchBlock m u)) - μ (contigBlock n a (stretchBlock m u_in))|
        ≤ μ (contigBlock n a (stretchBlock m u) - contigBlock n a (stretchBlock m u_in)) :=
          μ.abs_sub_le _ _
      _ = μ (contigBlock n a (stretchBlock m u_shell)) := by rw [hdiff]
      _ ≤ (∑ i ∈ a.support, ‖a i‖) * μ (stretchBlock m u_shell) :=
          μ.contigBlock_le_sum_mul ha hn _
      _ ≤ (∑ i ∈ a.support, ‖a i‖) * ((m : ℝ) * μ u_shell) :=
          mul_le_mul_of_nonneg_left (μ.stretchBlock_le_mul hm u_shell)
            (sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ (∑ i ∈ a.support, ‖a i‖) * ((m : ℝ) * (η * μ u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshell (Nat.cast_nonneg m))
            (sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hstep2 : μ (contigBlock n a (stretchBlock m u_in)) =
      (m : ℝ) ^ γ * μ (contigBlock n a u_sh) :=
    μ.contigBlock_stretchBlock_twoThreeVec ha hn γ hS_in_sub hS_sh_sub
  have hmγ_le : (m : ℝ) ^ γ ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (m : ℝ) ^ γ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hγ1
      _ = (m : ℝ) := Real.rpow_one _
  have hstep3 : |(m : ℝ) ^ γ * μ (contigBlock n a u_sh) - (m : ℝ) ^ γ * μ (contigBlock n a u)| ≤
      (∑ i ∈ a.support, ‖a i‖) * ((m : ℝ) * (2 * η * μ u)) := by
    have hdiff : contigBlock n a u_sh - contigBlock n a u = -contigBlock n a u_rem := by
      rw [hu_split2, contigBlock_add_right ha hn]; abel
    have hinner : |μ (contigBlock n a u_sh) - μ (contigBlock n a u)| ≤
        (∑ i ∈ a.support, ‖a i‖) * (2 * η * μ u) := by
      calc |μ (contigBlock n a u_sh) - μ (contigBlock n a u)|
          ≤ μ (contigBlock n a u_sh - contigBlock n a u) := μ.abs_sub_le _ _
        _ = μ (contigBlock n a u_rem) := by rw [hdiff, μ.neg]
        _ ≤ (∑ i ∈ a.support, ‖a i‖) * μ u_rem := μ.contigBlock_le_sum_mul ha hn _
        _ ≤ (∑ i ∈ a.support, ‖a i‖) * (2 * η * μ u) :=
            mul_le_mul_of_nonneg_left hrem_bound (sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) γ)]
    calc (m : ℝ) ^ γ * |μ (contigBlock n a u_sh) - μ (contigBlock n a u)|
        ≤ (m : ℝ) * ((∑ i ∈ a.support, ‖a i‖) * (2 * η * μ u)) :=
          mul_le_mul hmγ_le hinner (abs_nonneg _) (Nat.cast_nonneg m)
      _ = (∑ i ∈ a.support, ‖a i‖) * ((m : ℝ) * (2 * η * μ u)) := by ring
  have hnum : |μ (contigBlock n a (stretchBlock m u)) - (m : ℝ) ^ γ * μ (contigBlock n a u)| ≤
      3 * (m : ℝ) * (∑ i ∈ a.support, ‖a i‖) * η * μ u := by
    have htri : |μ (contigBlock n a (stretchBlock m u)) - (m : ℝ) ^ γ * μ (contigBlock n a u)| ≤
        |μ (contigBlock n a (stretchBlock m u)) - μ (contigBlock n a (stretchBlock m u_in))| +
        |(m : ℝ) ^ γ * μ (contigBlock n a u_sh) - (m : ℝ) ^ γ * μ (contigBlock n a u)| := by
      rw [← hstep2]
      exact abs_sub_le _ _ _
    linarith
  have hdiv : μ (contigBlock n a (stretchBlock m u)) / μ u -
      (m : ℝ) ^ γ * (μ (contigBlock n a u) / μ u) =
      (μ (contigBlock n a (stretchBlock m u)) - (m : ℝ) ^ γ * μ (contigBlock n a u)) / μ u := by
    ring
  rw [hdiv, abs_div, abs_of_pos hu0]
  exact (div_le_iff₀ hu0).2 hnum

/-- Construct one approximate `2^γ`- and `3^γ`-scaling interleaved spreading norm at step `j`. -/
private lemma exists_approx_scaling_norm (μ : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    {ζ : 𝕜} (hζ : μ.IsPhaseUncond ζ)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hbelow : ∀ γ < β, ∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B * (m : ℝ) ^ γ < μ (constBlock 𝕜 m))
    (habove : ∀ γ > β, ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m → μ (constBlock 𝕜 m) ≤ B * (m : ℝ) ^ γ)
    (j : ℕ) :
    ∃ (γ : ℝ) (μ' : SpreadingNorm 𝕜),
      |γ - β| ≤ β / (2 * ((j : ℝ) + 2)) ∧
      μ'.FinRepIn X ∧ μ'.IsPhaseUncond ζ ∧
      (∀ (n : ℕ) (_hn : 0 < n) (a : ℕ →₀ 𝕜), a.support ⊆ range n →
        |μ' (repBlock 2 n a) - (2 : ℝ) ^ γ * μ' a| ≤
          6 * (∑ i ∈ a.support, ‖a i‖) / ((j : ℝ) + 1) ∧
        |μ' (repBlock 3 n a) - (3 : ℝ) ^ γ * μ' a| ≤
          9 * (∑ i ∈ a.support, ‖a i‖) / ((j : ℝ) + 1)) := by
  set η : ℝ := 1 / ((j : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hq₁_pos : 0 < q₁ := by linarith
  obtain ⟨M, hM1, hMη⟩ : ∃ M : ℕ, 1 ≤ M ∧ 4 * (C_q : ℝ) ≤ (M : ℝ) ^ (1 / q₁) * η := by
    set target : ℝ := max 1 ((4 * (C_q : ℝ) / η) ^ q₁)
    obtain ⟨M, hM⟩ := exists_nat_gt target
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
      exact_mod_cast this.le
    refine ⟨M, hM1, ?_⟩
    have h1 : (4 * (C_q : ℝ) / η) ^ q₁ ≤ (M : ℝ) := (le_max_right _ _).trans hM.le
    have h2 : 4 * (C_q : ℝ) / η ≤ (M : ℝ) ^ (1 / q₁) := by
      calc 4 * (C_q : ℝ) / η = ((4 * (C_q : ℝ) / η) ^ q₁) ^ (1 / q₁) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one]
        _ ≤ (M : ℝ) ^ (1 / q₁) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    exact (div_le_iff₀ hη).1 h2
  set δ : ℝ := min (β / (2 * ((j : ℝ) + 2))) (1 / (8 * ((M : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_β : δ ≤ β / (2 * ((j : ℝ) + 2)) := min_le_left _ _
  have hδ_le_M : δ ≤ 1 / (8 * ((M : ℝ) + 1)) := min_le_right _ _
  set γ : ℝ := β - δ
  have hγ_lt_β : γ < β := by linarith
  have hγ_pos : 0 < γ := by
    have : δ ≤ β / 2 := hδ_le_β.trans (div_le_div_of_nonneg_left hβ0.le (by positivity)
      (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]))
    linarith
  have hγ_le1 : γ ≤ 1 := by linarith
  obtain ⟨B_up, hB_up_pos, hup⟩ := habove (β + δ) (by linarith)
  have hup' : ∀ m : ℕ, 1 ≤ m → μ (constBlock 𝕜 m) ≤ B_up * (m : ℝ) ^ (γ + 2 * δ) := by
    intro m hm
    have heq : γ + 2 * δ = β + δ := by dsimp [γ]; ring
    rw [heq]; exact hup m hm
  obtain ⟨B, hB1, hB_bound⟩ : ∃ B : ℕ, 1 ≤ B ∧ 6 * (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) ≤ η / 2 := by
    set target : ℝ := max 1 ((12 * (C_q : ℝ) / η) ^ q₁)
    obtain ⟨B, hB⟩ := exists_nat_gt target
    have hB1 : 1 ≤ B := by
      have : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
      exact_mod_cast this.le
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
    refine ⟨B, hB1, ?_⟩
    have h1 : (12 * (C_q : ℝ) / η) ^ q₁ ≤ (B : ℝ) := (le_max_right _ _).trans hB.le
    have h2 : 12 * (C_q : ℝ) / η ≤ (B : ℝ) ^ (1 / q₁) := by
      calc 12 * (C_q : ℝ) / η = ((12 * (C_q : ℝ) / η) ^ q₁) ^ (1 / q₁) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one]
        _ ≤ (B : ℝ) ^ (1 / q₁) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : 6 * (C_q : ℝ) ≤ (η / 2) * (B : ℝ) ^ (1 / q₁) := by
      have := (div_le_iff₀ hη).1 h2; linarith
    rw [Real.rpow_neg hB_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hB_pos _)]
    linarith
  obtain ⟨C_A, hCA0, hCA⟩ := μ.twoThreeVec_edgeA_bound hFR hq₁ hCq hγ_pos.le
    (T := 2) (B := B) (by omega) hB1
  obtain ⟨C_B, hCB0, hCB⟩ := μ.twoThreeVec_edgeB_bound hFR hq₁ hCq hγ_pos.le
    (T := 2) (B := B) (by omega) hB1
  set R_edge : ℝ := 2 * max C_A C_B / η
  obtain ⟨L₀, hL₀1, hdiv⟩ :=
    twoThreeVec_diverges_below μ hγ_pos hγ_le1 (hbelow γ hγ_lt_β) R_edge
  set r_min : ℕ := L₀
  have hr_min1 : 1 ≤ r_min := hL₀1
  let F : ℕ → ℝ := fun L ↦ μ (twoThreeVec 𝕜 L γ (twoThreeLattice L))
  have hF_edge : ∀ L : ℕ, 2 * r_min ≤ L → max C_A C_B ≤ (η / 2) * F L := by
    intro L hL
    have hgt : R_edge < F L := hdiv L (by omega)
    have hmul : 2 * max C_A C_B < F L * η := (div_lt_iff₀ hη).1 hgt
    linarith
  -- Choose even `k = 2 * m` large enough so `F ((r_min + k * M) * 2) < 2^k * F (r_min * 2)`.
  set C_poly : ℝ := B_up * (2 * (1 + 2 * (M : ℝ))) ^ 2 * (2 : ℝ) ^ (4 * δ * (r_min : ℝ))
  obtain ⟨m_nat, hm_gt⟩ := exists_nat_gt (max (r_min : ℝ) (6 * C_poly + 1))
  have hm_ge_r : r_min ≤ m_nat := by
    have : (r_min : ℝ) < (m_nat : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    exact_mod_cast this.le
  have hm_pos : 1 ≤ m_nat := by omega
  have hm_gt_C : 6 * C_poly < (m_nat : ℝ) := by
    have : 6 * C_poly + 1 < (m_nat : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
    linarith
  set k : ℕ := 2 * m_nat
  have hgrowth : F ((r_min + k * M) * 2) < (2 : ℝ) ^ k * F (r_min * 2) := by
    have hF_sub := twoThreeVec_le_subexp μ hδ_pos hB_up_pos.le hup' ((r_min + k * M) * 2)
    have hL_le : (((r_min + k * M) * 2 : ℕ) : ℝ) ≤
        2 * (1 + 2 * (M : ℝ)) * (m_nat : ℝ) := by
      push_cast [k]
      have : (r_min : ℝ) ≤ (m_nat : ℝ) := Nat.cast_le.2 hm_ge_r
      nlinarith
    have hL_sq : (((r_min + k * M) * 2 : ℕ) : ℝ) ^ 2 ≤
        (2 * (1 + 2 * (M : ℝ))) ^ 2 * (m_nat : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (((r_min + k * M) * 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc (((r_min + k * M) * 2 : ℕ) : ℝ) ^ 2
          ≤ (2 * (1 + 2 * (M : ℝ)) * (m_nat : ℝ)) ^ 2 := by nlinarith
        _ = (2 * (1 + 2 * (M : ℝ))) ^ 2 * (m_nat : ℝ) ^ 2 := by ring
    have hexp_le : 2 * δ * (((r_min + k * M) * 2 : ℕ) : ℝ) ≤
        4 * δ * (r_min : ℝ) + (m_nat : ℝ) := by
      have h8 : 8 * δ * (M : ℝ) ≤ 1 := by
        have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have h1 : 8 * δ * ((M : ℝ) + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hδ_le_M (by norm_num : (0 : ℝ) ≤ 8)
          have h2 : 8 * (1 / (8 * ((M : ℝ) + 1))) * ((M : ℝ) + 1) = 1 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_right this hM_pos.le]
        nlinarith [hδ_pos]
      push_cast [k]
      nlinarith [show (0 : ℝ) ≤ (m_nat : ℝ) from Nat.cast_nonneg m_nat]
    have hpow_le : (2 : ℝ) ^ (2 * δ * (((r_min + k * M) * 2 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (4 * δ * (r_min : ℝ)) * (2 : ℝ) ^ m_nat := by
      calc (2 : ℝ) ^ (2 * δ * (((r_min + k * M) * 2 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ (4 * δ * (r_min : ℝ) + (m_nat : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (2 : ℝ) ^ (4 * δ * (r_min : ℝ)) * (2 : ℝ) ^ (m_nat : ℝ) :=
            Real.rpow_add two_pos _ _
        _ = (2 : ℝ) ^ (4 * δ * (r_min : ℝ)) * (2 : ℝ) ^ m_nat := by rw [Real.rpow_natCast]
    have hcube : (m_nat : ℝ) ^ 3 ≤ 6 * (2 : ℝ) ^ m_nat := by
      exact_mod_cast nat_cube_le_six_mul_two_pow m_nat
    have hlt_pow : C_poly * (m_nat : ℝ) ^ 2 < (2 : ℝ) ^ m_nat := by
      have hm_rpos : (0 : ℝ) < (m_nat : ℝ) := Nat.cast_pos.2 (by omega)
      have hmul : C_poly * (m_nat : ℝ) ^ 3 < (m_nat : ℝ) * (2 : ℝ) ^ m_nat := by
        calc C_poly * (m_nat : ℝ) ^ 3
            ≤ C_poly * (6 * (2 : ℝ) ^ m_nat) := mul_le_mul_of_nonneg_left hcube (by positivity)
          _ = (6 * C_poly) * (2 : ℝ) ^ m_nat := by ring
          _ < (m_nat : ℝ) * (2 : ℝ) ^ m_nat := mul_lt_mul_of_pos_right hm_gt_C (by positivity)
      have hmul' : (m_nat : ℝ) * (C_poly * (m_nat : ℝ) ^ 2) <
          (m_nat : ℝ) * (2 : ℝ) ^ m_nat := by linarith
      exact lt_of_mul_lt_mul_left hmul' hm_rpos.le
    have hF1 : 1 ≤ F (r_min * 2) := μ.one_le_twoThreeVec_lattice (by omega) γ
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ m_nat * (2 : ℝ) ^ m_nat := by
      dsimp only [k]; rw [show 2 * m_nat = m_nat + m_nat by omega, pow_add]
    have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m_nat := one_le_pow₀ (by norm_num)
    calc F ((r_min + k * M) * 2)
        ≤ B_up * (((r_min + k * M) * 2 : ℕ) : ℝ) ^ 2 *
            (2 : ℝ) ^ (2 * δ * (((r_min + k * M) * 2 : ℕ) : ℝ)) := hF_sub
      _ ≤ B_up * ((2 * (1 + 2 * (M : ℝ))) ^ 2 * (m_nat : ℝ) ^ 2) *
            ((2 : ℝ) ^ (4 * δ * (r_min : ℝ)) * (2 : ℝ) ^ m_nat) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hL_sq hB_up_pos.le) hpow_le
            (by positivity) (by positivity)
      _ = (C_poly * (m_nat : ℝ) ^ 2) * (2 : ℝ) ^ m_nat := by dsimp [C_poly]; ring
      _ < (2 : ℝ) ^ m_nat * (2 : ℝ) ^ m_nat := mul_lt_mul_of_pos_right hlt_pow (by positivity)
      _ = (2 : ℝ) ^ k := h2k.symm
      _ ≤ (2 : ℝ) ^ k * F (r_min * 2) := le_mul_of_one_le_right (by positivity) hF1
  obtain ⟨r, hr_ge, _, hshell⟩ := μ.twoThreeVec_shell_exists hFR hq₁ hCq γ
    (T := 2) (M := M) (r_min := r_min) (k := k) (by omega) hM1 hr_min1 (by omega) hη hMη hgrowth
  have hshell' : μ (twoThreeVec 𝕜 (2 * (r + 1)) γ
      (twoThreeLattice (2 * (r + 1)) \ twoThreeLattice (2 * r))) ≤
      η * μ (twoThreeVec 𝕜 (2 * (r + 1)) γ (twoThreeLattice (2 * (r + 1)))) := by
    simpa [mul_comm] using hshell
  set L : ℕ := 2 * (r + 1)
  have hL_ge : 2 * r_min ≤ L := by omega
  have hF_pos : 0 < F L := lt_of_lt_of_le one_pos (μ.one_le_twoThreeVec_lattice (by omega) γ)
  have hedgeA : μ (twoThreeVec 𝕜 L γ ((twoThreeLattice L).filter (fun z ↦ z.1 < 2))) ≤
      η * F L := by
    have h1 := hCA L
    have h2 := hF_edge L hL_ge
    have hCA_le : C_A ≤ (η / 2) * F L := (le_max_left C_A C_B).trans h2
    have hmul : 6 * (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) * F L ≤ (η / 2) * F L :=
      mul_le_mul_of_nonneg_right hB_bound hF_pos.le
    dsimp only [F] at hCA_le hmul ⊢
    linarith
  have hedgeB : μ (twoThreeVec 𝕜 L γ ((twoThreeLattice L).filter (fun z ↦ z.2 < 2))) ≤
      η * F L := by
    have h1 := hCB L
    have h2 := hF_edge L hL_ge
    have hCB_le : C_B ≤ (η / 2) * F L := (le_max_right C_A C_B).trans h2
    have h4le6 : 4 * (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) ≤ η / 2 := by
      have : 0 ≤ (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) := by positivity
      linarith
    have hmul : 4 * (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) * F L ≤ (η / 2) * F L :=
      mul_le_mul_of_nonneg_right h4le6 hF_pos.le
    dsimp only [F] at hCB_le hmul ⊢
    linarith
  let u := twoThreeVec 𝕜 L γ (twoThreeLattice L)
  have hu0 : 0 < μ u := hF_pos
  refine ⟨γ, μ.interleaveNorm u hu0, ?_, μ.interleaveNorm_finRepIn hFR u hu0,
    μ.interleaveNorm_isPhaseUncond hζ u hu0, fun n hn a ha ↦ ⟨?_, ?_⟩⟩
  · rw [show γ - β = -δ by dsimp [γ]; ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_le_β
  · have h2 := interleave_repBlock_approx μ hγ_pos.le hγ_le1 hη (by omega : 1 ≤ r)
      (Or.inl ⟨rfl, rfl⟩) hshell' hedgeA hedgeB hn ha
    dsimp only at h2
    have hrhs : 3 * (((2 ^ 1 * 3 ^ 0 : ℕ) : ℝ)) * (∑ i ∈ a.support, ‖a i‖) * η =
        6 * (∑ i ∈ a.support, ‖a i‖) / ((j : ℝ) + 1) := by
      dsimp only [η]; push_cast; ring
    rw [hrhs] at h2
    exact h2
  · have h3 := interleave_repBlock_approx μ hγ_pos.le hγ_le1 hη (by omega : 1 ≤ r)
      (Or.inr ⟨rfl, rfl⟩) hshell' hedgeA hedgeB hn ha
    dsimp only at h3
    have hrhs : 3 * (((2 ^ 0 * 3 ^ 1 : ℕ) : ℝ)) * (∑ i ∈ a.support, ‖a i‖) * η =
        9 * (∑ i ∈ a.support, ‖a i‖) / ((j : ℝ) + 1) := by
      dsimp only [η]; push_cast; ring
    rw [hrhs] at h3
    exact h3

/-- Deduce the exact power law `ν (indicatorVec S) = |S|^β` from exact `2^β`- and `3^β`-scaling
on `constBlock`. -/
private lemma power_law_of_two_three_scaling (ν : SpreadingNorm 𝕜) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (h2 : ∀ m : ℕ, 1 ≤ m →
      ν (constBlock 𝕜 (2 * m)) = (2 : ℝ) ^ β * ν (constBlock 𝕜 m))
    (h3 : ∀ m : ℕ, 1 ≤ m →
      ν (constBlock 𝕜 (3 * m)) = (3 : ℝ) ^ β * ν (constBlock 𝕜 m))
    (S : Finset ℕ) :
    ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ β := by
  have hpow : ∀ (c d m : ℕ), 1 ≤ m →
      ν (constBlock 𝕜 (2 ^ c * 3 ^ d * m)) =
        ((2 : ℝ) ^ c * (3 : ℝ) ^ d) ^ β * ν (constBlock 𝕜 m) := by
    intro c d m hm
    induction c with
    | zero =>
      induction d with
      | zero => simp
      | succ d ihd =>
        have hmul : 2 ^ 0 * 3 ^ (d + 1) * m = 3 * (2 ^ 0 * 3 ^ d * m) := by rw [pow_succ]; ring
        have hge1 : 1 ≤ 2 ^ 0 * 3 ^ d * m := by
          have : 0 < 2 ^ 0 * 3 ^ d * m := by positivity
          omega
        rw [hmul, h3 _ hge1, ihd]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ 0 * (3 : ℝ) ^ d := by positivity
        rw [← mul_assoc, ← Real.mul_rpow (by norm_num) hpos.le]
        congr 2; rw [pow_succ]; ring
    | succ c ihc =>
      have hmul : 2 ^ (c + 1) * 3 ^ d * m = 2 * (2 ^ c * 3 ^ d * m) := by rw [pow_succ]; ring
      have hge1 : 1 ≤ 2 ^ c * 3 ^ d * m := by
        have : 0 < 2 ^ c * 3 ^ d * m := by positivity
        omega
      rw [hmul, h2 _ hge1, ihc]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ c * (3 : ℝ) ^ d := by positivity
      rw [← mul_assoc, ← Real.mul_rpow (by norm_num) hpos.le]
      congr 2; rw [pow_succ]; ring
  have hpow1 : ∀ c d : ℕ,
      ν (constBlock 𝕜 (2 ^ c * 3 ^ d)) = ((2 : ℝ) ^ c * (3 : ℝ) ^ d) ^ β := by
    intro c d
    have h := hpow c d 1 le_rfl
    simpa [constBlock_one, ν.single_one] using h
  have hconst : ∀ m : ℕ, 1 ≤ m → ν (constBlock 𝕜 m) = (m : ℝ) ^ β := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        (m : ℝ) ^ β ≤ (1 + ε) * ν (constBlock 𝕜 m) ∧
        ν (constBlock 𝕜 m) ≤ (1 + ε) * (m : ℝ) ^ β := by
      intro ε hε
      obtain ⟨A, B, c₁, d₁, c₂, d₂, hlo, hhi, hgap⟩ :=
        exists_two_three_sandwich hm_pos hε
      have hlo_nat : 2 ^ c₁ * 3 ^ d₁ ≤ 2 ^ A * 3 ^ B * m := by exact_mod_cast hlo
      have hhi_nat : 2 ^ A * 3 ^ B * m ≤ 2 ^ c₂ * 3 ^ d₂ := by exact_mod_cast hhi
      set wAB : ℝ := (2 : ℝ) ^ A * (3 : ℝ) ^ B
      set w1 : ℝ := (2 : ℝ) ^ c₁ * (3 : ℝ) ^ d₁
      set w2 : ℝ := (2 : ℝ) ^ c₂ * (3 : ℝ) ^ d₂
      have hwAB_pos : 0 < wAB := by positivity
      have hw1_pos : 0 < w1 := by positivity
      have hw2_pos : 0 < w2 := by positivity
      have hmono1 : w1 ^ β ≤ wAB ^ β * ν (constBlock 𝕜 m) := by
        dsimp only [w1, wAB]
        rw [← hpow1 c₁ d₁, ← hpow A B m hm]
        exact ν.constBlock_mono hlo_nat
      have hmono2 : wAB ^ β * ν (constBlock 𝕜 m) ≤ w2 ^ β := by
        dsimp only [w2, wAB]
        rw [← hpow A B m hm, ← hpow1 c₂ d₂]
        exact ν.constBlock_mono hhi_nat
      have h1ε_pow : (1 + ε) ^ β ≤ 1 + ε := by
        calc (1 + ε) ^ β ≤ (1 + ε) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
          _ = 1 + ε := Real.rpow_one _
      have hAB_pos : 0 < wAB ^ β := Real.rpow_pos_of_pos hwAB_pos β
      constructor
      · have h1 : wAB * (m : ℝ) ≤ (1 + ε) * w1 := hhi.trans hgap
        have h2 : (wAB * (m : ℝ)) ^ β ≤ ((1 + ε) * w1) ^ β :=
          Real.rpow_le_rpow (by positivity) h1 hβ0.le
        rw [Real.mul_rpow hwAB_pos.le hm_pos.le,
          Real.mul_rpow (by positivity) hw1_pos.le] at h2
        have h3 : wAB ^ β * (m : ℝ) ^ β ≤ wAB ^ β * ((1 + ε) * ν (constBlock 𝕜 m)) := by
          calc wAB ^ β * (m : ℝ) ^ β
              ≤ (1 + ε) ^ β * w1 ^ β := h2
            _ ≤ (1 + ε) * (wAB ^ β * ν (constBlock 𝕜 m)) :=
                mul_le_mul h1ε_pow hmono1 (by positivity) (by positivity)
            _ = wAB ^ β * ((1 + ε) * ν (constBlock 𝕜 m)) := by ring
        exact le_of_mul_le_mul_left h3 hAB_pos
      · have h1 : w2 ≤ (1 + ε) * (wAB * (m : ℝ)) :=
          hgap.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
        have h2 : w2 ^ β ≤ ((1 + ε) * (wAB * (m : ℝ))) ^ β :=
          Real.rpow_le_rpow hw2_pos.le h1 hβ0.le
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + ε) (by positivity : 0 ≤ wAB * (m : ℝ)),
          Real.mul_rpow hwAB_pos.le hm_pos.le] at h2
        have h3 : wAB ^ β * ν (constBlock 𝕜 m) ≤ wAB ^ β * ((1 + ε) * (m : ℝ) ^ β) := by
          calc wAB ^ β * ν (constBlock 𝕜 m)
              ≤ (1 + ε) ^ β * (wAB ^ β * (m : ℝ) ^ β) := hmono2.trans h2
            _ ≤ (1 + ε) * (wAB ^ β * (m : ℝ) ^ β) :=
                mul_le_mul_of_nonneg_right h1ε_pow (by positivity)
            _ = wAB ^ β * ((1 + ε) * (m : ℝ) ^ β) := by ring
        exact le_of_mul_le_mul_left h3 hAB_pos
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      set ε : ℝ := (ν (constBlock 𝕜 m) - (m : ℝ) ^ β) / (2 * (m : ℝ) ^ β)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have hup := (hle_eps ε hε).2
      have hcalc : (1 + ε) * (m : ℝ) ^ β = (ν (constBlock 𝕜 m) + (m : ℝ) ^ β) / 2 := by
        dsimp [ε]; field_simp; ring
      linarith
    · by_contra hgt
      push Not at hgt
      have hν_pos : 0 < ν (constBlock 𝕜 m) := by
        have h1 := ν.constBlock_mono hm
        rw [constBlock_one, ν.single_one] at h1
        linarith
      set ε : ℝ := ((m : ℝ) ^ β - ν (constBlock 𝕜 m)) / (2 * ν (constBlock 𝕜 m))
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have hlo := (hle_eps ε hε).1
      have hcalc : (1 + ε) * ν (constBlock 𝕜 m) =
          ((m : ℝ) ^ β + ν (constBlock 𝕜 m)) / 2 := by
        dsimp [ε]; field_simp; ring
      linarith
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hSe : S = ∅ := card_eq_zero.1 h0
    subst hSe
    have hzero : indicatorVec 𝕜 ∅ = 0 := by ext k; simp [indicatorVec_apply]
    rw [hzero, ν.map_zero, card_empty, Nat.cast_zero, Real.zero_rpow hβ0.ne']
  · rw [ν.indicatorVec_eq_constBlock]
    exact hconst S.card hpos

/-- **Link 4 (Krivine power-law extraction)**: from a `ζ`-unconditional spreading norm `μ`
finitely representable in `X` (of cotype `q₁`) with `μ (constBlock 𝕜 m) ≤ C_α * m^α'`, extract
a `ζ`-unconditional spreading norm `ν` finitely representable in `X` satisfying the exact power
law `ν (indicatorVec 𝕜 S) = |S|^(1/p)` for some `p ∈ [1/α', q₁]`. -/
theorem exists_power_spreadingNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (μ : SpreadingNorm 𝕜) (hFR : μ.FinRepIn X) {ζ : 𝕜} (hζ : μ.IsPhaseUncond ζ)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {α' C_α : ℝ} (_hα'0 : 0 < α') (hα'1 : α' ≤ 1) (_hCα : 0 < C_α)
    (hup : ∀ m : ℕ, 1 ≤ m → μ (constBlock 𝕜 m) ≤ C_α * (m : ℝ) ^ α') :
    ∃ p : ℝ, 1 / α' ≤ p ∧ p ≤ q₁ ∧
      ∃ ν : SpreadingNorm 𝕜,
        ν.FinRepIn X ∧ ν.IsPhaseUncond ζ ∧
        ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p) := by
  let E : Set ℝ :=
    {γ : ℝ | ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → μ (constBlock 𝕜 m) ≤ B * (m : ℝ) ^ γ}
  have hE_ne : E.Nonempty := ⟨α', C_α, hup⟩
  have hCq_pos : 0 < (C_q : ℝ) := by
    have h1 := μ.constBlock_ge_of_cotype hFR hq₁ hCq 1
    rw [constBlock_one, μ.single_one, Nat.cast_one, Real.one_rpow, mul_one] at h1
    linarith
  have hE_lb : ∀ γ ∈ E, 1 / q₁ ≤ γ := by
    intro γ hγ
    obtain ⟨B, hB⟩ := hγ
    by_contra hlt
    push Not at hlt
    set δ : ℝ := 1 / q₁ - γ
    have hδ : 0 < δ := by linarith
    set M_real : ℝ := max 1 ((2 * (C_q : ℝ) * max B 1 + 1) ^ (1 / δ))
    obtain ⟨m, hm⟩ := exists_nat_gt M_real
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast this.le
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hlow := μ.constBlock_ge_of_cotype hFR hq₁ hCq m
    have hhi := hB m hm1
    have hB_le : B ≤ max B 1 := le_max_left _ _
    have hcomb : (m : ℝ) ^ (1 / q₁) ≤ 2 * (C_q : ℝ) * max B 1 * (m : ℝ) ^ γ := by
      calc (m : ℝ) ^ (1 / q₁) ≤ 2 * (C_q : ℝ) * μ (constBlock 𝕜 m) := hlow
        _ ≤ 2 * (C_q : ℝ) * (B * (m : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ ≤ 2 * (C_q : ℝ) * (max B 1 * (m : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hB_le (Real.rpow_pos_of_pos hm_pos _).le) (by positivity)
        _ = 2 * (C_q : ℝ) * max B 1 * (m : ℝ) ^ γ := by ring
    have hsplit : (m : ℝ) ^ (1 / q₁) = (m : ℝ) ^ δ * (m : ℝ) ^ γ := by
      rw [← Real.rpow_add hm_pos]; congr 1; dsimp [δ]; ring
    rw [hsplit] at hcomb
    have hδ_le : (m : ℝ) ^ δ ≤ 2 * (C_q : ℝ) * max B 1 :=
      le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hm_pos γ)
    have hδ_gt : 2 * (C_q : ℝ) * max B 1 + 1 < (m : ℝ) ^ δ := by
      have h1 : (2 * (C_q : ℝ) * max B 1 + 1) ^ (1 / δ) < (m : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hm
      calc 2 * (C_q : ℝ) * max B 1 + 1
          = ((2 * (C_q : ℝ) * max B 1 + 1) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ < (m : ℝ) ^ δ := Real.rpow_lt_rpow (by positivity) h1 hδ
    linarith
  have hE_bdd : BddBelow E := ⟨1 / q₁, hE_lb⟩
  set β : ℝ := sInf E
  have hβ_ge : 1 / q₁ ≤ β := le_csInf hE_ne hE_lb
  have hβ_le : β ≤ α' := csInf_le hE_bdd ⟨C_α, hup⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ_ge
  have hβ1 : β ≤ 1 := hβ_le.trans hα'1
  have hbelow : ∀ γ < β, ∀ B : ℝ,
      ∃ m : ℕ, 1 ≤ m ∧ B * (m : ℝ) ^ γ < μ (constBlock 𝕜 m) := by
    intro γ hγ B
    by_contra h
    push Not at h
    have hmem : γ ∈ E := ⟨B, h⟩
    exact (not_le.2 hγ) (csInf_le hE_bdd hmem)
  have habove : ∀ γ > β,
      ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m → μ (constBlock 𝕜 m) ≤ B * (m : ℝ) ^ γ := by
    intro γ hγ
    obtain ⟨γ', hγ'_mem, hγ'_lt⟩ := exists_lt_of_csInf_lt hE_ne hγ
    obtain ⟨B, hB⟩ := hγ'_mem
    refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun m hm ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc μ (constBlock 𝕜 m) ≤ B * (m : ℝ) ^ γ' := hB m hm
      _ ≤ max B 1 * (m : ℝ) ^ γ' :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos (by linarith) _).le
      _ ≤ max B 1 * (m : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hm1 hγ'_lt.le) (by positivity)
  have hstep : ∀ j : ℕ, ∃ (γ : ℝ) (μ' : SpreadingNorm 𝕜),
      |γ - β| ≤ β / (2 * ((j : ℝ) + 2)) ∧
      μ'.FinRepIn X ∧ μ'.IsPhaseUncond ζ ∧
      (∀ (n : ℕ) (hn : 0 < n) (a : ℕ →₀ 𝕜), a.support ⊆ range n →
        |μ' (repBlock 2 n a) - (2 : ℝ) ^ γ * μ' a| ≤
          6 * (∑ i ∈ a.support, ‖a i‖) / ((j : ℝ) + 1) ∧
        |μ' (repBlock 3 n a) - (3 : ℝ) ^ γ * μ' a| ≤
          9 * (∑ i ∈ a.support, ‖a i‖) / ((j : ℝ) + 1)) :=
    fun j ↦ exists_approx_scaling_norm μ hFR hζ hq₁ hCq hβ0 hβ1 hbelow habove j
  let γs : ℕ → ℝ := fun j ↦ Classical.choose (hstep j)
  let μs : ℕ → SpreadingNorm 𝕜 :=
    fun j ↦ Classical.choose (Classical.choose_spec (hstep j))
  have hspec (j : ℕ) := Classical.choose_spec (Classical.choose_spec (hstep j))
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let ν : SpreadingNorm 𝕜 := SpreadingNorm.ultrafilterLimit μs 𝒰
  have hγ_tendsto : Tendsto γs (𝒰 : Filter ℕ) (𝓝 β) := by
    refine Tendsto.mono_left ?_ h𝒰_le
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (β / (2 * ε))
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (hspec j).1
    have h2 : β / (2 * ((j : ℝ) + 2)) < ε := by
      have hj_gt : β / (2 * ε) < (j : ℝ) + 2 := by
        have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 hj_gt
      linarith
    exact lt_of_le_of_lt h1 h2
  have hinv_tendsto :
      Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) (𝒰 : Filter ℕ) (𝓝 0) := by
    refine Tendsto.mono_left ?_ h𝒰_le
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hj_gt : 1 / ε < (j : ℝ) + 1 := by
      have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hj_gt
    linarith
  have hscale2 : ∀ m : ℕ, 1 ≤ m →
      ν (constBlock 𝕜 (2 * m)) = (2 : ℝ) ^ β * ν (constBlock 𝕜 m) := by
    intro m hm
    have hm_pos : 0 < m := by omega
    have hsupp : (constBlock 𝕜 m).support ⊆ range m := by rw [constBlock_support]
    have ht_lhs : Tendsto (fun j ↦ μs j (constBlock 𝕜 (2 * m))) (𝒰 : Filter ℕ)
        (𝓝 (ν (constBlock 𝕜 (2 * m)))) :=
      SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 (constBlock 𝕜 (2 * m))
    have ht_pow :
        Tendsto (fun j ↦ (2 : ℝ) ^ γs j) (𝒰 : Filter ℕ) (𝓝 ((2 : ℝ) ^ β)) :=
      ((Real.continuousAt_const_rpow (a := (2 : ℝ)) two_ne_zero).tendsto).comp hγ_tendsto
    have ht_rhs :
        Tendsto (fun j ↦ (2 : ℝ) ^ γs j * μs j (constBlock 𝕜 m)) (𝒰 : Filter ℕ)
        (𝓝 ((2 : ℝ) ^ β * ν (constBlock 𝕜 m))) :=
      ht_pow.mul (SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 (constBlock 𝕜 m))
    have ht_diff : Tendsto
        (fun j ↦ μs j (constBlock 𝕜 (2 * m)) - (2 : ℝ) ^ γs j * μs j (constBlock 𝕜 m))
        (𝒰 : Filter ℕ) (𝓝 0) := by
      have hC_tend : Tendsto
          (fun j : ℕ ↦ 6 * (∑ i ∈ (constBlock 𝕜 m).support, ‖constBlock 𝕜 m i‖) *
            ((1 : ℝ) / ((j : ℝ) + 1))) (𝒰 : Filter ℕ) (𝓝 0) := by
        simpa using hinv_tendsto.const_mul
          (6 * (∑ i ∈ (constBlock 𝕜 m).support, ‖constBlock 𝕜 m i‖))
      refine squeeze_zero_norm' (Eventually.of_forall fun j ↦ ?_) hC_tend
      have hb := ((hspec j).2.2.2 m hm_pos (constBlock 𝕜 m) hsupp).1
      rw [repBlock_constBlock 2 m hm_pos] at hb
      dsimp only [μs, γs]
      simpa [Real.norm_eq_abs, div_eq_mul_inv] using hb
    have hsub_zero := tendsto_nhds_unique (ht_lhs.sub ht_rhs) ht_diff
    linarith
  have hscale3 : ∀ m : ℕ, 1 ≤ m →
      ν (constBlock 𝕜 (3 * m)) = (3 : ℝ) ^ β * ν (constBlock 𝕜 m) := by
    intro m hm
    have hm_pos : 0 < m := by omega
    have hsupp : (constBlock 𝕜 m).support ⊆ range m := by rw [constBlock_support]
    have ht_lhs : Tendsto (fun j ↦ μs j (constBlock 𝕜 (3 * m))) (𝒰 : Filter ℕ)
        (𝓝 (ν (constBlock 𝕜 (3 * m)))) :=
      SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 (constBlock 𝕜 (3 * m))
    have ht_pow :
        Tendsto (fun j ↦ (3 : ℝ) ^ γs j) (𝒰 : Filter ℕ) (𝓝 ((3 : ℝ) ^ β)) :=
      ((Real.continuousAt_const_rpow (a := (3 : ℝ)) (by norm_num)).tendsto).comp hγ_tendsto
    have ht_rhs :
        Tendsto (fun j ↦ (3 : ℝ) ^ γs j * μs j (constBlock 𝕜 m)) (𝒰 : Filter ℕ)
        (𝓝 ((3 : ℝ) ^ β * ν (constBlock 𝕜 m))) :=
      ht_pow.mul (SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 (constBlock 𝕜 m))
    have ht_diff : Tendsto
        (fun j ↦ μs j (constBlock 𝕜 (3 * m)) - (3 : ℝ) ^ γs j * μs j (constBlock 𝕜 m))
        (𝒰 : Filter ℕ) (𝓝 0) := by
      have hC_tend : Tendsto
          (fun j : ℕ ↦ 9 * (∑ i ∈ (constBlock 𝕜 m).support, ‖constBlock 𝕜 m i‖) *
            ((1 : ℝ) / ((j : ℝ) + 1))) (𝒰 : Filter ℕ) (𝓝 0) := by
        simpa using hinv_tendsto.const_mul
          (9 * (∑ i ∈ (constBlock 𝕜 m).support, ‖constBlock 𝕜 m i‖))
      refine squeeze_zero_norm' (Eventually.of_forall fun j ↦ ?_) hC_tend
      have hb := ((hspec j).2.2.2 m hm_pos (constBlock 𝕜 m) hsupp).2
      rw [repBlock_constBlock 3 m hm_pos] at hb
      dsimp only [μs, γs]
      simpa [Real.norm_eq_abs, div_eq_mul_inv] using hb
    have hsub_zero := tendsto_nhds_unique (ht_lhs.sub ht_rhs) ht_diff
    linarith
  refine ⟨1 / β, one_div_le_one_div_of_le hβ0 hβ_le, ?_, ν,
    SpreadingNorm.ultrafilterLimit_finRepIn μs 𝒰 fun j ↦ (hspec j).2.1,
    SpreadingNorm.ultrafilterLimit_isPhaseUncond μs 𝒰 fun j ↦ (hspec j).2.2.1, fun S ↦ ?_⟩
  · rw [div_le_iff₀ hβ0]
    have h := (div_le_iff₀ (by linarith : 0 < q₁)).1 hβ_ge
    linarith
  · rw [one_div_one_div]
    exact power_law_of_two_three_scaling ν hβ0 hβ1 hscale2 hscale3 S

end PowerExtraction

end TauCeti

end
