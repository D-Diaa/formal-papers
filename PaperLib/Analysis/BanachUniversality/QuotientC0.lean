/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.C0Dual
public import Mathlib.Data.Nat.Pairing

/-!
# Johnson–Zippin Dual Quotient Embedding into $C_0(\mathbb{N}, \mathbb{R})$

Proves the Johnson–Zippin (1974) theorem in the finite-dimensional coordinate case: for any closed
subspace `W ≤ c0Sum (fun m ↦ StrongDual ℝ (G m))` with `FiniteDimensional ℝ (G m)`, the quotient
`c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W` is isomorphic to a closed subspace of `C₀(ℕ, ℝ)`.
Consequently, if `E` is complementably universal for duals of closed subspaces of `C₀(ℕ, ℝ)`,
then `annihilatorSubmodule G W` embeds as a complemented subspace of `E`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal ZeroAtInfty

namespace NormedSpace

namespace JohnsonSzankowski

section PrefixTail

variable (G : ℕ → Type) [∀ m, NormedAddCommGroup (G m)] [∀ m, NormedSpace ℝ (G m)]

/-- Prefix truncation projection on `lp G 1` onto coordinates `< n`. -/
noncomputable def prefixLp (n : ℕ) : lp G 1 →L[ℝ] lp G 1 :=
  let lm : lp G 1 →ₗ[ℝ] lp G 1 :=
    { toFun := fun z ↦ ⟨fun m ↦ if m < n then z m else 0, by
        change Memℓp (fun m ↦ if m < n then z m else 0) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        have hz : Summable (fun m ↦ ‖z m‖) := by
          simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hz
        split_ifs <;> simp⟩
      map_add' := fun z w ↦ by
        ext m
        change (if m < n then (z + w) m else 0) =
          (if m < n then z m else 0) + (if m < n then w m else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext m
        change (if m < n then (c • z) m else 0) =
          c • (if m < n then z m else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
  lm.mkContinuous 1 fun z ↦ by
    rw [one_mul]
    have hz : Summable (fun m ↦ ‖z m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
    have hts1 : ‖lm z‖ = ∑' m, ‖(lm z) m‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
    have hts2 : ‖z‖ = ∑' m, ‖z m‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
    have hsum1 : Summable (fun m ↦ ‖(lm z) m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (lm z)).summable
    rw [hts1, hts2]
    refine hsum1.tsum_le_tsum (fun m ↦ ?_) hz
    change ‖if m < n then z m else 0‖ ≤ ‖z m‖
    split_ifs <;> simp

/-- Tail truncation projection on `lp G 1` onto coordinates `≥ n`. -/
noncomputable def tailLp (n : ℕ) : lp G 1 →L[ℝ] lp G 1 :=
  let lm : lp G 1 →ₗ[ℝ] lp G 1 :=
    { toFun := fun z ↦ ⟨fun m ↦ if n ≤ m then z m else 0, by
        change Memℓp (fun m ↦ if n ≤ m then z m else 0) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        have hz : Summable (fun m ↦ ‖z m‖) := by
          simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hz
        split_ifs <;> simp⟩
      map_add' := fun z w ↦ by
        ext m
        change (if n ≤ m then (z + w) m else 0) =
          (if n ≤ m then z m else 0) + (if n ≤ m then w m else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext m
        change (if n ≤ m then (c • z) m else 0) =
          c • (if n ≤ m then z m else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
  lm.mkContinuous 1 fun z ↦ by
    rw [one_mul]
    have hz : Summable (fun m ↦ ‖z m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
    have hts1 : ‖lm z‖ = ∑' m, ‖(lm z) m‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
    have hts2 : ‖z‖ = ∑' m, ‖z m‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
    have hsum1 : Summable (fun m ↦ ‖(lm z) m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (lm z)).summable
    rw [hts1, hts2]
    refine hsum1.tsum_le_tsum (fun m ↦ ?_) hz
    change ‖if n ≤ m then z m else 0‖ ≤ ‖z m‖
    split_ifs <;> simp

@[simp]
theorem prefixLp_apply (n : ℕ) (z : lp G 1) (m : ℕ) :
    (prefixLp G n z) m = if m < n then z m else 0 := rfl

@[simp]
theorem tailLp_apply (n : ℕ) (z : lp G 1) (m : ℕ) :
    (tailLp G n z) m = if n ≤ m then z m else 0 := rfl

theorem prefixLp_add_tailLp (n : ℕ) (z : lp G 1) :
    prefixLp G n z + tailLp G n z = z := by
  ext m
  change (if m < n then z m else 0) + (if n ≤ m then z m else 0) = z m
  by_cases hm : m < n
  · have hge : ¬n ≤ m := by omega
    simp [hm, hge]
  · have hge : n ≤ m := by omega
    simp [hm, hge]

theorem norm_prefixLp_eq_sum (n : ℕ) (z : lp G 1) :
    ‖prefixLp G n z‖ = ∑ m ∈ Finset.range n, ‖z m‖ := by
  have hts : ‖prefixLp G n z‖ = ∑' m, ‖(prefixLp G n z) m‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
  rw [hts, tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
    have hlt : ¬m < n := by simpa [Finset.mem_range] using hm
    simp [hlt]]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : m < n := Finset.mem_range.mp hm
  simp [hlt]

theorem norm_tailLp_eq_tsum (n : ℕ) (z : lp G 1) :
    ‖tailLp G n z‖ = ∑' m : {m : ℕ // m ∉ Finset.range n}, ‖z m.1‖ := by
  have hts : ‖tailLp G n z‖ = ∑' m, ‖(tailLp G n z) m‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
  have hz : Summable (fun m ↦ ‖(tailLp G n z) m‖) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (tailLp G n z)).summable
  rw [hts, ← hz.sum_add_tsum_compl (s := Finset.range n)]
  have hzero : ∑ m ∈ Finset.range n, ‖(tailLp G n z) m‖ = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hge : ¬n ≤ m := by have := Finset.mem_range.mp hm; omega
      simp [hge]
  rw [hzero, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hge : n ≤ m.1 := by
    have hnot : ¬m.1 < n := fun h ↦ m.2 (Finset.mem_range.mpr h)
    omega
  simp [hge]

theorem norm_prefixLp_add_norm_tailLp (n : ℕ) (z : lp G 1) :
    ‖prefixLp G n z‖ + ‖tailLp G n z‖ = ‖z‖ := by
  rw [norm_prefixLp_eq_sum, norm_tailLp_eq_tsum]
  have hz : Summable (fun m ↦ ‖z m‖) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
  have hts : ‖z‖ = ∑' m, ‖z m‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
  rw [hts]
  exact hz.sum_add_tsum_compl (s := Finset.range n)

theorem norm_prefixLp_le_self (n : ℕ) (z : lp G 1) :
    ‖prefixLp G n z‖ ≤ ‖z‖ := by
  linarith [norm_prefixLp_add_norm_tailLp G n z, norm_nonneg (tailLp G n z)]

theorem norm_tailLp_le_self (n : ℕ) (z : lp G 1) :
    ‖tailLp G n z‖ ≤ ‖z‖ := by
  linarith [norm_prefixLp_add_norm_tailLp G n z, norm_nonneg (prefixLp G n z)]

theorem norm_prefixLp_mono {n N : ℕ} (hn : n ≤ N) (z : lp G 1) :
    ‖prefixLp G n z‖ ≤ ‖prefixLp G N z‖ := by
  rw [norm_prefixLp_eq_sum, norm_prefixLp_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ ↦ norm_nonneg _

theorem norm_tailLp_anti {n N : ℕ} (hn : n ≤ N) (z : lp G 1) :
    ‖tailLp G N z‖ ≤ ‖tailLp G n z‖ := by
  linarith [norm_prefixLp_add_norm_tailLp G n z, norm_prefixLp_add_norm_tailLp G N z,
    norm_prefixLp_mono G hn z]

theorem tendsto_norm_tailLp (z : lp G 1) :
    Tendsto (fun n ↦ ‖tailLp G n z‖) atTop (𝓝 0) := by
  have hhas := (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).tendsto_sum_nat
  simp only [ENNReal.toReal_one, Real.rpow_one] at hhas
  have hts : ‖z‖ = ∑' m, ‖z m‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
  have heq : (fun n ↦ ‖tailLp G n z‖) = fun n ↦ ‖z‖ - ∑ m ∈ Finset.range n, ‖z m‖ := by
    ext n
    linarith [norm_prefixLp_add_norm_tailLp G n z, norm_prefixLp_eq_sum G n z]
  rw [heq]
  have hsub : Tendsto (fun n ↦ ‖z‖ - ∑ i ∈ Finset.range n, ‖z i‖) atTop (𝓝 (‖z‖ - ‖z‖)) :=
    (tendsto_const_nhds (x := ‖z‖)).sub hhas
  simpa [sub_self] using hsub

theorem tendsto_norm_prefixLp_of_coord {z : ℕ → lp G 1} {w : lp G 1}
    (hcoord : ∀ m : ℕ, Tendsto (fun k ↦ (z k) m) atTop (𝓝 (w m))) (M : ℕ) :
    Tendsto (fun k ↦ ‖prefixLp G M (z k - w)‖) atTop (𝓝 0) := by
  have heq : (fun k ↦ ‖prefixLp G M (z k - w)‖) =
      fun k ↦ ∑ m ∈ Finset.range M, ‖(z k) m - w m‖ := by
    ext k
    rw [norm_prefixLp_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply]
  rw [heq]
  clear heq
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    have ht : Tendsto (fun k ↦ ‖(z k) M - w M‖) atTop (𝓝 0) := by
      simpa using ((hcoord M).sub_const (w M)).norm
    simpa using ih.add ht

theorem abs_lpOnePairing_tail_le (n : ℕ) (z : lp G 1)
    (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ m, n ≤ m → ‖x.1 m‖ ≤ δ) :
    |lpOnePairing G (tailLp G n z) x| ≤ δ * ‖z‖ := by
  rw [lpOnePairing_apply]
  have hz : Summable (fun m ↦ ‖z m‖) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
  have hts : ‖z‖ = ∑' m, ‖z m‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
  calc |∑' m, (x.1 m) ((tailLp G n z) m)|
      ≤ ∑' m, |(x.1 m) ((tailLp G n z) m)| :=
        norm_tsum_le_tsum_norm (summable_pairing G (tailLp G n z) x).norm
    _ ≤ ∑' m, δ * ‖z m‖ := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_)
          (summable_pairing G (tailLp G n z) x).norm (hz.mul_left _)
        change |(x.1 m) (if n ≤ m then z m else 0)| ≤ δ * ‖z m‖
        by_cases hm : n ≤ m
        · simp only [hm, ↓reduceIte]
          calc |(x.1 m) (z m)| ≤ ‖x.1 m‖ * ‖z m‖ := (x.1 m).le_opNorm _
            _ ≤ δ * ‖z m‖ := mul_le_mul_of_nonneg_right (hx m hm) (norm_nonneg _)
        · simp only [hm, ↓reduceIte, map_zero, abs_zero]
          exact mul_nonneg hδ (norm_nonneg _)
    _ = δ * ‖z‖ := by rw [tsum_mul_left, ← hts]

theorem finiteDimensional_range_prefixLp [∀ m, FiniteDimensional ℝ (G m)] (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (prefixLp G n).toLinearMap) := by
  let lift : (Π i : Fin n, G i.1) →ₗ[ℝ] lp G 1 :=
    { toFun := fun f ↦ ⟨fun m ↦ if h : m < n then f ⟨m, h⟩ else 0, by
        change Memℓp (fun m ↦ if h : m < n then f ⟨m, h⟩ else 0) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        refine summable_of_ne_finset_zero (s := Finset.range n) fun m hm ↦ ?_
        have hlt : ¬m < n := by simpa [Finset.mem_range] using hm
        simp [hlt]⟩
      map_add' := fun f g ↦ by
        ext m
        change (if h : m < n then (f + g) ⟨m, h⟩ else (0 : G m)) =
          (if h : m < n then f ⟨m, h⟩ else (0 : G m)) +
            (if h : m < n then g ⟨m, h⟩ else (0 : G m))
        by_cases h : m < n <;> simp [h]
      map_smul' := fun c f ↦ by
        ext m
        change (if h : m < n then (c • f) ⟨m, h⟩ else (0 : G m)) =
          c • (if h : m < n then f ⟨m, h⟩ else (0 : G m))
        by_cases h : m < n <;> simp [h] }
  have hle : LinearMap.range (prefixLp G n).toLinearMap ≤ LinearMap.range lift := by
    rintro _ ⟨z, rfl⟩
    refine ⟨fun i : Fin n ↦ z i.1, ?_⟩
    ext m
    change (if h : m < n then z m else 0) = if m < n then z m else 0
    rfl
  exact Submodule.finiteDimensional_of_le hle

end PrefixTail

section JohnsonZippin

variable (G : ℕ → Type) [∀ m, NormedAddCommGroup (G m)] [∀ m, NormedSpace ℝ (G m)]
  [∀ m, FiniteDimensional ℝ (G m)]

/-- Upper bound `‖(quotientDualEquiv G W).symm u‖ ≤ ‖u‖` for `u ∈ annihilatorSubmodule G W`. -/
theorem norm_quotientDualEquiv_symm_le
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (u : annihilatorSubmodule G W) :
    ‖(quotientDualEquiv G W).symm u‖ ≤ ‖u.1‖ := by
  let Y := c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun qy ↦ ?_).trans
    ((lpOnePairing G).norm_map u.1).le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hf : ‖lpOnePairing G u.1‖ = 0
  · obtain ⟨a, rfl, _⟩ := Submodule.Quotient.norm_mk_lt qy hε
    rw [Real.norm_eq_abs, quotientDualEquiv_symm_apply_mk]
    have hle := (lpOnePairing G u.1).le_opNorm a
    rw [hf, zero_mul, Real.norm_eq_abs] at hle
    have hnonneg : 0 ≤ ‖lpOnePairing G u.1‖ * ‖(Submodule.Quotient.mk a : Y)‖ := by positivity
    linarith
  · have hf_pos : 0 < ‖lpOnePairing G u.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
    obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt qy (div_pos hε hf_pos)
    rw [Real.norm_eq_abs, quotientDualEquiv_symm_apply_mk]
    calc |(lpOnePairing G u.1) b|
        ≤ ‖lpOnePairing G u.1‖ * ‖b‖ := (lpOnePairing G u.1).le_opNorm b
      _ ≤ ‖lpOnePairing G u.1‖ * (‖(Submodule.Quotient.mk b : Y)‖ +
            ε / ‖lpOnePairing G u.1‖) :=
          mul_le_mul_of_nonneg_left hb.le hf_pos.le
      _ = ‖lpOnePairing G u.1‖ * ‖(Submodule.Quotient.mk b : Y)‖ + ε := by
          rw [mul_add, mul_div_cancel₀ _ hf]

/-- Johnson–Zippin (1974) block-gliding approximation lemma in the dual of `c0Sum ⧸ W`. -/
theorem johnson_zippin_approx
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, n < N ∧ ∀ z ∈ annihilatorSubmodule G W,
      ∃ w ∈ annihilatorSubmodule G W,
        ‖w‖ ≤ ‖z‖ ∧
        ‖prefixLp G n (z - w)‖ ≤ ε * ‖z‖ ∧
        ‖tailLp G N w‖ ≤ ε * ‖z‖ ∧
        ‖w‖ + ‖z - w‖ ≤ (1 + ε) * ‖z‖ := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hbad : ∀ N : ℕ, n < N → ∃ z ∈ annihilatorSubmodule G W, ‖z‖ = 1 ∧
      ∀ w ∈ annihilatorSubmodule G W, ‖w‖ ≤ 1 →
        ¬(‖prefixLp G n (z - w)‖ ≤ ε ∧ ‖tailLp G N w‖ ≤ ε ∧ ‖w‖ + ‖z - w‖ ≤ 1 + ε) := by
    intro N hN
    obtain ⟨z₀, hz₀W, hz₀bad⟩ := hcontra N hN
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      subst h0
      have h4 := hz₀bad 0 (zero_mem _) (by simp) (by simp) (by simp)
      simp at h4
    have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    let z : lp G 1 := (‖z₀‖⁻¹) • z₀
    refine ⟨z, Submodule.smul_mem _ _ hz₀W, ?_, fun w hwW hw1 hgood ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    · have h1 : ‖‖z₀‖ • w‖ ≤ ‖z₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le]
        exact mul_le_of_le_one_right hnorm_pos.le hw1
      have h2 : ‖prefixLp G n (z₀ - ‖z₀‖ • w)‖ ≤ ε * ‖z₀‖ := by
        have heq : prefixLp G n (z₀ - ‖z₀‖ • w) = ‖z₀‖ • prefixLp G n (z - w) := by
          rw [← map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg hnorm_pos.le]
        linarith [mul_le_mul_of_nonneg_left hgood.1 hnorm_pos.le]
      have h3 : ‖tailLp G N (‖z₀‖ • w)‖ ≤ ε * ‖z₀‖ := by
        have heq : tailLp G N (‖z₀‖ • w) = ‖z₀‖ • tailLp G N w := map_smul _ _ _
        rw [heq, norm_smul, Real.norm_of_nonneg hnorm_pos.le]
        linarith [mul_le_mul_of_nonneg_left hgood.2.1 hnorm_pos.le]
      have h4 := hz₀bad (‖z₀‖ • w) (Submodule.smul_mem _ _ hwW) h1 h2 h3
      have heq : z₀ - ‖z₀‖ • w = ‖z₀‖ • (z - w) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg hnorm_pos.le, ← mul_add] at h4
      linarith [mul_le_mul_of_nonneg_left hgood.2.2 hnorm_pos.le]
  let idx : ℕ → ℕ := fun k ↦ n + 1 + k
  have hidx_gt : ∀ k, n < idx k := fun k ↦ by dsimp only [idx]; omega
  choose z_seq hz_W hz_norm hz_bad using fun k ↦ hbad (idx k) (hidx_gt k)
  obtain ⟨φ, z_inf, _, hz_inf_W, hz_inf_1, hcoord⟩ :=
    annihilator_ball_seqCompact G W z_seq hz_W (fun k ↦ (hz_norm k).le)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_tailLp G z_inf)) (ε / 4)
    (by positivity)
  let M : ℕ := max (n + 1) M₀
  have htail_inf : ‖tailLp G M z_inf‖ < ε / 4 := by
    have hd := hM₀ M (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_prefixLp_of_coord G hcoord M))
    (ε / 4) (by positivity)
  let k : ℕ := max K₁ M
  have hpref_k : ‖prefixLp G M (z_seq (φ k) - z_inf)‖ < ε / 4 := by
    have hd := hK₁ k (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
  have hM_ge_n : n ≤ M := by omega
  have hidx_ge_M : M ≤ idx (φ k) := by
    have hφ_ge : k ≤ φ k := StrictMono.id_le (by assumption) k
    dsimp only [idx]
    omega
  refine hz_bad (φ k) z_inf hz_inf_W hz_inf_1 ⟨?_, ?_, ?_⟩
  · calc ‖prefixLp G n (z_seq (φ k) - z_inf)‖
        ≤ ‖prefixLp G M (z_seq (φ k) - z_inf)‖ := norm_prefixLp_mono G hM_ge_n _
      _ ≤ ε / 4 := hpref_k.le
      _ ≤ ε := by linarith
  · calc ‖tailLp G (idx (φ k)) z_inf‖
        ≤ ‖tailLp G M z_inf‖ := norm_tailLp_anti G hidx_ge_M _
      _ ≤ ε / 4 := htail_inf.le
      _ ≤ ε := by linarith
  · have h1 : ‖z_inf‖ ≤ ‖prefixLp G M (z_seq (φ k))‖ + 2 * (ε / 4) := by
      rw [← norm_prefixLp_add_norm_tailLp G M z_inf]
      have hp : ‖prefixLp G M z_inf‖ ≤ ‖prefixLp G M (z_seq (φ k))‖ +
          ‖prefixLp G M (z_seq (φ k) - z_inf)‖ := by
        have heq : prefixLp G M z_inf =
            prefixLp G M (z_seq (φ k)) - prefixLp G M (z_seq (φ k) - z_inf) := by
          rw [map_sub, sub_sub_cancel]
        rw [heq]
        exact norm_sub_le _ _
      linarith
    have h2 : ‖z_seq (φ k) - z_inf‖ ≤ ‖tailLp G M (z_seq (φ k))‖ + 2 * (ε / 4) := by
      rw [← norm_prefixLp_add_norm_tailLp G M (z_seq (φ k) - z_inf)]
      have ht : ‖tailLp G M (z_seq (φ k) - z_inf)‖ ≤
          ‖tailLp G M (z_seq (φ k))‖ + ‖tailLp G M z_inf‖ := by
        rw [map_sub]
        exact norm_sub_le _ _
      linarith
    have hsum : ‖prefixLp G M (z_seq (φ k))‖ + ‖tailLp G M (z_seq (φ k))‖ = 1 := by
      rw [norm_prefixLp_add_norm_tailLp, hz_norm]
    linarith

private lemma jz_S_net
    (m : ℕ → ℕ) (S : ℕ → Set (lp G 1))
    (hS_sub : ∀ k u, u ∈ S k → ‖u‖ ≤ 1) (k : ℕ) :
    ∃ Φ : Finset (lp G 1), (Φ : Set (lp G 1)) ⊆ S k ∧
      ∀ u ∈ S k, ∃ u' ∈ Φ, ‖prefixLp G (m (k + 1)) (u - u')‖ < 1 / 16 := by
  classical
  have hfd : FiniteDimensional ℝ (LinearMap.range (prefixLp G (m (k + 1))).toLinearMap) :=
    finiteDimensional_range_prefixLp G (m (k + 1))
  let K : Set (LinearMap.range (prefixLp G (m (k + 1))).toLinearMap) := Metric.closedBall 0 1
  have hK_tb : TotallyBounded K := (isCompact_closedBall (0 : _) 1).totallyBounded
  let T : Set (lp G 1) := (prefixLp G (m (k + 1))) '' S k
  have hT_sub : T ⊆ Subtype.val '' K := by
    rintro _ ⟨u, huS, rfl⟩
    refine ⟨⟨prefixLp G (m (k + 1)) u, LinearMap.mem_range_self _ u⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_prefixLp_le_self G _ u).trans (hS_sub k u huS)
  have hT_tb : TotallyBounded T :=
    (hK_tb.image uniformContinuous_subtype_val).subset hT_sub
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := totallyBounded_iff_subset.mp hT_tb
    {p : lp G 1 × lp G 1 | dist p.1 p.2 < 1 / 16} (Metric.dist_mem_uniformity (by positivity))
  have hpre : ∀ y ∈ t, ∃ u ∈ S k, prefixLp G (m (k + 1)) u = y := fun y hy ↦ ht_sub hy
  let ft : Finset (lp G 1) := ht_fin.toFinset
  choose pick hpickS hpickEq using fun y : ft ↦ hpre y.1 (ht_fin.mem_toFinset.mp y.2)
  refine ⟨Finset.univ.image pick, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩
    exact hpickS y
  · intro u huS
    have hmem : prefixLp G (m (k + 1)) u ∈ T := ⟨u, huS, rfl⟩
    have hcov := ht_cov hmem
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hcov
    obtain ⟨y, hy_t, hy_dist⟩ := hcov
    refine ⟨pick ⟨y, ht_fin.mem_toFinset.mpr hy_t⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [map_sub, hpickEq]
    simpa [dist_eq_norm] using hy_dist

omit [∀ m, FiniteDimensional ℝ (G m)] in
private lemma jz_tendsto_zero
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (m : ℕ → ℕ) (hm_ge : ∀ k, k ≤ m k)
    (Φ : ℕ → Finset (lp G 1))
    (v : ℕ → lp G 1)
    (hv_spec : ∀ n,
      (n.unpair.2 < (Φ n.unpair.1).card →
        v n ∈ annihilatorSubmodule G W ∧ ‖v n‖ ≤ 1 ∧
        ‖prefixLp G (m (n.unpair.1 - 1)) (v n)‖ ≤ (1 / 2 : ℝ) ^ (n.unpair.1 + 2)) ∧
      (¬n.unpair.2 < (Φ n.unpair.1).card → v n = 0))
    (y : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    Tendsto (fun n ↦ lpOnePairing G (v n) y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hy0 : Tendsto (fun j ↦ ‖y.1 j‖) atTop (𝓝 0) := y.2
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hy0) (δ / 4) (by positivity)
  let K₁ : ℕ := J + 1
  have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (‖y‖ + 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    simpa using ht.mul_const (‖y‖ + 1)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hhalf) (δ / 4) (by positivity)
  let K : ℕ := max K₁ K₂
  let N : ℕ := ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (Φ k).card, (Nat.pair k j + 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hlt : n.unpair.2 < (Φ n.unpair.1).card
  · have hk_gt : K < n.unpair.1 := by
      by_contra hle
      push Not at hle
      have hpair_lt : Nat.pair n.unpair.1 n.unpair.2 < N := by
        have h1 : Nat.pair n.unpair.1 n.unpair.2 + 1 ≤
            ∑ j ∈ Finset.range (Φ n.unpair.1).card, (Nat.pair n.unpair.1 j + 1) :=
          Finset.single_le_sum (f := fun j ↦ Nat.pair n.unpair.1 j + 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlt)
        have h2 : ∑ j ∈ Finset.range (Φ n.unpair.1).card, (Nat.pair n.unpair.1 j + 1) ≤ N :=
          Finset.single_le_sum (f := fun k ↦ ∑ j ∈ Finset.range (Φ k).card, (Nat.pair k j + 1))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        omega
      rw [Nat.pair_unpair] at hpair_lt
      omega
    let k := n.unpair.1
    obtain ⟨_, hv1, hv_pref⟩ := (hv_spec n).1 hlt
    have hk1 : J ≤ m (k - 1) := le_trans (by omega) (hm_ge (k - 1))
    have hdecomp : lpOnePairing G (v n) y =
        lpOnePairing G (prefixLp G (m (k - 1)) (v n)) y +
        lpOnePairing G (tailLp G (m (k - 1)) (v n)) y := by
      rw [← add_apply, ← map_add, prefixLp_add_tailLp]
    have hpart1 : |lpOnePairing G (prefixLp G (m (k - 1)) (v n)) y| < δ / 4 := by
      have hb1 : |lpOnePairing G (prefixLp G (m (k - 1)) (v n)) y| ≤
          ‖prefixLp G (m (k - 1)) (v n)‖ * ‖y‖ := by
        have hle := (lpOnePairing G (prefixLp G (m (k - 1)) (v n))).le_opNorm y
        rwa [(lpOnePairing G).norm_map] at hle
      have hb3 := hK₂ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb3
      calc |lpOnePairing G (prefixLp G (m (k - 1)) (v n)) y|
          ≤ (1 / 2 : ℝ) ^ (k + 2) * ‖y‖ :=
            hb1.trans (mul_le_mul_of_nonneg_right hv_pref (norm_nonneg _))
        _ ≤ (1 / 2 : ℝ) ^ (k + 2) * (‖y‖ + 1) := by gcongr; linarith
        _ < δ / 4 := hb3
    have hpart2 : |lpOnePairing G (tailLp G (m (k - 1)) (v n)) y| ≤ δ / 4 := by
      have htail_y : ∀ j, m (k - 1) ≤ j → ‖y.1 j‖ ≤ δ / 4 := fun j hj ↦ by
        have hd := hJ j (le_trans hk1 hj)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
        exact hd.le
      calc |lpOnePairing G (tailLp G (m (k - 1)) (v n)) y|
          ≤ (δ / 4) * ‖v n‖ := abs_lpOnePairing_tail_le G (m (k - 1)) (v n) y
              (by positivity) htail_y
        _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left hv1 (by positivity)
        _ = δ / 4 := mul_one _
    rw [hdecomp]
    calc |lpOnePairing G (prefixLp G (m (k - 1)) (v n)) y +
            lpOnePairing G (tailLp G (m (k - 1)) (v n)) y|
        ≤ |lpOnePairing G (prefixLp G (m (k - 1)) (v n)) y| +
            |lpOnePairing G (tailLp G (m (k - 1)) (v n)) y| := abs_add_le _ _
      _ < δ / 4 + δ / 4 := add_lt_add_of_lt_of_le hpart1 hpart2
      _ < δ := by linarith
  · have hv0 : v n = 0 := (hv_spec n).2 hlt
    simp [hv0, hδ]

private lemma jz_kept_bound
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (m : ℕ → ℕ) (S : ℕ → Set (lp G 1))
    (hS_spec : ∀ k u, u ∈ S k → u ∈ annihilatorSubmodule G W ∧
      ‖tailLp G (m (k + 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 5))
    (Φ : ℕ → Finset (lp G 1))
    (hΦ_sub : ∀ k, (Φ k : Set (lp G 1)) ⊆ S k)
    (hΦ_net : ∀ k, ∀ u ∈ S k, ∃ u' ∈ Φ k, ‖prefixLp G (m (k + 1)) (u - u')‖ < 1 / 16)
    (v : ℕ → lp G 1)
    (hv_pair : ∀ k u', u' ∈ Φ k → ∃ n₀, v n₀ = u')
    (T : (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) →L[ℝ] C₀(ℕ, ℝ))
    (hT_eval : ∀ n (y : c0Sum (fun m ↦ StrongDual ℝ (G m))),
      (T (W.mkQL y)) n = lpOnePairing G (v n) y)
    (y : c0Sum (fun m ↦ StrongDual ℝ (G m)))
    (k : ℕ) (wk : lp G 1)
    (hk : (1 / 2 : ℝ) ^ (k + 6) ≤ ‖wk‖)
    (huS : ((‖wk‖⁻¹) • wk) ∈ S k) :
    |lpOnePairing G wk y| ≤ ‖wk‖ * (‖T (Submodule.Quotient.mk y)‖ +
      (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖) := by
  let Y := c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W
  have hnorm_lift : ∀ (u : lp G 1), u ∈ annihilatorSubmodule G W →
      |lpOnePairing G u y| ≤ ‖u‖ * ‖(Submodule.Quotient.mk y : Y)‖ := fun u huW ↦ by
    have hcalc : lpOnePairing G u y = ((quotientDualEquiv G W).symm ⟨u, huW⟩)
        (Submodule.Quotient.mk y) := (quotientDualEquiv_symm_apply_mk G W ⟨u, huW⟩ y).symm
    rw [hcalc]
    have hb : ‖(quotientDualEquiv G W).symm ⟨u, huW⟩‖ ≤ ‖u‖ :=
      norm_quotientDualEquiv_symm_le G W ⟨u, huW⟩
    exact ((quotientDualEquiv G W).symm ⟨u, huW⟩).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hwk_pos : 0 < ‖wk‖ := lt_of_lt_of_le (by positivity) hk
  let u := (‖wk‖⁻¹) • wk
  obtain ⟨u', hu'Φ, hnet⟩ := hΦ_net k u huS
  have hu'S : u' ∈ S k := hΦ_sub k hu'Φ
  have hdiff_norm : ‖u - u'‖ ≤ 1 / 8 := by
    rw [← norm_prefixLp_add_norm_tailLp G (m (k + 1)) (u - u')]
    have htail_le : ‖tailLp G (m (k + 1)) (u - u')‖ ≤ 1 / 16 := by
      rw [map_sub]
      have h1 : ‖tailLp G (m (k + 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 5) := (hS_spec k u huS).2
      have h2 : ‖tailLp G (m (k + 1)) u'‖ ≤ (1 / 2 : ℝ) ^ (k + 5) := (hS_spec k u' hu'S).2
      have h5 : (1 / 2 : ℝ) ^ (k + 5) ≤ 1 / 32 := by
        calc (1 / 2 : ℝ) ^ (k + 5) ≤ (1 / 2 : ℝ) ^ 5 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 32 := by norm_num
      exact (norm_sub_le _ _).trans (by linarith)
    linarith
  have hdiff_eval : |lpOnePairing G u y - lpOnePairing G u' y| ≤
      (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := by
    rw [← sub_apply, ← map_sub]
    calc |lpOnePairing G (u - u') y|
        ≤ ‖u - u'‖ * ‖(Submodule.Quotient.mk y : Y)‖ :=
          hnorm_lift (u - u') (Submodule.sub_mem _ (hS_spec k u huS).1 (hS_spec k u' hu'S).1)
      _ ≤ (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ :=
          mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _)
  obtain ⟨n₀, hv_eq⟩ := hv_pair k u' hu'Φ
  have hu'_T : |lpOnePairing G u' y| ≤ ‖T (Submodule.Quotient.mk y)‖ := by
    have heval : (T (Submodule.Quotient.mk y)) n₀ = lpOnePairing G u' y := by
      change (T (W.mkQL y)) n₀ = lpOnePairing G u' y
      rw [hT_eval n₀ y, hv_eq]
    rw [← heval]
    exact (T (Submodule.Quotient.mk y)).toBCF.norm_coe_le_norm n₀
  have hu_eval : |lpOnePairing G u y| ≤
      ‖T (Submodule.Quotient.mk y)‖ + (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := by
    have htri : |lpOnePairing G u y| ≤
        |lpOnePairing G u y - lpOnePairing G u' y| + |lpOnePairing G u' y| := by
      simpa only [sub_add_cancel] using abs_add_le (lpOnePairing G u y - lpOnePairing G u' y)
        (lpOnePairing G u' y)
    linarith
  have hscale : lpOnePairing G wk y = ‖wk‖ * lpOnePairing G u y := by
    have hu_eq : wk = ‖wk‖ • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hwk_pos.ne', one_smul]
    conv_lhs => rw [hu_eq, map_smul, smul_apply, smul_eq_mul]
  rw [hscale, abs_mul, abs_of_pos hwk_pos]
  exact mul_le_mul_of_nonneg_left hu_eval hwk_pos.le

private lemma jz_lower_bound
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (nextN : ℕ → ℕ → ℕ)
    (hnextN : ∀ k n, n < nextN k n ∧ ∀ z ∈ annihilatorSubmodule G W,
      ∃ w ∈ annihilatorSubmodule G W,
        ‖w‖ ≤ ‖z‖ ∧
        ‖prefixLp G n (z - w)‖ ≤ (1 / 4 : ℝ) ^ (k + 6) * ‖z‖ ∧
        ‖tailLp G (nextN k n) w‖ ≤ (1 / 4 : ℝ) ^ (k + 6) * ‖z‖ ∧
        ‖w‖ + ‖z - w‖ ≤ (1 + (1 / 4 : ℝ) ^ (k + 6)) * ‖z‖)
    (m : ℕ → ℕ) (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) = nextN k (m k))
    (hm_ge : ∀ k, k ≤ m k)
    (S : ℕ → Set (lp G 1))
    (hS_eq : ∀ k, S k = {u : lp G 1 | u ∈ annihilatorSubmodule G W ∧ ‖u‖ ≤ 1 ∧
      ‖prefixLp G (m (k - 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 2) ∧
      ‖tailLp G (m (k + 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 5)})
    (Φ : ℕ → Finset (lp G 1))
    (hΦ_sub : ∀ k, (Φ k : Set (lp G 1)) ⊆ S k)
    (hΦ_net : ∀ k, ∀ u ∈ S k, ∃ u' ∈ Φ k, ‖prefixLp G (m (k + 1)) (u - u')‖ < 1 / 16)
    (v : ℕ → lp G 1)
    (hv_pair : ∀ k u', u' ∈ Φ k → ∃ n₀, v n₀ = u')
    (T : (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) →L[ℝ] C₀(ℕ, ℝ))
    (hT_eval : ∀ n (y : c0Sum (fun m ↦ StrongDual ℝ (G m))),
      (T (W.mkQL y)) n = lpOnePairing G (v n) y)
    (qy : c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) :
    (1 / 2 : ℝ) * ‖qy‖ ≤ ‖T qy‖ := by
  classical
  let Y := c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W
  let eps : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 6)
  have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
  by_cases hqy : qy = 0
  · simp [hqy]
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ qy
  have hmk_pos : 0 < ‖(Submodule.Quotient.mk y : Y)‖ := norm_pos_iff.mpr hqy
  obtain ⟨ψ, hψ_unit, hψ_val⟩ := exists_dual_vector ℝ (Submodule.Quotient.mk y : Y)
    (norm_ne_zero_iff.mpr hqy)
  let z_pair := quotientDualEquiv G W ψ
  let z : lp G 1 := z_pair.1
  have hzW : z ∈ annihilatorSubmodule G W := z_pair.2
  have hz1 : ‖z‖ ≤ 1 := by
    rw [show z = (c0SumDualEquiv G).symm (ψ.comp W.mkQL) from quotientDualEquiv_val G W ψ]
    rw [LinearIsometryEquiv.norm_map]
    have hmk : ‖W.mkQL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]; exact Submodule.Quotient.norm_mk_le W a
    calc ‖ψ.comp W.mkQL‖ ≤ ‖ψ‖ * ‖W.mkQL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hψ_unit.le hmk (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hz_eval : lpOnePairing G z y = ‖(Submodule.Quotient.mk y : Y)‖ := by
    have hcomp : lpOnePairing G z = ψ.comp W.mkQL := by
      rw [show z = (c0SumDualEquiv G).symm (ψ.comp W.mkQL) from quotientDualEquiv_val G W ψ,
        ← c0SumDualEquiv_apply]
      exact LinearIsometryEquiv.apply_symm_apply (c0SumDualEquiv G) (ψ.comp W.mkQL)
    rw [hcomp]
    exact hψ_val
  let P := { p : lp G 1 × lp G 1 //
    p.1 ∈ annihilatorSubmodule G W ∧ p.2 ∈ annihilatorSubmodule G W }
  let step : ℕ → P → P := fun k ⟨⟨_, rk⟩, _, hrk⟩ ↦
    let wk := Classical.choose ((hnextN k (m k)).2 rk hrk)
    let hwk := Classical.choose_spec ((hnextN k (m k)).2 rk hrk)
    ⟨⟨wk, rk - wk⟩, hwk.1, Submodule.sub_mem _ hrk hwk.1⟩
  let seq : ℕ → P := Nat.rec (motive := fun _ ↦ P) ⟨⟨(0 : lp G 1), z⟩, zero_mem _, hzW⟩ step
  let w : ℕ → lp G 1 := fun k ↦ (seq (k + 1)).1.1
  let r : ℕ → lp G 1 := fun k ↦ (seq k).1.2
  have hw_W : ∀ k, w k ∈ annihilatorSubmodule G W := fun k ↦ (seq (k + 1)).2.1
  have hr_W : ∀ k, r k ∈ annihilatorSubmodule G W := fun k ↦ (seq k).2.2
  have hr0 : r 0 = z := rfl
  have hstep_prop : ∀ k, r (k + 1) = r k - w k ∧
      ‖w k‖ ≤ ‖r k‖ ∧
      ‖prefixLp G (m k) (r (k + 1))‖ ≤ eps k * ‖r k‖ ∧
      ‖tailLp G (m (k + 1)) (w k)‖ ≤ eps k * ‖r k‖ ∧
      ‖w k‖ + ‖r (k + 1)‖ ≤ (1 + eps k) * ‖r k‖ := by
    intro k
    have hspec := Classical.choose_spec ((hnextN k (m k)).2 (r k) (hr_W k))
    refine ⟨rfl, hspec.2.1, hspec.2.2.1, ?_, hspec.2.2.2.2⟩
    rw [hm_succ k]
    exact hspec.2.2.2.1
  have heps_sum : ∀ K, ∑ i ∈ Finset.range K, eps i ≤ 1 / 2000 := fun K ↦ by
    have hgeom : ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
      rw [show ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = (1 - (1 / 4 : ℝ) ^ K) * (4 / 3) by ring]
      linarith
    have hfac : ∑ i ∈ Finset.range K, eps i =
        (1 / 4 : ℝ) ^ 6 * ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [eps]
      rw [← pow_add, add_comm]
    rw [hfac]
    nlinarith [show (1 / 4 : ℝ) ^ 6 = 1 / 4096 by norm_num]
  have hr_bound : ∀ k, ‖r k‖ ≤ 1 + 2 * ∑ i ∈ Finset.range k, eps i := by
    intro k
    induction k with
    | zero => simpa [hr0] using hz1
    | succ k ih =>
      have h2 : ‖r k‖ ≤ 2 := by linarith [heps_sum k]
      have hle := (hstep_prop k).2.2.2.2
      have hpos : ‖r (k + 1)‖ ≤ (1 + eps k) * ‖r k‖ := by linarith [norm_nonneg (w k)]
      calc ‖r (k + 1)‖
          ≤ ‖r k‖ + eps k * ‖r k‖ := by linarith
        _ ≤ (1 + 2 * ∑ i ∈ Finset.range k, eps i) + eps k * 2 := by gcongr
        _ = 1 + 2 * ∑ i ∈ Finset.range (k + 1), eps i := by rw [Finset.sum_range_succ]; ring
  have hr_le2 : ∀ k, ‖r k‖ ≤ 2 := fun k ↦ by linarith [hr_bound k, heps_sum k]
  have hw_sum_bound : ∀ K, ∑ k ∈ Finset.range K, ‖w k‖ + ‖r K‖ ≤
      1 + 2 * ∑ i ∈ Finset.range K, eps i := by
    intro K
    induction K with
    | zero => simpa [hr0] using hz1
    | succ K ih =>
      have hle := (hstep_prop K).2.2.2.2
      have hle2 := hr_le2 K
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith [heps_pos K]
  have hw_sum_le : ∀ K, ∑ k ∈ Finset.range K, ‖w k‖ ≤ 9 / 8 := fun K ↦ by
    linarith [hw_sum_bound K, heps_sum K, norm_nonneg (r K)]
  have hz_decomp : ∀ K, z = (∑ k ∈ Finset.range K, w k) + r K := fun K ↦ by
    induction K with
    | zero => simp [hr0]
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc, (hstep_prop K).1, add_sub_cancel]
      exact ih
  have hr_weak_zero : Tendsto (fun K ↦ lpOnePairing G (r K) y) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (y.2)) (δ / 4) (by positivity)
    have heps_lim : Tendsto (fun K : ℕ ↦ 2 * eps (K - 1) * (‖y‖ + 1)) atTop (𝓝 0) := by
      have ht : Tendsto (fun K : ℕ ↦ (1 / 4 : ℝ) ^ ((K - 1) + 6)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          ((tendsto_add_atTop_nat 6).comp (tendsto_sub_atTop_nat 1))
      simpa [eps] using (ht.const_mul 2).mul_const (‖y‖ + 1)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp heps_lim) (δ / 4) (by positivity)
    refine ⟨max (J + 1) (max 1 K₂), fun K hK ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hsplit : lpOnePairing G (r K) y =
        lpOnePairing G (prefixLp G (m (K - 1)) (r K)) y +
        lpOnePairing G (tailLp G (m (K - 1)) (r K)) y := by
      rw [← add_apply, ← map_add, prefixLp_add_tailLp]
    have hK1 : K = (K - 1) + 1 := by omega
    have hpref_r : ‖prefixLp G (m (K - 1)) (r K)‖ ≤ 2 * eps (K - 1) := by
      rw [hK1]
      have hstep := (hstep_prop (K - 1)).2.2.1
      calc ‖prefixLp G (m (K - 1)) (r ((K - 1) + 1))‖
          ≤ eps (K - 1) * ‖r (K - 1)‖ := hstep
        _ ≤ eps (K - 1) * 2 := mul_le_mul_of_nonneg_left (hr_le2 _) (heps_pos _).le
        _ = 2 * eps (K - 1) := mul_comm _ _
    have hp1 : |lpOnePairing G (prefixLp G (m (K - 1)) (r K)) y| < δ / 4 := by
      have hb := (lpOnePairing G (prefixLp G (m (K - 1)) (r K))).le_opNorm y
      rw [(lpOnePairing G).norm_map] at hb
      have hlim := hK₂ K (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlim
      calc |lpOnePairing G (prefixLp G (m (K - 1)) (r K)) y|
          ≤ ‖prefixLp G (m (K - 1)) (r K)‖ * ‖y‖ := hb
        _ ≤ (2 * eps (K - 1)) * (‖y‖ + 1) := by gcongr; linarith
        _ < δ / 4 := hlim
    have hp2 : |lpOnePairing G (tailLp G (m (K - 1)) (r K)) y| ≤ δ / 2 := by
      have hy_tail : ∀ j, m (K - 1) ≤ j → ‖y.1 j‖ ≤ δ / 4 := fun j hj ↦ by
        have hk_ge : J ≤ m (K - 1) := le_trans (by omega) (hm_ge (K - 1))
        have hd := hJ j (le_trans hk_ge hj)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
        exact hd.le
      calc |lpOnePairing G (tailLp G (m (K - 1)) (r K)) y|
          ≤ (δ / 4) * ‖r K‖ := abs_lpOnePairing_tail_le G _ (r K) y (by positivity) hy_tail
        _ ≤ (δ / 4) * 2 := mul_le_mul_of_nonneg_left (hr_le2 K) (by positivity)
        _ = δ / 2 := by ring
    rw [hsplit]
    calc |lpOnePairing G (prefixLp G (m (K - 1)) (r K)) y +
            lpOnePairing G (tailLp G (m (K - 1)) (r K)) y|
        ≤ |lpOnePairing G (prefixLp G (m (K - 1)) (r K)) y| +
            |lpOnePairing G (tailLp G (m (K - 1)) (r K)) y| := abs_add_le _ _
      _ < δ / 4 + δ / 2 := add_lt_add_of_lt_of_le hp1 hp2
      _ < δ := by linarith
  have hw_pref_bound : ∀ k, ‖prefixLp G (m (k - 1)) (w k)‖ ≤ 4 * eps (k - 1) := fun k ↦ by
    cases k with
    | zero =>
      simp only [Nat.zero_sub, hm0, norm_prefixLp_eq_sum, Finset.range_zero, Finset.sum_empty]
      positivity
    | succ k =>
      have h1 : w (k + 1) = r (k + 1) - r (k + 2) := by
        have hstep1 : r (k + 2) = r (k + 1) - w (k + 1) := (hstep_prop (k + 1)).1
        rw [hstep1]
        abel
      have hle1 : ‖prefixLp G (m k) (r (k + 1))‖ ≤ 2 * eps k := by
        have h := (hstep_prop k).2.2.1
        have h2 : eps k * ‖r k‖ ≤ eps k * 2 :=
          mul_le_mul_of_nonneg_left (hr_le2 k) (heps_pos k).le
        linarith
      have hle2 : ‖prefixLp G (m k) (r (k + 2))‖ ≤ 2 * eps (k + 1) := by
        have hm_le : m k ≤ m (k + 1) := by rw [hm_succ k]; exact (hnextN k (m k)).1.le
        have hmle : ‖prefixLp G (m k) (r (k + 2))‖ ≤ ‖prefixLp G (m (k + 1)) (r (k + 2))‖ :=
          norm_prefixLp_mono G hm_le _
        have hstep2 : ‖prefixLp G (m (k + 1)) (r (k + 2))‖ ≤ eps (k + 1) * ‖r (k + 1)‖ :=
          (hstep_prop (k + 1)).2.2.1
        have h2 : eps (k + 1) * ‖r (k + 1)‖ ≤ eps (k + 1) * 2 :=
          mul_le_mul_of_nonneg_left (hr_le2 (k + 1)) (heps_pos (k + 1)).le
        linarith
      have heps_dec : eps (k + 1) ≤ eps k := by
        dsimp only [eps]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have htri : ‖prefixLp G (m k) (w (k + 1))‖ ≤
          ‖prefixLp G (m k) (r (k + 1))‖ + ‖prefixLp G (m k) (r (k + 2))‖ := by
        rw [h1, map_sub]
        exact norm_sub_le _ _
      have hsub : (k + 1) - 1 = k := by omega
      rw [hsub]
      linarith
  have hw_tail_bound : ∀ k, ‖tailLp G (m (k + 1)) (w k)‖ ≤ 2 * eps k := fun k ↦ by
    have h := (hstep_prop k).2.2.2.1
    have h2 : eps k * ‖r k‖ ≤ eps k * 2 :=
      mul_le_mul_of_nonneg_left (hr_le2 k) (heps_pos k).le
    linarith
  have hw_u_in_S : ∀ k, (1 / 2 : ℝ) ^ (k + 6) ≤ ‖w k‖ →
      ((‖w k‖⁻¹) • w k) ∈ S k := by
    intro k hk
    rw [hS_eq k]
    have hwk_pos : 0 < ‖w k‖ := lt_of_lt_of_le (by positivity) hk
    refine ⟨Submodule.smul_mem _ _ (hw_W k), ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwk_pos.le),
        inv_mul_cancel₀ hwk_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwk_pos.le),
        inv_mul_le_iff₀ hwk_pos]
      have h4 : 4 * eps (k - 1) ≤ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 6) := by
        dsimp only [eps]
        have hpow : (1 / 4 : ℝ) ^ (k - 1 + 6) ≤ (1 / 4 : ℝ) ^ (k + 5) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hsq : (1 / 4 : ℝ) ^ (k + 5) = (1 / 2 : ℝ) ^ (k + 5) * (1 / 2 : ℝ) ^ (k + 5) := by
          rw [← mul_pow]; norm_num
        have hmul4 : 4 * (1 / 4 : ℝ) ^ (k + 5) =
            (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 6) := by
          rw [hsq]
          have ha : (1 / 2 : ℝ) ^ (k + 5) = (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (k + 2) := by
            rw [← pow_add]; congr 1; omega
          have hb : (1 / 2 : ℝ) ^ (k + 6) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 5) := by
            rw [pow_succ']
          rw [hb]
          nth_rw 1 [ha]
          ring
        linarith
      have hmul : (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 6) ≤
          (1 / 2 : ℝ) ^ (k + 2) * ‖w k‖ :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      rw [mul_comm ((1 / 2 : ℝ) ^ (k + 2)) ‖w k‖] at hmul
      exact (hw_pref_bound k).trans (h4.trans hmul)
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwk_pos.le),
        inv_mul_le_iff₀ hwk_pos]
      have h2 : 2 * eps k = (1 / 2 : ℝ) ^ (k + 5) * (1 / 2 : ℝ) ^ (k + 6) := by
        dsimp only [eps]
        have hid : (1 / 4 : ℝ) ^ (k + 6) = (1 / 2 : ℝ) ^ (k + 6) * (1 / 2 : ℝ) ^ (k + 6) := by
          rw [← mul_pow]; norm_num
        rw [hid, pow_succ' (1 / 2 : ℝ) (k + 5)]
        ring
      have hmul : (1 / 2 : ℝ) ^ (k + 5) * (1 / 2 : ℝ) ^ (k + 6) ≤
          (1 / 2 : ℝ) ^ (k + 5) * ‖w k‖ :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      rw [mul_comm ((1 / 2 : ℝ) ^ (k + 5)) ‖w k‖] at hmul
      exact (hw_tail_bound k).trans (h2.symm ▸ hmul)
  have hS_spec : ∀ k u, u ∈ S k → u ∈ annihilatorSubmodule G W ∧
      ‖tailLp G (m (k + 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 5) := fun k u hu ↦ by
    rw [hS_eq k] at hu
    exact ⟨hu.1, hu.2.2.2⟩
  have hnorm_lift : ∀ (u : lp G 1), u ∈ annihilatorSubmodule G W →
      |lpOnePairing G u y| ≤ ‖u‖ * ‖(Submodule.Quotient.mk y : Y)‖ := fun u huW ↦ by
    have hcalc : lpOnePairing G u y = ((quotientDualEquiv G W).symm ⟨u, huW⟩)
        (Submodule.Quotient.mk y) := (quotientDualEquiv_symm_apply_mk G W ⟨u, huW⟩ y).symm
    rw [hcalc]
    have hb : ‖(quotientDualEquiv G W).symm ⟨u, huW⟩‖ ≤ ‖u‖ :=
      norm_quotientDualEquiv_symm_le G W ⟨u, huW⟩
    exact ((quotientDualEquiv G W).symm ⟨u, huW⟩).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hK_lim : ∀ K : ℕ, |lpOnePairing G z y - lpOnePairing G (r K) y| ≤
      (9 / 8 : ℝ) * ‖T (Submodule.Quotient.mk y)‖ +
        (1 / 4 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := by
    intro K
    have hsum_eval : ∀ s : Finset ℕ,
        (lpOnePairing G (∑ k ∈ s, w k)) y = ∑ k ∈ s, lpOnePairing G (w k) y := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [ha, map_add, add_apply]
    have heq : lpOnePairing G z y - lpOnePairing G (r K) y =
        ∑ k ∈ Finset.range K, lpOnePairing G (w k) y := by
      conv_lhs => rw [hz_decomp K, map_add, add_apply, hsum_eval]
      ring
    rw [heq]
    let kept := (Finset.range K).filter fun k ↦ (1 / 2 : ℝ) ^ (k + 6) ≤ ‖w k‖
    let small := (Finset.range K).filter fun k ↦ ¬((1 / 2 : ℝ) ^ (k + 6) ≤ ‖w k‖)
    have hsplit_sum : ∑ k ∈ Finset.range K, |lpOnePairing G (w k) y| =
        (∑ k ∈ kept, |lpOnePairing G (w k) y|) + ∑ k ∈ small, |lpOnePairing G (w k) y| :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hkept_sum : ∑ k ∈ kept, |lpOnePairing G (w k) y| ≤
        (9 / 8 : ℝ) * (‖T (Submodule.Quotient.mk y)‖ +
          (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖) := by
      calc ∑ k ∈ kept, |lpOnePairing G (w k) y|
          ≤ ∑ k ∈ kept, ‖w k‖ * (‖T (Submodule.Quotient.mk y)‖ +
              (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖) :=
            Finset.sum_le_sum fun k hk ↦ jz_kept_bound G W m S hS_spec Φ hΦ_sub hΦ_net
              v hv_pair T hT_eval y k (w k) (Finset.mem_filter.mp hk).2
              (hw_u_in_S k (Finset.mem_filter.mp hk).2)
        _ = (∑ k ∈ kept, ‖w k‖) * (‖T (Submodule.Quotient.mk y)‖ +
              (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ (9 / 8 : ℝ) * (‖T (Submodule.Quotient.mk y)‖ +
              (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ norm_nonneg _).trans (hw_sum_le K)
    have hsmall_sum : ∑ k ∈ small, |lpOnePairing G (w k) y| ≤
        (1 / 32 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := by
      calc ∑ k ∈ small, |lpOnePairing G (w k) y|
          ≤ ∑ k ∈ small, ‖w k‖ * ‖(Submodule.Quotient.mk y : Y)‖ :=
            Finset.sum_le_sum fun k _ ↦ hnorm_lift (w k) (hw_W k)
        _ ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 6) * ‖(Submodule.Quotient.mk y : Y)‖ := by
            refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity)
            have hlt : ‖w k‖ < (1 / 2 : ℝ) ^ (k + 6) :=
              not_le.mp (Finset.mem_filter.mp hk).2
            exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
        _ = (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 6)) *
              ‖(Submodule.Quotient.mk y : Y)‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 32 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hgeom : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
              rw [show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = (1 - (1 / 2 : ℝ) ^ K) * 2 by ring]
              linarith
            have hfac : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 6) =
                (1 / 2 : ℝ) ^ 6 * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← pow_add, add_comm]
            rw [hfac]
            nlinarith [show (1 / 2 : ℝ) ^ 6 = 1 / 64 by norm_num]
    calc |∑ k ∈ Finset.range K, lpOnePairing G (w k) y|
        ≤ ∑ k ∈ Finset.range K, |lpOnePairing G (w k) y| := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ k ∈ kept, |lpOnePairing G (w k) y|) + ∑ k ∈ small, |lpOnePairing G (w k) y| :=
          hsplit_sum
      _ ≤ (9 / 8 : ℝ) * (‖T (Submodule.Quotient.mk y)‖ +
            (1 / 8 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖) +
          (1 / 32 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := add_le_add hkept_sum hsmall_sum
      _ ≤ (9 / 8 : ℝ) * ‖T (Submodule.Quotient.mk y)‖ +
            (1 / 4 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ := by
          nlinarith [norm_nonneg (Submodule.Quotient.mk y : Y)]
  have hlim : Tendsto (fun K ↦ |lpOnePairing G z y - lpOnePairing G (r K) y|) atTop
      (𝓝 |lpOnePairing G z y|) := by
    simpa using (tendsto_const_nhds.sub hr_weak_zero).abs
  have hfinal : |lpOnePairing G z y| ≤
      (9 / 8 : ℝ) * ‖T (Submodule.Quotient.mk y)‖ +
        (1 / 4 : ℝ) * ‖(Submodule.Quotient.mk y : Y)‖ :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hK_lim)
  rw [hz_eval, abs_of_pos hmk_pos] at hfinal
  linarith

/-- The Johnson–Zippin (1974) theorem: any quotient `c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W`
embeds isomorphically as a closed subspace of `C₀(ℕ, ℝ)`. -/
theorem exists_closedSubmodule_c0_iso
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))] :
    ∃ (X : Submodule ℝ C₀(ℕ, ℝ)), IsClosed (X : Set C₀(ℕ, ℝ)) ∧
      Nonempty ((c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) ≃L[ℝ] X) := by
  classical
  let nextN : ℕ → ℕ → ℕ := fun k n ↦
    Classical.choose (johnson_zippin_approx G W n (by positivity : 0 < (1 / 4 : ℝ) ^ (k + 6)))
  have hnextN : ∀ k n, n < nextN k n ∧ ∀ z ∈ annihilatorSubmodule G W,
      ∃ w ∈ annihilatorSubmodule G W,
        ‖w‖ ≤ ‖z‖ ∧
        ‖prefixLp G n (z - w)‖ ≤ (1 / 4 : ℝ) ^ (k + 6) * ‖z‖ ∧
        ‖tailLp G (nextN k n) w‖ ≤ (1 / 4 : ℝ) ^ (k + 6) * ‖z‖ ∧
        ‖w‖ + ‖z - w‖ ≤ (1 + (1 / 4 : ℝ) ^ (k + 6)) * ‖z‖ := fun k n ↦
    Classical.choose_spec (johnson_zippin_approx G W n (by positivity))
  let m : ℕ → ℕ := Nat.rec 0 (fun k mk ↦ nextN k mk)
  have hm_ge : ∀ k, k ≤ m k := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : m k < nextN k (m k) := (hnextN k (m k)).1
      have hsucc : m (k + 1) = nextN k (m k) := rfl
      omega
  let S : ℕ → Set (lp G 1) := fun k ↦
    {u : lp G 1 | u ∈ annihilatorSubmodule G W ∧ ‖u‖ ≤ 1 ∧
      ‖prefixLp G (m (k - 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 2) ∧
      ‖tailLp G (m (k + 1)) u‖ ≤ (1 / 2 : ℝ) ^ (k + 5)}
  have hΦ : ∀ k, ∃ Φ : Finset (lp G 1), (Φ : Set (lp G 1)) ⊆ S k ∧
      ∀ u ∈ S k, ∃ u' ∈ Φ, ‖prefixLp G (m (k + 1)) (u - u')‖ < 1 / 16 :=
    fun k ↦ jz_S_net G m S (fun _ _ hu ↦ hu.2.1) k
  choose Φ hΦ_sub hΦ_net using hΦ
  let v : ℕ → lp G 1 := fun n ↦
    let p := n.unpair
    if h : p.2 < (Φ p.1).card then ((Φ p.1).equivFin.symm ⟨p.2, h⟩).1 else 0
  have hv_memW : ∀ n, v n ∈ annihilatorSubmodule G W := fun n ↦ by
    dsimp only [v]
    split_ifs with h
    · exact (hΦ_sub n.unpair.1 ((Φ n.unpair.1).equivFin.symm ⟨n.unpair.2, h⟩).2).1
    · exact zero_mem _
  have hv_norm : ∀ n, ‖v n‖ ≤ 1 := fun n ↦ by
    dsimp only [v]
    split_ifs with h
    · exact (hΦ_sub n.unpair.1 ((Φ n.unpair.1).equivFin.symm ⟨n.unpair.2, h⟩).2).2.1
    · simp
  have hv_spec : ∀ n,
      (n.unpair.2 < (Φ n.unpair.1).card →
        v n ∈ annihilatorSubmodule G W ∧ ‖v n‖ ≤ 1 ∧
        ‖prefixLp G (m (n.unpair.1 - 1)) (v n)‖ ≤ (1 / 2 : ℝ) ^ (n.unpair.1 + 2)) ∧
      (¬n.unpair.2 < (Φ n.unpair.1).card → v n = 0) := fun n ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hS := hΦ_sub n.unpair.1 ((Φ n.unpair.1).equivFin.symm ⟨n.unpair.2, h⟩).2
      have hv_eq : v n = ((Φ n.unpair.1).equivFin.symm ⟨n.unpair.2, h⟩).1 := by
        dsimp only [v]; split_ifs; rfl
      rw [hv_eq]
      exact ⟨hS.1, hS.2.1, hS.2.2.1⟩
    · dsimp only [v]; split_ifs; rfl
  have hv_pair : ∀ k u', u' ∈ Φ k → ∃ n₀, v n₀ = u' := fun k u' hu'Φ ↦ by
    let j := ((Φ k).equivFin ⟨u', hu'Φ⟩).1
    refine ⟨Nat.pair k j, ?_⟩
    have hj_lt : j < (Φ k).card := ((Φ k).equivFin ⟨u', hu'Φ⟩).2
    dsimp only [v]
    rw [Nat.unpair_pair k j]
    split_ifs with h
    · exact congrArg Subtype.val ((Φ k).equivFin.symm_apply_apply ⟨u', hu'Φ⟩)
    · exact absurd hj_lt h
  let Y := c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W
  have hT_c0 : ∀ y : c0Sum (fun m ↦ StrongDual ℝ (G m)),
      Tendsto (fun n ↦ lpOnePairing G (v n) y) atTop (𝓝 0) :=
    jz_tendsto_zero G W m hm_ge Φ v hv_spec
  let ψ_v : ℕ → StrongDual ℝ Y := fun n ↦ (quotientDualEquiv G W).symm ⟨v n, hv_memW n⟩
  have hψ_norm : ∀ n, ‖ψ_v n‖ ≤ 1 := fun n ↦
    (norm_quotientDualEquiv_symm_le G W ⟨v n, hv_memW n⟩).trans (hv_norm n)
  have hψ_eval : ∀ n (y : c0Sum (fun m ↦ StrongDual ℝ (G m))),
      ψ_v n (W.mkQL y) = lpOnePairing G (v n) y :=
    fun n y ↦ quotientDualEquiv_symm_apply_mkQL G W ⟨v n, hv_memW n⟩ y
  have hψ_c0 : ∀ qy : Y, Tendsto (fun n ↦ ψ_v n qy) atTop (𝓝 0) := fun qy ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ qy
    change Tendsto (fun n ↦ ψ_v n (W.mkQL y)) atTop (𝓝 0)
    simpa only [hψ_eval] using hT_c0 y
  let T_fun : Y → C₀(ℕ, ℝ) := fun qy ↦
    { toFun := fun n ↦ ψ_v n qy
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite ℕ, Nat.cofinite_eq_atTop]
        exact hψ_c0 qy }
  let T : Y →L[ℝ] C₀(ℕ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := T_fun
        map_add' := fun q₁ q₂ ↦ by ext n; exact (ψ_v n).map_add q₁ q₂
        map_smul' := fun c q₁ ↦ by ext n; exact (ψ_v n).map_smul c q₁ }
      1 fun qy ↦ by
        rw [one_mul]
        change ‖(T_fun qy).toBCF‖ ≤ ‖qy‖
        refine (BoundedContinuousFunction.norm_le (norm_nonneg qy)).2 fun n ↦ ?_
        change |ψ_v n qy| ≤ ‖qy‖
        calc |ψ_v n qy| ≤ ‖ψ_v n‖ * ‖qy‖ := (ψ_v n).le_opNorm qy
          _ ≤ 1 * ‖qy‖ := mul_le_mul_of_nonneg_right (hψ_norm n) (norm_nonneg _)
          _ = ‖qy‖ := one_mul _
  have hT_lower : ∀ qy : Y, (1 / 2 : ℝ) * ‖qy‖ ≤ ‖T qy‖ :=
    jz_lower_bound G W nextN hnextN m rfl (fun _ ↦ rfl) hm_ge S (fun _ ↦ rfl) Φ hΦ_sub hΦ_net
      v hv_pair T hψ_eval
  have hT_inj : Function.Injective T := fun q₁ q₂ h ↦ by
    have h0 : ‖q₁ - q₂‖ ≤ 0 := by
      have h1 := hT_lower (q₁ - q₂)
      rw [map_sub, h, sub_self, norm_zero] at h1
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hC0_comp : CompleteSpace (c0Sum (fun m ↦ StrongDual ℝ (G m))) :=
    (isClosed_c0Sum (fun m ↦ StrongDual ℝ (G m))).completeSpace_coe
  have hY_comp : CompleteSpace Y :=
    @Submodule.Quotient.completeSpace _ _ _ _ _ W hC0_comp
  let X : Submodule ℝ C₀(ℕ, ℝ) := LinearMap.range T.toLinearMap
  have hX_closed : IsClosed (X : Set C₀(ℕ, ℝ)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hx
    have hpre : ∀ n, ∃ qn : Y, T qn = u n := fun n ↦ hu n
    choose q hq using hpre
    have hq_cauchy : CauchySeq q := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hx.cauchySeq) (ε / 2) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd := hN m hm n hn
      rw [dist_eq_norm, ← hq m, ← hq n, ← map_sub] at hd
      have hlow := hT_lower (q m - q n)
      rw [dist_eq_norm]
      linarith
    obtain ⟨q₀, hq₀⟩ := @cauchySeq_tendsto_of_complete _ _ _ _ hY_comp q hq_cauchy
    have hTq₀ : Tendsto (fun n ↦ T (q n)) atTop (𝓝 (T q₀)) :=
      T.continuous.continuousAt.tendsto.comp hq₀
    have heq : T q₀ = x := tendsto_nhds_unique (by simpa [hq] using hTq₀) hx
    exact ⟨q₀, heq⟩
  let eLin : Y ≃ₗ[ℝ] X :=
    LinearEquiv.ofBijective
      (T.codRestrict X (LinearMap.mem_range_self T.toLinearMap)).toLinearMap
      ⟨fun q₁ q₂ h ↦ hT_inj (congrArg Subtype.val h), fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩⟩
  let e : Y ≃L[ℝ] X :=
    { eLin with
      continuous_toFun := (T.codRestrict X (LinearMap.mem_range_self T.toLinearMap)).continuous
      continuous_invFun := by
        refine AddMonoidHomClass.continuous_of_bound eLin.symm 2 fun ⟨_, q, hq⟩ ↦ ?_
        have hback : eLin.symm ⟨T q, ⟨q, rfl⟩⟩ = q := eLin.symm_apply_apply q
        have hsub : (⟨_, ⟨q, hq⟩⟩ : X) = ⟨T q, ⟨q, rfl⟩⟩ := Subtype.ext hq.symm
        have hnorm : ‖(⟨T q, ⟨q, rfl⟩⟩ : X)‖ = ‖T q‖ := rfl
        rw [hsub, hback, hnorm]
        linarith [hT_lower q] }
  exact ⟨X, hX_closed, ⟨e⟩⟩

/-- If `E` is complementably universal for duals of closed subspaces of `C₀(ℕ, ℝ)`, then
`annihilatorSubmodule G W` embeds as a complemented subspace of `E`. -/
theorem isComplementedSubspaceIso_annihilator_of_universal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hUniv : IsComplementablyUniversalDualC0 ℝ E)
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))] :
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ (annihilatorSubmodule G W) E := by
  obtain ⟨X, hX_closed, ⟨e⟩⟩ := exists_closedSubmodule_c0_iso G W
  have h1 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ (StrongDual ℝ X) E :=
    hUniv X hX_closed
  have h2 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)) (StrongDual ℝ X) :=
    (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv e).dual
  have h3 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (annihilatorSubmodule G W)
      (StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)) :=
    ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
      (quotientDualEquiv G W).symm
  exact (h3.trans h2).trans h1

end JohnsonZippin

end JohnsonSzankowski

end NormedSpace
