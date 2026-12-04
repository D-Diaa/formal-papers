module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Subexponential Discrete Convolutions for Periodic $q^{-3/2}$ Sequences

Elementary asymptotic stability of $q^{-3/2}$ periodic probability laws on $\mathbb{N}$ under
finite discrete convolution, supporting the proof of Stephenson's multitype local limit theorem in
`PaperLib.Probability.BranchingProcess.KestenLocalLimit`.

## Main declarations

- `PaperLib.natConv`: discrete convolution $(p * q)(n) = \sum_{k=0}^n p(k)\, q(n - k)$.
- `PaperLib.listNatConv`: iterated discrete convolution over a list of indexed sequences.
- `PaperLib.tendsto_rpow_mul_natConv`: if $p, q$ are probability laws on $\mathbb{N}$ supported on
  residue classes $a, b \pmod d$ with $n^{3/2} p(n) \to L_1$ and $n^{3/2} q(n) \to L_2$, then
  $n^{3/2} (p * q)(n) \to L_1 + L_2$ along $a + b \pmod d$.
- `PaperLib.tendsto_rpow_mul_listNatConv`: iterated version for any nonempty list of types.

## Source correspondence

- Chistyakov (1964), *A theorem on sums of independent positive random variables and its
  applications to branching random processes*, Theory Probab. Appl. 9(4), 640–648:
  `PaperLib.tendsto_rpow_mul_natConv`, `PaperLib.tendsto_rpow_mul_listNatConv`.
-/

public section

open Filter Set
open scoped BigOperators Nat Real Topology

namespace PaperLib

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Discrete convolution $(p * q)(n) = \sum_{k=0}^n p(k)\, q(n - k)$ of real sequences on
$\mathbb{N}$. -/
def natConv (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), p k * q (n - k)

/-- Iterated discrete convolution over a list of indexed sequences. -/
def listNatConv {ι : Type*} (p : ι → ℕ → ℝ) : List ι → ℕ → ℝ
  | [] => fun n ↦ if n = 0 then 1 else 0
  | i :: l => natConv (p i) (listNatConv p l)

theorem natConv_def (p q : ℕ → ℝ) (n : ℕ) :
    natConv p q n = ∑ k ∈ Finset.range (n + 1), p k * q (n - k) := by rfl

theorem listNatConv_nil {ι : Type*} (p : ι → ℕ → ℝ) (n : ℕ) :
    listNatConv p [] n = if n = 0 then 1 else 0 := by rfl

theorem listNatConv_cons {ι : Type*} (p : ι → ℕ → ℝ) (i : ι) (l : List ι) :
    listNatConv p (i :: l) = natConv (p i) (listNatConv p l) := by rfl

theorem natConv_nonneg {p q : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (n : ℕ) :
    0 ≤ natConv p q n :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (hq (n - k))

theorem hasSum_natConv {p q : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    {S₁ S₂ : ℝ} (hS₁ : HasSum p S₁) (hS₂ : HasSum q S₂) :
    HasSum (natConv p q) (S₁ * S₂) := by
  have hca := hasSum_sum_range_mul_of_summable_norm
    (hS₁.summable.congr fun n ↦ by rw [Real.norm_of_nonneg (hp n)])
    (hS₂.summable.congr fun n ↦ by rw [Real.norm_of_nonneg (hq n)])
  rw [hS₁.tsum_eq, hS₂.tsum_eq] at hca
  exact hca

theorem natConv_eq_zero_of_mod_ne {p q : ℕ → ℝ} {d a b : ℕ}
    (hp : ∀ n, n % d ≠ a % d → p n = 0) (hq : ∀ n, n % d ≠ b % d → q n = 0)
    {n : ℕ} (hn : n % d ≠ (a + b) % d) : natConv p q n = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases h1 : k % d = a % d
  · have h2 : (n - k) % d ≠ b % d := by
      intro heq
      apply hn
      have hadd : k + (n - k) = n := Nat.add_sub_cancel' hkn
      rw [← hadd, Nat.add_mod, h1, heq, ← Nat.add_mod]
    rw [hq (n - k) h2, mul_zero]
  · rw [hp k h1, zero_mul]

/-- **Subexponential convolution theorem for $q^{-3/2}$ periodic probability sequences**: if $p, q$
are probability laws on $\mathbb{N}$ supported on single residue classes $a, b \pmod d$ with
$n^{3/2} p(n) \to L_1$ and $n^{3/2} q(n) \to L_2$ along their residue classes, then $p * q$ is a
probability law supported on $a + b \pmod d$ with $n^{3/2} (p * q)(n) \to L_1 + L_2$ along
$a + b \pmod d$. -/
theorem tendsto_rpow_mul_natConv {p q : ℕ → ℝ} {d a b : ℕ} {L₁ L₂ : ℝ}
    (hd : 0 < d) (hp_nn : ∀ n, 0 ≤ p n) (hq_nn : ∀ n, 0 ≤ q n)
    (hp_sum : HasSum p 1) (hq_sum : HasSum q 1)
    (hp_mod : ∀ n, n % d ≠ a % d → p n = 0) (hq_mod : ∀ n, n % d ≠ b % d → q n = 0)
    (hp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * p n)
      (atTop ⊓ 𝓟 {n | n % d = a % d}) (𝓝 L₁))
    (hq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * q n)
      (atTop ⊓ 𝓟 {n | n % d = b % d}) (𝓝 L₂)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * natConv p q n)
      (atTop ⊓ 𝓟 {n | n % d = (a + b) % d}) (𝓝 (L₁ + L₂)) := by
  have hne_mod : ∀ r : ℕ, NeBot (atTop ⊓ 𝓟 {n : ℕ | n % d = r % d}) := fun r ↦ by
    refine Filter.inf_principal_neBot_iff.mpr fun U hU ↦ ?_
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU
    refine ⟨r + N * d, hN _ ?_, by simp [Nat.add_mul_mod_self_right]⟩
    have : 1 ≤ d := hd
    nlinarith
  have hL₁_nn : 0 ≤ L₁ :=
    @ge_of_tendsto ℝ ℕ _ _ _ _ _ _ _ (hne_mod a) hp_lim (Eventually.of_forall fun n ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hp_nn n))
  have hL₂_nn : 0 ≤ L₂ :=
    @ge_of_tendsto ℝ ℕ _ _ _ _ _ _ _ (hne_mod b) hq_lim (Eventually.of_forall fun n ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hq_nn n))
  have hbd_seq : ∀ (u : ℕ → ℝ) (r : ℕ) (L : ℝ),
      (∀ n, 0 ≤ u n) → (∀ n, n % d ≠ r % d → u n = 0) →
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * u n)
        (atTop ⊓ 𝓟 {n | n % d = r % d}) (𝓝 L) →
      ∃ K > 0, ∀ n : ℕ, (n : ℝ) ^ (3 / 2 : ℝ) * u n ≤ K := by
    intro u r L hu_nn hu_mod hu_lim
    have hev := hu_lim.eventually (Iio_mem_nhds (lt_add_one L))
    rw [Filter.eventually_inf_principal] at hev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    let K₀ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * u n
    refine ⟨max (max K₀ (L + 1)) 1, by positivity, fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (f := fun k : ℕ ↦ (k : ℝ) ^ (3 / 2 : ℝ) * u k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · by_cases hmod : n % d = r % d
      · exact (hN n (by omega) hmod).le.trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hu_mod n hmod, mul_zero]; positivity
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := hbd_seq p a L₁ hp_nn hp_mod hp_lim
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := hbd_seq q b L₂ hq_nn hq_mod hq_lim
  let K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le hK₁_pos (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp_tail_lim : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, p k) atTop (𝓝 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg hp_nn _).mp hp_sum
  have hq_tail_lim : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, q k) atTop (𝓝 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg hq_nn _).mp hq_sum
  let η : ℝ := ε / (8 * (2 ^ (3 / 2 : ℝ) * K + L₁ + L₂ + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hp_tail_lim.eventually
    (Metric.ball_mem_nhds 1 hη_pos))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (hq_tail_lim.eventually
    (Metric.ball_mem_nhds 1 hη_pos))
  let M : ℕ := max M₁ M₂ + 1
  have hM_ge1 : M₁ ≤ M := (le_max_left _ _).trans (Nat.le_succ _)
  have hM_ge2 : M₂ ≤ M := (le_max_right _ _).trans (Nat.le_succ _)
  have hp_tail_small : 1 - ∑ k ∈ Finset.range M, p k < η := by
    have h := hM₁ M hM_ge1
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hq_tail_small : 1 - ∑ k ∈ Finset.range M, q k < η := by
    have h := hM₂ M hM_ge2
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hmod_cancel : ∀ x y z : ℕ, (x % d + z % d) % d = (y % d + z % d) % d →
      x % d = y % d := by
    intro x y z h
    have hx : x % d < d := Nat.mod_lt _ hd
    have hy : y % d < d := Nat.mod_lt _ hd
    have hz : z % d < d := Nat.mod_lt _ hd
    have hq1 := Nat.div_add_mod (x % d + z % d) d
    have hq2 := Nat.div_add_mod (y % d + z % d) d
    have hd1 : (x % d + z % d) / d ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    have hd2 : (y % d + z % d) / d ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with h1 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2 with h2 | h2 <;>
      · rw [h1] at hq1; rw [h2] at hq2; omega
  have hleft_lim : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range M, p k * ((n : ℝ) ^ (3 / 2 : ℝ) * q (n - k)))
      (atTop ⊓ 𝓟 {n | n % d = (a + b) % d})
      (𝓝 ((∑ k ∈ Finset.range M, p k) * L₂)) := by
    rw [Finset.sum_mul]
    refine tendsto_sum_finset (Finset.range M) fun k _ ↦ ?_
    by_cases hpk : p k = 0
    · simp [hpk]
    · have hk_mod : k % d = a % d := by by_contra h; exact hpk (hp_mod k h)
      refine Tendsto.const_mul (p k) ?_
      have hshift : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ) * q (n - k))
          (atTop ⊓ 𝓟 {n | n % d = (a + b) % d}) (𝓝 L₂) := by
        refine hq_lim.comp (tendsto_inf.mpr ⟨?_, ?_⟩)
        · exact (tendsto_sub_atTop_nat k).mono_left inf_le_left
        · rw [tendsto_principal, Filter.eventually_inf_principal]
          filter_upwards [Filter.eventually_ge_atTop k] with n hnk hnmod
          have hadd : k + (n - k) = n := Nat.add_sub_cancel' hnk
          have h1 : (a + (n - k)) % d = (a + b) % d := by
            rw [Nat.add_mod, ← hk_mod, ← Nat.add_mod, hadd, hnmod]
          have h2 : ((n - k) % d + a % d) % d = (b % d + a % d) % d := by
            rw [← Nat.add_mod, add_comm, h1, Nat.add_mod, add_comm, ← Nat.add_mod]
          exact hmod_cancel (n - k) b a h2
      have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
          (atTop ⊓ 𝓟 {n | n % d = (a + b) % d}) (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - k : ℕ) : ℝ)) atTop (𝓝 1) := by
          have hsub : Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
            have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
            rw [sub_zero] at h0
            simpa using h0.inv₀ one_ne_zero
          refine hsub.congr' ?_
          filter_upwards [eventually_gt_atTop k] with n hnk
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hnk.le]
          field_simp [hn0]
        have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
            atTop (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) :=
          (continuousAt_id.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp h1
        rw [Real.one_rpow] at hpow
        exact hpow.mono_left inf_le_left
      have hmul := hrat.mul hshift
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      change ∀ᶠ n in atTop ⊓ 𝓟 {n | n % d = (a + b) % d}, _
      rw [Filter.eventually_inf_principal]
      filter_upwards [eventually_gt_atTop k] with n hnk _
      have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.div_rpow (Nat.cast_nonneg _) hpos.le]
      have hne : ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      field_simp [hne]
  have hright_lim : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range M, q j * ((n : ℝ) ^ (3 / 2 : ℝ) * p (n - j)))
      (atTop ⊓ 𝓟 {n | n % d = (a + b) % d})
      (𝓝 ((∑ j ∈ Finset.range M, q j) * L₁)) := by
    rw [Finset.sum_mul]
    refine tendsto_sum_finset (Finset.range M) fun j _ ↦ ?_
    by_cases hqj : q j = 0
    · simp [hqj]
    · have hj_mod : j % d = b % d := by by_contra h; exact hqj (hq_mod j h)
      refine Tendsto.const_mul (q j) ?_
      have hshift : Tendsto (fun n : ℕ ↦ ((n - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) * p (n - j))
          (atTop ⊓ 𝓟 {n | n % d = (a + b) % d}) (𝓝 L₁) := by
        refine hp_lim.comp (tendsto_inf.mpr ⟨?_, ?_⟩)
        · exact (tendsto_sub_atTop_nat j).mono_left inf_le_left
        · rw [tendsto_principal, Filter.eventually_inf_principal]
          filter_upwards [Filter.eventually_ge_atTop j] with n hnj hnmod
          have hadd : j + (n - j) = n := Nat.add_sub_cancel' hnj
          have h1 : (b + (n - j)) % d = (a + b) % d := by
            rw [Nat.add_mod, ← hj_mod, ← Nat.add_mod, hadd, hnmod]
          have h2 : ((n - j) % d + b % d) % d = (a % d + b % d) % d := by
            rw [← Nat.add_mod, add_comm, h1, Nat.add_mod, ← Nat.add_mod]
          exact hmod_cancel (n - j) a b h2
      have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - j : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
          (atTop ⊓ 𝓟 {n | n % d = (a + b) % d}) (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
          have hsub : Tendsto (fun n : ℕ ↦ (1 - (j : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
            have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
            rw [sub_zero] at h0
            simpa using h0.inv₀ one_ne_zero
          refine hsub.congr' ?_
          filter_upwards [eventually_gt_atTop j] with n hnj
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hnj.le]
          field_simp [hn0]
        have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - j : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
            atTop (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) :=
          (continuousAt_id.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp h1
        rw [Real.one_rpow] at hpow
        exact hpow.mono_left inf_le_left
      have hmul := hrat.mul hshift
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      change ∀ᶠ n in atTop ⊓ 𝓟 {n | n % d = (a + b) % d}, _
      rw [Filter.eventually_inf_principal]
      filter_upwards [eventually_gt_atTop j] with n hnj _
      have hpos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.div_rpow (Nat.cast_nonneg _) hpos.le]
      have hne : ((n - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      field_simp [hne]
  have hev_left := hleft_lim.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
  have hev_right := hright_lim.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
  have hev_big : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | n % d = (a + b) % d}, 2 * M + 2 ≤ n :=
    Filter.eventually_inf_principal.mpr
      ((Filter.eventually_ge_atTop (2 * M + 2)).mono fun _ h _ ↦ h)
  filter_upwards [hev_left, hev_right, hev_big] with n hL_close hR_close hn_big
  have hsplit : (n : ℝ) ^ (3 / 2 : ℝ) * natConv p q n =
      (∑ k ∈ Finset.range M, p k * ((n : ℝ) ^ (3 / 2 : ℝ) * q (n - k))) +
      (∑ j ∈ Finset.range M, q j * ((n : ℝ) ^ (3 / 2 : ℝ) * p (n - j))) +
      (∑ k ∈ Finset.Icc M (n - M), (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k))) := by
    unfold natConv
    rw [Finset.mul_sum]
    have hdisj1 : Disjoint (Finset.range M) (Finset.Icc M (n - M)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
    have hdisj2 : Disjoint (Finset.range M ∪ Finset.Icc M (n - M))
        ((Finset.range M).image (fun j ↦ n - j)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_image] at hk2; rcases hk2 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rcases Finset.mem_union.mp hk1 with h | h
      · rw [Finset.mem_range] at h; omega
      · rw [Finset.mem_Icc] at h; omega
    have hunion : Finset.range (n + 1) =
        (Finset.range M ∪ Finset.Icc M (n - M)) ∪ ((Finset.range M).image (fun j ↦ n - j)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hk
        by_cases h1 : k < M
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : k ≤ n - M
          · exact Or.inl (Or.inr ⟨by omega, h2⟩)
          · exact Or.inr ⟨n - k, by omega, by omega⟩
      · rintro ((h | h) | ⟨j, hj, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hinj : Set.InjOn (fun j ↦ n - j) (Finset.range M : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      omega
    rw [Finset.sum_image hinj]
    have hsum1 : (∑ k ∈ Finset.range M, (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k))) =
        ∑ k ∈ Finset.range M, p k * ((n : ℝ) ^ (3 / 2 : ℝ) * q (n - k)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum2 : (∑ j ∈ Finset.range M, (n : ℝ) ^ (3 / 2 : ℝ) * (p (n - j) * q (n - (n - j)))) =
        ∑ j ∈ Finset.range M, q j * ((n : ℝ) ^ (3 / 2 : ℝ) * p (n - j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [Nat.sub_sub_self (by omega : j ≤ n)]; ring
    rw [hsum1, hsum2]; ring
  have hmid_le : ∑ k ∈ Finset.Icc M (n - M), (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k)) ≤
      2 * (2 ^ (3 / 2 : ℝ) * K) * η := by
    let half : ℕ := n / 2
    have hIcc_eq : Finset.Icc M (n - M) =
        Finset.Icc M half ∪ Finset.Icc (half + 1) (n - M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_mid : Disjoint (Finset.Icc M half) (Finset.Icc (half + 1) (n - M)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc_eq, Finset.sum_union hdisj_mid]
    have hpart1 : ∑ k ∈ Finset.Icc M half, (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k)) ≤
        (2 ^ (3 / 2 : ℝ) * K) * η := by
      have hterm : ∀ k ∈ Finset.Icc M half,
          (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k)) ≤ (2 ^ (3 / 2 : ℝ) * K) * p k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - k) := by omega
          have hR : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith
        have hq_bd : q (n - k) ≤ K / ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hnk_pos _), mul_comm]
          exact (hK₂ (n - k)).trans (le_max_right _ _)
        have hratio_le : (n : ℝ) ^ (3 / 2 : ℝ) / ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
            (2 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.div_rpow (Nat.cast_nonneg _) hnk_pos.le]
          refine Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hnk_pos.le) ?_ (by norm_num)
          rw [div_le_iff₀ hnk_pos]; linarith
        calc (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k))
            ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (p k * (K / ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_bd (hp_nn k))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ((n : ℝ) ^ (3 / 2 : ℝ) / ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * K * p k := by ring
          _ ≤ (2 ^ (3 / 2 : ℝ) * K) * p k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio_le hK_pos.le) (hp_nn k)
      have hsum_tail : ∑ k ∈ Finset.Icc M half, p k ≤ 1 - ∑ k ∈ Finset.range M, p k := by
        have hdisj : Disjoint (Finset.range M) (Finset.Icc M half) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
        have hle1 : (∑ k ∈ Finset.range M ∪ Finset.Icc M half, p k) ≤ 1 := by
          rw [← hp_sum.tsum_eq]
          exact hp_sum.summable.sum_le_tsum _ fun _ _ ↦ hp_nn _
        rw [Finset.sum_union hdisj] at hle1; linarith
      calc ∑ k ∈ Finset.Icc M half, (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k))
          ≤ ∑ k ∈ Finset.Icc M half, (2 ^ (3 / 2 : ℝ) * K) * p k := Finset.sum_le_sum hterm
        _ = (2 ^ (3 / 2 : ℝ) * K) * ∑ k ∈ Finset.Icc M half, p k := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 ^ (3 / 2 : ℝ) * K) * η :=
            mul_le_mul_of_nonneg_left (hsum_tail.trans hp_tail_small.le) (by positivity)
    have hpart2 : ∑ k ∈ Finset.Icc (half + 1) (n - M), (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k)) ≤
        (2 ^ (3 / 2 : ℝ) * K) * η := by
      have hterm : ∀ k ∈ Finset.Icc (half + 1) (n - M),
          (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k)) ≤ (2 ^ (3 / 2 : ℝ) * K) * q (n - k) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_ge : (n : ℝ) / 2 ≤ (k : ℝ) := by
          have : n ≤ 2 * k := by omega
          have hR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast this
          linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith
        have hp_bd : p k ≤ K / (k : ℝ) ^ (3 / 2 : ℝ) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _), mul_comm]
          exact (hK₁ k).trans (le_max_left _ _)
        have hratio_le : (n : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) ≤
            (2 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.div_rpow (Nat.cast_nonneg _) hk_pos.le]
          refine Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hk_pos.le) ?_ (by norm_num)
          rw [div_le_iff₀ hk_pos]; linarith
        calc (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k))
            ≤ (n : ℝ) ^ (3 / 2 : ℝ) * ((K / (k : ℝ) ^ (3 / 2 : ℝ)) * q (n - k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_bd (hq_nn _))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ((n : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * K * q (n - k) := by ring
          _ ≤ (2 ^ (3 / 2 : ℝ) * K) * q (n - k) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio_le hK_pos.le) (hq_nn _)
      have hsum_tail : ∑ k ∈ Finset.Icc (half + 1) (n - M), q (n - k) ≤
          1 - ∑ j ∈ Finset.range M, q j := by
        let S := (Finset.Icc (half + 1) (n - M)).image (fun k ↦ n - k)
        have hinj : Set.InjOn (fun k ↦ n - k) (Finset.Icc (half + 1) (n - M) : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
        have heq_sum : ∑ k ∈ Finset.Icc (half + 1) (n - M), q (n - k) = ∑ j ∈ S, q j :=
          (Finset.sum_image hinj).symm
        rw [heq_sum]
        have hdisj : Disjoint (Finset.range M) S := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          rw [Finset.mem_range] at hj1
          rcases Finset.mem_image.mp hj2 with ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk; omega
        have hle1 : (∑ j ∈ Finset.range M ∪ S, q j) ≤ 1 := by
          rw [← hq_sum.tsum_eq]
          exact hq_sum.summable.sum_le_tsum _ fun _ _ ↦ hq_nn _
        rw [Finset.sum_union hdisj] at hle1; linarith
      calc ∑ k ∈ Finset.Icc (half + 1) (n - M), (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k))
          ≤ ∑ k ∈ Finset.Icc (half + 1) (n - M), (2 ^ (3 / 2 : ℝ) * K) * q (n - k) :=
            Finset.sum_le_sum hterm
        _ = (2 ^ (3 / 2 : ℝ) * K) * ∑ k ∈ Finset.Icc (half + 1) (n - M), q (n - k) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 ^ (3 / 2 : ℝ) * K) * η :=
            mul_le_mul_of_nonneg_left (hsum_tail.trans hq_tail_small.le) (by positivity)
    linarith
  have hmid_nn : 0 ≤ ∑ k ∈ Finset.Icc M (n - M), (n : ℝ) ^ (3 / 2 : ℝ) * (p k * q (n - k)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (hp_nn k) (hq_nn _))
  have hp_le1 : ∑ k ∈ Finset.range M, p k ≤ 1 := by
    rw [← hp_sum.tsum_eq]; exact hp_sum.summable.sum_le_tsum _ fun _ _ ↦ hp_nn _
  have hq_le1 : ∑ j ∈ Finset.range M, q j ≤ 1 := by
    rw [← hq_sum.tsum_eq]; exact hq_sum.summable.sum_le_tsum _ fun _ _ ↦ hq_nn _
  rw [Real.dist_eq, hsplit]
  rw [Real.dist_eq] at hL_close hR_close
  have hη_bd : (2 * (2 ^ (3 / 2 : ℝ) * K) + L₁ + L₂) * η < ε / 2 := by
    dsimp only [η]
    have hden : 0 < 8 * (2 ^ (3 / 2 : ℝ) * K + L₁ + L₂ + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [show (0 : ℝ) < 2 ^ (3 / 2 : ℝ) * K by positivity]
  have h1 : |((∑ k ∈ Finset.range M, p k) * L₂ - L₂)| ≤ L₂ * η := by
    rw [show (∑ k ∈ Finset.range M, p k) * L₂ - L₂ = -(L₂ * (1 - ∑ k ∈ Finset.range M, p k)) by
      ring, abs_neg, abs_of_nonneg (mul_nonneg hL₂_nn (by linarith))]
    exact mul_le_mul_of_nonneg_left hp_tail_small.le hL₂_nn
  have h2 : |((∑ j ∈ Finset.range M, q j) * L₁ - L₁)| ≤ L₁ * η := by
    rw [show (∑ j ∈ Finset.range M, q j) * L₁ - L₁ = -(L₁ * (1 - ∑ j ∈ Finset.range M, q j)) by
      ring, abs_neg, abs_of_nonneg (mul_nonneg hL₁_nn (by linarith))]
    exact mul_le_mul_of_nonneg_left hq_tail_small.le hL₁_nn
  rw [abs_lt] at hL_close hR_close ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith

/-- Iterated subexponential convolution asymptotic for any nonempty finite list of types `L`. -/
theorem tendsto_rpow_mul_listNatConv {ι : Type*} {p : ι → ℕ → ℝ} {d : ℕ} {a : ι → ℕ}
    {L_val : ι → ℝ} (hd : 0 < d)
    (hp_nn : ∀ i n, 0 ≤ p i n) (hp_sum : ∀ i, HasSum (p i) 1)
    (hp_mod : ∀ i n, n % d ≠ a i % d → p i n = 0)
    (hp_lim : ∀ i, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * p i n)
      (atTop ⊓ 𝓟 {n | n % d = a i % d}) (𝓝 (L_val i)))
    (L : List ι) (hL : L ≠ []) :
    (∀ n, 0 ≤ listNatConv p L n) ∧
    HasSum (listNatConv p L) 1 ∧
    (∀ n, n % d ≠ (L.map a).sum % d → listNatConv p L n = 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) * listNatConv p L n)
      (atTop ⊓ 𝓟 {n | n % d = (L.map a).sum % d}) (𝓝 (L.map L_val).sum) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons i rest ih =>
    cases rest with
    | nil =>
      have hconv_eq : listNatConv p [i] = p i := by
        ext n
        simp only [listNatConv, natConv, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single n (fun k hk hne ↦ by
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have : n - k ≠ 0 := by omega
            simp [this])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h)]
        simp
      rw [hconv_eq]
      simpa using ⟨hp_nn i, hp_sum i, hp_mod i, hp_lim i⟩
    | cons j tl =>
      obtain ⟨hnn, hsum, hmod, hlim⟩ := ih (List.cons_ne_nil j tl)
      have hcons : listNatConv p (i :: j :: tl) = natConv (p i) (listNatConv p (j :: tl)) := rfl
      rw [hcons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      refine ⟨natConv_nonneg (hp_nn i) hnn,
        by simpa using hasSum_natConv (hp_nn i) hnn (hp_sum i) hsum,
        fun n hn ↦ natConv_eq_zero_of_mod_ne (hp_mod i) hmod hn,
        tendsto_rpow_mul_natConv hd (hp_nn i) hnn (hp_sum i) hsum (hp_mod i) hmod (hp_lim i) hlim⟩

end PaperLib
