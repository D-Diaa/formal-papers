module

public import PaperLib.Analysis.ValleePoussin.Mean

import Mathlib.Tactic.Positivity

/-!
# 1-Based Vallée-Poussin Blocks, $\lambda$-Statistical Convergence, and the Et–Bektaş Theorem

This module develops 1-based generalized de la Vallée-Poussin index blocks
`ValleePoussin.vpBlockPos`, proves asymptotic block density `tendsto_inv_mul_card_vpBlock` and
`tendsto_inv_mul_card_vpBlockPos`, defines $\lambda$-statistical convergence
`ValleePoussin.MemLambdaStatConv`, establishes limit uniqueness under unit asymptotic block
density, and proves the Et–Bektaş theorem characterizing $S \subseteq S_\lambda$ via
`0 < Filter.liminf (fun n ↦ lam n / (n + 1)) atTop`.

## Main declarations

* `ValleePoussin.vpBlockPos`, `ValleePoussin.mem_vpBlockPos_iff`, `ValleePoussin.vpBlockPos_zero`,
  `ValleePoussin.vpBlockPos_cesaroWeight`, `ValleePoussin.vpBlockPos_subset_vpBlock`,
  `ValleePoussin.card_vpBlockPos_le_of_nonneg`, `ValleePoussin.tendsto_inv_mul_card_vpBlock`,
  `ValleePoussin.tendsto_inv_mul_card_vpBlockPos`.
* `ValleePoussin.IsLambdaStatConvergent`, `ValleePoussin.MemLambdaStatConv`,
  `ValleePoussin.IsLambdaStatConvergent.unique`,
  `ValleePoussin.IsLambdaStatConvergent.unique_vpBlock`,
  `ValleePoussin.IsLambdaStatConvergent.unique_vpBlockPos`.
* `ValleePoussin.memLambdaStatConv_cesaro_imp_vp_iff_liminf_pos`: the Et–Bektaş characterization.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace ValleePoussin

/-! ### 1-based de la Vallée-Poussin index blocks -/

section VpBlockPos

variable {lam : ℕ → ℝ} {n k : ℕ}

/-- The 1-based de la Vallée-Poussin index block `{k ∈ vpBlock lam n | 1 ≤ k}`. -/
noncomputable def vpBlockPos (lam : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (vpBlock lam n).filter fun k ↦ 1 ≤ k

/-- Definitional unfolding of `ValleePoussin.vpBlockPos`. -/
theorem vpBlockPos_def (lam : ℕ → ℝ) (n : ℕ) :
    vpBlockPos lam n = (vpBlock lam n).filter fun k ↦ 1 ≤ k := rfl

/-- Membership characterization for `ValleePoussin.vpBlockPos`. -/
@[simp, grind =] theorem mem_vpBlockPos_iff :
    k ∈ vpBlockPos lam n ↔ 1 ≤ k ∧ k ≤ n ∧ (n : ℝ) - lam n + 1 ≤ (k : ℝ) := by
  rw [vpBlockPos_def, Finset.mem_filter, mem_vpBlock_iff]; tauto

/-- At index `0`, `vpBlockPos lam 0` is empty. -/
@[simp, grind =] theorem vpBlockPos_zero (lam : ℕ → ℝ) : vpBlockPos lam 0 = ∅ := by
  ext k; simp only [mem_vpBlockPos_iff, Finset.notMem_empty, iff_false, not_and]; omega

/-- For `cesaroWeight`, `vpBlockPos cesaroWeight n` equals `Finset.Icc 1 n`. -/
@[simp, grind =] theorem vpBlockPos_cesaroWeight (n : ℕ) :
    vpBlockPos cesaroWeight n = Finset.Icc 1 n := by
  ext k; rw [mem_vpBlockPos_iff, Finset.mem_Icc, cesaroWeight_apply]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2, by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]⟩⟩

/-- `vpBlockPos lam n` is a subset of `vpBlock lam n`. -/
theorem vpBlockPos_subset_vpBlock (lam : ℕ → ℝ) (n : ℕ) : vpBlockPos lam n ⊆ vpBlock lam n :=
  Finset.filter_subset _ _

/-- Cardinality of `vpBlockPos lam n` is at most `lam n` when `0 ≤ lam n`. -/
theorem card_vpBlockPos_le_of_nonneg (h : 0 ≤ lam n) : ((vpBlockPos lam n).card : ℝ) ≤ lam n :=
  (Nat.cast_le.2 (Finset.card_le_card (vpBlockPos_subset_vpBlock lam n))).trans
    (card_vpBlock_le_of_nonneg h)

/-- When `1 ≤ n` and `1 ≤ lam n`, the upper endpoint `n` lies in `vpBlockPos lam n`. -/
theorem self_mem_vpBlockPos (hn : 1 ≤ n) (h : 1 ≤ lam n) : n ∈ vpBlockPos lam n :=
  mem_vpBlockPos_iff.2 ⟨hn, le_rfl, by linarith⟩

/-- When `1 ≤ n` and `1 ≤ lam n`, `vpBlockPos lam n` is nonempty. -/
theorem vpBlockPos_nonempty (hn : 1 ≤ n) (h : 1 ≤ lam n) : (vpBlockPos lam n).Nonempty :=
  ⟨n, self_mem_vpBlockPos hn h⟩

/-- The zero-based and one-based blocks differ by at most the single index `0`. -/
theorem card_vpBlock_sub_card_vpBlockPos_le_one (lam : ℕ → ℝ) (n : ℕ) :
    (vpBlock lam n).card ≤ (vpBlockPos lam n).card + 1 := by
  have hsub : vpBlock lam n ⊆ insert 0 (vpBlockPos lam n) := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · exact Finset.mem_insert_of_mem (mem_vpBlockPos_iff.2
        ⟨Nat.one_le_iff_ne_zero.2 hk0, (mem_vpBlock_iff.1 hk).1, (mem_vpBlock_iff.1 hk).2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 (vpBlockPos lam n))

/-- For a generalized de la Vallée-Poussin weight, `(lam n)⁻¹ * (vpBlock lam n).card → 1`. -/
theorem tendsto_inv_mul_card_vpBlock (hlam : IsValleePoussinWeight lam) :
    Tendsto (fun n ↦ (lam n)⁻¹ * ((vpBlock lam n).card : ℝ)) atTop (𝓝 1) := by
  have hlow (n : ℕ) : 1 - (lam n)⁻¹ ≤ (lam n)⁻¹ * ((vpBlock lam n).card : ℝ) := by
    have hge : (Nat.floor (lam n) : ℝ) ≤ ((vpBlock lam n).card : ℝ) := by
      exact_mod_cast hlam.card_vpBlock_ge_floor n
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Nat.lt_floor_add_one (lam n)] : lam n - 1 ≤ ((vpBlock lam n).card : ℝ))
      (inv_nonneg.2 (hlam.nonneg n))
    have hfrac : (lam n)⁻¹ * (lam n - 1) = 1 - (lam n)⁻¹ := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ (hlam.ne_zero n)]
    linarith
  have hup (n : ℕ) : (lam n)⁻¹ * ((vpBlock lam n).card : ℝ) ≤ 1 :=
    inv_mul_le_one_of_le₀ (hlam.card_vpBlock_le n) (hlam.nonneg n)
  have hsub_lim : Tendsto (fun n ↦ 1 - (lam n)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlam.tendsto_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_lim tendsto_const_nhds hlow hup

/-- For a generalized de la Vallée-Poussin weight, `(lam n)⁻¹ * (vpBlockPos lam n).card → 1`. -/
theorem tendsto_inv_mul_card_vpBlockPos (hlam : IsValleePoussinWeight lam) :
    Tendsto (fun n ↦ (lam n)⁻¹ * ((vpBlockPos lam n).card : ℝ)) atTop (𝓝 1) := by
  have hlow (n : ℕ) :
      (lam n)⁻¹ * ((vpBlock lam n).card : ℝ) - (lam n)⁻¹ ≤
        (lam n)⁻¹ * ((vpBlockPos lam n).card : ℝ) := by
    have hcard : ((vpBlock lam n).card : ℝ) - 1 ≤ ((vpBlockPos lam n).card : ℝ) := by
      have hcast : ((vpBlock lam n).card : ℝ) ≤ ((vpBlockPos lam n).card : ℝ) + 1 := by
        exact_mod_cast card_vpBlock_sub_card_vpBlockPos_le_one lam n
      linarith
    linarith [mul_le_mul_of_nonneg_left hcard (inv_nonneg.2 (hlam.nonneg n))]
  have hup (n : ℕ) : (lam n)⁻¹ * ((vpBlockPos lam n).card : ℝ) ≤ 1 :=
    inv_mul_le_one_of_le₀ (card_vpBlockPos_le_of_nonneg (hlam.nonneg n)) (hlam.nonneg n)
  have hlt := (tendsto_inv_mul_card_vpBlock hlam).sub
    (tendsto_inv_atTop_zero.comp hlam.tendsto_atTop)
  rw [sub_zero] at hlt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlt tendsto_const_nhds hlow hup

end VpBlockPos

/-! ### $\lambda$-Statistical Convergence and the Et–Bektaş Theorem -/

section LambdaStatConv

variable {E : Type*}

/-- A sequence `x : ℕ → E` is `λ`-statistically convergent to `l : E` with respect to index
blocks `block : ℕ → Finset ℕ` if for every `ε > 0`,
`(lam n)⁻¹ * #{k ∈ block n | ε ≤ ‖x k - l‖} → 0` as `n → ∞`. -/
def IsLambdaStatConvergent [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (x : ℕ → E) (l : E) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n ↦ (lam n)⁻¹ *
    (by classical exact (((block n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ))) atTop (𝓝 0)

theorem isLambdaStatConvergent_def [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ)
    (lam : ℕ → ℝ) (x : ℕ → E) (l : E) : IsLambdaStatConvergent block lam x l ↔
    ∀ ε > (0 : ℝ), Tendsto (fun n ↦ (lam n)⁻¹ *
      (by classical exact (((block n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ)))
      atTop (𝓝 0) := Iff.rfl

@[simp, grind =] theorem isLambdaStatConvergent_iff [SeminormedAddCommGroup E]
    (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (x : ℕ → E) (l : E) :
    IsLambdaStatConvergent block lam x l ↔ ∀ ε > (0 : ℝ), Tendsto (fun n ↦ (lam n)⁻¹ *
      (by classical exact (((block n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ)))
      atTop (𝓝 0) := Iff.rfl

/-- Membership in `S_λ`: existence of a `λ`-statistical limit `l : E`. -/
def MemLambdaStatConv [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (x : ℕ → E) : Prop := ∃ l : E, IsLambdaStatConvergent block lam x l

theorem memLambdaStatConv_def [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (x : ℕ → E) : MemLambdaStatConv block lam x ↔
    ∃ l : E, IsLambdaStatConvergent block lam x l := Iff.rfl

@[simp, grind =] theorem memLambdaStatConv_iff [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ)
    (lam : ℕ → ℝ) (x : ℕ → E) : MemLambdaStatConv block lam x ↔
    ∃ l : E, IsLambdaStatConvergent block lam x l := Iff.rfl

/-- Uniqueness of the `λ`-statistical limit in a normed abelian group whenever the asymptotic
block density `(lam n)⁻¹ * (block n).card` converges to `1`. -/
theorem IsLambdaStatConvergent.unique [NormedAddCommGroup E] {block : ℕ → Finset ℕ}
    {lam : ℕ → ℝ} (hcard : Tendsto (fun n ↦ (lam n)⁻¹ * ((block n).card : ℝ)) atTop (𝓝 1))
    {x : ℕ → E} {l₁ l₂ : E} (h1 : IsLambdaStatConvergent block lam x l₁)
    (h2 : IsLambdaStatConvergent block lam x l₂) : l₁ = l₂ := by
  classical
  by_contra hne
  have hnorm_pos : 0 < ‖l₁ - l₂‖ := norm_sub_pos_iff.2 hne
  set ε : ℝ := ‖l₁ - l₂‖ / 2
  have hε : 0 < ε := half_pos hnorm_pos
  have hev_pos : ∀ᶠ n in atTop, (0 : ℝ) < (lam n)⁻¹ := by
    filter_upwards [hcard (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    simp only [Set.mem_preimage, Set.mem_Ioi] at hn
    by_contra hle
    push Not at hle
    have hnonpos : (lam n)⁻¹ * ((block n).card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
    linarith
  have hsum_le : ∀ᶠ n in atTop,
      (lam n)⁻¹ * ((block n).card : ℝ) ≤
        (lam n)⁻¹ * (((block n).filter fun k ↦ ε ≤ ‖x k - l₁‖).card : ℝ) +
        (lam n)⁻¹ * (((block n).filter fun k ↦ ε ≤ ‖x k - l₂‖).card : ℝ) := by
    filter_upwards [hev_pos] with n hn
    have hsub : block n ⊆
        (block n).filter (fun k ↦ ε ≤ ‖x k - l₁‖) ∪
          (block n).filter (fun k ↦ ε ≤ ‖x k - l₂‖) := by
      intro k hk
      by_cases h1k : ε ≤ ‖x k - l₁‖
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h1k⟩)
      · push Not at h1k
        have htri : ‖l₁ - l₂‖ ≤ ‖x k - l₁‖ + ‖x k - l₂‖ := by
          calc ‖l₁ - l₂‖ = ‖(x k - l₂) - (x k - l₁)‖ := by congr 1; abel
            _ ≤ ‖x k - l₂‖ + ‖x k - l₁‖ := norm_sub_le _ _
            _ = ‖x k - l₁‖ + ‖x k - l₂‖ := add_comm _ _
        have h2k : ε ≤ ‖x k - l₂‖ := by linarith [show 2 * ε = ‖l₁ - l₂‖ by dsimp [ε]; ring]
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, h2k⟩)
    have hcard_le : ((block n).card : ℝ) ≤
        (((block n).filter fun k ↦ ε ≤ ‖x k - l₁‖).card : ℝ) +
        (((block n).filter fun k ↦ ε ≤ ‖x k - l₂‖).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmul := mul_le_mul_of_nonneg_left hcard_le hn.le
    simpa only [mul_add] using hmul
  have hlim_zero :
      Tendsto (fun n ↦
        (lam n)⁻¹ * (((block n).filter fun k ↦ ε ≤ ‖x k - l₁‖).card : ℝ) +
        (lam n)⁻¹ * (((block n).filter fun k ↦ ε ≤ ‖x k - l₂‖).card : ℝ)) atTop (𝓝 0) := by
    simpa using (h1 ε hε).add (h2 ε hε)
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hcard hlim_zero hsum_le
  linarith

/-- Uniqueness of the `λ`-statistical limit for `vpBlock lam` when `IsValleePoussinWeight lam`. -/
theorem IsLambdaStatConvergent.unique_vpBlock [NormedAddCommGroup E] {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {x : ℕ → E} {l₁ l₂ : E}
    (h1 : IsLambdaStatConvergent (vpBlock lam) lam x l₁)
    (h2 : IsLambdaStatConvergent (vpBlock lam) lam x l₂) : l₁ = l₂ :=
  h1.unique (tendsto_inv_mul_card_vpBlock hlam) h2

/-- Uniqueness of the `λ`-statistical limit for `vpBlockPos lam` when
`IsValleePoussinWeight lam`. -/
theorem IsLambdaStatConvergent.unique_vpBlockPos [NormedAddCommGroup E] {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {x : ℕ → E} {l₁ l₂ : E}
    (h1 : IsLambdaStatConvergent (vpBlockPos lam) lam x l₁)
    (h2 : IsLambdaStatConvergent (vpBlockPos lam) lam x l₂) : l₁ = l₂ :=
  h1.unique (tendsto_inv_mul_card_vpBlockPos hlam) h2

private lemma exists_et_bektas_seq {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (hlim : Filter.liminf (fun n ↦ lam n / ((n : ℝ) + 1)) atTop ≤ 0) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ j, lam (ns j) / ((ns j : ℝ) + 1) < (2 : ℝ)⁻¹ ^ (j + 2)) ∧
      (∀ j, (∑ i ∈ Finset.range j, ((vpBlock lam (ns i)).card : ℝ)) ≤
        (2 : ℝ)⁻¹ ^ j * ((ns j : ℝ) + 1)) ∧
      (∀ j, ∀ i < j, 2 * ((ns i : ℝ) + 1) < (ns j : ℝ) + 1) := by
  let u : ℕ → ℝ := fun n ↦ lam n / ((n : ℝ) + 1)
  have hu_cobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop u :=
    (Filter.isBoundedUnder_of ⟨1, fun n ↦ div_le_one_of_le₀ (hlam.le_add_one n)
      (by positivity)⟩).isCoboundedUnder_ge
  have hu_freq : ∀ δ > (0 : ℝ), ∃ᶠ n in atTop, u n < δ := fun δ hδ ↦
    frequently_lt_of_liminf_lt hu_cobdd (lt_of_le_of_lt hlim hδ)
  have hstep : ∀ (j prevN : ℕ) (prevSum : ℝ), ∃ n : ℕ, prevN < n ∧
      u n < (2 : ℝ)⁻¹ ^ (j + 2) ∧ prevSum ≤ (2 : ℝ)⁻¹ ^ j * ((n : ℝ) + 1) ∧
      2 * ((prevN : ℝ) + 1) < (n : ℝ) + 1 := by
    intro j prevN prevSum
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * ((prevN : ℝ) + 1)) (prevSum / ((2 : ℝ)⁻¹ ^ j)))
    let K : ℕ := max (prevN + 1) (max (2 * (prevN + 1)) M)
    obtain ⟨n, hnu, hnK⟩ := ((hu_freq ((2 : ℝ)⁻¹ ^ (j + 2)) (by positivity)).and_eventually
      (eventually_ge_atTop K)).exists
    refine ⟨n, ?_, hnu, ?_, ?_⟩
    · have h1 : prevN + 1 ≤ K := le_max_left _ _; omega
    · have hMK : (M : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hnK)
      have hdiv : prevSum / ((2 : ℝ)⁻¹ ^ j) ≤ (n : ℝ) + 1 :=
        ((le_max_right _ _).trans hM.le).trans (by linarith)
      rw [div_le_iff₀ hpow_pos] at hdiv; linarith
    · have h2 : 2 * (prevN + 1) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hnK)
      have h2R : 2 * ((prevN : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
  classical
  let stepFn : ℕ → ℕ × ℝ → ℕ × ℝ := fun j st ↦
    let n := (hstep j st.1 st.2).choose
    (n, st.2 + ((vpBlock lam n).card : ℝ))
  let seq : ℕ → ℕ × ℝ := Nat.rec
    (let h := hstep 0 0 0; (h.choose, ((vpBlock lam h.choose).card : ℝ)))
    fun j st ↦ stepFn (j + 1) st
  let ns : ℕ → ℕ := fun j ↦ (seq j).1
  have hspec0 : u (ns 0) < (2 : ℝ)⁻¹ ^ (0 + 2) := (hstep 0 0 0).choose_spec.2.1
  have hseq_snd : ∀ j,
      (seq j).2 = ∑ i ∈ Finset.range (j + 1), ((vpBlock lam (ns i)).card : ℝ) := by
    intro j; induction j with
    | zero => simp [seq, ns]
    | succ j ih => simp only [seq, stepFn, Finset.sum_range_succ, ih, ns]
  have hspec_succ : ∀ j, ns j < ns (j + 1) ∧ u (ns (j + 1)) < (2 : ℝ)⁻¹ ^ (j + 1 + 2) ∧
      (∑ i ∈ Finset.range (j + 1), ((vpBlock lam (ns i)).card : ℝ)) ≤
        (2 : ℝ)⁻¹ ^ (j + 1) * ((ns (j + 1) : ℝ) + 1) ∧
      2 * ((ns j : ℝ) + 1) < (ns (j + 1) : ℝ) + 1 := by
    intro j
    have hs := (hstep (j + 1) (seq j).1 (seq j).2).choose_spec
    change (seq j).1 < ns (j + 1) ∧ u (ns (j + 1)) < (2 : ℝ)⁻¹ ^ (j + 1 + 2) ∧
      (seq j).2 ≤ (2 : ℝ)⁻¹ ^ (j + 1) * ((ns (j + 1) : ℝ) + 1) ∧
      2 * (((seq j).1 : ℝ) + 1) < (ns (j + 1) : ℝ) + 1 at hs
    rwa [hseq_snd j] at hs
  have hmono : StrictMono ns := strictMono_nat_of_lt_succ fun j ↦ (hspec_succ j).1
  refine ⟨ns, hmono, ?_, ?_, ?_⟩
  · intro j; cases j with | zero => exact hspec0 | succ j => exact (hspec_succ j).2.1
  · intro j; cases j with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]; positivity
    | succ j => exact (hspec_succ j).2.2.1
  · intro j i hij
    have hle : ns i ≤ ns (j - 1) := hmono.monotone (Nat.le_pred_of_lt hij)
    have hlt_succ : 2 * ((ns (j - 1) : ℝ) + 1) < (ns ((j - 1) + 1) : ℝ) + 1 :=
      (hspec_succ (j - 1)).2.2.2
    have hj_eq : (j - 1) + 1 = j := Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt hij)
    rw [hj_eq] at hlt_succ
    have hleR : (ns i : ℝ) ≤ (ns (j - 1) : ℝ) := by exact_mod_cast hle
    linarith

private lemma half_succ_lt_mem_vpBlock {lam : ℕ → ℝ} {ns : ℕ → ℕ}
    (hu : ∀ j, lam (ns j) / ((ns j : ℝ) + 1) < (2 : ℝ)⁻¹ ^ (j + 2))
    {j k : ℕ} (hk : k ∈ vpBlock lam (ns j)) : ((ns j : ℝ) + 1) / 2 < (k : ℝ) := by
  have hlow : (ns j : ℝ) - lam (ns j) + 1 ≤ (k : ℝ) := sub_add_one_le_of_mem_vpBlock hk
  have hu_j : lam (ns j) / ((ns j : ℝ) + 1) < 1 / 2 :=
    (hu j).trans_le ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 2 ≤ j + 2 by omega)).trans (by norm_num))
  have hden : (0 : ℝ) < (ns j : ℝ) + 1 := by positivity
  have hlam_lt : lam (ns j) < ((ns j : ℝ) + 1) / 2 := by
    have hdiv := (div_lt_iff₀ hden).1 hu_j; linarith
  linarith

/-- **Et–Bektaş theorem**: for any generalized de la Vallée-Poussin weight `lam` and any nontrivial
normed abelian group `E`, every statistically convergent sequence is `λ`-statistically convergent
if and only if `0 < liminf_{n → ∞} lam n / (n + 1)`. -/
theorem memLambdaStatConv_cesaro_imp_vp_iff_liminf_pos [NormedAddCommGroup E] [Nontrivial E]
    {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) :
    (∀ x : ℕ → E, MemLambdaStatConv (fun n ↦ Finset.range (n + 1)) cesaroWeight x →
      MemLambdaStatConv (vpBlock lam) lam x) ↔
      0 < Filter.liminf (fun n ↦ lam n / ((n : ℝ) + 1)) atTop := by
  classical
  constructor
  · intro himp
    by_contra hlim
    push Not at hlim
    obtain ⟨ns, hns_mono, hns_u, hns_sum, hns_gap⟩ := exists_et_bektas_seq hlam hlim
    have hdisj : ∀ j k, j < k → ∀ m ∈ vpBlock lam (ns k), ns j < m := by
      intro j k hjk m hm
      have hk_gt : ((ns k : ℝ) + 1) / 2 < (m : ℝ) := half_succ_lt_mem_vpBlock hns_u hm
      have hgap := hns_gap k j hjk
      exact_mod_cast (by linarith : (ns j : ℝ) < (m : ℝ))
    obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    let x : ℕ → E := fun k ↦ if ∃ m : ℕ, k ∈ vpBlock lam (ns (2 * m)) then v else 0
    have hx_cesaro : MemLambdaStatConv (fun n ↦ Finset.range (n + 1)) cesaroWeight x := by
      refine ⟨0, fun ε hε ↦ ?_⟩
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨ns J, fun n hn ↦ ?_⟩
      have hratio_nonneg : 0 ≤ (cesaroWeight n)⁻¹ *
          (((Finset.range (n + 1)).filter fun k ↦ ε ≤ ‖x k - 0‖).card : ℝ) :=
        mul_nonneg (inv_nonneg.2 (isValleePoussinWeight_cesaroWeight.nonneg n)) (Nat.cast_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
      let Sidx : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ ns i ≤ n
      have hJ_mem : J ∈ Sidx := Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((hns_mono.id_le J).trans hn)), hn⟩
      let j : ℕ := Sidx.sup id
      have hj_mem : j ∈ Sidx := by
        obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup Sidx ⟨J, hJ_mem⟩ id
        change Sidx.sup id ∈ Sidx
        rw [hj₀_eq]; exact hj₀
      have hJj : J ≤ j := Finset.le_sup (f := id) hJ_mem
      have hnj : ns j ≤ n := (Finset.mem_filter.1 hj_mem).2
      have hnj1 : n < ns (j + 1) := by
        by_contra hle; push Not at hle
        have hj1_mem : j + 1 ∈ Sidx := Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((hns_mono.id_le (j + 1)).trans hle)), hle⟩
        have hle_j : j + 1 ≤ j := Finset.le_sup (f := id) hj1_mem
        omega
      let F : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ ε ≤ ‖x k - 0‖
      let A1 : Finset ℕ := (Finset.range j).biUnion fun i ↦ vpBlock lam (ns i)
      let A2 : Finset ℕ := vpBlock lam (ns j)
      let A3 : Finset ℕ := (vpBlock lam (ns (j + 1))).filter fun k ↦ k ≤ n
      have hF_sub : F ⊆ A1 ∪ A2 ∪ A3 := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
        have hxk_ne : x k ≠ 0 := fun hx0 ↦ by rw [hx0, sub_zero, norm_zero] at hk; linarith
        have hex : ∃ m : ℕ, k ∈ vpBlock lam (ns (2 * m)) :=
          by_contra fun hnone ↦ hxk_ne (ite_eq_right hnone)
        obtain ⟨m, hm⟩ := hex
        have hr_le : 2 * m ≤ j + 1 := by
          by_contra hgt; push Not at hgt
          have hlt_k : ns (j + 1) < k := hdisj (j + 1) (2 * m) (by omega) k hm
          omega
        rcases lt_trichotomy (2 * m) j with hlt | heq | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.2 ⟨2 * m, Finset.mem_range.2 hlt, hm⟩))
        · rw [heq] at hm; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
        · rw [show 2 * m = j + 1 by omega] at hm
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, hk.1⟩)
      have hcard_F : (F.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) := by
        have h1 : F.card ≤ A1.card + A2.card + A3.card := calc
          F.card ≤ (A1 ∪ A2 ∪ A3).card := Finset.card_le_card hF_sub
          _ ≤ (A1 ∪ A2).card + A3.card := Finset.card_union_le _ _
          _ ≤ A1.card + A2.card + A3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        exact_mod_cast h1
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnj_leR : (ns j : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (ns j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnj
        linarith
      have hA1 : (A1.card : ℝ) ≤ (2 : ℝ)⁻¹ ^ j * ((n : ℝ) + 1) := by
        have hbi : (A1.card : ℝ) ≤ ∑ i ∈ Finset.range j, ((vpBlock lam (ns i)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        exact hbi.trans ((hns_sum j).trans (mul_le_mul_of_nonneg_left hnj_leR (by positivity)))
      have hA2 : (A2.card : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 2) * ((n : ℝ) + 1) := by
        have hlam_lt : lam (ns j) < (2 : ℝ)⁻¹ ^ (j + 2) * ((ns j : ℝ) + 1) :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < (ns j : ℝ) + 1)).1 (hns_u j)
        exact (hlam.card_vpBlock_le (ns j)).trans
          (hlam_lt.le.trans (mul_le_mul_of_nonneg_left hnj_leR (by positivity)))
      have hA3 : (A3.card : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 2) * ((n : ℝ) + 1) := by
        by_cases hne : A3.Nonempty
        · obtain ⟨k₀, hk₀⟩ := hne
          rw [Finset.mem_filter] at hk₀
          have hk₀_gt : ((ns (j + 1) : ℝ) + 1) / 2 < (k₀ : ℝ) :=
            half_succ_lt_mem_vpBlock hns_u hk₀.1
          have hk₀_le : (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk₀.2
          have hns_bound : (ns (j + 1) : ℝ) + 1 < 2 * ((n : ℝ) + 1) := by linarith
          have hcard_le : (A3.card : ℝ) ≤ ((vpBlock lam (ns (j + 1))).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
          have hlam_lt : lam (ns (j + 1)) < (2 : ℝ)⁻¹ ^ (j + 3) * ((ns (j + 1) : ℝ) + 1) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < (ns (j + 1) : ℝ) + 1)).1 (hns_u (j + 1))
          calc (A3.card : ℝ)
              ≤ ((vpBlock lam (ns (j + 1))).card : ℝ) := hcard_le
            _ ≤ lam (ns (j + 1)) := hlam.card_vpBlock_le (ns (j + 1))
            _ ≤ (2 : ℝ)⁻¹ ^ (j + 3) * ((ns (j + 1) : ℝ) + 1) := hlam_lt.le
            _ ≤ (2 : ℝ)⁻¹ ^ (j + 3) * (2 * ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hns_bound.le (by positivity)
            _ = (2 : ℝ)⁻¹ ^ (j + 2) * ((n : ℝ) + 1) := by rw [pow_succ]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
      have hpow_eq : (2 : ℝ)⁻¹ ^ j + (2 : ℝ)⁻¹ ^ (j + 2) + (2 : ℝ)⁻¹ ^ (j + 2) ≤
          2 * (2 : ℝ)⁻¹ ^ j := by
        rw [show j + 2 = j + 1 + 1 by omega, pow_succ, pow_succ]
        have hp : 0 ≤ (2 : ℝ)⁻¹ ^ j := by positivity
        linarith
      have hsum_A : (F.card : ℝ) ≤ (2 * (2 : ℝ)⁻¹ ^ j) * ((n : ℝ) + 1) := by
        calc (F.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) := hcard_F
          _ ≤ ((2 : ℝ)⁻¹ ^ j + (2 : ℝ)⁻¹ ^ (j + 2) + (2 : ℝ)⁻¹ ^ (j + 2)) * ((n : ℝ) + 1) := by
              linarith
          _ ≤ (2 * (2 : ℝ)⁻¹ ^ j) * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hpow_eq hn_pos.le
      have hdiv_le : (cesaroWeight n)⁻¹ * (F.card : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ j := by
        rw [cesaroWeight_apply]
        calc ((n : ℝ) + 1)⁻¹ * (F.card : ℝ)
            ≤ ((n : ℝ) + 1)⁻¹ * ((2 * (2 : ℝ)⁻¹ ^ j) * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hsum_A (inv_nonneg.2 hn_pos.le)
          _ = 2 * (2 : ℝ)⁻¹ ^ j := by field_simp [hn_pos.ne']
      have hjJ : (2 : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ 2 * (2 : ℝ)⁻¹ ^ J :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJj) (by norm_num)
      linarith
    obtain ⟨l, hl⟩ := himp x hx_cesaro
    by_cases hlv : l = v
    · have hconv := hl ‖v‖ hv_norm
      have hodd : StrictMono fun m : ℕ ↦ ns (2 * m + 1) :=
        hns_mono.comp (strictMono_nat_of_lt_succ fun m ↦ by omega)
      have hsub := (tendsto_inv_mul_card_vpBlock hlam).comp hodd.tendsto_atTop
      have hfilt : ∀ m, (vpBlock lam (ns (2 * m + 1))).filter (fun k ↦ ‖v‖ ≤ ‖x k - l‖) =
          vpBlock lam (ns (2 * m + 1)) := fun m ↦ Finset.filter_eq_self.2 fun k hk ↦ by
        have hxk0 : x k = 0 := ite_eq_right fun ⟨r, hr⟩ ↦ by
          rcases lt_trichotomy (2 * r) (2 * m + 1) with hlt | heq' | hgt
          · have hk1 := hdisj (2 * r) (2 * m + 1) hlt k hk
            have hk2 := le_of_mem_vpBlock hr; omega
          · omega
          · have hk1 := hdisj (2 * m + 1) (2 * r) hgt k hr
            have hk2 := le_of_mem_vpBlock hk; omega
        rw [hxk0, zero_sub, norm_neg, hlv]
      have hconv_sub : Tendsto (fun m ↦ (lam (ns (2 * m + 1)))⁻¹ *
          ((vpBlock lam (ns (2 * m + 1))).card : ℝ)) atTop (𝓝 0) :=
        (hconv.comp hodd.tendsto_atTop).congr fun m ↦ by
          dsimp only [Function.comp_def]; rw [hfilt m]
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hsub hconv_sub
      norm_num at h10
    · have hvl_pos : 0 < ‖v - l‖ := norm_sub_pos_iff.2 (Ne.symm hlv)
      have hconv := hl ‖v - l‖ hvl_pos
      have heven : StrictMono fun m : ℕ ↦ ns (2 * m) :=
        hns_mono.comp (strictMono_nat_of_lt_succ fun m ↦ by omega)
      have hsub := (tendsto_inv_mul_card_vpBlock hlam).comp heven.tendsto_atTop
      have hfilt : ∀ m, (vpBlock lam (ns (2 * m))).filter (fun k ↦ ‖v - l‖ ≤ ‖x k - l‖) =
          vpBlock lam (ns (2 * m)) := fun m ↦ Finset.filter_eq_self.2 fun k hk ↦ by
        rw [show x k = v from ite_eq_left ⟨m, hk⟩]
      have hconv_sub : Tendsto (fun m ↦ (lam (ns (2 * m)))⁻¹ *
          ((vpBlock lam (ns (2 * m))).card : ℝ)) atTop (𝓝 0) :=
        (hconv.comp heven.tendsto_atTop).congr fun m ↦ by
          dsimp only [Function.comp_def]; rw [hfilt m]
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hsub hconv_sub
      norm_num at h10
  · intro hlim x ⟨l, hl⟩
    refine ⟨l, fun ε hε ↦ ?_⟩
    set L : ℝ := Filter.liminf (fun n ↦ lam n / ((n : ℝ) + 1)) atTop
    set δ : ℝ := L / 2
    have hδ : 0 < δ := half_pos hlim
    have hu_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ lam n / ((n : ℝ) + 1)) :=
      Filter.isBoundedUnder_of ⟨0, fun n ↦ div_nonneg (hlam.nonneg n) (by positivity)⟩
    have hev : ∀ᶠ n in atTop, δ < lam n / ((n : ℝ) + 1) :=
      eventually_lt_of_lt_liminf (half_lt_self hlim) hu_bdd
    have hle : ∀ᶠ n in atTop,
        (lam n)⁻¹ * (((vpBlock lam n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ) ≤
          δ⁻¹ * ((cesaroWeight n)⁻¹ *
            (((Finset.range (n + 1)).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ)) := by
      filter_upwards [hev] with n hn
      have hcard_le :
          (((vpBlock lam n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ) ≤
            (((Finset.range (n + 1)).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ) := by
        refine Nat.cast_le.2 (Finset.card_le_card fun k hk ↦ ?_)
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_mem_vpBlock hk.1)), hk.2⟩
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlam_ge : δ * ((n : ℝ) + 1) ≤ lam n := (lt_div_iff₀ hden).1 hn |>.le
      have hinv_le : (lam n)⁻¹ ≤ δ⁻¹ * (cesaroWeight n)⁻¹ := by
        rw [cesaroWeight_apply, mul_comm δ⁻¹, ← mul_inv]
        exact inv_anti₀ (mul_pos hden hδ) (by linarith)
      calc (lam n)⁻¹ * (((vpBlock lam n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ)
          ≤ (δ⁻¹ * (cesaroWeight n)⁻¹) *
              (((vpBlock lam n).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ) :=
            mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)
        _ ≤ (δ⁻¹ * (cesaroWeight n)⁻¹) *
              (((Finset.range (n + 1)).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_le (mul_nonneg (inv_nonneg.2 hδ.le)
              (inv_nonneg.2 (by rw [cesaroWeight_apply]; positivity)))
        _ = δ⁻¹ * ((cesaroWeight n)⁻¹ *
              (((Finset.range (n + 1)).filter fun k ↦ ε ≤ ‖x k - l‖).card : ℝ)) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hl ε hε).const_mul δ⁻¹)
      (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.2 (hlam.nonneg n)) (Nat.cast_nonneg _))
      hle

end LambdaStatConv

end ValleePoussin
