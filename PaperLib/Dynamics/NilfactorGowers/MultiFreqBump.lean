module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqParseval
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqSieve

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Layerwise Smooth-Bump Square-Function Bounds

This module proves the Ionescu–Wainger layerwise square-function bounds for the smooth bump
`iwBump d R` at arbitrary even exponents `2 * r` (`r ≥ 1`) with constants independent of the
prime set `ps.P` and radius `R`:

1. **`L^∞ → L^∞` large-sieve bound** (`sum_B_finAvgOn_sq_le_of_bdd`): combines the exact Parseval
   identity `finAvgOn_sq_blockContFunc_iwBump`, Cauchy–Schwarz over `A' ⊆ A`, CRT lattice
   parameterization, `weighted_large_sieve_le`, and the scale-uniform 1D Riemann sum bound
   `tsum_inv_one_add_abs_sq_real`.
2. **`L² → L²` orthogonality bound**: pairwise disjointness of `iwBump d R` supports around
   `blockFreqs d ps S` (`S ∈ ps.P.powersetCard k`) yields `∑ S, ‖multiFreqMult ...‖² ≤ 1` and
   feeds `eLpNorm_discMult_vec_two_le` together with double-counting (`Nat.choose k j`).
3. **Layerwise `L^{2r}` bounds** (`exists_layer_iwBump_cont_sq_bound` and
   `exists_layer_iwBump_sq_bound`): combines `marcinkiewicz_two_inf_even` on finite-sum product
   measure spaces with `ustat_nonneg_pow_le`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.IonescuWainger

/-! ### 1. `L^∞ → L^∞` Large-Sieve Bound -/

private lemma prod_tsum_inv_one_add_abs_sq_le {d : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (x' : Fin d → ℝ) (supp : Finset (Fin d → ℤ)) :
    ∑ a ∈ supp, ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) ≤ (8 : ℝ) ^ d := by
  classical
  let F : Fin d → Finset ℤ := fun i ↦ supp.image fun a ↦ a i
  have hsub : supp ⊆ Fintype.piFinset F := fun a ha ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem (fun b : Fin d → ℤ ↦ b i) ha
  have hnn : ∀ (i : Fin d) (v : ℤ), 0 ≤ lam / (1 + |lam * ((v : ℝ) - x' i)|) ^ 2 :=
    fun _ _ ↦ by positivity
  calc ∑ a ∈ supp, ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)
      ≤ ∑ a ∈ Fintype.piFinset F, ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun i _ ↦ hnn i _
    _ = ∏ i : Fin d, ∑ v ∈ F i, (lam / (1 + |lam * ((v : ℝ) - x' i)|) ^ 2) :=
        (Finset.prod_univ_sum F fun i v ↦ lam / (1 + |lam * ((v : ℝ) - x' i)|) ^ 2).symm
    _ ≤ ∏ _i : Fin d, (8 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun v _ ↦ hnn i v) fun i _ ↦ ?_
        obtain ⟨hsumm, hle⟩ := tsum_inv_one_add_abs_sq_real h0 h1 (x' i)
        exact (hsumm.sum_le_tsum (F i) fun v _ ↦ hnn i v).trans hle
    _ = (8 : ℝ) ^ d := by simp

private lemma pureFreqs_scaled_separated {d : ℕ} (ps : PrimeGrid)
    {A A' B₁ B₂ : Finset ℕ} (hAP : A ⊆ ps.P) (hA'A : A' ⊆ A)
    (hB₁ : B₁ ⊆ ps.P \ A) (hB₂ : B₂ ⊆ ps.P \ A)
    {θ₁ θ₂ : Fin d → ℚ} (hθ₁ : θ₁ ∈ pureFreqs d ps B₁) (hθ₂ : θ₂ ∈ pureFreqs d ps B₂)
    (hne : θ₁ ≠ θ₂) (ℓ : Fin d → ℤ) :
    ∃ i : Fin d,
      (1 : ℝ) / (pureMod ps (B₁ ∪ B₂) : ℝ) ≤
        |(ps.blockMod A' : ℝ) * (θ₁ i : ℝ) - (ps.blockMod A' : ℝ) * (θ₂ i : ℝ) - (ℓ i : ℝ)| := by
  let Q' : ℕ := ps.blockMod A'
  let M : ℕ := pureMod ps (B₁ ∪ B₂)
  have hB₁P : B₁ ⊆ ps.P := hB₁.trans Finset.sdiff_subset
  have hB₂P : B₂ ⊆ ps.P := hB₂.trans Finset.sdiff_subset
  have hBP : B₁ ∪ B₂ ⊆ ps.P := Finset.union_subset hB₁P hB₂P
  have hMpos : 0 < M := pureMod_pos ps hBP
  have hMpos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hdisj : Disjoint A' (B₁ ∪ B₂) := by
    rw [Finset.disjoint_left]
    intro p hpA' hpU
    have hpA : p ∈ A := hA'A hpA'
    rcases Finset.mem_union.mp hpU with hp1 | hp2
    · exact (Finset.mem_sdiff.mp (hB₁ hp1)).2 hpA
    · exact (Finset.mem_sdiff.mp (hB₂ hp2)).2 hpA
  have hcop : Nat.Coprime Q' M := coprime_blockMod_pureMod ps (hA'A.trans hAP) hBP hdisj
  have hθ₁M : θ₁ ∈ unitFracSet d M :=
    unitFracSet_subset_of_dvd (pureMod_pos ps hB₁P) hMpos
      (pureMod_dvd_of_subset ps Finset.subset_union_left) (Finset.mem_filter.mp hθ₁).1
  have hθ₂M : θ₂ ∈ unitFracSet d M :=
    unitFracSet_subset_of_dvd (pureMod_pos ps hB₂P) hMpos
      (pureMod_dvd_of_subset ps Finset.subset_union_right) (Finset.mem_filter.mp hθ₂).1
  obtain ⟨i, hi⟩ : ∃ i : Fin d, θ₁ i ≠ θ₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  refine ⟨i, ?_⟩
  obtain ⟨h0₁, hlt₁, hd₁⟩ := (mem_unitFracSet hMpos).mp hθ₁M i
  obtain ⟨h0₂, hlt₂, hd₂⟩ := (mem_unitFracSet hMpos).mp hθ₂M i
  let m₁ : ℤ := (θ₁ i).num * ((M / (θ₁ i).den : ℕ) : ℤ)
  let m₂ : ℤ := (θ₂ i).num * ((M / (θ₂ i).den : ℕ) : ℤ)
  have hmul_q : ∀ (q : ℚ), 0 ≤ q → q < 1 → q.den ∣ M →
      (q : ℝ) * (M : ℝ) = (((q.num * ((M / q.den : ℕ) : ℤ)) : ℤ) : ℝ) ∧
      0 ≤ q.num * ((M / q.den : ℕ) : ℤ) ∧ q.num * ((M / q.den : ℕ) : ℤ) < (M : ℤ) := by
    intro q h0 hlt hd
    have hMeq : (M : ℚ) = (q.den : ℚ) * ((M / q.den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    have hq : (q : ℝ) * (M : ℝ) = (((q.num * ((M / q.den : ℕ) : ℤ)) : ℤ) : ℝ) := by
      have hrat : q * (M : ℚ) = ((q.num * ((M / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
        calc q * (M : ℚ) = (q * (q.den : ℚ)) * ((M / q.den : ℕ) : ℚ) := by rw [hMeq]; ring
          _ = (q.num : ℚ) * ((M / q.den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = ((q.num * ((M / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by push_cast; rfl
      exact_mod_cast hrat
    refine ⟨hq, ?_, ?_⟩
    · have : (0 : ℝ) ≤ ((q.num * ((M / q.den : ℕ) : ℤ) : ℤ) : ℝ) :=
        hq ▸ mul_nonneg (Rat.cast_nonneg.mpr h0) hMpos_r.le
      exact_mod_cast this
    · have : ((q.num * ((M / q.den : ℕ) : ℤ) : ℤ) : ℝ) < (M : ℝ) :=
        hq ▸ (mul_lt_iff_lt_one_left hMpos_r).mpr (by exact_mod_cast hlt)
      exact_mod_cast this
  obtain ⟨hq₁, hm₁_nn, hm₁_lt⟩ := hmul_q (θ₁ i) h0₁ hlt₁ hd₁
  obtain ⟨hq₂, hm₂_nn, hm₂_lt⟩ := hmul_q (θ₂ i) h0₂ hlt₂ hd₂
  have hdiff_ne : (Q' : ℤ) * (m₁ - m₂) - ℓ i * (M : ℤ) ≠ 0 := by
    intro h0
    have hcop_int : IsCoprime (M : ℤ) (Q' : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop.symm)
    have hdvd_mul : (M : ℤ) ∣ (Q' : ℤ) * (m₁ - m₂) := ⟨ℓ i, by linarith⟩
    obtain ⟨c, hc⟩ := hcop_int.dvd_of_dvd_mul_left hdvd_mul
    have hc0 : c = 0 := by
      by_contra hne0
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne0
      have habs : (M : ℤ) ≤ |m₁ - m₂| := by
        rw [hc, abs_mul, abs_of_pos (Int.natCast_pos.mpr hMpos)]; nlinarith
      linarith [abs_lt.mpr (show -(M : ℤ) < m₁ - m₂ ∧ m₁ - m₂ < (M : ℤ) by constructor <;> omega)]
    rw [hc0, mul_zero] at hc
    have hmEq : m₁ = m₂ := by linarith
    have hq₁' : (θ₁ i : ℝ) * (M : ℝ) = (m₁ : ℝ) := hq₁
    have hq₂' : (θ₂ i : ℝ) * (M : ℝ) = (m₂ : ℝ) := hq₂
    exact hi (Rat.cast_injective (mul_right_cancel₀ hMpos_r.ne' (by rw [hq₁', hq₂', hmEq])))
  have h1_le : (1 : ℝ) ≤ |(((Q' : ℤ) * (m₁ - m₂) - ℓ i * (M : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdiff_ne
  have hq₁' : (θ₁ i : ℝ) * (M : ℝ) = (m₁ : ℝ) := hq₁
  have hq₂' : (θ₂ i : ℝ) * (M : ℝ) = (m₂ : ℝ) := hq₂
  rw [div_le_iff₀ hMpos_r]
  calc (1 : ℝ) ≤ |(((Q' : ℤ) * (m₁ - m₂) - ℓ i * (M : ℤ) : ℤ) : ℝ)| := h1_le
    _ = |((Q' : ℝ) * (θ₁ i : ℝ) - (Q' : ℝ) * (θ₂ i : ℝ) - (ℓ i : ℝ)) * (M : ℝ)| := by
        congr 1; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        linear_combination -(Q' : ℝ) * hq₁' + (Q' : ℝ) * hq₂'
    _ = |(Q' : ℝ) * (θ₁ i : ℝ) - (Q' : ℝ) * (θ₂ i : ℝ) - (ℓ i : ℝ)| * (M : ℝ) := by
        rw [abs_mul, abs_of_pos hMpos_r]

public section

/-- **`L^∞ → L^∞` large-sieve bound** on residue-averaged block squares: for fixed `A ⊆ ps.P`
of cardinality `j ≤ k`, summing `finAvgOn B gA ‖blockContFunc ps (A ∪ B) (iwBump d R)‖²` over
`B ∈ (ps.P \ A).powersetCard (k - j)` is uniformly bounded by `(4^k * (512 * K^2)^d) * Bf^2`. -/
public theorem sum_B_finAvgOn_sq_le_of_bdd {d : ℕ} {K : ℝ}
    (hK : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖iwKernel1D y‖ ≤ K)
    (ps : PrimeGrid) {R : ℝ} (hR : 0 < R) {k j : ℕ} (hj : j ≤ k)
    (hR_mod : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1)
    {A : Finset ℕ} (hAP : A ⊆ ps.P) (hAcard : A.card = j)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    {Bf : ℝ} (hBf : 0 ≤ Bf) (hfB : ∀ y, ‖f y‖ ≤ Bf)
    (g₀ : BaseRes d ps) (gA : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) :
    ∑ B ∈ (ps.P \ A).powersetCard (k - j),
      finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) ≤
      ((4 : ℝ) ^ k * (512 * K ^ 2) ^ d) * Bf ^ 2 := by
  classical
  let ℬ : Finset (Finset ℕ) := (ps.P \ A).powersetCard (k - j)
  let termA' : Finset ℕ → (Fin d → ℚ) → ℂ := fun A' θ ↦
    ((ps.blockMod A' : ℂ) ^ d) *
      ∑ y ∈ hf.toFinset,
        Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
          iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))
  -- Step 1: Parseval over `B` + Cauchy–Schwarz over `A' ∈ A.powerset`.
  have hparseval :
      ∑ B ∈ ℬ, finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) ≤
        ((2 : ℝ) ^ j) * ∑ A' ∈ A.powerset,
          ∑ B ∈ ℬ, ∑ θ ∈ pureFreqs d ps B, ‖termA' A' θ‖ ^ 2 := by
    have hstep : ∀ B ∈ ℬ,
        finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) ≤
          ∑ θ ∈ pureFreqs d ps B, ((2 : ℝ) ^ j) * ∑ A' ∈ A.powerset, ‖termA' A' θ‖ ^ 2 := by
      intro B hB
      have hBsub : B ⊆ ps.P \ A := (Finset.mem_powersetCard.mp hB).1
      have hBP : B ⊆ ps.P := hBsub.trans Finset.sdiff_subset
      have hAB : Disjoint A B := Finset.disjoint_sdiff.mono_right hBsub
      rw [finAvgOn_sq_blockContFunc_iwBump ps hBP hAB hR hf g₀ gA x]
      refine Finset.sum_le_sum fun θ _ ↦ ?_
      have hrew : (∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) *
          ((ps.blockMod A' : ℂ) ^ d) * ∑ y ∈ hf.toFinset,
            Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
              iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))) =
          ∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) * termA' A' θ :=
        Finset.sum_congr rfl fun A' _ ↦ by dsimp only [termA']; ring
      rw [hrew]
      have htri : ‖∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) * termA' A' θ‖ ≤
          ∑ A' ∈ A.powerset, ‖termA' A' θ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun A' _ ↦ by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
      calc ‖∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) * termA' A' θ‖ ^ 2
          ≤ (∑ A' ∈ A.powerset, ‖termA' A' θ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (A.powerset.card : ℝ) * ∑ A' ∈ A.powerset, ‖termA' A' θ‖ ^ 2 := by
            have hcs := Real.sum_mul_le_sqrt_mul_sqrt A.powerset (fun _ ↦ (1 : ℝ))
              (fun A' ↦ ‖termA' A' θ‖)
            simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
            have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hcs 2
            rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
        _ = ((2 : ℝ) ^ j) * ∑ A' ∈ A.powerset, ‖termA' A' θ‖ ^ 2 := by
            rw [Finset.card_powerset, hAcard]; norm_cast
    calc ∑ B ∈ ℬ, finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)
        ≤ ∑ B ∈ ℬ, ∑ θ ∈ pureFreqs d ps B, ((2 : ℝ) ^ j) * ∑ A' ∈ A.powerset, ‖termA' A' θ‖ ^ 2 :=
          Finset.sum_le_sum hstep
      _ = ((2 : ℝ) ^ j) * ∑ B ∈ ℬ, ∑ θ ∈ pureFreqs d ps B,
            ∑ A' ∈ A.powerset, ‖termA' A' θ‖ ^ 2 := by simp_rw [← Finset.mul_sum]
      _ = ((2 : ℝ) ^ j) * ∑ A' ∈ A.powerset, ∑ B ∈ ℬ,
            ∑ θ ∈ pureFreqs d ps B, ‖termA' A' θ‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  -- Step 2: For each fixed `A'`, bound `∑_B ∑_θ ‖termA' A' θ‖² ≤ (512 * K^2)^d * Bf^2`.
  have hfixed : ∀ A' ∈ A.powerset,
      ∑ B ∈ ℬ, ∑ θ ∈ pureFreqs d ps B, ‖termA' A' θ‖ ^ 2 ≤ (512 * K ^ 2) ^ d * Bf ^ 2 := by
    intro A' hA'
    have hA'A : A' ⊆ A := Finset.mem_powerset.mp hA'
    have hA'P : A' ⊆ ps.P := hA'A.trans hAP
    have hA'card : A'.card ≤ 2 * k := by
      have : A'.card ≤ j := hAcard ▸ Finset.card_le_card hA'A
      omega
    let Q' : ℕ := ps.blockMod A'
    have hQ'pos : 0 < Q' := ps.blockMod_pos hA'P
    have hQ'pos_r : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'pos
    have h16Q' : 16 * R * (Q' : ℝ) ≤ 1 := hR_mod A' hA'P hA'card
    let r' : Fin d → Fin Q' := (crtBlockEquiv ps hA'P).symm (g₀, fun p : A' ↦ gA p.1)
    let φ : (Fin d → ℤ) → (Fin d → ℤ) := fun a i ↦ (Q' : ℤ) * a i + ((r' i : ℕ) : ℤ)
    have hφ_inj : Function.Injective φ := fun a₁ a₂ hEq ↦ funext fun i ↦ by
      have hi := congrFun hEq i
      have hQne : (Q' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ'pos.ne'
      exact mul_left_cancel₀ hQne (by linarith)
    have hfin_a : (Function.support (fun a : Fin d → ℤ ↦ f (φ a))).Finite :=
      hf.preimage hφ_inj.injOn
    let suppA' : Finset (Fin d → ℤ) := hfin_a.toFinset
    let h : (Fin d → ℤ) → ℂ := fun a ↦
      ((Q' : ℂ) ^ d) * f (φ a) * iwKernel d R (fun i ↦ x i - ((φ a i : ℤ) : ℝ))
    let x' : Fin d → ℝ := fun i ↦ (x i - ((r' i : ℕ) : ℝ)) / (Q' : ℝ)
    let lam : ℝ := 4 * R * (Q' : ℝ)
    have hlam_pos : 0 < lam := by positivity
    have hlam_le1 : lam ≤ 1 := by dsimp only [lam]; linarith
    -- Rewrite `‖termA' A' θ‖` as a trigonometric polynomial in `Q' * θ` with coefficients `h a`.
    have hterm_norm : ∀ θ : Fin d → ℚ,
        ‖termA' A' θ‖ = ‖∑ a ∈ suppA', h a *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (a i : ℂ) * (((Q' : ℝ) * (θ i : ℝ) : ℝ) : ℂ))‖ := fun θ ↦ by
      have hsum_y :
          (∑ y ∈ hf.toFinset,
              Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))) =
          ∑ a ∈ suppA',
            f (φ a) * iwKernel d R (fun i ↦ x i - ((φ a i : ℤ) : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (φ a i : ℂ) * (θ i : ℂ)) := by
        symm
        refine Finset.sum_bij_ne_zero (fun a _ _ ↦ φ a) ?_ ?_ ?_ ?_
        · intro a ha _
          exact hf.mem_toFinset.mpr (hfin_a.mem_toFinset.mp ha)
        · intro a₁ _ _ a₂ _ _ hEq; exact hφ_inj hEq
        · intro y hy hne
          have hmy : matchesBlock ps A' g₀ gA y := by
            by_contra hnm; rw [Set.indicator_of_notMem hnm] at hne; simp at hne
          obtain ⟨a, rfl⟩ := (matchesBlock_iff_crt ps hA'P g₀ gA y).mp hmy
          have hfa : f (φ a) ≠ 0 := by
            intro h0; rw [Set.indicator_of_mem hmy, h0] at hne; simp at hne
          refine ⟨a, hfin_a.mem_toFinset.mpr hfa, ?_, rfl⟩
          rwa [Set.indicator_of_mem hmy] at hne
        · intro a _ _
          have hma : matchesBlock ps A' g₀ gA (φ a) :=
            (matchesBlock_iff_crt ps hA'P g₀ gA (φ a)).mpr ⟨a, rfl⟩
          rw [Set.indicator_of_mem hma]
      have hfactor : termA' A' θ =
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((r' i : ℕ) : ℂ) * (θ i : ℂ)) *
            ∑ a ∈ suppA', h a *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (a i : ℂ) * (((Q' : ℝ) * (θ i : ℝ) : ℝ) : ℂ)) := by
        dsimp only [termA']
        rw [hsum_y, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hexp :
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (φ a i : ℂ) * (θ i : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((r' i : ℕ) : ℂ) * (θ i : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (((Q' : ℝ) * (θ i : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [φ, Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul,
            Complex.ofReal_natCast, Complex.ofReal_ratCast, add_mul, Finset.sum_add_distrib,
            mul_add]
          ring_nf
        dsimp only [h]; rw [hexp]; ring
      rw [hfactor, norm_mul]
      have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((r' i : ℕ) : ℂ) * (θ i : ℂ))‖ = 1 := by
        have := norm_exp_phase_sample (2 * Real.pi) (fun i ↦ ((r' i : ℕ) : ℝ)) (fun i ↦ (θ i : ℝ))
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
          Complex.ofReal_ratCast] using this
      rw [hn, one_mul]
    -- Pointwise decay of `‖h a‖`.
    have hh_le : ∀ a : Fin d → ℤ,
        ‖h a‖ ≤ Bf * ∏ i : Fin d, (K * (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) := by
      intro a
      dsimp only [h]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hker : ((Q' : ℝ) ^ d) * ‖iwKernel d R (fun i ↦ x i - ((φ a i : ℤ) : ℝ))‖ ≤
          ∏ i : Fin d, (K * (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) := by
        change ((Q' : ℝ) ^ d) *
            ‖∏ i : Fin d, ((4 * R : ℝ) : ℂ) * iwKernel1D (4 * R * (x i - ((φ a i : ℤ) : ℝ)))‖ ≤ _
        rw [norm_prod, show (Q' : ℝ) ^ d = ∏ _i : Fin d, (Q' : ℝ) by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * R)]
        have harg : 4 * R * (x i - ((φ a i : ℤ) : ℝ)) = -(lam * ((a i : ℝ) - x' i)) := by
          dsimp only [φ, lam, x']; push_cast; field_simp [hQ'pos_r.ne']; ring
        have habs : |4 * R * (x i - ((φ a i : ℤ) : ℝ))| = |lam * ((a i : ℝ) - x' i)| := by
          rw [harg, abs_neg]
        have hdecay := hK (4 * R * (x i - ((φ a i : ℤ) : ℝ)))
        rw [habs] at hdecay
        have hden : 0 < (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2 := by positivity
        rw [mul_div_assoc', le_div_iff₀ hden]
        calc (Q' : ℝ) * (4 * R * ‖iwKernel1D (4 * R * (x i - ((φ a i : ℤ) : ℝ)))‖) *
              (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2
            = lam * ((1 + |lam * ((a i : ℝ) - x' i)|) ^ 2 *
                ‖iwKernel1D (4 * R * (x i - ((φ a i : ℤ) : ℝ)))‖) := by
              dsimp only [lam]; ring
          _ ≤ lam * K := mul_le_mul_of_nonneg_left hdecay hlam_pos.le
          _ = K * lam := mul_comm _ _
      calc (Q' : ℝ) ^ d * ‖f (φ a)‖ * ‖iwKernel d R (fun i ↦ x i - ((φ a i : ℤ) : ℝ))‖
          = ‖f (φ a)‖ * ((Q' : ℝ) ^ d * ‖iwKernel d R (fun i ↦ x i - ((φ a i : ℤ) : ℝ))‖) := by
            ring
        _ ≤ Bf * ∏ i : Fin d, (K * (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) :=
            mul_le_mul (hfB (φ a)) hker (by positivity) hBf
    -- Apply `weighted_large_sieve_le` with `R' = 2 * R * Q'` (also covers `k - j = 0`).
    let R' : ℝ := 2 * R * (Q' : ℝ)
    have hR'_pos : 0 < R' := by positivity
    have hR'_lt : 2 * R' < 1 / 2 := by dsimp only [R']; linarith
    let Θq : Finset (Fin d → ℚ) := ℬ.biUnion (pureFreqs d ps)
    let ψ : (Fin d → ℚ) → (Fin d → ℝ) := fun θ i ↦ (Q' : ℝ) * (θ i : ℝ)
    have hψ_inj : Function.Injective ψ := fun θ₁ θ₂ hEq ↦ funext fun i ↦
      Rat.cast_injective (mul_left_cancel₀ hQ'pos_r.ne' (congrFun hEq i))
    let Θ : Finset (Fin d → ℝ) := Θq.image ψ
    have hsum_Θ :
        ∑ B ∈ ℬ, ∑ θ ∈ pureFreqs d ps B, ‖termA' A' θ‖ ^ 2 =
        ∑ η ∈ Θ, ‖∑ a ∈ suppA', h a *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (η i : ℂ))‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · rw [Finset.sum_image (fun θ₁ _ θ₂ _ hEq ↦ hψ_inj hEq)]
        exact Finset.sum_congr rfl fun θ _ ↦ by rw [hterm_norm θ]
      · intro B₁ hB₁ B₂ hB₂ hne
        exact disjoint_pureFreqs ((Finset.mem_powersetCard.mp hB₁).1.trans Finset.sdiff_subset)
          ((Finset.mem_powersetCard.mp hB₂).1.trans Finset.sdiff_subset) hne
    have hsep : ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, η₁ ≠ η₂ → ∀ ℓ : Fin d → ℤ,
        ∃ i : Fin d, 2 * R' ≤ |η₁ i - η₂ i - (ℓ i : ℝ)| := by
      intro η₁ hη₁ η₂ hη₂ hne ℓ
      obtain ⟨θ₁, hθ₁, rfl⟩ := Finset.mem_image.mp hη₁
      obtain ⟨θ₂, hθ₂, rfl⟩ := Finset.mem_image.mp hη₂
      obtain ⟨B₁, hB₁, hθ₁B⟩ := Finset.mem_biUnion.mp hθ₁
      obtain ⟨B₂, hB₂, hθ₂B⟩ := Finset.mem_biUnion.mp hθ₂
      have hθne : θ₁ ≠ θ₂ := fun hEq ↦ hne (congrArg ψ hEq)
      have hB₁s : B₁ ⊆ ps.P \ A := (Finset.mem_powersetCard.mp hB₁).1
      have hB₂s : B₂ ⊆ ps.P \ A := (Finset.mem_powersetCard.mp hB₂).1
      obtain ⟨i, hi⟩ := pureFreqs_scaled_separated ps hAP hA'A hB₁s hB₂s hθ₁B hθ₂B hθne ℓ
      refine ⟨i, le_trans ?_ hi⟩
      have hdisjU : Disjoint A' (B₁ ∪ B₂) := by
        rw [Finset.disjoint_left]; intro p hpA' hpU
        have hpA : p ∈ A := hA'A hpA'
        rcases Finset.mem_union.mp hpU with hp1 | hp2
        · exact (Finset.mem_sdiff.mp (hB₁s hp1)).2 hpA
        · exact (Finset.mem_sdiff.mp (hB₂s hp2)).2 hpA
      have hUP : A' ∪ (B₁ ∪ B₂) ⊆ ps.P :=
        Finset.union_subset hA'P
          (Finset.union_subset (hB₁s.trans Finset.sdiff_subset)
            (hB₂s.trans Finset.sdiff_subset))
      have hUcard : (A' ∪ (B₁ ∪ B₂)).card ≤ 2 * k := by
        have h1 : (A' ∪ (B₁ ∪ B₂)).card ≤ A'.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
        have h2 : (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
        have h3 : A'.card ≤ j := hAcard ▸ Finset.card_le_card hA'A
        have h4 : B₁.card = k - j := (Finset.mem_powersetCard.mp hB₁).2
        have h5 : B₂.card = k - j := (Finset.mem_powersetCard.mp hB₂).2
        omega
      have hmod_le := hR_mod (A' ∪ (B₁ ∪ B₂)) hUP hUcard
      rw [blockMod_union_disjoint ps hdisjU, Nat.cast_mul] at hmod_le
      have hMpos : (0 : ℝ) < (pureMod ps (B₁ ∪ B₂) : ℝ) :=
        Nat.cast_pos.mpr (pureMod_pos ps (Finset.union_subset (hB₁s.trans Finset.sdiff_subset)
          (hB₂s.trans Finset.sdiff_subset)))
      rw [le_div_iff₀ hMpos]
      dsimp only [R', Q']; linarith
    have hsieve := weighted_large_sieve_le Θ hR'_pos hR'_lt hsep x' (supp := suppA') h
    rw [hsum_Θ]
    refine hsieve.trans ?_
    have hterm_a : ∀ a ∈ suppA',
        (32 / R') ^ d * (‖h a‖ ^ 2 * ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)) ≤
          Bf ^ 2 * (64 * K ^ 2) ^ d *
            ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) := by
      intro a _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hh_le a) 2
      rw [mul_pow, ← Finset.prod_pow] at hsq
      have h2R' : 2 * R' = lam := by dsimp only [R', lam]; ring
      have h32 : 32 / R' = 64 / lam := by
        dsimp only [R', lam]; field_simp [hR.ne', hQ'pos_r.ne']; ring
      rw [h2R', h32]
      have hprod_le :
          (64 / lam) ^ d *
              ((∏ i : Fin d, (K * (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) ^ 2) *
                ∏ i : Fin d, (1 + (lam * ((a i : ℝ) - x' i)) ^ 2)) ≤
            (64 * K ^ 2) ^ d *
              ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) := by
        rw [show (64 / lam) ^ d = ∏ _i : Fin d, (64 / lam) by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          show (64 * K ^ 2) ^ d = ∏ _i : Fin d, (64 * K ^ 2) by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        set t : ℝ := lam * ((a i : ℝ) - x' i)
        have h1t : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
          have := sq_abs t; nlinarith [abs_nonneg t]
        have hden_pos : 0 < (1 + |t|) ^ 2 := by positivity
        calc 64 / lam * ((K * (lam / (1 + |t|) ^ 2)) ^ 2 * (1 + t ^ 2))
            ≤ 64 / lam * ((K * (lam / (1 + |t|) ^ 2)) ^ 2 * (1 + |t|) ^ 2) := by gcongr
          _ = 64 * K ^ 2 * (lam / (1 + |t|) ^ 2) := by
              field_simp [hlam_pos.ne', hden_pos.ne']
      calc (64 / lam) ^ d * (‖h a‖ ^ 2 * ∏ i : Fin d, (1 + (lam * ((a i : ℝ) - x' i)) ^ 2))
          ≤ (64 / lam) ^ d *
              ((Bf ^ 2 * ∏ i : Fin d, (K * (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) ^ 2) *
                ∏ i : Fin d, (1 + (lam * ((a i : ℝ) - x' i)) ^ 2)) := by gcongr
        _ = Bf ^ 2 * ((64 / lam) ^ d *
              ((∏ i : Fin d, (K * (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) ^ 2) *
                ∏ i : Fin d, (1 + (lam * ((a i : ℝ) - x' i)) ^ 2))) := by ring
        _ ≤ Bf ^ 2 * ((64 * K ^ 2) ^ d *
              ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
        _ = Bf ^ 2 * (64 * K ^ 2) ^ d *
              ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) := by ring
    calc (32 / R') ^ d * ∑ a ∈ suppA',
            ‖h a‖ ^ 2 * ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)
        = ∑ a ∈ suppA', (32 / R') ^ d *
            (‖h a‖ ^ 2 * ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ a ∈ suppA', Bf ^ 2 * (64 * K ^ 2) ^ d *
            ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) :=
          Finset.sum_le_sum hterm_a
      _ = Bf ^ 2 * (64 * K ^ 2) ^ d * ∑ a ∈ suppA',
            ∏ i : Fin d, (lam / (1 + |lam * ((a i : ℝ) - x' i)|) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Bf ^ 2 * (64 * K ^ 2) ^ d * (8 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left
            (prod_tsum_inv_one_add_abs_sq_le hlam_pos hlam_le1 x' suppA') (by positivity)
      _ = (512 * K ^ 2) ^ d * Bf ^ 2 := by rw [mul_assoc, ← mul_pow]; ring
  calc ∑ B ∈ ℬ, finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)
      ≤ ((2 : ℝ) ^ j) * ∑ A' ∈ A.powerset, ∑ B ∈ ℬ, ∑ θ ∈ pureFreqs d ps B, ‖termA' A' θ‖ ^ 2 :=
        hparseval
    _ ≤ ((2 : ℝ) ^ j) * ∑ _A' ∈ A.powerset, ((512 * K ^ 2) ^ d * Bf ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfixed) (by positivity)
    _ = ((4 : ℝ) ^ j * (512 * K ^ 2) ^ d) * Bf ^ 2 := by
        rw [Finset.sum_const, Finset.card_powerset, hAcard, nsmul_eq_mul]
        have h4 : (2 : ℝ) ^ j * ((2 ^ j : ℕ) : ℝ) = (4 : ℝ) ^ j := by
          push_cast; rw [← mul_pow]; norm_num
        linear_combination h4 * ((512 * K ^ 2) ^ d * Bf ^ 2)
    _ ≤ ((4 : ℝ) ^ k * (512 * K ^ 2) ^ d) * Bf ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity))
          (sq_nonneg _)

/-! ### 2. `L² → L²` Disjointness and Plancherel Bound -/

/-- Any `multiFreqMult Θ m` with continuous `m` supported in `(-1/2, 1/2)^d` and `Θ ⊆ [0, 1)^d`
is `AEStronglyMeasurable` on `unitCube d`. -/
public lemma aestronglyMeasurable_multiFreqMult_unitCube {d : ℕ} (Θ : Finset (Fin d → ℚ))
    (hΘ : ∀ θ ∈ Θ, ∀ i : Fin d, 0 ≤ θ i ∧ θ i < 1)
    {m : (Fin d → ℝ) → ℂ} (hm_cont : Continuous m)
    (hm_supp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m ξ = 0) :
    AEStronglyMeasurable (multiFreqMult Θ m) (volume.restrict (unitCube d)) := by
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-2 : ℤ) 2
  have hfin : ∀ ξ ∈ unitCube d,
      multiFreqMult Θ m ξ =
        ∑ θ ∈ Θ, ∑ ℓ ∈ box, m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) := by
    intro ξ hξ
    change ∑ θ ∈ Θ, (∑' ℓ : Fin d → ℤ, m (fun i ↦ (ξ i - (θ i : ℝ)) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) =
      _
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    simp only [Nat.cast_one, div_one]
    refine tsum_eq_sum fun ℓ hℓ ↦ ?_
    by_contra hne
    refine hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
    have hlt : |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| < 1 / 2 := by
      by_contra hge; push Not at hge; exact hne (hm_supp _ ⟨i, hge⟩)
    have hξi : 0 ≤ ξ i ∧ ξ i < 1 := Set.mem_Ico.mp (hξ i trivial)
    have hθi : (0 : ℝ) ≤ (θ i : ℝ) ∧ (θ i : ℝ) < 1 := by
      have := hΘ θ hθ i; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    rw [abs_lt] at hlt
    have hlo : ((-2 : ℤ) : ℝ) < (ℓ i : ℝ) := by push_cast; linarith
    have hhi : (ℓ i : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
  have hcont_sum : Continuous fun ξ : Fin d → ℝ ↦
      ∑ θ ∈ Θ, ∑ ℓ ∈ box, m (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) := by
    refine continuous_finsetSum Θ fun θ _ ↦ continuous_finsetSum box fun ℓ _ ↦ ?_
    exact hm_cont.comp (continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).sub
      continuous_const)
  exact hcont_sum.aestronglyMeasurable.restrict.congr
    ((ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ fun ξ hξ ↦ (hfin ξ hξ).symm))

/-- Pointwise `ℓ²` orthogonality of `multiFreqMult (blockFreqs d ps S) (iwBump d R)` across
`S ∈ ps.P.powersetCard k` under `16 * R * ps.blockMod S ≤ 1` (`S.card ≤ 2 * k`). -/
public lemma sum_sq_norm_multiFreqMult_blockFreqs_iwBump_le_one {d : ℕ} (ps : PrimeGrid)
    {k : ℕ} {R : ℝ} (hR : 0 < R)
    (hR_mod : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1)
    (ξ : Fin d → ℝ) :
    ∑ S ∈ ps.P.powersetCard k,
      ‖multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ‖ ^ 2 ≤ 1 := by
  classical
  have hQ1 : (1 : ℝ) ≤ (ps.blockMod ∅ : ℝ) := by
    exact_mod_cast ps.blockMod_pos (Finset.empty_subset _)
  have h16R : 16 * R ≤ 1 := by nlinarith [hR_mod ∅ (Finset.empty_subset _) (by simp)]
  have huniq : ∀ S₁ ∈ ps.P.powersetCard k, ∀ S₂ ∈ ps.P.powersetCard k,
      ∀ θ₁ ∈ blockFreqs d ps S₁, ∀ θ₂ ∈ blockFreqs d ps S₂, ∀ ℓ₁ ℓ₂ : Fin d → ℤ,
        iwBump d R (fun i ↦ ξ i - (θ₁ i : ℝ) - (ℓ₁ i : ℝ)) ≠ 0 →
        iwBump d R (fun i ↦ ξ i - (θ₂ i : ℝ) - (ℓ₂ i : ℝ)) ≠ 0 →
        S₁ = S₂ ∧ θ₁ = θ₂ ∧ ℓ₁ = ℓ₂ := by
    intro S₁ hS₁ S₂ hS₂ θ₁ hθ₁ θ₂ hθ₂ ℓ₁ ℓ₂ hne₁ hne₂
    have hlt : ∀ {θ : Fin d → ℚ} {ℓ : Fin d → ℤ},
        iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) ≠ 0 →
        ∀ i : Fin d, |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| < 2 * R := fun hne i ↦ by
      by_contra hge; push Not at hge; exact hne (iwBump_eq_zero hR ⟨i, hge⟩)
    have hdiff : ∀ i : Fin d, |(θ₁ i : ℝ) - (θ₂ i : ℝ) - ((ℓ₂ i - ℓ₁ i : ℤ) : ℝ)| < 4 * R := by
      intro i; push_cast
      have heq : (θ₁ i : ℝ) - (θ₂ i : ℝ) - ((ℓ₂ i : ℝ) - (ℓ₁ i : ℝ)) =
          (ξ i - (θ₂ i : ℝ) - (ℓ₂ i : ℝ)) - (ξ i - (θ₁ i : ℝ) - (ℓ₁ i : ℝ)) := by ring
      rw [heq]; exact (abs_sub _ _).trans_lt (by linarith [hlt hne₁ i, hlt hne₂ i])
    have hS₁P : S₁ ⊆ ps.P := (Finset.mem_powersetCard.mp hS₁).1
    have hS₂P : S₂ ⊆ ps.P := (Finset.mem_powersetCard.mp hS₂).1
    have hθeq : θ₁ = θ₂ := by
      by_contra hθne
      have hUP : S₁ ∪ S₂ ⊆ ps.P := Finset.union_subset hS₁P hS₂P
      have hUcard : (S₁ ∪ S₂).card ≤ 2 * k := by
        have := Finset.card_union_le S₁ S₂
        have := (Finset.mem_powersetCard.mp hS₁).2; have := (Finset.mem_powersetCard.mp hS₂).2
        omega
      have hQpos := ps.blockMod_pos hUP
      have h₁u := unitFracSet_subset_of_dvd (ps.blockMod_pos hS₁P) hQpos
        (ps.blockMod_dvd_of_subset Finset.subset_union_left) (Finset.mem_filter.mp hθ₁).1
      have h₂u := unitFracSet_subset_of_dvd (ps.blockMod_pos hS₂P) hQpos
        (ps.blockMod_dvd_of_subset Finset.subset_union_right) (Finset.mem_filter.mp hθ₂).1
      obtain ⟨i, hi⟩ := unitFracSet_separated hQpos h₁u h₂u hθne (fun j ↦ ℓ₂ j - ℓ₁ j)
      have h4R : 4 * R < (1 : ℝ) / (ps.blockMod (S₁ ∪ S₂) : ℝ) := by
        rw [lt_div_iff₀ (Nat.cast_pos.mpr hQpos)]
        nlinarith [hR_mod (S₁ ∪ S₂) hUP hUcard, mul_pos hR (Nat.cast_pos.mpr hQpos)]
      linarith [hdiff i]
    have hSeq : S₁ = S₂ := by
      by_contra hSne
      exact Finset.disjoint_left.mp (disjoint_blockFreqs hS₁P hS₂P hSne) hθ₁ (hθeq ▸ hθ₂)
    have hℓeq : ℓ₁ = ℓ₂ := funext fun i ↦ by
      by_contra hℓne
      have h1 : (1 : ℝ) ≤ |((ℓ₂ i - ℓ₁ i : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hℓne))
      have hi := hdiff i; rw [hθeq, sub_self, zero_sub, abs_neg] at hi; linarith
    exact ⟨hSeq, hθeq, hℓeq⟩
  have hzero_of : ∀ S : Finset ℕ,
      (∀ θ ∈ blockFreqs d ps S, ∀ ℓ : Fin d → ℤ,
        iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) = 0) →
      multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ = 0 := fun S h0 ↦ by
    change ∑ θ ∈ blockFreqs d ps S,
        (∑' ℓ : Fin d → ℤ, iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) = 0
    simp only [Nat.cast_one, div_one]
    exact Finset.sum_eq_zero fun θ hθ ↦ by simp [h0 θ hθ]
  have hnorm_le_one : ∀ S ∈ ps.P.powersetCard k,
      ‖multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ‖ ≤ 1 := by
    intro S hS
    by_cases hex : ∃ θ ∈ blockFreqs d ps S, ∃ ℓ : Fin d → ℤ,
        iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) ≠ 0
    · obtain ⟨θ₀, hθ₀, ℓ₀, hne₀⟩ := hex
      have hval : multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ =
          iwBump d R (fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
        change ∑ θ ∈ blockFreqs d ps S,
            (∑' ℓ : Fin d → ℤ, iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) = _
        simp only [Nat.cast_one, div_one]
        rw [Finset.sum_eq_single θ₀]
        · exact tsum_eq_single ℓ₀ fun ℓ hℓne ↦ by
            by_contra hne; exact hℓne (huniq S hS S hS θ₀ hθ₀ θ₀ hθ₀ ℓ₀ ℓ hne₀ hne).2.2.symm
        · intro θ hθ hθne
          have h0 : ∀ ℓ : Fin d → ℤ, iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) = 0 :=
            fun ℓ ↦ by
              by_contra hne; exact hθne (huniq S hS S hS θ₀ hθ₀ θ hθ ℓ₀ ℓ hne₀ hne).2.1.symm
          simp [h0]
        · exact fun habs ↦ absurd hθ₀ habs
      rw [hval]; exact norm_iwBump_le_one d R _
    · push Not at hex
      rw [hzero_of S hex, norm_zero]; exact zero_le_one
  by_cases hexS : ∃ S ∈ ps.P.powersetCard k,
      multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ ≠ 0
  · obtain ⟨S₀, hS₀, hneS₀⟩ := hexS
    have hex₀ : ∃ θ ∈ blockFreqs d ps S₀, ∃ ℓ : Fin d → ℤ,
        iwBump d R (fun i ↦ ξ i - (θ i : ℝ) - (ℓ i : ℝ)) ≠ 0 := by
      by_contra hall; push Not at hall; exact hneS₀ (hzero_of S₀ hall)
    obtain ⟨θ₀, hθ₀, ℓ₀, hne₀⟩ := hex₀
    rw [Finset.sum_eq_single S₀]
    · have h1 := hnorm_le_one S₀ hS₀
      nlinarith [norm_nonneg (multiFreqMult (blockFreqs d ps S₀) (iwBump d R) ξ)]
    · intro S hS hSne
      rw [hzero_of S fun θ hθ ℓ ↦ by
        by_contra hne; exact hSne (huniq S₀ hS₀ S hS θ₀ hθ₀ θ hθ ℓ₀ ℓ hne₀ hne).1.symm,
        norm_zero, zero_pow two_ne_zero]
    · exact fun habs ↦ absurd hS₀ habs
  · push Not at hexS
    have h0 : ∑ S ∈ ps.P.powersetCard k,
        ‖multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by rw [hexS S hS, norm_zero, zero_pow two_ne_zero]
    linarith

/-! ### 3. Regularity, Integrability, and Subadditivity Helpers -/

/-- Integrability of `(∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖²)^r` for `r ≥ 1`. -/
public lemma integrable_pow_sum_blockContFunc_iwBump {d : ℕ} (ps : PrimeGrid)
    (T : Finset (Finset ℕ)) {R : ℝ} (hR : 0 < R)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) {r : ℕ} (hr : 1 ≤ r) :
    Integrable (fun x : Fin d → ℝ ↦
      (∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r) volume := by
  have hreg := fun S : Finset ℕ ↦ blockContFunc_iwBump_regularity ps S hR hf g₀ g
  obtain ⟨K, hK0, hK⟩ := exists_iwKernel1D_decay
  have hker_le : ∀ u : Fin d → ℝ, ‖iwKernel d R u‖ ≤ (4 * R * K) ^ d := fun u ↦ by
    change ‖∏ i : Fin d, ((4 * R : ℝ) : ℂ) * iwKernel1D (4 * R * u i)‖ ≤ _
    rw [norm_prod, show (4 * R * K) ^ d = ∏ _i : Fin d, (4 * R * K) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * R)]
    have h1 : 1 ≤ (1 + |4 * R * u i|) ^ 2 := by nlinarith [abs_nonneg (4 * R * u i)]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [hK (4 * R * u i), norm_nonneg (iwKernel1D (4 * R * u i))]) (by positivity)
  have hbdd_S : ∀ S : Finset ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : Fin d → ℝ, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ≤ M := by
    intro S
    refine ⟨∑ S' ∈ S.powerset, ((ps.blockMod S' : ℝ) ^ d) * (∑ y ∈ hf.toFinset, ‖f y‖) *
        (4 * R * K) ^ d, Finset.sum_nonneg fun _ _ ↦ by positivity, fun x ↦ ?_⟩
    change ‖∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
        resContFunc ps S' (iwBump d R) f g₀ g x‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S' _ ↦ ?_)
    rw [resContFunc_iwBump_eq_sum ps S' hR hf g₀ g x, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hsum_le : ‖∑ y ∈ hf.toFinset, Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
        iwKernel d R (fun i ↦ x i - (y i : ℝ))‖ ≤ (∑ y ∈ hf.toFinset, ‖f y‖) * (4 * R * K) ^ d := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul ?_ (hker_le _) (norm_nonneg _) (norm_nonneg _)
      by_cases hy : matchesBlock ps S' g₀ g y
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  choose MS hMS0 hMS using hbdd_S
  have hint_sq : Integrable (fun x : Fin d → ℝ ↦
      ∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) volume :=
    integrable_finsetSum T fun S _ ↦ ((hreg S).2.1.norm.const_mul (MS S)).mono'
      (by have := (hreg S).1; fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (hMS S x) (norm_nonneg _))
  let Mtot : ℝ := ∑ S ∈ T, (MS S) ^ 2
  refine (hint_sq.const_mul (Mtot ^ (r - 1))).mono'
    ((continuous_finsetSum T fun S _ ↦ (hreg S).1.norm.pow 2).pow r).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hsum_nn : 0 ≤ ∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le : ∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2 ≤ Mtot :=
    Finset.sum_le_sum fun S _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hMS S x) 2
  rw [Real.norm_of_nonneg (pow_nonneg hsum_nn r)]
  calc (∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r
      = (∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ (r - 1) *
          (∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) := by
        rw [← pow_succ, Nat.sub_add_cancel hr]
    _ ≤ Mtot ^ (r - 1) * (∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsum_nn hsum_le _) hsum_nn

end

private lemma continuous_finAvgOn {X : Type*} [TopologicalSpace X] {G : ℕ → Type*}
    [∀ p, Fintype (G p)] (A : Finset ℕ) (base : ∀ p, G p) {F : (∀ p, G p) → X → ℝ}
    (hF : ∀ g, Continuous (F g)) :
    Continuous fun x : X ↦ finAvgOn A base (fun g ↦ F g x) := by
  change Continuous fun x : X ↦ (Fintype.card ((p : A) → G p.1) : ℝ)⁻¹ *
    ∑ gA : (p : A) → G p.1, F (fun p ↦ if hp : p ∈ A then gA ⟨p, hp⟩ else base p) x
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ hF _)

private lemma integrable_finAvgOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → Type*} [∀ p, Fintype (G p)] (A : Finset ℕ) (base : ∀ p, G p)
    {F : (∀ p, G p) → X → ℝ} (hF : ∀ g, Integrable (F g) μ) :
    Integrable (fun x : X ↦ finAvgOn A base (fun g ↦ F g x)) μ := by
  change Integrable (fun x : X ↦ (Fintype.card ((p : A) → G p.1) : ℝ)⁻¹ *
    ∑ gA : (p : A) → G p.1, F (fun p ↦ if hp : p ∈ A then gA ⟨p, hp⟩ else base p) x) μ
  exact (integrable_finsetSum Finset.univ fun _ _ ↦ hF _).const_mul _

private lemma integral_finAvgOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → Type*} [∀ p, Fintype (G p)] (A : Finset ℕ) (base : ∀ p, G p)
    {F : (∀ p, G p) → X → ℝ} (hF : ∀ g, Integrable (F g) μ) :
    (∫ x : X, finAvgOn A base (fun g ↦ F g x) ∂μ) =
      finAvgOn A base (fun g ↦ ∫ x : X, F g x ∂μ) := by
  change (∫ x : X, (Fintype.card ((p : A) → G p.1) : ℝ)⁻¹ *
      ∑ gA : (p : A) → G p.1, F (fun p ↦ if hp : p ∈ A then gA ⟨p, hp⟩ else base p) x ∂μ) =
    (Fintype.card ((p : A) → G p.1) : ℝ)⁻¹ *
      ∑ gA : (p : A) → G p.1, ∫ x : X, F (fun p ↦ if hp : p ∈ A then gA ⟨p, hp⟩ else base p) x ∂μ
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ hF _]

private lemma blockContFunc_iwBump_add {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {R : ℝ} (hR : 0 < R) {f₁ f₂ : (Fin d → ℤ) → ℂ}
    (hf₁ : (Function.support f₁).Finite) (hf₂ : (Function.support f₂).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) :
    blockContFunc ps S (iwBump d R) (f₁ + f₂) g₀ g x =
      blockContFunc ps S (iwBump d R) f₁ g₀ g x +
        blockContFunc ps S (iwBump d R) f₂ g₀ g x := by
  classical
  have hf12 : (Function.support (f₁ + f₂)).Finite :=
    (hf₁.union hf₂).subset (Function.support_add f₁ f₂)
  let U : Finset (Fin d → ℤ) := hf₁.toFinset ∪ hf₂.toFinset
  have hres_sum : ∀ (S' : Finset ℕ) (h : (Fin d → ℤ) → ℂ) (hh : (Function.support h).Finite),
      hh.toFinset ⊆ U →
      resContFunc ps S' (iwBump d R) h g₀ g x =
        ((ps.blockMod S' : ℂ) ^ d) * ∑ y ∈ U,
          Set.indicator {z | matchesBlock ps S' g₀ g z} h y *
            iwKernel d R (fun i ↦ x i - (y i : ℝ)) := by
    intro S' h hh hsub
    rw [resContFunc_iwBump_eq_sum ps S' hR hh g₀ g x]
    congr 1
    refine Finset.sum_subset hsub fun y _ hy ↦ ?_
    have h0 : h y = 0 := by
      by_contra hne; exact hy (hh.mem_toFinset.mpr hne)
    simp [Set.indicator, h0]
  have hsub12 : hf12.toFinset ⊆ U := fun y hy ↦ by
    have hmem := Function.support_add f₁ f₂ (hf12.mem_toFinset.mp hy)
    rcases hmem with h1 | h2
    · exact Finset.mem_union_left _ (hf₁.mem_toFinset.mpr h1)
    · exact Finset.mem_union_right _ (hf₂.mem_toFinset.mpr h2)
  change ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
      resContFunc ps S' (iwBump d R) (f₁ + f₂) g₀ g x =
    (∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
      resContFunc ps S' (iwBump d R) f₁ g₀ g x) +
    ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
      resContFunc ps S' (iwBump d R) f₂ g₀ g x
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [hres_sum S' (f₁ + f₂) hf12 hsub12, hres_sum S' f₁ hf₁ Finset.subset_union_left,
    hres_sum S' f₂ hf₂ Finset.subset_union_right, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : matchesBlock ps S' g₀ g y <;> simp [Set.indicator, hy, add_mul]

private lemma sqrt_weighted_sum_sq_add_le {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (u v : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, w i * ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * ‖u i‖ ^ 2) + Real.sqrt (∑ i ∈ s, w i * ‖v i‖ ^ 2) := by
  have hnn_u : 0 ≤ ∑ i ∈ s, w i * ‖u i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hnn_v : 0 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs : ∑ i ∈ s, (Real.sqrt (w i) * ‖u i‖) * (Real.sqrt (w i) * ‖v i‖) ≤
      Real.sqrt (∑ i ∈ s, w i * ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, w i * ‖v i‖ ^ 2) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ Real.sqrt (w i) * ‖u i‖)
      (fun i ↦ Real.sqrt (w i) * ‖v i‖)
    have hsq_eq : ∀ f : ι → ℂ,
        ∑ i ∈ s, (Real.sqrt (w i) * ‖f i‖) ^ 2 = ∑ i ∈ s, w i * ‖f i‖ ^ 2 := fun f ↦
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [hsq_eq u, hsq_eq v] at h1
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hnn_u, Real.sq_sqrt hnn_v]
  have htri : ∑ i ∈ s, w i * ‖u i + v i‖ ^ 2 ≤
      (∑ i ∈ s, w i * ‖u i‖ ^ 2) + (∑ i ∈ s, w i * ‖v i‖ ^ 2) +
        2 * ∑ i ∈ s, (Real.sqrt (w i) * ‖u i‖) * (Real.sqrt (w i) * ‖v i‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hnm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2) (hw i hi)
    have hprod : 2 * (Real.sqrt (w i) * ‖u i‖ * (Real.sqrt (w i) * ‖v i‖)) =
        w i * (2 * ‖u i‖ * ‖v i‖) := by
      linear_combination (2 * ‖u i‖ * ‖v i‖) * Real.mul_self_sqrt (hw i hi)
    rw [hprod]; linarith [add_sq ‖u i‖ ‖v i‖]
  linarith

private lemma sum_A_sum_B_union_eq_choose {P : Finset ℕ} {k j : ℕ} (hj : j ≤ k)
    (F : Finset ℕ → ℝ) :
    ∑ A ∈ P.powersetCard j, ∑ B ∈ (P \ A).powersetCard (k - j), F (A ∪ B) =
      (Nat.choose k j : ℝ) * ∑ S ∈ P.powersetCard k, F S := by
  classical
  have hinner : ∀ A ∈ P.powersetCard j,
      ∑ B ∈ (P \ A).powersetCard (k - j), F (A ∪ B) =
        ∑ S ∈ P.powersetCard k, if A ⊆ S then F S else 0 := by
    intro A hA
    obtain ⟨hAP, hAcard⟩ := Finset.mem_powersetCard.mp hA
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun B _ ↦ A ∪ B) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro B hB
      obtain ⟨hBs, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hdisj : Disjoint A B := Finset.disjoint_sdiff.mono_right hBs
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hAP (hBs.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
    · intro B₁ h₁ B₂ h₂ hEq
      have hd₁ : Disjoint A B₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp h₁).1
      have hd₂ : Disjoint A B₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp h₂).1
      rw [← Finset.union_sdiff_cancel_left hd₁, hEq, Finset.union_sdiff_cancel_left hd₂]
    · intro S hS
      obtain ⟨hSk, hAS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hSk
      refine ⟨S \ A, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSP le_rfl, ?_⟩,
        Finset.union_sdiff_of_subset hAS⟩
      rw [Finset.card_sdiff_of_subset hAS, hScard, hAcard]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (P.powersetCard j).filter (fun A ↦ A ⊆ S) = S.powersetCard j := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hcard⟩, hAS⟩ ↦ ⟨hAS, hcard⟩, fun ⟨hAS, hcard⟩ ↦ ⟨⟨hAS.trans hSP, hcard⟩, hAS⟩⟩
  rw [hfilt, Finset.card_powersetCard, hScard]

private lemma sum_A_finAvg_integral_sq_le {d : ℕ} (ps : PrimeGrid)
    {R : ℝ} (hR : 0 < R) {k j : ℕ} (hj : j ≤ k)
    (hR_mod : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (base : ∀ p, PrimeRes d ps p) :
    ∑ A ∈ ps.P.powersetCard j,
      finAvg (fun g₀ : BaseRes d ps ↦
        finAvgOn A base (fun gA ↦
          ∫ x : Fin d → ℝ,
            ∑ B ∈ (ps.P \ A).powersetCard (k - j),
              finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2))) ≤
      (Nat.choose k j : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ ^ 2 := by
  classical
  -- Step 1: Swap `∫ x`, `∑ B`, and `finAvgOn B`, then merge `finAvgOn A` and `finAvgOn B`.
  have hsingle : ∀ S ∈ ps.P.powersetCard k,
      HasSum (fun n : Fin d → ℤ ↦
          ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2)
        (finAvg fun g₀ : BaseRes d ps ↦
          finAvgOn ps.P base fun g ↦
            ∫ x : Fin d → ℝ, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) := by
    intro S hS
    obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hRU : ((1 : ℕ) : ℝ) * (2 * R) ≤
        1 / (2 * (ps.blockMod (Finset.univ.biUnion (fun _ : Fin 1 ↦ S)) : ℝ)) := by
      have hbi : Finset.univ.biUnion (fun _ : Fin 1 ↦ S) = S := by ext p; simp
      have hQpos : (0 : ℝ) < (ps.blockMod S : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos hSP)
      rw [hbi, Nat.cast_one, one_mul, le_div_iff₀ (by positivity)]
      linarith [hR_mod S hSP (by omega)]
    have htr := tsum_prod_discMult_blockFreqs_eq_avg_integral (r := 1) le_rfl ps
      (S := fun _ : Fin 1 ↦ S) (fun _ ↦ hSP) (R := 2 * R) (B := 1) (by positivity) hRU
      (m := fun _ ↦ iwBump d R) (fun _ ↦ (continuous_iwBump d R).aestronglyMeasurable)
      (fun _ ξ ↦ norm_iwBump_le_one d R ξ) (fun _ ξ hξ ↦ iwBump_eq_zero hR hξ) hf base
    simpa only [Fin.prod_univ_one] using htr.2
  have hmerge : ∀ A ∈ ps.P.powersetCard j,
      finAvg (fun g₀ : BaseRes d ps ↦
        finAvgOn A base (fun gA ↦
          ∫ x : Fin d → ℝ,
            ∑ B ∈ (ps.P \ A).powersetCard (k - j),
              finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2))) =
      ∑ B ∈ (ps.P \ A).powersetCard (k - j),
        finAvg (fun g₀ : BaseRes d ps ↦
          finAvgOn ps.P base (fun g ↦
            ∫ x : Fin d → ℝ, ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) := by
    intro A hA
    obtain ⟨hAP, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have hswap_int : ∀ (g₀ : BaseRes d ps) (gA : ∀ p, PrimeRes d ps p),
        (∫ x : Fin d → ℝ,
          ∑ B ∈ (ps.P \ A).powersetCard (k - j),
            finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) =
        ∑ B ∈ (ps.P \ A).powersetCard (k - j),
          finAvgOn B gA (fun g ↦
            ∫ x : Fin d → ℝ, ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) := by
      intro g₀ gA
      have hint1 : ∀ B ∈ (ps.P \ A).powersetCard (k - j), ∀ g : ∀ p, PrimeRes d ps p,
          Integrable (fun x : Fin d → ℝ ↦
            ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) volume := fun B _ g ↦ by
        simpa using integrable_pow_sum_blockContFunc_iwBump ps {A ∪ B} hR hf g₀ g (r := 1) le_rfl
      rw [integral_finsetSum _ fun B hB ↦ integrable_finAvgOn B gA (hint1 B hB)]
      exact Finset.sum_congr rfl fun B hB ↦ integral_finAvgOn B gA (hint1 B hB)
    simp_rw [hswap_int, finAvgOn_sum, finAvg_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨hBs, _⟩ := Finset.mem_powersetCard.mp hB
    have hAB : Disjoint A B := Finset.disjoint_sdiff.mono_right hBs
    have hUP : A ∪ B ⊆ ps.P := Finset.union_subset hAP (hBs.trans Finset.sdiff_subset)
    refine congrArg finAvg (funext fun g₀ ↦ ?_)
    rw [← finAvgOn_union hAB]
    have hdisjP : Disjoint (A ∪ B) (ps.P \ (A ∪ B)) := Finset.disjoint_sdiff
    have hunionP : (A ∪ B) ∪ (ps.P \ (A ∪ B)) = ps.P := Finset.union_sdiff_of_subset hUP
    conv_rhs => rw [← hunionP, finAvgOn_union hdisjP]
    refine congrArg (finAvgOn (A ∪ B) base) (funext fun g ↦ ?_)
    refine (finAvgOn_of_disjoint_dep hdisjP.symm g (S := A ∪ B)
      (f := fun g' ↦ ∫ x : Fin d → ℝ, ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g' x‖ ^ 2)
      fun g₁ g₂ hEq ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [blockContFunc_dep ps (A ∪ B) (iwBump d R) f g₀ hEq x])).symm
  rw [Finset.sum_congr rfl hmerge, sum_A_sum_B_union_eq_choose hj (F := fun S ↦
    finAvg fun g₀ ↦ finAvgOn ps.P base fun g ↦
      ∫ x : Fin d → ℝ, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2)]
  have hsum_eq :
      (∑ S ∈ ps.P.powersetCard k, finAvg fun g₀ ↦ finAvgOn ps.P base fun g ↦
          ∫ x : Fin d → ℝ, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) =
      ∑' n : Fin d → ℤ, ∑ S ∈ ps.P.powersetCard k,
        ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2 :=
    (hasSum_sum fun S (hS : S ∈ ps.P.powersetCard k) ↦ hsingle S hS).tsum_eq.symm
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let M : ℕ := Fintype.card {S : Finset ℕ // S ∈ ps.P.powersetCard k}
  let eS : Fin M ≃ {S : Finset ℕ // S ∈ ps.P.powersetCard k} := (Fintype.equivFin _).symm
  let mFam : Fin M → (Fin d → ℝ) → ℂ := fun idx ↦
    multiFreqMult (blockFreqs d ps (eS idx).1) (iwBump d R)
  have hm_meas : ∀ idx : Fin M, AEStronglyMeasurable (mFam idx) (volume.restrict (unitCube d)) := by
    intro idx
    have hSP : (eS idx).1 ⊆ ps.P := (Finset.mem_powersetCard.mp (eS idx).2).1
    have hQ1 : (1 : ℝ) ≤ (ps.blockMod ∅ : ℝ) := by
      exact_mod_cast ps.blockMod_pos (Finset.empty_subset _)
    have h16R : 16 * R ≤ 1 := by nlinarith [hR_mod ∅ (Finset.empty_subset _) (by simp)]
    refine aestronglyMeasurable_multiFreqMult_unitCube (blockFreqs d ps (eS idx).1)
      (fun θ hθ i ↦ by
        obtain ⟨h0, hlt, _⟩ :=
          (mem_unitFracSet (ps.blockMod_pos hSP)).mp (Finset.mem_filter.mp hθ).1 i
        exact ⟨h0, hlt⟩)
      (continuous_iwBump d R) fun ξ ⟨i, hi⟩ ↦ iwBump_eq_zero hR ⟨i, by linarith⟩
  have hm_bdd : ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
      ∑ idx : Fin M, ‖mFam idx ξ‖ ^ 2 ≤ ((1 : ℝ≥0) : ℝ) ^ 2 := ae_of_all _ fun ξ ↦ by
    have hrew : ∑ idx : Fin M, ‖mFam idx ξ‖ ^ 2 =
        ∑ S ∈ ps.P.powersetCard k, ‖multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ‖ ^ 2 := by
      rw [eS.sum_comp (fun S : {S // S ∈ ps.P.powersetCard k} ↦
        ‖multiFreqMult (blockFreqs d ps S.1) (iwBump d R) ξ‖ ^ 2)]
      exact Finset.sum_coe_sort (ps.P.powersetCard k)
        (fun S ↦ ‖multiFreqMult (blockFreqs d ps S) (iwBump d R) ξ‖ ^ 2)
    rw [hrew, NNReal.coe_one, one_pow]
    exact sum_sq_norm_multiFreqMult_blockFreqs_iwBump_le_one ps hR hR_mod ξ
  have hplanch := eLpNorm_discMult_vec_two_le (B := 1) hm_meas hm_bdd hf
  rw [ENNReal.coe_one, one_mul, eLpNorm_count_eq_tsum_rpow _ (by simp) (by simp),
    eLpNorm_count_eq_tsum_rpow _ (by simp) (by simp)] at hplanch
  simp only [ENNReal.toReal_ofNat] at hplanch
  have hpow2 := ENNReal.rpow_le_rpow hplanch (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow2; norm_num at hpow2
  have hsumm_lhs : Summable fun n : Fin d → ℤ ↦ ∑ S ∈ ps.P.powersetCard k,
      ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2 :=
    (hasSum_sum fun S (hS : S ∈ ps.P.powersetCard k) ↦ hsingle S hS).summable
  have hsumm_rhs : Summable fun n : Fin d → ℤ ↦ ‖f n‖ ^ 2 :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
      have h0 : f n = 0 := by by_contra hne; exact hn (hf.mem_toFinset.mpr hne)
      simp [h0]
  have hL : ∑' n : Fin d → ℤ,
      ‖Real.sqrt (∑ idx : Fin M, ‖discMult (mFam idx) f n‖ ^ 2)‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (∑' n : Fin d → ℤ, ∑ S ∈ ps.P.powersetCard k,
        ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsumm_lhs]
    refine tsum_congr fun n ↦ ?_
    have hsum_idx : ∑ idx : Fin M, ‖discMult (mFam idx) f n‖ ^ 2 =
        ∑ S ∈ ps.P.powersetCard k,
          ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2 := by
      rw [eS.sum_comp (fun S : {S // S ∈ ps.P.powersetCard k} ↦
        ‖discMult (multiFreqMult (blockFreqs d ps S.1) (iwBump d R)) f n‖ ^ 2)]
      exact Finset.sum_coe_sort (ps.P.powersetCard k)
        (fun S ↦ ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2)
    rw [hsum_idx, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hR' : ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (∑' n : Fin d → ℤ, ‖f n‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_rhs]
    exact tsum_congr fun n ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hL, hR'] at hpow2
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hpow2

private lemma integrable_pow_sum_finAvgOn_blockContFunc_iwBump {d : ℕ} (ps : PrimeGrid)
    {R : ℝ} (hR : 0 < R) {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (gA : ∀ p, PrimeRes d ps p) (A : Finset ℕ) (n : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun x : Fin d → ℝ ↦
      (∑ B ∈ (ps.P \ A).powersetCard n,
        finAvgOn B gA (fun g ↦
          ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) ^ m) volume := by
  classical
  let ℬ := (ps.P \ A).powersetCard n
  have hdom_pt : ∀ x : Fin d → ℝ,
      (∑ B ∈ ℬ, finAvgOn B gA (fun g ↦
          ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) ^ m ≤
        finAvgOn (ps.P \ A) gA (fun g ↦
          (∑ B ∈ ℬ, ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) ^ m) := by
    intro x
    have havg_eq : ∀ B ∈ ℬ,
        finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) =
        finAvgOn (ps.P \ A) gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) := by
      intro B hB
      have hBs : B ⊆ ps.P \ A := (Finset.mem_powersetCard.mp hB).1
      have hdisj : Disjoint B ((ps.P \ A) \ B) := Finset.disjoint_sdiff
      have hunion : B ∪ ((ps.P \ A) \ B) = ps.P \ A := Finset.union_sdiff_of_subset hBs
      conv_rhs => rw [← hunion, finAvgOn_union hdisj]
      refine congrArg (finAvgOn B gA) (funext fun g ↦ ?_)
      have hdisjAB : Disjoint ((ps.P \ A) \ B) (A ∪ B) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨hpPA, hpnotB⟩ := Finset.mem_sdiff.mp hp1
        rcases Finset.mem_union.mp hp2 with hpA | hpB
        · exact (Finset.mem_sdiff.mp hpPA).2 hpA
        · exact hpnotB hpB
      refine (finAvgOn_of_disjoint_dep hdisjAB g (S := A ∪ B)
        (f := fun g' ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g' x‖ ^ 2)
        fun g₁ g₂ hEq ↦ by rw [blockContFunc_dep ps (A ∪ B) (iwBump d R) f g₀ hEq x]).symm
    rw [Finset.sum_congr rfl havg_eq, ← finAvgOn_sum]
    exact finAvg_pow_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) m
  have hdom_int : Integrable (fun x : Fin d → ℝ ↦
      finAvgOn (ps.P \ A) gA (fun g ↦
        (∑ B ∈ ℬ, ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) ^ m)) volume := by
    refine integrable_finAvgOn (ps.P \ A) gA fun g ↦ ?_
    let T : Finset (Finset ℕ) := ℬ.image (fun B ↦ A ∪ B)
    have hT_eq : ∀ x : Fin d → ℝ,
        ∑ B ∈ ℬ, ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2 =
        ∑ S ∈ T, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2 := fun x ↦ by
      symm
      refine Finset.sum_image fun B₁ h₁ B₂ h₂ hEq ↦ ?_
      have hd₁ : Disjoint A B₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp h₁).1
      have hd₂ : Disjoint A B₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp h₂).1
      rw [← Finset.union_sdiff_cancel_left hd₁, hEq, Finset.union_sdiff_cancel_left hd₂]
    simp_rw [hT_eq]
    exact integrable_pow_sum_blockContFunc_iwBump ps T hR hf g₀ g hm
  have hcont : Continuous fun x : Fin d → ℝ ↦
      (∑ B ∈ ℬ, finAvgOn B gA (fun g ↦
        ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) ^ m :=
    (continuous_finsetSum ℬ fun B _ ↦ continuous_finAvgOn B gA fun g ↦
      (blockContFunc_iwBump_regularity ps (A ∪ B) hR hf g₀ g).1.norm.pow 2).pow m
  refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun B _ ↦
    finAvgOn_nonneg B gA fun _ ↦ sq_nonneg _) m)]
  exact hdom_pt x

/-! ### 4. Layerwise Marcinkiewicz + U-Statistic Decoupling -/

private lemma layer_j_marcinkiewicz_bound (d : ℕ) {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) (hj : j ≤ k)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖iwKernel1D y‖ ≤ K)
    (ps : PrimeGrid) {R : ℝ} (hR : 0 < R)
    (hR_mod : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (base : ∀ p, PrimeRes d ps p) :
    finAvg (fun g₀ : BaseRes d ps ↦
      ∑ A ∈ ps.P.powersetCard j,
        finAvgOn A base (fun gA ↦
          ∫ x : Fin d → ℝ,
            (∑ B ∈ (ps.P \ A).powersetCard (k - j),
              finAvgOn B gA (fun g ↦
                ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) ^ r)) ≤
      (let M₂ : ℝ := Real.sqrt (Nat.choose k j : ℝ)
       let M_inf : ℝ := Real.sqrt ((4 : ℝ) ^ k * (512 * K ^ 2) ^ d)
       if r = 1 then M₂ ^ 2 else
         4 * M₂ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)) * (2 * M_inf) ^ (2 * r - 2)) *
        ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) := by
  classical
  let M₂ : ℝ := Real.sqrt (Nat.choose k j : ℝ)
  let M_inf : ℝ := Real.sqrt ((4 : ℝ) ^ k * (512 * K ^ 2) ^ d)
  let C_m : ℝ := if r = 1 then M₂ ^ 2 else
    4 * M₂ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)) * (2 * M_inf) ^ (2 * r - 2)
  have hM₂0 : 0 ≤ M₂ := Real.sqrt_nonneg _
  have hMinf_pos : 0 < M_inf := Real.sqrt_pos.mpr (by positivity)
  have hCm_nn : 0 ≤ C_m := by
    dsimp only [C_m]
    split_ifs with hr1
    · positivity
    · have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      have : 0 < 2 * (r : ℝ) - 2 := by linarith
      positivity
  -- Handle `f = 0` separately so `hf.toFinset` is nonempty below.
  by_cases hfne : hf.toFinset.Nonempty
  · let α : Type := {y : Fin d → ℤ // y ∈ hf.toFinset}
    have hα_ne : Nonempty α := ⟨⟨hfne.choose, hfne.choose_spec⟩⟩
    let extF : (α → ℂ) → (Fin d → ℤ) → ℂ := fun h y ↦
      if hy : y ∈ hf.toFinset then h ⟨y, hy⟩ else 0
    have hext_fin : ∀ h : α → ℂ, (Function.support (extF h)).Finite := fun h ↦
      hf.toFinset.finite_toSet.subset fun y hy ↦ by
        rw [Function.mem_support] at hy
        by_contra hnm; refine hy ?_; dsimp only [extF]
        split_ifs with hmem
        · exact absurd (Finset.mem_coe.mpr hmem) hnm
        · rfl
    have hext_add : ∀ h₁ h₂ : α → ℂ, extF (h₁ + h₂) = extF h₁ + extF h₂ := fun h₁ h₂ ↦ by
      funext y; dsimp only [extF, Pi.add_apply]; split_ifs <;> simp
    have hext_tsum_pos : ∀ {m : ℕ}, 1 ≤ m → ∀ h : α → ℂ,
        (∑' y : Fin d → ℤ, ‖extF h y‖ ^ m) = ∑' a : α, ‖h a‖ ^ m := by
      intro m hm h
      have hmn : m ≠ 0 := by omega
      rw [tsum_eq_sum (s := hf.toFinset) fun y hy ↦ by
            dsimp only [extF]; split_ifs; simp [zero_pow hmn],
        tsum_fintype, ← Finset.sum_coe_sort hf.toFinset]
      exact Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [extF]; split_ifs with hmem
        · rfl
        · exact absurd a.2 hmem
    let Idx : Type := Σ A : {A : Finset ℕ // A ∈ ps.P.powersetCard j},
      BaseRes d ps × ((p : A.1) → PrimeRes d ps p.1)
    let M : ℕ := Fintype.card Idx
    let eIdx : Fin M ≃ Idx := (Fintype.equivFin Idx).symm
    let wIdx : Fin M → ℝ := fun idx ↦
      let A := (eIdx idx).1.1
      (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * (Fintype.card ((p : A) → PrimeRes d ps p.1) : ℝ)⁻¹
    have hwIdx_nn : ∀ idx : Fin M, 0 ≤ wIdx idx := fun _ ↦ by positivity
    let μ : Measure (Fin M × (Fin d → ℝ)) :=
      Measure.sum fun idx : Fin M ↦
        Measure.map (Prod.mk idx) (ENNReal.ofReal (wIdx idx) • (volume : Measure (Fin d → ℝ)))
    let gOf : Fin M → ∀ p, PrimeRes d ps p := fun idx p ↦
      if h : p ∈ (eIdx idx).1.1 then (eIdx idx).2.2 ⟨p, h⟩ else base p
    let opS : (α → ℂ) → Fin M × (Fin d → ℝ) → ℝ := fun h ω ↦
      let A := (eIdx ω.1).1.1
      let g₀ := (eIdx ω.1).2.1
      let gA := gOf ω.1
      Real.sqrt (∑ B ∈ (ps.P \ A).powersetCard (k - j),
        finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) (extF h) g₀ g ω.2‖ ^ 2))
    have hnn : ∀ h ω, 0 ≤ opS h ω := fun _ _ ↦ Real.sqrt_nonneg _
    have hmeas : ∀ h : α → ℂ, (Function.support h).Finite → AEMeasurable (opS h) μ := by
      intro h _
      have hcont : Continuous (opS h) := by
        refine continuous_prod_of_discrete_left.mpr fun idx ↦ ?_
        let A := (eIdx idx).1.1
        let g₀ := (eIdx idx).2.1
        refine Continuous.sqrt (continuous_finsetSum ((ps.P \ A).powersetCard (k - j)) fun B _ ↦ ?_)
        exact continuous_finAvgOn B (gOf idx) fun g ↦
          (blockContFunc_iwBump_regularity ps (A ∪ B) hR (hext_fin h) g₀ g).1.norm.pow 2
      exact hcont.measurable.aemeasurable
    have hsub : ∀ h₁ h₂ ω, opS (h₁ + h₂) ω ≤ opS h₁ ω + opS h₂ ω := by
      intro h₁ h₂ ⟨idx, x⟩
      let A := (eIdx idx).1.1
      let g₀ := (eIdx idx).2.1
      let gA := gOf idx
      let ℬ := (ps.P \ A).powersetCard (k - j)
      let idxT : Type := Σ B : {B : Finset ℕ // B ∈ ℬ}, (p : B.1) → PrimeRes d ps p.1
      let wt : idxT → ℝ := fun t ↦ (Fintype.card ((p : t.1.1) → PrimeRes d ps p.1) : ℝ)⁻¹
      let gT : idxT → ∀ p, PrimeRes d ps p := fun t p ↦
        if hp : p ∈ t.1.1 then t.2 ⟨p, hp⟩ else gA p
      let val : (α → ℂ) → idxT → ℂ := fun h t ↦
        blockContFunc ps (A ∪ t.1.1) (iwBump d R) (extF h) g₀ (gT t) x
      have hrew : ∀ h : α → ℂ,
          opS h (idx, x) = Real.sqrt (∑ t : idxT, wt t * ‖val h t‖ ^ 2) := fun h ↦ by
        dsimp only [opS]; congr 1
        rw [Fintype.sum_sigma, ← Finset.sum_coe_sort ℬ]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        change (Fintype.card ((p : B.1) → PrimeRes d ps p.1) : ℝ)⁻¹ *
            ∑ gB : (p : B.1) → PrimeRes d ps p.1,
              ‖blockContFunc ps (A ∪ B.1) (iwBump d R) (extF h) g₀
                (fun p ↦ if hp : p ∈ B.1 then gB ⟨p, hp⟩ else gA p) x‖ ^ 2 = _
        rw [Finset.mul_sum]
      rw [hrew (h₁ + h₂), hrew h₁, hrew h₂]
      have hval_add : ∀ t : idxT, val (h₁ + h₂) t = val h₁ t + val h₂ t := fun t ↦ by
        dsimp only [val]
        rw [hext_add, blockContFunc_iwBump_add ps _ hR (hext_fin h₁) (hext_fin h₂)]
      simp_rw [hval_add]
      exact sqrt_weighted_sum_sq_add_le Finset.univ (fun t _ ↦ by dsimp only [wt]; positivity)
        (val h₁) (val h₂)
    -- Helper evaluating `∫⁻ ω, ENNReal.ofReal (opS h ω ^ (2 * m)) ∂μ` for any `m ≥ 1`.
    have hlint_eval : ∀ (h : α → ℂ) {m : ℕ} (hm : 1 ≤ m),
        ∫⁻ ω, ENNReal.ofReal (opS h ω ^ (2 * m)) ∂μ =
          ENNReal.ofReal (finAvg fun g₀ : BaseRes d ps ↦
            ∑ A ∈ ps.P.powersetCard j,
              finAvgOn A base (fun gA ↦
                ∫ x : Fin d → ℝ,
                  (∑ B ∈ (ps.P \ A).powersetCard (k - j),
                    finAvgOn B gA (fun g ↦
                      ‖blockContFunc ps (A ∪ B) (iwBump d R) (extF h) g₀ g x‖ ^ 2)) ^ m)) := by
      intro h m hm
      have hinner_int : ∀ idx : Fin M,
          Integrable (fun x : Fin d → ℝ ↦ opS h (idx, x) ^ (2 * m)) volume := by
        intro idx
        have hsq_eq : ∀ x : Fin d → ℝ,
            opS h (idx, x) ^ (2 * m) =
              (∑ B ∈ (ps.P \ (eIdx idx).1.1).powersetCard (k - j),
                finAvgOn B (gOf idx) (fun g ↦
                  ‖blockContFunc ps ((eIdx idx).1.1 ∪ B) (iwBump d R) (extF h)
                    (eIdx idx).2.1 g x‖ ^ 2)) ^ m := fun x ↦ by
          rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun B _ ↦
            finAvgOn_nonneg B (gOf idx) fun _ ↦ sq_nonneg _)]
        simp_rw [hsq_eq]
        exact integrable_pow_sum_finAvgOn_blockContFunc_iwBump ps hR (hext_fin h)
          (eIdx idx).2.1 (gOf idx) (eIdx idx).1.1 (k - j) hm
      rw [lintegral_sum_measure, tsum_fintype]
      have hterm_idx : ∀ idx : Fin M,
          ∫⁻ ω, ENNReal.ofReal (opS h ω ^ (2 * m))
              ∂(Measure.map (Prod.mk idx) (ENNReal.ofReal (wIdx idx) • volume)) =
            ENNReal.ofReal (wIdx idx * ∫ x : Fin d → ℝ,
              (∑ B ∈ (ps.P \ (eIdx idx).1.1).powersetCard (k - j),
                finAvgOn B (gOf idx) (fun g ↦
                  ‖blockContFunc ps ((eIdx idx).1.1 ∪ B) (iwBump d R) (extF h)
                    (eIdx idx).2.1 g x‖ ^ 2)) ^ m) := by
        intro idx
        rw [(measurableEmbedding_prodMk_left idx).lintegral_map, lintegral_smul_measure,
          smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal (hinner_int idx)
            (ae_of_all _ fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _),
          ← ENNReal.ofReal_mul (hwIdx_nn idx)]
        congr 2
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun B _ ↦
          finAvgOn_nonneg B _ fun _ ↦ sq_nonneg _)]
      simp_rw [hterm_idx]
      rw [← ENNReal.ofReal_sum_of_nonneg fun idx _ ↦ mul_nonneg (hwIdx_nn idx)
        (integral_nonneg fun _ ↦ pow_nonneg (Finset.sum_nonneg fun B _ ↦
          finAvgOn_nonneg B _ fun _ ↦ sq_nonneg _) _)]
      congr 1
      let body (A : Finset ℕ) (g₀ : BaseRes d ps) (gA : (q : A) → PrimeRes d ps q.1) : ℝ :=
        ∫ x : Fin d → ℝ,
          (∑ B ∈ (ps.P \ A).powersetCard (k - j),
            finAvgOn B (fun q ↦ if hq : q ∈ A then gA ⟨q, hq⟩ else base q)
              (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) (extF h) g₀ g x‖ ^ 2)) ^ m
      rw [eIdx.sum_comp fun p : Idx ↦
        ((Fintype.card (BaseRes d ps) : ℝ)⁻¹ *
          (Fintype.card ((q : p.1.1) → PrimeRes d ps q.1) : ℝ)⁻¹) * body p.1.1 p.2.1 p.2.2,
        Fintype.sum_sigma]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      change (∑ g₀ : BaseRes d ps, ∑ A : {A // A ∈ ps.P.powersetCard j},
          ∑ gA : (q : A.1) → PrimeRes d ps q.1,
            ((Fintype.card (BaseRes d ps) : ℝ)⁻¹ *
              (Fintype.card ((q : A.1) → PrimeRes d ps q.1) : ℝ)⁻¹) * body A.1 g₀ gA) =
        (Fintype.card (BaseRes d ps) : ℝ)⁻¹ *
          ∑ g₀ : BaseRes d ps, ∑ A ∈ ps.P.powersetCard j,
            (Fintype.card ((q : A) → PrimeRes d ps q.1) : ℝ)⁻¹ *
              ∑ gA : (q : A) → PrimeRes d ps q.1, body A g₀ gA
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (ps.P.powersetCard j)]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun gA _ ↦ by ring
    -- Verify `L²` and `L^∞` bounds for `opS`.
    have hL2 : ∀ h : α → ℂ, (Function.support h).Finite →
        ∫⁻ ω, ENNReal.ofReal (opS h ω ^ 2) ∂μ ≤
          ENNReal.ofReal (M₂ ^ 2 * ∑' a : α, ‖h a‖ ^ 2) := by
      intro h _
      have h1 := hlint_eval h (m := 1) le_rfl
      simp only [mul_one, pow_one] at h1
      rw [h1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.sq_sqrt (Nat.cast_nonneg _), ← hext_tsum_pos (m := 2) (by omega) h, finAvg_sum]
      exact sum_A_finAvg_integral_sq_le ps hR hj hR_mod (hext_fin h) base
    have hLinf : ∀ h : α → ℂ, (Function.support h).Finite →
        ∀ B : ℝ, (∀ a : α, ‖h a‖ ≤ B) → ∀ ω, opS h ω ≤ M_inf * B := by
      intro h _ B hB ⟨idx, x⟩
      obtain ⟨a₀⟩ := hα_ne
      have hB0 : 0 ≤ B := (norm_nonneg (h a₀)).trans (hB a₀)
      have hextB : ∀ y : Fin d → ℤ, ‖extF h y‖ ≤ B := fun y ↦ by
        dsimp only [extF]
        split_ifs with hy
        · exact hB ⟨y, hy⟩
        · rwa [norm_zero]
      have hA_mem := Finset.mem_powersetCard.mp (eIdx idx).1.2
      have hsq := sum_B_finAvgOn_sq_le_of_bdd hK ps hR hj hR_mod
        hA_mem.1 hA_mem.2 (hext_fin h) hB0 hextB (eIdx idx).2.1 (gOf idx) x
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hMinf_pos.le hB0, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq
    let h₀ : α → ℂ := fun a ↦ f a.1
    have hext_h₀ : extF h₀ = f := by
      funext y; dsimp only [extF, h₀]
      split_ifs with hy
      · rfl
      · symm; by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
    have hmarc := marcinkiewicz_two_inf_even (μ := μ) hr hM₂0 hMinf_pos opS hnn hmeas hsub
      hL2 hLinf (f := h₀) (Set.toFinite _)
    rw [hlint_eval h₀ hr, hext_h₀, ← hext_tsum_pos (m := 2 * r) (by omega) h₀, hext_h₀] at hmarc
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCm_nn (tsum_nonneg fun _ ↦
      pow_nonneg (norm_nonneg _) _))).mp hmarc
  · -- Empty support: `f = 0`, LHS = 0 ≤ RHS.
    have hf0 : f = 0 := by
      funext y; by_contra hne
      exact hfne ⟨y, hf.mem_toFinset.mpr hne⟩
    have hzero : ∀ (S : Finset ℕ) (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ),
        blockContFunc ps S (iwBump d R) f g₀ g x = 0 := fun S g₀ g x ↦ by
      change ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
          resContFunc ps S' (iwBump d R) f g₀ g x = 0
      refine Finset.sum_eq_zero fun S' _ ↦ ?_
      rw [resContFunc_iwBump_eq_sum ps S' hR hf g₀ g x]
      have hsum0 : (∑ y ∈ hf.toFinset, Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
          iwKernel d R (fun i ↦ x i - (y i : ℝ))) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [Set.indicator, hf0]
      rw [hsum0, mul_zero, mul_zero]
    have hlhs0 :
        finAvg (fun g₀ : BaseRes d ps ↦
          ∑ A ∈ ps.P.powersetCard j,
            finAvgOn A base (fun gA ↦
              ∫ x : Fin d → ℝ,
                (∑ B ∈ (ps.P \ A).powersetCard (k - j),
                  finAvgOn B gA (fun g ↦
                    ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) ^ r)) = 0 := by
      simp [hzero, zero_pow (by omega : r ≠ 0), finAvgOn_const, finAvg_const]
    rw [hlhs0]
    exact mul_nonneg hCm_nn (tsum_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)

public section

/-- **Layerwise continuous `iwBump` square-function bound** at even exponent `2 * r` (`r ≥ 1`),
with constant completely independent of the prime system `ps` and radius `R`. -/
public theorem exists_layer_iwBump_cont_sq_bound (d : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (ps : PrimeGrid) (R : ℝ), 0 < R →
      (∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1) →
      ∀ (f : (Fin d → ℤ) → ℂ), (Function.support f).Finite →
      ∀ (base : ∀ p, PrimeRes d ps p),
        finAvg (fun g₀ : BaseRes d ps ↦
          finAvgOn ps.P base (fun g ↦
            ∫ x : Fin d → ℝ,
              (∑ S ∈ ps.P.powersetCard k,
                ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r)) ≤
          (C : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) := by
  classical
  obtain ⟨K_raw, _, hK_raw⟩ := exists_iwKernel1D_decay
  let K : ℝ := max K_raw 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖iwKernel1D y‖ ≤ K := fun y ↦
    (hK_raw y).trans (le_max_left _ _)
  let CU : ℝ := ((k : ℝ) ^ k / (k.factorial : ℝ)) ^ r * (rosenthalConst r : ℝ) ^ k
  let Cj : ℕ → ℝ := fun j ↦
    let M₂ : ℝ := Real.sqrt (Nat.choose k j : ℝ)
    let M_inf : ℝ := Real.sqrt ((4 : ℝ) ^ k * (512 * K ^ 2) ^ d)
    if r = 1 then M₂ ^ 2 else
      4 * M₂ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)) * (2 * M_inf) ^ (2 * r - 2)
  have hCU_nn : 0 ≤ CU := by positivity
  have hCj_nn : ∀ j : ℕ, 0 ≤ Cj j := fun j ↦ by
    dsimp only [Cj]
    split_ifs with hr1
    · positivity
    · have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      have : 0 < 2 * (r : ℝ) - 2 := by linarith
      positivity
  let Ctot : ℝ := CU * ∑ j ∈ Finset.range (k + 1), Cj j
  have hCtot_nn : 0 ≤ Ctot := mul_nonneg hCU_nn (Finset.sum_nonneg fun j _ ↦ hCj_nn j)
  refine ⟨⟨Ctot, hCtot_nn⟩, fun ps R hR hR_mod f hf base ↦ ?_⟩
  let termJ (g₀ : BaseRes d ps) (j : ℕ) (A : Finset ℕ) (gA : ∀ p, PrimeRes d ps p)
      (x : Fin d → ℝ) : ℝ :=
    (∑ B ∈ (ps.P \ A).powersetCard (k - j),
      finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2)) ^ r
  have hstep_g₀ : ∀ g₀ : BaseRes d ps,
      finAvgOn ps.P base (fun g ↦ ∫ x : Fin d → ℝ,
        (∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r) ≤
      CU * ∑ j ∈ Finset.range (k + 1), ∑ A ∈ ps.P.powersetCard j,
        finAvgOn A base (fun gA ↦ ∫ x : Fin d → ℝ, termJ g₀ j A gA x) := by
    intro g₀
    have hint_g : ∀ g, Integrable (fun x : Fin d → ℝ ↦
        (∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r) volume :=
      fun g ↦ integrable_pow_sum_blockContFunc_iwBump ps (ps.P.powersetCard k) hR hf g₀ g hr
    have hint_rhs : ∀ j A gA, Integrable (termJ g₀ j A gA) volume := fun j A gA ↦
      integrable_pow_sum_finAvgOn_blockContFunc_iwBump ps hR hf g₀ gA A (k - j) hr
    have hint_A : ∀ j A, Integrable (fun x ↦ finAvgOn A base fun gA ↦ termJ g₀ j A gA x) volume :=
      fun j A ↦ integrable_finAvgOn A base (hint_rhs j A)
    have hswapR :
        (∫ x : Fin d → ℝ, CU * ∑ j ∈ Finset.range (k + 1), ∑ A ∈ ps.P.powersetCard j,
            finAvgOn A base fun gA ↦ termJ g₀ j A gA x) =
        CU * ∑ j ∈ Finset.range (k + 1), ∑ A ∈ ps.P.powersetCard j,
          finAvgOn A base fun gA ↦ ∫ x : Fin d → ℝ, termJ g₀ j A gA x := by
      rw [integral_const_mul,
        integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun A _ ↦ hint_A j A]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun A _ ↦ hint_A j A]
      exact Finset.sum_congr rfl fun A _ ↦ integral_finAvgOn A base (hint_rhs j A)
    rw [← integral_finAvgOn ps.P base hint_g, ← hswapR]
    refine integral_mono (integrable_finAvgOn ps.P base hint_g)
      ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun A _ ↦ hint_A j A).const_mul CU)
      fun x ↦ ustat_nonneg_pow_le k hr ps.P
        (Y := fun S g ↦ ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (fun S g₁ g₂ hEq ↦ by rw [blockContFunc_dep ps S (iwBump d R) f g₀ hEq x]) base
  calc finAvg (fun g₀ ↦ finAvgOn ps.P base fun g ↦ ∫ x : Fin d → ℝ,
          (∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r)
      ≤ finAvg (fun g₀ ↦ CU * ∑ j ∈ Finset.range (k + 1), ∑ A ∈ ps.P.powersetCard j,
          finAvgOn A base fun gA ↦ ∫ x : Fin d → ℝ, termJ g₀ j A gA x) := finAvg_mono hstep_g₀
    _ = CU * ∑ j ∈ Finset.range (k + 1), finAvg (fun g₀ ↦ ∑ A ∈ ps.P.powersetCard j,
          finAvgOn A base fun gA ↦ ∫ x : Fin d → ℝ, termJ g₀ j A gA x) := by
        rw [finAvg_mul_const, finAvg_sum]
    _ ≤ CU * ∑ j ∈ Finset.range (k + 1), Cj j * ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
          layer_j_marcinkiewicz_bound d hr k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            hK1 hK ps hR hR_mod hf base) hCU_nn
    _ = Ctot * ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) := by
        dsimp only [Ctot]; rw [← Finset.sum_mul]; ring

/-- **Layerwise discrete `iwBump` square-function bound** on `ℤ^d` at even exponent `2 * r`
(`r ≥ 1`), with constant completely independent of `ps` and `R`. -/
public theorem exists_layer_iwBump_sq_bound (d : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (ps : PrimeGrid) (R : ℝ), 0 < R →
      (∀ S ⊆ ps.P, S.card ≤ max (2 * k) (r * k) →
        ((max 16 (4 * r) : ℕ) : ℝ) * R * (ps.blockMod S : ℝ) ≤ 1) →
      ∀ (f : (Fin d → ℤ) → ℂ), (Function.support f).Finite →
        ∑' n : Fin d → ℤ,
          (∑ S ∈ ps.P.powersetCard k,
            ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2) ^ r ≤
          (C : ℝ) * ∑' n : Fin d → ℤ, ‖f n‖ ^ (2 * r) := by
  classical
  obtain ⟨C, hC⟩ := exists_layer_iwBump_cont_sq_bound d hr k
  refine ⟨C, fun ps R hR hR_mod f hf ↦ ?_⟩
  let base : ∀ p, PrimeRes d ps p := fun _ _ ↦ 0
  have h16 : ∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1 := by
    intro S hSP hSc
    have h1 := hR_mod S hSP (hSc.trans (le_max_left _ _))
    have h16le : (16 : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by exact_mod_cast le_max_left 16 (4 * r)
    nlinarith [mul_pos hR (Nat.cast_pos.mpr (ps.blockMod_pos hSP))]
  let idxSet : Finset (Fin r → Finset ℕ) := Fintype.piFinset fun _ : Fin r ↦ ps.P.powersetCard k
  have htuple : ∀ S ∈ idxSet,
      (∀ g₀ g, Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin r, ‖blockContFunc ps (S j) (iwBump d R) f g₀ g x‖ ^ 2) volume) ∧
      HasSum (fun n : Fin d → ℤ ↦
          ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (iwBump d R)) f n‖ ^ 2)
        (finAvg fun g₀ : BaseRes d ps ↦
          finAvgOn ps.P base fun g ↦
            ∫ x : Fin d → ℝ,
              ∏ j : Fin r, ‖blockContFunc ps (S j) (iwBump d R) f g₀ g x‖ ^ 2) := by
    intro S hS
    have hSP : ∀ j : Fin r, S j ⊆ ps.P := fun j ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS j)).1
    have hSc : ∀ j : Fin r, (S j).card = k := fun j ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS j)).2
    have hUP : Finset.univ.biUnion S ⊆ ps.P := Finset.biUnion_subset.mpr fun j _ ↦ hSP j
    have hUcard : (Finset.univ.biUnion S).card ≤ r * k := by
      calc (Finset.univ.biUnion S).card
          ≤ ∑ j : Fin r, (S j).card := Finset.card_biUnion_le
        _ = ∑ _j : Fin r, k := Finset.sum_congr rfl fun j _ ↦ hSc j
        _ = r * k := by simp
    have hRU : (r : ℝ) * (2 * R) ≤ 1 / (2 * (ps.blockMod (Finset.univ.biUnion S) : ℝ)) := by
      have hQpos : (0 : ℝ) < (ps.blockMod (Finset.univ.biUnion S) : ℝ) :=
        Nat.cast_pos.mpr (ps.blockMod_pos hUP)
      rw [le_div_iff₀ (by positivity)]
      have h4r : (4 * r : ℝ) ≤ ((max 16 (4 * r) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 16 (4 * r)
      nlinarith [hR_mod (Finset.univ.biUnion S) hUP (hUcard.trans (le_max_right _ _)),
        mul_pos hR hQpos]
    exact tsum_prod_discMult_blockFreqs_eq_avg_integral hr ps hSP (R := 2 * R) (B := 1)
      (by positivity) hRU (m := fun _ ↦ iwBump d R)
      (fun _ ↦ (continuous_iwBump d R).aestronglyMeasurable)
      (fun _ ξ ↦ norm_iwBump_le_one d R ξ) (fun _ ξ hξ ↦ iwBump_eq_zero hR hξ) hf base
  have hsum_all := hasSum_sum fun S hS ↦ (htuple S hS).2
  have hlhs_eq : (fun n : Fin d → ℤ ↦ (∑ S ∈ ps.P.powersetCard k,
        ‖discMult (multiFreqMult (blockFreqs d ps S) (iwBump d R)) f n‖ ^ 2) ^ r) =
      fun n ↦ ∑ S ∈ idxSet,
        ∏ j : Fin r, ‖discMult (multiFreqMult (blockFreqs d ps (S j)) (iwBump d R)) f n‖ ^ 2 :=
    funext fun n ↦ Finset.sum_pow' _ _ _
  have hrhs_eq : (∑ S ∈ idxSet, finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g ↦
        ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖blockContFunc ps (S j) (iwBump d R) f g₀ g x‖ ^ 2) =
      finAvg (fun g₀ ↦ finAvgOn ps.P base fun g ↦ ∫ x : Fin d → ℝ,
        (∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) ^ r) := by
    rw [← finAvg_sum]; refine congrArg finAvg (funext fun g₀ ↦ ?_)
    rw [← finAvgOn_sum]; refine congrArg (finAvgOn ps.P base) (funext fun g ↦ ?_)
    rw [← integral_finsetSum idxSet fun S hS ↦ (htuple S hS).1 g₀ g]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [idxSet]
    exact (Finset.sum_pow' (ps.P.powersetCard k)
      (fun S ↦ ‖blockContFunc ps S (iwBump d R) f g₀ g x‖ ^ 2) r).symm
  rw [hlhs_eq, hsum_all.tsum_eq, hrhs_eq]
  exact hC ps R hR h16 f hf base

end

end MeasureTheory.IonescuWainger
