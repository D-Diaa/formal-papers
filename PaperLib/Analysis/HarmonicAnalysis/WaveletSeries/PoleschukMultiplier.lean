module

public import PaperLib.Analysis.HarmonicAnalysis.WaveletSeries.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.MeasureTheory.Function.Nikishin
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Poleščuk's Rearrangement-to-Unconditional Multiplier Theorem

Proves Poleščuk's theorem (1981) bridging rearrangement-convergence (RC) multipliers and
unconditional-convergence (UC) multipliers for general orthonormal systems in $L^2(\mu)$ over any
$\sigma$-finite measure $\mu$ on $\mathbb{R}$ under standard Lean axioms, via dyadic level blocking,
Banach–Nikishin factorization on $\ell^2(\mathbb{N})$, and layer-cake tail integration.

## Main results

* `PaperLib.MeasureTheory.summable_inv_dyadic_of_integrableOn_inv`: summability of
  $2^m / R(2^m w_0)$ from integrability of $R^{-1}$ on $[1, \infty)$ for positive monotone $R$.
* `PaperLib.MeasureTheory.isUCMultiplier_comp_of_isRCMultiplier`: Poleščuk's theorem — if
  $\int_1^\infty R(x)^{-1}\,dx < \infty$ for a positive monotone $R$ on $[0, \infty)$ and $w$ is a
  nondecreasing nonnegative RC-multiplier for an orthonormal $L^2(\mu)$ system $\varphi$, then
  $n \mapsto R(w(n))$ is a UC-multiplier for $\varphi$.

## References

* B. Kashin and A. Saakyan, *Orthogonal Series*, American Mathematical Society, 2005,
  DOI `10.1090/mmono/075`.
* V. Kadets and M. Kadets, *Rearrangements of Series in Banach Spaces*, American Mathematical
  Society, 1991, DOI `10.1090/mmono/086`.
* Joseph Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  DOI `10.1007/978-1-4612-5200-9`.
* Raphaël Salem, *A new proof of a theorem of Menchoff*, Duke Math. J. 8 (1941), no. 2, 269–272,
  DOI `10.1215/s0012-7094-41-00820-7`.
* C. Bessaga and Aleksander Pełczyński, *On bases and unconditional convergence of series in
  Banach spaces*, Studia Math. 17 (1958), no. 2, 151–164, DOI `10.4064/sm-17-2-151-164`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal lp

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section DyadicComparison

private lemma exists_one_le_two_pow_mul {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ M₀ : ℕ, 1 ≤ (2 : ℝ) ^ M₀ * w₀ := by
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (1 / w₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨M₀, ?_⟩
  have h1 : 1 / w₀ ≤ (2 : ℝ) ^ M₀ := hM₀.le
  calc
    (1 : ℝ) = (1 / w₀) * w₀ := (one_div_mul_cancel hw₀.ne').symm
    _ ≤ (2 : ℝ) ^ M₀ * w₀ := mul_le_mul_of_nonneg_right h1 hw₀.le

/-- If $R \colon \mathbb{R} \to \mathbb{R}$ is positive and nondecreasing on $[0, \infty)$ with
$\int_1^\infty R(x)^{-1}\,dx < \infty$, then $\sum_{m=0}^\infty 2^m / R(2^m w_0) < \infty$ for
every $w_0 > 0$. -/
theorem summable_inv_dyadic_of_integrableOn_inv {R : ℝ → ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hR_mono : MonotoneOn R (Set.Ici 0)) (hR_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < R x)
    (hR_int : IntegrableOn (fun x : ℝ ↦ (R x)⁻¹) (Set.Ici 1) volume) :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w₀) := by
  obtain ⟨M₀, hM₀⟩ := exists_one_le_two_pow_mul hw₀
  let S : ℕ → Set ℝ := fun m ↦ Set.Ico ((2 : ℝ) ^ m * w₀) ((2 : ℝ) ^ (m + 1) * w₀)
  have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun _ ↦ measurableSet_Ico
  have hS_sub : ∀ m : ℕ, M₀ ≤ m → S m ⊆ Set.Ici 1 := by
    intro m hm x hx
    have hpow : (2 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    have hlo : 1 ≤ (2 : ℝ) ^ m * w₀ := hM₀.trans (mul_le_mul_of_nonneg_right hpow hw₀.le)
    exact hlo.trans hx.1
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    have hlt_disj : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Disjoint (S m₁) (S m₂) := by
      intro m₁ m₂ hm
      have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
      have hle : (2 : ℝ) ^ (m₁ + 1) * w₀ ≤ (2 : ℝ) ^ m₂ * w₀ :=
        mul_le_mul_of_nonneg_right hpow hw₀.le
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_le.mpr hx₁.2 (hle.trans hx₂.1)
    intro m₁ m₂ hne
    rcases lt_or_gt_of_ne hne with hm | hm
    · exact hlt_disj m₁ m₂ hm
    · exact (hlt_disj m₂ m₁ hm).symm
  have hS_vol : ∀ m : ℕ, volume.real (S m) = (2 : ℝ) ^ m * w₀ := by
    intro m
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal]
    · ring
    · have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ m)
      nlinarith
  have hR_inv_nn : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ (R x)⁻¹ := fun x hx ↦
    inv_nonneg.mpr (hR_pos x (show (0 : ℝ) ≤ x from zero_le_one.trans hx)).le
  have hterm_le : ∀ m : ℕ, M₀ ≤ m →
      (2 : ℝ) ^ m * w₀ / R ((2 : ℝ) ^ (m + 1) * w₀) ≤ ∫ x in S m, (R x)⁻¹ := by
    intro m hm
    have hInt : IntegrableOn (fun x : ℝ ↦ (R x)⁻¹) (S m) volume :=
      hR_int.mono_set (hS_sub m hm)
    have htop0 : (2 : ℝ) ^ (m + 1) * w₀ ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (mul_nonneg (pow_nonneg zero_le_two _) hw₀.le)
    have hpt : ∀ x ∈ S m, (R ((2 : ℝ) ^ (m + 1) * w₀))⁻¹ ≤ (R x)⁻¹ := by
      intro x hx
      have hx0 : x ∈ Set.Ici (0 : ℝ) := zero_le_one.trans (hS_sub m hm hx)
      have hRx_pos : 0 < R x := hR_pos x hx0
      exact (inv_le_inv₀ (hR_pos _ htop0) hRx_pos).mpr (hR_mono hx0 htop0 hx.2.le)
    have hconst : ∫ _x in S m, (R ((2 : ℝ) ^ (m + 1) * w₀))⁻¹ =
        (2 : ℝ) ^ m * w₀ / R ((2 : ℝ) ^ (m + 1) * w₀) := by
      rw [setIntegral_const, smul_eq_mul, hS_vol m, div_eq_mul_inv]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne)) hInt
      (hS_meas m) hpt
  have hsum_le : ∀ K : ℕ,
      ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + M₀) * w₀ / R ((2 : ℝ) ^ (m + M₀ + 1) * w₀) ≤
        ∫ x in Set.Ici (1 : ℝ), (R x)⁻¹ := by
    intro K
    let idx : Finset ℕ := (Finset.range K).image (· + M₀)
    have h_eq :
        ∑ m ∈ Finset.range K, (2 : ℝ) ^ (m + M₀) * w₀ / R ((2 : ℝ) ^ (m + M₀ + 1) * w₀) =
          ∑ n ∈ idx, (2 : ℝ) ^ n * w₀ / R ((2 : ℝ) ^ (n + 1) * w₀) := by
      symm
      refine Finset.sum_image fun a _ b _ hab ↦ by omega
    rw [h_eq]
    calc
      ∑ n ∈ idx, (2 : ℝ) ^ n * w₀ / R ((2 : ℝ) ^ (n + 1) * w₀)
          ≤ ∑ n ∈ idx, ∫ x in S n, (R x)⁻¹ := by
        refine Finset.sum_le_sum fun n hn ↦ hterm_le n ?_
        rcases Finset.mem_image.mp hn with ⟨m, _, rfl⟩; omega
      _ = ∫ x in ⋃ n ∈ idx, S n, (R x)⁻¹ := by
        symm
        refine integral_biUnion_finset idx (fun n _ ↦ hS_meas n) ?_ fun n hn ↦
          hR_int.mono_set (hS_sub n ?_)
        · intro a _ b _ hab; exact hS_disj hab
        · rcases Finset.mem_image.mp hn with ⟨m, _, rfl⟩; omega
      _ ≤ ∫ x in Set.Ici (1 : ℝ), (R x)⁻¹ := by
        refine setIntegral_mono_set hR_int (ae_restrict_of_forall_mem measurableSet_Ici hR_inv_nn)
          (Eventually.of_forall ?_)
        refine Set.iUnion₂_subset fun n hn ↦ hS_sub n ?_
        rcases Finset.mem_image.mp hn with ⟨m, _, rfl⟩; omega
  have hsum_shift :
      Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + M₀) * w₀ / R ((2 : ℝ) ^ (m + M₀ + 1) * w₀) :=
    summable_of_sum_range_le
      (fun m ↦ div_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hw₀.le)
        (hR_pos _ (Set.mem_Ici.mpr (mul_nonneg (pow_nonneg zero_le_two _) hw₀.le))).le)
      hsum_le
  have hsum_tail :
      Summable fun m : ℕ ↦ (2 : ℝ) ^ m / R ((2 : ℝ) ^ (m + 1) * w₀) := by
    rw [← summable_nat_add_iff M₀]
    refine (hsum_shift.div_const w₀).congr fun m ↦ ?_
    field_simp [hw₀.ne']
  have hsum_succ :
      Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) / R ((2 : ℝ) ^ (m + 1) * w₀) := by
    refine (hsum_tail.mul_left 2).congr fun m ↦ ?_
    rw [pow_succ', mul_div_assoc]
  exact (summable_nat_add_iff 1).mp hsum_succ

end DyadicComparison

section PoleschukProof

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, ∑ i ∈ s, F i x ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s F μ fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hF : ∀ i ∈ s, MemLp (F i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, F i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma lp_sum_apply (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ s, lp.single 2 n (c n) : lp (fun _ : ℕ ↦ ℝ) 2) k = if k ∈ s then c k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_single, Pi.single_apply]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · simp [hka]

private lemma integral_sq_sum_orthonormal {μ : Measure ℝ} {φ : ℕ → ℝ → ℝ}
    (hφ_orth : IsOrthonormalSystemSet Set.univ μ φ) (hφ_mem : ∀ n : ℕ, MemLp (φ n) 2 μ)
    {τ : ℕ → ℕ} (hτ : Function.Injective τ) (c : ℕ → ℝ) (k : ℕ) :
    ∫ x, (∑ n ∈ Finset.range k, c n * φ (τ n) x) ^ 2 ∂μ = ∑ n ∈ Finset.range k, c n ^ 2 := by
  have hmul_int : ∀ m n : ℕ, Integrable (fun x ↦ (c m * φ (τ m) x) * (c n * φ (τ n) x)) μ :=
    fun m n ↦ by
      have hm : Integrable (fun x ↦ φ (τ m) x * φ (τ n) x) μ :=
        (hφ_mem (τ m)).integrable_mul (hφ_mem (τ n))
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hm.const_mul (c m * c n))
  have hsq : (fun x ↦ (∑ n ∈ Finset.range k, c n * φ (τ n) x) ^ 2) =
      fun x ↦ ∑ m ∈ Finset.range k, ∑ n ∈ Finset.range k,
        (c m * φ (τ m) x) * (c n * φ (τ n) x) := by
    ext x; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  rw [hsq, integral_finset_sum_real _ _ μ fun m _ ↦
    integrable_finset_sum_real _ _ μ fun n _ ↦ hmul_int m n]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finset_sum_real _ _ μ fun n _ ↦ hmul_int m n,
    Finset.sum_eq_single m (fun n _ hnm ↦ ?_) (fun hbad ↦ (hbad hm).elim)]
  · have hself : ∫ x, φ (τ m) x ^ 2 ∂μ = 1 :=
      hφ_orth.integral_mul_self (Set.mem_univ (τ m))
    have heq : (fun x ↦ (c m * φ (τ m) x) * (c m * φ (τ m) x)) =
        fun x ↦ c m ^ 2 * φ (τ m) x ^ 2 := by
      ext x; ring
    rw [heq, integral_const_mul, hself, mul_one]
  · have hzero : ∫ x, φ (τ m) x * φ (τ n) x ∂μ = 0 :=
      hφ_orth.integral_mul_eq_zero (Set.mem_univ (τ m)) (Set.mem_univ (τ n)) (hτ.ne hnm.symm)
    have heq : (fun x ↦ (c m * φ (τ m) x) * (c n * φ (τ n) x)) =
        fun x ↦ (c m * c n) * (φ (τ m) x * φ (τ n) x) := by
      ext x; ring
    rw [heq, integral_const_mul, hzero, mul_zero]

private lemma exists_poleschuk_blocks {w : ℕ → ℝ} (hw_mono : Monotone w)
    (hw_pos : ∀ n : ℕ, 0 < w n) (hw_tend : Tendsto w atTop atTop) :
    ∃ (N : ℕ → ℕ),
      N 0 = 0 ∧ Monotone N ∧ (∀ m n : ℕ, N m ≤ n → (2 : ℝ) ^ m * w 0 ≤ w n) ∧
        (∀ m n : ℕ, n < N (m + 1) → w n < (2 : ℝ) ^ (m + 1) * w 0) ∧
        (∀ n : ℕ, ∃ m : ℕ, N m ≤ n ∧ n < N (m + 1)) := by
  classical
  have hex : ∀ m : ℕ, ∃ n : ℕ, (2 : ℝ) ^ m * w 0 ≤ w n := fun m ↦
    let ⟨n, hn⟩ := eventually_atTop.mp (hw_tend.eventually_ge_atTop ((2 : ℝ) ^ m * w 0))
    ⟨n, hn n le_rfl⟩
  let N : ℕ → ℕ := fun m ↦ Nat.find (hex m)
  have hN0 : N 0 = 0 := le_antisymm (Nat.find_le (by simp)) (Nat.zero_le _)
  have hN_spec : ∀ m : ℕ, (2 : ℝ) ^ m * w 0 ≤ w (N m) := fun m ↦ Nat.find_spec (hex m)
  have hN_min : ∀ m n : ℕ, n < N m → w n < (2 : ℝ) ^ m * w 0 :=
    fun m n hn ↦ lt_of_not_ge (Nat.find_min (hex m) hn)
  have hN_mono : Monotone N := fun m₁ m₂ hm ↦ by
    refine Nat.find_min' (hex m₁) ?_
    have hpow : (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    exact (mul_le_mul_of_nonneg_right hpow (hw_pos 0).le).trans (hN_spec m₂)
  have hlt_ex : ∀ n : ℕ, ∃ m : ℕ, n < N (m + 1) := by
    intro n
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (w n / w 0) (by norm_num : (1 : ℝ) < 2)
    refine ⟨m, ?_⟩
    by_contra hle
    push Not at hle
    have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)
    have hwn : w n < (2 : ℝ) ^ (m + 1) * w 0 := by
      calc
        w n = (w n / w 0) * w 0 := (div_mul_cancel₀ _ (hw_pos 0).ne').symm
        _ < (2 : ℝ) ^ m * w 0 := mul_lt_mul_of_pos_right hm (hw_pos 0)
        _ < (2 : ℝ) ^ (m + 1) * w 0 := mul_lt_mul_of_pos_right hpow (hw_pos 0)
    exact not_le.mpr hwn ((hN_spec (m + 1)).trans (hw_mono hle))
  refine ⟨N, hN0, hN_mono, ?_, ?_, ?_⟩
  · intro m n hmn
    exact (hN_spec m).trans (hw_mono hmn)
  · intro m n hn
    exact hN_min (m + 1) n hn
  · intro n
    let m : ℕ := Nat.find (hlt_ex n)
    refine ⟨m, ?_, Nat.find_spec (hlt_ex n)⟩
    cases hm_eq : m with
    | zero => rw [hN0]; exact Nat.zero_le n
    | succ k =>
      have hk_lt : k < Nat.find (hlt_ex n) := by
        change k < m; rw [hm_eq]; exact Nat.lt_succ_self k
      exact not_lt.mp (Nat.find_min (hlt_ex n) hk_lt)

private lemma exists_perm_block_order (N : ℕ → ℕ) (hN_mono : Monotone N)
    (hcover : ∀ n : ℕ, ∃ m : ℕ, N m ≤ n ∧ n < N (m + 1)) (σ : Equiv.Perm ℕ) :
    ∃ (τ : Equiv.Perm ℕ) (blockOf : ℕ → ℕ),
      (∀ n : ℕ, N (blockOf n) ≤ n ∧ n < N (blockOf n + 1)) ∧
      (∀ m n : ℕ, N m ≤ n → n < N (m + 1) → blockOf n = m) ∧
      (∀ n : ℕ, blockOf (τ n) = blockOf n) ∧
      (∀ m j₁ j₂ : ℕ, j₁ ≤ j₂ →
        σ j₁ ∈ Finset.Ico (N m) (N (m + 1)) →
        σ j₂ ∈ Finset.Ico (N m) (N (m + 1)) →
        τ.symm (σ j₁) ≤ τ.symm (σ j₂)) := by
  classical
  let B : ℕ → Finset ℕ := fun m ↦ Finset.Ico (N m) (N (m + 1))
  let blockOf : ℕ → ℕ := fun n ↦ Nat.find (hcover n)
  have hblk_mem : ∀ n : ℕ, n ∈ B (blockOf n) := fun n ↦
    Finset.mem_Ico.mpr (Nat.find_spec (hcover n))
  have hblk_uniq : ∀ m n : ℕ, n ∈ B m → blockOf n = m := by
    intro m n hn
    have h1 := Finset.mem_Ico.mp (hblk_mem n)
    have h2 := Finset.mem_Ico.mp hn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := hN_mono (show blockOf n + 1 ≤ m by omega)
      omega
    · have hmono := hN_mono (show m + 1 ≤ blockOf n by omega)
      omega
  let A : ℕ → Finset ℕ := fun m ↦ (B m).map σ.symm.toEmbedding
  have hA_card : ∀ m : ℕ, (A m).card = (B m).card := fun m ↦ Finset.card_map _
  have hB_card : ∀ m : ℕ, (B m).card = N (m + 1) - N m := fun m ↦ Nat.card_Ico _ _
  let tauFun : ℕ → ℕ := fun n ↦
    let m : ℕ := blockOf n
    if h : n - N m < (A m).card then
      σ ((A m).orderEmbOfFin rfl ⟨n - N m, h⟩)
    else n
  have hidx_lt : ∀ n : ℕ, n - N (blockOf n) < (A (blockOf n)).card := fun n ↦ by
    have hn := Finset.mem_Ico.mp (hblk_mem n)
    rw [hA_card, hB_card]
    omega
  have htau_eval : ∀ n : ℕ,
      tauFun n = σ ((A (blockOf n)).orderEmbOfFin rfl ⟨n - N (blockOf n), hidx_lt n⟩) := by
    intro n
    dsimp only [tauFun]
    split_ifs with h
    · rfl
    · exact (h (hidx_lt n)).elim
  have htau_mem : ∀ n : ℕ, tauFun n ∈ B (blockOf n) := by
    intro n
    rw [htau_eval n]
    have hmemA :
        ((A (blockOf n)).orderEmbOfFin rfl ⟨n - N (blockOf n), hidx_lt n⟩) ∈
          A (blockOf n) :=
      Finset.orderEmbOfFin_mem _ rfl _
    rcases Finset.mem_map.mp hmemA with ⟨b, hb, hbeq⟩
    change σ.symm b = _ at hbeq
    rw [← hbeq, Equiv.apply_symm_apply]
    exact hb
  have htau_blk : ∀ n : ℕ, blockOf (tauFun n) = blockOf n :=
    fun n ↦ hblk_uniq (blockOf n) (tauFun n) (htau_mem n)
  have htau_inj : Function.Injective tauFun := by
    intro n₁ n₂ heq
    have hm : blockOf n₁ = blockOf n₂ := by
      calc
        blockOf n₁ = blockOf (tauFun n₁) := (htau_blk n₁).symm
        _ = blockOf (tauFun n₂) := by rw [heq]
        _ = blockOf n₂ := htau_blk n₂
    have h1 := Finset.mem_Ico.mp (hblk_mem n₁)
    have h2 := Finset.mem_Ico.mp (hblk_mem n₂)
    rw [htau_eval n₁, htau_eval n₂] at heq
    have hσeq := σ.injective heq
    have hsub :
        (A (blockOf n₁)).orderEmbOfFin rfl ⟨n₁ - N (blockOf n₁), hidx_lt n₁⟩ =
          (A (blockOf n₁)).orderEmbOfFin rfl ⟨n₂ - N (blockOf n₁), by
            rw [hm]; exact hidx_lt n₂⟩ := by
      simpa [hm] using hσeq
    have hfin := ((A (blockOf n₁)).orderEmbOfFin rfl).injective hsub
    have hsub_eq : n₁ - N (blockOf n₁) = n₂ - N (blockOf n₁) := congrArg Fin.val hfin
    rw [← hm] at h2
    omega
  have htau_surj : Function.Surjective tauFun := by
    intro b
    let m : ℕ := blockOf b
    have hbB : b ∈ B m := hblk_mem b
    have hσb : σ.symm b ∈ A m := Finset.mem_map.mpr ⟨b, hbB, rfl⟩
    have hmem_range : σ.symm b ∈ Set.range ((A m).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hσb
    obtain ⟨i, hi⟩ := hmem_range
    let n : ℕ := N m + i.1
    have hi_lt : i.1 < N (m + 1) - N m := calc
      i.1 < (A m).card := i.2
      _ = (B m).card := hA_card m
      _ = N (m + 1) - N m := hB_card m
    have hnB : n ∈ B m := Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
    have hn_blk : blockOf n = m := hblk_uniq m n hnB
    refine ⟨n, ?_⟩
    rw [htau_eval n]
    have hsub_n : n - N m = i.1 := by dsimp only [n]; omega
    have hord :
        (A (blockOf n)).orderEmbOfFin rfl ⟨n - N (blockOf n), hidx_lt n⟩ =
          (A m).orderEmbOfFin rfl i := by
      have hidx_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (k₁ k₂ : ℕ) (hk₁ : k₁ < (A m₁).card)
          (hk₂ : k₂ < (A m₂).card), k₁ = k₂ →
          (A m₁).orderEmbOfFin rfl ⟨k₁, hk₁⟩ = (A m₂).orderEmbOfFin rfl ⟨k₂, hk₂⟩ := by
        rintro m₁ m₂ rfl k₁ k₂ hk₁ hk₂ rfl; rfl
      exact hidx_eq hn_blk _ _ (hidx_lt n) i.2 (by rw [hn_blk, hsub_n])
    rw [hord, hi, Equiv.apply_symm_apply]
  let τ : Equiv.Perm ℕ := Equiv.ofBijective tauFun ⟨htau_inj, htau_surj⟩
  have hτ_apply : ∀ n : ℕ, τ n = tauFun n := fun _ ↦ rfl
  have hτ_symm_mem : ∀ m b : ℕ, b ∈ B m → τ.symm b ∈ B m := by
    intro m b hb
    have hmb : blockOf b = m := hblk_uniq m b hb
    have hblk_symm : blockOf (τ.symm b) = m := by
      calc
        blockOf (τ.symm b) = blockOf (tauFun (τ.symm b)) := (htau_blk _).symm
        _ = blockOf (τ (τ.symm b)) := rfl
        _ = blockOf b := by rw [τ.apply_symm_apply]
        _ = m := hmb
    simpa [hblk_symm] using hblk_mem (τ.symm b)
  refine ⟨τ, blockOf, fun n ↦ Finset.mem_Ico.mp (hblk_mem n),
    fun m n h1 h2 ↦ hblk_uniq m n (Finset.mem_Ico.mpr ⟨h1, h2⟩),
    fun n ↦ htau_blk n, ?_⟩
  intro m j₁ j₂ hj hj₁ hj₂
  set n₁ : ℕ := τ.symm (σ j₁)
  set n₂ : ℕ := τ.symm (σ j₂)
  have hn₁B : n₁ ∈ B m := hτ_symm_mem m (σ j₁) hj₁
  have hn₂B : n₂ ∈ B m := hτ_symm_mem m (σ j₂) hj₂
  have hm₁ : blockOf n₁ = m := hblk_uniq m n₁ hn₁B
  have hm₂ : blockOf n₂ = m := hblk_uniq m n₂ hn₂B
  have hsub_cast : ∀ {m' : ℕ} (n' : ℕ) (hm' : blockOf n' = m'),
      (A (blockOf n')).orderEmbOfFin rfl ⟨n' - N (blockOf n'), hidx_lt n'⟩ =
        (A m').orderEmbOfFin rfl ⟨n' - N m', by rw [← hm']; exact hidx_lt n'⟩ := by
    intro m' n' hm'; subst hm'; rfl
  have heq₁ : (A m).orderEmbOfFin rfl ⟨n₁ - N m, by rw [← hm₁]; exact hidx_lt n₁⟩ = j₁ := by
    have hτ1 : τ n₁ = σ j₁ := τ.apply_symm_apply (σ j₁)
    rw [hτ_apply, htau_eval] at hτ1
    exact (hsub_cast n₁ hm₁).symm.trans (σ.injective hτ1)
  have heq₂ : (A m).orderEmbOfFin rfl ⟨n₂ - N m, by rw [← hm₂]; exact hidx_lt n₂⟩ = j₂ := by
    have hτ2 : τ n₂ = σ j₂ := τ.apply_symm_apply (σ j₂)
    rw [hτ_apply, htau_eval] at hτ2
    exact (hsub_cast n₂ hm₂).symm.trans (σ.injective hτ2)
  have hord :
      (⟨n₁ - N m, by rw [← hm₁]; exact hidx_lt n₁⟩ : Fin (A m).card) ≤
        ⟨n₂ - N m, by rw [← hm₂]; exact hidx_lt n₂⟩ := by
    rw [← ((A m).orderEmbOfFin rfl).le_iff_le, heq₁, heq₂]
    exact hj
  have hsub_le : n₁ - N m ≤ n₂ - N m := hord
  have hn₁_ge := (Finset.mem_Ico.mp hn₁B).1
  have hn₂_ge := (Finset.mem_Ico.mp hn₂B).1
  omega

private lemma layercake_bound_of_weak_l2 {ν : Measure ℝ} [IsFiniteMeasure ν] {M_op : ℝ → ℝ≥0∞}
    (hmeas : AEMeasurable M_op ν) (hfin : ∀ᵐ x ∂ν, M_op x < ⊤) {C norm_f : ℝ}
    (hC : 0 < C) (hnorm : 0 ≤ norm_f)
    (hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ 2) * ν {x | ENNReal.ofReal t < M_op x} ≤
        ENNReal.ofReal (C ^ 2 * norm_f ^ 2)) :
    ∫⁻ x, M_op x ∂ν ≤ ENNReal.ofReal (2 * C * Real.sqrt (ν.real Set.univ) * norm_f) := by
  by_cases hnorm0 : norm_f = 0
  · subst hnorm0
    have hnull : ∀ t : ℝ, 0 < t → ν {x | ENNReal.ofReal t < M_op x} = 0 := by
      intro t ht
      have hw := hweak t ht
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        ENNReal.ofReal_zero, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hw
      rcases hw with ht_le | h0
      · exfalso; linarith [sq_pos_of_pos ht]
      · exact h0
    have hae0 : ∀ᵐ x ∂ν, M_op x = 0 := by
      have hcount : ∀ᵐ x ∂ν, ∀ k : ℕ, M_op x ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
        rw [ae_all_iff]
        intro k
        have h0 := hnull (1 / ((k : ℝ) + 1)) (by positivity)
        have h0' : ν {x | ¬ M_op x ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))} = 0 := by
          simpa only [not_le] using h0
        exact ae_iff.mpr h0'
      filter_upwards [hcount] with x hx
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
      refine (hx k).trans ?_
      rw [ENNReal.coe_nnreal_eq]
      exact ENNReal.ofReal_le_ofReal hk.le
    calc
      ∫⁻ x, M_op x ∂ν = ∫⁻ _x, (0 : ℝ≥0∞) ∂ν := lintegral_congr_ae hae0
      _ = 0 := by simp
      _ ≤ ENNReal.ofReal (2 * C * Real.sqrt (ν.real Set.univ) * 0) := by simp
  have hnorm_pos : 0 < norm_f := lt_of_le_of_ne hnorm (Ne.symm hnorm0)
  by_cases hν0 : ν Set.univ = 0
  · have hbot : ν = 0 := Measure.measure_univ_eq_zero.mp hν0
    rw [hbot, lintegral_zero_measure]
    exact bot_le
  have hν_pos : 0 < ν.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hν0 (measure_lt_top ν Set.univ).ne
  let f : ℝ → ℝ := fun x ↦ (M_op x).toReal
  have hf_eq : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[ν] M_op := by
    filter_upwards [hfin] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hf_nn : 0 ≤ᵐ[ν] f := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hf_meas : AEMeasurable f ν := hmeas.ennreal_toReal
  have hlc : ∫⁻ x, M_op x ∂ν = ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < f x} := by
    rw [← lintegral_congr_ae hf_eq]
    exact lintegral_eq_lintegral_meas_lt ν hf_nn hf_meas
  have hsub_meas : ∀ t : ℝ, 0 < t → ν {x | t < f x} ≤ ν {x | ENNReal.ofReal t < M_op x} := by
    intro t ht
    refine measure_mono fun x hx ↦ ?_
    change t < (M_op x).toReal at hx
    have hM_ne_top : M_op x ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.toReal_top] at hx
      linarith
    have hlt_enn : ENNReal.ofReal t < ENNReal.ofReal (M_op x).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).mpr hx
    simpa only [Set.mem_ofPred_eq, ENNReal.ofReal_toReal hM_ne_top] using hlt_enn
  let A : ℝ := C * norm_f / Real.sqrt (ν.real Set.univ)
  have hA_pos : 0 < A := div_pos (mul_pos hC hnorm_pos) (Real.sqrt_pos.mpr hν_pos)
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) A ∪ Set.Ioi A := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t A with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hA_pos.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) A) (Set.Ioi A) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_le.mpr h2 h1.2
  have hpart1 :
      ∫⁻ t in Set.Ioc (0 : ℝ) A, ν {x | t < f x} ≤
        ENNReal.ofReal (C * Real.sqrt (ν.real Set.univ) * norm_f) := by
    calc
      ∫⁻ t in Set.Ioc (0 : ℝ) A, ν {x | t < f x}
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) A, ν Set.univ :=
        setLIntegral_mono' measurableSet_Ioc fun t _ ↦ measure_mono (Set.subset_univ _)
      _ = ν Set.univ * volume (Set.Ioc (0 : ℝ) A) := setLIntegral_const _ _
      _ = ENNReal.ofReal (ν.real Set.univ) * ENNReal.ofReal A := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_lt_top ν Set.univ).ne,
          Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (ν.real Set.univ * A) := (ENNReal.ofReal_mul hν_pos.le).symm
      _ = ENNReal.ofReal (C * Real.sqrt (ν.real Set.univ) * norm_f) := by
        congr 1
        dsimp only [A]
        have hsq : Real.sqrt (ν.real Set.univ) * Real.sqrt (ν.real Set.univ) = ν.real Set.univ :=
          Real.mul_self_sqrt hν_pos.le
        calc
          ν.real Set.univ * (C * norm_f / Real.sqrt (ν.real Set.univ))
              = (C * norm_f) * (Real.sqrt (ν.real Set.univ) * Real.sqrt (ν.real Set.univ)) /
                  Real.sqrt (ν.real Set.univ) := by
                rw [hsq]; ring
          _ = C * Real.sqrt (ν.real Set.univ) * norm_f := by
                rw [mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hν_pos).ne']
                ring
  have hpart2 :
      ∫⁻ t in Set.Ioi A, ν {x | t < f x} ≤
        ENNReal.ofReal (C * Real.sqrt (ν.real Set.univ) * norm_f) := by
    have hpt2 : ∀ t ∈ Set.Ioi A,
        ν {x | t < f x} ≤
          ENNReal.ofReal (C ^ 2 * norm_f ^ 2) * ENNReal.ofReal (t ^ (-2 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := hA_pos.trans ht
      have hw := hweak t ht_pos
      have htsq_pos : 0 < ENNReal.ofReal (t ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht_pos)
      have htsq_ne : ENNReal.ofReal (t ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl htsq_pos.ne') (Or.inl htsq_ne)] at hw
      refine (hsub_meas t ht_pos).trans (hw.trans_eq ?_)
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht_pos),
        Real.rpow_neg ht_pos.le, Real.rpow_two]
    have hIoi_int :
        ∫⁻ t in Set.Ioi A, ENNReal.ofReal (t ^ (-2 : ℝ)) = ENNReal.ofReal (A⁻¹) := by
      have hint_rpow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA_pos
      have hval := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA_pos
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi A)] fun t : ℝ ↦ t ^ (-2 : ℝ) :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          Real.rpow_nonneg (hA_pos.trans ht).le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow hnn, hval]
      congr 1
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    calc
      ∫⁻ t in Set.Ioi A, ν {x | t < f x}
          ≤ ∫⁻ t in Set.Ioi A,
              ENNReal.ofReal (C ^ 2 * norm_f ^ 2) * ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        setLIntegral_mono' measurableSet_Ioi hpt2
      _ = ENNReal.ofReal (C ^ 2 * norm_f ^ 2) * ∫⁻ t in Set.Ioi A, ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal
      _ = ENNReal.ofReal (C ^ 2 * norm_f ^ 2) * ENNReal.ofReal (A⁻¹) := by rw [hIoi_int]
      _ = ENNReal.ofReal (C ^ 2 * norm_f ^ 2 * A⁻¹) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (C * Real.sqrt (ν.real Set.univ) * norm_f) := by
        congr 1
        dsimp only [A]
        field_simp
  have hunion :
      ∫⁻ t in Set.Ioc (0 : ℝ) A ∪ Set.Ioi A, ν {x | t < f x} =
        (∫⁻ t in Set.Ioc (0 : ℝ) A, ν {x | t < f x}) +
          ∫⁻ t in Set.Ioi A, ν {x | t < f x} :=
    lintegral_union measurableSet_Ioi hdisj
  calc
    ∫⁻ x, M_op x ∂ν = ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < f x} := hlc
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) A, ν {x | t < f x}) +
          ∫⁻ t in Set.Ioi A, ν {x | t < f x} := by
        rw [hIoi_split]
        exact hunion
    _ ≤ ENNReal.ofReal (C * Real.sqrt (ν.real Set.univ) * norm_f) +
          ENNReal.ofReal (C * Real.sqrt (ν.real Set.univ) * norm_f) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (2 * C * Real.sqrt (ν.real Set.univ) * norm_f) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

private lemma poleschuk_unbounded_finite_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    {μFull : Measure ℝ} (hμ_le : μ ≤ μFull) {φ : ℕ → ℝ → ℝ}
    (hφ_orth : IsOrthonormalSystemSet Set.univ μFull φ)
    (hφ_mem : ∀ n : ℕ, MemLp (φ n) 2 μFull)
    {w : ℕ → ℝ} (hw_mono : Monotone w) (hw_ge1 : ∀ n : ℕ, 1 ≤ w n)
    (hw_tend : Tendsto w atTop atTop) (hw_rc : IsRCMultiplier μFull φ w)
    {R : ℝ → ℝ} (hR_mono : MonotoneOn R (Set.Ici 0)) (hR_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < R x)
    (hR_int : IntegrableOn (fun x : ℝ ↦ (R x)⁻¹) (Set.Ici 1) volume)
    {a : ℕ → ℝ} (ha : Summable fun n ↦ a n ^ 2 * R (w n)) (σ : Equiv.Perm ℕ) :
    IsSeriesAEConvergent μ (fun n x ↦ a (σ n) * φ (σ n) x) := by
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ lt_of_lt_of_le zero_lt_one (hw_ge1 n)
  obtain ⟨N, _hN0, hN_mono, hN_lo, hN_hi, hcover⟩ :=
    exists_poleschuk_blocks hw_mono hw_pos hw_tend
  obtain ⟨τ, blockOf, hblk_mem, hblk_uniq, hτ_blk, hτ_ord⟩ :=
    exists_perm_block_order N hN_mono hcover σ
  let B : ℕ → Finset ℕ := fun m ↦ Finset.Ico (N m) (N (m + 1))
  let S : ℕ → (lp (fun _ : ℕ ↦ ℝ) 2) → ℝ → ℝ≥0∞ := fun k g x ↦
    ENNReal.ofReal |∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x|
  have hφ_meas : ∀ n : ℕ, AEMeasurable (φ n) μ := fun n ↦
    ((hφ_mem n).aestronglyMeasurable.mono_measure hμ_le).aemeasurable
  have hS_meas : ∀ k (g : lp (fun _ : ℕ ↦ ℝ) 2), AEMeasurable (S k g) μ := by
    intro k g
    have hsum : AEMeasurable
        (fun x ↦ ∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) μ :=
      Finset.aemeasurable_fun_sum _ fun n _ ↦ (hφ_meas (τ n)).const_mul _
    exact (continuous_abs.aemeasurable.comp_aemeasurable hsum).ennreal_ofReal
  have hS_add : ∀ k (g₁ g₂ : lp (fun _ : ℕ ↦ ℝ) 2) x, S k (g₁ + g₂) x ≤ S k g₁ x + S k g₂ x := by
    intro k g₁ g₂ x
    dsimp only [S]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : ∑ n ∈ Finset.range k, ((g₁ + g₂) n / Real.sqrt (w n)) * φ (τ n) x =
        (∑ n ∈ Finset.range k, (g₁ n / Real.sqrt (w n)) * φ (τ n) x) +
          (∑ n ∈ Finset.range k, (g₂ n / Real.sqrt (w n)) * φ (τ n) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hadd_n : (g₁ + g₂) n = g₁ n + g₂ n := lp.coeFn_add g₁ g₂ ▸ rfl
      rw [hadd_n]
      ring
    rw [hsum]
    exact abs_add_le _ _
  have hS_smul : ∀ k (c : ℝ) (g : lp (fun _ : ℕ ↦ ℝ) 2) x,
      S k (c • g) x = ENNReal.ofReal |c| * S k g x := by
    intro k c g x
    dsimp only [S]
    rw [← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsmul_n : (c • g) n = c * g n := rfl
    rw [hsmul_n]
    ring
  have hS_l2 : ∀ k, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ g : lp (fun _ : ℕ ↦ ℝ) 2,
        ∫⁻ x, (S k g x) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (Ck ^ 2 * ‖g‖ ^ 2) := by
    refine fun k ↦ ⟨Real.sqrt ((w 0)⁻¹), Real.sqrt_nonneg _, fun g ↦ ?_⟩
    have hpt : ∀ x : ℝ, (S k g x) ^ (2 : ℝ) =
        ENNReal.ofReal ((∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) ^ 2) := by
      intro x
      dsimp only [S]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    simp_rw [hpt]
    have hmem_sum : MemLp (fun x ↦ ∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x)
        2 μFull :=
      memLp_finset_sum_real (Finset.range k)
        (fun n x ↦ (g n / Real.sqrt (w n)) * φ (τ n) x) μFull
        fun n _ ↦ (hφ_mem (τ n)).const_mul _
    have hint_sq : Integrable
        (fun x ↦ (∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) ^ 2) μFull := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
        hmem_sum.integrable_norm_rpow (by norm_num) (by norm_num)
    have hlint_full :
        ∫⁻ x, ENNReal.ofReal ((∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) ^ 2)
            ∂μFull =
          ENNReal.ofReal (∫ x, (∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) ^ 2
            ∂μFull) :=
      (ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have hmono_meas :
        ∫⁻ x, ENNReal.ofReal ((∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) ^ 2)
            ∂μ ≤
          ∫⁻ x, ENNReal.ofReal ((∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) * φ (τ n) x) ^ 2)
            ∂μFull :=
      lintegral_mono' hμ_le le_rfl
    refine hmono_meas.trans ?_
    rw [hlint_full]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sq_sum_orthonormal hφ_orth hφ_mem τ.injective _ k]
    have hterm_le : ∀ n ∈ Finset.range k, (g n / Real.sqrt (w n)) ^ 2 ≤ (w 0)⁻¹ * g n ^ 2 := by
      intro n _
      rw [div_pow, Real.sq_sqrt (hw_pos n).le, div_eq_mul_inv, mul_comm (g n ^ 2) _]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (hw_pos n) (hw_pos 0)).mpr (hw_mono (Nat.zero_le n))) (sq_nonneg _)
    have hnorm_sq : ‖g‖ ^ 2 = ∑' n : ℕ, g n ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
    have hsum_g : Summable fun n : ℕ ↦ g n ^ 2 := by
      have hs := (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
    calc
      ∑ n ∈ Finset.range k, (g n / Real.sqrt (w n)) ^ 2
          ≤ ∑ n ∈ Finset.range k, (w 0)⁻¹ * g n ^ 2 := Finset.sum_le_sum hterm_le
      _ = (w 0)⁻¹ * ∑ n ∈ Finset.range k, g n ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (w 0)⁻¹ * ∑' n : ℕ, g n ^ 2 :=
        mul_le_mul_of_nonneg_left (hsum_g.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
          (inv_nonneg.mpr (hw_pos 0).le)
      _ = (Real.sqrt ((w 0)⁻¹)) ^ 2 * ‖g‖ ^ 2 := by
        rw [hnorm_sq, Real.sq_sqrt (inv_nonneg.mpr (hw_pos 0).le)]
  have hS_fin : ∀ g : lp (fun _ : ℕ ↦ ℝ) 2, ∀ᵐ x ∂μ, (⨆ k, S k g x) < ⊤ := by
    intro g
    let b : ℕ → ℝ := fun n ↦ g n / Real.sqrt (w n)
    have hb_sum : Summable fun n : ℕ ↦ b n ^ 2 * w n := by
      have hs := (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hs' : Summable fun n : ℕ ↦ g n ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
      refine hs'.congr fun n ↦ ?_
      dsimp only [b]
      rw [div_pow, Real.sq_sqrt (hw_pos n).le, div_mul_cancel₀ _ (hw_pos n).ne']
    have hconv : IsSeriesAEConvergent μ (fun n x ↦ b n * φ (τ n) x) :=
      (hw_rc τ τ.injective b hb_sum).filter_mono (_root_.MeasureTheory.ae_mono hμ_le)
    filter_upwards [hconv] with x ⟨L, hL⟩
    have hL_abs : Tendsto (fun k ↦ |∑ n ∈ Finset.range k, b n * φ (τ n) x|) atTop (𝓝 |L|) :=
      continuous_abs.continuousAt.tendsto.comp hL
    obtain ⟨M, hM⟩ := hL_abs.bddAbove_range
    have hsup_le : (⨆ k, S k g x) ≤ ENNReal.ofReal M := by
      refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hM ⟨k, rfl⟩)
    exact lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top
  obtain ⟨W, C, hW_meas, hW_bd, hW_pos_ae, hC_pos, hweak, _⟩ :=
    exists_nikishin_weight_iSup_of_lintegral_rpow_two_le hS_meas hS_add hS_smul hS_l2 hS_fin
  let ν : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (W x))
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    calc
      ν Set.univ = ∫⁻ x, ENNReal.ofReal (W x) ∂μ := withDensity_apply _ MeasurableSet.univ |>.trans
        (setLIntegral_univ _)
      _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hW_bd x).2
      _ = μ Set.univ := by simp
      _ < ⊤ := measure_lt_top μ Set.univ
  let f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun m ↦ ∑ n ∈ B m, lp.single 2 n (a (τ n) * Real.sqrt (w n))
  have hf_eval : ∀ m n : ℕ,
      (f m) n = if n ∈ B m then a (τ n) * Real.sqrt (w n) else 0 := fun m n ↦
    lp_sum_apply (B m) (fun k ↦ a (τ k) * Real.sqrt (w k)) n
  have hf_norm_sq : ∀ m : ℕ, ‖f m‖ ^ 2 = ∑ n ∈ B m, a (τ n) ^ 2 * w n := by
    intro m
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f m)
    have h1 : ‖f m‖ ^ 2 = ∑' n : ℕ, ((f m) n) ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
    rw [h1, tsum_eq_sum (s := B m) fun n hn ↦ by simp [hf_eval m n, hn]]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hf_eval m n, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hn).elim), mul_pow,
      Real.sq_sqrt (hw_pos n).le]
  have hsum_R_dyadic : Summable fun m : ℕ ↦ (2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0) :=
    summable_inv_dyadic_of_integrableOn_inv (hw_pos 0) hR_mono hR_pos hR_int
  have ha_perm : Summable fun n : ℕ ↦ a (τ n) ^ 2 * R (w (τ n)) :=
    τ.summable_iff.mpr ha
  have hsum_blocks : Summable fun m : ℕ ↦ ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n)) := by
    have hnonneg : ∀ n : ℕ, 0 ≤ a (τ n) ^ 2 * R (w (τ n)) := fun n ↦
      mul_nonneg (sq_nonneg _) (hR_pos _ (Set.mem_Ici.mpr (hw_pos (τ n)).le)).le
    refine summable_of_sum_range_le (c := ∑' n : ℕ, a (τ n) ^ 2 * R (w (τ n)))
      (fun m ↦ Finset.sum_nonneg fun n _ ↦ hnonneg n) ?_
    intro K
    let idx : Finset ℕ := (Finset.range K).biUnion B
    have hdisj_B : Pairwise (Function.onFun Disjoint B) := by
      have hlt_disj : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Disjoint (B m₁) (B m₂) := fun m₁ m₂ hm ↦
        Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
          have h1 := (Finset.mem_Ico.mp hn₁).2
          have h2 := (Finset.mem_Ico.mp hn₂).1
          have hle := hN_mono (show m₁ + 1 ≤ m₂ by omega)
          omega
      intro m₁ m₂ hne
      rcases lt_or_gt_of_ne hne with hm | hm
      · exact hlt_disj m₁ m₂ hm
      · exact (hlt_disj m₂ m₁ hm).symm
    rw [← Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ hdisj_B hne]
    exact ha_perm.sum_le_tsum idx fun _ _ ↦ hnonneg _
  have hf_norm_bound : ∀ m : ℕ, ‖f m‖ ≤ Real.sqrt (2 * w 0) *
      Real.sqrt (((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0)) *
        ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n))) := by
    intro m
    have hw0_pos : 0 < w 0 := hw_pos 0
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
    have hsq : ‖f m‖ ^ 2 ≤ (2 * w 0) *
        (((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0)) * ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n))) := by
      rw [hf_norm_sq m]
      have hR_m_pos : 0 < R ((2 : ℝ) ^ m * w 0) :=
        hR_pos _ (Set.mem_Ici.mpr (mul_nonneg h2m_pos.le hw0_pos.le))
      have hpt : ∀ n ∈ B m, a (τ n) ^ 2 * w n ≤
          (2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * (a (τ n) ^ 2 * R (w (τ n))) := by
        intro n hn
        have hn_ico := Finset.mem_Ico.mp hn
        have hτ_ico : N m ≤ τ n ∧ τ n < N (m + 1) := by
          have hm_blk : blockOf n = m := hblk_uniq m n hn_ico.1 hn_ico.2
          have hm_τ : blockOf (τ n) = m := (hτ_blk n).trans hm_blk
          simpa only [hm_τ] using hblk_mem (τ n)
        have hwn_lt : w n < (2 : ℝ) ^ (m + 1) * w 0 := hN_hi m n hn_ico.2
        have hwτ_ge : (2 : ℝ) ^ m * w 0 ≤ w (τ n) := hN_lo m (τ n) hτ_ico.1
        have hR_le : R ((2 : ℝ) ^ m * w 0) ≤ R (w (τ n)) :=
          hR_mono (Set.mem_Ici.mpr (mul_nonneg h2m_pos.le hw0_pos.le))
            (Set.mem_Ici.mpr (hw_pos (τ n)).le) hwτ_ge
        have hratio : w n ≤ (2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * R (w (τ n)) := by
          calc
            w n ≤ (2 : ℝ) ^ (m + 1) * w 0 := hwn_lt.le
            _ = (2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * R ((2 : ℝ) ^ m * w 0) := by
              rw [pow_succ']
              field_simp [hR_m_pos.ne']
            _ ≤ (2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * R (w (τ n)) :=
              mul_le_mul_of_nonneg_left hR_le (mul_nonneg (mul_nonneg zero_le_two hw0_pos.le)
                (div_nonneg h2m_pos.le hR_m_pos.le))
        calc
          a (τ n) ^ 2 * w n ≤ a (τ n) ^ 2 *
              ((2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * R (w (τ n))) :=
            mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
          _ = (2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * (a (τ n) ^ 2 * R (w (τ n))) := by
            ring
      calc
        ∑ n ∈ B m, a (τ n) ^ 2 * w n ≤ ∑ n ∈ B m,
            (2 * w 0 * ((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0))) * (a (τ n) ^ 2 * R (w (τ n))) :=
          Finset.sum_le_sum hpt
        _ = (2 * w 0) *
            (((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0)) * ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n))) := by
          rw [← Finset.mul_sum, mul_assoc]
    calc
      ‖f m‖ = Real.sqrt (‖f m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * w 0) *
          (((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0)) * ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n)))) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 * w 0) * Real.sqrt
          (((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0)) * ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n))) :=
        Real.sqrt_mul (mul_nonneg zero_le_two hw0_pos.le) _
  have hnorm_summable : Summable fun m : ℕ ↦ ‖f m‖ := by
    have hdom : Summable fun m : ℕ ↦ Real.sqrt (2 * w 0) *
        (((2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0) + ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n))) / 2) :=
      ((hsum_R_dyadic.add hsum_blocks).div_const 2).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
    refine (hf_norm_bound m).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    set u : ℝ := (2 : ℝ) ^ m / R ((2 : ℝ) ^ m * w 0)
    set v : ℝ := ∑ n ∈ B m, a (τ n) ^ 2 * R (w (τ n))
    have hu : 0 ≤ u := div_nonneg (pow_nonneg zero_le_two _)
      (hR_pos _ (Set.mem_Ici.mpr (mul_nonneg (pow_nonneg zero_le_two _) (hw_pos 0).le))).le
    have hv : 0 ≤ v := Finset.sum_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (hR_pos _ (Set.mem_Ici.mpr (hw_pos (τ n)).le)).le
    rw [Real.sqrt_mul hu, le_div_iff₀ zero_lt_two]
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.mul_self_sqrt hu,
      Real.mul_self_sqrt hv]
  let M_block : ℕ → ℝ → ℝ≥0∞ := fun m x ↦ ⨆ k, S k (f m) x
  have hM_meas : ∀ m : ℕ, AEMeasurable (M_block m) ν := fun m ↦
    AEMeasurable.iSup fun k ↦ (hS_meas k (f m)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hM_int_le : ∀ m : ℕ, ∫⁻ x, M_block m x ∂ν ≤
      ENNReal.ofReal (2 * C * Real.sqrt (ν.real Set.univ) * ‖f m‖) := by
    intro m
    have hfin_ν : ∀ᵐ x ∂ν, M_block m x < ⊤ :=
      (ae_withDensity_iff hW_meas.ennreal_ofReal).mpr (by
        filter_upwards [hS_fin (f m)] with x hx _; exact hx)
    exact layercake_bound_of_weak_l2 (hM_meas m) hfin_ν hC_pos (norm_nonneg _) (hweak (f m))
  have hlint_sum_lt_top : ∫⁻ x, (∑' m : ℕ, M_block m x) ∂ν < ⊤ := by
    rw [lintegral_tsum hM_meas]
    calc
      ∑' m : ℕ, ∫⁻ x, M_block m x ∂ν ≤
          ∑' m : ℕ, ENNReal.ofReal (2 * C * Real.sqrt (ν.real Set.univ) * ‖f m‖) :=
        tsum_le_tsum hM_int_le
      _ = ENNReal.ofReal (∑' m : ℕ, 2 * C * Real.sqrt (ν.real Set.univ) * ‖f m‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (hnorm_summable.mul_left _)]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_ν_lt_top : ∀ᵐ x ∂ν, (∑' m : ℕ, M_block m x) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hM_meas) hlint_sum_lt_top.ne
  have hae_μ_lt_top : ∀ᵐ x ∂μ, (∑' m : ℕ, M_block m x) < ⊤ := by
    have h1 := (ae_withDensity_iff hW_meas.ennreal_ofReal).mp hae_ν_lt_top
    filter_upwards [h1, hW_pos_ae] with x hx hWpos
    exact hx (ENNReal.ofReal_pos.mpr hWpos).ne'
  filter_upwards [hae_μ_lt_top] with x hx_fin
  have hM_summable : Summable fun m : ℕ ↦ (M_block m x).toReal :=
    ENNReal.summable_toReal hx_fin.ne
  have hM_ne_top : ∀ m : ℕ, M_block m x ≠ ⊤ := fun m ↦
    (lt_of_le_of_lt (le_tsum (fun m' ↦ M_block m' x) m) hx_fin).ne
  have hblock_bound : ∀ m K : ℕ,
      |∑ j ∈ (Finset.range K).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x| ≤
        (M_block m x).toReal := by
    intro m K
    let SK := (Finset.range K).filter (fun j ↦ σ j ∈ B m)
    by_cases hSK : SK.Nonempty
    · let j_max : ℕ := SK.max' hSK
      have hj_mem : j_max ∈ SK := Finset.max'_mem SK hSK
      have hj_σ_mem : σ j_max ∈ B m := (Finset.mem_filter.mp hj_mem).2
      let n_max : ℕ := τ.symm (σ j_max)
      let k : ℕ := n_max + 1
      have hB_img : (Finset.filter (· ∈ B m) (Finset.range k)).image τ = SK.image σ := by
        ext r
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨n, hn, rfl⟩
          rw [Finset.mem_filter, Finset.mem_range] at hn
          have hn_ico := Finset.mem_Ico.mp hn.2
          have hblk_n : blockOf n = m := hblk_uniq m n hn_ico.1 hn_ico.2
          have hblk_τn : blockOf (τ n) = m := (hτ_blk n).trans hblk_n
          have hτnB : τ n ∈ B m := by
            have h1 := hblk_mem (τ n)
            rw [hblk_τn] at h1
            exact Finset.mem_Ico.mpr h1
          let j : ℕ := σ.symm (τ n)
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, σ.apply_symm_apply (τ n)⟩
          · have hσj : σ j = τ n := σ.apply_symm_apply (τ n)
            have hj_le : j ≤ j_max := by
              by_contra hlt
              push Not at hlt
              have hord := hτ_ord m j_max j hlt.le hj_σ_mem (hσj ▸ hτnB)
              have hne : τ.symm (σ j_max) ≠ τ.symm (σ j) :=
                fun h ↦ hlt.ne (σ.injective (τ.symm.injective h))
              have hlt_n : n_max < n := by
                rw [← show τ.symm (σ j) = n by rw [hσj, τ.symm_apply_apply]]
                exact lt_of_le_of_ne hord hne
              exact not_le.mpr hn.1 hlt_n
            exact lt_of_le_of_lt hj_le (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
          · rw [σ.apply_symm_apply]; exact hτnB
        · rintro ⟨j, hjSK, rfl⟩
          let n : ℕ := τ.symm (σ j)
          refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, τ.apply_symm_apply (σ j)⟩
          · have hj_le : j ≤ j_max := Finset.le_max' SK j hjSK
            have hn_le : n ≤ n_max := hτ_ord m j j_max hj_le (Finset.mem_filter.mp hjSK).2 hj_σ_mem
            omega
          · have hm_j := (Finset.mem_filter.mp hjSK).2
            have h1 := Finset.mem_Ico.mp hm_j
            have hblk_j : blockOf (σ j) = m := hblk_uniq m (σ j) h1.1 h1.2
            have hblk_n : blockOf n = m := by
              calc
                blockOf n = blockOf (τ n) := (hτ_blk n).symm
                _ = blockOf (σ j) := by simp [n]
                _ = m := hblk_j
            have hn_ico := hblk_mem n
            rw [hblk_n] at hn_ico
            exact Finset.mem_Ico.mpr hn_ico
      have hsum_eq :
          ∑ j ∈ SK, a (σ j) * φ (σ j) x =
            ∑ n ∈ Finset.range k, ((f m) n / Real.sqrt (w n)) * φ (τ n) x := by
        have h1 : ∑ j ∈ SK, a (σ j) * φ (σ j) x = ∑ r ∈ SK.image σ, a r * φ r x := by
          symm
          refine Finset.sum_image fun a₁ _ a₂ _ h ↦ σ.injective h
        have h2 : ∑ n ∈ Finset.filter (· ∈ B m) (Finset.range k), a (τ n) * φ (τ n) x =
            ∑ r ∈ (Finset.filter (· ∈ B m) (Finset.range k)).image τ, a r * φ r x := by
          symm
          refine Finset.sum_image fun a₁ _ a₂ _ h ↦ τ.injective h
        have h3 : ∑ n ∈ Finset.range k, ((f m) n / Real.sqrt (w n)) * φ (τ n) x =
            ∑ n ∈ Finset.filter (· ∈ B m) (Finset.range k), a (τ n) * φ (τ n) x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hf_eval m n]
          split_ifs with hnB
          · rw [mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr (hw_pos n))]
          · simp
        rw [h1, ← hB_img, ← h2, ← h3]
      change |∑ j ∈ SK, a (σ j) * φ (σ j) x| ≤ (M_block m x).toReal
      rw [hsum_eq]
      have hS_le : S k (f m) x ≤ M_block m x := le_iSup (fun i ↦ S i (f m) x) k
      have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hM_ne_top m)).mpr hS_le
      simpa only [S, ENNReal.toReal_ofReal (abs_nonneg _)] using htoReal
    · change |∑ j ∈ SK, a (σ j) * φ (σ j) x| ≤ (M_block m x).toReal
      rw [Finset.not_nonempty_iff_eq_empty.mp hSK, Finset.sum_empty, abs_zero]
      exact ENNReal.toReal_nonneg
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp hM_summable.hasSum) (ε / 3) (by positivity)
  let M₀ : ℕ := s₀.sup id + 1
  have hs₀_sub : s₀ ⊆ Finset.range M₀ := fun m hm ↦ Finset.mem_range.mpr (by
    have hle : m ≤ s₀.sup id := Finset.le_sup (f := id) hm
    omega)
  have hM₀_sum : ∑' m : ℕ, (M_block (m + M₀) x).toReal < ε / 3 := by
    have hsum_split : (∑ m ∈ Finset.range M₀, (M_block m x).toReal) +
        (∑' m : ℕ, (M_block (m + M₀) x).toReal) = ∑' m : ℕ, (M_block m x).toReal :=
      hM_summable.sum_add_tsum_nat_add M₀
    have hs₀_le : ∑ m ∈ s₀, (M_block m x).toReal ≤
        ∑ m ∈ Finset.range M₀, (M_block m x).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hs₀_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have htsum_ge : ∑ m ∈ s₀, (M_block m x).toReal ≤ ∑' m : ℕ, (M_block m x).toReal :=
      hM_summable.sum_le_tsum s₀ fun _ _ ↦ ENNReal.toReal_nonneg
    have hdist : |(∑ m ∈ s₀, (M_block m x).toReal) - ∑' m : ℕ, (M_block m x).toReal| < ε / 3 := by
      simpa only [Real.dist_eq] using hs₀ s₀ le_rfl
    have hdiff : (∑' m : ℕ, (M_block m x).toReal) - ∑ m ∈ s₀, (M_block m x).toReal < ε / 3 := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htsum_ge)] at hdist
    linarith
  let K₀ : ℕ := ((Finset.range M₀).biUnion B).sup (fun r ↦ σ.symm r + 1)
  refine ⟨K₀, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
  wlog hK12 : K₁ ≤ K₂ generalizing K₁ K₂ with hsym
  · rw [Real.dist_eq, abs_sub_comm]
    exact hsym K₂ hK₂ K₁ hK₁ (not_le.mp hK12).le
  rw [Real.dist_eq, abs_sub_comm]
  have hdiff : ∑ j ∈ Finset.range K₂, a (σ j) * φ (σ j) x -
      ∑ j ∈ Finset.range K₁, a (σ j) * φ (σ j) x =
      ∑ j ∈ Finset.Ico K₁ K₂, a (σ j) * φ (σ j) x := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ a (σ j) * φ (σ j) x) hK12
    linarith
  rw [hdiff]
  let Mmax : ℕ := ((Finset.Ico K₁ K₂).image (fun j ↦ blockOf (σ j))).sup id + 1
  have hIco_mem : ∀ j ∈ Finset.Ico K₁ K₂, blockOf (σ j) ∈ Finset.Ico M₀ Mmax := by
    intro j hj
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · by_contra hm_lt
      push Not at hm_lt
      have hr_mem : σ j ∈ (Finset.range M₀).biUnion B :=
        Finset.mem_biUnion.mpr ⟨blockOf (σ j), Finset.mem_range.mpr hm_lt,
          Finset.mem_Ico.mpr (hblk_mem (σ j))⟩
      have hsup : σ.symm (σ j) + 1 ≤ K₀ :=
        Finset.le_sup (f := fun r ↦ σ.symm r + 1) hr_mem
      rw [σ.symm_apply_apply] at hsup
      have hj1 := (Finset.mem_Ico.mp hj).1
      omega
    · have hle := Finset.le_sup (f := id)
        (Finset.mem_image_of_mem (fun j ↦ blockOf (σ j)) hj)
      dsimp only [id] at hle
      omega
  have hpart_sum :
      ∑ j ∈ Finset.Ico K₁ K₂, a (σ j) * φ (σ j) x =
        ∑ m ∈ Finset.Ico M₀ Mmax,
          ∑ j ∈ (Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ico K₁ K₂)
      (t := Finset.Ico M₀ Mmax) (g := fun j ↦ blockOf (σ j))
      (fun j hj ↦ hIco_mem j hj) (fun j ↦ a (σ j) * φ (σ j) x)
    rw [← hfib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun hm ↦ hm ▸ Finset.mem_Ico.mpr (hblk_mem (σ j)), fun hB ↦
      have h1 := Finset.mem_Ico.mp hB; hblk_uniq m (σ j) h1.1 h1.2⟩
  rw [hpart_sum]
  have hterm_block : ∀ m : ℕ,
      |∑ j ∈ (Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x| ≤
        2 * (M_block m x).toReal := by
    intro m
    have hsplit_filter :
        ∑ j ∈ (Finset.range K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x -
          ∑ j ∈ (Finset.range K₁).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x =
          ∑ j ∈ (Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x := by
      have huni : (Finset.range K₁).filter (fun j ↦ σ j ∈ B m) ∪
          (Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m) =
          (Finset.range K₂).filter (fun j ↦ σ j ∈ B m) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        by_cases hB : σ j ∈ B m <;>
          simp only [hB, and_true, and_false, or_false]; omega
      have hdisj_f : Disjoint ((Finset.range K₁).filter (fun j ↦ σ j ∈ B m))
          ((Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m)) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have ha := (Finset.mem_filter.mp h1).1
          have hb := (Finset.mem_filter.mp h2).1
          simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
          omega
      have hadd := Finset.sum_union hdisj_f (f := fun j ↦ a (σ j) * φ (σ j) x)
      rw [huni] at hadd
      linarith
    rw [← hsplit_filter]
    calc
      |∑ j ∈ (Finset.range K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x -
          ∑ j ∈ (Finset.range K₁).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x|
          ≤ |∑ j ∈ (Finset.range K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x| +
            |∑ j ∈ (Finset.range K₁).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x| :=
        abs_sub _ _
      _ ≤ (M_block m x).toReal + (M_block m x).toReal :=
        add_le_add (hblock_bound m K₂) (hblock_bound m K₁)
      _ = 2 * (M_block m x).toReal := by ring
  calc
    |∑ m ∈ Finset.Ico M₀ Mmax,
        ∑ j ∈ (Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x|
        ≤ ∑ m ∈ Finset.Ico M₀ Mmax,
          |∑ j ∈ (Finset.Ico K₁ K₂).filter (fun j ↦ σ j ∈ B m), a (σ j) * φ (σ j) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Ico M₀ Mmax, 2 * (M_block m x).toReal :=
      Finset.sum_le_sum fun m _ ↦ hterm_block m
    _ = 2 * ∑ m ∈ Finset.Ico M₀ Mmax, (M_block m x).toReal := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑' m : ℕ, (M_block (m + M₀) x).toReal := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rcases le_or_gt M₀ Mmax with hle | hlt
      · have hshift : ∑ m ∈ Finset.Ico M₀ Mmax, (M_block m x).toReal =
            ∑ k ∈ Finset.range (Mmax - M₀), (M_block (k + M₀) x).toReal := by
          have himg : Finset.Ico M₀ Mmax = (Finset.range (Mmax - M₀)).image (· + M₀) := by
            ext m
            simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - M₀, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
          rw [himg, Finset.sum_image]
          intro a _ b _ hab; exact Nat.add_right_cancel hab
        rw [hshift]
        exact ((summable_nat_add_iff M₀).mpr hM_summable).sum_le_tsum _
          fun _ _ ↦ ENNReal.toReal_nonneg
      · rw [Finset.Ico_eq_empty_of_le hlt.le, Finset.sum_empty]
        exact tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ < 2 * (ε / 3) := mul_lt_mul_of_pos_left hM₀_sum zero_lt_two
    _ < ε := by linarith

end PoleschukProof

/-- **Poleščuk's Theorem (1981)**: Let $R \colon \mathbb{R} \to \mathbb{R}$ be positive and
nondecreasing on $[0, \infty)$ satisfying $\int_1^\infty R(x)^{-1}\,dx < \infty$. If $w$ is a
nondecreasing nonnegative RC-multiplier for an orthonormal $L^2(\mu)$ system $\varphi$ on a
$\sigma$-finite measure space $(\mathbb{R}, \mu)$, then $n \mapsto R(w(n))$ is a UC-multiplier
for $\varphi$. -/
theorem isUCMultiplier_comp_of_isRCMultiplier {μ : Measure ℝ} [SigmaFinite μ]
    {φ : ℕ → ℝ → ℝ} (hφ_orth : IsOrthonormalSystemSet Set.univ μ φ)
    (hφ_mem : ∀ n : ℕ, MemLp (φ n) 2 μ) {w : ℕ → ℝ} (hw_mono : Monotone w)
    (hw_nn : ∀ n : ℕ, 0 ≤ w n) (hw_rc : IsRCMultiplier μ φ w) {R : ℝ → ℝ}
    (hR_mono : MonotoneOn R (Set.Ici 0)) (hR_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < R x)
    (hR_int : IntegrableOn (fun x : ℝ ↦ (R x)⁻¹) (Set.Ici 1) volume) :
    IsUCMultiplier μ φ (fun n ↦ R (w n)) := by
  by_cases hbdd : BddAbove (Set.range w)
  · obtain ⟨M, hM⟩ := hbdd
    intro a ha σ
    have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hR0_pos : 0 < R 0 := hR_pos 0 h0_mem
    have ha_sq : Summable fun n : ℕ ↦ a n ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (ha.mul_left (R 0)⁻¹)
      have hR_le : R 0 ≤ R (w n) := hR_mono h0_mem (Set.mem_Ici.mpr (hw_nn n)) (hw_nn n)
      calc
        a n ^ 2 = (R 0)⁻¹ * (a n ^ 2 * R 0) := by field_simp [hR0_pos.ne']
        _ ≤ (R 0)⁻¹ * (a n ^ 2 * R (w n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_le (sq_nonneg _))
            (inv_nonneg.mpr hR0_pos.le)
    have ha_perm_sq : Summable fun n : ℕ ↦ a (σ n) ^ 2 := σ.summable_iff.mpr ha_sq
    have hM_nn : 0 ≤ M := (hw_nn 0).trans (hM (Set.mem_range_self 0))
    have ha_w : Summable fun n : ℕ ↦ a (σ n) ^ 2 * w n := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hw_nn n)) (fun n ↦ ?_)
        (ha_perm_sq.mul_right M)
      exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self n)) (sq_nonneg _)
    exact hw_rc σ σ.injective (fun n ↦ a (σ n)) ha_w
  · have hw_tend : Tendsto w atTop atTop := tendsto_atTop_atTop_of_monotone' hw_mono hbdd
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hw_tend.eventually_ge_atTop (1 : ℝ))
    let w' : ℕ → ℝ := fun n ↦ max 1 (w n)
    have hw'_mono : Monotone w' := monotone_const.max hw_mono
    have hw'_ge1 : ∀ n : ℕ, 1 ≤ w' n := fun _ ↦ le_max_left _ _
    have hw'_tend : Tendsto w' atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_max_right 1 (w n)) hw_tend
    have hw'_rc : IsRCMultiplier μ φ w' :=
      hw_rc.mono hw_nn (fun n ↦ le_max_right 1 (w n))
    have hw'_eq : ∀ n : ℕ, N₀ ≤ n → w' n = w n := fun n hn ↦
      max_eq_right ((hN₀ n hn).trans' le_rfl)
    intro a ha σ
    have ha' : Summable fun n ↦ a n ^ 2 * R (w' n) := by
      rw [← summable_nat_add_iff N₀] at ha ⊢
      refine ha.congr fun n ↦ ?_
      rw [hw'_eq (n + N₀) (Nat.le_add_left _ _)]
    have hpiece : ∀ i : ℕ, IsSeriesAEConvergent (μ.restrict (spanningSets μ i))
        (fun n x ↦ a (σ n) * φ (σ n) x) := by
      intro i
      have : IsFiniteMeasure (μ.restrict (spanningSets μ i)) :=
        ⟨by simp only [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top μ i⟩
      exact poleschuk_unbounded_finite_measure (Measure.restrict_le_self) hφ_orth hφ_mem
        hw'_mono hw'_ge1 hw'_tend hw'_rc hR_mono hR_pos hR_int ha' σ
    have h_ae : ∀ᵐ x ∂μ, ∃ L : ℝ,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a (σ n) * φ (σ n) x) atTop (𝓝 L) := by
      let S_bad : Set ℝ := {x : ℝ | ¬ ∃ L : ℝ,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a (σ n) * φ (σ n) x) atTop (𝓝 L)}
      change μ S_bad = 0
      have hi_null : ∀ i : ℕ, μ (S_bad ∩ spanningSets μ i) = 0 := by
        intro i
        have hi := hpiece i
        change (μ.restrict (spanningSets μ i)) S_bad = 0 at hi
        rwa [Measure.restrict_apply' (measurableSet_spanningSets μ i)] at hi
      have hunion : S_bad = ⋃ i : ℕ, (S_bad ∩ spanningSets μ i) := by
        rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
      rw [hunion]
      exact measure_iUnion_null hi_null
    exact h_ae

end PaperLib.MeasureTheory

end
