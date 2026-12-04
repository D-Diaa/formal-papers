module

public import PaperLib.RingTheory.RootsOfUnity.DifferenceMultiset

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Multiplicative-Stabilizer Rigidity and Large-Characteristic Transfer

This module establishes multiplicative-stabilizer rigidity of the normalized $k$-th power
root-of-unity difference multiset $S_k(F)$ (`rootsOfUnity.powDiffMultiset`) for $k \ge 2$:
first over $\mathbb{C}$ via extremal modulus analysis on $T_k^\times(\mathbb{C})$ ($\mu = 1$ when
$k$ is even and $\mu \in \{1, -1\}$ when $k$ is odd, with complete two-way characterizations), and
then over arbitrary algebraically closed fields $F$ of characteristic $0$ or characteristic
exceeding a uniform cyclotomic bound $P_0(k)$ (`rootsOfUnity.powDiffCharBound`).

## Main declarations

- `rootsOfUnity.mul_stabilizer_powDiffMultiset_complex_of_even`,
  `rootsOfUnity.mul_stabilizer_powDiffMultiset_complex_iff_of_even`: multiplicative-stabilizer
  rigidity and characterization $(S_k(\mathbb{C})).\mathrm{map}(\mu \cdot -) = S_k(\mathbb{C})
  \iff \mu = 1$ for even $k \ge 2$ and $\mu \in \mathbb{C}^\times$.
- `rootsOfUnity.mul_stabilizer_powDiffMultiset_complex_of_odd`,
  `rootsOfUnity.mul_stabilizer_powDiffMultiset_complex_iff_of_odd`: multiplicative-stabilizer
  rigidity and characterization $(S_k(\mathbb{C})).\mathrm{map}(\mu \cdot -) = S_k(\mathbb{C})
  \iff \mu = 1 \lor \mu = -1$ for odd $k \ge 2$ and $\mu \in \mathbb{C}^\times$.
- `rootsOfUnity.powDiffCharBound`, `rootsOfUnity.powDiffCharBound_def`,
  `rootsOfUnity.le_powDiffCharBound`, `rootsOfUnity.powDiffCharBound_pos`,
  `rootsOfUnity.powDiffCharBound_ne_zero`,
  `rootsOfUnity.natCast_ne_zero_of_powDiffCharBound`: uniform cyclotomic characteristic bound
  $P_0(k) \ge k$.
- `rootsOfUnity.exists_count_eq_one_powDiffMultiset_of_charBound`: existence of an element of
  multiplicity $1$ in $S_k(F)$ over any algebraically closed field $F$ with $\mathrm{char}(F) = 0$
  or $\mathrm{char}(F) > P_0(k)$ ($k \ge 2$).
- `rootsOfUnity.mul_stabilizer_powDiffMultiset_of_even_of_charBound`,
  `rootsOfUnity.mul_stabilizer_powDiffMultiset_iff_of_even_of_charBound`,
  `rootsOfUnity.mul_stabilizer_powDiffMultiset_of_odd_of_charBound`,
  `rootsOfUnity.mul_stabilizer_powDiffMultiset_iff_of_odd_of_charBound`: multiplicative-stabilizer
  rigidity and full `↔` characterizations over any algebraically closed field $F$ with
  $\mathrm{char}(F) = 0$ or $\mathrm{char}(F) > P_0(k)$ ($k \ge 2$).
-/

public section

section ComplexStabilizerRigidity

open Real

namespace rootsOfUnity

private lemma eq_of_norm_add_eq_two_mul {z₁ z₂ : ℂ} {B : ℝ} (hB : 0 ≤ B) (h1 : ‖z₁‖ ≤ B)
    (h2 : ‖z₂‖ ≤ B) (hsum : ‖z₁ + z₂‖ = 2 * B) : z₁ = z₂ ∧ ‖z₁‖ = B ∧ ‖z₂‖ = B := by
  have hpar : ‖z₁ + z₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 = 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hsq1 : ‖z₁‖ ^ 2 ≤ B ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB])
  have hsq2 : ‖z₂‖ ^ 2 ≤ B ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB])
  have hdiff_sq : ‖z₁ - z₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖z₁ - z₂‖]
  have hdiff0 : ‖z₁ - z₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))
  have hz : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
  have hsq_eq1 : ‖z₁‖ ^ 2 = B ^ 2 := by nlinarith
  have hB1 : ‖z₁‖ = B := (sq_eq_sq₀ (norm_nonneg _) hB).mp hsq_eq1
  exact ⟨hz, hB1, hz ▸ hB1⟩

private lemma norm_one_sub_exp_sq {φ : ℝ} :
    ‖(1 : ℂ) - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * cos φ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
  linear_combination sin_sq_add_cos_sq φ

private lemma norm_one_add_exp_sq {φ : ℝ} :
    ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 = 2 + 2 * cos φ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
  linear_combination sin_sq_add_cos_sq φ

private lemma neg_exp_half_succ_odd {k m : ℕ} [NeZero k] (hm_eq : k = 2 * m + 1) :
    -Complex.exp (((2 * π * ((m + 1 : ℕ) : ℝ) / k : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((π / k : ℝ) : ℂ) * Complex.I) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hK_eq : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
  have harg : (((2 * π * ((m + 1 : ℕ) : ℝ) / k : ℝ) : ℂ) * Complex.I) + π * Complex.I =
      (1 : ℤ) * (2 * ↑π * Complex.I) + (((π / k : ℝ) : ℂ) * Complex.I) := by
    have hr : 2 * π * ((m + 1 : ℕ) : ℝ) / k + π = 2 * π + π / k := by
      rw [hK_eq]; push_cast; field_simp; ring
    have hc := congr_arg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hr
    push_cast at hc ⊢
    linear_combination hc
  rw [← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add, harg, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma norm_sub_rootsOfUnity_odd {k : ℕ} [NeZero k] (hk : 2 ≤ k) (hodd : Odd k)
    (ζ η : rootsOfUnity k ℂ) :
    ‖ζ.val.val - η.val.val‖ ≤ √(2 + 2 * cos (π / k)) ∧
      (‖ζ.val.val - η.val.val‖ = √(2 + 2 * cos (π / k)) →
        (ζ.val.val - η.val.val) ^ (2 * k) =
          (1 + Complex.exp (((π / k : ℝ) : ℂ) * Complex.I)) ^ (2 * k)) := by
  have hpi : 0 < π := pi_pos
  have hk_pos : (0 : ℝ) < k := by positivity
  have hrad_nonneg : 0 ≤ 2 + 2 * cos (π / k) := by linarith [neg_one_le_cos (π / k)]
  let ξ : rootsOfUnity k ℂ := η * ζ⁻¹
  have hnorm_ζ : ‖ζ.val.val‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity ζ.2
  have hfactor : ζ.val.val - η.val.val = ζ.val.val * (1 - ξ.val.val) := by
    have h1 : ζ.val.val * (ζ⁻¹).val.val = 1 := Units.mul_inv ζ.val
    dsimp only [ξ]
    simp only [Subgroup.coe_mul, Units.val_mul]
    linear_combination η.val.val * h1
  obtain ⟨j, hj, hj_eq⟩ := (Complex.mem_rootsOfUnity k ξ.val).mp ξ.2
  have hξ_exp : ξ.val.val = Complex.exp (((2 * π * j / k : ℝ) : ℂ) * Complex.I) := by
    rw [← hj_eq]; congr 1; push_cast; ring
  have hnorm_sq : ‖ζ.val.val - η.val.val‖ ^ 2 = 2 - 2 * cos (2 * π * j / k) := by
    rw [hfactor, norm_mul, hnorm_ζ, one_mul, hξ_exp, norm_one_sub_exp_sq]
  rcases hodd with ⟨m, hm_eq⟩
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hK_eq : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
  have hneg_cos : -cos (2 * π * (j : ℝ) / k) = cos (π - 2 * π * (j : ℝ) / k) :=
    (cos_pi_sub _).symm
  have hcos_bound : -cos (2 * π * (j : ℝ) / k) ≤ cos (π / k) ∧
      (-cos (2 * π * (j : ℝ) / k) = cos (π / k) → j = m ∨ j = m + 1) := by
    rw [hneg_cos]
    by_cases hjm : j ≤ m
    · have hj_cast : (j : ℝ) ≤ m := by exact_mod_cast hjm
      have harg_eq : π - 2 * π * (j : ℝ) / k = (2 * ((m : ℝ) - j) + 1) * (π / k) := by
        rw [hK_eq]; field_simp; ring
      have hle_pi : π - 2 * π * (j : ℝ) / k ≤ π := by
        have : 0 ≤ 2 * π * (j : ℝ) / k := by positivity
        linarith
      by_cases heq : j = m
      · have h1 : (2 * ((m : ℝ) - j) + 1) * (π / k) = π / k := by rw [heq]; ring
        rw [harg_eq, h1]
        exact ⟨le_rfl, fun _ ↦ Or.inl heq⟩
      · have hlt_m : (j : ℝ) < m := by exact_mod_cast Nat.lt_of_le_of_ne hjm heq
        have hgt : π / k < π - 2 * π * (j : ℝ) / k := by
          rw [harg_eq]; nlinarith [div_pos hpi hk_pos]
        have hstrict := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hgt
        exact ⟨hstrict.le, fun hc ↦ absurd hc hstrict.ne⟩
    · have hjm1 : m + 1 ≤ j := by omega
      have hj_cast : (m : ℝ) + 1 ≤ j := by exact_mod_cast hjm1
      have hj_up : (j : ℝ) ≤ 2 * (m : ℝ) := by
        have : j ≤ 2 * m := by omega
        exact_mod_cast this
      have hcos_flip : cos (π - 2 * π * (j : ℝ) / k) = cos (2 * π * (j : ℝ) / k - π) := by
        rw [← cos_neg, neg_sub]
      rw [hcos_flip]
      have harg_eq : 2 * π * (j : ℝ) / k - π = (2 * ((j : ℝ) - m - 1) + 1) * (π / k) := by
        rw [hK_eq]; field_simp; ring
      have hle_pi : 2 * π * (j : ℝ) / k - π ≤ π := by
        have : 2 * π * (j : ℝ) / k ≤ 2 * π := by
          rw [div_le_iff₀ hk_pos, hK_eq]; nlinarith
        linarith
      by_cases heq : j = m + 1
      · have h1 : (2 * ((j : ℝ) - m - 1) + 1) * (π / k) = π / k := by
          rw [heq]; push_cast; ring
        rw [harg_eq, h1]
        exact ⟨le_rfl, fun _ ↦ Or.inr heq⟩
      · have hgt_m : (m : ℝ) + 1 < j := by
          have : m + 1 < j := Nat.lt_of_le_of_ne hjm1 (Ne.symm heq)
          exact_mod_cast this
        have hgt : π / k < 2 * π * (j : ℝ) / k - π := by
          rw [harg_eq]; nlinarith [div_pos hpi hk_pos]
        have hstrict := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hgt
        exact ⟨hstrict.le, fun hc ↦ absurd hc hstrict.ne⟩
  refine ⟨?_, fun hnorm_eq ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    exact Real.sqrt_le_sqrt (by linarith [hcos_bound.1])
  · have hsq_eq : ‖ζ.val.val - η.val.val‖ ^ 2 = 2 + 2 * cos (π / k) := by
      rw [hnorm_eq, Real.sq_sqrt hrad_nonneg]
    have hcos_eq : -cos (2 * π * (j : ℝ) / k) = cos (π / k) := by linarith [hnorm_sq, hsq_eq]
    have hζ_pow : ζ.val.val ^ (2 * k) = 1 := by
      rw [mul_comm 2 k, pow_mul, (mem_rootsOfUnity' k ζ.val).mp ζ.2, one_pow]
    have hkC0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    rw [hfactor, mul_pow, hζ_pow, one_mul, hξ_exp]
    rcases hcos_bound.2 hcos_eq with hj_m | hj_m1
    · rw [hj_m]
      have hexp_m : -Complex.exp (((2 * π * (m : ℝ) / k : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(((π / k : ℝ) : ℂ) * Complex.I)) := by
        have harg : (((2 * π * (m : ℝ) / k : ℝ) : ℂ) * Complex.I) + π * Complex.I =
            (1 : ℤ) * (2 * ↑π * Complex.I) + (-(((π / k : ℝ) : ℂ) * Complex.I)) := by
          have hr : 2 * π * (m : ℝ) / k + π = 2 * π - π / k := by
            rw [hK_eq]; field_simp; ring
          have hc := congr_arg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hr
          push_cast at hc ⊢
          linear_combination hc
        rw [← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add, harg,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      have h1_sub : (1 : ℂ) - Complex.exp (((2 * π * (m : ℝ) / k : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(((π / k : ℝ) : ℂ) * Complex.I)) *
            (1 + Complex.exp (((π / k : ℝ) : ℂ) * Complex.I)) := by
        rw [sub_eq_add_neg, hexp_m, mul_add, mul_one, ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, add_comm]
      have hunit_pow : (Complex.exp (-(((π / k : ℝ) : ℂ) * Complex.I))) ^ (2 * k) = 1 := by
        rw [← Complex.exp_nat_mul]
        have : ((2 * k : ℕ) : ℂ) * (-(((π / k : ℝ) : ℂ) * Complex.I)) =
            (-1 : ℤ) * (2 * ↑π * Complex.I) := by
          push_cast; field_simp [hkC0]
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1_sub, mul_pow, hunit_pow, one_mul]
    · rw [hj_m1, sub_eq_add_neg, neg_exp_half_succ_odd hm_eq]

private lemma exists_kth_root_stabilizer_complex {k : ℕ} [NeZero k] (hk : 2 ≤ k) {μ : ℂ}
    (hμ0 : μ ≠ 0) (hstab : (powDiffMultiset k ℂ).map (μ * ·) = powDiffMultiset k ℂ) :
    ∃ ν : ℂ, ν ^ k = μ ∧ ‖ν‖ = 1 ∧
      (nonzeroHomogeneousMultiset k ℂ).map (ν * ·) = nonzeroHomogeneousMultiset k ℂ := by
  classical
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq μ (NeZero.pos k)
  have hν0 : ν ≠ 0 := fun h0 ↦ hμ0 (by rw [← hν, h0, zero_pow (NeZero.ne k)])
  let Tnz := nonzeroHomogeneousMultiset k ℂ
  have hTnz_stab : Tnz.map (ν * ·) = Tnz := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      have hnot : (0 : ℂ) ∉ Tnz.map (ν * ·) := by
        rw [Multiset.mem_map]
        rintro ⟨z, hz, hz0⟩
        exact zero_notMem_nonzeroHomogeneousMultiset k ((mul_eq_zero.mp hz0).resolve_left hν0 ▸ hz)
      rw [Multiset.count_eq_zero.mpr hnot,
        Multiset.count_eq_zero.mpr (zero_notMem_nonzeroHomogeneousMultiset k)]
    · have hinj_ν : Function.Injective (ν * ·) := mul_right_injective₀ hν0
      have hinj_μ : Function.Injective (μ * ·) := mul_right_injective₀ hμ0
      obtain ⟨x₀, rfl⟩ : ∃ x₀, ν * x₀ = x := ⟨ν⁻¹ * x, mul_inv_cancel_left₀ hν0 x⟩
      have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
      rw [Multiset.count_map_eq_count' _ _ hinj_ν]
      dsimp only [Tnz]
      rw [count_nonzeroHomogeneousMultiset_of_ne_zero hx₀0,
        count_nonzeroHomogeneousMultiset_of_ne_zero hx0,
        count_homogeneousMultiset_eq_count_pow hx₀0,
        count_homogeneousMultiset_eq_count_pow hx0, mul_pow, hν,
        ← Multiset.count_map_eq_count' (μ * ·) _ hinj_μ, hstab]
  obtain ⟨y₁, hy₁_cnt⟩ := exists_count_eq_one_powDiffMultiset_complex hk
  have hTnz_nonempty : Tnz.toFinset.Nonempty := by
    have : NeZero (k : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne k)⟩
    have hm : y₁ ∈ (Tnz.map (· ^ k)) := by
      have hcnt : 0 < Multiset.count y₁ (Tnz.map (· ^ k)) := by
        dsimp only [Tnz]
        rw [map_pow_nonzeroHomogeneousMultiset, Multiset.count_nsmul, hy₁_cnt, mul_one]
        exact NeZero.pos k
      exact Multiset.count_pos.mp hcnt
    rcases Multiset.mem_map.mp hm with ⟨x, hx, _⟩
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨x_max, hx_max_mem, hx_max_le⟩ :=
    Finset.exists_max_image Tnz.toFinset (fun z : ℂ ↦ ‖z‖) hTnz_nonempty
  have hx_max_Tnz : x_max ∈ Tnz := Multiset.mem_toFinset.mp hx_max_mem
  have hx_max_ne : x_max ≠ 0 := (mem_nonzeroHomogeneousMultiset_iff.mp hx_max_Tnz).2
  have hnorm_pos : 0 < ‖x_max‖ := norm_pos_iff.mpr hx_max_ne
  have hν_norm : ‖ν‖ = 1 := by
    have h1 : ν * x_max ∈ Tnz := by rw [← hTnz_stab]; exact Multiset.mem_map_of_mem _ hx_max_Tnz
    have hle1 : ‖ν‖ * ‖x_max‖ ≤ 1 * ‖x_max‖ := by
      simpa [norm_mul] using hx_max_le (ν * x_max) (Multiset.mem_toFinset.mpr h1)
    rcases Multiset.mem_map.mp (hTnz_stab.symm ▸ hx_max_Tnz) with ⟨x', hx', hx'_eq⟩
    have hle2 : ‖x'‖ ≤ ‖x_max‖ := hx_max_le x' (Multiset.mem_toFinset.mpr hx')
    have hmul_eq : ‖ν‖ * ‖x'‖ = ‖x_max‖ := by rw [← norm_mul, hx'_eq]
    have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr (mem_nonzeroHomogeneousMultiset_iff.mp hx').2
    have hge1 : 1 ≤ ‖ν‖ := by nlinarith [mul_le_mul_of_nonneg_left hle2 (norm_nonneg ν)]
    exact le_antisymm (le_of_mul_le_mul_right hle1 hnorm_pos) hge1
  exact ⟨ν, hν, hν_norm, hTnz_stab⟩

/-- Multiplicative-stabilizer rigidity of `rootsOfUnity.powDiffMultiset k ℂ` for even $k \ge 2$:
any $\mu \in \mathbb{C}^\times$ satisfying $\mu \cdot S_k(\mathbb{C}) = S_k(\mathbb{C})$ equals
$1$. -/
theorem mul_stabilizer_powDiffMultiset_complex_of_even {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (heven : Even k) {μ : ℂ} (hμ0 : μ ≠ 0)
    (hstab : (powDiffMultiset k ℂ).map (μ * ·) = powDiffMultiset k ℂ) : μ = 1 := by
  obtain ⟨ν, hν, hν_norm, hTnz_stab⟩ := exists_kth_root_stabilizer_complex hk hμ0 hstab
  have hneg1_pow : (-1 : ℂ) ^ k = 1 := Even.neg_one_pow heven
  let ζ_neg1 : rootsOfUnity k ℂ := rootsOfUnity.mkOfPowEq (-1 : ℂ) hneg1_pow
  have hζ_neg1_val : ζ_neg1.val.val = -1 := rootsOfUnity.coe_mkOfPowEq hneg1_pow
  have h4_mem : (4 : ℂ) ∈ nonzeroHomogeneousMultiset k ℂ := by
    rw [mem_nonzeroHomogeneousMultiset_iff, mem_homogeneousMultiset_iff]
    refine ⟨⟨1, 1, ζ_neg1, ζ_neg1, ?_⟩, by norm_num⟩
    rw [hζ_neg1_val]; norm_num
  have hν4_mem : ν * 4 ∈ nonzeroHomogeneousMultiset k ℂ := by
    rw [← hTnz_stab]; exact Multiset.mem_map_of_mem _ h4_mem
  rcases mem_homogeneousMultiset_iff.mp (mem_nonzeroHomogeneousMultiset_iff.mp hν4_mem).1 with
    ⟨ζ₁, ζ₂, ζ₃, ζ₄, hq⟩
  have hnorm4 : ‖ν * 4‖ = 4 := by rw [norm_mul, hν_norm, one_mul]; norm_num
  have hpair1 : ‖ζ₁.val.val - ζ₃.val.val‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [Complex.norm_eq_one_of_mem_rootsOfUnity ζ₁.2,
        Complex.norm_eq_one_of_mem_rootsOfUnity ζ₃.2]; norm_num)
  have hpair2 : ‖ζ₂.val.val - ζ₄.val.val‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [Complex.norm_eq_one_of_mem_rootsOfUnity ζ₂.2,
        Complex.norm_eq_one_of_mem_rootsOfUnity ζ₄.2]; norm_num)
  have hrearr : (ζ₁.val.val - ζ₃.val.val) + (ζ₂.val.val - ζ₄.val.val) = ν * 4 := by
    linear_combination hq
  have heq_pairs := eq_of_norm_add_eq_two_mul (by norm_num : (0 : ℝ) ≤ 2) hpair1 hpair2
    (by rw [hrearr, hnorm4]; norm_num)
  have h13 : ζ₁.val.val = -ζ₃.val.val := by
    have h := eq_of_norm_add_eq_two_mul (by norm_num : (0 : ℝ) ≤ 1)
      (le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity ζ₁.2))
      (by rw [norm_neg, Complex.norm_eq_one_of_mem_rootsOfUnity ζ₃.2])
      (by simpa [sub_eq_add_neg] using heq_pairs.2.1)
    exact h.1
  have hν_eq : ν = ζ₁.val.val := by
    have hsum4 : ν * 4 = 4 * ζ₁.val.val := by
      rw [← hrearr, ← heq_pairs.1, h13]; ring
    exact mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (hsum4.trans (mul_comm _ _))
  rw [← hν, hν_eq, (mem_rootsOfUnity' k ζ₁.val).mp ζ₁.2]

/-- Complete characterization of the nonzero multiplicative stabilizer of
`rootsOfUnity.powDiffMultiset k ℂ` for even $k \ge 2$: a nonzero complex number $\mu$ satisfies
$\mu \cdot S_k(\mathbb{C}) = S_k(\mathbb{C})$ if and only if $\mu = 1$. -/
theorem mul_stabilizer_powDiffMultiset_complex_iff_of_even {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (heven : Even k) {μ : ℂ} (hμ0 : μ ≠ 0) :
    (powDiffMultiset k ℂ).map (μ * ·) = powDiffMultiset k ℂ ↔ μ = 1 :=
  ⟨mul_stabilizer_powDiffMultiset_complex_of_even hk heven hμ0, fun h ↦ by simp [h]⟩

/-- Multiplicative-stabilizer rigidity of `rootsOfUnity.powDiffMultiset k ℂ` for odd $k \ge 2$:
any $\mu \in \mathbb{C}^\times$ satisfying $\mu \cdot S_k(\mathbb{C}) = S_k(\mathbb{C})$ equals
$1$ or $-1$. -/
theorem mul_stabilizer_powDiffMultiset_complex_of_odd {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hodd : Odd k) {μ : ℂ} (hμ0 : μ ≠ 0)
    (hstab : (powDiffMultiset k ℂ).map (μ * ·) = powDiffMultiset k ℂ) : μ = 1 ∨ μ = -1 := by
  obtain ⟨ν, hν, hν_norm, hTnz_stab⟩ := exists_kth_root_stabilizer_complex hk hμ0 hstab
  set B : ℝ := √(2 + 2 * cos (π / k))
  have hpi : 0 < π := pi_pos
  have hk_pos : (0 : ℝ) < k := by positivity
  have hcos_gt : -1 < cos (π / k) := by
    have hlt_pi : π / k < π := div_lt_self hpi (by exact_mod_cast hk)
    have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl hlt_pi
    rwa [cos_pi] at this
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by linarith)
  rcases hodd with ⟨m, hm_eq⟩
  have hodd_k : Odd k := ⟨m, hm_eq⟩
  have hζm_pow : (Complex.exp (((2 * π * ((m + 1 : ℕ) : ℝ) / k : ℝ) : ℂ) * Complex.I)) ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (k : ℂ) * (((2 * π * ((m + 1 : ℕ) : ℝ) / k : ℝ) : ℂ) * Complex.I) =
        (m + 1 : ℤ) * (2 * ↑π * Complex.I) := by push_cast; field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  let ζ_m : rootsOfUnity k ℂ := rootsOfUnity.mkOfPowEq _ hζm_pow
  have hζm_val : ζ_m.val.val =
      Complex.exp (((2 * π * ((m + 1 : ℕ) : ℝ) / k : ℝ) : ℂ) * Complex.I) :=
    rootsOfUnity.coe_mkOfPowEq hζm_pow
  have h1_sub_ζm : (1 : ℂ) - ζ_m.val.val =
      1 + Complex.exp (((π / k : ℝ) : ℂ) * Complex.I) := by
    rw [hζm_val, sub_eq_add_neg, neg_exp_half_succ_odd hm_eq]
  set w₀ : ℂ := 1 + Complex.exp (((π / k : ℝ) : ℂ) * Complex.I)
  have hw₀_norm : ‖w₀‖ = B := by
    rw [← Real.sqrt_sq (norm_nonneg w₀), norm_one_add_exp_sq]
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (hw₀_norm ▸ hB_pos.ne')
  have h2w₀_mem : 2 * w₀ ∈ nonzeroHomogeneousMultiset k ℂ := by
    rw [mem_nonzeroHomogeneousMultiset_iff, mem_homogeneousMultiset_iff]
    refine ⟨⟨1, 1, ζ_m, ζ_m, ?_⟩, mul_ne_zero two_ne_zero hw₀_ne⟩
    simp only [OneMemClass.coe_one, Units.val_one]
    have : (1 : ℂ) + 1 - ζ_m.val.val - ζ_m.val.val = 2 * (1 - ζ_m.val.val) := by ring
    rw [this, h1_sub_ζm]
  have hν2w₀_mem : ν * (2 * w₀) ∈ nonzeroHomogeneousMultiset k ℂ := by
    rw [← hTnz_stab]; exact Multiset.mem_map_of_mem _ h2w₀_mem
  rcases mem_homogeneousMultiset_iff.mp (mem_nonzeroHomogeneousMultiset_iff.mp hν2w₀_mem).1 with
    ⟨ζ₁, ζ₂, ζ₃, ζ₄, hq⟩
  have hrearr : (ζ₁.val.val - ζ₃.val.val) + (ζ₂.val.val - ζ₄.val.val) = ν * (2 * w₀) := by
    linear_combination hq
  have hnorm_rhs : ‖ν * (2 * w₀)‖ = 2 * B := by
    rw [norm_mul, hν_norm, one_mul, norm_mul, Complex.norm_ofNat, hw₀_norm]
  have hp1 := norm_sub_rootsOfUnity_odd hk hodd_k ζ₁ ζ₃
  have hp2 := norm_sub_rootsOfUnity_odd hk hodd_k ζ₂ ζ₄
  have heq_pairs := eq_of_norm_add_eq_two_mul hB_pos.le hp1.1 hp2.1 (by rw [hrearr, hnorm_rhs])
  have hpair_eq : ζ₁.val.val - ζ₃.val.val = ν * w₀ := by
    have : 2 * (ζ₁.val.val - ζ₃.val.val) = 2 * (ν * w₀) := by
      calc
        2 * (ζ₁.val.val - ζ₃.val.val) =
            (ζ₁.val.val - ζ₃.val.val) + (ζ₂.val.val - ζ₄.val.val) := by
              rw [heq_pairs.1]; ring
        _ = 2 * (ν * w₀) := by rw [hrearr]; ring
    exact mul_left_cancel₀ two_ne_zero this
  have hpow2k := hp1.2 heq_pairs.2.1
  rw [hpair_eq, mul_pow] at hpow2k
  have hw₀_pow_ne : w₀ ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hw₀_ne
  have hν_2k : ν ^ (2 * k) = 1 := mul_right_cancel₀ hw₀_pow_ne (hpow2k.trans (one_mul _).symm)
  have hμ_sq : μ ^ 2 = 1 := by
    rw [← hν, ← pow_mul, mul_comm k 2, hν_2k]
  exact sq_eq_one_iff.mp hμ_sq

/-- Complete characterization of the nonzero multiplicative stabilizer of
`rootsOfUnity.powDiffMultiset k ℂ` for odd $k \ge 2$: a nonzero complex number $\mu$ satisfies
$\mu \cdot S_k(\mathbb{C}) = S_k(\mathbb{C})$ if and only if $\mu = 1$ or $\mu = -1$. -/
theorem mul_stabilizer_powDiffMultiset_complex_iff_of_odd {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hodd : Odd k) {μ : ℂ} (hμ0 : μ ≠ 0) :
    (powDiffMultiset k ℂ).map (μ * ·) = powDiffMultiset k ℂ ↔ μ = 1 ∨ μ = -1 := by
  refine ⟨mul_stabilizer_powDiffMultiset_complex_of_odd hk hodd hμ0, ?_⟩
  rintro (rfl | rfl)
  · simp
  · exact neg_one_mul_powDiffMultiset_of_odd hodd

end rootsOfUnity

end ComplexStabilizerRigidity

section CyclotomicTransfer

open Polynomial

namespace rootsOfUnity

private lemma isIntegral_eval₂_int {S : Type*} [CommRing S] {ω : S} (hω : IsIntegral ℤ ω)
    (p : ℤ[X]) : IsIntegral ℤ (eval₂ (Int.castRingHom S) ω p) := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · rw [eval₂_add]; exact IsIntegral.add hp hq
  · rw [eval₂_monomial]; exact IsIntegral.mul isIntegral_algebraMap (IsIntegral.pow hω n)

private lemma adjoinRoot_cyclotomic_complex_emb (k : ℕ) [NeZero k] :
    ∃ (ψ : AdjoinRoot (cyclotomic k ℤ) →+* ℂ),
      Function.Injective ψ ∧
        IsPrimitiveRoot (ψ (AdjoinRoot.root (cyclotomic k ℤ))) k ∧
      ∀ z : AdjoinRoot (cyclotomic k ℤ), z ≠ 0 →
        ∃ n : ℕ, 0 < n ∧ z ∣ (n : AdjoinRoot (cyclotomic k ℤ)) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k (NeZero.ne k)
  have hroot : eval₂ (Int.castRingHom ℂ) ω (cyclotomic k ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic_int]; exact hω.isRoot_cyclotomic (NeZero.pos k)
  let ψ := AdjoinRoot.lift (Int.castRingHom ℂ) ω hroot
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun x hx ↦ by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x; rw [AdjoinRoot.lift_mk] at hx
    have hmon : (cyclotomic k ℤ).Monic := cyclotomic.monic k ℤ
    have hminQ : cyclotomic k ℚ = minpoly ℚ ω :=
      hω.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos k))
    have haevQ : aeval ω (p.map (Int.castRingHom ℚ)) = 0 := by
      rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
      rwa [hcomp]
    have hdvdQ : (cyclotomic k ℤ).map (Int.castRingHom ℚ) ∣ p.map (Int.castRingHom ℚ) := by
      simpa [map_cyclotomic, hminQ] using minpoly.dvd ℚ ω haevQ
    have hmod : p %ₘ cyclotomic k ℤ = 0 := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_zero, map_modByMonic (Int.castRingHom ℚ) hmon]
      exact (modByMonic_eq_zero_iff_dvd (hmon.map (Int.castRingHom ℚ))).mpr hdvdQ
    exact AdjoinRoot.mk_eq_zero.mpr ((modByMonic_eq_zero_iff_dvd hmon).mp hmod)
  refine ⟨ψ, hψ, by simpa [ψ, AdjoinRoot.lift_root] using hω, fun z hz ↦ ?_⟩
  have hωInt : IsIntegral ℤ ω :=
    ⟨cyclotomic k ℤ, cyclotomic.monic k ℤ, by simpa [aeval_def] using hroot⟩
  obtain ⟨p, hzp⟩ := AdjoinRoot.mk_surjective z
  have hzωInt : IsIntegral ℤ (ψ z) := by
    rw [← hzp, AdjoinRoot.lift_mk]; exact isIntegral_eval₂_int hωInt p
  have hzω0 : ψ z ≠ 0 := (map_ne_zero_iff ψ hψ).mpr hz
  have hIntQ : IsIntegral ℚ (ψ z) := IsIntegral.tower_top hzωInt
  have heq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hzωInt
  let q := minpoly ℤ (ψ z)
  have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦ by
    have hQ := minpoly.coeff_zero_ne_zero hIntQ hzω0
    rw [heq, coeff_map, h0, map_zero] at hQ; exact hQ rfl
  have haev : aeval z q = 0 := by
    apply hψ; rw [map_zero, aeval_def, hom_eval₂]
    have hcomp : ψ.comp (algebraMap ℤ _) = algebraMap ℤ ℂ := by ext; simp
    rw [hcomp, ← aeval_def]; exact minpoly.aeval ℤ (ψ z)
  rw [← X_mul_divX_add q, map_add, map_mul, aeval_X, aeval_C, eq_intCast] at haev
  refine ⟨(q.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
  rcases Int.natAbs_eq (q.coeff 0) with h | h
  · refine ⟨-(aeval z q.divX), ?_⟩
    have hc : (q.coeff 0 : AdjoinRoot (cyclotomic k ℤ)) = (q.coeff 0).natAbs := by
      simpa using congr_arg (Int.cast : ℤ → AdjoinRoot (cyclotomic k ℤ)) h
    rw [← hc]; exact (eq_neg_of_add_eq_zero_right haev).trans (by ring)
  · refine ⟨aeval z q.divX, ?_⟩
    have hc : (q.coeff 0 : AdjoinRoot (cyclotomic k ℤ)) =
        -((q.coeff 0).natAbs : AdjoinRoot (cyclotomic k ℤ)) := by
      simpa using congr_arg (Int.cast : ℤ → AdjoinRoot (cyclotomic k ℤ)) h
    have hsub : z * aeval z q.divX - ((q.coeff 0).natAbs : AdjoinRoot (cyclotomic k ℤ)) = 0 := by
      rwa [hc, ← sub_eq_add_neg] at haev
    exact (sub_eq_zero.mp hsub).symm

private lemma coeff_scaleRoots_eq_of_stabilize {F : Type*} [Field F] {M : Multiset F}
    {μ : F} (hμ0 : μ ≠ 0) (hstab : M.map (μ * ·) = M) (d : ℕ) :
    ((M.map fun a ↦ X - C a).prod).coeff d * μ ^ (M.card - d) =
      ((M.map fun a ↦ X - C a).prod).coeff d := by
  let P : F[X] := (M.map fun a ↦ X - C a).prod
  have hPmon : P.Monic := monic_multisetProd_X_sub_C M
  have hPdeg : P.natDegree = M.card := natDegree_multiset_prod_X_sub_C_eq_card M
  have hProots : P.roots = M := roots_multiset_prod_X_sub_C M
  have hSmon : (P.scaleRoots μ).Monic := (monic_scaleRoots_iff μ).mpr hPmon
  have hSdeg : (P.scaleRoots μ).natDegree = M.card := (natDegree_scaleRoots P μ).trans hPdeg
  have hSroots : (P.scaleRoots μ).roots = M := by
    rw [roots_scaleRoots P hμ0.isUnit, hProots, hstab]
  have hPeq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) (by rw [hProots, hPdeg])
  have hSeq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P.scaleRoots μ)
    (by rw [hSroots, hSdeg])
  rw [hPmon.leadingCoeff, C_1, one_mul, hProots] at hPeq
  rw [hSmon.leadingCoeff, C_1, one_mul, hSroots] at hSeq
  have hPS : P.scaleRoots μ = P := hSeq.symm.trans hPeq
  simpa [P, hPdeg, coeff_scaleRoots] using congr_arg (fun q : F[X] ↦ q.coeff d) hPS

private lemma stabilize_of_coeff_scaleRoots_eq {F : Type*} [Field F] {M : Multiset F} {μ : F}
    (hμ0 : μ ≠ 0) (hcoeff : ∀ d ≤ M.card,
      ((M.map fun a ↦ X - C a).prod).coeff d * μ ^ (M.card - d) =
        ((M.map fun a ↦ X - C a).prod).coeff d) :
    M.map (μ * ·) = M := by
  let P : F[X] := (M.map fun a ↦ X - C a).prod
  have hPdeg : P.natDegree = M.card := natDegree_multiset_prod_X_sub_C_eq_card M
  have hProots : P.roots = M := roots_multiset_prod_X_sub_C M
  have hPS : P.scaleRoots μ = P := by
    ext d
    by_cases hd : d ≤ M.card
    · rw [coeff_scaleRoots, hPdeg]; exact hcoeff d hd
    · push Not at hd
      have hd1 : P.natDegree < d := hPdeg ▸ hd
      have hd2 : (P.scaleRoots μ).natDegree < d := by rwa [natDegree_scaleRoots]
      rw [coeff_eq_zero_of_natDegree_lt hd2, coeff_eq_zero_of_natDegree_lt hd1]
  rw [← hProots, ← roots_scaleRoots P hμ0.isUnit, hPS]

private lemma primitiveRoot_rootsOfUnity_equiv {k : ℕ} [NeZero k] {F : Type*} [Field F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ k) :
    ∃ e : Fin k ≃ rootsOfUnity k F, ∀ i : Fin k, (e i).val.val = ζ ^ (i : ℕ) := by
  have hpow : ∀ i : Fin k, (ζ ^ (i : ℕ)) ^ k = 1 := fun i ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let toFun : Fin k → rootsOfUnity k F := fun i ↦ rootsOfUnity.mkOfPowEq (ζ ^ (i : ℕ)) (hpow i)
  have htoFun_val : ∀ i : Fin k, (toFun i).val.val = ζ ^ (i : ℕ) := fun i ↦
    rootsOfUnity.coe_mkOfPowEq (hpow i)
  have hinj : Function.Injective toFun := fun i₁ i₂ h ↦ by
    have hv : ζ ^ (i₁ : ℕ) = ζ ^ (i₂ : ℕ) := by
      simpa [htoFun_val] using congr_arg (fun u : rootsOfUnity k F ↦ u.val.val) h
    exact Fin.ext (hζ.pow_inj i₁.2 i₂.2 hv)
  have hsurj : Function.Surjective toFun := fun u ↦ by
    obtain ⟨i, hi, hi_eq⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' k u.val).mp u.2)
    exact ⟨⟨i, hi⟩, rootsOfUnity.coe_injective ((htoFun_val ⟨i, hi⟩).trans hi_eq)⟩
  exact ⟨Equiv.ofBijective toFun ⟨hinj, hsurj⟩, htoFun_val⟩

private lemma powDiffMultiset_eq_image_primitiveRoot {k : ℕ} [NeZero k] {F : Type*}
    [Field F] {ζ : F} (hζ : IsPrimitiveRoot ζ k) :
    powDiffMultiset k F =
      @Multiset.filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0))
        ((((Finset.univ : Finset (Fin k × Fin k × Fin k)).val).map fun t ↦
          (1 + ζ ^ (t.1 : ℕ) - ζ ^ (t.2.1 : ℕ) - ζ ^ (t.2.2 : ℕ)) ^ k)) := by
  obtain ⟨e, he⟩ := primitiveRoot_rootsOfUnity_equiv hζ
  let e3 : (Fin k × Fin k × Fin k) ≃
      (rootsOfUnity k F × rootsOfUnity k F × rootsOfUnity k F) :=
    Equiv.prodCongr e (Equiv.prodCongr e e)
  have hval : (finset k F ×ˢ (finset k F ×ˢ finset k F)).val =
      (Finset.univ : Finset (Fin k × Fin k × Fin k)).val.map e3 := by
    let : Fintype (rootsOfUnity k F) := Fintype.ofFinite (rootsOfUnity k F)
    have hmap : (Finset.univ : Finset (Fin k × Fin k × Fin k)).map e3.toEmbedding =
        Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) := by
      ext x; simp
    rw [finset_def]; exact congr_arg Finset.val hmap.symm
  rw [powDiffMultiset_def, hval, Multiset.map_map]; congr 1; congr 1; ext t; simp [e3, he]

private lemma filter_map_pow_eq {k : ℕ} {R F : Type*} [CommRing R] [Field F] (φ : R →+* F)
    (valR : Fin k × Fin k × Fin k → R) [DecidablePred fun t ↦ valR t ≠ 0]
    (s : Multiset (Fin k × Fin k × Fin k)) (hiff : ∀ t ∈ s, φ (valR t ^ k) ≠ 0 ↔ valR t ≠ 0) :
    @Multiset.filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0))
      (s.map fun t ↦ φ (valR t ^ k)) =
      ((s.filter fun t ↦ valR t ≠ 0).map fun t ↦ valR t ^ k).map φ := by
  let : DecidablePred (fun a : F ↦ a ≠ 0) := fun a ↦ Classical.propDecidable (a ≠ 0)
  have hgoal : Multiset.filter (fun a : F ↦ a ≠ 0) (s.map fun t ↦ φ (valR t ^ k)) =
      ((s.filter fun t ↦ valR t ≠ 0).map fun t ↦ valR t ^ k).map φ := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons t s ih =>
      have ht_iff := hiff t (Multiset.mem_cons_self t s)
      have hs_iff : ∀ u ∈ s, φ (valR u ^ k) ≠ 0 ↔ valR u ≠ 0 :=
        fun u hu ↦ hiff u (Multiset.mem_cons_of_mem hu)
      rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
      by_cases ht : valR t ≠ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (ht_iff.mpr ht)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ht).elim, ih hs_iff]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (ht (ht_iff.mp h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (ht h).elim, ih hs_iff]
        simp
  exact hgoal

private lemma stabilizer_via_cyclotomic_gcd {k : ℕ} [NeZero k] (hk : 2 ≤ k) {R F : Type*}
    [CommRing R] [Field F] {ψ : R →+* ℂ} {φ : R →+* F} {MR : Multiset R}
    (hSC_eq : powDiffMultiset k ℂ = MR.map ψ) (hSF_eq : powDiffMultiset k F = MR.map φ)
    (hφ_coeff : ∀ d < MR.card + 1,
      ((MR.map fun a ↦ X - C a).prod).coeff d ≠ 0 →
        φ (((MR.map fun a ↦ X - C a).prod).coeff d) ≠ 0)
    {μ : F} (hμ0 : μ ≠ 0) (hstab : (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F) :
    (Even k → μ = 1) ∧ (Odd k → μ = 1 ∨ μ = -1) := by
  classical
  let PR : R[X] := (MR.map fun a ↦ X - C a).prod
  set D : ℕ := MR.card
  have hcard_F : (powDiffMultiset k F).card = D := by rw [hSF_eq, Multiset.card_map]
  have hcard_C : (powDiffMultiset k ℂ).card = D := by rw [hSC_eq, Multiset.card_map]
  have hP_F : ((powDiffMultiset k F).map fun a ↦ X - C a).prod = PR.map φ := by
    rw [hSF_eq]
    simp only [PR, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply,
      Polynomial.map_sub, map_X, map_C]
  have hP_C : ((powDiffMultiset k ℂ).map fun a ↦ X - C a).prod = PR.map ψ := by
    rw [hSC_eq]
    simp only [PR, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply,
      Polynomial.map_sub, map_X, map_C]
  let expSet : Finset ℕ :=
    ((Finset.range (D + 1)).filter fun d ↦ PR.coeff d ≠ 0).image (D - ·)
  have hμ_exp : ∀ m ∈ expSet, μ ^ m = 1 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨d, hd_filt, rfl⟩
    rcases Finset.mem_filter.mp hd_filt with ⟨hd_range, hd_nz⟩
    have hc_eq := coeff_scaleRoots_eq_of_stabilize hμ0 hstab d
    rw [hcard_F, hP_F, coeff_map] at hc_eq
    have hφcd_nz : φ (PR.coeff d) ≠ 0 := hφ_coeff d (Finset.mem_range.mp hd_range) hd_nz
    exact mul_left_cancel₀ hφcd_nz (hc_eq.trans (mul_one _).symm)
  set g : ℕ := expSet.gcd id
  have hμ_g : μ ^ g = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp <|
      Finset.dvd_gcd fun m hm ↦ orderOf_dvd_iff_pow_eq_one.mpr (hμ_exp m hm)
  obtain ⟨y₁, hy₁_cnt⟩ := exists_count_eq_one_powDiffMultiset_complex hk
  have hy₁_mem : y₁ ∈ powDiffMultiset k ℂ := Multiset.count_pos.mp (by omega)
  have hD_pos : 0 < D := by
    rw [← hcard_C, Multiset.card_pos]; intro hemp; rw [hemp] at hy₁_mem
    exact Multiset.notMem_zero y₁ hy₁_mem
  have hc0_nz : PR.coeff 0 ≠ 0 := by
    intro hc0
    have hC0 : ((powDiffMultiset k ℂ).map fun a ↦ X - C a).prod.coeff 0 = 0 := by
      rw [hP_C, coeff_map, hc0, map_zero]
    have hroot0 : IsRoot ((powDiffMultiset k ℂ).map fun a ↦ X - C a).prod 0 := by
      rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hC0]
    have hmem0 : (0 : ℂ) ∈ ((powDiffMultiset k ℂ).map fun a ↦ X - C a).prod.roots :=
      (mem_roots (monic_multisetProd_X_sub_C _).ne_zero).mpr hroot0
    rw [roots_multiset_prod_X_sub_C] at hmem0
    exact zero_notMem_powDiffMultiset k hmem0
  have hD_in_expSet : D ∈ expSet :=
    Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, hc0_nz⟩, by simp⟩
  have hg_dvd_D : g ∣ D := Finset.gcd_dvd hD_in_expSet
  have hg_ne_zero : g ≠ 0 := fun hg0 ↦ by rw [hg0, zero_dvd_iff] at hg_dvd_D; omega
  let ξ_g : ℂ := Complex.exp (2 * Real.pi * Complex.I / g)
  have hξ_prim : IsPrimitiveRoot ξ_g g := Complex.isPrimitiveRoot_exp g hg_ne_zero
  have hξ_ne : ξ_g ≠ 0 := Complex.exp_ne_zero _
  have hξ_stab : (powDiffMultiset k ℂ).map (ξ_g * ·) = powDiffMultiset k ℂ := by
    apply stabilize_of_coeff_scaleRoots_eq hξ_ne
    intro d hd; rw [hcard_C] at hd ⊢; rw [hP_C, coeff_map]
    by_cases hcd : PR.coeff d = 0
    · rw [hcd, map_zero, zero_mul]
    · have hmem_exp : D - d ∈ expSet :=
        Finset.mem_image.mpr
          ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), hcd⟩, rfl⟩
      have hdvd_d : g ∣ D - d := Finset.gcd_dvd (f := id) hmem_exp
      rcases hdvd_d with ⟨q, hq⟩; rw [hq, pow_mul, hξ_prim.pow_eq_one, one_pow, mul_one]
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · have hrig_even := mul_stabilizer_powDiffMultiset_complex_of_even hk heven hξ_ne hξ_stab
    have hg1 : g = 1 :=
      Nat.eq_one_of_dvd_one (hξ_prim.dvd_of_pow_eq_one 1 (by simpa using hrig_even))
    simpa [hg1] using hμ_g
  · have hrig_odd := mul_stabilizer_powDiffMultiset_complex_of_odd hk hodd hξ_ne hξ_stab
    have hξ_sq : ξ_g ^ 2 = 1 := by
      rcases hrig_odd with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rcases hξ_prim.dvd_of_pow_eq_one 2 hξ_sq with ⟨c, hc⟩
    exact sq_eq_one_iff.mp (by rw [hc, pow_mul, hμ_g, one_pow])

private lemma exists_powDiffCharBound_type0 (k : ℕ) [NeZero k] :
    ∃ P₀ : ℕ, k ≤ P₀ ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] [DecidableEq F],
        (ringChar F = 0 ∨ P₀ < ringChar F) →
          (2 ≤ k → ∃ y : F, Multiset.count y (powDiffMultiset k F) = 1) ∧
          (2 ≤ k → ∀ μ : F, μ ≠ 0 →
            (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F →
            (Even k → μ = 1) ∧ (Odd k → μ = 1 ∨ μ = -1)) := by
  classical
  obtain ⟨ψ, hψ_inj, hω_prim, hdvd_nat⟩ := adjoinRoot_cyclotomic_complex_emb k
  let R := AdjoinRoot (cyclotomic k ℤ)
  let r₀ : R := AdjoinRoot.root (cyclotomic k ℤ)
  let Tidx : Finset (Fin k × Fin k × Fin k) := Finset.univ
  let valR : Fin k × Fin k × Fin k → R :=
    fun t ↦ 1 + r₀ ^ (t.1 : ℕ) - r₀ ^ (t.2.1 : ℕ) - r₀ ^ (t.2.2 : ℕ)
  let nzIdx : Finset (Fin k × Fin k × Fin k) := Tidx.filter fun t ↦ valR t ≠ 0
  let powR : Fin k × Fin k × Fin k → R := fun t ↦ (valR t) ^ k
  let MR : Multiset R := nzIdx.val.map powR
  let PR : R[X] := (MR.map fun a ↦ X - C a).prod
  let Δ_raw : Finset R :=
    (Tidx.image valR) ∪
      ((nzIdx ×ˢ nzIdx).image fun p ↦ powR p.1 - powR p.2) ∪
      ((Finset.range (MR.card + 1)).image fun d ↦ PR.coeff d)
  let Δ : Finset R := Δ_raw.filter (· ≠ 0)
  have hΔ_nz : ∀ z ∈ Δ, z ≠ 0 := fun _ hz ↦ (Finset.mem_filter.mp hz).2
  choose natMult hnatMult_pos hnatMult_dvd using
    fun z : { z // z ∈ Δ } ↦ hdvd_nat z.1 (hΔ_nz z.1 z.2)
  let P₀ : ℕ := k + ∑ z : { z // z ∈ Δ }, natMult z
  refine ⟨P₀, by dsimp only [P₀]; omega, fun F _ _ _ hchar ↦ ?_⟩
  have hm_ne_zero : ∀ m : ℕ, 0 < m → m ≤ P₀ → (m : F) ≠ 0 := fun m hm0 hm_le hcast0 ↦ by
    have hdvd : ringChar F ∣ m := ringChar.dvd hcast0
    rcases hchar with hc0 | hc_gt
    · rw [hc0, zero_dvd_iff] at hdvd; omega
    · have hle_m : ringChar F ≤ m := Nat.le_of_dvd hm0 hdvd
      omega
  have hkF_ne : (k : F) ≠ 0 := hm_ne_zero k (NeZero.pos k) (by dsimp only [P₀]; omega)
  have : NeZero (k : F) := ⟨hkF_ne⟩
  obtain ⟨ζ_F, hζ_F⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F k
  have hroot_F : eval₂ (Int.castRingHom F) ζ_F (cyclotomic k ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic_int]; exact hζ_F.isRoot_cyclotomic (NeZero.pos k)
  let φ : R →+* F := AdjoinRoot.lift (Int.castRingHom F) ζ_F hroot_F
  have hφ_r₀ : φ r₀ = ζ_F := AdjoinRoot.lift_root hroot_F
  have hφ_Δ : ∀ z ∈ Δ_raw, z ≠ 0 → φ z ≠ 0 := fun z hz_raw hz_nz hφ0 ↦ by
    have hz : z ∈ Δ := Finset.mem_filter.mpr ⟨hz_raw, hz_nz⟩
    have hle : natMult ⟨z, hz⟩ ≤ P₀ := by
      have hsub : natMult ⟨z, hz⟩ ≤ ∑ w : { z // z ∈ Δ }, natMult w :=
        Finset.single_le_sum (f := natMult) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨z, hz⟩ : { z // z ∈ Δ }))
      dsimp only [P₀]; omega
    rcases hnatMult_dvd ⟨z, hz⟩ with ⟨c, hc⟩
    have h0 := congr_arg φ hc
    rw [map_natCast, map_mul, hφ0, zero_mul] at h0
    exact hm_ne_zero _ (hnatMult_pos ⟨z, hz⟩) hle h0
  have hSC_eq : powDiffMultiset k ℂ = MR.map ψ := by
    rw [powDiffMultiset_eq_image_primitiveRoot hω_prim]
    have hmap : (((Finset.univ : Finset (Fin k × Fin k × Fin k)).val).map fun t ↦
        (1 + (ψ r₀) ^ (t.1 : ℕ) - (ψ r₀) ^ (t.2.1 : ℕ) - (ψ r₀) ^ (t.2.2 : ℕ)) ^ k) =
        Tidx.val.map (fun t ↦ ψ (valR t ^ k)) := by
      congr 1; ext t; simp [valR]
    rw [hmap, filter_map_pow_eq ψ valR Tidx.val]
    · simp [MR, nzIdx, powR, Finset.filter_val]
    · intro t _
      exact ⟨fun hne h0 ↦ hne (by simp [h0, zero_pow (NeZero.ne k)]),
        fun hne ↦ by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff ψ hψ_inj).mpr hne)⟩
  have hSF_eq : powDiffMultiset k F = MR.map φ := by
    rw [powDiffMultiset_eq_image_primitiveRoot hζ_F, ← hφ_r₀]
    have hmap : (((Finset.univ : Finset (Fin k × Fin k × Fin k)).val).map fun t ↦
        (1 + (φ r₀) ^ (t.1 : ℕ) - (φ r₀) ^ (t.2.1 : ℕ) - (φ r₀) ^ (t.2.2 : ℕ)) ^ k) =
        Tidx.val.map (fun t ↦ φ (valR t ^ k)) := by
      congr 1; ext t; simp [valR]
    rw [hmap, filter_map_pow_eq φ valR Tidx.val]
    · simp [MR, nzIdx, powR, Finset.filter_val]
    · intro t ht
      refine ⟨fun hne h0 ↦ hne (by simp [h0, zero_pow (NeZero.ne k)]), fun hne ↦ ?_⟩
      rw [map_pow]
      refine pow_ne_zero k (hφ_Δ (valR t) ?_ hne)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem valR ht))
  have hφ_injOn_MR : Set.InjOn φ { a : R | a ∈ MR } := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    rcases Multiset.mem_map.mp ha₁ with ⟨t₁, ht₁, rfl⟩
    rcases Multiset.mem_map.mp ha₂ with ⟨t₂, ht₂, rfl⟩
    have hraw : powR t₁ - powR t₂ ∈ Δ_raw :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_product.mpr ⟨ht₁, ht₂⟩, rfl⟩))
    exact hφ_Δ _ hraw (sub_ne_zero.mpr hne) (by rw [map_sub, heq, sub_self])
  refine ⟨fun hk ↦ ?_, fun hk μ hμ0 hstab ↦
    stabilizer_via_cyclotomic_gcd hk hSC_eq hSF_eq
      (fun d hd hnz ↦ hφ_Δ _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hd))) hnz) hμ0 hstab⟩
  obtain ⟨yC, hyC⟩ := exists_count_eq_one_powDiffMultiset_complex hk
  have hyC_mem : yC ∈ MR.map ψ := by
    rw [← hSC_eq]; exact Multiset.count_pos.mp (by omega)
  rcases Multiset.mem_map.mp hyC_mem with ⟨x₀, hx₀_mem, rfl⟩; refine ⟨φ x₀, ?_⟩
  rw [hSF_eq, Multiset.count_map_eq_count φ MR hφ_injOn_MR x₀ hx₀_mem]
  rwa [hSC_eq, Multiset.count_map_eq_count' ψ MR hψ_inj] at hyC

/-- Uniform characteristic threshold $P_0(k) \in \mathbb{N}$ for an integer $k \ge 1$ such that
over every algebraically closed field $F$ whose characteristic $p = \mathrm{char}(F)$ satisfies
$p = 0$ or $p > P_0(k)$, we have $(k : F) \ne 0$, and when $k \ge 2$ the multiset
`rootsOfUnity.powDiffMultiset k F` has an element of multiplicity $1$ and satisfies
multiplicative-stabilizer rigidity. -/
noncomputable def powDiffCharBound (k : ℕ) [NeZero k] : ℕ :=
  Classical.choose
    (by exact exists_powDiffCharBound_type0 k :
      ∃ P₀ : ℕ, k ≤ P₀ ∧
        ∀ (F : Type) [Field F] [IsAlgClosed F] [DecidableEq F],
          (ringChar F = 0 ∨ P₀ < ringChar F) →
            (2 ≤ k → ∃ y : F, Multiset.count y (powDiffMultiset k F) = 1) ∧
            (2 ≤ k → ∀ μ : F, μ ≠ 0 →
              (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F →
              (Even k → μ = 1) ∧ (Odd k → μ = 1 ∨ μ = -1)))

/-- Definitional unfolding of `rootsOfUnity.powDiffCharBound` via `Classical.choose`. -/
lemma powDiffCharBound_def (k : ℕ) [NeZero k] :
    powDiffCharBound k =
      Classical.choose
        (by exact exists_powDiffCharBound_type0 k :
          ∃ P₀ : ℕ, k ≤ P₀ ∧
            ∀ (F : Type) [Field F] [IsAlgClosed F] [DecidableEq F],
              (ringChar F = 0 ∨ P₀ < ringChar F) →
                (2 ≤ k → ∃ y : F, Multiset.count y (powDiffMultiset k F) = 1) ∧
                (2 ≤ k → ∀ μ : F, μ ≠ 0 →
                  (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F →
                  (Even k → μ = 1) ∧ (Odd k → μ = 1 ∨ μ = -1))) := (rfl)

private lemma powDiffCharBound_type0_spec (k : ℕ) [NeZero k] :
    k ≤ powDiffCharBound k ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] [DecidableEq F],
        (ringChar F = 0 ∨ powDiffCharBound k < ringChar F) →
          (2 ≤ k → ∃ y : F, Multiset.count y (powDiffMultiset k F) = 1) ∧
          (2 ≤ k → ∀ μ : F, μ ≠ 0 →
            (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F →
            (Even k → μ = 1) ∧ (Odd k → μ = 1 ∨ μ = -1)) :=
  Classical.choose_spec (exists_powDiffCharBound_type0 k)

/-- The characteristic threshold `rootsOfUnity.powDiffCharBound k` is at least $k$. -/
theorem le_powDiffCharBound (k : ℕ) [NeZero k] : k ≤ powDiffCharBound k :=
  (powDiffCharBound_type0_spec k).1

/-- The characteristic threshold `rootsOfUnity.powDiffCharBound k` is strictly positive. -/
lemma powDiffCharBound_pos (k : ℕ) [NeZero k] : 0 < powDiffCharBound k :=
  lt_of_lt_of_le (NeZero.pos k) (le_powDiffCharBound k)

/-- The characteristic threshold `rootsOfUnity.powDiffCharBound k` is nonzero. -/
@[simp]
lemma powDiffCharBound_ne_zero (k : ℕ) [NeZero k] : powDiffCharBound k ≠ 0 :=
  (powDiffCharBound_pos k).ne'

/-- Over any field $F$ whose characteristic $p = \mathrm{char}(F)$ satisfies $p = 0$ or
$p > P_0(k)$ (where $P_0(k)$ is `rootsOfUnity.powDiffCharBound k`), the integer $k \ge 1$ is
nonzero in $F$. -/
theorem natCast_ne_zero_of_powDiffCharBound {k : ℕ} [NeZero k] {F : Type*} [Field F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) : (k : F) ≠ 0 := fun hcast0 ↦ by
  have hk_le : k ≤ powDiffCharBound k := le_powDiffCharBound k
  have hdvd : ringChar F ∣ k := ringChar.dvd hcast0
  rcases hchar with hc0 | hc_gt
  · rw [hc0, zero_dvd_iff] at hdvd; exact NeZero.ne k hdvd
  · have hle : ringChar F ≤ k := Nat.le_of_dvd (NeZero.pos k) hdvd
    omega

private lemma powDiffMultiset_map_ringHom {k : ℕ} [NeZero k] {F₀ F : Type*} [Field F₀] [Field F]
    (ι : F₀ →+* F) {ζ : F₀} (hζ₀ : IsPrimitiveRoot ζ k) (hζ : IsPrimitiveRoot (ι ζ) k) :
    powDiffMultiset k F = (powDiffMultiset k F₀).map ι := by
  let Tidx : Finset (Fin k × Fin k × Fin k) := Finset.univ
  let val₀ : Fin k × Fin k × Fin k → F₀ :=
    fun t ↦ 1 + ζ ^ (t.1 : ℕ) - ζ ^ (t.2.1 : ℕ) - ζ ^ (t.2.2 : ℕ)
  rw [powDiffMultiset_eq_image_primitiveRoot hζ₀, powDiffMultiset_eq_image_primitiveRoot hζ]
  have hmap : (((Finset.univ : Finset (Fin k × Fin k × Fin k)).val).map fun t ↦
      (1 + (ι ζ) ^ (t.1 : ℕ) - (ι ζ) ^ (t.2.1 : ℕ) - (ι ζ) ^ (t.2.2 : ℕ)) ^ k) =
      Tidx.val.map (fun t ↦ ι (val₀ t ^ k)) := by
    congr 1; ext t; simp [val₀]
  have hmap₀ : (((Finset.univ : Finset (Fin k × Fin k × Fin k)).val).map fun t ↦
      (1 + ζ ^ (t.1 : ℕ) - ζ ^ (t.2.1 : ℕ) - ζ ^ (t.2.2 : ℕ)) ^ k) =
      Tidx.val.map (fun t ↦ (RingHom.id F₀) (val₀ t ^ k)) := rfl
  let : DecidablePred (fun t ↦ val₀ t ≠ 0) := fun t ↦ Classical.propDecidable (val₀ t ≠ 0)
  rw [hmap, filter_map_pow_eq ι val₀ Tidx.val, hmap₀,
    filter_map_pow_eq (RingHom.id F₀) val₀ Tidx.val, RingHom.coe_id, Multiset.map_id]
  · intro t _
    exact ⟨fun hne h0 ↦ hne (by simp [h0, zero_pow (NeZero.ne k)]),
      fun hne ↦ pow_ne_zero k hne⟩
  · intro t _
    exact ⟨fun hne h0 ↦ hne (by simp [h0, zero_pow (NeZero.ne k)]),
      fun hne ↦ by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff ι ι.injective).mpr hne)⟩

private lemma exists_small_algClosed_subfield {F : Type*} [Field F] [IsAlgClosed F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : IsAlgClosed F₀) (_ : F₀ →+* F),
      ringChar F₀ = ringChar F := by
  rcases CharP.exists F with ⟨p, hp⟩
  rcases CharP.char_is_prime_or_zero F p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    let F₀ : Type := AlgebraicClosure (ZMod p)
    let : Algebra (ZMod p) F := ZMod.algebra F p
    let ι : F₀ →+* F := (IsAlgClosed.lift (R := ZMod p) (S := F₀) (M := F)).toRingHom
    have hchar₀ : CharP F₀ p := inferInstance
    exact ⟨F₀, inferInstance, AlgebraicClosure.isAlgClosed (ZMod p), ι,
      (ringChar.eq F₀ p).trans (ringChar.eq F p).symm⟩
  · have : CharZero F := CharP.charP_to_charZero F
    let F₀ : Type := AlgebraicClosure ℚ
    let ι : F₀ →+* F := (IsAlgClosed.lift (R := ℚ) (S := F₀) (M := F)).toRingHom
    have h0_F₀ : ringChar F₀ = 0 := ringChar.eq_zero
    have h0_F : ringChar F = 0 := ringChar.eq_zero
    exact ⟨F₀, inferInstance, AlgebraicClosure.isAlgClosed ℚ, ι, h0_F₀.trans h0_F.symm⟩

/-- For every integer $k \ge 2$ and every algebraically closed field $F$ whose characteristic
$p = \mathrm{char}(F)$ satisfies $p = 0$ or $p > P_0(k)$ (where $P_0(k)$ is
`rootsOfUnity.powDiffCharBound k`), the multiset `rootsOfUnity.powDiffMultiset k F` contains an
element of multiplicity $1$. -/
theorem exists_count_eq_one_powDiffMultiset_of_charBound {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) :
    ∃ y : F, Multiset.count y (powDiffMultiset k F) = 1 := by
  obtain ⟨F₀, _, _, ι, hchar₀⟩ := exists_small_algClosed_subfield (F := F)
  let : DecidableEq F₀ := fun a b ↦ Classical.propDecidable (a = b)
  have hchar_F₀ : ringChar F₀ = 0 ∨ powDiffCharBound k < ringChar F₀ := by rwa [hchar₀]
  have : NeZero (k : F₀) := ⟨natCast_ne_zero_of_powDiffCharBound hchar_F₀⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F₀ k
  have hζ : IsPrimitiveRoot (ι ζ₀) k := hζ₀.map_of_injective ι.injective
  obtain ⟨y₀, hy₀⟩ := ((powDiffCharBound_type0_spec k).2 F₀ hchar_F₀).1 hk
  refine ⟨ι y₀, ?_⟩
  rw [powDiffMultiset_map_ringHom ι hζ₀ hζ,
    Multiset.count_map_eq_count' (⇑ι) (powDiffMultiset k F₀) ι.injective y₀, hy₀]

private lemma stabilizer_of_charBound_via_subfield {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {F : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) {μ : F} (hμ0 : μ ≠ 0)
    (hstab : (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F) :
    (Even k → μ = 1) ∧ (Odd k → μ = 1 ∨ μ = -1) := by
  classical
  obtain ⟨F₀, _, _, ι, hchar₀⟩ := exists_small_algClosed_subfield (F := F)
  have hchar_F₀ : ringChar F₀ = 0 ∨ powDiffCharBound k < ringChar F₀ := by rwa [hchar₀]
  have : NeZero (k : F₀) := ⟨natCast_ne_zero_of_powDiffCharBound hchar_F₀⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F₀ k
  have hζ : IsPrimitiveRoot (ι ζ₀) k := hζ₀.map_of_injective ι.injective
  have hmap_eq := powDiffMultiset_map_ringHom ι hζ₀ hζ
  obtain ⟨y₀, hy₀⟩ := ((powDiffCharBound_type0_spec k).2 F₀ hchar_F₀).1 hk
  have hy₀_mem : y₀ ∈ powDiffMultiset k F₀ := Multiset.count_pos.mp (by omega)
  have hy₀_ne : y₀ ≠ 0 := (mem_powDiffMultiset_iff.mp hy₀_mem).1
  have hμy_mem : μ * ι y₀ ∈ powDiffMultiset k F := by
    rw [← hstab]
    exact Multiset.mem_map_of_mem _ (by rw [hmap_eq]; exact Multiset.mem_map_of_mem _ hy₀_mem)
  rw [hmap_eq, Multiset.mem_map] at hμy_mem
  rcases hμy_mem with ⟨z₀, _, hz₀_eq⟩
  let μ₀ : F₀ := z₀ * y₀⁻¹
  have hι_μ₀ : ι μ₀ = μ := by
    dsimp only [μ₀]
    rw [map_mul, map_inv₀, hz₀_eq,
      mul_inv_cancel_right₀ ((map_ne_zero_iff ι ι.injective).mpr hy₀_ne)]
  have hμ₀0 : μ₀ ≠ 0 := fun h0 ↦ hμ0 (by rw [← hι_μ₀, h0, map_zero])
  have hstab₀ : (powDiffMultiset k F₀).map (μ₀ * ·) = powDiffMultiset k F₀ := by
    have hinj : Function.Injective (Multiset.map ι) := Multiset.map_injective ι.injective
    have hfn : (ι ∘ fun x : F₀ ↦ μ₀ * x) = (fun y : F ↦ μ * y) ∘ ι := by ext x; simp [hι_μ₀]
    exact hinj (by rw [Multiset.map_map, hfn, ← Multiset.map_map, ← hmap_eq, hstab])
  have hres₀ := ((powDiffCharBound_type0_spec k).2 F₀ hchar_F₀).2 hk μ₀ hμ₀0 hstab₀
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · rw [← hι_μ₀, hres₀.1 heven, map_one]
  · rcases hres₀.2 hodd with h1 | hm1
    · exact Or.inl (by rw [← hι_μ₀, h1, map_one])
    · exact Or.inr (by rw [← hι_μ₀, hm1, map_neg, map_one])

/-- For every even integer $k \ge 2$ and every algebraically closed field $F$ whose characteristic
$p = \mathrm{char}(F)$ satisfies $p = 0$ or $p > P_0(k)$ (where $P_0(k)$ is
`rootsOfUnity.powDiffCharBound k`), any nonzero $\mu \in F^\times$ satisfying
$\mu \cdot S_k(F) = S_k(F)$ equals $1$. -/
theorem mul_stabilizer_powDiffMultiset_of_even_of_charBound {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (heven : Even k) {F : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) {μ : F} (hμ0 : μ ≠ 0)
    (hstab : (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F) : μ = 1 :=
  (stabilizer_of_charBound_via_subfield hk hchar hμ0 hstab).1 heven

/-- Complete characterization of the nonzero multiplicative stabilizer of
`rootsOfUnity.powDiffMultiset k F` for even $k \ge 2$ over any algebraically closed field $F$
whose characteristic $p = \mathrm{char}(F)$ satisfies $p = 0$ or $p > P_0(k)$: a nonzero
$\mu \in F^\times$ satisfies $\mu \cdot S_k(F) = S_k(F)$ if and only if $\mu = 1$. -/
theorem mul_stabilizer_powDiffMultiset_iff_of_even_of_charBound {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (heven : Even k) {F : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) {μ : F} (hμ0 : μ ≠ 0) :
    (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F ↔ μ = 1 :=
  ⟨mul_stabilizer_powDiffMultiset_of_even_of_charBound hk heven hchar hμ0, fun h ↦ by simp [h]⟩

/-- For every odd integer $k \ge 2$ and every algebraically closed field $F$ whose characteristic
$p = \mathrm{char}(F)$ satisfies $p = 0$ or $p > P_0(k)$ (where $P_0(k)$ is
`rootsOfUnity.powDiffCharBound k`), any nonzero $\mu \in F^\times$ satisfying
$\mu \cdot S_k(F) = S_k(F)$ equals $1$ or $-1$. -/
theorem mul_stabilizer_powDiffMultiset_of_odd_of_charBound {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hodd : Odd k) {F : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) {μ : F} (hμ0 : μ ≠ 0)
    (hstab : (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F) : μ = 1 ∨ μ = -1 :=
  (stabilizer_of_charBound_via_subfield hk hchar hμ0 hstab).2 hodd

/-- Complete characterization of the nonzero multiplicative stabilizer of
`rootsOfUnity.powDiffMultiset k F` for odd $k \ge 2$ over any algebraically closed field $F$
whose characteristic $p = \mathrm{char}(F)$ satisfies $p = 0$ or $p > P_0(k)$: a nonzero
$\mu \in F^\times$ satisfies $\mu \cdot S_k(F) = S_k(F)$ if and only if $\mu = 1$ or $\mu = -1$. -/
theorem mul_stabilizer_powDiffMultiset_iff_of_odd_of_charBound {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hodd : Odd k) {F : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F = 0 ∨ powDiffCharBound k < ringChar F) {μ : F} (hμ0 : μ ≠ 0) :
    (powDiffMultiset k F).map (μ * ·) = powDiffMultiset k F ↔ μ = 1 ∨ μ = -1 := by
  refine ⟨mul_stabilizer_powDiffMultiset_of_odd_of_charBound hk hodd hchar hμ0, ?_⟩
  rintro (rfl | rfl)
  · simp
  · exact neg_one_mul_powDiffMultiset_of_odd hodd

end rootsOfUnity

end CyclotomicTransfer
