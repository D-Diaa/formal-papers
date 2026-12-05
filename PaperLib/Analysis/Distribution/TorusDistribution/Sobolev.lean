module

public import PaperLib.Analysis.Distribution.TorusDistribution.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Real-Order Periodic Sobolev Spaces on the Unit Torus

This module develops the Japanese bracket weight, Peetre's inequality, critical lattice
summability thresholds, and the Hilbert-space structure of real-order periodic Sobolev spaces
`PaperLib.UnitAddTorus.TorusRealSobolev d s` ($H^s(\mathbb{T}^d)$ for arbitrary $s \in \mathbb{R}$)
inside `PaperLib.UnitAddTorus.TorusDistribution d`, together with the unitary weighted-$\ell^2$
Fourier isomorphism, Fourier synthesis, density of smooth periodic test functions, and dominated
modal convergence.

## Main declarations

* `PaperLib.UnitAddTorus.torusJapaneseBracket`,
  `PaperLib.UnitAddTorus.one_le_torusJapaneseBracket`,
  `PaperLib.UnitAddTorus.one_add_norm_le_sqrt_two_mul_torusJapaneseBracket`,
  `PaperLib.UnitAddTorus.torusJapaneseBracket_le_sqrt_card_add_one_mul`,
  `PaperLib.UnitAddTorus.torusJapaneseBracket_rpow_add_le`,
  `PaperLib.UnitAddTorus.summable_torusJapaneseBracket_rpow_iff`,
  `PaperLib.UnitAddTorus.summable_torusJapaneseBracket_rpow_of_lt`: Japanese bracket, comparison
  with `1 + ‖k‖`, Peetre's inequality, and critical summability threshold $s < -d / 2$.
* `PaperLib.UnitAddTorus.MemTorusRealSobolev`, `PaperLib.UnitAddTorus.TorusRealSobolev`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.toSeq`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.hasSum_inner`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.hasSum_norm_sq`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.mul_norm_fourierCoeff_le_norm`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.ofFourierCoeffs`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.weightedFourierIso`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.instCompleteSpace`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.monomial`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.ofSmooth`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.freqTrunc`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.tendsto_freqTrunc`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.dense_range_ofSmooth`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.tendsto_of_dominated_fourierCoeff`: real-order Sobolev
  Hilbert space structure, Parseval/Plancherel identities, Fourier synthesis, weighted $\ell^2$
  unitary isomorphism, density of smooth test functions, and dominated modal convergence.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus TauCeti.UnitAddTorus

/-! ### 1. Japanese Bracket, Peetre's Inequality, and Lattice Summability -/

section JapaneseBracket

variable {d : Type*} [Fintype d]

/-- The **Japanese bracket** $\langle k \rangle = (1 + \sum_i k_i^2)^{1/2}$ of a lattice frequency
`k : d → ℤ`. -/
def torusJapaneseBracket (k : d → ℤ) : ℝ :=
  Real.sqrt (1 + ∑ i : d, (k i : ℝ) ^ 2)

/-- Definitional unfolding of `torusJapaneseBracket`. -/
theorem torusJapaneseBracket_def (k : d → ℤ) :
    torusJapaneseBracket k = Real.sqrt (1 + ∑ i : d, (k i : ℝ) ^ 2) := by
  rfl

private lemma one_add_sum_sq_pos (k : d → ℤ) : 0 < 1 + ∑ i : d, (k i : ℝ) ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every Japanese bracket satisfies `1 ≤ torusJapaneseBracket k`. -/
theorem one_le_torusJapaneseBracket (k : d → ℤ) : 1 ≤ torusJapaneseBracket k := by
  rw [torusJapaneseBracket_def, Real.le_sqrt zero_le_one (one_add_sum_sq_pos k).le, one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every Japanese bracket is strictly positive. -/
theorem torusJapaneseBracket_pos (k : d → ℤ) : 0 < torusJapaneseBracket k :=
  zero_lt_one.trans_le (one_le_torusJapaneseBracket k)

/-- Every Japanese bracket is nonnegative. -/
theorem torusJapaneseBracket_nonneg (k : d → ℤ) : 0 ≤ torusJapaneseBracket k :=
  (torusJapaneseBracket_pos k).le

/-- Squaring `torusJapaneseBracket k` recovers `1 + ∑ i, (k i : ℝ) ^ 2`. -/
@[simp, grind =]
theorem torusJapaneseBracket_sq (k : d → ℤ) :
    torusJapaneseBracket k ^ 2 = 1 + ∑ i : d, (k i : ℝ) ^ 2 :=
  Real.sq_sqrt (one_add_sum_sq_pos k).le

@[simp, grind =]
theorem torusJapaneseBracket_zero : torusJapaneseBracket (0 : d → ℤ) = 1 := by
  simp [torusJapaneseBracket_def]

@[simp, grind =]
theorem torusJapaneseBracket_neg (k : d → ℤ) :
    torusJapaneseBracket (-k) = torusJapaneseBracket k := by
  simp [torusJapaneseBracket_def]

private lemma norm_sq_le_sum_sq (k : d → ℤ) : ‖k‖ ^ 2 ≤ ∑ i : d, (k i : ℝ) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty d with hd | hd
  · have hk0 : k = 0 := Subsingleton.elim k 0
    simp [hk0]
  · obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i : d ↦ ‖k i‖₊
    have hnorm : ‖k‖ = |(k i₀ : ℝ)| := by
      rw [← coe_nnNorm, Pi.nnNorm_def, hi₀, coe_nnNorm, Int.norm_eq_abs]
    rw [hnorm, sq_abs]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀)

private lemma sum_sq_le_card_mul_norm_sq (k : d → ℤ) :
    ∑ i : d, (k i : ℝ) ^ 2 ≤ Fintype.card d * ‖k‖ ^ 2 := by
  calc
    ∑ i : d, (k i : ℝ) ^ 2 ≤ ∑ _i : d, ‖k‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |(k i : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = Fintype.card d * ‖k‖ ^ 2 := by simp

/-- **Lower comparison with `1 + ‖k‖`.** For every `k : d → ℤ`,
`1 + ‖k‖ ≤ √2 * torusJapaneseBracket k`. -/
theorem one_add_norm_le_sqrt_two_mul_torusJapaneseBracket (k : d → ℤ) :
    1 + ‖k‖ ≤ Real.sqrt 2 * torusJapaneseBracket k := by
  have hsq : (1 + ‖k‖) ^ 2 ≤ (Real.sqrt 2 * torusJapaneseBracket k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), torusJapaneseBracket_sq]
    have h1 := norm_sq_le_sum_sq k
    nlinarith [sq_nonneg (‖k‖ - 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg k)) hsq

/-- **Upper comparison with `1 + ‖k‖`.** For every `k : d → ℤ`,
`torusJapaneseBracket k ≤ √(card d + 1) * (1 + ‖k‖)`. -/
theorem torusJapaneseBracket_le_sqrt_card_add_one_mul (k : d → ℤ) :
    torusJapaneseBracket k ≤ Real.sqrt (Fintype.card d + 1) * (1 + ‖k‖) := by
  have hsq : torusJapaneseBracket k ^ 2 ≤ (Real.sqrt (Fintype.card d + 1) * (1 + ‖k‖)) ^ 2 := by
    rw [torusJapaneseBracket_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := sum_sq_le_card_mul_norm_sq k
    have hk : 0 ≤ ‖k‖ := norm_nonneg k
    have hd : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma torusJapaneseBracket_add_le_base (k m : d → ℤ) :
    torusJapaneseBracket (k + m) ≤
      Real.sqrt 2 * torusJapaneseBracket k * torusJapaneseBracket m := by
  have hsq : torusJapaneseBracket (k + m) ^ 2 ≤
      (Real.sqrt 2 * torusJapaneseBracket k * torusJapaneseBracket m) ^ 2 := by
    rw [torusJapaneseBracket_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      torusJapaneseBracket_sq, torusJapaneseBracket_sq]
    have hsum : ∑ i : d, ((k + m) i : ℝ) ^ 2 ≤
        2 * ∑ i : d, (k i : ℝ) ^ 2 + 2 * ∑ i : d, (m i : ℝ) ^ 2 := by
      have hsub : ∑ i : d, ((k + m) i : ℝ) ^ 2 ≤
          ∑ i : d, (2 * (k i : ℝ) ^ 2 + 2 * (m i : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.add_apply, Int.cast_add]
        nlinarith [sq_nonneg ((k i : ℝ) - (m i : ℝ))]
      refine hsub.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hk0 : 0 ≤ ∑ i : d, (k i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm0 : 0 ≤ ∑ i : d, (m i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg k))
      (torusJapaneseBracket_nonneg m)) hsq

/-- **Peetre's inequality** on the integer lattice: for all `k, m : d → ℤ` and `s : ℝ`,
`torusJapaneseBracket (k + m) ^ s ≤ 2 ^ (|s| / 2) * torusJapaneseBracket k ^ s *
torusJapaneseBracket m ^ |s|`. -/
theorem torusJapaneseBracket_rpow_add_le (k m : d → ℤ) (s : ℝ) :
    torusJapaneseBracket (k + m) ^ s ≤
      (2 : ℝ) ^ (|s| / 2) * torusJapaneseBracket k ^ s * torusJapaneseBracket m ^ |s| := by
  have hsqrt2 : Real.sqrt 2 ^ |s| = (2 : ℝ) ^ (|s| / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
  rcases le_or_gt 0 s with hs | hs
  · have habs : |s| = s := abs_of_nonneg hs
    rw [habs] at hsqrt2 ⊢
    calc
      torusJapaneseBracket (k + m) ^ s
          ≤ (Real.sqrt 2 * torusJapaneseBracket k * torusJapaneseBracket m) ^ s :=
        Real.rpow_le_rpow (torusJapaneseBracket_nonneg _) (torusJapaneseBracket_add_le_base k m) hs
      _ = (Real.sqrt 2 * torusJapaneseBracket k) ^ s * torusJapaneseBracket m ^ s :=
        Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg k))
          (torusJapaneseBracket_nonneg m)
      _ = Real.sqrt 2 ^ s * torusJapaneseBracket k ^ s * torusJapaneseBracket m ^ s := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg k)]
      _ = (2 : ℝ) ^ (s / 2) * torusJapaneseBracket k ^ s * torusJapaneseBracket m ^ s := by
        rw [hsqrt2]
  · have habs : |s| = -s := abs_of_neg hs
    have hpos_neg_s : 0 ≤ -s := by linarith
    have hbase := torusJapaneseBracket_add_le_base (k + m) (-m)
    rw [add_neg_cancel_right, torusJapaneseBracket_neg] at hbase
    have hrpow : torusJapaneseBracket k ^ (-s) ≤
        (2 : ℝ) ^ (|s| / 2) * torusJapaneseBracket (k + m) ^ (-s) *
          torusJapaneseBracket m ^ |s| := by
      calc
        torusJapaneseBracket k ^ (-s)
            ≤ (Real.sqrt 2 * torusJapaneseBracket (k + m) * torusJapaneseBracket m) ^ (-s) :=
          Real.rpow_le_rpow (torusJapaneseBracket_nonneg _) hbase hpos_neg_s
        _ = (Real.sqrt 2 * torusJapaneseBracket (k + m)) ^ (-s) *
              torusJapaneseBracket m ^ (-s) :=
          Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg (k + m)))
            (torusJapaneseBracket_nonneg m)
        _ = Real.sqrt 2 ^ |s| * torusJapaneseBracket (k + m) ^ (-s) *
              torusJapaneseBracket m ^ |s| := by
          rw [Real.mul_rpow (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg (k + m)), habs]
        _ = (2 : ℝ) ^ (|s| / 2) * torusJapaneseBracket (k + m) ^ (-s) *
              torusJapaneseBracket m ^ |s| := by rw [hsqrt2]
    have hkp : 0 < torusJapaneseBracket k ^ (-s) :=
      Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) _
    have hkmp : 0 < torusJapaneseBracket (k + m) ^ (-s) :=
      Real.rpow_pos_of_pos (torusJapaneseBracket_pos (k + m)) _
    rw [show s = -(-s) by ring, Real.rpow_neg (torusJapaneseBracket_nonneg (k + m)),
      Real.rpow_neg (torusJapaneseBracket_nonneg k)]
    rw [inv_le_iff_one_le_mul₀ hkmp]
    have hmul := mul_le_mul_of_nonneg_left hrpow (inv_nonneg.2 hkp.le)
    rw [inv_mul_cancel₀ hkp.ne'] at hmul
    refine hmul.trans_eq ?_
    ring_nf

/-- **Critical lattice summability threshold for the Japanese bracket.** In positive dimension
`[Nonempty d]`, the lattice series `∑ k : d → ℤ, torusJapaneseBracket k ^ (2 * s)` is summable if
and only if `s < -(card d : ℝ) / 2`. -/
theorem summable_torusJapaneseBracket_rpow_iff [Nonempty d] {s : ℝ} :
    (Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s)) ↔
      s < -(Fintype.card d : ℝ) / 2 := by
  constructor
  · intro hsum
    by_contra hnot
    push Not at hnot
    rcases le_or_gt 0 s with hs0 | hs0
    · classical
      obtain ⟨i₀⟩ := ‹Nonempty d›
      have hinj : Function.Injective (fun n : ℕ ↦ (Pi.single i₀ (n : ℤ) : d → ℤ)) :=
        fun a b hab ↦ by
          have := congr_fun hab i₀
          simpa using this
      have hsub := hsum.comp_injective hinj
      have hge1 (n : ℕ) :
          (1 : ℝ) ≤ torusJapaneseBracket (Pi.single i₀ (n : ℤ) : d → ℤ) ^ (2 * s) :=
        Real.one_le_rpow (one_le_torusJapaneseBracket _) (by linarith)
      have hlim := hsub.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num)
      have hlt := hN N le_rfl
      dsimp only [Function.comp_apply] at hlt
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg _) _)] at hlt
      linarith [hge1 N]
    · classical
      let m_of : (d → ℤ) → ℕ := fun k ↦ Finset.sup Finset.univ fun i : d ↦ (k i).natAbs
      have hm_norm (k : d → ℤ) : (m_of k : ℝ) = ‖k‖ := by
        obtain ⟨i₀, -, hi₀⟩ :=
          Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i : d ↦ (k i).natAbs
        have hi₀' : ‖k‖ = |(k i₀ : ℝ)| := by
          apply le_antisymm
          · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j ↦ ?_
            have hj : (k j).natAbs ≤ (k i₀).natAbs := by
              rw [← hi₀]; exact Finset.le_sup (f := fun i : d ↦ (k i).natAbs) (Finset.mem_univ j)
            have hj' : ((k j).natAbs : ℝ) ≤ ((k i₀).natAbs : ℝ) := Nat.cast_le.2 hj
            simpa only [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs] using hj'
          · simpa only [Int.norm_eq_abs] using norm_le_pi_norm k i₀
        have hm_eq : m_of k = (k i₀).natAbs := hi₀
        rw [hm_eq, hi₀', Nat.cast_natAbs, Int.cast_abs]
      let box : ℕ → Finset (d → ℤ) :=
        fun n ↦ Fintype.piFinset fun _ : d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
      have hbox_mem (n : ℕ) (k : d → ℤ) : k ∈ box n ↔ m_of k ≤ n := by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, m_of, Finset.sup_le_iff,
          Finset.mem_univ, forall_true_left]
        refine forall_congr' fun i ↦ ?_
        omega
      have hbox_card (n : ℕ) : (box n).card = (2 * n + 1) ^ Fintype.card d := by
        simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
        congr 1
        rw [Int.card_Icc]
        omega
      let shell : ℕ → Finset (d → ℤ) := fun n ↦ box (n + 1) \ box n
      have hshell_disj : Pairwise fun a b : ℕ ↦ Disjoint (shell a) (shell b) := by
        intro a b hab
        rw [Finset.disjoint_left]
        intro k hka hkb
        rw [Finset.mem_sdiff, hbox_mem, hbox_mem] at hka hkb
        omega
      have hshell_card_ge (n : ℕ) : (n + 1) ^ (Fintype.card d - 1) ≤ (shell n).card := by
        have hsub : box n ⊆ box (n + 1) := fun k hk ↦ by
          rw [hbox_mem] at hk ⊢; omega
        rw [Finset.card_sdiff_of_subset hsub, hbox_card (n + 1), hbox_card n]
        have hd_pos : 1 ≤ Fintype.card d := Fintype.card_pos
        set r := Fintype.card d - 1
        have hrd : Fintype.card d = r + 1 := (Nat.sub_add_cancel hd_pos).symm
        rw [hrd]
        have h1 : (2 * n + 1) ^ (r + 1) + (2 * (n + 1) + 1) ^ r ≤
            (2 * (n + 1) + 1) ^ (r + 1) := by
          calc
            (2 * n + 1) ^ (r + 1) + (2 * (n + 1) + 1) ^ r
                ≤ (2 * (n + 1) + 1) ^ r * (2 * n + 1) + (2 * (n + 1) + 1) ^ r := by
              rw [pow_succ]
              exact Nat.add_le_add_right
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)) _
            _ = (2 * (n + 1) + 1) ^ r * (2 * n + 2) := by ring
            _ ≤ (2 * (n + 1) + 1) ^ r * (2 * (n + 1) + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            _ = (2 * (n + 1) + 1) ^ (r + 1) := (pow_succ _ _).symm
        have h2 : (n + 1) ^ r ≤ (2 * (n + 1) + 1) ^ r := Nat.pow_le_pow_left (by omega) r
        omega
      let C_lo : ℝ := (Real.sqrt (Fintype.card d + 1) * 2) ^ (2 * s)
      have hC_lo_pos : 0 < C_lo := Real.rpow_pos_of_pos (by positivity) _
      have hshell_term_ge (n : ℕ) (k : d → ℤ) (hk : k ∈ shell n) :
          C_lo * ((n + 1 : ℕ) : ℝ) ^ (2 * s) ≤ torusJapaneseBracket k ^ (2 * s) := by
        rw [Finset.mem_sdiff, hbox_mem, hbox_mem] at hk
        have hmk : m_of k = n + 1 := by omega
        have hnorm_eq : ‖k‖ = ((n + 1 : ℕ) : ℝ) := by rw [← hm_norm, hmk]
        have hjb_le : torusJapaneseBracket k ≤
            Real.sqrt (Fintype.card d + 1) * 2 * ((n + 1 : ℕ) : ℝ) := by
          calc
            torusJapaneseBracket k ≤ Real.sqrt (Fintype.card d + 1) * (1 + ‖k‖) :=
              torusJapaneseBracket_le_sqrt_card_add_one_mul k
            _ = Real.sqrt (Fintype.card d + 1) * (1 + ((n + 1 : ℕ) : ℝ)) := by rw [hnorm_eq]
            _ ≤ Real.sqrt (Fintype.card d + 1) * (2 * ((n + 1 : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              push_cast; linarith
            _ = Real.sqrt (Fintype.card d + 1) * 2 * ((n + 1 : ℕ) : ℝ) := by ring
        have h2s_neg : 2 * s ≤ 0 := by linarith
        have hrpow := Real.rpow_le_rpow_of_nonpos (torusJapaneseBracket_pos k) hjb_le h2s_neg
        rwa [Real.mul_rpow (by positivity) (by positivity)] at hrpow
      have hp_sum : Summable fun n : ℕ ↦
          C_lo * ((n + 1 : ℕ) : ℝ) ^ ((Fintype.card d - 1 : ℕ) + 2 * s) := by
        refine summable_of_sum_range_le (c := ∑' k : d → ℤ, torusJapaneseBracket k ^ (2 * s))
          (fun _ ↦ by positivity) fun M ↦ ?_
        calc
          ∑ n ∈ Finset.range M,
              C_lo * ((n + 1 : ℕ) : ℝ) ^ ((Fintype.card d - 1 : ℕ) + 2 * s)
              ≤ ∑ n ∈ Finset.range M, ∑ k ∈ shell n, torusJapaneseBracket k ^ (2 * s) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            calc
              C_lo * ((n + 1 : ℕ) : ℝ) ^ ((Fintype.card d - 1 : ℕ) + 2 * s)
                  = (((n + 1) ^ (Fintype.card d - 1) : ℕ) : ℝ) *
                      (C_lo * ((n + 1 : ℕ) : ℝ) ^ (2 * s)) := by
                rw [Real.rpow_add (by positivity), Real.rpow_natCast]
                push_cast; ring
              _ ≤ (shell n).card * (C_lo * ((n + 1 : ℕ) : ℝ) ^ (2 * s)) := by
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hshell_card_ge n)) (by positivity)
              _ = ∑ _k ∈ shell n, C_lo * ((n + 1 : ℕ) : ℝ) ^ (2 * s) := by simp
              _ ≤ ∑ k ∈ shell n, torusJapaneseBracket k ^ (2 * s) :=
                Finset.sum_le_sum (hshell_term_ge n)
          _ = ∑ k ∈ (Finset.range M).biUnion shell, torusJapaneseBracket k ^ (2 * s) := by
            rw [Finset.sum_biUnion]
            intro a _ b _ hab
            exact hshell_disj hab
          _ ≤ ∑' k : d → ℤ, torusJapaneseBracket k ^ (2 * s) :=
            hsum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (torusJapaneseBracket_nonneg _) _
      have hp_shift : Summable fun n : ℕ ↦
          ((n + 1 : ℕ) : ℝ) ^ (((Fintype.card d - 1 : ℕ) : ℝ) + 2 * s) := by
        simpa [← mul_assoc, inv_mul_cancel₀ hC_lo_pos.ne'] using hp_sum.mul_left C_lo⁻¹
      have hp_nat : Summable fun n : ℕ ↦
          (n : ℝ) ^ (((Fintype.card d - 1 : ℕ) : ℝ) + 2 * s) := by
        rwa [← summable_nat_add_iff 1]
      have hexp := Real.summable_nat_rpow.1 hp_nat
      have hd1 : ((Fintype.card d - 1 : ℕ) : ℝ) = (Fintype.card d : ℝ) - 1 := by
        have hd_pos : 1 ≤ Fintype.card d := Fintype.card_pos
        simpa using Nat.cast_sub hd_pos
      linarith
  · intro hs
    have h2s_neg : 2 * s < -(Fintype.card d : ℝ) := by linarith
    have h2s_nonpos : 2 * s ≤ 0 := by
      have hd0 : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
      linarith
    refine Summable.of_norm_bounded_eventually
      (TauCeti.summable_pi_int_norm_rpow (2 * s) h2s_neg) ?_
    filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with k hk
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hnorm_le_jb : ‖k‖ ≤ torusJapaneseBracket k := by
      have hsq : ‖k‖ ^ 2 ≤ torusJapaneseBracket k ^ 2 := by
        rw [torusJapaneseBracket_sq]
        linarith [norm_sq_le_sum_sq k]
      exact le_of_pow_le_pow_left₀ two_ne_zero (torusJapaneseBracket_nonneg k) hsq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)]
    exact Real.rpow_le_rpow_of_nonpos hk_pos hnorm_le_jb h2s_nonpos

/-- For every dimension `d` (including `d = 0`), `∑ k : d → ℤ, torusJapaneseBracket k ^ (2 * s)` is
summable whenever `s < -(card d : ℝ) / 2`. -/
theorem summable_torusJapaneseBracket_rpow_of_lt {s : ℝ} (hs : s < -(Fintype.card d : ℝ) / 2) :
    Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have : Finite (d → ℤ) := inferInstance
    exact Summable.of_finite
  · exact summable_torusJapaneseBracket_rpow_iff.2 hs

end JapaneseBracket

/-! ### 2. Real-Order Periodic Sobolev Spaces $H^s(\mathbb{T}^d)$ and Hilbert Completeness -/

section SobolevSpace

/-- Membership predicate for the **real-order periodic Sobolev space** $H^s(\mathbb{T}^d)$:
`u : TorusDistribution d` satisfies `∑ k, ⟨k⟩^{2s} ‖u.fourierCoeff k‖² < ∞`. -/
def MemTorusRealSobolev {d : Type*} [Fintype d] (s : ℝ) (u : TorusDistribution d) : Prop :=
  Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖u.fourierCoeff k‖ ^ 2

/-- Definitional unfolding of `MemTorusRealSobolev`. -/
theorem memTorusRealSobolev_def {d : Type*} [Fintype d] (s : ℝ) (u : TorusDistribution d) :
    MemTorusRealSobolev s u =
      Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖u.fourierCoeff k‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem memTorusRealSobolev_iff {d : Type*} [Fintype d] {s : ℝ} {u : TorusDistribution d} :
    MemTorusRealSobolev s u ↔
      Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖u.fourierCoeff k‖ ^ 2 := by
  rfl

section PredicateProps

variable {d : Type*} [Fintype d] {s : ℝ}

theorem memTorusRealSobolev_zero : MemTorusRealSobolev s (0 : TorusDistribution d) := by
  rw [memTorusRealSobolev_iff]; simp

theorem MemTorusRealSobolev.add {u v : TorusDistribution d}
    (hu : MemTorusRealSobolev s u) (hv : MemTorusRealSobolev s v) :
    MemTorusRealSobolev s (u + v) := by
  rw [memTorusRealSobolev_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  rw [TorusDistribution.fourierCoeff_add]
  have hw : 0 ≤ torusJapaneseBracket k ^ (2 * s) :=
    Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _
  have htri : ‖u.fourierCoeff k + v.fourierCoeff k‖ ^ 2 ≤
      2 * (‖u.fourierCoeff k‖ ^ 2 + ‖v.fourierCoeff k‖ ^ 2) := by
    have hle := norm_add_le (u.fourierCoeff k) (v.fourierCoeff k)
    nlinarith [norm_nonneg (u.fourierCoeff k + v.fourierCoeff k),
      sq_nonneg (‖u.fourierCoeff k‖ - ‖v.fourierCoeff k‖)]
  nlinarith

theorem MemTorusRealSobolev.smul (c : ℂ) {u : TorusDistribution d}
    (hu : MemTorusRealSobolev s u) : MemTorusRealSobolev s (c • u) := by
  rw [memTorusRealSobolev_iff] at hu ⊢
  refine (hu.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  rw [TorusDistribution.fourierCoeff_smul, norm_mul, mul_pow]
  ring

theorem MemTorusRealSobolev.neg {u : TorusDistribution d} (hu : MemTorusRealSobolev s u) :
    MemTorusRealSobolev s (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

theorem MemTorusRealSobolev.sub {u v : TorusDistribution d}
    (hu : MemTorusRealSobolev s u) (hv : MemTorusRealSobolev s v) :
    MemTorusRealSobolev s (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- **Monotonicity of Sobolev regularity.** If `r ≤ s`, then `H^s(\mathbb{T}^d) ⊆
H^r(\mathbb{T}^d)`. -/
theorem MemTorusRealSobolev.of_le {r : ℝ} (hrs : r ≤ s) {u : TorusDistribution d}
    (hu : MemTorusRealSobolev s u) : MemTorusRealSobolev r u := by
  rw [memTorusRealSobolev_iff] at hu ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
    (fun k ↦ ?_) hu
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_torusJapaneseBracket k) (by linarith)) (sq_nonneg _)

end PredicateProps

/-- The **real-order periodic Sobolev space** $H^s(\mathbb{T}^d)$ of regularity `s : ℝ` on
`UnitAddTorus d`, consisting of periodic distributions with square-summable $\langle k \rangle^s$
Fourier coefficients. -/
@[ext]
structure TorusRealSobolev (d : Type*) [Fintype d] (s : ℝ) where
  /-- The underlying periodic distribution in `TorusDistribution d`. -/
  val : TorusDistribution d
  /-- Square-summability of `⟨k⟩^s * u.fourierCoeff k`. -/
  mem : MemTorusRealSobolev s val

namespace TorusRealSobolev

variable {d : Type*} [Fintype d] {s : ℝ}

/-- `TorusRealSobolev.val` is injective. -/
theorem val_injective : Function.Injective (val : TorusRealSobolev d s → TorusDistribution d) :=
  fun _ _ h ↦ TorusRealSobolev.ext h

instance instZero : Zero (TorusRealSobolev d s) := ⟨⟨0, memTorusRealSobolev_zero⟩⟩

instance instAdd : Add (TorusRealSobolev d s) := ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add v.mem⟩⟩

instance instNeg : Neg (TorusRealSobolev d s) := ⟨fun u ↦ ⟨-u.val, u.mem.neg⟩⟩

instance instSub : Sub (TorusRealSobolev d s) := ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub v.mem⟩⟩

instance instSMulComplex : SMul ℂ (TorusRealSobolev d s) := ⟨fun c u ↦ ⟨c • u.val, u.mem.smul c⟩⟩

@[simp, grind =] theorem val_zero : (0 : TorusRealSobolev d s).val = 0 := rfl

@[simp, grind =] theorem val_add (u v : TorusRealSobolev d s) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg (u : TorusRealSobolev d s) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub (u v : TorusRealSobolev d s) : (u - v).val = u.val - v.val := rfl

@[simp, grind =]
theorem val_smul (c : ℂ) (u : TorusRealSobolev d s) : (c • u).val = c • u.val := rfl

instance instAddCommGroup : AddCommGroup (TorusRealSobolev d s) where
  add_assoc _ _ _ := TorusRealSobolev.ext (add_assoc _ _ _)
  zero_add _ := TorusRealSobolev.ext (zero_add _)
  add_zero _ := TorusRealSobolev.ext (add_zero _)
  neg_add_cancel _ := TorusRealSobolev.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TorusRealSobolev.ext (sub_eq_add_neg _ _)
  add_comm _ _ := TorusRealSobolev.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (TorusRealSobolev d s) :=
  val_injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp, grind =]
theorem val_sum {ι : Type*} (t : Finset ι) (f : ι → TorusRealSobolev d s) :
    (∑ i ∈ t, f i).val = ∑ i ∈ t, (f i).val := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

private theorem memℓp_weighted (u : TorusRealSobolev d s) :
    Memℓp (fun k : d → ℤ ↦ (torusJapaneseBracket k ^ s : ℝ) • u.val.fourierCoeff k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine u.mem.congr fun k ↦ ?_
  have hnn : 0 ≤ torusJapaneseBracket k ^ s :=
    Real.rpow_nonneg (torusJapaneseBracket_nonneg k) s
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg hnn, mul_pow,
    ← Real.rpow_natCast (torusJapaneseBracket k ^ s) 2,
    ← Real.rpow_mul (torusJapaneseBracket_nonneg k)]
  ring_nf

/-- Weighted Fourier sequence map `W_s : H^s(𝕋^d) →ₗ[ℂ] ℓ²(ℤ^d, ℂ)` sending `u` to
`k ↦ ⟨k⟩^s * u.val.fourierCoeff k`. -/
def toSeq : TorusRealSobolev d s →ₗ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ (torusJapaneseBracket k ^ s : ℝ) • u.val.fourierCoeff k, memℓp_weighted u⟩
  map_add' u v := by
    ext k
    simp only [lp.coeFn_add, Pi.add_apply, val_add, TorusDistribution.fourierCoeff_add, smul_add]
  map_smul' c u := by
    ext k
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, val_smul,
      TorusDistribution.fourierCoeff_smul]
    exact smul_comm (torusJapaneseBracket k ^ s) c (u.val.fourierCoeff k)

@[simp, grind =]
theorem toSeq_apply (u : TorusRealSobolev d s) (k : d → ℤ) :
    toSeq u k = ((torusJapaneseBracket k ^ s : ℝ) : ℂ) * u.val.fourierCoeff k := by
  simp [toSeq, Complex.real_smul]

/-- `toSeq` is injective by Fourier uniqueness of periodic distributions. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (s := s)) := by
  intro u v huv
  apply TorusRealSobolev.ext
  refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
  have hk : ((torusJapaneseBracket k ^ s : ℝ) : ℂ) * u.val.fourierCoeff k =
      ((torusJapaneseBracket k ^ s : ℝ) : ℂ) * v.val.fourierCoeff k := by
    simpa [toSeq_apply] using congr_arg (fun w : lp (fun _ : d → ℤ ↦ ℂ) 2 ↦ w k) huv
  have hpos : 0 < torusJapaneseBracket k ^ s :=
    Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) s
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') hk

instance instNormedAddCommGroup : NormedAddCommGroup (TorusRealSobolev d s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℂ (TorusRealSobolev d s) :=
  fast_instance% NormedSpace.induced ℂ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℂ (TorusRealSobolev d s) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (s := s))

/-- **Parseval formula on $H^s(\mathbb{T}^d)$.** The inner product `⟪u, v⟫_ℂ` expands as
`∑ k, ⟨k⟩^{2s} * conj (u.val.fourierCoeff k) * v.val.fourierCoeff k`. -/
theorem hasSum_inner (u v : TorusRealSobolev d s) :
    HasSum (fun k : d → ℤ ↦
      ((torusJapaneseBracket k ^ (2 * s) : ℝ) : ℂ) *
        ⟪u.val.fourierCoeff k, v.val.fourierCoeff k⟫_ℂ)
      ⟪u, v⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm
  simp only [toSeq_apply, RCLike.inner_apply, map_mul, conj_ofReal]
  have hpow : (torusJapaneseBracket k ^ s : ℝ) * (torusJapaneseBracket k ^ s : ℝ) =
      torusJapaneseBracket k ^ (2 * s) := by
    rw [← Real.rpow_add (torusJapaneseBracket_pos k), two_mul]
  calc
    ((torusJapaneseBracket k ^ s : ℝ) : ℂ) * v.val.fourierCoeff k *
        (((torusJapaneseBracket k ^ s : ℝ) : ℂ) * conj (u.val.fourierCoeff k))
        = (((torusJapaneseBracket k ^ s : ℝ) * (torusJapaneseBracket k ^ s : ℝ) : ℝ) : ℂ) *
            (v.val.fourierCoeff k * conj (u.val.fourierCoeff k)) := by
      push_cast; ring
    _ = ((torusJapaneseBracket k ^ (2 * s) : ℝ) : ℂ) *
          (v.val.fourierCoeff k * conj (u.val.fourierCoeff k)) := by rw [hpow]

/-- Inner product on `TorusRealSobolev d s` as an infinite series `tsum`. -/
theorem inner_eq_tsum (u v : TorusRealSobolev d s) :
    ⟪u, v⟫_ℂ = ∑' k : d → ℤ,
      ((torusJapaneseBracket k ^ (2 * s) : ℝ) : ℂ) *
        ⟪u.val.fourierCoeff k, v.val.fourierCoeff k⟫_ℂ :=
  (hasSum_inner u v).tsum_eq.symm

/-- **Plancherel formula on $H^s(\mathbb{T}^d)$.** The squared norm `‖u‖ ^ 2` equals the sum of
`⟨k⟩^{2s} * ‖u.val.fourierCoeff k‖ ^ 2`. -/
theorem hasSum_norm_sq (u : TorusRealSobolev d s) :
    HasSum (fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2)
      (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner u u)
  have hL : (fun k : d → ℤ ↦ Complex.reCLM (((torusJapaneseBracket k ^ (2 * s) : ℝ) : ℂ) *
        ⟪u.val.fourierCoeff k, u.val.fourierCoeff k⟫_ℂ)) =
      fun k ↦ torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 := by
    funext k
    have hi : ⟪u.val.fourierCoeff k, u.val.fourierCoeff k⟫_ℂ =
        ((‖u.val.fourierCoeff k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.reCLM_apply, hi, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

/-- Squared-norm `tsum` formula on `TorusRealSobolev d s`. -/
theorem norm_sq_eq_tsum (u : TorusRealSobolev d s) :
    ‖u‖ ^ 2 = ∑' k : d → ℤ, torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Modewise Sobolev Fourier bound `⟨k⟩^s * ‖u.val.fourierCoeff k‖ ≤ ‖u‖`. -/
theorem mul_norm_fourierCoeff_le_norm (u : TorusRealSobolev d s) (k : d → ℤ) :
    torusJapaneseBracket k ^ s * ‖u.val.fourierCoeff k‖ ≤ ‖u‖ := by
  have hts := hasSum_norm_sq u
  have hsq : (torusJapaneseBracket k ^ s * ‖u.val.fourierCoeff k‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ s) 2,
      ← Real.rpow_mul (torusJapaneseBracket_nonneg k), show s * (2 : ℕ) = 2 * s by push_cast; ring,
      ← hts.tsum_eq]
    exact hts.summable.le_tsum k fun m _ ↦
      mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg m) _) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) hsq

private theorem exists_poly_bound_of_weighted_summable {c : (d → ℤ) → ℂ}
    (hc : Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖c k‖ ^ 2) :
    ∃ (C : ℝ) (N : ℕ), ∀ k : d → ℤ, ‖c k‖ ≤ C * (1 + ‖k‖) ^ N := by
  let M : ℝ := Real.sqrt (∑' k : d → ℤ, torusJapaneseBracket k ^ (2 * s) * ‖c k‖ ^ 2)
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  refine ⟨M * Real.sqrt (Fintype.card d + 1) ^ N, N, fun k ↦ ?_⟩
  have hterm : (torusJapaneseBracket k ^ s * ‖c k‖) ^ 2 ≤ M ^ 2 := by
    have hsum_nonneg : 0 ≤ ∑' m : d → ℤ, torusJapaneseBracket m ^ (2 * s) * ‖c m‖ ^ 2 :=
      tsum_nonneg fun m ↦
        mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg m) _) (sq_nonneg _)
    rw [Real.sq_sqrt hsum_nonneg, mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ s) 2,
      ← Real.rpow_mul (torusJapaneseBracket_nonneg k), show s * (2 : ℕ) = 2 * s by push_cast; ring]
    exact hc.le_tsum k fun m _ ↦
      mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg m) _) (sq_nonneg _)
  have h1 : torusJapaneseBracket k ^ s * ‖c k‖ ≤ M :=
    le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hterm
  have hpos : 0 < torusJapaneseBracket k ^ s :=
    Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) s
  have h2 : ‖c k‖ ≤ M * torusJapaneseBracket k ^ (-s) := by
    rw [Real.rpow_neg (torusJapaneseBracket_nonneg k), ← div_eq_mul_inv, le_div_iff₀' hpos]
    exact h1
  have h3 : torusJapaneseBracket k ^ (-s) ≤
      Real.sqrt (Fintype.card d + 1) ^ N * (1 + ‖k‖) ^ N := by
    calc
      torusJapaneseBracket k ^ (-s)
          ≤ torusJapaneseBracket k ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_torusJapaneseBracket k) hN
      _ = torusJapaneseBracket k ^ N := Real.rpow_natCast _ N
      _ ≤ (Real.sqrt (Fintype.card d + 1) * (1 + ‖k‖)) ^ N :=
        pow_le_pow_left₀ (torusJapaneseBracket_nonneg k)
          (torusJapaneseBracket_le_sqrt_card_add_one_mul k) N
      _ = Real.sqrt (Fintype.card d + 1) ^ N * (1 + ‖k‖) ^ N := mul_pow _ _ N
  calc
    ‖c k‖ ≤ M * torusJapaneseBracket k ^ (-s) := h2
    _ ≤ M * (Real.sqrt (Fintype.card d + 1) ^ N * (1 + ‖k‖) ^ N) :=
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = M * Real.sqrt (Fintype.card d + 1) ^ N * (1 + ‖k‖) ^ N := by ring

/-- **Fourier synthesis in $H^s(\mathbb{T}^d)$.** Every sequence `c : (d → ℤ) → ℂ` with
`∑ k, ⟨k⟩^{2s} * ‖c k‖ ^ 2 < ∞` synthesizes a unique element `ofFourierCoeffs c hc` of
`TorusRealSobolev d s`. -/
def ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖c k‖ ^ 2) :
    TorusRealSobolev d s where
  val := TorusDistribution.ofFourierCoeffs c (exists_poly_bound_of_weighted_summable hc)
  mem := by
    rw [memTorusRealSobolev_iff]
    simpa only [TorusDistribution.fourierCoeff_ofFourierCoeffs] using hc

@[simp, grind =]
theorem fourierCoeff_ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : Summable fun k : d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖c k‖ ^ 2) (k : d → ℤ) :
    (ofFourierCoeffs c hc).val.fourierCoeff k = c k :=
  TorusDistribution.fourierCoeff_ofFourierCoeffs c _ k

end TorusRealSobolev

namespace TorusRealSobolev

/-- **Surjective complex-linear unitary isomorphism** `W_s : H^s(𝕋^d) ≃ₗᵢ[ℂ] ℓ²(ℤ^d, ℂ)`. -/
def weightedFourierIso (d : Type*) [Fintype d] (s : ℝ) :
    TorusRealSobolev d s ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toLinearEquiv :=
    { toSeq (d := d) (s := s) with
      invFun := fun y ↦
        ofFourierCoeffs (fun k ↦ ((torusJapaneseBracket k ^ (-s) : ℝ) : ℂ) * y k)
          (by
            have hy := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
            refine hy.congr fun k ↦ ?_
            have hnn : 0 ≤ torusJapaneseBracket k ^ (-s) :=
              Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _
            rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hnn, mul_pow,
              ← Real.rpow_natCast (torusJapaneseBracket k ^ (-s)) 2,
              ← Real.rpow_mul (torusJapaneseBracket_nonneg k), ← mul_assoc,
              ← Real.rpow_add (torusJapaneseBracket_pos k)]
            have hexp : 2 * s + -s * (2 : ℕ) = 0 := by push_cast; ring
            rw [hexp, Real.rpow_zero, one_mul])
      left_inv := fun u ↦ by
        apply TorusRealSobolev.ext
        refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
        rw [fourierCoeff_ofFourierCoeffs]
        change ((torusJapaneseBracket k ^ (-s) : ℝ) : ℂ) * toSeq u k = u.val.fourierCoeff k
        rw [toSeq_apply, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add (torusJapaneseBracket_pos k), neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one, one_mul]
      right_inv := fun y ↦ by
        ext k
        change toSeq (ofFourierCoeffs _ _) k = y k
        rw [toSeq_apply, fourierCoeff_ofFourierCoeffs, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add (torusJapaneseBracket_pos k), add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one, one_mul] }
  norm_map' _ := rfl

section

variable {d : Type*} [Fintype d] {s : ℝ}

@[simp, grind =]
theorem weightedFourierIso_apply (u : TorusRealSobolev d s) (k : d → ℤ) :
    weightedFourierIso d s u k =
      ((torusJapaneseBracket k ^ s : ℝ) : ℂ) * u.val.fourierCoeff k := by
  simp [weightedFourierIso, toSeq_apply]

@[simp, grind =]
theorem fourierCoeff_weightedFourierIso_symm (y : lp (fun _ : d → ℤ ↦ ℂ) 2) (k : d → ℤ) :
    ((weightedFourierIso d s).symm y).val.fourierCoeff k =
      ((torusJapaneseBracket k ^ (-s) : ℝ) : ℂ) * y k := by
  dsimp [weightedFourierIso, LinearIsometryEquiv.symm, LinearEquiv.symm]
  exact fourierCoeff_ofFourierCoeffs _ _ k

/-- `TorusRealSobolev d s` is a complete complex Hilbert space for every `s : ℝ`. -/
instance instCompleteSpace : CompleteSpace (TorusRealSobolev d s) :=
  ((weightedFourierIso d s).isometry.isUniformInducing.completeSpace_congr
    (weightedFourierIso d s).surjective).2 inferInstance

/-- Embedded smooth character `e_{k₀} ∈ H^s(\mathbb{T}^d)`. -/
def monomial (s : ℝ) (k₀ : d → ℤ) : TorusRealSobolev d s where
  val := TorusDistribution.ofSmooth (mFourierSmooth k₀)
  mem := by
    classical
    rw [memTorusRealSobolev_iff]
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [TorusDistribution.fourierCoeff_ofSmooth, coe_mFourierSmooth, mFourierCoeff_mFourier,
      Ne.symm hk]

@[simp, grind =]
theorem val_monomial (s : ℝ) (k₀ : d → ℤ) :
    (monomial s k₀).val = TorusDistribution.ofSmooth (mFourierSmooth k₀) := by
  dsimp [monomial]

@[grind =]
theorem fourierCoeff_monomial (s : ℝ) (k₀ k : d → ℤ) :
    (monomial s k₀).val.fourierCoeff k = if k = k₀ then 1 else 0 := by
  classical
  rw [val_monomial, TorusDistribution.fourierCoeff_ofSmooth, coe_mFourierSmooth,
    mFourierCoeff_mFourier, Pi.single_apply]

/-- Every smooth periodic function `φ : smoothFunctions d` belongs to `H^s(𝕋^d)` for all `s : ℝ`. -/
theorem memTorusRealSobolev_ofSmooth (s : ℝ) (φ : smoothFunctions d) :
    MemTorusRealSobolev s (TorusDistribution.ofSmooth φ) := by
  rw [memTorusRealSobolev_iff]
  obtain ⟨N, hN⟩ := exists_nat_ge (max 0 s)
  have hsN : s ≤ (N : ℝ) := (le_max_right 0 s).trans hN
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound φ.2 (N + Fintype.card d + 1)
  let C : ℝ := 2 ^ (N + Fintype.card d + 2) * M
  have hC0 : 0 ≤ C := by positivity [hM.nonneg]
  let A : ℝ := Real.sqrt (Fintype.card d + 1) ^ (2 * N) * C ^ 2
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
    (fun k ↦ ?_) (TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left A)
  have hjb : torusJapaneseBracket k ^ (2 * s) ≤
      Real.sqrt (Fintype.card d + 1) ^ (2 * N) * (1 + ‖k‖) ^ (2 * N) := by
    calc
      torusJapaneseBracket k ^ (2 * s)
          ≤ torusJapaneseBracket k ^ ((2 * N : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (one_le_torusJapaneseBracket k) ?_
        push_cast; linarith
      _ = torusJapaneseBracket k ^ (2 * N) := Real.rpow_natCast _ _
      _ ≤ (Real.sqrt (Fintype.card d + 1) * (1 + ‖k‖)) ^ (2 * N) :=
        pow_le_pow_left₀ (torusJapaneseBracket_nonneg k)
          (torusJapaneseBracket_le_sqrt_card_add_one_mul k) _
      _ = Real.sqrt (Fintype.card d + 1) ^ (2 * N) * (1 + ‖k‖) ^ (2 * N) := mul_pow _ _ _
  have hc_sq : ‖(TorusDistribution.ofSmooth φ).fourierCoeff k‖ ^ 2 ≤
      C ^ 2 * (((1 + ‖k‖) ^ (N + Fintype.card d + 1)) ^ 2)⁻¹ := by
    have h1 := one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv
      ((mem_smoothFunctions.1 φ.2).of_le (mod_cast le_top)) hM k
    have hbound : ‖(TorusDistribution.ofSmooth φ).fourierCoeff k‖ ≤
        C * ((1 + ‖k‖) ^ (N + Fintype.card d + 1))⁻¹ := by
      rw [TorusDistribution.fourierCoeff_ofSmooth]
      have hexp : N + Fintype.card d + 1 = N + (Fintype.card d + 1) := by omega
      rw [hexp, pow_add, mul_inv]
      have hposN : 0 < (1 + ‖k‖) ^ N := by positivity
      refine ((le_inv_mul_iff₀ hposN).2 h1).trans_eq ?_
      dsimp only [C]; ring
    calc
      ‖(TorusDistribution.ofSmooth φ).fourierCoeff k‖ ^ 2
          ≤ (C * ((1 + ‖k‖) ^ (N + Fintype.card d + 1))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = C ^ 2 * (((1 + ‖k‖) ^ (N + Fintype.card d + 1)) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
  calc
    torusJapaneseBracket k ^ (2 * s) * ‖(TorusDistribution.ofSmooth φ).fourierCoeff k‖ ^ 2
        ≤ (Real.sqrt (Fintype.card d + 1) ^ (2 * N) * (1 + ‖k‖) ^ (2 * N)) *
            (C ^ 2 * (((1 + ‖k‖) ^ (N + Fintype.card d + 1)) ^ 2)⁻¹) :=
      mul_le_mul hjb hc_sq (sq_nonneg _) (by positivity)
    _ = A * ((1 + ‖k‖) ^ (2 * N) * ((1 + ‖k‖) ^ (2 * (N + Fintype.card d + 1)))⁻¹) := by
      rw [← pow_mul, mul_comm (N + Fintype.card d + 1) 2]; dsimp only [A]; ring
    _ ≤ A * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hpos1 : 0 < (1 + ‖k‖) ^ (2 * N) := by positivity
      have hexp : 2 * (N + Fintype.card d + 1) = 2 * N + 2 * (Fintype.card d + 1) := by ring
      rw [hexp, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos1.ne', one_mul]
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_right₀ (by linarith [norm_nonneg k]) (by omega)

/-- Embedding of `smoothFunctions d` into `TorusRealSobolev d s`. -/
def ofSmooth (s : ℝ) : smoothFunctions d →ₗ[ℂ] TorusRealSobolev d s where
  toFun φ := ⟨TorusDistribution.ofSmooth φ, memTorusRealSobolev_ofSmooth s φ⟩
  map_add' φ ψ := TorusRealSobolev.ext (TorusDistribution.ofSmooth_add φ ψ)
  map_smul' c φ := TorusRealSobolev.ext (TorusDistribution.ofSmooth_smul c φ)

@[simp, grind =]
theorem val_ofSmooth (s : ℝ) (φ : smoothFunctions d) :
    (ofSmooth s φ).val = TorusDistribution.ofSmooth φ := by
  dsimp [ofSmooth]

/-- Cubic frequency truncation $S_R u = \sum_{\|k\|_\infty \le R} \widehat{u}(k)\,e_k$ in
`TorusRealSobolev d s`. -/
def freqTrunc (R : ℕ) (u : TorusRealSobolev d s) : TorusRealSobolev d s := by
  classical
  exact ∑ k ∈ (Fintype.piFinset fun _ : d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)),
    u.val.fourierCoeff k • monomial s k

private lemma mem_freqBox_iff [DecidableEq d] (R : ℕ) (k : d → ℤ) :
    k ∈ (Fintype.piFinset fun _ : d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)) ↔ ‖k‖ ≤ R := by
  rw [Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc, Int.norm_eq_abs, ← Int.cast_natCast, ← Int.cast_abs]
  norm_cast
  exact abs_le.symm

@[simp]
theorem fourierCoeff_freqTrunc (R : ℕ) (u : TorusRealSobolev d s) (k : d → ℤ) :
    (freqTrunc R u).val.fourierCoeff k = if ‖k‖ ≤ R then u.val.fourierCoeff k else 0 := by
  classical
  let box : Finset (d → ℤ) := Fintype.piFinset fun _ : d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hfreq : (freqTrunc R u).val.fourierCoeff k =
      (∑ m ∈ box, u.val.fourierCoeff m • monomial s m).val.fourierCoeff k := by
    dsimp only [freqTrunc, box]
  rw [hfreq, val_sum, TorusDistribution.fourierCoeff_sum]
  simp only [val_smul, TorusDistribution.fourierCoeff_smul, fourierCoeff_monomial, mul_boole]
  by_cases hk : k ∈ box
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hm)
      (fun h ↦ absurd hk h)]
    simp [(mem_freqBox_iff R k).1 hk]
  · rw [Finset.sum_eq_zero fun m hm ↦
      ite_eq_right_iff.2 fun (hkm : k = m) ↦ absurd (hkm ▸ hm) hk]
    simp [mt (mem_freqBox_iff R k).2 hk]

/-- Every cubic truncation `freqTrunc R u` lies in the range of `ofSmooth s`. -/
theorem freqTrunc_mem_range_ofSmooth (R : ℕ) (u : TorusRealSobolev d s) :
    freqTrunc R u ∈ Set.range (ofSmooth (d := d) s) := by
  classical
  let box : Finset (d → ℤ) := Fintype.piFinset fun _ : d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
  refine ⟨∑ k ∈ box, u.val.fourierCoeff k • mFourierSmooth k, ?_⟩
  rw [map_sum]
  have hfreq : freqTrunc R u = ∑ k ∈ box, u.val.fourierCoeff k • monomial s k := by
    dsimp only [freqTrunc, box]
  rw [hfreq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  rfl

/-- **Convergence of cubic Fourier truncations in $H^s(\mathbb{T}^d)$.** For every
`u : TorusRealSobolev d s`, `freqTrunc R u → u` in `H^s` norm as `R → ∞`. -/
theorem tendsto_freqTrunc (u : TorusRealSobolev d s) :
    Tendsto (fun R : ℕ ↦ freqTrunc R u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun R : ℕ ↦ ‖freqTrunc R u - u‖ ^ 2) atTop (𝓝 0) := by
    have hformula (R : ℕ) : ‖freqTrunc R u - u‖ ^ 2 =
        ∑' k : d → ℤ,
          if ‖k‖ ≤ R then 0
          else torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [val_sub, TorusDistribution.fourierCoeff_sub, fourierCoeff_freqTrunc]
      split_ifs with hk <;> simp
    simp_rw [hformula]
    have hlim_k (k : d → ℤ) :
        Tendsto (fun R : ℕ ↦ if ‖k‖ ≤ R then (0 : ℝ)
          else torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖k‖
      filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
      have hkR : ‖k‖ ≤ R := hR₀.trans (Nat.cast_le.2 hR)
      simp [hkR]
    have hdom : ∀ᶠ R : ℕ in atTop, ∀ k : d → ℤ,
        ‖if ‖k‖ ≤ R then (0 : ℝ)
          else torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2‖ ≤
          torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 := by
      refine Eventually.of_forall fun R k ↦ ?_
      have hnonneg : 0 ≤ torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _)
      split_ifs
      · simpa using hnonneg
      · rw [Real.norm_of_nonneg hnonneg]
    simpa using tendsto_tsum_of_dominated_convergence u.mem hlim_k hdom
  simpa only [Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun R ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Density of smooth periodic functions in $H^s(\mathbb{T}^d)$.** The image of `ofSmooth s` is
dense in `TorusRealSobolev d s` for every `s : ℝ`. -/
theorem dense_range_ofSmooth (s : ℝ) : DenseRange (ofSmooth (d := d) s) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 (tendsto_freqTrunc u) ε hε
  refine ⟨freqTrunc R u, freqTrunc_mem_range_ofSmooth R u, ?_⟩
  rw [dist_comm]
  exact hR R le_rfl

/-- **Dominated modal convergence in $H^s(\mathbb{T}^d)$.** If a sequence `u_seq : ℕ →
TorusDistribution d` satisfies `‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ ≤ M *
‖u.val.fourierCoeff k‖` uniformly in `n, k` and `(u_seq n).fourierCoeff k → u.val.fourierCoeff k`
for every `k`, then each `u_seq n` lies in `H^s(𝕋^d)` and converges to `u` in `H^s` norm. -/
theorem tendsto_of_dominated_fourierCoeff {u_seq : ℕ → TorusDistribution d}
    {u : TorusRealSobolev d s} {M : ℝ}
    (hdom : ∀ (n : ℕ) (k : d → ℤ),
      ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ ≤ M * ‖u.val.fourierCoeff k‖)
    (hlim : ∀ k : d → ℤ,
      Tendsto (fun n ↦ (u_seq n).fourierCoeff k) atTop (𝓝 (u.val.fourierCoeff k))) :
    ∃ hmem : ∀ n : ℕ, MemTorusRealSobolev s (u_seq n),
      Tendsto (fun n ↦ (⟨u_seq n, hmem n⟩ : TorusRealSobolev d s)) atTop (𝓝 u) := by
  have hmem (n : ℕ) : MemTorusRealSobolev s (u_seq n) := by
    rw [memTorusRealSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
      (fun k ↦ ?_) (u.mem.mul_left ((M + 1) ^ 2))
    have h1 : ‖(u_seq n).fourierCoeff k‖ ≤ (M + 1) * ‖u.val.fourierCoeff k‖ := by
      have htri : ‖(u_seq n).fourierCoeff k‖ ≤
          ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ + ‖u.val.fourierCoeff k‖ := by
        simpa using norm_add_le ((u_seq n).fourierCoeff k - u.val.fourierCoeff k)
          (u.val.fourierCoeff k)
      linarith [hdom n k]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      torusJapaneseBracket k ^ (2 * s) * ‖(u_seq n).fourierCoeff k‖ ^ 2
          ≤ torusJapaneseBracket k ^ (2 * s) * (((M + 1) * ‖u.val.fourierCoeff k‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
      _ = (M + 1) ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by ring
  refine ⟨hmem, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto
      (fun n : ℕ ↦ ‖(⟨u_seq n, hmem n⟩ : TorusRealSobolev d s) - u‖ ^ 2) atTop (𝓝 0) := by
    have hf (n : ℕ) : ‖(⟨u_seq n, hmem n⟩ : TorusRealSobolev d s) - u‖ ^ 2 =
        ∑' k : d → ℤ,
          torusJapaneseBracket k ^ (2 * s) *
            ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [val_sub, TorusDistribution.fourierCoeff_sub]
    simp_rw [hf]
    have hlim_k (k : d → ℤ) : Tendsto (fun n ↦ torusJapaneseBracket k ^ (2 * s) *
        ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ ^ 2) atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun n ↦ ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, norm_zero] using
          tendsto_norm.comp ((hlim k).sub_const (u.val.fourierCoeff k))
      simpa using ((h0.pow 2).const_mul (torusJapaneseBracket k ^ (2 * s)))
    have hdom' : ∀ᶠ n : ℕ in atTop, ∀ k : d → ℤ,
        ‖torusJapaneseBracket k ^ (2 * s) *
            ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ ^ 2‖ ≤
          M ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
      refine Eventually.of_forall fun n k ↦ ?_
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))]
      have hsq_k := pow_le_pow_left₀ (norm_nonneg _) (hdom n k) 2
      calc
        torusJapaneseBracket k ^ (2 * s) *
            ‖(u_seq n).fourierCoeff k - u.val.fourierCoeff k‖ ^ 2
            ≤ torusJapaneseBracket k ^ (2 * s) * ((M * ‖u.val.fourierCoeff k‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_k (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
        _ = M ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by ring
    simpa using tendsto_tsum_of_dominated_convergence (u.mem.mul_left (M ^ 2)) hlim_k hdom'
  simpa only [Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end

end TorusRealSobolev

end SobolevSpace

end PaperLib.UnitAddTorus
