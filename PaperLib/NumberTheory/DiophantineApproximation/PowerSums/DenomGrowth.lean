module

public import PaperLib.NumberTheory.DiophantineApproximation.PowerSums.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Denominator Growth of Rational Power Sums

For a rational power sum $\xi \in \mathbb{Q}\mathcal{E}_{\mathbb{Q}}$ with minimal integer-root
scaling denominator $D = D(\xi)$ (`PaperLib.PowerSum.powerSumDenom ξ`), Corvaja and Zannier
(2005, Lemma 2) asserted that for every $\varepsilon > 0$, the reduced denominator of $\xi(n)$
satisfies $\mathrm{den}(\xi(n)) \ge D^n e^{-n\varepsilon}$ for all sufficiently large
$n \in \mathbb{N}$.

As stated without a nondegeneracy hypothesis, that assertion is false: the strictly positive
rational power sum $\xi(n) = 1 + (1/2)^n - (-1/2)^n$ has $D(\xi) = 2$ (from opposite roots
$1/2$ and $-1/2$), yet $\xi(2m) = 1$ has denominator $1$ for all even $n = 2m$
(`PaperLib.PowerSum.not_finite_den_lt_pow_mul_exp_degenerate`).

This module proves the sharp repaired theorem under root nondegeneracy
(`PaperLib.PowerSum.IsNondegenerateRoots (PaperLib.PowerSum.nonzeroRootSupport ξ)`), together
with elementary base cases (`powerSumDenom ξ = 1` and single nonzero rational root `a * r ^ n`),
the positive-root specialization, and the degenerate sharpness counterexample.

## Main declarations

* `PaperLib.PowerSum.finite_den_lt_pow_mul_exp_of_denom_one`
* `PaperLib.PowerSum.finite_den_lt_pow_mul_exp_single_root`
* `PaperLib.PowerSum.finite_den_lt_pow_mul_exp_of_nondegenerate`
* `PaperLib.PowerSum.eventually_pow_mul_exp_le_den_of_nondegenerate`
* `PaperLib.PowerSum.finite_den_lt_pow_mul_exp_of_pos`
* `PaperLib.PowerSum.eventually_pow_mul_exp_le_den_of_pos`
* `PaperLib.PowerSum.not_finite_den_lt_pow_mul_exp_degenerate`

## References

* P. Corvaja and U. Zannier, *On the rational approximations to the powers of an algebraic number:
  Solution of two problems of Mahler and Mendès France*, Acta Math. **193** (2004), 175–191,
  `doi:10.1007/bf02392563`.
* P. Corvaja and U. Zannier, *Diophantine equations with power sums and Universal Hilbert Sets*,
  Indag. Math. (N.S.) **9** (1998), 317–332, `doi:10.1016/s0019-3577(98)80001-3`.
* Á. Pintér, *On the power values of power sums*, J. Number Theory **125** (2007), 412–423,
  `doi:10.1016/j.jnt.2006.12.009`.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge Univ. Press, 2001,
  `doi:10.1017/cbo9780511542879`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*, Math.
  Surveys Monogr. **104**, Amer. Math. Soc., 2003, `doi:10.1090/surv/104`.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in Math.
  **87**, Cambridge Univ. Press, 1986, `doi:10.1017/cbo9780511566042`.
-/

public section

open AbsoluteValue Filter Finset Height NumberField

namespace PaperLib.PowerSum

section BaseCases

/-- Elementary base case of denominator growth: if `powerSumDenom ξ = 1` and `ε > 0`, then no
`n : ℕ` satisfies `((ξ n).den : ℝ) < (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)`, so the
exceptional set is finite. -/
theorem finite_den_lt_pow_mul_exp_of_denom_one {ξ : ℕ → ℚ} (hD : powerSumDenom ξ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ((ξ n).den : ℝ) < (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)}.Finite := by
  refine Set.finite_empty.subset fun n hn ↦ ?_
  change ((ξ n).den : ℝ) < (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε) at hn
  rw [hD, Nat.cast_one, one_pow, one_mul] at hn
  have hden : (1 : ℝ) ≤ ((ξ n).den : ℝ) := Nat.one_le_cast.mpr (ξ n).den_pos
  have hexp : Real.exp (-(n : ℝ) * ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hε.le)
  linarith

/-- Elementary single-root base case of denominator growth: if `ξ n = a * r ^ n` for all `n ≥ 1`
with `a ≠ 0` and `2 ≤ r.den` (which implies `r ≠ 0`), then for every `ε > 0` only finitely many
`n : ℕ` satisfy `((ξ n).den : ℝ) < (r.den : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)`. -/
theorem finite_den_lt_pow_mul_exp_single_root {ξ : ℕ → ℚ} {a r : ℚ}
    (hξ : ∀ n ≥ 1, ξ n = a * r ^ n) (ha : a ≠ 0) (hrden : 2 ≤ r.den)
    {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ((ξ n).den : ℝ) < (r.den : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)}.Finite := by
  let N : ℕ := max 1 (⌈(a.num.natAbs : ℝ) / ε⌉₊ + 1)
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  change ((ξ n).den : ℝ) < (r.den : ℝ) ^ n * Real.exp (-(n : ℝ) * ε) at hn
  by_cases hn0 : n = 0
  · subst hn0; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hrel : (ξ n).num * (a.den : ℤ) * (r.den : ℤ) ^ n =
      a.num * r.num ^ n * ((ξ n).den : ℤ) := by
    have hq : ((ξ n).num : ℚ) / (ξ n).den =
        ((a.num : ℚ) / a.den) * (((r.num : ℚ) / r.den) ^ n) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den, hξ n hn1]
    have hden_xi : ((ξ n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ξ n).den_nz
    have hden_a : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hden_r : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_pow] at hq
    exact_mod_cast (by field_simp at hq ⊢; linarith :
      ((ξ n).num : ℚ) * a.den * (r.den : ℚ) ^ n = a.num * (r.num : ℚ) ^ n * (ξ n).den)
  have hnat : (ξ n).num.natAbs * a.den * r.den ^ n =
      a.num.natAbs * r.num.natAbs ^ n * (ξ n).den := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hrel
  have hdvd : r.den ^ n ∣ a.num.natAbs * (ξ n).den :=
    (r.reduced.symm.pow n n).dvd_of_dvd_mul_right ⟨(ξ n).num.natAbs * a.den, by
      calc (a.num.natAbs * (ξ n).den) * r.num.natAbs ^ n =
          a.num.natAbs * r.num.natAbs ^ n * (ξ n).den := by ring
        _ = (ξ n).num.natAbs * a.den * r.den ^ n := hnat.symm
        _ = r.den ^ n * ((ξ n).num.natAbs * a.den) := by ring⟩
  have hanum_pos : 0 < a.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ha)
  have hle_real : (r.den : ℝ) ^ n ≤ (a.num.natAbs : ℝ) * ((ξ n).den : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hanum_pos (ξ n).den_pos) hdvd
  have hrden_pos : (0 : ℝ) < r.den := by exact_mod_cast (by omega : 0 < r.den)
  have haR_pos : (0 : ℝ) < (a.num.natAbs : ℝ) := Nat.cast_pos.mpr hanum_pos
  have hlt1 : (r.den : ℝ) ^ n * 1 <
      (r.den : ℝ) ^ n * ((a.num.natAbs : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      lt_of_le_of_lt hle_real (mul_lt_mul_of_pos_left hn haR_pos)
  have hlt2 : 1 < (a.num.natAbs : ℝ) * Real.exp (-(n : ℝ) * ε) :=
    lt_of_mul_lt_mul_left hlt1 (pow_pos hrden_pos n).le
  have hexp_lt : Real.exp ((n : ℝ) * ε) < (a.num.natAbs : ℝ) := by
    calc Real.exp ((n : ℝ) * ε) = Real.exp ((n : ℝ) * ε) * 1 := (mul_one _).symm
      _ < Real.exp ((n : ℝ) * ε) * ((a.num.natAbs : ℝ) * Real.exp (-(n : ℝ) * ε)) :=
        mul_lt_mul_of_pos_left hlt2 (Real.exp_pos _)
      _ = (a.num.natAbs : ℝ) * (Real.exp ((n : ℝ) * ε) * Real.exp (-(n : ℝ) * ε)) := by ring
      _ = (a.num.natAbs : ℝ) := by
        rw [← Real.exp_add, show (n : ℝ) * ε + -(n : ℝ) * ε = 0 by ring, Real.exp_zero, mul_one]
  have hn_lt : (n : ℝ) < (a.num.natAbs : ℝ) / ε :=
    (lt_div_iff₀ hε).mpr (by linarith [Real.add_one_le_exp ((n : ℝ) * ε)])
  exact lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt (Nat.le_ceil _))))
    (le_max_right _ _)

end BaseCases

section MainTheoremHelpers

private lemma exists_ne_zero_sum_mul_eq_zero_of_ne_top {ι : Type*} [Fintype ι]
    {W : Submodule ℚ (ι → ℚ)} (hW : W ≠ ⊤) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ y ∈ W, ∑ i : ι, c i * y i = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : ι → ℚ, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ :=
    Module.Projective.exists_dual_ne_zero ℚ ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Module.Dual ℚ (ι → ℚ) := ψ.comp W.mkQ
  have hdecomp (u : ι → ℚ) : u = ∑ i : ι, u i • Pi.single i (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun i ↦ φ (Pi.single i 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, congrFun h0 i, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma finite_nat_pow_mem_submodule {h : ℕ} {e' : Fin h → ℤ}
    (he'_nz : ∀ i, e' i ≠ 0) (he'_abs : ∀ i j, i ≠ j → |e' i| ≠ |e' j|)
    {W : Submodule ℚ (Fin h → ℚ)} (hW : W ≠ ⊤) :
    {n : ℕ | (fun i : Fin h ↦ ((e' i : ℚ) ^ n)) ∈ W}.Finite := by
  classical
  obtain ⟨c, hc_ne, hc_vanish⟩ := exists_ne_zero_sum_mul_eq_zero_of_ne_top hW
  let I : Finset (Fin h) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hI_ne : I.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k : ℕ := I.card
  let σ : Fin k ≃ I := I.equivFin.symm
  have hev := eventually_ne_zero_of_distinct_abs_rat (Finset.card_pos.mpr hI_ne)
    (b := fun j : Fin k ↦ c (σ j))
    (fun j ↦ (Finset.mem_filter.mp (σ j).2).2)
    (d := fun j : Fin k ↦ (e' (σ j) : ℚ))
    (fun j ↦ Int.cast_ne_zero.mpr (he'_nz (σ j)))
    (fun j₁ j₂ hj habs ↦ he'_abs (σ j₁).1 (σ j₂).1
      (fun h1 ↦ hj (σ.injective (Subtype.ext h1))) (by exact_mod_cast habs))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  change (fun i : Fin h ↦ ((e' i : ℚ) ^ n)) ∈ W at hn
  change n < N
  by_contra hge
  rw [not_lt] at hge
  have hsumI : ∑ j : Fin k, c (σ j) * (e' (σ j) : ℚ) ^ n = 0 := by
    calc ∑ j : Fin k, c (σ j) * (e' (σ j) : ℚ) ^ n =
        ∑ i : I, c i.1 * (e' i.1 : ℚ) ^ n := Equiv.sum_comp σ (fun i : I ↦ c i.1 * (e' i.1 : ℚ) ^ n)
      _ = ∑ i ∈ I, c i * (e' i : ℚ) ^ n := Finset.sum_coe_sort I (fun i ↦ c i * (e' i : ℚ) ^ n)
      _ = ∑ i : Fin h, c i * (e' i : ℚ) ^ n := by
        refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
        have hci : c i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hci]
      _ = 0 := hc_vanish _ hn
  exact hN n hge hsumI

private lemma prime_not_dvd_gcd_of_dvd_powerSumDenom {ξ : ℕ → ℚ} {h : ℕ}
    {r : Fin h → ℚ} (hr_surj : ∀ c ∈ nonzeroRootSupport ξ, ∃ i, r i = c)
    {e : Fin h → ℤ} (he : ∀ i, (e i : ℚ) = (powerSumDenom ξ : ℚ) * r i)
    {q : ℕ} (hq : q.Prime) (hqD : q ∣ powerSumDenom ξ) :
    ¬ q ∣ (Finset.univ.gcd e).natAbs := by
  intro hqg
  let D : ℕ := powerSumDenom ξ
  let D' : ℕ := D / q
  have hD_pos : 0 < D := powerSumDenom_pos ξ
  have hDq : q * D' = D := Nat.mul_div_cancel' hqD
  have hD'_pos : 0 < D' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hDq
    exact hD_pos.ne' hDq.symm
  have hD'_lt : D' < D := by
    calc D' = 1 * D' := (one_mul _).symm
      _ < q * D' := Nat.mul_lt_mul_of_pos_right hq.one_lt hD'_pos
      _ = D := hDq
  have hdvd_den : ∀ c ∈ nonzeroRootSupport ξ, c.den ∣ D' := by
    intro c hc
    obtain ⟨i, rfl⟩ := hr_surj c hc
    have hq_dvd_e : (q : ℤ) ∣ e i :=
      (Int.natCast_dvd.mpr hqg).trans (Finset.gcd_dvd (Finset.mem_univ i))
    obtain ⟨m, hm⟩ := hq_dvd_e
    have hm_rat : (m : ℚ) = (D' : ℚ) * r i := by
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have h1 : (q : ℚ) * (m : ℚ) = (q : ℚ) * ((D' : ℚ) * r i) := by
        calc (q : ℚ) * (m : ℚ) = (e i : ℚ) := by exact_mod_cast hm.symm
          _ = (D : ℚ) * r i := he i
          _ = ((q * D' : ℕ) : ℚ) * r i := by rw [hDq]
          _ = (q : ℚ) * ((D' : ℚ) * r i) := by push_cast; ring
      exact mul_left_cancel₀ hq0 h1
    have hm_int : m * ((r i).den : ℤ) = (D' : ℤ) * (r i).num := by
      have h1 : (m : ℚ) * ((r i).den : ℚ) = (D' : ℚ) * (r i).num := by
        rw [hm_rat, mul_assoc, Rat.mul_den_eq_num]
      exact_mod_cast h1
    have hm_nat : m.natAbs * (r i).den = D' * (r i).num.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hm_int
    exact (r i).reduced.symm.dvd_of_dvd_mul_right ⟨m.natAbs, by rw [← hm_nat, mul_comm]⟩
  have hD_dvd : D ∣ D' := by
    change powerSumDenom ξ ∣ D'
    rw [powerSumDenom_def]
    exact Finset.lcm_dvd hdvd_den
  exact absurd (Nat.le_of_dvd hD'_pos hD_dvd) (not_le_of_gt hD'_lt)

private lemma linearIndependent_update_sum_smul_proj {h : ℕ} (a : Fin h → ℚ)
    (i₀ : Fin h) (ha : a i₀ ≠ 0) :
    LinearIndependent ℚ
      (Function.update (fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i) i₀
        (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j)) := by
  classical
  let f : Fin h → Module.Dual ℚ (Fin h → ℚ) :=
    Function.update (fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i) i₀
      (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j)
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have heval (k : Fin h) : c i₀ * a k + (if k = i₀ then 0 else c k) = 0 := by
    have h0 := LinearMap.congr_fun hc (Pi.single k (1 : ℚ))
    rw [LinearMap.sum_apply, LinearMap.zero_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h0
    have hi₀_term : (c i₀ • f i₀) (Pi.single k 1) = c i₀ * a k := by
      simp [f, Pi.single_apply, smul_eq_mul]
    have hrest : (∑ j ∈ Finset.univ.erase i₀, (c j • f j) (Pi.single k 1)) =
        if k = i₀ then 0 else c k := by
      have hcongr : (∑ j ∈ Finset.univ.erase i₀, (c j • f j) (Pi.single k 1)) =
          ∑ j ∈ Finset.univ.erase i₀, if j = k then c j else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [LinearMap.smul_apply, show f j = LinearMap.proj j from
          Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _,
          LinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          eq_comm]
      rw [hcongr, Finset.sum_ite_eq']
      by_cases hk : k = i₀
      · simp [hk]
      · simp [hk, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩]
    rwa [hi₀_term, hrest] at h0
  have hci₀ : c i₀ = 0 := by
    have h1 := heval i₀
    simp only [↓reduceIte, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right ha
  by_cases hi : i = i₀
  · exact hi ▸ hci₀
  · simpa [hci₀, hi] using heval i

private lemma gcd_int_pow_eq_one {h : ℕ} (hh : 1 ≤ h) {e' : Fin h → ℤ}
    (he'_nz : ∀ i, e' i ≠ 0) (hgcd : Finset.univ.gcd e' = 1) (n : ℕ) :
    Finset.univ.gcd (fun i : Fin h ↦ e' i ^ n) = 1 := by
  cases n with
  | zero =>
    have : NeZero h := ⟨by omega⟩
    have h0 : (0 : Fin h) ∈ Finset.univ := Finset.mem_univ 0
    have hdvd : Finset.univ.gcd (fun i : Fin h ↦ e' i ^ 0) ∣ 1 := by
      have h' := Finset.gcd_dvd (f := fun i : Fin h ↦ e' i ^ 0) h0
      rwa [pow_zero] at h'
    have hnonneg : 0 ≤ Finset.univ.gcd (fun i : Fin h ↦ e' i ^ 0) :=
      Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    exact Int.eq_one_of_dvd_one hnonneg hdvd
  | succ n =>
    let d : ℤ := Finset.univ.gcd (fun i : Fin h ↦ e' i ^ (n + 1))
    have hd_nonneg : 0 ≤ d := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    have hd_ne_zero : d ≠ 0 := by
      intro hd0
      have hi0 : (⟨0, by omega⟩ : Fin h) ∈ Finset.univ := Finset.mem_univ _
      have he0 : e' ⟨0, by omega⟩ ^ (n + 1) = 0 := Finset.gcd_eq_zero_iff.mp hd0 _ hi0
      exact he'_nz ⟨0, by omega⟩ (eq_zero_of_pow_eq_zero he0)
    by_contra hne
    have hnat_ge2 : 2 ≤ d.natAbs := by omega
    let q : ℕ := d.natAbs.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_d : (q : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.minFac_dvd d.natAbs)
    have hq_dvd_e' : ∀ i ∈ (Finset.univ : Finset (Fin h)), (q : ℤ) ∣ e' i := by
      intro i hi
      have h1 : (q : ℤ) ∣ e' i ^ (n + 1) := hq_dvd_d.trans (Finset.gcd_dvd hi)
      have h2 : q ∣ (e' i).natAbs ^ (n + 1) := by
        rw [← Int.natAbs_pow, ← Int.natCast_dvd]
        exact h1
      exact Int.natCast_dvd.mpr (hq_prime.dvd_of_dvd_pow h2)
    have hq_dvd_gcd : (q : ℤ) ∣ Finset.univ.gcd e' := Finset.dvd_gcd hq_dvd_e'
    rw [hgcd] at hq_dvd_gcd
    exact hq_prime.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hq_dvd_gcd))

private lemma prod_primeFactors_padicNorm_eq_inv {D : ℕ} (hD : 0 < D) :
    ∏ q ∈ D.primeFactors, (padicNorm q (D : ℚ) : ℝ) = (D : ℝ)⁻¹ := by
  have hD_prod_nat : ∏ q ∈ D.primeFactors, q ^ padicValNat q D = D := by
    calc ∏ q ∈ D.primeFactors, q ^ padicValNat q D =
        ∏ q ∈ D.primeFactors, q ^ D.factorization q := by
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          rw [Nat.padicValNat_def, Nat.factorization_def D (Nat.prime_of_mem_primeFactors hq)]
      _ = D := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hD.ne'
  have hD_prod : ∏ q ∈ D.primeFactors, (q : ℝ) ^ padicValNat q D = (D : ℝ) := by
    exact_mod_cast hD_prod_nat
  rw [← hD_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hD.ne'), padicValRat.of_nat,
    ← Nat.padicValNat_def, zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]

private lemma prod_primeFactors_padicNorm_rat_le_den (D : ℕ) (z : ℚ) :
    ∏ q ∈ D.primeFactors, (padicNorm q z : ℝ) ≤ (z.den : ℝ) := by
  have hterm : ∀ q ∈ D.primeFactors, (padicNorm q z : ℝ) ≤ (q : ℝ) ^ padicValNat q z.den := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    have h1 : padicNorm q z = padicNorm q (z.num : ℚ) / padicNorm q (z.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den z, padicNorm.div]
    have hden : padicNorm q (z.den : ℚ) = (q : ℚ) ^ (-(padicValNat q z.den : ℤ)) := by
      rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr z.den_nz), padicValRat.of_nat,
        ← Nat.padicValNat_def]
    have hden_pos : (0 : ℚ) < padicNorm q (z.den : ℚ) := by
      rw [hden]; exact zpow_pos (Nat.cast_pos.mpr hqp.pos) _
    have hle_q : padicNorm q z ≤ (q : ℚ) ^ padicValNat q z.den := by
      rw [h1]
      calc padicNorm q (z.num : ℚ) / padicNorm q (z.den : ℚ) ≤
          1 / padicNorm q (z.den : ℚ) := div_le_div_of_nonneg_right (padicNorm.of_int z.num)
            hden_pos.le
        _ = (q : ℚ) ^ padicValNat q z.den := by rw [hden, one_div, zpow_neg, inv_inv, zpow_natCast]
    exact_mod_cast hle_q
  have hprod1 : ∏ q ∈ D.primeFactors, (padicNorm q z : ℝ) ≤
      ∏ q ∈ D.primeFactors, (q : ℝ) ^ padicValNat q z.den :=
    Finset.prod_le_prod₀ (fun q _ ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg _)) hterm
  have hprod_nat : ∏ q ∈ D.primeFactors, q ^ padicValNat q z.den ≤ z.den := by
    have hle_u : ∏ q ∈ D.primeFactors, q ^ padicValNat q z.den ≤
        ∏ q ∈ D.primeFactors ∪ z.den.primeFactors, q ^ padicValNat q z.den :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left fun q hq _ ↦
        one_le_pow₀ ((Finset.mem_union.mp hq).elim Nat.prime_of_mem_primeFactors
          Nat.prime_of_mem_primeFactors).one_lt.le
    have hsub : ∏ q ∈ D.primeFactors ∪ z.den.primeFactors, q ^ padicValNat q z.den =
        ∏ q ∈ z.den.primeFactors, q ^ padicValNat q z.den := by
      symm; refine Finset.prod_subset Finset.subset_union_right fun q hq hqz ↦ ?_
      have hqp : q.Prime := (Finset.mem_union.mp hq).elim Nat.prime_of_mem_primeFactors
        (fun h ↦ absurd h hqz)
      have hval0 : padicValNat q z.den = 0 := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def z.den hqp]
        exact Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hqz)
      simp [hval0]
    have hfac : ∏ q ∈ z.den.primeFactors, q ^ padicValNat q z.den = z.den := by
      calc ∏ q ∈ z.den.primeFactors, q ^ padicValNat q z.den =
          ∏ q ∈ z.den.primeFactors, q ^ z.den.factorization q := Finset.prod_congr rfl fun q hq ↦
            by rw [Nat.padicValNat_def,
              Nat.factorization_def z.den (Nat.prime_of_mem_primeFactors hq)]
        _ = z.den := by simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self z.den_nz
    exact hle_u.trans_eq (hsub.trans hfac)
  exact hprod1.trans (by exact_mod_cast hprod_nat)

private lemma mulHeight_and_iSup_intCast_pow {h : ℕ} (hh : 1 ≤ h) {e' : Fin h → ℤ}
    (he'_nz : ∀ i, e' i ≠ 0) (hgcd : Finset.univ.gcd e' = 1) (n : ℕ) :
    Height.mulHeight (fun i : Fin h ↦ ((e' i : ℚ) ^ n)) = (⨆ i : Fin h, |(e' i : ℝ)|) ^ n ∧
      (⨆ i : Fin h, Rat.infinitePlace ((e' i : ℚ) ^ n)) =
        Height.mulHeight (fun i : Fin h ↦ ((e' i : ℚ) ^ n)) := by
  have hne : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  have hfin_ne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsup_eq : (⨆ i : Fin h, |(e' i : ℝ)| ^ n) = (⨆ i : Fin h, |(e' i : ℝ)|) ^ n := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin h ↦ |(e' i : ℝ)|)
      hfin_ne
    have hE_eq : (⨆ i : Fin h, |(e' i : ℝ)|) = |(e' i₀ : ℝ)| := le_antisymm
      (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i))
      (le_ciSup (f := fun j : Fin h ↦ |(e' j : ℝ)|) (Finite.bddAbove_range _) i₀)
    refine le_antisymm (ciSup_le fun i ↦ pow_le_pow_left₀ (abs_nonneg _)
      (le_ciSup (f := fun j : Fin h ↦ |(e' j : ℝ)|) (Finite.bddAbove_range _) i) n) ?_
    rw [hE_eq]
    exact le_ciSup (f := fun j : Fin h ↦ |(e' j : ℝ)| ^ n) (Finite.bddAbove_range _) i₀
  have hHx : Height.mulHeight (fun i : Fin h ↦ ((e' i : ℚ) ^ n)) =
      (⨆ i : Fin h, |(e' i : ℝ)|) ^ n := by
    have hcast : (fun i : Fin h ↦ ((e' i : ℚ) ^ n)) =
        ((↑) : ℤ → ℚ) ∘ (fun i : Fin h ↦ e' i ^ n) := by
      ext i; simp
    rw [hcast, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (gcd_int_pow_eq_one hh he'_nz hgcd n),
      ← hsup_eq]
    have hcoe : (fun i : Fin h ↦ ((|e' i ^ n| : ℤ) : ℝ)) =
        fun i : Fin h ↦ |(e' i : ℝ)| ^ n := by
      ext i; rw [Int.cast_abs, Int.cast_pow, abs_pow]
    rw [← hcoe]
    exact Finite.map_iSup_of_monotone (f := fun i : Fin h ↦ |e' i ^ n|) Int.cast_mono
  have hsup_inf : (⨆ i : Fin h, Rat.infinitePlace ((e' i : ℚ) ^ n)) =
      (⨆ i : Fin h, |(e' i : ℝ)|) ^ n := by
    have h1 : (fun i : Fin h ↦ Rat.infinitePlace ((e' i : ℚ) ^ n)) =
        fun i : Fin h ↦ |(e' i : ℝ)| ^ n := by
      ext i; rw [Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_pow, Rat.cast_intCast, abs_pow]
    rw [h1, hsup_eq]
  exact ⟨hHx, hsup_inf.trans hHx.symm⟩

private lemma prod_infinite_mul_fin_intCast_pow_eq_one {h : ℕ} {e' : Fin h → ℤ}
    (he'_nz : ∀ i, e' i ≠ 0) {Sfin : Finset (FinitePlace ℚ)}
    (hSfin : ∀ v : FinitePlace ℚ, v ∉ Sfin → ∀ i : Fin h,
      ¬ (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ (e' i).natAbs)
    (n : ℕ) (i : Fin h) :
    Rat.infinitePlace ((e' i : ℚ) ^ n) * ∏ v ∈ Sfin, v ((e' i : ℚ) ^ n) = 1 := by
  have hxi_ne : ((e' i : ℚ) ^ n) ≠ 0 := pow_ne_zero n (Int.cast_ne_zero.mpr (he'_nz i))
  have hpf := NumberField.prod_abs_eq_one hxi_ne
  have hinf_eq :
      (∏ w : InfinitePlace ℚ, w ((e' i : ℚ) ^ n) ^ w.mult) =
        Rat.infinitePlace ((e' i : ℚ) ^ n) := by
    rw [Fintype.prod_unique, show (default : InfinitePlace ℚ) = Rat.infinitePlace from
      Subsingleton.elim _ _, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  have hfin_eq : (∏ᶠ v : FinitePlace ℚ, v ((e' i : ℚ) ^ n)) =
      ∏ v ∈ Sfin, v ((e' i : ℚ) ^ n) := by
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
    by_contra hvS
    have hndvd := hSfin v hvS i
    let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hv1 : v (e' i : ℚ) = 1 := by
      rw [NumberField.FinitePlace.apply_eq_padicNorm]
      have hpad1 : padicNorm q (e' i : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff (e' i)).mpr fun hdvd ↦ hndvd (Int.natCast_dvd.mp hdvd)
      change (padicNorm q (e' i : ℚ) : ℝ) = 1
      rw [hpad1, Rat.cast_one]
    have hvx : v ((e' i : ℚ) ^ n) = 1 := by rw [map_pow, hv1, one_pow]
    exact hv hvx
  rwa [hinf_eq, hfin_eq] at hpf

private lemma prod_sd_padic_le_inv_pow_mul_den {D : ℕ} (hD_ge1 : 1 ≤ D)
    {g : ℤ} (hnot_dvd_g : ∀ q : ℕ, q.Prime → q ∣ D → ¬ q ∣ g.natAbs)
    {Sfin : Finset (FinitePlace ℚ)}
    (hSfin_div : ∀ q : ℕ, ∀ hq : q.Prime, q ∣ D →
      FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
        (⟨q, hq⟩ : Nat.Primes)) ∈ Sfin)
    (n : ℕ) (z : ℚ) :
    ∏ v ∈ Sfin.filter (fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ D),
      v (((D : ℚ) / (g : ℚ)) ^ n * z) ≤ (D : ℝ)⁻¹ ^ n * (z.den : ℝ) := by
  classical
  let SD : Finset (FinitePlace ℚ) :=
    Sfin.filter fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ D
  let fSD : ℕ → FinitePlace ℚ := fun q ↦
    if hq : q.Prime then
      FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨q, hq⟩ : Nat.Primes))
    else FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩)
  have hfSD_eq (q : ℕ) (hq : q.Prime) :
      fSD q = FinitePlace.mk
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨q, hq⟩ : Nat.Primes)) := by
    dsimp [fSD]; split_ifs; rfl
  have hfSD_apply (q : ℕ) (hq : q.Prime) (y : ℚ) : fSD q y = (padicNorm q y : ℝ) := by
    rw [hfSD_eq q hq]; exact Nat.Primes.finitePlace_mk_apply (⟨q, hq⟩ : Nat.Primes) y
  have hSD_eq : SD = D.primeFactors.image fSD := by
    ext v; simp only [SD, Finset.mem_filter, Finset.mem_image, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hqD⟩
      let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
      refine ⟨q.1, ⟨q.2, hqD, by omega⟩, ?_⟩
      rw [hfSD_eq q.1 q.2, show (⟨q.1, q.2⟩ : Nat.Primes) = q from Subtype.ext rfl]
      dsimp [q]; rw [Equiv.symm_apply_apply, FinitePlace.mk_maximalIdeal]
    · rintro ⟨q, ⟨hq, hqD, _⟩, rfl⟩
      rw [hfSD_eq q hq]
      refine ⟨hSfin_div q hq hqD, ?_⟩
      have h_eq : Rat.HeightOneSpectrum.primesEquiv
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨q, hq⟩ : Nat.Primes)) =
          (⟨q, hq⟩ : Nat.Primes) := Equiv.apply_symm_apply _ _
      rw [FinitePlace.maximalIdeal_mk, h_eq]; exact hqD
  have hfSD_inj : Set.InjOn fSD (D.primeFactors : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [hfSD_eq q₁ (Nat.prime_of_mem_primeFactors hq₁),
      hfSD_eq q₂ (Nat.prime_of_mem_primeFactors hq₂)] at heq
    exact congrArg (fun u : Nat.Primes ↦ (u : ℕ))
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective
        (FinitePlace.mk_eq_iff.mp heq))
  change ∏ v ∈ SD, v (((D : ℚ) / (g : ℚ)) ^ n * z) ≤ _
  rw [hSD_eq, Finset.prod_image hfSD_inj]
  have hsplit : (∏ q ∈ D.primeFactors, fSD q (((D : ℚ) / (g : ℚ)) ^ n * z)) =
      (∏ q ∈ D.primeFactors, (padicNorm q (D : ℚ) : ℝ)) ^ n *
        ∏ q ∈ D.primeFactors, (padicNorm q z : ℝ) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hndvd_g : ¬ q ∣ g.natAbs := hnot_dvd_g q hqp (Nat.dvd_of_mem_primeFactors hq)
    have : Fact q.Prime := ⟨hqp⟩
    have hfg : fSD q (g : ℚ) = 1 := by
      rw [hfSD_apply q hqp]
      have hpad : padicNorm q (g : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff g).mpr fun hdvd ↦ hndvd_g (Int.natCast_dvd.mp hdvd)
      rw [hpad, Rat.cast_one]
    rw [map_mul, map_pow, map_div₀, hfg, div_one, hfSD_apply q hqp (D : ℚ), hfSD_apply q hqp z]
  rw [hsplit, prod_primeFactors_padicNorm_eq_inv hD_ge1]
  exact mul_le_mul_of_nonneg_left (prod_primeFactors_padicNorm_rat_le_den D z) (by positivity)

private lemma approxProd_intCast_pow_le_den {h D : ℕ} (hh : 1 ≤ h) (hD_ge1 : 1 ≤ D)
    {g : ℤ} (hg_pos : 0 < g) (hnot_dvd_g : ∀ q : ℕ, q.Prime → q ∣ D → ¬ q ∣ g.natAbs)
    {e' : Fin h → ℤ} (he'_nz : ∀ i, e' i ≠ 0) (hgcd : Finset.univ.gcd e' = 1)
    {r a : Fin h → ℚ} (he_eq : ∀ i, (g : ℚ) * (e' i : ℚ) = (D : ℚ) * r i)
    {ξ : ℕ → ℚ} (hξ_sum : ∀ n ≥ 1, ξ n = ∑ i : Fin h, a i * r i ^ n)
    {Sfin : Finset (FinitePlace ℚ)}
    (hSfin_div : ∀ q : ℕ, ∀ hq : q.Prime, q ∣ D →
      FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
        (⟨q, hq⟩ : Nat.Primes)) ∈ Sfin)
    (hSfin_e : ∀ v : FinitePlace ℚ, v ∉ Sfin → ∀ i : Fin h,
      ¬ (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ (e' i).natAbs)
    {i_of_prime : ∀ q : ℕ, q.Prime → Fin h}
    (hi_of_prime : ∀ q : ℕ, ∀ hq : q.Prime, ¬ q ∣ (e' (i_of_prime q hq)).natAbs)
    {L : AbsoluteValue ℚ ℝ → Fin h → Module.Dual ℚ (Fin h → ℚ)}
    (hL_inf : ∀ i, L Rat.infinitePlace.1 i = LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i)
    (hL_fin : ∀ v : FinitePlace ℚ, L v.1 =
      let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
      if (q : ℕ) ∣ D then
        Function.update (fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i)
          (i_of_prime q.1 q.2)
          (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j)
      else fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i)
    {n : ℕ} (hn1 : 1 ≤ n) :
    approxProd {Rat.infinitePlace} Sfin id L (fun i ↦ (e' i : ℚ) ^ n) ≤
      Height.mulHeight (fun i ↦ (e' i : ℚ) ^ n) ^ (-(h : ℝ)) *
        ((D : ℝ)⁻¹ ^ n * ((ξ n).den : ℝ)) := by
  classical
  let x : Fin h → ℚ := fun i ↦ (e' i : ℚ) ^ n
  have hne : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, hsup_inf⟩ := mulHeight_and_iSup_intCast_pow hh he'_nz hgcd n
  have hsup_fin (v : FinitePlace ℚ) : (⨆ j : Fin h, v (x j)) = 1 := by
    have hx_cast : x = ((↑) : ℤ → ℚ) ∘ (fun i : Fin h ↦ e' i ^ n) := by ext i; simp [x]
    rw [hx_cast]
    exact Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v (gcd_int_pow_eq_one hh he'_nz hgcd n)
  have hxi_sum_form :
      (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j) x =
        ((D : ℚ) / (g : ℚ)) ^ n * ξ n := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, x]
    have hterm (j : Fin h) : (e' j : ℚ) = ((D : ℚ) / (g : ℚ)) * r j := by
      have hg0 : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg_pos.ne'
      calc (e' j : ℚ) = ((g : ℚ) * (e' j : ℚ)) / (g : ℚ) := (mul_div_cancel_left₀ _ hg0).symm
        _ = ((D : ℚ) * r j) / (g : ℚ) := by rw [he_eq j]
        _ = ((D : ℚ) / (g : ℚ)) * r j := by ring
    calc ∑ j : Fin h, a j * (e' j : ℚ) ^ n =
        ∑ j : Fin h, a j * (((D : ℚ) / (g : ℚ)) * r j) ^ n :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
      _ = ((D : ℚ) / (g : ℚ)) ^ n * ∑ j : Fin h, a j * r j ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow]; ring
      _ = ((D : ℚ) / (g : ℚ)) ^ n * ξ n := by rw [← hξ_sum n hn1]
  let SD : Finset (FinitePlace ℚ) :=
    Sfin.filter fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ D
  have hfin_factor (v : FinitePlace ℚ) (hv : v ∈ Sfin) :
      (∏ i : Fin h, v.1 (L v.1 i x) / ⨆ j : Fin h, v (x j)) =
        (if v ∈ SD then v (((D : ℚ) / (g : ℚ)) ^ n * ξ n) else 1) * ∏ i : Fin h, v (x i) := by
    rw [hsup_fin v, hL_fin v]; simp only [div_one, ← FinitePlace.coe_apply]
    by_cases hqD : (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ D
    · let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
      have hvSD : v ∈ SD := Finset.mem_filter.mpr ⟨hv, hqD⟩
      simp only [hqD, hvSD, ↓reduceIte]
      let i₀ := i_of_prime q.1 q.2
      have hndvd : ¬ (q : ℕ) ∣ (e' i₀).natAbs := hi_of_prime q.1 q.2
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have hvi₀ : v (x i₀) = 1 := by
        change v ((e' i₀ : ℚ) ^ n) = 1
        rw [map_pow, NumberField.FinitePlace.apply_eq_padicNorm]
        have hpad : padicNorm q (e' i₀ : ℚ) = 1 :=
          (padicNorm.int_eq_one_iff (e' i₀)).mpr fun hdvd ↦ hndvd (Int.natCast_dvd.mp hdvd)
        change (padicNorm q (e' i₀ : ℚ) : ℝ) ^ n = 1; rw [hpad, Rat.cast_one, one_pow]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ v (x i)) (Finset.mem_univ i₀), hvi₀, one_mul]
      congr 1
      · have hupd : Function.update
            (fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i) i₀
            (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j) i₀ =
            ∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j :=
          Function.update_self _ _ _
        change v ((Function.update
          (fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i) i₀
          (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j) i₀) x) = _
        rw [hupd, hxi_sum_form]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), LinearMap.proj_apply]
    · have hvSD : v ∉ SD := fun hmem ↦ hqD (Finset.mem_filter.mp hmem).2
      simp only [hqD, hvSD, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [LinearMap.proj_apply]
  have hSD_prod : (∏ v ∈ SD, v (((D : ℚ) / (g : ℚ)) ^ n * ξ n)) ≤
      (D : ℝ)⁻¹ ^ n * ((ξ n).den : ℝ) :=
    prod_sd_padic_le_inv_pow_mul_den hD_ge1 hnot_dvd_g hSfin_div n (ξ n)
  rw [approxProd_def, Finset.prod_singleton, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  simp only [id_eq, Algebra.algebraMap_self, RingHom.id_apply, ← InfinitePlace.coe_apply]
  have hinf_part : (∏ i : Fin h, Rat.infinitePlace (L Rat.infinitePlace.1 i x) /
      ⨆ j : Fin h, Rat.infinitePlace (x j)) =
      Height.mulHeight x ^ (-(h : ℝ)) * ∏ i : Fin h, Rat.infinitePlace (x i) := by
    have hL_eval : (∏ i : Fin h, Rat.infinitePlace (L Rat.infinitePlace.1 i x)) =
        ∏ i : Fin h, Rat.infinitePlace (x i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hL_inf i, LinearMap.proj_apply]
    rw [Finset.prod_div_distrib, hL_eval, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hsup_inf, div_eq_mul_inv, mul_comm _ ((Height.mulHeight x ^ h)⁻¹),
      ← Real.rpow_natCast (Height.mulHeight x) h, ← Real.rpow_neg (Height.mulHeight_pos x).le]
  have hfin_part : (∏ v ∈ Sfin, ∏ i : Fin h, v.1 (L v.1 i x) / ⨆ j : Fin h, v (x j)) =
      (∏ v ∈ SD, v (((D : ℚ) / (g : ℚ)) ^ n * ξ n)) * ∏ v ∈ Sfin, ∏ i : Fin h, v (x i) := by
    rw [Finset.prod_congr rfl hfin_factor, Finset.prod_mul_distrib]
    congr 1
    have hfilt : Sfin.filter (fun v ↦ v ∈ SD) = SD := by ext v; simp [SD]
    rw [← Finset.prod_filter (p := fun v ↦ v ∈ SD), hfilt]
  have hprod_one :
      (∏ i : Fin h, Rat.infinitePlace (x i)) * ∏ v ∈ Sfin, ∏ i : Fin h, v (x i) = 1 := by
    rw [Finset.prod_comm (s := Sfin), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ prod_infinite_mul_fin_intCast_pow_eq_one he'_nz hSfin_e n i
  rw [hinf_part, hfin_part]
  calc (Height.mulHeight x ^ (-(h : ℝ)) * ∏ i : Fin h, Rat.infinitePlace (x i)) *
        ((∏ v ∈ SD, v (((D : ℚ) / (g : ℚ)) ^ n * ξ n)) * ∏ v ∈ Sfin, ∏ i : Fin h, v (x i)) =
      Height.mulHeight x ^ (-(h : ℝ)) * (∏ v ∈ SD, v (((D : ℚ) / (g : ℚ)) ^ n * ξ n)) *
        ((∏ i : Fin h, Rat.infinitePlace (x i)) * ∏ v ∈ Sfin, ∏ i : Fin h, v (x i)) := by ring
    _ ≤ Height.mulHeight x ^ (-(h : ℝ)) * ((D : ℝ)⁻¹ ^ n * ((ξ n).den : ℝ)) := by
        rw [hprod_one, mul_one]
        exact mul_le_mul_of_nonneg_left hSD_prod (Real.rpow_nonneg (Height.mulHeight_pos x).le _)

private lemma exists_coprime_int_roots_of_nondegenerate {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    (hnd : IsNondegenerateRoots (nonzeroRootSupport ξ))
    (hh2 : 2 ≤ (nonzeroRootSupport ξ).card) :
    ∃ (r a : Fin (nonzeroRootSupport ξ).card → ℚ)
      (e' : Fin (nonzeroRootSupport ξ).card → ℤ) (g : ℤ),
      0 < g ∧ Finset.univ.gcd e' = 1 ∧ (∀ i, a i ≠ 0) ∧ (∀ i, e' i ≠ 0) ∧
      (∀ i j, i ≠ j → |e' i| ≠ |e' j|) ∧
      (∀ i, (g : ℚ) * (e' i : ℚ) = (powerSumDenom ξ : ℚ) * r i) ∧
      (∀ q : ℕ, q.Prime → q ∣ powerSumDenom ξ → ¬ q ∣ g.natAbs) ∧
      (∀ n ≥ 1, ξ n = ∑ i, a i * r i ^ n) := by
  classical
  obtain ⟨p, hp_supp, hp_nz, hp_eq⟩ := exists_finsupp_support_eq_nonzeroRootSupport hξ
  let S : Finset ℚ := nonzeroRootSupport ξ
  let h : ℕ := S.card
  let D : ℕ := powerSumDenom ξ
  have hh_pos : 0 < h := lt_of_lt_of_le (by decide) hh2
  have hD_pos : 0 < D := powerSumDenom_pos ξ
  let r : Fin h → ℚ := fun i ↦ (S.equivFin.symm i).1
  have hr_mem (i : Fin h) : r i ∈ S := (S.equivFin.symm i).2
  have hr_surj : ∀ c ∈ S, ∃ i : Fin h, r i = c := fun c hc ↦ ⟨S.equivFin ⟨c, hc⟩, by simp [r]⟩
  have hr_inj : Function.Injective r := fun _ _ hij ↦ (S.equivFin.symm).injective (Subtype.ext hij)
  have hr_ne (i : Fin h) : r i ≠ 0 := hp_nz (r i) (hp_supp.symm ▸ hr_mem i)
  let a : Fin h → ℚ := fun i ↦ p (r i)
  have ha_ne (i : Fin h) : a i ≠ 0 := Finsupp.mem_support_iff.mp (hp_supp.symm ▸ hr_mem i)
  have hξ_sum (n : ℕ) (hn : 1 ≤ n) : ξ n = ∑ i : Fin h, a i * r i ^ n := by
    rw [hp_eq n hn, Finsupp.sum, hp_supp]
    change ∑ c ∈ S, p c * c ^ n = _
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp S.equivFin.symm fun c : S ↦ p c.1 * c.1 ^ n).symm
  let e : Fin h → ℤ := fun i ↦ ((D / (r i).den : ℕ) : ℤ) * (r i).num
  have he_eq (i : Fin h) : (e i : ℚ) = (D : ℚ) * r i := by
    have hdvd : (r i).den ∣ D := den_dvd_powerSumDenom (hr_mem i)
    calc ((e i : ℤ) : ℚ) = ((D / (r i).den : ℕ) : ℚ) * (r i).num := by push_cast [e]; rfl
      _ = ((D / (r i).den : ℕ) : ℚ) * (r i * (r i).den) := by rw [Rat.mul_den_eq_num]
      _ = (((D / (r i).den * (r i).den : ℕ) : ℚ) * r i) := by push_cast; ring
      _ = (D : ℚ) * r i := by rw [Nat.div_mul_cancel hdvd]
  have he_ne (i : Fin h) : e i ≠ 0 := fun h0 ↦
    (mul_eq_zero.mp (by rw [← he_eq i, h0, Int.cast_zero] : (D : ℚ) * r i = 0)).elim
      (fun hD0 ↦ hD_pos.ne' (Nat.cast_eq_zero.mp hD0)) (hr_ne i)
  have he_abs : ∀ i j, i ≠ j → |e i| ≠ |e j| := fun i j hij habs ↦ by
    have hinj := (isNondegenerateRoots_iff_injOn_abs S).mp hnd
    have hq_abs : |(e i : ℚ)| = |(e j : ℚ)| := by exact_mod_cast habs
    rw [he_eq i, he_eq j, abs_mul, abs_mul] at hq_abs
    have hD_abs : (0 : ℚ) < |(D : ℚ)| := abs_pos.mpr (Nat.cast_ne_zero.mpr hD_pos.ne')
    exact hij (hr_inj (hinj (hr_mem i) (hr_mem j) (mul_left_cancel₀ hD_abs.ne' hq_abs)))
  have hfin_nonempty : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh_pos⟩, Finset.mem_univ _⟩
  obtain ⟨e', he_eq_gcd, he'_gcd⟩ := Finset.univ.extract_gcd e hfin_nonempty
  let g : ℤ := Finset.univ.gcd e
  have hg_pos : 0 < g := by
    have hg_nonneg : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    have hg_ne : g ≠ 0 := fun hg0 ↦
      he_ne ⟨0, hh_pos⟩ (Finset.gcd_eq_zero_iff.mp hg0 _ (Finset.mem_univ _))
    omega
  have he'_nz (i : Fin h) : e' i ≠ 0 := fun h0 ↦ by
    have h1 := he_eq_gcd i (Finset.mem_univ i); rw [h0, mul_zero] at h1; exact he_ne i h1
  have he'_abs : ∀ i j, i ≠ j → |e' i| ≠ |e' j| := fun i j hij habs ↦ he_abs i j hij (by
    rw [he_eq_gcd i (Finset.mem_univ i), he_eq_gcd j (Finset.mem_univ j), abs_mul, abs_mul, habs])
  have he_g_eq (i : Fin h) : (g : ℚ) * (e' i : ℚ) = (D : ℚ) * r i := by
    rw [← Int.cast_mul, ← he_eq_gcd i (Finset.mem_univ i), he_eq i]
  have hnot_dvd_g : ∀ q : ℕ, q.Prime → q ∣ D → ¬ q ∣ g.natAbs := fun q hq hqD ↦
    prime_not_dvd_gcd_of_dvd_powerSumDenom hr_surj he_eq hq hqD
  exact ⟨r, a, e', g, hg_pos, he'_gcd, ha_ne, he'_nz, he'_abs, he_g_eq, hnot_dvd_g, hξ_sum⟩

end MainTheoremHelpers

section MainTheorem

/-- **Corvaja–Zannier denominator growth lemma** (repaired with nondegeneracy):
for any rational power sum `ξ ∈ ℚℰ_ℚ` whose nonzero root support `nonzeroRootSupport ξ` is
nondegenerate, and any `ε > 0`, only finitely many `n : ℕ` satisfy
`((ξ n).den : ℝ) < (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)`. -/
theorem finite_den_lt_pow_mul_exp_of_nondegenerate {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    (hnd : IsNondegenerateRoots (nonzeroRootSupport ξ)) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ((ξ n).den : ℝ) < (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)}.Finite := by
  classical
  let D : ℕ := powerSumDenom ξ
  have hD_ge1 : 1 ≤ D := one_le_powerSumDenom ξ
  by_cases hD1 : D = 1
  · exact finite_den_lt_pow_mul_exp_of_denom_one hD1 hε
  have hD_ge2 : 2 ≤ D := by omega
  obtain ⟨p, hp_supp, _, hp_eq⟩ := exists_finsupp_support_eq_nonzeroRootSupport hξ
  let S : Finset ℚ := nonzeroRootSupport ξ
  let h : ℕ := S.card
  by_cases hh0 : h = 0
  · exfalso; have hD_eq : D = 1 := by
      change powerSumDenom ξ = 1; rw [powerSumDenom_def]
      change S.lcm Rat.den = 1; rw [Finset.card_eq_zero.mp hh0, Finset.lcm_empty]
    omega
  by_cases hh1 : h = 1
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hh1
    have hr_mem : r ∈ S := hr ▸ Finset.mem_singleton_self r
    have hDr : powerSumDenom ξ = r.den := by
      rw [powerSumDenom_def]; change S.lcm Rat.den = r.den
      rw [hr, Finset.lcm_singleton, normalize_eq]
    have hξ_single : ∀ n ≥ 1, ξ n = p r * r ^ n := fun n hn ↦ by
      rw [hp_eq n hn, Finsupp.sum, hp_supp]; change ∑ c ∈ S, p c * c ^ n = p r * r ^ n
      rw [hr, Finset.sum_singleton]
    have hDr' : D = r.den := hDr
    simpa [hDr] using finite_den_lt_pow_mul_exp_single_root hξ_single
      (Finsupp.mem_support_iff.mp (hp_supp.symm ▸ hr_mem)) (hDr' ▸ hD_ge2) hε
  have hh2 : 2 ≤ h := by omega
  have hh1 : 1 ≤ h := le_trans (by decide) hh2
  have hh_pos : 0 < h := hh1
  obtain ⟨r, a, e', g, hg_pos, he'_gcd, ha_ne, he'_nz, he'_abs, he_g_eq, hnot_dvd_g, hξ_sum⟩ :=
    exists_coprime_int_roots_of_nondegenerate hξ hnd hh2
  let E_max : ℝ := ⨆ i : Fin h, |(e' i : ℝ)|
  have hE_ge2 : 2 ≤ E_max := by
    let i0 : Fin h := ⟨0, hh_pos⟩; let i1 : Fin h := ⟨1, hh2⟩
    have hne_abs := he'_abs i0 i1 (by simp [i0, i1, Fin.ext_iff])
    have hpos0 := Int.one_le_abs (he'_nz i0); have hpos1 := Int.one_le_abs (he'_nz i1)
    rcases (by omega : (2 : ℤ) ≤ |e' i0| ∨ (2 : ℤ) ≤ |e' i1|) with h20 | h21 <;>
      exact le_trans (by exact_mod_cast ‹_›)
        (le_ciSup (f := fun i : Fin h ↦ |(e' i : ℝ)|) (Finite.bddAbove_range _) _)
  have hlogE_pos : 0 < Real.log E_max := Real.log_pos (by linarith)
  let prodAbs : ℕ := D * ∏ i : Fin h, (e' i).natAbs
  have hprodAbs_pos : 0 < prodAbs :=
    Nat.mul_pos (powerSumDenom_pos ξ) (Finset.prod_pos fun i _ ↦ Int.natAbs_pos.mpr (he'_nz i))
  let placeOfPrime : Nat.Primes → FinitePlace ℚ := fun q ↦
    FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q)
  let Sfin : Finset (FinitePlace ℚ) :=
    prodAbs.primeFactors.attach.image fun q ↦ placeOfPrime ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
  have hSfin_div : ∀ q : ℕ, ∀ hq : q.Prime, q ∣ D → placeOfPrime ⟨q, hq⟩ ∈ Sfin := fun q hq hqD ↦
    Finset.mem_image.mpr ⟨⟨q, Nat.mem_primeFactors.mpr
      ⟨hq, hqD.trans (dvd_mul_right _ _), hprodAbs_pos.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hnot_mem_Sfin : ∀ v : FinitePlace ℚ, v ∉ Sfin → ∀ i : Fin h,
      ¬ (Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal : ℕ) ∣ (e' i).natAbs := by
    intro v hv i hdvd
    let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
    have hq_mem : (q : ℕ) ∈ prodAbs.primeFactors := Nat.mem_primeFactors.mpr ⟨q.2, hdvd.trans
      ((Finset.dvd_prod_of_mem (fun j : Fin h ↦ (e' j).natAbs) (Finset.mem_univ i)).trans
        (dvd_mul_left _ _)), hprodAbs_pos.ne'⟩
    have hv_eq : placeOfPrime q = v := by
      dsimp [placeOfPrime, q]; rw [Equiv.symm_apply_apply, FinitePlace.mk_maximalIdeal]
    exact hv (hv_eq ▸ Finset.mem_image.mpr ⟨⟨q.1, hq_mem⟩, Finset.mem_attach _ _, rfl⟩)
  have hex_not_dvd : ∀ q : ℕ, q.Prime → ∃ i : Fin h, ¬ q ∣ (e' i).natAbs := fun q hq ↦ by
    by_contra! hall
    have hq_dvd : (q : ℤ) ∣ Finset.univ.gcd e' :=
      Finset.dvd_gcd fun i _ ↦ Int.natCast_dvd.mpr (hall i)
    rw [he'_gcd] at hq_dvd
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hq_dvd))
  choose i_of_prime hi_of_prime using hex_not_dvd
  let L_fin : FinitePlace ℚ → Fin h → Module.Dual ℚ (Fin h → ℚ) := fun v ↦
    let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
    if (q : ℕ) ∣ D then
      Function.update (fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i)
        (i_of_prime q.1 q.2)
        (∑ j : Fin h, a j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) j)
    else fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i
  have hL_fin_li (v : FinitePlace ℚ) : LinearIndependent ℚ (L_fin v) := by
    dsimp [L_fin]; split_ifs
    · exact linearIndependent_update_sum_smul_proj a _ (ha_ne _)
    · exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        simpa [Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i (1 : ℚ))
  let L : AbsoluteValue ℚ ℝ → Fin h → Module.Dual ℚ (Fin h → ℚ) := fun v ↦
    if hv : ∃ u : FinitePlace ℚ, u.1 = v then L_fin hv.choose
    else fun i : Fin h ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i
  have hnot_inf : ¬ ∃ u : FinitePlace ℚ, u.1 = Rat.infinitePlace.1 := by
    rintro ⟨u, hu⟩
    have h2 : u.1 (2 : ℚ) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (f := u.1) (by simp) u.1.map_one u.add_le (n := 2)
    rw [hu, ← InfinitePlace.coe_apply] at h2
    linarith [show Rat.infinitePlace (2 : ℚ) = 2 by simp [Rat.infinitePlace_apply]]
  have hL_inf_eq (i : Fin h) :
      L Rat.infinitePlace.1 i = LinearMap.proj (R := ℚ) (φ := fun _ : Fin h ↦ ℚ) i := by
    simp [L, hnot_inf]
  have hL_inf : LinearIndependent ℚ (L Rat.infinitePlace.1) := by
    simp only [L, hnot_inf, ↓reduceDIte]
    exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      simpa [Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i (1 : ℚ))
  have hL_fin (u : FinitePlace ℚ) : L u.1 = L_fin u := by
    have hex : ∃ u' : FinitePlace ℚ, u'.1 = u.1 := ⟨u, rfl⟩
    simp only [L, hex, ↓reduceDIte, show hex.choose = u from Subtype.ext hex.choose_spec]
  let δ : ℝ := ε / Real.log E_max
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := ℚ) (ι := Fin h) (by simpa using hh2) {Rat.infinitePlace} Sfin id
    (fun _ _ ↦ ⟨rfl⟩) (fun _ _ ↦ ⟨rfl⟩) L
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hL_inf)
    (fun v _ ↦ by rw [hL_fin v]; exact hL_fin_li v) (div_pos hε hlogE_pos)
  let x : ℕ → Fin h → ℚ := fun n i ↦ ((e' i : ℚ) ^ n)
  have hT_fin : (⋃ W ∈ T, {n : ℕ | x n ∈ W}).Finite :=
    T.finite_toSet.biUnion fun W hW ↦ finite_nat_pow_mem_submodule he'_nz he'_abs (hT_prop W hW)
  refine (Set.finite_singleton 0 |>.union hT_fin).subset fun n hn ↦ ?_
  change ((ξ n).den : ℝ) < (D : ℝ) ^ n * Real.exp (-(n : ℝ) * ε) at hn
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  right
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hx_ne : x n ≠ 0 := fun hx0 ↦
    pow_ne_zero n (Int.cast_ne_zero.mpr (he'_nz ⟨0, hh_pos⟩)) (congrFun hx0 ⟨0, hh_pos⟩)
  have hHx := (mulHeight_and_iSup_intCast_pow hh1 he'_nz he'_gcd n).1
  have happrox1 := approxProd_intCast_pow_le_den hh1 hD_ge1 hg_pos hnot_dvd_g he'_nz
    he'_gcd he_g_eq hξ_sum hSfin_div hnot_mem_Sfin hi_of_prime hL_inf_eq hL_fin hn1
  have hH_pos : 0 < Height.mulHeight (x n) := Height.mulHeight_pos (x n)
  have hH_delta : Real.exp (-(n : ℝ) * ε) = Height.mulHeight (x n) ^ (-δ) := by
    change Real.exp (-(n : ℝ) * ε) = Height.mulHeight (fun i ↦ (e' i : ℚ) ^ n) ^ (-δ)
    rw [hHx, ← Real.rpow_natCast E_max n, ← Real.rpow_mul (by linarith),
      ← Real.exp_log (by linarith : 0 < E_max), ← Real.exp_mul]
    congr 1; dsimp [δ]; field_simp [hlogE_pos.ne']
  have hden_bound : (D : ℝ)⁻¹ ^ n * ((ξ n).den : ℝ) ≤ Real.exp (-(n : ℝ) * ε) := by
    have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast powerSumDenom_pos ξ
    calc (D : ℝ)⁻¹ ^ n * ((ξ n).den : ℝ) ≤
        (D : ℝ)⁻¹ ^ n * ((D : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)) :=
          mul_le_mul_of_nonneg_left hn.le (by positivity)
      _ = ((D : ℝ)⁻¹ * (D : ℝ)) ^ n * Real.exp (-(n : ℝ) * ε) := by rw [← mul_assoc, ← mul_pow]
      _ = Real.exp (-(n : ℝ) * ε) := by rw [inv_mul_cancel₀ hD_pos_real.ne', one_pow, one_mul]
  have happrox_le : approxProd {Rat.infinitePlace} Sfin id L (x n) ≤
      Height.mulHeight (x n) ^ (-(Fintype.card (Fin h) : ℝ) - δ) := by
    calc approxProd {Rat.infinitePlace} Sfin id L (x n) ≤
        Height.mulHeight (x n) ^ (-(h : ℝ)) * ((D : ℝ)⁻¹ ^ n * ((ξ n).den : ℝ)) := happrox1
      _ ≤ Height.mulHeight (x n) ^ (-(h : ℝ)) * Height.mulHeight (x n) ^ (-δ) := by
          rw [← hH_delta]; exact mul_le_mul_of_nonneg_left hden_bound (Real.rpow_nonneg hH_pos.le _)
      _ = Height.mulHeight (x n) ^ (-(Fintype.card (Fin h) : ℝ) - δ) := by
          rw [← Real.rpow_add hH_pos, Fintype.card_fin]; ring_nf
  obtain ⟨W, hWT, hxW⟩ := hT_cov (x n) hx_ne happrox_le
  exact Set.mem_iUnion₂.mpr ⟨W, hWT, hxW⟩

/-- Eventual lower-bound formulation of Corvaja–Zannier's denominator growth lemma for rational
power sums with nondegenerate nonzero root support. -/
theorem eventually_pow_mul_exp_le_den_of_nondegenerate {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    (hnd : IsNondegenerateRoots (nonzeroRootSupport ξ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε) ≤ ((ξ n).den : ℝ) := by
  have hfin := finite_den_lt_pow_mul_exp_of_nondegenerate hξ hnd hε
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hle : n ≤ N := hN hlt
  omega

/-- Specialization of Corvaja–Zannier's denominator growth lemma to rational power sums whose
nonzero characteristic roots are all strictly positive. -/
theorem finite_den_lt_pow_mul_exp_of_pos {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    (hpos : ∀ c ∈ nonzeroRootSupport ξ, 0 < c) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ((ξ n).den : ℝ) < (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε)}.Finite :=
  finite_den_lt_pow_mul_exp_of_nondegenerate hξ (IsNondegenerateRoots.of_pos hpos) hε

/-- Eventual lower-bound formulation of Corvaja–Zannier's denominator growth lemma for rational
power sums with strictly positive nonzero characteristic roots. -/
theorem eventually_pow_mul_exp_le_den_of_pos {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    (hpos : ∀ c ∈ nonzeroRootSupport ξ, 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * ε) ≤ ((ξ n).den : ℝ) :=
  eventually_pow_mul_exp_le_den_of_nondegenerate hξ (IsNondegenerateRoots.of_pos hpos) hε

end MainTheorem

section SharpnessCounterexample

/-- Sharpness counterexample demonstrating the necessity of root nondegeneracy in Corvaja–Zannier's
denominator growth lemma: the strictly positive power sum
`ξ n := 1 + (1 / 2) ^ n - (-1 / 2) ^ n` lies in `ℚℰ_ℚ`, satisfies `∀ n, 0 < ξ n` and
`powerSumDenom ξ = 2`, has degenerate root support `{1, 1 / 2, -1 / 2}`, and violates
`((ξ n).den : ℝ) ≥ (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * (1 / 4 : ℝ))` at all
even indices `n = 2 * m` (`m ≥ 1`). -/
theorem not_finite_den_lt_pow_mul_exp_degenerate :
    let ξ : ℕ → ℚ := fun n ↦ 1 + (1 / 2 : ℚ) ^ n - (-1 / 2 : ℚ) ^ n
    IsPowerSum ℚ id ξ ∧
      (∀ n, 0 < ξ n) ∧
      powerSumDenom ξ = 2 ∧
      ¬ IsNondegenerateRoots (nonzeroRootSupport ξ) ∧
      {n : ℕ | ((ξ n).den : ℝ) <
        (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * (1 / 4 : ℝ))}.Infinite := by
  intro ξ
  have hξ : IsPowerSum ℚ id ξ := by
    have h1 : IsPowerSum ℚ id (fun n : ℕ ↦ (1 : ℚ) * (1 : ℚ) ^ n) :=
      isPowerSum_mul_pow (id : ℚ → ℚ) 1 1
    have h2 : IsPowerSum ℚ id (fun n : ℕ ↦ (1 / 2 : ℚ) ^ n) :=
      isPowerSum_pow (id : ℚ → ℚ) (1 / 2)
    have h3 : IsPowerSum ℚ id (fun n : ℕ ↦ (-1 : ℚ) * (-1 / 2 : ℚ) ^ n) :=
      isPowerSum_mul_pow (id : ℚ → ℚ) (-1) (-1 / 2)
    convert (h1.add h2).add h3 using 1
    ext n
    simp [ξ, sub_eq_add_neg]
  have hpos : ∀ n, 0 < ξ n := by
    intro n
    have hle : (-1 / 2 : ℚ) ^ n ≤ (1 / 2 : ℚ) ^ n := by
      calc (-1 / 2 : ℚ) ^ n ≤ |(-1 / 2 : ℚ) ^ n| := le_abs_self _
        _ = |(-1 / 2 : ℚ)| ^ n := abs_pow _ n
        _ = (1 / 2 : ℚ) ^ n := by norm_num
    have h1 : (1 : ℚ) ≤ ξ n := by dsimp [ξ]; linarith
    exact lt_of_lt_of_le zero_lt_one h1
  let p : ℚ →₀ ℚ :=
    Finsupp.single (1 : ℚ) 1 + Finsupp.single (1 / 2 : ℚ) 1 + Finsupp.single (-1 / 2 : ℚ) (-1)
  have hp_supp : p.support = {(1 : ℚ), 1 / 2, -1 / 2} := by
    ext x
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    dsimp [p]
    rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    rcases eq_or_ne x (1 : ℚ) with rfl | h1
    · norm_num
    · rcases eq_or_ne x (1 / 2 : ℚ) with rfl | h2
      · norm_num
      · rcases eq_or_ne x (-1 / 2 : ℚ) with rfl | h3
        · norm_num
        · simp only [h1.symm, h2.symm, h3.symm, ↓reduceIte, add_zero,
            not_true_eq_false, false_iff, not_or]
          exact ⟨h1, h2, h3⟩
  have hp0 : ∀ c ∈ p.support, c ≠ 0 := fun c hc ↦ by
    rw [hp_supp] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · norm_num
    · rcases Finset.mem_insert.mp hc' with rfl | hc'' <;>
        [norm_num; (rw [Finset.mem_singleton.mp hc'']; norm_num)]
  have hpeq : ∀ n ≥ 1, ξ n = p.sum fun c b ↦ b * c ^ n := fun n _ ↦ by
    dsimp [ξ, p]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ a₁ a₂ ↦ add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ a₁ a₂ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _)]
    ring
  have hsupp_eq : nonzeroRootSupport ξ = {(1 : ℚ), 1 / 2, -1 / 2} :=
    (nonzeroRootSupport_eq_of_finsupp hξ hp0 hpeq).trans hp_supp
  have hD : powerSumDenom ξ = 2 := by
    rw [powerSumDenom_def, hsupp_eq, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton,
      show (1 : ℚ).den = 1 by norm_num, show (1 / 2 : ℚ).den = 2 by norm_num,
      show (-1 / 2 : ℚ).den = 2 by norm_num]
    decide
  have hdeg : ¬ IsNondegenerateRoots (nonzeroRootSupport ξ) := fun hnd ↦
    (hsupp_eq ▸ hnd) (1 / 2) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (-1 / 2)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by norm_num) (by norm_num)
  have hinf : {n : ℕ | ((ξ n).den : ℝ) <
      (powerSumDenom ξ : ℝ) ^ n * Real.exp (-(n : ℝ) * (1 / 4 : ℝ))}.Infinite := by
    refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ 2 * (m + 1))
      fun m₁ m₂ hm ↦ by dsimp at hm; omega).mono ?_
    rintro _ ⟨m, rfl⟩
    change ((ξ (2 * (m + 1))).den : ℝ) <
      (powerSumDenom ξ : ℝ) ^ (2 * (m + 1)) * Real.exp (-((2 * (m + 1) : ℕ) : ℝ) * (1 / 4 : ℝ))
    have heven : ξ (2 * (m + 1)) = 1 := by
      dsimp [ξ]
      have hpow : (-1 / 2 : ℚ) ^ (2 * (m + 1)) = (1 / 2 : ℚ) ^ (2 * (m + 1)) := by
        rw [pow_mul, pow_mul]; norm_num
      rw [hpow, add_sub_cancel_right]
    have hden1 : ((ξ (2 * (m + 1))).den : ℝ) = 1 := by rw [heven]; norm_num
    have hexp_lt_two : Real.exp (1 / 4 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) <| by
      rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_three (by norm_num)
    have hbase : 1 < (2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]; exact hexp_lt_two
    have hpow_gt1 : 1 < ((2 : ℝ) * Real.exp (-(1 / 4 : ℝ))) ^ (2 * (m + 1)) :=
      one_lt_pow₀ hbase (by omega)
    rw [hden1, hD, Nat.cast_ofNat]
    refine lt_of_lt_of_eq hpow_gt1 ?_
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  exact ⟨hξ, hpos, hD, hdeg, hinf⟩

end SharpnessCounterexample

end PaperLib.PowerSum
