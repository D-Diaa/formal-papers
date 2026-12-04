module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import PaperLib.NumberTheory.Analytic.WeylSum.Differencing
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Classical Hua's Lemma for Degree-$k$ Weyl Sums

This module proves classical Hua's mean-value inequality for degree-$k$ Weyl sums
$$f_k(\alpha; P) = \sum_{m=1}^P e(\alpha m^k)$$
under standard Lean axioms: for every integer $k \ge 2$ and every $\varepsilon > 0$, there exists
$C_{k,\varepsilon} > 0$ such that for all integers $P \ge 1$,
$$\int_0^1 |f_k(\alpha; P)|^{2^k}\,d\alpha \le C_{k,\varepsilon} P^{2^k - k + \varepsilon}.$$

The proof proceeds by induction on $1 \le j \le k$, proving the intermediate $2^j$-th moment
estimate $\int_0^1 |f_k(\alpha; P)|^{2^j}\,d\alpha \ll_{k,\varepsilon} P^{2^j - j + \varepsilon}$
from Parseval orthogonality at $j = 1$, iterated Weyl differencing
(`CircleMethod.weyl_differencing_bound`), polynomial root bounds on nonzero forward differences
of $m^k$, and the divisor-count bound `TauCeti.exists_pos_card_divisors_le_rpow`.

## Main declarations

- `PaperLib.CircleMethod.exists_hua_inequality`: classical Hua's $2^k$-th moment bound for
  $k \ge 2$.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Orthogonality and integer forward differences -/

private lemma integral_zero_one_stdExp_int_hua (m : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    set F : ℝ → ℂ := fun α ↦ stdExp ((m : ℝ) * α) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp ((m : ℝ) * α)) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) ((m : ℝ) * 1) α :=
        (hasDerivAt_id α).const_mul (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp ((m : ℝ) * α)).scomp α hlin).div_const c
      have hd_eq : (((m : ℝ) * 1) • (2 * Real.pi * Complex.I * stdExp ((m : ℝ) * α))) / c =
          stdExp ((m : ℝ) * α) := by
        rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc_ne]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun α : ℝ ↦ stdExp ((m : ℝ) * α)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun α : ℝ ↦ stdExp ((m : ℝ) * α)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]; simp [mul_one, mul_zero]

private lemma weylSum_eq_phaseExpSum (k P : ℕ) (α : ℝ) :
    weylSum k P α = phaseExpSum (fun m : ℤ ↦ α * (m : ℝ) ^ k) (Finset.Icc 1 (P : ℤ)) := by
  rw [weylSum_def, phaseExpSum_def]
  refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ))
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
      by have := (Finset.mem_Icc.mp hm).2; omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun m hm ↦ ⟨m.toNat, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
      by have := (Finset.mem_Icc.mp hm).2; omega⟩,
      Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hm).1; omega)⟩)
    fun _ _ ↦ by simp

private def fwdDiffInt (h₀ : ℤ) (f : ℤ → ℤ) (m : ℤ) : ℤ := f (m + h₀) - f m

private def iterFwdDiffInt : ∀ {j : ℕ}, (Fin j → ℤ) → (ℤ → ℤ) → ℤ → ℤ
  | 0, _, f, m => f m
  | _ + 1, h, f, m => iterFwdDiffInt (Fin.tail h) (fwdDiffInt (h 0) f) m

private lemma iterFwdDiffInt_const_mul : ∀ {j : ℕ} (h : Fin j → ℤ) (c : ℤ) (g : ℤ → ℤ) (n : ℤ),
    iterFwdDiffInt h (fun x ↦ c * g x) n = c * iterFwdDiffInt h g n
  | 0, _, _, _, _ => by simp [iterFwdDiffInt]
  | _ + 1, h, c, g, n => by
    rw [iterFwdDiffInt, iterFwdDiffInt]
    have hg : fwdDiffInt (h 0) (fun x ↦ c * g x) = fun x ↦ c * fwdDiffInt (h 0) g x := by
      ext x; simp [fwdDiffInt]; ring
    rw [hg]
    exact iterFwdDiffInt_const_mul (Fin.tail h) c (fwdDiffInt (h 0) g) n

private lemma iterFwdDiff_intCast {j : ℕ} (h : Fin j → ℤ) (α : ℝ) (f : ℤ → ℤ) (m : ℤ) :
    iterFwdDiff h (fun n : ℤ ↦ α * (f n : ℝ)) m = α * ((iterFwdDiffInt h f m : ℤ) : ℝ) := by
  induction j generalizing f with
  | zero => simp [iterFwdDiffInt]
  | succ j ih =>
    rw [iterFwdDiff_succ, iterFwdDiffInt]
    have hf : fwdDiff (h 0) (fun n : ℤ ↦ α * (f n : ℝ)) =
        fun n : ℤ ↦ α * ((fwdDiffInt (h 0) f n : ℤ) : ℝ) := by
      ext n; simp [fwdDiff_apply, fwdDiffInt]; ring
    rw [hf]
    exact ih (Fin.tail h) (fwdDiffInt (h 0) f)

/-! ### Polynomial structure of iterated forward differences -/

private noncomputable def polyFwdDiffQuot (h₀ : ℤ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i) *
      ∑ t ∈ Finset.range i, Polynomial.C ((i.choose t : ℤ) * h₀ ^ (i - 1 - t)) * Polynomial.X ^ t

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma X_add_C_pow_sub_X_pow (h₀ : ℤ) (i : ℕ) :
    (Polynomial.X + Polynomial.C h₀) ^ i - Polynomial.X ^ i =
      Polynomial.C h₀ *
        ∑ t ∈ Finset.range i, Polynomial.C ((i.choose t : ℤ) * h₀ ^ (i - 1 -
          t)) * Polynomial.X ^ t := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hti : t < i := Finset.mem_range.mp ht
  have hsplit : i - t = (i - 1 - t) + 1 := by omega
  rw [hsplit, pow_succ, ← Polynomial.C_pow, ← Polynomial.C_mul,
    ← map_natCast Polynomial.C (i.choose t)]
  simp only [Polynomial.C_mul, Polynomial.C_pow]
  ring

private lemma C_mul_polyFwdDiffQuot (h₀ : ℤ) (p : Polynomial ℤ) :
    Polynomial.C h₀ * polyFwdDiffQuot h₀ p = p.comp (Polynomial.X + Polynomial.C h₀) - p := by
  conv_rhs =>
    lhs; rw [p.as_sum_range_C_mul_X_pow]
  conv_rhs =>
    rhs; rw [p.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [← Finset.sum_sub_distrib, polyFwdDiffQuot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, X_add_C_pow_sub_X_pow]
  ring

private lemma polyFwdDiffQuot_coeff_ge {h₀ : ℤ} {p : Polynomial ℤ} {m : ℕ}
    (hm : p.natDegree ≤ m) : (polyFwdDiffQuot h₀ p).coeff m = 0 := by
  rw [polyFwdDiffQuot, coeff_finset_sum_poly]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_C_mul, coeff_finset_sum_poly]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t ht ↦ ?_)
  have htm : t < m := (Finset.mem_range.mp ht).trans_le (hi_le.trans hm)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm htm.ne, mul_zero]

private lemma polyFwdDiffQuot_coeff_pred {h₀ : ℤ} {p : Polynomial ℤ} (hp : 1 ≤ p.natDegree) :
    (polyFwdDiffQuot h₀ p).coeff (p.natDegree - 1) = (p.natDegree : ℤ) * p.leadingCoeff := by
  rw [polyFwdDiffQuot, coeff_finset_sum_poly, Finset.sum_range_succ]
  have hlt : ∑ i ∈ Finset.range p.natDegree, (Polynomial.C (p.coeff i) *
      ∑ t ∈ Finset.range i, Polynomial.C ((i.choose t : ℤ) * h₀ ^ (i - 1 - t)) *
        Polynomial.X ^ t).coeff (p.natDegree - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul, coeff_finset_sum_poly]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t ht ↦ ?_)
    have hti : t < i := Finset.mem_range.mp ht
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
  rw [hlt, zero_add, Polynomial.coeff_C_mul, coeff_finset_sum_poly]
  have hsplit : p.natDegree = (p.natDegree - 1) + 1 := by omega
  rw [show Finset.range p.natDegree = Finset.range ((p.natDegree - 1) + 1) by
    congr 1, Finset.sum_range_succ]
  have hlt2 : ∑ t ∈ Finset.range (p.natDegree - 1),
      (Polynomial.C ((p.natDegree.choose t : ℤ) * h₀ ^ (p.natDegree - 1 - t)) *
        Polynomial.X ^ t).coeff (p.natDegree - 1) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_lt : t < p.natDegree - 1 := Finset.mem_range.mp ht
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm ht_lt.ne, mul_zero]
  rw [hlt2, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
    Nat.sub_self, pow_zero, mul_one, Nat.choose_symm hp,
    Nat.choose_one_right, Polynomial.leadingCoeff]
  ring

private lemma polyFwdDiffQuot_natDegree_and_leadingCoeff (h₀ : ℤ) {p : Polynomial ℤ}
    (hp : 1 ≤ p.natDegree) :
    (polyFwdDiffQuot h₀ p).natDegree = p.natDegree - 1 ∧
      (polyFwdDiffQuot h₀ p).leadingCoeff = (p.natDegree : ℤ) * p.leadingCoeff := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hlc_ne : (p.natDegree : ℤ) * p.leadingCoeff ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hcoeff_ne : (polyFwdDiffQuot h₀ p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [polyFwdDiffQuot_coeff_pred hp]; exact hlc_ne
  have hnd : (polyFwdDiffQuot h₀ p).natDegree = p.natDegree - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦
      polyFwdDiffQuot_coeff_ge (by omega)
  refine ⟨hnd, ?_⟩
  rw [Polynomial.leadingCoeff, hnd, polyFwdDiffQuot_coeff_pred hp]

private noncomputable def iterPolyFwdDiffQuot :
    ∀ {j : ℕ}, (Fin j → ℤ) → Polynomial ℤ → Polynomial ℤ
  | 0, _, p => p
  | _ + 1, h, p => iterPolyFwdDiffQuot (Fin.tail h) (polyFwdDiffQuot (h 0) p)

private lemma iterFwdDiffInt_eval_poly {j : ℕ} (h : Fin j → ℤ) (p : Polynomial ℤ) (m : ℤ) :
    iterFwdDiffInt h (fun n : ℤ ↦ p.eval n) m =
      (∏ r : Fin j, h r) * (iterPolyFwdDiffQuot h p).eval m := by
  induction j generalizing p with
  | zero => simp [iterFwdDiffInt, iterPolyFwdDiffQuot]
  | succ j ih =>
    rw [iterFwdDiffInt, iterPolyFwdDiffQuot, Fin.prod_univ_succ]
    have hfun : fwdDiffInt (h 0) (fun n : ℤ ↦ p.eval n) =
        fun n : ℤ ↦ h 0 * (polyFwdDiffQuot (h 0) p).eval n := by
      ext n
      have hev := congrArg (Polynomial.eval n) (C_mul_polyFwdDiffQuot (h 0) p)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] at hev
      exact hev.symm
    rw [hfun, iterFwdDiffInt_const_mul, ih (Fin.tail h) (polyFwdDiffQuot (h 0) p)]
    change h 0 * ((∏ r : Fin j, h r.succ) * _) = (h 0 * ∏ i : Fin j, h i.succ) * _
    ring

private lemma iterPolyFwdDiffQuot_X_pow_deg_lc {j k : ℕ} (hj : j ≤ k) (h : Fin j → ℤ) :
    (iterPolyFwdDiffQuot h ((Polynomial.X : Polynomial ℤ) ^ k)).natDegree = k - j ∧
      (iterPolyFwdDiffQuot h ((Polynomial.X : Polynomial ℤ) ^ k)).leadingCoeff ≠ 0 := by
  have hgen : ∀ (j : ℕ) (h : Fin j → ℤ) (p : Polynomial ℤ),
      j ≤ p.natDegree → p ≠ 0 →
        (iterPolyFwdDiffQuot h p).natDegree = p.natDegree - j ∧
          (iterPolyFwdDiffQuot h p).leadingCoeff ≠ 0 := by
    intro j
    induction j with
    | zero =>
      intro h p _ hp_ne
      simp [iterPolyFwdDiffQuot, Polynomial.leadingCoeff_ne_zero.mpr hp_ne]
    | succ j ih =>
      intro h p hjp hp_ne
      rw [iterPolyFwdDiffQuot]
      have hp1 : 1 ≤ p.natDegree := by omega
      have hstep := polyFwdDiffQuot_natDegree_and_leadingCoeff (h 0) hp1
      have hq_ne : polyFwdDiffQuot (h 0) p ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hstep
        exact mul_ne_zero (Int.natCast_ne_zero.mpr (by omega))
          (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hstep.2.symm
      have hih := ih (Fin.tail h) (polyFwdDiffQuot (h 0) p) (by omega) hq_ne
      rw [hstep.1] at hih
      exact ⟨by rw [hih.1]; omega, hih.2⟩
  have hne : (Polynomial.X : Polynomial ℤ) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have hnd : ((Polynomial.X : Polynomial ℤ) ^ k).natDegree = k := Polynomial.natDegree_X_pow k
  have hres := hgen j h ((Polynomial.X : Polynomial ℤ) ^ k) (by omega) hne
  exact ⟨by rw [hres.1, hnd], hres.2⟩

/-! ### Counting solutions to the differenced Diophantine equation -/

private lemma card_zero_diff_pairs_le {j k P : ℕ} (hjk : j < k) (hP : 1 ≤ P) :
    ((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P) ×ˢ
        Finset.Icc (1 : ℤ) P).filter
        (fun q ↦ iterFwdDiffInt q.1 (fun n : ℤ ↦ n ^ k) q.2 = 0)).card : ℝ) ≤
      (k : ℝ) * (2 * (P : ℝ)) ^ j := by
  classical
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  set J : Finset ℤ := Finset.Icc 1 (P : ℤ)
  set S := (Box ×ˢ J).filter (fun q ↦ iterFwdDiffInt q.1 (fun n : ℤ ↦ n ^ k) q.2 = 0)
  have hcard_Ioo : (Finset.Ioo (-(P : ℤ)) (P : ℤ)).card ≤ 2 * P := by rw [Int.card_Ioo]; omega
  have hcard_Box : Box.card ≤ (2 * P) ^ j := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hcard_Ioo j
  have hsplit : S.card ≤
      (S.filter (fun q ↦ ∏ r : Fin j, q.1 r = 0)).card +
        (S.filter (fun q ↦ ∏ r : Fin j, q.1 r ≠ 0)).card := by
    rw [Finset.card_filter_add_card_filter_not (s := S) (p := fun q ↦ ∏ r : Fin j, q.1 r = 0)]
  have hpart1 : (S.filter (fun q ↦ ∏ r : Fin j, q.1 r = 0)).card ≤ j * (2 * P) ^ j := by
    set Box0 : Finset (Fin j → ℤ) := Box.filter (fun h ↦ ∏ r : Fin j, h r = 0)
    have hsub1 : S.filter (fun q ↦ ∏ r : Fin j, q.1 r = 0) ⊆ Box0 ×ˢ J := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hmem := (Finset.mem_filter.mp hq.1).1
      rw [Finset.mem_product] at hmem ⊢
      exact ⟨Finset.mem_filter.mpr ⟨hmem.1, hq.2⟩, hmem.2⟩
    have hBox0_le : Box0.card ≤ j * (2 * P) ^ (j - 1) := by
      set T : Fin j → Finset (Fin j → ℤ) := fun r₀ ↦
        Fintype.piFinset fun r : Fin j ↦
          if r = r₀ then ({0} : Finset ℤ) else Finset.Ioo (-(P : ℤ)) P
      have hsubB : Box0 ⊆ Finset.univ.biUnion T := by
        intro h hh
        rw [Finset.mem_filter, Fintype.mem_piFinset, Finset.prod_eq_zero_iff] at hh
        rcases hh with ⟨hh_mem, r₀, _, hr₀⟩
        refine Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ r₀, Fintype.mem_piFinset.mpr fun r ↦ ?_⟩
        split_ifs with heq
        · subst heq; exact Finset.mem_singleton.mpr hr₀
        · exact hh_mem r
      have hT_le : ∀ r₀ : Fin j, (T r₀).card ≤ (2 * P) ^ (j - 1) := fun r₀ ↦ by
        dsimp [T]
        rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [↓reduceIte, Finset.card_singleton, one_mul]
        have hprod_eq : ∏ x ∈ Finset.univ.erase r₀,
            (if x = r₀ then ({0} : Finset ℤ) else Finset.Ioo (-(P : ℤ)) P).card =
            (Finset.Ioo (-(P : ℤ)) (P : ℤ)).card ^ (j - 1) :=
          (Finset.prod_congr (g := fun _ ↦ (Finset.Ioo (-(P : ℤ)) (P : ℤ)).card) rfl fun x hx ↦ by
            simp [Finset.ne_of_mem_erase hx]).trans
            (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
              Finset.card_fin])
        exact hprod_eq ▸ Nat.pow_le_pow_left hcard_Ioo (j - 1)
      exact (Finset.card_le_card hsubB).trans
        (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun r₀ _ ↦ hT_le r₀).trans_eq (by simp)))
    have hcard_J : J.card = P := by
      dsimp [J]; rw [Int.card_Icc]; omega
    calc (S.filter (fun q ↦ ∏ r : Fin j, q.1 r = 0)).card
        ≤ (Box0 ×ˢ J).card := Finset.card_le_card hsub1
      _ = Box0.card * J.card := Finset.card_product Box0 J
      _ ≤ (j * (2 * P) ^ (j - 1)) * P := Nat.mul_le_mul hBox0_le (by rw [hcard_J])
      _ ≤ j * (2 * P) ^ j := by
          rcases eq_or_ne j 0 with rfl | hj0
          · simp
          · have hpow : (2 * P) ^ (j - 1) * P ≤ (2 * P) ^ (j - 1) * (2 * P) :=
              Nat.mul_le_mul_left _ (by omega)
            calc (j * (2 * P) ^ (j - 1)) * P
                = j * ((2 * P) ^ (j - 1) * P) := by ring
              _ ≤ j * ((2 * P) ^ (j - 1) * (2 * P)) := Nat.mul_le_mul_left j hpow
              _ = j * (2 * P) ^ j := by
                  rw [← pow_succ, show j - 1 + 1 = j by omega]
  have hpart2 : (S.filter (fun q ↦ ∏ r : Fin j, q.1 r ≠ 0)).card ≤ (k - j) * (2 * P) ^ j := by
    set BoxNz : Finset (Fin j → ℤ) := Box.filter (fun h ↦ ∏ r : Fin j, h r ≠ 0)
    set RootsOf : (Fin j → ℤ) → Finset ℤ := fun h ↦
      (iterPolyFwdDiffQuot h ((Polynomial.X : Polynomial ℤ) ^ k)).roots.toFinset
    have hinj : Finset.card (S.filter (fun q ↦ ∏ r : Fin j, q.1 r ≠ 0)) ≤
        (BoxNz.sigma RootsOf).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.1, q.2⟩) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        have hmem := Finset.mem_filter.mp hq.1
        rw [Finset.mem_product] at hmem
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
        refine ⟨⟨hmem.1.1, hq.2⟩, Multiset.mem_toFinset.mpr ?_⟩
        set Q : Polynomial ℤ := iterPolyFwdDiffQuot q.1 ((Polynomial.X : Polynomial ℤ) ^ k)
        have hdeg := iterPolyFwdDiffQuot_X_pow_deg_lc hjk.le q.1
        have hQ_ne : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hdeg.2
        have heval : iterFwdDiffInt q.1 (fun n : ℤ ↦ n ^ k) q.2 =
            (∏ r : Fin j, q.1 r) * Q.eval q.2 := by
          simpa [Polynomial.eval_pow, Polynomial.eval_X] using
            iterFwdDiffInt_eval_poly q.1 ((Polynomial.X : Polynomial ℤ) ^ k) q.2
        rw [hmem.2, eq_comm, mul_eq_zero] at heval
        exact (Polynomial.mem_roots hQ_ne).mpr (heval.resolve_left hq.2)
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq] at h
        exact Prod.ext h.1 (eq_of_heq h.2)
    have hfib : ∀ h ∈ BoxNz, (RootsOf h).card ≤ k - j := fun h _ ↦ by
      have hdeg := iterPolyFwdDiffQuot_X_pow_deg_lc hjk.le h
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg.1)
    calc (S.filter (fun q ↦ ∏ r : Fin j, q.1 r ≠ 0)).card
        ≤ (BoxNz.sigma RootsOf).card := hinj
      _ = ∑ h ∈ BoxNz, (RootsOf h).card := Finset.card_sigma _ _
      _ ≤ ∑ _h ∈ BoxNz, (k - j) := Finset.sum_le_sum hfib
      _ = BoxNz.card * (k - j) := by simp
      _ ≤ (2 * P) ^ j * (k - j) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hcard_Box)
      _ = (k - j) * (2 * P) ^ j := Nat.mul_comm _ _
  have hnat : S.card ≤ k * (2 * P) ^ j := by
    calc S.card ≤ j * (2 * P) ^ j + (k - j) * (2 * P) ^ j :=
      hsplit.trans (Nat.add_le_add hpart1 hpart2)
      _ = (j + (k - j)) * (2 * P) ^ j := by ring
      _ = k * (2 * P) ^ j := by rw [Nat.add_sub_of_le hjk.le]
  exact_mod_cast hnat

private lemma card_nz_diff_fiber_le {j k P : ℕ} (_hj : 1 ≤ j) (hjk : j < k) {n : ℤ} (hn : n ≠ 0) :
    ((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P) ×ˢ
        Finset.Icc (1 : ℤ) P).filter
        (fun q ↦ iterFwdDiffInt q.1 (fun m : ℤ ↦ m ^ k) q.2 = n)).card : ℝ) ≤
      (k - j : ℝ) * (2 * (n.natAbs.divisors.card : ℝ)) ^ j := by
  classical
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  set D : Finset ℤ :=
    n.natAbs.divisors.image Nat.cast ∪ n.natAbs.divisors.image (fun d : ℕ ↦ -(d : ℤ))
  have hD_card : D.card ≤ 2 * n.natAbs.divisors.card :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans_eq (by omega))
  set BoxD : Finset (Fin j → ℤ) := (Fintype.piFinset fun _ : Fin j ↦ D).filter
    fun h ↦ ∏ r : Fin j, h r ≠ 0
  set RootsOf : (Fin j → ℤ) → Finset ℤ := fun h ↦
    (Polynomial.C (∏ r : Fin j, h r) *
      iterPolyFwdDiffQuot h ((Polynomial.X : Polynomial ℤ) ^ k) - Polynomial.C n).roots.toFinset
  have hn_nat : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hinj : ((Box ×ˢ Finset.Icc (1 : ℤ) P).filter
      (fun q ↦ iterFwdDiffInt q.1 (fun m : ℤ ↦ m ^ k) q.2 = n)).card ≤
      (BoxD.sigma RootsOf).card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.1, q.2⟩) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      have heval : iterFwdDiffInt q.1 (fun m : ℤ ↦ m ^ k) q.2 =
          (∏ r : Fin j, q.1 r) *
            (iterPolyFwdDiffQuot q.1 ((Polynomial.X : Polynomial ℤ) ^ k)).eval q.2 := by
        simpa [Polynomial.eval_pow, Polynomial.eval_X] using
          iterFwdDiffInt_eval_poly q.1 ((Polynomial.X : Polynomial ℤ) ^ k) q.2
      rw [hq.2] at heval
      have hprod_ne : ∏ r : Fin j, q.1 r ≠ 0 := by
        intro h0; rw [h0, zero_mul] at heval; exact hn heval
      have hprod_dvd : (∏ r : Fin j, q.1 r) ∣ n := ⟨_, heval⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
      refine ⟨⟨Fintype.mem_piFinset.mpr fun r ↦ ?_, hprod_ne⟩, Multiset.mem_toFinset.mpr ?_⟩
      · have hr_dvd : (q.1 r).natAbs ∣ n.natAbs :=
          Int.natAbs_dvd_natAbs.mpr
            ((Finset.dvd_prod_of_mem q.1 (Finset.mem_univ r)).trans hprod_dvd)
        have hmem : (q.1 r).natAbs ∈ n.natAbs.divisors := Nat.mem_divisors.mpr ⟨hr_dvd, hn_nat⟩
        dsimp [D]; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        rcases Int.natAbs_eq (q.1 r) with hpos | hneg
        · exact Or.inl ⟨(q.1 r).natAbs, hmem, hpos.symm⟩
        · exact Or.inr ⟨(q.1 r).natAbs, hmem, hneg.symm⟩
      · set Q : Polynomial ℤ := iterPolyFwdDiffQuot q.1 ((Polynomial.X : Polynomial ℤ) ^ k)
        set R : Polynomial ℤ := Polynomial.C (∏ r : Fin j, q.1 r) * Q - Polynomial.C n
        have hdeg := iterPolyFwdDiffQuot_X_pow_deg_lc hjk.le q.1
        have hdeg_mul : (Polynomial.C (∏ r : Fin j, q.1 r) * Q).natDegree = k - j := by
          rw [Polynomial.natDegree_C_mul hprod_ne, hdeg.1]
        have hR_deg : R.natDegree = k - j := by
          dsimp [R]; rw [Polynomial.natDegree_sub_C, hdeg_mul]
        have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
        refine (Polynomial.mem_roots hR_ne).mpr ?_
        rw [Polynomial.IsRoot.def]; dsimp [R]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        rw [← heval, sub_self]
    · intro a _ b _ h
      cases a; cases b; simp only [Sigma.mk.injEq] at h
      exact Prod.ext h.1 (eq_of_heq h.2)
  have hfib : ∀ h ∈ BoxD, (RootsOf h).card ≤ k - j := fun h hh ↦ by
    have hprod_ne : ∏ r : Fin j, h r ≠ 0 := (Finset.mem_filter.mp hh).2
    have hdeg := iterPolyFwdDiffQuot_X_pow_deg_lc hjk.le h
    have hdeg_R : (Polynomial.C (∏ r : Fin j, h r) *
        iterPolyFwdDiffQuot h ((Polynomial.X : Polynomial ℤ) ^ k) - Polynomial.C n).natDegree =
        k - j := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul hprod_ne, hdeg.1]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg_R)
  have hnat : ((Box ×ˢ Finset.Icc (1 : ℤ) P).filter
      (fun q ↦ iterFwdDiffInt q.1 (fun m : ℤ ↦ m ^ k) q.2 = n)).card ≤
      (k - j) * (2 * n.natAbs.divisors.card) ^ j := by
    calc _ ≤ (BoxD.sigma RootsOf).card := hinj
      _ = ∑ h ∈ BoxD, (RootsOf h).card := Finset.card_sigma _ _
      _ ≤ ∑ _h ∈ BoxD, (k - j) := Finset.sum_le_sum hfib
      _ = BoxD.card * (k - j) := by simp
      _ ≤ D.card ^ j * (k - j) := by
          have hBoxD : BoxD.card ≤ D.card ^ j := by
            calc BoxD.card ≤ (Fintype.piFinset fun _ : Fin j ↦ D).card := Finset.card_filter_le _ _
              _ = D.card ^ j := by simp [Fintype.card_piFinset]
          exact Nat.mul_le_mul_right _ hBoxD
      _ ≤ (2 * n.natAbs.divisors.card) ^ j * (k - j) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD_card j)
      _ = (k - j) * (2 * n.natAbs.divisors.card) ^ j := Nat.mul_comm _ _
  have hcast : (((k - j : ℕ) : ℝ)) = (k : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjk.le]
  calc (((Box ×ˢ Finset.Icc (1 : ℤ) P).filter
        (fun q ↦ iterFwdDiffInt q.1 (fun m : ℤ ↦ m ^ k) q.2 = n)).card : ℝ)
      ≤ ((k - j : ℕ) : ℝ) * (2 * (n.natAbs.divisors.card : ℝ)) ^ j := by exact_mod_cast hnat
    _ = (k - j : ℝ) * (2 * (n.natAbs.divisors.card : ℝ)) ^ j := by rw [hcast]

/-! ### Mean-value orthogonality and Hua's inductive step -/

private lemma integral_weylSum_two_pow_eq_card (k P m : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 * m) =
      (((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 P) ×ˢ
        (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 P)).filter
        (fun xy ↦ ∑ i : Fin m, xy.1 i ^ k = ∑ i : Fin m, xy.2 i ^ k)).card := by
  set Pi_m : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 P
  have hexpand : ∀ α : ℝ, ((‖weylSum k P α‖ ^ (2 * m) : ℝ) : ℂ) =
      ∑ xy ∈ Pi_m ×ˢ Pi_m,
        stdExp (α * ((((∑ i : Fin m, xy.1 i ^ k : ℕ) : ℤ) -
          ((∑ i : Fin m, xy.2 i ^ k : ℕ) : ℤ) : ℤ) : ℝ)) := fun α ↦ by
    have hpow_conj : ((‖weylSum k P α‖ ^ (2 * m) : ℝ) : ℂ) =
        weylSum k P α ^ m * (star (weylSum k P α)) ^ m := by
      rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        ← Complex.star_def, mul_pow]
    have hprod_std : ∀ (x : Fin m → ℕ) (s : ℝ),
        (∏ i : Fin m, stdExp (s * (x i : ℝ) ^ k)) = stdExp (s * ∑ i : Fin m, (x i : ℝ) ^ k) := by
      intro x s
      have hp : ∀ (S : Finset (Fin m)),
          (∏ i ∈ S, stdExp (s * (x i : ℝ) ^ k)) = stdExp (∑ i ∈ S, s * (x i : ℝ) ^ k) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, stdExp_add]
      rw [hp, Finset.mul_sum]
    have hweyl_m : weylSum k P α ^ m =
        ∑ x ∈ Pi_m, stdExp (α * ((∑ i : Fin m, x i ^ k : ℕ) : ℝ)) := by
      have h1 : weylSum k P α ^ m =
          ∏ _i : Fin m, ∑ a ∈ Finset.Icc 1 P, stdExp (α * (a : ℝ) ^ k) := by
        rw [weylSum_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hprod_std]; congr 1; push_cast; rfl
    have hstar_m : (star (weylSum k P α)) ^ m =
        ∑ y ∈ Pi_m, stdExp (-(α * ((∑ i : Fin m, y i ^ k : ℕ) : ℝ))) := by
      have hstar1 : star (weylSum k P α) =
          ∑ a ∈ Finset.Icc 1 P, stdExp (-(α * (a : ℝ) ^ k)) := by
        rw [weylSum_def, star_sum]
        exact Finset.sum_congr rfl fun a _ ↦ star_stdExp _
      have h1 : (star (weylSum k P α)) ^ m =
          ∏ _i : Fin m, ∑ a ∈ Finset.Icc 1 P, stdExp (-(α * (a : ℝ) ^ k)) := by
        rw [hstar1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hneg : ∀ (a : Fin m), -(α * (y a : ℝ) ^ k) = (-α) * (y a : ℝ) ^ k := fun _ ↦ by ring
      simp_rw [hneg]
      rw [hprod_std]; congr 1; push_cast; ring
    rw [hpow_conj, hweyl_m, hstar_m, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [← stdExp_add]
    congr 1; push_cast; ring
  have hint_eq : ((∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 * m) : ℝ) : ℂ) =
      (((Pi_m ×ˢ Pi_m).filter
        (fun xy ↦ ∑ i : Fin m, xy.1 i ^ k = ∑ i : Fin m, xy.2 i ^ k)).card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    have hterm : ∀ xy : (Fin m → ℕ) × (Fin m → ℕ),
        ∫ α in (0 : ℝ)..1,
          stdExp (α * ((((∑ i : Fin m, xy.1 i ^ k : ℕ) : ℤ) -
            ((∑ i : Fin m, xy.2 i ^ k : ℕ) : ℤ) : ℤ) : ℝ)) =
        if ∑ i : Fin m, xy.1 i ^ k = ∑ i : Fin m, xy.2 i ^ k then (1 : ℂ) else 0 := fun xy ↦ by
      have hcom : ∀ α : ℝ,
          stdExp (α * ((((∑ i : Fin m, xy.1 i ^ k : ℕ) : ℤ) -
            ((∑ i : Fin m, xy.2 i ^ k : ℕ) : ℤ) : ℤ) : ℝ)) =
          stdExp (((((∑ i : Fin m, xy.1 i ^ k : ℕ) : ℤ) -
            ((∑ i : Fin m, xy.2 i ^ k : ℕ) : ℤ) : ℤ) : ℝ) * α) := fun _ ↦ by rw [mul_comm]
      simp_rw [hcom, integral_zero_one_stdExp_int_hua]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Int.ofNat.inj (sub_eq_zero.mp h1)) h2
      · exact absurd (sub_eq_zero.mpr (congrArg Nat.cast h2)) h1
      · rfl
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
  exact Complex.ofReal_injective hint_eq

private lemma two_pow_ge_succ_hua (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    omega

private lemma hua_weylSum_two_pow_expand {k j P : ℕ} (hj : 1 ≤ j) (α : ℝ) :
    ((‖weylSum k P α‖ ^ (2 ^ j) : ℝ) : ℂ) =
      ∑ xy ∈ (Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P) ×ˢ
          (Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P),
        stdExp (α * ((((∑ i : Fin (2 ^ (j - 1)), xy.1 i ^ k : ℕ) : ℤ) -
          ((∑ i : Fin (2 ^ (j - 1)), xy.2 i ^ k : ℕ) : ℤ) : ℤ) : ℝ)) := by
  set r : ℕ := 2 ^ (j - 1)
  have h2r : 2 * r = 2 ^ j := by dsimp [r]; rw [← pow_succ', show j - 1 + 1 = j by omega]
  set Pi_r : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 P
  have hpow_conj : ((‖weylSum k P α‖ ^ (2 ^ j) : ℝ) : ℂ) =
      weylSum k P α ^ r * (star (weylSum k P α)) ^ r := by
    rw [← h2r, pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.star_def, mul_pow]
  have hprod_std : ∀ (x : Fin r → ℕ) (s : ℝ),
      (∏ i : Fin r, stdExp (s * (x i : ℝ) ^ k)) = stdExp (s * ∑ i : Fin r, (x i : ℝ) ^ k) := by
    intro x s
    have hp : ∀ (S : Finset (Fin r)),
        (∏ i ∈ S, stdExp (s * (x i : ℝ) ^ k)) = stdExp (∑ i ∈ S, s * (x i : ℝ) ^ k) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, stdExp_add]
    rw [hp, Finset.mul_sum]
  have hweyl_r : weylSum k P α ^ r =
      ∑ x ∈ Pi_r, stdExp (α * ((∑ i : Fin r, x i ^ k : ℕ) : ℝ)) := by
    have h1 : weylSum k P α ^ r =
        ∏ _i : Fin r, ∑ a ∈ Finset.Icc 1 P, stdExp (α * (a : ℝ) ^ k) := by
      rw [weylSum_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hprod_std]; congr 1; push_cast; rfl
  have hstar_r : (star (weylSum k P α)) ^ r =
      ∑ y ∈ Pi_r, stdExp (-(α * ((∑ i : Fin r, y i ^ k : ℕ) : ℝ))) := by
    have hstar1 : star (weylSum k P α) =
        ∑ a ∈ Finset.Icc 1 P, stdExp (-(α * (a : ℝ) ^ k)) := by
      rw [weylSum_def, star_sum]
      exact Finset.sum_congr rfl fun a _ ↦ star_stdExp _
    have h1 : (star (weylSum k P α)) ^ r =
        ∏ _i : Fin r, ∑ a ∈ Finset.Icc 1 P, stdExp (-(α * (a : ℝ) ^ k)) := by
      rw [hstar1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hneg : ∀ (a : Fin r), -(α * (y a : ℝ) ^ k) = (-α) * (y a : ℝ) ^ k := fun _ ↦ by ring
    simp_rw [hneg]
    rw [hprod_std]; congr 1; push_cast; ring
  rw [hpow_conj, hweyl_r, hstar_r, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [← stdExp_add]
  congr 1; push_cast; ring

private lemma hua_integral_step_le_card {k j P : ℕ} (hj : 1 ≤ j) :
    ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ (j + 1)) ≤
      (2 * (P : ℝ)) ^ (2 ^ j - j - 1) *
        (((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).sigma
            fun h ↦ shiftedInter (Finset.Icc 1 (P : ℤ)) h) ×ˢ
          ((Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P) ×ˢ
            (Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P))).filter
          (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 +
            (∑ i : Fin (2 ^ (j - 1)), (p.2.1 i : ℤ) ^ k -
              ∑ i : Fin (2 ^ (j - 1)), (p.2.2 i : ℤ) ^ k) = 0)).card : ℝ) := by
  set r : ℕ := 2 ^ (j - 1)
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  set J : Finset ℤ := Finset.Icc 1 (P : ℤ)
  set Pi_r : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 P
  let Δ : (Fin j → ℤ) → ℤ → ℤ := fun h m ↦ iterFwdDiffInt h (fun n : ℤ ↦ n ^ k) m
  set AllIdx := (Box.sigma fun h ↦ shiftedInter J h) ×ˢ (Pi_r ×ˢ Pi_r)
  have h2j1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  have hpt : ∀ α : ℝ, ‖weylSum k P α‖ ^ (2 ^ (j + 1)) ≤
      (2 * (P : ℝ)) ^ (2 ^ j - j - 1) *
        (∑ p ∈ AllIdx,
          stdExp (((Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
            ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) : ℤ) : ℝ) * α)).re := fun α ↦ by
    have hdiff := weyl_differencing_bound (P := P) hj (Finset.Subset.rfl : J ⊆ J)
      (fun m : ℤ ↦ α * (m : ℝ) ^ k)
    rw [← weylSum_eq_phaseExpSum] at hdiff
    have hpow2 := hua_weylSum_two_pow_expand (k := k) (P := P) hj α
    have hmul := mul_le_mul_of_nonneg_right hdiff
      (pow_nonneg (norm_nonneg (weylSum k P α)) (2 ^ j))
    rw [← pow_add, ← h2j1] at hmul
    refine hmul.trans_eq ?_
    rw [mul_assoc]
    congr 1
    set Z : ℂ := ∑ h ∈ Box, ∑ m ∈ shiftedInter J h,
      stdExp (iterFwdDiff h (fun n : ℤ ↦ α * (n : ℝ) ^ k) m)
    have hre_mul : Z.re * ‖weylSum k P α‖ ^ (2 ^ j) =
        (Z * ((‖weylSum k P α‖ ^ (2 ^ j) : ℝ) : ℂ)).re := by
      rw [mul_comm, ← Complex.re_ofReal_mul, mul_comm]
    rw [hre_mul, hpow2]
    congr 1
    dsimp [Z, AllIdx]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_product, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun xy _ ↦ ?_
    have hcast : (fun n : ℤ ↦ α * (n : ℝ) ^ k) = fun n : ℤ ↦ α * (((n ^ k : ℤ) : ℝ)) := by
      ext n; push_cast; rfl
    rw [hcast, iterFwdDiff_intCast, ← stdExp_add]
    congr 1; dsimp [Δ]; push_cast; ring
  have hint_c : ∫ α in (0 : ℝ)..1,
      (∑ p ∈ AllIdx,
        stdExp (((Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
          ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) : ℤ) : ℝ) * α)) =
      ((AllIdx.filter (fun p ↦ Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
        ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) = 0)).card : ℂ) := by
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    simp_rw [integral_zero_one_stdExp_int_hua, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
  have hint_re : ∫ α in (0 : ℝ)..1,
      (∑ p ∈ AllIdx,
        stdExp (((Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
          ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) : ℤ) : ℝ) * α)).re =
      ((AllIdx.filter (fun p ↦ Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
        ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) = 0)).card : ℝ) := by
    have hcont : IntervalIntegrable (fun α : ℝ ↦ ∑ p ∈ AllIdx,
        stdExp (((Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
          ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) : ℤ) : ℝ) * α)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hcont
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, hint_c]
    simp
  have hc1 : IntervalIntegrable (fun α : ℝ ↦ ‖weylSum k P α‖ ^ (2 ^ (j + 1)))
      MeasureTheory.volume 0 1 :=
    (((continuous_weylSum k P).norm.pow _)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun α : ℝ ↦ (2 * (P : ℝ)) ^ (2 ^ j - j - 1) *
      (∑ p ∈ AllIdx,
        stdExp (((Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
          ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) : ℤ) : ℝ) * α)).re)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp
      (by fun_prop : Continuous _))).intervalIntegrable 0 1
  calc ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ (j + 1))
      ≤ ∫ α in (0 : ℝ)..1, (2 * (P : ℝ)) ^ (2 ^ j - j - 1) *
          (∑ p ∈ AllIdx,
            stdExp (((Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
              ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) : ℤ) : ℝ) * α)).re :=
        intervalIntegral.integral_mono_on zero_le_one hc1 hc2 (fun α _ ↦ hpt α)
    _ = (2 * (P : ℝ)) ^ (2 ^ j - j - 1) * _ := intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [hint_re]

private lemma hua_sol_zero_card_le {k j P : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hP : 1 ≤ P)
    {C_ih ε : ℝ} (_hC_ih : 0 < C_ih)
    (hIH_bound : ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ j) ≤
      C_ih * (P : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε / 2)) :
    ((((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).sigma
          fun h ↦ shiftedInter (Finset.Icc 1 (P : ℤ)) h) ×ˢ
        ((Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P) ×ˢ
          (Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P))).filter
        (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 +
          (∑ i : Fin (2 ^ (j - 1)), (p.2.1 i : ℤ) ^ k -
            ∑ i : Fin (2 ^ (j - 1)), (p.2.2 i : ℤ) ^ k) = 0)).filter
        (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 = 0)).card : ℝ) ≤
      ((k : ℝ) * (2 : ℝ) ^ j * C_ih) * (P : ℝ) ^ (((2 ^ j : ℕ) : ℝ) + ε / 2) := by
  classical
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  set r : ℕ := 2 ^ (j - 1)
  have h2r : 2 * r = 2 ^ j := by dsimp [r]; rw [← pow_succ', show j - 1 + 1 = j by omega]
  have h2j_ge : j + 1 ≤ 2 ^ j := two_pow_ge_succ_hua j
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  set J : Finset ℤ := Finset.Icc 1 (P : ℤ)
  set Pi_r : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 P
  let Δ : (Fin j → ℤ) → ℤ → ℤ := fun h m ↦ iterFwdDiffInt h (fun n : ℤ ↦ n ^ k) m
  set HM0 := (Box ×ˢ J).filter (fun q ↦ Δ q.1 q.2 = 0)
  set XY0 := (Pi_r ×ˢ Pi_r).filter
    (fun xy ↦ ∑ i : Fin r, xy.1 i ^ k = ∑ i : Fin r, xy.2 i ^ k)
  have hinj : (((((Box.sigma fun h ↦ shiftedInter J h) ×ˢ (Pi_r ×ˢ Pi_r)).filter
      (fun p ↦ Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
        ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) = 0)).filter
      (fun p ↦ Δ p.1.1 p.1.2 = 0))).card ≤ (HM0 ×ˢ XY0).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.1, p.1.2), p.2)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hp_mem := Finset.mem_filter.mp hp.1
      have hp_prod := Finset.mem_product.mp hp_mem.1
      have hp_sig := Finset.mem_sigma.mp hp_prod.1
      have hm_J : p.1.2 ∈ J :=
        (Finset.mem_filter.mp (by rw [shiftedInter_def] at hp_sig; exact hp_sig.2)).1
      have hxy_eq : ∑ i : Fin r, p.2.1 i ^ k = ∑ i : Fin r, p.2.2 i ^ k := by
        have hz := hp_mem.2
        rw [hp.2, zero_add, sub_eq_zero] at hz
        exact_mod_cast hz
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_sig.1, hm_J⟩, hp.2⟩,
         Finset.mem_filter.mpr ⟨hp_prod.2, hxy_eq⟩⟩)
    · intro a _ b _ h
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Sigma.ext h.1.1 (heq_of_eq h.1.2)) h.2
  have hcard0 : _ ≤ HM0.card * XY0.card := hinj.trans_eq (Finset.card_product HM0 XY0)
  have hHM0 : (HM0.card : ℝ) ≤ (k : ℝ) * (2 * (P : ℝ)) ^ j :=
    card_zero_diff_pairs_le hjk hP
  have hXY0 : (XY0.card : ℝ) = ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ j) := by
    have h := integral_weylSum_two_pow_eq_card k P r
    rw [h2r] at h
    exact h.symm
  have hXY0_bd : (XY0.card : ℝ) ≤ C_ih * (P : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε / 2) :=
    hXY0.symm ▸ hIH_bound
  calc _ ≤ (HM0.card : ℝ) * (XY0.card : ℝ) := by exact_mod_cast hcard0
    _ ≤ ((k : ℝ) * (2 * (P : ℝ)) ^ j) *
          (C_ih * (P : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε / 2)) :=
        mul_le_mul hHM0 hXY0_bd (Nat.cast_nonneg _) (by positivity)
    _ = ((k : ℝ) * (2 : ℝ) ^ j * C_ih) *
          ((P : ℝ) ^ (j : ℝ) * (P : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε / 2)) := by
        rw [mul_pow, ← Real.rpow_natCast (P : ℝ) j]; ring
    _ = ((k : ℝ) * (2 : ℝ) ^ j * C_ih) * (P : ℝ) ^ (((2 ^ j : ℕ) : ℝ) + ε / 2) := by
        rw [← Real.rpow_add hP_pos]
        congr 2
        rw [Nat.cast_sub (by omega : j ≤ 2 ^ j)]
        ring

private lemma hua_sol_nz_card_le {k j P : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hP : 1 ≤ P)
    {ε C_div : ℝ} (hε : 0 < ε) (hC_div_pos : 0 < C_div)
    (hdiv_bound : ∀ n : ℕ, (n.divisors.card : ℝ) ≤
      C_div * (n : ℝ) ^ (ε / (2 * (j : ℝ) * (k : ℝ)))) :
    ((((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).sigma
          fun h ↦ shiftedInter (Finset.Icc 1 (P : ℤ)) h) ×ˢ
        ((Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P) ×ˢ
          (Fintype.piFinset fun _ : Fin (2 ^ (j - 1)) ↦ Finset.Icc 1 P))).filter
        (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 +
          (∑ i : Fin (2 ^ (j - 1)), (p.2.1 i : ℤ) ^ k -
            ∑ i : Fin (2 ^ (j - 1)), (p.2.2 i : ℤ) ^ k) = 0)).filter
        (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 ≠ 0)).card : ℝ) ≤
      ((k - j : ℝ) * (2 * C_div) ^ j * ((2 ^ (j -
        1) : ℕ) : ℝ) ^ ((j : ℝ) * (ε / (2 * (j : ℝ) * (k : ℝ))))) *
        (P : ℝ) ^ (((2 ^ j : ℕ) : ℝ) + ε / 2) := by
  classical
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  set δ₁ : ℝ := ε / (2 * (j : ℝ) * (k : ℝ))
  have hδ₁_pos : 0 < δ₁ := div_pos hε (mul_pos (mul_pos two_pos hj_pos) hk_pos)
  set r : ℕ := 2 ^ (j - 1)
  have h2r : r + r = 2 ^ j := by
    have : 2 * r = 2 ^ j := by dsimp [r]; rw [← pow_succ', show j - 1 + 1 = j by omega]
    omega
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  set J : Finset ℤ := Finset.Icc 1 (P : ℤ)
  set Pi_r : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 P
  let Δ : (Fin j → ℤ) → ℤ → ℤ := fun h m ↦ iterFwdDiffInt h (fun n : ℤ ↦ n ^ k) m
  let nOf : (Fin r → ℕ) × (Fin r → ℕ) → ℤ := fun xy ↦
    ∑ i : Fin r, (xy.2 i : ℤ) ^ k - ∑ i : Fin r, (xy.1 i : ℤ) ^ k
  set C_nz : ℝ := (k - j : ℝ) * (2 * C_div) ^ j * (r : ℝ) ^ ((j : ℝ) * δ₁)
  set Fib : ((Fin r → ℕ) × (Fin r → ℕ)) → Finset ((Fin j → ℤ) × ℤ) := fun xy ↦
    (Box ×ˢ J).filter (fun q ↦ Δ q.1 q.2 = nOf xy)
  have hinj : (((((Box.sigma fun h ↦ shiftedInter J h) ×ˢ (Pi_r ×ˢ Pi_r)).filter
      (fun p ↦ Δ p.1.1 p.1.2 + (∑ i : Fin r, (p.2.1 i : ℤ) ^ k -
        ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) = 0)).filter
      (fun p ↦ Δ p.1.1 p.1.2 ≠ 0))).card ≤
      (((Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0)).sigma Fib).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.2, (p.1.1, p.1.2)⟩) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hp_mem := Finset.mem_filter.mp hp.1
      have hp_prod := Finset.mem_product.mp hp_mem.1
      have hp_sig := Finset.mem_sigma.mp hp_prod.1
      have hm_J : p.1.2 ∈ J :=
        (Finset.mem_filter.mp (by rw [shiftedInter_def] at hp_sig; exact hp_sig.2)).1
      have hΔ_eq : Δ p.1.1 p.1.2 = nOf p.2 := by
        dsimp [nOf]
        have hz := hp_mem.2
        omega
      have hn_ne : nOf p.2 ≠ 0 := hΔ_eq ▸ hp.2
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
      exact ⟨⟨hp_prod.2, hn_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_sig.1, hm_J⟩,
        hΔ_eq⟩⟩
    · intro a _ b _ h
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Sigma.mk.injEq] at h
      have h2 := eq_of_heq h.2
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext (Sigma.ext h2.1 (heq_of_eq h2.2)) h.1
  have hfib_nz : ∀ xy ∈ (Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0),
      ((Fib xy).card : ℝ) ≤ C_nz * (P : ℝ) ^ (ε / 2) := fun xy hxy ↦ by
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    have hn_ne : nOf xy ≠ 0 := hxy.2
    have hxy1 := hxy.1.1; have hxy2 := hxy.1.2
    rw [Fintype.mem_piFinset] at hxy1 hxy2
    have hsum_le1 : ∑ i : Fin r, (xy.1 i : ℤ) ^ k ≤ (r : ℤ) * (P : ℤ) ^ k := by
      calc ∑ i : Fin r, (xy.1 i : ℤ) ^ k
          ≤ ∑ _i : Fin r, (P : ℤ) ^ k := Finset.sum_le_sum fun i _ ↦ by
            have hi := Finset.mem_Icc.mp (hxy1 i)
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi.2) k
        _ = (r : ℤ) * (P : ℤ) ^ k := by simp
    have hsum_le2 : ∑ i : Fin r, (xy.2 i : ℤ) ^ k ≤ (r : ℤ) * (P : ℤ) ^ k := by
      calc ∑ i : Fin r, (xy.2 i : ℤ) ^ k
          ≤ ∑ _i : Fin r, (P : ℤ) ^ k := Finset.sum_le_sum fun i _ ↦ by
            have hi := Finset.mem_Icc.mp (hxy2 i)
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi.2) k
        _ = (r : ℤ) * (P : ℤ) ^ k := by simp
    have hsum_nn1 : 0 ≤ ∑ i : Fin r, (xy.1 i : ℤ) ^ k :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg (Int.natCast_nonneg _) k
    have hsum_nn2 : 0 ≤ ∑ i : Fin r, (xy.2 i : ℤ) ^ k :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg (Int.natCast_nonneg _) k
    have hn_abs : ((nOf xy).natAbs : ℝ) ≤ (r : ℝ) * (P : ℝ) ^ k := by
      have h1 : (nOf xy).natAbs ≤ r * P ^ k := by
        dsimp [nOf] at *; zify; rw [abs_le]; constructor <;> linarith
      exact_mod_cast h1
    have hdiv_rpow : ((nOf xy).natAbs.divisors.card : ℝ) ≤
        C_div * (r : ℝ) ^ δ₁ * (P : ℝ) ^ ((k : ℝ) * δ₁) := by
      calc ((nOf xy).natAbs.divisors.card : ℝ)
          ≤ C_div * ((nOf xy).natAbs : ℝ) ^ δ₁ := hdiv_bound (nOf xy).natAbs
        _ ≤ C_div * ((r : ℝ) * (P : ℝ) ^ k) ^ δ₁ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_abs hδ₁_pos.le) hC_div_pos.le
        _ = C_div * ((r : ℝ) ^ δ₁ * ((P : ℝ) ^ k) ^ δ₁) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
        _ = C_div * (r : ℝ) ^ δ₁ * (P : ℝ) ^ ((k : ℝ) * δ₁) := by
            rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_mul hP_pos.le, mul_assoc]
    have hkj_nn : (0 : ℝ) ≤ (k - j : ℝ) := by
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
      linarith
    calc ((Fib xy).card : ℝ)
        ≤ (k - j : ℝ) * (2 * ((nOf xy).natAbs.divisors.card : ℝ)) ^ j :=
          card_nz_diff_fiber_le hj hjk hn_ne
      _ ≤ (k - j : ℝ) * (2 * (C_div * (r : ℝ) ^ δ₁ * (P : ℝ) ^ ((k : ℝ) * δ₁))) ^ j := by
          gcongr
      _ = C_nz * ((P : ℝ) ^ ((k : ℝ) * δ₁)) ^ j := by
          dsimp [C_nz]; rw [show 2 * (C_div * (r : ℝ) ^ δ₁ * (P : ℝ) ^ ((k : ℝ) * δ₁)) =
            (2 * C_div) * (r : ℝ) ^ δ₁ * (P : ℝ) ^ ((k : ℝ) * δ₁) by ring,
            mul_pow, mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ δ₁) j,
            ← Real.rpow_mul (Nat.cast_nonneg r), mul_comm δ₁ (j : ℝ)]
          ring
      _ = C_nz * (P : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((P : ℝ) ^ ((k : ℝ) * δ₁)) j, ← Real.rpow_mul hP_pos.le,
            show (k : ℝ) * δ₁ * (j : ℝ) = ε / 2 by
              dsimp [δ₁]; field_simp [hj_pos.ne', hk_pos.ne']]
  have hcard_Pi : (Pi_r ×ˢ Pi_r).card = P ^ (2 ^ j) := by
    dsimp [Pi_r]
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.card_Icc, show P + 1 - 1 = P by omega, ← pow_add, h2r]
  have hfilt_card : (((Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0)).card : ℝ) ≤
    (P : ℝ) ^ (2 ^ j) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq hcard_Pi
  have hC_nz_nn : 0 ≤ C_nz * (P : ℝ) ^ (ε / 2) := by
    have hkj : (0 : ℝ) ≤ (k - j : ℝ) := by
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
      linarith
    positivity
  calc _ ≤ ((((Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0)).sigma Fib).card : ℝ) :=
        Nat.cast_le.mpr hinj
    _ = ∑ xy ∈ (Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0), ((Fib xy).card : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _xy ∈ (Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0), C_nz * (P : ℝ) ^ (ε / 2) :=
        Finset.sum_le_sum hfib_nz
    _ = (((Pi_r ×ˢ Pi_r).filter (fun xy ↦ nOf xy ≠ 0)).card : ℝ) * (C_nz * (P : ℝ) ^ (ε / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P : ℝ) ^ (2 ^ j) * (C_nz * (P : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_right hfilt_card hC_nz_nn
    _ = C_nz * (P : ℝ) ^ (((2 ^ j : ℕ) : ℝ) + ε / 2) := by
        rw [← Real.rpow_natCast (P : ℝ) (2 ^ j), Real.rpow_add hP_pos]; ring

private lemma hua_inductive_step {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j < k)
    (hIH : ∀ ε > 0, ∃ C > 0, ∀ P : ℕ, 1 ≤ P →
      ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ j) ≤
        C * (P : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P : ℕ, 1 ≤ P →
      ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ (j + 1)) ≤
        C * (P : ℝ) ^ (((2 ^ (j + 1) - (j + 1) : ℕ) : ℝ) + ε) := by
  classical
  obtain ⟨C_ih, hC_ih_pos, hIH_bound⟩ := hIH (ε / 2) (by positivity)
  set δ₁ : ℝ := ε / (2 * (j : ℝ) * (k : ℝ))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hδ₁_pos : 0 < δ₁ := div_pos hε (mul_pos (mul_pos two_pos hj_pos) hk_pos)
  obtain ⟨C_div, hC_div_pos, hdiv_bound⟩ := TauCeti.exists_pos_card_divisors_le_rpow hδ₁_pos
  set r : ℕ := 2 ^ (j - 1)
  set C_nz : ℝ := (k - j : ℝ) * (2 * C_div) ^ j * (r : ℝ) ^ ((j : ℝ) * δ₁)
  set C_tot : ℝ := (2 : ℝ) ^ (2 ^ j - j - 1) * ((k : ℝ) * (2 : ℝ) ^ j * C_ih + C_nz)
  have hC_tot_pos : 0 < C_tot := by
    have hkj : (0 : ℝ) < (k - j : ℝ) := by
      have : (j : ℝ) < k := by exact_mod_cast hjk
      linarith
    positivity
  have h2j_ge : j + 1 ≤ 2 ^ j := two_pow_ge_succ_hua j
  have hexp_comb : (2 ^ j - j - 1) + 2 ^ j = 2 ^ (j + 1) - (j + 1) := by
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    omega
  refine ⟨C_tot, hC_tot_pos, fun P hP ↦ ?_⟩
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  set Sol := ((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).sigma
      fun h ↦ shiftedInter (Finset.Icc 1 (P : ℤ)) h) ×ˢ
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 P) ×ˢ
      (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 P))).filter
    (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 +
      (∑ i : Fin r, (p.2.1 i : ℤ) ^ k - ∑ i : Fin r, (p.2.2 i : ℤ) ^ k) = 0))
  have hsplit : (Sol.card : ℝ) ≤
      ((Sol.filter (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 = 0)).card : ℝ) +
      ((Sol.filter (fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 ≠ 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Sol)
      (p := fun p ↦ iterFwdDiffInt p.1.1 (fun n : ℤ ↦ n ^ k) p.1.2 = 0)).symm.le
  have h0 := hua_sol_zero_card_le hj hjk hP hC_ih_pos (hIH_bound P hP)
  have hnz := hua_sol_nz_card_le hj hjk hP hε hC_div_pos hdiv_bound
  have hint := hua_integral_step_le_card (k := k) (P := P) hj
  calc ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ (j + 1))
      ≤ (2 * (P : ℝ)) ^ (2 ^ j - j - 1) * (Sol.card : ℝ) := hint
    _ ≤ (2 * (P : ℝ)) ^ (2 ^ j - j - 1) *
          (((k : ℝ) * (2 : ℝ) ^ j * C_ih + C_nz) * (P : ℝ) ^ (((2 ^ j : ℕ) : ℝ) + ε / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hsplit, h0, hnz]
    _ = C_tot * ((P : ℝ) ^ ((2 ^ j - j - 1 : ℕ) : ℝ) *
          (P : ℝ) ^ (((2 ^ j : ℕ) : ℝ) + ε / 2)) := by
        dsimp [C_tot]; rw [mul_pow, ← Real.rpow_natCast (P : ℝ) (2 ^ j - j - 1)]; ring
    _ = C_tot * (P : ℝ) ^ (((2 ^ (j + 1) - (j + 1) : ℕ) : ℝ) + ε / 2) := by
        rw [← Real.rpow_add hP_pos]
        congr 2
        have hcast : ((2 ^ (j + 1) - (j + 1) : ℕ) : ℝ) =
            ((2 ^ j - j - 1 : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast hexp_comb.symm
        rw [hcast]; ring
    _ ≤ C_tot * (P : ℝ) ^ (((2 ^ (j + 1) - (j + 1) : ℕ) : ℝ) + ε) := by
        gcongr; linarith

/-! ### Classical Hua's inequality -/

/-- **Classical Hua's Lemma**: for every integer $k \ge 2$ and every $\varepsilon > 0$, there exists
$C > 0$ such that for all integers $P \ge 1$,
$\int_0^1 |f_k(\alpha; P)|^{2^k}\,d\alpha \le C P^{2^k - k + \varepsilon}$. -/
theorem exists_hua_inequality {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P : ℕ, 1 ≤ P →
      ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ k) ≤
        C * (P : ℝ) ^ (((2 ^ k - k : ℕ) : ℝ) + ε) := by
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∀ ε' > 0, ∃ C > 0, ∀ P : ℕ, 1 ≤ P →
        ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ j) ≤
          C * (P : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε') := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    induction d with
    | zero =>
      intro _ ε' hε'
      refine ⟨1, one_pos, fun P hP ↦ ?_⟩
      have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
      have hcard_eq :
          (((Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc 1 P) ×ˢ
            (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc 1 P)).filter
            (fun xy ↦ ∑ i : Fin 1, xy.1 i ^ k = ∑ i : Fin 1, xy.2 i ^ k)).card = P := by
        set S := (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc 1 P) ×ˢ
          (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc 1 P)
        have heq_diag : S.filter (fun xy ↦ ∑ i : Fin 1, xy.1 i ^ k = ∑ i : Fin 1, xy.2 i ^ k) =
            (Finset.Icc 1 P).map ⟨fun m ↦ (fun _ ↦ m, fun _ ↦ m),
              fun a b h ↦ by simpa using congrFun (Prod.mk.inj h).1 0⟩ := by
          ext xy
          simp only [S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.mem_map]
          constructor
          · rintro ⟨⟨hx, hy⟩, heq⟩
            have hxy0 : xy.1 0 = xy.2 0 :=
              Nat.pow_left_injective (by omega : k ≠ 0) heq
            refine ⟨xy.1 0, hx 0, ?_⟩
            exact Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
              (funext fun i ↦ by rw [Fin.eq_zero i, hxy0]; rfl)
          · rintro ⟨m, hm, rfl⟩
            exact ⟨⟨fun _ ↦ hm, fun _ ↦ hm⟩, rfl⟩
        rw [heq_diag, Finset.card_map, Nat.card_Icc]; omega
      have hint2 : ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ (1 + 0)) = (P : ℝ) := by
        have h := integral_weylSum_two_pow_eq_card k P 1
        rw [hcard_eq] at h
        simpa using h
      rw [hint2, one_mul]
      conv_lhs => rw [← Real.rpow_one (P : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
      norm_num; linarith
    | succ d ih =>
      intro hle ε' hε'
      exact hua_inductive_step hk (by omega) (by omega)
        (fun ε'' hε'' ↦ ih (by omega) ε'' hε'') hε'
  exact hind k (by omega) le_rfl ε hε

end PaperLib.CircleMethod
