module

public import PaperLib.Analysis.OrthogonalPolynomials.FavardZeros
public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekZeros
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.IntervalInterlacing

import Mathlib.Topology.Order.IntermediateValue

/-!
# Interlacing of Zeros for Favard and Meixner--Pollaczek Orthogonal Polynomials

This module establishes the classical strict interlacing theorem for zeros of consecutive monic
real three-term orthogonal polynomials `PaperLib.Polynomial.monicThreeTerm α β n`, together with its
finite-prefix truncation and its specialization to Meixner--Pollaczek polynomials:

1. **Zero interlacing for Favard polynomials**: for `β (k + 1) > 0` (`∀ k`) and `1 ≤ n`, the
   ordered real zeros `Polynomial.favardZero α β (n + 1)` and `Polynomial.favardZero α β n`
   strictly interlace, yielding
   `PaperLib.Polynomial.StrictInterlaces (monicThreeTerm α β (n + 1)) (monicThreeTerm α β n)`.
2. **Finite-prefix stabilization**: assuming `0 < β (k + 1)` only for `k < N`, the truncation
   `β' k := if k ≤ N then β k else 1` agrees with `monicThreeTerm α β m` for `m ≤ N + 1`, giving
   splitting, separability, root cardinality, and strict interlacing up to degree `N + 1`.
3. **Meixner--Pollaczek interlacing**: for `0 < lam` and `Real.sin phi ≠ 0`, consecutive
   Meixner--Pollaczek polynomials strictly interlace both in monic normalization and in the real
   standardized form `Polynomial.meixnerPollaczekReal`.
4. **Sharpness**: a counterexample at `β ≡ -1 < 0` shows that positivity of the recurrence
   coefficients cannot be dropped.

## Main results

* `PaperLib.Polynomial.favardZero_interlace`,
  `PaperLib.Polynomial.strictInterlaces_monicThreeTerm_succ`: strict zero interlacing for
  consecutive Favard orthogonal polynomials.
* `PaperLib.Polynomial.splits_monicThreeTerm_of_lt`,
  `PaperLib.Polynomial.separable_monicThreeTerm_of_lt`,
  `PaperLib.Polynomial.card_roots_monicThreeTerm_of_lt`,
  `PaperLib.Polynomial.favardZero_interlace_of_lt`,
  `PaperLib.Polynomial.strictInterlaces_monicThreeTerm_succ_of_lt`: finite-prefix root and
  interlacing theorems under `∀ k < N, 0 < β (k + 1)`.
* `PaperLib.Polynomial.meixnerPollaczekZero_interlace`,
  `PaperLib.Polynomial.strictInterlaces_meixnerPollaczekMonic_succ`,
  `PaperLib.Polynomial.strictInterlaces_meixnerPollaczekReal_succ`: zero interlacing for
  Meixner--Pollaczek polynomials.
* `PaperLib.Polynomial.not_strictInterlaces_monicThreeTerm_neg_beta`: sharpness counterexample
  showing failure of strict interlacing when `β ≡ -1 < 0`.

## References

* Herbert Stahl and Vilmos Totik, *General Orthogonal Polynomials*, Cambridge University Press,
  1992, DOI: 10.1017/cbo9780511759420.
* Walter Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University
  Press, 2004, DOI: 10.1093/oso/9780198506720.001.0001.
* Francisco Marcellán and R. Álvarez-Nodarse, *On the 'Favard theorem' and its extensions*,
  Journal of Computational and Applied Mathematics 127 (2001), 231--254,
  DOI: 10.1016/s0377-0427(00)00497-0.

## Tags

orthogonal polynomials, Favard theorem, zero interlacing, Meixner--Pollaczek polynomials
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Polynomial

namespace PaperLib.Polynomial

/-! ### Helper lemmas for root factorization, sign alternation, and IVT -/

private lemma favardZero_eq_orderedRoot (α β : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    favardZero α β n k = orderedRoot (monicThreeTerm α β n) n k := by
  rw [favardZero_apply, orderedRoot_def]

private lemma monicThreeTerm_eq_prod_X_sub_favardZero {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1))
    (n : ℕ) :
    monicThreeTerm α β n = ∏ j : Fin n, (X - C (favardZero α β n j)) := by
  have h := eq_leadingCoeff_mul_prod_orderedRoot (natDegree_monicThreeTerm α β n)
    (splits_monicThreeTerm hβ n) (nodup_roots_monicThreeTerm hβ n)
  rw [(monic_monicThreeTerm α β n).leadingCoeff, C_1, one_mul] at h
  simpa only [favardZero_eq_orderedRoot] using h

private lemma eval_monicThreeTerm_eq_prod {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ)
    (x : ℝ) :
    (monicThreeTerm α β n).eval x = ∏ j : Fin n, (x - favardZero α β n j) := by
  conv_lhs => rw [monicThreeTerm_eq_prod_X_sub_favardZero hβ n]
  simp [eval_prod]

private lemma card_fin_filter_ge (n k : ℕ) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card = n - k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).image Fin.val = Finset.Ico k n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨j, hkj, hj⟩ ↦ ⟨hj ▸ hkj, hj ▸ j.isLt⟩,
      fun ⟨hkm, hmn⟩ ↦ ⟨⟨m, hmn⟩, hkm, rfl⟩⟩
  rw [himg, Nat.card_Ico]

private lemma sign_prod_sub_pos {n : ℕ} (r : Fin n → ℝ) (k : ℕ) {x : ℝ}
    (hgt : ∀ j : Fin n, j.val < k → r j < x)
    (hlt : ∀ j : Fin n, k ≤ j.val → x < r j) :
    0 < (-1 : ℝ) ^ (n - k) * ∏ j : Fin n, (x - r j) := by
  rw [show (-1 : ℝ) ^ (n - k) = ∏ j : Fin n, if k ≤ j.val then (-1 : ℝ) else 1 by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        card_fin_filter_ge n k],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs with hj
  · linarith [hlt j hj]
  · linarith [hgt j (Nat.lt_of_not_ge hj)]

private lemma mul_neg_of_alt_sign_pos {m : ℕ} {u v : ℝ}
    (hu : 0 < (-1 : ℝ) ^ (m + 1) * u) (hv : 0 < (-1 : ℝ) ^ m * v) : u * v < 0 := by
  have hmul : 0 < ((-1 : ℝ) ^ (m + 1) * u) * ((-1 : ℝ) ^ m * v) := mul_pos hu hv
  have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]
    norm_num
  have heq : ((-1 : ℝ) ^ (m + 1) * u) * ((-1 : ℝ) ^ m * v) = -(u * v) := by
    calc ((-1 : ℝ) ^ (m + 1) * u) * ((-1 : ℝ) ^ m * v)
        = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) * (u * v) := by ring
      _ = -(u * v) := by rw [hpow]; ring
  linarith

private lemma exists_root_Ioo_of_mul_neg (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hneg : p.eval a * p.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  rcases mul_neg_iff.mp hneg with ⟨hapos, hbneg⟩ | ⟨haneg, hbpos⟩
  · obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo' hab.le p.continuous.continuousOn
      ⟨hbneg, hapos⟩
    exact ⟨r, hr, hre⟩
  · obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo hab.le p.continuous.continuousOn
      ⟨haneg, hbpos⟩
    exact ⟨r, hr, hre⟩

private lemma strictMono_fin_succ {n : ℕ} {r : Fin n → ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n), r ⟨i, Nat.lt_of_succ_lt hi⟩ < r ⟨i + 1, hi⟩) :
    StrictMono r := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have hchain : ∀ m (hm : a.val + m + 1 < n), r a < r ⟨a.val + m + 1, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      simpa using hstep a.val hm
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hstep (a.val + m + 1) hm)
  have hfin : (⟨a.val + d + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
  rw [← hfin]
  exact hchain d (by omega)

private lemma favardZero_interlace_of_sign {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ}
    (hn : 1 ≤ n)
    (hsign : ∀ k : Fin n,
      0 < (-1 : ℝ) ^ (n - k.val) * (monicThreeTerm α β (n + 1)).eval (favardZero α β n k)) :
    ∀ (k : ℕ) (hk : k < n),
      favardZero α β (n + 1) ⟨k, by omega⟩ < favardZero α β n ⟨k, hk⟩ ∧
        favardZero α β n ⟨k, hk⟩ < favardZero α β (n + 1) ⟨k + 1, by omega⟩ := by
  classical
  set p := monicThreeTerm α β (n + 1)
  set x := favardZero α β n
  set y := favardZero α β (n + 1)
  have hx_mono : StrictMono x := strictMono_favardZero hβ n
  have hy_mono : StrictMono y := strictMono_favardZero hβ (n + 1)
  set M_lo : ℝ := min (y 0) (x ⟨0, hn⟩) - 1
  set M_hi : ℝ := max (y ⟨n, by omega⟩) (x ⟨n - 1, by omega⟩) + 1
  have hM_lo_x : M_lo < x ⟨0, hn⟩ := by
    dsimp [M_lo]
    linarith [min_le_right (y 0) (x ⟨0, hn⟩)]
  have hM_lo_y : ∀ j : Fin (n + 1), M_lo < y j := by
    intro j
    have hy0 : y 0 ≤ y j := hy_mono.monotone (Fin.zero_le j)
    have hmlo : M_lo < y 0 := by
      dsimp [M_lo]
      linarith [min_le_left (y 0) (x ⟨0, hn⟩)]
    exact lt_of_lt_of_le hmlo hy0
  have hM_hi_x : x ⟨n - 1, by omega⟩ < M_hi := by
    dsimp [M_hi]
    linarith [le_max_right (y ⟨n, by omega⟩) (x ⟨n - 1, by omega⟩)]
  have hM_hi_y : ∀ j : Fin (n + 1), y j < M_hi := by
    intro j
    have hyn : y j ≤ y ⟨n, by omega⟩ :=
      hy_mono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt))
    have hmhi : y ⟨n, by omega⟩ < M_hi := by
      dsimp [M_hi]
      linarith [le_max_left (y ⟨n, by omega⟩) (x ⟨n - 1, by omega⟩)]
    exact lt_of_le_of_lt hyn hmhi
  have hp_lo : 0 < (-1 : ℝ) ^ (n + 1) * p.eval M_lo := by
    rw [eval_monicThreeTerm_eq_prod hβ (n + 1) M_lo]
    simpa using sign_prod_sub_pos y 0 (fun j hj ↦ by omega) (fun j _ ↦ hM_lo_y j)
  have hp_hi : 0 < p.eval M_hi := by
    rw [eval_monicThreeTerm_eq_prod hβ (n + 1) M_hi]
    have h := sign_prod_sub_pos y (n + 1) (fun j _ ↦ hM_hi_y j) (fun j hj ↦ by omega)
    simpa using h
  have hex : ∀ j : Fin (n + 1), ∃ r : ℝ,
      p.eval r = 0 ∧
      (j.val = 0 → r < x ⟨0, hn⟩) ∧
      (∀ (hjpos : 0 < j.val) (hjn : j.val < n),
        x ⟨j.val - 1, by omega⟩ < r ∧ r < x ⟨j.val, hjn⟩) ∧
      (j.val = n → x ⟨n - 1, by omega⟩ < r) := by
    intro j
    by_cases hj0 : j.val = 0
    · have hneg : p.eval M_lo * p.eval (x ⟨0, hn⟩) < 0 :=
        mul_neg_of_alt_sign_pos hp_lo (by simpa using hsign ⟨0, hn⟩)
      obtain ⟨r, hr, hre⟩ := exists_root_Ioo_of_mul_neg p hM_lo_x hneg
      refine ⟨r, hre, fun _ ↦ hr.2, fun hjpos _ ↦ by omega, fun hjn ↦ by omega⟩
    · by_cases hjn : j.val < n
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hxlt : x ⟨j.val - 1, by omega⟩ < x ⟨j.val, hjn⟩ :=
          hx_mono (Fin.lt_def.mpr (by dsimp; omega))
        have hs1 : 0 < (-1 : ℝ) ^ ((n - j.val) + 1) * p.eval (x ⟨j.val - 1, by omega⟩) := by
          have hsub : n - (j.val - 1) = (n - j.val) + 1 := by omega
          simpa [hsub] using hsign ⟨j.val - 1, by omega⟩
        have hs2 : 0 < (-1 : ℝ) ^ (n - j.val) * p.eval (x ⟨j.val, hjn⟩) :=
          hsign ⟨j.val, hjn⟩
        obtain ⟨r, hr, hre⟩ := exists_root_Ioo_of_mul_neg p hxlt (mul_neg_of_alt_sign_pos hs1 hs2)
        refine ⟨r, hre, fun h0 ↦ by omega, fun _ _ ↦ hr, fun heq ↦ by omega⟩
      · have hxs : p.eval (x ⟨n - 1, by omega⟩) < 0 := by
          have hs := hsign ⟨n - 1, by omega⟩
          have hsub : n - (n - 1) = 1 := by omega
          rw [hsub, pow_one] at hs
          linarith
        have hneg : p.eval (x ⟨n - 1, by omega⟩) * p.eval M_hi < 0 :=
          mul_neg_of_neg_of_pos hxs hp_hi
        obtain ⟨r, hr, hre⟩ := exists_root_Ioo_of_mul_neg p hM_hi_x hneg
        refine ⟨r, hre, fun h0 ↦ by omega, fun _ hlt ↦ by omega, fun _ ↦ hr.1⟩
  choose r hr_eval hr_lo hr_mid hr_hi using hex
  have hinter_r : ∀ (k : ℕ) (hk : k < n),
      r ⟨k, by omega⟩ < x ⟨k, hk⟩ ∧ x ⟨k, hk⟩ < r ⟨k + 1, by omega⟩ := by
    intro k hk
    constructor
    · by_cases hk0 : k = 0
      · subst hk0
        exact hr_lo ⟨0, by omega⟩ rfl
      · exact (hr_mid ⟨k, by omega⟩ (Nat.pos_of_ne_zero hk0) hk).2
    · by_cases hkn : k + 1 < n
      · have h1 := (hr_mid ⟨k + 1, by omega⟩ (by dsimp; omega) hkn).1
        simpa [show k + 1 - 1 = k by omega] using h1
      · have hkeq : k = n - 1 := by omega
        have h1 := hr_hi ⟨k + 1, by omega⟩ (by dsimp; omega)
        simpa [hkeq] using h1
  have hr_mono : StrictMono r := by
    refine strictMono_fin_succ fun i hi ↦ ?_
    have hi' : i < n := by omega
    exact (hinter_r i hi').1.trans (hinter_r i hi').2
  have hr_mem : ∀ j : Fin (n + 1), r j ∈ p.roots.toFinset := by
    intro j
    rw [Multiset.mem_toFinset, mem_roots (monic_monicThreeTerm α β (n + 1)).ne_zero, IsRoot.def]
    exact hr_eval j
  have huniq := Finset.orderEmbOfFin_unique
    (card_roots_toFinset_monicThreeTerm (α := α) hβ (n + 1)) hr_mem hr_mono
  have hy_eq : ∀ j : Fin (n + 1), y j = r j := by
    intro j
    dsimp [y]
    rw [favardZero_apply]
    simp only [card_roots_toFinset_monicThreeTerm hβ (n + 1), ↓reduceDIte]
    exact (congrFun huniq j).symm
  intro k hk
  rw [hy_eq ⟨k, by omega⟩, hy_eq ⟨k + 1, by omega⟩]
  exact hinter_r k hk

/-! ### Main Favard interlacing theorems -/

/-- Strict interlacing of ordered real zeros for consecutive Favard orthogonal polynomials:
when `β (k + 1) > 0` for all `k` and `1 ≤ n`, the `k`-th root of `monicThreeTerm α β n` lies
strictly between the `k`-th and `(k + 1)`-st roots of `monicThreeTerm α β (n + 1)`. -/
theorem favardZero_interlace {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (hk : k < n) :
    favardZero α β (n + 1) ⟨k, by omega⟩ < favardZero α β n ⟨k, hk⟩ ∧
      favardZero α β n ⟨k, hk⟩ < favardZero α β (n + 1) ⟨k + 1, by omega⟩ := by
  have hrec : ∀ m : ℕ, 1 ≤ m →
      ∀ (k : ℕ) (hk : k < m),
        favardZero α β (m + 1) ⟨k, by omega⟩ < favardZero α β m ⟨k, hk⟩ ∧
          favardZero α β m ⟨k, hk⟩ < favardZero α β (m + 1) ⟨k + 1, by omega⟩ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine favardZero_interlace_of_sign hβ (n := 1) le_rfl fun j ↦ ?_
        have hj0 : j.val = 0 := by omega
        rw [hj0, Nat.sub_zero, pow_one, show (1 + 1 : ℕ) = 0 + 2 from rfl,
          monicThreeTerm_add_two]
        simp only [eval_sub, eval_mul, eval_C, monicThreeTerm_zero, mul_one]
        rw [show (0 + 1 : ℕ) = 1 from rfl, eval_favardZero hβ 1 j]
        simpa using hβ 0
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have ih' := ih hm1
        refine favardZero_interlace_of_sign hβ (n := m + 1) (by omega) fun j ↦ ?_
        rw [monicThreeTerm_add_two]
        simp only [eval_sub, eval_mul, eval_C]
        rw [eval_favardZero hβ (m + 1) j, mul_zero, zero_sub]
        have hsub : m + 1 - j.val = (m - j.val) + 1 := by omega
        have heq : (-1 : ℝ) ^ (m + 1 - j.val) *
            (-(β (m + 1) * (monicThreeTerm α β m).eval (favardZero α β (m + 1) j))) =
            β (m + 1) * ((-1 : ℝ) ^ (m - j.val) *
              (monicThreeTerm α β m).eval (favardZero α β (m + 1) j)) := by
          rw [hsub, pow_succ']
          ring
        rw [heq]
        refine mul_pos (hβ m) ?_
        rw [eval_monicThreeTerm_eq_prod hβ m]
        refine sign_prod_sub_pos (favardZero α β m) j.val ?_ ?_
        · intro i hi
          have h1 := (ih' i.val i.isLt).2
          have h2 : favardZero α β (m + 1) ⟨i.val + 1, by omega⟩ ≤ favardZero α β (m + 1) j :=
            (strictMono_favardZero hβ (m + 1)).monotone (Fin.le_def.mpr (by dsimp; omega))
          exact lt_of_lt_of_le h1 h2
        · intro i hi
          have h1 : favardZero α β (m + 1) j ≤ favardZero α β (m + 1) ⟨i.val, by omega⟩ :=
            (strictMono_favardZero hβ (m + 1)).monotone (Fin.le_def.mpr (by dsimp; exact hi))
          have h2 := (ih' i.val i.isLt).1
          exact lt_of_le_of_lt h1 h2
  exact hrec n hn k hk

/-- Consecutive monic three-term polynomials `monicThreeTerm α β (n + 1)` and
`monicThreeTerm α β n` strictly interlace on `ℝ` whenever `β (k + 1) > 0` for all `k` and
`1 ≤ n`. -/
theorem strictInterlaces_monicThreeTerm_succ {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ}
    (hn : 1 ≤ n) :
    StrictInterlaces (monicThreeTerm α β (n + 1)) (monicThreeTerm α β n) := by
  refine strictInterlaces_of_root_enum_pred (natDegree_monicThreeTerm α β (n + 1))
    (natDegree_monicThreeTerm α β n) (monic_monicThreeTerm α β n).ne_zero
    (fun i ↦ eval_favardZero hβ (n + 1) i) (fun i ↦ eval_favardZero hβ n i) fun i ↦ ?_
  have h := favardZero_interlace (α := α) hβ hn i.val i.isLt
  have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext rfl
  have h2 : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
  have h0 : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  rw [h1, h2, h0] at h
  exact h

/-! ### Finite-prefix truncation theorems -/

private def extendBeta (β : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if k ≤ N then β k else 1

private lemma extendBeta_pos {β : ℕ → ℝ} {N : ℕ} (hβ : ∀ k < N, 0 < β (k + 1)) (k : ℕ) :
    0 < extendBeta β N (k + 1) := by
  dsimp [extendBeta]
  split_ifs with hk
  · exact hβ k (by omega)
  · exact zero_lt_one

private lemma monicThreeTerm_extendBeta_eq (α β : ℕ → ℝ) {N m : ℕ} (hm : m ≤ N + 1) :
    monicThreeTerm α (extendBeta β N) m = monicThreeTerm α β m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [monicThreeTerm_add_two, monicThreeTerm_add_two, ih0 (by omega), ih1 (by omega)]
    have hk : extendBeta β N (k + 1) = β (k + 1) := by
      simp [extendBeta, show k + 1 ≤ N by omega]
    rw [hk]

private lemma favardZero_extendBeta_eq (α β : ℕ → ℝ) {N m : ℕ} (hm : m ≤ N + 1) (k : Fin m) :
    favardZero α (extendBeta β N) m k = favardZero α β m k := by
  simp only [favardZero_apply, monicThreeTerm_extendBeta_eq α β hm]

/-- Finite-prefix splitting: if `0 < β (k + 1)` for all `k < N` and `n ≤ N + 1`, then
`monicThreeTerm α β n` splits completely over `ℝ`. -/
theorem splits_monicThreeTerm_of_lt {α β : ℕ → ℝ} {N : ℕ} (hβ : ∀ k < N, 0 < β (k + 1))
    {n : ℕ} (hn : n ≤ N + 1) : (monicThreeTerm α β n).Splits := by
  rw [← monicThreeTerm_extendBeta_eq α β hn]
  exact splits_monicThreeTerm (extendBeta_pos hβ) n

/-- Finite-prefix separability: if `0 < β (k + 1)` for all `k < N` and `n ≤ N + 1`, then
`monicThreeTerm α β n` is separable over `ℝ`. -/
theorem separable_monicThreeTerm_of_lt {α β : ℕ → ℝ} {N : ℕ} (hβ : ∀ k < N, 0 < β (k + 1))
    {n : ℕ} (hn : n ≤ N + 1) : (monicThreeTerm α β n).Separable := by
  rw [← monicThreeTerm_extendBeta_eq α β hn]
  exact separable_monicThreeTerm (extendBeta_pos hβ) n

/-- Finite-prefix root count: if `0 < β (k + 1)` for all `k < N` and `n ≤ N + 1`, then
`monicThreeTerm α β n` has `n` real roots counted with multiplicity. -/
theorem card_roots_monicThreeTerm_of_lt {α β : ℕ → ℝ} {N : ℕ} (hβ : ∀ k < N, 0 < β (k + 1))
    {n : ℕ} (hn : n ≤ N + 1) : (monicThreeTerm α β n).roots.card = n := by
  rw [← monicThreeTerm_extendBeta_eq α β hn]
  exact card_roots_monicThreeTerm (extendBeta_pos hβ) n

/-- Finite-prefix zero interlacing: if `0 < β (k + 1)` for all `k < N`, `1 ≤ n`, and `n ≤ N`,
then the zeros `favardZero α β (n + 1)` and `favardZero α β n` strictly interlace. -/
theorem favardZero_interlace_of_lt {α β : ℕ → ℝ} {N : ℕ} (hβ : ∀ k < N, 0 < β (k + 1))
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N) (k : ℕ) (hk : k < n) :
    favardZero α β (n + 1) ⟨k, by omega⟩ < favardZero α β n ⟨k, hk⟩ ∧
      favardZero α β n ⟨k, hk⟩ < favardZero α β (n + 1) ⟨k + 1, by omega⟩ := by
  rw [← favardZero_extendBeta_eq α β (show n + 1 ≤ N + 1 by omega),
    ← favardZero_extendBeta_eq α β (show n ≤ N + 1 by omega),
    ← favardZero_extendBeta_eq α β (show n + 1 ≤ N + 1 by omega)]
  exact favardZero_interlace (extendBeta_pos hβ) hn1 k hk

/-- Finite-prefix polynomial interlacing: if `0 < β (k + 1)` for all `k < N`, `1 ≤ n`, and
`n ≤ N`, then `monicThreeTerm α β (n + 1)` strictly interlaces `monicThreeTerm α β n`. -/
theorem strictInterlaces_monicThreeTerm_succ_of_lt {α β : ℕ → ℝ} {N : ℕ}
    (hβ : ∀ k < N, 0 < β (k + 1)) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N) :
    StrictInterlaces (monicThreeTerm α β (n + 1)) (monicThreeTerm α β n) := by
  rw [← monicThreeTerm_extendBeta_eq α β (show n + 1 ≤ N + 1 by omega),
    ← monicThreeTerm_extendBeta_eq α β (show n ≤ N + 1 by omega)]
  exact strictInterlaces_monicThreeTerm_succ (extendBeta_pos hβ) hn1

/-! ### Meixner--Pollaczek zero interlacing -/

private lemma meixnerPollaczek_scale_ne_zero {phi : ℝ} (hphi : Real.sin phi ≠ 0) (n : ℕ) :
    (2 * Real.sin phi) ^ n / (Nat.factorial n : ℝ) ≠ 0 :=
  div_ne_zero (pow_ne_zero n (mul_ne_zero two_ne_zero hphi))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Strict interlacing of ordered real zeros for consecutive Meixner--Pollaczek polynomials
whenever `0 < lam`, `Real.sin phi ≠ 0`, and `1 ≤ n`. -/
theorem meixnerPollaczekZero_interlace {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k < n) :
    meixnerPollaczekZero lam phi (n + 1) ⟨k, by omega⟩ <
        meixnerPollaczekZero lam phi n ⟨k, hk⟩ ∧
      meixnerPollaczekZero lam phi n ⟨k, hk⟩ <
        meixnerPollaczekZero lam phi (n + 1) ⟨k + 1, by omega⟩ := by
  simp only [meixnerPollaczekZero_apply]
  exact favardZero_interlace (meixnerPollaczekBeta_pos hlam hphi) hn k hk

/-- Consecutive monic Meixner--Pollaczek polynomials `meixnerPollaczekMonic lam phi (n + 1)` and
`meixnerPollaczekMonic lam phi n` strictly interlace on `ℝ` for `0 < lam`, `Real.sin phi ≠ 0`,
and `1 ≤ n`. -/
theorem strictInterlaces_meixnerPollaczekMonic_succ {lam phi : ℝ} (hlam : 0 < lam)
    (hphi : Real.sin phi ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    StrictInterlaces (meixnerPollaczekMonic lam phi (n + 1)) (meixnerPollaczekMonic lam phi n) := by
  rw [meixnerPollaczekMonic_eq_monicThreeTerm lam hphi (n + 1),
    meixnerPollaczekMonic_eq_monicThreeTerm lam hphi n]
  exact strictInterlaces_monicThreeTerm_succ (meixnerPollaczekBeta_pos hlam hphi) hn

/-- Consecutive real Meixner--Pollaczek polynomials `meixnerPollaczekReal lam phi (n + 1)` and
`meixnerPollaczekReal lam phi n` strictly interlace on `ℝ` for `0 < lam`, `Real.sin phi ≠ 0`,
and `1 ≤ n`. -/
theorem strictInterlaces_meixnerPollaczekReal_succ {lam phi : ℝ} (hlam : 0 < lam)
    (hphi : Real.sin phi ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    StrictInterlaces (meixnerPollaczekReal lam phi (n + 1)) (meixnerPollaczekReal lam phi n) := by
  rw [meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi (n + 1),
    meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n,
    strictInterlaces_C_mul_left (meixnerPollaczek_scale_ne_zero hphi (n + 1)),
    strictInterlaces_C_mul_right (meixnerPollaczek_scale_ne_zero hphi n)]
  exact strictInterlaces_monicThreeTerm_succ (meixnerPollaczekBeta_pos hlam hphi) hn

/-! ### Non-vacuity and sharpness witnesses -/

private theorem favardInterlacing_chebyshev_witness :
    StrictInterlaces (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 2)
        (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 1) ∧
      StrictInterlaces (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 3)
        (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 2) ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨0, by decide⟩ = -1 ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 1 ⟨0, by decide⟩ = 0 ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨1, by decide⟩ = 1 ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨0, by decide⟩ <
        favardZero (fun _ ↦ 0) (fun _ ↦ 1) 1 ⟨0, by decide⟩ ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 1 ⟨0, by decide⟩ <
        favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨1, by decide⟩ := by
  have hβ : ∀ k : ℕ, (0 : ℝ) < (fun _ : ℕ ↦ (1 : ℝ)) (k + 1) := fun _ ↦ zero_lt_one
  have hw := monicThreeTerm_const_zero_one_two_witness
  have hzero1 : favardZero (fun _ ↦ 0) (fun _ ↦ 1) 1 ⟨0, by decide⟩ = 0 := by
    have hev := eval_favardZero (α := fun _ ↦ 0) (β := fun _ ↦ 1) hβ 1 ⟨0, by decide⟩
    rw [monicThreeTerm_one] at hev
    simpa using hev
  have hinter := favardZero_interlace (α := fun _ ↦ 0) (β := fun _ ↦ 1) hβ (n := 1) le_rfl 0
    zero_lt_one
  exact ⟨strictInterlaces_monicThreeTerm_succ hβ (n := 1) le_rfl,
    strictInterlaces_monicThreeTerm_succ hβ (n := 2) (by decide),
    hw.2.2.1, hzero1, hw.2.2.2, hinter.1, hinter.2⟩

private theorem favardInterlacing_mp_witness :
    StrictInterlaces (meixnerPollaczekReal 1 (Real.pi / 2) 2)
        (meixnerPollaczekReal 1 (Real.pi / 2) 1) ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨0, by decide⟩ = -1 / Real.sqrt 2 ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 1 ⟨0, by decide⟩ = 0 ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨1, by decide⟩ = 1 / Real.sqrt 2 ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨0, by decide⟩ <
        meixnerPollaczekZero 1 (Real.pi / 2) 1 ⟨0, by decide⟩ ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 1 ⟨0, by decide⟩ <
        meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨1, by decide⟩ := by
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hphi : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  have hw := meixnerPollaczekZeros_witness_pos
  have hzero1 : meixnerPollaczekZero 1 (Real.pi / 2) 1 ⟨0, by decide⟩ = 0 := by
    have hev := eval_meixnerPollaczekReal_zero hlam hphi 1 ⟨0, by decide⟩
    rw [meixnerPollaczekReal_one, Real.cos_pi_div_two, Real.sin_pi_div_two] at hev
    simp only [mul_zero, C_0, zero_add, mul_one, eval_mul, eval_C, eval_X] at hev
    linarith
  have hinter := meixnerPollaczekZero_interlace hlam hphi (n := 1) le_rfl 0 zero_lt_one
  exact ⟨strictInterlaces_meixnerPollaczekReal_succ hlam hphi (n := 1) le_rfl,
    hw.2.2.2.2.2.1, hzero1, hw.2.2.2.2.2.2, hinter.1, hinter.2⟩

/-- Sharpness witness: when `β ≡ -1 < 0`, `monicThreeTerm (fun _ ↦ 0) (fun _ ↦ -1) 2 = X ^ 2 + 1`
does not split over `ℝ`, so consecutive polynomials fail to strictly interlace. -/
theorem not_strictInterlaces_monicThreeTerm_neg_beta :
    ¬ StrictInterlaces (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) 2)
      (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) 1) := by
  intro h
  exact not_splits_monicThreeTerm_zero_neg_one_two ((strictInterlaces_iff _ _).mp h).1

end PaperLib.Polynomial

end
