module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton–Igusa $h$-Stratification and Parabolic Restriction Trace Identities

This module develops the order-theoretic, Grothendieck-excision, and algebraic theory of the
Newton–Igusa $h$-stratification ($1 \le h \le n$) on the modulo-$p$ special fiber of a
signature $(1, n - 1)$ PEL unitary Shimura variety at a split prime $p = u \overline{u}$,
together with Weyl-coset subset sums, Newton symmetric recurrences along maximal parabolics
$P_{h, n-h} \subset \mathrm{GL}_n$, and monodromy block survival and alternating cancellation
laws. All results are proved under standard Lean axioms.

## Main declarations

* `IgusaStratumIndex`, `etaleHeight`, `ordinaryStratumIndex`, `basicStratumIndex`,
  `igusaSlopeTuple`, `signatureOneHodgeTuple`, `monotone_igusaSlopeTuple`,
  `sum_igusaSlopeTuple_eq_one`: Barsotti–Tate slope vectors of total dimension $1$.
* `newtonPartialSum`, `newtonDominates`, `strictNewtonDominates`, `isKottwitzAdmissibleSlope`,
  `newtonDominates_ordinary_of_admissible`, `newtonDominates_basic_of_admissible`,
  `newtonDominates_igusaSlopeTuple_iff`, `strictNewtonDominates_igusaSlopeTuple_iff`,
  `breakpoint_strict_dominance_iff`, `post_breakpoint_strict_dominance_iff`: Kottwitz poset.
* `NewtonStratumFiltration`, `openStratumTrace`, `specialFiberTrace`, `filtrationOfOpenTraces`,
  `specialFiberTrace_eq_sum_openStratumTrace`: closed Newton filtrations and excision.
* `satakePowerSum`, `satakeElemSymm`, `leviFormalTrace`, `leviEtaleTrace`,
  `stratumSubsetPowerSum`, `stratumEtaleSubsetPowerSum`, `stratumSubsetPowerSum_eq_choose_mul`,
  `alternating_stratumSubsetPowerSum_eq_zero`, `newton_satakePowerSum_eq`,
  `inverse_local_lfactor_expansion`, `alternating_weighted_elemSymm_eq_log_deriv`: parabolic
  Weyl-coset multiplicities, Newton's recurrence, and logarithmic $L$-factor identities.
* `MonodromyBlockDecomposition`, `principalSeriesBlocks`, `steinbergBlocks`,
  `intraBlockSubsets`, `intraBlockStratumTrace`, `intraBlockStratumTrace_eq_sum_blocks`,
  `principalSeriesBlocks_trace_of_two_le`,
  `alternating_intraBlockStratumTrace_eq_singleton_blocks`: monodromy cutoff, unramified
  ordinary isolation, singleton extraction, and rank-$2$/$3$ producers and sharpness.

## References

* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151, Princeton University Press, 2001, Chapters III–V.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Annals of Mathematics 173 (2011), 1645–1741, §§4–5.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Mathematical Journal 161 (2012), 2311–2413, §§3–5.
-/

@[expose] public section

namespace GaloisRepresentations.SplitPlaceCompatibility.IgusaFiberTrace

/-! ### 1. Split-prime Barsotti–Tate slope tuples and the Kottwitz poset -/

/-- Index $h \in \{1, \dots, n\}$ of a formal height-$h$ Newton–Igusa stratum $X^{(h)}$. -/
@[ext]
structure IgusaStratumIndex (n : ℕ) where
  /-- Formal Lubin–Tate height $h$ of the connected Barsotti–Tate component. -/
  height : ℕ
  /-- Positivity $1 \le h$ reflecting dimension $1$ of the formal component. -/
  one_le_height : 1 ≤ height
  /-- Upper bound $h \le n$ bounded by total Barsotti–Tate height $n$. -/
  height_le_rank : height ≤ n

section SlopePoset
variable {n : ℕ}

/-- Complementary étale height $n - h$ of an Igusa stratum index $s$ of rank $n$. -/
def etaleHeight (s : IgusaStratumIndex n) : ℕ := n - s.height
/-- Definitional unfolding of `etaleHeight`. -/
theorem etaleHeight_def (s : IgusaStratumIndex n) : etaleHeight s = n - s.height := rfl
/-- Étale height plus formal height recovers the total Barsotti–Tate height $n$. -/
theorem etaleHeight_add_height (s : IgusaStratumIndex n) :
    etaleHeight s + s.height = n := Nat.sub_add_cancel s.height_le_rank
/-- The ordinary Igusa stratum index $h = 1$ for rank $n \ge 1$. -/
def ordinaryStratumIndex (hn : 1 ≤ n) : IgusaStratumIndex n := ⟨1, le_rfl, hn⟩
/-- Definitional unfolding of `ordinaryStratumIndex`. -/
theorem ordinaryStratumIndex_def (hn : 1 ≤ n) : ordinaryStratumIndex hn = ⟨1, le_rfl, hn⟩ := rfl
/-- Formal height of `ordinaryStratumIndex` is $1$. -/
@[simp] theorem ordinaryStratumIndex_height (hn : 1 ≤ n) :
    (ordinaryStratumIndex hn).height = 1 := rfl
/-- The basic Lubin–Tate stratum index $h = n$ for rank $n \ge 1$. -/
def basicStratumIndex (hn : 1 ≤ n) : IgusaStratumIndex n := ⟨n, hn, le_rfl⟩
/-- Definitional unfolding of `basicStratumIndex`. -/
theorem basicStratumIndex_def (hn : 1 ≤ n) : basicStratumIndex hn = ⟨n, hn, le_rfl⟩ := rfl
/-- Formal height of `basicStratumIndex` is $n$. -/
@[simp] theorem basicStratumIndex_height (hn : 1 ≤ n) : (basicStratumIndex hn).height = n := rfl

/-- Rational Dieudonné–Manin slope vector of the height-$h$ Igusa stratum in rank $n$. -/
def igusaSlopeTuple (n h : ℕ) (i : Fin n) : ℚ := if (i : ℕ) < n - h then 0 else (h : ℚ)⁻¹
/-- Definitional unfolding of `igusaSlopeTuple`. -/
theorem igusaSlopeTuple_def (n h : ℕ) (i : Fin n) :
    igusaSlopeTuple n h i = if (i : ℕ) < n - h then 0 else (h : ℚ)⁻¹ := rfl
/-- On étale coordinates $i < n - h$, `igusaSlopeTuple` vanishes. -/
@[simp] theorem igusaSlopeTuple_of_lt {h : ℕ} {i : Fin n} (hi : (i : ℕ) < n - h) :
    igusaSlopeTuple n h i = 0 := by simp [igusaSlopeTuple, hi]
/-- On formal Lubin–Tate coordinates $n - h \le i$, `igusaSlopeTuple` equals $h^{-1}$. -/
@[simp] theorem igusaSlopeTuple_of_le {h : ℕ} {i : Fin n} (hi : n - h ≤ (i : ℕ)) :
    igusaSlopeTuple n h i = (h : ℚ)⁻¹ := by simp [igusaSlopeTuple, not_lt.mpr hi]
/-- Cocharacter Hodge vector $(0, \dots, 0, 1)$ of signature $(1, n - 1)$. -/
def signatureOneHodgeTuple (n : ℕ) (i : Fin n) : ℚ := if (i : ℕ) < n - 1 then 0 else 1
/-- Definitional unfolding of `signatureOneHodgeTuple`. -/
theorem signatureOneHodgeTuple_def (n : ℕ) (i : Fin n) :
    signatureOneHodgeTuple n i = if (i : ℕ) < n - 1 then 0 else 1 := rfl

/-- The Igusa slope vector `igusaSlopeTuple n h` is nondecreasing for all $n, h \in \mathbb{N}$. -/
theorem monotone_igusaSlopeTuple (n h : ℕ) : Monotone (igusaSlopeTuple n h) := by
  intro i j hij
  by_cases hi : (i : ℕ) < n - h
  · rw [igusaSlopeTuple_of_lt hi]
    by_cases hj : (j : ℕ) < n - h
    · rw [igusaSlopeTuple_of_lt hj]
    · rw [igusaSlopeTuple_of_le (not_lt.mp hj)]
      exact inv_nonneg.mpr (Nat.cast_nonneg h)
  · have hi_ge : n - h ≤ (i : ℕ) := not_lt.mp hi
    rw [igusaSlopeTuple_of_le hi_ge, igusaSlopeTuple_of_le (le_trans hi_ge hij)]
/-- Every entry of `igusaSlopeTuple n h` is nonnegative. -/
theorem igusaSlopeTuple_nonneg (n h : ℕ) (i : Fin n) : 0 ≤ igusaSlopeTuple n h i := by
  by_cases hi : (i : ℕ) < n - h
  · rw [igusaSlopeTuple_of_lt hi]
  · rw [igusaSlopeTuple_of_le (not_lt.mp hi)]
    exact inv_nonneg.mpr (Nat.cast_nonneg h)
/-- Every entry of `igusaSlopeTuple n h` is bounded above by $1$ when $1 \le h$. -/
theorem igusaSlopeTuple_le_one {h : ℕ} (hh : 1 ≤ h) (i : Fin n) :
    igusaSlopeTuple n h i ≤ 1 := by
  by_cases hi : (i : ℕ) < n - h
  · rw [igusaSlopeTuple_of_lt hi]
    exact zero_le_one
  · rw [igusaSlopeTuple_of_le (not_lt.mp hi)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hh)

private lemma card_fin_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).card = m := by
  have hbij :
      (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).image Fin.val = Finset.range m := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hm⟩, hk, rfl⟩⟩
  have hinj : Set.InjOn (Fin.val : Fin n → ℕ)
      (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)) := fun _ _ _ _ hab ↦ Fin.ext hab
  rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_range]
private lemma card_fin_filter_not_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m)).card = n - m := by
  have htot := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i : Fin n ↦ (i : ℕ) < m)
  rw [card_fin_filter_lt n m hm, Finset.card_fin] at htot
  omega

/-- On every Igusa stratum $1 \le h \le n$, the sum of all $n$ slopes equals $1$. -/
theorem sum_igusaSlopeTuple_eq_one {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) :
    ∑ i : Fin n, igusaSlopeTuple n h i = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < n - h)]
  have hleft :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n - h), igusaSlopeTuple n h i = 0 :=
    Finset.sum_eq_zero (fun _ hi ↦ igusaSlopeTuple_of_lt (Finset.mem_filter.mp hi).2)
  have hconst :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - h), igusaSlopeTuple n h i =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - h), (h : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun _ hi ↦ igusaSlopeTuple_of_le (not_lt.mp (Finset.mem_filter.mp hi).2))
  rw [hleft, zero_add, hconst, Finset.sum_const, card_fin_filter_not_lt n (n - h) (Nat.sub_le n h),
    nsmul_eq_mul, show n - (n - h) = h by omega]
  exact mul_inv_cancel₀ (by exact_mod_cast (show h ≠ 0 by omega))
/-- On the ordinary stratum $h = 1$, `igusaSlopeTuple` agrees with `signatureOneHodgeTuple`. -/
@[simp] theorem igusaSlopeTuple_one_eq_signatureOneHodgeTuple (n : ℕ) :
    igusaSlopeTuple n 1 = signatureOneHodgeTuple n := by
  ext i
  simp only [igusaSlopeTuple, signatureOneHodgeTuple, Nat.cast_one, inv_one]
/-- On the basic Lubin–Tate stratum $h = n$, `igusaSlopeTuple` has constant slope $n^{-1}$. -/
theorem igusaSlopeTuple_self (n : ℕ) (i : Fin n) : igusaSlopeTuple n n i = (n : ℚ)⁻¹ :=
  igusaSlopeTuple_of_le (by simp : n - n ≤ (i : ℕ))
/-- At degenerate height $h = 0$, every coordinate of `igusaSlopeTuple n 0` vanishes. -/
theorem sum_igusaSlopeTuple_zero_eq_zero (n : ℕ) : ∑ i : Fin n, igusaSlopeTuple n 0 i = 0 :=
  Finset.sum_eq_zero (fun i _ ↦ igusaSlopeTuple_of_lt (by simp : (i : ℕ) < n - 0))

/-- Lower Newton polygon partial sum $N_k(v) = \sum_{i < k} v_i$ of a rational tuple $v$. -/
def newtonPartialSum (v : Fin n → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), v i
/-- Definitional unfolding of `newtonPartialSum`. -/
theorem newtonPartialSum_def (v : Fin n → ℚ) (k : ℕ) :
    newtonPartialSum v k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), v i := rfl
/-- At $k = 0$, the Newton polygon partial sum vanishes. -/
@[simp] theorem newtonPartialSum_zero (v : Fin n → ℚ) : newtonPartialSum v 0 = 0 := by
  simp [newtonPartialSum]
/-- At $k = n$, the Newton polygon partial sum equals the full coordinate sum. -/
@[simp] theorem newtonPartialSum_self (v : Fin n → ℚ) :
    newtonPartialSum v n = ∑ i : Fin n, v i := by
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n) = Finset.univ := by
    ext i
    simp
  rw [newtonPartialSum, hfilter]
/-- Grothendieck–Katz / Kottwitz dominance relation $u \preceq_{\mathrm{N}} v$. -/
def newtonDominates (u v : Fin n → ℚ) : Prop :=
  (∀ k ≤ n, newtonPartialSum u k ≤ newtonPartialSum v k) ∧
    newtonPartialSum u n = newtonPartialSum v n
/-- Definitional unfolding of `newtonDominates`. -/
theorem newtonDominates_def (u v : Fin n → ℚ) :
    newtonDominates u v = ((∀ k ≤ n, newtonPartialSum u k ≤ newtonPartialSum v k) ∧
      newtonPartialSum u n = newtonPartialSum v n) := rfl
/-- Strict Newton polygon dominance $u \prec_{\mathrm{N}} v$. -/
def strictNewtonDominates (u v : Fin n → ℚ) : Prop :=
  newtonDominates u v ∧ ∃ k ≤ n, newtonPartialSum u k < newtonPartialSum v k
/-- Definitional unfolding of `strictNewtonDominates`. -/
theorem strictNewtonDominates_def (u v : Fin n → ℚ) :
    strictNewtonDominates u v =
      (newtonDominates u v ∧ ∃ k ≤ n, newtonPartialSum u k < newtonPartialSum v k) := rfl
/-- Kottwitz admissibility of signature $(1, n - 1)$: nondecreasing nonnegative unit-sum slopes. -/
def isKottwitzAdmissibleSlope (v : Fin n → ℚ) : Prop :=
  Monotone v ∧ (∀ i : Fin n, 0 ≤ v i) ∧ ∑ i : Fin n, v i = 1
/-- Definitional unfolding of `isKottwitzAdmissibleSlope`. -/
theorem isKottwitzAdmissibleSlope_def (v : Fin n → ℚ) :
    isKottwitzAdmissibleSlope v = (Monotone v ∧ (∀ i : Fin n, 0 ≤ v i) ∧ ∑ i : Fin n, v i = 1) :=
  rfl

private lemma newtonPartialSum_succ_sub (v : Fin n → ℚ) (i : Fin n) :
    newtonPartialSum v ((i : ℕ) + 1) - newtonPartialSum v (i : ℕ) = v i := by
  have hsplit :
      Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr (Or.inl ∘ Fin.ext),
      fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self (j : ℕ)) Nat.lt_succ_of_lt⟩
  rw [newtonPartialSum, newtonPartialSum, hsplit,
    Finset.sum_insert (by simp : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)))]
  ring
/-- Reflexivity of `newtonDominates`. -/
theorem newtonDominates_refl (v : Fin n → ℚ) : newtonDominates v v := ⟨fun _ _ ↦ le_rfl, rfl⟩
/-- Transitivity of `newtonDominates`. -/
theorem newtonDominates_trans {u v w : Fin n → ℚ}
    (huv : newtonDominates u v) (hvw : newtonDominates v w) : newtonDominates u w :=
  ⟨fun k hk ↦ le_trans (huv.1 k hk) (hvw.1 k hk), huv.2.trans hvw.2⟩
/-- Antisymmetry of `newtonDominates` on $\mathbb{Q}^n$. -/
theorem newtonDominates_antisymm {u v : Fin n → ℚ}
    (huv : newtonDominates u v) (hvu : newtonDominates v u) : u = v := by
  ext i
  have h1 := le_antisymm (huv.1 ((i : ℕ) + 1) i.isLt) (hvu.1 ((i : ℕ) + 1) i.isLt)
  have h0 := le_antisymm (huv.1 (i : ℕ) (le_of_lt i.isLt)) (hvu.1 (i : ℕ) (le_of_lt i.isLt))
  rw [← newtonPartialSum_succ_sub u i, ← newtonPartialSum_succ_sub v i, h1, h0]
/-- Strict Newton dominance is equivalent to weak dominance plus tuple inequality. -/
theorem strictNewtonDominates_iff_newtonDominates_and_ne (u v : Fin n → ℚ) :
    strictNewtonDominates u v ↔ newtonDominates u v ∧ u ≠ v := by
  refine ⟨fun ⟨hdom, _, _, hlt⟩ ↦ ⟨hdom, fun heq ↦ lt_irrefl _ (heq ▸ hlt)⟩, fun ⟨hdom, hne⟩ ↦ ?_⟩
  refine ⟨hdom, ?_⟩
  by_contra hnot
  push Not at hnot
  exact hne (newtonDominates_antisymm hdom ⟨fun k hk ↦ hnot k hk, hdom.2.symm⟩)
/-- Irreflexivity of `strictNewtonDominates`. -/
theorem strictNewtonDominates_irrefl (v : Fin n → ℚ) : ¬ strictNewtonDominates v v :=
  fun h ↦ ((strictNewtonDominates_iff_newtonDominates_and_ne v v).mp h).2 rfl
/-- Asymmetry of `strictNewtonDominates`. -/
theorem strictNewtonDominates_asymm {u v : Fin n → ℚ}
    (huv : strictNewtonDominates u v) : ¬ strictNewtonDominates v u :=
  fun hvu ↦ ((strictNewtonDominates_iff_newtonDominates_and_ne u v).mp huv).2
    (newtonDominates_antisymm huv.1 hvu.1)

/-- Below $k \le n - h$, `newtonPartialSum` of `igusaSlopeTuple` vanishes. -/
theorem newtonPartialSum_igusaSlopeTuple_of_le {h k : ℕ} (hk : k ≤ n - h) :
    newtonPartialSum (igusaSlopeTuple n h) k = 0 :=
  Finset.sum_eq_zero (fun _ hi ↦
    igusaSlopeTuple_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk))

/-- Above $n - h \le k \le n$, `newtonPartialSum` of `igusaSlopeTuple` is $(k - (n - h)) h^{-1}$. -/
theorem newtonPartialSum_igusaSlopeTuple_of_ge {h k : ℕ}
    (hhn : h ≤ n) (hkh : n - h ≤ k) (hkn : k ≤ n) :
    newtonPartialSum (igusaSlopeTuple n h) k = ((k - (n - h) : ℕ) : ℚ) / (h : ℚ) := by
  unfold newtonPartialSum
  let S := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin n ↦ (i : ℕ) < n - h)]
  have hzero : ∑ i ∈ S.filter (fun i : Fin n ↦ (i : ℕ) < n - h), igusaSlopeTuple n h i = 0 :=
    Finset.sum_eq_zero (fun _ hi ↦ igusaSlopeTuple_of_lt (Finset.mem_filter.mp hi).2)
  have hconst :
      ∑ i ∈ S.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - h), igusaSlopeTuple n h i =
        ∑ _i ∈ S.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - h), (h : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun _ hi ↦ igusaSlopeTuple_of_le (not_lt.mp (Finset.mem_filter.mp hi).2))
  have hcard_split := S.card_filter_add_card_filter_not (fun i : Fin n ↦ (i : ℕ) < n - h)
  have hflt_eq :
      S.filter (fun i : Fin n ↦ (i : ℕ) < n - h) =
        Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n - h) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hkh, h⟩⟩
  rw [hflt_eq, card_fin_filter_lt n (n - h) (Nat.sub_le n h),
    show S.card = k from card_fin_filter_lt n k hkn] at hcard_split
  have hcard_rem : (S.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - h)).card = k - (n - h) := by
    have _ := hhn
    omega
  rw [hzero, zero_add, hconst, Finset.sum_const, hcard_rem, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform closed form $N_k(\lambda^{(n,h)}) = \max(0, 1 - (n - k) h^{-1})$. -/
theorem newtonPartialSum_igusaSlopeTuple_eq_max {h k : ℕ}
    (hh : 1 ≤ h) (hhn : h ≤ n) (hkn : k ≤ n) :
    newtonPartialSum (igusaSlopeTuple n h) k = max 0 (1 - ((n - k : ℕ) : ℚ) / (h : ℚ)) := by
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast (show 0 < h by omega)
  by_cases hkh : k ≤ n - h
  · rw [newtonPartialSum_igusaSlopeTuple_of_le hkh]
    have hge : (h : ℚ) ≤ ((n - k : ℕ) : ℚ) := by exact_mod_cast (show h ≤ n - k by omega)
    have hdiv : 1 ≤ ((n - k : ℕ) : ℚ) / (h : ℚ) := (le_div_iff₀ hh_pos).mpr (by linarith)
    exact (max_eq_left (by linarith)).symm
  · rw [newtonPartialSum_igusaSlopeTuple_of_ge hhn (by omega) hkn]
    have h1 : ((k - (n - h) : ℕ) : ℚ) + ((n - k : ℕ) : ℚ) = (h : ℚ) := by
      exact_mod_cast (show k - (n - h) + (n - k) = h by omega)
    have hident : ((k - (n - h) : ℕ) : ℚ) / (h : ℚ) = 1 - ((n - k : ℕ) : ℚ) / (h : ℚ) := by
      rw [show ((k - (n - h) : ℕ) : ℚ) = (h : ℚ) - ((n - k : ℕ) : ℚ) by linarith,
        sub_div, div_self hh_pos.ne']
    rw [hident]
    refine (max_eq_right ?_).symm
    rw [← hident]
    exact div_nonneg (Nat.cast_nonneg _) hh_pos.le

/-- Every Igusa slope vector $\lambda^{(n,h)}$ ($1 \le h \le n$) is Kottwitz-admissible. -/
theorem isKottwitzAdmissibleSlope_igusaSlopeTuple {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) :
    isKottwitzAdmissibleSlope (igusaSlopeTuple n h) :=
  ⟨monotone_igusaSlopeTuple n h, igusaSlopeTuple_nonneg n h, sum_igusaSlopeTuple_eq_one hh hhn⟩

/-- The ordinary stratum slope $\lambda^{(n,1)}$ is minimal among Kottwitz-admissible slopes. -/
theorem newtonDominates_ordinary_of_admissible {v : Fin n → ℚ}
    (hn : 1 ≤ n) (hv : isKottwitzAdmissibleSlope v) :
    newtonDominates (igusaSlopeTuple n 1) v := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · by_cases hkn : k = n
    · rw [hkn, newtonPartialSum_self, newtonPartialSum_self,
        sum_igusaSlopeTuple_eq_one le_rfl hn, hv.2.2]
    · rw [newtonPartialSum_igusaSlopeTuple_of_le (show k ≤ n - 1 by omega)]
      exact Finset.sum_nonneg (fun i _ ↦ hv.2.1 i)
  · rw [newtonPartialSum_self, newtonPartialSum_self, sum_igusaSlopeTuple_eq_one le_rfl hn, hv.2.2]

/-- The basic Lubin–Tate slope $\lambda^{(n,n)}$ is maximal among Kottwitz-admissible slopes. -/
theorem newtonDominates_basic_of_admissible {v : Fin n → ℚ}
    (hn : 1 ≤ n) (hv : isKottwitzAdmissibleSlope v) :
    newtonDominates v (igusaSlopeTuple n n) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [newtonPartialSum_igusaSlopeTuple_of_ge le_rfl (by simp : n - n ≤ k) hk]
    simp only [Nat.sub_self, Nat.sub_zero]
    by_cases hk0 : k = 0
    · rw [hk0, newtonPartialSum_zero, Nat.cast_zero, zero_div]
    · by_cases hkn : k = n
      · rw [hkn, newtonPartialSum_self, hv.2.2, div_self hn_pos.ne']
      · let pivot : Fin n := ⟨k, lt_of_le_of_ne hk hkn⟩
        let U := Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < k)
        have hpref : newtonPartialSum v k ≤ (k : ℚ) * v pivot := by
          have hle := Finset.sum_le_sum (s := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k))
            (f := v) (g := fun _ ↦ v pivot) (fun _ hi ↦ hv.1 (le_of_lt (Finset.mem_filter.mp hi).2))
          rwa [Finset.sum_const, card_fin_filter_lt n k hk, nsmul_eq_mul] at hle
        have hsuff : ((n - k : ℕ) : ℚ) * v pivot ≤ ∑ i ∈ U, v i := by
          have hge := Finset.sum_le_sum (s := U) (f := fun _ ↦ v pivot) (g := v)
            (fun _ hi ↦ hv.1 (not_lt.mp (Finset.mem_filter.mp hi).2))
          rwa [Finset.sum_const, card_fin_filter_not_lt n k hk, nsmul_eq_mul] at hge
        have hsplit : newtonPartialSum v k + ∑ i ∈ U, v i = 1 := by
          rw [newtonPartialSum, Finset.sum_filter_add_sum_filter_not, hv.2.2]
        have hmul1 := mul_le_mul_of_nonneg_left hpref (Nat.cast_nonneg (n - k))
        have hmul2 := mul_le_mul_of_nonneg_left hsuff (Nat.cast_nonneg k)
        have hnat : ((n - k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel hk
        have hlhs : (n : ℚ) * newtonPartialSum v k =
            ((n - k : ℕ) : ℚ) * newtonPartialSum v k + (k : ℚ) * newtonPartialSum v k := by
          rw [← hnat]
          ring
        have hmid : ((n - k : ℕ) : ℚ) * ((k : ℚ) * v pivot) =
            (k : ℚ) * (((n - k : ℕ) : ℚ) * v pivot) := by ring
        have hrhs : (k : ℚ) * (∑ i ∈ U, v i) + (k : ℚ) * newtonPartialSum v k = (k : ℚ) := by
          have hring : (k : ℚ) * (∑ i ∈ U, v i) + (k : ℚ) * newtonPartialSum v k =
              (k : ℚ) * (newtonPartialSum v k + ∑ i ∈ U, v i) := by ring
          rw [hring, hsplit, mul_one]
        exact (le_div_iff₀ hn_pos).mpr (by linarith)
  · rw [newtonPartialSum_self, newtonPartialSum_self, hv.2.2,
      sum_igusaSlopeTuple_eq_one hn le_rfl]

private lemma newtonDominates_igusaSlopeTuple_of_le {h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁n : h₁ ≤ n) (hh₂ : 1 ≤ h₂) (hh₂n : h₂ ≤ n) (hle : h₁ ≤ h₂) :
    newtonDominates (igusaSlopeTuple n h₁) (igusaSlopeTuple n h₂) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [newtonPartialSum_igusaSlopeTuple_eq_max hh₁ hh₁n hk,
      newtonPartialSum_igusaSlopeTuple_eq_max hh₂ hh₂n hk]
    have hh₁_pos : (0 : ℚ) < (h₁ : ℚ) := by exact_mod_cast (show 0 < h₁ by omega)
    have hdiv : ((n - k : ℕ) : ℚ) / (h₂ : ℚ) ≤ ((n - k : ℕ) : ℚ) / (h₁ : ℚ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hh₁_pos (by exact_mod_cast hle)
    exact max_le_max le_rfl (by linarith)
  · rw [newtonPartialSum_self, newtonPartialSum_self,
      sum_igusaSlopeTuple_eq_one hh₁ hh₁n, sum_igusaSlopeTuple_eq_one hh₂ hh₂n]

/-- Strict dominance at the $h_1$-break vertex $k = n - h_1$ holds iff $h_1 < h_2$. -/
theorem breakpoint_strict_dominance_iff {h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁n : h₁ ≤ n) (hh₂ : 1 ≤ h₂) (hh₂n : h₂ ≤ n) :
    newtonPartialSum (igusaSlopeTuple n h₁) (n - h₁) <
      newtonPartialSum (igusaSlopeTuple n h₂) (n - h₁) ↔ h₁ < h₂ := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot
    have hdom := newtonDominates_igusaSlopeTuple_of_le hh₂ hh₂n hh₁ hh₁n (not_lt.mp hnot)
    linarith [hdom.1 (n - h₁) (Nat.sub_le n h₁)]
  · rw [newtonPartialSum_igusaSlopeTuple_of_le (le_rfl : n - h₁ ≤ n - h₁),
      newtonPartialSum_igusaSlopeTuple_of_ge hh₂n (by omega) (Nat.sub_le n h₁)]
    exact div_pos (by exact_mod_cast (show 0 < n - h₁ - (n - h₂) by omega))
      (by exact_mod_cast (show 0 < h₂ by omega))

/-- Strict dominance at $k = n - h_2 + 1$ holds iff $h_1 < h_2$. -/
theorem post_breakpoint_strict_dominance_iff {h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁n : h₁ ≤ n) (hh₂ : 1 ≤ h₂) (hh₂n : h₂ ≤ n) :
    newtonPartialSum (igusaSlopeTuple n h₁) (n - h₂ + 1) <
      newtonPartialSum (igusaSlopeTuple n h₂) (n - h₂ + 1) ↔ h₁ < h₂ := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot
    have hdom := newtonDominates_igusaSlopeTuple_of_le hh₂ hh₂n hh₁ hh₁n (not_lt.mp hnot)
    linarith [hdom.1 (n - h₂ + 1) (by omega)]
  · rw [newtonPartialSum_igusaSlopeTuple_of_le (show n - h₂ + 1 ≤ n - h₁ by omega),
      newtonPartialSum_igusaSlopeTuple_of_ge hh₂n (Nat.le_succ _) (by omega),
      show n - h₂ + 1 - (n - h₂) = 1 by omega, Nat.cast_one]
    exact div_pos one_pos (by exact_mod_cast (show 0 < h₂ by omega))

/-- Weak Newton dominance $\lambda^{(n,h_1)} \preceq_{\mathrm{N}} \lambda^{(n,h_2)}$ holds iff
$h_1 \le h_2$. -/
theorem newtonDominates_igusaSlopeTuple_iff {h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁n : h₁ ≤ n) (hh₂ : 1 ≤ h₂) (hh₂n : h₂ ≤ n) :
    newtonDominates (igusaSlopeTuple n h₁) (igusaSlopeTuple n h₂) ↔ h₁ ≤ h₂ := by
  refine ⟨fun hdom ↦ ?_, newtonDominates_igusaSlopeTuple_of_le hh₁ hh₁n hh₂ hh₂n⟩
  by_contra hnot
  have hstrict := (breakpoint_strict_dominance_iff hh₂ hh₂n hh₁ hh₁n).mpr (not_le.mp hnot)
  linarith [hdom.1 (n - h₂) (Nat.sub_le n h₂)]

/-- Strict Newton dominance $\lambda^{(n,h_1)} \prec_{\mathrm{N}} \lambda^{(n,h_2)}$ holds iff
$h_1 < h_2$. -/
theorem strictNewtonDominates_igusaSlopeTuple_iff {h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁n : h₁ ≤ n) (hh₂ : 1 ≤ h₂) (hh₂n : h₂ ≤ n) :
    strictNewtonDominates (igusaSlopeTuple n h₁) (igusaSlopeTuple n h₂) ↔ h₁ < h₂ := by
  refine ⟨fun hstrict ↦ ?_, fun hlt ↦ ⟨newtonDominates_igusaSlopeTuple_of_le hh₁ hh₁n hh₂ hh₂n
    (le_of_lt hlt), n - h₁, Nat.sub_le n h₁,
    (breakpoint_strict_dominance_iff hh₁ hh₁n hh₂ hh₂n).mpr hlt⟩⟩
  refine lt_of_le_of_ne
    ((newtonDominates_igusaSlopeTuple_iff hh₁ hh₁n hh₂ hh₂n).mp hstrict.1) ?_
  rintro rfl
  exact strictNewtonDominates_irrefl _ hstrict

end SlopePoset

/-! ### 2. Closed Newton filtrations and open Igusa excision -/

/-- Decreasing closed Newton filtration trace $z : \mathbb{N} \to R$ of rank $n$. -/
@[ext]
structure NewtonStratumFiltration (R : Type*) [AddCommGroup R] (n : ℕ) where
  /-- Virtual compactly supported trace $z(h) = \mathrm{Tr}(\tau, R\Gamma_c(Z_h))$. -/
  closedTrace : ℕ → R
  /-- Empty Newton strata $Z_k = \emptyset$ for $k > n$ carry zero virtual trace. -/
  vanish_above_rank : ∀ k : ℕ, n < k → closedTrace k = 0

section FiltrationAPI
variable {R : Type*} [AddCommGroup R] {n : ℕ}

/-- Open height-$h$ Igusa stratum trace $t(h) = z(h) - z(h + 1)$. -/
def openStratumTrace (F : NewtonStratumFiltration R n) (h : ℕ) : R :=
  F.closedTrace h - F.closedTrace (h + 1)
/-- Definitional unfolding of `openStratumTrace`. -/
theorem openStratumTrace_def (F : NewtonStratumFiltration R n) (h : ℕ) :
    openStratumTrace F h = F.closedTrace h - F.closedTrace (h + 1) := rfl
/-- Above rank $n$, `openStratumTrace` vanishes identically. -/
@[simp] theorem openStratumTrace_of_gt (F : NewtonStratumFiltration R n) {h : ℕ} (hh : n < h) :
    openStratumTrace F h = 0 := by
  rw [openStratumTrace, F.vanish_above_rank h hh,
    F.vanish_above_rank (h + 1) (Nat.lt_succ_of_lt hh), sub_self]
/-- Total special-fiber trace $z(1) = \mathrm{Tr}(\tau, R\Gamma_c(\overline{X}))$. -/
def specialFiberTrace (F : NewtonStratumFiltration R n) : R := F.closedTrace 1
/-- Definitional unfolding of `specialFiberTrace`. -/
theorem specialFiberTrace_def (F : NewtonStratumFiltration R n) :
    specialFiberTrace F = F.closedTrace 1 := rfl
/-- Canonical closed Newton filtration reconstructed from open Igusa stratum traces $t$. -/
def filtrationOfOpenTraces (n : ℕ) (t : ℕ → R) : NewtonStratumFiltration R n where
  closedTrace h := ∑ k ∈ Finset.Icc h n, t k
  vanish_above_rank k hk := by rw [Finset.Icc_eq_empty (not_le.mpr hk), Finset.sum_empty]
/-- Definitional unfolding of `filtrationOfOpenTraces`. -/
theorem filtrationOfOpenTraces_def (n : ℕ) (t : ℕ → R) :
    (filtrationOfOpenTraces n t).closedTrace = fun h ↦ ∑ k ∈ Finset.Icc h n, t k := rfl
/-- Evaluation of `closedTrace` on `filtrationOfOpenTraces`. -/
@[simp] theorem filtrationOfOpenTraces_closedTrace (n : ℕ) (t : ℕ → R) (h : ℕ) :
    (filtrationOfOpenTraces n t).closedTrace h = ∑ k ∈ Finset.Icc h n, t k := rfl

/-- Partial telescoping excision formula $z(a) - z(b + 1) = \sum_{h=a}^{b} t(h)$. -/
theorem closedTrace_sub_eq_sum_openStratumTrace
    (F : NewtonStratumFiltration R n) {a b : ℕ} (hab : a ≤ b + 1) :
    F.closedTrace a - F.closedTrace (b + 1) = ∑ h ∈ Finset.Icc a b, openStratumTrace F h := by
  induction b with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hab with rfl | rfl
    · simp [openStratumTrace]
    · rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, sub_self]
  | succ m ih =>
    by_cases ham : a ≤ m + 1
    · have hcons : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc a m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hcons, Finset.sum_insert hnotmem, ← ih ham, openStratumTrace]
      abel
    · rw [show a = m + 2 by omega,
        Finset.Icc_eq_empty_iff.mpr (by omega : ¬ m + 2 ≤ m + 1), Finset.sum_empty, sub_self]
/-- Closed stratum trace $z(a)$ equals $\sum_{h=a}^{n} t(h)$ for $a \le n + 1$. -/
theorem closedTrace_eq_sum_openStratumTrace
    (F : NewtonStratumFiltration R n) {a : ℕ} (ha : a ≤ n + 1) :
    F.closedTrace a = ∑ h ∈ Finset.Icc a n, openStratumTrace F h := by
  have hsub := closedTrace_sub_eq_sum_openStratumTrace F ha
  rwa [F.vanish_above_rank (n + 1) (Nat.lt_succ_self n), sub_zero] at hsub
/-- Total special-fiber Igusa trace decomposition $z(1) = \sum_{h=1}^{n} t(h)$. -/
theorem specialFiberTrace_eq_sum_openStratumTrace (F : NewtonStratumFiltration R n) :
    specialFiberTrace F = ∑ h ∈ Finset.Icc 1 n, openStratumTrace F h := by
  by_cases hn : n = 0
  · subst hn
    rw [specialFiberTrace, F.vanish_above_rank 1 Nat.zero_lt_one,
      show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
  · exact closedTrace_eq_sum_openStratumTrace F (by omega : 1 ≤ n + 1)
/-- Open stratum trace of `filtrationOfOpenTraces n t` recovers $t(h)$ for all $h \le n$. -/
@[simp] theorem openStratumTrace_filtrationOfOpenTraces (n : ℕ) (t : ℕ → R) {h : ℕ} (hh : h ≤ n) :
    openStratumTrace (filtrationOfOpenTraces n t) h = t h := by
  rw [openStratumTrace, filtrationOfOpenTraces_closedTrace, filtrationOfOpenTraces_closedTrace]
  have hsplit : Finset.Icc h n = insert h (Finset.Icc (h + 1) n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : h ∉ Finset.Icc (h + 1) n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnotmem, add_sub_cancel_right]
/-- Special-fiber trace of `filtrationOfOpenTraces n t` equals $\sum_{h=1}^{n} t(h)$. -/
@[simp] theorem specialFiberTrace_filtrationOfOpenTraces (n : ℕ) (t : ℕ → R) :
    specialFiberTrace (filtrationOfOpenTraces n t) = ∑ h ∈ Finset.Icc 1 n, t h := rfl
end FiltrationAPI

/-! ### 3. Parabolic restriction, binomial multiplicities, and Newton's recurrence -/

section LeviAndSymmetricTraces
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Frobenius power sum $p_r(\beta) = \sum_{i=0}^{n-1} \beta_i^r$ of Satake parameters. -/
def satakePowerSum (r : ℕ) (β : Fin n → R) : R := ∑ i : Fin n, (β i) ^ r
/-- Definitional unfolding of `satakePowerSum`. -/
theorem satakePowerSum_def (r : ℕ) (β : Fin n → R) :
    satakePowerSum r β = ∑ i : Fin n, (β i) ^ r := rfl
/-- At exponent $r = 0$, `satakePowerSum` equals the rank $n$ cast into $R$. -/
@[simp] theorem satakePowerSum_zero (β : Fin n → R) : satakePowerSum 0 β = (n : R) := by
  simp [satakePowerSum]
/-- Degree-$h$ elementary symmetric Satake trace $e_h(\beta)$ across Weyl cosets. -/
def satakeElemSymm (h : ℕ) (β : Fin n → R) : R :=
  ∑ S ∈ Finset.powersetCard h Finset.univ, ∏ i ∈ S, β i
/-- Definitional unfolding of `satakeElemSymm`. -/
theorem satakeElemSymm_def (h : ℕ) (β : Fin n → R) :
    satakeElemSymm h β = ∑ S ∈ Finset.powersetCard h Finset.univ, ∏ i ∈ S, β i := rfl
/-- At degree $h = 0$, `satakeElemSymm` equals $1$. -/
@[simp] theorem satakeElemSymm_zero (β : Fin n → R) : satakeElemSymm 0 β = 1 := by
  simp [satakeElemSymm]
/-- At degree $h = 1$, `satakeElemSymm` equals the sum of the Satake parameters. -/
theorem satakeElemSymm_one (β : Fin n → R) : satakeElemSymm 1 β = ∑ i : Fin n, β i := by
  simp [satakeElemSymm, Finset.powersetCard_one]
/-- Above rank $h > n$, `satakeElemSymm` vanishes. -/
theorem satakeElemSymm_of_gt {h : ℕ} (hh : n < h) (β : Fin n → R) : satakeElemSymm h β = 0 := by
  have hempty : Finset.powersetCard h (Finset.univ : Finset (Fin n)) = ∅ := by
    rwa [Finset.powersetCard_eq_empty, Finset.card_fin]
  rw [satakeElemSymm, hempty, Finset.sum_empty]
/-- Formal $\mathrm{GL}_h$-component Frobenius power-sum trace $\sum_{i \in S} \beta_i^r$. -/
def leviFormalTrace (r : ℕ) (β : Fin n → R) (S : Finset (Fin n)) : R := ∑ i ∈ S, (β i) ^ r
/-- Definitional unfolding of `leviFormalTrace`. -/
theorem leviFormalTrace_def (r : ℕ) (β : Fin n → R) (S : Finset (Fin n)) :
    leviFormalTrace r β S = ∑ i ∈ S, (β i) ^ r := rfl
/-- Étale $\mathrm{GL}_{n-h}$-component Frobenius power-sum trace $\sum_{j \notin S} \beta_j^r$. -/
def leviEtaleTrace (r : ℕ) (β : Fin n → R) (S : Finset (Fin n)) : R := ∑ j ∈ Sᶜ, (β j) ^ r
/-- Definitional unfolding of `leviEtaleTrace`. -/
theorem leviEtaleTrace_def (r : ℕ) (β : Fin n → R) (S : Finset (Fin n)) :
    leviEtaleTrace r β S = ∑ j ∈ Sᶜ, (β j) ^ r := rfl
/-- Stratum-$h$ formal Weyl-coset subset sum $\sum_{|S|=h} \sum_{i \in S} \beta_i^r$. -/
def stratumSubsetPowerSum (h r : ℕ) (β : Fin n → R) : R :=
  ∑ S ∈ Finset.powersetCard h Finset.univ, leviFormalTrace r β S
/-- Definitional unfolding of `stratumSubsetPowerSum`. -/
theorem stratumSubsetPowerSum_def (h r : ℕ) (β : Fin n → R) :
    stratumSubsetPowerSum h r β = ∑ S ∈ Finset.powersetCard h Finset.univ, leviFormalTrace r β S :=
  rfl
/-- Stratum-$h$ étale Weyl-coset subset sum $\sum_{|S|=h} \sum_{j \notin S} \beta_j^r$. -/
def stratumEtaleSubsetPowerSum (h r : ℕ) (β : Fin n → R) : R :=
  ∑ S ∈ Finset.powersetCard h Finset.univ, leviEtaleTrace r β S
/-- Definitional unfolding of `stratumEtaleSubsetPowerSum`. -/
theorem stratumEtaleSubsetPowerSum_def (h r : ℕ) (β : Fin n → R) :
    stratumEtaleSubsetPowerSum h r β =
      ∑ S ∈ Finset.powersetCard h Finset.univ, leviEtaleTrace r β S := rfl
/-- Formal plus étale Levi traces on each Weyl coset $S$ sum to `satakePowerSum r β`. -/
theorem leviFormalTrace_add_leviEtaleTrace (r : ℕ) (β : Fin n → R) (S : Finset (Fin n)) :
    leviFormalTrace r β S + leviEtaleTrace r β S = satakePowerSum r β := by
  rw [leviFormalTrace, leviEtaleTrace, satakePowerSum, Finset.sum_add_sum_compl]
end LeviAndSymmetricTraces

private lemma card_powersetCard_containing {α : Type*} [DecidableEq α]
    (B : Finset α) {i : α} (hi : i ∈ B) {h : ℕ} (hh : 1 ≤ h) :
    ((Finset.powersetCard h B).filter (fun S ↦ i ∈ S)).card = (B.card - 1).choose (h - 1) := by
  have himg : (Finset.powersetCard (h - 1) (B.erase i)).image (insert i) =
      (Finset.powersetCard h B).filter (fun S ↦ i ∈ S) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨T, ⟨⟨hTB, hiT⟩, hcardT⟩, rfl⟩
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, hTB⟩, ?_⟩, Finset.mem_insert_self i T⟩
      rw [Finset.card_insert_of_notMem hiT, hcardT]
      omega
    · rintro ⟨⟨hSB, hcardS⟩, hiS⟩
      refine ⟨S.erase i, ⟨⟨(Finset.erase_subset i S).trans hSB, Finset.notMem_erase i S⟩, ?_⟩,
        Finset.insert_erase hiS⟩
      rw [Finset.card_erase_of_mem hiS, hcardS]
  have hinj : Set.InjOn (insert i : Finset α → Finset α)
      (Finset.powersetCard (h - 1) (B.erase i)) := fun T₁ hT₁ T₂ hT₂ heq ↦ by
    simpa [Finset.erase_insert (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT₁).1).2,
      Finset.erase_insert (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT₂).1).2] using
      congrArg (fun U : Finset α ↦ U.erase i) heq
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
    Finset.card_erase_of_mem hi]

private lemma sum_powersetCard_block_sum_mem {α M : Type*} [AddCommMonoid M]
    (B : Finset α) {h : ℕ} (hh : 1 ≤ h) (f : α → M) :
    ∑ S ∈ Finset.powersetCard h B, ∑ i ∈ S, f i = (B.card - 1).choose (h - 1) • ∑ i ∈ B, f i := by
  classical
  have hrewrite : ∑ S ∈ Finset.powersetCard h B, ∑ i ∈ S, f i =
      ∑ S ∈ Finset.powersetCard h B, ∑ i ∈ B, if i ∈ S then f i else 0 := by
    refine Finset.sum_congr rfl (fun S hS ↦ ?_)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
  rw [hrewrite, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_containing B hi hh]

/-- General binomial subset-sum identity on $\mathrm{Fin}\,n$ for $h \ge 1$. -/
theorem sum_powersetCard_sum_mem {R : Type*} [AddCommMonoid R] {n h : ℕ}
    (hh : 1 ≤ h) (f : Fin n → R) :
    ∑ S ∈ Finset.powersetCard h Finset.univ, ∑ i ∈ S, f i =
      (n - 1).choose (h - 1) • ∑ i : Fin n, f i := by
  simpa [Finset.card_fin] using
    sum_powersetCard_block_sum_mem (Finset.univ : Finset (Fin n)) hh f

section BinomialAndNewtonTheorems
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Formal Weyl-coset subset sum equals $\binom{n-1}{h-1} p_r(\beta)$ for $h \ge 1$. -/
theorem stratumSubsetPowerSum_eq_choose_mul {h : ℕ} (hh : 1 ≤ h) (r : ℕ) (β : Fin n → R) :
    stratumSubsetPowerSum h r β = ((n - 1).choose (h - 1) : R) * satakePowerSum r β := by
  rw [stratumSubsetPowerSum, satakePowerSum]
  unfold leviFormalTrace
  rw [sum_powersetCard_sum_mem hh (fun i ↦ (β i) ^ r), nsmul_eq_mul]

/-- Formal plus étale Weyl-coset subset sums equal $\binom{n}{h} p_r(\beta)$. -/
theorem stratumSubsetPowerSum_add_etale (h r : ℕ) (β : Fin n → R) :
    stratumSubsetPowerSum h r β + stratumEtaleSubsetPowerSum h r β =
      (n.choose h : R) * satakePowerSum r β := by
  rw [stratumSubsetPowerSum, stratumEtaleSubsetPowerSum, ← Finset.sum_add_distrib]
  have hconst :
      ∑ S ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)),
          (leviFormalTrace r β S + leviEtaleTrace r β S) =
        ∑ _S ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)), satakePowerSum r β :=
    Finset.sum_congr rfl (fun S _ ↦ leviFormalTrace_add_leviEtaleTrace r β S)
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

/-- Étale Weyl-coset subset sum equals $\binom{n-1}{h} p_r(\beta)$ for $n \ge 1$. -/
theorem stratumEtaleSubsetPowerSum_eq_choose_mul {h : ℕ} (hn : 1 ≤ n) (r : ℕ) (β : Fin n → R) :
    stratumEtaleSubsetPowerSum h r β = ((n - 1).choose h : R) * satakePowerSum r β := by
  by_cases hh : h = 0
  · subst hh
    simp [stratumEtaleSubsetPowerSum, leviEtaleTrace, satakePowerSum]
  · have hh_pos : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh
    have htot := stratumSubsetPowerSum_add_etale h r β
    have hpascal : n.choose h = (n - 1).choose (h - 1) + (n - 1).choose h := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      rcases Nat.exists_eq_succ_of_ne_zero hh with ⟨k, rfl⟩
      simpa [add_comm] using Nat.choose_succ_succ m k
    rw [stratumSubsetPowerSum_eq_choose_mul hh_pos r β, hpascal, Nat.cast_add, add_mul] at htot
    exact add_left_cancel htot

private lemma sum_Icc_one_shift {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ h ∈ Finset.Icc 1 m, f (h - 1) = ∑ k ∈ Finset.range m, f k := by
  refine Finset.sum_bij (fun h _ ↦ h - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro h hh
    have := Finset.mem_Icc.mp hh
    exact Finset.mem_range.mpr (by omega)
  · intro h₁ hh₁ h₂ hh₂ heq
    have := Finset.mem_Icc.mp hh₁
    have := Finset.mem_Icc.mp hh₂
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩

private lemma alternating_Icc_choose_pred {m : ℕ} (hm : 1 ≤ m) :
    ∑ h ∈ Finset.Icc 1 m, (-1 : R) ^ (h - 1) * ((m - 1).choose (h - 1) : R) =
      if m = 1 then 1 else 0 := by
  have hbij := sum_Icc_one_shift m (fun k ↦ (-1 : R) ^ k * ((m - 1).choose k : R))
  have hhom := congrArg (Int.castRingHom R) (Int.alternating_sum_range_choose (n := m - 1))
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Int.coe_castRingHom,
    Int.cast_natCast] at hhom
  rw [hbij, congrArg Finset.range (show m = (m - 1) + 1 by omega), hhom]
  by_cases hm1 : m = 1
  · simp [hm1]
  · simp [hm1, show m - 1 ≠ 0 by omega]

/-- Unweighted alternating sum $\sum_{h=1}^{n} (-1)^{h-1} \Sigma_{h,r}^{\mathrm{form}}(\beta)$
vanishes identically for $n \ge 2$. -/
theorem alternating_stratumSubsetPowerSum_eq_zero (hn : 2 ≤ n) (r : ℕ) (β : Fin n → R) :
    ∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * stratumSubsetPowerSum h r β = 0 := by
  have hcongr : ∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * stratumSubsetPowerSum h r β =
      (∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * ((n - 1).choose (h - 1) : R)) *
        satakePowerSum r β := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun h hh ↦ ?_)
    rw [stratumSubsetPowerSum_eq_choose_mul (Finset.mem_Icc.mp hh).1 r β, mul_assoc]
  rw [hcongr, alternating_Icc_choose_pred (by omega : 1 ≤ n)]
  simp [show n ≠ 1 by omega]

/-- At rank $n = 1$, the alternating formal subset sum equals `satakePowerSum r β`. -/
theorem alternating_stratumSubsetPowerSum_rank_one (r : ℕ) (β : Fin 1 → R) :
    ∑ h ∈ Finset.Icc 1 1, (-1 : R) ^ (h - 1) * stratumSubsetPowerSum h r β =
      satakePowerSum r β := by
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
    stratumSubsetPowerSum_eq_choose_mul le_rfl r β]
  simp

/-- Evaluating universal `MvPolynomial.esymm` at $\beta$ yields `satakeElemSymm h β`. -/
theorem eval_esymm_eq_satakeElemSymm (h : ℕ) (β : Fin n → R) :
    MvPolynomial.eval β (MvPolynomial.esymm (Fin n) R h) = satakeElemSymm h β := by
  simp [MvPolynomial.esymm, satakeElemSymm]
/-- Evaluating universal `MvPolynomial.psum` at $\beta$ yields `satakePowerSum r β`. -/
theorem eval_psum_eq_satakePowerSum (r : ℕ) (β : Fin n → R) :
    MvPolynomial.eval β (MvPolynomial.psum (Fin n) R r) = satakePowerSum r β := by
  simp [MvPolynomial.psum, satakePowerSum]

/-- Newton's symmetric Frobenius-trace identity expressing $p_r(\beta)$ ($r \ge 1$) via
exterior Satake traces $e_h(\beta)$ and lower power sums $p_{r-h}(\beta)$. -/
theorem newton_satakePowerSum_eq {r : ℕ} (hr : 1 ≤ r) (β : Fin n → R) :
    satakePowerSum r β =
      (∑ h ∈ Finset.Ico 1 r,
        (-1 : R) ^ (h - 1) * satakeElemSymm h β * satakePowerSum (r - h) β) +
      (-1 : R) ^ (r - 1) * (r : R) * satakeElemSymm r β := by
  have heval := congrArg (MvPolynomial.eval β)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R r (by omega : 0 < r))
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    eval_psum_eq_satakePowerSum, eval_esymm_eq_satakeElemSymm] at heval
  have hsign_r : (-1 : R) ^ (r + 1) = (-1 : R) ^ (r - 1) := by
    rw [show r + 1 = (r - 1) + 2 by omega, pow_add]
    ring
  have hanti :
      ∑ a ∈ (Finset.antidiagonal r).filter (fun a ↦ a.1 ∈ Set.Ioo 0 r),
          (-1 : R) ^ a.1 * satakeElemSymm a.1 β * satakePowerSum a.2 β =
        - ∑ h ∈ Finset.Ico 1 r,
            (-1 : R) ^ (h - 1) * satakeElemSymm h β * satakePowerSum (r - h) β := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun a _ ↦ a.1) ?_ ?_ ?_ ?_
    · intro a ha
      have hmem := Set.mem_Ioo.mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_Ico.mpr ⟨by omega, hmem.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₁).1
      have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₂).1
      exact Prod.ext heq (by omega)
    · intro h hh
      rw [Finset.mem_Ico] at hh
      exact ⟨(h, r - h), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),
        Set.mem_Ioo.mpr ⟨by omega, hh.2⟩⟩, rfl⟩
    · intro a ha
      have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have hpos : 1 ≤ a.1 := (Set.mem_Ioo.mp (Finset.mem_filter.mp ha).2).1
      have hpow : (-1 : R) ^ a.1 = -((-1 : R) ^ (a.1 - 1)) := by
        have hexp : (-1 : R) ^ ((a.1 - 1) + 1) = -((-1 : R) ^ (a.1 - 1)) := by
          rw [pow_add, pow_one, mul_neg_one]
        rwa [Nat.sub_add_cancel hpos] at hexp
      rw [show a.2 = r - a.1 by omega, hpow]
      ring
  rw [hsign_r, hanti] at heval
  rw [heval]
  ring

/-- Cayley–Hamilton antidiagonal symmetric trace relation
$\sum_{h=0}^{n} (-1)^h e_h(\beta) p_{n-h}(\beta) = 0$. -/
theorem cayley_hamilton_antidiagonal_satake_eq_zero (β : Fin n → R) :
    ∑ h ∈ Finset.Icc 0 n, (-1 : R) ^ h * satakeElemSymm h β * satakePowerSum (n - h) β = 0 := by
  have heval := congrArg (MvPolynomial.eval β)
    (MvPolynomial.sum_antidiagonal_card_esymm_psum_eq_zero (Fin n) R)
  simp only [Fintype.card_fin, map_sum, map_mul, map_pow, map_neg, map_one, map_zero,
    eval_esymm_eq_satakeElemSymm, eval_psum_eq_satakePowerSum] at heval
  have hbij : ∑ h ∈ Finset.Icc 0 n, (-1 : R) ^ h * satakeElemSymm h β * satakePowerSum (n - h) β =
      ∑ a ∈ Finset.antidiagonal n,
        (-1 : R) ^ a.1 * satakeElemSymm a.1 β * satakePowerSum a.2 β := by
    refine Finset.sum_bij (fun h _ ↦ (h, n - h))
      (fun _ hh ↦ Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Finset.mem_Icc.mp hh).2))
      (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1) ?_ (fun _ _ ↦ rfl)
    intro a ha
    have hsum := Finset.mem_antidiagonal.mp ha
    exact ⟨a.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, Prod.ext rfl (by omega)⟩
  rw [hbij, heval]

private lemma prod_one_sub_mul_eq_sum_powersetCard
    (U : Finset (Fin n)) (β : Fin n → R) (t : R) :
    ∏ i ∈ U, (1 - β i * t) =
      ∑ k ∈ Finset.range (U.card + 1),
        (-1 : R) ^ k * (∑ T ∈ Finset.powersetCard k U, ∏ j ∈ T, β j) * t ^ k := by
  have hsub : ∏ i ∈ U, (1 - β i * t) = ∏ i ∈ U, (1 + (-1 : R) * (β i * t)) :=
    Finset.prod_congr rfl (fun _ _ ↦ by ring)
  have hpow :
      U.powerset = (Finset.range (U.card + 1)).biUnion (fun k ↦ Finset.powersetCard k U) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hTU ↦ ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hTU), hTU, rfl⟩,
      fun ⟨_, _, hTU, _⟩ ↦ hTU⟩
  have hdisj : (Finset.range (U.card + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.powersetCard k U) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_powersetCard_of_ne hij U U
  rw [hsub, Finset.prod_one_add, hpow, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun T hT ↦ ?_)
  have hprod : ∏ i ∈ T, ((-1 : R) * (β i * t)) =
      (∏ _i ∈ T, (-1 : R)) * ((∏ i ∈ T, β i) * (∏ _i ∈ T, t)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hprod, Finset.prod_const, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
  ring

/-- Inverse local $L$-factor expansion $\prod_i (1 - \beta_i t) = \sum_h (-1)^h e_h(\beta) t^h$. -/
theorem inverse_local_lfactor_expansion (β : Fin n → R) (t : R) :
    ∏ i : Fin n, (1 - β i * t) =
      ∑ h ∈ Finset.Icc 0 n, (-1 : R) ^ h * satakeElemSymm h β * t ^ h := by
  rw [prod_one_sub_mul_eq_sum_powersetCard Finset.univ β t, Finset.card_fin]
  have hrange : Finset.range (n + 1) = Finset.Icc 0 n := by
    ext h
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hrange]
  rfl

/-- Alternating height-weighted elementary symmetric generating identity
$\sum_{h=1}^{n} (-1)^{h-1} h\, e_h(\beta) t^h =
\sum_{i=0}^{n-1} \beta_i t \prod_{j \neq i} (1 - \beta_j t)$. -/
theorem alternating_weighted_elemSymm_eq_log_deriv (β : Fin n → R) (t : R) :
    ∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * (h : R) * satakeElemSymm h β * t ^ h =
      ∑ i : Fin n, β i * t * ∏ j ∈ Finset.univ.erase i, (1 - β j * t) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
  · have hlhs : ∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * (h : R) * satakeElemSymm h β * t ^ h =
        ∑ h ∈ Finset.Icc 1 n, ∑ i : Fin n,
          ∑ S ∈ (Finset.powersetCard h (Finset.univ : Finset (Fin n))).filter (fun S ↦ i ∈ S),
            (-1 : R) ^ (h - 1) * (∏ j ∈ S, β j) * t ^ h := by
      refine Finset.sum_congr rfl (fun h _ ↦ ?_)
      have hterm : (-1 : R) ^ (h - 1) * (h : R) * satakeElemSymm h β * t ^ h =
          ∑ S ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)),
            ∑ _i ∈ S, (-1 : R) ^ (h - 1) * (∏ j ∈ S, β j) * t ^ h := by
        rw [satakeElemSymm, mul_assoc ((-1 : R) ^ (h - 1)), Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl (fun S hS ↦ ?_)
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
        ring
      have hind : ∑ S ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)),
            ∑ _i ∈ S, (-1 : R) ^ (h - 1) * (∏ j ∈ S, β j) * t ^ h =
          ∑ S ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)), ∑ i : Fin n,
            if i ∈ S then (-1 : R) ^ (h - 1) * (∏ j ∈ S, β j) * t ^ h else 0 := by
        refine Finset.sum_congr rfl (fun S _ ↦ ?_)
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hterm, hind, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ (Finset.sum_filter _ _).symm)
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [prod_one_sub_mul_eq_sum_powersetCard (Finset.univ.erase i) β t,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.mul_sum]
    have hbij_h :
        ∑ h ∈ Finset.Icc 1 n,
            ∑ S ∈ (Finset.powersetCard h (Finset.univ : Finset (Fin n))).filter (fun S ↦ i ∈ S),
              (-1 : R) ^ (h - 1) * (∏ j ∈ S, β j) * t ^ h =
          ∑ k ∈ Finset.range (n - 1 + 1),
            ∑ S ∈ (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter
                (fun S ↦ i ∈ S), (-1 : R) ^ k * (∏ j ∈ S, β j) * t ^ (k + 1) := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0),
        ← sum_Icc_one_shift n (fun k ↦
          ∑ S ∈ (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter (fun S ↦ i ∈ S),
            (-1 : R) ^ k * (∏ j ∈ S, β j) * t ^ (k + 1))]
      refine Finset.sum_congr rfl (fun h hh ↦ ?_)
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hh).1]
    rw [hbij_h]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hrhs : β i * t * (((-1 : R) ^ k *
          ∑ T ∈ Finset.powersetCard k (Finset.univ.erase i), ∏ j ∈ T, β j) * t ^ k) =
        ∑ T ∈ Finset.powersetCard k (Finset.univ.erase i),
          β i * t * (-1 : R) ^ k * (∏ j ∈ T, β j) * t ^ k := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hrhs]
    refine Finset.sum_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hScard, hiS⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ S), ?_⟩
      rw [Finset.card_erase_of_mem hiS, (Finset.mem_powersetCard.mp hScard).2, Nat.add_sub_cancel]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hiT : i ∉ T := (Finset.subset_erase.mp hTsub).2
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
      rw [Finset.card_insert_of_notMem hiT, hTcard]
    · intro S hS
      rw [← Finset.mul_prod_erase S β (Finset.mem_filter.mp hS).2, pow_succ]
      ring

end BinomialAndNewtonTheorems

/-! ### 4. Monodromy block decompositions, stratum survival, and singleton extraction -/

/-- Partition of $\mathrm{Fin}\,n$ into pairwise disjoint nonempty monodromy blocks. -/
@[ext]
structure MonodromyBlockDecomposition (n : ℕ) where
  /-- Underlying family of monodromy blocks in $\mathrm{Fin}\,n$. -/
  blocks : Finset (Finset (Fin n))
  /-- Every monodromy segment is nonempty. -/
  nonempty_of_mem : ∀ B ∈ blocks, B.Nonempty
  /-- Distinct monodromy segments are disjoint. -/
  pairwiseDisjoint : (blocks : Set (Finset (Fin n))).PairwiseDisjoint id
  /-- All coordinates of $\mathrm{Fin}\,n$ are covered by the blocks. -/
  biUnion_eq_univ : blocks.biUnion id = Finset.univ

/-- Unramified principal-series block decomposition into $n$ singleton blocks $\{i\}$. -/
def principalSeriesBlocks (n : ℕ) : MonodromyBlockDecomposition n where
  blocks := Finset.powersetCard 1 Finset.univ
  nonempty_of_mem B hB := by
    have hc := (Finset.mem_powersetCard.mp hB).2
    exact Finset.card_pos.mp (by omega)
  pairwiseDisjoint B₁ hB₁ B₂ hB₂ hne := by
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB₁).2 with ⟨x, rfl⟩
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB₂).2 with ⟨y, rfl⟩
    exact Finset.disjoint_singleton.mpr (fun h ↦ hne (congrArg singleton h))
  biUnion_eq_univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and, id_eq,
      Finset.mem_univ, iff_true]
    exact ⟨{i}, Finset.card_singleton i, Finset.mem_singleton_self i⟩
/-- Definitional unfolding of `principalSeriesBlocks`. -/
theorem principalSeriesBlocks_def (n : ℕ) :
    (principalSeriesBlocks n).blocks = Finset.powersetCard 1 Finset.univ := rfl

/-- Pure Generalized Steinberg block decomposition $\{\mathrm{univ}\}$ for $n \ge 1$. -/
def steinbergBlocks {n : ℕ} (hn : 1 ≤ n) : MonodromyBlockDecomposition n where
  blocks := {Finset.univ}
  nonempty_of_mem B hB := by
    rw [Finset.mem_singleton.mp hB]
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    exact Finset.card_pos.mp (by omega)
  pairwiseDisjoint B₁ hB₁ B₂ hB₂ hne := by
    rw [Finset.mem_coe, Finset.mem_singleton] at hB₁ hB₂
    exact False.elim (hne (hB₁.trans hB₂.symm))
  biUnion_eq_univ := by simp
/-- Definitional unfolding of `steinbergBlocks`. -/
theorem steinbergBlocks_def {n : ℕ} (hn : 1 ≤ n) :
    (steinbergBlocks hn).blocks = {Finset.univ} := rfl

/-- Height-$h$ Weyl cosets $S \subseteq \mathrm{Fin}\,n$ contained inside a single block of $P$. -/
def intraBlockSubsets {n : ℕ} (P : MonodromyBlockDecomposition n) (h : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.powersetCard h Finset.univ).filter (fun S ↦ ∃ B ∈ P.blocks, S ⊆ B)
/-- Definitional unfolding of `intraBlockSubsets`. -/
theorem intraBlockSubsets_def {n : ℕ} (P : MonodromyBlockDecomposition n) (h : ℕ) :
    intraBlockSubsets P h =
      (Finset.powersetCard h Finset.univ).filter (fun S ↦ ∃ B ∈ P.blocks, S ⊆ B) := rfl

/-- Intra-block height-$h$ Igusa stratum trace $T_{h,r}(P, \beta)$. -/
def intraBlockStratumTrace {R : Type*} [CommRing R] {n : ℕ}
    (P : MonodromyBlockDecomposition n) (h r : ℕ) (β : Fin n → R) : R :=
  ∑ S ∈ intraBlockSubsets P h, leviFormalTrace r β S
/-- Definitional unfolding of `intraBlockStratumTrace`. -/
theorem intraBlockStratumTrace_def {R : Type*} [CommRing R] {n : ℕ}
    (P : MonodromyBlockDecomposition n) (h r : ℕ) (β : Fin n → R) :
    intraBlockStratumTrace P h r β = ∑ S ∈ intraBlockSubsets P h, leviFormalTrace r β S := rfl

/-- Block lengths in any `MonodromyBlockDecomposition n` sum to $n$. -/
theorem sum_card_blocks_eq_rank {n : ℕ} (P : MonodromyBlockDecomposition n) :
    ∑ B ∈ P.blocks, B.card = n := by
  have hcard := Finset.card_biUnion P.pairwiseDisjoint
  rw [P.biUnion_eq_univ, Finset.card_fin] at hcard
  exact hcard.symm

/-- For $h \ge 1$, `intraBlockSubsets P h` is the union of `Finset.powersetCard h B`. -/
theorem intraBlockSubsets_eq_biUnion {n : ℕ} (P : MonodromyBlockDecomposition n)
    {h : ℕ} (hh : 1 ≤ h) :
    intraBlockSubsets P h = P.blocks.biUnion (Finset.powersetCard h) := by
  have _ := hh
  ext S
  simp only [intraBlockSubsets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_biUnion]
  exact ⟨fun ⟨hc, B, hB, hSB⟩ ↦ ⟨B, hB, hSB, hc⟩, fun ⟨B, hB, hSB, hc⟩ ↦ ⟨hc, B, hB, hSB⟩⟩

section MonodromyTraces
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Explicit binomial decomposition of `intraBlockStratumTrace` across monodromy blocks. -/
theorem intraBlockStratumTrace_eq_sum_blocks
    (P : MonodromyBlockDecomposition n) {h : ℕ} (hh : 1 ≤ h) (r : ℕ) (β : Fin n → R) :
    intraBlockStratumTrace P h r β =
      ∑ B ∈ P.blocks, ((B.card - 1).choose (h - 1) : R) * ∑ i ∈ B, (β i) ^ r := by
  rw [intraBlockStratumTrace, intraBlockSubsets_eq_biUnion P hh]
  have hdisj : (P.blocks : Set (Finset (Fin n))).PairwiseDisjoint (Finset.powersetCard h) :=
    fun _ hB₁ _ hB₂ hne ↦
      (P.pairwiseDisjoint hB₁ hB₂ hne).powersetCard_powersetCard_finset (Or.inl (by omega))
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun B _ ↦ ?_)
  unfold leviFormalTrace
  rw [sum_powersetCard_block_sum_mem B hh (fun i ↦ (β i) ^ r), nsmul_eq_mul]

/-- Monodromy height cutoff: if $|B| < h$ ($h \ge 1$) for all $B \in P$, then $T_{h,r} = 0$. -/
theorem intraBlockStratumTrace_eq_zero_of_forall_card_lt
    (P : MonodromyBlockDecomposition n) {h : ℕ} (hh : 1 ≤ h)
    (hcard : ∀ B ∈ P.blocks, B.card < h) (r : ℕ) (β : Fin n → R) :
    intraBlockStratumTrace P h r β = 0 := by
  rw [intraBlockStratumTrace_eq_sum_blocks P hh r β]
  refine Finset.sum_eq_zero (fun B hB ↦ ?_)
  have hpos : 0 < B.card := Finset.card_pos.mpr (P.nonempty_of_mem B hB)
  have hB_lt := hcard B hB
  rw [Nat.choose_eq_zero_of_lt (by omega : B.card - 1 < h - 1), Nat.cast_zero, zero_mul]

/-- On `principalSeriesBlocks n`, the ordinary $h = 1$ stratum recovers $p_r(\beta)$. -/
theorem principalSeriesBlocks_trace_one (r : ℕ) (β : Fin n → R) :
    intraBlockStratumTrace (principalSeriesBlocks n) 1 r β = satakePowerSum r β := by
  rw [intraBlockStratumTrace_eq_sum_blocks (principalSeriesBlocks n) le_rfl r β,
    principalSeriesBlocks_def]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_singleton]
  rfl

/-- Unramified ordinary isolation: for $h \ge 2$, `principalSeriesBlocks n` trace vanishes. -/
theorem principalSeriesBlocks_trace_of_two_le {h : ℕ} (hh : 2 ≤ h) (r : ℕ) (β : Fin n → R) :
    intraBlockStratumTrace (principalSeriesBlocks n) h r β = 0 := by
  refine intraBlockStratumTrace_eq_zero_of_forall_card_lt (principalSeriesBlocks n)
    (by omega : 1 ≤ h) (fun B hB ↦ ?_) r β
  rw [principalSeriesBlocks_def, Finset.mem_powersetCard] at hB
  omega

/-- Summing `principalSeriesBlocks n` traces over all $1 \le h \le n$ recovers $p_r(\beta)$. -/
theorem sum_principalSeriesBlocks_trace_eq_satakePowerSum (r : ℕ) (β : Fin n → R) :
    ∑ h ∈ Finset.Icc 1 n, intraBlockStratumTrace (principalSeriesBlocks n) h r β =
      satakePowerSum r β := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, satakePowerSum,
      Finset.univ_eq_empty, Finset.sum_empty]
  · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n),
      principalSeriesBlocks_trace_one,
      Finset.sum_eq_zero (fun _ hh ↦
        principalSeriesBlocks_trace_of_two_le (Finset.mem_Icc.mp hh).1 r β),
      add_zero]

/-- On `steinbergBlocks hn`, the basic Lubin–Tate stratum $h = n$ recovers $p_r(\beta)$. -/
theorem steinbergBlocks_trace_rank (hn : 1 ≤ n) (r : ℕ) (β : Fin n → R) :
    intraBlockStratumTrace (steinbergBlocks hn) n r β = satakePowerSum r β := by
  rw [intraBlockStratumTrace_eq_sum_blocks (steinbergBlocks hn) hn r β, steinbergBlocks_def,
    Finset.sum_singleton, Finset.card_fin, Nat.choose_self, Nat.cast_one, one_mul]
  rfl

/-- Alternating Lefschetz–Lubin–Tate sum over $1 \le h \le n$ isolates singletons $|B| = 1$. -/
theorem alternating_intraBlockStratumTrace_eq_singleton_blocks
    (P : MonodromyBlockDecomposition n) (r : ℕ) (β : Fin n → R) :
    ∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * intraBlockStratumTrace P h r β =
      ∑ B ∈ P.blocks.filter (fun B ↦ B.card = 1), ∑ i ∈ B, (β i) ^ r := by
  have hexpand : ∑ h ∈ Finset.Icc 1 n, (-1 : R) ^ (h - 1) * intraBlockStratumTrace P h r β =
      ∑ h ∈ Finset.Icc 1 n, ∑ B ∈ P.blocks,
        ((-1 : R) ^ (h - 1) * ((B.card - 1).choose (h - 1) : R)) * ∑ i ∈ B, (β i) ^ r := by
    refine Finset.sum_congr rfl (fun h hh ↦ ?_)
    rw [intraBlockStratumTrace_eq_sum_blocks P (Finset.mem_Icc.mp hh).1 r β, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hexpand, Finset.sum_comm]
  have hper_block : ∑ B ∈ P.blocks, ∑ h ∈ Finset.Icc 1 n,
        ((-1 : R) ^ (h - 1) * ((B.card - 1).choose (h - 1) : R)) * ∑ i ∈ B, (β i) ^ r =
      ∑ B ∈ P.blocks, if B.card = 1 then ∑ i ∈ B, (β i) ^ r else 0 := by
    refine Finset.sum_congr rfl (fun B hB ↦ ?_)
    rw [← Finset.sum_mul]
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (P.nonempty_of_mem B hB)
    have hB_le : B.card ≤ n := by simpa using Finset.card_le_univ B
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 B.card ∪ Finset.Icc (B.card + 1) n := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 B.card) (Finset.Icc (B.card + 1) n) := by
      rw [Finset.disjoint_left]
      intro _ hh₁ hh₂
      have := Finset.mem_Icc.mp hh₁
      have := Finset.mem_Icc.mp hh₂
      omega
    have hupper : ∑ h ∈ Finset.Icc (B.card + 1) n,
        (-1 : R) ^ (h - 1) * ((B.card - 1).choose (h - 1) : R) = 0 := by
      refine Finset.sum_eq_zero (fun h hh ↦ ?_)
      have hh_ge := (Finset.mem_Icc.mp hh).1
      rw [Nat.choose_eq_zero_of_lt (by omega : B.card - 1 < h - 1), Nat.cast_zero, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, hupper, add_zero, alternating_Icc_choose_pred hB_pos]
    by_cases hc : B.card = 1
    · simp [hc]
    · simp [hc]
  rw [hper_block, ← Finset.sum_filter]

end MonodromyTraces

/-! ### 5. Concrete rank-$2$ unitary and rank-$3$ Picard producers and sharpness -/

/-- Concrete ordinary Igusa stratum index $h = 1$ in rank $2$. -/
def unitaryRankTwoOrdinary : IgusaStratumIndex 2 := ordinaryStratumIndex (by decide)
/-- Definitional unfolding of `unitaryRankTwoOrdinary`. -/
theorem unitaryRankTwoOrdinary_def : unitaryRankTwoOrdinary = ordinaryStratumIndex (by decide) :=
  rfl
/-- Concrete basic Lubin–Tate stratum index $h = 2$ in rank $2$. -/
def unitaryRankTwoBasic : IgusaStratumIndex 2 := basicStratumIndex (by decide)
/-- Definitional unfolding of `unitaryRankTwoBasic`. -/
theorem unitaryRankTwoBasic_def : unitaryRankTwoBasic = basicStratumIndex (by decide) := rfl
/-- Concrete ordinary Igusa stratum index $h = 1$ in Picard rank $3$. -/
def picardOrdinaryStratum : IgusaStratumIndex 3 := ⟨1, by decide, by decide⟩
/-- Definitional unfolding of `picardOrdinaryStratum`. -/
theorem picardOrdinaryStratum_def : picardOrdinaryStratum = ⟨1, by decide, by decide⟩ := rfl
/-- Concrete intermediate height-$2$ Igusa stratum index $h = 2$ in Picard rank $3$. -/
def picardIntermediateStratum : IgusaStratumIndex 3 := ⟨2, by decide, by decide⟩
/-- Definitional unfolding of `picardIntermediateStratum`. -/
theorem picardIntermediateStratum_def : picardIntermediateStratum = ⟨2, by decide, by decide⟩ := rfl
/-- Concrete basic Lubin–Tate stratum index $h = 3$ in Picard rank $3$. -/
def picardBasicStratum : IgusaStratumIndex 3 := ⟨3, by decide, by decide⟩
/-- Definitional unfolding of `picardBasicStratum`. -/
theorem picardBasicStratum_def : picardBasicStratum = ⟨3, by decide, by decide⟩ := rfl

/-- Concrete producer: the Picard ordinary slope $(0, 0, 1)$ is Kottwitz-admissible. -/
theorem isKottwitzAdmissibleSlope_picard_ordinary :
    isKottwitzAdmissibleSlope (igusaSlopeTuple 3 1) :=
  isKottwitzAdmissibleSlope_igusaSlopeTuple (by decide) (by decide)
/-- Concrete producer: the Picard intermediate slope $(0, 1/2, 1/2)$ is Kottwitz-admissible. -/
theorem isKottwitzAdmissibleSlope_picard_intermediate :
    isKottwitzAdmissibleSlope (igusaSlopeTuple 3 2) :=
  isKottwitzAdmissibleSlope_igusaSlopeTuple (by decide) (by decide)
/-- Concrete producer: the Picard basic slope $(1/3, 1/3, 1/3)$ is Kottwitz-admissible. -/
theorem isKottwitzAdmissibleSlope_picard_basic :
    isKottwitzAdmissibleSlope (igusaSlopeTuple 3 3) :=
  isKottwitzAdmissibleSlope_igusaSlopeTuple (by decide) (by decide)

/-- Concrete producer: rank-$2$ ordinary slope $(0, 1)$ is weakly dominated by $(1/2, 1/2)$. -/
theorem unitary_rank_two_newtonDominates :
    newtonDominates (igusaSlopeTuple 2 1) (igusaSlopeTuple 2 2) :=
  (newtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)
/-- Concrete producer: rank-$2$ ordinary slope $(0, 1)$ is strictly dominated by $(1/2, 1/2)$. -/
theorem unitary_rank_two_strictNewtonDominates :
    strictNewtonDominates (igusaSlopeTuple 2 1) (igusaSlopeTuple 2 2) :=
  (strictNewtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)
/-- Concrete producer: Picard ordinary slope $(0, 0, 1)$ is weakly dominated by $(0, 1/2, 1/2)$. -/
theorem picard_ordinary_newtonDominates_intermediate :
    newtonDominates (igusaSlopeTuple 3 1) (igusaSlopeTuple 3 2) :=
  (newtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)
/-- Concrete producer: Picard ordinary $(0, 0, 1)$ is strictly dominated by $(0, 1/2, 1/2)$. -/
theorem picard_ordinary_strictNewtonDominates_intermediate :
    strictNewtonDominates (igusaSlopeTuple 3 1) (igusaSlopeTuple 3 2) :=
  (strictNewtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)
/-- Concrete producer: $(0, 1/2, 1/2)$ is weakly dominated by $(1/3, 1/3, 1/3)$. -/
theorem picard_intermediate_newtonDominates_basic :
    newtonDominates (igusaSlopeTuple 3 2) (igusaSlopeTuple 3 3) :=
  (newtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)
/-- Concrete producer: $(0, 1/2, 1/2)$ is strictly dominated by $(1/3, 1/3, 1/3)$. -/
theorem picard_intermediate_strictNewtonDominates_basic :
    strictNewtonDominates (igusaSlopeTuple 3 2) (igusaSlopeTuple 3 3) :=
  (strictNewtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Concrete rank-$2$ closed Newton filtration over $\mathbb{Z}$. -/
def unitaryRankTwoFiltration : NewtonStratumFiltration ℤ 2 :=
  filtrationOfOpenTraces 2 (fun h ↦ if h = 1 then 4 else if h = 2 then -1 else 0)
/-- Definitional unfolding of `unitaryRankTwoFiltration`. -/
theorem unitaryRankTwoFiltration_def : unitaryRankTwoFiltration =
    filtrationOfOpenTraces 2 (fun h ↦ if h = 1 then 4 else if h = 2 then -1 else 0) := rfl
/-- Concrete rank-$3$ Picard closed Newton filtration with $(t(1), t(2), t(3)) = (2, 5, 3)$. -/
def picardNonzeroIntermediateFiltration : NewtonStratumFiltration ℤ 3 :=
  filtrationOfOpenTraces 3
    (fun h ↦ if h = 1 then 2 else if h = 2 then 5 else if h = 3 then 3 else 0)
/-- Definitional unfolding of `picardNonzeroIntermediateFiltration`. -/
theorem picardNonzeroIntermediateFiltration_def : picardNonzeroIntermediateFiltration =
    filtrationOfOpenTraces 3
      (fun h ↦ if h = 1 then 2 else if h = 2 then 5 else if h = 3 then 3 else 0) := rfl

/-- Concrete subregular $(2, 1)$ monodromy partition $\{\{0, 1\}, \{2\}\}$ in Picard rank $3$. -/
def picardSubregularBlocks : MonodromyBlockDecomposition 3 where
  blocks := {{0, 1}, {2}}
  nonempty_of_mem B hB := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    exact hB.elim (fun h ↦ h ▸ ⟨0, by decide⟩) (fun h ↦ h ▸ ⟨2, by decide⟩)
  pairwiseDisjoint B₁ hB₁ B₂ hB₂ hne := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hB₁ hB₂
    rcases hB₁ with rfl | rfl
    · exact hB₂.elim (fun h ↦ False.elim (hne h.symm)) (fun h ↦ h ▸ by decide)
    · exact hB₂.elim (fun h ↦ h ▸ by decide) (fun h ↦ False.elim (hne h.symm))
  biUnion_eq_univ := by decide
/-- Definitional unfolding of `picardSubregularBlocks`. -/
theorem picardSubregularBlocks_def :
    picardSubregularBlocks.blocks = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := rfl

/-- Complete stratum-by-stratum and alternating trace evaluation for `picardSubregularBlocks`. -/
theorem picardSubregularBlocks_trace_summary {R : Type*} [CommRing R]
    (r : ℕ) (β : Fin 3 → R) :
    intraBlockStratumTrace picardSubregularBlocks 1 r β = (β 0) ^ r + (β 1) ^ r + (β 2) ^ r ∧
      intraBlockStratumTrace picardSubregularBlocks 2 r β = (β 0) ^ r + (β 1) ^ r ∧
      intraBlockStratumTrace picardSubregularBlocks 3 r β = 0 ∧
      ∑ h ∈ Finset.Icc 1 3, (-1 : R) ^ (h - 1) *
          intraBlockStratumTrace picardSubregularBlocks h r β = (β 2) ^ r := by
  have hdisj : ({0, 1} : Finset (Fin 3)) ≠ ({2} : Finset (Fin 3)) := by decide
  have hsum01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), (β i) ^ r = (β 0) ^ r + (β 1) ^ r := by
    rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), Finset.sum_singleton]
  have h1 : intraBlockStratumTrace picardSubregularBlocks 1 r β =
      (β 0) ^ r + (β 1) ^ r + (β 2) ^ r := by
    rw [intraBlockStratumTrace_eq_sum_blocks picardSubregularBlocks (by decide) r β,
      picardSubregularBlocks_def, Finset.sum_insert (Finset.notMem_singleton.mpr hdisj),
      Finset.sum_singleton, hsum01, Finset.sum_singleton]
    simp [add_assoc]
  have h2 : intraBlockStratumTrace picardSubregularBlocks 2 r β = (β 0) ^ r + (β 1) ^ r := by
    rw [intraBlockStratumTrace_eq_sum_blocks picardSubregularBlocks (by decide) r β,
      picardSubregularBlocks_def, Finset.sum_insert (Finset.notMem_singleton.mpr hdisj),
      Finset.sum_singleton, show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
      show ({2} : Finset (Fin 3)).card = 1 by decide, hsum01, Finset.sum_singleton]
    simp
  have h3 : intraBlockStratumTrace picardSubregularBlocks 3 r β = 0 := by
    refine intraBlockStratumTrace_eq_zero_of_forall_card_lt picardSubregularBlocks
      (by decide) (fun B hB ↦ ?_) r β
    rw [picardSubregularBlocks_def] at hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    exact hB.elim (fun h ↦ h ▸ by decide) (fun h ↦ h ▸ by decide)
  have halt : ∑ h ∈ Finset.Icc 1 3, (-1 : R) ^ (h - 1) *
      intraBlockStratumTrace picardSubregularBlocks h r β = (β 2) ^ r := by
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton, h1, h2, h3]
    ring
  exact ⟨h1, h2, h3, halt⟩

/-- Sharpness of $1 \le h$: `igusaSlopeTuple 3 0` fails Kottwitz admissibility. -/
theorem not_isKottwitzAdmissibleSlope_zero_height :
    ¬ isKottwitzAdmissibleSlope (igusaSlopeTuple 3 0) :=
  fun hadm ↦ by linarith [sum_igusaSlopeTuple_zero_eq_zero 3, hadm.2.2]
/-- Sharpness of monotonicity: $(1, 0, 0) \in \mathbb{Q}^3$ fails Kottwitz admissibility. -/
theorem not_isKottwitzAdmissibleSlope_nonmonotone :
    ¬ isKottwitzAdmissibleSlope (fun i : Fin 3 ↦ if (i : ℕ) = 0 then (1 : ℚ) else 0) := by
  intro hadm
  have hmono := hadm.1 (show (0 : Fin 3) ≤ (1 : Fin 3) by decide)
  norm_num at hmono
/-- Sharpness of monotonicity in `newtonDominates_basic_of_admissible`. -/
theorem not_newtonDominates_nonmonotone_basic :
    ¬ newtonDominates
        (fun i : Fin 3 ↦ if (i : ℕ) = 0 then (1 : ℚ) else 0) (igusaSlopeTuple 3 3) := by
  intro hdom
  have hle := hdom.1 1 (by decide)
  rw [newtonPartialSum, newtonPartialSum,
    show Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 1) = ({0} : Finset (Fin 3)) by decide,
    Finset.sum_singleton, Finset.sum_singleton, igusaSlopeTuple_self] at hle
  norm_num at hle
/-- Sharpness of stratum order: $(0, 1/2, 1/2)$ does not weakly dominate $(0, 0, 1)$. -/
theorem not_newtonDominates_picard_intermediate_ordinary :
    ¬ newtonDominates (igusaSlopeTuple 3 2) (igusaSlopeTuple 3 1) := by
  rw [newtonDominates_igusaSlopeTuple_iff (by decide) (by decide) (by decide) (by decide)]
  decide
/-- Sharpness of strict stratum order: $\neg (\lambda^{(3,2)} \prec_{\mathrm{N}}
\lambda^{(3,1)})$. -/
theorem not_strictNewtonDominates_picard_intermediate_ordinary :
    ¬ strictNewtonDominates (igusaSlopeTuple 3 2) (igusaSlopeTuple 3 1) :=
  strictNewtonDominates_asymm picard_ordinary_strictNewtonDominates_intermediate

/-- Necessity of the intermediate $h = 2$ Picard stratum in Grothendieck excision. -/
theorem picard_omitted_intermediate_stratum_eq_iff {R : Type*} [AddCommGroup R]
    (F : NewtonStratumFiltration R 3) :
    openStratumTrace F 1 + openStratumTrace F 3 = specialFiberTrace F ↔
      openStratumTrace F 2 = 0 := by
  have htot := specialFiberTrace_eq_sum_openStratumTrace F
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton] at htot
  rw [htot]
  refine ⟨fun heq ↦ ?_, fun hzero ↦ by rw [hzero, zero_add]⟩
  have hneg : -openStratumTrace F 2 = 0 := by
    calc
      -openStratumTrace F 2 =
          (openStratumTrace F 1 + openStratumTrace F 3) -
            (openStratumTrace F 1 + (openStratumTrace F 2 + openStratumTrace F 3)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  exact neg_eq_zero.mp hneg

/-- Concrete sharpness witness: omitting $h = 2$ on `picardNonzeroIntermediateFiltration`
strictly breaks the special-fiber trace ($5 \neq 10$). -/
theorem picardNonzeroIntermediateFiltration_omitted_ne :
    openStratumTrace picardNonzeroIntermediateFiltration 1 +
      openStratumTrace picardNonzeroIntermediateFiltration 3 ≠
      specialFiberTrace picardNonzeroIntermediateFiltration := by
  intro heq
  have h2zero := (picard_omitted_intermediate_stratum_eq_iff
    picardNonzeroIntermediateFiltration).mp heq
  rw [picardNonzeroIntermediateFiltration,
    openStratumTrace_filtrationOfOpenTraces 3 _ (by decide : 2 ≤ 3)] at h2zero
  norm_num at h2zero

/-- Sharpness of $2 \le n$ in `alternating_stratumSubsetPowerSum_eq_zero`. -/
theorem not_alternating_stratumSubsetPowerSum_eq_zero_rank_one :
    ∑ h ∈ Finset.Icc 1 1, (-1 : ℤ) ^ (h - 1) *
        stratumSubsetPowerSum h 1 (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := by
  rw [alternating_stratumSubsetPowerSum_rank_one]
  simp [satakePowerSum]

end GaloisRepresentations.SplitPlaceCompatibility.IgusaFiberTrace
