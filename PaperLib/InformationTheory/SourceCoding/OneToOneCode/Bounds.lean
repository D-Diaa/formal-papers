module

public import PaperLib.InformationTheory.SourceCoding.OneToOneCode.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropic Length Bounds for One-to-One Source Codes

Upper and lower bounds on the minimum expected codeword length `optimalOneToOneEmptyLength k p` of
$k$-ary one-to-one source codes (allowing the empty codeword) in terms of base-$k$ Shannon entropy
`pmfEntropyBase k p`, base-$k$ binary entropy `binEntropyBase k q`, and the maximum symbol
probability $p_1$:

- **Wyner's upper bound**: $L_\epsilon(p) \le H_k(p) + \log_k(k - 1)$ for general $k \ge 2$,
  sharpening to $L_\epsilon(p) \le H_2(p)$ for binary one-to-one codes ($k = 2$), together with
  the general unsorted existence theorem over arbitrary finite source and code alphabets.
- **Blundo–De Prisco maximum-mass upper bounds**: tail-mass domination $p_i \le (1 - p_1)/(i - 1)$
  and level-endpoint floor slack $\Delta_k = 1 + \log_k(1 - k^{-2}) > 1/2$ yield the sharpened
  upper bounds `blundoUpperOne` and `blundoUpperTwo` (with and without explicit geometric-shell
  slack sums) and their piecewise combination across $p_1 \le 1/2$ and $p_1 > 1/2$.
- **Alon–Orlitsky and Blundo–De Prisco entropic lower bounds**: the shifted Kraft sum bound
  $\sum_{i=1}^n k^{-(1+\alpha)\ell_i^\epsilon - \alpha} \le (1 - (kn)^{-\alpha})/(k^\alpha - 1)$
  and Gibbs' inequality establish the self-bounding inequality and the strict lower bounds in
  terms of `alonOrlitskyLower`, sharpened by `blundoUpperOne`, `blundoUpperTwo`, and $1 - p_1$.
- **Boundary behavior, attainment, and comparison**: degenerate boundary equality at
  $(k, p) = (2, \delta_0)$, exact attainment $L_\epsilon(p) = 1 - p_1 = U_2(p)$ for binary
  two-symbol sources, and strict improvement chains among the bounds.

## Main declarations

- `PaperLib.InformationTheory.binEntropyBase`,
  `PaperLib.InformationTheory.pmfEntropyBase_pos_of_antitone`: base-$k$ binary entropy function and
  strict positivity of base-$k$ Shannon entropy for non-degenerate antitone distributions.
- `PaperLib.InformationTheory.optimalOneToOneEmptyLength_le_pmfEntropyBase_add_logb`,
  `PaperLib.InformationTheory.optimalOneToOneEmptyLength_two_le_pmfEntropyBase`,
  `PaperLib.InformationTheory.exists_isOneToOneCode_expectedCodeLength_le`: Wyner's $k$-ary and
  binary upper bounds.
- `PaperLib.InformationTheory.blundoUpperOne`, `PaperLib.InformationTheory.blundoUpperTwo`,
  `PaperLib.InformationTheory.optimalOneToOneEmptyLength_le_blundoUpperOne_sub_slack`,
  `PaperLib.InformationTheory.optimalOneToOneEmptyLength_le_blundoUpperTwo_sub_slack`,
  `PaperLib.InformationTheory.optimalOneToOneEmptyLength_le_blundoUpper_piecewise`: Blundo–De
  Prisco maximum-mass upper bounds.
- `PaperLib.InformationTheory.alonOrlitskyLower`,
  `PaperLib.InformationTheory.alonOrlitskyLower_self_lt`,
  `PaperLib.InformationTheory.alonOrlitskyLower_lt_optimalOneToOneEmptyLength`: Alon–Orlitsky
  self-bounding and entropic lower bounds.
- `PaperLib.InformationTheory.one_sub_le_optimalOneToOneEmptyLength`,
  `PaperLib.InformationTheory.alonOrlitskyLower_blundoUpperOne_lt`,
  `PaperLib.InformationTheory.alonOrlitskyLower_blundoUpperTwo_lt`,
  `PaperLib.InformationTheory.max_one_sub_alonOrlitskyLower_blundoUpperOne_le`,
  `PaperLib.InformationTheory.max_one_sub_alonOrlitskyLower_blundoUpperTwo_le`: Blundo–De Prisco
  maximum-mass lower bounds.
-/

public section

open InformationTheory
open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

/-! ### Base-k binary entropy and Shannon entropy helpers -/

section BaseEntropy

/-- Base-$k$ binary entropy function
$\mathcal{H}_k(q) = \mathrm{binEntropy}(q) / \log k = -q \log_k q - (1 - q) \log_k(1 - q)$. -/
@[expose] noncomputable def binEntropyBase (k : ℕ) (q : ℝ) : ℝ :=
  Real.binEntropy q / Real.log k

/-- Definitional unfolding of `binEntropyBase`. -/
lemma binEntropyBase_def (k : ℕ) (q : ℝ) :
    binEntropyBase k q = Real.binEntropy q / Real.log k := rfl

/-- Base-$k$ binary entropy vanishes at `0`. -/
@[simp, grind =] lemma binEntropyBase_zero (k : ℕ) :
    binEntropyBase k 0 = 0 := by simp [binEntropyBase_def]

/-- Base-$k$ binary entropy vanishes at `1`. -/
@[simp, grind =] lemma binEntropyBase_one (k : ℕ) :
    binEntropyBase k 1 = 0 := by simp [binEntropyBase_def]

/-- Base-$k$ binary entropy is symmetric under $q \mapsto 1 - q$. -/
@[simp] lemma binEntropyBase_one_sub (k : ℕ) (q : ℝ) :
    binEntropyBase k (1 - q) = binEntropyBase k q := by simp [binEntropyBase_def]

/-- Base-$k$ binary entropy is nonnegative on $[0, 1]$ for every `k : ℕ`. -/
lemma binEntropyBase_nonneg (k : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    0 ≤ binEntropyBase k q :=
  div_nonneg (Real.binEntropy_nonneg hq₀ hq₁) (Real.log_natCast_nonneg k)

/-- Base-$k$ binary entropy is strictly positive on $(0, 1)$ whenever `2 ≤ k`. -/
lemma binEntropyBase_pos {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < binEntropyBase k q :=
  div_pos (Real.binEntropy_pos hq₀ hq₁) (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))

/-- Expansion of `binEntropyBase k q` in terms of `Real.logb k`. -/
lemma binEntropyBase_eq_logb (k : ℕ) (q : ℝ) :
    binEntropyBase k q = -q * Real.logb k q - (1 - q) * Real.logb k (1 - q) := by
  rw [binEntropyBase_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]
  ring

private lemma negMulLog_div_log_eq_mul_logb_one_div (k : ℕ) (x : ℝ) :
    Real.negMulLog x / Real.log k = x * Real.logb k (1 / x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.negMulLog_def, Real.logb, one_div, Real.log_inv]; ring

/-- Sum-of-inverse-probabilities formula $H_k(p) = \sum_{x \in X} p(x) \log_k(1 / p(x))$. -/
lemma pmfEntropyBase_eq_sum_logb {X : Type*} [Fintype X] (k : ℕ) (p : PMF X) :
    pmfEntropyBase k p = ∑ x : X, (p x).toReal * Real.logb k (1 / (p x).toReal) := by
  rw [pmfEntropyBase_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ negMulLog_div_log_eq_mul_logb_one_div k (p x).toReal

/-- Cardinality upper bound $H_k(p) \le \log_k |X|$ for `2 ≤ k`. -/
private lemma pmfEntropyBase_le_logb_card {X : Type*} [Fintype X] {k : ℕ} (hk : 2 ≤ k) (p : PMF X) :
    pmfEntropyBase k p ≤ Real.logb k (Fintype.card X) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) (Real.log_pos hk1).le

/-- Base-$k$ Shannon entropy is invariant under pushforward along an equivalence `X ≃ Y`. -/
lemma pmfEntropyBase_map_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (k : ℕ)
    (p : PMF X) : pmfEntropyBase k (p.map e) = pmfEntropyBase k p := by
  classical
  rw [pmfEntropyBase_def, pmfEntropyBase_def]
  congr 1
  have hmap : ∀ y : Y, (p.map e) y = p (e.symm y) := fun y ↦ by
    rw [PMF.map_apply]
    refine (tsum_eq_single (e.symm y) fun x hx ↦ ?_).trans (by simp)
    simp [show y ≠ e x from fun hye ↦ hx (e.injective (by simpa using hye.symm))]
  simp_rw [hmap]
  exact e.symm.sum_comp fun x ↦ Real.negMulLog (p x).toReal

/-- For `2 ≤ k` and a non-degenerate antitone `p : PMF (Fin n)` with $p_0 < 1$, the base-$k$
Shannon entropy `pmfEntropyBase k p` is strictly positive. -/
theorem pmfEntropyBase_pos_of_antitone {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) (hp0 : (p ⟨0, hn⟩).toReal < 1) :
    0 < pmfEntropyBase k p := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def]
  refine div_pos (lt_of_le_of_ne (pmfShannonEntropyReal_nonneg p) (Ne.symm fun hzero ↦ ?_))
    (Real.log_pos hk1)
  obtain ⟨a, ha⟩ := (pmfShannonEntropyReal_eq_zero_iff p).mp hzero
  by_cases ha0 : a = ⟨0, hn⟩
  · subst ha0; simp [ha] at hp0
  · have hle : (p a).toReal ≤ (p ⟨0, hn⟩).toReal := hp (Nat.zero_le a.1)
    have hpa : (p a).toReal = 1 := by simp [ha]
    have hpz : (p ⟨0, hn⟩).toReal = 0 := by simp [ha, Ne.symm ha0]
    linarith

end BaseEntropy

/-! ### Wyner's upper bound -/

section WynerBound

private lemma natCast_sub_one {k : ℕ} (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  have h : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  linarith

private lemma one_le_oneToOneEmptyLength_of_pos {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    1 ≤ oneToOneEmptyLength k m := by
  rw [oneToOneEmptyLength_def]
  refine Nat.le_log_of_pow_le (by omega) ?_
  have hadd : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := Nat.mul_add_one (k - 1) m
  have hmul2 : k - 1 ≤ (k - 1) * m := by
    simpa only [mul_one] using Nat.mul_le_mul_left (k - 1) hm
  rw [pow_one, hadd]; omega

private lemma optimalOneToOneEmptyLength_eq_sum_erase {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) :
    optimalOneToOneEmptyLength k p =
      ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal * (oneToOneEmptyLength k i.1 : ℝ) := by
  rw [optimalOneToOneEmptyLength_def, expectedCodeLength_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
  simp [oneToOneEmptyLength_zero hk]

private lemma eq_pure_zero_of_erase_zero {n : ℕ} (hn : 0 < n) (p : PMF (Fin n))
    (herase : ∀ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal = 0) :
    p = PMF.pure ⟨0, hn⟩ := by
  ext i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (p j).toReal)
      (Finset.mem_univ ⟨0, hn⟩)
    rw [p.sum_toReal_eq_one, Finset.sum_eq_zero herase, add_zero] at hadd
    simp only [PMF.pure_apply, ↓reduceIte]
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top ⟨0, hn⟩), hadd, ENNReal.ofReal_one]
  · have hi0 : (p i).toReal = 0 := herase i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    simp only [PMF.pure_apply, hi, ↓reduceIte]
    exact ((ENNReal.toReal_eq_zero_iff (p i)).mp hi0).resolve_right (p.apply_ne_top i)

private lemma mul_toReal_le_one_of_antitone {n : ℕ} (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) (i : Fin n) :
    ((i.1 + 1 : ℕ) : ℝ) * (p i).toReal ≤ 1 := by
  have hmap : (Finset.Iic i).map Fin.valEmbedding = Finset.Iic i.1 := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.valEmbedding_apply]
    exact ⟨fun ⟨j, hji, h⟩ ↦ h ▸ hji, fun hx ↦ ⟨⟨x, lt_of_le_of_lt hx i.2⟩, hx, rfl⟩⟩
  have hcard : (Finset.Iic i).card = i.1 + 1 := by
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Iic]
  calc
    ((i.1 + 1 : ℕ) : ℝ) * (p i).toReal
      = ∑ _r ∈ Finset.Iic i, (p i).toReal := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.Iic i, (p r).toReal :=
          Finset.sum_le_sum fun r hr ↦ hp (Finset.mem_Iic.mp hr)
    _ ≤ ∑ r : Fin n, (p r).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := p.sum_toReal_eq_one

/-- **Wyner's $k$-ary upper bound (antitone form)**: for `2 ≤ k` and any antitone
`p : PMF (Fin n)`, $L_\epsilon(p) \le H_k(p) + \log_k(k - 1)$. -/
theorem optimalOneToOneEmptyLength_le_pmfEntropyBase_add_logb {k n : ℕ} (hk : 2 ≤ k)
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength k p ≤ pmfEntropyBase k p + Real.logb k (k - 1) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := natCast_sub_one (by omega)
  have hsum_const : Real.logb k ((k : ℝ) - 1) =
      ∑ i : Fin n, (p i).toReal * Real.logb k ((k : ℝ) - 1) := by
    rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  rw [optimalOneToOneEmptyLength_def, expectedCodeLength_def, pmfEntropyBase_eq_sum_logb,
    hsum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p i)) with hp0 | hp_pos
  · simp [← hp0]
  · have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ 1 / (p i).toReal :=
      (le_div_iff₀ hp_pos).mpr (mul_toReal_le_one_of_antitone p hp i)
    have hprod_le : ((k : ℝ) - 1) * ((i.1 + 1 : ℕ) : ℝ) ≤ (1 / (p i).toReal) * ((k : ℝ) - 1) := by
      rw [mul_comm ((k : ℝ) - 1) _]; exact mul_le_mul_of_nonneg_right hi_le hkm1_pos.le
    have hlog_le : (oneToOneEmptyLength k i.1 : ℝ) ≤
        Real.logb k (1 / (p i).toReal) + Real.logb k ((k : ℝ) - 1) := by
      refine (Real.natLog_le_logb _ _).trans ?_
      rw [Nat.cast_mul, hkm1_cast]
      exact (Real.logb_le_logb_of_le hk1 (by positivity) hprod_le).trans_eq
        (Real.logb_mul (one_div_pos.mpr hp_pos).ne' hkm1_pos.ne')
    calc
      (p i).toReal * (oneToOneEmptyLength k i.1 : ℝ)
        ≤ (p i).toReal * (Real.logb k (1 / (p i).toReal) + Real.logb k ((k : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hlog_le hp_pos.le
      _ = (p i).toReal * Real.logb k (1 / (p i).toReal) +
            (p i).toReal * Real.logb k ((k : ℝ) - 1) := by ring

/-- **Wyner's binary upper bound (antitone form)**: for any antitone `p : PMF (Fin n)`,
$L_\epsilon(p) \le H_2(p)$. -/
theorem optimalOneToOneEmptyLength_two_le_pmfEntropyBase {n : ℕ}
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength 2 p ≤ pmfEntropyBase 2 p := by
  have h := optimalOneToOneEmptyLength_le_pmfEntropyBase_add_logb (by norm_num : 2 ≤ 2) p hp
  have hlog : Real.logb (2 : ℕ) ((2 : ℕ) - 1) = 0 := by norm_num
  linarith

/-- **Wyner's $k$-ary upper bound (general unsorted form)**: for any finite source alphabet `X`,
any finite code alphabet `A` with `2 ≤ Fintype.card A`, and any `p : PMF X`, there exists a
one-to-one source code `d : X → List A` with expected codeword length at most
$H_{|A|}(p) + \log_{|A|}(|A| - 1)$. -/
theorem exists_isOneToOneCode_expectedCodeLength_le {X A : Type*} [Fintype X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) :
    ∃ d : X → List A, IsOneToOneCode d ∧
      expectedCodeLength p (fun x ↦ (d x).length) ≤
        pmfEntropyBase (Fintype.card A) p + Real.logb (Fintype.card A) (Fintype.card A - 1) := by
  let n := Fintype.card X
  let eX : Fin n ≃ X := (Fintype.equivFin X).symm
  let q₀ : Fin n → ℝ := fun i ↦ (p (eX i)).toReal
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc q₀
  let e : Fin n ≃ X := σ.trans eX
  let p' : PMF (Fin n) := p.map e.symm
  have hp'_apply : ∀ i : Fin n, p' i = p (e i) := fun i ↦ by
    classical
    dsimp only [p']; rw [PMF.map_apply]
    refine (tsum_eq_single (e i) fun x hx ↦ ?_).trans (by simp)
    simp [show i ≠ e.symm x from fun hix ↦ hx (e.apply_symm_apply x ▸ congrArg e hix.symm)]
  have hp'_anti : Antitone (fun i ↦ (p' i).toReal) := fun i j hij ↦ by
    dsimp only; rw [hp'_apply, hp'_apply]; exact Tuple.antitone_sortDesc q₀ hij
  let d : X → List A := radixOneToOneCode A n ∘ e.symm
  refine ⟨d, (isOneToOneCode_radixOneToOneCode hA n).comp_equiv e.symm, ?_⟩
  have hexp : expectedCodeLength p (fun x ↦ (d x).length) =
      optimalOneToOneEmptyLength (Fintype.card A) p' := by
    rw [expectedCodeLength_def, ← e.sum_comp, ← expectedCodeLength_radixOneToOneCode_eq hA p',
      expectedCodeLength_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [d, hp'_apply]
  rw [hexp, ← pmfEntropyBase_map_equiv e.symm (Fintype.card A) p]
  exact optimalOneToOneEmptyLength_le_pmfEntropyBase_add_logb hA p' hp'_anti

/-- **Wyner's binary upper bound (general unsorted form)**: for any finite source alphabet `X`,
any binary code alphabet `A` with `Fintype.card A = 2`, and any `p : PMF X`, there exists a
one-to-one source code `d : X → List A` with expected codeword length at most $H_2(p)$. -/
theorem exists_isOneToOneCode_expectedCodeLength_le_of_card_eq_two {X A : Type*}
    [Fintype X] [Fintype A] (hA : Fintype.card A = 2) (p : PMF X) :
    ∃ d : X → List A, IsOneToOneCode d ∧
      expectedCodeLength p (fun x ↦ (d x).length) ≤ pmfEntropyBase 2 p := by
  obtain ⟨d, hd, hle⟩ :=
    exists_isOneToOneCode_expectedCodeLength_le (by omega : 2 ≤ Fintype.card A) p
  refine ⟨d, hd, ?_⟩
  rw [hA] at hle
  have hlog : Real.logb (2 : ℕ) ((2 : ℕ) - 1) = 0 := by norm_num
  linarith

end WynerBound

/-! ### Blundo–De Prisco auxiliary estimates and maximum-mass upper bounds -/

section BlundoUpper

/-- **Tail-mass domination (first form)**: for an antitone `p : PMF (Fin n)` and `1 ≤ i.1`,
$p_i \le (1 - p_0) / i$. -/
lemma toReal_le_one_sub_div_of_antitone {n : ℕ} (hn : 0 < n) (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) {i : Fin n} (hi : 1 ≤ i.1) :
    (p i).toReal ≤ (1 - (p ⟨0, hn⟩).toReal) / i.1 := by
  let S : Finset (Fin n) := Finset.Icc ⟨1, lt_of_le_of_lt hi i.2⟩ i
  have hS_map : S.map Fin.valEmbedding = Finset.Icc 1 i.1 := by
    ext x
    simp only [S, Finset.mem_map, Finset.mem_Icc, Fin.valEmbedding_apply]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hx ↦ ⟨⟨x, lt_of_le_of_lt hx.2 i.2⟩, hx, rfl⟩⟩
  have hS_card : S.card = i.1 := by
    rw [← Finset.card_map Fin.valEmbedding, hS_map, Nat.card_Icc, Nat.add_sub_cancel]
  have hS_sub : S ⊆ Finset.univ.erase ⟨0, hn⟩ := fun r hr ↦ by
    rw [Finset.mem_erase]
    refine ⟨fun hr0 ↦ ?_, Finset.mem_univ r⟩
    have hr1 : 1 ≤ r.1 := (Finset.mem_Icc.mp hr).1
    rw [hr0] at hr1; simp at hr1
  have herase_sum : ∑ r ∈ Finset.univ.erase ⟨0, hn⟩, (p r).toReal = 1 - (p ⟨0, hn⟩).toReal := by
    have hadd := Finset.add_sum_erase Finset.univ (fun r : Fin n ↦ (p r).toReal)
      (Finset.mem_univ ⟨0, hn⟩)
    rw [p.sum_toReal_eq_one] at hadd; linarith
  have hmul : (i.1 : ℝ) * (p i).toReal ≤ 1 - (p ⟨0, hn⟩).toReal := by
    calc
      (i.1 : ℝ) * (p i).toReal
        = ∑ _r ∈ S, (p i).toReal := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ ∑ r ∈ S, (p r).toReal := Finset.sum_le_sum fun r hr ↦ hp (Finset.mem_Icc.mp hr).2
      _ ≤ ∑ r ∈ Finset.univ.erase ⟨0, hn⟩, (p r).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ = 1 - (p ⟨0, hn⟩).toReal := herase_sum
  exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < i.1))).mpr (by linarith)

/-- **Tail-mass domination (second form)**: for an antitone `p : PMF (Fin n)` and `1 ≤ i.1`,
$p_i \le 2(1 - p_0) / (i + 1)$. -/
lemma toReal_le_two_mul_one_sub_div_succ_of_antitone {n : ℕ} (hn : 0 < n) (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) {i : Fin n} (hi : 1 ≤ i.1) :
    (p i).toReal ≤ 2 * (1 - (p ⟨0, hn⟩).toReal) / (i.1 + 1) := by
  refine (toReal_le_one_sub_div_of_antitone hn p hp hi).trans ?_
  have hi_pos : (0 : ℝ) < i.1 := by exact_mod_cast (by omega : 0 < i.1)
  have hi_ge1 : (1 : ℝ) ≤ i.1 := by exact_mod_cast hi
  have hp0_le1 : (p ⟨0, hn⟩).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one ⟨0, hn⟩)
  rw [div_le_div_iff₀ hi_pos (by linarith)]
  nlinarith

/-- Uniform lower bound $1/2 < 1 + \log_k(1 - k^{-2})$ on the level-endpoint rounding gap for
`2 ≤ k`. -/
lemma one_half_lt_one_add_logb_one_sub_sq_inv {k : ℕ} (hk : 2 ≤ k) :
    1 / 2 < 1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < k := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hsq_gt1 : (1 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hsub_pos : 0 < 1 - ((k : ℝ) ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq_gt1)
  have hrewrite : 1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹) = Real.logb k ((k : ℝ) - (k : ℝ)⁻¹) := by
    rw [congrArg (· + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹)) (Real.logb_self_eq_one hk1).symm,
      ← Real.logb_mul hk_pos.ne' hsub_pos.ne']
    congr 1; field_simp [hk_pos.ne']
  have hdiff_pos : 0 < (k : ℝ) - (k : ℝ)⁻¹ := by
    have hinv : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk1
    linarith
  rw [hrewrite, Real.lt_logb_iff_rpow_lt hk1 hdiff_pos, ← Real.sqrt_eq_rpow,
    Real.sqrt_lt' hdiff_pos]
  have hinv_sq_pos : 0 < ((k : ℝ) ^ 2)⁻¹ := by positivity
  have hid : ((k : ℝ) - (k : ℝ)⁻¹) ^ 2 - (k : ℝ) =
      ((k : ℝ) - 2) * ((k : ℝ) + 1) + ((k : ℝ) ^ 2)⁻¹ := by
    field_simp [hk_pos.ne']; ring
  nlinarith

/-- Level-endpoint logarithmic slack bound: for `2 ≤ k` and `2 ≤ j`,
$1 + \log_k(1 - k^{-2}) \le \log_k(k^j - 1) - (j - 1)$. -/
lemma one_add_logb_one_sub_sq_inv_le_logb_pow_sub_one {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹) ≤ Real.logb k ((k : ℝ) ^ j - 1) - (j - 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < k := by linarith
  have hpow_ge : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ j := pow_le_pow_right₀ hk1.le hj
  have hsq_gt1 : (1 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ j := by positivity
  have hsub2_pos : 0 < 1 - ((k : ℝ) ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq_gt1)
  have hsubj_pos : 0 < 1 - ((k : ℝ) ^ j)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (lt_of_lt_of_le hsq_gt1 hpow_ge))
  have hid : Real.logb k ((k : ℝ) ^ j - 1) - (j - 1) = 1 + Real.logb k (1 - ((k : ℝ) ^ j)⁻¹) := by
    have hmul : (k : ℝ) ^ j - 1 = (k : ℝ) ^ j * (1 - ((k : ℝ) ^ j)⁻¹) := by
      field_simp [hpow_pos.ne']
    rw [hmul, Real.logb_mul hpow_pos.ne' hsubj_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one hk1, mul_one]; ring
  rw [hid]
  have hinv_le : ((k : ℝ) ^ j)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow_ge
  linarith [Real.logb_le_logb_of_le hk1 hsub2_pos
    (show 1 - ((k : ℝ) ^ 2)⁻¹ ≤ 1 - ((k : ℝ) ^ j)⁻¹ by linarith)]

/-- First Blundo–De Prisco maximum-mass upper bound expression
$U_1(k, p_1, H) = H - p_1 \log_k(1 / p_1) + (1 - p_1)\log_k(k - 1)$. -/
@[expose] noncomputable def blundoUpperOne (k : ℕ) (p₁ H : ℝ) : ℝ :=
  H - p₁ * Real.logb k (1 / p₁) + (1 - p₁) * Real.logb k (k - 1)

/-- Definitional unfolding of `blundoUpperOne`. -/
lemma blundoUpperOne_def (k : ℕ) (p₁ H : ℝ) :
    blundoUpperOne k p₁ H = H - p₁ * Real.logb k (1 / p₁) + (1 - p₁) * Real.logb k (k - 1) := rfl

/-- Second Blundo–De Prisco maximum-mass upper bound expression
$U_2(k, p_1, H) = H - \mathcal{H}_k(p_1) + (1 - p_1)\log_k(2(k - 1))$. -/
@[expose] noncomputable def blundoUpperTwo (k : ℕ) (p₁ H : ℝ) : ℝ :=
  H - binEntropyBase k p₁ + (1 - p₁) * Real.logb k (2 * (k - 1))

/-- Definitional unfolding of `blundoUpperTwo`. -/
lemma blundoUpperTwo_def (k : ℕ) (p₁ H : ℝ) :
    blundoUpperTwo k p₁ H =
      H - binEntropyBase k p₁ + (1 - p₁) * Real.logb k (2 * (k - 1)) := rfl

private lemma mul_threshold_add_k_bounds {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) :
    (k - 1) * ((k ^ j - 1) / (k - 1) - 1) + k = k ^ j := by
  let geom : ℕ := ∑ l ∈ Finset.range j, k ^ l
  have hmul_geom : (k - 1) * geom = k ^ j - 1 := by
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simp [geom]
      · have ihm := ih (by omega)
        dsimp only [geom] at ihm ⊢
        rw [Finset.sum_range_succ, mul_add, ihm]
        have hpow1 : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
        have hpow2 : k ^ m ≤ k * k ^ m := Nat.le_mul_of_pos_left _ (by omega)
        rw [show (k - 1) * k ^ m = k * k ^ m - k ^ m by rw [Nat.sub_mul, one_mul], pow_succ']
        omega
  have hdiv : (k ^ j - 1) / (k - 1) = geom := by
    rw [← hmul_geom, Nat.mul_div_cancel_left _ (by omega)]
  have hge1 : 1 ≤ geom := by
    simpa [geom] using Finset.single_le_sum (f := fun l ↦ k ^ l) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 0 < j))
  have hpow : k ≤ k ^ j := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) hj
  have hsub : (k - 1) * (geom - 1) = (k - 1) * geom - (k - 1) := by
    simpa only [mul_one] using Nat.mul_sub_left_distrib (k - 1) geom 1
  rw [hdiv, hsub, hmul_geom]; omega

private lemma one_le_threshold_of_two_le {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    1 ≤ (k ^ j - 1) / (k - 1) - 1 := by
  have hid := mul_threshold_add_k_bounds hk (show 1 ≤ j by omega)
  have hpow : k ^ 2 ≤ k ^ j := Nat.pow_le_pow_right (by omega) hj
  have hlt : k < k ^ 2 := by nlinarith
  by_contra! h0
  rw [show (k ^ j - 1) / (k - 1) - 1 = 0 by omega, mul_zero, zero_add] at hid
  omega

private lemma threshold_inj_bounds {k j₁ j₂ : ℕ} (hk : 2 ≤ k) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (heq : (k ^ j₁ - 1) / (k - 1) - 1 = (k ^ j₂ - 1) / (k - 1) - 1) : j₁ = j₂ := by
  have hpow : k ^ j₁ = k ^ j₂ := by
    rw [← mul_threshold_add_k_bounds hk hj₁, ← mul_threshold_add_k_bounds hk hj₂, heq]
  exact Nat.pow_right_injective (by omega) hpow

private lemma oneToOneEmptyLength_threshold {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    oneToOneEmptyLength k ((k ^ j - 1) / (k - 1) - 1) = j - 1 := by
  set m := (k ^ j - 1) / (k - 1) - 1
  have hid : (k - 1) * m + k = k ^ j := mul_threshold_add_k_bounds hk (show 1 ≤ j by omega)
  have hmul_add : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := Nat.mul_add_one (k - 1) m
  have hpow1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
  rw [oneToOneEmptyLength_def, hmul_add, show (k - 1) * m + (k - 1) = k ^ j - 1 by omega]
  have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel (by omega)
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ (by rw [hj_eq]; omega)
  have hstep : k ^ j = k ^ (j - 1) * k := by rw [← pow_succ, hj_eq]
  have hpow_pos : 1 ≤ k ^ (j - 1) := Nat.one_le_pow (j - 1) k (by omega)
  have hmul2 : k ^ (j - 1) * 2 ≤ k ^ (j - 1) * k := Nat.mul_le_mul_left _ hk
  omega

private noncomputable def shellSlack (k n : ℕ) (i : Fin n) : ℝ :=
  if ∃ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
      (k ^ j - 1) / (k - 1) - 1 = i.1 then
    1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹)
  else 0

private lemma emptyLength_le_logb_sub_slack {k n : ℕ} (hk : 2 ≤ k) (i : Fin n) :
    (oneToOneEmptyLength k i.1 : ℝ) ≤
      Real.logb k (((k - 1) * (i.1 + 1) : ℕ) : ℝ) - shellSlack k n i := by
  dsimp only [shellSlack]
  split_ifs with hex
  · obtain ⟨j, hj, hji⟩ := hex
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hid := mul_threshold_add_k_bounds hk (show 1 ≤ j by omega)
    rw [hji] at hid
    have hmul_add : (k - 1) * (i.1 + 1) = (k - 1) * i.1 + (k - 1) := Nat.mul_add_one (k - 1) i.1
    have hpow1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    have harg : (((k - 1) * (i.1 + 1) : ℕ) : ℝ) = (k : ℝ) ^ j - 1 := by
      have hnat : (k - 1) * (i.1 + 1) = k ^ j - 1 := by rw [hmul_add]; omega
      rw [hnat, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]
    have hlen : (oneToOneEmptyLength k i.1 : ℝ) = (j : ℝ) - 1 := by
      rw [← hji, oneToOneEmptyLength_threshold hk hj2, natCast_sub_one (by omega)]
    have hslack := one_add_logb_one_sub_sq_inv_le_logb_pow_sub_one hk hj2
    rw [harg, hlen]; linarith
  · rw [sub_zero]; exact Real.natLog_le_logb _ _

private lemma slackSum_eq_erase_sum {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (p : PMF (Fin n)) :
    (∑ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
      if h : (k ^ j - 1) / (k - 1) - 1 < n then
        (p ⟨(k ^ j - 1) / (k - 1) - 1, h⟩).toReal
      else 0) =
    ∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
      if ∃ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
          (k ^ j - 1) / (k - 1) - 1 = i.1 then
        (p i).toReal
      else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun j hj ↦ ⟨(k ^ j - 1) / (k - 1) - 1,
      geomThreshold_lt hk (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        (Finset.mem_Icc.mp hj).2⟩)⟩)
    (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ heq ↦
      threshold_inj_bounds hk (by have := (Finset.mem_Icc.mp hj₁).1; omega)
        (by have := (Finset.mem_Icc.mp hj₂).1; omega) (congrArg Fin.val heq))
    (fun i hi ↦ ?_)
    (fun j hj ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_erase]
    have hge1 := one_le_threshold_of_two_le hk (Finset.mem_Icc.mp hj).1
    refine ⟨⟨fun h0 ↦ ?_, Finset.mem_univ _⟩, ⟨j, hj, rfl⟩⟩
    have := congrArg Fin.val h0; dsimp at this; omega
  · obtain ⟨j, hj, hji⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨j, hj, Fin.ext hji⟩
  · have hlt := geomThreshold_lt hk (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩)
    simp [hlt]

private lemma mul_slackSum_eq_sum_erase {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (p : PMF (Fin n)) :
    (1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹)) *
        (∑ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
          if h : (k ^ j - 1) / (k - 1) - 1 < n then
            (p ⟨(k ^ j - 1) / (k - 1) - 1, h⟩).toReal
          else 0) =
      ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal * shellSlack k n i := by
  rw [slackSum_eq_erase_sum hk hn p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [shellSlack]
  split_ifs <;> ring

private lemma slackSum_nonneg (k n : ℕ) (p : PMF (Fin n)) :
    0 ≤ ∑ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
      if h : (k ^ j - 1) / (k - 1) - 1 < n then
        (p ⟨(k ^ j - 1) / (k - 1) - 1, h⟩).toReal
      else 0 := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma sum_erase_mul_logb_one_div {n : ℕ} (hn : 0 < n) (k : ℕ) (p : PMF (Fin n)) :
    ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal * Real.logb k (1 / (p i).toReal) =
      pmfEntropyBase k p - (p ⟨0, hn⟩).toReal * Real.logb k (1 / (p ⟨0, hn⟩).toReal) := by
  have hadd := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ (p i).toReal * Real.logb k (1 / (p i).toReal)) (Finset.mem_univ ⟨0, hn⟩)
  rw [← pmfEntropyBase_eq_sum_logb] at hadd; linarith

private lemma sum_erase_toReal {n : ℕ} (hn : 0 < n) (p : PMF (Fin n)) :
    ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal = 1 - (p ⟨0, hn⟩).toReal := by
  have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (p i).toReal)
    (Finset.mem_univ ⟨0, hn⟩)
  rw [p.sum_toReal_eq_one] at hadd; linarith

/-- **Blundo–De Prisco first maximum-mass upper bound (with geometric-shell slack)**:
for `2 ≤ k`, `0 < n`, and an antitone `p : PMF (Fin n)`, $L_\epsilon(p)$ is at most
$U_1(k, p_0, H_k(p)) - \Delta_k \sum_{j=2}^J p_{(k^j-1)/(k-1)-1}$. -/
theorem optimalOneToOneEmptyLength_le_blundoUpperOne_sub_slack {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength k p ≤
      blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p) -
        (1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹)) *
          ∑ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
            if h : (k ^ j - 1) / (k - 1) - 1 < n then
              (p ⟨(k ^ j - 1) / (k - 1) - 1, h⟩).toReal
            else 0 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := natCast_sub_one (by omega)
  have hp_erase : (1 - (p ⟨0, hn⟩).toReal) * Real.logb k ((k : ℝ) - 1) =
      ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal * Real.logb k ((k : ℝ) - 1) := by
    rw [← sum_erase_toReal hn p, Finset.sum_mul]
  rw [optimalOneToOneEmptyLength_eq_sum_erase hk hn p, blundoUpperOne_def,
    ← sum_erase_mul_logb_one_div hn k p, hp_erase, mul_slackSum_eq_sum_erase hk hn p,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p i)) with hp0 | hp_pos
  · simp [← hp0]
  · have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ 1 / (p i).toReal :=
      (le_div_iff₀ hp_pos).mpr (mul_toReal_le_one_of_antitone p hp i)
    have hprod_le : ((k : ℝ) - 1) * ((i.1 + 1 : ℕ) : ℝ) ≤ (1 / (p i).toReal) * ((k : ℝ) - 1) := by
      rw [mul_comm ((k : ℝ) - 1) _]; exact mul_le_mul_of_nonneg_right hi_le hkm1_pos.le
    have hlog_le : Real.logb k (((k - 1) * (i.1 + 1) : ℕ) : ℝ) ≤
        Real.logb k (1 / (p i).toReal) + Real.logb k ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, hkm1_cast]
      exact (Real.logb_le_logb_of_le hk1 (by positivity) hprod_le).trans_eq
        (Real.logb_mul (one_div_pos.mpr hp_pos).ne' hkm1_pos.ne')
    have hslack_i := emptyLength_le_logb_sub_slack hk i
    have hpt : (oneToOneEmptyLength k i.1 : ℝ) ≤
        Real.logb k (1 / (p i).toReal) + Real.logb k ((k : ℝ) - 1) - shellSlack k n i := by
      linarith
    calc
      (p i).toReal * (oneToOneEmptyLength k i.1 : ℝ)
        ≤ (p i).toReal *
            (Real.logb k (1 / (p i).toReal) + Real.logb k ((k : ℝ) - 1) - shellSlack k n i) :=
          mul_le_mul_of_nonneg_left hpt hp_pos.le
      _ = (p i).toReal * Real.logb k (1 / (p i).toReal) +
            (p i).toReal * Real.logb k ((k : ℝ) - 1) - (p i).toReal * shellSlack k n i := by ring

/-- **Blundo–De Prisco first maximum-mass upper bound**: for `2 ≤ k`, `0 < n`, and an antitone
`p : PMF (Fin n)`, $L_\epsilon(p) \le U_1(k, p_0, H_k(p))$. -/
theorem optimalOneToOneEmptyLength_le_blundoUpperOne {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength k p ≤
      blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p) := by
  have hΔ : 0 < 1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (one_half_lt_one_add_logb_one_sub_sq_inv hk)
  linarith [optimalOneToOneEmptyLength_le_blundoUpperOne_sub_slack hk hn p hp,
    mul_nonneg hΔ.le (slackSum_nonneg k n p)]

/-- **Blundo–De Prisco second maximum-mass upper bound (with geometric-shell slack)**:
for `2 ≤ k`, `0 < n`, and an antitone `p : PMF (Fin n)`, $L_\epsilon(p)$ is at most
$U_2(k, p_0, H_k(p)) - \Delta_k \sum_{j=2}^J p_{(k^j-1)/(k-1)-1}$. -/
theorem optimalOneToOneEmptyLength_le_blundoUpperTwo_sub_slack {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength k p ≤
      blundoUpperTwo k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p) -
        (1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹)) *
          ∑ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
            if h : (k ^ j - 1) / (k - 1) - 1 < n then
              (p ⟨(k ^ j - 1) / (k - 1) - 1, h⟩).toReal
            else 0 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := natCast_sub_one (by omega)
  set p₁ : ℝ := (p ⟨0, hn⟩).toReal
  have hp₁_le1 : p₁ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one ⟨0, hn⟩)
  have hp_erase_sum := sum_erase_toReal hn p
  rcases eq_or_lt_of_le hp₁_le1 with hp₁_eq1 | hp₁_lt1
  · have herase_zero : ∀ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp (by linarith)
    have hp_pure : p = PMF.pure ⟨0, hn⟩ := eq_pure_zero_of_erase_zero hn p herase_zero
    have hL0 : optimalOneToOneEmptyLength k p = 0 := by
      rw [hp_pure, optimalOneToOneEmptyLength_def, expectedCodeLength_pure]
      simp [oneToOneEmptyLength_zero hk]
    have hH0 : pmfEntropyBase k p = 0 := by rw [hp_pure, pmfEntropyBase_pure]
    have hslack0 : ∑ j ∈ Finset.Icc 2 (Nat.log k ((k - 1) * n + 1)),
        (if h : (k ^ j - 1) / (k - 1) - 1 < n then
          (p ⟨(k ^ j - 1) / (k - 1) - 1, h⟩).toReal
        else 0) = 0 := by
      rw [slackSum_eq_erase_sum hk hn p]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      split_ifs
      · exact herase_zero i hi
      · rfl
    rw [hL0, blundoUpperTwo_def, hH0, hp₁_eq1, binEntropyBase_one, hslack0]; simp
  · have hrem_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt1
    have hbin_id : pmfEntropyBase k p - p₁ * Real.logb k (1 / p₁) +
          (1 - p₁) * Real.logb k (1 - p₁) =
        pmfEntropyBase k p - binEntropyBase k p₁ := by
      rw [binEntropyBase_eq_logb, one_div, Real.logb_inv]; ring
    have hmul_const : ∀ c : ℝ, (1 - p₁) * c = ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (p i).toReal * c :=
      fun c ↦ by rw [← hp_erase_sum, Finset.sum_mul]
    rw [optimalOneToOneEmptyLength_eq_sum_erase hk hn p, blundoUpperTwo_def, ← hbin_id,
      ← sum_erase_mul_logb_one_div hn k p, hmul_const (Real.logb k (1 - p₁)),
      hmul_const (Real.logb k (2 * ((k : ℝ) - 1))), mul_slackSum_eq_sum_erase hk hn p,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi_mem ↦ ?_
    have hi_ne : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hi_mem).1
    have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi_ne (Fin.ext h0)
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p i)) with hp0 | hp_pos
    · simp [← hp0]
    · have htail := toReal_le_two_mul_one_sub_div_succ_of_antitone hn p hp hi1
      have hmul_tail : (p i).toReal * ((i.1 : ℝ) + 1) ≤ 2 * (1 - p₁) :=
        (le_div_iff₀ (by positivity)).mp htail
      have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ 2 * (1 - p₁) / (p i).toReal := by
        rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ hp_pos]; linarith
      have hprod_le : ((k : ℝ) - 1) * ((i.1 + 1 : ℕ) : ℝ) ≤
          (1 / (p i).toReal) * (1 - p₁) * (2 * ((k : ℝ) - 1)) := by
        calc
          ((k : ℝ) - 1) * ((i.1 + 1 : ℕ) : ℝ)
            ≤ ((k : ℝ) - 1) * (2 * (1 - p₁) / (p i).toReal) :=
              mul_le_mul_of_nonneg_left hi_le hkm1_pos.le
          _ = (1 / (p i).toReal) * (1 - p₁) * (2 * ((k : ℝ) - 1)) := by ring
      have hlog_le : Real.logb k (((k - 1) * (i.1 + 1) : ℕ) : ℝ) ≤
          Real.logb k (1 / (p i).toReal) + Real.logb k (1 - p₁) +
            Real.logb k (2 * ((k : ℝ) - 1)) := by
        rw [Nat.cast_mul, hkm1_cast]
        refine (Real.logb_le_logb_of_le hk1 (by positivity) hprod_le).trans_eq ?_
        rw [Real.logb_mul (mul_pos (one_div_pos.mpr hp_pos) hrem_pos).ne' (by positivity),
          Real.logb_mul (one_div_pos.mpr hp_pos).ne' hrem_pos.ne']
      have hslack_i := emptyLength_le_logb_sub_slack hk i
      have hpt : (oneToOneEmptyLength k i.1 : ℝ) ≤
          Real.logb k (1 / (p i).toReal) + Real.logb k (1 - p₁) +
            Real.logb k (2 * ((k : ℝ) - 1)) - shellSlack k n i := by linarith
      calc
        (p i).toReal * (oneToOneEmptyLength k i.1 : ℝ)
          ≤ (p i).toReal * (Real.logb k (1 / (p i).toReal) + Real.logb k (1 - p₁) +
              Real.logb k (2 * ((k : ℝ) - 1)) - shellSlack k n i) :=
            mul_le_mul_of_nonneg_left hpt hp_pos.le
        _ = (p i).toReal * Real.logb k (1 / (p i).toReal) +
              (p i).toReal * Real.logb k (1 - p₁) +
              (p i).toReal * Real.logb k (2 * ((k : ℝ) - 1)) -
              (p i).toReal * shellSlack k n i := by ring

/-- **Blundo–De Prisco second maximum-mass upper bound**: for `2 ≤ k`, `0 < n`, and an antitone
`p : PMF (Fin n)`, $L_\epsilon(p) \le U_2(k, p_0, H_k(p))$. -/
theorem optimalOneToOneEmptyLength_le_blundoUpperTwo {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength k p ≤
      blundoUpperTwo k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p) := by
  have hΔ : 0 < 1 + Real.logb k (1 - ((k : ℝ) ^ 2)⁻¹) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (one_half_lt_one_add_logb_one_sub_sq_inv hk)
  linarith [optimalOneToOneEmptyLength_le_blundoUpperTwo_sub_slack hk hn p hp,
    mul_nonneg hΔ.le (slackSum_nonneg k n p)]

/-- **Blundo–De Prisco piecewise maximum-mass upper bound**: combines `blundoUpperOne` on
$p_0 \le 1/2$ and `blundoUpperTwo` on $p_0 > 1/2$. -/
theorem optimalOneToOneEmptyLength_le_blundoUpper_piecewise {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal)) :
    optimalOneToOneEmptyLength k p ≤
      if (p ⟨0, hn⟩).toReal ≤ 1 / 2 then
        blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p)
      else
        blundoUpperTwo k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p) := by
  split_ifs
  · exact optimalOneToOneEmptyLength_le_blundoUpperOne hk hn p hp
  · exact optimalOneToOneEmptyLength_le_blundoUpperTwo hk hn p hp

end BlundoUpper

/-! ### Alon–Orlitsky auxiliary lemma and entropic lower bound -/

section AlonOrlitsky

private def geomSumAux (k L : ℕ) : ℕ :=
  ∑ l ∈ Finset.range L, k ^ l

private lemma mul_geomSumAux (k L : ℕ) (hk : 1 ≤ k) :
    (k - 1) * geomSumAux k L = k ^ L - 1 := by
  induction L with
  | zero => simp [geomSumAux]
  | succ L ih =>
    rw [geomSumAux, Finset.sum_range_succ, ← geomSumAux, mul_add, ih]
    have hpow1 : 1 ≤ k ^ L := Nat.one_le_pow L k hk
    have hpow2 : k ^ L ≤ k * k ^ L := Nat.le_mul_of_pos_left _ hk
    rw [show (k - 1) * k ^ L = k * k ^ L - k ^ L by rw [Nat.sub_mul, one_mul], pow_succ']
    omega

private lemma oneToOneEmptyLength_eq_iff {k m l : ℕ} (hk : 2 ≤ k) :
    oneToOneEmptyLength k m = l ↔ geomSumAux k l ≤ m ∧ m < geomSumAux k (l + 1) := by
  have h1 : (k - 1) * geomSumAux k l = k ^ l - 1 := mul_geomSumAux k l (by omega)
  have h2 : (k - 1) * geomSumAux k (l + 1) = k ^ (l + 1) - 1 :=
    mul_geomSumAux k (l + 1) (by omega)
  have hp1 : 1 ≤ k ^ l := Nat.one_le_pow l k (by omega)
  have hp2 : 1 ≤ k ^ (l + 1) := Nat.one_le_pow (l + 1) k (by omega)
  have hm1 : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := Nat.mul_add_one (k - 1) m
  constructor
  · intro heq
    have hle := pow_oneToOneEmptyLength_le hk m
    have hlt := lt_pow_oneToOneEmptyLength_succ hk m
    rw [heq] at hle hlt
    exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (show (k - 1) * geomSumAux k l <
        (k - 1) * (m + 1) by omega)),
      Nat.lt_of_mul_lt_mul_left (show (k - 1) * m < (k - 1) * geomSumAux k (l + 1) by omega)⟩
  · rintro ⟨hle, hlt⟩
    have hmul1 : (k - 1) * geomSumAux k l ≤ (k - 1) * m := Nat.mul_le_mul_left (k - 1) hle
    have hmul2 : (k - 1) * (m + 1) ≤ (k - 1) * geomSumAux k (l + 1) :=
      Nat.mul_le_mul_left (k - 1) (by omega)
    rw [oneToOneEmptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

private lemma card_fiber_oneToOneEmptyLength {k n l : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l).card =
      min n (geomSumAux k (l + 1)) - geomSumAux k l := by
  have hmap : (Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l).map
      Fin.valEmbedding = Finset.Ico (geomSumAux k l) (min n (geomSumAux k (l + 1))) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico, lt_min_iff]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ ⟨(oneToOneEmptyLength_eq_iff hk).mp hi |>.1, i.2,
        (oneToOneEmptyLength_eq_iff hk).mp hi |>.2⟩,
      fun ⟨h1, hxn, h2⟩ ↦ ⟨⟨x, hxn⟩, (oneToOneEmptyLength_eq_iff hk).mpr ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]

private lemma convexOn_rpow_neg {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (-α)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  have hcomb_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy_pos
    · linarith [mul_pos ha_pos hx_pos, mul_nonneg hb hy_pos.le]
  have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) :=
    strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hmul : -α * Real.log (a * x + b * y) ≤ a * (-α * Real.log x) + b * (-α * Real.log y) := by
    nlinarith
  calc
    (a * x + b * y) ^ (-α)
      = Real.exp (-α * Real.log (a * x + b * y)) := by
          rw [Real.rpow_def_of_pos hcomb_pos, mul_comm]
    _ ≤ Real.exp (a * (-α * Real.log x) + b * (-α * Real.log y)) :=
          Real.exp_le_exp.mpr hmul
    _ ≤ a * Real.exp (-α * Real.log x) + b * Real.exp (-α * Real.log y) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = a * x ^ (-α) + b * y ^ (-α) := by
          rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hy_pos,
            mul_comm (Real.log x), mul_comm (Real.log y)]

/-- **Alon–Orlitsky shifted Kraft sum bound**: for `2 ≤ k`, `1 ≤ n`, and `0 < α`,
$\sum_{i=0}^{n-1} k^{-(1+\alpha)\ell_i^\epsilon - \alpha} \le
(1 - (kn)^{-\alpha}) / (k^\alpha - 1)$. -/
lemma sum_rpow_neg_one_add_mul_sub_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) :
    ∑ i : Fin n, (k : ℝ) ^ (-(1 + α) * (oneToOneEmptyLength k i.1 : ℝ) - α) ≤
      (1 - ((k * n : ℝ) ^ (-α))) / ((k : ℝ) ^ α - 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < k := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hdenom_pos : 0 < (k : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hk1 hα)
  set M := oneToOneEmptyLength k (n - 1)
  rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
  · have hn1 : n = 1 := by
      have hlt := lt_pow_oneToOneEmptyLength_succ hk (n - 1)
      rw [Nat.sub_add_cancel hn] at hlt
      have hlt' : (k - 1) * n < k := by simpa [M, hM0] using hlt
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rfl
      · have hmul : (k - 1) * 2 ≤ (k - 1) * n := Nat.mul_le_mul_left (k - 1) hn2
        omega
    subst hn1
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, oneToOneEmptyLength_zero hk, CharP.cast_eq_zero, mul_zero, zero_sub,
      Nat.cast_one, mul_one, le_div_iff₀ hdenom_pos]
    have hmul : (k : ℝ) ^ (-α) * ((k : ℝ) ^ α - 1) = 1 - (k : ℝ) ^ (-α) := by
      rw [mul_sub, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  · have hM_bounds := (oneToOneEmptyLength_eq_iff hk (m := n - 1) (l := M)).mp rfl
    have hgeom_lt_n : geomSumAux k M < n := by omega
    have hn_le_geom : n ≤ geomSumAux k (M + 1) := by omega
    have hpart : (Finset.univ : Finset (Fin n)) =
        (Finset.range (M + 1)).biUnion
          (fun l ↦ Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨oneToOneEmptyLength k i.1,
        Nat.lt_succ_of_le (oneToOneEmptyLength_mono hk (by omega)), rfl⟩
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range (M + 1))
        (fun l ↦ Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l) := by
      intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    let g : ℕ → ℝ := fun l ↦ (k : ℝ) ^ (-(1 + α) * (l : ℝ) - α)
    have hsum_part : ∑ i : Fin n, g (oneToOneEmptyLength k i.1) =
        ∑ l ∈ Finset.range (M + 1),
          ((Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l).card : ℝ) * g l := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l),
            g (oneToOneEmptyLength k i.1) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l), g l :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [show (∑ i : Fin n, (k : ℝ) ^ (-(1 + α) * (oneToOneEmptyLength k i.1 : ℝ) - α)) =
        ∑ i : Fin n, g (oneToOneEmptyLength k i.1) from rfl, hsum_part, Finset.sum_range_succ]
    have hgeom_mono : Monotone (geomSumAux k) := fun a b hab ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ Nat.zero_le _
    have hlow_sum : ∑ l ∈ Finset.range M,
          ((Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l).card : ℝ) * g l =
        (1 - (k : ℝ) ^ (-α * (M : ℝ))) / ((k : ℝ) ^ α - 1) := by
      have hterm : ∀ l ∈ Finset.range M,
          ((Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = l).card : ℝ) * g l =
            ((k : ℝ) ^ (-α)) * ((k : ℝ) ^ (-α)) ^ l := fun l hl ↦ by
        have hlM : l + 1 ≤ M := Finset.mem_range.mp hl
        have hmin : min n (geomSumAux k (l + 1)) = geomSumAux k (l + 1) :=
          min_eq_right ((hgeom_mono hlM).trans hgeom_lt_n.le)
        have hstep : geomSumAux k (l + 1) = geomSumAux k l + k ^ l := by
          simp [geomSumAux, Finset.sum_range_succ]
        rw [card_fiber_oneToOneEmptyLength hk, hmin, hstep, Nat.add_sub_cancel_left]
        dsimp only [g]
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_add hk_pos,
          ← Real.rpow_natCast ((k : ℝ) ^ (-α)) l, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_add hk_pos]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hq_ne1 : (k : ℝ) ^ (-α) ≠ 1 := by
        intro heq
        have h1 : (k : ℝ) ^ α = 1 := by
          rw [← neg_neg α, Real.rpow_neg hk_pos.le, heq, inv_one]
        linarith [Real.one_lt_rpow hk1 hα]
      rw [geom_sum_eq hq_ne1, ← Real.rpow_natCast ((k : ℝ) ^ (-α)) M,
        ← Real.rpow_mul hk_pos.le, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hcancel : (k : ℝ) ^ (-α) * ((k : ℝ) ^ α - 1) = 1 - (k : ℝ) ^ (-α) := by
        rw [mul_sub, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      rw [eq_div_iff hdenom_pos.ne']
      calc
        (k : ℝ) ^ (-α) * ((1 - (k : ℝ) ^ (-α * (M : ℝ))) / (1 - (k : ℝ) ^ (-α))) *
            ((k : ℝ) ^ α - 1)
          = ((k : ℝ) ^ (-α) * ((k : ℝ) ^ α - 1)) *
              ((1 - (k : ℝ) ^ (-α * (M : ℝ))) / (1 - (k : ℝ) ^ (-α))) := by ring
        _ = 1 - (k : ℝ) ^ (-α * (M : ℝ)) := by
              rw [hcancel, mul_div_cancel₀ _ (sub_ne_zero.mpr hq_ne1.symm)]
    set r : ℕ := n - geomSumAux k M
    have hr_le : r ≤ k ^ M := by
      have hstep : geomSumAux k (M + 1) = geomSumAux k M + k ^ M := by
        simp [geomSumAux, Finset.sum_range_succ]
      omega
    have hcard_M : ((Finset.univ.filter fun i : Fin n ↦ oneToOneEmptyLength k i.1 = M).card : ℝ) *
        g M = (r : ℝ) * (k : ℝ) ^ (-(1 + α) * (M : ℝ) - α) := by
      rw [card_fiber_oneToOneEmptyLength hk, min_eq_left hn_le_geom]
    rw [hlow_sum, hcard_M, le_div_iff₀ hdenom_pos]
    let t : ℝ := (r : ℝ) / (k : ℝ) ^ M
    have hkM_pos : (0 : ℝ) < (k : ℝ) ^ M := by positivity
    have ht_pos : 0 < t := div_pos (by exact_mod_cast (by omega : 0 < r)) hkM_pos
    have ht_le1 : t ≤ 1 := (div_le_one hkM_pos).mpr (by exact_mod_cast hr_le)
    have hr_eq : (r : ℝ) = t * (k : ℝ) ^ M := (div_mul_cancel₀ _ hkM_pos.ne').symm
    have hgeom_ge : k ^ (M - 1) ≤ geomSumAux k M := by
      simpa [geomSumAux] using Finset.single_le_sum (f := fun l ↦ k ^ l)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : M - 1 < M))
    have hn_ge_real : (k : ℝ) ^ (M - 1) + (r : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show k ^ (M - 1) + r ≤ n by omega)
    have hkn_ge : (k : ℝ) ^ M * (1 + (k : ℝ) * t) ≤ (k : ℝ) * (n : ℝ) := by
      have hk_pow : (k : ℝ) * (k : ℝ) ^ (M - 1) = (k : ℝ) ^ M := by
        rw [← pow_succ', Nat.sub_add_cancel hM_pos]
      calc
        (k : ℝ) ^ M * (1 + (k : ℝ) * t)
          = (k : ℝ) * ((k : ℝ) ^ (M - 1) + (r : ℝ)) := by rw [hr_eq, ← hk_pow]; ring
        _ ≤ (k : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_real hk_pos.le
    have hbase_pos : 0 < (k : ℝ) ^ M * (1 + (k : ℝ) * t) := by positivity
    have hkn_rpow : ((k * n : ℝ)) ^ (-α) ≤
        (k : ℝ) ^ (-α * (M : ℝ)) * (1 + (k : ℝ) * t) ^ (-α) := by
      have hanti : ((k : ℝ) * (n : ℝ)) ^ (-α) ≤ ((k : ℝ) ^ M * (1 + (k : ℝ) * t)) ^ (-α) := by
        rw [Real.rpow_neg (mul_nonneg hk_pos.le (Nat.cast_nonneg n)), Real.rpow_neg hbase_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos α)
          (Real.rpow_le_rpow hbase_pos.le hkn_ge hα.le)
      refine hanti.trans_eq ?_
      rw [Real.mul_rpow hkM_pos.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hk_pos.le]
      ring_nf
    have hconv : (1 + (k : ℝ) * t) ^ (-α) ≤ 1 - t + t * (1 + (k : ℝ)) ^ (-α) := by
      have hc := (convexOn_rpow_neg hα).2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
        (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + (k : ℝ)))
        (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
      simp only [smul_eq_mul, Real.one_rpow, mul_one] at hc
      have hcomb : 1 - t + t * (1 + (k : ℝ)) = 1 + (k : ℝ) * t := by ring
      rwa [hcomb] at hc
    have hmono_k : (1 + (k : ℝ)) ^ (-α) ≤ (k : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos α)
        (Real.rpow_le_rpow hk_pos.le (by linarith) hα.le)
    have hkn_final : ((k * n : ℝ)) ^ (-α) ≤
        (k : ℝ) ^ (-α * (M : ℝ)) * (1 - t + t * (k : ℝ) ^ (-α)) :=
      hkn_rpow.trans (mul_le_mul_of_nonneg_left (hconv.trans (by nlinarith))
        (Real.rpow_pos_of_pos hk_pos _).le)
    have hr_term : (r : ℝ) * (k : ℝ) ^ (-(1 + α) * (M : ℝ) - α) =
        t * (k : ℝ) ^ (-α * (M : ℝ)) * (k : ℝ) ^ (-α) := by
      rw [hr_eq, ← Real.rpow_natCast (k : ℝ) M, mul_assoc, ← Real.rpow_add hk_pos,
        show (M : ℝ) + (-(1 + α) * (M : ℝ) - α) = -α * (M : ℝ) + -α by ring,
        Real.rpow_add hk_pos]
      ring
    have hid_alg : ((1 - (k : ℝ) ^ (-α * (M : ℝ))) / ((k : ℝ) ^ α - 1) +
          t * (k : ℝ) ^ (-α * (M : ℝ)) * (k : ℝ) ^ (-α)) * ((k : ℝ) ^ α - 1) =
        1 - (k : ℝ) ^ (-α * (M : ℝ)) * (1 - t + t * (k : ℝ) ^ (-α)) := by
      rw [add_mul, div_mul_cancel₀ _ hdenom_pos.ne']
      have hka_cancel : (k : ℝ) ^ (-α) * (k : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      calc
        1 - (k : ℝ) ^ (-α * (M : ℝ)) +
            t * (k : ℝ) ^ (-α * (M : ℝ)) * (k : ℝ) ^ (-α) * ((k : ℝ) ^ α - 1)
          = 1 - (k : ℝ) ^ (-α * (M : ℝ)) +
              t * (k : ℝ) ^ (-α * (M : ℝ)) * ((k : ℝ) ^ (-α) * (k : ℝ) ^ α - (k : ℝ) ^ (-α)) := by
              ring
        _ = 1 - (k : ℝ) ^ (-α * (M : ℝ)) * (1 - t + t * (k : ℝ) ^ (-α)) := by
              rw [hka_cancel]; ring
    rw [hr_term, hid_alg]; linarith

/-- Strict Alon–Orlitsky shifted Kraft sum bound: for `2 ≤ k`, `1 ≤ n`, and `0 < α`,
$\sum_{i=0}^{n-1} k^{-(1+\alpha)\ell_i^\epsilon - \alpha} < 1 / (k^\alpha - 1)$. -/
lemma sum_rpow_neg_one_add_mul_sub_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) :
    ∑ i : Fin n, (k : ℝ) ^ (-(1 + α) * (oneToOneEmptyLength k i.1 : ℝ) - α) <
      1 / ((k : ℝ) ^ α - 1) := by
  refine (sum_rpow_neg_one_add_mul_sub_le hk hn hα).trans_lt ?_
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hdenom_pos : 0 < (k : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hk1 hα)
  have hkn_pos : 0 < ((k * n : ℝ) ^ (-α)) :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < n))) _
  exact div_lt_div_of_pos_right (by linarith) hdenom_pos

/-- Monotonicity of $z \mapsto z \log_k(1 + 1/z)$ on $(0, \infty)$ for `2 ≤ k`. -/
lemma strictMonoOn_mul_logb_one_add_one_div {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (fun z : ℝ ↦ z * Real.logb k (1 + 1 / z)) (Set.Ioi 0) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  let f : ℝ → ℝ := fun z ↦ z * Real.log (1 + z⁻¹)
  let f' : ℝ → ℝ := fun z ↦ 1 * Real.log (1 + z⁻¹) + z * ((1 + z⁻¹)⁻¹ * (-(z ^ 2)⁻¹))
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (f' := f') ?_ ?_ ?_
    · refine continuousOn_id.mul (Real.continuousOn_log.comp ?_ ?_)
      · exact continuousOn_const.add (continuousOn_inv₀.mono fun z hz ↦ ne_of_gt hz)
      · exact fun z hz ↦ ne_of_gt (by have : 0 < z := hz; positivity)
    · intro z hz
      rw [interior_Ioi] at hz
      have hz_pos : 0 < z := hz
      have harg_pos : 0 < 1 + z⁻¹ := by positivity
      have hd1 : HasDerivAt (fun w : ℝ ↦ 1 + w⁻¹) (-(z ^ 2)⁻¹) z := by
        simpa using (hasDerivAt_inv hz_pos.ne').const_add (1 : ℝ)
      exact ((hasDerivAt_id z).mul
        ((Real.hasDerivAt_log harg_pos.ne').comp z hd1)).hasDerivWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      have hz_pos : 0 < z := hz
      have hdiv_ne1 : z / (z + 1) ≠ 1 := fun heq ↦ by
        have := (div_eq_one_iff_eq (by linarith)).mp heq; linarith
      have hlog_lt := Real.log_lt_sub_one_of_pos (by positivity : 0 < z / (z + 1)) hdiv_ne1
      have hinv_eq : (1 + z⁻¹)⁻¹ = z / (z + 1) := by
        field_simp [hz_pos.ne', (show z + 1 ≠ 0 by linarith)]
      have hlog_gt : 1 / (z + 1) < Real.log (1 + z⁻¹) := by
        have h1 : -Real.log (1 + z⁻¹) < z / (z + 1) - 1 := by rwa [← Real.log_inv, hinv_eq]
        have h2 : z / (z + 1) - 1 = -(1 / (z + 1)) := by
          field_simp [show z + 1 ≠ 0 by linarith]; ring
        linarith
      have halg : f' z = Real.log (1 + z⁻¹) - 1 / (z + 1) := by
        dsimp only [f']; field_simp [hz_pos.ne', (show z + 1 ≠ 0 by linarith)]; ring
      linarith
  intro x hx y hy hxy
  have h1 : x * Real.log (1 + 1 / x) < y * Real.log (1 + 1 / y) := by
    simpa [f, one_div] using hf_mono hx hy hxy
  simpa only [Real.logb, mul_div_assoc] using div_lt_div_of_pos_right h1 (Real.log_pos hk1)

/-- Alon–Orlitsky entropic lower bound function
$\Phi_k(W, H) = H - W \log_k(1 + 1/W) - \log_k(W + 1)$. -/
@[expose] noncomputable def alonOrlitskyLower (k : ℕ) (W H : ℝ) : ℝ :=
  H - W * Real.logb k (1 + 1 / W) - Real.logb k (W + 1)

/-- Definitional unfolding of `alonOrlitskyLower`. -/
lemma alonOrlitskyLower_def (k : ℕ) (W H : ℝ) :
    alonOrlitskyLower k W H = H - W * Real.logb k (1 + 1 / W) - Real.logb k (W + 1) := rfl

/-- For fixed `2 ≤ k` and `H : ℝ`, `alonOrlitskyLower k W H` is strictly decreasing in `W > 0`. -/
lemma strictAntiOn_alonOrlitskyLower {k : ℕ} (hk : 2 ≤ k) (H : ℝ) :
    StrictAntiOn (fun W : ℝ ↦ alonOrlitskyLower k W H) (Set.Ioi 0) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have h1 := strictMonoOn_mul_logb_one_add_one_div hk hx hy hxy
  have h2 := Real.logb_lt_logb hk1 (by linarith : (0 : ℝ) < x + 1) (by linarith : x + 1 < y + 1)
  simp only [alonOrlitskyLower_def]; linarith

/-- **Alon–Orlitsky self-bounding inequality**: whenever $L_\epsilon(p) > 0$ and `2 ≤ k`,
$L_\epsilon(p) > \Phi_k(L_\epsilon(p), H_k(p))$. -/
theorem alonOrlitskyLower_self_lt {k n : ℕ} (hk : 2 ≤ k) (p : PMF (Fin n))
    (hL : 0 < optimalOneToOneEmptyLength k p) :
    alonOrlitskyLower k (optimalOneToOneEmptyLength k p) (pmfEntropyBase k p) <
      optimalOneToOneEmptyLength k p := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlogk_pos : 0 < Real.log k := Real.log_pos hk1
  obtain ⟨i₀, _⟩ := p.support_nonempty
  have hn : 1 ≤ n := by have := i₀.2; omega
  set L : ℝ := optimalOneToOneEmptyLength k p
  let ℓ : Fin n → ℕ := fun i ↦ oneToOneEmptyLength k i.1
  let α : ℝ := Real.logb k (1 + 1 / L)
  have hα_pos : 0 < α := Real.logb_pos hk1 (by linarith [one_div_pos.mpr hL])
  have hka : (k : ℝ) ^ α = 1 + 1 / L := Real.rpow_logb hk_pos hk1.ne' (by positivity)
  have hka_sub : (k : ℝ) ^ α - 1 = 1 / L := by linarith
  let w : Fin n → ℝ := fun i ↦ (k : ℝ) ^ (-(1 + α) * (ℓ i : ℝ))
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i ↦ Real.rpow_pos_of_pos hk_pos _
  let Z : ℝ := ∑ i : Fin n, w i
  have hZ_pos : 0 < Z :=
    (hw_pos i₀).trans_le (Finset.single_le_sum (fun i _ ↦ (hw_pos i).le) (Finset.mem_univ i₀))
  have hZ_lt : Z < L + 1 := by
    have hZ_eq : Z = (k : ℝ) ^ α *
        ∑ i : Fin n, (k : ℝ) ^ (-(1 + α) * (oneToOneEmptyLength k i.1 : ℝ) - α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w, ℓ]; rw [← Real.rpow_add hk_pos]; congr 1; ring
    rw [hZ_eq]
    refine (mul_lt_mul_of_pos_left (sum_rpow_neg_one_add_mul_sub_lt hk hn hα_pos)
      (Real.rpow_pos_of_pos hk_pos α)).trans_eq ?_
    rw [hka_sub, hka]; field_simp [hL.ne']
  let q : Fin n → ℝ := fun i ↦ w i / Z
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i ↦ div_pos (hw_pos i) hZ_pos
  have hq_sum : ∑ i : Fin n, q i = 1 := by
    simp only [q, ← Finset.sum_div, Z, div_self hZ_pos.ne']
  have hterm : ∀ i : Fin n, q i * klFun ((p i).toReal / q i) =
      (p i).toReal * ((1 + α) * (ℓ i : ℝ) * Real.log k + Real.log Z) -
        Real.negMulLog (p i).toReal + q i - (p i).toReal := fun i ↦ by
    by_cases hpi : (p i).toReal = 0
    · simp [klFun_apply, hpi]
    · have hpi_pos : 0 < (p i).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpi)
      have hlog_q : Real.log (q i) = -(1 + α) * (ℓ i : ℝ) * Real.log k - Real.log Z := by
        rw [show q i = w i / Z from rfl, Real.log_div (hw_pos i).ne' hZ_pos.ne']
        simp only [w, Real.log_rpow hk_pos]
      rw [klFun_apply, Real.negMulLog_def, Real.log_div hpi_pos.ne' (hq_pos i).ne', hlog_q]
      field_simp [(hq_pos i).ne']; ring
  have hkl_nn : 0 ≤ ∑ i : Fin n, q i * klFun ((p i).toReal / q i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq_pos i).le
      (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (hq_pos i).le))
  have hsum_kl : ∑ i : Fin n, q i * klFun ((p i).toReal / q i) =
      Real.log k * ((1 + α) * L - pmfEntropyBase k p) + Real.log Z := by
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [p.sum_toReal_eq_one, hq_sum, pmfEntropyBase_def, mul_sub, mul_div_cancel₀ _ hlogk_pos.ne']
    have hL_eq : ∑ i : Fin n, (p i).toReal * ((1 + α) * (ℓ i : ℝ) * Real.log k) =
        Real.log k * ((1 + α) * L) := by
      rw [show L = ∑ i : Fin n, (p i).toReal * (ℓ i : ℝ) from rfl, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL_eq]; ring
  have hdiv_nn : 0 ≤ (1 + α) * L - pmfEntropyBase k p + Real.logb k Z := by
    have h1 : 0 ≤ Real.log k * ((1 + α) * L - pmfEntropyBase k p) + Real.log Z := by linarith
    have h2 : (Real.log k * ((1 + α) * L - pmfEntropyBase k p) + Real.log Z) / Real.log k =
        (1 + α) * L - pmfEntropyBase k p + Real.logb k Z := by
      rw [add_div, mul_div_cancel_left₀ _ hlogk_pos.ne', Real.logb]
    rw [← h2]; exact div_nonneg h1 hlogk_pos.le
  have hlogZ_lt := Real.logb_lt_logb hk1 hZ_pos hZ_lt
  rw [alonOrlitskyLower_def]
  change pmfEntropyBase k p - L * α - Real.logb k (L + 1) < L
  linarith

/-- **Alon–Orlitsky $k$-ary lower bound**: for `2 ≤ k`, `0 < n`, an antitone `p : PMF (Fin n)`,
and either `3 ≤ k` or $p_0 < 1$,
$L_\epsilon(p) > \Phi_k(H_k(p) + \log_k(k - 1), H_k(p))$. -/
theorem alonOrlitskyLower_lt_optimalOneToOneEmptyLength {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal))
    (hk3 : 3 ≤ k ∨ (p ⟨0, hn⟩).toReal < 1) :
    alonOrlitskyLower k (pmfEntropyBase k p + Real.logb k (k - 1)) (pmfEntropyBase k p) <
      optimalOneToOneEmptyLength k p := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  set W : ℝ := pmfEntropyBase k p + Real.logb k (k - 1)
  have hW_pos : 0 < W := by
    rcases hk3 with hk3 | hp0
    · have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith [pmfEntropyBase_nonneg k p, Real.logb_pos hk1 (by linarith : (1 : ℝ) < (k : ℝ) - 1)]
    · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [pmfEntropyBase_pos_of_antitone hk hn p hp hp0,
        Real.logb_nonneg hk1 (by linarith : (1 : ℝ) ≤ (k : ℝ) - 1)]
  rcases eq_or_lt_of_le (optimalOneToOneEmptyLength_nonneg k p) with hL0 | hL_pos
  · have hL0' : optimalOneToOneEmptyLength k p = 0 := hL0.symm
    have hp_pure : p = PMF.pure ⟨0, hn⟩ := by
      have hsum0 : ∑ i : Fin n, (p i).toReal * (oneToOneEmptyLength k i.1 : ℝ) = 0 := by
        simpa [optimalOneToOneEmptyLength_def, expectedCodeLength_def] using hL0'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)).mp hsum0
      refine eq_pure_zero_of_erase_zero hn p fun j hj ↦ ?_
      have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hlen1 := one_le_oneToOneEmptyLength_of_pos hk hj1
      have hlen_ne : (oneToOneEmptyLength k j.1 : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : oneToOneEmptyLength k j.1 ≠ 0)
      exact (mul_eq_zero.mp (hall0 j (Finset.mem_univ j))).resolve_right hlen_ne
    have hH0 : pmfEntropyBase k p = 0 := by rw [hp_pure, pmfEntropyBase_pure]
    have h1 := mul_pos hW_pos
      (Real.logb_pos hk1 (by linarith [one_div_pos.mpr hW_pos] : (1 : ℝ) < 1 + 1 / W))
    have h2 := Real.logb_pos hk1 (by linarith : (1 : ℝ) < W + 1)
    rw [hL0', alonOrlitskyLower_def, hH0]; dsimp only [W] at h1 h2; linarith
  · have hwyner : optimalOneToOneEmptyLength k p ≤ W :=
      optimalOneToOneEmptyLength_le_pmfEntropyBase_add_logb hk p hp
    exact ((strictAntiOn_alonOrlitskyLower hk (pmfEntropyBase k p)).antitoneOn
      (Set.mem_Ioi.mpr hL_pos) (Set.mem_Ioi.mpr hW_pos) hwyner).trans_lt
      (alonOrlitskyLower_self_lt hk p hL_pos)

end AlonOrlitsky

/-! ### Blundo–De Prisco maximum-mass lower bounds -/

section BlundoLower

/-- **Linear maximum-mass lower bound**: for `2 ≤ k`, `0 < n`, and any `p : PMF (Fin n)`,
$1 - p_0 \le L_\epsilon(p)$. -/
theorem one_sub_le_optimalOneToOneEmptyLength {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) :
    1 - (p ⟨0, hn⟩).toReal ≤ optimalOneToOneEmptyLength k p := by
  rw [← sum_erase_toReal hn p, optimalOneToOneEmptyLength_eq_sum_erase hk hn p]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
  have hlen_real : (1 : ℝ) ≤ (oneToOneEmptyLength k i.1 : ℝ) := by
    exact_mod_cast one_le_oneToOneEmptyLength_of_pos hk hi1
  simpa using mul_le_mul_of_nonneg_left hlen_real (ENNReal.toReal_nonneg (a := p i))

/-- **Blundo–De Prisco maximum-mass lower bound (Case 1, strict entropic form)**:
for `2 ≤ k`, `0 < n`, an antitone `p : PMF (Fin n)`, and $p_0 \le 1/2$,
$\Phi_k(U_1(k, p_0, H_k(p)), H_k(p)) < L_\epsilon(p)$. -/
theorem alonOrlitskyLower_blundoUpperOne_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal))
    (hp0 : (p ⟨0, hn⟩).toReal ≤ 1 / 2) :
    alonOrlitskyLower k (blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
        (pmfEntropyBase k p) <
      optimalOneToOneEmptyLength k p := by
  have hlin := one_sub_le_optimalOneToOneEmptyLength hk hn p
  have hL_pos : 0 < optimalOneToOneEmptyLength k p := by linarith
  have hU1 := optimalOneToOneEmptyLength_le_blundoUpperOne hk hn p hp
  exact ((strictAntiOn_alonOrlitskyLower hk (pmfEntropyBase k p)).antitoneOn
    (Set.mem_Ioi.mpr hL_pos) (Set.mem_Ioi.mpr (hL_pos.trans_le hU1)) hU1).trans_lt
    (alonOrlitskyLower_self_lt hk p hL_pos)

/-- **Blundo–De Prisco maximum-mass lower bound (Case 1, combined maximum form)**:
for `2 ≤ k`, `0 < n`, an antitone `p : PMF (Fin n)`, and $p_0 \le 1/2$,
$\max(1 - p_0, \Phi_k(U_1(k, p_0, H_k(p)), H_k(p))) \le L_\epsilon(p)$. -/
theorem max_one_sub_alonOrlitskyLower_blundoUpperOne_le {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal))
    (hp0 : (p ⟨0, hn⟩).toReal ≤ 1 / 2) :
    max (1 - (p ⟨0, hn⟩).toReal)
        (alonOrlitskyLower k (blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
          (pmfEntropyBase k p)) ≤
      optimalOneToOneEmptyLength k p :=
  max_le (one_sub_le_optimalOneToOneEmptyLength hk hn p)
    (alonOrlitskyLower_blundoUpperOne_lt hk hn p hp hp0).le

/-- **Blundo–De Prisco maximum-mass lower bound (Case 2, strict entropic form)**:
for `2 ≤ k`, `0 < n`, an antitone `p : PMF (Fin n)`, and $1/2 < p_0 < 1$,
$\Phi_k(U_2(k, p_0, H_k(p)), H_k(p)) < L_\epsilon(p)$. -/
theorem alonOrlitskyLower_blundoUpperTwo_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal))
    (hp0 : 1 / 2 < (p ⟨0, hn⟩).toReal ∧ (p ⟨0, hn⟩).toReal < 1) :
    alonOrlitskyLower k (blundoUpperTwo k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
        (pmfEntropyBase k p) <
      optimalOneToOneEmptyLength k p := by
  have hlin := one_sub_le_optimalOneToOneEmptyLength hk hn p
  have hL_pos : 0 < optimalOneToOneEmptyLength k p := by linarith [hp0.2]
  have hU2 := optimalOneToOneEmptyLength_le_blundoUpperTwo hk hn p hp
  exact ((strictAntiOn_alonOrlitskyLower hk (pmfEntropyBase k p)).antitoneOn
    (Set.mem_Ioi.mpr hL_pos) (Set.mem_Ioi.mpr (hL_pos.trans_le hU2)) hU2).trans_lt
    (alonOrlitskyLower_self_lt hk p hL_pos)

/-- **Blundo–De Prisco maximum-mass lower bound (Case 2, combined maximum form)**:
for `2 ≤ k`, `0 < n`, an antitone `p : PMF (Fin n)`, and $1/2 < p_0 < 1$,
$\max(1 - p_0, \Phi_k(U_2(k, p_0, H_k(p)), H_k(p))) \le L_\epsilon(p)$. -/
theorem max_one_sub_alonOrlitskyLower_blundoUpperTwo_le {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal))
    (hp0 : 1 / 2 < (p ⟨0, hn⟩).toReal ∧ (p ⟨0, hn⟩).toReal < 1) :
    max (1 - (p ⟨0, hn⟩).toReal)
        (alonOrlitskyLower k (blundoUpperTwo k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
          (pmfEntropyBase k p)) ≤
      optimalOneToOneEmptyLength k p :=
  max_le (one_sub_le_optimalOneToOneEmptyLength hk hn p)
    (alonOrlitskyLower_blundoUpperTwo_lt hk hn p hp hp0).le

end BlundoLower

/-! ### Boundary behavior, tightness, and comparison of bounds -/

section SharpnessAndComparison

/-- **Degenerate boundary witness**: at `k = 2` and `p = PMF.pure (0 : Fin 2)`,
$L_\epsilon(p) = 0$, $H_2(p) + \log_2(2 - 1) = 0$, $U_2(2, p_0, H_2(p)) = 0$, and
$\Phi_2(H_2(p) + \log_2(2 - 1), H_2(p)) = 0$. -/
theorem boundary_pure_two_eq_zero :
    optimalOneToOneEmptyLength 2 (PMF.pure (0 : Fin 2)) = 0 ∧
    pmfEntropyBase 2 (PMF.pure (0 : Fin 2)) + Real.logb 2 ((2 : ℕ) - 1) = 0 ∧
    blundoUpperTwo 2 (PMF.pure (0 : Fin 2) 0).toReal
      (pmfEntropyBase 2 (PMF.pure (0 : Fin 2))) = 0 ∧
    alonOrlitskyLower 2
      (pmfEntropyBase 2 (PMF.pure (0 : Fin 2)) + Real.logb 2 ((2 : ℕ) - 1))
      (pmfEntropyBase 2 (PMF.pure (0 : Fin 2))) = 0 := by
  have hk2 : 2 ≤ 2 := le_rfl
  have hL : optimalOneToOneEmptyLength 2 (PMF.pure (0 : Fin 2)) = 0 := by
    rw [optimalOneToOneEmptyLength_def, expectedCodeLength_pure]
    simp [oneToOneEmptyLength_zero hk2]
  have hH : pmfEntropyBase 2 (PMF.pure (0 : Fin 2)) = 0 := pmfEntropyBase_pure 2 0
  have hlog : Real.logb 2 ((2 : ℕ) - 1) = 0 := by norm_num
  have hp0 : (PMF.pure (0 : Fin 2) 0).toReal = 1 := by simp
  refine ⟨hL, by rw [hH, hlog, add_zero], ?_, ?_⟩
  · rw [blundoUpperTwo_def, hH, hp0, binEntropyBase_one]; simp
  · rw [alonOrlitskyLower_def, hH, hlog]; simp

/-- **Exact attainment for binary two-symbol sources**: for every `p : PMF (Fin 2)`,
both $L_\epsilon(p) \le U_2(2, p_0, H_2(p))$ and $L_\epsilon(p) \ge 1 - p_0$ hold with exact
equality $L_\epsilon(p) = 1 - p_0 = U_2(2, p_0, H_2(p))$. -/
theorem optimalOneToOneEmptyLength_fin_two_eq_blundoUpperTwo (p : PMF (Fin 2)) :
    optimalOneToOneEmptyLength 2 p = 1 - (p 0).toReal ∧
    1 - (p 0).toReal = blundoUpperTwo 2 (p 0).toReal (pmfEntropyBase 2 p) := by
  have hsum : (p 0).toReal + (p 1).toReal = 1 := by
    have h := p.sum_toReal_eq_one; rwa [Fin.sum_univ_two] at h
  have hp1 : (p 1).toReal = 1 - (p 0).toReal := by linarith
  have hlen0 : oneToOneEmptyLength 2 0 = 0 := oneToOneEmptyLength_zero (by norm_num)
  have hlen1 : oneToOneEmptyLength 2 1 = 1 := by
    rw [oneToOneEmptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hL : optimalOneToOneEmptyLength 2 p = 1 - (p 0).toReal := by
    rw [optimalOneToOneEmptyLength_def, expectedCodeLength_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hlen0, hlen1, hp1]; ring
  have hH : pmfEntropyBase 2 p = binEntropyBase 2 (p 0).toReal := by
    rw [pmfEntropyBase_def, binEntropyBase_def, Fin.sum_univ_two, hp1,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hlog2 : Real.logb (2 : ℕ) (2 * ((2 : ℕ) - 1)) = 1 := by
    norm_num [Real.logb_self_eq_one]
  refine ⟨hL, ?_⟩
  rw [blundoUpperTwo_def, hH, hlog2]; ring

/-- **Strict improvement of `blundoUpperOne` over Wyner's bound**: for `2 ≤ k`, `0 < p₁ ≤ 1`,
and either `3 ≤ k` or `p₁ < 1`, $U_1(k, p_1, H) < H + \log_k(k - 1)$. -/
theorem blundoUpperOne_lt_add_logb {k : ℕ} (hk : 2 ≤ k) {p₁ : ℝ} (hp₁_pos : 0 < p₁)
    (hp₁_le : p₁ ≤ 1) (hk3 : 3 ≤ k ∨ p₁ < 1) (H : ℝ) :
    blundoUpperOne k p₁ H < H + Real.logb k (k - 1) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hp₁_lt_km1 : p₁ < (k : ℝ) - 1 := by
    rcases hk3 with hk3 | hp₁_lt
    · have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    · linarith
  have hlog_pos := Real.logb_pos hk1 ((one_lt_div hp₁_pos).mpr hp₁_lt_km1)
  have hdiff : (H + Real.logb k (k - 1)) - blundoUpperOne k p₁ H =
      p₁ * Real.logb k (((k : ℝ) - 1) / p₁) := by
    rw [blundoUpperOne_def, Real.logb_div hkm1_pos.ne' hp₁_pos.ne', one_div, Real.logb_inv]; ring
  linarith [mul_pos hp₁_pos hlog_pos]

/-- **Strict improvement of `blundoUpperTwo` over `blundoUpperOne` on $(1/2, 1)$**: for `2 ≤ k`
and $1/2 < p_1 < 1$, $U_2(k, p_1, H) < U_1(k, p_1, H)$. -/
theorem blundoUpperTwo_lt_blundoUpperOne {k : ℕ} (hk : 2 ≤ k) {p₁ : ℝ} (hp₁_gt : 1 / 2 < p₁)
    (hp₁_lt : p₁ < 1) (H : ℝ) :
    blundoUpperTwo k p₁ H < blundoUpperOne k p₁ H := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hrem_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have hlog_neg := Real.logb_neg hk1 (by positivity) (by linarith : 2 * (1 - p₁) < 1)
  have hdiff : blundoUpperTwo k p₁ H - blundoUpperOne k p₁ H =
      (1 - p₁) * Real.logb k (2 * (1 - p₁)) := by
    rw [blundoUpperTwo_def, blundoUpperOne_def, binEntropyBase_eq_logb,
      Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hkm1_pos.ne',
      Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hrem_pos.ne', one_div, Real.logb_inv]; ring
  linarith [mul_neg_of_pos_of_neg hrem_pos hlog_neg]

/-- **Strict lower-bound improvement of `blundoUpperOne` over Wyner's bound**: for `2 ≤ k`,
$0 < p_1 < 1$, and $0 < U_1(k, p_1, H)$,
$\Phi_k(H + \log_k(k - 1), H) < \Phi_k(U_1(k, p_1, H), H)$. -/
theorem alonOrlitskyLower_wyner_lt_blundoUpperOne {k : ℕ} (hk : 2 ≤ k) {p₁ H : ℝ}
    (hp₁_pos : 0 < p₁) (hp₁_lt : p₁ < 1) (hU₁ : 0 < blundoUpperOne k p₁ H) :
    alonOrlitskyLower k (H + Real.logb k (k - 1)) H <
      alonOrlitskyLower k (blundoUpperOne k p₁ H) H := by
  have hlt := blundoUpperOne_lt_add_logb hk hp₁_pos hp₁_lt.le (Or.inr hp₁_lt) H
  exact strictAntiOn_alonOrlitskyLower hk H (Set.mem_Ioi.mpr hU₁)
    (Set.mem_Ioi.mpr (hU₁.trans hlt)) hlt

/-- **Strict lower-bound improvement of `blundoUpperTwo` over `blundoUpperOne` on $(1/2, 1)$**:
for `2 ≤ k`, $1/2 < p_1 < 1$, and $0 < U_2(k, p_1, H)$,
$\Phi_k(U_1(k, p_1, H), H) < \Phi_k(U_2(k, p_1, H), H)$. -/
theorem alonOrlitskyLower_blundoUpperOne_lt_blundoUpperTwo {k : ℕ} (hk : 2 ≤ k) {p₁ H : ℝ}
    (hp₁_gt : 1 / 2 < p₁) (hp₁_lt : p₁ < 1) (hU₂ : 0 < blundoUpperTwo k p₁ H) :
    alonOrlitskyLower k (blundoUpperOne k p₁ H) H <
      alonOrlitskyLower k (blundoUpperTwo k p₁ H) H := by
  have hlt := blundoUpperTwo_lt_blundoUpperOne hk hp₁_gt hp₁_lt H
  exact strictAntiOn_alonOrlitskyLower hk H (Set.mem_Ioi.mpr hU₂)
    (Set.mem_Ioi.mpr (hU₂.trans hlt)) hlt

/-- **PMF-level strict lower-bound improvement chain on $(1/2, 1)$**: for `2 ≤ k`, `0 < n`, and
an antitone `p : PMF (Fin n)` with $1/2 < p_0 < 1$,
$\Phi_k(H_k(p) + \log_k(k - 1), H_k(p)) < \Phi_k(U_1, H_k(p)) < \Phi_k(U_2, H_k(p))$. -/
theorem alonOrlitskyLower_wyner_lt_blundoUpperTwo_of_pmf {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (p : PMF (Fin n)) (hp : Antitone (fun i ↦ (p i).toReal))
    (hp0 : 1 / 2 < (p ⟨0, hn⟩).toReal ∧ (p ⟨0, hn⟩).toReal < 1) :
    alonOrlitskyLower k (pmfEntropyBase k p + Real.logb k (k - 1)) (pmfEntropyBase k p) <
      alonOrlitskyLower k (blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
        (pmfEntropyBase k p) ∧
    alonOrlitskyLower k (blundoUpperOne k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
        (pmfEntropyBase k p) <
      alonOrlitskyLower k (blundoUpperTwo k (p ⟨0, hn⟩).toReal (pmfEntropyBase k p))
        (pmfEntropyBase k p) := by
  have hp₁_pos : 0 < (p ⟨0, hn⟩).toReal := by linarith [hp0.1]
  have hlin := one_sub_le_optimalOneToOneEmptyLength hk hn p
  have hL_pos : 0 < optimalOneToOneEmptyLength k p := by linarith [hp0.2]
  have hU1_pos := hL_pos.trans_le (optimalOneToOneEmptyLength_le_blundoUpperOne hk hn p hp)
  have hU2_pos := hL_pos.trans_le (optimalOneToOneEmptyLength_le_blundoUpperTwo hk hn p hp)
  exact ⟨alonOrlitskyLower_wyner_lt_blundoUpperOne hk hp₁_pos hp0.2 hU1_pos,
    alonOrlitskyLower_blundoUpperOne_lt_blundoUpperTwo hk hp0.1 hp0.2 hU2_pos⟩

end SharpnessAndComparison

end PaperLib.InformationTheory
