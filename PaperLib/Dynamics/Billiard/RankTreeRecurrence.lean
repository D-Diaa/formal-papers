module

public import PaperLib.Dynamics.Billiard.ExpansionEstimate
public import PaperLib.Dynamics.Billiard.GrazingRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic Scale Radii, Tree-Rank Recurrence, and $N$-Step Short-Curve Contraction

This module formalizes the rank-tree expansion upper bound `Dynamics.rankTreeBound`, the iterated
square-root length bound `Dynamics.dyadicLengthBound`, and the dyadic scale radius
`Dynamics.dyadicScaleRadius`, proves the grazing-rank tree sum inequality and dyadic scale
hierarchy, and establishes the strong-induction bound and $N$-step short-curve contraction criterion
for `Dynamics.SatisfiesExpansionEstimate`, following.

## Main declarations

- `Dynamics.rankTreeBound`, `Dynamics.dyadicLengthBound`, `Dynamics.dyadicScaleRadius`: the
  rank-tree upper bound
  $\mathcal{B}_{\mathrm{tree}}(K_{\mathrm{reg}}, c, \Lambda_*, \varepsilon_{\mathrm{graz}},
    L_{\sup}, n)$,
  iterated length bound $\mathcal{E}_n(C_1, \ell_W) = C_1^n \ell_W^{2^{-n}}$, and dyadic scale
  radius $\delta_n(\delta_0, C_1) = (\delta_0 C_1^{-n})^{2^n}$.
- `Dynamics.sum_le_rankTreeBound`, `Dynamics.reciprocalExpansionSum_le_rankTreeBound`,
  `Dynamics.rankTreeBound_le_mul_one_add_sum`: grazing-rank tree sum inequality and regular-count
  factorization.
- `Dynamics.dyadicScaleRadius_pos`, `Dynamics.antitone_dyadicScaleRadius`,
  `Dynamics.dyadicLengthBound_le_of_le_dyadicScaleRadius`: positivity, $[0, 1]$ range, antitonicity,
  and length-control properties of dyadic scale radii.
- `Dynamics.le_pow_of_rankTreeBound_strong_induction`,
  `Dynamics.lt_pow_of_rankTreeBound_strong_induction`,
  `Dynamics.le_two_mul_of_rankTreeBound_horizon`, `Dynamics.lt_one_of_rankTreeBound_horizon`,
  `Dynamics.le_two_thirds_of_rankTreeBound_horizon`,
  `Dynamics.satisfiesExpansionEstimate_supOverShortCurves_of_dyadicScaleRadius`,
  `Dynamics.satisfiesExpansionEstimate_of_rankTreeBound_horizon`: strong-induction control across
  $0 \le m \le n \le N$ and $N$-step short-curve contraction.
- `Dynamics.exists_active_rankTreeRecurrence_witness`,
  `Dynamics.not_satisfiesExpansionEstimate_of_supercritical_complexity`: active contracting and
  supercritical non-contracting witnesses on `ℝ`.
-/

@[expose] public section

namespace Dynamics

section Defs

/-- The **rank-tree upper bound**
$\mathcal{B}_{\mathrm{tree}}(K_{\mathrm{reg}}, c, \Lambda_*, \varepsilon_{\mathrm{graz}},
  L_{\sup}, n) = K_{\mathrm{reg}}(n) c (\Lambda_*^n)^{-1} +
  \varepsilon_{\mathrm{graz}} \sum_{r=1}^n K_{\mathrm{reg}}(r - 1) L_{\sup}(n - r)$
combining the $n$-step regular-component contribution with the rank-$r$ grazing-tree convolution. -/
noncomputable def rankTreeBound (Kreg : ℕ → ℝ) (c Λstar εgraz : ℝ) (Lsup : ℕ → ℝ) (n : ℕ) : ℝ :=
  Kreg n * c * (Λstar ^ n)⁻¹ +
    εgraz * ∑ r ∈ Finset.Icc 1 n, Kreg (r - 1) * Lsup (n - r)

/-- Evaluation formula for `Dynamics.rankTreeBound`. -/
@[simp, grind =]
lemma rankTreeBound_apply (Kreg : ℕ → ℝ) (c Λstar εgraz : ℝ) (Lsup : ℕ → ℝ) (n : ℕ) :
    rankTreeBound Kreg c Λstar εgraz Lsup n =
      Kreg n * c * (Λstar ^ n)⁻¹ +
        εgraz * ∑ r ∈ Finset.Icc 1 n, Kreg (r - 1) * Lsup (n - r) :=
  rfl

/-- At horizon $n = 0$, the grazing-tree sum is empty and `Dynamics.rankTreeBound` reduces to
$K_{\mathrm{reg}}(0) c$. -/
@[grind =]
lemma rankTreeBound_zero (Kreg : ℕ → ℝ) (c Λstar εgraz : ℝ) (Lsup : ℕ → ℝ) :
    rankTreeBound Kreg c Λstar εgraz Lsup 0 = Kreg 0 * c := by
  simp

/-- Non-negativity of `Dynamics.rankTreeBound` under non-negative parameters and summands. -/
lemma rankTreeBound_nonneg {Kreg Lsup : ℕ → ℝ} {c Λstar εgraz : ℝ} {n : ℕ} (hKn : 0 ≤ Kreg n)
    (hc : 0 ≤ c) (hΛstar : 0 ≤ Λstar) (hε : 0 ≤ εgraz)
    (hK : ∀ r, 1 ≤ r → r ≤ n → 0 ≤ Kreg (r - 1))
    (hL : ∀ r, 1 ≤ r → r ≤ n → 0 ≤ Lsup (n - r)) :
    0 ≤ rankTreeBound Kreg c Λstar εgraz Lsup n := by
  rw [rankTreeBound_apply]
  have hsum : 0 ≤ ∑ r ∈ Finset.Icc 1 n, Kreg (r - 1) * Lsup (n - r) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    exact mul_nonneg (hK r hr.1 hr.2) (hL r hr.1 hr.2)
  positivity

/-- The **iterated dyadic length bound**
$\mathcal{E}_n(C_1, \ell_W) = C_1^n \ell_W^{(2^n)^{-1}}$ controlling worst-case image-component
length after $n$ square-root grazing expansions. -/
noncomputable def dyadicLengthBound (C₁ ℓW : ℝ) (n : ℕ) : ℝ :=
  C₁ ^ n * ℓW ^ ((2 : ℝ) ^ n)⁻¹

/-- Evaluation formula for `Dynamics.dyadicLengthBound`. -/
@[simp, grind =]
lemma dyadicLengthBound_apply (C₁ ℓW : ℝ) (n : ℕ) :
    dyadicLengthBound C₁ ℓW n = C₁ ^ n * ℓW ^ ((2 : ℝ) ^ n)⁻¹ :=
  rfl

/-- At step $n = 0$, `Dynamics.dyadicLengthBound` reduces to the initial length $\ell_W$. -/
@[grind =]
lemma dyadicLengthBound_zero (C₁ ℓW : ℝ) :
    dyadicLengthBound C₁ ℓW 0 = ℓW := by
  simp

/-- Equivalent expression of `Dynamics.dyadicLengthBound` via $((1 / 2)^n)$-powers. -/
lemma dyadicLengthBound_eq_rpow_half_pow (C₁ ℓW : ℝ) (n : ℕ) :
    dyadicLengthBound C₁ ℓW n = C₁ ^ n * ℓW ^ ((1 / 2 : ℝ) ^ n) := by
  rw [dyadicLengthBound_apply, one_div, inv_pow]

/-- Equivalent expression of `Dynamics.dyadicLengthBound` via integer powers $2^{-n}$. -/
lemma dyadicLengthBound_eq_rpow_zpow_neg (C₁ ℓW : ℝ) (n : ℕ) :
    dyadicLengthBound C₁ ℓW n = C₁ ^ n * ℓW ^ ((2 : ℝ) ^ (-(n : ℤ))) := by
  rw [dyadicLengthBound_apply, zpow_neg, zpow_natCast]

/-- Non-negativity of `Dynamics.dyadicLengthBound` when $C_1, \ell_W \ge 0$. -/
lemma dyadicLengthBound_nonneg {C₁ ℓW : ℝ} (hC : 0 ≤ C₁) (hℓ : 0 ≤ ℓW) (n : ℕ) :
    0 ≤ dyadicLengthBound C₁ ℓW n := by
  rw [dyadicLengthBound_apply]
  positivity

/-- The **dyadic scale radius** $\delta_n(\delta_0, C_1) = (\delta_0 (C_1^n)^{-1})^{2^n}$ at step
$n \in \mathbb{N}$. -/
noncomputable def dyadicScaleRadius (δ₀ C₁ : ℝ) (n : ℕ) : ℝ :=
  (δ₀ * (C₁ ^ n)⁻¹) ^ (2 ^ n)

/-- Evaluation formula for `Dynamics.dyadicScaleRadius`. -/
@[simp, grind =]
lemma dyadicScaleRadius_apply (δ₀ C₁ : ℝ) (n : ℕ) :
    dyadicScaleRadius δ₀ C₁ n = (δ₀ * (C₁ ^ n)⁻¹) ^ (2 ^ n) :=
  rfl

/-- At step $n = 0$, `Dynamics.dyadicScaleRadius` reduces to the base scale radius $\delta_0$. -/
@[grind =]
lemma dyadicScaleRadius_zero (δ₀ C₁ : ℝ) :
    dyadicScaleRadius δ₀ C₁ 0 = δ₀ := by
  simp

/-- Equivalence between `Dynamics.dyadicScaleRadius` and the real-power formulation
$(\delta_0 (C_1^n)^{-1})^{(2 : \mathbb{R})^n}$. -/
lemma dyadicScaleRadius_eq_rpow (δ₀ C₁ : ℝ) (n : ℕ) :
    dyadicScaleRadius δ₀ C₁ n = (δ₀ * (C₁ ^ n)⁻¹) ^ ((2 : ℝ) ^ n) := by
  rw [dyadicScaleRadius_apply, ← Real.rpow_natCast _ (2 ^ n), Nat.cast_pow, Nat.cast_ofNat]

/-- Quotient presentation $(\delta_0 / C_1^n)^{2^n}$ of `Dynamics.dyadicScaleRadius`. -/
lemma dyadicScaleRadius_eq_div_pow (δ₀ C₁ : ℝ) (n : ℕ) :
    dyadicScaleRadius δ₀ C₁ n = (δ₀ / C₁ ^ n) ^ (2 ^ n) := by
  rw [dyadicScaleRadius_apply, div_eq_mul_inv]

end Defs

section TreeRankInequality

variable {ι : Type*}

/-- Tree-rank sum inequality: if $c, \Lambda_* \ge 0$, $|I^{\mathrm{reg}}_n(\chi)| \le
K_{\mathrm{reg}}(n)$, $w(i) \le c (\Lambda_*^n)^{-1}$ on $I^{\mathrm{reg}}_n(\chi)$, and each
rank-$r$ grazing fiber ($1 \le r \le n$) satisfies
$\sum_{i \in I^{(r)}_n(\chi)} w(i) \le \varepsilon_{\mathrm{graz}} K_{\mathrm{reg}}(r - 1)
L_{\sup}(n - r)$, then
$\sum_{i \in I} w(i) \le \mathcal{B}_{\mathrm{tree}}(K_{\mathrm{reg}}, c, \Lambda_*,
\varepsilon_{\mathrm{graz}}, L_{\sup}, n)$. -/
theorem sum_le_rankTreeBound {I : Finset ι} {n : ℕ} {χ : ι → ℕ → Fin 2} {w : ι → ℝ}
    {Kreg Lsup : ℕ → ℝ} {c Λstar εgraz : ℝ} (hc : 0 ≤ c) (hΛstar : 0 ≤ Λstar)
    (hcard : ((regularComponentSet I n χ).card : ℝ) ≤ Kreg n)
    (hreg : ∀ i ∈ regularComponentSet I n χ, w i ≤ c * (Λstar ^ n)⁻¹)
    (hgraz : ∀ r, 1 ≤ r → r ≤ n →
      ∑ i ∈ grazingRankFiber I n χ r, w i ≤ εgraz * Kreg (r - 1) * Lsup (n - r)) :
    ∑ i ∈ I, w i ≤ rankTreeBound Kreg c Λstar εgraz Lsup n := by
  rw [sum_eq_sum_regularComponentSet_add_sum_grazingRankFiber I n χ w, rankTreeBound_apply]
  have hreg_sum : ∑ i ∈ regularComponentSet I n χ, w i ≤ Kreg n * c * (Λstar ^ n)⁻¹ := by
    calc
      ∑ i ∈ regularComponentSet I n χ, w i
        ≤ ∑ _i ∈ regularComponentSet I n χ, c * (Λstar ^ n)⁻¹ := Finset.sum_le_sum hreg
      _ = ((regularComponentSet I n χ).card : ℝ) * (c * (Λstar ^ n)⁻¹) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Kreg n * (c * (Λstar ^ n)⁻¹) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Kreg n * c * (Λstar ^ n)⁻¹ := (mul_assoc (Kreg n) c (Λstar ^ n)⁻¹).symm
  have hgraz_sum : ∑ r ∈ Finset.Icc 1 n, ∑ i ∈ grazingRankFiber I n χ r, w i ≤
      εgraz * ∑ r ∈ Finset.Icc 1 n, Kreg (r - 1) * Lsup (n - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    simpa only [mul_assoc] using hgraz r hr.1 hr.2
  linarith

/-- Specialization of `Dynamics.sum_le_rankTreeBound` to `Dynamics.reciprocalExpansionSum` when
regular components satisfy $\Lambda(i) \ge c^{-1} \Lambda_*^n$ ($c, \Lambda_* > 0$). -/
theorem reciprocalExpansionSum_le_rankTreeBound {I : Finset ι} {n : ℕ} {χ : ι → ℕ → Fin 2}
    {Λ : ι → ℝ} {Kreg Lsup : ℕ → ℝ} {c Λstar εgraz : ℝ} (hc : 0 < c) (hΛstar : 0 < Λstar)
    (hcard : ((regularComponentSet I n χ).card : ℝ) ≤ Kreg n)
    (hreg : ∀ i ∈ regularComponentSet I n χ, c⁻¹ * Λstar ^ n ≤ Λ i)
    (hgraz : ∀ r, 1 ≤ r → r ≤ n →
      reciprocalExpansionSum (grazingRankFiber I n χ r) Λ ≤
        εgraz * Kreg (r - 1) * Lsup (n - r)) :
    reciprocalExpansionSum I Λ ≤ rankTreeBound Kreg c Λstar εgraz Lsup n := by
  rw [reciprocalExpansionSum_def]
  refine sum_le_rankTreeBound (le_of_lt hc) (le_of_lt hΛstar) hcard (fun i hi ↦ ?_)
    fun r hr1 hrn ↦ ?_
  · have hpos : 0 < c⁻¹ * Λstar ^ n := mul_pos (inv_pos.mpr hc) (pow_pos hΛstar n)
    calc
      (Λ i)⁻¹ ≤ (c⁻¹ * Λstar ^ n)⁻¹ := inv_anti₀ hpos (hreg i hi)
      _ = c * (Λstar ^ n)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
  · rw [← reciprocalExpansionSum_def]
    exact hgraz r hr1 hrn

/-- Monotone-complexity factorization of `Dynamics.rankTreeBound`: when
$\varepsilon_{\mathrm{graz}} = c \eta$, $\Lambda_* \ge 1$, $c, \eta \ge 0$,
$0 \le K_{\mathrm{reg}}(r - 1) \le K_{\mathrm{reg}}(n)$, and $L_{\sup}(n - r) \ge 0$ for
$1 \le r \le n$, one has
$\mathcal{B}_{\mathrm{tree}}(K_{\mathrm{reg}}, c, \Lambda_*, c \eta, L_{\sup}, n) \le
  K_{\mathrm{reg}}(n) c \bigl(1 + \eta \sum_{r=1}^n L_{\sup}(n - r)\bigr)$. -/
theorem rankTreeBound_le_mul_one_add_sum {Kreg Lsup : ℕ → ℝ} {c Λstar η : ℝ} {n : ℕ}
    (hc : 0 ≤ c) (hΛstar : 1 ≤ Λstar) (hη : 0 ≤ η)
    (hK0 : ∀ r, 1 ≤ r → r ≤ n → 0 ≤ Kreg (r - 1))
    (hKle : ∀ r, 1 ≤ r → r ≤ n → Kreg (r - 1) ≤ Kreg n)
    (hL0 : ∀ r, 1 ≤ r → r ≤ n → 0 ≤ Lsup (n - r)) :
    rankTreeBound Kreg c Λstar (c * η) Lsup n ≤
      Kreg n * c * (1 + η * ∑ r ∈ Finset.Icc 1 n, Lsup (n - r)) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [rankTreeBound_apply]
    have hKn0 : 0 ≤ Kreg (m + 1) := le_trans (hK0 1 le_rfl (by omega)) (hKle 1 le_rfl (by omega))
    have hinv_le : (Λstar ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΛstar)
    have hreg : Kreg (m + 1) * c * (Λstar ^ (m + 1))⁻¹ ≤ Kreg (m + 1) * c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hKn0 hc)
    have hsum : ∑ r ∈ Finset.Icc 1 (m + 1), Kreg (r - 1) * Lsup (m + 1 - r) ≤
        Kreg (m + 1) * ∑ r ∈ Finset.Icc 1 (m + 1), Lsup (m + 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact mul_le_mul_of_nonneg_right (hKle r hr.1 hr.2) (hL0 r hr.1 hr.2)
    have hgraz : (c * η) * ∑ r ∈ Finset.Icc 1 (m + 1), Kreg (r - 1) * Lsup (m + 1 - r) ≤
        (c * η) * (Kreg (m + 1) * ∑ r ∈ Finset.Icc 1 (m + 1), Lsup (m + 1 - r)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hc hη)
    linarith

end TreeRankInequality

section DyadicScaleHierarchy

/-- Strict positivity of `Dynamics.dyadicScaleRadius` for $\delta_0 > 0$ and $C_1 > 0$. -/
theorem dyadicScaleRadius_pos {δ₀ C₁ : ℝ} (hδ₀ : 0 < δ₀) (hC₁ : 0 < C₁) (n : ℕ) :
    0 < dyadicScaleRadius δ₀ C₁ n := by
  rw [dyadicScaleRadius_apply]
  positivity

/-- Non-negativity of `Dynamics.dyadicScaleRadius` for $\delta_0 \ge 0$ and $C_1 \ge 0$. -/
lemma dyadicScaleRadius_nonneg {δ₀ C₁ : ℝ} (hδ₀ : 0 ≤ δ₀) (hC₁ : 0 ≤ C₁) (n : ℕ) :
    0 ≤ dyadicScaleRadius δ₀ C₁ n := by
  rw [dyadicScaleRadius_apply]
  positivity

/-- Upper bound $\delta_n(\delta_0, C_1) \le 1$ when $0 \le \delta_0 \le 1$ and $C_1 \ge 1$. -/
theorem dyadicScaleRadius_le_one {δ₀ C₁ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) (hC₁ : 1 ≤ C₁)
    (n : ℕ) :
    dyadicScaleRadius δ₀ C₁ n ≤ 1 := by
  rw [dyadicScaleRadius_apply]
  have hbase_le : δ₀ * (C₁ ^ n)⁻¹ ≤ 1 := by
    have hinv : (C₁ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₁)
    nlinarith [inv_nonneg.mpr (pow_nonneg (le_trans zero_le_one hC₁) n)]
  exact pow_le_one₀ (by positivity) hbase_le

/-- Membership $\delta_n(\delta_0, C_1) \in [0, 1]$ when $0 \le \delta_0 \le 1$ and
$C_1 \ge 1$. -/
theorem dyadicScaleRadius_mem_Icc {δ₀ C₁ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) (hC₁ : 1 ≤ C₁)
    (n : ℕ) :
    dyadicScaleRadius δ₀ C₁ n ∈ Set.Icc 0 1 :=
  ⟨dyadicScaleRadius_nonneg hδ0 (le_trans zero_le_one hC₁) n,
    dyadicScaleRadius_le_one hδ0 hδ1 hC₁ n⟩

/-- Antitonicity of $n \mapsto \delta_n(\delta_0, C_1)$ when $0 \le \delta_0 \le 1$ and
$C_1 \ge 1$. -/
theorem antitone_dyadicScaleRadius {δ₀ C₁ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) (hC₁ : 1 ≤ C₁) :
    Antitone (dyadicScaleRadius δ₀ C₁) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [dyadicScaleRadius_apply, dyadicScaleRadius_apply]
  let a : ℝ := δ₀ * (C₁ ^ n)⁻¹
  let b : ℝ := δ₀ * (C₁ ^ (n + 1))⁻¹
  have hC_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hinv1 : C₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC₁
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hba : b ≤ a := by
    have heq : b = a * C₁⁻¹ := by
      dsimp [a, b]
      rw [pow_succ, mul_inv_rev]
      ring
    rw [heq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv1 ha0
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hinv_n : (C₁ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₁)
    nlinarith [inv_nonneg.mpr (pow_nonneg (le_of_lt hC_pos) n)]
  have hb_sq : b ^ 2 ≤ a := by
    have hb1 : b ≤ 1 := le_trans hba ha1
    calc
      b ^ 2 = b * b := sq b
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left hb1 hb0
      _ ≤ a := by simpa only [mul_one] using hba
  have hpow : b ^ (2 ^ (n + 1)) = (b ^ 2) ^ (2 ^ n) := by
    rw [pow_succ', ← pow_mul]
  change b ^ (2 ^ (n + 1)) ≤ a ^ (2 ^ n)
  rw [hpow]
  exact pow_le_pow_left₀ (by positivity) hb_sq (2 ^ n)

/-- Length-scale inversion: if $\delta_0 \ge 0$, $C_1 > 0$, and
$0 \le \ell_W \le \delta_n(\delta_0, C_1)$, then $\mathcal{E}_n(C_1, \ell_W) \le \delta_0$. -/
theorem dyadicLengthBound_le_of_le_dyadicScaleRadius {δ₀ C₁ ℓW : ℝ} {n : ℕ} (hδ₀ : 0 ≤ δ₀)
    (hC₁ : 0 < C₁) (hℓ0 : 0 ≤ ℓW) (hℓ : ℓW ≤ dyadicScaleRadius δ₀ C₁ n) :
    dyadicLengthBound C₁ ℓW n ≤ δ₀ := by
  rw [dyadicLengthBound_apply]
  rw [dyadicScaleRadius_eq_rpow] at hℓ
  have ha0 : 0 ≤ δ₀ * (C₁ ^ n)⁻¹ := by positivity
  have hrpow : ℓW ^ ((2 : ℝ) ^ n)⁻¹ ≤
      ((δ₀ * (C₁ ^ n)⁻¹) ^ ((2 : ℝ) ^ n)) ^ ((2 : ℝ) ^ n)⁻¹ :=
    Real.rpow_le_rpow hℓ0 hℓ (by positivity)
  have hcancel : ((δ₀ * (C₁ ^ n)⁻¹) ^ ((2 : ℝ) ^ n)) ^ ((2 : ℝ) ^ n)⁻¹ = δ₀ * (C₁ ^ n)⁻¹ := by
    rw [← Real.rpow_mul ha0, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [hcancel] at hrpow
  calc
    C₁ ^ n * ℓW ^ ((2 : ℝ) ^ n)⁻¹ ≤ C₁ ^ n * (δ₀ * (C₁ ^ n)⁻¹) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = δ₀ := by
      have hne : C₁ ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hC₁)
      rw [mul_comm δ₀ _, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end DyadicScaleHierarchy

section StrongInductionAndContraction

private lemma grazing_term_le_half {Kreg Lsup : ℕ → ℝ} {c Λstar : ℝ} {m N : ℕ}
    (hN : 1 ≤ N) (hmN : m ≤ N) (hc : 0 < c) (hΛstar : 1 ≤ Λstar)
    (hKle : ∀ r, 1 ≤ r → r ≤ m → Kreg (r - 1) ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hL0 : ∀ r, 1 ≤ r → r ≤ m → 0 ≤ Lsup (m - r))
    (hLle : ∀ r, 1 ≤ r → r ≤ m → Lsup (m - r) ≤ Λstar ^ N) :
    (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
        ∑ r ∈ Finset.Icc 1 m, Kreg (r - 1) * Lsup (m - r) ≤ 1 / 2 := by
  have hΛ0 : 0 < Λstar := lt_of_lt_of_le zero_lt_one hΛstar
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ r ∈ Finset.Icc 1 m, Kreg (r - 1) * Lsup (m - r) ≤
      (m : ℝ) * ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ (2 * N)) := by
    calc
      ∑ r ∈ Finset.Icc 1 m, Kreg (r - 1) * Lsup (m - r)
        ≤ ∑ _r ∈ Finset.Icc 1 m, ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ N) * Λstar ^ N := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          exact mul_le_mul (hKle r hr.1 hr.2) (hLle r hr.1 hr.2) (hL0 r hr.1 hr.2) (by positivity)
      _ = ((Finset.Icc 1 m).card : ℝ) * ((1 / 2 : ℝ) * c⁻¹ * (Λstar ^ N * Λstar ^ N)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = (m : ℝ) * ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ (2 * N)) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel, ← pow_add, ← two_mul]
  have hpref_nonneg : 0 ≤ c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹ := by positivity
  have hm_div : (m : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
    have hm_le_N : (m : ℝ) ≤ N := Nat.cast_le.mpr hmN
    calc
      (m : ℝ) * (N : ℝ)⁻¹ ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hm_le_N (inv_nonneg.mpr (le_of_lt hN_pos))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hN_pos)
  calc
    (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
        ∑ r ∈ Finset.Icc 1 m, Kreg (r - 1) * Lsup (m - r)
      ≤ (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
          ((m : ℝ) * ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ (2 * N))) :=
        mul_le_mul_of_nonneg_left hsum hpref_nonneg
    _ = (1 / 2 : ℝ) * ((m : ℝ) * (N : ℝ)⁻¹) *
          (c * c⁻¹) * ((Λstar ^ (2 * N))⁻¹ * Λstar ^ (2 * N)) := by ring
    _ = (1 / 2 : ℝ) * ((m : ℝ) * (N : ℝ)⁻¹) := by
        rw [mul_inv_cancel₀ (ne_of_gt hc), inv_mul_cancel₀ (pow_ne_zero (2 * N) (ne_of_gt hΛ0)),
          mul_one, mul_one]
    _ ≤ 1 / 2 := by linarith

/-- Strong-induction bound across $0 \le m \le n \le N$: if $N \ge 1$, $c > 0$, $\Lambda_* \ge 1$,
$L_{\sup}(0) \le 1$, $0 \le L_{\sup}(m)$, $0 \le K_{\mathrm{reg}}(m) \le
\frac{1}{2} c^{-1} \Lambda_*^N$ for $0 \le m \le n$, and
$L_{\sup}(m) \le \mathcal{B}_{\mathrm{tree}}(K_{\mathrm{reg}}, c, \Lambda_*,
c N^{-1} (\Lambda_*^{2N})^{-1}, L_{\sup}, m)$ for $1 \le m \le n$, then
$L_{\sup}(m) \le \Lambda_*^N$ for all $0 \le m \le n$. -/
theorem le_pow_of_rankTreeBound_strong_induction {Kreg Lsup : ℕ → ℝ} {c Λstar : ℝ} {n N : ℕ}
    (hN : 1 ≤ N) (hnN : n ≤ N) (hc : 0 < c) (hΛstar : 1 ≤ Λstar) (hL0 : Lsup 0 ≤ 1)
    (hL_nonneg : ∀ m ≤ n, 0 ≤ Lsup m) (hK_nonneg : ∀ m ≤ n, 0 ≤ Kreg m)
    (hK_le : ∀ m ≤ n, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hrec : ∀ m, 1 ≤ m → m ≤ n →
      Lsup m ≤ rankTreeBound Kreg c Λstar (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) Lsup m)
    {m : ℕ} (hmn : m ≤ n) :
    Lsup m ≤ Λstar ^ N := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hpow_ge_one : 1 ≤ Λstar ^ N := one_le_pow₀ hΛstar
    cases m with
    | zero => exact le_trans hL0 hpow_ge_one
    | succ k =>
      have hm1 : 1 ≤ k + 1 := by omega
      have hstep := hrec (k + 1) hm1 hmn
      rw [rankTreeBound_apply] at hstep
      have hKc : Kreg (k + 1) * c ≤ (1 / 2 : ℝ) * Λstar ^ N := by
        calc
          Kreg (k + 1) * c ≤ ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ N) * c :=
            mul_le_mul_of_nonneg_right (hK_le (k + 1) hmn) (le_of_lt hc)
          _ = (1 / 2 : ℝ) * Λstar ^ N * (c⁻¹ * c) := by ring
          _ = (1 / 2 : ℝ) * Λstar ^ N := by rw [inv_mul_cancel₀ (ne_of_gt hc), mul_one]
      have hinv_le : (Λstar ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΛstar)
      have hreg : Kreg (k + 1) * c * (Λstar ^ (k + 1))⁻¹ ≤ (1 / 2 : ℝ) * Λstar ^ N := by
        calc
          Kreg (k + 1) * c * (Λstar ^ (k + 1))⁻¹ ≤ Kreg (k + 1) * c * 1 :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (hK_nonneg (k + 1) hmn) (le_of_lt hc))
          _ ≤ (1 / 2 : ℝ) * Λstar ^ N := by linarith
      have hgraz : (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
          ∑ r ∈ Finset.Icc 1 (k + 1), Kreg (r - 1) * Lsup (k + 1 - r) ≤ 1 / 2 :=
        grazing_term_le_half hN (le_trans hmn hnN) hc hΛstar
          (fun r _ _ ↦ hK_le (r - 1) (by omega))
          (fun r _ _ ↦ hL_nonneg (k + 1 - r) (by omega))
          (fun r hr1 _ ↦ ih (k + 1 - r) (by omega) (by omega))
      linarith

/-- Strict strong-induction bound when $\Lambda_* > 1$: under the hypotheses of
`Dynamics.le_pow_of_rankTreeBound_strong_induction` with $\Lambda_* > 1$, every positive step
$1 \le m \le n$ satisfies $L_{\sup}(m) < \Lambda_*^N$. -/
theorem lt_pow_of_rankTreeBound_strong_induction {Kreg Lsup : ℕ → ℝ} {c Λstar : ℝ} {n N : ℕ}
    (hN : 1 ≤ N) (hnN : n ≤ N) (hc : 0 < c) (hΛstar : 1 < Λstar) (hL0 : Lsup 0 ≤ 1)
    (hL_nonneg : ∀ m ≤ n, 0 ≤ Lsup m) (hK_nonneg : ∀ m ≤ n, 0 ≤ Kreg m)
    (hK_le : ∀ m ≤ n, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hrec : ∀ m, 1 ≤ m → m ≤ n →
      Lsup m ≤ rankTreeBound Kreg c Λstar (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) Lsup m)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Lsup m < Λstar ^ N := by
  have hΛ_ge : 1 ≤ Λstar := le_of_lt hΛstar
  have hstep := hrec m hm1 hmn
  rw [rankTreeBound_apply] at hstep
  have hKc : Kreg m * c ≤ (1 / 2 : ℝ) * Λstar ^ N := by
    calc
      Kreg m * c ≤ ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ N) * c :=
        mul_le_mul_of_nonneg_right (hK_le m hmn) (le_of_lt hc)
      _ = (1 / 2 : ℝ) * Λstar ^ N * (c⁻¹ * c) := by ring
      _ = (1 / 2 : ℝ) * Λstar ^ N := by rw [inv_mul_cancel₀ (ne_of_gt hc), mul_one]
  have hinv_le : (Λstar ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΛ_ge)
  have hreg : Kreg m * c * (Λstar ^ m)⁻¹ ≤ (1 / 2 : ℝ) * Λstar ^ N := by
    calc
      Kreg m * c * (Λstar ^ m)⁻¹ ≤ Kreg m * c * 1 :=
        mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (hK_nonneg m hmn) (le_of_lt hc))
      _ ≤ (1 / 2 : ℝ) * Λstar ^ N := by linarith
  have hgraz : (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
      ∑ r ∈ Finset.Icc 1 m, Kreg (r - 1) * Lsup (m - r) ≤ 1 / 2 :=
    grazing_term_le_half hN (le_trans hmn hnN) hc hΛ_ge
      (fun r _ _ ↦ hK_le (r - 1) (by omega))
      (fun r _ _ ↦ hL_nonneg (m - r) (by omega))
      (fun r _ _ ↦
        le_pow_of_rankTreeBound_strong_induction hN hnN hc hΛ_ge hL0 hL_nonneg hK_nonneg hK_le
          hrec (by omega))
  have hpow_gt_one : 1 < Λstar ^ N := one_lt_pow₀ hΛstar (by omega)
  linarith

/-- Sharp $N$-step horizon doubling bound: at $n = N \ge 1$, if
$0 \le K_{\mathrm{reg}}(r - 1) \le K_{\mathrm{reg}}(N)$ for $1 \le r \le N$ in addition to the
strong-induction hypotheses, then
$L_{\sup}(N) \le 2 K_{\mathrm{reg}}(N) c (\Lambda_*^N)^{-1}$. -/
theorem le_two_mul_of_rankTreeBound_horizon {Kreg Lsup : ℕ → ℝ} {c Λstar : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) (hΛstar : 1 ≤ Λstar) (hL0 : Lsup 0 ≤ 1)
    (hL_nonneg : ∀ m ≤ N, 0 ≤ Lsup m) (hK_nonneg : ∀ m ≤ N, 0 ≤ Kreg m)
    (hK_le : ∀ m ≤ N, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_mono : ∀ r, 1 ≤ r → r ≤ N → Kreg (r - 1) ≤ Kreg N)
    (hrec : ∀ m, 1 ≤ m → m ≤ N →
      Lsup m ≤ rankTreeBound Kreg c Λstar (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) Lsup m) :
    Lsup N ≤ 2 * Kreg N * c * (Λstar ^ N)⁻¹ := by
  have hstep := hrec N hN le_rfl
  rw [rankTreeBound_apply] at hstep
  have hΛ0 : 0 < Λstar := lt_of_lt_of_le zero_lt_one hΛstar
  have hKN0 : 0 ≤ Kreg N := hK_nonneg N le_rfl
  have hsum : ∑ r ∈ Finset.Icc 1 N, Kreg (r - 1) * Lsup (N - r) ≤
      (N : ℝ) * (Kreg N * Λstar ^ N) := by
    calc
      ∑ r ∈ Finset.Icc 1 N, Kreg (r - 1) * Lsup (N - r)
        ≤ ∑ _r ∈ Finset.Icc 1 N, Kreg N * Λstar ^ N := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          have hL_bound :=
            le_pow_of_rankTreeBound_strong_induction hN le_rfl hc hΛstar hL0 hL_nonneg hK_nonneg
              hK_le hrec (m := N - r) (by omega)
          exact mul_le_mul (hK_mono r hr.1 hr.2) hL_bound (hL_nonneg (N - r) (by omega)) hKN0
      _ = (N : ℝ) * (Kreg N * Λstar ^ N) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : Λstar ^ N ≠ 0 := pow_ne_zero N (ne_of_gt hΛ0)
  have hgraz : (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
      ∑ r ∈ Finset.Icc 1 N, Kreg (r - 1) * Lsup (N - r) ≤ Kreg N * c * (Λstar ^ N)⁻¹ := by
    calc
      (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) *
          ∑ r ∈ Finset.Icc 1 N, Kreg (r - 1) * Lsup (N - r)
        ≤ (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) * ((N : ℝ) * (Kreg N * Λstar ^ N)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Kreg N * c * (Λstar ^ N)⁻¹ * ((N : ℝ)⁻¹ * (N : ℝ)) *
            ((Λstar ^ N)⁻¹ * Λstar ^ N) := by
          rw [two_mul, pow_add, mul_inv_rev]
          ring
      _ = Kreg N * c * (Λstar ^ N)⁻¹ := by
          rw [inv_mul_cancel₀ hN_ne, inv_mul_cancel₀ hpow_ne, mul_one, mul_one]
  linarith

/-- Strict $N$-step contraction $L_{\sup}(N) < 1$ when
$K_{\mathrm{reg}}(N) < \frac{1}{2} c^{-1} \Lambda_*^N$. -/
theorem lt_one_of_rankTreeBound_horizon {Kreg Lsup : ℕ → ℝ} {c Λstar : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) (hΛstar : 1 ≤ Λstar) (hL0 : Lsup 0 ≤ 1)
    (hL_nonneg : ∀ m ≤ N, 0 ≤ Lsup m) (hK_nonneg : ∀ m ≤ N, 0 ≤ Kreg m)
    (hK_le : ∀ m < N, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_lt : Kreg N < (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_mono : ∀ r, 1 ≤ r → r ≤ N → Kreg (r - 1) ≤ Kreg N)
    (hrec : ∀ m, 1 ≤ m → m ≤ N →
      Lsup m ≤ rankTreeBound Kreg c Λstar (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) Lsup m) :
    Lsup N < 1 := by
  have hK_le' : ∀ m ≤ N, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N := fun m hm ↦ by
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact hK_le m hlt
    · exact le_of_lt hK_lt
  have h2 := le_two_mul_of_rankTreeBound_horizon hN hc hΛstar hL0 hL_nonneg hK_nonneg hK_le'
    hK_mono hrec
  have hΛ0 : 0 < Λstar := lt_of_lt_of_le zero_lt_one hΛstar
  have hpos : 0 < 2 * c * (Λstar ^ N)⁻¹ := by positivity
  have hstrict : 2 * Kreg N * c * (Λstar ^ N)⁻¹ < 1 := by
    calc
      2 * Kreg N * c * (Λstar ^ N)⁻¹
        = Kreg N * (2 * c * (Λstar ^ N)⁻¹) := by ring
      _ < ((1 / 2 : ℝ) * c⁻¹ * Λstar ^ N) * (2 * c * (Λstar ^ N)⁻¹) :=
          mul_lt_mul_of_pos_right hK_lt hpos
      _ = (c⁻¹ * c) * (Λstar ^ N * (Λstar ^ N)⁻¹) := by ring
      _ = 1 := by
          rw [inv_mul_cancel₀ (ne_of_gt hc), mul_inv_cancel₀ (pow_ne_zero N (ne_of_gt hΛ0)),
            mul_one]
  linarith

/-- Quantitative $N$-step contraction $L_{\sup}(N) \le 2 / 3$ when
$K_{\mathrm{reg}}(N) \le \frac{1}{3} c^{-1} \Lambda_*^N$. -/
theorem le_two_thirds_of_rankTreeBound_horizon {Kreg Lsup : ℕ → ℝ} {c Λstar : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) (hΛstar : 1 ≤ Λstar) (hL0 : Lsup 0 ≤ 1)
    (hL_nonneg : ∀ m ≤ N, 0 ≤ Lsup m) (hK_nonneg : ∀ m ≤ N, 0 ≤ Kreg m)
    (hK_le : ∀ m < N, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_third : Kreg N ≤ (1 / 3 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_mono : ∀ r, 1 ≤ r → r ≤ N → Kreg (r - 1) ≤ Kreg N)
    (hrec : ∀ m, 1 ≤ m → m ≤ N →
      Lsup m ≤ rankTreeBound Kreg c Λstar (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) Lsup m) :
    Lsup N ≤ 2 / 3 := by
  have hΛ0 : 0 < Λstar := lt_of_lt_of_le zero_lt_one hΛstar
  have hK_le' : ∀ m ≤ N, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N := fun m hm ↦ by
    rcases lt_or_eq_of_le hm with hlt | heq
    · exact hK_le m hlt
    · rw [heq]
      have hpos : 0 ≤ c⁻¹ * Λstar ^ N := by positivity
      linarith
  have h2 := le_two_mul_of_rankTreeBound_horizon hN hc hΛstar hL0 hL_nonneg hK_nonneg hK_le'
    hK_mono hrec
  have hbound : 2 * Kreg N * c * (Λstar ^ N)⁻¹ ≤ 2 / 3 := by
    calc
      2 * Kreg N * c * (Λstar ^ N)⁻¹
        = Kreg N * (2 * c * (Λstar ^ N)⁻¹) := by ring
      _ ≤ ((1 / 3 : ℝ) * c⁻¹ * Λstar ^ N) * (2 * c * (Λstar ^ N)⁻¹) :=
          mul_le_mul_of_nonneg_right hK_third (by positivity)
      _ = (2 / 3 : ℝ) * (c⁻¹ * c) * (Λstar ^ N * (Λstar ^ N)⁻¹) := by ring
      _ = 2 / 3 := by
          rw [inv_mul_cancel₀ (ne_of_gt hc), mul_inv_cancel₀ (pow_ne_zero N (ne_of_gt hΛ0)),
            mul_one, mul_one]
  linarith

/-- Dyadic-radius short-curve expansion estimate: if $\delta_0, C_1 > 0$, $L_{\sup}(N) < 1$, and
$0 \le \mathcal{Z}_N(W) \le L_{\sup}(N)$ on nonempty `Dynamics.shortCurveSet` across all
$0 < \delta \le \delta_N(\delta_0, C_1)$, then `Dynamics.supOverShortCurves` of $\mathcal{Z}_N$
satisfies `Dynamics.SatisfiesExpansionEstimate`. -/
theorem satisfiesExpansionEstimate_supOverShortCurves_of_dyadicScaleRadius
    {W : Type*} {len ZN : W → ℝ} {LsupN δ₀ C₁ : ℝ} {N : ℕ}
    (hδ₀ : 0 < δ₀) (hC₁ : 0 < C₁) (hL : LsupN < 1)
    (hne : ∀ δ, 0 < δ → δ ≤ dyadicScaleRadius δ₀ C₁ N → (shortCurveSet len δ).Nonempty)
    (h0 : ∀ w : W, len w ≤ dyadicScaleRadius δ₀ C₁ N → 0 ≤ ZN w)
    (hZN : ∀ w : W, len w ≤ dyadicScaleRadius δ₀ C₁ N → ZN w ≤ LsupN) :
    SatisfiesExpansionEstimate (supOverShortCurves len ZN) := by
  have hδN : 0 < dyadicScaleRadius δ₀ C₁ N := dyadicScaleRadius_pos hδ₀ hC₁ N
  refine satisfiesExpansionEstimate_of_eventually_le hδN hL ?_ ?_
  · intro δ hδ0 hδle
    have hbdd : BddAbove (ZN '' shortCurveSet len δ) :=
      bddAbove_image_shortCurveSet_of_le fun w hw ↦ hZN w (le_trans hw hδle)
    exact supOverShortCurves_nonneg (hne δ hδ0 hδle) hbdd fun w hw ↦ h0 w (le_trans hw hδle)
  · intro δ hδ0 hδle
    exact supOverShortCurves_le (hne δ hδ0 hδle) fun w hw ↦ hZN w (le_trans hw hδle)

/-- End-to-end $N$-step short-curve contraction theorem: combining the strong-induction rank-tree
recurrence with subexponential regular complexity
$K_{\mathrm{reg}}(N) < \frac{1}{2} c^{-1} \Lambda_*^N$ yields
`Dynamics.SatisfiesExpansionEstimate` for `Dynamics.supOverShortCurves` of $\mathcal{Z}_N$ on
$(0, \delta_N(\delta_0, C_1)]$. -/
theorem satisfiesExpansionEstimate_of_rankTreeBound_horizon
    {W : Type*} {len ZN : W → ℝ} {Kreg Lsup : ℕ → ℝ} {c Λstar δ₀ C₁ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) (hΛstar : 1 ≤ Λstar) (hδ₀ : 0 < δ₀) (hC₁ : 0 < C₁)
    (hL0 : Lsup 0 ≤ 1) (hL_nonneg : ∀ m ≤ N, 0 ≤ Lsup m) (hK_nonneg : ∀ m ≤ N, 0 ≤ Kreg m)
    (hK_le : ∀ m < N, Kreg m ≤ (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_lt : Kreg N < (1 / 2 : ℝ) * c⁻¹ * Λstar ^ N)
    (hK_mono : ∀ r, 1 ≤ r → r ≤ N → Kreg (r - 1) ≤ Kreg N)
    (hrec : ∀ m, 1 ≤ m → m ≤ N →
      Lsup m ≤ rankTreeBound Kreg c Λstar (c * (N : ℝ)⁻¹ * (Λstar ^ (2 * N))⁻¹) Lsup m)
    (hne : ∀ δ, 0 < δ → δ ≤ dyadicScaleRadius δ₀ C₁ N → (shortCurveSet len δ).Nonempty)
    (h0 : ∀ w : W, len w ≤ dyadicScaleRadius δ₀ C₁ N → 0 ≤ ZN w)
    (hZN : ∀ w : W, len w ≤ dyadicScaleRadius δ₀ C₁ N → ZN w ≤ Lsup N) :
    SatisfiesExpansionEstimate (supOverShortCurves len ZN) :=
  satisfiesExpansionEstimate_supOverShortCurves_of_dyadicScaleRadius hδ₀ hC₁
    (lt_one_of_rankTreeBound_horizon hN hc hΛstar hL0 hL_nonneg hK_nonneg hK_le hK_lt hK_mono hrec)
    hne h0 hZN

end StrongInductionAndContraction

section Witnesses

open Filter
open scoped Topology

/-- Active nontrivial witness on `ℝ` with linear regular-component growth
$K_{\mathrm{reg}}(m) = m + 1$, expansion base $\Lambda_* = 3$, and horizon $N = 3$ satisfying the
exact rank-tree recurrence, $L_{\sup}(3) \le 2 / 3 < 1$, and
`Dynamics.SatisfiesExpansionEstimate` on short curves up to $\delta_3(1, 2)$. -/
theorem exists_active_rankTreeRecurrence_witness :
    ∃ (W : Type) (_ : Nontrivial W) (len ZN : W → ℝ) (Kreg Lsup : ℕ → ℝ),
      (∀ m : ℕ, Kreg m = (m : ℝ) + 1) ∧
      Lsup 0 = 1 ∧
      (∀ m, 1 ≤ m → m ≤ 3 →
        Lsup m ≤ rankTreeBound Kreg 1 3 (1 * (3 : ℝ)⁻¹ * ((3 : ℝ) ^ (2 * 3))⁻¹) Lsup m) ∧
      Lsup 3 ≤ 2 / 3 ∧
      SatisfiesExpansionEstimate (supOverShortCurves len ZN) := by
  let Kreg : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  let η : ℝ := 1 * (3 : ℝ)⁻¹ * ((3 : ℝ) ^ (2 * 3))⁻¹
  let l1 : ℝ := rankTreeBound Kreg 1 3 η (fun _ ↦ 1) 1
  let l2 : ℝ := rankTreeBound Kreg 1 3 η (fun k ↦ if k = 0 then 1 else l1) 2
  let l3 : ℝ := rankTreeBound Kreg 1 3 η
    (fun k ↦ if k = 0 then 1 else if k = 1 then l1 else l2) 3
  let Lsup : ℕ → ℝ := fun m ↦
    if m = 0 then 1 else if m = 1 then l1 else if m = 2 then l2 else l3
  have hK_pos : ∀ k : ℕ, 0 ≤ Kreg k := fun k ↦ by change 0 ≤ (k : ℝ) + 1; positivity
  have hη_pos : 0 ≤ η := by change 0 ≤ 1 * (3 : ℝ)⁻¹ * ((3 : ℝ) ^ (2 * 3))⁻¹; positivity
  have hl1_pos : 0 ≤ l1 :=
    rankTreeBound_nonneg (hK_pos 1) zero_le_one (by norm_num) hη_pos
      (fun r _ _ ↦ hK_pos (r - 1)) (fun _ _ _ ↦ zero_le_one)
  have hl2_pos : 0 ≤ l2 :=
    rankTreeBound_nonneg (hK_pos 2) zero_le_one (by norm_num) hη_pos
      (fun r _ _ ↦ hK_pos (r - 1)) (fun _ _ _ ↦ by split_ifs <;> linarith)
  have hl3_pos : 0 ≤ l3 :=
    rankTreeBound_nonneg (hK_pos 3) zero_le_one (by norm_num) hη_pos
      (fun r _ _ ↦ hK_pos (r - 1)) (fun _ _ _ ↦ by split_ifs <;> linarith)
  have hL_nonneg : ∀ m ≤ 3, 0 ≤ Lsup m := fun m _ ↦ by
    change 0 ≤ if m = 0 then 1 else if m = 1 then l1 else if m = 2 then l2 else l3
    split_ifs <;> linarith
  have hrec : ∀ m, 1 ≤ m → m ≤ 3 → Lsup m ≤ rankTreeBound Kreg 1 3 η Lsup m := by
    intro m hm1 hm3
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · change l1 ≤ rankTreeBound Kreg 1 3 η Lsup 1
      have heq : rankTreeBound Kreg 1 3 η (fun _ ↦ 1) 1 = rankTreeBound Kreg 1 3 η Lsup 1 := by
        rw [rankTreeBound_apply, rankTreeBound_apply]
        refine congrArg (Kreg 1 * 1 * (3 ^ 1)⁻¹ + ·) (congrArg (η * ·)
          (Finset.sum_congr rfl fun r hr ↦ ?_))
        rw [Finset.mem_Icc] at hr
        have hr1 : r = 1 := by omega
        subst hr1
        rfl
      exact le_of_eq heq
    · change l2 ≤ rankTreeBound Kreg 1 3 η Lsup 2
      have heq : rankTreeBound Kreg 1 3 η (fun k ↦ if k = 0 then 1 else l1) 2 =
          rankTreeBound Kreg 1 3 η Lsup 2 := by
        rw [rankTreeBound_apply, rankTreeBound_apply]
        refine congrArg (Kreg 2 * 1 * (3 ^ 2)⁻¹ + ·) (congrArg (η * ·)
          (Finset.sum_congr rfl fun r hr ↦ ?_))
        rw [Finset.mem_Icc] at hr
        have hrc : r = 1 ∨ r = 2 := by omega
        rcases hrc with rfl | rfl <;> rfl
      exact le_of_eq heq
    · change l3 ≤ rankTreeBound Kreg 1 3 η Lsup 3
      have heq : rankTreeBound Kreg 1 3 η
          (fun k ↦ if k = 0 then 1 else if k = 1 then l1 else l2) 3 =
          rankTreeBound Kreg 1 3 η Lsup 3 := by
        rw [rankTreeBound_apply, rankTreeBound_apply]
        refine congrArg (Kreg 3 * 1 * (3 ^ 3)⁻¹ + ·) (congrArg (η * ·)
          (Finset.sum_congr rfl fun r hr ↦ ?_))
        rw [Finset.mem_Icc] at hr
        have hrc : r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hrc with rfl | rfl | rfl <;> rfl
      exact le_of_eq heq
  have hK_nonneg : ∀ m ≤ 3, 0 ≤ Kreg m := fun m _ ↦ hK_pos m
  have hK_le : ∀ m < 3, Kreg m ≤ (1 / 2 : ℝ) * (1 : ℝ)⁻¹ * (3 : ℝ) ^ 3 := fun m hm ↦ by
    change (m : ℝ) + 1 ≤ (1 / 2 : ℝ) * (1 : ℝ)⁻¹ * (3 : ℝ) ^ 3
    have hm_le : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
    norm_num
    linarith
  have hK_third : Kreg 3 ≤ (1 / 3 : ℝ) * (1 : ℝ)⁻¹ * (3 : ℝ) ^ 3 := by
    change (3 : ℝ) + 1 ≤ (1 / 3 : ℝ) * (1 : ℝ)⁻¹ * (3 : ℝ) ^ 3
    norm_num
  have hK_mono : ∀ r, 1 ≤ r → r ≤ 3 → Kreg (r - 1) ≤ Kreg 3 := fun r _ hr3 ↦ by
    change ((r - 1 : ℕ) : ℝ) + 1 ≤ (3 : ℝ) + 1
    have hle : (r - 1 : ℕ) ≤ 3 := by omega
    have hle' : ((r - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hle
    linarith
  have hL3_le : Lsup 3 ≤ 2 / 3 :=
    le_two_thirds_of_rankTreeBound_horizon (by omega) zero_lt_one (by norm_num)
      le_rfl hL_nonneg hK_nonneg hK_le hK_third hK_mono hrec
  let ZN : ℝ → ℝ := fun _ ↦ Lsup 3
  have hexp : SatisfiesExpansionEstimate (supOverShortCurves (fun w : ℝ ↦ |w|) ZN) :=
    satisfiesExpansionEstimate_supOverShortCurves_of_dyadicScaleRadius
      (δ₀ := 1) (C₁ := 2) (N := 3) zero_lt_one zero_lt_two
      (lt_of_le_of_lt hL3_le (by norm_num))
      (fun δ hδ _ ↦ ⟨0, by simp [le_of_lt hδ]⟩)
      (fun _ _ ↦ hL_nonneg 3 le_rfl)
      (fun _ _ ↦ le_rfl)
  exact ⟨ℝ, inferInstance, fun w ↦ |w|, ZN, Kreg, Lsup, fun _ ↦ rfl, rfl, hrec, hL3_le, hexp⟩

/-- Non-tautology witness: when complexity growth is supercritical ($K_{\mathrm{reg}}(N) = 4^N$
against expansion $\Lambda_* = 2$ at $N = 1$, so $K_{\mathrm{reg}}(1) c (\Lambda_*^1)^{-1} = 2 >
1$), the constant short-curve functional $\mathcal{Z}_1(w) = 2$ fails
`Dynamics.SatisfiesExpansionEstimate`. -/
theorem not_satisfiesExpansionEstimate_of_supercritical_complexity :
    ¬ SatisfiesExpansionEstimate
        (supOverShortCurves (fun w : ℝ ↦ |w|)
          (fun _ : ℝ ↦ ((4 : ℝ) ^ 1) * 1 * ((2 : ℝ) ^ 1)⁻¹)) := by
  let Z : ℝ → ℝ := fun _ ↦ ((4 : ℝ) ^ 1) * 1 * ((2 : ℝ) ^ 1)⁻¹
  let Lsc : ℝ → ℝ := supOverShortCurves (fun w : ℝ ↦ |w|) Z
  intro hexp
  have heq : ∀ δ > 0, Lsc δ = 2 := by
    intro δ hδ
    have hne : (shortCurveSet (fun w : ℝ ↦ |w|) δ).Nonempty := ⟨0, by simp [le_of_lt hδ]⟩
    have hle : Lsc δ ≤ 2 :=
      supOverShortCurves_le hne fun _ _ ↦ by norm_num [Z]
    have hbdd : BddAbove (Z '' shortCurveSet (fun w : ℝ ↦ |w|) δ) :=
      bddAbove_image_shortCurveSet_of_le (B := 2) fun _ _ ↦ by norm_num [Z]
    have h0 : |(0 : ℝ)| ≤ δ := by simp [le_of_lt hδ]
    have hge0 : Z 0 ≤ Lsc δ := le_supOverShortCurves (len := fun w : ℝ ↦ |w|) h0 hbdd
    have hZ0 : Z 0 = 2 := by norm_num [Z]
    linarith
  have hbdd0 : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) Lsc :=
    isBoundedUnder_ge_of_nonneg fun δ hδ ↦ by rw [heq δ hδ]; norm_num
  change SatisfiesExpansionEstimate Lsc at hexp
  rw [satisfiesExpansionEstimate_iff_exists_lt_one hbdd0] at hexp
  obtain ⟨ϑ, hϑ1, hε⟩ := hexp
  obtain ⟨δ, hδ0, _, hle⟩ := hε 1 zero_lt_one
  rw [heq δ hδ0] at hle
  linarith

end Witnesses

end Dynamics
