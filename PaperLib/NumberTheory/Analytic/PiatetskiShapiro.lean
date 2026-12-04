module

public import PaperLib.NumberTheory.Analytic.LogarithmicDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Piatetski-Shapiro Sequences and Logarithmic Counting Asymptotics

This module develops the theory of Piatetski-Shapiro subsets
$\mathcal{S}_\tau := \{\lfloor n^\tau \rfloor : n \in \mathbb{N}^+\} \subseteq \mathbb{N}^+$
($\tau \ge 1$):

- **Definition and specializations (`PaperLib.PNat.piatetskiShapiroSet`)**: $\tau = 0$ ($\{1\}$),
  $\tau = 1$ ($\mathbb{N}^+$), and $\tau = 2$ (positive perfect squares
  $\{n^2 : n \in \mathbb{N}^+\}$).
- **Injectivity and exact prefix counting
  (`PaperLib.PNat.countingFn_piatetskiShapiroSet_eq_ceil_sub_one`)**:
  proof that $n \mapsto \lfloor n^\tau \rfloor$ is strictly increasing on $\mathbb{N}^+$ for every
  $\tau \ge 1$, yielding $\mathcal{S}_\tau(m) = \max(\lceil m^{1/\tau} \rceil - 1, 0)$ alongside
  the two floor-form branches $\max(\lfloor m^{1/\tau} \rfloor - 1, 0)$ (when
  $m^{1/\tau} \in \mathbb{N}$) and $\lfloor m^{1/\tau} \rfloor$ (otherwise), where Lean uses
  truncated subtraction on $\mathbb{N}$ (so the subtraction is ordinary for $m \ge 1$).
- **Two-sided asymptotic bounds and logarithmic densities**: explicit constants
  $\tfrac{1}{2} m^{1/\tau} \le \mathcal{S}_\tau(m) \le m^{1/\tau}$ for $m \ge 2^\tau$, two-sided
  `IsBigO` equivalences $\mathcal{S}_\tau(m) \asymp m^{1/\tau}$, exact evaluations
  `PaperLib.PNat.lowerLogDensity (piatetskiShapiroSet τ) = τ⁻¹` and
  `PaperLib.PNat.upperLogDensity (piatetskiShapiroSet τ) = τ⁻¹` for all $\tau \ge 1$,
  complementary fullness $\overline{\varepsilon}(\mathcal{S}_\tau^c) = 1$ for $\tau > 1$, and the
  square specialization $\mathcal{S}_2$ of logarithmic density $1 / 2$.

## Main declarations

- `PaperLib.PNat.piatetskiShapiroSet`, `PaperLib.PNat.mem_piatetskiShapiroSet`,
  `PaperLib.PNat.piatetskiShapiroSet_zero`, `PaperLib.PNat.piatetskiShapiroSet_one`,
  `PaperLib.PNat.piatetskiShapiroSet_two_eq_squares`: Piatetski-Shapiro sets and boundary
  specializations.
- `PaperLib.PNat.one_le_floor_rpow`, `PaperLib.PNat.floor_rpow_strictMono`,
  `PaperLib.PNat.floor_rpow_lt_iff`: positivity, strict monotonicity, and threshold equivalence
  for $n \mapsto \lfloor n^\tau \rfloor$.
- `PaperLib.PNat.countingFn_piatetskiShapiroSet_eq_ceil_sub_one`,
  `PaperLib.PNat.countingFn_piatetskiShapiroSet_eq_sub_one`,
  `PaperLib.PNat.countingFn_piatetskiShapiroSet_eq_floor`: exact closed-form formulas for
  $\mathcal{S}_\tau(m)$ for all $\tau \ge 1$ and $m \in \mathbb{N}$.
- `PaperLib.PNat.countingFn_piatetskiShapiroSet_le`,
  `PaperLib.PNat.le_countingFn_piatetskiShapiroSet`,
  `PaperLib.PNat.countingFn_piatetskiShapiroSet_isBigO`,
  `PaperLib.PNat.rpow_inv_isBigO_countingFn_piatetskiShapiroSet`: two-sided asymptotic equivalence
  $\mathcal{S}_\tau(m) \asymp m^{1/\tau}$.
- `PaperLib.PNat.lowerLogDensity_piatetskiShapiroSet`,
  `PaperLib.PNat.upperLogDensity_piatetskiShapiroSet`,
  `PaperLib.PNat.upperLogDensity_piatetskiShapiroSet_compl`,
  `PaperLib.PNat.upperLogDensity_piatetskiShapiroSet_two`,
  `PaperLib.PNat.lowerLogDensity_piatetskiShapiroSet_two`: exact lower and upper logarithmic
  densities and perfect-square specialization.
-/

public section

open Asymptotics Filter Real Set
open scoped Topology

namespace PaperLib.PNat

open _root_.PNat

/-! ### Piatetski-Shapiro Sets and Specializations -/

section PiatetskiShapiroDefs

/-- Piatetski-Shapiro set $\mathcal{S}_\tau := \{\lfloor n^\tau \rfloor : n \in \mathbb{N}^+\}$
embedded in $\mathbb{N}^+$. -/
def piatetskiShapiroSet (τ : ℝ) : Set ℕ+ :=
  {v : ℕ+ | ∃ n : ℕ+, Nat.floor ((n : ℝ) ^ τ) = (v : ℕ)}

/-- Definitional unfolding of `PaperLib.PNat.piatetskiShapiroSet`. -/
theorem piatetskiShapiroSet_def (τ : ℝ) :
    piatetskiShapiroSet τ = {v : ℕ+ | ∃ n : ℕ+, Nat.floor ((n : ℝ) ^ τ) = (v : ℕ)} := by
  rw [piatetskiShapiroSet]

/-- Membership characterization for `PaperLib.PNat.piatetskiShapiroSet`. -/
@[simp, grind =]
theorem mem_piatetskiShapiroSet {τ : ℝ} {v : ℕ+} :
    v ∈ piatetskiShapiroSet τ ↔ ∃ n : ℕ+, Nat.floor ((n : ℝ) ^ τ) = (v : ℕ) := by
  rw [piatetskiShapiroSet]; rfl

/-- At exponent $\tau = 0$, every element $\lfloor n^0 \rfloor$ equals $1$. -/
@[simp]
theorem piatetskiShapiroSet_zero : piatetskiShapiroSet 0 = {1} := by
  ext v
  simp only [mem_piatetskiShapiroSet, Real.rpow_zero, Nat.floor_one, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hv⟩
    exact PNat.coe_injective hv.symm
  · rintro rfl
    exact ⟨1, rfl⟩

/-- At exponent $\tau = 1$, $\mathcal{S}_1 = \mathbb{N}^+$. -/
@[simp]
theorem piatetskiShapiroSet_one : piatetskiShapiroSet 1 = Set.univ := by
  ext v
  simp only [mem_piatetskiShapiroSet, Real.rpow_one, Nat.floor_natCast, Set.mem_univ, iff_true]
  exact ⟨v, rfl⟩

/-- At exponent $\tau = 2$, $\mathcal{S}_2$ coincides with the set of positive perfect squares. -/
theorem piatetskiShapiroSet_two_eq_squares :
    piatetskiShapiroSet 2 = {v : ℕ+ | ∃ n : ℕ+, n ^ 2 = v} := by
  ext v
  simp only [mem_piatetskiShapiroSet, Set.mem_ofPred_eq]
  have hcast : ∀ n : ℕ+, Nat.floor ((n : ℝ) ^ (2 : ℝ)) = ((n ^ 2 : ℕ+) : ℕ) := fun n ↦ by
    rw [Real.rpow_two, ← Nat.cast_pow, Nat.floor_natCast, PNat.pow_coe]
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
  · rw [hcast] at hn
    exact PNat.coe_injective hn
  · rw [hcast, hn]

end PiatetskiShapiroDefs

/-! ### Injectivity and Exact Counting Function Formula -/

section CountingFormula

/-- Every Piatetski-Shapiro value $\lfloor n^\tau \rfloor$ ($n \in \mathbb{N}^+$, $\tau \ge 0$)
is at least $1$. -/
theorem one_le_floor_rpow {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ+) :
    1 ≤ Nat.floor ((n : ℝ) ^ τ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  exact Nat.le_floor (by exact_mod_cast Real.one_le_rpow hn1 hτ)

/-- For $\tau \ge 1$, the map $n \mapsto \lfloor n^\tau \rfloor$ is strictly increasing on
$\mathbb{N}^+$. -/
theorem floor_rpow_strictMono {τ : ℝ} (hτ : 1 ≤ τ) :
    StrictMono (fun n : ℕ+ ↦ Nat.floor ((n : ℝ) ^ τ)) := by
  intro a b hab
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast a.pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hτ_sub : 0 ≤ τ - 1 := sub_nonneg.mpr hτ
  have ha1_rpow : (1 : ℝ) ≤ (a : ℝ) ^ (τ - 1) := Real.one_le_rpow ha1 hτ_sub
  have hab_real : ((a : ℝ) + 1) ≤ (b : ℝ) := by
    have : (a : ℕ) + 1 ≤ (b : ℕ) := hab
    exact_mod_cast this
  have hpow_step : (a : ℝ) ^ τ + 1 ≤ (b : ℝ) ^ τ := by
    have hsplit_a : (a : ℝ) ^ τ = (a : ℝ) * (a : ℝ) ^ (τ - 1) := by
      conv_lhs => rw [show τ = 1 + (τ - 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]
    have hsplit_a1 : ((a : ℝ) + 1) ^ τ = ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ (τ - 1) := by
      conv_lhs =>
        rw [show τ = 1 + (τ - 1) by ring, Real.rpow_add (by positivity : (0 : ℝ) < a + 1),
          Real.rpow_one]
    have hmono1 : (a : ℝ) ^ (τ - 1) ≤ ((a : ℝ) + 1) ^ (τ - 1) :=
      Real.rpow_le_rpow ha_pos.le (by linarith) hτ_sub
    have hmono2 : ((a : ℝ) + 1) ^ τ ≤ (b : ℝ) ^ τ :=
      Real.rpow_le_rpow (by positivity) hab_real (zero_le_one.trans hτ)
    calc (a : ℝ) ^ τ + 1
        = (a : ℝ) * (a : ℝ) ^ (τ - 1) + 1 := by rw [hsplit_a]
      _ ≤ (a : ℝ) * (a : ℝ) ^ (τ - 1) + (a : ℝ) ^ (τ - 1) := add_le_add_right ha1_rpow _
      _ = ((a : ℝ) + 1) * (a : ℝ) ^ (τ - 1) := by ring
      _ ≤ ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ (τ - 1) :=
          mul_le_mul_of_nonneg_left hmono1 (by positivity)
      _ = ((a : ℝ) + 1) ^ τ := hsplit_a1.symm
      _ ≤ (b : ℝ) ^ τ := hmono2
  have hle_succ : ((Nat.floor ((a : ℝ) ^ τ) + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ τ := by
    have hfl : (Nat.floor ((a : ℝ) ^ τ) : ℝ) ≤ (a : ℝ) ^ τ :=
      Nat.floor_le (Real.rpow_nonneg ha_pos.le τ)
    push_cast
    linarith
  exact Nat.lt_of_succ_le (Nat.le_floor hle_succ)

/-- Threshold equivalence $\lfloor n^\tau \rfloor < m \iff n < m^{1/\tau}$ for $\tau \ge 1$,
$n \in \mathbb{N}^+$, and $m \in \mathbb{N}$. -/
theorem floor_rpow_lt_iff {τ : ℝ} (hτ : 1 ≤ τ) (n : ℕ+) (m : ℕ) :
    Nat.floor ((n : ℝ) ^ τ) < m ↔ (n : ℝ) < (m : ℝ) ^ τ⁻¹ := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [Nat.floor_lt (Real.rpow_nonneg hn_nonneg τ)]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, Real.zero_rpow (inv_ne_zero hτ_pos.ne')]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ τ := Real.one_le_rpow hn1 hτ_pos.le
    constructor <;> intro h <;> linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hinv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ_pos
    calc (n : ℝ) ^ τ < (m : ℝ)
        ↔ ((n : ℝ) ^ τ) ^ τ⁻¹ < (m : ℝ) ^ τ⁻¹ :=
          (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hn_nonneg τ) hm_nonneg hinv_pos).symm
      _ ↔ (n : ℝ) < (m : ℝ) ^ τ⁻¹ := by
          rw [← Real.rpow_mul hn_nonneg, mul_inv_cancel₀ hτ_pos.ne', Real.rpow_one]

/-- Exact closed-form evaluation $\mathcal{S}_\tau(m) = \max(\lceil m^{1/\tau} \rceil - 1, 0)$
(using truncated subtraction on $\mathbb{N}$, equal to $\lceil m^{1/\tau} \rceil - 1$ for
$m \ge 1$) for all $\tau \ge 1$ and $m \in \mathbb{N}$. -/
theorem countingFn_piatetskiShapiroSet_eq_ceil_sub_one {τ : ℝ} (hτ : 1 ≤ τ) (m : ℕ) :
    countingFn (piatetskiShapiroSet τ) m = Nat.ceil ((m : ℝ) ^ τ⁻¹) - 1 := by
  have hτ_pos : 0 ≤ τ := zero_le_one.trans hτ
  let k₀ : ℕ := Nat.ceil ((m : ℝ) ^ τ⁻¹) - 1
  let f : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ τ)
  have hf_inj : Set.InjOn f (Set.Icc 1 k₀) := fun a ha b hb hab ↦ by
    let a' : ℕ+ := ⟨a, (Set.mem_Icc.mp ha).1⟩
    let b' : ℕ+ := ⟨b, (Set.mem_Icc.mp hb).1⟩
    exact congrArg PNat.val
      ((floor_rpow_strictMono hτ).injective (a₁ := a') (a₂ := b') hab)
  have hiff : ∀ n : ℕ+, (n : ℝ) < (m : ℝ) ^ τ⁻¹ ↔ (n : ℕ) ∈ Set.Icc 1 k₀ := by
    intro n
    rw [Set.mem_Icc, ← Nat.lt_ceil]
    have hnpos : 1 ≤ (n : ℕ) := n.pos
    constructor
    · intro hlt
      exact ⟨hnpos, by omega⟩
    · rintro ⟨_, hle⟩
      have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) ^ τ⁻¹) := by omega
      omega
  have himg : ((PNat.val : ℕ+ → ℕ) '' (piatetskiShapiroSet τ ∩ {v : ℕ+ | (v : ℕ) < m})) =
      f '' Set.Icc 1 k₀ := by
    ext v
    simp only [Set.mem_image, Set.mem_inter_iff, mem_piatetskiShapiroSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨⟨n, hn⟩, hwm⟩, rfl⟩
      have hvm : f (n : ℕ) < m := by dsimp [f]; rw [hn]; exact hwm
      have hn_lt : (n : ℝ) < (m : ℝ) ^ τ⁻¹ := (floor_rpow_lt_iff hτ n m).mp hvm
      exact ⟨n, (hiff n).mp hn_lt, hn⟩
    · rintro ⟨n, hnIcc, hfv⟩
      have hn1 : 1 ≤ n := (Set.mem_Icc.mp hnIcc).1
      let n' : ℕ+ := ⟨n, hn1⟩
      have hv1 : 1 ≤ v := by rw [← hfv]; exact one_le_floor_rpow hτ_pos n'
      let w : ℕ+ := ⟨v, hv1⟩
      have hw_lt : (w : ℕ) < m := by
        change v < m
        rw [← hfv]
        exact (floor_rpow_lt_iff hτ n' m).mpr ((hiff n').mpr hnIcc)
      exact ⟨w, ⟨⟨n', hfv⟩, hw_lt⟩, rfl⟩
  rw [countingFn_eq_prefixCard, Dynamics.prefixCard_def]
  have himg_eq : ((PNat.val : ℕ+ → ℕ) '' piatetskiShapiroSet τ) ∩ Set.Iio m =
      ((PNat.val : ℕ+ → ℕ) '' (piatetskiShapiroSet τ ∩ {v : ℕ+ | (v : ℕ) < m})) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hwm⟩
      exact ⟨w, ⟨hw, hwm⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwm⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hwm⟩
  rw [himg_eq, himg, hf_inj.ncard_image, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Exact counting formula $\mathcal{S}_\tau(m) = \max(\lfloor m^{1/\tau} \rfloor - 1, 0)$
(using truncated subtraction on $\mathbb{N}$, equal to $\lfloor m^{1/\tau} \rfloor - 1$ for
$m \ge 1$) when $m^{1/\tau} \in \mathbb{N}$ ($\tau \ge 1$). -/
theorem countingFn_piatetskiShapiroSet_eq_sub_one {τ : ℝ} (hτ : 1 ≤ τ) {m : ℕ}
    (hm : ∃ k : ℕ, (k : ℝ) = (m : ℝ) ^ τ⁻¹) :
    countingFn (piatetskiShapiroSet τ) m = Nat.floor ((m : ℝ) ^ τ⁻¹) - 1 := by
  rcases hm with ⟨k, hk⟩
  rw [countingFn_piatetskiShapiroSet_eq_ceil_sub_one hτ m, ← hk, Nat.ceil_natCast,
    Nat.floor_natCast]

/-- Exact counting formula $\mathcal{S}_\tau(m) = \lfloor m^{1/\tau} \rfloor$ when
$m^{1/\tau} \notin \mathbb{N}$ ($\tau \ge 1$). -/
theorem countingFn_piatetskiShapiroSet_eq_floor {τ : ℝ} (hτ : 1 ≤ τ) {m : ℕ}
    (hm : ¬ ∃ k : ℕ, (k : ℝ) = (m : ℝ) ^ τ⁻¹) :
    countingFn (piatetskiShapiroSet τ) m = Nat.floor ((m : ℝ) ^ τ⁻¹) := by
  rw [countingFn_piatetskiShapiroSet_eq_ceil_sub_one hτ m]
  have hnonneg : 0 ≤ (m : ℝ) ^ τ⁻¹ := Real.rpow_nonneg (Nat.cast_nonneg m) τ⁻¹
  have hfl_le : (Nat.floor ((m : ℝ) ^ τ⁻¹) : ℝ) ≤ (m : ℝ) ^ τ⁻¹ := Nat.floor_le hnonneg
  have hfl_lt : (Nat.floor ((m : ℝ) ^ τ⁻¹) : ℝ) < (m : ℝ) ^ τ⁻¹ :=
    lt_of_le_of_ne hfl_le fun heq ↦ hm ⟨Nat.floor ((m : ℝ) ^ τ⁻¹), heq⟩
  have hlt_fl_succ : (m : ℝ) ^ τ⁻¹ < ((Nat.floor ((m : ℝ) ^ τ⁻¹) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hceil_gt : Nat.floor ((m : ℝ) ^ τ⁻¹) < Nat.ceil ((m : ℝ) ^ τ⁻¹) := Nat.lt_ceil.mpr hfl_lt
  have hceil_le : Nat.ceil ((m : ℝ) ^ τ⁻¹) ≤ Nat.floor ((m : ℝ) ^ τ⁻¹) + 1 :=
    Nat.ceil_le.mpr hlt_fl_succ.le
  omega

/-- Upper bound $\mathcal{S}_\tau(m) \le m^{1/\tau}$ for all $\tau \ge 1$ and $m \in \mathbb{N}$. -/
theorem countingFn_piatetskiShapiroSet_le {τ : ℝ} (hτ : 1 ≤ τ) (m : ℕ) :
    (countingFn (piatetskiShapiroSet τ) m : ℝ) ≤ (m : ℝ) ^ τ⁻¹ := by
  by_cases hm : ∃ k : ℕ, (k : ℝ) = (m : ℝ) ^ τ⁻¹
  · rw [countingFn_piatetskiShapiroSet_eq_sub_one hτ hm]
    have hnonneg : 0 ≤ (m : ℝ) ^ τ⁻¹ := Real.rpow_nonneg (Nat.cast_nonneg m) τ⁻¹
    exact le_trans (by exact_mod_cast Nat.sub_le _ 1) (Nat.floor_le hnonneg)
  · rw [countingFn_piatetskiShapiroSet_eq_floor hτ hm]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) τ⁻¹)

/-- Lower bound $\tfrac{1}{2} m^{1/\tau} \le \mathcal{S}_\tau(m)$ for all $\tau \ge 1$ and
$m \ge 2^\tau$. -/
theorem le_countingFn_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) {m : ℕ}
    (hm : (2 : ℝ) ^ τ ≤ (m : ℝ)) :
    (1 / 2 : ℝ) * (m : ℝ) ^ τ⁻¹ ≤ (countingFn (piatetskiShapiroSet τ) m : ℝ) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hinv_nonneg : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ_pos.le
  have h2_le : (2 : ℝ) ≤ (m : ℝ) ^ τ⁻¹ := by
    calc (2 : ℝ) = ((2 : ℝ) ^ τ) ^ τ⁻¹ := by
            rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hτ_pos.ne', Real.rpow_one]
      _ ≤ (m : ℝ) ^ τ⁻¹ := Real.rpow_le_rpow (by positivity) hm hinv_nonneg
  by_cases hex : ∃ k : ℕ, (k : ℝ) = (m : ℝ) ^ τ⁻¹
  · rw [countingFn_piatetskiShapiroSet_eq_sub_one hτ hex]
    rcases hex with ⟨k, hk⟩
    rw [← hk, Nat.floor_natCast]
    have hk2 : 2 ≤ k := by exact_mod_cast (hk.symm ▸ h2_le)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  · rw [countingFn_piatetskiShapiroSet_eq_floor hτ hex]
    have hlt : (m : ℝ) ^ τ⁻¹ - 1 < (Nat.floor ((m : ℝ) ^ τ⁻¹) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((m : ℝ) ^ τ⁻¹)]
    linarith

end CountingFormula

/-! ### Asymptotics and Exact Logarithmic Densities -/

section AsymptoticsAndLogDensity

/-- Asymptotic upper bound $\mathcal{S}_\tau(m) = O(m^{1/\tau})$ for $\tau \ge 1$. -/
theorem countingFn_piatetskiShapiroSet_isBigO {τ : ℝ} (hτ : 1 ≤ τ) :
    (fun m : ℕ ↦ (countingFn (piatetskiShapiroSet τ) m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ τ⁻¹ :=
  IsBigO.of_bound 1 (Eventually.of_forall fun m ↦ by
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) τ⁻¹)]
    exact countingFn_piatetskiShapiroSet_le hτ m)

/-- Asymptotic lower bound $m^{1/\tau} = O(\mathcal{S}_\tau(m))$ for $\tau \ge 1$. -/
theorem rpow_inv_isBigO_countingFn_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) :
    (fun m : ℕ ↦ (m : ℝ) ^ τ⁻¹) =O[atTop]
      fun m : ℕ ↦ (countingFn (piatetskiShapiroSet τ) m : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ τ)
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop M] with m hm
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) τ⁻¹),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm_real : (2 : ℝ) ^ τ ≤ (m : ℝ) := hM.trans (by exact_mod_cast hm)
  linarith [le_countingFn_piatetskiShapiroSet hτ hm_real]

/-- Upper logarithmic density of $\mathcal{S}_\tau$ equals $1 / \tau$ for every $\tau \ge 1$. -/
theorem upperLogDensity_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) :
    upperLogDensity (piatetskiShapiroSet τ) = τ⁻¹ := by
  refine le_antisymm ?_ ?_
  · exact upperLogDensity_le_of_isBigO_rpow (inv_nonneg.mpr (zero_le_one.trans hτ))
      (countingFn_piatetskiShapiroSet_isBigO hτ)
  · calc τ⁻¹ ≤ lowerLogDensity (piatetskiShapiroSet τ) :=
          le_lowerLogDensity_of_rpow_isBigO (rpow_inv_isBigO_countingFn_piatetskiShapiroSet hτ)
      _ ≤ upperLogDensity (piatetskiShapiroSet τ) :=
          lowerLogDensity_le_upperLogDensity _

/-- Lower logarithmic density of $\mathcal{S}_\tau$ equals $1 / \tau$ for every $\tau \ge 1$. -/
theorem lowerLogDensity_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) :
    lowerLogDensity (piatetskiShapiroSet τ) = τ⁻¹ :=
  le_antisymm
    ((lowerLogDensity_le_upperLogDensity _).trans_eq (upperLogDensity_piatetskiShapiroSet hτ))
    (le_lowerLogDensity_of_rpow_isBigO (rpow_inv_isBigO_countingFn_piatetskiShapiroSet hτ))

/-- For $\tau > 1$, the complement $\mathbb{N}^+ \setminus \mathcal{S}_\tau$ has full upper
logarithmic density $1$. -/
theorem upperLogDensity_piatetskiShapiroSet_compl {τ : ℝ} (hτ : 1 < τ) :
    upperLogDensity (piatetskiShapiroSet τ)ᶜ = 1 :=
  upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one
    (by rw [lowerLogDensity_piatetskiShapiroSet hτ.le]; exact inv_lt_one_of_one_lt₀ hτ)

/-- The set of positive perfect squares $\mathcal{S}_2$ has upper logarithmic density $1 / 2$. -/
theorem upperLogDensity_piatetskiShapiroSet_two :
    upperLogDensity (piatetskiShapiroSet 2) = 1 / 2 := by
  simpa [one_div] using upperLogDensity_piatetskiShapiroSet (τ := 2) (by norm_num)

/-- The set of positive perfect squares $\mathcal{S}_2$ has lower and upper logarithmic
density $1 / 2$. -/
theorem lowerLogDensity_piatetskiShapiroSet_two :
    lowerLogDensity (piatetskiShapiroSet 2) = 1 / 2 ∧
      upperLogDensity (piatetskiShapiroSet 2) = 1 / 2 := by
  have h1 : lowerLogDensity (piatetskiShapiroSet 2) = 1 / 2 := by
    simpa [one_div] using lowerLogDensity_piatetskiShapiroSet (τ := 2) (by norm_num)
  exact ⟨h1, upperLogDensity_piatetskiShapiroSet_two⟩

end AsymptoticsAndLogDensity

end PaperLib.PNat
