module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors

/-!
# Nearest-Integer Floor Identities and One-Dimensional Kronecker Discrepancy

This module develops nearest-integer rounding identities and the one-dimensional $N$-discrepancy
`Real.discrepancy1D` of Kronecker sequences $(n\alpha)_{0 \le n < N}$ modulo $1$:

1. **Nearest-integer scaling and floor-additivity lemmas (`Real`)**:
   submultiplicativity under integer and natural scaling (`Real.distInt_intCast_mul_le`,
   `Real.distInt_mul_natCast_le`), additivity of $\lfloor a + b \rfloor$ when
   $\|a\| < \|b\|$ (`Real.floor_add_of_distInt_lt`), and linearity of $\lfloor n a + 1/2 \rfloor$
   when $2 n \|a\| < 1$ (`Real.floor_natCast_mul_add_half`).
2. **One-dimensional Kronecker discrepancy (`Real.discrepancy1D`)**:
   definition, bounds $0 \le D_N(\alpha) \le 1$, integer-shift periodicity, interval and
   nearest-integer counting estimates (`Real.card_filter_fract_sub_le_discrepancy1D`,
   `Real.card_filter_distInt_lt_le_discrepancy1D`), simultaneous fractional-part and
   modular-floor distribution (`Real.card_filter_fract_floor_modEq_sub_le`), the
   Erd\H{o}s--Tur\'an upper bound (`Real.discrepancy1D_le_erdos_turan`), and an explicit upper
   bound for the rational average $\sum_{0 \le d < q^m} D_N(d / q^m)$
   (`Real.sum_range_discrepancy1D_div_le`).

All results are proved under standard Lean axioms.

## Main declarations

- `Real.distInt_intCast_mul_le`, `Real.distInt_mul_natCast_le`: scaling bounds for `Real.distInt`.
- `Real.floor_add_of_distInt_lt`, `Real.floor_natCast_mul_add_half`: nearest-integer floor
  identities.
- `Real.discrepancy1D`, `Real.discrepancy1D_def`, `Real.discrepancy1D_nonneg`,
  `Real.discrepancy1D_le_one`, `Real.discrepancy1D_add_intCast`: one-dimensional Kronecker
  discrepancy and its basic API.
- `Real.abs_card_filter_fract_div_sub_le_discrepancy1D`,
  `Real.card_filter_fract_sub_le_discrepancy1D`,
  `Real.card_filter_distInt_lt_le_discrepancy1D`,
  `Real.card_filter_fract_floor_modEq_sub_le`: counting estimates via `Real.discrepancy1D`.
- `Real.discrepancy1D_le_erdos_turan`: Erd\H{o}s--Tur\'an bound for `Real.discrepancy1D`.
- `Real.sum_range_discrepancy1D_div_le`: explicit upper bound for the rational discrepancy average
  over denominators $q^m$.
-/

public section

namespace Real

/-! ### Nearest-integer scaling and floor identities -/

/-- Integer-scaling submultiplicativity $\|m a\| \le |m|\,\|a\|$ for `Real.distInt`. -/
theorem distInt_intCast_mul_le (m : ℤ) (a : ℝ) :
    distInt ((m : ℝ) * a) ≤ |(m : ℝ)| * distInt a := by
  calc distInt ((m : ℝ) * a)
      ≤ |(m : ℝ) * a - ((m * round a : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(m : ℝ) * (a - round a)| := by push_cast; ring_nf
    _ = |(m : ℝ)| * distInt a := by rw [abs_mul, distInt_def]

/-- Right natural-scaling submultiplicativity $\|a n\| \le n\,\|a\|$ for `Real.distInt`. -/
theorem distInt_mul_natCast_le (a : ℝ) (n : ℕ) :
    distInt (a * (n : ℝ)) ≤ (n : ℝ) * distInt a := by
  rw [mul_comm]
  have h := distInt_intCast_mul_le (n : ℤ) a
  simpa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h

private lemma abs_sub_floor_add_half (a : ℝ) : |a - (⌊a + 1 / 2⌋ : ℝ)| = distInt a := by
  set k : ℤ := ⌊a + 1 / 2⌋
  have hk1 : (k : ℝ) ≤ a + 1 / 2 := Int.floor_le (a + 1 / 2)
  have hk2 : a + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (a + 1 / 2)
  have habs : |a - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← distInt_eq_abs_of_abs_le_half habs, distInt_sub_intCast]

/-- Floor-additivity under nearest-integer separation: if $\|a\| < \|b\|$, then
$\lfloor a + b \rfloor = \lfloor a + 1/2 \rfloor + \lfloor b \rfloor$. -/
theorem floor_add_of_distInt_lt {a b : ℝ} (h : distInt a < distInt b) :
    ⌊a + b⌋ = ⌊a + 1 / 2⌋ + ⌊b⌋ := by
  set k : ℤ := ⌊a + 1 / 2⌋
  set m : ℤ := ⌊b⌋
  obtain ⟨hδ1, hδ2⟩ := abs_lt.mp ((abs_sub_floor_add_half a).symm ▸ h)
  have hm1 : (m : ℝ) ≤ b := Int.floor_le b
  have hm2 : b < (m : ℝ) + 1 := Int.lt_floor_add_one b
  have hb1 : distInt b ≤ b - (m : ℝ) := by
    have h1 := distInt_le_abs_sub_int b m
    rwa [abs_of_nonneg (by linarith)] at h1
  have hb2 : distInt b ≤ (m : ℝ) + 1 - b := by
    have h2 := distInt_le_abs_sub_int b (m + 1)
    push_cast at h2
    rw [abs_of_neg (by linarith)] at h2
    linarith
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Linearity of nearest-integer rounding under small scaling: if $2 n \|a\| < 1$, then
$\lfloor n a + 1/2 \rfloor = n \lfloor a + 1/2 \rfloor$. -/
theorem floor_natCast_mul_add_half {n : ℕ} {a : ℝ} (h : 2 * (n : ℝ) * distInt a < 1) :
    ⌊(n : ℝ) * a + 1 / 2⌋ = (n : ℤ) * ⌊a + 1 / 2⌋ := by
  set k : ℤ := ⌊a + 1 / 2⌋
  have hmul : |(n : ℝ) * (a - (k : ℝ))| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_floor_add_half a]
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.mp hmul
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-! ### One-dimensional Kronecker discrepancy and basic API -/

/-- The one-dimensional $N$-discrepancy of the Kronecker sequence $(n\alpha)_{0 \le n < N}$
modulo $1$:
$$D_N(\alpha) = \sup_{\substack{0 \le x \le 1 \\ y \in \mathbb{R}}}
\left|\frac{1}{N}\,\#\{0 \le n < N : \{n\alpha - y\} \in [0, x)\} - x\right|.$$ -/
noncomputable def discrepancy1D (N : ℕ) (α : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ,
    d = |(((Finset.range N).filter fun n : ℕ ↦
      Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ) - x|}

/-- Definitional equality for `Real.discrepancy1D`. -/
theorem discrepancy1D_def (N : ℕ) (α : ℝ) :
    discrepancy1D N α =
      sSup {d : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ,
        d = |(((Finset.range N).filter fun n : ℕ ↦
          Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ) - x|} := by rfl

private lemma discrepancy1D_set_nonempty (N : ℕ) (α : ℝ) :
    ({d : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ,
      d = |(((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ) - x|}).Nonempty :=
  ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, by simp⟩

private lemma discrepancy1D_mem_le_one {N : ℕ} {α d : ℝ}
    (hd : d ∈ {d : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ,
      d = |(((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ) - x|}) :
    d ≤ 1 := by
  rcases hd with ⟨x, ⟨hx0, hx1⟩, y, rfl⟩
  set c : ℝ := (((Finset.range N).filter fun n : ℕ ↦
    Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    by_cases hN : N = 0
    · simp [c, hN]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma discrepancy1D_set_bddAbove (N : ℕ) (α : ℝ) :
    BddAbove {d : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ,
      d = |(((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ) - x|} :=
  ⟨1, fun _ hd ↦ discrepancy1D_mem_le_one hd⟩

/-- The one-dimensional discrepancy `Real.discrepancy1D` is nonnegative. -/
theorem discrepancy1D_nonneg (N : ℕ) (α : ℝ) : 0 ≤ discrepancy1D N α := by
  rw [discrepancy1D_def]
  exact le_csSup (discrepancy1D_set_bddAbove N α) ⟨0, ⟨le_rfl, zero_le_one⟩, 0, by simp⟩

/-- The one-dimensional discrepancy `Real.discrepancy1D` is at most $1$. -/
theorem discrepancy1D_le_one (N : ℕ) (α : ℝ) : discrepancy1D N α ≤ 1 := by
  rw [discrepancy1D_def]
  exact csSup_le (discrepancy1D_set_nonempty N α) fun _ hd ↦ discrepancy1D_mem_le_one hd

/-- Integer-translation invariance $D_N(\alpha + m) = D_N(\alpha)$ of `Real.discrepancy1D`. -/
@[simp, grind =]
theorem discrepancy1D_add_intCast (N : ℕ) (α : ℝ) (m : ℤ) :
    discrepancy1D N (α + m) = discrepancy1D N α := by
  simp only [discrepancy1D_def]
  congr 1
  ext d
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ exists_congr fun y ↦ ?_
  have hfilt : (Finset.range N).filter (fun n : ℕ ↦
      Int.fract ((n : ℝ) * (α + (m : ℝ)) - y) ∈ Set.Ico (0 : ℝ) x) =
      (Finset.range N).filter (fun n : ℕ ↦
      Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x) := by
    refine Finset.filter_congr fun n _ ↦ ?_
    have heq : (n : ℝ) * (α + (m : ℝ)) - y = ((n : ℝ) * α - y) + (((n : ℤ) * m : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, Int.fract_add_intCast]
  rw [hfilt]

/-- Pointwise normalized counting error bounded by `Real.discrepancy1D`. -/
theorem abs_card_filter_fract_div_sub_le_discrepancy1D (N : ℕ) (α : ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (y : ℝ) :
    |(((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) / (N : ℝ) - x| ≤
      discrepancy1D N α := by
  rw [discrepancy1D_def]
  exact le_csSup (discrepancy1D_set_bddAbove N α) ⟨x, ⟨hx0, hx1⟩, y, rfl⟩

/-- Unnormalized interval counting error bounded by $N \cdot D_N(\alpha)$: for every
$0 \le x \le 1$ and $y \in \mathbb{R}$,
$$\bigl|\#\{0 \le n < N : \{n\alpha - y\} \in [0, x)\} - x N\bigr| \le N D_N(\alpha).$$ -/
theorem card_filter_fract_sub_le_discrepancy1D (N : ℕ) (α : ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (y : ℝ) :
    |(((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ) - x * (N : ℝ)| ≤
      (N : ℝ) * discrepancy1D N α := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set c : ℝ := (((Finset.range N).filter fun n : ℕ ↦
    Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ)
  have hmul := mul_le_mul_of_nonneg_left
    (abs_card_filter_fract_div_sub_le_discrepancy1D N α hx0 hx1 y) hNpos.le
  change (N : ℝ) * |c / (N : ℝ) - x| ≤ (N : ℝ) * discrepancy1D N α at hmul
  rw [← abs_of_pos hNpos, ← abs_mul, abs_of_pos hNpos] at hmul
  have heq : (N : ℝ) * (c / (N : ℝ) - x) = c - x * (N : ℝ) := by field_simp
  rwa [heq] at hmul

/-! ### Counting small nearest-integer distances and modular-floor intervals -/

/-- Upper bound for the number of $0 \le n < N$ with $\|n\alpha + \beta\| < \delta$:
for $0 \le \delta \le 1/2$,
$$\#\{0 \le n < N : \|n\alpha + \beta\| < \delta\} \le N D_N(\alpha) + 2\delta N.$$ -/
theorem card_filter_distInt_lt_le_discrepancy1D (N : ℕ) (α β : ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.range N).filter fun n : ℕ ↦ distInt ((n : ℝ) * α + β) < δ).card : ℝ) ≤
      (N : ℝ) * discrepancy1D N α + 2 * δ * (N : ℝ) := by
  have hsub : ((Finset.range N).filter fun n : ℕ ↦ distInt ((n : ℝ) * α + β) < δ) ⊆
      ((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - (-β - δ)) ∈ Set.Ico (0 : ℝ) (2 * δ)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨m, hm⟩ := exists_int_distInt_eq ((n : ℝ) * α + β)
    obtain ⟨h1, h2⟩ := abs_lt.mp (hm ▸ hn.2)
    have hfloor : ⌊(n : ℝ) * α - (-β - δ)⌋ = m :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfract : Int.fract ((n : ℝ) * α - (-β - δ)) = (n : ℝ) * α + β - (m : ℝ) + δ := by
      rw [Int.fract, hfloor]; linarith
    rw [hfract, Set.mem_Ico]
    exact ⟨by linarith, by linarith⟩
  have hcard : (((Finset.range N).filter fun n : ℕ ↦ distInt ((n : ℝ) * α + β) < δ).card : ℝ) ≤
      (((Finset.range N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α - (-β - δ)) ∈ Set.Ico (0 : ℝ) (2 * δ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hupper := (abs_le.mp (card_filter_fract_sub_le_discrepancy1D N α (x := 2 * δ)
    (by linarith) (by linarith) (-β - δ))).2
  linarith

private lemma fract_div_eq_iff_fract_and_modEq (z : ℝ) {t T ℓ L : ℕ} (ht : t < T) (hℓ : ℓ < L) :
    ((t : ℝ) / (T : ℝ) ≤ Int.fract z ∧
      Int.fract z < ((t : ℝ) + 1) / (T : ℝ) ∧
      ⌊z⌋ ≡ (ℓ : ℤ) [ZMOD (L : ℤ)]) ↔
    Int.fract (z / (L : ℝ)) ∈
      Set.Ico (((ℓ : ℝ) + (t : ℝ) / (T : ℝ)) / (L : ℝ))
        (((ℓ : ℝ) + ((t : ℝ) + 1) / (T : ℝ)) / (L : ℝ)) := by
  have hLpos_nat : 0 < L := Nat.zero_lt_of_lt hℓ
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos_nat
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  set q : ℤ := ⌊z⌋ / (L : ℤ)
  set r : ℤ := ⌊z⌋ % (L : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg ⌊z⌋ (by exact_mod_cast hLpos_nat.ne')
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos ⌊z⌋ (by exact_mod_cast hLpos_nat)
  have hdivmod : ⌊z⌋ = (L : ℤ) * q + r := (Int.mul_ediv_add_emod ⌊z⌋ (L : ℤ)).symm
  have hdecomp : z / (L : ℝ) = (q : ℝ) + ((r : ℝ) + Int.fract z) / (L : ℝ) := by
    have hz : z = (⌊z⌋ : ℝ) + Int.fract z := by rw [Int.fract]; ring
    conv_lhs => rw [hz, hdivmod]
    push_cast; field_simp; ring
  have hf0 : 0 ≤ Int.fract z := Int.fract_nonneg z
  have hf1 : Int.fract z < 1 := Int.fract_lt_one z
  have hfrac0 : 0 ≤ ((r : ℝ) + Int.fract z) / (L : ℝ) := by
    have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    positivity
  have hfrac1 : ((r : ℝ) + Int.fract z) / (L : ℝ) < 1 := by
    rw [div_lt_one hLpos]
    have : (r : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show r + 1 ≤ (L : ℤ) by omega)
    linarith
  have hfloor_div : ⌊z / (L : ℝ)⌋ = q := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hfract_div : Int.fract (z / (L : ℝ)) = ((r : ℝ) + Int.fract z) / (L : ℝ) := by
    rw [Int.fract, hfloor_div, hdecomp]; ring
  rw [hfract_div, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2, hmod⟩
    have hrmod : r = (ℓ : ℤ) := by
      have hmod' : ⌊z⌋ % (L : ℤ) = (ℓ : ℤ) % (L : ℤ) := hmod
      rwa [Int.emod_eq_of_lt (Nat.cast_nonneg ℓ) (by exact_mod_cast hℓ)] at hmod'
    rw [hrmod, Int.cast_natCast]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hLpos.le,
      div_lt_div_of_pos_right (by linarith) hLpos⟩
  · rintro ⟨h1, h2⟩
    have h1' := (div_le_div_iff_of_pos_right hLpos).mp h1
    have h2' := (div_lt_div_iff_of_pos_right hLpos).mp h2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) / (T : ℝ) := by positivity
    have ht1 : ((t : ℝ) + 1) / (T : ℝ) ≤ 1 := by
      rw [div_le_one hTpos]; exact_mod_cast (show t + 1 ≤ T by omega)
    have hr1 : ⌊(r : ℝ) + Int.fract z⌋ = r :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hr2 : ⌊(r : ℝ) + Int.fract z⌋ = (ℓ : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hr_eq : r = (ℓ : ℤ) := hr1.symm.trans hr2
    have hmod : ⌊z⌋ ≡ (ℓ : ℤ) [ZMOD (L : ℤ)] := by
      change ⌊z⌋ % (L : ℤ) = (ℓ : ℤ) % (L : ℤ)
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg ℓ) (by exact_mod_cast hℓ)]
      exact hr_eq
    rw [hr_eq, Int.cast_natCast] at h1' h2'
    exact ⟨by linarith, by linarith, hmod⟩

private lemma fract_mem_Ico_iff_fract_sub {w u x : ℝ} (hu : 0 ≤ u) (hux : u + x ≤ 1) :
    Int.fract w ∈ Set.Ico u (u + x) ↔ Int.fract (w - u) ∈ Set.Ico (0 : ℝ) x := by
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hfloor : ⌊w - u⌋ = ⌊w⌋ := by
      have hw : w - u = (⌊w⌋ : ℝ) + (Int.fract w - u) := by rw [Int.fract]; ring
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfract : Int.fract (w - u) = Int.fract w - u := by rw [Int.fract, hfloor, Int.fract]; ring
    rw [hfract]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hfloor : ⌊w⌋ = ⌊w - u⌋ := by
      have hw : w = (⌊w - u⌋ : ℝ) + (u + Int.fract (w - u)) := by rw [Int.fract]; ring
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfract : Int.fract w = u + Int.fract (w - u) := by rw [Int.fract, hfloor, Int.fract]; ring
    rw [hfract]; exact ⟨by linarith, by linarith⟩

/-- Simultaneous fractional-part and modular-floor distribution bound on any integer interval
$[a_0, a_0 + N)$: for $t < T$ and $\ell < L$,
$$\left|\#\Bigl\{n \in [a_0, a_0 + N) : \frac{t}{T} \le \{n\alpha + \beta\} < \frac{t + 1}{T}
\;\wedge\; \lfloor n\alpha + \beta \rfloor \equiv \ell \pmod{L}\Bigr\} - \frac{N}{LT}\right|
\le N\,D_N\!\left(\frac{\alpha}{L}\right).$$ -/
theorem card_filter_fract_floor_modEq_sub_le (a₀ : ℤ) (N : ℕ) (α β : ℝ) {t T ℓ L : ℕ}
    (ht : t < T) (hℓ : ℓ < L) :
    |(((Finset.Ico a₀ (a₀ + (N : ℤ))).filter fun n : ℤ ↦
        (t : ℝ) / (T : ℝ) ≤ Int.fract ((n : ℝ) * α + β) ∧
          Int.fract ((n : ℝ) * α + β) < ((t : ℝ) + 1) / (T : ℝ) ∧
          ⌊(n : ℝ) * α + β⌋ ≡ (ℓ : ℤ) [ZMOD (L : ℤ)]).card : ℝ) -
        (N : ℝ) / ((L : ℝ) * (T : ℝ))| ≤
      (N : ℝ) * discrepancy1D N (α / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hℓ)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  set u : ℝ := ((ℓ : ℝ) + (t : ℝ) / (T : ℝ)) / (L : ℝ)
  set x : ℝ := 1 / ((L : ℝ) * (T : ℝ))
  set y : ℝ := u - ((a₀ : ℝ) * α + β) / (L : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hℓ)
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt ht)
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hux_eq : u + x = ((ℓ : ℝ) + ((t : ℝ) + 1) / (T : ℝ)) / (L : ℝ) := by
    dsimp [u, x]; field_simp; ring
  have hux1 : u + x ≤ 1 := by
    rw [hux_eq, div_le_one hLpos]
    have ht1 : ((t : ℝ) + 1) / (T : ℝ) ≤ 1 := by
      rw [div_le_one hTpos]; exact_mod_cast (show t + 1 ≤ T by omega)
    have hℓ1 : (ℓ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show ℓ + 1 ≤ L by omega)
    linarith
  have hcard :
      ((Finset.Ico a₀ (a₀ + (N : ℤ))).filter fun n : ℤ ↦
        (t : ℝ) / (T : ℝ) ≤ Int.fract ((n : ℝ) * α + β) ∧
          Int.fract ((n : ℝ) * α + β) < ((t : ℝ) + 1) / (T : ℝ) ∧
          ⌊(n : ℝ) * α + β⌋ ≡ (ℓ : ℤ) [ZMOD (L : ℤ)]).card =
      ((Finset.range N).filter fun k : ℕ ↦
        Int.fract ((k : ℝ) * (α / (L : ℝ)) - y) ∈ Set.Ico (0 : ℝ) x).card := by
    refine Finset.card_bij (fun n _ ↦ (n - a₀).toNat) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
      refine ⟨by omega, ?_⟩
      have hcond := (fract_div_eq_iff_fract_and_modEq ((n : ℝ) * α + β) ht hℓ).mp hn.2
      rw [← hux_eq, fract_mem_Ico_iff_fract_sub hu0 hux1] at hcond
      have hnat : ((n - a₀).toNat : ℝ) = (n : ℝ) - (a₀ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have heq : (((n - a₀).toNat : ℝ)) * (α / (L : ℝ)) - y =
          ((n : ℝ) * α + β) / (L : ℝ) - u := by rw [hnat]; dsimp [y]; ring
      rwa [heq]
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨a₀ + (k : ℤ), ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [fract_div_eq_iff_fract_and_modEq _ ht hℓ, ← hux_eq,
        fract_mem_Ico_iff_fract_sub hu0 hux1]
      have heq : (((a₀ + (k : ℤ) : ℤ) : ℝ) * α + β) / (L : ℝ) - u =
          (k : ℝ) * (α / (L : ℝ)) - y := by dsimp [y]; push_cast; ring
      rw [heq]; exact hk.2
  rw [hcard, show (N : ℝ) / ((L : ℝ) * (T : ℝ)) = x * (N : ℝ) by dsimp [x]; ring]
  exact card_filter_fract_sub_le_discrepancy1D N (α / (L : ℝ)) hx0 hx1 y

/-! ### Erdős--Turán bound and rational average of `Real.discrepancy1D` -/

/-- One-dimensional Erd\H{o}s--Tur\'an inequality for `Real.discrepancy1D`: for all $N \ge 1$,
$\alpha \in \mathbb{R}$, and $K \in \mathbb{N}$,
$$D_N(\alpha) \le 3\left(\frac{1}{K + 1} +
\frac{1}{N} \sum_{k = 1}^{K} \frac{1}{k}
\Bigl|\sum_{n = 0}^{N - 1} e(k n \alpha)\Bigr|\right).$$ -/
theorem discrepancy1D_le_erdos_turan {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (K : ℕ) :
    discrepancy1D N α ≤
      3 * (1 / ((K : ℝ) + 1) +
        (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          (1 / (k : ℝ)) * ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * n * α)‖) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [discrepancy1D_def]
  refine csSup_le (discrepancy1D_set_nonempty N α) ?_
  rintro d ⟨x, ⟨hx0, hx1⟩, y, rfl⟩
  set c : ℝ := (((Finset.range N).filter fun n : ℕ ↦
    Int.fract ((n : ℝ) * α - y) ∈ Set.Ico (0 : ℝ) x).card : ℝ)
  set S : ℝ := ∑ k ∈ Finset.Icc 1 K,
    (1 / (k : ℝ)) * ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * n * α)‖
  have het := CircleMethod.abs_card_filter_fract_mem_le_erdos_turan
    (Finset.range N) (fun n : ℕ ↦ (n : ℝ) * α - y) le_rfl hx0 hx1 (Set.Ico (0 : ℝ) x)
    Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self K
  rw [Finset.card_range, sub_zero] at het
  have hnorm : ∀ k : ℕ,
      ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * ((n : ℝ) * α - y))‖ =
        ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * n * α)‖ := fun k ↦ by
    have hfac : ∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * ((n : ℝ) * α - y)) =
        CircleMethod.stdExp (-((k : ℝ) * y)) *
          ∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * n * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← CircleMethod.stdExp_add]; congr 1; ring
    rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]
  simp_rw [hnorm] at het
  have hdiv := div_le_div_of_nonneg_right het hNpos.le
  change |c - x * (N : ℝ)| / (N : ℝ) ≤ (3 * ((N : ℝ) / ((K : ℝ) + 1) + S)) / (N : ℝ) at hdiv
  rw [← abs_of_pos hNpos, ← abs_div, abs_of_pos hNpos] at hdiv
  have hlhs : (c - x * (N : ℝ)) / (N : ℝ) = c / (N : ℝ) - x := by field_simp
  have hrhs : (3 * ((N : ℝ) / ((K : ℝ) + 1) + S)) / (N : ℝ) =
      3 * (1 / ((K : ℝ) + 1) + (1 / (N : ℝ)) * S) := by field_simp
  rwa [hlhs, hrhs] at hdiv

private lemma inv_succ_le_log_succ_sub_log {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  rw [Real.log_div hn_pos.ne' (by positivity)] at hlog
  have hsub : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; ring
  linarith

private lemma sum_Icc_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep := inv_succ_le_log_succ_sub_log hn
    push_cast; linarith

private lemma sum_Icc_inv_tail_le_log {M B : ℕ} (hM : 1 ≤ M) (hMB : M ≤ B) :
    ∑ u ∈ Finset.Icc (M + 1) B, (1 / (u : ℝ)) ≤ Real.log ((B : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  induction B, hMB using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, div_self hMpos.ne', Real.log_one]
  | succ b hb ih =>
    have hb1 : 1 ≤ b := hM.trans hb
    have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hsplit : Finset.Icc (M + 1) (b + 1) = insert (b + 1) (Finset.Icc (M + 1) b) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep := inv_succ_le_log_succ_sub_log hb1
    have hlog_eq : Real.log (((b + 1 : ℕ) : ℝ) / (M : ℝ)) =
        Real.log ((b : ℝ) / (M : ℝ)) + (Real.log ((b : ℝ) + 1) - Real.log (b : ℝ)) := by
      push_cast; rw [Real.log_div (by positivity) hMpos.ne', Real.log_div hbpos.ne' hMpos.ne']; ring
    rw [hlog_eq]; push_cast; linarith

private lemma sum_Icc_min_div_le {Q N : ℕ} (hN : 1 ≤ N) :
    ∑ u ∈ Finset.Icc 1 (Q / 2), min (N : ℝ) ((Q : ℝ) / (u : ℝ)) ≤
      (Q : ℝ) * (1 + Real.log (N : ℝ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · refine (Finset.sum_le_sum fun _ _ ↦ min_le_left ((1 : ℕ) : ℝ) _).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
      Nat.cast_one, Real.log_one, add_zero]
    exact_mod_cast Nat.div_le_self Q 2
  by_cases hQ2 : Q / 2 ≤ N
  · calc ∑ u ∈ Finset.Icc 1 (Q / 2), min (N : ℝ) ((Q : ℝ) / (u : ℝ))
        ≤ ∑ u ∈ Finset.Icc 1 (Q / 2), (Q : ℝ) / (u : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = (Q : ℝ) * ∑ u ∈ Finset.Icc 1 (Q / 2), (1 / (u : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Q : ℝ) * ∑ u ∈ Finset.Icc 1 N, (1 / (u : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right hQ2) fun _ _ _ ↦ by positivity) (Nat.cast_nonneg Q)
      _ ≤ (Q : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hN) (Nat.cast_nonneg Q)
  · push Not at hQ2
    set M : ℕ := Q / N
    have hM1 : 1 ≤ M := Nat.div_pos (by omega) hN
    have hMQ : M ≤ Q / 2 := Nat.div_le_div_left hN2 (by norm_num)
    have hsplit : Finset.Icc 1 (Q / 2) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (Q / 2) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (Q / 2)) :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ u ∈ Finset.Icc 1 M, min (N : ℝ) ((Q : ℝ) / (u : ℝ)) ≤ (Q : ℝ) := by
      calc ∑ u ∈ Finset.Icc 1 M, min (N : ℝ) ((Q : ℝ) / (u : ℝ))
          ≤ ∑ _u ∈ Finset.Icc 1 M, (N : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (M : ℝ) * (N : ℝ) := by simp [Nat.card_Icc]
        _ ≤ (Q : ℝ) := by exact_mod_cast Nat.div_mul_le_self Q N
    have hpart2 : ∑ u ∈ Finset.Icc (M + 1) (Q / 2), min (N : ℝ) ((Q : ℝ) / (u : ℝ)) ≤
        (Q : ℝ) * Real.log (N : ℝ) := by
      have hdiv_le : ((Q / 2 : ℕ) : ℝ) / (M : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hM1)]
        have hQlt : Q < (M + 1) * N := by
          have := Nat.lt_div_mul_add (a := Q) (b := N) hN
          dsimp [M]; linarith
        have hQ2le : Q / 2 ≤ N * M := by
          have : Q < 2 * (N * M) := lt_of_lt_of_le hQlt (by
            calc (M + 1) * N ≤ (2 * M) * N := Nat.mul_le_mul_right N (by omega)
              _ = 2 * (N * M) := by ring)
          omega
        exact_mod_cast hQ2le
      have hQ2pos : (0 : ℝ) < ((Q / 2 : ℕ) : ℝ) / (M : ℝ) := by
        have : 0 < Q / 2 := by omega
        positivity
      calc ∑ u ∈ Finset.Icc (M + 1) (Q / 2), min (N : ℝ) ((Q : ℝ) / (u : ℝ))
          ≤ ∑ u ∈ Finset.Icc (M + 1) (Q / 2), (Q : ℝ) / (u : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = (Q : ℝ) * ∑ u ∈ Finset.Icc (M + 1) (Q / 2), (1 / (u : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (Q : ℝ) * Real.log (((Q / 2 : ℕ) : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_tail_le_log hM1 hMQ) (Nat.cast_nonneg Q)
        _ ≤ (Q : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hQ2pos hdiv_le) (Nat.cast_nonneg Q)
    linarith

private lemma sum_range_expSumCap_div_le {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) :
    ∑ u ∈ Finset.range Q, expSumCap (N : ℝ) ((u : ℝ) / (Q : ℝ)) ≤
      (N : ℝ) + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hrange : Finset.range Q = insert 0 (Finset.Ico 1 Q) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  rw [show expSumCap (N : ℝ) (((0 : ℕ) : ℝ) / (Q : ℝ)) = (N : ℝ) by
    simp [expSumCap_of_distInt_eq_zero]]
  have hsplit : Finset.Ico 1 Q = Finset.Icc 1 (Q / 2) ∪ Finset.Ico (Q / 2 + 1) Q := by
    ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (Q / 2)) (Finset.Ico (Q / 2 + 1) Q) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ u ∈ Finset.Icc 1 (Q / 2), expSumCap (N : ℝ) ((u : ℝ) / (Q : ℝ)) ≤
      (Q : ℝ) * (1 + Real.log (N : ℝ)) := by
    have heval : ∀ u ∈ Finset.Icc 1 (Q / 2),
        expSumCap (N : ℝ) ((u : ℝ) / (Q : ℝ)) = min (N : ℝ) ((Q : ℝ) / (u : ℝ)) := by
      intro u hu
      rw [Finset.mem_Icc] at hu
      have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr hu.1
      have hle : (u : ℝ) / (Q : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hQpos zero_lt_two]
        have hcast : (2 : ℝ) * (u : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 2 * u ≤ Q by omega)
        linarith
      have hdist : distInt ((u : ℝ) / (Q : ℝ)) = (u : ℝ) / (Q : ℝ) := by
        rw [distInt_eq_abs_of_abs_le_half (by rwa [abs_of_pos (div_pos hupos hQpos)]),
          abs_of_pos (div_pos hupos hQpos)]
      rw [expSumCap_of_distInt_pos (by rw [hdist]; exact div_pos hupos hQpos), hdist, inv_div]
    rw [Finset.sum_congr rfl heval]
    exact sum_Icc_min_div_le hN
  have hright : ∑ u ∈ Finset.Ico (Q / 2 + 1) Q, expSumCap (N : ℝ) ((u : ℝ) / (Q : ℝ)) ≤
      (Q : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hinj : ∑ u ∈ Finset.Ico (Q / 2 + 1) Q, expSumCap (N : ℝ) ((u : ℝ) / (Q : ℝ)) =
        ∑ v ∈ (Finset.Ico (Q / 2 + 1) Q).image (fun u ↦ Q - u),
          expSumCap (N : ℝ) ((v : ℝ) / (Q : ℝ)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_Ico] at hu
        have heq : ((Q - u : ℕ) : ℝ) / (Q : ℝ) = -((u : ℝ) / (Q : ℝ)) + (1 : ℤ) := by
          rw [Nat.cast_sub hu.2.le]; push_cast; field_simp; ring
        rw [heq, expSumCap_add_intCast_right, expSumCap_neg_right]
      · intro u₁ hu₁ u₂ hu₂ e
        rw [Finset.mem_coe, Finset.mem_Ico] at hu₁ hu₂
        dsimp only at e; omega
    rw [hinj]
    have hsub : (Finset.Ico (Q / 2 + 1) Q).image (fun u ↦ Q - u) ⊆ Finset.Icc 1 (Q / 2) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rw [Finset.mem_Ico] at hu; rw [Finset.mem_Icc]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      expSumCap_nonneg (Nat.cast_nonneg N) _).trans hleft
  linarith

private lemma sum_range_expSumCap_mul_div_eq {Q N k : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) =
      (Nat.gcd k Q : ℝ) *
        ∑ u ∈ Finset.range (Q / Nat.gcd k Q),
          expSumCap (N : ℝ) ((u : ℝ) / ((Q / Nat.gcd k Q : ℕ) : ℝ)) := by
  set g : ℕ := Nat.gcd k Q
  set k' : ℕ := k / g
  set Q' : ℕ := Q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hQ
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k Q
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_right k Q
  have hk_eq : k = g * k' := (Nat.mul_div_cancel' hg_dvd_k).symm
  have hQ_eq : Q = g * Q' := (Nat.mul_div_cancel' hg_dvd_Q).symm
  have hQ'_pos : 0 < Q' := Nat.div_pos (Nat.le_of_dvd hQ hg_dvd_Q) hg_pos
  have hcop : Nat.Coprime k' Q' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hstep1 : ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) =
      (g : ℝ) * ∑ r ∈ Finset.range Q', expSumCap (N : ℝ) (((k' * r : ℕ) : ℝ) / (Q' : ℝ)) := by
    have hbij : ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) =
        ∑ p ∈ Finset.range g ×ˢ Finset.range Q',
          expSumCap (N : ℝ) (((k * (p.1 * Q' + p.2) : ℕ) : ℝ) / (Q : ℝ)) := by
      refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * Q' + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range, hQ_eq]
        calc p.1 * Q' + p.2 < p.1 * Q' + Q' := Nat.add_lt_add_left hp.2 _
          _ = (p.1 + 1) * Q' := by ring
          _ ≤ g * Q' := Nat.mul_le_mul_right Q' hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have h1 : (p₁.1 * Q' + p₁.2) / Q' = p₁.1 := by
          rw [mul_comm, Nat.mul_add_div hQ'_pos, Nat.div_eq_of_lt hp₁.2, add_zero]
        have h2 : (p₂.1 * Q' + p₂.2) / Q' = p₂.1 := by
          rw [mul_comm, Nat.mul_add_div hQ'_pos, Nat.div_eq_of_lt hp₂.2, add_zero]
        have hfst : p₁.1 = p₂.1 := by rw [← h1, heq, h2]
        exact Prod.ext hfst (by rw [hfst] at heq; omega)
      · intro d hd
        rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_range] at hd
        refine ⟨(d / Q', d % Q'), ?_, by rw [mul_comm]; exact Nat.div_add_mod d Q'⟩
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨(Nat.div_lt_iff_lt_mul hQ'_pos).mpr (hQ_eq ▸ hd), Nat.mod_lt d hQ'_pos⟩
    rw [hbij, Finset.sum_product]
    have hinner : ∀ j r : ℕ,
        expSumCap (N : ℝ) (((k * (j * Q' + r) : ℕ) : ℝ) / (Q : ℝ)) =
          expSumCap (N : ℝ) (((k' * r : ℕ) : ℝ) / (Q' : ℝ)) := fun j r ↦ by
      have heq : ((k * (j * Q' + r) : ℕ) : ℝ) / (Q : ℝ) =
          ((k' * r : ℕ) : ℝ) / (Q' : ℝ) + (((k' * j : ℕ) : ℤ) : ℝ) := by
        rw [hk_eq, hQ_eq]
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        have hQ'_ne : (Q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ'_pos.ne'
        push_cast; field_simp; ring
      rw [heq, expSumCap_add_intCast_right]
    simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hstep1]
  congr 1
  have hinj : Set.InjOn (fun r : ℕ ↦ (k' * r) % Q') (Finset.range Q' : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hr : r₁ ≡ r₂ [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
    exact (Nat.mod_eq_of_lt hr₁).symm.trans (Eq.trans hr (Nat.mod_eq_of_lt hr₂))
  have himg_eq : (Finset.range Q').image (fun r : ℕ ↦ (k' * r) % Q') = Finset.range Q' :=
    Finset.eq_of_subset_of_card_le
      (fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hQ'_pos))
      (by rw [Finset.card_image_of_injOn hinj])
  conv_rhs => rw [← himg_eq]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have heq : ((k' * r : ℕ) : ℝ) / (Q' : ℝ) =
      (((k' * r) % Q' : ℕ) : ℝ) / (Q' : ℝ) + ((((k' * r) / Q' : ℕ) : ℤ) : ℝ) := by
    have hdm : k' * r = Q' * ((k' * r) / Q') + (k' * r) % Q' := (Nat.div_add_mod _ _).symm
    have hdmR : ((k' * r : ℕ) : ℝ) =
        (Q' : ℝ) * (((k' * r) / Q' : ℕ) : ℝ) + (((k' * r) % Q' : ℕ) : ℝ) := by
      exact_mod_cast hdm
    have hQ'_ne : (Q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ'_pos.ne'
    rw [hdmR, Int.cast_natCast]; field_simp; ring
  rw [heq, expSumCap_add_intCast_right]

private lemma card_divisors_pow_le {q m N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) :
    (((q ^ m).divisors.filter (· ≤ N)).card : ℝ) ≤
      (3 * max 1 (Real.log (N : ℝ))) ^ q.primeFactors.card := by
  set E : ℕ := Nat.log 2 N
  set P : Finset ℕ := q.primeFactors
  have hq0 : q ≠ 0 := by omega
  have hQ0 : q ^ m ≠ 0 := pow_ne_zero m hq0
  have hcard_nat : ((q ^ m).divisors.filter (· ≤ N)).card ≤ (E + 1) ^ P.card := by
    let f : ℕ → (P → Fin (E + 1)) := fun d p ↦
      if hlt : d.factorization p.1 < E + 1 then ⟨d.factorization p.1, hlt⟩
      else ⟨0, Nat.succ_pos E⟩
    rw [show (E + 1) ^ P.card = Fintype.card (P → Fin (E + 1)) by simp [Fintype.card_pi]]
    have hbd : ∀ d : ℕ, d ∣ q ^ m → d ≤ N → ∀ p : P, d.factorization p.1 < E + 1 := by
      intro d hdvd hdle p
      have hp_prime : Nat.Prime p.1 := (Nat.mem_primeFactors.mp p.2).1
      have hpow_le : 2 ^ (d.factorization p.1) ≤ N :=
        (Nat.pow_le_pow_left hp_prime.two_le _).trans
          ((Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hQ0))
            (Nat.ordProj_dvd d p.1)).trans hdle)
      have hleE : d.factorization p.1 ≤ E := Nat.le_log_of_pow_le (by norm_num) hpow_le
      omega
    have hzero : ∀ d : ℕ, d ∣ q ^ m → ∀ p : ℕ, p ∉ P → d.factorization p = 0 := by
      intro d hdvd p hp
      by_contra hne
      have hp_mem : p ∈ d.primeFactors := Finsupp.mem_support_iff.mpr hne
      have hp_q := Nat.mem_primeFactors.mp (Nat.primeFactors_mono hdvd hQ0 hp_mem)
      exact hp (Nat.mem_primeFactors.mpr ⟨hp_q.1, hp_q.1.dvd_of_dvd_pow hp_q.2.1, hq0⟩)
    have hinj : Set.InjOn f ((q ^ m).divisors.filter (· ≤ N) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have hd₁0 : d₁ ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd₁.1.1 (Nat.pos_of_ne_zero hQ0))
      have hd₂0 : d₂ ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd₂.1.1 (Nat.pos_of_ne_zero hQ0))
      refine Nat.factorization_inj hd₁0 hd₂0 ?_
      ext p
      by_cases hp : p ∈ P
      · have h1 := hbd d₁ hd₁.1.1 hd₁.2 ⟨p, hp⟩
        have h2 := hbd d₂ hd₂.1.1 hd₂.2 ⟨p, hp⟩
        have hfun := congrFun heq ⟨p, hp⟩
        simp only [f, h1, h2, ↓reduceDIte, Fin.mk.injEq] at hfun
        exact hfun
      · rw [hzero d₁ hd₁.1.1 p hp, hzero d₂ hd₂.1.1 p hp]
    simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  have hE_le : ((E + 1 : ℕ) : ℝ) ≤ 3 * max 1 (Real.log (N : ℝ)) := by
    have hpow : (2 : ℝ) ^ E ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog_pow : (E : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hE2 : (E : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) E]
    have h1 : (1 : ℝ) ≤ max 1 (Real.log (N : ℝ)) := le_max_left _ _
    have h2 : Real.log (N : ℝ) ≤ max 1 (Real.log (N : ℝ)) := le_max_right _ _
    push_cast; linarith
  calc (((q ^ m).divisors.filter (· ≤ N)).card : ℝ)
      ≤ (((E + 1) ^ P.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = ((E + 1 : ℕ) : ℝ) ^ P.card := by push_cast; rfl
    _ ≤ (3 * max 1 (Real.log (N : ℝ))) ^ P.card :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le P.card

private lemma sum_Icc_gcd_div_le {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (Nat.gcd k Q : ℝ) / (k : ℝ) ≤
      ((Q.divisors.filter (· ≤ N)).card : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hmaps : ∀ k ∈ Finset.Icc 1 N, Nat.gcd k Q ∈ Q.divisors.filter (· ≤ N) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right k Q, by omega⟩, (Nat.gcd_le_left Q hk.1).trans hk.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ g ∈ Q.divisors.filter (· ≤ N),
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ Nat.gcd k Q = g), (Nat.gcd k Q : ℝ) / (k : ℝ) ≤
        1 + Real.log (N : ℝ) := by
    intro g hg
    rw [Finset.mem_filter, Nat.mem_divisors] at hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg.1.1 hQ
    have hcongr :
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ Nat.gcd k Q = g), (Nat.gcd k Q : ℝ) / (k : ℝ) =
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ Nat.gcd k Q = g), (1 / ((k / g : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have hk_eq : (k : ℝ) = (g : ℝ) * ((k / g : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hk.2 ▸ Nat.gcd_dvd_left k Q)).symm
      rw [hk.2, hk_eq]
      have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      field_simp
    rw [hcongr]
    have hinj : Set.InjOn (fun k : ℕ ↦ k / g)
        ((Finset.Icc 1 N).filter (fun k ↦ Nat.gcd k Q = g) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq
      calc k₁ = g * (k₁ / g) := (Nat.mul_div_cancel' (hk₁.2 ▸ Nat.gcd_dvd_left k₁ Q)).symm
        _ = g * (k₂ / g) := by rw [heq]
        _ = k₂ := Nat.mul_div_cancel' (hk₂.2 ▸ Nat.gcd_dvd_left k₂ Q)
    have hsub : ((Finset.Icc 1 N).filter (fun k ↦ Nat.gcd k Q = g)).image (fun k ↦ k / g) ⊆
        Finset.Icc 1 N := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (hk.2 ▸ Nat.gcd_le_left Q hk.1.1) hg_pos,
        (Nat.div_le_self k g).trans hk.1.2⟩
    rw [← Finset.sum_image (f := fun j : ℕ ↦ (1 / (j : ℝ))) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Icc_inv_le_one_add_log hN)
  exact (Finset.sum_le_sum hfiber).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Explicit upper bound for the rational average of `Real.discrepancy1D` over denominators $q^m$:
for every base $q \ge 2$, exponent $m \in \mathbb{N}$, and $N \ge 1$,
$$\sum_{0 \le d < q^m} D_N\!\left(\frac{d}{q^m}\right) \le
\bigl(27 + 6 \cdot 3^{\omega(q)}\bigr)\,\frac{N + q^m}{N}\,
\bigl(\max(1, \log N)\bigr)^{\omega(q) + 1},$$
where $\omega(q) = |\{p \text{ prime} : p \mid q\}|$ is `q.primeFactors.card`. -/
theorem sum_range_discrepancy1D_div_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.range (q ^ m), discrepancy1D N ((d : ℝ) / ((q ^ m : ℕ) : ℝ)) ≤
      (27 + 6 * (3 : ℝ) ^ q.primeFactors.card) *
        (((N : ℝ) + ((q ^ m : ℕ) : ℝ)) / (N : ℝ)) *
        (max 1 (Real.log (N : ℝ))) ^ (q.primeFactors.card + 1) := by
  set Q : ℕ := q ^ m
  set L : ℝ := max 1 (Real.log (N : ℝ))
  set ω : ℕ := q.primeFactors.card
  have hQ : 1 ≤ Q := Nat.one_le_pow m q (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL1 : 1 ≤ L := le_max_left _ _
  have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)]
  have hlogL : 1 + Real.log (N : ℝ) ≤ 2 * L := by linarith [le_max_right (1 : ℝ) (Real.log (N : ℝ))]
  have hω1 : 1 ≤ ω := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hL2 : L ^ 2 ≤ L ^ (ω + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hnorm_le : ∀ (k d : ℕ),
      ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * n * ((d : ℝ) / (Q : ℝ)))‖ ≤
        expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) := by
    intro k d
    set β : ℝ := ((k * d : ℕ) : ℝ) / (Q : ℝ)
    have hsum : ∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * n * ((d : ℝ) / (Q : ℝ))) =
        CircleMethod.stdExp (-β) *
          ∑ j ∈ Finset.Ioc (0 : ℤ) (N : ℤ), CircleMethod.stdExp ((j : ℝ) * β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ) + 1)
        (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Ioc]; omega)
        (fun n₁ _ n₂ _ e ↦ by dsimp only at e; omega)
        (fun j hj ↦ by
          rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hj
          exact ⟨(j - 1).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by omega⟩)
        (fun n _ ↦ by rw [← CircleMethod.stdExp_add]; congr 1; dsimp [β]; push_cast; ring)
    rw [hsum, norm_mul, CircleMethod.norm_stdExp, one_mul]
    simpa using CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap
      (A := (0 : ℤ)) (B := (N : ℤ)) (by omega) β
  have hstep1 : ∑ d ∈ Finset.range Q, discrepancy1D N ((d : ℝ) / (Q : ℝ)) ≤
      3 * ((Q : ℝ) / ((N : ℝ) + 1)) +
        (3 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) := by
    calc ∑ d ∈ Finset.range Q, discrepancy1D N ((d : ℝ) / (Q : ℝ))
        ≤ ∑ d ∈ Finset.range Q,
            3 * (1 / ((N : ℝ) + 1) + (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
              (1 / (k : ℝ)) *
                ‖∑ n ∈ Finset.range N,
                  CircleMethod.stdExp ((k : ℝ) * n * ((d : ℝ) / (Q : ℝ)))‖) :=
          Finset.sum_le_sum fun d _ ↦ discrepancy1D_le_erdos_turan hN ((d : ℝ) / (Q : ℝ)) N
      _ ≤ ∑ d ∈ Finset.range Q,
            (3 * (1 / ((N : ℝ) + 1)) + (3 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
              (1 / (k : ℝ)) * expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ))) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [mul_add, ← mul_assoc, show 3 * (1 / (N : ℝ)) = 3 / (N : ℝ) by ring]
          gcongr with k _; exact hnorm_le k d
      _ = 3 * ((Q : ℝ) / ((N : ℝ) + 1)) +
            (3 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          · ring
          · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
  have hinner : ∀ k ∈ Finset.Icc 1 N,
      ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) ≤
        (Nat.gcd k Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ)) := by
    intro k _
    rw [sum_range_expSumCap_mul_div_eq hQ]
    set g : ℕ := Nat.gcd k Q
    set Q' : ℕ := Q / g
    have hg_dvd : g ∣ Q := Nat.gcd_dvd_right k Q
    have hQ'_pos : 1 ≤ Q' := Nat.div_pos (Nat.le_of_dvd hQ hg_dvd) (Nat.gcd_pos_of_pos_right k hQ)
    have hmulQ : (g : ℝ) * (Q' : ℝ) = (Q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd
    calc (g : ℝ) * ∑ u ∈ Finset.range Q', expSumCap (N : ℝ) ((u : ℝ) / (Q' : ℝ))
        ≤ (g : ℝ) * ((N : ℝ) + 2 * (Q' : ℝ) * (1 + Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_range_expSumCap_div_le hQ'_pos hN) (Nat.cast_nonneg g)
      _ = (g : ℝ) * (N : ℝ) + 2 * ((g : ℝ) * (Q' : ℝ)) * (1 + Real.log (N : ℝ)) := by ring
      _ = (g : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ)) := by rw [hmulQ]
  have hstep2 :
      (3 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
        ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) ≤
      3 * ∑ k ∈ Finset.Icc 1 N, (Nat.gcd k Q : ℝ) / (k : ℝ) +
        6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
    set S_gcd : ℝ := ∑ k ∈ Finset.Icc 1 N, (Nat.gcd k Q : ℝ) / (k : ℝ)
    set S_inv : ℝ := ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))
    have h1 :
        ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ)) ≤
        (N : ℝ) * S_gcd + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ)) * S_inv := by
      calc ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ))
          ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              ((Nat.gcd k Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ))) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hinner k hk) (by positivity)
        _ = ∑ k ∈ Finset.Icc 1 N,
              ((N : ℝ) * ((Nat.gcd k Q : ℝ) / (k : ℝ)) +
                (2 * (Q : ℝ) * (1 + Real.log (N : ℝ))) * (1 / (k : ℝ))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (N : ℝ) * S_gcd + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ)) * S_inv := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : (3 / (N : ℝ)) * ((N : ℝ) * S_gcd + 2 * (Q : ℝ) * (1 + Real.log (N : ℝ)) * S_inv) =
        3 * S_gcd + 6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) * S_inv := by
      field_simp; ring
    calc (3 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
            ∑ d ∈ Finset.range Q, expSumCap (N : ℝ) (((k * d : ℕ) : ℝ) / (Q : ℝ))
        ≤ 3 * S_gcd + 6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) * S_inv := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 3 * S_gcd + 6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
          have hmul : 6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) * S_inv ≤
              6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hN) (by positivity)
          linarith
  have hQN_le : (Q : ℝ) / (N : ℝ) ≤ ((N : ℝ) + (Q : ℝ)) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hterm1 : 3 * ((Q : ℝ) / ((N : ℝ) + 1)) ≤
      3 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) := by
    have hle : (Q : ℝ) / ((N : ℝ) + 1) ≤ ((N : ℝ) + (Q : ℝ)) / (N : ℝ) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hNpos (by linarith)).trans hQN_le
    nlinarith [one_le_pow₀ hL1 (n := ω + 1),
      div_nonneg (add_nonneg hNpos.le (Nat.cast_nonneg Q)) hNpos.le]
  have hterm2 : 6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 ≤
      24 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) := by
    calc 6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2
        ≤ 6 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * (4 * L ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQN_le (by norm_num)) (by nlinarith)
            (sq_nonneg _) (by positivity)
      _ = 24 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ 2 := by ring
      _ ≤ 24 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hterm3 : 3 * ∑ k ∈ Finset.Icc 1 N, (Nat.gcd k Q : ℝ) / (k : ℝ) ≤
      6 * (3 : ℝ) ^ ω * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) := by
    have h1le : 1 ≤ ((N : ℝ) + (Q : ℝ)) / (N : ℝ) :=
      (one_le_div hNpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) Q])
    calc 3 * ∑ k ∈ Finset.Icc 1 N, (Nat.gcd k Q : ℝ) / (k : ℝ)
        ≤ 3 * (((Q.divisors.filter (· ≤ N)).card : ℝ) * (1 + Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_Icc_gcd_div_le hQ hN) (by norm_num)
      _ ≤ 3 * ((3 * L) ^ ω * (2 * L)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (card_divisors_pow_le (m := m) hq hN) hlogL hlog0 (by positivity))
            (by norm_num)
      _ = 6 * (3 : ℝ) ^ ω * 1 * L ^ (ω + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 6 * (3 : ℝ) ^ ω * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1le (by positivity)) (by positivity)
  calc ∑ d ∈ Finset.range Q, discrepancy1D N ((d : ℝ) / (Q : ℝ))
      ≤ 3 * ((Q : ℝ) / ((N : ℝ) + 1)) +
          (3 * ∑ k ∈ Finset.Icc 1 N, (Nat.gcd k Q : ℝ) / (k : ℝ) +
            6 * ((Q : ℝ) / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2) :=
        hstep1.trans (add_le_add le_rfl hstep2)
    _ ≤ 3 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) +
          (6 * (3 : ℝ) ^ ω * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) +
            24 * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1)) :=
        add_le_add hterm1 (add_le_add hterm3 hterm2)
    _ = (27 + 6 * (3 : ℝ) ^ ω) * (((N : ℝ) + (Q : ℝ)) / (N : ℝ)) * L ^ (ω + 1) := by ring

end Real
