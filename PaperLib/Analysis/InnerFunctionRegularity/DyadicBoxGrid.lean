module

public import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions

import PaperLib.Analysis.InnerFunctionRegularity.PolarGreenEnergy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Dyadic Polar Carleson Grid, Tree Nesting, and Hyperbolic Finite Overlap

Formalizes the dyadic partition of the outer unit-disc annulus $\{z \in \mathbb{D} : 1 - \pi/16 \le
\|z\| < 1\}$ into `GarnettDyadicBox` cells ($32 \cdot 2^d$ sectors at depth $d$), tree nesting and
disjointness lemmas, an upper bound on the Littlewood–Paley energy on
$\mathcal{N}_{1/4}(Q(\theta_0, h))$, a $56$-fold bounded-overlap theorem for the $1/4$-hyperbolic
neighborhoods of top halves, and dyadic boundary-point separation inside small intervals.

## Main declarations

- `Complex.GarnettDyadicBox`
- `Complex.diskHyperbolicNbhd_garnettCarlesonSquare_energy_le`
- `Complex.garnettDyadicBox_topHalf_boundedOverlap`
- `Complex.dyadicGridPoint_unique_in_interval`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology
open scoped ENNReal

/-! ### 1. Dyadic Polar Carleson Boxes and Geometry -/

/-- A dyadic polar Carleson box at depth $d \in \mathbb{N}$ and angular index
$0 \le \mathrm{idx} < 32 \cdot 2^d$, covering angle $[\mathrm{idx} \cdot h, (\mathrm{idx} + 1) h]$
and radius $[1 - h, 1)$ where $h = 2\pi / (32 \cdot 2^d) < 1/4$. -/
@[ext]
structure GarnettDyadicBox where
  /-- Dyadic generation depth $d \ge 0$. -/
  depth : ℕ
  /-- Angular index $0 \le \mathrm{idx} < 32 \cdot 2^d$. -/
  idx : ℕ
  /-- Upper bound on the angular index within generation `depth`. -/
  idx_lt : idx < 32 * 2 ^ depth

namespace GarnettDyadicBox

instance : DecidableEq GarnettDyadicBox := fun a b ↦
  if h : a.depth = b.depth ∧ a.idx = b.idx then
    isTrue (GarnettDyadicBox.ext h.1 h.2)
  else
    isFalse fun heq ↦ h (by subst heq; exact ⟨rfl, rfl⟩)

instance : Countable GarnettDyadicBox :=
  Function.Injective.countable (f := fun b : GarnettDyadicBox ↦ (b.depth, b.idx))
    fun _ _ h ↦ GarnettDyadicBox.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Angular width (and radial thickness) $h_b = 2\pi / (32 \cdot 2^d)$. -/
@[expose] noncomputable def width (b : GarnettDyadicBox) : ℝ :=
  2 * Real.pi / (32 * (2 : ℝ) ^ b.depth)

/-- Left boundary angle $\theta_1(b) = \mathrm{idx} \cdot h_b$. -/
@[expose] noncomputable def angleLeft (b : GarnettDyadicBox) : ℝ :=
  (b.idx : ℝ) * b.width

/-- Right boundary angle $\theta_2(b) = (\mathrm{idx} + 1) \cdot h_b$. -/
@[expose] noncomputable def angleRight (b : GarnettDyadicBox) : ℝ :=
  ((b.idx : ℝ) + 1) * b.width

/-- Inner radial boundary of the top half: $1 - h_b$. -/
@[expose] noncomputable def radLo (b : GarnettDyadicBox) : ℝ := 1 - b.width

/-- Outer radial boundary of the top half: $1 - h_b / 2$. -/
@[expose] noncomputable def radHi (b : GarnettDyadicBox) : ℝ := 1 - b.width / 2

/-- Polar midpoint of the top half: $(1 - 3 h_b / 4) e^{i (\theta_1(b) + h_b / 2)}$. -/
@[expose] noncomputable def center (b : GarnettDyadicBox) : ℂ :=
  ((1 - 3 * b.width / 4 : ℝ) : ℂ) *
    Complex.exp (((b.angleLeft + b.width / 2 : ℝ) : ℂ) * Complex.I)

/-- The polar Carleson square $Q(\theta_1(b), h_b)$. -/
@[expose] noncomputable def square (b : GarnettDyadicBox) : Set ℂ :=
  garnettCarlesonSquare b.angleLeft b.width

/-- The top half $T(Q(\theta_1(b), h_b))$. -/
@[expose] noncomputable def topHalf (b : GarnettDyadicBox) : Set ℂ :=
  garnettCarlesonTopHalf b.angleLeft b.width

lemma width_def (b : GarnettDyadicBox) : b.width = 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) := rfl

lemma angleLeft_def (b : GarnettDyadicBox) : b.angleLeft = (b.idx : ℝ) * b.width := rfl

lemma angleRight_def (b : GarnettDyadicBox) :
    b.angleRight = ((b.idx : ℝ) + 1) * b.width := rfl

lemma radLo_def (b : GarnettDyadicBox) : b.radLo = 1 - b.width := rfl

lemma radHi_def (b : GarnettDyadicBox) : b.radHi = 1 - b.width / 2 := rfl

lemma center_def (b : GarnettDyadicBox) :
    b.center = ((1 - 3 * b.width / 4 : ℝ) : ℂ) *
      Complex.exp (((b.angleLeft + b.width / 2 : ℝ) : ℂ) * Complex.I) := rfl

lemma square_def (b : GarnettDyadicBox) :
    b.square = garnettCarlesonSquare b.angleLeft b.width := rfl

lemma topHalf_def (b : GarnettDyadicBox) :
    b.topHalf = garnettCarlesonTopHalf b.angleLeft b.width := rfl

lemma angleRight_eq_angleLeft_add_width (b : GarnettDyadicBox) :
    b.angleRight = b.angleLeft + b.width := by
  rw [angleRight_def, angleLeft_def]; ring

lemma width_pos (b : GarnettDyadicBox) : 0 < b.width := by
  rw [width_def]; positivity

lemma width_lt_quarter (b : GarnettDyadicBox) : b.width < 1 / 4 := by
  rw [width_def]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ b.depth := one_le_pow₀ one_le_two
  have hden : 32 ≤ 32 * (2 : ℝ) ^ b.depth := by linarith
  calc 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth)
      ≤ 2 * Real.pi / 32 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ < 2 * 4 / 32 := by gcongr; exact Real.pi_lt_four
    _ = 1 / 4 := by norm_num

lemma three_div_sixteen_lt_width_zero {b : GarnettDyadicBox} (hb : b.depth = 0) :
    3 / 16 < b.width := by
  rw [width_def, hb, pow_zero, mul_one]
  linarith [Real.pi_gt_three]

lemma angleLeft_nonneg (b : GarnettDyadicBox) : 0 ≤ b.angleLeft :=
  mul_nonneg (Nat.cast_nonneg _) b.width_pos.le

lemma angleRight_le_two_pi (b : GarnettDyadicBox) : b.angleRight ≤ 2 * Real.pi := by
  rw [angleRight_def, width_def]
  have h1 : (b.idx : ℝ) + 1 ≤ (32 * 2 ^ b.depth : ℕ) := by exact_mod_cast b.idx_lt
  push_cast at h1
  calc ((b.idx : ℝ) + 1) * (2 * Real.pi / (32 * (2 : ℝ) ^ b.depth))
      ≤ (32 * (2 : ℝ) ^ b.depth) * (2 * Real.pi / (32 * (2 : ℝ) ^ b.depth)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * Real.pi := by field_simp [pow_ne_zero]

lemma radLo_gt_three_quarters (b : GarnettDyadicBox) : 3 / 4 < b.radLo := by
  rw [radLo_def]; linarith [b.width_lt_quarter]

lemma radLo_pos (b : GarnettDyadicBox) : 0 < b.radLo := by
  linarith [b.radLo_gt_three_quarters]

lemma radLo_lt_radHi (b : GarnettDyadicBox) : b.radLo < b.radHi := by
  rw [radLo_def, radHi_def]; linarith [b.width_pos]

lemma radHi_lt_one (b : GarnettDyadicBox) : b.radHi < 1 := by
  rw [radHi_def]; linarith [b.width_pos]

lemma topHalf_eq_garnettPolarBox (b : GarnettDyadicBox) :
    b.topHalf = garnettPolarBox b.radLo b.radHi b.angleLeft b.angleRight := by
  ext z
  simp only [topHalf_def, garnettCarlesonTopHalf_def, garnettCarlesonSquare_def,
    mem_sep_iff, mem_ball_zero_iff, mem_garnettPolarBox_iff, mem_Icc, radLo_def, radHi_def,
    angleRight_eq_angleLeft_add_width]
  refine ⟨fun ⟨⟨_, hlo, θ, hθ, hzeq⟩, hhi⟩ ↦ ⟨‖z‖, ⟨hlo, hhi⟩, θ, hθ, hzeq.symm⟩,
    fun ⟨r, ⟨hr1, hr2⟩, θ, hθ, hzeq⟩ ↦ ?_⟩
  subst hzeq
  have hr0 : 0 ≤ r := by linarith [b.width_lt_quarter]
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨⟨by linarith [b.width_pos], by rwa [hnorm], θ, hθ, by rw [hnorm]⟩,
    by linarith [b.width_pos]⟩

lemma center_mem_topHalf (b : GarnettDyadicBox) : b.center ∈ b.topHalf := by
  rw [center, topHalf_def]
  exact mul_exp_mem_garnettCarlesonTopHalf (by linarith [b.width_lt_quarter])
    (by linarith [b.width_pos]) (by linarith [b.width_pos]) b.width_pos
    ⟨by linarith [b.width_pos], by linarith [b.width_pos]⟩

lemma square_subset_ball (b : GarnettDyadicBox) : b.square ⊆ ball (0 : ℂ) 1 :=
  garnettCarlesonSquare_subset_ball b.angleLeft b.width

lemma topHalf_subset_square (b : GarnettDyadicBox) : b.topHalf ⊆ b.square :=
  garnettCarlesonTopHalf_subset_garnettCarlesonSquare b.angleLeft b.width

/-! ### 2. Tree Operations, Nesting, Disjointness, and Covering -/

/-- Left child box at depth `b.depth + 1` with angular index `2 * b.idx`. -/
@[expose] def leftChild (b : GarnettDyadicBox) : GarnettDyadicBox where
  depth := b.depth + 1
  idx := 2 * b.idx
  idx_lt := by
    calc 2 * b.idx < 2 * (32 * 2 ^ b.depth) := Nat.mul_lt_mul_of_pos_left b.idx_lt zero_lt_two
      _ = 32 * 2 ^ (b.depth + 1) := by ring

/-- Right child box at depth `b.depth + 1` with angular index `2 * b.idx + 1`. -/
@[expose] def rightChild (b : GarnettDyadicBox) : GarnettDyadicBox where
  depth := b.depth + 1
  idx := 2 * b.idx + 1
  idx_lt := by
    have h := b.idx_lt
    calc 2 * b.idx + 1 < 2 * (32 * 2 ^ b.depth) := by omega
      _ = 32 * 2 ^ (b.depth + 1) := by ring

/-- Parent box at depth `b.depth - 1` when `0 < b.depth`. -/
@[expose] def parent (b : GarnettDyadicBox) (hb : 0 < b.depth) : GarnettDyadicBox where
  depth := b.depth - 1
  idx := b.idx / 2
  idx_lt := by
    have hpow : 2 ^ b.depth = 2 ^ (b.depth - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    have h := b.idx_lt
    rw [hpow] at h
    exact Nat.div_lt_of_lt_mul (by linarith)

@[simp] lemma leftChild_depth (b : GarnettDyadicBox) : b.leftChild.depth = b.depth + 1 := rfl

@[simp] lemma leftChild_idx (b : GarnettDyadicBox) : b.leftChild.idx = 2 * b.idx := rfl

@[simp] lemma rightChild_depth (b : GarnettDyadicBox) : b.rightChild.depth = b.depth + 1 := rfl

@[simp] lemma rightChild_idx (b : GarnettDyadicBox) : b.rightChild.idx = 2 * b.idx + 1 := rfl

@[simp] lemma parent_depth (b : GarnettDyadicBox) (hb : 0 < b.depth) :
    (b.parent hb).depth = b.depth - 1 := rfl

@[simp] lemma parent_idx (b : GarnettDyadicBox) (hb : 0 < b.depth) :
    (b.parent hb).idx = b.idx / 2 := rfl

/-- Ancestor relation: `a.Contains b` holds when `b` is a dyadic sub-box of `a`. -/
@[expose] def Contains (a b : GarnettDyadicBox) : Prop :=
  a.depth ≤ b.depth ∧ b.idx / 2 ^ (b.depth - a.depth) = a.idx

instance : DecidableRel Contains := fun a b ↦
  inferInstanceAs (Decidable (a.depth ≤ b.depth ∧ b.idx / 2 ^ (b.depth - a.depth) = a.idx))

lemma contains_def (a b : GarnettDyadicBox) :
    a.Contains b ↔ a.depth ≤ b.depth ∧ b.idx / 2 ^ (b.depth - a.depth) = a.idx := Iff.rfl

@[simp]
lemma contains_refl (a : GarnettDyadicBox) : a.Contains a :=
  ⟨le_rfl, by simp⟩

lemma contains_trans {a b c : GarnettDyadicBox} (hab : a.Contains b) (hbc : b.Contains c) :
    a.Contains c := by
  refine ⟨hab.1.trans hbc.1, ?_⟩
  have ha := hab.1
  have hb := hbc.1
  have hsum : (c.depth - b.depth) + (b.depth - a.depth) = c.depth - a.depth := by omega
  rw [← hsum, pow_add, ← Nat.div_div_eq_div_mul, hbc.2, hab.2]

lemma contains_antisymm {a b : GarnettDyadicBox} (hab : a.Contains b) (hba : b.Contains a) :
    a = b := by
  have hd : a.depth = b.depth := le_antisymm hab.1 hba.1
  have hidx : b.idx = a.idx := by simpa [hd] using hab.2
  exact GarnettDyadicBox.ext hd hidx.symm

lemma width_eq_pow_mul (a b : GarnettDyadicBox) (hab : a.depth ≤ b.depth) :
    a.width = (2 : ℝ) ^ (b.depth - a.depth) * b.width := by
  rw [width_def, width_def]
  have hp : (2 : ℝ) ^ b.depth = (2 : ℝ) ^ a.depth * (2 : ℝ) ^ (b.depth - a.depth) := by
    rw [← pow_add, Nat.add_sub_cancel' hab]
  rw [hp]
  field_simp [pow_ne_zero]

lemma leftChild_width (b : GarnettDyadicBox) : b.leftChild.width = b.width / 2 := by
  have h := width_eq_pow_mul b b.leftChild (Nat.le_succ _)
  have hd : b.leftChild.depth - b.depth = 1 := by simp
  rw [hd, pow_one] at h
  linarith

lemma rightChild_width (b : GarnettDyadicBox) : b.rightChild.width = b.width / 2 := by
  have h := width_eq_pow_mul b b.rightChild (Nat.le_succ _)
  have hd : b.rightChild.depth - b.depth = 1 := by simp
  rw [hd, pow_one] at h
  linarith

lemma children_width_add (b : GarnettDyadicBox) :
    b.leftChild.width + b.rightChild.width = b.width := by
  rw [leftChild_width, rightChild_width]; ring

lemma leftChild_angle (b : GarnettDyadicBox) :
    b.leftChild.angleLeft = b.angleLeft ∧ b.leftChild.angleRight = b.angleLeft + b.width / 2 := by
  rw [angleLeft_def, angleRight_def, angleLeft_def, leftChild_width]
  simp only [leftChild_idx, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> ring

lemma rightChild_angle (b : GarnettDyadicBox) :
    b.rightChild.angleLeft = b.angleLeft + b.width / 2 ∧
      b.rightChild.angleRight = b.angleRight := by
  rw [angleLeft_def, angleRight_def, angleLeft_def, angleRight_def, rightChild_width]
  simp only [rightChild_idx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> ring

lemma contains_leftChild (b : GarnettDyadicBox) : b.Contains b.leftChild := by
  refine ⟨Nat.le_succ _, ?_⟩
  simp only [leftChild_depth, leftChild_idx, Nat.add_sub_cancel_left, pow_one]
  omega

lemma contains_rightChild (b : GarnettDyadicBox) : b.Contains b.rightChild := by
  refine ⟨Nat.le_succ _, ?_⟩
  simp only [rightChild_depth, rightChild_idx, Nat.add_sub_cancel_left, pow_one]
  omega

lemma parent_contains {b : GarnettDyadicBox} (hb : 0 < b.depth) :
    (b.parent hb).Contains b := by
  refine ⟨Nat.sub_le _ _, ?_⟩
  simp only [parent_depth, parent_idx]
  have hd : b.depth - (b.depth - 1) = 1 := by omega
  rw [hd, pow_one]

lemma contains_iff_angle_subset {a b : GarnettDyadicBox} :
    a.Contains b ↔
      a.depth ≤ b.depth ∧ a.angleLeft ≤ b.angleLeft ∧ b.angleRight ≤ a.angleRight := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hl, hr⟩ ↦ ⟨hd, ?_⟩⟩
  · refine ⟨h.1, ?_, ?_⟩
    · have hwidth := width_eq_pow_mul a b h.1
      rw [angleLeft_def, angleLeft_def, hwidth]
      have hmul : a.idx * 2 ^ (b.depth - a.depth) ≤ b.idx := by
        rw [← h.2]; exact Nat.div_mul_le_self _ _
      have hmulR : (a.idx : ℝ) * (2 : ℝ) ^ (b.depth - a.depth) ≤ (b.idx : ℝ) := by
        exact_mod_cast hmul
      nlinarith [b.width_pos]
    · have hwidth := width_eq_pow_mul a b h.1
      rw [angleRight_def, angleRight_def, hwidth]
      have hlt : b.idx < (a.idx + 1) * 2 ^ (b.depth - a.depth) := by
        have hdm := Nat.div_add_mod b.idx (2 ^ (b.depth - a.depth))
        have hmod := Nat.mod_lt b.idx (pow_pos zero_lt_two (b.depth - a.depth))
        have hd : b.idx / 2 ^ (b.depth - a.depth) = a.idx := h.2
        have hmul : 2 ^ (b.depth - a.depth) * a.idx = a.idx * 2 ^ (b.depth - a.depth) :=
          mul_comm _ _
        have hadd : (a.idx + 1) * 2 ^ (b.depth - a.depth) =
            a.idx * 2 ^ (b.depth - a.depth) + 2 ^ (b.depth - a.depth) := by ring
        rw [hd] at hdm
        omega
      have hle : b.idx + 1 ≤ (a.idx + 1) * 2 ^ (b.depth - a.depth) := hlt
      have hleR : (b.idx : ℝ) + 1 ≤ ((a.idx : ℝ) + 1) * (2 : ℝ) ^ (b.depth - a.depth) := by
        exact_mod_cast hle
      nlinarith [b.width_pos]
  · have hwidth := width_eq_pow_mul a b hd
    rw [angleLeft_def, angleLeft_def, hwidth] at hl
    rw [angleRight_def, angleRight_def, hwidth] at hr
    have hb0 := b.width_pos
    have hl' : (a.idx : ℝ) * (2 : ℝ) ^ (b.depth - a.depth) ≤ (b.idx : ℝ) := by nlinarith
    have hr' : (b.idx : ℝ) + 1 ≤ ((a.idx : ℝ) + 1) * (2 : ℝ) ^ (b.depth - a.depth) := by nlinarith
    have hlN : a.idx * 2 ^ (b.depth - a.depth) ≤ b.idx := by exact_mod_cast hl'
    have hrN : b.idx + 1 ≤ (a.idx + 1) * 2 ^ (b.depth - a.depth) := by exact_mod_cast hr'
    have hp_pos : 0 < 2 ^ (b.depth - a.depth) := pow_pos zero_lt_two _
    have hle : a.idx ≤ b.idx / 2 ^ (b.depth - a.depth) := (Nat.le_div_iff_mul_le hp_pos).mpr hlN
    have hlt : b.idx / 2 ^ (b.depth - a.depth) < a.idx + 1 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [mul_comm]
      omega
    omega

lemma contains_square_subset {a b : GarnettDyadicBox} (hab : a.Contains b) :
    b.square ⊆ a.square := by
  obtain ⟨hd, hl, hr⟩ := contains_iff_angle_subset.mp hab
  have hw : b.width ≤ a.width := by
    rw [width_eq_pow_mul a b hd]
    exact le_mul_of_one_le_left b.width_pos.le (one_le_pow₀ one_le_two)
  intro z hz
  rcases mem_garnettCarlesonSquare_iff.mp hz with ⟨hz_d, hz_r, θ, hθ, hzeq⟩
  refine mem_garnettCarlesonSquare_iff.mpr ⟨hz_d, by linarith, θ, ?_, hzeq⟩
  rw [← angleRight_eq_angleLeft_add_width] at hθ ⊢
  exact ⟨hl.trans hθ.1, hθ.2.trans hr⟩

lemma disjoint_Ioo_of_not_contains {a b : GarnettDyadicBox}
    (hna : ¬ a.Contains b) (hnb : ¬ b.Contains a) :
    Disjoint (Ioo a.angleLeft a.angleRight) (Ioo b.angleLeft b.angleRight) := by
  have haux : ∀ u v : GarnettDyadicBox, u.depth ≤ v.depth → ¬ u.Contains v →
      Disjoint (Ioo u.angleLeft u.angleRight) (Ioo v.angleLeft v.angleRight) := fun u v huv hnu ↦ by
    have hneq : v.idx / 2 ^ (v.depth - u.depth) ≠ u.idx := fun heq ↦ hnu ⟨huv, heq⟩
    have hwidth := width_eq_pow_mul u v huv
    set k := 2 ^ (v.depth - u.depth)
    have hk : 0 < k := pow_pos zero_lt_two _
    have hwidth' : u.width = (k : ℝ) * v.width := by rw [hwidth]; dsimp [k]; push_cast; rfl
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hle : v.idx + 1 ≤ u.idx * k := by
        have hdm := Nat.div_add_mod v.idx k
        have hmod := Nat.mod_lt v.idx hk
        have hmul := Nat.mul_le_mul_left k (show v.idx / k + 1 ≤ u.idx from hlt)
        rw [Nat.mul_add, mul_one] at hmul
        have hcomm : k * u.idx = u.idx * k := mul_comm k u.idx
        omega
      have hleR : (v.idx : ℝ) + 1 ≤ (u.idx : ℝ) * (k : ℝ) := by exact_mod_cast hle
      have hv_le_u : v.angleRight ≤ u.angleLeft := by
        rw [angleRight_def, angleLeft_def, hwidth']
        calc ((v.idx : ℝ) + 1) * v.width ≤ ((u.idx : ℝ) * (k : ℝ)) * v.width :=
              mul_le_mul_of_nonneg_right hleR v.width_pos.le
          _ = (u.idx : ℝ) * ((k : ℝ) * v.width) := by ring
      exact Set.disjoint_left.mpr fun θ hθu hθv ↦ by linarith [hθu.1, hθv.2]
    · have hle : (u.idx + 1) * k ≤ v.idx := calc
        (u.idx + 1) * k ≤ (v.idx / k) * k := Nat.mul_le_mul_right k hgt
        _ ≤ v.idx := Nat.div_mul_le_self v.idx k
      have hleR : ((u.idx : ℝ) + 1) * (k : ℝ) ≤ (v.idx : ℝ) := by exact_mod_cast hle
      have hu_le_v : u.angleRight ≤ v.angleLeft := by
        rw [angleRight_def, angleLeft_def, hwidth']
        calc ((u.idx : ℝ) + 1) * ((k : ℝ) * v.width)
            = (((u.idx : ℝ) + 1) * (k : ℝ)) * v.width := by ring
          _ ≤ (v.idx : ℝ) * v.width := mul_le_mul_of_nonneg_right hleR v.width_pos.le
      exact Set.disjoint_left.mpr fun θ hθu hθv ↦ by linarith [hθu.2, hθv.1]
  rcases le_total a.depth b.depth with hab | hba
  · exact haux a b hab hna
  · exact (haux b a hba hnb).symm

lemma children_disjoint_Ioo (b : GarnettDyadicBox) :
    Disjoint (Ioo b.leftChild.angleLeft b.leftChild.angleRight)
      (Ioo b.rightChild.angleLeft b.rightChild.angleRight) := by
  rw [(leftChild_angle b).2, (rightChild_angle b).1]
  exact Set.disjoint_left.mpr fun θ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]

lemma contains_strict_iff_child {a b : GarnettDyadicBox} :
    (a.Contains b ∧ a ≠ b) ↔ a.leftChild.Contains b ∨ a.rightChild.Contains b := by
  refine ⟨fun ⟨hab, hne⟩ ↦ ?_, ?_⟩
  · have hlt : a.depth < b.depth := lt_of_le_of_ne hab.1 fun heq ↦ hne (GarnettDyadicBox.ext heq
      (by simpa [heq] using hab.2.symm))
    have hle : a.depth + 1 ≤ b.depth := hlt
    have hpow : b.depth - a.depth = (b.depth - (a.depth + 1)) + 1 := by omega
    set q := b.idx / 2 ^ (b.depth - (a.depth + 1))
    have hq_div : q / 2 = a.idx := by
      have h := hab.2
      rw [hpow, pow_succ, ← Nat.div_div_eq_div_mul] at h
      exact h
    rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; refine ⟨hle, ?_⟩
      change q = 2 * a.idx; omega
    · right; refine ⟨hle, ?_⟩
      change q = 2 * a.idx + 1; omega
  · rintro (hl | hr)
    · refine ⟨contains_trans (contains_leftChild a) hl, fun heq ↦ ?_⟩
      subst heq; have := hl.1; simp at this
    · refine ⟨contains_trans (contains_rightChild a) hr, fun heq ↦ ?_⟩
      subst heq; have := hr.1; simp at this

lemma contains_parent_of_strict {a b : GarnettDyadicBox} (hab : a.Contains b) (hne : a ≠ b) :
    ∃ hb : 0 < b.depth, a.Contains (b.parent hb) := by
  have hlt : a.depth < b.depth := lt_of_le_of_ne hab.1 fun h ↦
    hne (GarnettDyadicBox.ext h (by simpa [h] using hab.2.symm))
  have hb : 0 < b.depth := Nat.zero_lt_of_lt hlt
  refine ⟨hb, ?_⟩
  simp only [contains_def, parent_depth, parent_idx]
  refine ⟨by omega, ?_⟩
  rw [Nat.div_div_eq_div_mul, mul_comm 2, ← pow_succ,
    show b.depth - 1 - a.depth + 1 = b.depth - a.depth by omega]
  exact hab.2

/-- Finset of all dyadic boxes at a given depth `d`. -/
def layer (d : ℕ) : Finset GarnettDyadicBox :=
  (Finset.range (32 * 2 ^ d)).attach.map
    ⟨fun k ↦ ⟨d, k.1, Finset.mem_range.mp k.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg GarnettDyadicBox.idx h)⟩

lemma mem_layer_iff {d : ℕ} {b : GarnettDyadicBox} : b ∈ layer d ↔ b.depth = d := by
  simp only [layer, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  refine ⟨fun ⟨_, _, heq⟩ ↦ by subst heq; rfl, fun hd ↦ ?_⟩
  exact ⟨b.idx, hd ▸ b.idx_lt, GarnettDyadicBox.ext hd.symm rfl⟩

/-- Finset of all descendants of `a` at depth `d`. -/
def descendantsAtDepth (a : GarnettDyadicBox) (d : ℕ) : Finset GarnettDyadicBox :=
  (layer d).filter fun b ↦ a.Contains b

lemma mem_descendantsAtDepth_iff {a : GarnettDyadicBox} {d : ℕ} {b : GarnettDyadicBox} :
    b ∈ descendantsAtDepth a d ↔ b.depth = d ∧ a.Contains b := by
  simp [descendantsAtDepth, mem_layer_iff]

/-- Finset of all descendants of `a` of depth at most `D`. -/
def descendantsUpTo (a : GarnettDyadicBox) (D : ℕ) : Finset GarnettDyadicBox :=
  (Finset.range (D + 1)).biUnion (descendantsAtDepth a)

lemma mem_descendantsUpTo_iff {a : GarnettDyadicBox} {D : ℕ} {b : GarnettDyadicBox} :
    b ∈ descendantsUpTo a D ↔ b.depth ≤ D ∧ a.Contains b := by
  simp only [descendantsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_descendantsAtDepth_iff]
  exact ⟨fun ⟨_, hd, rfl, h⟩ ↦ ⟨Nat.lt_succ_iff.mp hd, h⟩,
    fun ⟨hb, h⟩ ↦ ⟨b.depth, Nat.lt_succ_iff.mpr hb, rfl, h⟩⟩

lemma descendantsAtDepth_eq_singleton {a : GarnettDyadicBox} :
    descendantsAtDepth a a.depth = {a} := by
  ext b; simp only [mem_descendantsAtDepth_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hd, h⟩ ↦ GarnettDyadicBox.ext hd (by simpa [hd] using h.2),
    fun h ↦ by subst h; exact ⟨rfl, contains_refl _⟩⟩

lemma descendantsAtDepth_succ {a : GarnettDyadicBox} {d : ℕ} (hd : a.depth ≤ d) :
    descendantsAtDepth a (d + 1) =
      (descendantsAtDepth a d).biUnion fun b ↦ ({b.leftChild, b.rightChild} : Finset _) := by
  ext c
  simp only [mem_descendantsAtDepth_iff, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hc, hca⟩ ↦ ?_, fun ⟨b, ⟨hb, hba⟩, hcb⟩ ↦ ?_⟩
  · have hpos : 0 < c.depth := by omega
    refine ⟨c.parent hpos, ⟨by simp [hc], ?_⟩, ?_⟩
    · refine ⟨by simp; omega, ?_⟩
      simp only [parent_depth, parent_idx]
      rw [Nat.div_div_eq_div_mul, mul_comm 2, ← pow_succ,
        show c.depth - 1 - a.depth + 1 = c.depth - a.depth by omega]
      exact hca.2
    · rcases Nat.even_or_odd c.idx with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; apply GarnettDyadicBox.ext <;> simp [hc]; omega
      · right; apply GarnettDyadicBox.ext <;> simp [hc]; omega
  · rcases hcb with rfl | rfl
    · exact ⟨by simp [hb], contains_trans hba (contains_leftChild b)⟩
    · exact ⟨by simp [hb], contains_trans hba (contains_rightChild b)⟩

lemma descendantsAtDepth_width_sum {a : GarnettDyadicBox} {d : ℕ} (hd : a.depth ≤ d) :
    ∑ b ∈ descendantsAtDepth a d, b.width = a.width := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => rw [add_zero, descendantsAtDepth_eq_singleton, Finset.sum_singleton]
  | succ k ih =>
    rw [← add_assoc, descendantsAtDepth_succ (Nat.le_add_right _ _)]
    have hdisj_bi : Set.PairwiseDisjoint (descendantsAtDepth a (a.depth + k) : Set GarnettDyadicBox)
        fun b ↦ ({b.leftChild, b.rightChild} : Finset GarnettDyadicBox) :=
      fun b₁ hb₁ b₂ hb₂ hne ↦ Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
        have hidx : b₁.idx ≠ b₂.idx := fun h ↦ hne (GarnettDyadicBox.ext (by
          have hd1 := (mem_descendantsAtDepth_iff.mp hb₁).1
          have hd2 := (mem_descendantsAtDepth_iff.mp hb₂).1
          omega) h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h
        · exact hidx (by
            have := congrArg GarnettDyadicBox.idx h
            simp only [leftChild_idx] at this; omega)
        · exact hidx (by
            have := congrArg GarnettDyadicBox.idx h
            simp only [leftChild_idx, rightChild_idx] at this; omega)
        · exact hidx (by
            have := congrArg GarnettDyadicBox.idx h
            simp only [leftChild_idx, rightChild_idx] at this; omega)
        · exact hidx (by
            have := congrArg GarnettDyadicBox.idx h
            simp only [rightChild_idx] at this; omega)
    rw [Finset.sum_biUnion hdisj_bi]
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (ih (Nat.le_add_right _ _))
    rw [Finset.sum_pair (fun h ↦ by
      have := congrArg GarnettDyadicBox.idx h; simp at this)]
    exact b.children_width_add

private lemma width_sum_le_at_uniform_depth (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox)
    (D : ℕ) (haD : a.depth ≤ D)
    (hF_sub : ∀ b ∈ F, a.Contains b ∧ b.depth ≤ D)
    (hF_disj : (F : Set GarnettDyadicBox).Pairwise fun b₁ b₂ ↦
      ¬ b₁.Contains b₂ ∧ ¬ b₂.Contains b₁) :
    ∑ b ∈ F, b.width ≤ a.width := by
  have hdisj : Set.PairwiseDisjoint (F : Set GarnettDyadicBox)
      fun b ↦ descendantsAtDepth b D :=
    fun b₁ hb₁ b₂ hb₂ hne ↦ Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
      obtain ⟨_, h1c⟩ := mem_descendantsAtDepth_iff.mp hc₁
      obtain ⟨_, h2c⟩ := mem_descendantsAtDepth_iff.mp hc₂
      have hnot := hF_disj hb₁ hb₂ hne
      rcases le_total b₁.depth b₂.depth with hle | hle
      · have hc₁' := h1c.2
        have hc₂' := h2c.2
        have heq : b₁.Contains b₂ := by
          refine ⟨hle, ?_⟩
          rw [← hc₂', ← hc₁', Nat.div_div_eq_div_mul, ← pow_add,
            show (c.depth - b₂.depth) + (b₂.depth - b₁.depth) = c.depth - b₁.depth by
              have := h1c.1; have := h2c.1; omega]
        exact hnot.1 heq
      · have heq : b₂.Contains b₁ := by
          refine ⟨hle, ?_⟩
          rw [← h1c.2, ← h2c.2, Nat.div_div_eq_div_mul, ← pow_add,
            show (c.depth - b₁.depth) + (b₁.depth - b₂.depth) = c.depth - b₂.depth by
              have := h1c.1; have := h2c.1; omega]
        exact hnot.2 heq
  have hsub : F.biUnion (fun b ↦ descendantsAtDepth b D) ⊆ descendantsAtDepth a D := by
    intro c hc
    obtain ⟨b, hb, hc'⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hcD, hbc⟩ := mem_descendantsAtDepth_iff.mp hc'
    exact mem_descendantsAtDepth_iff.mpr ⟨hcD, contains_trans (hF_sub b hb).1 hbc⟩
  calc ∑ b ∈ F, b.width
      = ∑ b ∈ F, ∑ c ∈ descendantsAtDepth b D, c.width :=
        Finset.sum_congr rfl fun b hb ↦ (descendantsAtDepth_width_sum (hF_sub b hb).2).symm
    _ = ∑ c ∈ F.biUnion (fun b ↦ descendantsAtDepth b D), c.width :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ c ∈ descendantsAtDepth a D, c.width :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ width_pos _ |>.le
    _ = a.width := descendantsAtDepth_width_sum haD

/-- If $F$ is a finite family of pairwise angularly disjoint descendants of $a$, then the sum of
their widths is at most $a.\mathrm{width}$. -/
lemma pairwise_disjoint_width_sum_le (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox)
    (hF_sub : ∀ b ∈ F, a.Contains b)
    (hF_disj : (F : Set GarnettDyadicBox).Pairwise fun b₁ b₂ ↦
      Disjoint (Ioo b₁.angleLeft b₁.angleRight) (Ioo b₂.angleLeft b₂.angleRight)) :
    ∑ b ∈ F, b.width ≤ a.width := by
  set D := max a.depth (F.sup GarnettDyadicBox.depth)
  refine width_sum_le_at_uniform_depth a F D (le_max_left _ _)
    (fun b hb ↦ ⟨hF_sub b hb, (Finset.le_sup hb).trans (le_max_right _ _)⟩)
    (fun b₁ hb₁ b₂ hb₂ hne ↦ ?_)
  have hd := hF_disj hb₁ hb₂ hne
  have hn12 : ¬ b₁.Contains b₂ := fun hc ↦ by
    obtain ⟨_, hl, hr⟩ := contains_iff_angle_subset.mp hc
    have hmid : (b₂.angleLeft + b₂.angleRight) / 2 ∈ Ioo b₁.angleLeft b₁.angleRight ∩
        Ioo b₂.angleLeft b₂.angleRight := by
      have h2 : b₂.angleLeft < b₂.angleRight := by
        rw [angleRight_eq_angleLeft_add_width]; linarith [b₂.width_pos]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Set.disjoint_left.mp hd hmid.1 hmid.2
  have hn21 : ¬ b₂.Contains b₁ := fun hc ↦ by
    obtain ⟨_, hl, hr⟩ := contains_iff_angle_subset.mp hc
    have hmid : (b₁.angleLeft + b₁.angleRight) / 2 ∈ Ioo b₁.angleLeft b₁.angleRight ∩
        Ioo b₂.angleLeft b₂.angleRight := by
      have h1 : b₁.angleLeft < b₁.angleRight := by
        rw [angleRight_eq_angleLeft_add_width]; linarith [b₁.width_pos]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Set.disjoint_left.mp hd hmid.1 hmid.2
  exact ⟨hn12, hn21⟩

private lemma exists_subinterval_pow {L w θ : ℝ} (hw : 0 < w) (hθ : θ ∈ Icc L (L + w)) :
    ∀ t : ℕ, ∃ j : ℕ, j < 2 ^ t ∧
      θ ∈ Icc (L + (j : ℝ) * (w / 2 ^ t)) (L + ((j : ℝ) + 1) * (w / 2 ^ t))
  | 0 => ⟨0, by norm_num, by simpa using hθ⟩
  | t + 1 => by
    obtain ⟨j, hj, hmem⟩ := exists_subinterval_pow hw hθ t
    have hw2 : w / 2 ^ t = 2 * (w / 2 ^ (t + 1)) := by
      rw [pow_succ]; ring
    by_cases hleft : θ ≤ L + (2 * (j : ℝ) + 1) * (w / 2 ^ (t + 1))
    · refine ⟨2 * j, by rw [pow_succ]; omega, ?_, by push_cast; exact hleft⟩
      push_cast; rw [hw2] at hmem; linarith [hmem.1]
    · refine ⟨2 * j + 1, by rw [pow_succ]; omega, by push_cast; linarith, ?_⟩
      push_cast; rw [hw2] at hmem; linarith [hmem.2]

/-- Every point $z \in a.\mathrm{square}$ lies in $b.\mathrm{topHalf}$ for some dyadic descendant
$b$ of $a$. -/
lemma exists_descendant_topHalf_of_mem_square {a : GarnettDyadicBox} {z : ℂ} (hz : z ∈ a.square) :
    ∃ b : GarnettDyadicBox, a.Contains b ∧ z ∈ b.topHalf := by
  rcases mem_garnettCarlesonSquare_iff.mp hz with ⟨hz_ball, hz_rad, θ, hθ, hzeq⟩
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz_ball)
  have hex : ∃ n : ℕ, a.width / (2 : ℝ) ^ (n + 1) ≤ 1 - ‖z‖ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (a.width / (1 - ‖z‖))
    refine ⟨N, ?_⟩
    have hpow : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (N + 1) := by
      norm_cast; exact (Nat.lt_two_pow_self (n := N + 1)).le
    rw [div_le_iff₀ (by positivity)]
    have h1 : a.width < (N : ℝ) * (1 - ‖z‖) := (div_lt_iff₀ h1z).mp hN
    calc a.width ≤ (1 - ‖z‖) * ((N : ℝ) + 1) := by linarith
      _ ≤ (1 - ‖z‖) * (2 : ℝ) ^ (N + 1) := mul_le_mul_of_nonneg_left hpow h1z.le
  classical
  let t : ℕ := Nat.find hex
  have ht_hi : a.width / (2 : ℝ) ^ (t + 1) ≤ 1 - ‖z‖ := Nat.find_spec hex
  have ht_lo : 1 - a.width / (2 : ℝ) ^ t ≤ ‖z‖ := by
    by_cases ht0 : t = 0
    · simpa [ht0] using hz_rad
    · obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      have hmin := Nat.find_min hex (show t' < Nat.find hex by change t' < t; omega)
      push Not at hmin
      rw [ht']
      change 1 - a.width / (2 : ℝ) ^ (t' + 1) ≤ ‖z‖
      linarith
  obtain ⟨j, hj, hjθ⟩ := exists_subinterval_pow a.width_pos hθ t
  let b : GarnettDyadicBox :=
    { depth := a.depth + t
      idx := a.idx * 2 ^ t + j
      idx_lt := by
        have h1 := a.idx_lt
        rw [pow_add, ← mul_assoc]
        calc a.idx * 2 ^ t + j < a.idx * 2 ^ t + 2 ^ t := Nat.add_lt_add_left hj _
          _ = (a.idx + 1) * 2 ^ t := by ring
          _ ≤ (32 * 2 ^ a.depth) * 2 ^ t := Nat.mul_le_mul_right _ h1 }
  have hba : a.Contains b := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    simp only [b, Nat.add_sub_cancel_left]
    rw [mul_comm a.idx, Nat.mul_add_div (pow_pos zero_lt_two t), Nat.div_eq_of_lt hj, add_zero]
  have hbw : b.width = a.width / (2 : ℝ) ^ t := by
    have h := width_eq_pow_mul a b (Nat.le_add_right _ _)
    have hd : b.depth - a.depth = t := by simp [b]
    rw [hd] at h
    rw [h]; field_simp [pow_ne_zero]
  have hbl : b.angleLeft = a.angleLeft + (j : ℝ) * b.width := by
    rw [angleLeft_def, angleLeft_def]
    have hidx : (b.idx : ℝ) = (a.idx : ℝ) * (2 : ℝ) ^ t + (j : ℝ) := by
      have : b.idx = a.idx * 2 ^ t + j := rfl
      exact_mod_cast this
    have haw : a.width = (2 : ℝ) ^ t * b.width := by rw [hbw]; field_simp [pow_ne_zero]
    rw [hidx, haw]; ring
  refine ⟨b, hba, ?_⟩
  rw [topHalf_def]
  refine ⟨mem_garnettCarlesonSquare_iff.mpr ⟨hz_ball, by rwa [← hbw] at ht_lo, θ, ?_, hzeq⟩, ?_⟩
  · rw [hbl, hbw]
    exact ⟨by linarith [hjθ.1], by linarith [hjθ.2]⟩
  · rw [hbw]; linarith [show a.width / (2 : ℝ) ^ (t + 1) = (a.width / (2 : ℝ) ^ t) / 2 by
      rw [pow_succ]; ring]

/-- Every point $z \in \mathbb{D}$ with $1 - \pi/16 \le \|z\|$ belongs to $b.\mathrm{topHalf}$ for
some dyadic box $b$. -/
lemma exists_garnettDyadicBox_topHalf_of_mem_annulus {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hr : 1 - 2 * Real.pi / 32 ≤ ‖z‖) :
    ∃ b : GarnettDyadicBox, z ∈ b.topHalf := by
  let θ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ]; split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
  have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]; split_ifs
    · exact (Complex.norm_mul_exp_arg_mul_I z).symm
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have hper : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      rw [hper, mul_one]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  obtain ⟨j, hj, hjθ⟩ := exists_subinterval_pow (L := 0) (w := 2 * Real.pi) (θ := θ)
    (by positivity) (by simpa using hθ_mem) 5
  have hj32 : j < 32 := by norm_num at hj; exact hj
  let root : GarnettDyadicBox := ⟨0, j, by simpa using hj32⟩
  have hrw : root.width = 2 * Real.pi / 32 := by simp [width_def, root]
  have hrl : root.angleLeft = (j : ℝ) * (2 * Real.pi / 32) := by rw [angleLeft_def, hrw]
  have hroot_mem : z ∈ root.square := by
    refine mem_garnettCarlesonSquare_iff.mpr ⟨hz, by rwa [hrw], θ, ?_, hz_eq⟩
    rw [hrl, hrw]
    have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
    rw [h32] at hjθ
    exact ⟨by linarith [hjθ.1], by linarith [hjθ.2]⟩
  obtain ⟨b, _, hb⟩ := exists_descendant_topHalf_of_mem_square hroot_mem
  exact ⟨b, hb⟩

end GarnettDyadicBox

/-! ### 3. Hyperbolic Neighborhood Estimates and Bounded Overlap -/

lemma diskHyperbolicNbhd_union (A B : Set ℂ) (δ : ℝ) :
    diskHyperbolicNbhd (A ∪ B) δ = diskHyperbolicNbhd A δ ∪ diskHyperbolicNbhd B δ := by
  ext w; simp only [mem_diskHyperbolicNbhd_iff, mem_union]
  constructor
  · rintro ⟨hw, z, hz | hz, hρ⟩
    · exact Or.inl ⟨hw, z, hz, hρ⟩
    · exact Or.inr ⟨hw, z, hz, hρ⟩
  · rintro (⟨hw, z, hz, hρ⟩ | ⟨hw, z, hz, hρ⟩)
    · exact ⟨hw, z, Or.inl hz, hρ⟩
    · exact ⟨hw, z, Or.inr hz, hρ⟩

lemma diskHyperbolicNbhd_biUnion {ι : Type*} (S : Set ι) (A : ι → Set ℂ) (δ : ℝ) :
    diskHyperbolicNbhd (⋃ i ∈ S, A i) δ = ⋃ i ∈ S, diskHyperbolicNbhd (A i) δ := by
  ext w; simp only [mem_diskHyperbolicNbhd_iff, mem_iUnion]
  exact ⟨fun ⟨hw, z, ⟨i, hi, hz⟩, hρ⟩ ↦ ⟨i, hi, hw, z, hz, hρ⟩,
    fun ⟨i, hi, hw, z, hz, hρ⟩ ↦ ⟨hw, z, ⟨i, hi, hz⟩, hρ⟩⟩

private lemma norm_sub_lt_two_thirds_one_sub_of_diskPseudoDist_lt_quarter {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) (hρ : diskPseudoDist w z < 1 / 4) :
    ‖w - z‖ < (2 / 3) * (1 - ‖z‖) ∧
      (1 / 3) * (1 - ‖z‖) < 1 - ‖w‖ ∧ 1 - ‖w‖ < (5 / 3) * (1 - ‖z‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_ne : 1 - star z * w ≠ 0 := by
    simpa [Complex.star_def] using TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw hz
  have hden_pos : 0 < ‖1 - star z * w‖ := norm_pos_iff.mpr hden_ne
  have hwz_lt : ‖w - z‖ < (1 / 4) * ‖1 - star z * w‖ := by
    rw [diskPseudoDist_def, diskMobiusSub_def, norm_div, div_lt_iff₀ hden_pos] at hρ
    linarith
  have hden_le : ‖1 - star z * w‖ ≤ 2 * (1 - ‖z‖) + ‖w - z‖ := by
    have hid : 1 - star z * w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) - star z * (w - z) := by
      have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hmul]; ring
    have h1 : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖z‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg z])]
    have h2 : ‖star z * (w - z)‖ = ‖z‖ * ‖w - z‖ := by rw [norm_mul, norm_star]
    have htri := (hid ▸ norm_sub_le ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) (star z * (w - z))).trans_eq
      (by rw [h1, h2])
    nlinarith [norm_nonneg z, norm_nonneg (w - z)]
  have hsub_lt : ‖w - z‖ < (2 / 3) * (1 - ‖z‖) := by linarith
  have hnorm_diff : |‖w‖ - ‖z‖| ≤ ‖w - z‖ := abs_norm_sub_norm_le w z
  exact ⟨hsub_lt, by linarith [abs_lt.mp (hnorm_diff.trans_lt hsub_lt)],
    by linarith [abs_lt.mp (hnorm_diff.trans_lt hsub_lt)]⟩

private lemma arg_near_of_norm_sub_lt {w z : ℂ} {θ : ℝ}
    (hw : 1 / 2 < ‖w‖) (hz : 3 / 4 ≤ ‖z‖) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi))
    (hzeq : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (hd : ‖w - z‖ < 1 / 6) :
    ∃ k ∈ ({0, 1} : Finset ℤ),
      |θ - (Complex.arg w + 2 * Real.pi * k)| ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := by
  set φ : ℝ := θ - Complex.arg w
  let u : ℂ := Complex.exp (-((Complex.arg w : ℂ) * Complex.I))
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show -((Complex.arg w : ℂ) * Complex.I) = ((-Complex.arg w : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hwu : w * u = (‖w‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add]
    rw [show (Complex.arg w : ℂ) * Complex.I + -((Complex.arg w : ℂ) * Complex.I) = 0 by ring,
      Complex.exp_zero, mul_one]
  have hzu : z * u = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    conv_lhs => rw [hzeq, mul_assoc, ← Complex.exp_add]
    congr 2
    change (θ : ℂ) * Complex.I + -((Complex.arg w : ℂ) * Complex.I) =
      ((θ - Complex.arg w : ℝ) : ℂ) * Complex.I
    push_cast; ring
  have hdiff : ‖(‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (‖w‖ : ℂ)‖ = ‖w - z‖ := by
    rw [← hzu, ← hwu, ← sub_mul, norm_mul, hu, mul_one, norm_sub_rev]
  have hcos_pos : 0 < Real.cos φ := by
    have hre := Complex.abs_re_le_norm ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (‖w‖ : ℂ))
    rw [hdiff] at hre
    have hre_eq : ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (‖w‖ : ℂ)).re =
        ‖z‖ * Real.cos φ - ‖w‖ := by
      simp [Complex.exp_ofReal_mul_I_re]
    rw [hre_eq] at hre
    have h1 : ‖z‖ * Real.cos φ > 1 / 3 := by linarith [abs_le.mp (hre.trans hd.le)]
    exact pos_of_mul_pos_right (by linarith : (0 : ℝ) < ‖z‖ * Real.cos φ) (by linarith)
  have hsin_le : ‖z‖ * |Real.sin φ| ≤ ‖w - z‖ := by
    have him := Complex.abs_im_le_norm ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (‖w‖ : ℂ))
    rw [hdiff] at him
    have him_eq : ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (‖w‖ : ℂ)).im =
        ‖z‖ * Real.sin φ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rwa [him_eq, abs_mul, abs_of_nonneg (norm_nonneg z)] at him
  have hφ_lo : -Real.pi ≤ φ := by linarith [hθ.1, Complex.arg_le_pi w]
  have hφ_hi : φ < 3 * Real.pi := by linarith [hθ.2, Complex.neg_pi_lt_arg w]
  have hbranch : ∃ k ∈ ({0, 1} : Finset ℤ), |φ - 2 * Real.pi * k| ≤ Real.pi / 2 := by
    by_cases h1 : φ < Real.pi / 2
    · refine ⟨0, by simp, abs_le.mpr ⟨?_, ?_⟩⟩
      · by_contra! hlt
        simp only [Int.cast_zero, mul_zero, sub_zero] at hlt
        have hnp : Real.cos φ ≤ 0 := by
          rw [← Real.cos_neg φ]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        linarith
      · simp only [Int.cast_zero, mul_zero, sub_zero]; exact h1.le
    · push Not at h1
      have h2 : 3 * Real.pi / 2 < φ := by
        by_contra! hle
        exact absurd hcos_pos (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)))
      refine ⟨1, by simp, abs_le.mpr ⟨by linarith, ?_⟩⟩
      by_contra! hgt
      have hcos_eq : Real.cos φ = Real.cos (φ - 2 * Real.pi) := by
        rw [← Real.cos_add_two_pi (φ - 2 * Real.pi), sub_add_cancel]
      have hnp : Real.cos (φ - 2 * Real.pi) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      linarith
  obtain ⟨k, hk, hψ_le⟩ := hbranch
  refine ⟨k, hk, ?_⟩
  have hsin_ψ : |Real.sin (φ - 2 * Real.pi * k)| = |Real.sin φ| := by
    have hper : Real.sin (φ - 2 * Real.pi * k) = Real.sin φ := by
      simp [mul_comm (2 * Real.pi) (k : ℝ)]
    rw [hper]
  have hmul := Real.mul_abs_le_abs_sin hψ_le
  rw [hsin_ψ] at hmul
  have hz_pos : 0 < ‖z‖ := by linarith
  have hstep : |φ - 2 * Real.pi * k| ≤ Real.pi / 2 * |Real.sin φ| := by
    have := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    calc |φ - 2 * Real.pi * k| = (Real.pi / 2) * (2 / Real.pi * |φ - 2 * Real.pi * k|) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ Real.pi / 2 * |Real.sin φ| := this
  have hstep2 : Real.pi / 2 * |Real.sin φ| ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := by
    have hsin_norm : |Real.sin φ| ≤ ‖w - z‖ / ‖z‖ := (le_div_iff₀ hz_pos).mpr (by linarith)
    calc Real.pi / 2 * |Real.sin φ| ≤ Real.pi / 2 * (‖w - z‖ / ‖z‖) :=
          mul_le_mul_of_nonneg_left hsin_norm (by positivity)
      _ ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := by
          rw [show Real.pi / 2 * (‖w - z‖ / ‖z‖) = (Real.pi / (2 * ‖z‖)) * ‖w - z‖ by ring]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos, hz_pos]
  calc |θ - (Complex.arg w + 2 * Real.pi * k)| = |φ - 2 * Real.pi * k| := by
        dsimp [φ]; ring_nf
    _ ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := hstep.trans hstep2

/-- **Energy bound on a $1/4$-hyperbolic Carleson neighborhood**: there exists $C > 0$ such that
for every holomorphic $f$ on $\mathbb{D}$ with $\|f\| \le 1$, $\theta_0 \in \mathbb{R}$, and
$0 < h \le 1/4$, the Littlewood–Paley energy on $\mathcal{N}_{1/4}(Q(\theta_0, h))$ is at most
$C h$. -/
theorem diskHyperbolicNbhd_garnettCarlesonSquare_energy_le :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ (θ₀ : ℝ) {h : ℝ}, 0 < h → h ≤ 1 / 4 →
      ∫⁻ z in diskHyperbolicNbhd (garnettCarlesonSquare θ₀ h) (1 / 4),
        ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) ≤ ENNReal.ofReal (C * h) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := littlewoodPaleyEnergy_garnettCarlesonSquare_le
  refine ⟨max (7 * C₀) (8 * Real.pi), by positivity, fun {f} hf hb θ₀ {h} hh0 hh4 ↦ ?_⟩
  by_cases hbig : 1 / 16 < h
  · calc ∫⁻ z in diskHyperbolicNbhd (garnettCarlesonSquare θ₀ h) (1 / 4),
          ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2)
        ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) :=
          lintegral_mono_set (diskHyperbolicNbhd_subset_ball _ _)
      _ ≤ ENNReal.ofReal (Real.pi / 2) := littlewoodPaleyEnergy_unitDisc_le hf hb
      _ ≤ ENNReal.ofReal (max (7 * C₀) (8 * Real.pi) * h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.pi / 2 = (8 * Real.pi) * (1 / 16) := by ring
            _ ≤ (8 * Real.pi) * h := mul_le_mul_of_nonneg_left hbig.le (by positivity)
            _ ≤ max (7 * C₀) (8 * Real.pi) * h :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hh0.le
  · push Not at hbig
    set θ' : ℝ := θ₀ - 3 * h
    set h' : ℝ := 7 * h
    have hh'0 : 0 < h' := by positivity
    have hh'2 : h' ≤ 1 / 2 := by dsimp [h']; linarith
    have hsub : diskHyperbolicNbhd (garnettCarlesonSquare θ₀ h) (1 / 4) ⊆
        garnettCarlesonSquare θ' h' := fun w ⟨hw, z, hz, hρ⟩ ↦ by
      have hz_d := garnettCarlesonSquare_subset_ball θ₀ h hz
      obtain ⟨hsub_lt, _, hw_lt⟩ :=
        norm_sub_lt_two_thirds_one_sub_of_diskPseudoDist_lt_quarter hw hz_d hρ
      rcases mem_garnettCarlesonSquare_iff.mp hz with ⟨_, hzr, θ, hθ, hzeq⟩
      have h1z : 1 - ‖z‖ ≤ h := by linarith
      have hw_r : 1 - h' ≤ ‖w‖ := by dsimp [h']; linarith
      have hw_lo : 1 / 2 < ‖w‖ := by linarith
      have hz_lo : 3 / 4 ≤ ‖z‖ := by linarith
      have hwd : ‖w - z‖ < 1 / 6 := hsub_lt.trans_le (by linarith)
      let θ_sh : ℝ := θ - θ₀
      have hw_rot : ‖w * Complex.exp (-((θ₀ : ℂ) * Complex.I)) -
          z * Complex.exp (-((θ₀ : ℂ) * Complex.I))‖ = ‖w - z‖ := by
        rw [← sub_mul, norm_mul, show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_rot : z * Complex.exp (-((θ₀ : ℂ) * Complex.I)) =
          (‖z‖ : ℂ) * Complex.exp ((θ_sh : ℂ) * Complex.I) := by
        conv_lhs => rw [hzeq, mul_assoc, ← Complex.exp_add]
        congr 2
        change (θ : ℂ) * Complex.I + -((θ₀ : ℂ) * Complex.I) = ((θ - θ₀ : ℝ) : ℂ) * Complex.I
        push_cast; ring
      have hθ_sh : θ_sh ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2, Real.two_le_pi]⟩
      have hnorm_rot : ‖w * Complex.exp (-((θ₀ : ℂ) * Complex.I))‖ = ‖w‖ := by
        rw [norm_mul, show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnorm_zrot : ‖z * Complex.exp (-((θ₀ : ℂ) * Complex.I))‖ = ‖z‖ := by
        rw [norm_mul, show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      obtain ⟨k, _, harg⟩ := arg_near_of_norm_sub_lt (by rw [hnorm_rot]; exact hw_lo)
        (by rw [hnorm_zrot]; exact hz_lo) hθ_sh (by rw [hnorm_zrot]; exact hz_rot)
        (by rwa [hw_rot])
      let φ : ℝ :=
        θ₀ + Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) + 2 * Real.pi * k
      have hbd : |θ - φ| ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := by
        rw [hw_rot, hnorm_zrot] at harg
        calc |θ - φ| = |θ_sh - (Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
              2 * Real.pi * k)| := by dsimp only [θ_sh, φ]; ring_nf
          _ ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := harg
      have hbd3 : |θ - φ| ≤ 3 * h := by
        have hpi : 2 * Real.pi / (3 * ‖z‖) ≤ 32 / 9 := by
          have : 3 * (3 / 4 : ℝ) ≤ 3 * ‖z‖ := by linarith
          calc 2 * Real.pi / (3 * ‖z‖) ≤ 2 * 4 / (3 * (3 / 4)) :=
                div_le_div₀ (by positivity) (by linarith [Real.pi_lt_four]) (by positivity) this
            _ = 32 / 9 := by norm_num
        have h1 : (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ ≤ (32 / 9) * ((2 / 3) * h) :=
          mul_le_mul hpi (by linarith) (norm_nonneg _) (by positivity)
        linarith
      have hφ_mem : φ ∈ Icc θ' (θ' + h') := by
        obtain ⟨h1, h2⟩ := abs_le.mp hbd3
        exact ⟨by dsimp [θ']; linarith [hθ.1], by dsimp [θ', h']; linarith [hθ.2]⟩
      have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        have hm := Complex.norm_mul_exp_arg_mul_I (w * Complex.exp (-((θ₀ : ℂ) * Complex.I)))
        rw [hnorm_rot] at hm
        have h1 : w = (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) *
            Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
        have hper : Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I k
        have harg_w : (φ : ℂ) * Complex.I =
            ((Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) : ℂ) * Complex.I +
              (θ₀ : ℂ) * Complex.I) +
              ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
          change ((θ₀ + Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * Complex.I))) +
            2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = _
          push_cast; ring
        conv_lhs => rw [h1, ← hm, mul_assoc, ← Complex.exp_add]
        rw [harg_w, Complex.exp_add, Complex.exp_add, hper, mul_one, ← Complex.exp_add]
      exact mem_garnettCarlesonSquare_iff.mpr ⟨hw, hw_r, φ, hφ_mem, hw_eq⟩
    calc ∫⁻ z in diskHyperbolicNbhd (garnettCarlesonSquare θ₀ h) (1 / 4),
          ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2)
        ≤ ∫⁻ z in garnettCarlesonSquare θ' h', ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) :=
          lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal (C₀ * h') := hC₀ hf hb θ' hh'0 hh'2
      _ ≤ ENNReal.ofReal (max (7 * C₀) (8 * Real.pi) * h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C₀ * h' = (7 * C₀) * h := by dsimp [h']; ring
            _ ≤ max (7 * C₀) (8 * Real.pi) * h :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le

private lemma garnettDyadicBox_topHalf_nbhd_mem_bounds {w : ℂ} {b : GarnettDyadicBox}
    (hw : w ∈ diskHyperbolicNbhd b.topHalf (1 / 4)) :
    (3 / 5 * (1 - ‖w‖) < b.width ∧ b.width < 6 * (1 - ‖w‖)) ∧
      ∃ k ∈ ({0, 1} : Finset ℤ),
        |(b.angleLeft + b.width / 2) - (Complex.arg w + 2 * Real.pi * k)| ≤ 3 * b.width := by
  rcases mem_diskHyperbolicNbhd_iff.mp hw with ⟨hw_d, z, hz, hρ⟩
  have hz_d := b.square_subset_ball (b.topHalf_subset_square hz)
  obtain ⟨hsub_lt, h1w_lo, h1w_hi⟩ :=
    norm_sub_lt_two_thirds_one_sub_of_diskPseudoDist_lt_quarter hw_d hz_d hρ
  rcases mem_garnettCarlesonTopHalf_iff.mp hz with ⟨hz_sq, hzr_hi⟩
  rcases mem_garnettCarlesonSquare_iff.mp hz_sq with ⟨_, hzr_lo, θ, hθ, hzeq⟩
  have h1z_lo : b.width / 2 ≤ 1 - ‖z‖ := by linarith
  have h1z_hi : 1 - ‖z‖ ≤ b.width := by linarith
  have hw_rad : 3 / 5 * (1 - ‖w‖) < b.width ∧ b.width < 6 * (1 - ‖w‖) :=
    ⟨by linarith, by linarith⟩
  have hw_gt_half : 1 / 2 < ‖w‖ := by linarith [b.width_lt_quarter]
  have hz_ge : 3 / 4 ≤ ‖z‖ := by linarith [b.width_lt_quarter]
  have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨b.angleLeft_nonneg.trans hθ.1,
      hθ.2.trans (b.angleRight_eq_angleLeft_add_width ▸ b.angleRight_le_two_pi)⟩
  have hhd : ‖w - z‖ < 1 / 6 := hsub_lt.trans_le (by linarith [b.width_lt_quarter])
  obtain ⟨k, hk, harg⟩ := arg_near_of_norm_sub_lt hw_gt_half hz_ge hθ_mem hzeq hhd
  have hpi : 2 * Real.pi / (3 * ‖z‖) ≤ 32 / 9 := by
    calc 2 * Real.pi / (3 * ‖z‖) ≤ 2 * 4 / (3 * (3 / 4)) :=
          div_le_div₀ (by positivity) (by linarith [Real.pi_lt_four]) (by positivity) (by linarith)
      _ = 32 / 9 := by norm_num
  have h25 : |θ - (Complex.arg w + 2 * Real.pi * k)| ≤ 5 / 2 * b.width := calc
    |θ - (Complex.arg w + 2 * Real.pi * k)|
        ≤ (2 * Real.pi / (3 * ‖z‖)) * ‖w - z‖ := harg
    _ ≤ (32 / 9) * ((2 / 3) * (1 - ‖z‖)) :=
        mul_le_mul hpi hsub_lt.le (norm_nonneg _) (by positivity)
    _ ≤ (32 / 9) * ((2 / 3) * b.width) := by gcongr
    _ ≤ 5 / 2 * b.width := by linarith [b.width_pos]
  have hmid : |(b.angleLeft + b.width / 2) - θ| ≤ b.width / 2 :=
    abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have htri : |(b.angleLeft + b.width / 2) - (Complex.arg w + 2 * Real.pi * k)| ≤ 3 * b.width :=
    (abs_sub_le (b.angleLeft + b.width / 2) θ (Complex.arg w + 2 * Real.pi * k)).trans
      (by linarith)
  exact ⟨hw_rad, k, hk, htri⟩

/-- **Bounded overlap of $1/4$-hyperbolic top-half neighborhoods**: every point $w \in \mathbb{D}$
lies in $\mathcal{N}_{1/4}(b.\mathrm{topHalf})$ for at most $56$ dyadic boxes $b$. -/
theorem garnettDyadicBox_topHalf_boundedOverlap {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ B : Finset GarnettDyadicBox, B.card ≤ 56 ∧
      ∀ b : GarnettDyadicBox, w ∈ diskHyperbolicNbhd b.topHalf (1 / 4) → b ∈ B := by
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  have hex : ∃ d : ℕ, 2 * Real.pi / (32 * (2 : ℝ) ^ d) < 6 * (1 - ‖w‖) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / (32 * (6 * (1 - ‖w‖))))
    refine ⟨N, ?_⟩
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 2 * Real.pi < (N : ℝ) * (32 * (6 * (1 - ‖w‖))) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * (6 * (1 - ‖w‖)))).mp hN
    rw [div_lt_iff₀ (by positivity)]
    calc 2 * Real.pi < (N : ℝ) * (32 * (6 * (1 - ‖w‖))) := h1
      _ = (32 * (6 * (1 - ‖w‖))) * (N : ℝ) := by ring
      _ ≤ (32 * (6 * (1 - ‖w‖))) * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left hpow.le (by positivity)
      _ = 6 * (1 - ‖w‖) * (32 * (2 : ℝ) ^ N) := by ring
  classical
  let d₀ : ℕ := Nat.find hex
  let layerBoxes : ℕ → Finset GarnettDyadicBox := fun d ↦
    ({0, 1} : Finset ℤ).biUnion fun k ↦
      let c : ℝ := (Complex.arg w + 2 * Real.pi * k) / (2 * Real.pi / (32 * (2 : ℝ) ^ d)) - 1 / 2
      (Finset.Icc ⌈c - 3⌉ ⌊c + 3⌋).biUnion fun m ↦
        if hm : 0 ≤ m ∧ m.toNat < 32 * 2 ^ d then {⟨d, m.toNat, hm.2⟩} else ∅
  let B : Finset GarnettDyadicBox := (Finset.Ico d₀ (d₀ + 4)).biUnion layerBoxes
  have hcard : B.card ≤ 56 := by
    have hlayer_card : ∀ d : ℕ, (layerBoxes d).card ≤ 14 := fun d ↦ by
      refine Finset.card_biUnion_le.trans ?_
      have hk_le : ∀ k : ℤ, ((Finset.Icc ⌈(Complex.arg w + 2 * Real.pi * k) /
          (2 * Real.pi / (32 * (2 : ℝ) ^ d)) - 1 / 2 - 3⌉
          ⌊(Complex.arg w + 2 * Real.pi * k) /
          (2 * Real.pi / (32 * (2 : ℝ) ^ d)) - 1 / 2 + 3⌋).biUnion fun m ↦
            if hm : 0 ≤ m ∧ m.toNat < 32 * 2 ^ d then
              ({⟨d, m.toNat, hm.2⟩} : Finset GarnettDyadicBox)
            else ∅).card ≤ 7 := fun k ↦ by
        set c : ℝ :=
          (Complex.arg w + 2 * Real.pi * k) / (2 * Real.pi / (32 * (2 : ℝ) ^ d)) - 1 / 2
        refine Finset.card_biUnion_le.trans ?_
        have h1 : ∑ m ∈ Finset.Icc ⌈c - 3⌉ ⌊c + 3⌋,
            (if hm : 0 ≤ m ∧ m.toNat < 32 * 2 ^ d then
              ({⟨d, m.toNat, hm.2⟩} : Finset GarnettDyadicBox) else ∅).card ≤
            ∑ _m ∈ Finset.Icc ⌈c - 3⌉ ⌊c + 3⌋, 1 :=
          Finset.sum_le_sum fun m _ ↦ by split_ifs <;> simp
        refine h1.trans ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
        have hlo : c - 3 ≤ (⌈c - 3⌉ : ℝ) := Int.le_ceil _
        have hhi : (⌊c + 3⌋ : ℝ) ≤ c + 3 := Int.floor_le _
        have hdiff : (⌊c + 3⌋ + 1 - ⌈c - 3⌉ : ℝ) ≤ 7 := by linarith
        have hdiffZ : ⌊c + 3⌋ + 1 - ⌈c - 3⌉ ≤ 7 := by exact_mod_cast hdiff
        omega
      calc ∑ k ∈ ({0, 1} : Finset ℤ), _ ≤ ∑ _k ∈ ({0, 1} : Finset ℤ), 7 :=
            Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = 14 := by norm_num
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ d ∈ Finset.Ico d₀ (d₀ + 4), (layerBoxes d).card
        ≤ ∑ _d ∈ Finset.Ico d₀ (d₀ + 4), 14 := Finset.sum_le_sum fun d _ ↦ hlayer_card d
      _ = 56 := by simp
  refine ⟨B, hcard, fun b hb ↦ ?_⟩
  obtain ⟨⟨hwidth_lo, hwidth_hi⟩, k, hk, hangle⟩ := garnettDyadicBox_topHalf_nbhd_mem_bounds hb
  have hd₀ : 2 * Real.pi / (32 * (2 : ℝ) ^ d₀) < 6 * (1 - ‖w‖) := Nat.find_spec hex
  have hd_ge : d₀ ≤ b.depth := by
    by_contra! hlt
    have := Nat.find_min hex hlt
    rw [← GarnettDyadicBox.width_def] at this
    linarith
  have hd_lt : b.depth < d₀ + 4 := by
    by_contra! hge
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (b.depth - d₀) := by
      have : 4 ≤ b.depth - d₀ := by omega
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (b.depth - d₀) := pow_le_pow_right₀ one_le_two this
    have hdiv : b.width ≤ (2 * Real.pi / (32 * (2 : ℝ) ^ d₀)) / 16 := by
      rw [GarnettDyadicBox.width_def]
      have hp : (2 : ℝ) ^ b.depth = (2 : ℝ) ^ d₀ * (2 : ℝ) ^ (b.depth - d₀) := by
        rw [← pow_add, Nat.add_sub_cancel' hd_ge]
      rw [hp]
      calc 2 * Real.pi / (32 * ((2 : ℝ) ^ d₀ * (2 : ℝ) ^ (b.depth - d₀)))
          = (2 * Real.pi / (32 * (2 : ℝ) ^ d₀)) / (2 : ℝ) ^ (b.depth - d₀) := by ring
        _ ≤ (2 * Real.pi / (32 * (2 : ℝ) ^ d₀)) / 16 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow
    linarith
  rw [Finset.mem_biUnion]
  refine ⟨b.depth, Finset.mem_Ico.mpr ⟨hd_ge, hd_lt⟩, ?_⟩
  dsimp only [layerBoxes]
  rw [Finset.mem_biUnion]
  refine ⟨k, hk, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨(b.idx : ℤ), Finset.mem_Icc.mpr ?_, ?_⟩
  · set w_d := 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth)
    have hwd_pos : 0 < w_d := by positivity
    have hbw : b.width = w_d := rfl
    rw [GarnettDyadicBox.angleLeft_def, hbw] at hangle
    have hdiv : |((b.idx : ℝ) - ((Complex.arg w + 2 * Real.pi * k) / w_d - 1 / 2))| ≤ 3 := by
      rw [show (b.idx : ℝ) - ((Complex.arg w + 2 * Real.pi * k) / w_d - 1 / 2) =
          (((b.idx : ℝ) * w_d + w_d / 2) - (Complex.arg w + 2 * Real.pi * k)) / w_d by
        field_simp [hwd_pos.ne']; ring]
      rw [abs_div, abs_of_pos hwd_pos, div_le_iff₀ hwd_pos]
      exact hangle
    obtain ⟨h1, h2⟩ := abs_le.mp hdiv
    exact ⟨Int.ceil_le.mpr (by exact_mod_cast (by linarith : _ ≤ (b.idx : ℝ))),
      Int.le_floor.mpr (by exact_mod_cast (by linarith : (b.idx : ℝ) ≤ _))⟩
  · simp [b.idx_lt]

/-- **Dyadic grid-point separation**: inside any interval $[a, b]$ of length at most $h > 0$, at
most one point is a grid boundary point of dyadic mesh size strictly greater than $h$. -/
lemma dyadicGridPoint_unique_in_interval {a b h : ℝ} (hab : b - a ≤ h) (_hh : 0 < h)
    {d₁ d₂ : ℕ} {k₁ k₂ : ℕ}
    (hx₁ : (k₁ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₁)) ∈ Icc a b)
    (hx₂ : (k₂ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₂)) ∈ Icc a b)
    (hw₁ : h < 2 * Real.pi / (32 * (2 : ℝ) ^ d₁))
    (hw₂ : h < 2 * Real.pi / (32 * (2 : ℝ) ^ d₂)) :
    (k₁ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₁)) =
      (k₂ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₂)) := by
  by_contra hne
  set d := max d₁ d₂
  set w := 2 * Real.pi / (32 * (2 : ℝ) ^ d)
  have hw_pos : 0 < w := by positivity
  have h1 : (k₁ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₁)) =
      ((k₁ * 2 ^ (d - d₁) : ℕ) : ℝ) * w := by
    have hp : (2 : ℝ) ^ d = (2 : ℝ) ^ d₁ * (2 : ℝ) ^ (d - d₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
    dsimp [w]; push_cast; rw [hp]; field_simp [pow_ne_zero]
  have h2 : (k₂ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₂)) =
      ((k₂ * 2 ^ (d - d₂) : ℕ) : ℝ) * w := by
    have hp : (2 : ℝ) ^ d = (2 : ℝ) ^ d₂ * (2 : ℝ) ^ (d - d₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
    dsimp [w]; push_cast; rw [hp]; field_simp [pow_ne_zero]
  rw [h1, h2] at hne
  have hm_ne : k₁ * 2 ^ (d - d₁) ≠ k₂ * 2 ^ (d - d₂) := fun hm ↦ hne (by rw [hm])
  have hw_gt : h < w := by
    dsimp only [w, d]; rcases le_total d₁ d₂ with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  have hdist : w ≤ |(k₁ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₁)) -
      (k₂ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₂))| := by
    rw [h1, h2, ← sub_mul, abs_mul, abs_of_pos hw_pos]
    have hge1 : (1 : ℝ) ≤ |((k₁ * 2 ^ (d - d₁) : ℕ) : ℝ) - ((k₂ * 2 ^ (d - d₂) : ℕ) : ℝ)| := by
      have : (k₁ * 2 ^ (d - d₁) : ℤ) ≠ (k₂ * 2 ^ (d - d₂) : ℤ) := by exact_mod_cast hm_ne
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
    exact le_mul_of_one_le_left hw_pos.le hge1
  have habs : |(k₁ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₁)) -
      (k₂ : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d₂))| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩
  linarith

end Complex
