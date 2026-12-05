module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic Boxes and Haar Wavelets on `[0, 1)^d`

Foundational theory of $d$-dimensional half-open dyadic boxes and dyadic Haar wavelets on the unit
cube $[0, 1)^d \subset \mathbb{R}^d$ equipped with Lebesgue measure `volume`.

## Main declarations

* `PaperLib.MeasureTheory.unitCube`: the half-open unit cube $[0, 1)^d$ with measurability and
  volume API.
* `PaperLib.MeasureTheory.dyadicInterval1D`, `PaperLib.MeasureTheory.dyadicInterval1DEven`,
  `PaperLib.MeasureTheory.dyadicInterval1DOdd`: 1D dyadic intervals and their halving partition.
* `PaperLib.MeasureTheory.haarPosBound`, `PaperLib.MeasureTheory.haar1D`: 1D unnormalized Haar
  wavelets on $[0, 1)$ with zero mean, $L^2([0, 1))$ orthogonality, and orthogonality to coarser
  dyadic intervals.
* `PaperLib.MeasureTheory.DyadicBox`, `PaperLib.MeasureTheory.DyadicBox.SubUnitCube`,
  `PaperLib.MeasureTheory.DyadicBox.totalOrder`, `PaperLib.MeasureTheory.DyadicBox.toSet`,
  `PaperLib.MeasureTheory.DyadicBox.ofIsoCube`: $d$-dimensional dyadic boxes and bridge to
  `TauCeti.dyadicCube`.
* `PaperLib.MeasureTheory.HaarIndex`, `PaperLib.MeasureTheory.HaarIndex.InUnitCube`,
  `PaperLib.MeasureTheory.HaarIndex.totalOrder`, `PaperLib.MeasureTheory.constHaarIndex`,
  `PaperLib.MeasureTheory.HaarIndex.haarFun`, `PaperLib.MeasureTheory.HaarIndex.posSet`,
  `PaperLib.MeasureTheory.HaarIndex.negSet`, `PaperLib.MeasureTheory.HaarIndex.suppSet`,
  `PaperLib.MeasureTheory.haarShapeFinset`, `PaperLib.MeasureTheory.haarFinset`,
  `PaperLib.MeasureTheory.haarShapeCount`:
  multidimensional Haar wavelets, sign-support sets, slices, and combinatorial counts.
* `PaperLib.MeasureTheory.haarInner`, `PaperLib.MeasureTheory.haarNormSq`,
  `PaperLib.MeasureTheory.haarCoeff`:
  $L^2([0, 1)^d)$ inner products, orthogonality, balanced half-support volumes, and orthogonality
  of dyadic box indicators to strictly higher-order Haar wavelets.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Half-Open Unit Cube -/

/-- The half-open unit cube $[0, 1)^d \subset \mathbb{R}^d$. -/
@[expose] def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

theorem unitCube_def (d : ℕ) : unitCube d = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1 := by rfl

@[simp, grind =] theorem mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := by simp [unitCube]

@[measurability] theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

@[simp] theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube, Real.volume_pi_Ico]; simp

@[simp] theorem volume_real_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by
  rw [measureReal_def, volume_unitCube, ENNReal.toReal_one]

/-- The origin $0 \in \mathbb{R}^d$ lies in $[0, 1)^d$. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩

/-- The half-open unit cube $[0, 1)^d$ is nonempty for every dimension $d$. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-! ### 2. One-Dimensional Dyadic Intervals and Haar Wavelets -/

/-- The 1D half-open dyadic interval $[a 2^{-\ell}, (a + 1) 2^{-\ell})$. -/
@[expose] noncomputable def dyadicInterval1D (ℓ a : ℤ) : Set ℝ :=
  Set.Ico ((a : ℝ) * (2 : ℝ) ^ (-ℓ)) (((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ))

theorem dyadicInterval1D_def (ℓ a : ℤ) :
    dyadicInterval1D ℓ a =
      Set.Ico ((a : ℝ) * (2 : ℝ) ^ (-ℓ)) (((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ)) := by rfl

@[simp, grind =] theorem mem_dyadicInterval1D {ℓ a : ℤ} {x : ℝ} :
    x ∈ dyadicInterval1D ℓ a ↔
      (a : ℝ) * (2 : ℝ) ^ (-ℓ) ≤ x ∧ x < ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := Iff.rfl

/-- The left (even) half of `dyadicInterval1D ℓ a`. -/
@[expose] noncomputable def dyadicInterval1DEven (ℓ a : ℤ) : Set ℝ :=
  dyadicInterval1D (ℓ + 1) (2 * a)

/-- The right (odd) half of `dyadicInterval1D ℓ a`. -/
@[expose] noncomputable def dyadicInterval1DOdd (ℓ a : ℤ) : Set ℝ :=
  dyadicInterval1D (ℓ + 1) (2 * a + 1)

theorem dyadicInterval1DEven_def (ℓ a : ℤ) :
    dyadicInterval1DEven ℓ a = dyadicInterval1D (ℓ + 1) (2 * a) := by rfl

theorem dyadicInterval1DOdd_def (ℓ a : ℤ) :
    dyadicInterval1DOdd ℓ a = dyadicInterval1D (ℓ + 1) (2 * a + 1) := by rfl

@[measurability] theorem measurableSet_dyadicInterval1D (ℓ a : ℤ) :
    MeasurableSet (dyadicInterval1D ℓ a) := measurableSet_Ico

/-- The Lebesgue measure of `dyadicInterval1D ℓ a` is `ENNReal.ofReal (2 ^ (-ℓ))`. -/
theorem volume_dyadicInterval1D (ℓ a : ℤ) :
    volume (dyadicInterval1D ℓ a) = ENNReal.ofReal ((2 : ℝ) ^ (-ℓ)) := by
  rw [dyadicInterval1D, Real.volume_Ico]; congr 1; ring

/-- The real-valued Lebesgue volume of `dyadicInterval1D ℓ a` is $2^{-\ell}$. -/
theorem volume_real_dyadicInterval1D (ℓ a : ℤ) :
    volume.real (dyadicInterval1D ℓ a) = (2 : ℝ) ^ (-ℓ) := by
  rw [measureReal_def, volume_dyadicInterval1D, ENNReal.toReal_ofReal (zpow_nonneg zero_le_two _)]

private lemma mem_dyadicInterval1D_iff_cube (ℓ a : ℤ) (x : ℝ) :
    x ∈ dyadicInterval1D ℓ a ↔
      (fun _ : Unit ↦ x) ∈ TauCeti.dyadicCube (-ℓ) (fun _ ↦ a) := by
  rw [TauCeti.dyadicCube_eq_pi]; simp [dyadicInterval1D]

/-- The left and right halves of a dyadic interval are disjoint. -/
theorem disjoint_dyadicInterval1DEven_odd (ℓ a : ℤ) :
    Disjoint (dyadicInterval1DEven ℓ a) (dyadicInterval1DOdd ℓ a) :=
  Set.disjoint_left.2 fun _ he ho ↦ by
    rw [dyadicInterval1DEven, mem_dyadicInterval1D] at he
    rw [dyadicInterval1DOdd, mem_dyadicInterval1D] at ho; push_cast at he ho; linarith

/-- Every dyadic interval is the union of its even and odd halves. -/
theorem dyadicInterval1D_eq_even_union_odd (ℓ a : ℤ) :
    dyadicInterval1D ℓ a = dyadicInterval1DEven ℓ a ∪ dyadicInterval1DOdd ℓ a := by
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(ℓ + 1)) = (2 : ℝ) ^ (-ℓ) := by
    rw [show -(ℓ + 1) = -ℓ - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ + 1)) := zpow_pos two_pos _
  have hL : (2 * (a : ℝ)) * (2 : ℝ) ^ (-(ℓ + 1)) = (a : ℝ) * (2 : ℝ) ^ (-ℓ) := by
    rw [mul_assoc, mul_comm (a : ℝ), ← mul_assoc, h2]; ring
  have hR : (2 * (a : ℝ) + 1 + 1) * (2 : ℝ) ^ (-(ℓ + 1)) =
      ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := by
    rw [show 2 * (a : ℝ) + 1 + 1 = ((a : ℝ) + 1) * 2 by ring, mul_assoc, h2]
  simp only [dyadicInterval1DEven, dyadicInterval1DOdd, dyadicInterval1D]
  push_cast; rw [hL, hR]
  exact (Set.Ico_union_Ico_eq_Ico (by rw [← hL]; nlinarith) (by rw [← hR]; nlinarith)).symm

/-- A dyadic interval of order $\ell \in \mathbb{N}$ with $0 \le a < 2^\ell$ lies in $[0, 1)$. -/
theorem dyadicInterval1D_subset_Ico {ℓ : ℕ} {a : ℤ} (ha0 : 0 ≤ a)
    (ha : a < (2 : ℤ) ^ ℓ) : dyadicInterval1D (ℓ : ℤ) a ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx; rw [mem_dyadicInterval1D] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos two_pos _
  have ha1' : (a : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast Int.add_one_le_iff.mpr ha
  refine ⟨le_trans (mul_nonneg (by exact_mod_cast ha0) hpos.le) hx.1, hx.2.trans_le ?_⟩
  calc ((a : ℝ) + 1) * (2 : ℝ) ^ (-(ℓ : ℤ))
      ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℤ)) := mul_le_mul_of_nonneg_right ha1' hpos.le
    _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

/-- Distinct dyadic intervals of the same order are disjoint. -/
theorem disjoint_dyadicInterval1D_of_ne {ℓ a b : ℤ} (hab : a ≠ b) :
    Disjoint (dyadicInterval1D ℓ a) (dyadicInterval1D ℓ b) :=
  Set.disjoint_left.2 fun x ha hb ↦
    Set.disjoint_left.mp
      ((TauCeti.disjoint_dyadicCube (ι := Unit) (k := -ℓ) (m := fun _ ↦ a)
        (m' := fun _ ↦ b)).2 fun h ↦ hab (congrFun h ()))
      ((mem_dyadicInterval1D_iff_cube ℓ a x).mp ha)
      ((mem_dyadicInterval1D_iff_cube ℓ b x).mp hb)

/-- Every dyadic interval of order `ℓ' ≥ ℓ` is either a subset of or disjoint from
`dyadicInterval1D ℓ a`. -/
theorem dyadicInterval1D_subset_or_disjoint {ℓ ℓ' a a' : ℤ} (hℓ : ℓ ≤ ℓ') :
    dyadicInterval1D ℓ' a' ⊆ dyadicInterval1D ℓ a ∨
      Disjoint (dyadicInterval1D ℓ' a') (dyadicInterval1D ℓ a) := by
  rcases TauCeti.dyadicCube_subset_or_disjoint (ι := Unit) (neg_le_neg hℓ)
    (fun _ ↦ a') (fun _ ↦ a) with hsub | hdisj
  · exact Or.inl fun x hx ↦ (mem_dyadicInterval1D_iff_cube ℓ a x).mpr
      (hsub ((mem_dyadicInterval1D_iff_cube ℓ' a' x).mp hx))
  · exact Or.inr (Set.disjoint_left.2 fun x hx' hx ↦ Set.disjoint_left.mp hdisj
      ((mem_dyadicInterval1D_iff_cube ℓ' a' x).mp hx')
      ((mem_dyadicInterval1D_iff_cube ℓ a x).mp hx))

/-- Valid 1D Haar position bound at order $s$: `1` for $s = 0$ and $2^{s - 1}$ for $s \ge 1$. -/
def haarPosBound : ℕ → ℕ
  | 0 => 1
  | s + 1 => 2 ^ s

@[simp, grind =] theorem haarPosBound_zero : haarPosBound 0 = 1 := by rfl

@[simp, grind =] theorem haarPosBound_succ (s : ℕ) : haarPosBound (s + 1) = 2 ^ s := by rfl

/-- The 1D unnormalized Haar wavelet of order $s$ and position $p$: $\mathbf{1}_{[0, 1)}$ for
$s = 0$, and $\mathbf{1}_{I_{\mathrm{even}}} - \mathbf{1}_{I_{\mathrm{odd}}}$ for $s + 1$. -/
noncomputable def haar1D : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => (Set.Ico (0 : ℝ) 1).indicator 1 x
  | s + 1, p, x =>
      (dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ))).indicator 1 x -
        (dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ) + 1)).indicator 1 x

@[simp, grind =] theorem haar1D_zero (p : ℕ) (x : ℝ) :
    haar1D 0 p x = (Set.Ico (0 : ℝ) 1).indicator 1 x := by rfl

@[simp, grind =] theorem haar1D_succ (s p : ℕ) (x : ℝ) :
    haar1D (s + 1) p x =
      (dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ))).indicator 1 x -
        (dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ) + 1)).indicator 1 x := by rfl

/-- For `s + 1`, `haar1D (s + 1) p` vanishes outside `dyadicInterval1D s p`. -/
theorem haar1D_succ_eq_zero_of_notMem {s p : ℕ} {x : ℝ}
    (hx : x ∉ dyadicInterval1D (s : ℤ) (p : ℤ)) : haar1D (s + 1) p x = 0 := by
  rw [dyadicInterval1D_eq_even_union_odd, Set.mem_union, not_or] at hx
  rw [haar1D_succ, Set.indicator_of_notMem (by exact hx.1),
    Set.indicator_of_notMem (by exact hx.2), sub_self]

/-- A valid 1D Haar wavelet vanishes outside $[0, 1)$. -/
theorem haar1D_eq_zero_of_notMem_Ico {s p : ℕ} (hp : p < haarPosBound s) {x : ℝ}
    (hx : x ∉ Set.Ico (0 : ℝ) 1) : haar1D s p x = 0 := by
  cases s with
  | zero => rw [haar1D_zero, Set.indicator_of_notMem hx]
  | succ s =>
    rw [haarPosBound_succ] at hp
    exact haar1D_succ_eq_zero_of_notMem fun hmem ↦
      hx (dyadicInterval1D_subset_Ico (Int.natCast_nonneg p) (by exact_mod_cast hp) hmem)

/-- Every 1D Haar wavelet takes values in $\{-1, 0, 1\}$. -/
theorem haar1D_mem_values (s p : ℕ) (x : ℝ) :
    haar1D s p x = -1 ∨ haar1D s p x = 0 ∨ haar1D s p x = 1 := by
  cases s with
  | zero => rw [haar1D_zero]; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [hx]
  | succ s =>
    rw [haar1D_succ]
    by_cases he : x ∈ dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ))
    · have ho : x ∉ dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ) + 1) :=
        Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (s : ℤ) (p : ℤ)) he
      simp [he, ho]
    · by_cases ho : x ∈ dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ) + 1) <;> simp [he, ho]

/-- Pointwise bound $|h_{s, p}(x)| \le 1$. -/
theorem abs_haar1D_le_one (s p : ℕ) (x : ℝ) : |haar1D s p x| ≤ 1 := by
  rcases haar1D_mem_values s p x with h | h | h <;> rw [h] <;> norm_num

@[fun_prop] theorem measurable_haar1D (s p : ℕ) : Measurable (haar1D s p) := by
  cases s with
  | zero => exact measurable_const.indicator measurableSet_Ico
  | succ s =>
    exact (measurable_const.indicator (measurableSet_dyadicInterval1D _ _)).sub
      (measurable_const.indicator (measurableSet_dyadicInterval1D _ _))

/-- Pointwise square of `haar1D (s + 1) p` equals the indicator of `dyadicInterval1D s p`. -/
theorem haar1D_succ_sq (s p : ℕ) (x : ℝ) :
    haar1D (s + 1) p x * haar1D (s + 1) p x =
      (dyadicInterval1D (s : ℤ) (p : ℤ)).indicator 1 x := by
  rw [haar1D_succ]
  conv_rhs => rw [dyadicInterval1D_eq_even_union_odd]
  by_cases he : x ∈ dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ))
  · have ho : x ∉ dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ) + 1) :=
      Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (s : ℤ) (p : ℤ)) he
    simp [dyadicInterval1DEven, dyadicInterval1DOdd, he, ho]
  · by_cases ho : x ∈ dyadicInterval1D ((s : ℤ) + 1) (2 * (p : ℤ) + 1) <;>
      simp [dyadicInterval1DEven, dyadicInterval1DOdd, he, ho]

/-- Every non-constant 1D Haar wavelet ($s \ge 1$) has integral $0$ over $\mathbb{R}$. -/
theorem integral_haar1D_eq_zero {s : ℕ} (hs : 1 ≤ s) (p : ℕ) : ∫ x, haar1D s p x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hint (a : ℤ) :
      Integrable ((dyadicInterval1D ((k : ℤ) + 1) a).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_dyadicInterval1D _ _)
  simp_rw [haar1D_succ]
  rw [integral_sub (hint _) (hint _),
    integral_indicator_one (measurableSet_dyadicInterval1D _ _),
    integral_indicator_one (measurableSet_dyadicInterval1D _ _),
    volume_real_dyadicInterval1D, volume_real_dyadicInterval1D, sub_self]

/-- On $[0, 1)$, every valid non-constant 1D Haar wavelet has integral $0$. -/
theorem setIntegral_Ico_haar1D_eq_zero {s p : ℕ} (hs : 1 ≤ s) (hp : p < haarPosBound s) :
    ∫ x in Set.Ico (0 : ℝ) 1, haar1D s p x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hx ↦ haar1D_eq_zero_of_notMem_Ico hp hx]
  exact integral_haar1D_eq_zero hs p

/-- The indicator of a dyadic interval of order $\ell$ is orthogonal on $[0, 1)$ to every
1D Haar wavelet of strictly higher order $s > \ell$. -/
theorem setIntegral_Ico_indicator_dyadicInterval1D_mul_haar1D_eq_zero
    {ℓ s p : ℕ} {a : ℤ} (hℓs : ℓ < s) (hp : p < haarPosBound s) :
    ∫ x in Set.Ico (0 : ℝ) 1,
      (dyadicInterval1D (ℓ : ℤ) a).indicator (1 : ℝ → ℝ) x * haar1D s p x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hle : (ℓ : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp hℓs
  rcases dyadicInterval1D_subset_or_disjoint (a := a) (a' := (p : ℤ)) hle with hsub | hdisj
  · rw [setIntegral_congr_fun measurableSet_Ico (g := haar1D (k + 1) p) fun x _ ↦ by
      by_cases hx : x ∈ dyadicInterval1D (k : ℤ) (p : ℤ)
      · rw [Set.indicator_of_mem (hsub hx), Pi.one_apply, one_mul]
      · rw [haar1D_succ_eq_zero_of_notMem hx, mul_zero]]
    exact setIntegral_Ico_haar1D_eq_zero (Nat.succ_pos k) hp
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ dyadicInterval1D (k : ℤ) (p : ℤ)
    · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx), zero_mul]
    · rw [haar1D_succ_eq_zero_of_notMem hx, mul_zero]

/-- Squared $L^2([0, 1))$ norm of a valid 1D Haar wavelet. -/
theorem setIntegral_Ico_haar1D_mul_haar1D_self {s p : ℕ} (hp : p < haarPosBound s) :
    ∫ x in Set.Ico (0 : ℝ) 1, haar1D s p x * haar1D s p x =
      if s = 0 then 1 else (2 : ℝ) ^ (-((s - 1 : ℕ) : ℤ)) := by
  cases s with
  | zero =>
    simp only [↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (1 : ℝ))
      fun _ hx ↦ by simp [hx], setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : dyadicInterval1D (k : ℤ) (p : ℤ) ⊆ Set.Ico (0 : ℝ) 1 :=
      dyadicInterval1D_subset_Ico (Int.natCast_nonneg p) (by
        rw [haarPosBound_succ] at hp; exact_mod_cast hp)
    simp_rw [haar1D_succ_sq]
    rw [setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
      Set.inter_eq_right.mpr hsub, show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      setIntegral_const, smul_eq_mul, mul_one, volume_real_dyadicInterval1D]

/-- 1D $L^2([0, 1))$ orthogonality of distinct valid Haar wavelets. -/
theorem setIntegral_Ico_haar1D_mul_haar1D_of_ne {s₁ p₁ s₂ p₂ : ℕ}
    (hp₁ : p₁ < haarPosBound s₁) (hp₂ : p₂ < haarPosBound s₂)
    (hne : s₁ ≠ s₂ ∨ p₁ ≠ p₂) :
    ∫ x in Set.Ico (0 : ℝ) 1, haar1D s₁ p₁ x * haar1D s₂ p₂ x = 0 := by
  have hlt_case : ∀ {a pa b pb : ℕ}, pb < haarPosBound b → a < b →
      ∫ x in Set.Ico (0 : ℝ) 1, haar1D a pa x * haar1D b pb x = 0 := by
    intro a pa b pb hpb hab
    cases a with
    | zero =>
      rw [setIntegral_congr_fun measurableSet_Ico (g := haar1D b pb) fun _ hx ↦ by simp [hx]]
      exact setIntegral_Ico_haar1D_eq_zero hab hpb
    | succ k =>
      let ind (q : ℤ) : ℝ → ℝ := (dyadicInterval1D ((k + 1 : ℕ) : ℤ) q).indicator 1
      have hsub_mul (x : ℝ) : haar1D (k + 1) pa x * haar1D b pb x =
          ind (2 * pa) x * haar1D b pb x - ind (2 * pa + 1) x * haar1D b pb x := by
        rw [haar1D_succ, sub_mul]; rfl
      have hint (q : ℤ) :
          IntegrableOn (fun x ↦ ind q x * haar1D b pb x) (Set.Ico (0 : ℝ) 1) volume := by
        refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp)
          ((measurable_const.indicator (measurableSet_dyadicInterval1D _ _)).mul
            (measurable_haar1D b pb)).aestronglyMeasurable 1 ?_
        filter_upwards with x; rw [Real.norm_eq_abs, abs_mul]
        have h1 : |ind q x| ≤ 1 := by
          dsimp only [ind]
          by_cases hx : x ∈ dyadicInterval1D ((k + 1 : ℕ) : ℤ) q
          · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_one]
          · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one
        exact (mul_le_mul h1 (abs_haar1D_le_one b pb x) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      simp_rw [hsub_mul]
      rw [integral_sub (hint _) (hint _),
        setIntegral_Ico_indicator_dyadicInterval1D_mul_haar1D_eq_zero hab hpb,
        setIntegral_Ico_indicator_dyadicInterval1D_mul_haar1D_eq_zero hab hpb, sub_self]
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact hlt_case hp₂ hlt
  · have hpne : p₁ ≠ p₂ := hne.resolve_left (not_not.mpr rfl)
    cases s₁ with
    | zero => rw [haarPosBound_zero] at hp₁ hp₂; omega
    | succ k =>
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      have hdisj := disjoint_dyadicInterval1D_of_ne (ℓ := (k : ℤ))
        (show (p₁ : ℤ) ≠ (p₂ : ℤ) by exact_mod_cast hpne)
      by_cases hx : x ∈ dyadicInterval1D (k : ℤ) (p₁ : ℤ)
      · rw [haar1D_succ_eq_zero_of_notMem (Set.disjoint_left.mp hdisj hx), mul_zero]
      · rw [haar1D_succ_eq_zero_of_notMem hx, zero_mul]
  · simp_rw [mul_comm (haar1D s₁ p₁ _)]; exact hlt_case hp₁ hgt

/-! ### 3. Multidimensional Dyadic Boxes -/

/-- A $d$-dimensional axis-aligned dyadic box $\prod_i [a_i 2^{-\ell_i}, (a_i+1) 2^{-\ell_i})$. -/
@[ext] structure DyadicBox (d : ℕ) where
  /-- Coordinate dyadic orders $\ell_i \in \mathbb{N}$. -/
  order : Fin d → ℕ
  /-- Coordinate integer positions $a_i \in \mathbb{Z}$. -/
  pos : Fin d → ℤ

namespace DyadicBox

variable {d : ℕ}

/-- Predicate asserting that every coordinate interval of `B` lies inside $[0, 1)$. -/
@[expose] def SubUnitCube (B : DyadicBox d) : Prop :=
  ∀ i, 0 ≤ B.pos i ∧ B.pos i < (2 : ℤ) ^ (B.order i)

@[grind =] theorem subUnitCube_iff {B : DyadicBox d} :
    B.SubUnitCube ↔ ∀ i, 0 ≤ B.pos i ∧ B.pos i < (2 : ℤ) ^ (B.order i) := Iff.rfl

theorem SubUnitCube.pos_nonneg {B : DyadicBox d} (hB : B.SubUnitCube) (i : Fin d) :
    0 ≤ B.pos i := (hB i).1

theorem SubUnitCube.pos_lt {B : DyadicBox d} (hB : B.SubUnitCube) (i : Fin d) :
    B.pos i < (2 : ℤ) ^ (B.order i) := (hB i).2

/-- Total dyadic order $\sum_i \ell_i$ of a $d$-dimensional dyadic box. -/
def totalOrder (B : DyadicBox d) : ℕ := ∑ i, B.order i

theorem totalOrder_def (B : DyadicBox d) : B.totalOrder = ∑ i, B.order i := by rfl

/-- The subset $\prod_i [a_i 2^{-\ell_i}, (a_i+1) 2^{-\ell_i}) \subset \mathbb{R}^d$ of `B`. -/
noncomputable def toSet (B : DyadicBox d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ dyadicInterval1D (B.order i) (B.pos i)

theorem toSet_def (B : DyadicBox d) :
    B.toSet = Set.pi Set.univ fun i ↦ dyadicInterval1D (B.order i) (B.pos i) := by rfl

@[simp, grind =] theorem mem_toSet {B : DyadicBox d} {x : Fin d → ℝ} :
    x ∈ B.toSet ↔ ∀ i, x i ∈ dyadicInterval1D (B.order i) (B.pos i) := by simp [toSet]

/-- Embed an isotropic `TauCeti.dyadicCube` of level $-\ell$ and position `m` as a `DyadicBox d`. -/
def ofIsoCube (ℓ : ℕ) (m : Fin d → ℤ) : DyadicBox d := ⟨fun _ ↦ ℓ, m⟩

@[simp, grind =] theorem ofIsoCube_order (ℓ : ℕ) (m : Fin d → ℤ) :
    (ofIsoCube ℓ m).order = fun _ ↦ ℓ := by rfl

@[simp, grind =] theorem ofIsoCube_pos (ℓ : ℕ) (m : Fin d → ℤ) :
    (ofIsoCube ℓ m).pos = m := by rfl

/-- An isotropic dyadic box coincides setwise with `TauCeti.dyadicCube (-(ℓ : ℤ)) m`. -/
theorem toSet_ofIsoCube_eq_dyadicCube (ℓ : ℕ) (m : Fin d → ℤ) :
    (ofIsoCube ℓ m).toSet = TauCeti.dyadicCube (-(ℓ : ℤ)) m := by
  rw [TauCeti.dyadicCube_eq_pi, toSet]; rfl

@[measurability] theorem measurableSet_toSet (B : DyadicBox d) : MeasurableSet B.toSet :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_dyadicInterval1D _ _

/-- A dyadic box satisfying `B.SubUnitCube` is contained in `[0, 1)^d`. -/
theorem toSet_subset_unitCube {B : DyadicBox d} (hB : B.SubUnitCube) : B.toSet ⊆ unitCube d :=
  fun _ hx ↦ mem_unitCube.mpr fun i ↦
    dyadicInterval1D_subset_Ico (hB.pos_nonneg i) (hB.pos_lt i) (mem_toSet.mp hx i)

/-- The Lebesgue measure of `B` is `ENNReal.ofReal (2 ^ (-(B.totalOrder : ℤ)))`. -/
theorem volume_toSet (B : DyadicBox d) :
    volume B.toSet = ENNReal.ofReal ((2 : ℝ) ^ (-(B.totalOrder : ℤ))) := by
  rw [toSet, volume_pi_pi]; simp_rw [volume_dyadicInterval1D]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ zpow_nonneg zero_le_two _)]
  congr 1; simp_rw [zpow_neg, zpow_natCast]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, totalOrder]

/-- The real-valued Lebesgue volume of `B` is $2^{-\mathrm{totalOrder}(B)}$. -/
theorem volume_real_toSet (B : DyadicBox d) :
    volume.real B.toSet = (2 : ℝ) ^ (-(B.totalOrder : ℤ)) := by
  rw [measureReal_def, volume_toSet, ENNReal.toReal_ofReal (zpow_nonneg zero_le_two _)]

/-- In positive dimension, `DyadicBox d` is nontrivial. -/
instance instNontrivial [NeZero d] : Nontrivial (DyadicBox d) :=
  ⟨⟨⟨0, 0⟩, ⟨0, fun _ ↦ 1⟩, fun h ↦ by
    have := congrArg (fun B : DyadicBox d ↦ B.pos ⟨0, NeZero.pos d⟩) h; norm_num at this⟩⟩

/-- Positive witness: the unit cube itself is a `SubUnitCube` dyadic box. -/
theorem exists_subUnitCube (d : ℕ) : ∃ B : DyadicBox d, B.SubUnitCube :=
  ⟨⟨0, 0⟩, fun _ ↦ ⟨le_rfl, by simp⟩⟩

/-- Negative witness: in positive dimension, not every `DyadicBox d` lies inside $[0, 1)^d$. -/
theorem exists_not_subUnitCube [NeZero d] : ∃ B : DyadicBox d, ¬ B.SubUnitCube :=
  ⟨⟨0, fun _ ↦ -1⟩, fun h ↦ by have := h.pos_nonneg ⟨0, NeZero.pos d⟩; linarith⟩

end DyadicBox

/-! ### 4. Multidimensional Haar Wavelet Indices, Functions, and Slices -/

/-- Index $(s, p)$ of a $d$-dimensional tensor Haar wavelet. -/
@[ext] structure HaarIndex (d : ℕ) where
  /-- Coordinate Haar orders $s_i \in \mathbb{N}$. -/
  shape : Fin d → ℕ
  /-- Coordinate Haar positions $p_i \in \mathbb{N}$. -/
  pos : Fin d → ℕ
  deriving DecidableEq

namespace HaarIndex

variable {d : ℕ}

/-- Predicate asserting that `H` indexes a valid Haar wavelet supported in $[0, 1)^d$. -/
@[expose] def InUnitCube (H : HaarIndex d) : Prop := ∀ i, H.pos i < haarPosBound (H.shape i)

@[grind =] theorem inUnitCube_iff {H : HaarIndex d} :
    H.InUnitCube ↔ ∀ i, H.pos i < haarPosBound (H.shape i) := Iff.rfl

/-- Total Haar order $\sum_i s_i$ of a $d$-dimensional Haar index. -/
def totalOrder (H : HaarIndex d) : ℕ := ∑ i, H.shape i

theorem totalOrder_def (H : HaarIndex d) : H.totalOrder = ∑ i, H.shape i := by rfl

/-- The $d$-dimensional tensor Haar wavelet $H(x) = \prod_i h_{s_i, p_i}(x_i)$. -/
noncomputable def haarFun (H : HaarIndex d) (x : Fin d → ℝ) : ℝ :=
  ∏ i, haar1D (H.shape i) (H.pos i) (x i)

theorem haarFun_def (H : HaarIndex d) (x : Fin d → ℝ) :
    H.haarFun x = ∏ i, haar1D (H.shape i) (H.pos i) (x i) := by rfl

/-- Positive support $H^+ = \{x \in [0, 1)^d : H(x) = 1\}$. -/
def posSet (H : HaarIndex d) : Set (Fin d → ℝ) := {x ∈ unitCube d | H.haarFun x = 1}

/-- Negative support $H^- = \{x \in [0, 1)^d : H(x) = -1\}$. -/
def negSet (H : HaarIndex d) : Set (Fin d → ℝ) := {x ∈ unitCube d | H.haarFun x = -1}

/-- Support $\mathrm{supp}(H) = \{x \in [0, 1)^d : H(x) \neq 0\}$ of `H` inside $[0, 1)^d$. -/
def suppSet (H : HaarIndex d) : Set (Fin d → ℝ) := {x ∈ unitCube d | H.haarFun x ≠ 0}

@[simp, grind =] theorem mem_posSet {H : HaarIndex d} {x : Fin d → ℝ} :
    x ∈ H.posSet ↔ x ∈ unitCube d ∧ H.haarFun x = 1 := Iff.rfl

@[simp, grind =] theorem mem_negSet {H : HaarIndex d} {x : Fin d → ℝ} :
    x ∈ H.negSet ↔ x ∈ unitCube d ∧ H.haarFun x = -1 := Iff.rfl

@[simp, grind =] theorem mem_suppSet {H : HaarIndex d} {x : Fin d → ℝ} :
    x ∈ H.suppSet ↔ x ∈ unitCube d ∧ H.haarFun x ≠ 0 := Iff.rfl

@[fun_prop] theorem measurable_haarFun (H : HaarIndex d) : Measurable H.haarFun :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_haar1D _ _).comp (measurable_pi_apply i)

/-- Every multidimensional Haar wavelet takes values in $\{-1, 0, 1\}$. -/
theorem haarFun_mem_values (H : HaarIndex d) (x : Fin d → ℝ) :
    H.haarFun x = -1 ∨ H.haarFun x = 0 ∨ H.haarFun x = 1 :=
  Finset.prod_induction (fun i ↦ haar1D (H.shape i) (H.pos i) (x i))
    (fun y : ℝ ↦ y = -1 ∨ y = 0 ∨ y = 1)
    (fun _ _ ha hb ↦ by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num)
    (Or.inr (Or.inr rfl)) (fun i _ ↦ haar1D_mem_values (H.shape i) (H.pos i) (x i))

/-- Pointwise bound $|H(x)| \le 1$. -/
theorem abs_haarFun_le_one (H : HaarIndex d) (x : Fin d → ℝ) : |H.haarFun x| ≤ 1 := by
  rcases H.haarFun_mem_values x with h | h | h <;> rw [h] <;> norm_num

/-- A valid multidimensional Haar wavelet vanishes outside $[0, 1)^d$. -/
theorem haarFun_eq_zero_of_notMem_unitCube {H : HaarIndex d} (hH : H.InUnitCube)
    {x : Fin d → ℝ} (hx : x ∉ unitCube d) : H.haarFun x = 0 := by
  rw [mem_unitCube, not_forall] at hx; obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (haar1D_eq_zero_of_notMem_Ico (hH i) hi)

@[measurability] theorem measurableSet_posSet (H : HaarIndex d) : MeasurableSet H.posSet :=
  (measurableSet_unitCube d).inter (H.measurable_haarFun (measurableSet_singleton 1))

@[measurability] theorem measurableSet_negSet (H : HaarIndex d) : MeasurableSet H.negSet :=
  (measurableSet_unitCube d).inter (H.measurable_haarFun (measurableSet_singleton (-1)))

@[measurability] theorem measurableSet_suppSet (H : HaarIndex d) : MeasurableSet H.suppSet :=
  (measurableSet_unitCube d).inter (H.measurable_haarFun (measurableSet_singleton 0).compl)

theorem disjoint_posSet_negSet (H : HaarIndex d) : Disjoint H.posSet H.negSet :=
  Set.disjoint_left.2 fun _ hp hn ↦ by
    have : (1 : ℝ) = -1 := hp.2.symm.trans hn.2; norm_num at this

theorem posSet_subset_unitCube (H : HaarIndex d) : H.posSet ⊆ unitCube d := fun _ h ↦ h.1

theorem negSet_subset_unitCube (H : HaarIndex d) : H.negSet ⊆ unitCube d := fun _ h ↦ h.1

theorem suppSet_subset_unitCube (H : HaarIndex d) : H.suppSet ⊆ unitCube d := fun _ h ↦ h.1

/-- The support of `H` inside $[0, 1)^d$ is the disjoint union of $H^+$ and $H^-$. -/
theorem suppSet_eq_posSet_union_negSet (H : HaarIndex d) : H.suppSet = H.posSet ∪ H.negSet := by
  ext x; simp only [mem_suppSet, Set.mem_union, mem_posSet, mem_negSet]
  refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases H.haarFun_mem_values x with h | h | h
    · exact Or.inr ⟨hx, h⟩
    · exact (hne h).elim
    · exact Or.inl ⟨hx, h⟩
  · rcases h with ⟨hx, h⟩ | ⟨hx, h⟩ <;> exact ⟨hx, by rw [h]; norm_num⟩

/-- On $[0, 1)^d$, every Haar wavelet equals $\mathbf{1}_{H^+} - \mathbf{1}_{H^-}$. -/
theorem haarFun_eq_indicator_posSet_sub_negSet (H : HaarIndex d) {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) :
    H.haarFun x =
      H.posSet.indicator (1 : (Fin d → ℝ) → ℝ) x -
        H.negSet.indicator (1 : (Fin d → ℝ) → ℝ) x := by
  rcases H.haarFun_mem_values x with h | h | h <;>
    simp [Set.indicator, mem_posSet, mem_negSet, hx, h] <;> norm_num

/-- On $[0, 1)^d$, $|H(x)|$ equals $\mathbf{1}_{\mathrm{supp}(H)}(x)$. -/
theorem abs_haarFun_eq_indicator_suppSet (H : HaarIndex d) {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) :
    |H.haarFun x| = H.suppSet.indicator (1 : (Fin d → ℝ) → ℝ) x := by
  rcases H.haarFun_mem_values x with h | h | h <;> simp [mem_suppSet, hx, h]

/-- In positive dimension, `HaarIndex d` is nontrivial. -/
instance instNontrivial [NeZero d] : Nontrivial (HaarIndex d) :=
  ⟨⟨⟨0, 0⟩, ⟨0, fun _ ↦ 1⟩, fun h ↦ by
    have := congrArg (fun H : HaarIndex d ↦ H.pos ⟨0, NeZero.pos d⟩) h; norm_num at this⟩⟩

/-- Positive witness for `HaarIndex.InUnitCube`. -/
theorem exists_inUnitCube (d : ℕ) : ∃ H : HaarIndex d, H.InUnitCube :=
  ⟨⟨0, 0⟩, fun _ ↦ by simp⟩

/-- Negative witness: in positive dimension, not every `HaarIndex d` satisfies `InUnitCube`. -/
theorem exists_not_inUnitCube [NeZero d] : ∃ H : HaarIndex d, ¬ H.InUnitCube :=
  ⟨⟨0, fun _ ↦ 1⟩, fun h ↦ by have := h ⟨0, NeZero.pos d⟩; simp at this⟩

end HaarIndex

/-- The constant order-$0$ Haar index $H_0 = (0, 0)$ on $[0, 1)^d$. -/
def constHaarIndex (d : ℕ) : HaarIndex d := ⟨0, 0⟩

@[simp, grind =] theorem constHaarIndex_shape (d : ℕ) : (constHaarIndex d).shape = 0 := by rfl

@[simp, grind =] theorem constHaarIndex_pos (d : ℕ) : (constHaarIndex d).pos = 0 := by rfl

@[simp, grind =] theorem constHaarIndex_totalOrder (d : ℕ) :
    (constHaarIndex d).totalOrder = 0 := by simp [HaarIndex.totalOrder]

/-- The constant Haar index `constHaarIndex d` lies in `[0, 1)^d`. -/
theorem inUnitCube_constHaarIndex (d : ℕ) : (constHaarIndex d).InUnitCube := fun _ ↦ by simp

/-- Every valid Haar index of total order $0$ equals `constHaarIndex d`. -/
theorem eq_constHaarIndex_of_totalOrder_eq_zero {d : ℕ} {H : HaarIndex d}
    (hH : H.InUnitCube) (h0 : H.totalOrder = 0) : H = constHaarIndex d := by
  rw [HaarIndex.totalOrder, Finset.sum_eq_zero_iff] at h0
  ext i
  · exact h0 i (Finset.mem_univ i)
  · have hp := hH i; rw [h0 i (Finset.mem_univ i), haarPosBound_zero] at hp
    simpa [constHaarIndex] using Nat.lt_one_iff.mp hp

/-- The Haar function of `constHaarIndex d` is the indicator of `unitCube d`. -/
theorem constHaarIndex_haarFun_eq_indicator (d : ℕ) (x : Fin d → ℝ) :
    (constHaarIndex d).haarFun x = (unitCube d).indicator (1 : (Fin d → ℝ) → ℝ) x := by
  rw [HaarIndex.haarFun]
  by_cases hx : x ∈ unitCube d
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact Finset.prod_eq_one fun i _ ↦ by simp [mem_unitCube.mp hx i]
  · rw [Set.indicator_of_notMem hx]
    rw [mem_unitCube, not_forall] at hx; obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Finite set of $d$-dimensional Haar shapes with $h_0 \le \sum_i s_i \le h_1$. -/
def haarShapeFinset (d h₀ h₁ : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h₁ + 1)).filter
    fun s ↦ h₀ ≤ ∑ i, s i ∧ ∑ i, s i ≤ h₁

@[simp, grind =] theorem mem_haarShapeFinset {d h₀ h₁ : ℕ} {s : Fin d → ℕ} :
    s ∈ haarShapeFinset d h₀ h₁ ↔ h₀ ≤ ∑ i, s i ∧ ∑ i, s i ≤ h₁ := by
  simp only [haarShapeFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro ⟨_, hle⟩ i
  have hi := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finite set $\mathcal{H}_{h_0}^{h_1}$ of valid $d$-dimensional Haar indices with total order
in $[h_0, h_1]$. -/
def haarFinset (d h₀ h₁ : ℕ) : Finset (HaarIndex d) :=
  (haarShapeFinset d h₀ h₁).biUnion fun s ↦
    (Fintype.piFinset fun i : Fin d ↦ Finset.range (haarPosBound (s i))).map
      ⟨fun p ↦ ⟨s, p⟩, fun _ _ h ↦ by cases h; rfl⟩

@[grind =] theorem mem_haarFinset_iff {d h₀ h₁ : ℕ} {H : HaarIndex d} :
    H ∈ haarFinset d h₀ h₁ ↔
      H.InUnitCube ∧ h₀ ≤ H.totalOrder ∧ H.totalOrder ≤ h₁ := by
  simp only [haarFinset, Finset.mem_biUnion, mem_haarShapeFinset, Finset.mem_map,
    Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun ⟨_, ⟨h0, h1⟩, _, hp, hEq⟩ ↦ hEq ▸ ⟨hp, h0, h1⟩,
    fun ⟨hH, h0, h1⟩ ↦ ⟨H.shape, ⟨h0, h1⟩, H.pos, hH, by cases H; rfl⟩⟩

/-- Decomposition of $\mathcal{H}_0^h$ into the constant order-$0$ mode and $\mathcal{H}_1^h$. -/
theorem haarFinset_zero_eq_insert (d h : ℕ) :
    haarFinset d 0 h = insert (constHaarIndex d) (haarFinset d 1 h) := by
  ext H; rw [Finset.mem_insert, mem_haarFinset_iff, mem_haarFinset_iff]
  refine ⟨fun ⟨hH, _, hle⟩ ↦ ?_, fun hH ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos H.totalOrder with h0 | hpos
    · exact Or.inl (eq_constHaarIndex_of_totalOrder_eq_zero hH h0)
    · exact Or.inr ⟨hH, hpos, hle⟩
  · rcases hH with rfl | ⟨hH, _, hle⟩
    · exact ⟨inUnitCube_constHaarIndex d, Nat.zero_le _, by simp⟩
    · exact ⟨hH, Nat.zero_le _, hle⟩

/-- Number $W(d, h) = |\mathcal{S}_1^h|$ of nonzero $d$-dimensional Haar shapes of order $\le h$. -/
def haarShapeCount (d h : ℕ) : ℕ := (haarShapeFinset d 1 h).card

theorem haarShapeCount_def (d h : ℕ) : haarShapeCount d h = (haarShapeFinset d 1 h).card := by rfl

@[simp] theorem haarShapeCount_zero_dim (h : ℕ) : haarShapeCount 0 h = 0 := by
  rw [haarShapeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs; rw [mem_haarShapeFinset] at hs; simp at hs

private lemma card_haarShapeFinset_zero (d h : ℕ) :
    (haarShapeFinset d 0 h).card = (h + d).choose d := by
  induction d generalizing h with
  | zero =>
    have hEq : haarShapeFinset 0 0 h = {Fin.elim0} := by
      ext s; simp [Subsingleton.elim s Fin.elim0]
    simp [hEq]
  | succ d ih =>
    let consEmb (k : ℕ) : (Fin d → ℕ) ↪ (Fin (d + 1) → ℕ) :=
      ⟨fun t ↦ Fin.cons k t, fun _ _ hEq ↦ funext fun i ↦ by
        simpa using congrFun hEq i.succ⟩
    have hbi : haarShapeFinset (d + 1) 0 h =
        (Finset.range (h + 1)).biUnion fun k ↦
          (haarShapeFinset d 0 (h - k)).map (consEmb k) := by
      ext s; simp only [mem_haarShapeFinset, Nat.zero_le, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_map]
      refine ⟨fun hs ↦ ?_, fun ⟨k, _, t, ht, hEq⟩ ↦ ?_⟩
      · rw [Fin.sum_univ_succ] at hs
        exact ⟨s 0, by omega, fun i ↦ s i.succ, by dsimp only; omega,
          funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j⟩
      · subst hEq; change ∑ i : Fin (d + 1), Fin.cons k t i ≤ h
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega
    rw [hbi, Finset.card_biUnion]
    · simp_rw [Finset.card_map, ih]
      rw [show ∑ k ∈ Finset.range (h + 1), (h - k + d).choose d =
          ∑ m ∈ Finset.range (h + 1), (m + d).choose d by
        simpa using Finset.sum_range_reflect (fun m ↦ (m + d).choose d) (h + 1)]
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nat.sum_range_add_choose h d
    · intro k₁ _ k₂ _ hne
      change Disjoint ((haarShapeFinset d 0 (h - k₁)).map (consEmb k₁))
        ((haarShapeFinset d 0 (h - k₂)).map (consEmb k₂))
      rw [Finset.disjoint_left]; rintro s hs₁ hs₂; rw [Finset.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨_, _, rfl⟩; rcases hs₂ with ⟨_, _, hEq⟩
      exact hne (show k₂ = k₁ from congrFun hEq 0).symm

/-- Exact stars-and-bars formula: $W(d, h) = \binom{h + d}{d} - 1$. -/
theorem haarShapeCount_eq_choose_sub_one (d h : ℕ) :
    haarShapeCount d h = (h + d).choose d - 1 := by
  have hins : haarShapeFinset d 0 h = insert (0 : Fin d → ℕ) (haarShapeFinset d 1 h) := by
    ext s; rw [Finset.mem_insert, mem_haarShapeFinset, mem_haarShapeFinset]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun h' ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos (∑ i, s i) with h0 | hpos
      · exact Or.inl (funext fun i ↦ (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i))
      · exact Or.inr ⟨hpos, hle⟩
    · rcases h' with rfl | ⟨_, hle⟩ <;> simp [*]
  have hnot : (0 : Fin d → ℕ) ∉ haarShapeFinset d 1 h := by rw [mem_haarShapeFinset]; simp
  have hcard := congrArg Finset.card hins
  rw [card_haarShapeFinset_zero, Finset.card_insert_of_notMem hnot] at hcard
  rw [haarShapeCount]; omega

/-- Hockey-stick sum formula: for $d \ge 1$,
$W(d, h) = \sum_{i = 1}^{h} \binom{i + d - 1}{d - 1}$. -/
theorem haarShapeCount_eq_sum_choose {d : ℕ} (hd : 1 ≤ d) (h : ℕ) :
    haarShapeCount d h = ∑ i ∈ Finset.Icc 1 h, (i + d - 1).choose (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [haarShapeCount_eq_choose_sub_one]
  have hIcc_eq : Finset.Icc 1 h = Finset.Ico 1 (h + 1) := by ext; simp
  have hhs : ∑ i ∈ Finset.Ico 0 (h + 1), (i + k).choose k = (h + (k + 1)).choose (k + 1) := by
    rw [← Finset.range_eq_Ico]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nat.sum_range_add_choose h k
  rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos h), Nat.zero_add, Nat.choose_self] at hhs
  have hcongr : ∑ i ∈ Finset.Ico 1 (h + 1), (i + (k + 1) - 1).choose (k + 1 - 1) =
      ∑ i ∈ Finset.Ico 1 (h + 1), (i + k).choose k :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.add_sub_cancel, show i + (k + 1) - 1 = i + k by omega]
  change (h + (k + 1)).choose (k + 1) - 1 = _
  rw [hIcc_eq, hcongr, ← hhs, Nat.add_sub_cancel_left]

/-- Lower bound $2^{\min(d, h)} - 1 \le W(d, h)$ for all $d, h \in \mathbb{N}$. -/
theorem two_pow_min_sub_one_le_haarShapeCount (d h : ℕ) :
    2 ^ min d h - 1 ≤ haarShapeCount d h := by
  have hpow : ∀ n : ℕ, 2 ^ n ≤ (2 * n).choose n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hmid : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
        rw [Nat.choose_succ_succ,
          Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by omega)]; ring
      have hstep : (2 * k).choose k ≤ (2 * k + 1).choose k := Nat.choose_le_choose k (by omega)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, hmid, pow_succ]; omega
  have hmono : ∀ a b c : ℕ, b ≤ c → (a + b).choose b ≤ (a + c).choose c := by
    intro a b c hbc; induction hbc with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact ih.trans (by rw [Nat.add_succ, Nat.choose_succ_succ]; exact Nat.le_add_right _ _)
  have hchoose : 2 ^ min d h ≤ (h + d).choose d :=
    (hpow (min d h)).trans <|
      (by rw [two_mul] : (2 * min d h).choose (min d h) = _).le.trans <|
      (hmono (min d h) (min d h) d (min_le_left d h)).trans <|
      Nat.choose_le_choose d (Nat.add_le_add_right (min_le_right d h) d)
  rw [haarShapeCount_eq_choose_sub_one]; omega

/-- Coarse polynomial upper bound: $W(d, h) \le (h + 1)^d$. -/
theorem haarShapeCount_le_add_one_pow (d h : ℕ) : haarShapeCount d h ≤ (h + 1) ^ d := by
  rw [haarShapeCount, haarShapeFinset]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset])

/-- Quantitative upper bound for $d \le h$: $W(d, h) \le 25 (h / 2)^d$. -/
theorem haarShapeCount_le_twenty_five_mul {d h : ℕ} (hdh : d ≤ h) :
    (haarShapeCount d h : ℝ) ≤ 25 * ((h : ℝ) / 2) ^ d := by
  have hle : haarShapeCount d h ≤ (h + d).choose d :=
    haarShapeCount_eq_choose_sub_one d h ▸ Nat.sub_le _ 1
  have h1 : (d.factorial : ℝ) * ((h + d).choose d : ℝ) ≤ ((h + d : ℕ) : ℝ) ^ d := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (h + d) d ▸
      Nat.descFactorial_le_pow (h + d) d)
  have hd_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  have hhd_le : ((h + d : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
    have : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hdh
    push_cast; linarith
  have hchoose_le :
      ((h + d).choose d : ℝ) ≤ (4 : ℝ) ^ d / (d.factorial : ℝ) * ((h : ℝ) / 2) ^ d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos, mul_comm _ (d.factorial : ℝ)]
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hhd_le d).trans_eq ?_)
    rw [show (2 * (h : ℝ)) = 4 * ((h : ℝ) / 2) by ring, mul_pow]
  have h4_div : (4 : ℝ) ^ d / (d.factorial : ℝ) ≤ 25 := by
    have hnat : ∀ n : ℕ, 4 ^ n ≤ 25 * n.factorial := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ k ih =>
        match k with
        | 0 | 1 | 2 | 3 => norm_num [Nat.factorial]
        | k + 4 =>
          rw [pow_succ, Nat.factorial_succ]
          calc 4 ^ (k + 4) * 4
              ≤ (25 * (k + 4).factorial) * 4 := Nat.mul_le_mul_right 4 ih
            _ ≤ (25 * (k + 4).factorial) * (k + 4 + 1) := Nat.mul_le_mul_left _ (by omega)
            _ = 25 * ((k + 4 + 1) * (k + 4).factorial) := by ring
    rw [div_le_iff₀ hd_pos]; exact_mod_cast hnat d
  exact le_trans (by exact_mod_cast hle)
    (hchoose_le.trans (mul_le_mul_of_nonneg_right h4_div (by positivity)))

private lemma existsUnique_pos_haar1D_ne_zero {s : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃! p : ℕ, p < haarPosBound s ∧ haar1D s p x ≠ 0 := by
  cases s with
  | zero =>
    refine ⟨0, ⟨by simp, by simp [hx]⟩, fun p hp ↦ ?_⟩
    rw [haarPosBound_zero] at hp; omega
  | succ k =>
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hprod_nonneg : 0 ≤ x * (2 : ℝ) ^ k := mul_nonneg hx.1 h2pos.le
    set p : ℕ := ⌊x * (2 : ℝ) ^ k⌋₊ with hp_def
    have hp_lt : p < 2 ^ k := by
      rw [hp_def, Nat.floor_lt hprod_nonneg]; simpa using mul_lt_mul_of_pos_right hx.2 h2pos
    have hx_mem : x ∈ dyadicInterval1D (k : ℤ) (p : ℤ) := by
      rw [mem_dyadicInterval1D, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
      exact ⟨by simpa [hp_def] using Nat.floor_le hprod_nonneg,
        by simpa [hp_def] using Nat.lt_floor_add_one (x * (2 : ℝ) ^ k)⟩
    have hne : haar1D (k + 1) p x ≠ 0 := fun h0 ↦ by
      have hsq := haar1D_succ_sq k p x
      rw [h0, zero_mul, Set.indicator_of_mem hx_mem, Pi.one_apply] at hsq; norm_num at hsq
    refine ⟨p, ⟨by simpa using hp_lt, hne⟩, fun q ⟨_, hqne⟩ ↦ ?_⟩
    by_contra hqp
    have hmem_q : x ∈ dyadicInterval1D (k : ℤ) (q : ℤ) :=
      by_contra fun hnot ↦ hqne (haar1D_succ_eq_zero_of_notMem hnot)
    exact Set.disjoint_left.mp
      (disjoint_dyadicInterval1D_of_ne (ℓ := (k : ℤ)) (by exact_mod_cast hqp)) hmem_q hx_mem

/-- For every $x \in [0, 1)^d$, $\sum_{H \in \mathcal{H}_1^h} |H(x)| = W(d, h)$. -/
theorem sum_abs_haarFun_eq_haarShapeCount {d h : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∑ H ∈ haarFinset d 1 h, |H.haarFun x| = (haarShapeCount d h : ℝ) := by
  classical
  let posEmb (s : Fin d → ℕ) : (Fin d → ℕ) ↪ HaarIndex d :=
    ⟨fun p ↦ ⟨s, p⟩, fun _ _ hEq ↦ by cases hEq; rfl⟩
  have hbi : haarFinset d 1 h =
      (haarShapeFinset d 1 h).biUnion fun s ↦
        (Fintype.piFinset fun i : Fin d ↦
          Finset.range (haarPosBound (s i))).map (posEmb s) := by rfl
  rw [hbi, Finset.sum_biUnion]
  · simp_rw [Finset.sum_map]
    have hinner : ∀ s ∈ haarShapeFinset d 1 h,
        ∑ p ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (haarPosBound (s i))),
          |(posEmb s p).haarFun x| = 1 := fun s _ ↦ by
      choose q hq_prop hq_uniq using
        fun i : Fin d ↦ existsUnique_pos_haar1D_ne_zero (s := s i) (mem_unitCube.mp hx i)
      have hq_mem : q ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (haarPosBound (s i))) :=
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hq_prop i).1
      rw [Finset.sum_eq_single q]
      · change |(⟨s, q⟩ : HaarIndex d).haarFun x| = 1
        rw [HaarIndex.abs_haarFun_eq_indicator_suppSet _ hx]
        have hsupp : x ∈ (⟨s, q⟩ : HaarIndex d).suppSet :=
          ⟨hx, Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hq_prop i).2⟩
        simp [hsupp]
      · intro p hp hpne
        have ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
          by_contra hall; push Not at hall; exact hpne (funext hall)
        have hzero : haar1D (s i) (p i) (x i) = 0 := by_contra fun hne0 ↦
          hi (hq_uniq i (p i) ⟨Finset.mem_range.mp (Fintype.mem_piFinset.mp hp i), hne0⟩)
        change |(⟨s, p⟩ : HaarIndex d).haarFun x| = 0
        rw [HaarIndex.haarFun, Finset.prod_eq_zero (Finset.mem_univ i) hzero, abs_zero]
      · exact fun hnot ↦ (hnot hq_mem).elim
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one, haarShapeCount]
  · intro s₁ _ s₂ _ hne
    change Disjoint
      ((Fintype.piFinset fun i : Fin d ↦ Finset.range (haarPosBound (s₁ i))).map (posEmb s₁))
      ((Fintype.piFinset fun i : Fin d ↦ Finset.range (haarPosBound (s₂ i))).map (posEmb s₂))
    rw [Finset.disjoint_left]; rintro H h1 h2; rw [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
    exact hne (congrArg HaarIndex.shape hEq).symm

/-! ### 5. `L²([0, 1)^d)` Inner Product, Orthogonality, and Coefficients -/

/-- The $L^2([0, 1)^d)$ inner product $\langle f, H \rangle = \int_{[0, 1)^d} f(x) H(x)\, dx$. -/
noncomputable def haarInner {d : ℕ} (f : (Fin d → ℝ) → ℝ) (H : HaarIndex d) : ℝ :=
  ∫ x in unitCube d, f x * H.haarFun x

theorem haarInner_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (H : HaarIndex d) :
    haarInner f H = ∫ x in unitCube d, f x * H.haarFun x := by rfl

/-- The squared $L^2([0, 1)^d)$ norm $\langle H, H \rangle$. -/
noncomputable def haarNormSq {d : ℕ} (H : HaarIndex d) : ℝ := haarInner H.haarFun H

theorem haarNormSq_def {d : ℕ} (H : HaarIndex d) : haarNormSq H = haarInner H.haarFun H := by rfl

/-- The normalized Haar coefficient $\langle f, H \rangle / \langle H, H \rangle$. -/
noncomputable def haarCoeff {d : ℕ} (f : (Fin d → ℝ) → ℝ) (H : HaarIndex d) : ℝ :=
  haarInner f H / haarNormSq H

theorem haarCoeff_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (H : HaarIndex d) :
    haarCoeff f H = haarInner f H / haarNormSq H := by rfl

private lemma setIntegral_unitCube_prod {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x in unitCube d, ∏ i, g i (x i) = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, g i t := by
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube, volume_pi, Measure.restrict_pi_pi]
  rw [hmeas, integral_fintype_prod_eq_prod]

/-- Factorization of the squared $L^2$ norm of a multidimensional Haar wavelet. -/
theorem haarNormSq_eq_prod {d : ℕ} (H : HaarIndex d) :
    haarNormSq H = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1,
      haar1D (H.shape i) (H.pos i) t * haar1D (H.shape i) (H.pos i) t := by
  rw [haarNormSq, haarInner]; simp_rw [HaarIndex.haarFun, ← Finset.prod_mul_distrib]
  exact setIntegral_unitCube_prod (fun i t ↦ haar1D (H.shape i) (H.pos i) t *
    haar1D (H.shape i) (H.pos i) t)

/-- Every valid $d$-dimensional Haar wavelet has strictly positive squared $L^2([0, 1)^d)$ norm. -/
theorem haarNormSq_pos {d : ℕ} {H : HaarIndex d} (hH : H.InUnitCube) : 0 < haarNormSq H := by
  rw [haarNormSq_eq_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [setIntegral_Ico_haar1D_mul_haar1D_self (hH i)]
  split_ifs
  · exact zero_lt_one
  · exact zpow_pos two_pos _

/-- The squared $L^2([0, 1)^d)$ norm of a Haar wavelet equals the volume of its support. -/
theorem haarNormSq_eq_volume_real_suppSet {d : ℕ} (H : HaarIndex d) :
    haarNormSq H = volume.real H.suppSet := by
  rw [haarNormSq, haarInner]
  have hcongr : Set.EqOn (fun x ↦ H.haarFun x * H.haarFun x)
      (H.suppSet.indicator (1 : (Fin d → ℝ) → ℝ)) (unitCube d) := by
    intro x hx; dsimp only
    rw [show H.haarFun x * H.haarFun x = |H.haarFun x| * |H.haarFun x| by
        rw [← abs_mul, abs_mul_self], H.abs_haarFun_eq_indicator_suppSet hx]
    by_cases hxs : x ∈ H.suppSet <;> simp [hxs]
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr,
    setIntegral_indicator H.measurableSet_suppSet,
    Set.inter_eq_right.mpr H.suppSet_subset_unitCube,
    show (1 : (Fin d → ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    setIntegral_const, smul_eq_mul, mul_one]

/-- Every Haar wavelet satisfies $\langle H, H \rangle \le 1$. -/
theorem haarNormSq_le_one {d : ℕ} (H : HaarIndex d) : haarNormSq H ≤ 1 := by
  rw [haarNormSq_eq_volume_real_suppSet]
  exact (measureReal_mono H.suppSet_subset_unitCube
    (by rw [volume_unitCube]; exact ENNReal.one_ne_top)).trans_eq (volume_real_unitCube d)

/-- Every valid non-constant Haar wavelet ($\mathcal{O}(H) \ge 1$) has integral $0$ over
$[0, 1)^d$. -/
theorem setIntegral_haarFun_eq_zero {d : ℕ} {H : HaarIndex d} (hH : H.InUnitCube)
    (hord : 1 ≤ H.totalOrder) : ∫ x in unitCube d, H.haarFun x = 0 := by
  have ⟨i₀, hi₀⟩ : ∃ i : Fin d, 1 ≤ H.shape i := by
    by_contra hall; push Not at hall
    have h0 : H.totalOrder = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
    omega
  rw [show (fun x ↦ H.haarFun x) = fun x ↦ ∏ i, haar1D (H.shape i) (H.pos i) (x i) from rfl,
    setIntegral_unitCube_prod (fun i t ↦ haar1D (H.shape i) (H.pos i) t)]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (setIntegral_Ico_haar1D_eq_zero hi₀ (hH i₀))

/-- For any valid non-constant Haar wavelet $H$, $|H^+| = |H^-|$. -/
theorem volume_real_posSet_eq_negSet {d : ℕ} {H : HaarIndex d} (hH : H.InUnitCube)
    (hord : 1 ≤ H.totalOrder) : volume.real H.posSet = volume.real H.negSet := by
  have hzero := setIntegral_haarFun_eq_zero hH hord
  have hint (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) :
      IntegrableOn (s.indicator (1 : (Fin d → ℝ) → ℝ)) (unitCube d) volume := by
    refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      (measurable_const.indicator hs).aestronglyMeasurable 1 ?_
    filter_upwards with x; by_cases hx : x ∈ s <;> simp [hx]
  rw [setIntegral_congr_fun (measurableSet_unitCube d)
      (fun _ hx ↦ H.haarFun_eq_indicator_posSet_sub_negSet hx),
    integral_sub (hint _ H.measurableSet_posSet) (hint _ H.measurableSet_negSet),
    setIntegral_indicator H.measurableSet_posSet, setIntegral_indicator H.measurableSet_negSet,
    Set.inter_eq_right.mpr H.posSet_subset_unitCube,
    Set.inter_eq_right.mpr H.negSet_subset_unitCube,
    show (1 : (Fin d → ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hzero
  linarith

/-- For any valid non-constant Haar wavelet $H$, $|H^+| = \langle H, H \rangle / 2$. -/
theorem volume_real_posSet_eq_half_haarNormSq {d : ℕ} {H : HaarIndex d} (hH : H.InUnitCube)
    (hord : 1 ≤ H.totalOrder) : volume.real H.posSet = haarNormSq H / 2 := by
  have hfin (s : Set (Fin d → ℝ)) (hsub : s ⊆ unitCube d) : volume s ≠ ⊤ :=
    ((measure_mono hsub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  have hsupp : volume.real H.suppSet = volume.real H.posSet + volume.real H.negSet := by
    rw [H.suppSet_eq_posSet_union_negSet,
      measureReal_union H.disjoint_posSet_negSet H.measurableSet_negSet
        (hfin _ H.posSet_subset_unitCube) (hfin _ H.negSet_subset_unitCube)]
  rw [haarNormSq_eq_volume_real_suppSet, hsupp, volume_real_posSet_eq_negSet hH hord]; ring

/-- Multidimensional $L^2([0, 1)^d)$ orthogonality of distinct valid Haar wavelets. -/
theorem setIntegral_haarFun_mul_haarFun_of_ne {d : ℕ} {H₁ H₂ : HaarIndex d}
    (hH₁ : H₁.InUnitCube) (hH₂ : H₂.InUnitCube) (hne : H₁ ≠ H₂) :
    ∫ x in unitCube d, H₁.haarFun x * H₂.haarFun x = 0 := by
  have ⟨i₀, hi₀⟩ :
      ∃ i : Fin d, H₁.shape i ≠ H₂.shape i ∨ H₁.pos i ≠ H₂.pos i := by
    by_contra hall; push Not at hall; apply hne
    ext i; exacts [(hall i).1, (hall i).2]
  simp_rw [HaarIndex.haarFun, ← Finset.prod_mul_distrib]
  rw [setIntegral_unitCube_prod (fun i t ↦
    haar1D (H₁.shape i) (H₁.pos i) t * haar1D (H₂.shape i) (H₂.pos i) t)]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (setIntegral_Ico_haar1D_mul_haar1D_of_ne (hH₁ i₀) (hH₂ i₀) hi₀)

/-- Indicator of a dyadic box `B` is orthogonal on $[0, 1)^d$ to every valid Haar wavelet of
strictly greater total order `B.totalOrder < H.totalOrder`. -/
theorem haarInner_indicator_dyadicBox_eq_zero_of_lt {d : ℕ} {B : DyadicBox d}
    {H : HaarIndex d} (hH : H.InUnitCube) (hlt : B.totalOrder < H.totalOrder) :
    haarInner (B.toSet.indicator 1) H = 0 := by
  have ⟨i₀, hi₀⟩ : ∃ i : Fin d, B.order i < H.shape i := by
    by_contra hall; push Not at hall
    have hle : H.totalOrder ≤ B.totalOrder := Finset.sum_le_sum fun i _ ↦ hall i
    omega
  rw [haarInner]
  have hind (x : Fin d → ℝ) :
      B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
        ∏ i, (dyadicInterval1D (B.order i) (B.pos i)).indicator (1 : ℝ → ℝ) (x i) := by
    by_cases hx : x ∈ B.toSet
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (DyadicBox.mem_toSet.mp hx i), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hx]
      rw [DyadicBox.mem_toSet, not_forall] at hx; obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm
  simp_rw [hind, HaarIndex.haarFun, ← Finset.prod_mul_distrib]
  rw [setIntegral_unitCube_prod (fun i t ↦
    (dyadicInterval1D (B.order i) (B.pos i)).indicator (1 : ℝ → ℝ) t *
      haar1D (H.shape i) (H.pos i) t)]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (setIntegral_Ico_indicator_dyadicInterval1D_mul_haar1D_eq_zero hi₀ (hH i₀))

end PaperLib.MeasureTheory
