module

public import PaperLib.Analysis.DyadicSquareFunction.Basic
public import PaperLib.Probability.Martingale.PrincipalSet.WeakSquareFunction
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic Filtrations, Martingales, Uncentered Square Functions, and Bit-Block Independence

Probabilistic and martingale formulation of the one-dimensional dyadic square function on the
half-open unit interval $[0, 1)$ (`MeasureTheory.unitIntervalIco`) equipped with restricted
Lebesgue probability measure `volume.restrict unitIntervalIco`:

1. Dyadic generations `MeasureTheory.dyadicGen1D`, the level-$n$ dyadic index
   `MeasureTheory.unitDyadicIdx`, and dyadic bits `MeasureTheory.unitDyadicBit`.
2. Cylinder-set identification on dyadic subintervals, conditional uniform laws under
   `ProbabilityTheory.cond volume I`, and mutual independence and identical distribution of
   disjoint length-$L$ bit blocks `MeasureTheory.dyadicBitBlock`.
3. The dyadic $\sigma$-algebras `MeasureTheory.dyadicSigmaAlgebra1D`, filtration
   `MeasureTheory.dyadicFiltration1D`, dyadic martingale `MeasureTheory.dyadicMartingale1D`,
   conditional expectation identification, and the uncentered dyadic square functions
   `MeasureTheory.eUncenteredDyadicSquareFunction1D` and
   `MeasureTheory.uncenteredDyadicSquareFunction1D`, bridged to
   `MeasureTheory.martingaleSquareFunInf` and `MeasureTheory.eDyadicSquareFunction1D`.
4. Combinatorial dyadic step martingales `MeasureTheory.IsDyadicStepMartingale` and step
   evaluations `MeasureTheory.dyadicStepEval`, with exact finite-horizon evaluation of averages,
   dyadic martingales, and centered and uncentered square functions, plus nontrivial benchmarks.

## Main declarations

* `MeasureTheory.dyadicGen1D`, `MeasureTheory.unitDyadicIdx`, `MeasureTheory.unitDyadicBit`.
* `MeasureTheory.isProbabilityMeasure_volume_restrict_unitIntervalIco`,
  `MeasureTheory.dyadicSubBitBlock`, `MeasureTheory.dyadicBitBlock`,
  `MeasureTheory.dyadicBitVecNat`, `MeasureTheory.iIndepFun_dyadicBitBlock_fin`,
  `MeasureTheory.iIndepFun_dyadicBitBlock`, `MeasureTheory.identDistrib_dyadicBitBlock`.
* `MeasureTheory.dyadicSigmaAlgebra1D`, `MeasureTheory.dyadicFiltration1D`,
  `MeasureTheory.dyadicMartingale1D`, `MeasureTheory.martingale_dyadicMartingale1D`,
  `MeasureTheory.dyadicMartingale1D_ae_eq_condExp`,
  `MeasureTheory.eUncenteredDyadicSquareFunction1D`,
  `MeasureTheory.uncenteredDyadicSquareFunction1D`.
* `MeasureTheory.IsDyadicStepMartingale`, `MeasureTheory.dyadicStepEval`,
  `MeasureTheory.setAverage_dyadicStepEval_of_le`,
  `MeasureTheory.dyadicMartingale1D_dyadicStepEval_of_le`,
  `MeasureTheory.dyadicMartingale1D_dyadicStepEval_of_ge`,
  `MeasureTheory.eUncenteredDyadicSquareFunction1D_dyadicStepEval`,
  `MeasureTheory.uncenteredDyadicSquareFunction1D_dyadicStepEval`,
  `MeasureTheory.eDyadicSquareFunction1D_dyadicStepEval`,
  `MeasureTheory.rademacherDyadicStep`.
-/

@[expose] public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Dyadic Generations, Dyadic Index, and Dyadic Bits on `[0, 1)` -/

section GenerationsAndBits

private lemma dyadicInterval1D_natCast_lt (n k : ℕ) :
    (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) < ((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
  mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)

private lemma dyadicInterval1D_natCast_eq_Ico (n k : ℕ) :
    dyadicInterval1D (n : ℤ) (k : ℤ) =
      Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) := by
  rw [dyadicInterval1D_def, Int.cast_natCast]

/-- The $n$-th dyadic generation $\mathcal{D}_n$ on $[0, 1)$, consisting of the $2^n$ intervals
$[k 2^{-n}, (k + 1) 2^{-n})$ for $0 \le k < 2^n$. -/
noncomputable def dyadicGen1D (n : ℕ) : Finset (Set ℝ) :=
  (Finset.range (2 ^ n)).map
    ⟨fun k : ℕ ↦ dyadicInterval1D (n : ℤ) (k : ℤ),
      fun _ _ h ↦ Int.ofNat.inj (dyadicInterval1D_inj h).2⟩

/-- Image representation of `dyadicGen1D`. -/
theorem dyadicGen1D_def (n : ℕ) [DecidableEq (Set ℝ)] :
    dyadicGen1D n =
      (Finset.range (2 ^ n)).image (fun k : ℕ ↦ dyadicInterval1D (n : ℤ) (k : ℤ)) := by
  ext I; rw [dyadicGen1D, Finset.mem_map, Finset.mem_image]; simp only [Finset.mem_range]; rfl

@[simp, grind =] theorem mem_dyadicGen1D_iff {n : ℕ} {I : Set ℝ} :
    I ∈ dyadicGen1D n ↔ ∃ k : ℕ, k < 2 ^ n ∧ dyadicInterval1D (n : ℤ) (k : ℤ) = I := by
  rw [dyadicGen1D, Finset.mem_map]; simp only [Finset.mem_range]; rfl

private lemma sum_dyadicGen1D {β : Type*} [AddCommMonoid β] (n : ℕ) (g : Set ℝ → β) :
    (∑ I ∈ dyadicGen1D n, g I) =
      ∑ k ∈ Finset.range (2 ^ n), g (dyadicInterval1D (n : ℤ) (k : ℤ)) := by
  rw [dyadicGen1D, Finset.sum_map]; rfl

@[simp] theorem dyadicGen1D_zero : dyadicGen1D 0 = {unitIntervalIco} := by
  have h0 : dyadicInterval1D ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = unitIntervalIco := by
    simpa using (originDyadicIco_eq_dyadicInterval1D 0).symm.trans originDyadicIco_zero
  ext I; rw [mem_dyadicGen1D_iff, Finset.mem_singleton]
  refine ⟨?_, fun hI ↦ ⟨0, zero_lt_one, h0.trans hI.symm⟩⟩
  rintro ⟨k, hk, heq⟩
  obtain rfl : k = 0 := by omega
  exact heq.symm.trans h0

/-- Generation `n` contains $2^n$ dyadic intervals. -/
@[simp] theorem card_dyadicGen1D (n : ℕ) : (dyadicGen1D n).card = 2 ^ n := by simp [dyadicGen1D]

lemma subset_unitIntervalIco_of_mem_dyadicGen1D {n : ℕ} {I : Set ℝ} (hI : I ∈ dyadicGen1D n) :
    I ⊆ unitIntervalIco := by
  rcases mem_dyadicGen1D_iff.mp hI with ⟨k, hk, rfl⟩
  rw [unitIntervalIco_def]
  exact dyadicInterval1D_subset_Ico (Int.natCast_nonneg k) (by exact_mod_cast hk)

lemma measurableSet_of_mem_dyadicGen1D {n : ℕ} {I : Set ℝ} (hI : I ∈ dyadicGen1D n) :
    MeasurableSet I := by
  rcases mem_dyadicGen1D_iff.mp hI with ⟨_, _, rfl⟩; exact measurableSet_dyadicInterval1D _ _

/-- Distinct intervals in the $n$-th dyadic generation $\mathcal{D}_n$ are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicGen1D (n : ℕ) :
    (dyadicGen1D n : Set (Set ℝ)).PairwiseDisjoint id := by
  intro I hI J hJ hne
  rcases mem_dyadicGen1D_iff.mp hI with ⟨k₁, _, rfl⟩
  rcases mem_dyadicGen1D_iff.mp hJ with ⟨k₂, _, rfl⟩
  exact disjoint_dyadicInterval1D_of_ne fun h ↦ hne (congrArg _ h)

/-- The level-$n$ dyadic index $\lfloor x \cdot 2^n \rfloor_+ \in \mathbb{N}$ of $x \in \mathbb{R}$.
-/
noncomputable def unitDyadicIdx (n : ℕ) (x : ℝ) : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊

/-- Definitional equation for `unitDyadicIdx`. -/
theorem unitDyadicIdx_def (n : ℕ) (x : ℝ) : unitDyadicIdx n x = ⌊x * (2 : ℝ) ^ n⌋₊ := rfl

/-- The $n$-th dyadic bit of $x \in \mathbb{R}$, given by the parity of `unitDyadicIdx (n + 1) x`.
-/
noncomputable def unitDyadicBit (n : ℕ) (x : ℝ) : Bool :=
  decide (unitDyadicIdx (n + 1) x % 2 = 1)

/-- Definitional equation for `unitDyadicBit`. -/
theorem unitDyadicBit_def (n : ℕ) (x : ℝ) :
    unitDyadicBit n x = decide (unitDyadicIdx (n + 1) x % 2 = 1) := rfl

/-- At level `0`, every $x \in [0, 1)$ has dyadic index `0`. -/
theorem unitDyadicIdx_zero_of_mem {x : ℝ} (hx : x ∈ unitIntervalIco) : unitDyadicIdx 0 x = 0 := by
  rw [unitDyadicIdx_def, pow_zero, mul_one, Nat.floor_eq_zero]
  exact (mem_unitIntervalIco_iff.mp hx).2

/-- For $x \in [0, 1)$, `unitDyadicIdx n x < 2 ^ n`. -/
theorem unitDyadicIdx_lt_two_pow {n : ℕ} {x : ℝ} (hx : x ∈ unitIntervalIco) :
    unitDyadicIdx n x < 2 ^ n := by
  obtain ⟨hx0, hx1⟩ := mem_unitIntervalIco_iff.mp hx
  rw [unitDyadicIdx_def]
  refine (Nat.floor_lt (mul_nonneg hx0 (by positivity))).mpr ?_
  calc x * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hx1 (by positivity)
    _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring

/-- Every $x \in [0, 1)$ belongs to the generation-$n$ dyadic interval indexed by
`unitDyadicIdx n x`. -/
theorem mem_dyadicInterval1D_unitDyadicIdx {n : ℕ} {x : ℝ} (hx : x ∈ unitIntervalIco) :
    x ∈ dyadicInterval1D (n : ℤ) (unitDyadicIdx n x : ℤ) := by
  obtain ⟨hx0, _⟩ := mem_unitIntervalIco_iff.mp hx
  have hlo : (unitDyadicIdx n x : ℝ) ≤ x * (2 : ℝ) ^ n :=
    Nat.floor_le (mul_nonneg hx0 (by positivity))
  have hhi : x * (2 : ℝ) ^ n < (unitDyadicIdx n x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos two_pos _
  rw [mem_dyadicInterval1D, Int.cast_natCast]
  exact ⟨calc (unitDyadicIdx n x : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
        ≤ (x * (2 : ℝ) ^ n) * (2 : ℝ) ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right hlo hpos.le
      _ = x := by rw [mul_assoc, h2, mul_one],
    calc x = (x * (2 : ℝ) ^ n) * (2 : ℝ) ^ (-(n : ℤ)) := by rw [mul_assoc, h2, mul_one]
      _ < ((unitDyadicIdx n x : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_lt_mul_of_pos_right hhi hpos⟩

lemma dyadicInterval1D_unitDyadicIdx_mem_dyadicGen1D {n : ℕ} {x : ℝ} (hx : x ∈ unitIntervalIco) :
    dyadicInterval1D (n : ℤ) (unitDyadicIdx n x : ℤ) ∈ dyadicGen1D n :=
  mem_dyadicGen1D_iff.mpr ⟨unitDyadicIdx n x, unitDyadicIdx_lt_two_pow hx, rfl⟩

/-- Uniqueness of the dyadic index on $[0, 1)$: if $k < 2^n$ and $x \in I_{n, k}$, then
`unitDyadicIdx n x = k`. -/
theorem unitDyadicIdx_eq_of_mem {n k : ℕ} {x : ℝ} (hk : k < 2 ^ n)
    (hx : x ∈ dyadicInterval1D (n : ℤ) (k : ℤ)) : unitDyadicIdx n x = k := by
  have hxI : x ∈ unitIntervalIco := by
    rw [unitIntervalIco_def]
    exact dyadicInterval1D_subset_Ico (Int.natCast_nonneg k) (by exact_mod_cast hk) hx
  by_contra hne
  exact Set.disjoint_left.mp
    (disjoint_dyadicInterval1D_of_ne (ℓ := (n : ℤ)) (Int.ofNat_inj.not.mpr hne))
    (mem_dyadicInterval1D_unitDyadicIdx hxI) hx

/-- Binary step formula relating `unitDyadicIdx (n + 1) x`, `unitDyadicIdx n x`, and
`unitDyadicBit n x` on $[0, 1)$. -/
theorem unitDyadicIdx_succ {n : ℕ} {x : ℝ} (hx : x ∈ unitIntervalIco) :
    unitDyadicIdx (n + 1) x = 2 * unitDyadicIdx n x + (if unitDyadicBit n x then 1 else 0) := by
  have hk : unitDyadicIdx n x < 2 ^ n := unitDyadicIdx_lt_two_pow hx
  have hmem := mem_dyadicInterval1D_unitDyadicIdx (n := n) hx
  rw [dyadicInterval1D_eq_even_union_odd, dyadicInterval1DEven_def, dyadicInterval1DOdd_def] at hmem
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rcases hmem with he | ho
  · have he' : x ∈ dyadicInterval1D ((n + 1 : ℕ) : ℤ) ((2 * unitDyadicIdx n x : ℕ) : ℤ) := by
      rw [← hcast]; simpa using he
    have hidx := unitDyadicIdx_eq_of_mem (by rw [pow_succ]; omega) he'
    rw [unitDyadicBit_def, hidx]; simp
  · have ho' : x ∈ dyadicInterval1D ((n + 1 : ℕ) : ℤ) ((2 * unitDyadicIdx n x + 1 : ℕ) : ℤ) := by
      rw [← hcast]; simpa using ho
    have hidx := unitDyadicIdx_eq_of_mem (by rw [pow_succ]; omega) ho'
    have hmod : (2 * unitDyadicIdx n x + 1) % 2 = 1 := by omega
    rw [unitDyadicBit_def, hidx, hmod]; simp

/-- Borel measurability of `unitDyadicIdx n`. -/
@[fun_prop] theorem measurable_unitDyadicIdx (n : ℕ) : Measurable (unitDyadicIdx n) :=
  (measurable_id.mul_const ((2 : ℝ) ^ n)).nat_floor

/-- Borel measurability of `unitDyadicBit n`. -/
@[fun_prop] theorem measurable_unitDyadicBit (n : ℕ) : Measurable (unitDyadicBit n) :=
  (measurable_of_countable (fun k : ℕ ↦ decide (k % 2 = 1))).comp
    (measurable_unitDyadicIdx (n + 1))

/-- The intervals in the $n$-th dyadic generation $\mathcal{D}_n$ partition `unitIntervalIco`. -/
theorem biUnion_dyadicGen1D (n : ℕ) : (⋃ I ∈ dyadicGen1D n, I) = unitIntervalIco :=
  Subset.antisymm (iUnion₂_subset fun _ hI ↦ subset_unitIntervalIco_of_mem_dyadicGen1D hI)
    fun _ hx ↦ mem_iUnion₂.mpr ⟨_, dyadicInterval1D_unitDyadicIdx_mem_dyadicGen1D hx,
      mem_dyadicInterval1D_unitDyadicIdx hx⟩

/-- Every 1D dyadic subinterval of $[0, 1)$ belongs to $\mathcal{D}_n$ for some $n \in \mathbb{N}$.
-/
theorem mem_dyadicSubintervals1D_unitIntervalIco_iff {I : Set ℝ} :
    I ∈ dyadicSubintervals1D unitIntervalIco ↔ ∃ n : ℕ, I ∈ dyadicGen1D n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨ℓ, a, rfl⟩, hsub⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-ℓ) := zpow_pos two_pos _
    have hleft_mem : (a : ℝ) * (2 : ℝ) ^ (-ℓ) ∈ dyadicInterval1D ℓ a :=
      mem_dyadicInterval1D.mpr ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) hpos⟩
    have ha0_real : (0 : ℝ) ≤ (a : ℝ) :=
      nonneg_of_mul_nonneg_left (mem_unitIntervalIco_iff.mp (hsub hleft_mem)).1 hpos
    have ha0 : 0 ≤ a := by exact_mod_cast ha0_real
    have hsup_le : ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) ≤ 1 := by
      rw [← sSup_dyadicInterval1D ℓ a]
      exact csSup_le (dyadicInterval1D_nonempty ℓ a) fun x hx ↦
        (mem_unitIntervalIco_iff.mp (hsub hx)).2.le
    have hpow_le : (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (0 : ℤ) := by
      rw [zpow_zero]
      calc (2 : ℝ) ^ (-ℓ) = 1 * (2 : ℝ) ^ (-ℓ) := (one_mul _).symm
        _ ≤ ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := mul_le_mul_of_nonneg_right (by linarith) hpos.le
        _ ≤ 1 := hsup_le
    have hℓ0 : 0 ≤ ℓ := by have := (zpow_le_zpow_iff_right₀ one_lt_two).mp hpow_le; omega
    lift ℓ to ℕ using hℓ0; lift a to ℕ using ha0
    have hak : a < 2 ^ ℓ := by
      have h1 : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ ℓ := by
        calc (a : ℝ) + 1 = ((a : ℝ) + 1) * (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ ℓ := by
              rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), mul_one]
          _ ≤ 1 * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_right hsup_le (by positivity)
          _ = (2 : ℝ) ^ ℓ := one_mul _
      have h2 : a + 1 ≤ 2 ^ ℓ := by exact_mod_cast h1
      omega
    exact ⟨ℓ, mem_dyadicGen1D_iff.mpr ⟨a, hak, rfl⟩⟩
  · rintro ⟨n, hI⟩
    rcases mem_dyadicGen1D_iff.mp hI with ⟨k, hk, rfl⟩
    exact ⟨isDyadicInterval1D_iff.mpr ⟨n, k, rfl⟩,
      subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨k, hk, rfl⟩)⟩

end GenerationsAndBits

/-! ### 2. Probability Space `volume.restrict unitIntervalIco` and Bit-Block Independence -/

section BitBlockIndependence

/-- Restricted Lebesgue measure on $[0, 1)$ is a probability measure. -/
instance isProbabilityMeasure_volume_restrict_unitIntervalIco :
    IsProbabilityMeasure (volume.restrict unitIntervalIco) :=
  ⟨by rw [Measure.restrict_apply_univ, unitIntervalIco_def, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]⟩

@[simp] lemma volume_unitIntervalIco : volume unitIntervalIco = 1 := by
  rw [unitIntervalIco_def, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

@[simp] lemma volume_real_unitIntervalIco : volume.real unitIntervalIco = 1 := by
  rw [measureReal_def, volume_unitIntervalIco, ENNReal.toReal_one]

@[measurability] lemma measurableSet_unitIntervalIco : MeasurableSet unitIntervalIco := by
  rw [unitIntervalIco_def]; exact measurableSet_Ico

@[simp] lemma volume_dyadicInterval1D_natCast (n : ℕ) (a : ℤ) :
    volume (dyadicInterval1D (n : ℤ) a) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [volume_dyadicInterval1D, zpow_neg, zpow_natCast, ← inv_pow,
    ENNReal.ofReal_pow (by positivity), ← one_div, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]

/-- Shifted length-$L$ dyadic bit block $(\varepsilon_m(x), \dots, \varepsilon_{m + L - 1}(x))$. -/
noncomputable def dyadicSubBitBlock (m L : ℕ) (x : ℝ) : Fin L → Bool :=
  fun j ↦ unitDyadicBit (m + j.1) x

theorem dyadicSubBitBlock_def (m L : ℕ) (x : ℝ) :
    dyadicSubBitBlock m L x = fun j ↦ unitDyadicBit (m + j.1) x := rfl

@[simp, grind =] theorem dyadicSubBitBlock_apply (m L : ℕ) (x : ℝ) (j : Fin L) :
    dyadicSubBitBlock m L x j = unitDyadicBit (m + j.1) x := rfl

/-- The $r$-th disjoint length-$L$ dyadic bit block
$(\varepsilon_{L r}(x), \dots, \varepsilon_{L r + L - 1}(x))$. -/
noncomputable def dyadicBitBlock (L r : ℕ) (x : ℝ) : Fin L → Bool :=
  fun j ↦ unitDyadicBit (L * r + j.1) x

theorem dyadicBitBlock_def (L r : ℕ) (x : ℝ) :
    dyadicBitBlock L r x = fun j ↦ unitDyadicBit (L * r + j.1) x := rfl

@[simp, grind =] theorem dyadicBitBlock_apply (L r : ℕ) (x : ℝ) (j : Fin L) :
    dyadicBitBlock L r x j = unitDyadicBit (L * r + j.1) x := rfl

lemma dyadicBitBlock_eq_dyadicSubBitBlock (L r : ℕ) (x : ℝ) :
    dyadicBitBlock L r x = dyadicSubBitBlock (L * r) L x := rfl

/-- Borel measurability of `dyadicSubBitBlock m L`. -/
@[fun_prop] theorem measurable_dyadicSubBitBlock (m L : ℕ) :
    Measurable (dyadicSubBitBlock m L) :=
  Measurable.of_eval fun j ↦ measurable_unitDyadicBit (m + j.1)

/-- Borel measurability of `dyadicBitBlock L r`. -/
@[fun_prop] theorem measurable_dyadicBitBlock (L r : ℕ) : Measurable (dyadicBitBlock L r) :=
  measurable_dyadicSubBitBlock (L * r) L

/-- Big-endian binary integer $\sum_{j = 0}^{L - 1} v_j 2^{L - 1 - j} \in \{0, \dots, 2^L - 1\}$
encoded by `v : Fin L → Bool`. -/
def dyadicBitVecNat {L : ℕ} (v : Fin L → Bool) : ℕ :=
  ∑ j : Fin L, (if v j then 1 else 0) * 2 ^ (L - 1 - j.1)

theorem dyadicBitVecNat_def {L : ℕ} (v : Fin L → Bool) :
    dyadicBitVecNat v = ∑ j : Fin L, (if v j then 1 else 0) * 2 ^ (L - 1 - j.1) := rfl

@[simp] theorem dyadicBitVecNat_zero (v : Fin 0 → Bool) : dyadicBitVecNat v = 0 := by
  simp [dyadicBitVecNat]

lemma dyadicBitVecNat_succ {L : ℕ} (v : Fin (L + 1) → Bool) :
    dyadicBitVecNat v =
      2 * dyadicBitVecNat (Fin.init v) + (if v (Fin.last L) then 1 else 0) := by
  rw [dyadicBitVecNat_def, Fin.sum_univ_castSucc]
  simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  congr 1; rw [dyadicBitVecNat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.init, show L - i.1 = (L - 1 - i.1) + 1 by omega, pow_succ]; ring

/-- Every length-$L$ bit vector encodes a natural number strictly less than $2^L$. -/
theorem dyadicBitVecNat_lt_two_pow {L : ℕ} (v : Fin L → Bool) : dyadicBitVecNat v < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [dyadicBitVecNat_succ, pow_succ]
    have := ih (Fin.init v); split_ifs <;> omega

/-- Injectivity of the binary encoding `dyadicBitVecNat`. -/
theorem dyadicBitVecNat_injective (L : ℕ) : Function.Injective (dyadicBitVecNat (L := L)) := by
  induction L with
  | zero => intro _ _ _; ext i; exact i.elim0
  | succ L ih =>
    intro v₁ v₂ heq
    rw [dyadicBitVecNat_succ, dyadicBitVecNat_succ] at heq
    have hpair : dyadicBitVecNat (Fin.init v₁) = dyadicBitVecNat (Fin.init v₂) ∧
        v₁ (Fin.last L) = v₂ (Fin.last L) := by
      cases h1 : v₁ (Fin.last L) <;> cases h2 : v₂ (Fin.last L)
      · rw [h1, h2] at heq; exact ⟨by omega, rfl⟩
      · rw [h1, h2] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [h1, h2] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [h1, h2] at heq; exact ⟨by omega, rfl⟩
    have hinit := ih hpair.1
    ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact congrFun hinit i
    · exact hpair.2

/-- Multi-step binary expansion of `unitDyadicIdx (m + L) x` on $[0, 1)$. -/
theorem unitDyadicIdx_add_eq {m L : ℕ} {x : ℝ} (hx : x ∈ unitIntervalIco) :
    unitDyadicIdx (m + L) x =
      unitDyadicIdx m x * 2 ^ L + dyadicBitVecNat (dyadicSubBitBlock m L x) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hinit : Fin.init (dyadicSubBitBlock m (L + 1) x) = dyadicSubBitBlock m L x := by
      ext i; simp [Fin.init]
    rw [← Nat.add_assoc, unitDyadicIdx_succ hx, ih, dyadicBitVecNat_succ, hinit,
      dyadicSubBitBlock_apply, Fin.val_last, pow_succ]
    ring

/-- Exact cylinder set identity: on $I_{m, k}$ ($k < 2^m$), prescribing
`dyadicSubBitBlock m L x = v` cuts out the single generation-$(m + L)$ dyadic interval
$I_{m + L, k 2^L + \nu(v)}$. -/
theorem setOf_mem_dyadicInterval1D_and_dyadicSubBitBlock_eq {m L k : ℕ} (hk : k < 2 ^ m)
    (v : Fin L → Bool) :
    {x ∈ dyadicInterval1D (m : ℤ) (k : ℤ) | dyadicSubBitBlock m L x = v} =
      dyadicInterval1D ((m + L : ℕ) : ℤ) ((k * 2 ^ L + dyadicBitVecNat v : ℕ) : ℤ) := by
  have hsub_lt : k * 2 ^ L + dyadicBitVecNat v < 2 ^ (m + L) := by
    have hv := dyadicBitVecNat_lt_two_pow v
    calc k * 2 ^ L + dyadicBitVecNat v < (k + 1) * 2 ^ L := by linarith
      _ ≤ 2 ^ m * 2 ^ L := Nat.mul_le_mul_right _ hk
      _ = 2 ^ (m + L) := (pow_add 2 m L).symm
  ext x; simp only [Set.mem_sep_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hx, rfl⟩
    have hxI := subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨k, hk, rfl⟩) hx
    have hidx : unitDyadicIdx (m + L) x = k * 2 ^ L + dyadicBitVecNat (dyadicSubBitBlock m L x) :=
      unitDyadicIdx_eq_of_mem hk hx ▸ unitDyadicIdx_add_eq hxI
    simpa [hidx] using mem_dyadicInterval1D_unitDyadicIdx (n := m + L) hxI
  · intro hx
    have hxI := subset_unitIntervalIco_of_mem_dyadicGen1D
      (mem_dyadicGen1D_iff.mpr ⟨_, hsub_lt, rfl⟩) hx
    have hidx := (unitDyadicIdx_add_eq (m := m) (L := L) hxI).symm.trans
      (unitDyadicIdx_eq_of_mem hsub_lt hx)
    have hb1 := dyadicBitVecNat_lt_two_pow (dyadicSubBitBlock m L x)
    have hb2 := dyadicBitVecNat_lt_two_pow v
    have hpos : 0 < 2 ^ L := by positivity
    have hdiv : unitDyadicIdx m x = k := by
      have h1 : (2 ^ L * unitDyadicIdx m x + dyadicBitVecNat (dyadicSubBitBlock m L x)) / 2 ^ L =
          (2 ^ L * k + dyadicBitVecNat v) / 2 ^ L := by
        rw [mul_comm (2 ^ L), mul_comm (2 ^ L) k, hidx]
      rwa [Nat.mul_add_div hpos, Nat.div_eq_of_lt hb1, add_zero,
        Nat.mul_add_div hpos, Nat.div_eq_of_lt hb2, add_zero] at h1
    have hrem : dyadicBitVecNat (dyadicSubBitBlock m L x) = dyadicBitVecNat v :=
      Nat.add_left_cancel (hdiv ▸ hidx)
    exact ⟨hdiv ▸ mem_dyadicInterval1D_unitDyadicIdx hxI, dyadicBitVecNat_injective L hrem⟩

/-- Lebesgue measure of `{x ∈ I_{m, k} | dyadicSubBitBlock m L x = v}`. -/
theorem volume_mem_dyadicInterval1D_and_dyadicSubBitBlock_eq {m L k : ℕ} (hk : k < 2 ^ m)
    (v : Fin L → Bool) :
    volume {x ∈ dyadicInterval1D (m : ℤ) (k : ℤ) | dyadicSubBitBlock m L x = v} =
      ((2 : ℝ≥0∞)⁻¹) ^ (m + L) := by
  rw [setOf_mem_dyadicInterval1D_and_dyadicSubBitBlock_eq hk v, volume_dyadicInterval1D_natCast]

private lemma two_pow_mul_inv_two_pow (m : ℕ) :
    (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞)⁻¹) ^ m = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- Conditional uniform law of `dyadicSubBitBlock m L` on $I_{m, k} \subseteq [0, 1)$ under
`ProbabilityTheory.cond volume I_{m, k}`. -/
theorem cond_dyadicInterval1D_dyadicSubBitBlock_eq {m L k : ℕ} (hk : k < 2 ^ m)
    (v : Fin L → Bool) :
    (ProbabilityTheory.cond volume (dyadicInterval1D (m : ℤ) (k : ℤ)))
        {x | dyadicSubBitBlock m L x = v} = ((2 : ℝ≥0∞)⁻¹) ^ L := by
  rw [ProbabilityTheory.cond_apply (measurableSet_dyadicInterval1D _ _),
    show dyadicInterval1D (m : ℤ) (k : ℤ) ∩ {x | dyadicSubBitBlock m L x = v} =
      {x ∈ dyadicInterval1D (m : ℤ) (k : ℤ) | dyadicSubBitBlock m L x = v} from rfl,
    volume_mem_dyadicInterval1D_and_dyadicSubBitBlock_eq hk v,
    volume_dyadicInterval1D_natCast, pow_add]
  have hne0 : (((2 : ℝ≥0∞)⁻¹) ^ m) ≠ 0 := pow_ne_zero m (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hnetop : (((2 : ℝ≥0∞)⁻¹) ^ m) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

/-- Conditional symmetric Bernoulli law of `unitDyadicBit m` on $I_{m, k} \subseteq [0, 1)$. -/
theorem cond_dyadicInterval1D_unitDyadicBit_eq {m k : ℕ} (hk : k < 2 ^ m) (b : Bool) :
    (ProbabilityTheory.cond volume (dyadicInterval1D (m : ℤ) (k : ℤ)))
        {x | unitDyadicBit m x = b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [show {x : ℝ | unitDyadicBit m x = b} = {x : ℝ | dyadicSubBitBlock m 1 x = fun _ ↦ b} by
    ext x; simp [funext_iff], cond_dyadicInterval1D_dyadicSubBitBlock_eq hk, pow_one]

/-- Uniform law of `dyadicSubBitBlock m L` on `volume.restrict unitIntervalIco`. -/
theorem volume_restrict_unitIntervalIco_dyadicSubBitBlock_eq (m L : ℕ) (v : Fin L → Bool) :
    (volume.restrict unitIntervalIco) {x | dyadicSubBitBlock m L x = v} = ((2 : ℝ≥0∞)⁻¹) ^ L := by
  rw [Measure.restrict_apply' measurableSet_unitIntervalIco, ← biUnion_dyadicGen1D m]
  have hpart : ({x | dyadicSubBitBlock m L x = v} ∩ ⋃ I ∈ dyadicGen1D m, I) =
      ⋃ I ∈ dyadicGen1D m, {x ∈ I | dyadicSubBitBlock m L x = v} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hv, I, hI, hxI⟩ ↦ ⟨I, hI, hxI, hv⟩, fun ⟨I, hI, hxI, hv⟩ ↦ ⟨hv, I, hI, hxI⟩⟩
  have hdisj : (dyadicGen1D m : Set (Set ℝ)).PairwiseDisjoint
      (fun I ↦ {x ∈ I | dyadicSubBitBlock m L x = v}) := fun _ hI _ hJ hne ↦
    (pairwiseDisjoint_dyadicGen1D m hI hJ hne).mono (sep_subset _ _) (sep_subset _ _)
  have hmeas : ∀ I ∈ dyadicGen1D m, MeasurableSet {x ∈ I | dyadicSubBitBlock m L x = v} := by
    intro I hI; rcases mem_dyadicGen1D_iff.mp hI with ⟨k, hk, rfl⟩
    rw [setOf_mem_dyadicInterval1D_and_dyadicSubBitBlock_eq hk v]
    exact measurableSet_dyadicInterval1D _ _
  rw [hpart, measure_biUnion_finset hdisj hmeas, sum_dyadicGen1D]
  have hsum : (∑ k ∈ Finset.range (2 ^ m),
      volume {x ∈ dyadicInterval1D (m : ℤ) (k : ℤ) | dyadicSubBitBlock m L x = v}) =
      ∑ _k ∈ Finset.range (2 ^ m), ((2 : ℝ≥0∞)⁻¹) ^ (m + L) :=
    Finset.sum_congr rfl fun _ hk ↦
      volume_mem_dyadicInterval1D_and_dyadicSubBitBlock_eq (Finset.mem_range.mp hk) v
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, ← mul_assoc, two_pow_mul_inv_two_pow, one_mul]

/-- Uniform law of `dyadicBitBlock L r` on `volume.restrict unitIntervalIco`. -/
theorem volume_restrict_unitIntervalIco_dyadicBitBlock_eq (L r : ℕ) (v : Fin L → Bool) :
    (volume.restrict unitIntervalIco) {x | dyadicBitBlock L r x = v} = ((2 : ℝ≥0∞)⁻¹) ^ L :=
  volume_restrict_unitIntervalIco_dyadicSubBitBlock_eq (L * r) L v

/-- Symmetric Bernoulli law of `unitDyadicBit n` on `volume.restrict unitIntervalIco`. -/
theorem volume_restrict_unitIntervalIco_unitDyadicBit_eq (n : ℕ) (b : Bool) :
    (volume.restrict unitIntervalIco) {x | unitDyadicBit n x = b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [show {x : ℝ | unitDyadicBit n x = b} = {x : ℝ | dyadicSubBitBlock n 1 x = fun _ ↦ b} by
    ext x; simp [funext_iff], volume_restrict_unitIntervalIco_dyadicSubBitBlock_eq, pow_one]

/-- Joint product law of `M` consecutive disjoint length-$L$ bit blocks on
`volume.restrict unitIntervalIco`. -/
theorem volume_restrict_unitIntervalIco_forall_dyadicBitBlock_eq (L M : ℕ)
    (vs : Fin M → Fin L → Bool) :
    (volume.restrict unitIntervalIco) {x | ∀ r : Fin M, dyadicBitBlock L r x = vs r} =
      ((2 : ℝ≥0∞)⁻¹) ^ (L * M) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [show {x : ℝ | ∀ r : Fin M, dyadicBitBlock 0 r x = vs r} = Set.univ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro r; ext i; exact i.elim0,
      zero_mul, pow_zero, measure_univ]
  · let w : Fin (L * M) → Bool := fun idx ↦
      vs ⟨idx.1 / L, Nat.div_lt_of_lt_mul idx.2⟩ ⟨idx.1 % L, Nat.mod_lt _ hL⟩
    have hset : {x : ℝ | ∀ r : Fin M, dyadicBitBlock L r x = vs r} =
        {x : ℝ | dyadicSubBitBlock 0 (L * M) x = w} := by
      ext x; simp only [Set.mem_ofPred_eq, funext_iff, dyadicBitBlock_apply,
        dyadicSubBitBlock_apply, zero_add]
      refine ⟨fun h idx ↦ ?_, fun h r j ↦ ?_⟩
      · simpa [w, Nat.div_add_mod] using
          h ⟨idx.1 / L, Nat.div_lt_of_lt_mul idx.2⟩ ⟨idx.1 % L, Nat.mod_lt _ hL⟩
      · have hj := h ⟨L * r.1 + j.1, by nlinarith [r.2, j.2]⟩
        have hq : (L * r.1 + j.1) / L = r.1 := by
          rw [Nat.mul_add_div hL, Nat.div_eq_of_lt j.2, add_zero]
        have hr : (L * r.1 + j.1) % L = j.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        simpa [w, hq, hr] using hj
    rw [hset, volume_restrict_unitIntervalIco_dyadicSubBitBlock_eq]

private lemma volume_restrict_preimage_dyadicBitBlock (L r : ℕ) (A : Set (Fin L → Bool)) :
    (volume.restrict unitIntervalIco) (dyadicBitBlock L r ⁻¹' A) =
      (A.toFinite.toFinset.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ L := by
  have hpart : dyadicBitBlock L r ⁻¹' A =
      ⋃ v ∈ A.toFinite.toFinset, {x : ℝ | dyadicBitBlock L r x = v} := by ext x; simp
  have hdisj : (A.toFinite.toFinset : Set (Fin L → Bool)).PairwiseDisjoint
      (fun v ↦ {x : ℝ | dyadicBitBlock L r x = v}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hmeas : ∀ v ∈ A.toFinite.toFinset, MeasurableSet {x : ℝ | dyadicBitBlock L r x = v} :=
    fun v _ ↦ measurable_dyadicBitBlock L r (measurableSet_singleton v)
  rw [hpart, measure_biUnion_finset hdisj hmeas]
  simp [volume_restrict_unitIntervalIco_dyadicBitBlock_eq]

/-- Mutual independence of the first `M` disjoint length-$L$ dyadic bit blocks under
`volume.restrict unitIntervalIco`. -/
theorem iIndepFun_dyadicBitBlock_fin (L M : ℕ) :
    ProbabilityTheory.iIndepFun (fun (r : Fin M) (x : ℝ) ↦ dyadicBitBlock L r x)
      (volume.restrict unitIntervalIco) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let F : Fin M → Finset (Fin L → Bool) := fun r ↦
    if r ∈ S then (sets r).toFinite.toFinset else Finset.univ
  let T : Finset (Fin M → Fin L → Bool) := Fintype.piFinset F
  have hpart : (⋂ r ∈ S, dyadicBitBlock L r ⁻¹' sets r) =
      ⋃ vs ∈ T, {x : ℝ | ∀ r : Fin M, dyadicBitBlock L r x = vs r} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, T,
      Fintype.mem_piFinset, F]
    refine ⟨fun h ↦ ⟨fun r ↦ dyadicBitBlock L r x, fun r ↦ ?_, fun _ ↦ rfl⟩,
      fun ⟨vs, hvs, hxvs⟩ r hrS ↦ ?_⟩
    · split_ifs with hrS
      · exact (Set.Finite.mem_toFinset _).mpr (h r hrS)
      · exact Finset.mem_univ _
    · have hm := hvs r; simp only [hrS, ↓reduceIte, Set.Finite.mem_toFinset] at hm; rwa [hxvs r]
  have hdisj : (T : Set (Fin M → Fin L → Bool)).PairwiseDisjoint
      (fun vs ↦ {x : ℝ | ∀ r : Fin M, dyadicBitBlock L r x = vs r}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (funext fun r ↦ (h₁ r).symm.trans (h₂ r))
  have hmeas : ∀ vs ∈ T, MeasurableSet {x : ℝ | ∀ r : Fin M, dyadicBitBlock L r x = vs r} :=
    fun vs _ ↦ by
      rw [show {x : ℝ | ∀ r : Fin M, dyadicBitBlock L r x = vs r} =
          ⋂ r : Fin M, dyadicBitBlock L r.1 ⁻¹' {vs r} by ext x; simp]
      exact MeasurableSet.iInter fun r ↦
        measurable_dyadicBitBlock L r.1 (measurableSet_singleton (vs r))
  have hpowM : (((2 : ℝ≥0∞)⁻¹) ^ L) ^ M = ∏ _r : Fin M, ((2 : ℝ≥0∞)⁻¹) ^ L := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpart, measure_biUnion_finset hdisj hmeas,
    Finset.sum_congr rfl fun vs _ ↦
      volume_restrict_unitIntervalIco_forall_dyadicBitBlock_eq L M vs,
    Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod, pow_mul, hpowM,
    ← Finset.prod_mul_distrib]
  have hcardU : ((Finset.univ : Finset (Fin L → Bool)).card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ L = 1 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, two_pow_mul_inv_two_pow]
  have hterm (r : Fin M) : ((F r).card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ L =
      if r ∈ S then (volume.restrict unitIntervalIco) (dyadicBitBlock L r ⁻¹' sets r) else 1 := by
    dsimp only [F]; split_ifs with hrS
    · exact (volume_restrict_preimage_dyadicBitBlock L r (sets r)).symm
    · exact hcardU
  simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]

/-- Mutual independence of the infinite sequence of disjoint length-$L$ dyadic bit blocks under
`volume.restrict unitIntervalIco`. -/
theorem iIndepFun_dyadicBitBlock (L : ℕ) :
    ProbabilityTheory.iIndepFun (fun (r : ℕ) (x : ℝ) ↦ dyadicBitBlock L r x)
      (volume.restrict unitIntervalIco) := by
  rw [ProbabilityTheory.iIndepFun_iff_finset]; intro S
  let M : ℕ := S.sup id + 1
  let emb : S → Fin M := fun r ↦ ⟨r.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) r.2)⟩
  exact (iIndepFun_dyadicBitBlock_fin L M).precomp (g := emb)
    fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)

/-- Identical distribution of any two length-$L$ dyadic bit blocks `dyadicBitBlock L r` and
`dyadicBitBlock L s` under `volume.restrict unitIntervalIco`. -/
theorem identDistrib_dyadicBitBlock (L r s : ℕ) :
    ProbabilityTheory.IdentDistrib (dyadicBitBlock L r) (dyadicBitBlock L s)
      (volume.restrict unitIntervalIco) (volume.restrict unitIntervalIco) := by
  refine ⟨(measurable_dyadicBitBlock L r).aemeasurable,
    (measurable_dyadicBitBlock L s).aemeasurable, Measure.ext_of_singleton fun v ↦ ?_⟩
  rw [Measure.map_apply (measurable_dyadicBitBlock L r) (measurableSet_singleton v),
    Measure.map_apply (measurable_dyadicBitBlock L s) (measurableSet_singleton v)]
  change (volume.restrict unitIntervalIco) {x | dyadicBitBlock L r x = v} =
    (volume.restrict unitIntervalIco) {x | dyadicBitBlock L s x = v}
  rw [volume_restrict_unitIntervalIco_dyadicBitBlock_eq,
    volume_restrict_unitIntervalIco_dyadicBitBlock_eq]

end BitBlockIndependence

/-! ### 3. Dyadic Filtration, Dyadic Martingale, and Uncentered Square Function -/

section FiltrationAndMartingale

/-- The $n$-th dyadic $\sigma$-algebra $\mathcal{F}_n = \sigma(\mathcal{D}_n)$ on $\mathbb{R}$. -/
@[instance_reducible]
noncomputable def dyadicSigmaAlgebra1D (n : ℕ) : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom (dyadicGen1D n : Set (Set ℝ))

theorem dyadicSigmaAlgebra1D_def (n : ℕ) :
    dyadicSigmaAlgebra1D n = MeasurableSpace.generateFrom (dyadicGen1D n : Set (Set ℝ)) := rfl

lemma dyadicSigmaAlgebra1D_le_borel (n : ℕ) :
    dyadicSigmaAlgebra1D n ≤ (inferInstance : MeasurableSpace ℝ) :=
  MeasurableSpace.generateFrom_le fun _ hI ↦ measurableSet_of_mem_dyadicGen1D hI

lemma measurableSet_dyadicSigmaAlgebra1D_of_mem {n : ℕ} {I : Set ℝ} (hI : I ∈ dyadicGen1D n) :
    MeasurableSet[dyadicSigmaAlgebra1D n] I := MeasurableSpace.measurableSet_generateFrom hI

lemma dyadicSigmaAlgebra1D_mono : Monotone dyadicSigmaAlgebra1D := by
  refine monotone_nat_of_le_succ fun n ↦ MeasurableSpace.generateFrom_le fun I hI ↦ ?_
  rcases mem_dyadicGen1D_iff.mp hI with ⟨k, hk, rfl⟩
  rw [dyadicInterval1D_eq_even_union_odd, dyadicInterval1DEven_def, dyadicInterval1DOdd_def]
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hL : dyadicInterval1D ((n : ℤ) + 1) (2 * (k : ℤ)) ∈ dyadicGen1D (n + 1) := by
    refine mem_dyadicGen1D_iff.mpr ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
    rw [← hcast]; push_cast; rfl
  have hR : dyadicInterval1D ((n : ℤ) + 1) (2 * (k : ℤ) + 1) ∈ dyadicGen1D (n + 1) := by
    refine mem_dyadicGen1D_iff.mpr ⟨2 * k + 1, by rw [pow_succ]; omega, ?_⟩
    rw [← hcast]; push_cast; rfl
  exact @MeasurableSet.union _ (dyadicSigmaAlgebra1D (n + 1)) _ _
    (measurableSet_dyadicSigmaAlgebra1D_of_mem hL)
    (measurableSet_dyadicSigmaAlgebra1D_of_mem hR)

/-- The dyadic filtration $(\mathcal{F}_n)_{n \in \mathbb{N}}$ on $\mathbb{R}$. -/
noncomputable def dyadicFiltration1D : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq := dyadicSigmaAlgebra1D
  mono' := dyadicSigmaAlgebra1D_mono
  le' := dyadicSigmaAlgebra1D_le_borel

@[simp, grind =] theorem dyadicFiltration1D_apply (n : ℕ) :
    dyadicFiltration1D n = dyadicSigmaAlgebra1D n := rfl

private lemma mem_biUnion_dyadicGen1D_subset_iff {n : ℕ} {T : Finset (Set ℝ)}
    (hT : T ⊆ dyadicGen1D n) {x : ℝ} (hx : x ∈ unitIntervalIco) :
    (x ∈ ⋃ I ∈ T, I) ↔ dyadicInterval1D (n : ℤ) (unitDyadicIdx n x : ℤ) ∈ T := by
  set I₀ := dyadicInterval1D (n : ℤ) (unitDyadicIdx n x : ℤ)
  have hI₀ := dyadicInterval1D_unitDyadicIdx_mem_dyadicGen1D (n := n) hx
  have hxI₀ := mem_dyadicInterval1D_unitDyadicIdx (n := n) hx
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion₂.mpr ⟨I₀, h, hxI₀⟩⟩
  obtain ⟨J, hJT, hxJ⟩ := mem_iUnion₂.mp h
  have hEq : J = I₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_dyadicGen1D n (hT hJT) hI₀ hne) hxJ hxI₀
  rwa [← hEq]

private lemma notMem_biUnion_dyadicGen1D_subset {n : ℕ} {T : Finset (Set ℝ)}
    (hT : T ⊆ dyadicGen1D n) {x : ℝ} (hx : x ∉ unitIntervalIco) : x ∉ ⋃ I ∈ T, I := fun h ↦ by
  obtain ⟨J, hJT, hxJ⟩ := mem_iUnion₂.mp h
  exact hx (subset_unitIntervalIco_of_mem_dyadicGen1D (hT hJT) hxJ)

private lemma exists_finset_inter_unitIntervalIco_of_measurableSet (n : ℕ) {s : Set ℝ}
    (hs : MeasurableSet[dyadicSigmaAlgebra1D n] s) :
    ∃ (T : Finset (Set ℝ)) (b : Bool), T ⊆ dyadicGen1D n ∧
      s = (⋃ I ∈ T, I) ∪ (if b then unitIntervalIcoᶜ else ∅) := by
  classical
  refine MeasurableSpace.generateFrom_induction (dyadicGen1D n : Set (Set ℝ))
    (fun s _ ↦ ∃ (T : Finset (Set ℝ)) (b : Bool), T ⊆ dyadicGen1D n ∧
      s = (⋃ I ∈ T, I) ∪ (if b then unitIntervalIcoᶜ else ∅))
    (fun J hJ _ ↦ ⟨{J}, false, Finset.singleton_subset_iff.mpr hJ, by simp⟩)
    ⟨∅, false, Finset.empty_subset _, by simp⟩ ?_ ?_ s hs
  · rintro t _ ⟨T, b, hT, rfl⟩
    refine ⟨dyadicGen1D n \ T, !b, Finset.sdiff_subset, Set.ext fun x ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union]
    by_cases hx : x ∈ unitIntervalIco
    · rw [mem_biUnion_dyadicGen1D_subset_iff hT hx,
        mem_biUnion_dyadicGen1D_subset_iff Finset.sdiff_subset hx, Finset.mem_sdiff]
      have hmem := dyadicInterval1D_unitDyadicIdx_mem_dyadicGen1D (n := n) hx
      cases b <;> simp [hx, hmem]
    · have hnot1 : (x ∈ ⋃ I ∈ T, I) = False := eq_false (notMem_biUnion_dyadicGen1D_subset hT hx)
      have hnot2 : (x ∈ ⋃ I ∈ dyadicGen1D n \ T, I) = False := eq_false
        (notMem_biUnion_dyadicGen1D_subset (n := n) (T := dyadicGen1D n \ T) Finset.sdiff_subset hx)
      rw [hnot1, hnot2]
      cases b <;> simp [hx]
  · intro g _ hg; choose T b hT hgeq using hg
    let F := (dyadicGen1D n).filter (fun I ↦ ∃ m, I ∈ T m)
    refine ⟨F, decide (∃ m, b m = true), Finset.filter_subset _ _, Set.ext fun x ↦ ?_⟩
    rw [Set.mem_iUnion, Set.mem_union]
    by_cases hx : x ∈ unitIntervalIco
    · have hgm (m : ℕ) : x ∈ g m ↔ dyadicInterval1D (n : ℤ) (unitDyadicIdx n x : ℤ) ∈ T m := by
        rw [hgeq m, Set.mem_union, mem_biUnion_dyadicGen1D_subset_iff (hT m) hx]
        cases b m <;> simp [hx]
      rw [mem_biUnion_dyadicGen1D_subset_iff (Finset.filter_subset _ _) hx, Finset.mem_filter]
      have hmem := dyadicInterval1D_unitDyadicIdx_mem_dyadicGen1D (n := n) hx
      simp only [hgm, hmem, true_and]
      by_cases hb : ∃ m, b m = true <;> simp [hx, hb]
    · have hgm (m : ℕ) : x ∈ g m ↔ b m = true := by
        rw [hgeq m, Set.mem_union, eq_false (notMem_biUnion_dyadicGen1D_subset (hT m) hx)]
        cases b m <;> simp [hx]
      rw [eq_false (notMem_biUnion_dyadicGen1D_subset (T := F) (Finset.filter_subset _ _) hx)]
      by_cases hb : ∃ m, b m = true <;> simp [hx, hgm, hb]

/-- The $n$-th dyadic martingale (averaging operator)
$f_n(x) = \sum_{I \in \mathcal{D}_n} \mathbf{1}_I(x) \fint_I f(y)\,dy$. -/
noncomputable def dyadicMartingale1D (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ I ∈ dyadicGen1D n, I.indicator (fun _ ↦ ⨍ y in I, f y ∂volume) x

theorem dyadicMartingale1D_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicMartingale1D f n x =
      ∑ I ∈ dyadicGen1D n, I.indicator (fun _ ↦ ⨍ y in I, f y ∂volume) x := rfl

/-- On any $I \in \mathcal{D}_n$, `dyadicMartingale1D f n x` equals the set average $\fint_I f$. -/
theorem dyadicMartingale1D_of_mem {f : ℝ → ℝ} {n : ℕ} {I : Set ℝ} {x : ℝ}
    (hI : I ∈ dyadicGen1D n) (hx : x ∈ I) :
    dyadicMartingale1D f n x = ⨍ y in I, f y ∂volume := by
  rw [dyadicMartingale1D_def, Finset.sum_eq_single_of_mem I hI
    (f := fun J : Set ℝ ↦ J.indicator (fun _ ↦ ⨍ y in J, f y ∂volume) x) fun _ hJ hne ↦
      Set.indicator_of_notMem
        (Set.disjoint_left.mp (pairwiseDisjoint_dyadicGen1D n hI hJ hne.symm) hx) _,
    Set.indicator_of_mem hx]

/-- Outside `unitIntervalIco`, `dyadicMartingale1D f n` vanishes identically. -/
theorem dyadicMartingale1D_of_notMem {f : ℝ → ℝ} {n : ℕ} {x : ℝ} (hx : x ∉ unitIntervalIco) :
    dyadicMartingale1D f n x = 0 := by
  rw [dyadicMartingale1D_def]
  exact Finset.sum_eq_zero fun _ hI ↦ Set.indicator_of_notMem
    (fun hxI ↦ hx (subset_unitIntervalIco_of_mem_dyadicGen1D hI hxI)) _

/-- At generation `0`, `dyadicMartingale1D f 0 x = ∫ y in unitIntervalIco, f y ∂volume` on
$[0, 1)$. -/
theorem dyadicMartingale1D_zero_of_mem {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ unitIntervalIco) :
    dyadicMartingale1D f 0 x = ∫ y in unitIntervalIco, f y ∂volume := by
  rw [dyadicMartingale1D_of_mem (by simp) hx, setAverage_eq, volume_real_unitIntervalIco,
    inv_one, one_smul]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (g : ℕ → α) :
    (∑ j ∈ Finset.range (2 * m), g j) = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma leftHalfIco_dyadicInterval1D (n k : ℕ) :
    leftHalfIco ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) =
      dyadicInterval1D ((n + 1 : ℕ) : ℤ) ((2 * k : ℕ) : ℤ) := by
  have h2 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
    rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring, zpow_sub₀ two_ne_zero, zpow_one]
  rw [leftHalfIco_def, dyadicInterval1D_def, h2]; push_cast; congr 1 <;> ring

private lemma rightHalfIco_dyadicInterval1D (n k : ℕ) :
    rightHalfIco ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) =
      dyadicInterval1D ((n + 1 : ℕ) : ℤ) ((2 * k + 1 : ℕ) : ℤ) := by
  have h2 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
    rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring, zpow_sub₀ two_ne_zero, zpow_one]
  rw [rightHalfIco_def, dyadicInterval1D_def, h2]; push_cast; congr 1 <;> ring

/-- Increment decomposition: $f_{n + 1}(x) - f_n(x) = \sum_{I \in \mathcal{D}_n} \Delta_I f(x)$. -/
theorem dyadicMartingale1D_succ_sub (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicMartingale1D f (n + 1) x - dyadicMartingale1D f n x =
      ∑ I ∈ dyadicGen1D n, dyadicDiff1D I f x := by
  rw [dyadicMartingale1D_def, dyadicMartingale1D_def, sum_dyadicGen1D, sum_dyadicGen1D,
    sum_dyadicGen1D, show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dyadicInterval1D_natCast_eq_Ico n k, dyadicDiff1D_Ico (dyadicInterval1D_natCast_lt n k),
    intervalDiff_def, leftHalfIco_dyadicInterval1D n k, rightHalfIco_dyadicInterval1D n k]

/-- `dyadicMartingale1D f` is strongly adapted to `dyadicFiltration1D`. -/
theorem stronglyAdapted_dyadicMartingale1D (f : ℝ → ℝ) :
    StronglyAdapted dyadicFiltration1D (dyadicMartingale1D f) := fun n ↦ by
  rw [show dyadicMartingale1D f n =
      ∑ I ∈ dyadicGen1D n, I.indicator (fun _ ↦ ⨍ y in I, f y ∂volume) by
    ext x; rw [Finset.sum_apply, dyadicMartingale1D_def]]
  exact Finset.stronglyMeasurable_sum _ fun _ hI ↦
    stronglyMeasurable_const.indicator (measurableSet_dyadicSigmaAlgebra1D_of_mem hI)

/-- Borel measurability of `dyadicMartingale1D f n`. -/
@[fun_prop] theorem measurable_dyadicMartingale1D (f : ℝ → ℝ) (n : ℕ) :
    Measurable (dyadicMartingale1D f n) :=
  ((stronglyAdapted_dyadicMartingale1D f n).mono (dyadicFiltration1D.le n)).measurable

lemma integrableOn_dyadicMartingale1D (f : ℝ → ℝ) (n : ℕ) :
    IntegrableOn (dyadicMartingale1D f n) unitIntervalIco volume := by
  refine integrable_finsetSum (dyadicGen1D n) fun I hI ↦ ?_
  rcases mem_dyadicGen1D_iff.mp hI with ⟨k, _, rfl⟩
  exact ((integrableOn_const (C := ⨍ y in dyadicInterval1D (n : ℤ) (k : ℤ), f y ∂volume) (hs := by
    rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    (measurableSet_dyadicInterval1D _ _)).integrableOn

private lemma setIntegral_dyadicMartingale1D_eq {f : ℝ → ℝ}
    (hf : IntegrableOn f unitIntervalIco volume) (n : ℕ) {s : Set ℝ}
    (hs : MeasurableSet[dyadicFiltration1D n] s) :
    ∫ x in s, dyadicMartingale1D f n x ∂(volume.restrict unitIntervalIco) =
      ∫ x in s, f x ∂(volume.restrict unitIntervalIco) := by
  have hsB : MeasurableSet s := dyadicFiltration1D.le n s hs
  obtain ⟨T, b, hT, rfl⟩ := exists_finset_inter_unitIntervalIco_of_measurableSet n hs
  have hinter : ((⋃ I ∈ T, I) ∪ (if b then unitIntervalIcoᶜ else ∅)) ∩ unitIntervalIco =
      ⋃ I ∈ T, I := by
    ext x; refine ⟨fun ⟨h, hx⟩ ↦ h.resolve_right fun h2 ↦ by cases b <;> simp [hx] at h2,
      fun hxT ↦ ?_⟩
    obtain ⟨I, hIT, hxI⟩ := mem_iUnion₂.mp hxT
    exact ⟨Or.inl hxT, subset_unitIntervalIco_of_mem_dyadicGen1D (hT hIT) hxI⟩
  rw [Measure.restrict_restrict hsB, hinter]
  have hdisj : (T : Set (Set ℝ)).PairwiseDisjoint id := (pairwiseDisjoint_dyadicGen1D n).subset hT
  have hmeas : ∀ I ∈ T, MeasurableSet I := fun _ hI ↦ measurableSet_of_mem_dyadicGen1D (hT hI)
  rw [integral_biUnion_finset T hmeas hdisj fun _ hI ↦
      (integrableOn_dyadicMartingale1D f n).mono_set
        (subset_unitIntervalIco_of_mem_dyadicGen1D (hT hI)),
    integral_biUnion_finset T hmeas hdisj fun _ hI ↦
      hf.mono_set (subset_unitIntervalIco_of_mem_dyadicGen1D (hT hI))]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [setIntegral_congr_fun (hmeas I hI) (fun _ hx ↦ dyadicMartingale1D_of_mem (hT hI) hx),
    setIntegral_const, setAverage_eq, smul_smul]
  rcases mem_dyadicGen1D_iff.mp (hT hI) with ⟨_, _, rfl⟩
  rw [volume_real_dyadicInterval1D, mul_inv_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)),
    one_smul]

/-- Conditional expectation identification: for $f \in L^1([0, 1))$, `dyadicMartingale1D f n`
agrees a.e. with `(volume.restrict unitIntervalIco)[f | dyadicFiltration1D n]`. -/
theorem dyadicMartingale1D_ae_eq_condExp {f : ℝ → ℝ}
    (hf : IntegrableOn f unitIntervalIco volume) (n : ℕ) :
    dyadicMartingale1D f n =ᵐ[volume.restrict unitIntervalIco]
      (volume.restrict unitIntervalIco)[f | dyadicFiltration1D n] :=
  ae_eq_condExp_of_forall_setIntegral_eq (dyadicFiltration1D.le n) hf
    (fun _ _ _ ↦ (integrableOn_dyadicMartingale1D f n).integrableOn)
    (fun _ hs _ ↦ setIntegral_dyadicMartingale1D_eq hf n hs)
    (stronglyAdapted_dyadicMartingale1D f n).aestronglyMeasurable

/-- For $f \in L^1([0, 1))$, `dyadicMartingale1D f` is a martingale with respect to
`dyadicFiltration1D` and `volume.restrict unitIntervalIco`. -/
theorem martingale_dyadicMartingale1D {f : ℝ → ℝ} (hf : IntegrableOn f unitIntervalIco volume) :
    Martingale (dyadicMartingale1D f) dyadicFiltration1D (volume.restrict unitIntervalIco) :=
  (martingale_condExp f dyadicFiltration1D (volume.restrict unitIntervalIco)).congr
    (stronglyAdapted_dyadicMartingale1D f) fun n ↦ (dyadicMartingale1D_ae_eq_condExp hf n).symm

/-- Extended-nonnegative-real uncentered 1D dyadic square function
$(|f_0(x)|^2 + \sum_{n \ge 0} |f_{n + 1}(x) - f_n(x)|^2)^{1/2}$. -/
noncomputable def eUncenteredDyadicSquareFunction1D (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((dyadicMartingale1D f 0 x) ^ 2) +
    ∑' n : ℕ, ENNReal.ofReal ((dyadicMartingale1D f (n + 1) x - dyadicMartingale1D f n x) ^ 2)) ^
      (1 / 2 : ℝ)

theorem eUncenteredDyadicSquareFunction1D_def (f : ℝ → ℝ) (x : ℝ) :
    eUncenteredDyadicSquareFunction1D f x =
      (ENNReal.ofReal ((dyadicMartingale1D f 0 x) ^ 2) +
        ∑' n : ℕ,
          ENNReal.ofReal ((dyadicMartingale1D f (n + 1) x - dyadicMartingale1D f n x) ^ 2)) ^
        (1 / 2 : ℝ) := rfl

/-- Real-valued uncentered 1D dyadic square function
`(eUncenteredDyadicSquareFunction1D f x).toReal`. -/
noncomputable def uncenteredDyadicSquareFunction1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (eUncenteredDyadicSquareFunction1D f x).toReal

theorem uncenteredDyadicSquareFunction1D_def (f : ℝ → ℝ) (x : ℝ) :
    uncenteredDyadicSquareFunction1D f x = (eUncenteredDyadicSquareFunction1D f x).toReal := rfl

lemma uncenteredDyadicSquareFunction1D_nonneg (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ uncenteredDyadicSquareFunction1D f x := ENNReal.toReal_nonneg

private lemma iSup_rpow_half_ennreal (u : ℕ → ℝ≥0∞) :
    (⨆ N : ℕ, u N ^ (1 / 2 : ℝ)) = (⨆ N : ℕ, u N) ^ (1 / 2 : ℝ) := by
  refine le_antisymm (iSup_le fun N ↦ ENNReal.rpow_le_rpow (le_iSup u N) (by norm_num)) ?_
  have hle : (⨆ N : ℕ, u N) ≤ (⨆ M : ℕ, u M ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := iSup_le fun N ↦
    calc u N = (u N ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (⨆ M : ℕ, u M ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (le_iSup (fun M ↦ u M ^ (1 / 2 : ℝ)) N) (by norm_num)
  calc (⨆ N : ℕ, u N) ^ (1 / 2 : ℝ)
      ≤ ((⨆ M : ℕ, u M ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by norm_num)
    _ = ⨆ M : ℕ, u M ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num

/-- Exact bridge between `eUncenteredDyadicSquareFunction1D f` and
`martingaleSquareFunInf (dyadicMartingale1D f)`. -/
theorem eUncenteredDyadicSquareFunction1D_eq_martingaleSquareFunInf (f : ℝ → ℝ) (x : ℝ) :
    eUncenteredDyadicSquareFunction1D f x =
      martingaleSquareFunInf (dyadicMartingale1D f) x := by
  rw [martingaleSquareFunInf_def]
  have hterm (N : ℕ) : ENNReal.ofReal (martingaleSquareFun (dyadicMartingale1D f) N x) =
      (ENNReal.ofReal ((dyadicMartingale1D f 0 x) ^ 2) +
        ∑ k ∈ Finset.range N,
          ENNReal.ofReal ((dyadicMartingale1D f (k + 1) x - dyadicMartingale1D f k x) ^ 2)) ^
        (1 / 2 : ℝ) := by
    have hnn := add_nonneg (sq_nonneg ‖dyadicMartingale1D f 0 x‖)
      (quadraticVariation_nonneg (dyadicMartingale1D f) N x)
    rw [martingaleSquareFun_def, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), quadraticVariation_def,
      ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [hterm, iSup_rpow_half_ennreal, ← ENNReal.add_iSup, ← ENNReal.tsum_eq_iSup_nat,
    eUncenteredDyadicSquareFunction1D_def]

private lemma dyadicDiff1D_eq_zero_of_notMem {n k : ℕ} (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∉ dyadicInterval1D (n : ℤ) (k : ℤ)) :
    dyadicDiff1D (dyadicInterval1D (n : ℤ) (k : ℤ)) f x = 0 := by
  rw [dyadicInterval1D_natCast_eq_Ico n k] at hx ⊢
  rw [dyadicDiff1D_Ico (dyadicInterval1D_natCast_lt n k)]
  exact intervalDiff_of_notMem hx f

private lemma dyadicMartingale1D_succ_sub_sq_eq (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (dyadicMartingale1D f (n + 1) x - dyadicMartingale1D f n x) ^ 2 =
      ∑ I ∈ dyadicGen1D n, (dyadicDiff1D I f x) ^ 2 := by
  rw [dyadicMartingale1D_succ_sub, sum_dyadicGen1D, sum_dyadicGen1D]
  by_cases hx : x ∈ unitIntervalIco
  · have hk₀ := Finset.mem_range.mpr (unitDyadicIdx_lt_two_pow (n := n) hx)
    have hzero : ∀ k ∈ Finset.range (2 ^ n), k ≠ unitDyadicIdx n x →
        dyadicDiff1D (dyadicInterval1D (n : ℤ) (k : ℤ)) f x = 0 := fun _ hk hne ↦
      dyadicDiff1D_eq_zero_of_notMem f fun hxk ↦
        hne (unitDyadicIdx_eq_of_mem (Finset.mem_range.mp hk) hxk).symm
    rw [Finset.sum_eq_single_of_mem (unitDyadicIdx n x) hk₀ hzero,
      Finset.sum_eq_single_of_mem (unitDyadicIdx n x) hk₀
        (fun k hk hne ↦ by rw [hzero k hk hne, sq, mul_zero])]
  · have hzero : ∀ k ∈ Finset.range (2 ^ n),
        dyadicDiff1D (dyadicInterval1D (n : ℤ) (k : ℤ)) f x = 0 := fun k hk ↦
      dyadicDiff1D_eq_zero_of_notMem f fun hxk ↦ hx <|
        subset_unitIntervalIco_of_mem_dyadicGen1D
          (mem_dyadicGen1D_iff.mpr ⟨k, Finset.mem_range.mp hk, rfl⟩) hxk
    rw [Finset.sum_eq_zero hzero,
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, sq, mul_zero], sq, mul_zero]

/-- Series identity equating `(eDyadicSquareFunction1D unitIntervalIco f x) ^ 2` with the sum of
squared martingale increments on $[0, 1)$. -/
theorem eDyadicSquareFunction1D_unitIntervalIco_sq_eq (f : ℝ → ℝ) (x : ℝ) :
    eDyadicSquareFunction1D unitIntervalIco f x ^ (2 : ℝ) =
      ∑' n : ℕ,
        ENNReal.ofReal ((dyadicMartingale1D f (n + 1) x - dyadicMartingale1D f n x) ^ 2) := by
  classical
  rw [eDyadicSquareFunction1D_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one]
  let S : Set (ℤ × ℤ) := {p : ℤ × ℤ | dyadicInterval1D p.1 p.2 ⊆ unitIntervalIco}
  let toS : (Σ n : ℕ, Fin (2 ^ n)) → S := fun q ↦
    ⟨((q.1 : ℤ), (q.2.1 : ℤ)),
      subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨q.2.1, q.2.2, rfl⟩)⟩
  have hbij : Function.Bijective toS := by
    refine ⟨fun ⟨n₁, ⟨k₁, _⟩⟩ ⟨n₂, ⟨k₂, _⟩⟩ h ↦ ?_, fun ⟨⟨ℓ, a⟩, hsub⟩ ↦ ?_⟩
    · have hp := Subtype.mk.inj h
      obtain rfl : n₁ = n₂ := Int.ofNat.inj (Prod.mk.inj hp).1
      obtain rfl : k₁ = k₂ := Int.ofNat.inj (Prod.mk.inj hp).2
      rfl
    · obtain ⟨n, hn⟩ := mem_dyadicSubintervals1D_unitIntervalIco_iff.mp
        (mem_dyadicSubintervals1D_iff.mpr ⟨isDyadicInterval1D_iff.mpr ⟨ℓ, a, rfl⟩, hsub⟩)
      obtain ⟨k, hk, heq⟩ := mem_dyadicGen1D_iff.mp hn
      obtain ⟨rfl, rfl⟩ := dyadicInterval1D_inj heq
      exact ⟨⟨n, ⟨k, hk⟩⟩, rfl⟩
  let e : (Σ n : ℕ, Fin (2 ^ n)) ≃ S := Equiv.ofBijective toS hbij
  have htsumS : (∑' p : ℤ × ℤ,
      if dyadicInterval1D p.1 p.2 ⊆ unitIntervalIco then
        ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1 p.2) f x) ^ 2) else 0) =
      ∑' p : S, ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1.1 p.1.2) f x) ^ 2) := by
    refine (tsum_congr fun p ↦ ?_).trans (tsum_subtype S
      (fun p : ℤ × ℤ ↦ ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1 p.2) f x) ^ 2))).symm
    by_cases hp : dyadicInterval1D p.1 p.2 ⊆ unitIntervalIco <;> simp [S, Set.indicator, hp]
  rw [htsumS, ← e.tsum_eq, tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  rw [dyadicMartingale1D_succ_sub_sq_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
    sum_dyadicGen1D, tsum_fintype, ← Fin.sum_univ_eq_sum_range]; rfl

/-- Exact Pythagorean identity $(S f(x))^2 = |f_0(x)|^2 + (S_{[0, 1)} f(x))^2$ in `ℝ≥0∞`. -/
theorem eUncenteredDyadicSquareFunction1D_sq_eq (f : ℝ → ℝ) (x : ℝ) :
    eUncenteredDyadicSquareFunction1D f x ^ (2 : ℝ) =
      ENNReal.ofReal ((dyadicMartingale1D f 0 x) ^ 2) +
        eDyadicSquareFunction1D unitIntervalIco f x ^ (2 : ℝ) := by
  rw [eUncenteredDyadicSquareFunction1D_def, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    eDyadicSquareFunction1D_unitIntervalIco_sq_eq]

/-- The centered dyadic square function on $[0, 1)$ is bounded above by the uncentered dyadic
square function. -/
theorem eDyadicSquareFunction1D_le_eUncenteredDyadicSquareFunction1D (f : ℝ → ℝ) (x : ℝ) :
    eDyadicSquareFunction1D unitIntervalIco f x ≤ eUncenteredDyadicSquareFunction1D f x := by
  have hsq : eDyadicSquareFunction1D unitIntervalIco f x ^ (2 : ℝ) ≤
      eUncenteredDyadicSquareFunction1D f x ^ (2 : ℝ) := by
    rw [eUncenteredDyadicSquareFunction1D_sq_eq]; exact le_add_self
  calc eDyadicSquareFunction1D unitIntervalIco f x
      = (eDyadicSquareFunction1D unitIntervalIco f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ (eUncenteredDyadicSquareFunction1D f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = eUncenteredDyadicSquareFunction1D f x := by rw [← ENNReal.rpow_mul]; norm_num

/-- Borel measurability of `eUncenteredDyadicSquareFunction1D f`. -/
@[fun_prop] theorem measurable_eUncenteredDyadicSquareFunction1D (f : ℝ → ℝ) :
    Measurable (eUncenteredDyadicSquareFunction1D f) := by
  rw [show eUncenteredDyadicSquareFunction1D f = martingaleSquareFunInf (dyadicMartingale1D f) from
    funext (eUncenteredDyadicSquareFunction1D_eq_martingaleSquareFunInf f)]
  exact (stronglyAdapted_dyadicMartingale1D f).measurable_martingaleSquareFunInf

/-- Borel measurability of `uncenteredDyadicSquareFunction1D f`. -/
@[fun_prop] theorem measurable_uncenteredDyadicSquareFunction1D (f : ℝ → ℝ) :
    Measurable (uncenteredDyadicSquareFunction1D f) :=
  (measurable_eUncenteredDyadicSquareFunction1D f).ennreal_toReal

end FiltrationAndMartingale

/-! ### 4. Finite-Horizon Step-Martingale Evaluation and Benchmarks -/

section StepMartingale

/-- Combinatorial dyadic step-martingale property:
$g(n, k) = \frac{1}{2}(g(n + 1, 2k) + g(n + 1, 2k + 1))$ for all $n \in \mathbb{N}$ and
$k < 2^n$. -/
def IsDyadicStepMartingale {E : Type*} [AddCommGroup E] [Module ℝ E] (g : ℕ → ℕ → E) : Prop :=
  ∀ n : ℕ, ∀ k < 2 ^ n, g n k = (1 / 2 : ℝ) • (g (n + 1) (2 * k) + g (n + 1) (2 * k + 1))

theorem isDyadicStepMartingale_def {E : Type*} [AddCommGroup E] [Module ℝ E] (g : ℕ → ℕ → E) :
    IsDyadicStepMartingale g =
      (∀ n : ℕ, ∀ k < 2 ^ n,
        g n k = (1 / 2 : ℝ) • (g (n + 1) (2 * k) + g (n + 1) (2 * k + 1))) := rfl

@[simp, grind =] theorem isDyadicStepMartingale_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : ℕ → ℕ → E} :
    IsDyadicStepMartingale g ↔
      ∀ n : ℕ, ∀ k < 2 ^ n,
        g n k = (1 / 2 : ℝ) • (g (n + 1) (2 * k) + g (n + 1) (2 * k + 1)) := Iff.rfl

/-- Constant arrays satisfy `IsDyadicStepMartingale`. -/
theorem isDyadicStepMartingale_const {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    IsDyadicStepMartingale (fun _ _ ↦ v) := fun _ _ _ ↦ by
  dsimp only; rw [← two_smul ℝ v, smul_smul]; norm_num

lemma IsDyadicStepMartingale.add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g₁ g₂ : ℕ → ℕ → E} (h₁ : IsDyadicStepMartingale g₁) (h₂ : IsDyadicStepMartingale g₂) :
    IsDyadicStepMartingale (fun n k ↦ g₁ n k + g₂ n k) := fun n k hk ↦ by
  dsimp only; rw [h₁ n k hk, h₂ n k hk, ← smul_add, add_add_add_comm]

lemma IsDyadicStepMartingale.smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) {g : ℕ → ℕ → E} (hg : IsDyadicStepMartingale g) :
    IsDyadicStepMartingale (fun n k ↦ c • g n k) := fun n k hk ↦ by
  dsimp only; rw [hg n k hk, smul_comm, smul_add]

lemma isDyadicStepMartingale_prod_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {g : ℕ → ℕ → E × F} :
    IsDyadicStepMartingale g ↔
      IsDyadicStepMartingale (fun n k ↦ (g n k).1) ∧
        IsDyadicStepMartingale (fun n k ↦ (g n k).2) :=
  ⟨fun h ↦ ⟨fun n k hk ↦ congrArg Prod.fst (h n k hk),
      fun n k hk ↦ congrArg Prod.snd (h n k hk)⟩,
    fun ⟨h₁, h₂⟩ n k hk ↦ Prod.ext (h₁ n k hk) (h₂ n k hk)⟩

/-- Step-function evaluation on $[0, 1)$ associated to a dyadic array `g : ℕ → ℕ → E`. -/
noncomputable def dyadicStepEval {E : Type*} [Zero E] (g : ℕ → ℕ → E) (n : ℕ) (x : ℝ) : E :=
  unitIntervalIco.indicator (fun y ↦ g n (unitDyadicIdx n y)) x

theorem dyadicStepEval_def {E : Type*} [Zero E] (g : ℕ → ℕ → E) (n : ℕ) (x : ℝ) :
    dyadicStepEval g n x = unitIntervalIco.indicator (fun y ↦ g n (unitDyadicIdx n y)) x := rfl

lemma dyadicStepEval_of_mem {E : Type*} [Zero E] (g : ℕ → ℕ → E) (n : ℕ) {x : ℝ}
    (hx : x ∈ unitIntervalIco) :
    dyadicStepEval g n x = g n (unitDyadicIdx n x) := Set.indicator_of_mem hx _

lemma dyadicStepEval_of_notMem {E : Type*} [Zero E] (g : ℕ → ℕ → E) (n : ℕ) {x : ℝ}
    (hx : x ∉ unitIntervalIco) :
    dyadicStepEval g n x = 0 := Set.indicator_of_notMem hx _

lemma dyadicStepEval_of_mem_dyadicInterval1D {E : Type*} [Zero E] (g : ℕ → ℕ → E) {n k : ℕ}
    (hk : k < 2 ^ n) {x : ℝ} (hx : x ∈ dyadicInterval1D (n : ℤ) (k : ℤ)) :
    dyadicStepEval g n x = g n k := by
  have hxI := subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨k, hk, rfl⟩) hx
  rw [dyadicStepEval_of_mem g n hxI, unitDyadicIdx_eq_of_mem hk hx]

private lemma dyadicStepEval_eq_sum_indicator (g : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicStepEval g n x =
      ∑ k ∈ Finset.range (2 ^ n),
        (dyadicInterval1D (n : ℤ) (k : ℤ)).indicator (fun _ ↦ g n k) x := by
  by_cases hx : x ∈ unitIntervalIco
  · rw [dyadicStepEval_of_mem g n hx, Finset.sum_eq_single (unitDyadicIdx n x)
      (fun _ hk hne ↦ Set.indicator_of_notMem
        (fun hxk ↦ hne (unitDyadicIdx_eq_of_mem (Finset.mem_range.mp hk) hxk).symm) _)
      (fun h ↦ (h (Finset.mem_range.mpr (unitDyadicIdx_lt_two_pow hx))).elim),
      Set.indicator_of_mem (mem_dyadicInterval1D_unitDyadicIdx hx)]
  · rw [dyadicStepEval_of_notMem g n hx]
    refine (Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hxk ↦ hx ?_) _).symm
    exact subset_unitIntervalIco_of_mem_dyadicGen1D
      (mem_dyadicGen1D_iff.mpr ⟨k, Finset.mem_range.mp hk, rfl⟩) hxk

/-- Borel measurability of `dyadicStepEval g n`. -/
@[fun_prop] theorem measurable_dyadicStepEval (g : ℕ → ℕ → ℝ) (n : ℕ) :
    Measurable (dyadicStepEval g n) :=
  ((measurable_of_countable (g n)).comp (measurable_unitDyadicIdx n)).indicator
    measurableSet_unitIntervalIco

/-- `dyadicStepEval g` is strongly adapted to `dyadicFiltration1D`. -/
theorem stronglyAdapted_dyadicStepEval (g : ℕ → ℕ → ℝ) :
    StronglyAdapted dyadicFiltration1D (dyadicStepEval g) := fun n ↦ by
  rw [show dyadicStepEval g n =
      ∑ k ∈ Finset.range (2 ^ n),
        (dyadicInterval1D (n : ℤ) (k : ℤ)).indicator (fun _ ↦ g n k) by
    ext x; rw [Finset.sum_apply, dyadicStepEval_eq_sum_indicator]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    stronglyMeasurable_const.indicator
      (measurableSet_dyadicSigmaAlgebra1D_of_mem
        (mem_dyadicGen1D_iff.mpr ⟨k, Finset.mem_range.mp hk, rfl⟩))

/-- Every step evaluation `dyadicStepEval g n` is Lebesgue integrable on `unitIntervalIco`. -/
theorem integrableOn_dyadicStepEval (g : ℕ → ℕ → ℝ) (n : ℕ) :
    IntegrableOn (dyadicStepEval g n) unitIntervalIco volume := by
  rw [show dyadicStepEval g n = fun x ↦
      ∑ k ∈ Finset.range (2 ^ n),
        (dyadicInterval1D (n : ℤ) (k : ℤ)).indicator (fun _ ↦ g n k) x by
    ext x; exact dyadicStepEval_eq_sum_indicator g n x]
  exact integrable_finsetSum (Finset.range (2 ^ n)) fun k _ ↦
    ((integrableOn_const (C := g n k) (hs := by
      rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_dyadicInterval1D _ _)).integrableOn

/-- For any array `g` and $n \ge M$, averaging `dyadicStepEval g M` at generation $n$ leaves
`dyadicStepEval g M` unchanged everywhere. -/
theorem dyadicMartingale1D_dyadicStepEval_of_ge {g : ℕ → ℕ → ℝ} {n M : ℕ} (hMn : M ≤ n)
    (x : ℝ) :
    dyadicMartingale1D (dyadicStepEval g M) n x = dyadicStepEval g M x := by
  by_cases hx : x ∈ unitIntervalIco
  · set j := unitDyadicIdx n x; set k := unitDyadicIdx M x
    have hj : j < 2 ^ n := unitDyadicIdx_lt_two_pow hx
    have hk : k < 2 ^ M := unitDyadicIdx_lt_two_pow hx
    have hxj := mem_dyadicInterval1D_unitDyadicIdx (n := n) hx
    have hxk := mem_dyadicInterval1D_unitDyadicIdx (n := M) hx
    have hsub : dyadicInterval1D (n : ℤ) (j : ℤ) ⊆ dyadicInterval1D (M : ℤ) (k : ℤ) :=
      (dyadicInterval1D_subset_or_disjoint (by exact_mod_cast hMn)).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hxj hxk
    rw [dyadicMartingale1D_of_mem (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩) hxj,
      dyadicStepEval_of_mem_dyadicInterval1D g hk hxk, setAverage_eq,
      setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _)
        (fun _ hy ↦ dyadicStepEval_of_mem_dyadicInterval1D g hk (hsub hy)),
      setIntegral_const, smul_smul, volume_real_dyadicInterval1D,
      inv_mul_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)), one_smul]
  · rw [dyadicMartingale1D_of_notMem hx, dyadicStepEval_of_notMem g M hx]

/-- For a step martingale `g`, $n \le M$, and $k < 2^n$, the Lebesgue average of
`dyadicStepEval g M` over $I_{n, k}$ equals `g n k`. -/
theorem setAverage_dyadicStepEval_of_le {g : ℕ → ℕ → ℝ} (hg : IsDyadicStepMartingale g)
    {n M k : ℕ} (hnM : n ≤ M) (hk : k < 2 ^ n) :
    ⨍ y in dyadicInterval1D (n : ℤ) (k : ℤ), dyadicStepEval g M y ∂volume = g n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnM
  induction d generalizing n k with
  | zero =>
    simp only [Nat.add_zero]
    rw [setAverage_eq, setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _)
        (fun _ hy ↦ dyadicStepEval_of_mem_dyadicInterval1D g hk hy),
      setIntegral_const, smul_smul, volume_real_dyadicInterval1D,
      inv_mul_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)), one_smul]
  | succ d ih =>
    have hadd : n + (d + 1) = (n + 1) + d := by omega
    have hint : IntegrableOn (dyadicStepEval g (n + (d + 1)))
        (Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))))
        volume := by
      rw [← dyadicInterval1D_natCast_eq_Ico n k]
      exact (integrableOn_dyadicStepEval g _).mono_set
        (subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨k, hk, rfl⟩))
    rw [dyadicInterval1D_natCast_eq_Ico n k,
      setAverage_Ico_eq_half_add (dyadicInterval1D_natCast_lt n k) hint,
      leftHalfIco_dyadicInterval1D n k, rightHalfIco_dyadicInterval1D n k, hadd,
      ih (by rw [pow_succ]; omega) (Nat.le_add_right _ _),
      ih (by rw [pow_succ]; omega) (Nat.le_add_right _ _), hg n k hk, smul_eq_mul]
    ring

/-- For a step martingale `g` and $n \le M$, the generation-$n$ dyadic martingale of
`dyadicStepEval g M` equals `dyadicStepEval g n` everywhere. -/
theorem dyadicMartingale1D_dyadicStepEval_of_le {g : ℕ → ℕ → ℝ} (hg : IsDyadicStepMartingale g)
    {n M : ℕ} (hnM : n ≤ M) (x : ℝ) :
    dyadicMartingale1D (dyadicStepEval g M) n x = dyadicStepEval g n x := by
  by_cases hx : x ∈ unitIntervalIco
  · rw [dyadicMartingale1D_of_mem (dyadicInterval1D_unitDyadicIdx_mem_dyadicGen1D hx)
      (mem_dyadicInterval1D_unitDyadicIdx hx),
      setAverage_dyadicStepEval_of_le hg hnM (unitDyadicIdx_lt_two_pow hx),
      dyadicStepEval_of_mem g n hx]
  · rw [dyadicMartingale1D_of_notMem hx, dyadicStepEval_of_notMem g n hx]

/-- Every real-valued combinatorial step martingale `g` defines a discrete-time martingale
`dyadicStepEval g` on `(unitIntervalIco, dx|_{[0, 1)})` relative to `dyadicFiltration1D`. -/
theorem martingale_dyadicStepEval {g : ℕ → ℕ → ℝ} (hg : IsDyadicStepMartingale g) :
    Martingale (dyadicStepEval g) dyadicFiltration1D (volume.restrict unitIntervalIco) := by
  refine ⟨stronglyAdapted_dyadicStepEval g, fun i j hij ↦ ?_⟩
  rw [show dyadicStepEval g i = dyadicMartingale1D (dyadicStepEval g j) i from
    funext fun x ↦ (dyadicMartingale1D_dyadicStepEval_of_le hg hij x).symm]
  exact (dyadicMartingale1D_ae_eq_condExp (integrableOn_dyadicStepEval g j) i).symm

private lemma tsum_inc_sq_dyadicStepEval {g : ℕ → ℕ → ℝ} (hg : IsDyadicStepMartingale g)
    (M : ℕ) (x : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal ((dyadicMartingale1D (dyadicStepEval g M) (n + 1) x -
        dyadicMartingale1D (dyadicStepEval g M) n x) ^ 2)) =
      ENNReal.ofReal (∑ n ∈ Finset.range M,
        (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2) := by
  rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
    have hMn := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
    rw [dyadicMartingale1D_dyadicStepEval_of_ge (Nat.le_succ_of_le hMn) x,
      dyadicMartingale1D_dyadicStepEval_of_ge hMn x, sub_self, sq, mul_zero,
      ENNReal.ofReal_zero], ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnlt := Finset.mem_range.mp hn
  rw [dyadicMartingale1D_dyadicStepEval_of_le hg (Nat.succ_le_of_lt hnlt) x,
    dyadicMartingale1D_dyadicStepEval_of_le hg hnlt.le x]

/-- Exact evaluation of `eUncenteredDyadicSquareFunction1D` on a horizon-$M$ step martingale. -/
theorem eUncenteredDyadicSquareFunction1D_dyadicStepEval {g : ℕ → ℕ → ℝ}
    (hg : IsDyadicStepMartingale g) (M : ℕ) (x : ℝ) :
    eUncenteredDyadicSquareFunction1D (dyadicStepEval g M) x =
      ENNReal.ofReal (Real.sqrt ((dyadicStepEval g 0 x) ^ 2 +
        ∑ n ∈ Finset.range M, (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2)) := by
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range M,
      (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [eUncenteredDyadicSquareFunction1D_def,
    dyadicMartingale1D_dyadicStepEval_of_le hg (Nat.zero_le M) x,
    tsum_inc_sq_dyadicStepEval hg M x, ← ENNReal.ofReal_add (sq_nonneg _) hsum_nn,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg (sq_nonneg _) hsum_nn) (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- Exact evaluation of `uncenteredDyadicSquareFunction1D` on a horizon-$M$ step martingale. -/
theorem uncenteredDyadicSquareFunction1D_dyadicStepEval {g : ℕ → ℕ → ℝ}
    (hg : IsDyadicStepMartingale g) (M : ℕ) (x : ℝ) :
    uncenteredDyadicSquareFunction1D (dyadicStepEval g M) x =
      Real.sqrt ((dyadicStepEval g 0 x) ^ 2 +
        ∑ n ∈ Finset.range M, (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2) := by
  rw [uncenteredDyadicSquareFunction1D_def,
    eUncenteredDyadicSquareFunction1D_dyadicStepEval hg M x,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Exact evaluation of `eDyadicSquareFunction1D unitIntervalIco` on a horizon-$M$ step
martingale. -/
theorem eDyadicSquareFunction1D_dyadicStepEval {g : ℕ → ℕ → ℝ}
    (hg : IsDyadicStepMartingale g) (M : ℕ) (x : ℝ) :
    eDyadicSquareFunction1D unitIntervalIco (dyadicStepEval g M) x =
      ENNReal.ofReal (Real.sqrt
        (∑ n ∈ Finset.range M, (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2)) := by
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range M,
      (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := (eDyadicSquareFunction1D_unitIntervalIco_sq_eq (dyadicStepEval g M) x).trans
    (tsum_inc_sq_dyadicStepEval hg M x)
  calc eDyadicSquareFunction1D unitIntervalIco (dyadicStepEval g M) x
      = (eDyadicSquareFunction1D unitIntervalIco (dyadicStepEval g M) x ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ = ENNReal.ofReal (∑ n ∈ Finset.range M,
          (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2) ^ (1 / 2 : ℝ) := by rw [hsq]
    _ = ENNReal.ofReal (Real.sqrt (∑ n ∈ Finset.range M,
          (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2)) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num)]

/-- Exact evaluation of `dyadicSquareFunction1D unitIntervalIco` on a horizon-$M$ step martingale.
-/
theorem dyadicSquareFunction1D_dyadicStepEval {g : ℕ → ℕ → ℝ}
    (hg : IsDyadicStepMartingale g) (M : ℕ) (x : ℝ) :
    dyadicSquareFunction1D unitIntervalIco (dyadicStepEval g M) x =
      Real.sqrt (∑ n ∈ Finset.range M,
        (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2) := by
  rw [dyadicSquareFunction1D_def, eDyadicSquareFunction1D_dyadicStepEval hg M x,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-! ### 5. Nontrivial Positive and Negative Benchmarks -/

/-- The canonical Rademacher dyadic step martingale on $[0, 1)$, starting at $0$ and jumping by
$\pm 1$ on even and odd children. -/
def rademacherDyadicStep : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, j => rademacherDyadicStep n (j / 2) + if j % 2 = 0 then 1 else -1

@[simp] theorem rademacherDyadicStep_zero (k : ℕ) : rademacherDyadicStep 0 k = 0 := rfl

@[simp] theorem rademacherDyadicStep_succ (n j : ℕ) :
    rademacherDyadicStep (n + 1) j =
      rademacherDyadicStep n (j / 2) + if j % 2 = 0 then 1 else -1 := rfl

/-- `rademacherDyadicStep` satisfies `IsDyadicStepMartingale`. -/
theorem isDyadicStepMartingale_rademacherDyadicStep :
    IsDyadicStepMartingale rademacherDyadicStep := fun _ k _ ↦ by
  simp only [rademacherDyadicStep_succ, Nat.mul_div_right _ two_pos, Nat.mul_mod_right, ↓reduceIte,
    smul_eq_mul]
  rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]; norm_num; ring

/-- On $[0, 1)$, the horizon-$M$ Rademacher step martingale has uncentered dyadic square function
equal to $\sqrt{M}$. -/
theorem uncenteredDyadicSquareFunction1D_rademacherDyadicStep_of_mem (M : ℕ) {x : ℝ}
    (hx : x ∈ unitIntervalIco) :
    uncenteredDyadicSquareFunction1D (dyadicStepEval rademacherDyadicStep M) x = Real.sqrt M := by
  rw [uncenteredDyadicSquareFunction1D_dyadicStepEval isDyadicStepMartingale_rademacherDyadicStep,
    dyadicStepEval_of_mem _ 0 hx, rademacherDyadicStep_zero, sq, mul_zero, zero_add]
  have hinc (n : ℕ) : (dyadicStepEval rademacherDyadicStep (n + 1) x -
      dyadicStepEval rademacherDyadicStep n x) ^ 2 = 1 := by
    rw [dyadicStepEval_of_mem _ (n + 1) hx, dyadicStepEval_of_mem _ n hx,
      unitDyadicIdx_succ hx, rademacherDyadicStep_succ]
    have hdiv : (2 * unitDyadicIdx n x + 1) / 2 = unitDyadicIdx n x := by omega
    have hmod : (2 * unitDyadicIdx n x + 1) % 2 = 1 := by omega
    cases unitDyadicBit n x <;> simp [Nat.mul_div_right _ two_pos, hdiv, hmod]
  simp_rw [hinc]; simp

/-- Positive benchmark in any nontrivial real vector space: there exists a non-constant array
satisfying `IsDyadicStepMartingale`. -/
theorem exists_nontrivial_isDyadicStepMartingale (E : Type*) [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ g : ℕ → ℕ → E, IsDyadicStepMartingale g ∧ g 1 0 ≠ g 1 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun n k ↦ rademacherDyadicStep n k • v, fun n k hk ↦ ?_, ?_⟩
  · dsimp only
    rw [isDyadicStepMartingale_rademacherDyadicStep n k hk, smul_eq_mul, mul_smul, add_smul]
  · have h10 : rademacherDyadicStep 1 0 = 1 := by simp [rademacherDyadicStep_succ]
    have h11 : rademacherDyadicStep 1 1 = -1 := by
      simp [rademacherDyadicStep_succ, show 1 / 2 = 0 by rfl, show 1 % 2 = 1 by rfl]
    dsimp only; rw [h10, h11, one_smul, neg_one_smul]; intro heq
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
    exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Negative benchmark in any nontrivial real vector space: there exists an array failing
`IsDyadicStepMartingale`. -/
theorem exists_not_isDyadicStepMartingale (E : Type*) [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ g : ℕ → ℕ → E, ¬ IsDyadicStepMartingale g := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun n _ ↦ if n = 0 then 0 else v, fun h ↦ hv ?_⟩
  simpa [← two_smul ℝ v, smul_smul] using (h 0 0 (by norm_num)).symm

/-- Sharpness witness for `martingale_dyadicMartingale1D`: without `IntegrableOn f unitIntervalIco
volume`, `dyadicMartingale1D f` can fail to be a martingale on `volume.restrict unitIntervalIco`.
-/
theorem exists_not_integrableOn_not_martingale_dyadicMartingale1D :
    ∃ f : ℝ → ℝ, ¬ IntegrableOn f unitIntervalIco volume ∧
      ¬ Martingale (dyadicMartingale1D f) dyadicFiltration1D
          (volume.restrict unitIntervalIco) := by
  let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then x⁻¹ else 2
  have hnot_half : ¬ IntegrableOn f (Set.Ico (0 : ℝ) (1 / 2)) volume := by
    intro hint
    have hinv := hint.congr_fun (g := fun x : ℝ ↦ x⁻¹)
      (fun _ hx ↦ by dsimp only [f]; split_ifs with hlt <;> [rfl; exact absurd hx.2 hlt])
      measurableSet_Ico
    have hintv := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      ((integrableOn_congr_set_ae Ico_ae_eq_Ioc).mp hinv)
    rcases intervalIntegrable_inv_iff.mp hintv with h0 | hmem
    · norm_num at h0
    · exact hmem (by simp)
  have hnot_unit : ¬ IntegrableOn f unitIntervalIco volume := fun hint ↦
    hnot_half (hint.mono_set (by
      rw [unitIntervalIco_def]; exact Set.Ico_subset_Ico_right (by norm_num)))
  refine ⟨f, hnot_unit, fun hmg ↦ ?_⟩
  have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at heq
  have hint0 : ∫ x in unitIntervalIco, dyadicMartingale1D f 0 x ∂volume = 0 := by
    rw [setIntegral_congr_fun measurableSet_unitIntervalIco
      (g := fun _ ↦ (0 : ℝ)) (fun _ hx ↦ by
        rw [dyadicMartingale1D_zero_of_mem hx]; exact integral_undef hnot_unit), integral_zero]
  have hI0 : dyadicInterval1D 1 0 = Set.Ico (0 : ℝ) (1 / 2) := by
    rw [dyadicInterval1D_def]; norm_num
  have hI1 : dyadicInterval1D 1 1 = Set.Ico (1 / 2 : ℝ) 1 := by
    rw [dyadicInterval1D_def]; norm_num
  have havg0 : (⨍ y in dyadicInterval1D 1 0, f y ∂volume) = 0 := by
    rw [setAverage_eq, hI0, integral_undef hnot_half, smul_zero]
  have havg1 : (⨍ y in dyadicInterval1D 1 1, f y ∂volume) = 2 := by
    rw [setAverage_eq, volume_real_dyadicInterval1D, hI1,
      setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (2 : ℝ))
        (fun _ hx ↦ by
          dsimp only [f]; split_ifs with hlt <;> [exact absurd hlt (not_lt_of_ge hx.1); rfl]),
      setIntegral_const, Real.volume_real_Ico_of_le (by norm_num)]; norm_num
  have hint1 : ∫ x in unitIntervalIco, dyadicMartingale1D f 1 x ∂volume = 1 := by
    have h1 : dyadicMartingale1D f 1 = (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) := by
      ext x
      rw [dyadicMartingale1D_def, sum_dyadicGen1D,
        show (2 ^ 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one, havg0, havg1]
      have hz : (dyadicInterval1D 1 0).indicator (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
        by_cases hx0 : x ∈ dyadicInterval1D 1 0 <;> simp [hx0]
      rw [hI1, hz, zero_add]
    rw [h1, setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_right.mpr
        (by rw [unitIntervalIco_def]; exact Set.Ico_subset_Ico_left (by norm_num)),
      setIntegral_const, Real.volume_real_Ico_of_le (by norm_num)]; norm_num
  rw [hint0, hint1] at heq; exact zero_ne_one heq

end StepMartingale

end MeasureTheory
