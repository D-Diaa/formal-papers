module

public import PaperLib.Dynamics.Ergodic.LindenstraussErgodic
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Count.Topology

/-!
# Cube Ergodic Averages and the $\mathbb{Z}^n$ Rokhlin Tower Theorem

This module develops basic infrastructure for $\mathbb{Z}^n$-actions (`Fin n → ℤ`) on probability
spaces, including cubic averaging sets $Q_N = \{1, \dots, N\}^n$, ergodic averages along cubes,
pointwise ergodic convergence along cubes via Lindenstrauss's theorem, and the $\mathbb{Z}^n$
Rokhlin cube tower lemma with exact prescribed measure.

## Main declarations

- `MeasureTheory.cubeBox` (`_def`, `mem_cubeBox_iff`, `card_cubeBox`, `cubeBox_zero`,
  `cubeBox_nonempty`, `cubeBox_mono`): the integer hypercube $\{1, \dots, N\}^n \subset$
  $\mathbb{Z}^n$.
- `MeasureTheory.cubeErgodicAverage` (`_def`, `_apply`, `_zero`, `_add`, `_sub`, `_smul`,
  `_const`, `_nonneg`, `abs_cubeErgodicAverage_le`): spatial average over `cubeBox n N`.
- `MeasureTheory.tendsto_cubeErgodicAverage_succ_ae`,
  `MeasureTheory.tendsto_cubeErgodicAverage_ae`: almost everywhere convergence of cubic averages for
  ergodic probability-preserving $\mathbb{Z}^n$-actions.
- `MeasureTheory.exists_rokhlin_cube_tower`, `MeasureTheory.exists_rokhlin_cube_tower_measure_eq`:
  existence of measurable bases $B$ whose translates $\{z +ᵥ B : z \in Q_h\}$ are pairwise
  disjoint and cover $X$ up to $\varepsilon$ (respectively cover exact measure $a \in (0, 1)$ when
  $\mu$ is atomless).
- `MeasureTheory.exists_nontrivial_cubeRokhlinTower_witness`,
  `MeasureTheory.not_exists_rokhlin_cube_tower_two_point`: non-vacuity and sharpness witnesses.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MeasureTheory

/-! ### 1. Cubic Sets $Q_N$ and Cubic Ergodic Averages -/

section CubeBox

/-- The integer hypercube $Q_N = \{z \in \mathbb{Z}^n : 1 \le z_i \le N \text{ for all } i\}$. -/
@[expose] def cubeBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) (N : ℤ)

/-- Definitional characterization of `MeasureTheory.cubeBox`. -/
theorem cubeBox_def (n N : ℕ) :
    cubeBox n N = Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) (N : ℤ) := rfl

/-- Membership characterization for `MeasureTheory.cubeBox`. -/
@[simp, grind =]
theorem mem_cubeBox_iff (n N : ℕ) (z : Fin n → ℤ) :
    z ∈ cubeBox n N ↔ ∀ i : Fin n, (1 : ℤ) ≤ z i ∧ z i ≤ (N : ℤ) := by
  simp [cubeBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Cardinality of `MeasureTheory.cubeBox`: $|Q_N| = N^n$. -/
@[simp]
theorem card_cubeBox (n N : ℕ) : (cubeBox n N).card = N ^ n := by
  rw [cubeBox_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- For $1 \le n$, `cubeBox n 0` is empty. -/
@[simp]
theorem cubeBox_zero {n : ℕ} (hn : 1 ≤ n) : cubeBox n 0 = ∅ := by
  rw [← Finset.card_eq_zero, card_cubeBox]
  exact zero_pow (by omega)

/-- For $1 \le N$, `cubeBox n N` is nonempty. -/
theorem cubeBox_nonempty (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (cubeBox n N).Nonempty := by
  refine ⟨fun _ ↦ 1, (mem_cubeBox_iff n N _).mpr fun _ ↦ ⟨le_rfl, ?_⟩⟩
  exact_mod_cast hN

/-- Monotonicity of `cubeBox` in the side length $N$. -/
theorem cubeBox_mono (n : ℕ) {N M : ℕ} (hNM : N ≤ M) : cubeBox n N ⊆ cubeBox n M := by
  intro z hz
  rw [mem_cubeBox_iff] at hz ⊢
  intro i
  exact ⟨(hz i).1, (hz i).2.trans (Int.ofNat_le.mpr hNM)⟩

/-- Spatial average of `f : X → ℝ` over `cubeBox n N` along an action `T : (Fin n → ℤ) → X → X`. -/
@[expose] noncomputable def cubeErgodicAverage (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X)
    (N : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n N, f (T z x)

/-- Definitional characterization of `MeasureTheory.cubeErgodicAverage`. -/
theorem cubeErgodicAverage_def (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    (f : X → ℝ) (x : X) :
    cubeErgodicAverage n T N f x = ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n N, f (T z x) := rfl

/-- Evaluation lemma for `MeasureTheory.cubeErgodicAverage`. -/
@[simp, grind =]
theorem cubeErgodicAverage_apply (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    (f : X → ℝ) (x : X) :
    cubeErgodicAverage n T N f x = ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n N, f (T z x) := rfl

/-- The cubic average of the zero function is zero. -/
theorem cubeErgodicAverage_zero (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ) (x : X) :
    cubeErgodicAverage n T N 0 x = 0 := by
  simp [cubeErgodicAverage_apply]

/-- Additivity of `cubeErgodicAverage` in the observable. -/
theorem cubeErgodicAverage_add (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    (f g : X → ℝ) (x : X) :
    cubeErgodicAverage n T N (f + g) x =
      cubeErgodicAverage n T N f x + cubeErgodicAverage n T N g x := by
  simp only [cubeErgodicAverage_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `cubeErgodicAverage` in the observable. -/
theorem cubeErgodicAverage_sub (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    (f g : X → ℝ) (x : X) :
    cubeErgodicAverage n T N (f - g) x =
      cubeErgodicAverage n T N f x - cubeErgodicAverage n T N g x := by
  simp only [cubeErgodicAverage_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `cubeErgodicAverage` in the observable. -/
theorem cubeErgodicAverage_smul (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    (c : ℝ) (f : X → ℝ) (x : X) :
    cubeErgodicAverage n T N (fun y ↦ c * f y) x = c * cubeErgodicAverage n T N f x := by
  simp only [cubeErgodicAverage_apply, ← Finset.mul_sum]
  ring

/-- Cubic average of a constant observable `c` for `1 ≤ N`. -/
theorem cubeErgodicAverage_const (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) {N : ℕ}
    (hN : 1 ≤ N) (c : ℝ) (x : X) :
    cubeErgodicAverage n T N (fun _ ↦ c) x = c := by
  rw [cubeErgodicAverage_apply, Finset.sum_const, card_cubeBox, nsmul_eq_mul]
  have hpos : ((N ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

/-- Nonnegativity of `cubeErgodicAverage` for nonnegative observables. -/
theorem cubeErgodicAverage_nonneg (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ cubeErgodicAverage n T N f x := by
  rw [cubeErgodicAverage_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ hf (T z x))

/-- Triangle inequality for `cubeErgodicAverage`. -/
theorem abs_cubeErgodicAverage_le (n : ℕ) {X : Type*} (T : (Fin n → ℤ) → X → X) (N : ℕ)
    (f : X → ℝ) (x : X) :
    |cubeErgodicAverage n T N f x| ≤ cubeErgodicAverage n T N (fun y ↦ |f y|) x := by
  rw [cubeErgodicAverage_apply, cubeErgodicAverage_apply, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end CubeBox

/-! ### 2. Pointwise Ergodic Convergence along Cubes $Q_N$ -/

section PointwiseErgodic

private def cubeBoxMultFinset (n N : ℕ) : Finset (Multiplicative (Fin n → ℤ)) :=
  (cubeBox n (N + 1)).map
    ⟨Multiplicative.ofAdd, fun _ _ h ↦ Multiplicative.ofAdd.injective h⟩

private lemma mem_cubeBoxMultFinset_iff (n N : ℕ) (g : Multiplicative (Fin n → ℤ)) :
    g ∈ cubeBoxMultFinset n N ↔ g.toAdd ∈ cubeBox n (N + 1) := by
  simp only [cubeBoxMultFinset, Finset.mem_map]
  exact ⟨fun ⟨z, hz, hzg⟩ ↦ hzg ▸ hz, fun hg ↦ ⟨g.toAdd, hg, rfl⟩⟩

private lemma card_cubeBoxMultFinset (n N : ℕ) : (cubeBoxMultFinset n N).card = (N + 1) ^ n := by
  simp [cubeBoxMultFinset]

private lemma tendsto_one_add_div_pow (n : ℕ) (c : ℝ) :
    Tendsto (fun N : ℕ ↦ (((N + 1 : ℝ) + c) / (N + 1 : ℝ)) ^ n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ c / (N + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) + c) / (N + 1 : ℝ)) atTop (𝓝 1) := by
    have heq : (fun N : ℕ ↦ ((N + 1 : ℝ) + c) / (N + 1 : ℝ)) =
        fun N : ℕ ↦ 1 + c / (N + 1 : ℝ) := by
      ext N
      have hpos : (N + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [heq]
    simpa using tendsto_const_nhds.add h1
  simpa using h2.pow n

private lemma tendsto_one_sub_div_pow (n : ℕ) (c : ℝ) :
    Tendsto (fun N : ℕ ↦ (((N + 1 : ℝ) - c) / (N + 1 : ℝ)) ^ n) atTop (𝓝 1) := by
  have h := tendsto_one_add_div_pow n (-c)
  simpa [sub_eq_add_neg] using h

private lemma isCompactLeftFolnerSeq_cubeBoxMultFinset (n : ℕ) :
    IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative (Fin n → ℤ)))
      (fun N ↦ (cubeBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ)))) := by
  let _ : MeasurableSingletonClass (Multiplicative (Fin n → ℤ)) :=
    inferInstanceAs (MeasurableSingletonClass (Fin n → ℤ))
  refine ⟨fun N ↦ (Finset.finite_toSet _).isCompact, fun N ↦ ?_, fun K hKc hKne ↦ ?_⟩
  · rw [Measure.count_apply_finset, card_cubeBoxMultFinset]
    positivity
  · have hKfin : K.Finite := hKc.finite_of_discrete
    let M : ℕ := hKfin.toFinset.sup fun k ↦ Finset.univ.sup fun i : Fin n ↦ (k.toAdd i).natAbs
    have hM : ∀ k ∈ K, ∀ i : Fin n, (k.toAdd i).natAbs ≤ M := fun k hk i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun x : Multiplicative (Fin n → ℤ) ↦
          Finset.univ.sup fun j : Fin n ↦ (x.toAdd j).natAbs) (hKfin.mem_toFinset.mpr hk))
    have hlim : Tendsto (fun N : ℕ ↦
        ((((N + 1 : ℝ) + 2 * (M : ℝ)) / (N + 1 : ℝ)) ^ n -
          (((N + 1 : ℝ) - 2 * (M : ℝ)) / (N + 1 : ℝ)) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_one_add_div_pow n (2 * (M : ℝ))).sub
        (tendsto_one_sub_div_pow n (2 * (M : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop (2 * M)] with N hN
    let outer : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 - (M : ℤ)) ((N + 1 : ℤ) + M)
    let inner : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 + (M : ℤ)) ((N + 1 : ℤ) - M)
    let B : Finset (Multiplicative (Fin n → ℤ)) :=
      (outer \ inner).map ⟨Multiplicative.ofAdd, fun _ _ h ↦ Multiplicative.ofAdd.injective h⟩
    have hsub : symmDiff (K * (cubeBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ))))
        (cubeBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ))) ⊆ (B : Set _) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨x.toAdd, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        rcases hx with ⟨⟨k, hkK, y, hy, rfl⟩, _⟩ | ⟨hxF, _⟩
        · have hkM : |k.toAdd i| ≤ (M : ℤ) :=
            Int.natCast_natAbs (k.toAdd i) ▸ Int.ofNat_le.mpr (hM k hkK i)
          have h12 := abs_le.mp hkM
          have hy' := (mem_cubeBox_iff n (N + 1) y.toAdd).mp
            ((mem_cubeBoxMultFinset_iff n N y).mp (Finset.mem_coe.mp hy)) i
          rw [toAdd_mul, Pi.add_apply]
          omega
        · have hx' := (mem_cubeBox_iff n (N + 1) x.toAdd).mp
            ((mem_cubeBoxMultFinset_iff n N x).mp (Finset.mem_coe.mp hxF)) i
          omega
      · intro hxin
        rw [Fintype.mem_piFinset] at hxin
        have hxin' : ∀ i : Fin n, 1 + (M : ℤ) ≤ x.toAdd i ∧ x.toAdd i ≤ (N + 1 : ℤ) - M :=
          fun i ↦ Finset.mem_Icc.mp (hxin i)
        rcases hx with ⟨_, hxnot⟩ | ⟨_, hxnot⟩
        · apply hxnot
          rw [Finset.mem_coe, mem_cubeBoxMultFinset_iff, mem_cubeBox_iff]
          intro i
          have h12 := hxin' i
          omega
        · apply hxnot
          obtain ⟨k₀, hk₀⟩ := hKne
          refine ⟨k₀, hk₀, k₀⁻¹ * x, ?_, mul_inv_cancel_left k₀ x⟩
          rw [Finset.mem_coe, mem_cubeBoxMultFinset_iff, mem_cubeBox_iff]
          intro i
          have hkM : |k₀.toAdd i| ≤ (M : ℤ) :=
            Int.natCast_natAbs (k₀.toAdd i) ▸ Int.ofNat_le.mpr (hM k₀ hk₀ i)
          have h12 := abs_le.mp hkM
          have h34 := hxin' i
          rw [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]
          omega
    have hcard_outer : outer.card = (N + 1 + 2 * M) ^ n := by
      rw [Fintype.card_piFinset]
      have hc : (Finset.Icc (1 - (M : ℤ)) ((N + 1 : ℤ) + M)).card = N + 1 + 2 * M := by
        rw [Int.card_Icc]; omega
      simp [hc]
    have hcard_inner : inner.card = (N + 1 - 2 * M) ^ n := by
      rw [Fintype.card_piFinset]
      have hc : (Finset.Icc (1 + (M : ℤ)) ((N + 1 : ℤ) - M)).card = N + 1 - 2 * M := by
        rw [Int.card_Icc]; omega
      simp [hc]
    have hinner_sub : inner ⊆ outer := by
      intro z hz
      rw [Fintype.mem_piFinset] at hz ⊢
      intro i
      have h12 := Finset.mem_Icc.mp (hz i)
      rw [Finset.mem_Icc]
      omega
    have hB_card : B.card = (N + 1 + 2 * M) ^ n - (N + 1 - 2 * M) ^ n := by
      rw [Finset.card_map, Finset.card_sdiff_of_subset hinner_sub, hcard_outer, hcard_inner]
    have hle_m : (Measure.count : Measure (Multiplicative (Fin n → ℤ)))
        (symmDiff (K * (cubeBoxMultFinset n N : Set _)) (cubeBoxMultFinset n N : Set _)) ≤
        ((B.card : ℕ) : ℝ≥0∞) :=
      (measure_mono hsub).trans_eq (Measure.count_apply_finset B)
    rw [Measure.count_apply_finset, card_cubeBoxMultFinset, ENNReal.toReal_natCast, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    have htoReal : ((Measure.count : Measure (Multiplicative (Fin n → ℤ)))
        (symmDiff (K * (cubeBoxMultFinset n N : Set _)) (cubeBoxMultFinset n N : Set _))).toReal ≤
        ((B.card : ℕ) : ℝ) :=
      (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle_m).trans_eq (ENNReal.toReal_natCast _)
    have hsub_cast : ((N + 1 - 2 * M : ℕ) : ℝ) = (N : ℝ) + 1 - 2 * (M : ℝ) := by
      have hcast : ((N + 1 - 2 * M : ℕ) : ℝ) + ((2 * M : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 2 * M ≤ N + 1)
      push_cast at hcast
      linarith
    calc ((Measure.count : Measure (Multiplicative (Fin n → ℤ))) _).toReal /
          ((N : ℝ) + 1) ^ n
      _ ≤ (B.card : ℝ) / ((N : ℝ) + 1) ^ n :=
          div_le_div_of_nonneg_right htoReal (by positivity)
      _ = (((N : ℝ) + 1 + 2 * (M : ℝ)) ^ n - ((N : ℝ) + 1 - 2 * (M : ℝ)) ^ n) /
            ((N : ℝ) + 1) ^ n := by
          rw [hB_card, Nat.cast_sub (Nat.pow_le_pow_left (by omega) n), Nat.cast_pow, Nat.cast_pow,
            hsub_cast]
          push_cast; ring
      _ = (((N + 1 : ℝ) + 2 * (M : ℝ)) / (N + 1 : ℝ)) ^ n -
            (((N + 1 : ℝ) - 2 * (M : ℝ)) / (N + 1 : ℝ)) ^ n := by
          rw [div_pow, div_pow, sub_div]

private def cubeDiffBoxMultFinset (n N : ℕ) : Finset (Multiplicative (Fin n → ℤ)) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).map
    ⟨Multiplicative.ofAdd, fun _ _ h ↦ Multiplicative.ofAdd.injective h⟩

private lemma card_cubeDiffBoxMultFinset (n N : ℕ) :
    (cubeDiffBoxMultFinset n N).card = (2 * N + 1) ^ n := by
  rw [cubeDiffBoxMultFinset, Finset.card_map, Fintype.card_piFinset]
  have hc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  simp [hc]

private lemma union_inv_mul_cubeBoxMultFinset_subset (n N : ℕ) :
    (⋃ k < N, ((cubeBoxMultFinset n k : Set (Multiplicative (Fin n → ℤ))))⁻¹ *
      (cubeBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ)))) ⊆
    (cubeDiffBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ))) := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨k, hk⟩
  rcases mem_iUnion.mp hk with ⟨_, y, hyk, z, hzN, rfl⟩
  rw [Finset.mem_coe, cubeDiffBoxMultFinset, Finset.mem_map]
  refine ⟨(y * z).toAdd, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
  have hy' := (mem_cubeBox_iff n (k + 1) y⁻¹.toAdd).mp
    ((mem_cubeBoxMultFinset_iff n k y⁻¹).mp (Finset.mem_coe.mp (Set.mem_inv.mp hyk))) i
  have hz' := (mem_cubeBox_iff n (N + 1) z.toAdd).mp
    ((mem_cubeBoxMultFinset_iff n N z).mp (Finset.mem_coe.mp hzN)) i
  have hy_neg : y.toAdd i = -(y⁻¹.toAdd i) := by
    rw [toAdd_inv, Pi.neg_apply, neg_neg]
  rw [toAdd_mul, Pi.add_apply, hy_neg]
  omega

private lemma isTemperedSeq_cubeBoxMultFinset (n : ℕ) :
    IsTemperedSeq (Measure.count : Measure (Multiplicative (Fin n → ℤ)))
      (fun N ↦ (cubeBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ)))) := by
  let _ : MeasurableSingletonClass (Multiplicative (Fin n → ℤ)) :=
    inferInstanceAs (MeasurableSingletonClass (Fin n → ℤ))
  refine (isTemperedSeq_def _ _).mpr
    ⟨(3 : ℝ≥0) ^ n, pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num)), fun N ↦ ?_⟩
  have hle1 : (Measure.count : Measure (Multiplicative (Fin n → ℤ)))
      (⋃ k < N, ((cubeBoxMultFinset n k : Set (Multiplicative (Fin n → ℤ))))⁻¹ *
        (cubeBoxMultFinset n N : Set (Multiplicative (Fin n → ℤ)))) ≤
      ((cubeDiffBoxMultFinset n N).card : ℝ≥0∞) :=
    (measure_mono (union_inv_mul_cubeBoxMultFinset_subset n N)).trans_eq
      (Measure.count_apply_finset (cubeDiffBoxMultFinset n N))
  refine hle1.trans ?_
  rw [card_cubeDiffBoxMultFinset, Measure.count_apply_finset, card_cubeBoxMultFinset,
    ENNReal.coe_pow]
  have hpow : (2 * N + 1) ^ n ≤ 3 ^ n * (N + 1) ^ n := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) n
  norm_cast

/-- Pointwise ergodic convergence along `cubeBox n (N + 1)` for an ergodic probability-preserving
$\mathbb{Z}^n$-action: $A(x, N + 1, f) \to \int_X f \, d\mu$ for $\mu$-a.e. $x \in X$. -/
theorem tendsto_cubeErgodicAverage_succ_ae {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ cubeErgodicAverage n (· +ᵥ ·) (N + 1) f x)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  let _ : MulAction (Multiplicative (Fin n → ℤ)) X :=
    { smul := fun g x ↦ g.toAdd +ᵥ x
      one_smul := fun x ↦ zero_vadd (Fin n → ℤ) x
      mul_smul := fun g h x ↦ add_vadd g.toAdd h.toAdd x }
  let _ : Countable (Multiplicative (Fin n → ℤ)) :=
    inferInstanceAs (Countable (Fin n → ℤ))
  have hmeas_smul : MeasurableSMul₂ (Multiplicative (Fin n → ℤ)) X :=
    { measurable_smul := measurable_vadd.comp
        ((measurable_of_countable Multiplicative.toAdd).prodMap measurable_id) }
  have hinv_smul : SMulInvariantMeasure (Multiplicative (Fin n → ℤ)) X μ :=
    { measure_preimage_smul := fun g _ hs ↦
        VAddInvariantMeasure.measure_preimage_vadd g.toAdd hs }
  have herg_smul : ErgodicSMul (Multiplicative (Fin n → ℤ)) X μ :=
    { aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv ↦
        ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Fin n → ℤ) hs fun z ↦
          hinv (Multiplicative.ofAdd z) }
  have hconv := tendsto_folnerAverage_count_ae_of_ergodicSMul_prob
    (isCompactLeftFolnerSeq_cubeBoxMultFinset n) (isTemperedSeq_cubeBoxMultFinset n) hf
  filter_upwards [hconv] with x hx
  have heq : (fun N : ℕ ↦ (((cubeBoxMultFinset n N).card : ℝ)⁻¹ *
      ∑ g ∈ cubeBoxMultFinset n N, f (g • x))) =
      fun N : ℕ ↦ cubeErgodicAverage n (· +ᵥ ·) (N + 1) f x := by
    ext N
    rw [cubeErgodicAverage_apply, card_cubeBoxMultFinset, cubeBoxMultFinset, Finset.sum_map]
    rfl
  rwa [heq] at hx

/-- Pointwise ergodic convergence along `cubeBox n N` as $N \to \infty$ for an ergodic
probability-preserving $\mathbb{Z}^n$-action. -/
theorem tendsto_cubeErgodicAverage_ae {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ cubeErgodicAverage n (· +ᵥ ·) N f x)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [tendsto_cubeErgodicAverage_succ_ae (n := n) hf] with x hx
  exact (tendsto_add_atTop_iff_nat 1).mp hx

end PointwiseErgodic

/-! ### 3. The $\mathbb{Z}^n$ Rokhlin Cube Tower Lemma -/

section ZnRokhlin

private lemma countable_of_pairwiseDisjoint_measure_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ℱ : Set (Set X)}
    (hmeas : ∀ C ∈ ℱ, MeasurableSet C) (hpos : ∀ C ∈ ℱ, 0 < μ C)
    (hdisj : ℱ.PairwiseDisjoint id) : ℱ.Countable := by
  have hunion : ℱ ⊆ ⋃ k : ℕ, {C ∈ ℱ | ((1 / (k + 1 : ℝ≥0∞)) ≤ μ C)} := by
    intro C hC
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hpos C hC).ne'
    refine mem_iUnion.mpr ⟨k, hC, ?_⟩
    rw [one_div]
    exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)).trans hk.le
  refine (Set.countable_iUnion fun k ↦ Set.Finite.countable ?_).mono hunion
  by_contra hinf
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 2)
  have hsum : ∑ C ∈ T, μ C ≤ μ (⋃ C ∈ T, C) :=
    (measure_biUnion_finset (s := T) (f := id)
      (fun C₁ h₁ C₂ h₂ hne ↦ hdisj (hTsub h₁).1 (hTsub h₂).1 hne)
      (fun C hC ↦ hmeas C (hTsub hC).1)).ge
  have hle1 : ∑ C ∈ T, μ C ≤ 1 := hsum.trans prob_le_one
  have hge : ((k + 2 : ℕ) : ℝ≥0∞) * (1 / (k + 1 : ℝ≥0∞)) ≤ ∑ C ∈ T, μ C := by
    calc ((k + 2 : ℕ) : ℝ≥0∞) * (1 / (k + 1 : ℝ≥0∞))
      _ = ∑ _ ∈ T, (1 / (k + 1 : ℝ≥0∞)) := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
      _ ≤ ∑ C ∈ T, μ C := Finset.sum_le_sum fun C hC ↦ (hTsub hC).2
  have hgt1 : (1 : ℝ≥0∞) < ((k + 2 : ℕ) : ℝ≥0∞) * (1 / (k + 1 : ℝ≥0∞)) := by
    rw [mul_one_div]
    conv_lhs => rw [← ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top (k + 1))]
    rw [Nat.cast_add, Nat.cast_one]
    exact ENNReal.div_lt_div_right (by positivity) (by simp)
      (by exact_mod_cast (by omega : k + 1 < k + 2))
  exact not_lt_of_ge hle1 (hgt1.trans_le hge)

private lemma exists_measurable_subset_pos_pairwise_disjoint_vadd {n : ℕ} {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    (F : Finset (Fin n → ℤ)) {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ A ∧ 0 < μ S ∧
      Pairwise (Disjoint on fun z : F ↦ z.1 +ᵥ S) := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let D : Finset (Fin n → ℤ) := (F - F).erase 0
  let piece : (Σ m : ℕ, Fin m → Bool) → Set X := fun ⟨m, w⟩ ↦
    A ∩ (⋂ i : Fin m, {x : X | f x i.1 = w i}) ∩
      ⋂ z ∈ D, ⋃ i : Fin m, {x : X | f (z +ᵥ x) i.1 ≠ w i}
  have hpiece_meas : ∀ p : Σ m : ℕ, Fin m → Bool, MeasurableSet (piece p) := fun ⟨m, w⟩ ↦
    (hA.inter (MeasurableSet.iInter fun i : Fin m ↦
      ((measurable_pi_apply i.1).comp hf_meas) (measurableSet_singleton (w i)))).inter
      (MeasurableSet.biInter D.countable_toSet fun z _ ↦
        MeasurableSet.iUnion fun i : Fin m ↦
          (((measurable_pi_apply i.1).comp (hf_meas.comp (measurable_const_vadd z)))
            (measurableSet_singleton (w i))).compl)
  let fixUnion : Set X := ⋃ z ∈ D, {x : X | z +ᵥ x = x}
  have hfix_null : μ fixUnion = 0 :=
    (measure_biUnion_null_iff D.countable_toSet).mpr fun z hz ↦
      hfree z (Finset.ne_of_mem_erase hz)
  have hcov : A \ fixUnion ⊆ ⋃ p : Σ m : ℕ, Fin m → Bool, piece p := by
    rintro x ⟨hxA, hx_nfix⟩
    have hdiff : ∀ z ∈ D, ∃ k : ℕ, f (z +ᵥ x) k ≠ f x k := fun z hz ↦ by
      have hzne : z +ᵥ x ≠ x := fun h ↦ hx_nfix (mem_biUnion hz h)
      have hfne : f (z +ᵥ x) ≠ f x := fun h ↦ hzne (hf_inj h)
      by_contra hall
      push Not at hall
      exact hfne (funext hall)
    classical
    let kOf : (Fin n → ℤ) → ℕ := fun z ↦ if hz : z ∈ D then Classical.choose (hdiff z hz) else 0
    let m : ℕ := D.sup fun z ↦ kOf z + 1
    refine mem_iUnion.mpr ⟨⟨m, fun i ↦ f x i.1⟩, ⟨hxA, mem_iInter.mpr fun _ ↦ rfl⟩,
      mem_iInter₂.mpr fun z hz ↦ ?_⟩
    refine mem_iUnion.mpr ⟨⟨kOf z, Nat.lt_of_succ_le (Finset.le_sup (f := fun z ↦ kOf z + 1) hz)⟩,
      ?_⟩
    change f (z +ᵥ x) (kOf z) ≠ f x (kOf z)
    have hkOf : kOf z = Classical.choose (hdiff z hz) := by
      dsimp [kOf]; split_ifs; rfl
    rw [hkOf]
    exact Classical.choose_spec (hdiff z hz)
  have hpos_union : 0 < μ (⋃ p : Σ m : ℕ, Fin m → Bool, piece p) := by_contra fun h0 ↦
    hμA.ne' (measure_mono_null (fun x hxA ↦ by_cases Or.inl (fun hp ↦ Or.inr (hcov ⟨hxA, hp⟩)))
      (measure_union_null hfix_null (nonpos_iff_eq_zero.mp (not_lt.mp h0))))
  obtain ⟨⟨m, w⟩, hp_pos⟩ : ∃ p : Σ m : ℕ, Fin m → Bool, 0 < μ (piece p) := by
    by_contra hall
    push Not at hall
    exact hpos_union.ne' (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hall p))
  refine ⟨piece ⟨m, w⟩, hpiece_meas ⟨m, w⟩, inter_subset_left.trans inter_subset_left, hp_pos,
    fun z₁ z₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  rcases hx₁ with ⟨y₁, hy₁, rfl⟩
  rcases hx₂ with ⟨y₂, hy₂, hxy⟩
  have hzd : z₁.1 - z₂.1 ∈ D :=
    Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne),
      Finset.sub_mem_sub z₁.2 z₂.2⟩
  have hy₂_eq : y₂ = (z₁.1 - z₂.1) +ᵥ y₁ := by
    dsimp only at hxy
    calc y₂ = (-z₂.1) +ᵥ (z₂.1 +ᵥ y₂) := (neg_vadd_vadd z₂.1 y₂).symm
      _ = (-z₂.1) +ᵥ (z₁.1 +ᵥ y₁) := by rw [hxy]
      _ = (z₁.1 - z₂.1) +ᵥ y₁ := by rw [vadd_vadd, sub_eq_neg_add]
  rcases mem_iUnion.mp (mem_iInter₂.mp hy₁.2 (z₁.1 - z₂.1) hzd) with ⟨i, hi⟩
  exact hi (hy₂_eq ▸ mem_iInter.mp hy₂.1.2 i)

private lemma exists_maximal_vadd_disjoint_set {n : ℕ} {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    (R : Finset (Fin n → ℤ)) (h0R : (0 : Fin n → ℤ) ∈ R) :
    ∃ S : Set X, MeasurableSet S ∧ Pairwise (Disjoint on fun r : R ↦ r.1 +ᵥ S) ∧
      μ (Set.univ \ ⋃ d ∈ R - R, d +ᵥ S) = 0 := by
  let sweep : Set X → Set X := fun C ↦ ⋃ r ∈ R, r +ᵥ C
  have hsweep_meas : ∀ {C : Set X}, MeasurableSet C → MeasurableSet (sweep C) := fun hC ↦
    MeasurableSet.biUnion R.countable_toSet fun r _ ↦
      (measurableEmbedding_const_vadd r).measurableSet_image.mpr hC
  let Adm : Set (Set (Set X)) :=
    {ℱ | (∀ C ∈ ℱ, MeasurableSet C ∧ 0 < μ C ∧ Pairwise (Disjoint on fun r : R ↦ r.1 +ᵥ C)) ∧
      ℱ.PairwiseDisjoint sweep}
  have hchain : ∀ 𝒞 ⊆ Adm, IsChain (· ⊆ ·) 𝒞 → ∃ ub ∈ Adm, ∀ ℱ ∈ 𝒞, ℱ ⊆ ub := by
    intro 𝒞 h𝒞Adm h𝒞chain
    refine ⟨⋃₀ 𝒞, ⟨fun C ⟨ℱ, hℱ𝒞, hCℱ⟩ ↦ (h𝒞Adm hℱ𝒞).1 C hCℱ,
      fun C₁ ⟨ℱ₁, hℱ₁, hC₁⟩ C₂ ⟨ℱ₂, hℱ₂, hC₂⟩ hne ↦ ?_⟩,
      fun ℱ hℱ ↦ subset_sUnion_of_mem hℱ⟩
    rcases h𝒞chain.total hℱ₁ hℱ₂ with h12 | h21
    · exact (h𝒞Adm hℱ₂).2 (h12 hC₁) hC₂ hne
    · exact (h𝒞Adm hℱ₁).2 hC₁ (h21 hC₂) hne
  obtain ⟨ℱ, hℱAdm, hℱmax⟩ := zorn_subset Adm hchain
  have hℱcnt : ℱ.Countable := by
    have hsub : ∀ C ∈ ℱ, C ⊆ sweep C := fun C _ x hx ↦
      mem_biUnion h0R (by simpa using hx)
    have hpos_sw : ∀ C ∈ ℱ, 0 < μ (sweep C) := fun C hC ↦
      (hℱAdm.1 C hC).2.1.trans_le (measure_mono (hsub C hC))
    have hinj : InjOn sweep ℱ := fun C₁ hC₁ C₂ hC₂ hsw ↦ by
      by_contra hne
      have hdisj : Disjoint (sweep C₁) (sweep C₂) := hℱAdm.2 hC₁ hC₂ hne
      rw [hsw, disjoint_self] at hdisj
      have h0 : μ (sweep C₂) = 0 := by rw [hdisj]; exact measure_empty
      exact (hpos_sw C₂ hC₂).ne' h0
    have himg_cnt : (sweep '' ℱ).Countable :=
      countable_of_pairwiseDisjoint_measure_pos
        (by rintro _ ⟨C, hC, rfl⟩; exact hsweep_meas (hℱAdm.1 C hC).1)
        (by rintro _ ⟨C, hC, rfl⟩; exact hpos_sw C hC)
        (by
          rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
          exact hℱAdm.2 hC₁ hC₂ fun h ↦ hne (congrArg sweep h))
    exact Set.countable_of_injective_of_countable_image hinj himg_cnt
  let S : Set X := ⋃₀ ℱ
  have hSm : MeasurableSet S := MeasurableSet.sUnion hℱcnt fun C hC ↦ (hℱAdm.1 C hC).1
  have hSdisj : Pairwise (Disjoint on fun r : R ↦ r.1 +ᵥ S) := by
    intro r₁ r₂ hne
    change Disjoint (r₁.1 +ᵥ S) (r₂.1 +ᵥ S)
    rw [Set.disjoint_left]
    rintro x ⟨y₁, ⟨C₁, hC₁, hy₁⟩, rfl⟩ ⟨y₂, ⟨C₂, hC₂, hy₂⟩, hxy⟩
    by_cases hCeq : C₁ = C₂
    · subst hCeq
      exact Set.disjoint_left.mp ((hℱAdm.1 C₁ hC₁).2.2 hne)
        ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
    · refine Set.disjoint_left.mp (hℱAdm.2 hC₁ hC₂ hCeq)
        (mem_biUnion r₁.2 ⟨y₁, hy₁, rfl⟩)
        (mem_biUnion r₂.2 ⟨y₂, hy₂, hxy⟩)
  refine ⟨S, hSm, hSdisj, ?_⟩
  let A : Set X := Set.univ \ ⋃ d ∈ R - R, d +ᵥ S
  have hAm : MeasurableSet A := MeasurableSet.univ.diff
    (MeasurableSet.biUnion (R - R).countable_toSet fun d _ ↦
      (measurableEmbedding_const_vadd d).measurableSet_image.mpr hSm)
  by_contra hApos
  obtain ⟨S', hS'm, hS'A, hS'pos, hS'disj_diff⟩ :=
    exists_measurable_subset_pos_pairwise_disjoint_vadd hfree (R - R) hAm
      (pos_iff_ne_zero.mpr hApos)
  have hRsub : R ⊆ R - R := fun r hr ↦ by simpa using Finset.sub_mem_sub hr h0R
  have hS'disjR : Pairwise (Disjoint on fun r : R ↦ r.1 +ᵥ S') := fun r₁ r₂ hne ↦
    hS'disj_diff (show (⟨r₁.1, hRsub r₁.2⟩ : R - R) ≠ ⟨r₂.1, hRsub r₂.2⟩ from
      fun heq ↦ hne (Subtype.ext (Subtype.mk.inj heq)))
  have hS'nmem : S' ∉ ℱ := fun hS'ℱ ↦ by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hS'pos.ne'
    refine (hS'A hx).2 (mem_biUnion (Finset.sub_mem_sub h0R h0R) ?_)
    rw [sub_self, zero_vadd]
    exact ⟨S', hS'ℱ, hx⟩
  have hS'sweep_disj : ∀ C ∈ ℱ, Disjoint (sweep S') (sweep C) := by
    intro C hC
    rw [Set.disjoint_left]
    intro x hxS' hxC
    rcases mem_iUnion₂.mp hxS' with ⟨r₁, hr₁, y₁, hy₁, rfl⟩
    rcases mem_iUnion₂.mp hxC with ⟨r₂, hr₂, y₂, hy₂, hxy⟩
    dsimp only at hxy
    refine (hS'A hy₁).2 (mem_biUnion (Finset.sub_mem_sub hr₂ hr₁) ⟨y₂, ⟨C, hC, hy₂⟩, ?_⟩)
    calc (r₂ - r₁) +ᵥ y₂ = (-r₁) +ᵥ (r₂ +ᵥ y₂) := by rw [sub_eq_neg_add, vadd_vadd]
      _ = (-r₁) +ᵥ (r₁ +ᵥ y₁) := by rw [hxy]
      _ = y₁ := neg_vadd_vadd r₁ y₁
  have hins : insert S' ℱ ∈ Adm := ⟨fun C hC ↦ hC.elim
    (fun h ↦ h ▸ ⟨hS'm, hS'pos, hS'disjR⟩) (hℱAdm.1 C),
    Set.pairwise_insert.mpr ⟨hℱAdm.2, fun C hC _ ↦
      ⟨hS'sweep_disj C hC, (hS'sweep_disj C hC).symm⟩⟩⟩
  have hℱeq : ℱ = insert S' ℱ :=
    Set.Subset.antisymm (subset_insert S' ℱ) (hℱmax hins (subset_insert S' ℱ))
  exact hS'nmem (hℱeq ▸ mem_insert S' ℱ)

private lemma exists_rokhlin_cube_tower_inter_lower_bound {n : ℕ} {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {h : ℕ} (hh : 1 ≤ h) {E : Set X} (_hEm : MeasurableSet E) :
    ∃ B : Set X, MeasurableSet B ∧ Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B) ∧
      ((1 / 2 : ℝ≥0∞) ^ n) * μ E ≤ μ (E ∩ ⋃ z ∈ cubeBox n h, z +ᵥ B) := by
  let R : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (0 : ℤ) (h : ℤ)
  have h0R : (0 : Fin n → ℤ) ∈ R := Fintype.mem_piFinset.mpr fun _ ↦
    Finset.mem_Ico.mpr ⟨le_rfl, Int.ofNat_lt.mpr hh⟩
  obtain ⟨S, hSm, hSdisj, hScov⟩ := exists_maximal_vadd_disjoint_set hfree R h0R
  let shifts : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ ({-(h : ℤ), 0} : Finset ℤ)
  have hshifts_card : shifts.card = 2 ^ n := by
    rw [Fintype.card_piFinset]
    have hc : ({-(h : ℤ), 0} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
    simp [hc]
  have hdiff_sub : (⋃ d ∈ R - R, d +ᵥ S) ⊆ ⋃ s ∈ shifts, ⋃ r ∈ R, (s + r) +ᵥ S := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨d, hd, y, hy, rfl⟩
    rcases Finset.mem_sub.mp hd with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
    have hr₁' := fun i ↦ Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hr₁ i)
    have hr₂' := fun i ↦ Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hr₂ i)
    let s : Fin n → ℤ := fun i ↦ if r₁ i < r₂ i then -(h : ℤ) else 0
    let r : Fin n → ℤ := fun i ↦ if r₁ i < r₂ i then r₁ i - r₂ i + h else r₁ i - r₂ i
    have hs : s ∈ shifts := Fintype.mem_piFinset.mpr fun i ↦ by
      dsimp only [s]; split_ifs <;> simp
    have hr : r ∈ R := Fintype.mem_piFinset.mpr fun i ↦ by
      dsimp only [r]; split_ifs with hlt <;> rw [Finset.mem_Ico]
      · have := (hr₁' i).1; have := (hr₂' i).2; omega
      · have := (hr₁' i).2; have := (hr₂' i).1; omega
    have hsr : s + r = r₁ - r₂ := by
      ext i; dsimp only [s, r, Pi.add_apply, Pi.sub_apply]; split_ifs <;> ring
    refine mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨r, hr, y, hy, ?_⟩⟩
    rw [hsr]
  have hE_le : μ E ≤ ∑ s ∈ shifts, μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S) := by
    have hsub_diff : (E \ ⋃ s ∈ shifts, ⋃ r ∈ R, (s + r) +ᵥ S) ⊆
        Set.univ \ ⋃ d ∈ R - R, d +ᵥ S :=
      fun x hx ↦ ⟨Set.mem_univ x, fun hx' ↦ hx.2 (hdiff_sub hx')⟩
    have hnull : μ (E \ ⋃ s ∈ shifts, ⋃ r ∈ R, (s + r) +ᵥ S) = 0 :=
      measure_mono_null hsub_diff hScov
    have hmeasU : MeasurableSet (⋃ s ∈ shifts, ⋃ r ∈ R, (s + r) +ᵥ S) :=
      MeasurableSet.biUnion shifts.countable_toSet fun s _ ↦
        MeasurableSet.biUnion R.countable_toSet fun r _ ↦
          (measurableEmbedding_const_vadd (s + r)).measurableSet_image.mpr hSm
    calc μ E ≤ μ (E ∩ ⋃ s ∈ shifts, ⋃ r ∈ R, (s + r) +ᵥ S) +
          μ (E \ ⋃ s ∈ shifts, ⋃ r ∈ R, (s + r) +ᵥ S) := by
          rw [add_comm, measure_sdiff_add_inter E hmeasU]
      _ = μ (⋃ s ∈ shifts, E ∩ ⋃ r ∈ R, (s + r) +ᵥ S) := by
          rw [hnull, add_zero, inter_iUnion₂]
      _ ≤ ∑ s ∈ shifts, μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S) := measure_biUnion_finset_le _ _
  have hex_s : ∃ s ∈ shifts, μ E ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S) := by
    by_contra hall
    push Not at hall
    let s₀ : Fin n → ℤ := fun _ ↦ 0
    have hs₀_mem : s₀ ∈ shifts := Fintype.mem_piFinset.mpr fun _ ↦ by simp [s₀]
    have hterm_lt : ∀ s ∈ shifts, μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S) <
        ((1 / (2 ^ n : ℝ≥0∞)) * μ E) := by
      intro s hs
      have h1 := hall s hs
      have hpow_ne0 : (1 / (2 ^ n : ℝ≥0∞)) ≠ 0 := by simp
      have hpow_ne_top : (1 / (2 ^ n : ℝ≥0∞)) ≠ ⊤ := by simp
      calc μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S)
        _ = (((2 ^ n : ℕ) : ℝ≥0∞) * μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S)) * (1 / (2 ^ n : ℝ≥0∞)) := by
            rw [mul_comm, ← mul_assoc, one_div, Nat.cast_pow, Nat.cast_ofNat,
              ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), one_mul]
        _ < μ E * (1 / (2 ^ n : ℝ≥0∞)) :=
            ENNReal.mul_lt_mul_left hpow_ne0 hpow_ne_top h1
        _ = (1 / (2 ^ n : ℝ≥0∞)) * μ E := mul_comm _ _
    have hlt : ∑ s ∈ shifts, μ (E ∩ ⋃ r ∈ R, (s + r) +ᵥ S) <
        ∑ _ ∈ shifts, ((1 / (2 ^ n : ℝ≥0∞)) * μ E) := by
      rw [← Finset.add_sum_erase shifts _ hs₀_mem, ← Finset.add_sum_erase shifts _ hs₀_mem]
      exact ENNReal.add_lt_add_of_lt_of_le
        (ENNReal.sum_ne_top.mpr fun s _ ↦ measure_ne_top μ _) (hterm_lt s₀ hs₀_mem)
        (Finset.sum_le_sum fun s hs ↦ (hterm_lt s (Finset.mem_of_mem_erase hs)).le)
    have hsum_rhs : ∑ _ ∈ shifts, ((1 / (2 ^ n : ℝ≥0∞)) * μ E) = μ E := by
      rw [Finset.sum_const, hshifts_card, nsmul_eq_mul, one_div, ← mul_assoc,
        Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), one_mul]
    exact not_lt_of_ge hE_le (hsum_rhs ▸ hlt)
  obtain ⟨s₀, _, hs₀⟩ := hex_s
  let oneVec : Fin n → ℤ := fun _ ↦ 1
  let B : Set X := (s₀ - oneVec) +ᵥ S
  have hBm : MeasurableSet B :=
    (measurableEmbedding_const_vadd (s₀ - oneVec)).measurableSet_image.mpr hSm
  have hBdisj : Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B) := by
    intro z₁ z₂ hne
    change Disjoint (z₁.1 +ᵥ B) (z₂.1 +ᵥ B)
    have hz₁R : z₁.1 - oneVec ∈ R := Fintype.mem_piFinset.mpr fun i ↦ by
      have hz1 := (mem_cubeBox_iff n h z₁.1).mp z₁.2 i
      rw [Finset.mem_Ico]; dsimp only [oneVec, Pi.sub_apply]; omega
    have hz₂R : z₂.1 - oneVec ∈ R := Fintype.mem_piFinset.mpr fun i ↦ by
      have hz2 := (mem_cubeBox_iff n h z₂.1).mp z₂.2 i
      rw [Finset.mem_Ico]; dsimp only [oneVec, Pi.sub_apply]; omega
    have hrne : (⟨z₁.1 - oneVec, hz₁R⟩ : R) ≠ ⟨z₂.1 - oneVec, hz₂R⟩ := fun heq ↦
      hne (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val heq)))
    have hdisj : Disjoint ((z₁.1 - oneVec) +ᵥ S) ((z₂.1 - oneVec) +ᵥ S) := hSdisj hrne
    have hshift : Disjoint (s₀ +ᵥ ((z₁.1 - oneVec) +ᵥ S)) (s₀ +ᵥ ((z₂.1 - oneVec) +ᵥ S)) := by
      rw [Set.disjoint_left] at hdisj ⊢
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
      exact hdisj hy₁ ((vadd_left_cancel s₀ hxy) ▸ hy₂)
    have hset1 : z₁.1 +ᵥ B = s₀ +ᵥ ((z₁.1 - oneVec) +ᵥ S) := by
      ext x
      simp only [B, mem_vadd_set_iff_neg_vadd_mem, vadd_vadd]
      abel_nf
    have hset2 : z₂.1 +ᵥ B = s₀ +ᵥ ((z₂.1 - oneVec) +ᵥ S) := by
      ext x
      simp only [B, mem_vadd_set_iff_neg_vadd_mem, vadd_vadd]
      abel_nf
    rwa [hset1, hset2]
  have hunion_eq : (⋃ z ∈ cubeBox n h, z +ᵥ B) = ⋃ r ∈ R, (s₀ + r) +ᵥ S := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, hz, y, ⟨u, huS, rfl⟩, rfl⟩
      refine ⟨z - oneVec, Fintype.mem_piFinset.mpr fun i ↦ ?_, u, huS, ?_⟩
      · have hzi := (mem_cubeBox_iff n h z).mp hz i
        rw [Finset.mem_Ico]; dsimp only [oneVec, Pi.sub_apply]; omega
      · dsimp only
        rw [vadd_vadd]
        congr 1; abel
    · rintro ⟨r, hr, u, huS, rfl⟩
      refine ⟨r + oneVec, (mem_cubeBox_iff n h _).mpr fun i ↦ ?_,
        (s₀ - oneVec) +ᵥ u, ⟨u, huS, rfl⟩, ?_⟩
      · have hri := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hr i)
        dsimp only [oneVec, Pi.add_apply]; omega
      · dsimp only
        rw [vadd_vadd]
        congr 1; abel
  refine ⟨B, hBm, hBdisj, ?_⟩
  have hpow : ((1 / 2 : ℝ≥0∞) ^ n) = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [one_div, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hunion_eq, hpow,
    ENNReal.inv_mul_le_iff (by positivity) (ENNReal.natCast_ne_top (2 ^ n))]
  exact hs₀

/-- **$\mathbb{Z}^n$ Rokhlin Cube Tower Lemma**: for $n \ge 1$, an essentially free
measure-preserving action of `Fin n → ℤ` on a countably separated probability space `(X, μ)`,
every height `h ≥ 1`, and every `ε > 0`, there exists a measurable base `B` whose translates
`{z +ᵥ B : z ∈ cubeBox n h}` are pairwise disjoint and cover `X` up to measure `< ε`. -/
theorem exists_rokhlin_cube_tower {n : ℕ} (_hn : 1 ≤ n) {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [VAddInvariantMeasure (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {h : ℕ} (hh : 1 ≤ h) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B) ∧
      μ (Set.univ \ ⋃ z ∈ cubeBox n h, z +ᵥ B) < ε := by
  let c : ℝ := (1 / 2 : ℝ) ^ n
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le : c ≤ 1 := by dsimp [c]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hind : ∀ k : ℕ, ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B) ∧
      μ (Set.univ \ ⋃ z ∈ cubeBox n h, z +ᵥ B) ≤ ENNReal.ofReal ((1 - c / 2) ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨B, hBm, hBdisj, hBcov⟩ :=
        exists_rokhlin_cube_tower_inter_lower_bound hfree hh MeasurableSet.univ
      refine ⟨B, hBm, hBdisj, ?_⟩
      let U : Set X := ⋃ z ∈ cubeBox n h, z +ᵥ B
      have hUm : MeasurableSet U := MeasurableSet.biUnion (cubeBox n h).countable_toSet fun z _ ↦
        (measurableEmbedding_const_vadd z).measurableSet_image.mpr hBm
      have hUge : ENNReal.ofReal c ≤ μ U := by
        have h1 : ENNReal.ofReal c = ((1 / 2 : ℝ≥0∞) ^ n) * μ Set.univ := by
          rw [measure_univ, mul_one]
          dsimp [c]
          rw [ENNReal.ofReal_pow (by norm_num)]
          congr 1
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        rw [h1]
        simpa [U] using hBcov
      have hcompl : μ U + μ (Set.univ \ U) = 1 := by
        have h1 := measure_sdiff_add_inter (μ := μ) Set.univ hUm
        rwa [Set.univ_inter, measure_univ, add_comm] at h1
      have hcompl_le : μ (Set.univ \ U) ≤ ENNReal.ofReal (1 - c) := by
        have h1c : ENNReal.ofReal (1 - c) = 1 - ENNReal.ofReal c := by
          rw [ENNReal.ofReal_sub 1 hc_pos.le, ENNReal.ofReal_one]
        have hle1 : ENNReal.ofReal c ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hc_le
        rw [h1c]
        refine (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top hle1).mpr ?_
        exact (add_le_add_right hUge (μ (Set.univ \ U))).trans_eq ((add_comm _ _).trans hcompl)
      refine hcompl_le.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [zero_add, pow_one]
      linarith
    | succ k ih =>
      obtain ⟨Bk, hBkm, hBkdisj, hBkcov⟩ := ih
      let Uk : Set X := ⋃ z ∈ cubeBox n h, z +ᵥ Bk
      have hUkm : MeasurableSet Uk := MeasurableSet.biUnion (cubeBox n h).countable_toSet fun z _ ↦
        (measurableEmbedding_const_vadd z).measurableSet_image.mpr hBkm
      let E : Set X := Set.univ \ Uk
      have hEm : MeasurableSet E := MeasurableSet.univ.diff hUkm
      let r : ℝ := (μ E).toReal
      by_cases hr0 : r = 0
      · have hE0 : μ E = 0 := ((ENNReal.toReal_eq_zero_iff (μ E)).mp hr0).resolve_right
          (measure_ne_top μ E)
        refine ⟨Bk, hBkm, hBkdisj, ?_⟩
        change μ E ≤ _
        rw [hE0]
        exact bot_le
      · have hr_pos : 0 < r := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
        have hlimM : Tendsto (fun M : ℕ ↦ ((1 + 2 / ((M : ℝ) + 1)) ^ n - 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun M : ℕ ↦ 2 / ((M : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
          have h2 : Tendsto (fun M : ℕ ↦ ((1 : ℝ) + 2 / ((M : ℝ) + 1)) ^ n - 1) atTop
              (𝓝 (((1 : ℝ) + 0) ^ n - 1)) :=
            ((tendsto_const_nhds.add h1).pow n).sub tendsto_const_nhds
          simpa using h2
        obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
          (hlimM.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (c / 2) * r)))
        let M : ℕ := M₀ + 1
        have hM_bound : (1 + 2 / (M : ℝ)) ^ n - 1 < (c / 2) * r := by
          simpa [M, Nat.cast_add, Nat.cast_one] using hM₀ M₀ le_rfl
        have hMH : 1 ≤ M * h := Nat.mul_pos (Nat.succ_pos M₀) hh
        obtain ⟨W, hWm, hWdisj, hWcov⟩ :=
          exists_rokhlin_cube_tower_inter_lower_bound hfree hMH hEm
        let Wtower : Set X := ⋃ w ∈ cubeBox n (M * h), w +ᵥ W
        have hWtower_m : MeasurableSet Wtower :=
          MeasurableSet.biUnion (cubeBox n (M * h)).countable_toSet fun w _ ↦
            (measurableEmbedding_const_vadd w).measurableSet_image.mpr hWm
        let grid : Finset (Fin n → ℤ) :=
          Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (0 : ℤ) (M : ℤ)
        let Wslices : Set X := ⋃ q ∈ grid, (fun i : Fin n ↦ (h : ℤ) * q i) +ᵥ W
        let Bk' : Set X := {x ∈ Bk | ∀ z ∈ cubeBox n h, z +ᵥ x ∉ Wtower}
        let Bnew : Set X := Bk' ∪ Wslices
        have hWslices_m : MeasurableSet Wslices :=
          MeasurableSet.biUnion grid.countable_toSet fun q _ ↦
            (measurableEmbedding_const_vadd _).measurableSet_image.mpr hWm
        have hBk'_eq : Bk' = Bk \ ⋃ z ∈ cubeBox n h, (-z) +ᵥ Wtower := by
          ext x
          simp only [Bk', mem_ofPred_eq, Set.mem_sdiff]
          refine and_congr_right fun _ ↦ ?_
          simp only [mem_iUnion, exists_prop, not_exists, not_and]
          refine forall₂_congr fun z _ ↦ ?_
          constructor
          · rintro hz ⟨y, hy, hxy⟩
            exact hz (by rw [← hxy, vadd_neg_vadd]; exact hy)
          · intro hz hzx
            exact hz ⟨z +ᵥ x, hzx, neg_vadd_vadd z x⟩
        have hBk'm : MeasurableSet Bk' := by
          rw [hBk'_eq]
          exact hBkm.diff (MeasurableSet.biUnion (cubeBox n h).countable_toSet fun z _ ↦
            (measurableEmbedding_const_vadd (-z)).measurableSet_image.mpr hWtower_m)
        have hunion_W : (⋃ z ∈ cubeBox n h, z +ᵥ Wslices) = Wtower := by
          ext x
          simp only [Wslices, Wtower, mem_iUnion, exists_prop]
          constructor
          · rintro ⟨z, hz, y, hyWs, rfl⟩
            rcases mem_iUnion₂.mp hyWs with ⟨q, hq, w, hw, rfl⟩
            refine ⟨z + fun i ↦ (h : ℤ) * q i, (mem_cubeBox_iff n (M * h) _).mpr fun i ↦ ?_,
              w, hw, ?_⟩
            · have hzi := (mem_cubeBox_iff n h z).mp hz i
              have hqi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq i)
              dsimp only [Pi.add_apply]
              have hle1 : (1 : ℤ) ≤ z i + (h : ℤ) * q i := by nlinarith
              have hle2 : z i + (h : ℤ) * q i ≤ ((M * h : ℕ) : ℤ) := by
                push_cast
                nlinarith [show q i + 1 ≤ (M : ℤ) by omega]
              exact ⟨hle1, hle2⟩
            · dsimp only
              rw [add_vadd]
          · rintro ⟨w, hw, y, hy, rfl⟩
            have hwi := fun i ↦ (mem_cubeBox_iff n (M * h) w).mp hw i
            let q : Fin n → ℤ := fun i ↦ (w i - 1) / (h : ℤ)
            let z : Fin n → ℤ := fun i ↦ (w i - 1) % (h : ℤ) + 1
            have hh_pos : (0 : ℤ) < (h : ℤ) := Int.ofNat_lt.mpr hh
            have hq : q ∈ grid := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr ⟨
              Int.ediv_nonneg (by have := (hwi i).1; omega) hh_pos.le,
              (Int.ediv_lt_iff_lt_mul hh_pos).mpr (by
                have h2 := (hwi i).2
                have hcast : ((M * h : ℕ) : ℤ) = (M : ℤ) * (h : ℤ) := by push_cast; ring
                nlinarith)⟩
            have hz : z ∈ cubeBox n h := (mem_cubeBox_iff n h z).mpr fun i ↦ ⟨
              by dsimp only [z]; linarith [Int.emod_nonneg (w i - 1) hh_pos.ne'],
              by dsimp only [z]; linarith [Int.emod_lt_of_pos (w i - 1) hh_pos]⟩
            have hzw : z + (fun i ↦ (h : ℤ) * q i) = w := by
              ext i
              dsimp only [z, q, Pi.add_apply]
              linarith [Int.emod_add_mul_ediv (w i - 1) (h : ℤ)]
            refine ⟨z, hz, (fun i ↦ (h : ℤ) * q i) +ᵥ y,
              mem_iUnion₂.mpr ⟨q, hq, y, hy, rfl⟩, ?_⟩
            dsimp only
            rw [← add_vadd, hzw]
        have hBnew_disj : Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ Bnew) := by
          intro z₁ z₂ hne
          change Disjoint (z₁.1 +ᵥ Bnew) (z₂.1 +ᵥ Bnew)
          have h1 : z₁.1 +ᵥ Bnew = (z₁.1 +ᵥ Bk') ∪ (z₁.1 +ᵥ Wslices) := image_union _ _ _
          have h2 : z₂.1 +ᵥ Bnew = (z₂.1 +ᵥ Bk') ∪ (z₂.1 +ᵥ Wslices) := image_union _ _ _
          rw [h1, h2, disjoint_union_left, disjoint_union_right, disjoint_union_right]
          refine ⟨⟨(hBkdisj hne).mono (image_mono fun _ hx ↦ hx.1) (image_mono fun _ hx ↦ hx.1),
            Set.disjoint_left.mpr fun x ⟨y₁, hy₁, hxy₁⟩ hx₂ ↦ ?_⟩,
            ⟨Set.disjoint_left.mpr fun x hx₁ ⟨y₂, hy₂, hxy₂⟩ ↦ ?_,
              Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩⟩
          · refine hy₁.2 z₁.1 z₁.2 ?_
            dsimp only at hxy₁
            rw [hxy₁, ← hunion_W]
            exact mem_biUnion z₂.2 hx₂
          · refine hy₂.2 z₂.1 z₂.2 ?_
            dsimp only at hxy₂
            rw [hxy₂, ← hunion_W]
            exact mem_biUnion z₁.2 hx₁
          · rcases hx₁ with ⟨_, hy₁Ws, rfl⟩
            rcases hx₂ with ⟨_, hy₂Ws, hxy⟩
            rcases mem_iUnion₂.mp hy₁Ws with ⟨q₁, hq₁, w₁, hw₁, rfl⟩
            rcases mem_iUnion₂.mp hy₂Ws with ⟨q₂, hq₂, w₂, hw₂, rfl⟩
            let u₁ : Fin n → ℤ := z₁.1 + fun i ↦ (h : ℤ) * q₁ i
            let u₂ : Fin n → ℤ := z₂.1 + fun i ↦ (h : ℤ) * q₂ i
            have hu₁ : u₁ ∈ cubeBox n (M * h) := (mem_cubeBox_iff n (M * h) u₁).mpr fun i ↦ by
              have hzi := (mem_cubeBox_iff n h z₁.1).mp z₁.2 i
              have hqi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq₁ i)
              dsimp only [u₁, Pi.add_apply]; push_cast
              exact ⟨by nlinarith, by nlinarith [show q₁ i + 1 ≤ (M : ℤ) by omega]⟩
            have hu₂ : u₂ ∈ cubeBox n (M * h) := (mem_cubeBox_iff n (M * h) u₂).mpr fun i ↦ by
              have hzi := (mem_cubeBox_iff n h z₂.1).mp z₂.2 i
              have hqi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq₂ i)
              dsimp only [u₂, Pi.add_apply]; push_cast
              exact ⟨by nlinarith, by nlinarith [show q₂ i + 1 ≤ (M : ℤ) by omega]⟩
            have hune : (⟨u₁, hu₁⟩ : cubeBox n (M * h)) ≠ ⟨u₂, hu₂⟩ := by
              intro heq
              have hval : u₁ = u₂ := congrArg Subtype.val heq
              have hmod : z₁.1 = z₂.1 := by
                ext i
                have hi := congrFun hval i
                dsimp only [u₁, u₂, Pi.add_apply] at hi
                have hz₁i := (mem_cubeBox_iff n h z₁.1).mp z₁.2 i
                have hz₂i := (mem_cubeBox_iff n h z₂.1).mp z₂.2 i
                have hh_pos : (0 : ℤ) < (h : ℤ) := Int.ofNat_lt.mpr hh
                have h1 : (z₁.1 i - 1 + (h : ℤ) * q₁ i) % (h : ℤ) = z₁.1 i - 1 := by
                  rw [mul_comm, Int.add_mul_emod_self_right,
                    Int.emod_eq_of_lt (by omega) (by omega)]
                have h2 : (z₂.1 i - 1 + (h : ℤ) * q₂ i) % (h : ℤ) = z₂.1 i - 1 := by
                  rw [mul_comm, Int.add_mul_emod_self_right,
                    Int.emod_eq_of_lt (by omega) (by omega)]
                have heq' : z₁.1 i - 1 + (h : ℤ) * q₁ i = z₂.1 i - 1 + (h : ℤ) * q₂ i := by
                  linarith
                have hmod_eq := congrArg (· % (h : ℤ)) heq'
                rw [h1, h2] at hmod_eq
                omega
              exact hne (Subtype.ext hmod)
            refine Set.disjoint_left.mp (hWdisj hune)
              (show z₁.1 +ᵥ ((fun i ↦ (h : ℤ) * q₁ i) +ᵥ w₁) ∈ u₁ +ᵥ W from ⟨w₁, hw₁, ?_⟩)
              (show z₁.1 +ᵥ ((fun i ↦ (h : ℤ) * q₁ i) +ᵥ w₁) ∈ u₂ +ᵥ W from ⟨w₂, hw₂, ?_⟩)
            · dsimp only [u₁]; rw [add_vadd]
            · dsimp only [u₂]; rw [add_vadd]; exact hxy
        let haloBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦
          Finset.Icc (1 - (h : ℤ)) ((M * h + h : ℕ) : ℤ)
        let halo : Set X := ⋃ d ∈ haloBox, d +ᵥ W
        have hunion_Bnew : (⋃ z ∈ cubeBox n h, z +ᵥ Bnew) =
            (⋃ z ∈ cubeBox n h, z +ᵥ Bk') ∪ Wtower := by
          rw [← hunion_W]
          ext x
          simp only [Bnew, mem_iUnion, mem_union, exists_prop]
          constructor
          · rintro ⟨z, hz, y, hyBk' | hyWs, rfl⟩
            · exact Or.inl ⟨z, hz, y, hyBk', rfl⟩
            · exact Or.inr ⟨z, hz, y, hyWs, rfl⟩
          · rintro (⟨z, hz, y, hyBk', rfl⟩ | ⟨z, hz, y, hyWs, rfl⟩)
            · exact ⟨z, hz, y, Or.inl hyBk', rfl⟩
            · exact ⟨z, hz, y, Or.inr hyWs, rfl⟩
        have hcompl_sub : (Set.univ \ ⋃ z ∈ cubeBox n h, z +ᵥ Bnew) ⊆
            (E \ Wtower) ∪ (halo \ Wtower) := by
          intro x hx
          rw [hunion_Bnew, Set.mem_sdiff, mem_union, not_or] at hx
          by_cases hxUk : x ∈ Uk
          · right
            refine ⟨?_, hx.2.2⟩
            rcases mem_iUnion₂.mp hxUk with ⟨z₀, hz₀, y, hyBk, rfl⟩
            have hy_not_Bk' : y ∉ Bk' := fun hyBk' ↦
              hx.2.1 (mem_iUnion₂.mpr ⟨z₀, hz₀, mem_image_of_mem _ hyBk'⟩)
            simp only [Bk', mem_ofPred_eq, hyBk, true_and, not_forall, not_not] at hy_not_Bk'
            rcases hy_not_Bk' with ⟨z₁, hz₁, hz₁W⟩
            rcases mem_iUnion₂.mp hz₁W with ⟨w, hw, u, huW, hzu⟩
            refine mem_iUnion₂.mpr ⟨z₀ - z₁ + w, Fintype.mem_piFinset.mpr fun i ↦ ?_, u, huW, ?_⟩
            · have hz₀i := (mem_cubeBox_iff n h z₀).mp hz₀ i
              have hz₁i := (mem_cubeBox_iff n h z₁).mp hz₁ i
              have hwi := (mem_cubeBox_iff n (M * h) w).mp hw i
              rw [Finset.mem_Icc]
              dsimp only [Pi.add_apply, Pi.sub_apply]
              push_cast
              omega
            · dsimp only at hzu
              calc (z₀ - z₁ + w) +ᵥ u = (z₀ - z₁) +ᵥ (w +ᵥ u) := add_vadd _ _ _
                _ = (z₀ - z₁) +ᵥ (z₁ +ᵥ y) := by rw [hzu]
                _ = z₀ +ᵥ y := by rw [← add_vadd, sub_add_cancel]
          · left
            exact ⟨⟨mem_univ x, hxUk⟩, hx.2.2⟩
        have hWtower_sub_halo : Wtower ⊆ halo := by
          intro x hx
          rcases mem_iUnion₂.mp hx with ⟨w, hw, u, huW, rfl⟩
          refine mem_iUnion₂.mpr ⟨w, Fintype.mem_piFinset.mpr fun i ↦ ?_, u, huW, rfl⟩
          have hwi := (mem_cubeBox_iff n (M * h) w).mp hw i
          rw [Finset.mem_Icc]
          push_cast
          omega
        have hWtower_measure : μ Wtower = (((M * h) ^ n : ℕ) : ℝ≥0∞) * μ W := by
          calc μ Wtower = ∑ w ∈ cubeBox n (M * h), μ (w +ᵥ W) :=
                measure_biUnion_finset
                  (fun w₁ hw₁ w₂ hw₂ hne ↦ hWdisj (show (⟨w₁, hw₁⟩ : cubeBox n (M * h)) ≠
                    ⟨w₂, hw₂⟩ from fun heq ↦ hne (congrArg Subtype.val heq)))
                  (fun w _ ↦ (measurableEmbedding_const_vadd w).measurableSet_image.mpr hWm)
            _ = ∑ _ ∈ cubeBox n (M * h), μ W :=
                Finset.sum_congr rfl fun w _ ↦ measure_vadd (μ := μ) w W
            _ = (((M * h) ^ n : ℕ) : ℝ≥0∞) * μ W := by
                rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
        have hhalo_le : μ halo ≤ (((M * h + 2 * h) ^ n : ℕ) : ℝ≥0∞) * μ W := by
          calc μ halo ≤ ∑ d ∈ haloBox, μ (d +ᵥ W) := measure_biUnion_finset_le _ _
            _ = ∑ _ ∈ haloBox, μ W := Finset.sum_congr rfl fun d _ ↦ measure_vadd (μ := μ) d W
            _ = (((haloBox.card : ℕ)) : ℝ≥0∞) * μ W := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = (((M * h + 2 * h) ^ n : ℕ) : ℝ≥0∞) * μ W := by
                congr 2
                rw [Fintype.card_piFinset]
                have hc : (Finset.Icc (1 - (h : ℤ)) ((M * h + h : ℕ) : ℤ)).card =
                    M * h + 2 * h := by
                  rw [Int.card_Icc]
                  have hcast : ((M * h + h : ℕ) : ℤ) = (M * h : ℤ) + (h : ℤ) := by
                    push_cast; ring
                  omega
                rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hhalo_diff_le : μ (halo \ Wtower) ≤
            ENNReal.ofReal ((1 + 2 / (M : ℝ)) ^ n - 1) := by
          have hdiff : μ (halo \ Wtower) + μ Wtower = μ halo := by
            have h1 := measure_sdiff_add_inter (μ := μ) halo hWtower_m
            rwa [Set.inter_eq_right.mpr hWtower_sub_halo] at h1
          have hle_diff : μ (halo \ Wtower) ≤
              ENNReal.ofReal (((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n) * μ W := by
            have hnonneg : (0 : ℝ) ≤ ((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n := by
              have hle : ((M * h : ℕ) : ℝ) ≤ ((M * h + 2 * h : ℕ) : ℝ) := by
                exact_mod_cast (by omega : M * h ≤ M * h + 2 * h)
              exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle n)
            have hsub_cast : ENNReal.ofReal (((M * h + 2 * h : ℕ) : ℝ) ^ n -
                ((M * h : ℕ) : ℝ) ^ n) =
                (((M * h + 2 * h) ^ n : ℕ) : ℝ≥0∞) - (((M * h) ^ n : ℕ) : ℝ≥0∞) := by
              rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
                Nat.cast_pow, Nat.cast_pow]
            rw [hsub_cast, ENNReal.sub_mul (fun _ _ ↦ measure_ne_top μ W), ← hWtower_measure]
            have hW_le_halo : μ Wtower ≤ (((M * h + 2 * h) ^ n : ℕ) : ℝ≥0∞) * μ W := by
              rw [hWtower_measure]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) n)) bot_le
            exact (ENNReal.le_sub_iff_add_le_right (measure_ne_top μ Wtower) hW_le_halo).mpr
              (hdiff.trans_le hhalo_le)
          have hW_bound : (((M * h) ^ n : ℕ) : ℝ≥0∞) * μ W ≤ 1 := by
            rw [← hWtower_measure]
            exact prob_le_one
          have hW_toReal : (((M * h) ^ n : ℕ) : ℝ) * (μ W).toReal ≤ 1 := by
            have := ENNReal.toReal_mono ENNReal.one_ne_top hW_bound
            rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
            exact this
          have hdiff_toReal : (μ (halo \ Wtower)).toReal ≤ (1 + 2 / (M : ℝ)) ^ n - 1 := by
            have h1 := ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ W)) hle_diff
            have hnonneg : 0 ≤ (((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n) := by
              have hle : ((M * h : ℕ) : ℝ) ≤ ((M * h + 2 * h : ℕ) : ℝ) := by
                exact_mod_cast (by omega : M * h ≤ M * h + 2 * h)
              exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle n)
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg] at h1
            have hMH_pos : (0 : ℝ) < ((M * h : ℕ) : ℝ) := by positivity
            have hMH_pow_pos : (0 : ℝ) < (((M * h : ℕ) : ℝ)) ^ n := by positivity
            have hratio : ((((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n)) *
                (μ W).toReal ≤
                (((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n) /
                  (((M * h : ℕ) : ℝ) ^ n) := by
              have hmul_le : ((((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n)) *
                  (μ W).toReal ≤
                  ((((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n)) *
                    (1 / (((M * h : ℕ) : ℝ) ^ n)) := by
                refine mul_le_mul_of_nonneg_left ?_ hnonneg
                rw [le_div_iff₀' hMH_pow_pos]
                simpa [Nat.cast_pow] using hW_toReal
              exact hmul_le.trans_eq (mul_one_div _ _)
            have hdiv_eq : ((((M * h + 2 * h : ℕ) : ℝ) ^ n - ((M * h : ℕ) : ℝ) ^ n)) /
                (((M * h : ℕ) : ℝ) ^ n) = (1 + 2 / (M : ℝ)) ^ n - 1 := by
              rw [sub_div, div_self hMH_pow_pos.ne', ← div_pow]
              congr 2
              have hM_pos : (M : ℝ) ≠ 0 := by positivity
              have hh_pos : (h : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hM_pos, hh_pos]
            exact h1.trans (hratio.trans_eq hdiv_eq)
          calc μ (halo \ Wtower) = ENNReal.ofReal (μ (halo \ Wtower)).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
            _ ≤ ENNReal.ofReal ((1 + 2 / (M : ℝ)) ^ n - 1) := ENNReal.ofReal_le_ofReal hdiff_toReal
        have hEW_le : μ (E \ Wtower) ≤ ENNReal.ofReal ((1 - c) * r) := by
          have hdiffE : μ (E \ Wtower) + μ (E ∩ Wtower) = μ E :=
            measure_sdiff_add_inter (μ := μ) E hWtower_m
          have hEW_ge : ENNReal.ofReal (c * r) ≤ μ (E ∩ Wtower) := by
            have hc_eq : ENNReal.ofReal (c * r) = ((1 / 2 : ℝ≥0∞) ^ n) * μ E := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top μ E)]
              congr 1
              dsimp [c]
              rw [ENNReal.ofReal_pow (by norm_num)]
              congr 1
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
              norm_num
            rw [hc_eq]
            exact hWcov
          have hsub_le : μ (E \ Wtower) ≤ μ E - ENNReal.ofReal (c * r) := by
            have hleE : ENNReal.ofReal (c * r) ≤ μ E :=
              hEW_ge.trans (by rw [← hdiffE]; exact le_add_self)
            refine (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top hleE).mpr ?_
            rw [← hdiffE]
            exact add_le_add_right hEW_ge _
          refine hsub_le.trans ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),
            ← ENNReal.ofReal_sub r (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by ring_nf; linarith)
        have htotal : μ (Set.univ \ ⋃ z ∈ cubeBox n h, z +ᵥ Bnew) ≤
            ENNReal.ofReal ((1 - c / 2) ^ (k + 2)) := by
          have hnonneg1 : 0 ≤ (1 - c) * r := mul_nonneg (sub_nonneg.mpr hc_le) hr_pos.le
          have hnonneg2 : 0 ≤ (1 + 2 / (M : ℝ)) ^ n - 1 := by
            have h2pos : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
            exact sub_nonneg.mpr (one_le_pow₀ (by linarith))
          calc μ (Set.univ \ ⋃ z ∈ cubeBox n h, z +ᵥ Bnew)
            _ ≤ μ ((E \ Wtower) ∪ (halo \ Wtower)) := measure_mono hcompl_sub
            _ ≤ μ (E \ Wtower) + μ (halo \ Wtower) := measure_union_le _ _
            _ ≤ ENNReal.ofReal ((1 - c) * r) + ENNReal.ofReal ((1 + 2 / (M : ℝ)) ^ n - 1) :=
                add_le_add hEW_le hhalo_diff_le
            _ = ENNReal.ofReal ((1 - c) * r + ((1 + 2 / (M : ℝ)) ^ n - 1)) :=
                (ENNReal.ofReal_add hnonneg1 hnonneg2).symm
            _ ≤ ENNReal.ofReal ((1 - c / 2) ^ (k + 2)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hr_le : r ≤ (1 - c / 2) ^ (k + 1) := by
                  have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hBkcov
                  rwa [ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)] at this
                have hstep : (1 - c) * r + ((1 + 2 / (M : ℝ)) ^ n - 1) ≤ (1 - c / 2) * r := by
                  nlinarith
                calc (1 - c) * r + ((1 + 2 / (M : ℝ)) ^ n - 1)
                  _ ≤ (1 - c / 2) * r := hstep
                  _ ≤ (1 - c / 2) * (1 - c / 2) ^ (k + 1) :=
                      mul_le_mul_of_nonneg_left hr_le (by linarith)
                  _ = (1 - c / 2) ^ (k + 2) := by ring
        have hBnew_m : MeasurableSet Bnew := hBk'm.union hWslices_m
        exact ⟨Bnew, hBnew_m, hBnew_disj, htotal⟩
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - c / 2) ^ (k + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hpow : Tendsto (fun k : ℕ ↦ (1 - c / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa [pow_succ] using hpow.mul_const (1 - c / 2)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨B, hBm, hBdisj, hBcov⟩ := hind k
  exact ⟨B, hBm, hBdisj, hBcov.trans_lt (hk k le_rfl)⟩

/-- **$\mathbb{Z}^n$ Rokhlin Cube Tower Lemma (Exact Measure Form)**: on a countably separated
atomless probability space `(X, μ)`, for any `n ≥ 1`, any essentially free measure-preserving
`Fin n → ℤ`-action, any height `h ≥ 1`, and any target measure `a ∈ (0, 1)`, there exists a
measurable base `B` whose translates `{z +ᵥ B : z ∈ cubeBox n h}` are pairwise disjoint and cover
a set `U = ⋃ z ∈ cubeBox n h, z +ᵥ B` of exact measure `μ U = ENNReal.ofReal a`. -/
theorem exists_rokhlin_cube_tower_measure_eq {n : ℕ} (hn : 1 ≤ n) {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [VAddInvariantMeasure (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B) ∧
      μ (⋃ z ∈ cubeBox n h, z +ᵥ B) = ENNReal.ofReal a := by
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr ha1)
  obtain ⟨B₀, hB₀m, hB₀disj, hB₀cov⟩ := exists_rokhlin_cube_tower hn hfree hh hε
  let U₀ : Set X := ⋃ z ∈ cubeBox n h, z +ᵥ B₀
  have hU₀m : MeasurableSet U₀ := MeasurableSet.biUnion (cubeBox n h).countable_toSet fun z _ ↦
    (measurableEmbedding_const_vadd z).measurableSet_image.mpr hB₀m
  have hU₀_ge : ENNReal.ofReal a ≤ μ U₀ := by
    have hsum : μ U₀ + μ (Set.univ \ U₀) = 1 := by
      have h1 := measure_sdiff_add_inter (μ := μ) Set.univ hU₀m
      rwa [Set.univ_inter, measure_univ, add_comm] at h1
    have hlt1 : ENNReal.ofReal (1 - a) + ENNReal.ofReal a = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha1.le) ha0.le, sub_add_cancel, ENNReal.ofReal_one]
    have hcompl_lt : μ (Set.univ \ U₀) < ENNReal.ofReal (1 - a) := hB₀cov
    by_contra hlt
    push Not at hlt
    have hadd_lt : μ U₀ + μ (Set.univ \ U₀) < ENNReal.ofReal a + ENNReal.ofReal (1 - a) :=
      ENNReal.add_lt_add hlt hcompl_lt
    rw [hsum, add_comm (ENNReal.ofReal a), hlt1] at hadd_lt
    exact lt_irrefl 1 hadd_lt
  have hU₀_eq : μ U₀ = ((h ^ n : ℕ) : ℝ≥0∞) * μ B₀ := by
    calc μ U₀ = ∑ z ∈ cubeBox n h, μ (z +ᵥ B₀) :=
          measure_biUnion_finset
            (fun z₁ hz₁ z₂ hz₂ hne ↦ hB₀disj (show (⟨z₁, hz₁⟩ : cubeBox n h) ≠ ⟨z₂, hz₂⟩ from
              fun heq ↦ hne (congrArg Subtype.val heq)))
            (fun z _ ↦ (measurableEmbedding_const_vadd z).measurableSet_image.mpr hB₀m)
      _ = ∑ _ ∈ cubeBox n h, μ B₀ := Finset.sum_congr rfl fun z _ ↦ measure_vadd (μ := μ) z B₀
      _ = ((h ^ n : ℕ) : ℝ≥0∞) * μ B₀ := by
          rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
  let t : ℝ≥0∞ := ENNReal.ofReal (a / ((h ^ n : ℕ) : ℝ))
  have ht_le : t ≤ μ B₀ := by
    have hhn_pos : (0 : ℝ≥0∞) < ((h ^ n : ℕ) : ℝ≥0∞) := by positivity
    have hhn_ne_top : ((h ^ n : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [← ENNReal.mul_le_mul_iff_right hhn_pos.ne' hhn_ne_top, ← hU₀_eq]
    calc ((h ^ n : ℕ) : ℝ≥0∞) * t
      _ = ENNReal.ofReal (((h ^ n : ℕ) : ℝ) * (a / ((h ^ n : ℕ) : ℝ))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal a := by
          have hpos : ((h ^ n : ℕ) : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel₀ a hpos]
      _ ≤ μ U₀ := hU₀_ge
  obtain ⟨B, hBm, hBsub, hBmeas⟩ := IsAtomless.exists_subset_measure_eq hB₀m ht_le
  refine ⟨B, hBm, fun z₁ z₂ hne ↦ (hB₀disj hne).mono (image_mono hBsub) (image_mono hBsub), ?_⟩
  calc μ (⋃ z ∈ cubeBox n h, z +ᵥ B)
    _ = ∑ z ∈ cubeBox n h, μ (z +ᵥ B) :=
        measure_biUnion_finset
          (fun z₁ hz₁ z₂ hz₂ hne ↦ (hB₀disj (show (⟨z₁, hz₁⟩ : cubeBox n h) ≠ ⟨z₂, hz₂⟩ from
            fun heq ↦ hne (congrArg Subtype.val heq))).mono
            (image_mono hBsub) (image_mono hBsub))
          (fun z _ ↦ (measurableEmbedding_const_vadd z).measurableSet_image.mpr hBm)
    _ = ∑ _ ∈ cubeBox n h, t :=
        Finset.sum_congr rfl fun z _ ↦ (measure_vadd (μ := μ) z B).trans hBmeas
    _ = ((h ^ n : ℕ) : ℝ≥0∞) * t := by rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
    _ = ENNReal.ofReal a := by
        dsimp [t]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have hpos : ((h ^ n : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel₀ a hpos]

end ZnRokhlin

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: for an irrational rotation on `AddCircle (1 : ℝ)` equipped with its
normalized Haar probability measure, `Fin 1 → ℤ` acts ergodically and freely without atoms,
yielding a pairwise disjoint Rokhlin cube tower of height `3` and exact measure `1 / 2`. -/
theorem exists_nontrivial_cubeRokhlinTower_witness :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (_ : AddAction (Fin 1 → ℤ) (AddCircle (1 : ℝ)))
      (_ : MeasurableConstVAdd (Fin 1 → ℤ) (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd (Fin 1 → ℤ) (AddCircle (1 : ℝ)) μ),
      (∀ z : Fin 1 → ℤ, z ≠ 0 → μ {x : AddCircle (1 : ℝ) | z +ᵥ x = x} = 0) ∧
      ∃ B : Set (AddCircle (1 : ℝ)), MeasurableSet B ∧
        Pairwise (Disjoint on fun z : cubeBox 1 3 ↦ z.1 +ᵥ B) ∧
        μ (⋃ z ∈ cubeBox 1 3, z +ᵥ B) = ENNReal.ofReal (1 / 2) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [μ]
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
  have hord : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff]
    rintro ⟨m, hm, hzero⟩
    have hm_eq : m • α = 0 := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hzero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hm_eq
    rcases AddSubgroup.mem_zmultiples_iff.mp hm_eq with ⟨k, hk⟩
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    exact hirr ⟨(k : ℚ) / (m : ℚ), by
      push_cast
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm']
      linarith⟩
  let instA : AddAction (Fin 1 → ℤ) (AddCircle (1 : ℝ)) :=
    { vadd := fun z x ↦ (z 0) • α + x
      zero_vadd := fun x ↦ by
        change (0 : ℤ) • α + x = x
        rw [zero_zsmul, zero_add]
      add_vadd := fun z₁ z₂ x ↦ by
        change (z₁ 0 + z₂ 0) • α + x = (z₁ 0) • α + ((z₂ 0) • α + x)
        rw [add_zsmul, add_assoc] }
  have instMV : @MeasurableConstVAdd (Fin 1 → ℤ) (AddCircle (1 : ℝ)) instA.toVAdd _ :=
    { measurable_const_vadd := fun z ↦ measurable_const_add ((z 0) • α) }
  have hmp : ∀ z : Fin 1 → ℤ,
      MeasurePreserving (fun x : AddCircle (1 : ℝ) ↦ @VAdd.vadd _ _ instA.toVAdd z x)
        μ μ := fun z ↦ measurePreserving_add_left μ ((z 0) • α)
  have instErg : @ErgodicVAdd (Fin 1 → ℤ) (AddCircle (1 : ℝ)) instA.toVAdd _ μ :=
    { measure_preimage_vadd := fun z _ hs ↦ (hmp z).measure_preimage hs.nullMeasurableSet
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦ by
        have herg1 : Ergodic (α + ·) μ := by
          rw [← hvol_eq]
          exact AddCircle.ergodic_add_left.mpr hord
        have h1 : (fun x : AddCircle (1 : ℝ) ↦ α + x) ⁻¹' s =ᵐ[μ] s := by
          have h := hinv (fun _ ↦ 1)
          change (fun x : AddCircle (1 : ℝ) ↦ (1 : ℤ) • α + x) ⁻¹' s =ᵐ[μ] s at h
          simpa [one_zsmul] using h
        exact Filter.eventuallyEmptyOrUniv_iff'.mpr
          (herg1.ae_empty_or_univ_of_preimage_ae_le hs.nullMeasurableSet h1.subset) }
  have hfree : ∀ z : Fin 1 → ℤ, z ≠ 0 →
      μ {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ instA.toVAdd z x = x} = 0 := by
    intro z hz
    have hz0 : z 0 ≠ 0 := fun h ↦ hz (funext fun i ↦ by fin_cases i; exact h)
    have hemp : {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ instA.toVAdd z x = x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have h0 : (z 0) • α = 0 := add_right_cancel (h.trans (zero_add x).symm)
      have hfin : IsOfFinAddOrder α := ⟨(z 0).natAbs, Int.natAbs_pos.mpr hz0, by
        have hzabs : (z 0).natAbs • α = 0 := by
          rcases Int.natAbs_eq (z 0) with hpos | hneg
          · have h1 : ((z 0).natAbs : ℤ) • α = 0 := by rw [← hpos]; exact h0
            simpa [natCast_zsmul] using h1
          · have h1 : -(((z 0).natAbs : ℤ) • α) = 0 := by rw [← neg_zsmul, ← hneg]; exact h0
            have h2 : ((z 0).natAbs : ℤ) • α = 0 := neg_eq_zero.mp h1
            simpa [natCast_zsmul] using h2
        simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hzabs⟩
      exact (addOrderOf_eq_zero_iff.mp hord) hfin
    rw [hemp, measure_empty]
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hatom : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr ⟨fun x ↦ by
    by_contra hx0
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hx0)
    have hdisj :
        Pairwise (Disjoint on fun k : ℕ ↦ ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ)))) := by
      intro k₁ k₂ hne
      change Disjoint ({(k₁ : ℤ) • α + x} : Set (AddCircle (1 : ℝ))) _
      rw [Set.disjoint_singleton]
      intro heq
      have hsub : ((k₁ : ℤ) - (k₂ : ℤ)) • α = 0 := by
        rw [sub_zsmul]
        exact add_neg_eq_zero.mpr (add_right_cancel heq)
      have hfin : IsOfFinAddOrder α := ⟨((k₁ : ℤ) - (k₂ : ℤ)).natAbs,
        Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (Int.ofNat_inj.mp h)), by
          have hzabs : ((k₁ : ℤ) - (k₂ : ℤ)).natAbs • α = 0 := by
            rcases Int.natAbs_eq ((k₁ : ℤ) - (k₂ : ℤ)) with hp | hn'
            · have h1 : (((k₁ : ℤ) - (k₂ : ℤ)).natAbs : ℤ) • α = 0 := by rw [← hp]; exact hsub
              simpa [natCast_zsmul] using h1
            · have h1 : -((((k₁ : ℤ) - (k₂ : ℤ)).natAbs : ℤ) • α) = 0 := by
                rw [← neg_zsmul, ← hn']; exact hsub
              have h2 : (((k₁ : ℤ) - (k₂ : ℤ)).natAbs : ℤ) • α = 0 := neg_eq_zero.mp h1
              simpa [natCast_zsmul] using h2
          simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hzabs⟩
      exact (addOrderOf_eq_zero_iff.mp hord) hfin
    have hsum : (M : ℝ≥0∞) * μ {x} ≤ 1 := by
      calc (M : ℝ≥0∞) * μ {x}
        _ = ∑ k ∈ Finset.range M, μ ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ))) := by
            have heq : ∀ k : ℕ, μ ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ))) = μ {x} :=
              fun k ↦ by
                have h1 := (measurePreserving_add_left μ ((k : ℤ) • α)).measure_preimage
                  (measurableSet_singleton ((k : ℤ) • α + x)).nullMeasurableSet
                have hpre : ((fun y : AddCircle (1 : ℝ) ↦ (k : ℤ) • α + y) ⁻¹'
                    {(k : ℤ) • α + x}) = {x} := by
                  ext y; simp
                rw [hpre] at h1
                exact h1.symm
            simp_rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = μ (⋃ k ∈ Finset.range M, ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ)))) :=
            (measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj hne)
              (fun _ _ ↦ measurableSet_singleton _)).symm
        _ ≤ 1 := prob_le_one
    have hgt1 : (1 : ℝ≥0∞) < (M : ℝ≥0∞) * μ {x} := by
      rw [← ENNReal.inv_mul_cancel hx0 (measure_ne_top μ {x})]
      exact ENNReal.mul_lt_mul_left hx0 (measure_ne_top μ {x}) hM
    exact not_lt_of_ge hsum hgt1⟩
  obtain ⟨B, hBm, hBdisj, hBmeas⟩ :=
    @exists_rokhlin_cube_tower_measure_eq 1 le_rfl (AddCircle (1 : ℝ)) _ _ instA instMV μ
      hprob hatom (@ErgodicVAdd.toVAddInvariantMeasure _ _ instA.toVAdd _ μ instErg)
      hfree 3 (by decide) (1 / 2) (by norm_num) (by norm_num)
  exact ⟨μ, hprob, hatom, instA, instMV, instErg, hfree,
    B, hBm, hBdisj, hBmeas⟩

/-- Sharpness witness: on the two-point space `Bool` with uniform counting probability measure
and swap action, there is no pairwise disjoint `cubeBox 1 3`-tower (nor any measurable subset of
measure `1 / 3`), demonstrating the necessity of `IsAtomless` and essential freeness. -/
theorem not_exists_rokhlin_cube_tower_two_point :
    let μ : Measure Bool := ((2 : ℝ≥0∞)⁻¹) • Measure.count
    let instV : VAdd (Fin 1 → ℤ) Bool :=
      { vadd := fun z b ↦ if Odd (z 0) then !b else b }
    ¬ ∃ B : Set Bool, Pairwise (Disjoint on fun z : cubeBox 1 3 ↦ @VAdd.vadd _ _ instV z '' B) ∧
      μ (⋃ z ∈ cubeBox 1 3, @VAdd.vadd _ _ instV z '' B) = ENNReal.ofReal (1 / 3) := by
  intro μ instV ⟨B, _, hmeas⟩
  let U : Set Bool := ⋃ z ∈ cubeBox 1 3, @VAdd.vadd _ _ instV z '' B
  have hne : U.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    change μ U = _ at hmeas
    rw [hemp, measure_empty] at hmeas
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hmeas.symm
  obtain ⟨x, hx⟩ := hne
  rcases mem_iUnion₂.mp hx with ⟨z, _, b, hbB, rfl⟩
  classical
  have hcard_le : U.toFinset.card ≤ 2 :=
    (Finset.card_le_univ _).trans (by decide)
  have hcard_pos : 1 ≤ U.toFinset.card :=
    Finset.card_pos.mpr (Set.toFinset_nonempty.mpr ⟨_, mem_iUnion₂.mpr
      ⟨fun _ ↦ 1, (mem_cubeBox_iff 1 3 _).mpr fun _ ↦ ⟨le_rfl, by decide⟩, b, hbB, rfl⟩⟩)
  have hμ_eq : μ U = (U.toFinset.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
    have hUeq : U = (U.toFinset : Set Bool) := (Set.coe_toFinset U).symm
    dsimp [μ]
    rw [smul_apply, smul_eq_mul, mul_comm]
    congr 1
    conv_lhs => rw [hUeq]
    exact Measure.count_apply_finset U.toFinset
  change μ U = _ at hmeas
  rw [hμ_eq] at hmeas
  have h3 : (3 : ℝ≥0∞) * ((U.toFinset.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) = 1 := by
    rw [hmeas]
    have h13 : ENNReal.ofReal (1 / 3) = (3 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h13, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hmul : 3 * U.toFinset.card = 2 := by
    have h2 : (3 * U.toFinset.card : ℝ≥0∞) = 2 := by
      calc (3 * U.toFinset.card : ℝ≥0∞)
        _ = (3 : ℝ≥0∞) * ((U.toFinset.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * 2 := by
            rw [mul_assoc, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
        _ = 1 * 2 := by rw [h3]
        _ = 2 := one_mul 2
    exact_mod_cast h2
  omega

end Witnesses

end MeasureTheory
