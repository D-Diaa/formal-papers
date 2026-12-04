module

public import PaperLib.Analysis.ReproducingKernel.SmoothSobolev.ProductDuality
public import PaperLib.Analysis.ReproducingKernel.SmoothSobolev.HolderEmbedding
public import PaperLib.NumericalAnalysis.NeuralNetwork.Approximation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cucker--Smale Metric Entropy and $L_\infty$ Covering Numbers for Smooth RKHSs

This module establishes total boundedness and explicit polynomial $L_\infty$ metric entropy
(covering number) bounds on compact subsets of `[0, 1]^d` for Hölder balls, smooth reproducing
kernel Hilbert space unit balls, and vector-valued direct-sum RKHS unit balls:

1. **Quantized hat-partition Taylor approximation**:
   piecewise tensor-product hat-function Taylor interpolation on uniform grids of `[0, 1]^d` with
   quantized Taylor coefficients.
2. **Hölder ball covering numbers**:
   - `RKHS.totallyBounded_unitBall_inHolderClass`: total boundedness in
     `BoundedContinuousFunction 𝓩 ℝ` for any compact `𝓩 ⊆ NeuralNetwork.unitCube d`.
   - `RKHS.log_coveringNumber_unitBall_inHolderClass_le`: explicit finiteness and bound
     `Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * ε ^ (-d / lam) * Real.log (2 / ε)`
     for all `lam > 0` and `0 < ε ≤ 1`.
   - `RKHS.log_coveringNumber_unitBall_inHolderClass_pow_le`: pure polynomial bound
     `Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * ε ^ (-b)` for any `b > d / lam`.
3. **Smooth RKHS and `ProductRKHS` covering numbers**:
   - `RKHS.totallyBounded_unitBall_of_contDiffOn_kernel` and
     `RKHS.log_coveringNumber_unitBall_of_contDiffOn_kernel_le`: for `C^{2 * (2 * d + 2)}` kernels,
     finiteness and `Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * ε ^ (-b)` with
     `b = (2 * d : ℝ) / (2 * d + 1) ∈ (0, 1)`.
   - `RKHS.log_coveringNumber_productRKHS_le`: corresponding bound in
     `BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι)` for the unit ball of `RKHS.ProductRKHS F`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace NNReal ENNReal ContDiff
open BoundedContinuousFunction Filter Topology Metric

namespace RKHS

section CoveringNumbers

private lemma continuous_finset_prod' {α ι M : Type*} [TopologicalSpace α] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def hat1D (t : ℝ) : ℝ := max (1 - |t|) 0

private lemma hat1D_nonneg (t : ℝ) : 0 ≤ hat1D t := le_max_right _ _

private lemma hat1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : hat1D t = 0 :=
  max_eq_right (sub_nonpos.mpr ht)

private lemma hat1D_eq_one_sub_abs {t : ℝ} (ht : |t| ≤ 1) : hat1D t = 1 - |t| :=
  max_eq_left (sub_nonneg.mpr ht)

private lemma continuous_hat1D : Continuous hat1D := by
  unfold hat1D
  fun_prop

private lemma sum_fin_hat1D_eq_one {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin (N + 1), hat1D ((N : ℝ) * t - (j : ℕ)) = 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNt0 : 0 ≤ (N : ℝ) * t := mul_nonneg hNpos.le ht.1
  have hNtN : (N : ℝ) * t ≤ N := by simpa using mul_le_mul_of_nonneg_left ht.2 hNpos.le
  let k₀ : ℕ := min ⌊(N : ℝ) * t⌋₊ (N - 1)
  have hk₀_lt : k₀ < N := Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) one_pos)
  have hk₀_le : (k₀ : ℝ) ≤ (N : ℝ) * t := by
    refine le_trans (Nat.cast_le.mpr (min_le_left _ _)) ?_
    exact Nat.floor_le hNt0
  have hNt_le : (N : ℝ) * t ≤ (k₀ : ℝ) + 1 := by
    by_cases hfl : ⌊(N : ℝ) * t⌋₊ ≤ N - 1
    · have hk₀_eq : k₀ = ⌊(N : ℝ) * t⌋₊ := min_eq_left hfl
      rw [hk₀_eq]
      exact (Nat.lt_floor_add_one _).le
    · push Not at hfl
      have hk₀_eq : k₀ = N - 1 := min_eq_right (by omega)
      have hsucc : ((k₀ + 1 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (by omega : k₀ + 1 = N)
      push_cast at hsucc
      linarith [hNtN]
  let i₀ : Fin (N + 1) := ⟨k₀, by omega⟩
  let i₁ : Fin (N + 1) := ⟨k₀ + 1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hother : ∀ j : Fin (N + 1),
      j ≠ i₀ → j ≠ i₁ → hat1D ((N : ℝ) * t - (j : ℕ)) = 0 := by
    intro j hj0 hj1
    have hjv0 : j.val ≠ k₀ := fun h ↦ hj0 (Fin.ext h)
    have hjv1 : j.val ≠ k₀ + 1 := fun h ↦ hj1 (Fin.ext h)
    apply hat1D_eq_zero_of_one_le_abs
    rw [le_abs]
    rcases lt_or_gt_of_ne hjv0 with hlt | hgt
    · left
      have hle : ((j.val + 1 : ℕ) : ℝ) ≤ k₀ := by exact_mod_cast (by omega : j.val + 1 ≤ k₀)
      rw [Nat.cast_succ] at hle
      linarith
    · right
      have hj_ge_nat : k₀ + 2 ≤ j.val := by omega
      have hj_ge : (k₀ : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by
        have hcast : ((k₀ + 2 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj_ge_nat
        simpa [Nat.cast_add, Nat.cast_two] using hcast
      linarith
  rw [Finset.sum_eq_add_of_mem i₀ i₁ (Finset.mem_univ i₀) (Finset.mem_univ i₁) hi_ne
    (fun j _ hj ↦ hother j hj.1 hj.2)]
  have hi₀ : ((i₀ : ℕ) : ℝ) = (k₀ : ℝ) := rfl
  have hi₁ : ((i₁ : ℕ) : ℝ) = (k₀ : ℝ) + 1 := by
    change ((k₀ + 1 : ℕ) : ℝ) = (k₀ : ℝ) + 1
    push_cast
    ring
  have d0 : 0 ≤ (N : ℝ) * t - (i₀ : ℕ) := sub_nonneg.mpr hk₀_le
  have d1 : (N : ℝ) * t - (i₀ : ℕ) ≤ 1 := by
    rw [hi₀]
    linarith
  have e0 : -1 ≤ (N : ℝ) * t - (i₁ : ℕ) := by
    rw [hi₁]
    linarith
  have e1 : (N : ℝ) * t - (i₁ : ℕ) ≤ 0 := by
    rw [hi₁]
    exact sub_nonpos.mpr hNt_le
  rw [hat1D_eq_one_sub_abs (abs_le.mpr ⟨by linarith, d1⟩), abs_of_nonneg d0,
    hat1D_eq_one_sub_abs (abs_le.mpr ⟨e0, by linarith⟩), abs_of_nonpos e1]
  rw [hi₀, hi₁]
  ring

private noncomputable def gridPt {d : ℕ} (N : ℕ) (m : Fin d → Fin (N + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ ((m j : ℕ) : ℝ) / (N : ℝ))

@[simp]
private lemma gridPt_apply {d : ℕ} (N : ℕ) (m : Fin d → Fin (N + 1)) (j : Fin d) :
    gridPt N m j = ((m j : ℕ) : ℝ) / (N : ℝ) := rfl

private lemma gridPt_mem_unitCube {d N : ℕ} (hN : 1 ≤ N) (m : Fin d → Fin (N + 1)) :
    gridPt N m ∈ NeuralNetwork.unitCube d := fun j ↦ by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
    (div_le_one hNpos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (m j).isLt)⟩

private def hatBasis {d : ℕ} (N : ℕ) (m : Fin d → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, hat1D ((N : ℝ) * x j - (m j : ℕ))

private lemma continuous_hatBasis {d : ℕ} (N : ℕ) (m : Fin d → Fin (N + 1)) :
    Continuous (hatBasis N m) := by
  unfold hatBasis
  refine continuous_finset_prod' Finset.univ fun j _ ↦ ?_
  exact continuous_hat1D.comp (by fun_prop)

private lemma hatBasis_nonneg {d : ℕ} (N : ℕ) (m : Fin d → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ hatBasis N m x :=
  Finset.prod_nonneg fun _ _ ↦ hat1D_nonneg _

private lemma sum_hatBasis_eq_one {d N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ NeuralNetwork.unitCube d) :
    ∑ m : Fin d → Fin (N + 1), hatBasis N m x = 1 := by
  simp only [hatBasis]
  rw [← Fintype.prod_sum (fun (j : Fin d) (k : Fin (N + 1)) ↦
    hat1D ((N : ℝ) * x j - (k : ℕ)))]
  exact Finset.prod_eq_one fun j _ ↦ sum_fin_hat1D_eq_one hN (hx j)

private lemma norm_sub_gridPt_le_of_hatBasis_ne_zero {d N : ℕ} (hN : 1 ≤ N)
    {m : Fin d → Fin (N + 1)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : hatBasis N m x ≠ 0) :
    ‖x - gridPt N m‖ ≤ Real.sqrt (d : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcoord : ∀ j : Fin d, |x j - gridPt N m j| ≤ 1 / (N : ℝ) := fun j ↦ by
    have hj_ne : hat1D ((N : ℝ) * x j - (m j : ℕ)) ≠ 0 := fun hj0 ↦
      hm (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
    have habs : |(N : ℝ) * x j - (m j : ℕ)| < 1 := by
      by_contra hle
      push Not at hle
      exact hj_ne (hat1D_eq_zero_of_one_le_abs hle)
    have heq : (N : ℝ) * x j - (m j : ℕ) = (N : ℝ) * (x j - gridPt N m j) := by
      rw [gridPt_apply]
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hNne]
    rw [heq, abs_mul, abs_of_pos hNpos, mul_comm] at habs
    exact le_of_lt ((lt_div_iff₀ hNpos).mpr habs)
  have hsq : ‖x - gridPt N m‖ ^ 2 ≤ (d : ℝ) / ((N : ℝ) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin d, ‖(x - gridPt N m) j‖ ^ 2
        ≤ ∑ _j : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = (d : ℝ) / ((N : ℝ) ^ 2) := by simp; ring
  calc ‖x - gridPt N m‖
      = Real.sqrt (‖x - gridPt N m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((d : ℝ) / ((N : ℝ) ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d : ℝ) / (N : ℝ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le]

private noncomputable def quantizedHatTaylor (d s N : ℕ) (δ : ℝ)
    (q : (Fin d → Fin (N + 1)) → (Σ k : Fin (s + 1), Fin k.val → Fin d) → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin d → Fin (N + 1),
    hatBasis N m x *
      ∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
        ((q m α : ℝ) * δ) *
          ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))

private lemma continuous_quantizedHatTaylor (d s N : ℕ) (δ : ℝ)
    (q : (Fin d → Fin (N + 1)) → (Σ k : Fin (s + 1), Fin k.val → Fin d) → ℤ) :
    Continuous (quantizedHatTaylor d s N δ q) := by
  unfold quantizedHatTaylor
  refine continuous_finset_sum' Finset.univ fun m _ ↦ (continuous_hatBasis N m).mul ?_
  refine continuous_finset_sum' Finset.univ fun α _ ↦ continuous_const.mul ?_
  refine continuous_finset_prod' Finset.univ fun r _ ↦ ?_
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x (α.2 r)) :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (α.2 r)
  exact hcoord.sub continuous_const

private noncomputable def exactTaylorCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s N : ℕ) (m : Fin d → Fin (N + 1))
    (α : Σ k : Fin (s + 1), Fin k.val → Fin d) : ℝ :=
  (α.1.val.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ α.1.val f (gridPt N m)
      (fun r ↦ EuclideanSpace.single (α.2 r) (1 : ℝ))

private lemma abs_exactTaylorCoeff_le {d : ℕ} {lam B₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : NeuralNetwork.InHolderClass d lam B₀ f)
    {N : ℕ} (hN : 1 ≤ N) (m : Fin d → Fin (N + 1))
    (α : Σ k : Fin (⌊lam⌋₊ + 1), Fin k.val → Fin d) :
    |exactTaylorCoeff f ⌊lam⌋₊ N m α| ≤ B₀ := by
  dsimp [exactTaylorCoeff]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hfac : ((α.1.val.factorial : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  have hderiv := hf.toCoord.2.1 α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
    (gridPt N m) (gridPt_mem_unitCube hN m)
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans hderiv
  calc ((α.1.val.factorial : ℕ) : ℝ)⁻¹ *
          |iteratedFDeriv ℝ α.1.val f (gridPt N m)
            (fun r ↦ EuclideanSpace.single (α.2 r) (1 : ℝ))|
      ≤ 1 * B₀ := mul_le_mul hfac hderiv (abs_nonneg _) zero_le_one
    _ = B₀ := one_mul B₀

private lemma exactTaylorSum_eq {d s N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin d → Fin (N + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
        exactTaylorCoeff f s N m α *
          ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))) =
      ∑ k ∈ Finset.range (s + 1),
        (k.factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ k f (gridPt N m) (fun _ ↦ x - gridPt N m) := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let A := iteratedFDeriv ℝ k.val f (gridPt N m)
  let u := x - gridPt N m
  have hu : (fun _ : Fin k.val ↦ u) =
      fun r : Fin k.val ↦ ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun _ ↦ by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
  have hA : A (fun _ ↦ u) = ∑ σ : Fin k.val → Fin d,
      (∏ r : Fin k.val, u (σ r)) * A (fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ)) := by
    conv_lhs => rw [hu]
    change A.toMultilinearMap
      (fun _ : Fin k.val ↦ ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ)) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    simp [smul_eq_mul]
  rw [hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp [exactTaylorCoeff, A, u]
  ring

private lemma abs_quantizedHatTaylor_sub_le {d N : ℕ} (hN : 1 ≤ N)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : NeuralNetwork.InHolderClass d lam B₀ f)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ NeuralNetwork.unitCube d) :
    let s : ℕ := ⌊lam⌋₊
    let M : ℕ := Fintype.card (Σ k : Fin (s + 1), Fin k.val → Fin d)
    let q : (Fin d → Fin (N + 1)) → (Σ k : Fin (s + 1), Fin k.val → Fin d) → ℤ :=
      fun m α ↦ ⌊exactTaylorCoeff f s N m α / δ⌋
    |quantizedHatTaylor d s N δ q x - f x| ≤
      (M : ℝ) * δ + B₀ * (d : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) := by
  intro s M q
  have hpou : ∑ m : Fin d → Fin (N + 1), hatBasis N m x = 1 :=
    sum_hatBasis_eq_one hN hx
  have hfx_sum : f x = ∑ m : Fin d → Fin (N + 1), hatBasis N m x * f x := by
    rw [← Finset.sum_mul, hpou, one_mul]
  dsimp only [quantizedHatTaylor]
  rw [hfx_sum, ← Finset.sum_sub_distrib]
  set errQ : ℝ := (M : ℝ) * δ
  set errT : ℝ := B₀ * (d : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam)
  have hterm : ∀ m : Fin d → Fin (N + 1),
      |hatBasis N m x *
          (∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
            ((q m α : ℝ) * δ) *
              ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))) -
          hatBasis N m x * f x| ≤
        hatBasis N m x * (errQ + errT) := by
    intro m
    rw [← mul_sub, abs_mul, abs_of_nonneg (hatBasis_nonneg N m x)]
    by_cases hm : hatBasis N m x = 0
    · rw [hm, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (hatBasis_nonneg N m x)
      let Pq : ℝ := ∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
        ((q m α : ℝ) * δ) * ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))
      let Pe : ℝ := ∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
        exactTaylorCoeff f s N m α * ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))
      have hPq_Pe : |Pq - Pe| ≤ errQ := by
        dsimp only [Pq, Pe]
        rw [← Finset.sum_sub_distrib]
        calc |∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
                (((q m α : ℝ) * δ) * ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r)) -
                  exactTaylorCoeff f s N m α *
                    ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r)))|
            ≤ ∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
                |(((q m α : ℝ) * δ) - exactTaylorCoeff f s N m α) *
                  ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              ring_nf
          _ ≤ ∑ _α : (Σ k : Fin (s + 1), Fin k.val → Fin d), δ := by
              refine Finset.sum_le_sum fun α _ ↦ ?_
              rw [abs_mul, Finset.abs_prod]
              have hq_err : |(q m α : ℝ) * δ - exactTaylorCoeff f s N m α| ≤ δ := by
                have hfl1 : (q m α : ℝ) ≤ exactTaylorCoeff f s N m α / δ := Int.floor_le _
                have hfl2 : exactTaylorCoeff f s N m α / δ < (q m α : ℝ) + 1 :=
                  Int.lt_floor_add_one _
                rw [le_div_iff₀ hδ] at hfl1
                rw [div_lt_iff₀ hδ] at hfl2
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              have hprod_le : (∏ r : Fin α.1.val, |x (α.2 r) - gridPt N m (α.2 r)|) ≤ 1 := by
                have hle1 : ∏ r : Fin α.1.val, |x (α.2 r) - gridPt N m (α.2 r)| ≤
                    ∏ _r : Fin α.1.val, (1 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
                  have hxr := hx (α.2 r)
                  have hgr := gridPt_mem_unitCube hN m (α.2 r)
                  exact abs_le.mpr ⟨by linarith [hxr.1, hgr.2], by linarith [hxr.2, hgr.1]⟩
                simpa using hle1
              calc |(q m α : ℝ) * δ - exactTaylorCoeff f s N m α| *
                      ∏ r : Fin α.1.val, |x (α.2 r) - gridPt N m (α.2 r)|
                  ≤ δ * 1 := mul_le_mul hq_err hprod_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                      hδ.le
                _ = δ := mul_one δ
          _ = errQ := by simp [errQ, M]
      have hPe_f : |Pe - f x| ≤ errT := by
        dsimp only [Pe]
        rw [exactTaylorSum_eq, abs_sub_comm]
        have hrem := NeuralNetwork.taylor_remainder_holder hlam hB₀.le hf
          (gridPt_mem_unitCube hN m) hx
        have hrpow : ‖x - gridPt N m‖ ^ lam ≤ (d : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          calc ‖x - gridPt N m‖ ^ lam
              ≤ (Real.sqrt (d : ℝ) / (N : ℝ)) ^ lam :=
                Real.rpow_le_rpow (norm_nonneg _)
                  (norm_sub_gridPt_le_of_hatBasis_ne_zero hN hm) hlam.le
            _ = (Real.sqrt (d : ℝ)) ^ lam / (N : ℝ) ^ lam :=
                Real.div_rpow (Real.sqrt_nonneg _) hNpos.le lam
            _ = (d : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d), div_eq_mul_inv,
                  ← Real.rpow_neg hNpos.le]
                ring_nf
        have hfac1 : (s.factorial : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos s)
        calc |f x - ∑ k ∈ Finset.range (s + 1),
                (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f (gridPt N m) (fun _ ↦ x - gridPt N m)|
            ≤ (s.factorial : ℝ)⁻¹ * B₀ * ‖x - gridPt N m‖ ^ lam := hrem
          _ ≤ 1 * B₀ * ((d : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfac1 hB₀.le) hrpow
                (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
          _ = errT := by ring
      exact (abs_sub_le Pq Pe (f x)).trans (add_le_add hPq_Pe hPe_f)
  calc |∑ m : Fin d → Fin (N + 1),
          (hatBasis N m x *
              (∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
                ((q m α : ℝ) * δ) *
                  ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))) -
            hatBasis N m x * f x)|
      ≤ ∑ m : Fin d → Fin (N + 1),
          |hatBasis N m x *
              (∑ α : (Σ k : Fin (s + 1), Fin k.val → Fin d),
                ((q m α : ℝ) * δ) *
                  ∏ r : Fin α.1.val, (x (α.2 r) - gridPt N m (α.2 r))) -
            hatBasis N m x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin d → Fin (N + 1), hatBasis N m x * (errQ + errT) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = errQ + errT := by rw [← Finset.sum_mul, hpou, one_mul]

private lemma one_le_enat_toNat {x : ℕ∞} {k : ℕ} (h1 : 1 ≤ x) (hk : x ≤ k) :
    (1 : ℝ) ≤ (x.toNat : ℝ) := by
  have hne : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hk
  exact_mod_cast ENat.toNat_le_toNat h1 hne

/-- Restrict a function `g : EuclideanSpace ℝ (Fin d) → ℝ` that is continuous on a compact subset
`𝓩` to an element of `BoundedContinuousFunction 𝓩 ℝ`. -/
noncomputable def restrictToCompactBCF {d : ℕ} {𝓩 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝓩 : IsCompact 𝓩) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ContinuousOn g 𝓩) : BoundedContinuousFunction 𝓩 ℝ :=
  let _ : CompactSpace 𝓩 := isCompact_iff_compactSpace.mp h𝓩
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z : 𝓩 ↦ g z, continuousOn_iff_continuous_domRestrict.mp hg⟩

@[simp]
lemma restrictToCompactBCF_apply {d : ℕ} {𝓩 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝓩 : IsCompact 𝓩) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ContinuousOn g 𝓩) (z : 𝓩) :
    restrictToCompactBCF h𝓩 g hg z = g z.1 := rfl

private lemma exists_finset_cover_unitBall_inHolderClass {d : ℕ} (hd : 1 ≤ d)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀)
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) (r : ℝ≥0) (hr : 0 < r) :
    let s : ℕ := ⌊lam⌋₊
    let M : ℕ := Fintype.card (Σ k : Fin (s + 1), Fin k.val → Fin d)
    let N : ℕ := Nat.ceil ((2 * B₀ * (d : ℝ) ^ (lam / 2) / (r : ℝ)) ^ (1 / lam)) + 1
    let K : ℕ := Nat.ceil (2 * (M : ℝ) * B₀ / (r : ℝ)) + 1
    let ℱ : Set (BoundedContinuousFunction 𝓩 ℝ) :=
      {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        NeuralNetwork.InHolderClass d lam B₀ f ∧ ∀ z : 𝓩, g z = f z}
    ∃ C : Finset (BoundedContinuousFunction 𝓩 ℝ),
      C.card ≤ (2 * K + 1) ^ ((N + 1) ^ d * M) ∧
      Metric.IsCover r ℱ (C : Set (BoundedContinuousFunction 𝓩 ℝ)) := by
  classical
  intro s M N K ℱ
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr
  have hM_pos : 0 < M := by
    rw [Fintype.card_pos_iff]
    exact ⟨⟨⟨0, Nat.zero_lt_succ s⟩, Fin.elim0⟩⟩
  have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hN_ge : 1 ≤ N := Nat.le_add_left 1 _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let δ : ℝ := (r : ℝ) / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let I : Type := (Fin d → Fin (N + 1)) × (Σ k : Fin (s + 1), Fin k.val → Fin d)
  let box : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hbox_card : box.card = 2 * K + 1 := by
    simp [box, Int.card_Icc]
    omega
  let QFin : Finset (I → ℤ) := Fintype.piFinset fun _ : I ↦ box
  have hQFin_card : QFin.card = (2 * K + 1) ^ ((N + 1) ^ d * M) := by
    rw [Fintype.card_piFinset, Finset.prod_const, hbox_card, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let toBCF : (I → ℤ) → BoundedContinuousFunction 𝓩 ℝ := fun q ↦
    restrictToCompactBCF h𝓩
      (quantizedHatTaylor d s N δ (fun m α ↦ q (m, α)))
      (continuous_quantizedHatTaylor d s N δ (fun m α ↦ q (m, α))).continuousOn
  let C : Finset (BoundedContinuousFunction 𝓩 ℝ) := QFin.image toBCF
  refine ⟨C, ?_, ?_⟩
  · exact Finset.card_image_le.trans_eq hQFin_card
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro g hg
    obtain ⟨f, hf, hgf⟩ := hg
    let q : I → ℤ := fun p ↦ ⌊exactTaylorCoeff f s N p.1 p.2 / δ⌋
    have hq_mem : q ∈ QFin := by
      rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_Icc]
      have habs : |exactTaylorCoeff f s N p.1 p.2| ≤ B₀ :=
        abs_exactTaylorCoeff_le hf hN_ge p.1 p.2
      have hdiv_le : |exactTaylorCoeff f s N p.1 p.2 / δ| ≤ K := by
        rw [abs_div, abs_of_pos hδ_pos]
        have h1 : |exactTaylorCoeff f s N p.1 p.2| / δ ≤ 2 * (M : ℝ) * B₀ / (r : ℝ) := by
          dsimp [δ]
          rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hr_pos]
          calc |exactTaylorCoeff f s N p.1 p.2| * (2 * (M : ℝ))
              ≤ B₀ * (2 * (M : ℝ)) := mul_le_mul_of_nonneg_right habs (by positivity)
            _ = 2 * (M : ℝ) * B₀ := by ring
        have h2 : 2 * (M : ℝ) * B₀ / (r : ℝ) ≤ K := by
          dsimp [K]
          exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        exact h1.trans h2
      have hle_K : (q p : ℝ) ≤ (K : ℝ) :=
        (Int.floor_le _).trans (le_trans (le_abs_self _) hdiv_le)
      have hge_K_int : -(K : ℤ) ≤ q p := by
        have hlt : -(K : ℝ) - 1 < (q p : ℝ) := by
          have h1 : -(K : ℝ) ≤ exactTaylorCoeff f s N p.1 p.2 / δ :=
            neg_le_of_abs_le hdiv_le
          linarith [Int.lt_floor_add_one (exactTaylorCoeff f s N p.1 p.2 / δ)]
        have hlt_int : -(K : ℤ) - 1 < q p := by exact_mod_cast hlt
        omega
      exact ⟨hge_K_int, by exact_mod_cast hle_K⟩
    refine Set.mem_iUnion.mpr ⟨toBCF q, Set.mem_iUnion.mpr
      ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem toBCF hq_mem), ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm, BoundedContinuousFunction.norm_le hr_pos.le]
    intro z
    rw [sub_apply, hgf z, restrictToCompactBCF_apply, Real.norm_eq_abs,
      abs_sub_comm]
    have herr := abs_quantizedHatTaylor_sub_le hN_ge hlam hB₀ hf hδ_pos (h𝓩_sub z.2)
    have hq_err : (M : ℝ) * δ ≤ (r : ℝ) / 2 := by
      dsimp [δ]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_real_pos
      field_simp [hMne]
      rfl
    have ht_err : B₀ * (d : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) ≤ (r : ℝ) / 2 := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hbase_pos : 0 < 2 * B₀ * (d : ℝ) ^ (lam / 2) / (r : ℝ) := by positivity
      have hN_pow : (2 * B₀ * (d : ℝ) ^ (lam / 2) / (r : ℝ)) ^ (1 / lam) ≤ (N : ℝ) := by
        dsimp [N]
        exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hN_lam : 2 * B₀ * (d : ℝ) ^ (lam / 2) / (r : ℝ) ≤ (N : ℝ) ^ lam := by
        calc 2 * B₀ * (d : ℝ) ^ (lam / 2) / (r : ℝ)
            = ((2 * B₀ * (d : ℝ) ^ (lam / 2) / (r : ℝ)) ^ (1 / lam)) ^ lam := by
              rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hlam.ne', Real.rpow_one]
          _ ≤ (N : ℝ) ^ lam := Real.rpow_le_rpow (by positivity) hN_pow hlam.le
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      rw [div_le_iff₀ hr_pos] at hN_lam
      linarith
    exact herr.trans (by linarith)

/-- Total boundedness in `BoundedContinuousFunction 𝓩 ℝ` of the ball of
`NeuralNetwork.InHolderClass d lam B₀` restricted to any compact subset
`𝓩 ⊆ NeuralNetwork.unitCube d`. -/
theorem totallyBounded_unitBall_inHolderClass {d : ℕ} (hd : 1 ≤ d)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀)
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) :
    TotallyBounded
      {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        NeuralNetwork.InHolderClass d lam B₀ f ∧ ∀ z : 𝓩, g z = f z} := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let r : ℝ≥0 := Real.toNNReal (ε / 2)
  have hr_pos : 0 < r := Real.toNNReal_pos.mpr (half_pos hε)
  have hr_coe : (r : ℝ) = ε / 2 := Real.coe_toNNReal _ (half_pos hε).le
  obtain ⟨C, _, hcov⟩ :=
    exists_finset_cover_unitBall_inHolderClass hd hlam hB₀ h𝓩 h𝓩_sub r hr_pos
  refine ⟨C, C.finite_toSet, ?_⟩
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcov
  refine hcov.trans (Set.iUnion₂_mono fun c _ ↦ ?_)
  rw [hr_coe]
  exact Metric.closedBall_subset_ball (half_lt_self hε)

/-- Cucker--Smale $L_\infty$ log covering number bound for the Hölder ball
`NeuralNetwork.InHolderClass d lam B₀` on any compact subset `𝓩 ⊆ NeuralNetwork.unitCube d`:
`Metric.coveringNumber ε ℱ ≠ ⊤` and
`Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * ε ^ (-d / lam) * Real.log (2 / ε)`
for all `0 < ε ≤ 1`. -/
theorem log_coveringNumber_unitBall_inHolderClass_le {d : ℕ} (hd : 1 ≤ d)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀)
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) :
    ∃ k_N > 0, ∀ {ε : ℝ≥0}, 0 < ε → (ε : ℝ) ≤ 1 →
      let ℱ : Set (BoundedContinuousFunction 𝓩 ℝ) :=
        {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
          NeuralNetwork.InHolderClass d lam B₀ f ∧ ∀ z : 𝓩, g z = f z}
      Metric.coveringNumber ε ℱ ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤
          k_N * (ε : ℝ) ^ (-(d : ℝ) / lam) * Real.log (2 / (ε : ℝ)) := by
  let s : ℕ := ⌊lam⌋₊
  let M : ℕ := Fintype.card (Σ k : Fin (s + 1), Fin k.val → Fin d)
  have hM_pos : 0 < M := by
    rw [Fintype.card_pos_iff]
    exact ⟨⟨⟨0, Nat.zero_lt_succ s⟩, Fin.elim0⟩⟩
  have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let A : ℝ := (4 * B₀ * (d : ℝ) ^ (lam / 2)) ^ (1 / lam)
  have hA_pos : 0 < A := by positivity
  let C_grid : ℝ := (A + 3) ^ d
  have hC_grid_pos : 0 < C_grid := by positivity
  let B_coef : ℝ := max 2 (8 * (M : ℝ) * B₀ + 5)
  have hB_coef_ge : 2 ≤ B_coef := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_half : (1 : ℝ) ≤ B_coef / 2 := by linarith
  let C_log : ℝ := Real.log (B_coef / 2) / Real.log 2 + 1
  have hC_log_pos : 0 < C_log := by
    have h1 : 0 ≤ Real.log (B_coef / 2) := Real.log_nonneg h1_le_half
    positivity
  let k_N : ℝ := C_grid * (M : ℝ) * C_log
  have hk_N_pos : 0 < k_N := by positivity
  refine ⟨k_N, hk_N_pos, fun {ε} hε_pos hε_le1 ↦ ?_⟩
  have hε : (0 : ℝ) < (ε : ℝ) := hε_pos
  intro ℱ
  by_cases hℱ_empty : ℱ = ∅
  · rw [hℱ_empty, Metric.coveringNumber_empty]
    refine ⟨ENat.zero_ne_top, ?_⟩
    simp only [ENat.toNat_zero, CharP.cast_eq_zero, Real.log_zero]
    have hlog_ge : Real.log 2 ≤ Real.log (2 / (ε : ℝ)) :=
      Real.log_le_log (by norm_num) (le_div_iff₀ hε |>.mpr (by linarith))
    have hlog_nn : 0 ≤ Real.log (2 / (ε : ℝ)) := hlog2_pos.le.trans hlog_ge
    positivity
  · have hℱ_ne : ℱ.Nonempty := Set.nonempty_iff_ne_empty.mpr hℱ_empty
    obtain ⟨C, hC_card, hcov⟩ := exists_finset_cover_unitBall_inHolderClass
      hd hlam hB₀ h𝓩 h𝓩_sub (ε / 2) (half_pos hε_pos)
    let N : ℕ :=
      Nat.ceil ((2 * B₀ * (d : ℝ) ^ (lam / 2) / ((ε / 2 : ℝ≥0) : ℝ)) ^ (1 / lam)) + 1
    let K : ℕ := Nat.ceil (2 * (M : ℝ) * B₀ / ((ε / 2 : ℝ≥0) : ℝ)) + 1
    have hcov_num : Metric.coveringNumber ε ℱ ≤ ((2 * K + 1) ^ ((N + 1) ^ d * M) : ℕ) := by
      calc Metric.coveringNumber ε ℱ
          = Metric.coveringNumber (2 * (ε / 2)) ℱ := by rw [mul_div_cancel₀ _ two_ne_zero]
        _ ≤ Metric.externalCoveringNumber (ε / 2) ℱ :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) ℱ
        _ ≤ (C : Set (BoundedContinuousFunction 𝓩 ℝ)).encard :=
            hcov.externalCoveringNumber_le_encard
        _ = C.card := Set.encard_coe_eq_coe_finsetCard C
        _ ≤ ((2 * K + 1) ^ ((N + 1) ^ d * M) : ℕ) := Nat.cast_le.mpr hC_card
    have hne_top : Metric.coveringNumber ε ℱ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov_num
    refine ⟨hne_top, ?_⟩
    have hcov_pos : 0 < ((Metric.coveringNumber ε ℱ).toNat : ℝ) := by
      have h1 : (1 : ℕ∞) ≤ Metric.coveringNumber ε ℱ :=
        Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr hℱ_ne)
      have h1_real := one_le_enat_toNat h1 hcov_num
      linarith
    have htoReal : ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤
        ((2 * K + 1 : ℕ) : ℝ) ^ ((N + 1) ^ d * M) := by
      exact_mod_cast ENat.toNat_le_of_le_natCast hcov_num
    have hN_bound : ((N + 1 : ℕ) : ℝ) ^ d ≤ C_grid * (ε : ℝ) ^ (-(d : ℝ) / lam) := by
      have harg_eq : 2 * B₀ * (d : ℝ) ^ (lam / 2) / ((ε / 2 : ℝ≥0) : ℝ) =
          4 * B₀ * (d : ℝ) ^ (lam / 2) / (ε : ℝ) := by
        push_cast
        ring
      have hpow_le : (4 * B₀ * (d : ℝ) ^ (lam / 2) / (ε : ℝ)) ^ (1 / lam) ≤
          A * (ε : ℝ) ^ (-(1 : ℝ) / lam) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le),
          Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
        simp [A, neg_div]
      have h1_le : (1 : ℝ) ≤ (ε : ℝ) ^ (-(1 : ℝ) / lam) := by
        rw [neg_div, Real.rpow_neg hε.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos hε _) |>.mpr
          (Real.rpow_le_one hε.le hε_le1 (by positivity))
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (A + 3) * (ε : ℝ) ^ (-(1 : ℝ) / lam) := by
        have hceil :
            (Nat.ceil ((2 * B₀ * (d : ℝ) ^ (lam / 2) / ((ε / 2 : ℝ≥0) : ℝ)) ^ (1 / lam)) : ℝ) ≤
              (4 * B₀ * (d : ℝ) ^ (lam / 2) / (ε : ℝ)) ^ (1 / lam) + 1 := by
          rw [harg_eq]
          exact (Nat.ceil_lt_add_one (by positivity)).le
        have hcast : ((N + 1 : ℕ) : ℝ) =
            (Nat.ceil ((2 * B₀ * (d : ℝ) ^ (lam / 2) / ((ε / 2 : ℝ≥0) : ℝ)) ^ (1 / lam)) : ℝ) +
              2 := by
          dsimp [N]
          push_cast
          ring
        rw [hcast, add_mul]
        linarith
      calc ((N + 1 : ℕ) : ℝ) ^ d
          ≤ ((A + 3) * (ε : ℝ) ^ (-(1 : ℝ) / lam)) ^ d :=
            pow_le_pow_left₀ (by positivity) hN1_le d
        _ = (A + 3) ^ d * ((ε : ℝ) ^ (-(1 : ℝ) / lam)) ^ d := mul_pow _ _ _
        _ = C_grid * (ε : ℝ) ^ (-(d : ℝ) / lam) := by
            rw [← Real.rpow_natCast ((ε : ℝ) ^ (-(1 : ℝ) / lam)) d,
              ← Real.rpow_mul hε.le]
            dsimp [C_grid]
            ring_nf
    have hK_bound : ((2 * K + 1 : ℕ) : ℝ) ≤ B_coef / (ε : ℝ) := by
      have harg_eq : 2 * (M : ℝ) * B₀ / ((ε / 2 : ℝ≥0) : ℝ) =
          4 * (M : ℝ) * B₀ / (ε : ℝ) := by
        push_cast
        ring
      have hceil : (Nat.ceil (2 * (M : ℝ) * B₀ / ((ε / 2 : ℝ≥0) : ℝ)) : ℝ) ≤
          4 * (M : ℝ) * B₀ / (ε : ℝ) + 1 := by
        rw [harg_eq]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      have hcast : ((2 * K + 1 : ℕ) : ℝ) =
          2 * (Nat.ceil (2 * (M : ℝ) * B₀ / ((ε / 2 : ℝ≥0) : ℝ)) : ℝ) + 3 := by
        dsimp [K]
        push_cast
        ring
      rw [hcast]
      have h5_le : (5 : ℝ) ≤ 5 / (ε : ℝ) :=
        le_div_iff₀ hε |>.mpr
          (by simpa using mul_le_mul_of_nonneg_left hε_le1 (by norm_num : (0 : ℝ) ≤ 5))
      have hnum_le : 8 * (M : ℝ) * B₀ + 5 ≤ B_coef := le_max_right _ _
      calc 2 * (Nat.ceil (2 * (M : ℝ) * B₀ / ((ε / 2 : ℝ≥0) : ℝ)) : ℝ) + 3
          ≤ 2 * (4 * (M : ℝ) * B₀ / (ε : ℝ) + 1) + 3 := by linarith
        _ = 8 * (M : ℝ) * B₀ / (ε : ℝ) + 5 := by ring
        _ ≤ 8 * (M : ℝ) * B₀ / (ε : ℝ) + 5 / (ε : ℝ) := by linarith
        _ = (8 * (M : ℝ) * B₀ + 5) / (ε : ℝ) := by ring
        _ ≤ B_coef / (ε : ℝ) := div_le_div_of_nonneg_right hnum_le hε.le
    have h2K1_ge : (1 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * K + 1)
    have hlogK_le : Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ C_log * Real.log (2 / (ε : ℝ)) := by
      have h1 : Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ Real.log (B_coef / (ε : ℝ)) :=
        Real.log_le_log (by linarith) hK_bound
      have hprod : B_coef / (ε : ℝ) = (B_coef / 2) * (2 / (ε : ℝ)) := by ring
      have h2_le : 2 ≤ 2 / (ε : ℝ) := le_div_iff₀ hε |>.mpr (by linarith)
      have hlog_ge : Real.log 2 ≤ Real.log (2 / (ε : ℝ)) := Real.log_le_log (by norm_num) h2_le
      have hlog_half :
          Real.log (B_coef / 2) ≤
            (Real.log (B_coef / 2) / Real.log 2) * Real.log (2 / (ε : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlog_ge (Real.log_nonneg h1_le_half)
      rw [hprod, Real.log_mul (by linarith) (by positivity)] at h1
      calc Real.log ((2 * K + 1 : ℕ) : ℝ)
          ≤ Real.log (B_coef / 2) + Real.log (2 / (ε : ℝ)) := h1
        _ ≤ (Real.log (B_coef / 2) / Real.log 2) * Real.log (2 / (ε : ℝ)) +
              Real.log (2 / (ε : ℝ)) := by linarith
        _ = C_log * Real.log (2 / (ε : ℝ)) := by dsimp [C_log]; ring
    calc Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ)
        ≤ Real.log (((2 * K + 1 : ℕ) : ℝ) ^ ((N + 1) ^ d * M)) :=
          Real.log_le_log hcov_pos htoReal
      _ = ((N + 1 : ℕ) : ℝ) ^ d * (M : ℝ) * Real.log ((2 * K + 1 : ℕ) : ℝ) := by
          rw [Real.log_pow]
          push_cast
          ring
      _ ≤ (C_grid * (ε : ℝ) ^ (-(d : ℝ) / lam)) * (M : ℝ) * (C_log * Real.log (2 / (ε : ℝ))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hN_bound hM_real_pos.le)
            hlogK_le (Real.log_nonneg h2K1_ge) (by positivity)
      _ = k_N * (ε : ℝ) ^ (-(d : ℝ) / lam) * Real.log (2 / (ε : ℝ)) := by
          dsimp [k_N]
          ring

/-- Pure polynomial $L_\infty$ log covering number bound for `NeuralNetwork.InHolderClass d lam B₀`
on any compact subset `𝓩 ⊆ NeuralNetwork.unitCube d`: for every `b > d / lam`, there exists
`k_N > 0` such that `Metric.coveringNumber ε ℱ ≠ ⊤` and
`Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * ε ^ (-b)` for all `0 < ε ≤ 1`. -/
theorem log_coveringNumber_unitBall_inHolderClass_pow_le {d : ℕ} (hd : 1 ≤ d)
    {lam B₀ b : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀) (hb : (d : ℝ) / lam < b)
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) :
    ∃ k_N > 0, ∀ {ε : ℝ≥0}, 0 < ε → (ε : ℝ) ≤ 1 →
      let ℱ : Set (BoundedContinuousFunction 𝓩 ℝ) :=
        {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
          NeuralNetwork.InHolderClass d lam B₀ f ∧ ∀ z : 𝓩, g z = f z}
      Metric.coveringNumber ε ℱ ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * (ε : ℝ) ^ (-b) := by
  obtain ⟨k₀, hk₀_pos, hlog⟩ :=
    log_coveringNumber_unitBall_inHolderClass_le hd hlam hB₀ h𝓩 h𝓩_sub
  let η : ℝ := b - (d : ℝ) / lam
  have hη_pos : 0 < η := sub_pos.mpr hb
  let k_N : ℝ := k₀ * η⁻¹ * (2 : ℝ) ^ η
  have hk_N_pos : 0 < k_N := by positivity
  refine ⟨k_N, hk_N_pos, fun {ε} hε_pos hε_le1 ↦ ?_⟩
  have hε : (0 : ℝ) < (ε : ℝ) := hε_pos
  obtain ⟨hne_top, hlog_bd⟩ := hlog hε_pos hε_le1
  refine ⟨hne_top, ?_⟩
  have hlog_u : Real.log (2 / (ε : ℝ)) ≤ η⁻¹ * (2 : ℝ) ^ η * (ε : ℝ) ^ (-η) := by
    have hu_pos : 0 < 2 / (ε : ℝ) := by positivity
    have hpow_log : η * Real.log (2 / (ε : ℝ)) = Real.log ((2 / (ε : ℝ)) ^ η) := by
      rw [Real.log_rpow hu_pos, mul_comm]
    have hle_sub : Real.log ((2 / (ε : ℝ)) ^ η) ≤ (2 / (ε : ℝ)) ^ η :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith)
    have hdiv : Real.log (2 / (ε : ℝ)) ≤ η⁻¹ * (2 / (ε : ℝ)) ^ η := by
      rw [← hpow_log] at hle_sub
      exact (le_inv_mul_iff₀ hη_pos).mpr hle_sub
    have hrpow_eq : (2 / (ε : ℝ)) ^ η = (2 : ℝ) ^ η * (ε : ℝ) ^ (-η) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le),
        Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
    rw [hrpow_eq] at hdiv
    exact hdiv.trans_eq (by ring)
  calc Real.log ((Metric.coveringNumber ε _).toNat : ℝ)
      ≤ k₀ * (ε : ℝ) ^ (-(d : ℝ) / lam) * Real.log (2 / (ε : ℝ)) := hlog_bd
    _ ≤ k₀ * (ε : ℝ) ^ (-(d : ℝ) / lam) * (η⁻¹ * (2 : ℝ) ^ η * (ε : ℝ) ^ (-η)) := by
        gcongr
    _ = k_N * ((ε : ℝ) ^ (-(d : ℝ) / lam) * (ε : ℝ) ^ (-η)) := by
        dsimp [k_N]
        ring
    _ = k_N * (ε : ℝ) ^ (-b) := by
        rw [← Real.rpow_add hε]
        have hexp : -(d : ℝ) / lam + -η = -b := by
          dsimp [η]
          ring
        rw [hexp]

private lemma inHolderClass_mono_bound {d : ℕ} {lam B₀ B₁ : ℝ} (hB : B₀ ≤ B₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : NeuralNetwork.InHolderClass d lam B₀ f) :
    NeuralNetwork.InHolderClass d lam B₁ f :=
  ⟨hf.1, fun k hk x hx ↦ (hf.2.1 k hk x hx).trans hB,
    fun x hx y hy ↦ (hf.2.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Total boundedness in `BoundedContinuousFunction 𝓩 ℝ` of the unit ball of a scalar RKHS `H`
over `EuclideanSpace ℝ (Fin d)` when its kernel `K` is `C^{2*(⌊lam⌋₊+1)}` on an open neighborhood
of `unitCube d ×ˢ unitCube d` (`lam > 0`) and `𝓩 ⊆ unitCube d` is compact. -/
theorem totallyBounded_unitBall_of_contDiffOn_kernel {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcube : NeuralNetwork.unitCube d ⊆ U)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, RKHS.kernel H x y 1 = K x y)
    (hKcd : ContDiffOn ℝ ((2 * (⌊lam⌋₊ + 1) : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U))
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) :
    TotallyBounded
      {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ ∀ z : 𝓩, g z = f z} := by
  obtain ⟨C, hC_pos, hhold⟩ := inHolderClass_of_contDiffOn_kernel hd hlam hU hcube hK hKcd
  refine (totallyBounded_unitBall_inHolderClass hd hlam hC_pos h𝓩 h𝓩_sub).subset ?_
  rintro g ⟨f, hf_norm, hgf⟩
  exact ⟨fun x ↦ f x, inHolderClass_mono_bound
    (by simpa using mul_le_mul_of_nonneg_left hf_norm hC_pos.le) (hhold f), hgf⟩

/-- Cucker--Smale $L_\infty$ log covering number bound for the unit ball of a scalar RKHS `H` over
`EuclideanSpace ℝ (Fin d)` with a `C^{2 * (2 * d + 2)}` kernel on an open neighborhood of
`unitCube d ×ˢ unitCube d`: with `b = (2 * d : ℝ) / (2 * d + 1) ∈ (0, 1)`,
`Metric.coveringNumber ε ℱ ≠ ⊤` and
`Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * ε ^ (-b)` for all `0 < ε ≤ 1`. -/
theorem log_coveringNumber_unitBall_of_contDiffOn_kernel_le {d : ℕ} (hd : 1 ≤ d)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcube : NeuralNetwork.unitCube d ⊆ U)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, RKHS.kernel H x y 1 = K x y)
    (hKcd : ContDiffOn ℝ ((2 * (2 * d + 2) : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U))
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) :
    let b : ℝ := (2 * (d : ℝ)) / (2 * (d : ℝ) + 1)
    0 < b ∧ b < 1 ∧ ∃ k_N > 0, ∀ {ε : ℝ≥0}, 0 < ε → (ε : ℝ) ≤ 1 →
      let ℱ : Set (BoundedContinuousFunction 𝓩 ℝ) :=
        {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ ∀ z : 𝓩, g z = f z}
      Metric.coveringNumber ε ℱ ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * (ε : ℝ) ^ (-b) := by
  intro b
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < 1 := by
    dsimp [b]
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨hb_pos, hb_lt, ?_⟩
  let lam : ℝ := (2 * d + 1 : ℕ)
  have hlam_pos : 0 < lam := by positivity
  have hfloor : ⌊lam⌋₊ = 2 * d + 1 := Nat.floor_natCast (2 * d + 1)
  have hcd_eq : 2 * (⌊lam⌋₊ + 1) = 2 * (2 * d + 2) := by
    rw [hfloor]
  have hKcd' : ContDiffOn ℝ ((2 * (⌊lam⌋₊ + 1) : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U) := by
    rw [hcd_eq]
    exact hKcd
  obtain ⟨C, hC_pos, hhold⟩ := inHolderClass_of_contDiffOn_kernel hd hlam_pos hU hcube hK hKcd'
  have hb_gt : (d : ℝ) / lam < b := by
    dsimp [b, lam]
    push_cast
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨k₀, hk₀_pos, hcov_pow⟩ :=
    log_coveringNumber_unitBall_inHolderClass_pow_le hd hlam_pos hC_pos hb_gt h𝓩 h𝓩_sub
  let k_N : ℝ := k₀ * (2 : ℝ) ^ b
  have hk_N_pos : 0 < k_N := by positivity
  refine ⟨k_N, hk_N_pos, fun {ε} hε_pos hε_le1 ↦ ?_⟩
  intro ℱ_H
  let ℱ_C : Set (BoundedContinuousFunction 𝓩 ℝ) :=
    {g : BoundedContinuousFunction 𝓩 ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      NeuralNetwork.InHolderClass d lam C f ∧ ∀ z : 𝓩, g z = f z}
  have hsub : ℱ_H ⊆ ℱ_C := by
    rintro g ⟨f, hf_norm, hgf⟩
    exact ⟨fun x ↦ f x, inHolderClass_mono_bound
      (by simpa using mul_le_mul_of_nonneg_left hf_norm hC_pos.le) (hhold f), hgf⟩
  by_cases hℱ_empty : ℱ_H = ∅
  · rw [hℱ_empty, Metric.coveringNumber_empty]
    refine ⟨ENat.zero_ne_top, ?_⟩
    simp only [ENat.toNat_zero, CharP.cast_eq_zero, Real.log_zero]
    positivity
  · have hℱ_ne : ℱ_H.Nonempty := Set.nonempty_iff_ne_empty.mpr hℱ_empty
    have hε2_pos : (0 : ℝ≥0) < ε / 2 := half_pos hε_pos
    have hε2_le1 : ((ε / 2 : ℝ≥0) : ℝ) ≤ 1 := by
      change (ε : ℝ) / 2 ≤ 1
      linarith
    have hcov_sub : Metric.coveringNumber ε ℱ_H ≤ Metric.coveringNumber (ε / 2) ℱ_C :=
      Metric.coveringNumber_subset_le hsub
    obtain ⟨hfin_C, hpow_bd⟩ := hcov_pow hε2_pos hε2_le1
    have hfin_H : Metric.coveringNumber ε ℱ_H ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_C hcov_sub
    refine ⟨hfin_H, ?_⟩
    have h1_H : (1 : ℕ∞) ≤ Metric.coveringNumber ε ℱ_H :=
      Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr hℱ_ne)
    have hcov_H_pos : 0 < ((Metric.coveringNumber ε ℱ_H).toNat : ℝ) := by
      have hne_eq : ((Metric.coveringNumber ε ℱ_H).toNat : ℕ∞) = Metric.coveringNumber ε ℱ_H :=
        ENat.natCast_toNat hfin_H
      have h1nat : 1 ≤ (Metric.coveringNumber ε ℱ_H).toNat := by
        exact_mod_cast h1_H.trans_eq hne_eq.symm
      exact_mod_cast h1nat
    have htoReal : ((Metric.coveringNumber ε ℱ_H).toNat : ℝ) ≤
        ((Metric.coveringNumber (ε / 2) ℱ_C).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_le_toNat hcov_sub hfin_C
    have hpow2 : ((ε / 2 : ℝ≥0) : ℝ) ^ (-b) = (2 : ℝ) ^ b * (ε : ℝ) ^ (-b) := by
      have hε_r : (0 : ℝ) < (ε : ℝ) := hε_pos
      change ((ε : ℝ) / 2) ^ (-b) = (2 : ℝ) ^ b * (ε : ℝ) ^ (-b)
      rw [div_eq_mul_inv, Real.mul_rpow hε_r.le (by norm_num),
        Real.inv_rpow (by norm_num), mul_comm, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    calc Real.log ((Metric.coveringNumber ε ℱ_H).toNat : ℝ)
        ≤ Real.log ((Metric.coveringNumber (ε / 2) ℱ_C).toNat : ℝ) :=
          Real.log_le_log hcov_H_pos htoReal
      _ ≤ k₀ * ((ε / 2 : ℝ≥0) : ℝ) ^ (-b) := hpow_bd
      _ = k₀ * ((2 : ℝ) ^ b * (ε : ℝ) ^ (-b)) := by rw [hpow2]
      _ = k_N * (ε : ℝ) ^ (-b) := by dsimp [k_N]; ring

/-- Cucker--Smale $L_\infty$ log covering number bound in
`BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι)` for the unit ball of a finite direct-sum
`ProductRKHS F` when each component kernel `K i` is `C^{2 * (2 * d + 2)}` on an open neighborhood
of `unitCube d ×ˢ unitCube d`. -/
theorem log_coveringNumber_productRKHS_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d) {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) (EuclideanSpace ℝ (Fin d)) ℝ]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcube : NeuralNetwork.unitCube d ⊆ U)
    {K : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ i x y, RKHS.kernel (F i) x y 1 = K i x y)
    (hKcd : ∀ i, ContDiffOn ℝ ((2 * (2 * d + 2) : ℕ) : ℕ∞ω) (Function.uncurry (K i)) (U ×ˢ U))
    {𝓩 : Set (EuclideanSpace ℝ (Fin d))} (h𝓩 : IsCompact 𝓩)
    (h𝓩_sub : 𝓩 ⊆ NeuralNetwork.unitCube d) :
    let b : ℝ := (2 * (d : ℝ)) / (2 * (d : ℝ) + 1)
    0 < b ∧ b < 1 ∧ ∃ k_N > 0, ∀ {ε : ℝ≥0}, 0 < ε → (ε : ℝ) ≤ 1 →
      let ℱ_prod : Set (BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι)) :=
        {g : BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι) |
          ∃ f : ProductRKHS F, ‖f‖ ≤ 1 ∧ ∀ z : 𝓩, g z = f z}
      Metric.coveringNumber ε ℱ_prod ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) ≤ k_N * (ε : ℝ) ^ (-b) := by
  classical
  intro b
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < 1 := by
    dsimp [b]
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨hb_pos, hb_lt, ?_⟩
  by_cases hm0 : Fintype.card ι = 0
  · let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm0
    refine ⟨1, zero_lt_one, fun {ε} hε_pos _ ↦ ?_⟩
    intro ℱ_prod
    have hediam : Metric.ediam ℱ_prod ≤ (ε : ℝ≥0∞) := by
      rw [Metric.ediam_le_iff]
      rintro g₁ ⟨_, _, _⟩ g₂ ⟨_, _, _⟩
      have heq : g₁ = g₂ := by
        ext z i
        exact IsEmpty.elim inferInstance i
      subst heq
      simp
    have hcov1 : Metric.coveringNumber ε ℱ_prod ≤ 1 :=
      Metric.coveringNumber_le_one_of_ediam_le hediam
    have hne_top : Metric.coveringNumber ε ℱ_prod ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hcov1
    refine ⟨hne_top, ?_⟩
    have htoReal1 : ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) ≤ 1 := by
      exact_mod_cast ENat.toNat_le_of_le_natCast hcov1
    rcases Set.eq_empty_or_nonempty ℱ_prod with h_empty | h_ne
    · rw [h_empty, Metric.coveringNumber_empty]
      simp only [ENat.toNat_zero, CharP.cast_eq_zero, Real.log_zero]
      positivity
    · have h1 : (1 : ℕ∞) ≤ Metric.coveringNumber ε ℱ_prod :=
        Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr h_ne)
      have hpos : 0 < ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) := by
        have h1r := one_le_enat_toNat h1 hcov1
        linarith
      have hlog0 : Real.log ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) ≤ 0 :=
        (Real.log_le_log hpos htoReal1).trans_eq Real.log_one
      exact hlog0.trans (by positivity)
  · have hm_pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hm0
    have hm_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm_pos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Fintype.card ι : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hm_ge1
    have hcomp : ∀ i : ι, ∃ k_i > 0, ∀ {δ : ℝ≥0}, 0 < δ → (δ : ℝ) ≤ 1 →
        Metric.coveringNumber δ
          {g : BoundedContinuousFunction 𝓩 ℝ |
            ∃ fi : F i, ‖fi‖ ≤ 1 ∧ ∀ z : 𝓩, g z = fi z} ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber δ
          {g : BoundedContinuousFunction 𝓩 ℝ |
            ∃ fi : F i, ‖fi‖ ≤ 1 ∧ ∀ z : 𝓩, g z = fi z}).toNat : ℝ) ≤
          k_i * (δ : ℝ) ^ (-b) := fun i ↦
      (log_coveringNumber_unitBall_of_contDiffOn_kernel_le hd hU hcube (hK i) (hKcd i)
        h𝓩 h𝓩_sub).2.2
    choose k_i hk_i_pos hk_i_bound using hcomp
    let s_scale : ℝ := 2 * Real.sqrt (Fintype.card ι : ℝ)
    have hs_scale_ge2 : 2 ≤ s_scale := by
      dsimp [s_scale]
      linarith
    let k_N : ℝ := (∑ i : ι, k_i i) * s_scale ^ b
    have hk_N_pos : 0 < k_N := by
      have h_ne : (Finset.univ : Finset ι).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hm_pos)
      have hsum_pos : 0 < ∑ i : ι, k_i i := Finset.sum_pos (fun i _ ↦ hk_i_pos i) h_ne
      positivity
    refine ⟨k_N, hk_N_pos, fun {ε} hε_pos hε_le1 ↦ ?_⟩
    intro ℱ_prod
    by_cases hℱ_empty : ℱ_prod = ∅
    · rw [hℱ_empty, Metric.coveringNumber_empty]
      refine ⟨ENat.zero_ne_top, ?_⟩
      simp only [ENat.toNat_zero, CharP.cast_eq_zero, Real.log_zero]
      positivity
    · have hℱ_ne : ℱ_prod.Nonempty := Set.nonempty_iff_ne_empty.mpr hℱ_empty
      let δ : ℝ≥0 := ⟨(ε : ℝ) / s_scale, by positivity⟩
      have hδ_pos : 0 < δ := by
        change (0 : ℝ) < (ε : ℝ) / s_scale
        have hε_r : (0 : ℝ) < (ε : ℝ) := hε_pos
        positivity
      have hδ_le1 : (δ : ℝ) ≤ 1 := by
        change (ε : ℝ) / s_scale ≤ 1
        rw [div_le_one (by linarith)]
        linarith
      let lam : ℝ := (2 * d + 1 : ℕ)
      have hlam_pos : 0 < lam := by positivity
      have hfloor : ⌊lam⌋₊ = 2 * d + 1 := Nat.floor_natCast (2 * d + 1)
      have hcd_eq : 2 * (⌊lam⌋₊ + 1) = 2 * (2 * d + 2) := by
        rw [hfloor]
      have hhold_all : ∀ i : ι, ∃ C_i > 0, ∀ fi : F i,
          NeuralNetwork.InHolderClass d lam (C_i * ‖fi‖) (fun x ↦ fi x) := fun i ↦
        inHolderClass_of_contDiffOn_kernel hd hlam_pos hU hcube (hK i)
          (by rw [hcd_eq]; exact hKcd i)
      choose C_i hC_i_pos hhold_i using hhold_all
      have hcont_fi : ∀ (i : ι) (fi : F i), ContinuousOn (fun x ↦ fi x) 𝓩 := by
        intro i fi z hz
        have hcd_at := (hhold_i i fi).1 z (h𝓩_sub hz)
        exact hcd_at.continuousAt.continuousWithinAt
      let ℱ_coord : ι → Set (BoundedContinuousFunction 𝓩 ℝ) := fun i ↦
        {g : BoundedContinuousFunction 𝓩 ℝ | ∃ fi : F i, ‖fi‖ ≤ 1 ∧ ∀ z : 𝓩, g z = fi z}
      have hℱ_coord_ne : ∀ i : ι, (ℱ_coord i).Nonempty := by
        intro i
        obtain ⟨_, f, hf_norm, _⟩ := hℱ_ne
        have hfi_norm : ‖f.ofLp i‖ ≤ 1 := (ProductRKHS.norm_coord_le f i).trans hf_norm
        exact ⟨restrictToCompactBCF h𝓩 (fun x ↦ f.ofLp i x) (hcont_fi i (f.ofLp i)),
          f.ofLp i, hfi_norm, fun z ↦ rfl⟩
      have hcov_fin : ∀ i : ι, Metric.coveringNumber δ (ℱ_coord i) ≠ ⊤ :=
        fun i ↦ (hk_i_bound i hδ_pos hδ_le1).1
      let MFin : ι → Finset (BoundedContinuousFunction 𝓩 ℝ) := fun i ↦
        (Metric.finite_minimalCover (ε := δ) (A := ℱ_coord i)).toFinset
      have hMFin_card : ∀ i : ι, ((MFin i).card : ℕ∞) = Metric.coveringNumber δ (ℱ_coord i) := by
        intro i
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        exact Metric.encard_minimalCover (hcov_fin i)
      let _ : CompactSpace 𝓩 := isCompact_iff_compactSpace.mp h𝓩
      let combine : (∀ i : ι, BoundedContinuousFunction 𝓩 ℝ) →
          BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι) := fun c ↦
        BoundedContinuousFunction.mkOfCompact
          ⟨fun z : 𝓩 ↦ WithLp.toLp 2 (fun i : ι ↦ c i z),
           (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (c i).continuous)⟩
      let ProdFin : Finset (∀ i : ι, BoundedContinuousFunction 𝓩 ℝ) := Fintype.piFinset MFin
      let CProd : Finset (BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι)) :=
        ProdFin.image combine
      have hCProd_cov : Metric.IsCover (ε / 2) ℱ_prod
          (CProd : Set (BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι))) := by
        rw [Metric.isCover_iff_subset_iUnion_closedBall]
        intro g hg
        obtain ⟨f, hf_norm, hgf⟩ := hg
        have hcoord_cov : ∀ i : ι, ∃ c ∈ MFin i,
            dist (restrictToCompactBCF h𝓩 (fun x ↦ f.ofLp i x) (hcont_fi i (f.ofLp i))) c ≤
              (δ : ℝ) := by
          intro i
          have hmem_coord : restrictToCompactBCF h𝓩 (fun x ↦ f.ofLp i x)
              (hcont_fi i (f.ofLp i)) ∈ ℱ_coord i :=
            ⟨f.ofLp i, (ProductRKHS.norm_coord_le f i).trans hf_norm, fun z ↦ rfl⟩
          have hcov_i := Metric.isCover_iff_subset_iUnion_closedBall.mp
            (Metric.isCover_minimalCover (hcov_fin i)) hmem_coord
          simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hcov_i
          obtain ⟨c, hc_mem, hc_dist⟩ := hcov_i
          exact ⟨c, (Metric.finite_minimalCover (ε := δ) (A := ℱ_coord i)).mem_toFinset.mpr hc_mem,
            hc_dist⟩
        choose c hc_mem hc_dist using hcoord_cov
        have hc_prod : c ∈ ProdFin := Fintype.mem_piFinset.mpr hc_mem
        refine Set.mem_iUnion.mpr ⟨combine c, Set.mem_iUnion.mpr
          ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem combine hc_prod), ?_⟩⟩
        have hhalf_le : (0 : ℝ) ≤ ((ε / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg (ε / 2)
        rw [Metric.mem_closedBall, dist_eq_norm, BoundedContinuousFunction.norm_le hhalf_le]
        intro z
        change ‖(g - combine c) z‖ ≤ (ε : ℝ) / 2
        rw [sub_apply, hgf z]
        have hsq : ‖f z - combine c z‖ ^ 2 ≤ ((ε : ℝ) / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ i : ι, ‖(f z - combine c z) i‖ ^ 2 ≤ (δ : ℝ) ^ 2 := fun i ↦ by
            have hci_norm :
                ‖restrictToCompactBCF h𝓩 (fun x ↦ f.ofLp i x) (hcont_fi i (f.ofLp i)) - c i‖ ≤
                  (δ : ℝ) := by
              rw [← dist_eq_norm]
              exact hc_dist i
            have hci := (BoundedContinuousFunction.norm_le hδ_pos.le).mp hci_norm z
            rw [sub_apply, restrictToCompactBCF_apply, Real.norm_eq_abs] at hci
            have hci_abs := abs_le.mp hci
            have hval : (f z - combine c z) i = f.ofLp i z - c i z := rfl
            rw [hval, Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' hci_abs.1 hci_abs.2
          calc ∑ i : ι, ‖(f z - combine c z) i‖ ^ 2
              ≤ ∑ _i : ι, (δ : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = (Fintype.card ι : ℝ) * (δ : ℝ) ^ 2 := by simp
            _ = ((ε : ℝ) / 2) ^ 2 := by
                have hcard_eq : (Real.sqrt (Fintype.card ι : ℝ)) ^ 2 = (Fintype.card ι : ℝ) :=
                  Real.sq_sqrt (Nat.cast_nonneg _)
                have hδ_eq : (δ : ℝ) = (ε : ℝ) / (2 * Real.sqrt (Fintype.card ι : ℝ)) := rfl
                rw [hδ_eq]
                field_simp
                rw [hcard_eq]
        exact le_of_sq_le_sq hsq (half_pos hε_pos).le
      have hcov_prod_le : Metric.coveringNumber ε ℱ_prod ≤
          ∏ i : ι, Metric.coveringNumber δ (ℱ_coord i) := by
        calc Metric.coveringNumber ε ℱ_prod
            = Metric.coveringNumber (2 * (ε / 2)) ℱ_prod := by rw [mul_div_cancel₀ _ two_ne_zero]
          _ ≤ Metric.externalCoveringNumber (ε / 2) ℱ_prod :=
              Metric.coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) ℱ_prod
          _ ≤ (CProd : Set (BoundedContinuousFunction 𝓩 (EuclideanSpace ℝ ι))).encard :=
              hCProd_cov.externalCoveringNumber_le_encard
          _ = CProd.card := Set.encard_coe_eq_coe_finsetCard CProd
          _ ≤ ProdFin.card := Nat.cast_le.mpr (Finset.card_image_le)
          _ = ∏ i : ι, ((MFin i).card : ℕ∞) := by
              rw [Fintype.card_piFinset]
              push_cast
              rfl
          _ = ∏ i : ι, Metric.coveringNumber δ (ℱ_coord i) :=
              Finset.prod_congr rfl fun i _ ↦ hMFin_card i
      have hprod_ne_top : (∏ i : ι, Metric.coveringNumber δ (ℱ_coord i)) ≠ ⊤ :=
        WithTop.prod_ne_top (fun i _ ↦ hcov_fin i)
      have hfin_prod : Metric.coveringNumber ε ℱ_prod ≠ ⊤ :=
        ne_top_of_le_ne_top hprod_ne_top hcov_prod_le
      refine ⟨hfin_prod, ?_⟩
      have hcoord_pos : ∀ i : ι, 0 < ((Metric.coveringNumber δ (ℱ_coord i)).toNat : ℝ) := fun i ↦ by
        have h1 : (1 : ℕ∞) ≤ Metric.coveringNumber δ (ℱ_coord i) :=
          Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr (hℱ_coord_ne i))
        have hne_i : ((Metric.coveringNumber δ (ℱ_coord i)).toNat : ℕ∞) =
            Metric.coveringNumber δ (ℱ_coord i) := ENat.natCast_toNat (hcov_fin i)
        have h1nat : 1 ≤ (Metric.coveringNumber δ (ℱ_coord i)).toNat := by
          exact_mod_cast h1.trans_eq hne_i.symm
        exact_mod_cast h1nat
      have hprod_toNat_eq : ((∏ i : ι, Metric.coveringNumber δ (ℱ_coord i)).toNat : ℝ) =
          ∏ i : ι, ((Metric.coveringNumber δ (ℱ_coord i)).toNat : ℝ) := by
        have hnat : (∏ i : ι, Metric.coveringNumber δ (ℱ_coord i)).toNat =
            ∏ i : ι, (Metric.coveringNumber δ (ℱ_coord i)).toNat := by
          apply Nat.cast_injective (R := ℕ∞)
          rw [ENat.natCast_toNat hprod_ne_top, Nat.cast_prod]
          exact Finset.prod_congr rfl fun i _ ↦ (ENat.natCast_toNat (hcov_fin i)).symm
        exact_mod_cast hnat
      have hprod_toReal : ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) ≤
          ∏ i : ι, ((Metric.coveringNumber δ (ℱ_coord i)).toNat : ℝ) := by
        rw [← hprod_toNat_eq]
        exact_mod_cast ENat.toNat_le_toNat hcov_prod_le hprod_ne_top
      have hprod_pos : 0 < ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) := by
        have h1 : (1 : ℕ∞) ≤ Metric.coveringNumber ε ℱ_prod :=
          Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr hℱ_ne)
        have hne_p : ((Metric.coveringNumber ε ℱ_prod).toNat : ℕ∞) =
            Metric.coveringNumber ε ℱ_prod := ENat.natCast_toNat hfin_prod
        have h1nat : 1 ≤ (Metric.coveringNumber ε ℱ_prod).toNat := by
          exact_mod_cast h1.trans_eq hne_p.symm
        exact_mod_cast h1nat
      have hδ_pow : (δ : ℝ) ^ (-b) = s_scale ^ b * (ε : ℝ) ^ (-b) := by
        have hε_r : (0 : ℝ) < (ε : ℝ) := hε_pos
        have hs_nn : (0 : ℝ) ≤ s_scale := by positivity
        change ((ε : ℝ) / s_scale) ^ (-b) = s_scale ^ b * (ε : ℝ) ^ (-b)
        rw [div_eq_mul_inv, Real.mul_rpow hε_r.le (by positivity),
          Real.inv_rpow hs_nn, mul_comm, Real.rpow_neg hs_nn, inv_inv]
      calc Real.log ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ)
          ≤ Real.log (∏ i : ι, ((Metric.coveringNumber δ (ℱ_coord i)).toNat : ℝ)) :=
            Real.log_le_log hprod_pos hprod_toReal
        _ = ∑ i : ι, Real.log ((Metric.coveringNumber δ (ℱ_coord i)).toNat : ℝ) :=
            Real.log_prod (fun i _ ↦ (hcoord_pos i).ne')
        _ ≤ ∑ i : ι, k_i i * (δ : ℝ) ^ (-b) :=
            Finset.sum_le_sum fun i _ ↦ (hk_i_bound i hδ_pos hδ_le1).2
        _ = (∑ i : ι, k_i i) * (δ : ℝ) ^ (-b) := (Finset.sum_mul _ _ _).symm
        _ = (∑ i : ι, k_i i) * (s_scale ^ b * (ε : ℝ) ^ (-b)) := by rw [hδ_pow]
        _ = k_N * (ε : ℝ) ^ (-b) := by dsimp [k_N]; ring

end CoveringNumbers

end RKHS
