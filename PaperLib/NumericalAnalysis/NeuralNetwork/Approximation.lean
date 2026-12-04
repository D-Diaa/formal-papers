module

public import PaperLib.NumericalAnalysis.NeuralNetwork.TableLookup
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Deep ReLU Approximation of Multivariate Hölder Functions

This file establishes (under standard Lean axioms) minimax-optimal approximation of multivariate
`λ`-Hölder functions
on the unit cube `[0, 1]^z` off a measurable trifling set `Ω` of arbitrarily small Lebesgue
measure, using deep ReLU neural networks constructed from `gridDiscretizeRelu`,
`multiTableLookupRelu`, `prodUnitRelu`, and `clipRelu`.

## Main definitions and theorems

* `NeuralNetwork.InHolderClass`: canonical `λ`-Hölder class on `unitCube z` with parameter `B₀`,
  matching standard nonparametric smoothness assumptions (`ContDiffAt ℝ ⌊λ⌋₊`, derivative bounds
  `‖D^k f(x)‖ ≤ B₀` for `k ≤ ⌊λ⌋₊`, and `‖D^s f(x) - D^s f(y)‖ ≤ B₀ * ‖x - y‖^(λ - s)`).
* `NeuralNetwork.InCoordHolderClass`: coordinatewise multivariate `λ`-Hölder class on
  `unitCube z`, with bridges `InHolderClass.toCoord` and `InCoordHolderClass.toInHolderClass`.
* `NeuralNetwork.taylor_remainder_holder`: multivariate Taylor remainder bound of order `s = ⌊λ⌋₊`
  on `unitCube z`.
* `NeuralNetwork.exists_ann_holder_approx_off_trifling`: for every `z ≥ 1`, `λ > 0`, `B₀ > 0`,
  `f` in `InHolderClass z λ B₀`, `K ≥ 1`, `m ≥ 1`, and `0 < δ`, constructs a measurable trifling
  set `Ω ⊆ unitCube z` of Lebesgue measure `≤ z * K * δ` and a ReLU network `Φ` of input
  dimension `z`, output dimension `1`, output bounded by `B₀`, depth `O_{z, s}(m + 1)`, width
  `O_{z, s}(√(K^z) + K + 1)`, parameter count `O_{z, s}(K^z + m + 1)` (valid for all `z ≥ 1`,
  including `z = 1`), and uniform error `O_{z, s}(B₀ * (K^(-λ) + 4⁻¹ ^ m))` on `unitCube z \ Ω`.

## References

* D. Yarotsky, *Error bounds for approximations with deep ReLU networks*,
  Neural Networks 94 (2017), 103–114.
* J. Lu, Z. Shen, H. Yang, S. Zhang, *Deep network approximation for smooth functions*,
  SIAM J. Math. Anal. 53 (2021), 5465–5506.
-/

@[expose] public section

open scoped Matrix BigOperators
open MeasureTheory

namespace NeuralNetwork

/-! ### Multivariate Hölder Class and Taylor Remainder -/

/-- The multivariate `λ`-Hölder class of smoothness `lam` and radius `B₀` on `unitCube z`:
`f` is `C^{⌊lam⌋₊}` at every point of `unitCube z`, all iterated Fréchet derivatives up to
order `s := ⌊lam⌋₊` have operator norm at most `B₀` on `unitCube z`, and the `s`-th derivative
is `(lam - s)`-Hölder continuous on `unitCube z` with constant `B₀`. -/
def InHolderClass (z : ℕ) (lam B₀ : ℝ) (f : EuclideanSpace ℝ (Fin z) → ℝ) : Prop :=
  (∀ x ∈ unitCube z, ContDiffAt ℝ (⌊lam⌋₊ : ℕ∞) f x) ∧
  (∀ k ≤ ⌊lam⌋₊, ∀ x ∈ unitCube z, ‖iteratedFDeriv ℝ k f x‖ ≤ B₀) ∧
  (∀ x ∈ unitCube z, ∀ y ∈ unitCube z,
    ‖iteratedFDeriv ℝ ⌊lam⌋₊ f x - iteratedFDeriv ℝ ⌊lam⌋₊ f y‖ ≤
      B₀ * ‖x - y‖ ^ (lam - (⌊lam⌋₊ : ℝ)))

@[simp, grind =]
theorem inHolderClass_iff (z : ℕ) (lam B₀ : ℝ) (f : EuclideanSpace ℝ (Fin z) → ℝ) :
    InHolderClass z lam B₀ f ↔
      (∀ x ∈ unitCube z, ContDiffAt ℝ (⌊lam⌋₊ : ℕ∞) f x) ∧
      (∀ k ≤ ⌊lam⌋₊, ∀ x ∈ unitCube z, ‖iteratedFDeriv ℝ k f x‖ ≤ B₀) ∧
      (∀ x ∈ unitCube z, ∀ y ∈ unitCube z,
        ‖iteratedFDeriv ℝ ⌊lam⌋₊ f x - iteratedFDeriv ℝ ⌊lam⌋₊ f y‖ ≤
          B₀ * ‖x - y‖ ^ (lam - (⌊lam⌋₊ : ℝ))) :=
  Iff.rfl

/-- Constant functions of absolute value at most `B₀` lie in `InHolderClass z lam B₀`. -/
lemma inHolderClass_const (z : ℕ) {lam B₀ c : ℝ} (hB₀ : 0 ≤ B₀) (hc : |c| ≤ B₀) :
    InHolderClass z lam B₀ (fun _ ↦ c) := by
  refine ⟨fun x _ ↦ contDiffAt_const, fun k _ x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      simpa [Real.norm_eq_abs] using hc
    | succ k' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      exact hB₀
  · have heq : iteratedFDeriv ℝ ⌊lam⌋₊ (fun _ : EuclideanSpace ℝ (Fin z) ↦ c) x =
        iteratedFDeriv ℝ ⌊lam⌋₊ (fun _ : EuclideanSpace ℝ (Fin z) ↦ c) y := by
      cases hs : ⌊lam⌋₊ with
      | zero => ext v; simp [iteratedFDeriv_zero_apply]
      | succ k' =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, Pi.zero_apply]
    rw [heq, sub_self, norm_zero]
    exact mul_nonneg hB₀ (Real.rpow_nonneg (norm_nonneg _) _)

/-- Non-vacuity witness: `InHolderClass` is inhabited for any `z`, `lam`, and `0 ≤ B₀`. -/
theorem exists_inHolderClass (z : ℕ) (lam : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ f, InHolderClass z lam B₀ f :=
  ⟨fun _ ↦ 0, inHolderClass_const z hB₀ (by simpa using hB₀)⟩

/-- Negative witness: a constant larger than `B₀` fails `InHolderClass z lam B₀`. -/
theorem exists_not_inHolderClass (z : ℕ) (lam B₀ : ℝ) :
    ∃ f, ¬ InHolderClass z lam B₀ f := by
  refine ⟨fun _ ↦ |B₀| + 1, fun hf ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin z)) ∈ unitCube z := fun _ ↦ by simp [Set.mem_Icc]
  have hbd := hf.2.1 0 (Nat.zero_le _) 0 h0
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbd
  linarith [le_abs_self B₀]

/-- Coordinatewise multivariate `λ`-Hölder class on `unitCube z`: `f` is `C^{⌊lam⌋₊}` at every
point of `unitCube z`, every coordinate partial derivative of order `k ≤ ⌊lam⌋₊` has absolute
value at most `B₀` on `unitCube z`, and every `⌊lam⌋₊`-th coordinate partial derivative is
`(lam - ⌊lam⌋₊)`-Hölder continuous on `unitCube z` with constant `B₀`. -/
def InCoordHolderClass (z : ℕ) (lam B₀ : ℝ) (f : EuclideanSpace ℝ (Fin z) → ℝ) : Prop :=
  (∀ x ∈ unitCube z, ContDiffAt ℝ (⌊lam⌋₊ : ℕ∞) f x) ∧
  (∀ k ≤ ⌊lam⌋₊, ∀ idx : Fin k → Fin z, ∀ x ∈ unitCube z,
    |iteratedFDeriv ℝ k f x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤ B₀) ∧
  (∀ idx : Fin ⌊lam⌋₊ → Fin z, ∀ x ∈ unitCube z, ∀ y ∈ unitCube z,
    |iteratedFDeriv ℝ ⌊lam⌋₊ f x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) -
      iteratedFDeriv ℝ ⌊lam⌋₊ f y (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤
      B₀ * ‖x - y‖ ^ (lam - (⌊lam⌋₊ : ℝ)))

@[simp, grind =]
theorem inCoordHolderClass_iff (z : ℕ) (lam B₀ : ℝ) (f : EuclideanSpace ℝ (Fin z) → ℝ) :
    InCoordHolderClass z lam B₀ f ↔
      (∀ x ∈ unitCube z, ContDiffAt ℝ (⌊lam⌋₊ : ℕ∞) f x) ∧
      (∀ k ≤ ⌊lam⌋₊, ∀ idx : Fin k → Fin z, ∀ x ∈ unitCube z,
        |iteratedFDeriv ℝ k f x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤ B₀) ∧
      (∀ idx : Fin ⌊lam⌋₊ → Fin z, ∀ x ∈ unitCube z, ∀ y ∈ unitCube z,
        |iteratedFDeriv ℝ ⌊lam⌋₊ f x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) -
          iteratedFDeriv ℝ ⌊lam⌋₊ f y (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤
          B₀ * ‖x - y‖ ^ (lam - (⌊lam⌋₊ : ℝ))) :=
  Iff.rfl

/-- Pointwise bound `|f x| ≤ B₀` on `unitCube z` for functions in `InCoordHolderClass`. -/
theorem InCoordHolderClass.abs_le {z : ℕ} {lam B₀ : ℝ} {f : EuclideanSpace ℝ (Fin z) → ℝ}
    (hf : InCoordHolderClass z lam B₀ f) {x : EuclideanSpace ℝ (Fin z)} (hx : x ∈ unitCube z) :
    |f x| ≤ B₀ := by
  simpa [iteratedFDeriv_zero_apply] using hf.2.1 0 (Nat.zero_le _) Fin.elim0 x hx

/-- Every operator-norm Hölder function lies in `InCoordHolderClass` with the same radius `B₀`. -/
theorem InHolderClass.toCoord {z : ℕ} {lam B₀ : ℝ} {f : EuclideanSpace ℝ (Fin z) → ℝ}
    (hf : InHolderClass z lam B₀ f) : InCoordHolderClass z lam B₀ f := by
  have hle : ∀ {n : ℕ}
      (A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin z)) ℝ)
      (idx : Fin n → Fin z),
      |A (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤ ‖A‖ := fun {n} A idx ↦ by
    have h := A.le_opNorm (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))
    have hunit : ∀ j : Fin n, ‖EuclideanSpace.single (idx j) (1 : ℝ)‖ = 1 := fun j ↦ by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
    simpa [Real.norm_eq_abs, hunit] using h
  refine ⟨hf.1, fun k hk idx x hx ↦ (hle _ idx).trans (hf.2.1 k hk x hx),
    fun idx x hx y hy ↦ (hle _ idx).trans (hf.2.2 x hx y hy)⟩

private lemma continuousMultilinear_opNorm_le_of_coord {z k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin z)) ℝ)
    (hcoord : ∀ idx : Fin k → Fin z,
      |A (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤ M) :
    ‖A‖ ≤ (Real.sqrt (z : ℝ)) ^ k * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = fun j : Fin k ↦ ∑ i : Fin z, v j i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun j ↦ by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
  have hsum : A v = ∑ idx : Fin k → Fin z,
      (∏ j : Fin k, v j (idx j)) * A (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) := by
    conv_lhs => rw [hv]
    change A.toMultilinearMap (fun j ↦ ∑ i : Fin z, v j i • EuclideanSpace.single i (1 : ℝ)) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]; simp [smul_eq_mul]
  have hcs : ∀ u : EuclideanSpace ℝ (Fin z), ∑ i : Fin z, |u i| ≤ Real.sqrt (z : ℝ) * ‖u‖ := by
    intro u
    have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin z))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul, sq_abs] at hsq
    rw [EuclideanSpace.norm_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  calc ‖A v‖
      = |A v| := Real.norm_eq_abs _
    _ ≤ ∑ idx : Fin k → Fin z,
          |(∏ j : Fin k, v j (idx j)) * A (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| := by
        rw [hsum]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : Fin k → Fin z, (∏ j : Fin k, |v j (idx j)|) * M := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hcoord idx) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (∏ j : Fin k, ∑ i : Fin z, |v j i|) * M := by
        rw [← Finset.sum_mul, Fintype.prod_sum (fun j i ↦ |v j i|)]
    _ ≤ (∏ j : Fin k, Real.sqrt (z : ℝ) * ‖v j‖) * M := by
        gcongr with j; exact hcs (v j)
    _ = (Real.sqrt (z : ℝ)) ^ k * M * ∏ j : Fin k, ‖v j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Every coordinatewise Hölder function on `unitCube z` (`z ≥ 1`) lies in `InHolderClass` with
scaled radius `(√z) ^ ⌊lam⌋₊ * B₀`. -/
theorem InCoordHolderClass.toInHolderClass {z : ℕ} {lam B₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hz : 1 ≤ z) (hB₀ : 0 ≤ B₀)
    (hf : InCoordHolderClass z lam B₀ f) :
    InHolderClass z lam ((Real.sqrt (z : ℝ)) ^ ⌊lam⌋₊ * B₀) f := by
  have hsqrt1 : 1 ≤ Real.sqrt (z : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hz)
  refine ⟨hf.1, fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hA := continuousMultilinear_opNorm_le_of_coord hB₀ (iteratedFDeriv ℝ k f x)
      (fun idx ↦ hf.2.1 k hk idx x hx)
    exact hA.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hsqrt1 hk) hB₀)
  · have hM : 0 ≤ B₀ * ‖x - y‖ ^ (lam - (⌊lam⌋₊ : ℝ)) :=
      mul_nonneg hB₀ (Real.rpow_nonneg (norm_nonneg _) _)
    have hA := continuousMultilinear_opNorm_le_of_coord hM
      (iteratedFDeriv ℝ ⌊lam⌋₊ f x - iteratedFDeriv ℝ ⌊lam⌋₊ f y)
      (fun idx ↦ hf.2.2 idx x hx y hy)
    exact hA.trans_eq (by ring)

/-- Non-vacuity witness: `InCoordHolderClass` is inhabited for any `z`, `lam`, and `0 ≤ B₀`. -/
theorem exists_inCoordHolderClass (z : ℕ) (lam : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ f, InCoordHolderClass z lam B₀ f :=
  let ⟨f, hf⟩ := exists_inHolderClass z lam hB₀; ⟨f, hf.toCoord⟩

/-- Negative witness: a constant larger than `B₀` fails `InCoordHolderClass z lam B₀`. -/
theorem exists_not_inCoordHolderClass (z : ℕ) (lam B₀ : ℝ) :
    ∃ f, ¬ InCoordHolderClass z lam B₀ f := by
  refine ⟨fun _ ↦ |B₀| + 1, fun hf ↦ ?_⟩
  have hbd := hf.abs_le (x := (0 : EuclideanSpace ℝ (Fin z))) (fun _ ↦ by simp [Set.mem_Icc])
  rw [abs_of_nonneg (by positivity)] at hbd
  linarith [le_abs_self B₀]

private lemma segment_mem_unitCube {z : ℕ} {c x : EuclideanSpace ℝ (Fin z)}
    (hc : c ∈ unitCube z) (hx : x ∈ unitCube z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c + t • (x - c) ∈ unitCube z := by
  intro i
  have hci := hc i
  have hxi := hx i
  have hval : (c + t • (x - c)) i = (1 - t) * c i + t * x i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hval]
  exact ⟨by nlinarith [hci.1, hxi.1, ht.1, ht.2], by nlinarith [hci.2, hxi.2, ht.1, ht.2]⟩

private lemma integral_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub, integral_pow]
  norm_num

/-- Multivariate Taylor remainder bound for functions in `InHolderClass z lam B₀`.
For `s := ⌊lam⌋₊` and any `c, x ∈ unitCube z`, the degree-`s` Taylor polynomial around `c`
approximates `f x` to within `(s!)⁻¹ * B₀ * ‖x - c‖ ^ lam`. -/
theorem taylor_remainder_holder {z : ℕ} {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 ≤ B₀)
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InHolderClass z lam B₀ f)
    {c x : EuclideanSpace ℝ (Fin z)} (hc : c ∈ unitCube z) (hx : x ∈ unitCube z) :
    |f x - ∑ k ∈ Finset.range (⌊lam⌋₊ + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c)| ≤
      (⌊lam⌋₊.factorial : ℝ)⁻¹ * B₀ * ‖x - c‖ ^ lam := by
  have hα_nonneg : 0 ≤ lam - (⌊lam⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (le_of_lt hlam))
  cases hs : ⌊lam⌋₊ with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply]
    have hlip := hf.2.2 x hx c hc
    rw [hs] at hlip
    simp only [Nat.cast_zero, sub_zero] at hlip
    have hnorm0 : ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f c‖ = |f x - f c| := by
      have h1 : iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f c =
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin z))
            (f x - f c)) := by
        ext v; simp [iteratedFDeriv_zero_apply]
      rw [h1, ContinuousMultilinearMap.norm_constOfIsEmpty, Real.norm_eq_abs]
    rw [← hnorm0]
    simpa using hlip
  | succ s' =>
    have hcont : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ContDiffAt ℝ (s' + 1 : ℕ∞) f (c + t • (x - c)) := fun t ht ↦ by
      have hmem := segment_mem_unitCube hc hx ht
      have hct := hf.1 (c + t • (x - c)) hmem
      rwa [hs, Nat.cast_succ] at hct
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := c) (y := x - c)
      (n := s') (by simpa using hcont)
    rw [add_sub_cancel] at htay
    have hfac : ((s' + 1).factorial : ℝ)⁻¹ = (s'.factorial : ℝ)⁻¹ * ((s' + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    have hlast : ((s' + 1).factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c) =
        (s'.factorial : ℝ)⁻¹ *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ s' *
            iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_pow s', hfac, mul_assoc]
    have hint_f : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c))
        volume 0 1 := by
      have hcont_t : ContinuousOn
          (fun t : ℝ ↦ (1 - t) ^ s' *
            iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c))
          (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hct := hcont t ht
        have hderiv : ContinuousAt
            (fun y ↦ iteratedFDeriv ℝ (s' + 1) f y) (c + t • (x - c)) :=
          hct.continuousAt_iteratedFDeriv (k := s' + 1) (by exact_mod_cast le_rfl)
        have hcomp : ContinuousAt
            (fun u : ℝ ↦ iteratedFDeriv ℝ (s' + 1) f (c + u • (x - c)) (fun _ ↦ x - c)) t := by
          have h1 : ContinuousAt (fun u : ℝ ↦ c + u • (x - c)) t := by fun_prop
          have h2 : ContinuousAt (fun u : ℝ ↦ iteratedFDeriv ℝ (s' + 1) f (c + u • (x - c))) t :=
            ContinuousAt.comp (g := fun y ↦ iteratedFDeriv ℝ (s' + 1) f y)
              (f := fun u : ℝ ↦ c + u • (x - c)) hderiv h1
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (s' + 1) ↦ EuclideanSpace ℝ (Fin z))
            ℝ (fun _ ↦ x - c)).continuous.continuousAt.comp h2
        have hpow_t : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ s') t := by fun_prop
        exact (hpow_t.mul hcomp).continuousWithinAt
      exact hcont_t.intervalIntegrable
    have hint_c : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c))
        volume 0 1 := by
      exact ((continuous_const.sub continuous_id).pow s' |>.mul continuous_const).intervalIntegrable
        0 1
    have hdiff :
        f x - ∑ k ∈ Finset.range (s' + 1 + 1),
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) =
        (s'.factorial : ℝ)⁻¹ *
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ s' *
              (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
                iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)) := by
      rw [Finset.sum_range_succ, htay]
      simp only [smul_eq_mul]
      rw [hlast]
      have hsub_int := intervalIntegral.integral_sub hint_f hint_c
      have hcongr :
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
              (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)) =
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ s' *
              (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
                iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [← hcongr, hsub_int]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(1 - t) ^ s' *
          (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
            iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c))‖ ≤
        (1 - t) ^ s' * (B₀ * ‖x - c‖ ^ lam) := fun t ht ↦ by
      have h1mt : 0 ≤ (1 - t) ^ s' := pow_nonneg (sub_nonneg.mpr ht.2) _
      rw [norm_mul, Real.norm_of_nonneg h1mt]
      refine mul_le_mul_of_nonneg_left ?_ h1mt
      have hsub_map :
          iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
            iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c) =
          (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
            iteratedFDeriv ℝ (s' + 1) f c) (fun _ ↦ x - c) := rfl
      rw [hsub_map]
      have hop := (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
        iteratedFDeriv ℝ (s' + 1) f c).le_opNorm (fun _ ↦ x - c)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
      have hlip := hf.2.2 (c + t • (x - c)) (segment_mem_unitCube hc hx ht) c hc
      rw [hs] at hlip
      have hdist : ‖(c + t • (x - c)) - c‖ ≤ ‖x - c‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hrpow : ‖(c + t • (x - c)) - c‖ ^ (lam - ((s' + 1 : ℕ) : ℝ)) ≤
          ‖x - c‖ ^ (lam - ((s' + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow (norm_nonneg _) hdist
        simpa [hs] using hα_nonneg
      have hcomb : ‖x - c‖ ^ (lam - ((s' + 1 : ℕ) : ℝ)) * ‖x - c‖ ^ (s' + 1) =
          ‖x - c‖ ^ lam := by
        by_cases hxc : ‖x - c‖ = 0
        · rw [hxc, Real.zero_rpow (ne_of_gt hlam), zero_pow (Nat.succ_ne_zero s'), mul_zero]
        · have hpos : 0 < ‖x - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxc)
          rw [← Real.rpow_natCast ‖x - c‖ (s' + 1), ← Real.rpow_add hpos, sub_add_cancel]
      calc ‖(iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
              iteratedFDeriv ℝ (s' + 1) f c) (fun _ ↦ x - c)‖
          ≤ ‖iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
              iteratedFDeriv ℝ (s' + 1) f c‖ * ‖x - c‖ ^ (s' + 1) := hop
        _ ≤ (B₀ * ‖(c + t • (x - c)) - c‖ ^ (lam - ((s' + 1 : ℕ) : ℝ))) *
              ‖x - c‖ ^ (s' + 1) :=
            mul_le_mul_of_nonneg_right hlip (pow_nonneg (norm_nonneg _) _)
        _ ≤ (B₀ * ‖x - c‖ ^ (lam - ((s' + 1 : ℕ) : ℝ))) * ‖x - c‖ ^ (s' + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hB₀)
              (pow_nonneg (norm_nonneg _) _)
        _ = B₀ * (‖x - c‖ ^ (lam - ((s' + 1 : ℕ) : ℝ)) * ‖x - c‖ ^ (s' + 1)) := by ring
        _ = B₀ * ‖x - c‖ ^ lam := by rw [hcomb]
    have hint_diff : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' *
          (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
            iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)))
        volume 0 1 := by
      have hcongr :
          (fun t : ℝ ↦ (1 - t) ^ s' *
            (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
              iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c))) =
          (fun t : ℝ ↦
            (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
              (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)) := by
        ext t; ring
      rw [hcongr]
      exact hint_f.sub hint_c
    have hint_bound : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' * (B₀ * ‖x - c‖ ^ lam)) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow s' |>.mul continuous_const).intervalIntegrable 0 1
    have hnorm_int :
        ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ s' *
            (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
              iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c))‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ s' * (B₀ * ‖x - c‖ ^ lam) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ))
        (b := 1) zero_le_one (f := fun t : ℝ ↦ (1 - t) ^ s' *
          (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
            iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)))
      refine le_trans h1 ?_
      refine intervalIntegral.integral_mono_on zero_le_one hint_diff.norm hint_bound ?_
      exact fun t ht ↦ hpt t ht
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_pow s'] at hnorm_int
    calc (s'.factorial : ℝ)⁻¹ *
            |∫ t in (0 : ℝ)..1,
              (1 - t) ^ s' *
                (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c) -
                  iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c))|
        ≤ (s'.factorial : ℝ)⁻¹ * (((s' + 1 : ℕ) : ℝ)⁻¹ * (B₀ * ‖x - c‖ ^ lam)) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((s' + 1).factorial : ℝ)⁻¹ * B₀ * ‖x - c‖ ^ lam := by rw [hfac]; ring

/-- Coordinate expansion of a continuous `k`-multilinear map on `EuclideanSpace ℝ (Fin z)` applied
to the diagonal tuple `(y, ..., y)` in the standard orthonormal basis. -/
lemma continuousMultilinear_apply_const_eq_sum {z k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin z)) ℝ)
    (y : EuclideanSpace ℝ (Fin z)) :
    L (fun _ ↦ y) =
      ∑ σ : Fin k → Fin z,
        (∏ r : Fin k, y (σ r)) * L (fun r ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ r)) := by
  let b := EuclideanSpace.basisFun (Fin z) ℝ
  have hy : y = ∑ j : Fin z, y j • b j := by
    have h := (b.sum_repr y).symm
    exact h
  have hfun : (fun _ : Fin k ↦ y) = fun _ : Fin k ↦ ∑ j : Fin z, y j • b j :=
    funext fun _ ↦ hy
  rw [hfun]
  change L.toMultilinearMap (fun _ : Fin k ↦ ∑ j : Fin z, y j • b j) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  simp [b, smul_eq_mul]

/-- Norm bound on the basis evaluation of a continuous `k`-multilinear map on
`EuclideanSpace ℝ (Fin z)`. -/
lemma abs_continuousMultilinear_basisFun_le {z k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin z)) ℝ)
    (σ : Fin k → Fin z) :
    |L (fun r ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ r))| ≤ ‖L‖ := by
  have h := L.le_opNorm (fun r ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ r))
  have hunit : ∀ r : Fin k, ‖EuclideanSpace.basisFun (Fin z) ℝ (σ r)‖ = 1 := fun r ↦
    (EuclideanSpace.basisFun (Fin z) ℝ).orthonormal.1 (σ r)
  simp only [Real.norm_eq_abs, hunit, Finset.prod_const_one, mul_one] at h
  exact h

/-! ### Taylor-Polynomial ReLU Approximation Network -/

/-- Number of ordered multi-indices `∑_{k=0}^s z^k` appearing in a degree-`s` Taylor expansion
in `z` variables. -/
def taylorTermCount (z s : ℕ) : ℕ :=
  ∑ k : Fin (s + 1), z ^ k.val

lemma taylorTermCount_def (z s : ℕ) :
    taylorTermCount z s = ∑ k : Fin (s + 1), z ^ k.val := rfl

lemma taylorTermCount_pos (z s : ℕ) : 1 ≤ taylorTermCount z s := by
  rw [taylorTermCount_def]
  have h0 : z ^ (0 : Fin (s + 1)).val ≤ ∑ k : Fin (s + 1), z ^ k.val :=
    Finset.single_le_sum (f := fun k : Fin (s + 1) ↦ z ^ k.val)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (s + 1)))
  simpa using h0

lemma taylorTermCount_le (z s : ℕ) : taylorTermCount z s ≤ (s + 1) * (z + 1) ^ s := by
  rw [taylorTermCount_def]
  calc ∑ k : Fin (s + 1), z ^ k.val
      ≤ ∑ _k : Fin (s + 1), (z + 1) ^ s := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact le_trans (Nat.pow_le_pow_left (Nat.le_succ z) k.val)
          (Nat.pow_le_pow_right (Nat.succ_pos z) (Nat.lt_succ_iff.mp k.isLt))
    _ = (s + 1) * (z + 1) ^ s := by simp

/-- Equivalence between `Fin (taylorTermCount z s)` and pairs `(k, σ)` with `k : Fin (s + 1)`
and `σ : Fin k.val → Fin z`. -/
noncomputable def taylorIndexEquiv (z s : ℕ) :
    Fin (taylorTermCount z s) ≃ (k : Fin (s + 1)) × (Fin k.val → Fin z) :=
  finSigmaFinEquiv.symm.trans
    (Equiv.sigmaCongrRight fun k ↦
      (Fintype.equivFinOfCardEq (by simp)).symm)

namespace ANN

/-- Single monomial product branch for index `r : Fin (taylorTermCount z s)`, extended to the
common depth `(s + 1) * (m + 2) + 1`. -/
noncomputable def taylorBranch (z s m : ℕ) (r : Fin (taylorTermCount z s)) : ANN :=
  extendDepth (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m) ((s + 1) * (m + 2) + 1)

@[simp, grind =] lemma inDim_taylorBranch (z s m : ℕ) (r : Fin (taylorTermCount z s)) :
    (taylorBranch z s m r).inDim = (taylorIndexEquiv z s r).1.val + 1 := rfl

@[simp, grind =] lemma outDim_taylorBranch (z s m : ℕ) (r : Fin (taylorTermCount z s)) :
    (taylorBranch z s m r).outDim = 1 := rfl

lemma length_taylorBranch (z s m : ℕ) (r : Fin (taylorTermCount z s)) :
    (taylorBranch z s m r).length = (s + 1) * (m + 2) + 1 := by
  refine length_extendDepth _ ?_
  have hle := length_prodUnitRelu_le ((taylorIndexEquiv z s r).1.val + 1) m
  have hk : (taylorIndexEquiv z s r).1.val + 1 ≤ s + 1 :=
    Nat.succ_le_succ (Nat.lt_succ_iff.mp (taylorIndexEquiv z s r).1.isLt)
  exact le_trans hle (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1)

/-- Parallelized product network across all `taylorTermCount z s` Taylor monomials. -/
noncomputable def taylorParRelu (z s m : ℕ) : ANN :=
  parallelize ((s + 1) * (m + 2) + 1) (taylorBranch z s m)

@[simp, grind =] lemma inDim_taylorParRelu (z s m : ℕ) :
    (taylorParRelu z s m).inDim = ∑ r : Fin (taylorTermCount z s), (taylorBranch z s m r).inDim :=
  inDim_parallelize _ _

@[simp, grind =] lemma outDim_taylorParRelu (z s m : ℕ) :
    (taylorParRelu z s m).outDim = taylorTermCount z s := by
  rw [taylorParRelu, outDim_parallelize (length_taylorBranch z s m)]
  simp

@[simp, grind =] lemma length_taylorParRelu (z s m : ℕ) :
    (taylorParRelu z s m).length = (s + 1) * (m + 2) + 1 :=
  length_parallelize (Nat.succ_pos _) _

lemma maxHiddenWidth_taylorParRelu_le (z s m : ℕ) :
    (taylorParRelu z s m).maxHiddenWidth ≤ taylorTermCount z s * (2 * s + 12) := by
  rw [maxHiddenWidth_le_iff]
  intro k hk₁ hk₂
  rw [length_taylorParRelu] at hk₂
  rw [taylorParRelu, dimAt_parallelize (Nat.succ_pos _) (taylorBranch z s m) (le_of_lt hk₂)]
  have hbr : ∀ r : Fin (taylorTermCount z s), (taylorBranch z s m r).dimAt k ≤ 2 * s + 12 := by
    intro r
    have hdm : (taylorBranch z s m r).dimAt k ≤ (taylorBranch z s m r).maxHiddenWidth :=
      dimAt_le_maxHiddenWidth _ hk₁ (by rw [length_taylorBranch]; exact hk₂)
    have hw : (taylorBranch z s m r).maxHiddenWidth ≤
        max (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).maxHiddenWidth (2 * 1) :=
      maxHiddenWidth_extendDepth_le _ _
    have hpu : (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).maxHiddenWidth ≤
        2 * ((taylorIndexEquiv z s r).1.val + 1) + 10 :=
      maxHiddenWidth_prodUnitRelu_le _ m
    have hdeg : (taylorIndexEquiv z s r).1.val ≤ s :=
      Nat.lt_succ_iff.mp (taylorIndexEquiv z s r).1.isLt
    omega
  calc ∑ r : Fin (taylorTermCount z s), (taylorBranch z s m r).dimAt k
      ≤ ∑ _r : Fin (taylorTermCount z s), (2 * s + 12) := Finset.sum_le_sum fun r _ ↦ hbr r
    _ = taylorTermCount z s * (2 * s + 12) := by simp

/-- Input-selection matrix mapping `(a, Δ) ∈ ℝ^{M + z}` to the stacked monomial inputs
`(B₀⁻¹ * a_r, Δ_{σ_r 0}, ..., Δ_{σ_r (k_r - 1)})`. -/
noncomputable def taylorSelMat (z s m : ℕ) (B₀ : ℝ) :
    Matrix (Fin (∑ r : Fin (taylorTermCount z s), (taylorBranch z s m r).inDim))
      (Fin (taylorTermCount z s + z)) ℝ :=
  Matrix.of fun row col ↦
    let p := finSigmaFinEquiv.symm row
    let r := p.1
    Fin.cases
      (Fin.addCases (fun r' ↦ if r' = r then B₀⁻¹ else 0) (fun _ ↦ 0) col)
      (fun q ↦ Fin.addCases (fun _ ↦ 0)
        (fun j ↦ if j = (taylorIndexEquiv z s r).2 q then 1 else 0) col)
      (Fin.cast (inDim_taylorBranch z s m r) p.2)

/-- Summation row matrix scaling the `M` monomial outputs by `B₀` and summing them. -/
def taylorSumMat (z s : ℕ) (B₀ : ℝ) : Matrix (Fin 1) (Fin (taylorTermCount z s)) ℝ :=
  Matrix.of fun _ _ ↦ B₀

/-- Inner parallel monomial evaluation network `ℝ^{M + z} → ℝ^M` formed by composing
`taylorParRelu z s m` with the linear input-selection layer `taylorSelMat z s m B₀`. -/
noncomputable def taylorInnerRelu (z s m : ℕ) (B₀ : ℝ) : ANN :=
  comp (taylorParRelu z s m) (matrixANN (taylorSelMat z s m B₀))
    ((inDim_taylorParRelu z s m).trans (outDim_matrixANN (taylorSelMat z s m B₀)).symm)

@[simp, grind =] lemma inDim_taylorInnerRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorInnerRelu z s m B₀).inDim = taylorTermCount z s + z := rfl

@[simp, grind =] lemma outDim_taylorInnerRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorInnerRelu z s m B₀).outDim = taylorTermCount z s := by
  rw [taylorInnerRelu, outDim_comp, outDim_taylorParRelu]

lemma length_taylorInnerRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorInnerRelu z s m B₀).length = (s + 1) * (m + 2) + 1 := by
  rw [taylorInnerRelu, length_comp, length_taylorParRelu, length_matrixANN]
  omega

lemma maxHiddenWidth_taylorInnerRelu_le (z s m : ℕ) (B₀ : ℝ) :
    (taylorInnerRelu z s m B₀).maxHiddenWidth ≤ taylorTermCount z s * (2 * s + 12) := by
  rw [taylorInnerRelu, maxHiddenWidth_comp, maxHiddenWidth_matrixANN]
  have hpar := maxHiddenWidth_taylorParRelu_le z s m
  omega

/-- Unclipped Taylor polynomial evaluation network `ℝ^{M + z} → ℝ¹` computing
`B₀ * ∑_r prodUnitRelu (k_r + 1) m (a_r / B₀, Δ_{σ_r 0}, ..., Δ_{σ_r (k_r - 1)})`. -/
noncomputable def taylorPolyRelu (z s m : ℕ) (B₀ : ℝ) : ANN :=
  comp (matrixANN (taylorSumMat z s B₀)) (taylorInnerRelu z s m B₀)
    ((inDim_matrixANN (taylorSumMat z s B₀)).trans (outDim_taylorInnerRelu z s m B₀).symm)

@[simp, grind =] lemma inDim_taylorPolyRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorPolyRelu z s m B₀).inDim = taylorTermCount z s + z := rfl

@[simp, grind =] lemma outDim_taylorPolyRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorPolyRelu z s m B₀).outDim = 1 := rfl

lemma length_taylorPolyRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorPolyRelu z s m B₀).length = (s + 1) * (m + 2) + 1 := by
  rw [taylorPolyRelu, length_comp, length_matrixANN, length_taylorInnerRelu]
  omega

lemma maxHiddenWidth_taylorPolyRelu_le (z s m : ℕ) (B₀ : ℝ) :
    (taylorPolyRelu z s m B₀).maxHiddenWidth ≤ taylorTermCount z s * (2 * s + 12) := by
  rw [taylorPolyRelu, maxHiddenWidth_comp, maxHiddenWidth_matrixANN]
  have hin := maxHiddenWidth_taylorInnerRelu_le z s m B₀
  omega

/-- Stage-3 polynomial evaluation network `ℝ^{M + z} → ℝ¹` that receives `(a_0, ..., a_{M-1}, Δ)`
with `a_r ∈ [-B₀, B₀]` and `Δ_j ∈ [-1, 1]`, computes `B₀ * ∑_r prodUnitRelu (k_r + 1) m` on
`(a_r / B₀, Δ_{σ_r 0}, ..., Δ_{σ_r (k_r - 1)})`, and clips the result to `[-B₀, B₀]`. -/
noncomputable def taylorEvalRelu (z s m : ℕ) (B₀ : ℝ) : ANN :=
  comp (clipRelu B₀) (taylorPolyRelu z s m B₀)
    ((inDim_clipRelu B₀).trans (outDim_taylorPolyRelu z s m B₀).symm)

@[simp, grind =] lemma inDim_taylorEvalRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorEvalRelu z s m B₀).inDim = taylorTermCount z s + z := rfl

@[simp, grind =] lemma outDim_taylorEvalRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorEvalRelu z s m B₀).outDim = 1 := rfl

lemma length_taylorEvalRelu (z s m : ℕ) (B₀ : ℝ) :
    (taylorEvalRelu z s m B₀).length = (s + 1) * (m + 2) + 2 := by
  rw [taylorEvalRelu, length_comp, length_clipRelu, length_taylorPolyRelu]
  omega

lemma maxHiddenWidth_taylorEvalRelu_le (z s m : ℕ) (B₀ : ℝ) :
    (taylorEvalRelu z s m B₀).maxHiddenWidth ≤
      taylorTermCount z s * (2 * s + 12) + 2 := by
  rw [taylorEvalRelu, maxHiddenWidth_comp, maxHiddenWidth_clipRelu]
  have hpoly := maxHiddenWidth_taylorPolyRelu_le z s m B₀
  omega

lemma paramCount_taylorEvalRelu_le (z s m : ℕ) (B₀ : ℝ) :
    (taylorEvalRelu z s m B₀).paramCount ≤
      (taylorTermCount z s * (2 * s + 12) + 2) * (taylorTermCount z s + z + 1) +
        ((taylorTermCount z s * (2 * s + 12) + 2) ^ 2 +
          (taylorTermCount z s * (2 * s + 12) + 2)) * ((s + 1) * (m + 2)) +
        (taylorTermCount z s * (2 * s + 12) + 3) := by
  have hlen : (taylorEvalRelu z s m B₀).length = (s + 1) * (m + 2) + 2 :=
    length_taylorEvalRelu z s m B₀
  have hhid : (taylorEvalRelu z s m B₀).hiddenLength = (s + 1) * (m + 2) + 1 := by
    rw [hiddenLength_def, hlen]; omega
  have hgen := (taylorEvalRelu z s m B₀).paramCount_le_of_maxHiddenWidth rfl (by omega)
  have hw := maxHiddenWidth_taylorEvalRelu_le z s m B₀
  rw [inDim_taylorEvalRelu, hhid] at hgen
  have hsub : (s + 1) * (m + 2) + 1 - 1 = (s + 1) * (m + 2) := by omega
  rw [hsub] at hgen
  set W := (taylorEvalRelu z s m B₀).maxHiddenWidth
  set U := taylorTermCount z s * (2 * s + 12) + 2
  have hsq : W ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hw 2
  have h1 : W * (taylorTermCount z s + z + 1) ≤ U * (taylorTermCount z s + z + 1) :=
    Nat.mul_le_mul_right _ hw
  have h2 : (W ^ 2 + W) * ((s + 1) * (m + 2)) ≤ (U ^ 2 + U) * ((s + 1) * (m + 2)) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hsq hw)
  have h3 : W + 1 ≤ taylorTermCount z s * (2 * s + 12) + 3 := by omega
  omega

/-- Global output bound for `taylorEvalRelu z s m B₀` on any input vector. -/
theorem abs_realizeAt_taylorEvalRelu_le (z s m : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (v : Fin (taylorTermCount z s + z) → ℝ) :
    |(taylorEvalRelu z s m B₀).realizeAt relu (inDim_taylorEvalRelu z s m B₀)
        (outDim_taylorEvalRelu z s m B₀) v 0| ≤ B₀ := by
  have hcomp :
      (taylorEvalRelu z s m B₀).realizeAt relu (inDim_taylorEvalRelu z s m B₀)
          (outDim_taylorEvalRelu z s m B₀) v =
        (clipRelu B₀).realizeAt relu (inDim_clipRelu B₀) (outDim_clipRelu B₀)
          ((taylorPolyRelu z s m B₀).realizeAt relu
            (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀) v) :=
    realizeAt_comp (clipRelu B₀) (taylorPolyRelu z s m B₀)
      ((inDim_clipRelu B₀).trans (outDim_taylorPolyRelu z s m B₀).symm) relu
      (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀)
      (inDim_clipRelu B₀) (outDim_clipRelu B₀) v
  rw [congrFun hcomp 0]
  exact abs_realizeAt_clipRelu_le hB₀ _

/-- Exact realization formula for `taylorPolyRelu z s m B₀` in terms of `prodUnitRelu`. -/
lemma realizeAt_taylorPolyRelu (z s m : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (Δ : Fin z → ℝ) :
    (taylorPolyRelu z s m B₀).realizeAt relu
        (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀) (Fin.append a Δ) 0 =
      B₀ * ∑ r : Fin (taylorTermCount z s),
        (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
          (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m)
          (Fin.cons (B₀⁻¹ * a r) (fun q ↦ Δ ((taylorIndexEquiv z s r).2 q))) 0 := by
  let v : (r : Fin (taylorTermCount z s)) → Fin (taylorBranch z s m r).inDim → ℝ := fun r ↦
    Fin.cons (B₀⁻¹ * a r) (fun q ↦ Δ ((taylorIndexEquiv z s r).2 q))
  have hsel : (taylorSelMat z s m B₀).mulVec (Fin.append a Δ) = sigmaConcatVec v := by
    ext row
    obtain ⟨⟨r, idx⟩, rfl⟩ := finSigmaFinEquiv.surjective row
    rw [sigmaConcatVec_apply]
    simp only [taylorSelMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Equiv.symm_apply_apply]
    dsimp only [v]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    let idx' : Fin ((taylorIndexEquiv z s r).1.val + 1) :=
      Fin.cast (inDim_taylorBranch z s m r) idx
    change (∑ x : Fin (taylorTermCount z s),
        Fin.cases (if x = r then B₀⁻¹ else 0) (fun _ ↦ 0) idx' *
          Fin.append a Δ (Fin.castAdd z x)) +
      (∑ x : Fin z,
        Fin.cases 0 (fun q ↦ if x = (taylorIndexEquiv z s r).2 q then 1 else 0) idx' *
          Fin.append a Δ (Fin.natAdd (taylorTermCount z s) x)) =
      (Fin.cons (B₀⁻¹ * a r) (fun q ↦ Δ ((taylorIndexEquiv z s r).2 q)) :
        Fin ((taylorIndexEquiv z s r).1.val + 1) → ℝ) idx'
    refine Fin.cases ?_ (fun q ↦ ?_) idx'
    · simp only [Fin.cases_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.cons_zero]
      rw [Finset.sum_eq_single r]
      · simp [Fin.append_left]
      · intro r' _ hr'; simp [hr']
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · simp only [Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add, Fin.cons_succ]
      rw [Finset.sum_eq_single ((taylorIndexEquiv z s r).2 q)]
      · simp [Fin.append_right]
      · intro j _ hj; simp [hj]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
  have hcomp1 :
      (taylorPolyRelu z s m B₀).realizeAt relu
          (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀) (Fin.append a Δ) =
        (matrixANN (taylorSumMat z s B₀)).realizeAt relu
          (inDim_matrixANN (taylorSumMat z s B₀)) (outDim_matrixANN (taylorSumMat z s B₀))
          ((taylorInnerRelu z s m B₀).realizeAt relu
            (inDim_taylorInnerRelu z s m B₀) (outDim_taylorInnerRelu z s m B₀) (Fin.append a Δ)) :=
    realizeAt_comp (matrixANN (taylorSumMat z s B₀)) (taylorInnerRelu z s m B₀)
      ((inDim_matrixANN (taylorSumMat z s B₀)).trans (outDim_taylorInnerRelu z s m B₀).symm) relu
      (inDim_taylorInnerRelu z s m B₀) (outDim_taylorInnerRelu z s m B₀)
      (inDim_matrixANN (taylorSumMat z s B₀)) (outDim_matrixANN (taylorSumMat z s B₀))
      (Fin.append a Δ)
  have hcomp2 :
      (taylorInnerRelu z s m B₀).realizeAt relu
          (inDim_taylorInnerRelu z s m B₀) (outDim_taylorInnerRelu z s m B₀) (Fin.append a Δ) =
        (taylorParRelu z s m).realizeAt relu
          (inDim_taylorParRelu z s m) (outDim_taylorParRelu z s m)
          ((matrixANN (taylorSelMat z s m B₀)).realizeAt relu
            (inDim_matrixANN (taylorSelMat z s m B₀)) (outDim_matrixANN (taylorSelMat z s m B₀))
            (Fin.append a Δ)) :=
    realizeAt_comp (taylorParRelu z s m) (matrixANN (taylorSelMat z s m B₀))
      ((inDim_taylorParRelu z s m).trans (outDim_matrixANN (taylorSelMat z s m B₀)).symm) relu
      (inDim_matrixANN (taylorSelMat z s m B₀)) (outDim_matrixANN (taylorSelMat z s m B₀))
      (inDim_taylorParRelu z s m) (outDim_taylorParRelu z s m) (Fin.append a Δ)
  rw [congrFun hcomp1 0, hcomp2]
  have hsel_ann :
      (matrixANN (taylorSelMat z s m B₀)).realizeAt relu
        (inDim_matrixANN (taylorSelMat z s m B₀))
        (outDim_matrixANN (taylorSelMat z s m B₀)) (Fin.append a Δ) = sigmaConcatVec v := by
    change (matrixANN (taylorSelMat z s m B₀)).realize relu (Fin.append a Δ) = sigmaConcatVec v
    rw [realize_matrixANN, hsel]
  rw [hsel_ann]
  have hpar_eval :
      (taylorParRelu z s m).realizeAt relu
          (inDim_taylorParRelu z s m) (outDim_taylorParRelu z s m) (sigmaConcatVec v) =
        fun r : Fin (taylorTermCount z s) ↦
          (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
            (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0 := by
    ext r
    have hL := length_taylorBranch z s m
    have hp := realize_parallelize (L := (s + 1) * (m + 2) + 1) (Φ := taylorBranch z s m) hL
      relu v
    let z0 : Fin (taylorBranch z s m r).outDim := Fin.cast (outDim_taylorBranch z s m r).symm 0
    have h1 :
        (taylorParRelu z s m).realizeAt relu
            (inDim_taylorParRelu z s m) (outDim_taylorParRelu z s m) (sigmaConcatVec v) r =
          (taylorBranch z s m r).realize relu (v r) z0 := by
      have hout_sum :
          (taylorParRelu z s m).outDim =
            ∑ k : Fin (taylorTermCount z s), (taylorBranch z s m k).outDim :=
        outDim_parallelize hL
      have hcast :
          ((taylorParRelu z s m).realize relu (sigmaConcatVec v))
              (Fin.cast (outDim_taylorParRelu z s m).symm r) =
            (sigmaConcatVec fun k ↦ (taylorBranch z s m k).realize relu (v k))
              (Fin.cast hout_sum (Fin.cast (outDim_taylorParRelu z s m).symm r)) :=
        (congrFun hp (Fin.cast (outDim_taylorParRelu z s m).symm r)).trans
          (castVec_apply hout_sum _ _)
      have h3 :
          (Fin.cast hout_sum (Fin.cast (outDim_taylorParRelu z s m).symm r) :
            Fin (∑ k : Fin (taylorTermCount z s), (taylorBranch z s m k).outDim)) =
          finSigmaFinEquiv (Sigma.mk r z0) := by
        apply Fin.ext
        have hval := finSigmaFinEquiv_val_of_const (m := 1)
          (fun k ↦ outDim_taylorBranch z s m k) r z0
        have hprod : (finProdFinEquiv (r, z0.cast (outDim_taylorBranch z s m r)) : ℕ) = r.val := by
          rw [finProdFinEquiv_apply_val]
          simp
        simp only [Fin.val_cast]
        rw [hval, hprod]
      change ((taylorParRelu z s m).realize relu (sigmaConcatVec v))
        (Fin.cast (outDim_taylorParRelu z s m).symm r) = _
      rw [hcast, h3, sigmaConcatVec_apply]
    rw [h1]
    exact congrFun (realize_extendDepth
      (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m) ((s + 1) * (m + 2) + 1) (v r)) z0
  rw [hpar_eval]
  have hsum_ann :
      ∀ w : Fin (taylorTermCount z s) → ℝ,
        (matrixANN (taylorSumMat z s B₀)).realizeAt relu
            (inDim_matrixANN (taylorSumMat z s B₀)) (outDim_matrixANN (taylorSumMat z s B₀)) w 0 =
          B₀ * ∑ r : Fin (taylorTermCount z s), w r := fun w ↦ by
    have hmat := congrFun (realize_matrixANN (taylorSumMat z s B₀) relu w) (0 : Fin 1)
    change (matrixANN (taylorSumMat z s B₀)).realize relu w (0 : Fin 1) = _
    rw [hmat]
    simp only [taylorSumMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.mul_sum]
  exact hsum_ann _

/-- Realization and error bound for `taylorEvalRelu z s m B₀`: on inputs `(a, Δ)` with
`|a r| ≤ B₀` and `|Δ j| ≤ 1`, the output is bounded by `B₀`, and if `|t| ≤ B₀`, its error
against `∑ r, a r * ∏ q, Δ ((e r).2 q)` is at most `B₀ * M * (s + 1) * 2 * 4⁻¹ ^ (m + 1)`. -/
theorem realizeAt_taylorEvalRelu_spec (z s m : ℕ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (a : Fin (taylorTermCount z s) → ℝ) (ha : ∀ r, |a r| ≤ B₀)
    (Δ : Fin z → ℝ) (hΔ : ∀ j, |Δ j| ≤ 1) :
    |(taylorEvalRelu z s m B₀).realizeAt relu (inDim_taylorEvalRelu z s m B₀)
        (outDim_taylorEvalRelu z s m B₀) (Fin.append a Δ) 0| ≤ B₀ ∧
    ∀ {t : ℝ}, |t| ≤ B₀ →
      |(taylorEvalRelu z s m B₀).realizeAt relu (inDim_taylorEvalRelu z s m B₀)
          (outDim_taylorEvalRelu z s m B₀) (Fin.append a Δ) 0 - t| ≤
        |∑ r : Fin (taylorTermCount z s),
            a r * (∏ q : Fin (taylorIndexEquiv z s r).1.val,
              Δ ((taylorIndexEquiv z s r).2 q)) - t| +
        B₀ * (taylorTermCount z s : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) := by
  have hnet_eq :
      (taylorEvalRelu z s m B₀).realizeAt relu (inDim_taylorEvalRelu z s m B₀)
          (outDim_taylorEvalRelu z s m B₀) (Fin.append a Δ) 0 =
        (clipRelu B₀).realizeAt relu (inDim_clipRelu B₀) (outDim_clipRelu B₀)
          ((taylorPolyRelu z s m B₀).realizeAt relu
            (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀)
            (Fin.append a Δ)) 0 :=
    congrFun
      (realizeAt_comp (clipRelu B₀) (taylorPolyRelu z s m B₀)
        ((inDim_clipRelu B₀).trans (outDim_taylorPolyRelu z s m B₀).symm) relu
        (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀)
        (inDim_clipRelu B₀) (outDim_clipRelu B₀) (Fin.append a Δ)) 0
  rw [hnet_eq]
  constructor
  · exact abs_realizeAt_clipRelu_le (le_of_lt hB₀) _
  · intro t ht
    have hclip := abs_realizeAt_clipRelu_sub_le (le_of_lt hB₀)
      ((taylorPolyRelu z s m B₀).realizeAt relu
        (inDim_taylorPolyRelu z s m B₀) (outDim_taylorPolyRelu z s m B₀) (Fin.append a Δ)) ht
    refine le_trans hclip ?_
    rw [realizeAt_taylorPolyRelu]
    let v : (r : Fin (taylorTermCount z s)) → Fin ((taylorIndexEquiv z s r).1.val + 1) → ℝ :=
      fun r ↦ Fin.cons (B₀⁻¹ * a r) (fun q ↦ Δ ((taylorIndexEquiv z s r).2 q))
    set exactSum : ℝ :=
      ∑ r : Fin (taylorTermCount z s),
        a r * ∏ q : Fin (taylorIndexEquiv z s r).1.val, Δ ((taylorIndexEquiv z s r).2 q)
    have htri :
        |B₀ * (∑ r : Fin (taylorTermCount z s),
            (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
              (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0) - t| ≤
          |exactSum - t| +
          |B₀ * (∑ r : Fin (taylorTermCount z s),
            (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
              (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0) - exactSum| := by
      have := abs_add_le (exactSum - t)
        (B₀ * (∑ r : Fin (taylorTermCount z s),
          (prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
            (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0) - exactSum)
      simpa [sub_add_sub_cancel'] using this
    refine le_trans htri (add_le_add_right ?_ _)
    have hexact_eq :
        exactSum = B₀ * ∑ r : Fin (taylorTermCount z s),
          ∏ i : Fin ((taylorIndexEquiv z s r).1.val + 1), v r i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [v, Fin.cons_zero, Fin.cons_succ]
      have hne : B₀ ≠ 0 := ne_of_gt hB₀
      field_simp [hne]
    rw [hexact_eq, ← mul_sub, abs_mul, abs_of_pos hB₀, ← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin (taylorTermCount z s),
        |(prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
            (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0 -
          ∏ i : Fin ((taylorIndexEquiv z s r).1.val + 1), v r i| ≤
        ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) := fun r ↦ by
      have hv_bd : ∀ i : Fin ((taylorIndexEquiv z s r).1.val + 1), |v r i| ≤ 1 := fun i ↦ by
        refine Fin.cases ?_ (fun q ↦ hΔ ((taylorIndexEquiv z s r).2 q)) i
        simp only [v, Fin.cons_zero, abs_mul, abs_inv, abs_of_pos hB₀]
        rw [inv_mul_le_iff₀ hB₀, mul_one]
        exact ha r
      have hspec := (realizeAt_prodUnitRelu_spec _ m (v r) hv_bd).2
      have hdeg : (((taylorIndexEquiv z s r).1.val + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (taylorIndexEquiv z s r).1.isLt)
      have h2pow : (0 : ℝ) ≤ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by positivity
      calc |(prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
              (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0 -
            ∏ i : Fin ((taylorIndexEquiv z s r).1.val + 1), v r i|
          ≤ (((taylorIndexEquiv z s r).1.val + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := hspec
        _ ≤ ((s + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right hdeg h2pow
        _ = ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) := by ring
    calc B₀ * |∑ r : Fin (taylorTermCount z s),
            ((prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
              (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0 -
              ∏ i : Fin ((taylorIndexEquiv z s r).1.val + 1), v r i)|
        ≤ B₀ * ∑ r : Fin (taylorTermCount z s),
            |(prodUnitRelu ((taylorIndexEquiv z s r).1.val + 1) m).realizeAt relu
              (inDim_prodUnitRelu _ m) (outDim_prodUnitRelu _ m) (v r) 0 -
              ∏ i : Fin ((taylorIndexEquiv z s r).1.val + 1), v r i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hB₀)
      _ ≤ B₀ * ∑ _r : Fin (taylorTermCount z s), (((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (le_of_lt hB₀)
      _ = B₀ * (taylorTermCount z s : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) := by
          simp [Finset.sum_const]; ring

/-- Param-count helper for `parallel₂`: upper bound via `maxHiddenWidth` and `length` when
`Φ₁.length = Φ₂.length` and `2 ≤ Φ₁.length`. -/
lemma paramCount_parallel₂_le_of_maxHiddenWidth (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length)
    (hlen : 2 ≤ Φ₁.length) :
    (parallel₂ Φ₁ Φ₂ h).paramCount ≤
      (Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth) * (Φ₁.inDim + Φ₂.inDim + 1) +
      ((Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth) ^ 2 +
        (Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth)) * (Φ₁.hiddenLength - 1) +
      (Φ₁.outDim + Φ₂.outDim) * (Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth + 1) := by
  have hhid : 1 ≤ (parallel₂ Φ₁ Φ₂ h).hiddenLength := by
    rw [hiddenLength_def, length_parallel₂]; omega
  have hgen := (parallel₂ Φ₁ Φ₂ h).paramCount_le_of_maxHiddenWidth_gen hhid
  have hw : (parallel₂ Φ₁ Φ₂ h).maxHiddenWidth ≤ Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth :=
    maxHiddenWidth_parallel₂_le Φ₁ Φ₂ h
  have hhl : (parallel₂ Φ₁ Φ₂ h).hiddenLength = Φ₁.hiddenLength := by
    rw [hiddenLength_def, hiddenLength_def, length_parallel₂]
  rw [inDim_parallel₂, outDim_parallel₂, hhl] at hgen
  set W := (parallel₂ Φ₁ Φ₂ h).maxHiddenWidth
  set U := Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth
  have hsq : W ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hw 2
  nlinarith

end ANN

/-! ### Main Deep ReLU Hölder Approximation Theorem -/

private lemma holder_paramCount_algebra {z s m M K W p1 p2 p3 p12 pΦ : ℕ}
    (hz : 1 ≤ z) (hK : 1 ≤ K) (hW_pos : 1 ≤ W)
    (hWsq_le : W ^ 2 ≤ 4 * K ^ z) (hW_le : W ≤ 2 * K ^ z)
    (hp1 : p1 ≤ 4 * z * (z + 1) * K + (z + 1))
    (hp2 : p2 ≤ ((M + 4) * W + 2 * z + 2) * (z + 2) +
      (((M + 4) * W + 2 * z + 2) ^ 2 + ((M + 4) * W + 2 * z + 2)) * 3 +
      (M + z) * ((M + 4) * W + 2 * z + 3))
    (hp3 : p3 ≤ (M * (2 * s + 12) + 2) * (M + z + 1) +
      ((M * (2 * s + 12) + 2) ^ 2 + (M * (2 * s + 12) + 2)) * ((s + 1) * (m + 2)) +
      (M * (2 * s + 12) + 3))
    (hc12 : p12 ≤ 2 * (p2 + p1))
    (hc123 : pΦ ≤ 2 * (p3 + p12)) :
    pΦ ≤ (64 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 + 1600 * (M + z + 4) ^ 2) *
      (K ^ z + m + 1) := by
  have hle_sq : ∀ n : ℕ, n ≤ n ^ 2 := fun n ↦ by rw [sq]; exact Nat.le_mul_self n
  have hKz_pos : 1 ≤ K ^ z := Nat.one_le_pow z K hK
  have hK_le_Kz : K ≤ K ^ z := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ z := Nat.pow_le_pow_right hK hz
  have hp1' : p1 ≤ 5 * (z + 1) ^ 2 * K ^ z := by
    have ha1 : 4 * z * (z + 1) * K ≤ 4 * (z + 1) ^ 2 * K ^ z := by
      have h1 : 4 * z * (z + 1) ≤ 4 * (z + 1) ^ 2 := by
        calc 4 * z * (z + 1) ≤ 4 * (z + 1) * (z + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ z))
          _ = 4 * (z + 1) ^ 2 := by ring
      exact Nat.mul_le_mul h1 hK_le_Kz
    have ha2 : z + 1 ≤ (z + 1) ^ 2 * K ^ z :=
      le_trans (hle_sq (z + 1)) (Nat.le_mul_of_pos_right _ hKz_pos)
    have hsum : 4 * (z + 1) ^ 2 * K ^ z + (z + 1) ^ 2 * K ^ z = 5 * (z + 1) ^ 2 * K ^ z := by
      ring
    omega
  have hp2' : p2 ≤ 160 * (M + z + 4) ^ 2 * K ^ z := by
    set B := (M + 4) * W + 2 * z + 2
    set D := M + z + 4
    have hD_pos : 1 ≤ D := by omega
    have hB_le : B ≤ 2 * D * W := by
      calc B = (M + 4) * W + (2 * z + 2) := rfl
        _ ≤ (M + 4) * W + (2 * z + 2) * W :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right (2 * z + 2) hW_pos) _
        _ = (M + 4 + (2 * z + 2)) * W := (Nat.add_mul (M + 4) (2 * z + 2) W).symm
        _ ≤ (2 * D) * W := Nat.mul_le_mul_right W (by omega)
    have hBsq : B ^ 2 ≤ 16 * D ^ 2 * K ^ z := by
      calc B ^ 2 ≤ (2 * D * W) ^ 2 := Nat.pow_le_pow_left hB_le 2
        _ = 4 * D ^ 2 * W ^ 2 := by ring
        _ ≤ 4 * D ^ 2 * (4 * K ^ z) := Nat.mul_le_mul_left _ hWsq_le
        _ = 16 * D ^ 2 * K ^ z := by ring
    have hB_Kz : B ≤ 4 * D * K ^ z := by
      calc B ≤ 2 * D * W := hB_le
        _ ≤ 2 * D * (2 * K ^ z) := Nat.mul_le_mul_left _ hW_le
        _ = 4 * D * K ^ z := by ring
    have hB_D : B * (z + 2) ≤ 4 * D ^ 2 * K ^ z := by
      calc B * (z + 2) ≤ (4 * D * K ^ z) * D := Nat.mul_le_mul hB_Kz (by omega)
        _ = 4 * D ^ 2 * K ^ z := by ring
    have hB_mid : (B ^ 2 + B) * 3 ≤ (16 * D ^ 2 * K ^ z + 4 * D ^ 2 * K ^ z) * 3 := by
      have hBD : B ≤ 4 * D ^ 2 * K ^ z :=
        le_trans hB_Kz (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (hle_sq D)))
      exact Nat.mul_le_mul_right 3 (Nat.add_le_add hBsq hBD)
    have hB_out : (M + z) * (B + 1) ≤ 5 * D ^ 2 * K ^ z := by
      have hDK : 1 ≤ D * K ^ z := Nat.mul_le_mul hD_pos hKz_pos
      have hBp1 : B + 1 ≤ 5 * D * K ^ z := by
        calc B + 1 ≤ 4 * D * K ^ z + D * K ^ z := Nat.add_le_add hB_Kz hDK
          _ = 5 * D * K ^ z := by ring
      calc (M + z) * (B + 1) ≤ D * (5 * D * K ^ z) := Nat.mul_le_mul (by omega) hBp1
        _ = 5 * D ^ 2 * K ^ z := by ring
    have htot :
        4 * D ^ 2 * K ^ z + (16 * D ^ 2 * K ^ z + 4 * D ^ 2 * K ^ z) * 3 + 5 * D ^ 2 * K ^ z =
          69 * D ^ 2 * K ^ z := by ring
    have hstage2_le : p2 ≤ 69 * D ^ 2 * K ^ z := by
      have := le_trans hp2 (Nat.add_le_add (Nat.add_le_add hB_D hB_mid) hB_out)
      rw [htot] at this
      exact this
    exact le_trans hstage2_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hp3' : p3 ≤ 16 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 * (m + 1) := by
    set U := M * (2 * s + 12) + 2
    set E := M + z + 1
    set F := 2 * s + 12
    have hE_pos : 1 ≤ E := by omega
    have hF_pos : 1 ≤ F := by omega
    have hU_le : U ≤ E * F := by
      have hM1 : M + 1 ≤ E := by omega
      have h2F : 2 ≤ F := by omega
      calc U = M * F + 2 := rfl
        _ ≤ M * F + F := Nat.add_le_add_left h2F _
        _ = (M + 1) * F := by ring
        _ ≤ E * F := Nat.mul_le_mul_right F hM1
    have hUsq : U ^ 2 ≤ E ^ 2 * F ^ 2 := by
      calc U ^ 2 ≤ (E * F) ^ 2 := Nat.pow_le_pow_left hU_le 2
        _ = E ^ 2 * F ^ 2 := by ring
    have hU_EF2 : U ≤ E ^ 2 * F ^ 2 :=
      le_trans hU_le (Nat.mul_le_mul (hle_sq E) (hle_sq F))
    have h1 : U * E ≤ E ^ 2 * F ^ 2 := by
      calc U * E ≤ (E * F) * E := Nat.mul_le_mul_right E hU_le
        _ = E ^ 2 * F := by ring
        _ ≤ E ^ 2 * F ^ 2 := Nat.mul_le_mul_left _ (hle_sq F)
    have h2 : (U ^ 2 + U) * ((s + 1) * (m + 2)) ≤
        4 * E ^ 2 * (s + 1) * F ^ 2 * (m + 1) := by
      have hU2 : U ^ 2 + U ≤ 2 * E ^ 2 * F ^ 2 := by
        have : E ^ 2 * F ^ 2 + E ^ 2 * F ^ 2 = 2 * E ^ 2 * F ^ 2 := by ring
        omega
      have hm2 : (s + 1) * (m + 2) ≤ (s + 1) * (2 * (m + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      calc (U ^ 2 + U) * ((s + 1) * (m + 2))
          ≤ (2 * E ^ 2 * F ^ 2) * ((s + 1) * (2 * (m + 1))) := Nat.mul_le_mul hU2 hm2
        _ = 4 * E ^ 2 * (s + 1) * F ^ 2 * (m + 1) := by ring
    have h3 : M * F + 3 ≤ 2 * (E ^ 2 * F ^ 2) := by
      have h1EF : 1 ≤ E ^ 2 * F ^ 2 :=
        Nat.mul_le_mul (le_trans hE_pos (hle_sq E)) (le_trans hF_pos (hle_sq F))
      calc M * F + 3 = U + 1 := rfl
        _ ≤ E ^ 2 * F ^ 2 + E ^ 2 * F ^ 2 := Nat.add_le_add hU_EF2 h1EF
        _ = 2 * (E ^ 2 * F ^ 2) := by ring
    have hsm1 : 1 ≤ (s + 1) * (m + 1) := Nat.mul_le_mul (Nat.succ_pos s) (Nat.succ_pos m)
    have h1_sm : E ^ 2 * F ^ 2 ≤ E ^ 2 * (s + 1) * F ^ 2 * (m + 1) := by
      calc E ^ 2 * F ^ 2 = E ^ 2 * F ^ 2 * 1 := (mul_one _).symm
        _ ≤ E ^ 2 * F ^ 2 * ((s + 1) * (m + 1)) := Nat.mul_le_mul_left _ hsm1
        _ = E ^ 2 * (s + 1) * F ^ 2 * (m + 1) := by ring
    have htot3 : p3 ≤
        E ^ 2 * (s + 1) * F ^ 2 * (m + 1) +
        4 * E ^ 2 * (s + 1) * F ^ 2 * (m + 1) +
        2 * (E ^ 2 * (s + 1) * F ^ 2 * (m + 1)) := by
      refine le_trans hp3 (Nat.add_le_add (Nat.add_le_add (le_trans h1 h1_sm) h2) ?_)
      exact le_trans h3 (Nat.mul_le_mul_left 2 h1_sm)
    have hrw :
        E ^ 2 * (s + 1) * F ^ 2 * (m + 1) +
        4 * E ^ 2 * (s + 1) * F ^ 2 * (m + 1) +
        2 * (E ^ 2 * (s + 1) * F ^ 2 * (m + 1)) =
          7 * E ^ 2 * (s + 1) * F ^ 2 * (m + 1) := by ring
    rw [hrw] at htot3
    exact le_trans htot3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
  have hp12 : p1 + p2 ≤ 200 * (M + z + 4) ^ 2 * K ^ z := by
    have hsqz : (z + 1) ^ 2 ≤ (M + z + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hp1_D : p1 ≤ 5 * (M + z + 4) ^ 2 * K ^ z :=
      le_trans hp1' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hsqz))
    have hsum : 5 * (M + z + 4) ^ 2 * K ^ z + 160 * (M + z + 4) ^ 2 * K ^ z =
        165 * (M + z + 4) ^ 2 * K ^ z := by ring
    have := Nat.add_le_add hp1_D hp2'
    rw [hsum] at this
    exact le_trans this (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hΦ_comb :
      pΦ ≤ 2 * (16 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 * (m + 1)) +
        4 * (200 * (M + z + 4) ^ 2 * K ^ z) := by
    have h1 : pΦ ≤ 2 * p3 + 4 * (p1 + p2) := by omega
    exact le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_left 2 hp3') (Nat.mul_le_mul_left 4 hp12))
  set C1 := 64 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2
  set C2 := 1600 * (M + z + 4) ^ 2
  have hfin1 : 2 * (16 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 * (m + 1)) ≤
      C1 * (K ^ z + m + 1) := by
    calc 2 * (16 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 * (m + 1))
        = 32 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 * (m + 1) := by ring
      _ ≤ C1 * (m + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
      _ ≤ C1 * (K ^ z + m + 1) := Nat.mul_le_mul_left C1 (by omega)
  have hfin2 : 4 * (200 * (M + z + 4) ^ 2 * K ^ z) ≤ C2 * (K ^ z + m + 1) := by
    calc 4 * (200 * (M + z + 4) ^ 2 * K ^ z)
        = 800 * (M + z + 4) ^ 2 * K ^ z := by ring
      _ ≤ C2 * K ^ z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ C2 * (K ^ z + m + 1) := Nat.mul_le_mul_left C2 (by omega)
  calc pΦ
      ≤ C1 * (K ^ z + m + 1) + C2 * (K ^ z + m + 1) :=
        le_trans hΦ_comb (Nat.add_le_add hfin1 hfin2)
    _ = (C1 + C2) * (K ^ z + m + 1) := by ring

/-- **Main Deep ReLU Multivariate Hölder Approximation Theorem (off a trifling set).**

For every dimension `z ≥ 1`, smoothness `lam > 0` (`s := ⌊lam⌋₊`), radius `B₀ > 0`, function
`f ∈ InHolderClass z lam B₀`, grid resolution `K ≥ 1`, squaring accuracy `m ≥ 1`, and trifling
width `0 < δ`, letting `M := taylorTermCount z s = ∑_{k=0}^s z^k` and `W := Nat.sqrt (K^z) + 1`,
there exist a measurable set `Ω ⊆ unitCube z` of Lebesgue measure at most `z * K * δ` and a ReLU
neural network `Φ` with `Φ.inDim = z` and `Φ.outDim = 1` such that:
1. **Depth**: `Φ.length ≤ (s + 1) * (m + 2) + 9`,
2. **Width**: `Φ.maxHiddenWidth ≤ 2 * z * K + (M + 4) * W + M * (2 * s + 12) + 4 * M + 4 * z + 6`,
3. **Parameter count** (minimax optimal for ALL `z ≥ 1`, including `z = 1`):
   `Φ.paramCount ≤ C_P(z, s) * (K ^ z + m + 1)`, where
   `C_P(z, s) := 64 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 + 1600 * (M + z + 4) ^ 2`,
4. **Global output bound**: `∀ x, |Φ.realizeAt relu hin hout x.ofLp 0| ≤ B₀`,
5. **Uniform error off `Ω`**: for every `x ∈ unitCube z \ Ω`,
   `|Φ.realizeAt relu hin hout x.ofLp 0 - f x| ≤
     B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam) +
       (M : ℝ) * ((s + 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ m)`. -/
theorem exists_ann_holder_approx_off_trifling {z K m : ℕ} (hz : 1 ≤ z) (hK : 1 ≤ K)
    {lam B₀ δ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀) (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InHolderClass z lam B₀ f) :
    let s : ℕ := ⌊lam⌋₊
    let M : ℕ := taylorTermCount z s
    let W : ℕ := Nat.sqrt (K ^ z) + 1
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin z))) (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
      MeasurableSet Ω ∧
      Ω ⊆ unitCube z ∧
      volume Ω ≤ ENNReal.ofReal ((z : ℝ) * (K : ℝ) * δ) ∧
      Φ.length ≤ (s + 1) * (m + 2) + 9 ∧
      Φ.maxHiddenWidth ≤ 2 * z * K + (M + 4) * W + M * (2 * s + 12) + 4 * M + 4 * z + 6 ∧
      Φ.paramCount ≤
        (64 * (M + z + 1) ^ 2 * (s + 1) * (2 * s + 12) ^ 2 + 1600 * (M + z + 4) ^ 2) *
          (K ^ z + m + 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin z), |Φ.realizeAt relu hin hout x.ofLp 0| ≤ B₀) ∧
      (∀ x ∈ unitCube z \ Ω,
        |Φ.realizeAt relu hin hout x.ofLp 0 - f x| ≤
          B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam) +
            (M : ℝ) * ((s + 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ m)) := by
  intro s M W
  have hW_pos : 1 ≤ W := Nat.succ_pos _
  have hKz_lt_Wsq : K ^ z < W ^ 2 := by
    simpa [W, sq] using Nat.lt_succ_sqrt (K ^ z)
  have hWsq_le : W ^ 2 ≤ 4 * K ^ z := by
    have hsq : Nat.sqrt (K ^ z) * Nat.sqrt (K ^ z) ≤ K ^ z := Nat.sqrt_le (K ^ z)
    have hle : Nat.sqrt (K ^ z) ≤ K ^ z := Nat.sqrt_le_self (K ^ z)
    have hexp : W ^ 2 = Nat.sqrt (K ^ z) * Nat.sqrt (K ^ z) + 2 * Nat.sqrt (K ^ z) + 1 := by
      dsimp [W]; ring
    have hKz_pos : 1 ≤ K ^ z := Nat.one_le_pow z K hK
    omega
  have hW_le : W ≤ 2 * K ^ z := by
    have hle : Nat.sqrt (K ^ z) ≤ K ^ z := Nat.sqrt_le_self (K ^ z)
    have hKz_pos : 1 ≤ K ^ z := Nat.one_le_pow z K hK
    dsimp [W]; omega
  -- Construct the W × W lookup tables for all M Taylor coefficients
  let cellPoint : Fin W → Fin W → EuclideanSpace ℝ (Fin z) := fun a b ↦
    let idx := a.val * W + b.val
    WithLp.toLp 2 (fun j : Fin z ↦ ((decodeGridIndex z K idx j : ℕ) : ℝ) / K)
  have hcell_mem : ∀ a b : Fin W, cellPoint a b ∈ unitCube z := fun a b j ↦ by
    have hlt : decodeGridIndex z K (a.val * W + b.val) j < K :=
      Nat.mod_lt _ (by omega)
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    change (((decodeGridIndex z K (a.val * W + b.val) j : ℕ) : ℝ) / K) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hKpos),
      (div_le_one hKpos).mpr (by exact_mod_cast le_of_lt hlt)⟩
  let T : Fin M → Fin W → Fin W → ℝ := fun r a b ↦
    let k := (taylorIndexEquiv z s r).1.val
    let σ := (taylorIndexEquiv z s r).2
    (k.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ k f (cellPoint a b) (fun q ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ q))
  have hT_bound : ∀ r a b, |T r a b| ≤ B₀ := fun r a b ↦ by
    dsimp only [T]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hfac1 : ((taylorIndexEquiv z s r).1.val.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    have hbasis := abs_continuousMultilinear_basisFun_le
      (iteratedFDeriv ℝ (taylorIndexEquiv z s r).1.val f (cellPoint a b))
      (taylorIndexEquiv z s r).2
    have hderiv := hf.2.1 (taylorIndexEquiv z s r).1.val
      (Nat.lt_succ_iff.mp (taylorIndexEquiv z s r).1.isLt) (cellPoint a b) (hcell_mem a b)
    calc ((taylorIndexEquiv z s r).1.val.factorial : ℝ)⁻¹ *
            |iteratedFDeriv ℝ (taylorIndexEquiv z s r).1.val f (cellPoint a b)
              (fun q ↦ EuclideanSpace.basisFun (Fin z) ℝ ((taylorIndexEquiv z s r).2 q))|
        ≤ 1 * B₀ := mul_le_mul hfac1 (le_trans hbasis hderiv) (abs_nonneg _) zero_le_one
      _ = B₀ := one_mul B₀
  -- Three-stage ReLU network joined via `concRelu`
  have hlen2_eq : (ANN.multiTableLookupRelu B₀ T).length = (ANN.idReluIter z 4).length := by
    rw [ANN.length_multiTableLookupRelu, ANN.length_idReluIter]
  let stage1 : ANN := ANN.gridDiscretizeRelu z K δ
  let stage2 : ANN := ANN.parallel₂ (ANN.multiTableLookupRelu B₀ T) (ANN.idReluIter z 4) hlen2_eq
  let stage3 : ANN := ANN.taylorEvalRelu z s m B₀
  have h1in : stage1.inDim = z := ANN.inDim_gridDiscretizeRelu z K δ
  have h1out : stage1.outDim = 1 + z := by
    rw [ANN.outDim_gridDiscretizeRelu]; omega
  have h2in : stage2.inDim = 1 + z := by
    rw [ANN.inDim_parallel₂, ANN.inDim_multiTableLookupRelu, ANN.inDim_idReluIter]
  have h2out : stage2.outDim = M + z := by
    rw [ANN.outDim_parallel₂, ANN.outDim_multiTableLookupRelu, ANN.outDim_idReluIter]
  have h3in : stage3.inDim = M + z := ANN.inDim_taylorEvalRelu z s m B₀
  have h3out : stage3.outDim = 1 := ANN.outDim_taylorEvalRelu z s m B₀
  let stage12 : ANN := ANN.concRelu stage2 stage1 h2in h1out
  have h12in : stage12.inDim = z := by
    rw [ANN.inDim_concRelu]; exact h1in
  have h12out : stage12.outDim = M + z := by
    rw [ANN.outDim_concRelu]; exact h2out
  let Φ : ANN := ANN.concRelu stage3 stage12 h3in h12out
  have hin : Φ.inDim = z := by
    rw [ANN.inDim_concRelu]; exact h12in
  have hout : Φ.outDim = 1 := by
    rw [ANN.outDim_concRelu]; exact h3out
  refine ⟨triflingSet z K δ, Φ, hin, hout,
    measurableSet_triflingSet z K δ,
    triflingSet_subset_unitCube z K δ,
    volume_triflingSet_le z K δ,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Depth bound
    have hlen1 : stage1.length = 2 := ANN.length_gridDiscretizeRelu z K δ
    have hlen2 : stage2.length = 5 := by
      rw [ANN.length_parallel₂, ANN.length_multiTableLookupRelu]
    have hlen3 : stage3.length = (s + 1) * (m + 2) + 2 := ANN.length_taylorEvalRelu z s m B₀
    have hlen12 : stage12.length = 7 := by
      rw [ANN.length_concRelu, hlen2, hlen1]
    have hlenΦ : Φ.length = (s + 1) * (m + 2) + 9 := by
      rw [ANN.length_concRelu, hlen3, hlen12]
    exact le_of_eq hlenΦ
  · -- 2. Width bound
    have h1 : stage1.maxHiddenWidth ≤ 2 * z * K :=
      ANN.maxHiddenWidth_gridDiscretizeRelu_le hK δ
    have h2 : stage2.maxHiddenWidth ≤ (M + 4) * W + 2 + 2 * z := by
      have hp := ANN.maxHiddenWidth_parallel₂_le (ANN.multiTableLookupRelu B₀ T)
        (ANN.idReluIter z 4) hlen2_eq
      have hm := ANN.maxHiddenWidth_multiTableLookupRelu_le B₀ T
      have hi := ANN.maxHiddenWidth_idReluIter_le z 4
      exact le_trans hp (Nat.add_le_add hm hi)
    have h3 : stage3.maxHiddenWidth ≤ M * (2 * s + 12) + 2 :=
      ANN.maxHiddenWidth_taylorEvalRelu_le z s m B₀
    have h12 : stage12.maxHiddenWidth ≤
        max stage2.maxHiddenWidth (max stage1.maxHiddenWidth (2 * (1 + z))) :=
      ANN.maxHiddenWidth_concRelu_le stage2 stage1 h2in h1out
    have h123 : Φ.maxHiddenWidth ≤
        max stage3.maxHiddenWidth (max stage12.maxHiddenWidth (2 * (M + z))) :=
      ANN.maxHiddenWidth_concRelu_le stage3 stage12 h3in h12out
    have hcomb12 : stage12.maxHiddenWidth ≤
        2 * z * K + (M + 4) * W + 4 * z + 4 := by
      refine le_trans h12 (max_le ?_ (max_le ?_ ?_))
      · exact le_trans h2 (by omega)
      · exact le_trans h1 (by omega)
      · omega
    refine le_trans h123 (max_le ?_ (max_le ?_ ?_))
    · exact le_trans h3 (by omega)
    · exact le_trans hcomb12 (by omega)
    · omega
  · -- 3. Parameter count bound (O_{z, s}(K^z + m + 1) for all z ≥ 1)
    have hp2 : stage2.paramCount ≤
        ((M + 4) * W + 2 * z + 2) * (z + 2) +
        (((M + 4) * W + 2 * z + 2) ^ 2 + ((M + 4) * W + 2 * z + 2)) * 3 +
        (M + z) * ((M + 4) * W + 2 * z + 3) := by
      have hgen := ANN.paramCount_parallel₂_le_of_maxHiddenWidth
        (ANN.multiTableLookupRelu B₀ T) (ANN.idReluIter z 4) hlen2_eq (by
          rw [ANN.length_multiTableLookupRelu]; omega)
      have hm := ANN.maxHiddenWidth_multiTableLookupRelu_le B₀ T
      have hi := ANN.maxHiddenWidth_idReluIter_le z 4
      rw [ANN.inDim_multiTableLookupRelu, ANN.outDim_multiTableLookupRelu,
        ANN.inDim_idReluIter, ANN.outDim_idReluIter] at hgen
      have hhl : (ANN.multiTableLookupRelu B₀ T).hiddenLength = 4 := rfl
      rw [hhl] at hgen
      set A := (ANN.multiTableLookupRelu B₀ T).maxHiddenWidth +
        (ANN.idReluIter z 4).maxHiddenWidth
      set B := (M + 4) * W + 2 * z + 2
      have hAB : A ≤ B := by omega
      have hABsq : A ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hAB 2
      have h1 : A * (1 + z + 1) ≤ B * (z + 2) := by
        have : 1 + z + 1 = z + 2 := by omega
        rw [this]; exact Nat.mul_le_mul_right _ hAB
      have h2 : (A ^ 2 + A) * (4 - 1) ≤ (B ^ 2 + B) * 3 :=
        Nat.mul_le_mul_right 3 (Nat.add_le_add hABsq hAB)
      have h3 : (M + z) * (A + 1) ≤ (M + z) * (B + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hAB 1)
      have h4 : B + 1 = (M + 4) * W + 2 * z + 3 := by omega
      rw [h4] at h3
      exact le_trans hgen (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
    exact holder_paramCount_algebra hz hK hW_pos hWsq_le hW_le
      (ANN.paramCount_gridDiscretizeRelu_le hK δ) hp2
      (ANN.paramCount_taylorEvalRelu_le z s m B₀)
      (ANN.paramCount_concRelu_le stage2 stage1 h2in h1out)
      (ANN.paramCount_concRelu_le stage3 stage12 h3in h12out)
  · -- 4. Global output bound |Φ(x)| ≤ B₀
    intro x
    have hcomp : Φ.realizeAt relu hin hout x.ofLp 0 =
        stage3.realizeAt relu h3in h3out
          (stage12.realizeAt relu h12in h12out x.ofLp) 0 :=
      congrFun (ANN.realizeAt_concRelu stage3 stage12 h3in h3out h12in h12out x.ofLp) 0
    rw [hcomp]
    exact ANN.abs_realizeAt_taylorEvalRelu_le z s m (le_of_lt hB₀) _
  · -- 5. Uniform error bound off `triflingSet z K δ`
    intro x ⟨hx_cube, hx_not_tr⟩
    -- Evaluate stage 1
    have hst1 := ANN.realizeAt_gridDiscretizeRelu hK hδ x hx_cube hx_not_tr
    let q : Fin z → ℕ := fun j ↦ gridIdx K (x j)
    let idx : ℕ := flatGridIndex K q
    let Δ : Fin z → ℝ := fun j ↦ x j - (q j : ℝ) / K
    have hidx_lt : idx < K ^ z := flatGridIndex_lt (fun j ↦ gridIdx_lt hK (x j))
    have hidx_lt_Wsq : idx < W ^ 2 := lt_trans hidx_lt hKz_lt_Wsq
    let iRow : Fin W := ⟨idx / W, by
      rw [Nat.div_lt_iff_lt_mul hW_pos]
      simpa [sq] using hidx_lt_Wsq⟩
    let jCol : Fin W := ⟨idx % W, Nat.mod_lt idx hW_pos⟩
    have hij_eq : iRow.val * W + jCol.val = idx := by
      simpa [iRow, jCol, mul_comm] using Nat.div_add_mod idx W
    let c : EuclideanSpace ℝ (Fin z) := cellPoint iRow jCol
    have hc_eq : ∀ j : Fin z, c j = (q j : ℝ) / K := fun j ↦ by
      change (((decodeGridIndex z K (iRow.val * W + jCol.val) j : ℕ) : ℝ) / K) = _
      rw [hij_eq, decodeGridIndex_flatGridIndex (fun l ↦ gridIdx_lt hK (x l))]
    have hΔ_eq : ∀ j : Fin z, Δ j = (x - c) j := fun j ↦ by
      simp only [Δ, PiLp.sub_apply, hc_eq j]
    have hΔ_abs : ∀ j : Fin z, |Δ j| ≤ 1 := fun j ↦ by
      have h1 := abs_sub_gridIdx_div_le hK (hx_cube j)
      have hinv : (1 : ℝ) / K ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < K))]
        exact_mod_cast hK
      exact le_trans h1 hinv
    have hst1_vec : stage1.realizeAt relu h1in h1out x.ofLp =
        Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] Δ := by
      ext k
      refine Fin.addCases (fun a0 ↦ ?_) (fun j ↦ ?_) k
      · fin_cases a0
        simp only [Fin.append_left, hij_eq]
        have hcast : Fin.cast h1out.symm (Fin.castAdd z (0 : Fin 1)) =
            Fin.cast (ANN.outDim_gridDiscretizeRelu z K δ).symm (0 : Fin (z + 1)) := by
          apply Fin.ext; rfl
        have h10 := hst1.1
        change stage1.realize relu (castVec h1in x.ofLp)
          (Fin.cast h1out.symm (Fin.castAdd z (0 : Fin 1))) = _
        rw [hcast]
        exact h10
      · simp only [Fin.append_right]
        have hcast : Fin.cast h1out.symm (Fin.natAdd 1 j) =
            Fin.cast (ANN.outDim_gridDiscretizeRelu z K δ).symm j.succ := by
          apply Fin.ext; simp [Nat.add_comm]
        have h1j := hst1.2 j
        change stage1.realize relu (castVec h1in x.ofLp)
          (Fin.cast h1out.symm (Fin.natAdd 1 j)) = _
        rw [hcast]
        exact h1j
    -- Evaluate stage 1 → stage 2
    let a : Fin M → ℝ := fun r ↦ T r iRow jCol
    have hst12_vec : stage12.realizeAt relu h12in h12out x.ofLp =
        Fin.append a Δ := by
      rw [show stage12.realizeAt relu h12in h12out x.ofLp =
          stage2.realizeAt relu h2in h2out (stage1.realizeAt relu h1in h1out x.ofLp) from
        ANN.realizeAt_concRelu stage2 stage1 h2in h2out h1in h1out x.ofLp]
      rw [hst1_vec]
      have hp := ANN.realize_parallel₂ (ANN.multiTableLookupRelu B₀ T) (ANN.idReluIter z 4)
        hlen2_eq relu ![((iRow.val * W + jCol.val : ℕ) : ℝ)] Δ
      have htab : (ANN.multiTableLookupRelu B₀ T).realize relu
          ![((iRow.val * W + jCol.val : ℕ) : ℝ)] = a := by
        ext r
        exact ANN.realizeAt_multiTableLookupRelu T hT_bound iRow jCol r
      have hid : (ANN.idReluIter z 4).realize relu Δ = Δ := ANN.realize_idReluIter z 4 Δ
      have hp' :
          stage2.realize relu
              (castVec h2in (Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] Δ)) =
            castVec h2out (Fin.append a Δ) := by
        rw [htab, hid] at hp
        exact hp
      ext k
      have hk := congrFun hp' (Fin.cast h2out.symm k)
      change stage2.realize relu
        (castVec h2in (Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] Δ))
        (Fin.cast h2out.symm k) = Fin.append a Δ k
      rw [hk, castVec_apply]
      rfl
    -- Evaluate stage 3 and apply `realizeAt_taylorEvalRelu_spec`
    have hΦ_eval : Φ.realizeAt relu hin hout x.ofLp 0 =
        stage3.realizeAt relu h3in h3out (Fin.append a Δ) 0 := by
      have hcomp :=
        congrFun (ANN.realizeAt_concRelu stage3 stage12 h3in h3out h12in h12out x.ofLp) 0
      rw [hcomp, hst12_vec]
    rw [hΦ_eval]
    have hfx_bd : |f x| ≤ B₀ := by
      have h0 := hf.2.1 0 (Nat.zero_le _) x hx_cube
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have hspec := (ANN.realizeAt_taylorEvalRelu_spec z s m hB₀ a
      (fun r ↦ hT_bound r iRow jCol) Δ hΔ_abs).2 hfx_bd
    -- Identify the monomial sum with the degree-s Taylor polynomial of f at c
    have hpoly_eq :
        ∑ r : Fin M, a r * (∏ q' : Fin (taylorIndexEquiv z s r).1.val,
            Δ ((taylorIndexEquiv z s r).2 q')) =
          ∑ k ∈ Finset.range (s + 1),
            (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) := by
      rw [← Equiv.sum_comp (taylorIndexEquiv z s).symm]
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
        (fun k ↦ (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [continuousMultilinear_apply_const_eq_sum (iteratedFDeriv ℝ k.val f c) (x - c),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hinv : taylorIndexEquiv z s ((taylorIndexEquiv z s).symm ⟨k, σ⟩) = ⟨k, σ⟩ :=
        Equiv.apply_symm_apply (taylorIndexEquiv z s) ⟨k, σ⟩
      have ha_val : a ((taylorIndexEquiv z s).symm ⟨k, σ⟩) =
          (k.val.factorial : ℝ)⁻¹ *
            iteratedFDeriv ℝ k.val f c (fun q' ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ q')) := by
        dsimp only [a, T, c]
        rw [hinv]
      have hprod : ∏ q' : Fin (taylorIndexEquiv z s ((taylorIndexEquiv z s).symm ⟨k, σ⟩)).1.val,
          Δ ((taylorIndexEquiv z s ((taylorIndexEquiv z s).symm ⟨k, σ⟩)).2 q') =
          ∏ q' : Fin k.val, (x - c) (σ q') := by
        rw [hinv]
        exact Finset.prod_congr rfl fun q' _ ↦ hΔ_eq (σ q')
      rw [ha_val, hprod]
      ring
    -- Bound ‖x - c‖ ≤ √z / K and conclude
    have hnorm_xc : ‖x - c‖ ≤ Real.sqrt (z : ℝ) / (K : ℝ) := by
      have hsq : ‖x - c‖ ^ 2 ≤ (z : ℝ) / ((K : ℝ) ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ j : Fin z, ‖(x - c) j‖ ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := fun j ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          have h1 := abs_sub_gridIdx_div_le hK (hx_cube j)
          rw [← hΔ_eq j]
          have h2 : |Δ j| ^ 2 ≤ (1 / (K : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs] using h2
        calc ∑ j : Fin z, ‖(x - c) j‖ ^ 2
            ≤ ∑ _j : Fin z, (1 / (K : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
          _ = (z : ℝ) / ((K : ℝ) ^ 2) := by simp; ring
      have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      calc ‖x - c‖ = Real.sqrt (‖x - c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((z : ℝ) / ((K : ℝ) ^ 2)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (z : ℝ) / (K : ℝ) := by
            rw [Real.sqrt_div (Nat.cast_nonneg z), Real.sqrt_sq (le_of_lt hKpos)]
    have hrem := taylor_remainder_holder hlam (le_of_lt hB₀) hf (hcell_mem iRow jCol) hx_cube
    rw [abs_sub_comm] at hrem
    have hrpow_xc : ‖x - c‖ ^ lam ≤ (z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam) := by
      have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      have hzpos : (0 : ℝ) ≤ z := Nat.cast_nonneg z
      calc ‖x - c‖ ^ lam
          ≤ (Real.sqrt (z : ℝ) / (K : ℝ)) ^ lam :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_xc (le_of_lt hlam)
        _ = (Real.sqrt (z : ℝ)) ^ lam / (K : ℝ) ^ lam :=
            Real.div_rpow (Real.sqrt_nonneg _) (le_of_lt hKpos) lam
        _ = (z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hzpos, div_eq_mul_inv,
              ← Real.rpow_neg (le_of_lt hKpos)]
            ring_nf
    have hfac1 : (s.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos s)
    have hrem' :
        |∑ k ∈ Finset.range (s + 1),
            (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) - f x| ≤
          B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam)) := by
      calc |∑ k ∈ Finset.range (s + 1),
              (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) - f x|
          ≤ (s.factorial : ℝ)⁻¹ * B₀ * ‖x - c‖ ^ lam := hrem
        _ ≤ 1 * B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (le_of_lt hB₀)) hrpow_xc
              (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam)) := by ring
    have h4pow : 2 * (4⁻¹ : ℝ) ^ (m + 1) ≤ (4⁻¹ : ℝ) ^ m := by
      rw [pow_succ]
      have : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ m := pow_nonneg (by norm_num) m
      linarith
    rw [hpoly_eq] at hspec
    calc |stage3.realizeAt relu (ANN.inDim_taylorEvalRelu z s m B₀)
            (ANN.outDim_taylorEvalRelu z s m B₀) (Fin.append a Δ) 0 - f x|
        ≤ |∑ k ∈ Finset.range (s + 1),
            (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) - f x| +
          B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) := hspec
      _ ≤ B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam)) +
          B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ m := by
          refine add_le_add hrem' ?_
          have hcoeff : 0 ≤ B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) := by positivity
          calc B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1)
              = B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by ring
            _ ≤ B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left h4pow hcoeff
      _ = B₀ * ((z : ℝ) ^ (lam / 2) * (K : ℝ) ^ (-lam) +
            (M : ℝ) * ((s + 1 : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ m) := by ring

end NeuralNetwork
