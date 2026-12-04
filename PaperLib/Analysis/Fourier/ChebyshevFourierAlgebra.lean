/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedWienerAlgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Weighted Fourier--Chebyshev Banach Algebras and Multiplier Bounds

This module specializes `DiscreteConvolution.WeightedAddLpOneAlgebra` to the Fourier--Chebyshev
frequency lattice $\mathbb{Z} \times \mathbb{Z}$ with exponential-in-Fourier weight
$\omega_\nu(n, k) = \nu^{|k|}$ (`fourierChebyshevWeight ν`, $\nu \ge 1$), yielding the unital
commutative Banach algebra `FourierChebyshevAlgebra ν`.

It develops the symmetric Chebyshev subalgebras `chebyshevSymmetricSubalgebra ν` (even in the
Chebyshev index $n$) and `SymmetricChebyshev ν` ($k = 0$ and even in $n$), Fourier and joint
Chebyshev--Fourier truncation/tail multipliers (`truncFourier`, `tailFourier`,
`truncChebyshevFourier`), the tail-integration multiplier `tailInt`, phase-shift multipliers
`shiftFourier` (with exact operator norm $\sqrt{3}$ for $I - S_{4\pi/3}$ and $I - S_{8\pi/3}$),
time-reversal `reflectFourier`, and complex conjugation `conjFourier`.

## Main declarations

* `DiscreteConvolution.fourierChebyshevWeight`,
  `DiscreteConvolution.FourierChebyshevAlgebra`: the weight $(n, k) \mapsto \nu^{|k|}$ and
  weighted convolution Banach algebra $\mathcal{C}_\nu$ on $\mathbb{Z} \times \mathbb{Z}$.
* `DiscreteConvolution.chebyshevFlip`,
  `DiscreteConvolution.chebyshevSymmetricSubalgebra`,
  `DiscreteConvolution.SymmetricChebyshev`: symmetry involution $(n, k) \mapsto (-n, k)$ and the
  closed symmetric Chebyshev subalgebras.
* `DiscreteConvolution.truncFourier`, `DiscreteConvolution.tailFourier`,
  `DiscreteConvolution.truncChebyshevFourier`, `DiscreteConvolution.tailInt`: Fourier and joint
  truncation/tail multipliers and the $\frac{1}{K+1}$-bounded tail integrator.
* `DiscreteConvolution.shiftFourier`, `DiscreteConvolution.reflectFourier`,
  `DiscreteConvolution.conjFourier`: phase-shift, time-reversal, and conjugation operators,
  including `opNorm_id_sub_shiftFourier_four_pi_div_three`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal ComplexConjugate

namespace DiscreteConvolution

open WeightedAddLpOneAlgebra

/-! ### Fourier--Chebyshev weight and Banach algebra -/

section WeightAndAlgebra

/-- The Fourier--Chebyshev exponential weight `(n, k) ↦ ν ^ |k|` on `ℤ × ℤ`. -/
def fourierChebyshevWeight (ν : ℝ) (p : ℤ × ℤ) : ℝ := ν ^ p.2.natAbs

/-- Definitional equation for `fourierChebyshevWeight`. -/
theorem fourierChebyshevWeight_def (ν : ℝ) (p : ℤ × ℤ) :
    fourierChebyshevWeight ν p = ν ^ p.2.natAbs := (rfl)

/-- For `1 ≤ ν`, `fourierChebyshevWeight ν` is a positive submultiplicative weight on `ℤ × ℤ`. -/
theorem isSubmultiplicativeWeight_fourierChebyshevWeight {ν : ℝ} (hν : 1 ≤ ν) :
    IsSubmultiplicativeWeight (fourierChebyshevWeight ν) where
  pos p := pow_pos (lt_of_lt_of_le zero_lt_one hν) _
  map_zero := by simp [fourierChebyshevWeight_def]
  submul p q := by
    simp only [fourierChebyshevWeight_def, Prod.snd_add, ← pow_add]
    exact pow_le_pow_right₀ hν (Int.natAbs_add_le p.2 q.2)

/-- Typeclass instance providing `IsSubmultiplicativeWeight (fourierChebyshevWeight ν)` from
`[Fact (1 ≤ ν)]`. -/
instance instIsSubmultiplicativeWeightFourierChebyshev (ν : ℝ) [Fact (1 ≤ ν)] :
    IsSubmultiplicativeWeight (fourierChebyshevWeight ν) :=
  isSubmultiplicativeWeight_fourierChebyshevWeight Fact.out

/-- For `1 ≤ ν`, every value of `fourierChebyshevWeight ν` is at least `1`. -/
theorem one_le_fourierChebyshevWeight {ν : ℝ} (hν : 1 ≤ ν) (p : ℤ × ℤ) :
    1 ≤ fourierChebyshevWeight ν p :=
  one_le_pow₀ hν

/-- The weighted Fourier--Chebyshev convolution Banach algebra on `ℤ × ℤ` with weight `ν ^ |k|`. -/
abbrev FourierChebyshevAlgebra (ν : ℝ) :=
  WeightedAddLpOneAlgebra (ℤ × ℤ) (fourierChebyshevWeight ν)

end WeightAndAlgebra

/-! ### Weight-preserving coordinate involutions and symmetric Chebyshev subalgebras -/

section CoordinateEquiv

private theorem memℓp_perm {ν : ℝ} (e : ℤ × ℤ ≃ ℤ × ℤ) (a : FourierChebyshevAlgebra ν) :
    Memℓp (fun p ↦ a.ofWeightedConv (e p)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact (e.summable_iff.2 a.summable_norm_ofWeightedConv).congr fun _ ↦ rfl

/-- Underlying function of a weight-preserving coordinate permutation on
`FourierChebyshevAlgebra ν`. -/
def coeffPermEquiv (ν : ℝ) (e : ℤ × ℤ ≃ ℤ × ℤ)
    (a : FourierChebyshevAlgebra ν) : FourierChebyshevAlgebra ν :=
  toWeightedConv ⟨fun p ↦ a.ofWeightedConv (e p), by exact memℓp_perm e a⟩

/-- A coordinate permutation on `FourierChebyshevAlgebra ν` is an isometry. -/
theorem norm_coeffPermEquiv (ν : ℝ) (e : ℤ × ℤ ≃ ℤ × ℤ) (a : FourierChebyshevAlgebra ν) :
    ‖coeffPermEquiv ν e a‖ = ‖a‖ := by
  rw [← tsum_norm_ofWeightedConv, ← tsum_norm_ofWeightedConv]
  exact e.tsum_eq (fun p ↦ ‖a.ofWeightedConv p‖)

/-- Bounded `ℂ`-linear operator induced by a coordinate permutation `e : ℤ × ℤ ≃ ℤ × ℤ` on
`FourierChebyshevAlgebra ν`. -/
def coeffPermCLM (ν : ℝ) (e : ℤ × ℤ ≃ ℤ × ℤ) :
    FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  LinearMap.mkContinuous
    { toFun := coeffPermEquiv ν e
      map_add' := fun a b ↦ by ext p; rfl
      map_smul' := fun c a ↦ by ext p; rfl }
    1 (fun a ↦ by simp [norm_coeffPermEquiv])

/-- Coefficient formula for a weight-preserving coordinate permutation. -/
theorem coeff_coeffPermCLM (ν : ℝ) (e : ℤ × ℤ ≃ ℤ × ℤ)
    (he : ∀ p : ℤ × ℤ, fourierChebyshevWeight ν (e p) = fourierChebyshevWeight ν p)
    (a : FourierChebyshevAlgebra ν) (p : ℤ × ℤ) :
    (coeffPermCLM ν e a).coeff p = a.coeff (e p) := by
  change a.ofWeightedConv (e p) / (fourierChebyshevWeight ν p : ℂ) = _
  rw [← he p, coeff_def]

end CoordinateEquiv

section SymmetryAndSubalgebras

/-- Involution `(n, k) ↦ (-n, k)` on `ℤ × ℤ`. -/
def chebyshevFlipEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Forward evaluation of `chebyshevFlipEquiv`. -/
@[simp] theorem chebyshevFlipEquiv_apply (p : ℤ × ℤ) :
    chebyshevFlipEquiv p = (-p.1, p.2) := (rfl)

/-- `chebyshevFlipEquiv` preserves `fourierChebyshevWeight ν`. -/
theorem fourierChebyshevWeight_chebyshevFlipEquiv (ν : ℝ) (p : ℤ × ℤ) :
    fourierChebyshevWeight ν (chebyshevFlipEquiv p) = fourierChebyshevWeight ν p := rfl

/-- The Chebyshev-index symmetry involution `(n, k) ↦ (-n, k)` on `FourierChebyshevAlgebra ν`. -/
def chebyshevFlip (ν : ℝ) : FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  coeffPermCLM ν chebyshevFlipEquiv

/-- `chebyshevFlip` negates the first (Chebyshev) coordinate of `coeff`. -/
@[simp, grind =] theorem coeff_chebyshevFlip (ν : ℝ)
    (a : FourierChebyshevAlgebra ν) (n k : ℤ) :
    (chebyshevFlip ν a).coeff (n, k) = a.coeff (-n, k) :=
  coeff_coeffPermCLM ν chebyshevFlipEquiv (fourierChebyshevWeight_chebyshevFlipEquiv ν) a (n, k)

/-- `chebyshevFlip ν` is an isometry on `FourierChebyshevAlgebra ν`. -/
@[simp] theorem norm_chebyshevFlip (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    ‖chebyshevFlip ν a‖ = ‖a‖ :=
  norm_coeffPermEquiv ν chebyshevFlipEquiv a

/-- Operator norm bound `‖chebyshevFlip ν‖ ≤ 1`. -/
theorem opNorm_chebyshevFlip_le (ν : ℝ) : ‖chebyshevFlip ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simp

/-- `chebyshevFlip ν` is an involution. -/
@[simp] theorem chebyshevFlip_chebyshevFlip (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    chebyshevFlip ν (chebyshevFlip ν a) = a := by
  ext p
  change a.ofWeightedConv (chebyshevFlipEquiv (chebyshevFlipEquiv p)) = a.ofWeightedConv p
  simp

/-- `chebyshevFlip ν` preserves the multiplicative identity `1`. -/
@[simp] theorem chebyshevFlip_one (ν : ℝ) [Fact (1 ≤ ν)] :
    chebyshevFlip ν 1 = 1 := by
  apply ext_coeff; rintro ⟨n, k⟩
  rw [coeff_chebyshevFlip]
  by_cases hnk : (n, k) = (0, 0)
  · rcases Prod.ext_iff.1 hnk with ⟨rfl, rfl⟩; simp
  · have hneg : (-n, k) ≠ (0, 0) := fun h ↦ hnk (by ext <;> simp_all)
    rw [coeff_one_of_ne hneg, coeff_one_of_ne hnk]

/-- `chebyshevFlip ν` preserves discrete convolution multiplication. -/
@[simp] theorem chebyshevFlip_mul (ν : ℝ) [Fact (1 ≤ ν)] (a b : FourierChebyshevAlgebra ν) :
    chebyshevFlip ν (a * b) = chebyshevFlip ν a * chebyshevFlip ν b := by
  apply ext_coeff; rintro ⟨n, k⟩
  simp only [coeff_chebyshevFlip, coeff_mul_apply]
  refine (chebyshevFlipEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨m, j⟩ ↦ ?_)
  change a.coeff (-m, j) * b.coeff (-n - -m, k - j) =
    a.coeff (-m, j) * b.coeff (-(n - m), k - j)
  rw [show -n - -m = -(n - m) by ring]

/-- The closed Banach subalgebra of `FourierChebyshevAlgebra ν` consisting of sequences even in
the Chebyshev index `n` (`a.coeff (-n, k) = a.coeff (n, k)`). -/
def chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)] :
    Subalgebra ℂ (FourierChebyshevAlgebra ν) where
  carrier := {a | ∀ n k : ℤ, a.coeff (-n, k) = a.coeff (n, k)}
  mul_mem' {a b} ha hb n k := by
    simp only [coeff_mul_apply]
    refine (chebyshevFlipEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨m, j⟩ ↦ ?_)
    change a.coeff (-m, j) * b.coeff (-n - -m, k - j) =
      a.coeff (m, j) * b.coeff (n - m, k - j)
    rw [ha m j, show -n - -m = -(n - m) by ring, hb (n - m) (k - j)]
  one_mem' n k := by
    by_cases hnk : (n, k) = (0, 0)
    · rcases Prod.ext_iff.1 hnk with ⟨rfl, rfl⟩; simp
    · have hneg : (-n, k) ≠ (0, 0) := fun h ↦ hnk (by ext <;> simp_all)
      rw [coeff_one_of_ne hneg, coeff_one_of_ne hnk]
  add_mem' {a b} ha hb n k := by simp [ha n k, hb n k]
  zero_mem' n k := by simp
  algebraMap_mem' c n k := by
    rw [algebraMap_eq_single]
    by_cases hnk : (n, k) = (0, 0)
    · rcases Prod.ext_iff.1 hnk with ⟨rfl, rfl⟩; simp
    · have hneg : (-n, k) ≠ (0, 0) := fun h ↦ hnk (by ext <;> simp_all)
      rw [show (0 : ℤ × ℤ) = (0, 0) from rfl, coeff_single_of_ne c hneg,
        coeff_single_of_ne c hnk]

/-- Membership characterization for `chebyshevSymmetricSubalgebra ν`. -/
@[simp] theorem mem_chebyshevSymmetricSubalgebra_iff (ν : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} :
    a ∈ chebyshevSymmetricSubalgebra ν ↔ ∀ n k : ℤ, a.coeff (-n, k) = a.coeff (n, k) :=
  Iff.rfl

/-- `a ∈ chebyshevSymmetricSubalgebra ν` iff `chebyshevFlip ν a = a`. -/
theorem mem_chebyshevSymmetricSubalgebra_iff_chebyshevFlip (ν : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} :
    a ∈ chebyshevSymmetricSubalgebra ν ↔ chebyshevFlip ν a = a := by
  rw [mem_chebyshevSymmetricSubalgebra_iff]
  constructor
  · intro h; apply ext_coeff; rintro ⟨n, k⟩; simp [h n k]
  · intro h n k; simpa using congrArg (fun x : FourierChebyshevAlgebra ν ↦ x.coeff (n, k)) h

/-- `chebyshevSymmetricSubalgebra ν` is topologically closed in `FourierChebyshevAlgebra ν`. -/
theorem isClosed_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)] :
    IsClosed (chebyshevSymmetricSubalgebra ν : Set (FourierChebyshevAlgebra ν)) := by
  have hEq : (chebyshevSymmetricSubalgebra ν : Set (FourierChebyshevAlgebra ν)) =
      {a | chebyshevFlip ν a = a} := by
    ext a; exact mem_chebyshevSymmetricSubalgebra_iff_chebyshevFlip ν
  rw [hEq]
  exact isClosed_eq (chebyshevFlip ν).continuous continuous_id

/-- The symmetric Chebyshev Banach subalgebra `SymmetricChebyshev ν` (`X` in Fourier--Chebyshev
coordinates), consisting of elements with `k = 0` (`a.coeff (n, k) = 0` for `k ≠ 0`) and even
Chebyshev symmetry `a.coeff (-n, k) = a.coeff (n, k)`. -/
def SymmetricChebyshev (ν : ℝ) [Fact (1 ≤ ν)] :
    Subalgebra ℂ (FourierChebyshevAlgebra ν) where
  carrier := {a | (∀ n k : ℤ, a.coeff (-n, k) = a.coeff (n, k)) ∧
    (∀ n k : ℤ, k ≠ 0 → a.coeff (n, k) = 0)}
  mul_mem' {a b} ha hb := by
    refine ⟨(chebyshevSymmetricSubalgebra ν).mul_mem ha.1 hb.1, fun n k hk ↦ ?_⟩
    simp only [coeff_mul_apply]
    refine (tsum_congr fun ⟨m, j⟩ ↦ ?_).trans tsum_zero
    by_cases hj : j = 0
    · subst hj; simp [hb.2 (n - m) k hk]
    · simp [ha.2 m j hj]
  one_mem' := by
    refine ⟨(chebyshevSymmetricSubalgebra ν).one_mem, fun n k hk ↦ ?_⟩
    exact coeff_one_of_ne (fun h ↦ hk (congrArg Prod.snd h))
  add_mem' {a b} ha hb :=
    ⟨(chebyshevSymmetricSubalgebra ν).add_mem ha.1 hb.1, fun n k hk ↦ by
      simp [ha.2 n k hk, hb.2 n k hk]⟩
  zero_mem' := ⟨(chebyshevSymmetricSubalgebra ν).zero_mem, fun n k _ ↦ by simp⟩
  algebraMap_mem' c := by
    refine ⟨(chebyshevSymmetricSubalgebra ν).algebraMap_mem c, fun n k hk ↦ ?_⟩
    rw [algebraMap_eq_single]
    exact coeff_single_of_ne c (fun h ↦ hk (congrArg Prod.snd h))

/-- Membership characterization for `SymmetricChebyshev ν`. -/
@[simp] theorem mem_symmetricChebyshev_iff (ν : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} :
    a ∈ SymmetricChebyshev ν ↔
      (∀ n k : ℤ, a.coeff (-n, k) = a.coeff (n, k)) ∧
        (∀ n k : ℤ, k ≠ 0 → a.coeff (n, k) = 0) :=
  Iff.rfl

/-- Every element of `SymmetricChebyshev ν` belongs to `chebyshevSymmetricSubalgebra ν`. -/
theorem symmetricChebyshev_le_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)] :
    SymmetricChebyshev ν ≤ chebyshevSymmetricSubalgebra ν :=
  fun _ ha ↦ ha.1

/-- On `SymmetricChebyshev ν`, the weighted norm equals `∑' n : ℤ, ‖a.coeff (n, 0)‖`
(independent of `ν`). -/
theorem norm_eq_tsum_of_mem_symmetricChebyshev (ν : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} (ha : a ∈ SymmetricChebyshev ν) :
    ‖a‖ = ∑' n : ℤ, ‖a.coeff (n, 0)‖ := by
  rw [← tsum_norm_mul_weight, a.summable_norm_mul_weight.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_eq_single 0]
  · simp [fourierChebyshevWeight_def]
  · intro k hk; simp [ha.2 n k hk]

end SymmetryAndSubalgebras

/-! ### Truncation, tail, and tail-integration multipliers -/

section TruncationAndTailInt

/-- Fourier mode truncation multiplier `Π_K`, retaining modes with `|k| ≤ K`. -/
def truncFourier (ν : ℝ) (K : ℕ) :
    FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  weightedMultiplier (fun p : ℤ × ℤ ↦ if p.2.natAbs ≤ K then (1 : ℂ) else 0) 1 zero_le_one
    (fun p ↦ by split_ifs <;> simp)

/-- Fourier tail projection multiplier `Π_{∞(K)} = I - Π_K`, retaining modes with `|k| > K`. -/
def tailFourier (ν : ℝ) (K : ℕ) :
    FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  weightedMultiplier (fun p : ℤ × ℤ ↦ if K < p.2.natAbs then (1 : ℂ) else 0) 1 zero_le_one
    (fun p ↦ by split_ifs <;> simp)

/-- Joint Chebyshev--Fourier truncation multiplier `Π_{N, K}`, retaining modes with
`|n| ≤ N` and `|k| ≤ K`. -/
def truncChebyshevFourier (ν : ℝ) (N K : ℕ) :
    FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  weightedMultiplier (fun p : ℤ × ℤ ↦ if p.1.natAbs ≤ N ∧ p.2.natAbs ≤ K then (1 : ℂ) else 0)
    1 zero_le_one (fun p ↦ by split_ifs <;> simp)

/-- Coefficient formula for `truncFourier ν K`. -/
@[simp, grind =] theorem coeff_truncFourier (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν)
    (n k : ℤ) :
    (truncFourier ν K a).coeff (n, k) = if k.natAbs ≤ K then a.coeff (n, k) else 0 := by
  simp [truncFourier, coeff_weightedMultiplier_apply]

/-- Coefficient formula for `tailFourier ν K`. -/
@[simp, grind =] theorem coeff_tailFourier (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν)
    (n k : ℤ) :
    (tailFourier ν K a).coeff (n, k) = if K < k.natAbs then a.coeff (n, k) else 0 := by
  simp [tailFourier, coeff_weightedMultiplier_apply]

/-- Coefficient formula for `truncChebyshevFourier ν N K`. -/
@[simp, grind =] theorem coeff_truncChebyshevFourier (ν : ℝ) (N K : ℕ)
    (a : FourierChebyshevAlgebra ν) (n k : ℤ) :
    (truncChebyshevFourier ν N K a).coeff (n, k) =
      if n.natAbs ≤ N ∧ k.natAbs ≤ K then a.coeff (n, k) else 0 := by
  simp [truncChebyshevFourier, coeff_weightedMultiplier_apply]

/-- Decomposition `truncFourier ν K a + tailFourier ν K a = a`. -/
@[simp] theorem truncFourier_add_tailFourier (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν) :
    truncFourier ν K a + tailFourier ν K a = a := by
  ext p
  simp only [ofWeightedConv_add_apply, truncFourier, tailFourier,
    ofWeightedConv_weightedMultiplier_apply]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

/-- Identity `tailFourier ν K = id - truncFourier ν K`. -/
theorem tailFourier_eq_id_sub_truncFourier (ν : ℝ) (K : ℕ) :
    tailFourier ν K = ContinuousLinearMap.id ℂ _ - truncFourier ν K := by
  ext1 a; exact eq_sub_of_add_eq' (truncFourier_add_tailFourier ν K a)

/-- Norm bound `‖truncFourier ν K a‖ ≤ ‖a‖`. -/
theorem norm_truncFourier_le (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν) :
    ‖truncFourier ν K a‖ ≤ ‖a‖ := by
  unfold truncFourier
  simpa using norm_weightedMultiplier_le _ 1 zero_le_one _ a

/-- Operator norm bound `‖truncFourier ν K‖ ≤ 1`. -/
theorem opNorm_truncFourier_le (ν : ℝ) (K : ℕ) : ‖truncFourier ν K‖ ≤ 1 :=
  opNorm_weightedMultiplier_le _ 1 zero_le_one _

/-- Norm bound `‖tailFourier ν K a‖ ≤ ‖a‖`. -/
theorem norm_tailFourier_le (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν) :
    ‖tailFourier ν K a‖ ≤ ‖a‖ := by
  unfold tailFourier
  simpa using norm_weightedMultiplier_le _ 1 zero_le_one _ a

/-- Operator norm bound `‖tailFourier ν K‖ ≤ 1`. -/
theorem opNorm_tailFourier_le (ν : ℝ) (K : ℕ) : ‖tailFourier ν K‖ ≤ 1 :=
  opNorm_weightedMultiplier_le _ 1 zero_le_one _

/-- Norm bound `‖truncChebyshevFourier ν N K a‖ ≤ ‖a‖`. -/
theorem norm_truncChebyshevFourier_le (ν : ℝ) (N K : ℕ) (a : FourierChebyshevAlgebra ν) :
    ‖truncChebyshevFourier ν N K a‖ ≤ ‖a‖ := by
  unfold truncChebyshevFourier
  simpa using norm_weightedMultiplier_le _ 1 zero_le_one _ a

/-- Operator norm bound `‖truncChebyshevFourier ν N K‖ ≤ 1`. -/
theorem opNorm_truncChebyshevFourier_le (ν : ℝ) (N K : ℕ) :
    ‖truncChebyshevFourier ν N K‖ ≤ 1 :=
  opNorm_weightedMultiplier_le _ 1 zero_le_one _

/-- Orthogonality `truncFourier ν K ∘ tailFourier ν K = 0`. -/
@[simp] theorem truncFourier_comp_tailFourier (ν : ℝ) (K : ℕ) :
    (truncFourier ν K).comp (tailFourier ν K) = 0 := by
  ext1 a; ext p
  simp only [ContinuousLinearMap.comp_apply, zero_apply,
    ofWeightedConv_zero_apply, truncFourier, tailFourier, ofWeightedConv_weightedMultiplier_apply]
  split_ifs <;> first | omega | simp

/-- Orthogonality `tailFourier ν K ∘ truncFourier ν K = 0`. -/
@[simp] theorem tailFourier_comp_truncFourier (ν : ℝ) (K : ℕ) :
    (tailFourier ν K).comp (truncFourier ν K) = 0 := by
  ext1 a; ext p
  simp only [ContinuousLinearMap.comp_apply, zero_apply,
    ofWeightedConv_zero_apply, truncFourier, tailFourier, ofWeightedConv_weightedMultiplier_apply]
  split_ifs <;> first | omega | simp

/-- `truncFourier ν K` preserves `chebyshevSymmetricSubalgebra ν`. -/
theorem truncFourier_mem_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)] (K : ℕ)
    {a : FourierChebyshevAlgebra ν} (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    truncFourier ν K a ∈ chebyshevSymmetricSubalgebra ν := by
  intro n k; simp [ha n k]

/-- `tailFourier ν K` preserves `chebyshevSymmetricSubalgebra ν`. -/
theorem tailFourier_mem_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)] (K : ℕ)
    {a : FourierChebyshevAlgebra ν} (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    tailFourier ν K a ∈ chebyshevSymmetricSubalgebra ν := by
  intro n k; simp [ha n k]

/-- `truncChebyshevFourier ν N K` preserves `chebyshevSymmetricSubalgebra ν`. -/
theorem truncChebyshevFourier_mem_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)]
    (N K : ℕ) {a : FourierChebyshevAlgebra ν} (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    truncChebyshevFourier ν N K a ∈ chebyshevSymmetricSubalgebra ν := by
  intro n k; simp [ha n k]

/-- Fourier multiplier symbol for `tailInt`: `(I * k)⁻¹` for `|k| > K` and `0` otherwise. -/
def tailIntSymbol (K : ℕ) (p : ℤ × ℤ) : ℂ :=
  if K < p.2.natAbs then (Complex.I * (p.2 : ℂ))⁻¹ else 0

/-- Uniform pointwise bound `‖tailIntSymbol K p‖ ≤ 1 / (K + 1 : ℝ)`. -/
theorem norm_tailIntSymbol_le (K : ℕ) (p : ℤ × ℤ) :
    ‖tailIntSymbol K p‖ ≤ 1 / (K + 1 : ℝ) := by
  unfold tailIntSymbol
  split_ifs with hp
  · have hKpos : (0 : ℝ) < K + 1 := by positivity
    have hK_le : (K + 1 : ℝ) ≤ (p.2.natAbs : ℝ) := by exact_mod_cast hp
    have hnat : |(p.2 : ℝ)| = (p.2.natAbs : ℝ) := by
      cases p.2 with
      | ofNat n => simp
      | negSucc n =>
        simp only [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_add, Nat.cast_one]
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]; simp
    have hnorm : ‖Complex.I * (p.2 : ℂ)‖ = (p.2.natAbs : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, hnat]
    rw [norm_inv, hnorm, one_div]
    exact inv_anti₀ hKpos hK_le
  · simp only [norm_zero]; positivity

/-- Tail-integration multiplier `A_tail`: divides each mode `(n, k)` with `|k| > K` by `I * k`
and sends modes with `|k| ≤ K` to `0`. -/
def tailInt (ν : ℝ) (K : ℕ) :
    FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  weightedMultiplier (tailIntSymbol K) (1 / (K + 1 : ℝ)) (by positivity)
    (norm_tailIntSymbol_le K)

/-- Coefficient formula for `tailInt ν K` on low modes `|k| ≤ K`. -/
@[simp] theorem coeff_tailInt_of_le (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν)
    {n k : ℤ} (hk : k.natAbs ≤ K) :
    (tailInt ν K a).coeff (n, k) = 0 := by
  simp [tailInt, tailIntSymbol, coeff_weightedMultiplier_apply, Nat.not_lt.2 hk]

/-- Coefficient formula for `tailInt ν K` on tail modes `|k| > K`. -/
@[simp] theorem coeff_tailInt_of_gt (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν)
    {n k : ℤ} (hk : K < k.natAbs) :
    (tailInt ν K a).coeff (n, k) = a.coeff (n, k) / (Complex.I * (k : ℂ)) := by
  simp [tailInt, tailIntSymbol, coeff_weightedMultiplier_apply, hk, div_eq_mul_inv, mul_comm]

/-- Norm bound `‖tailInt ν K a‖ ≤ (1 / (K + 1 : ℝ)) * ‖a‖`. -/
theorem norm_tailInt_le (ν : ℝ) (K : ℕ) (a : FourierChebyshevAlgebra ν) :
    ‖tailInt ν K a‖ ≤ (1 / (K + 1 : ℝ)) * ‖a‖ :=
  norm_weightedMultiplier_le (tailIntSymbol K) (1 / (K + 1 : ℝ)) (by positivity)
    (norm_tailIntSymbol_le K) a

/-- Operator norm bound `‖tailInt ν K‖ ≤ 1 / (K + 1 : ℝ)`. -/
theorem opNorm_tailInt_le (ν : ℝ) (K : ℕ) : ‖tailInt ν K‖ ≤ 1 / (K + 1 : ℝ) :=
  opNorm_weightedMultiplier_le (tailIntSymbol K) (1 / (K + 1 : ℝ)) (by positivity)
    (norm_tailIntSymbol_le K)

/-- `tailInt ν K` annihilates truncated modes: `(tailInt ν K).comp (truncFourier ν K) = 0`. -/
@[simp] theorem tailInt_comp_truncFourier (ν : ℝ) (K : ℕ) :
    (tailInt ν K).comp (truncFourier ν K) = 0 := by
  ext1 a; ext p
  simp only [ContinuousLinearMap.comp_apply, zero_apply,
    ofWeightedConv_zero_apply, tailInt, truncFourier, tailIntSymbol,
    ofWeightedConv_weightedMultiplier_apply]
  split_ifs <;> first | omega | simp

/-- `truncFourier ν K` annihilates the image of `tailInt ν K`. -/
@[simp] theorem truncFourier_comp_tailInt (ν : ℝ) (K : ℕ) :
    (truncFourier ν K).comp (tailInt ν K) = 0 := by
  ext1 a; ext p
  simp only [ContinuousLinearMap.comp_apply, zero_apply,
    ofWeightedConv_zero_apply, tailInt, truncFourier, tailIntSymbol,
    ofWeightedConv_weightedMultiplier_apply]
  split_ifs <;> first | omega | simp

/-- `tailInt ν K` absorbs `tailFourier ν K`: `(tailInt ν K).comp (tailFourier ν K) = tailInt ν K`.
-/
@[simp] theorem tailInt_comp_tailFourier (ν : ℝ) (K : ℕ) :
    (tailInt ν K).comp (tailFourier ν K) = tailInt ν K := by
  ext1 a; ext p
  simp only [ContinuousLinearMap.comp_apply, tailInt, tailFourier, tailIntSymbol,
    ofWeightedConv_weightedMultiplier_apply]
  split_ifs <;> simp

end TruncationAndTailInt

/-! ### Phase shifts, time-reversal, and conjugation -/

section ShiftReflectConj

/-- Fourier phase-shift symbol `(n, k) ↦ exp (-I * k * θ)`. -/
def shiftSymbol (θ : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (-Complex.I * (p.2 : ℂ) * (θ : ℂ))

/-- Every value of `shiftSymbol θ` has modulus `1`. -/
theorem norm_shiftSymbol (θ : ℝ) (p : ℤ × ℤ) : ‖shiftSymbol θ p‖ = 1 := by
  rw [shiftSymbol, show -Complex.I * (p.2 : ℂ) * (θ : ℂ) =
      ((-(p.2 : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Fourier phase-shift multiplier `shiftFourier ν θ`, multiplying mode `(n, k)` by
`exp (-I * k * θ)`. -/
def shiftFourier (ν θ : ℝ) :
    FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  weightedMultiplier (shiftSymbol θ) 1 zero_le_one (fun p ↦ (norm_shiftSymbol θ p).le)

/-- Coefficient formula for `shiftFourier ν θ`. -/
@[simp, grind =] theorem coeff_shiftFourier (ν θ : ℝ) (a : FourierChebyshevAlgebra ν)
    (n k : ℤ) :
    (shiftFourier ν θ a).coeff (n, k) =
      Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * a.coeff (n, k) := by
  simp [shiftFourier, shiftSymbol, coeff_weightedMultiplier_apply]

/-- `shiftFourier ν θ` is an isometry on `FourierChebyshevAlgebra ν`. -/
@[simp] theorem norm_shiftFourier (ν θ : ℝ) (a : FourierChebyshevAlgebra ν) :
    ‖shiftFourier ν θ a‖ = ‖a‖ :=
  norm_weightedMultiplier_eq_of_norm_eq_one _ 1 zero_le_one _ (norm_shiftSymbol θ) a

/-- Operator norm bound `‖shiftFourier ν θ‖ ≤ 1`. -/
theorem opNorm_shiftFourier_le (ν θ : ℝ) : ‖shiftFourier ν θ‖ ≤ 1 :=
  opNorm_weightedMultiplier_le _ 1 zero_le_one _

/-- For `1 ≤ ν`, `‖shiftFourier ν θ‖ = 1`. -/
@[simp] theorem opNorm_shiftFourier (ν θ : ℝ) [Fact (1 ≤ ν)] : ‖shiftFourier ν θ‖ = 1 := by
  refine le_antisymm (opNorm_shiftFourier_le ν θ) ?_
  have h1 : ‖(1 : FourierChebyshevAlgebra ν)‖ = 1 := norm_one
  have := (shiftFourier ν θ).ratio_le_opNorm (1 : FourierChebyshevAlgebra ν)
  simpa [norm_shiftFourier, h1] using this

/-- Zero phase shift is the identity operator. -/
@[simp] theorem shiftFourier_zero (ν : ℝ) :
    shiftFourier ν 0 = ContinuousLinearMap.id ℂ _ := by
  ext a p
  change Complex.exp (-Complex.I * (p.2 : ℂ) * (0 : ℂ)) * a.ofWeightedConv p = a.ofWeightedConv p
  simp

/-- Composition of phase shifts adds their angles. -/
theorem shiftFourier_add (ν θ₁ θ₂ : ℝ) :
    shiftFourier ν (θ₁ + θ₂) = (shiftFourier ν θ₁).comp (shiftFourier ν θ₂) := by
  ext a p
  change Complex.exp (-Complex.I * (p.2 : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ)) * a.ofWeightedConv p =
    Complex.exp (-Complex.I * (p.2 : ℂ) * (θ₁ : ℂ)) *
      (Complex.exp (-Complex.I * (p.2 : ℂ) * (θ₂ : ℂ)) * a.ofWeightedConv p)
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `shiftFourier ν θ` is a ring (algebra) automorphism preserving convolution products. -/
theorem shiftFourier_mul (ν θ : ℝ) [Fact (1 ≤ ν)] (a b : FourierChebyshevAlgebra ν) :
    shiftFourier ν θ (a * b) = shiftFourier ν θ a * shiftFourier ν θ b := by
  refine weightedMultiplier_mul_of_isHom (shiftSymbol θ) 1 zero_le_one _ (fun p q ↦ ?_) a b
  simp only [shiftSymbol, Prod.snd_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `shiftFourier ν θ` preserves `chebyshevSymmetricSubalgebra ν`. -/
theorem shiftFourier_mem_chebyshevSymmetricSubalgebra (ν θ : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    shiftFourier ν θ a ∈ chebyshevSymmetricSubalgebra ν := by
  intro n k; simp [ha n k]

private theorem norm_three_halves_add_I_eq_sqrt_three {s : ℝ} (hs : s ^ 2 = 3 / 4) :
    ‖((3 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I‖ = Real.sqrt 3 := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hsq : (3 / 2 : ℝ) ^ 2 + s ^ 2 = 3 := by linarith [show (3 / 2 : ℝ) ^ 2 = 9 / 4 by ring]
  rw [hsq]

private theorem norm_one_sub_exp_four_pi_div_three_one :
    ‖1 - Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ))‖ =
      Real.sqrt 3 := by
  have harg : -Complex.I * ((1 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) =
      ((-(4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcos : Real.cos (-(4 * Real.pi / 3)) = -1 / 2 := by
    rw [Real.cos_neg, show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (-(4 * Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [Real.sin_neg, show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  rw [harg, Complex.exp_ofReal_mul_I, hcos, hsin,
    show (1 : ℂ) - (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      ((3 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact norm_three_halves_add_I_eq_sqrt_three (by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith [show (-(Real.sqrt 3 / 2)) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring])

private theorem norm_one_sub_exp_eight_pi_div_three_one :
    ‖1 - Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * ((8 * Real.pi / 3 : ℝ) : ℂ))‖ =
      Real.sqrt 3 := by
  have harg : -Complex.I * ((1 : ℤ) : ℂ) * ((8 * Real.pi / 3 : ℝ) : ℂ) =
      ((-(8 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcos : Real.cos (-(8 * Real.pi / 3)) = -1 / 2 := by
    rw [Real.cos_neg, show (8 * Real.pi / 3 : ℝ) = (Real.pi - Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (-(8 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_neg, show (8 * Real.pi / 3 : ℝ) = (Real.pi - Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [harg, Complex.exp_ofReal_mul_I, hcos, hsin,
    show (1 : ℂ) - (((-1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I) =
      ((3 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact norm_three_halves_add_I_eq_sqrt_three (by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith [show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring])

private theorem norm_one_sub_exp_four_pi_div_three_le (k : ℤ) :
    ‖1 - Complex.exp (-Complex.I * (k : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ))‖ ≤ Real.sqrt 3 := by
  have hred : Complex.exp (-Complex.I * (k : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((k % 3 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ)) := by
    have hk : 3 * (k / 3) + k % 3 = k := Int.mul_ediv_add_emod k 3
    have hsplit : -Complex.I * (k : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) =
        (-2 * (k / 3 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) +
          (-Complex.I * ((k % 3 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ)) := by
      calc -Complex.I * (k : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ)
          = -Complex.I * ((3 * (k / 3) + k % 3 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) := by
            conv_lhs => rw [← hk]
        _ = (-2 * (k / 3 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) +
              (-Complex.I * ((k % 3 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ)) := by
            push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hred]
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr]
  · simp
  · simpa using norm_one_sub_exp_four_pi_div_three_one.le
  · have h8 := norm_one_sub_exp_eight_pi_div_three_one.le
    rwa [show -Complex.I * ((1 : ℤ) : ℂ) * ((8 * Real.pi / 3 : ℝ) : ℂ) =
      -Complex.I * ((2 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring] at h8

/-- Operator norm bound `‖I - shiftFourier ν (4 * π / 3)‖ ≤ √3`. -/
theorem opNorm_id_sub_shiftFourier_four_pi_div_three_le (ν : ℝ) :
    ‖ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (4 * Real.pi / 3)‖ ≤ Real.sqrt 3 := by
  have hid : ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (4 * Real.pi / 3) =
      weightedMultiplier (fun p : ℤ × ℤ ↦ 1 - shiftSymbol (4 * Real.pi / 3) p)
        (Real.sqrt 3) (Real.sqrt_nonneg 3)
        (fun p ↦ norm_one_sub_exp_four_pi_div_three_le p.2) := by
    ext a p; simp [shiftFourier, shiftSymbol, sub_mul]
  rw [hid]
  exact opNorm_weightedMultiplier_le _ (Real.sqrt 3) (Real.sqrt_nonneg 3) _

/-- Exact operator norm `‖I - shiftFourier ν (4 * π / 3)‖ = √3` whenever `1 ≤ ν`. -/
@[simp] theorem opNorm_id_sub_shiftFourier_four_pi_div_three (ν : ℝ) [Fact (1 ≤ ν)] :
    ‖ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (4 * Real.pi / 3)‖ = Real.sqrt 3 := by
  refine le_antisymm (opNorm_id_sub_shiftFourier_four_pi_div_three_le ν) ?_
  let a : FourierChebyshevAlgebra ν := single (0, 1) 1
  have ha_pos : 0 < ‖a‖ := by
    simpa [a, fourierChebyshevWeight_def] using lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ ν)
  have hact : (ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (4 * Real.pi / 3)) a = single (0, 1)
        (1 - Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ))) := by
    apply ext_coeff; rintro ⟨n, k⟩
    by_cases hp : (n, k) = (0, 1)
    · rcases Prod.ext_iff.1 hp with ⟨rfl, rfl⟩; simp [a, coeff_single_self]
    · simp [a, coeff_single_of_ne _ hp]
  have hnorm : ‖(ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (4 * Real.pi / 3)) a‖ = Real.sqrt 3 * ‖a‖ := by
    rw [hact, norm_single, norm_one_sub_exp_four_pi_div_three_one]
    simp [a]
  have hratio := (ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
    shiftFourier ν (4 * Real.pi / 3)).ratio_le_opNorm a
  rwa [hnorm, mul_div_cancel_right₀ _ ha_pos.ne'] at hratio

/-- Operator norm bound `‖I - shiftFourier ν (8 * π / 3)‖ ≤ √3`. -/
theorem opNorm_id_sub_shiftFourier_eight_pi_div_three_le (ν : ℝ) :
    ‖ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (8 * Real.pi / 3)‖ ≤ Real.sqrt 3 := by
  have hid : ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (8 * Real.pi / 3) =
      weightedMultiplier (fun p : ℤ × ℤ ↦ 1 - shiftSymbol (8 * Real.pi / 3) p)
        (Real.sqrt 3) (Real.sqrt_nonneg 3) (fun p ↦ by
          have h := norm_one_sub_exp_four_pi_div_three_le (2 * p.2)
          rwa [show -Complex.I * ((2 * p.2 : ℤ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) =
            -Complex.I * (p.2 : ℂ) * ((8 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring] at h) := by
    ext a p; simp [shiftFourier, shiftSymbol, sub_mul]
  rw [hid]
  exact opNorm_weightedMultiplier_le _ (Real.sqrt 3) (Real.sqrt_nonneg 3) _

/-- Exact operator norm `‖I - shiftFourier ν (8 * π / 3)‖ = √3` whenever `1 ≤ ν`. -/
@[simp] theorem opNorm_id_sub_shiftFourier_eight_pi_div_three (ν : ℝ) [Fact (1 ≤ ν)] :
    ‖ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (8 * Real.pi / 3)‖ = Real.sqrt 3 := by
  refine le_antisymm (opNorm_id_sub_shiftFourier_eight_pi_div_three_le ν) ?_
  let a : FourierChebyshevAlgebra ν := single (0, 1) 1
  have ha_pos : 0 < ‖a‖ := by
    simpa [a, fourierChebyshevWeight_def] using lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ ν)
  have hact : (ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (8 * Real.pi / 3)) a = single (0, 1)
        (1 - Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * ((8 * Real.pi / 3 : ℝ) : ℂ))) := by
    apply ext_coeff; rintro ⟨n, k⟩
    by_cases hp : (n, k) = (0, 1)
    · rcases Prod.ext_iff.1 hp with ⟨rfl, rfl⟩; simp [a, coeff_single_self]
    · simp [a, coeff_single_of_ne _ hp]
  have hnorm : ‖(ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
      shiftFourier ν (8 * Real.pi / 3)) a‖ = Real.sqrt 3 * ‖a‖ := by
    rw [hact, norm_single, norm_one_sub_exp_eight_pi_div_three_one]
    simp [a]
  have hratio := (ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra ν) -
    shiftFourier ν (8 * Real.pi / 3)).ratio_le_opNorm a
  rwa [hnorm, mul_div_cancel_right₀ _ ha_pos.ne'] at hratio

/-- Time-reversal involution `(n, k) ↦ (n, -k)` on `ℤ × ℤ`. -/
def reflectEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Forward evaluation of `reflectEquiv`. -/
@[simp] theorem reflectEquiv_apply (p : ℤ × ℤ) : reflectEquiv p = (p.1, -p.2) := (rfl)

/-- `reflectEquiv` preserves `fourierChebyshevWeight ν`. -/
theorem fourierChebyshevWeight_reflectEquiv (ν : ℝ) (p : ℤ × ℤ) :
    fourierChebyshevWeight ν (reflectEquiv p) = fourierChebyshevWeight ν p := by
  simp [fourierChebyshevWeight_def]

/-- Time-reversal automorphism `reflectFourier ν` acting on modes by `(n, k) ↦ (n, -k)`. -/
def reflectFourier (ν : ℝ) : FourierChebyshevAlgebra ν →L[ℂ] FourierChebyshevAlgebra ν :=
  coeffPermCLM ν reflectEquiv

/-- Coefficient formula for `reflectFourier ν`:
`(reflectFourier ν a).coeff (n, k) = a.coeff (n, -k)`. -/
@[simp, grind =] theorem coeff_reflectFourier (ν : ℝ)
    (a : FourierChebyshevAlgebra ν) (n k : ℤ) :
    (reflectFourier ν a).coeff (n, k) = a.coeff (n, -k) :=
  coeff_coeffPermCLM ν reflectEquiv (fourierChebyshevWeight_reflectEquiv ν) a (n, k)

/-- `reflectFourier ν` is an isometry on `FourierChebyshevAlgebra ν`. -/
@[simp] theorem norm_reflectFourier (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    ‖reflectFourier ν a‖ = ‖a‖ :=
  norm_coeffPermEquiv ν reflectEquiv a

/-- Operator norm bound `‖reflectFourier ν‖ ≤ 1`. -/
theorem opNorm_reflectFourier_le (ν : ℝ) : ‖reflectFourier ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simp

/-- Exact operator norm `‖reflectFourier ν‖ = 1` whenever `1 ≤ ν`. -/
@[simp] theorem opNorm_reflectFourier (ν : ℝ) [Fact (1 ≤ ν)] : ‖reflectFourier ν‖ = 1 := by
  refine le_antisymm (opNorm_reflectFourier_le ν) ?_
  have := (reflectFourier ν).ratio_le_opNorm (1 : FourierChebyshevAlgebra ν)
  simpa [norm_reflectFourier] using this

/-- `reflectFourier ν` is an involution. -/
@[simp] theorem reflectFourier_reflectFourier (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    reflectFourier ν (reflectFourier ν a) = a := by
  ext p
  change a.ofWeightedConv (reflectEquiv (reflectEquiv p)) = a.ofWeightedConv p
  simp

/-- `reflectFourier ν` preserves the multiplicative identity `1`. -/
@[simp] theorem reflectFourier_one (ν : ℝ) [Fact (1 ≤ ν)] :
    reflectFourier ν 1 = 1 := by
  apply ext_coeff; rintro ⟨n, k⟩
  rw [coeff_reflectFourier]
  by_cases hnk : (n, k) = (0, 0)
  · rcases Prod.ext_iff.1 hnk with ⟨rfl, rfl⟩; simp
  · have hneg : (n, -k) ≠ (0, 0) := fun h ↦ hnk (by ext <;> simp_all)
    rw [coeff_one_of_ne hneg, coeff_one_of_ne hnk]

/-- `reflectFourier ν` preserves discrete convolution products. -/
@[simp] theorem reflectFourier_mul (ν : ℝ) [Fact (1 ≤ ν)] (a b : FourierChebyshevAlgebra ν) :
    reflectFourier ν (a * b) = reflectFourier ν a * reflectFourier ν b := by
  apply ext_coeff; rintro ⟨n, k⟩
  simp only [coeff_reflectFourier, coeff_mul_apply]
  refine (reflectEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨m, j⟩ ↦ ?_)
  simp only [reflectEquiv_apply, Prod.mk_sub_mk, coeff_reflectFourier,
    show -k - -j = -(k - j) by ring]

/-- Isometric `ℂ`-algebra automorphism structure for `reflectFourier ν`. -/
def reflectFourierAlgEquiv (ν : ℝ) [Fact (1 ≤ ν)] :
    FourierChebyshevAlgebra ν ≃ₐ[ℂ] FourierChebyshevAlgebra ν where
  toFun := reflectFourier ν
  invFun := reflectFourier ν
  left_inv := reflectFourier_reflectFourier ν
  right_inv := reflectFourier_reflectFourier ν
  map_mul' := reflectFourier_mul ν
  map_add' := (reflectFourier ν).map_add
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- `reflectFourier ν` preserves `chebyshevSymmetricSubalgebra ν`. -/
theorem reflectFourier_mem_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    reflectFourier ν a ∈ chebyshevSymmetricSubalgebra ν := by
  intro n k; simp [ha n (-k)]

private theorem memℓp_conjFourier {ν : ℝ} (a : FourierChebyshevAlgebra ν) :
    Memℓp (fun p ↦ star (a.ofWeightedConv (reflectEquiv p))) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact (reflectEquiv.summable_iff.2 a.summable_norm_ofWeightedConv).congr fun p ↦ by simp

/-- Underlying function of the complex-conjugation involution on `FourierChebyshevAlgebra ν`. -/
def conjFourierFun (ν : ℝ) (a : FourierChebyshevAlgebra ν) : FourierChebyshevAlgebra ν :=
  toWeightedConv ⟨fun p ↦ star (a.ofWeightedConv (reflectEquiv p)), by exact memℓp_conjFourier a⟩

private theorem norm_conjFourierFun (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    ‖conjFourierFun ν a‖ = ‖a‖ := by
  rw [← tsum_norm_ofWeightedConv, ← tsum_norm_ofWeightedConv]
  refine (tsum_congr fun p ↦ ?_).trans (reflectEquiv.tsum_eq fun p ↦ ‖a.ofWeightedConv p‖)
  change ‖star (a.ofWeightedConv (reflectEquiv p))‖ = ‖a.ofWeightedConv (reflectEquiv p)‖
  exact norm_star _

/-- Complex-conjugation involution `conjFourier ν` on `FourierChebyshevAlgebra ν` (acting by
`(n, k) ↦ star (a.coeff (n, -k))` because $T_{|n|}(2\Omega - 1)$ is real while
$\overline{e^{-ikt}} = e^{ikt}$). It is `ℝ`-linear and isometric. -/
def conjFourier (ν : ℝ) : FourierChebyshevAlgebra ν →L[ℝ] FourierChebyshevAlgebra ν :=
  LinearMap.mkContinuous
    { toFun := conjFourierFun ν
      map_add' := fun a b ↦ by
        ext p
        change star ((a + b).ofWeightedConv (reflectEquiv p)) =
          star (a.ofWeightedConv (reflectEquiv p)) + star (b.ofWeightedConv (reflectEquiv p))
        simp
      map_smul' := fun r a ↦ by
        ext p
        change star ((r : ℂ) * a.ofWeightedConv (reflectEquiv p)) =
          (r : ℂ) * star (a.ofWeightedConv (reflectEquiv p))
        simp [star_mul, mul_comm] }
    1 (fun a ↦ by simp [norm_conjFourierFun])

/-- Coefficient formula for `conjFourier ν`:
`(conjFourier ν a).coeff (n, k) = star (a.coeff (n, -k))`. -/
@[simp, grind =] theorem coeff_conjFourier (ν : ℝ)
    (a : FourierChebyshevAlgebra ν) (n k : ℤ) :
    (conjFourier ν a).coeff (n, k) = star (a.coeff (n, -k)) := by
  change star (a.ofWeightedConv (n, -k)) / (fourierChebyshevWeight ν (n, k) : ℂ) = _
  rw [coeff_def, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    fourierChebyshevWeight_def, fourierChebyshevWeight_def, Int.natAbs_neg]

/-- Complex scalar multiplication satisfies `conjFourier ν (c • a) = star c • conjFourier ν a`. -/
@[simp] theorem conjFourier_smul (ν : ℝ) (c : ℂ) (a : FourierChebyshevAlgebra ν) :
    conjFourier ν (c • a) = star c • conjFourier ν a := by
  ext p
  change star (c * a.ofWeightedConv (reflectEquiv p)) =
    star c * star (a.ofWeightedConv (reflectEquiv p))
  rw [star_mul, mul_comm]

/-- `conjFourier ν` is an isometry on `FourierChebyshevAlgebra ν`. -/
@[simp] theorem norm_conjFourier (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    ‖conjFourier ν a‖ = ‖a‖ :=
  norm_conjFourierFun ν a

/-- Operator norm bound `‖conjFourier ν‖ ≤ 1`. -/
theorem opNorm_conjFourier_le (ν : ℝ) : ‖conjFourier ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simp

/-- Exact operator norm `‖conjFourier ν‖ = 1` whenever `1 ≤ ν`. -/
@[simp] theorem opNorm_conjFourier (ν : ℝ) [Fact (1 ≤ ν)] : ‖conjFourier ν‖ = 1 := by
  refine le_antisymm (opNorm_conjFourier_le ν) ?_
  have := (conjFourier ν).ratio_le_opNorm (1 : FourierChebyshevAlgebra ν)
  simpa [norm_conjFourier] using this

/-- `conjFourier ν` is an involution. -/
@[simp] theorem conjFourier_conjFourier (ν : ℝ) (a : FourierChebyshevAlgebra ν) :
    conjFourier ν (conjFourier ν a) = a := by
  ext p
  change star (star (a.ofWeightedConv (reflectEquiv (reflectEquiv p)))) = a.ofWeightedConv p
  simp

/-- `conjFourier ν` preserves the multiplicative identity `1`. -/
@[simp] theorem conjFourier_one (ν : ℝ) [Fact (1 ≤ ν)] : conjFourier ν 1 = 1 := by
  apply ext_coeff; rintro ⟨n, k⟩
  rw [coeff_conjFourier]
  by_cases hnk : (n, k) = (0, 0)
  · rcases Prod.ext_iff.1 hnk with ⟨rfl, rfl⟩
    rw [neg_zero, show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, coeff_one_zero, star_one]
  · have hneg : (n, -k) ≠ (0, 0) := fun h ↦ hnk (by ext <;> simp_all)
    rw [coeff_one_of_ne hneg, coeff_one_of_ne hnk, star_zero]

/-- `conjFourier ν` preserves discrete convolution products. -/
@[simp] theorem conjFourier_mul (ν : ℝ) [Fact (1 ≤ ν)] (a b : FourierChebyshevAlgebra ν) :
    conjFourier ν (a * b) = conjFourier ν a * conjFourier ν b := by
  apply ext_coeff; rintro ⟨n, k⟩
  simp only [coeff_conjFourier, coeff_mul_apply]
  have hstar : star (∑' p : ℤ × ℤ, a.coeff p * b.coeff ((n, -k) - p)) =
      ∑' p : ℤ × ℤ, star (a.coeff p * b.coeff ((n, -k) - p)) :=
    Complex.conjCLE.map_tsum
  rw [hstar]
  refine (reflectEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨m, j⟩ ↦ ?_)
  simp only [reflectEquiv_apply, Prod.mk_sub_mk, coeff_conjFourier, star_mul, mul_comm,
    show -k - -j = -(k - j) by ring]

/-- `conjFourier ν` preserves `chebyshevSymmetricSubalgebra ν`. -/
theorem conjFourier_mem_chebyshevSymmetricSubalgebra (ν : ℝ) [Fact (1 ≤ ν)]
    {a : FourierChebyshevAlgebra ν} (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    conjFourier ν a ∈ chebyshevSymmetricSubalgebra ν := by
  intro n k; simp [ha n (-k)]

end ShiftReflectConj

end DiscreteConvolution
