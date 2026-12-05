module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Perron–Frobenius Theory, Qi's Variational Characterization, and Kronecker Spectral Radius

Layer 3 spectral theory for nonnegative order-`r` hypermatrices (`Hypermatrix r V ℝ`) built on
`PaperLib.LinearAlgebra.NonnegativeTensor.Basic`.

## Main declarations

* `Hypermatrix.principalEigenvector`, `Hypermatrix.isEigenvector_of_isMaxOn_unitSphereNonneg`,
  `Hypermatrix.norm_le_eval_of_isMaxOn_unitSphereNonneg`,
  `Hypermatrix.spectralRadius_eq_eval_principalEigenvector`,
  `Hypermatrix.isEigenvector_principalEigenvector`,
  `Hypermatrix.isEigenvalue_spectralRadius`,
  `Hypermatrix.isGreatest_norm_eigenvalues_spectralRadius`,
  `Hypermatrix.isGreatest_eval_unitSphereNonneg`,
  `Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector`,
  `Hypermatrix.isMaxOn_unitSphereNonneg_iff_isEigenvector`,
  `Hypermatrix.spectralRadius_mono`:
  Qi's bidirectional variational characterization of the spectral radius of a symmetric nonnegative
  hypermatrix and entrywise monotonicity of `spectralRadius`.
* `Hypermatrix.le_of_isEigenvector_of_contract_le_of_mem_posOrthant`,
  `Hypermatrix.ge_of_isEigenvector_of_le_contract_of_mem_posOrthant`,
  `Hypermatrix.IsWeaklyIrreducible`,
  `Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg`,
  `Hypermatrix.principalEigenvector_mem_posOrthant`,
  `Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible`,
  `Hypermatrix.eq_of_isEigenvector_of_mem_posOrthant`,
  `Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant`,
  `Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant`,
  `Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant`,
  `Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg`,
  `Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant`:
  Collatz–Wielandt ratio bounds, weak irreducibility, and the Perron–Frobenius existence,
  positivity, and uniqueness theorem for nonnegative hypermatrices.
* `Hypermatrix.eval_allDistinctTensor`, `Hypermatrix.contract_allDistinctTensor_apply`,
  `Hypermatrix.contract_allDistinctTensor_one`, `Hypermatrix.isWeaklyIrreducible_allDistinctTensor`,
  `Hypermatrix.isEigenvector_allDistinctTensor_uniformVec`,
  `Hypermatrix.spectralRadius_allDistinctTensor`,
  `Hypermatrix.eval_allDistinctTensor_le_factorial`,
  `Hypermatrix.eval_allDistinctTensor_eq_iff_forall_eq`:
  exact spectral radius `(r - 1)!` and unique unit-sphere maximizer of the all-distinct tensor.
* `Hypermatrix.perturbAllOnes`, `Hypermatrix.spectralRadius_perturbAllOnes_le`,
  `Hypermatrix.tendsto_spectralRadius_perturbAllOnes_Ioi`,
  `Hypermatrix.spectralRadius_kronecker_of_isWeaklyIrreducible`,
  `Hypermatrix.spectralRadius_kronecker`:
  positive all-ones perturbation continuity and multiplicativity of the spectral radius under
  Kronecker products of symmetric nonnegative hypermatrices.
-/

@[expose] public section

namespace Hypermatrix

private lemma exists_coord_ne_zero {V R : Type*} [Zero R] {x : V → R} (hx : x ≠ 0) :
    ∃ i : V, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma coord_le_one_of_mem_unitSphereNonneg {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) (i : V) : x i ≤ 1 := by
  have hpow : x i ^ r ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx.1 j) r) (Finset.mem_univ i)).trans_eq hx.2
  by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : r ≠ 0)]

private lemma normalize_mem_unitSphereNonneg {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {y : V → ℝ} (hy : y ∈ nonnegOrthant V) (hsum : 0 < ∑ i : V, y i ^ r) :
    ((∑ i : V, y i ^ r) ^ (-(1 : ℝ) / (r : ℝ))) • y ∈ unitSphereNonneg r V := by
  set S : ℝ := ∑ i : V, y i ^ r
  have hc : 0 < S ^ (-(1 : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hsum _
  refine ⟨fun i ↦ mul_nonneg hc.le (hy i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum.le,
    div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
    inv_mul_cancel₀ hsum.ne']

private lemma eval_le_mul_sum_pow_of_isMaxOn {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {A : Hypermatrix r V ℝ} {x : V → ℝ}
    (hmax : IsMaxOn (eval A) (unitSphereNonneg r V) x) {y : V → ℝ} (hy : y ∈ nonnegOrthant V) :
    eval A y ≤ eval A x * ∑ i : V, y i ^ r := by
  set S : ℝ := ∑ i : V, y i ^ r
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hy i) r
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have hy0 : y = 0 := funext fun i ↦ by
      have hi : y i ^ r = 0 := by
        have hle := Finset.single_le_sum (fun j _ ↦ pow_nonneg (hy j) r) (Finset.mem_univ i)
        linarith [pow_nonneg (hy i) r]
      exact pow_eq_zero_iff (by omega : r ≠ 0) |>.mp hi
    rw [← hS0, hy0, eval_zero_right hr, mul_zero]
  · have hmem := normalize_mem_unitSphereNonneg hr hy hS_pos
    have hle : eval A ((S ^ (-(1 : ℝ) / (r : ℝ))) • y) ≤ eval A x := hmax hmem
    rw [eval_smul_right, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
      div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hS_pos.le
    rwa [mul_comm (S⁻¹), mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one] at hmul

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma contract_mono_vec {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i)
    (i : V) : contract A x i ≤ contract A y i := by
  cases r with
  | zero => simp
  | succ k =>
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hNonneg _)
    exact prod_le_prod_of_nonneg (fun j _ ↦ hx (m j)) (fun j _ ↦ hxy (m j))

/-! ### Section 1: Principal maximizer and Qi's variational characterization -/

section QiVariational
variable {r : ℕ} {V : Type*} [Fintype V]

/-- A chosen maximizer of `eval A` on the compact nonnegative `ℓ_r` unit sphere
`unitSphereNonneg r V` for `2 ≤ r` and `[Nonempty V]`. -/
noncomputable def principalEigenvector [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℝ) :
    V → ℝ :=
  ((isCompact_unitSphereNonneg (by omega : 1 ≤ r) V).exists_isMaxOn
    (nonempty_unitSphereNonneg (by omega : 1 ≤ r) V) (continuous_eval A).continuousOn).choose

theorem principalEigenvector_mem_unitSphereNonneg [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℝ) : principalEigenvector hr A ∈ unitSphereNonneg r V :=
  ((isCompact_unitSphereNonneg (by omega : 1 ≤ r) V).exists_isMaxOn
    (nonempty_unitSphereNonneg (by omega : 1 ≤ r) V) (continuous_eval A).continuousOn).choose_spec.1

theorem isMaxOn_principalEigenvector [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℝ) :
    IsMaxOn (eval A) (unitSphereNonneg r V) (principalEigenvector hr A) :=
  ((isCompact_unitSphereNonneg (by omega : 1 ≤ r) V).exists_isMaxOn
    (nonempty_unitSphereNonneg (by omega : 1 ≤ r) V) (continuous_eval A).continuousOn).choose_spec.2

theorem principalEigenvector_ne_zero [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℝ) :
    principalEigenvector hr A ≠ 0 :=
  ne_zero_of_mem_unitSphereNonneg (by omega) (principalEigenvector_mem_unitSphereNonneg hr A)

/-- First-order KKT optimality on `unitSphereNonneg r V`: every maximizer `x` of `eval A` on
`unitSphereNonneg r V` for a symmetric nonnegative order-`r` (`2 ≤ r`) hypermatrix `A` is an
eigenvector of `A` with eigenvalue `eval A x`. -/
theorem isEigenvector_of_isMaxOn_unitSphereNonneg (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V)
    (hmax : IsMaxOn (eval A) (unitSphereNonneg r V) x) : A.IsEigenvector (eval A x) x := by
  classical
  refine ⟨ne_zero_of_mem_unitSphereNonneg (by omega) hx, funext fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, powVec_apply]
  set μ : ℝ := eval A x
  let e : V → ℝ := Pi.single i 1
  let h : ℝ → ℝ := fun t ↦ eval A (x + t • e) - μ * eval (unitTensor r V) (x + t • e)
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh0 : h 0 = 0 := by simp [h, μ, eval_unitTensor hr1, hx.2]
  have hderiv : HasDerivAt h ((r : ℝ) * contract A x i - μ * ((r : ℝ) * x i ^ (r - 1))) 0 := by
    have h1 := hasDerivAt_eval_add_smul_single hr1 hSym x i
    have h2 : HasDerivAt (fun t : ℝ ↦ eval (unitTensor r V) (x + t • e))
        ((r : ℝ) * x i ^ (r - 1)) 0 := by
      simpa [contract_unitTensor_apply hr1, e] using
        hasDerivAt_eval_add_smul_single hr1 (isSymmetric_unitTensor r V) x i
    exact h1.sub (h2.const_mul μ)
  have hnonpos_of_nonneg : ∀ t : ℝ, (x + t • e) ∈ nonnegOrthant V → h t ≤ 0 := fun t ht ↦ by
    have hle := eval_le_mul_sum_pow_of_isMaxOn hr1 hmax ht
    rw [← eval_unitTensor hr1] at hle
    exact sub_nonpos.mpr hle
  rcases (hx.1 i).eq_or_lt with hxi0 | hxi_pos
  · have hslope_nonpos : ∀ t ∈ Set.Ioi (0 : ℝ), t⁻¹ * (h t - h 0) ≤ 0 := fun t ht ↦ by
      have ht_mem : x + t • e ∈ nonnegOrthant V := fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
        by_cases hji : j = i
        · subst hji; simp [← hxi0, ht.out.le]
        · simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hji, hx.1 j]
      rw [hh0, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.out.le) (hnonpos_of_nonneg t ht_mem)
    have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (h t - h 0))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((r : ℝ) * contract A x i - μ * ((r : ℝ) * x i ^ (r - 1)))) := by
      simpa [smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right
    have hd_nonpos : (r : ℝ) * contract A x i - μ * ((r : ℝ) * x i ^ (r - 1)) ≤ 0 :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall hslope_nonpos)
    have hpow0 : x i ^ (r - 1) = 0 := by rw [← hxi0, zero_pow (by omega)]
    rw [hpow0, mul_zero, mul_zero, sub_zero] at hd_nonpos
    have hle0 : contract A x i ≤ 0 := nonpos_of_mul_nonpos_right hd_nonpos hr_pos
    have hge0 : 0 ≤ contract A x i := contract_nonneg hNonneg hx.1 i
    rw [hpow0, mul_zero]; exact le_antisymm hle0 hge0
  · have hloc : IsLocalMax h 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hxi_pos) hxi_pos) fun t ht ↦ ?_
      have ht_mem : x + t • e ∈ nonnegOrthant V := fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, mul_one]; linarith [ht.1]
        · simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hji, hx.1 j]
      rw [hh0]; exact hnonpos_of_nonneg t ht_mem
    have hd0 := hloc.hasDerivAt_eq_zero hderiv
    have heq : (r : ℝ) * contract A x i = (r : ℝ) * (μ * x i ^ (r - 1)) := by linarith
    exact mul_left_cancel₀ hr_pos.ne' heq

/-- Complex eigenvalue modulus bound: for `1 ≤ r` and nonnegative `A`, the modulus of every complex
eigenvalue of `toComplex A` is at most the maximum of `eval A` on `unitSphereNonneg r V`. -/
theorem norm_le_eval_of_isMaxOn_unitSphereNonneg (hr : 1 ≤ r) {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {x : V → ℝ} (hmax : IsMaxOn (eval A) (unitSphereNonneg r V) x)
    {μ : ℂ} {z : V → ℂ} (hz : IsEigenvector (R := ℂ) (toComplex A) μ z) :
    ‖μ‖ ≤ eval A x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let a : V → ℝ := fun i ↦ ‖z i‖
  have ha : a ∈ nonnegOrthant V := fun i ↦ norm_nonneg (z i)
  obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero hz.1
  have hS_pos : 0 < ∑ i : V, a i ^ (k + 1) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi₁) _)
      (Finset.single_le_sum (fun j _ ↦ pow_nonneg (ha j) _) (Finset.mem_univ i₁))
  have hcoord (i : V) : ‖μ‖ * a i ^ (k + 1) ≤ a i * contract A a i := by
    have heq := congrFun hz.2 i
    simp only [Nat.add_sub_cancel, contract_apply_succ, toComplex_apply, Pi.smul_apply, smul_eq_mul,
      powVec_apply] at heq
    have hnorm_c : ‖μ * z i ^ k‖ ≤ contract A a i := by
      rw [← heq]
      calc ‖∑ m : Fin k → V, (A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖
          ≤ ∑ m : Fin k → V, ‖(A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖ := norm_sum_le _ _
        _ = ∑ m : Fin k → V, A (Fin.cons i m) * ∏ j : Fin k, a (m j) :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hNonneg _),
                norm_prod]
        _ = contract A a i := rfl
    calc ‖μ‖ * a i ^ (k + 1) = a i * (‖μ‖ * a i ^ k) := by rw [pow_succ]; ring
      _ = a i * ‖μ * z i ^ k‖ := by rw [norm_mul, norm_pow]
      _ ≤ a i * contract A a i := mul_le_mul_of_nonneg_left hnorm_c (ha i)
  have hsum : ‖μ‖ * ∑ i : V, a i ^ (k + 1) ≤ eval A x * ∑ i : V, a i ^ (k + 1) := by
    calc ‖μ‖ * ∑ i : V, a i ^ (k + 1)
        = ∑ i : V, ‖μ‖ * a i ^ (k + 1) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : V, a i * contract A a i := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = eval A a := (eval_eq_sum_mul_contract (Nat.succ_pos k) A a).symm
      _ ≤ eval A x * ∑ i : V, a i ^ (k + 1) :=
          eval_le_mul_sum_pow_of_isMaxOn (Nat.succ_pos k) hmax ha
  exact le_of_mul_le_mul_right hsum hS_pos

/-- For a symmetric nonnegative order-`r` (`2 ≤ r`) hypermatrix `A` on nonempty finite `V`,
`A.spectralRadius` equals `eval A (principalEigenvector hr A)`. -/
theorem spectralRadius_eq_eval_principalEigenvector [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    A.spectralRadius = eval A (principalEigenvector hr A) := by
  have hmem := principalEigenvector_mem_unitSphereNonneg hr A
  have hmax := isMaxOn_principalEigenvector hr A
  have heig := isEigenvector_of_isMaxOn_unitSphereNonneg hr hSym hNonneg hmem hmax
  have hnonneg : 0 ≤ eval A (principalEigenvector hr A) := eval_nonneg hNonneg hmem.1
  apply le_antisymm
  · refine csSup_le ⟨‖((eval A (principalEigenvector hr A) : ℝ) : ℂ)‖,
      ⟨_, heig.isEigenvalue.toComplex, rfl⟩⟩ ?_
    rintro _ ⟨μ, ⟨z, hz⟩, rfl⟩
    exact norm_le_eval_of_isMaxOn_unitSphereNonneg (by omega) hNonneg hmax hz
  · have hle := abs_le_spectralRadius (by omega) heig.isEigenvalue
    rwa [abs_of_nonneg hnonneg] at hle

/-- `principalEigenvector hr A` is an eigenvector of `A` corresponding to `A.spectralRadius`. -/
theorem isEigenvector_principalEigenvector [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    A.IsEigenvector A.spectralRadius (principalEigenvector hr A) := by
  rw [spectralRadius_eq_eval_principalEigenvector hr hSym hNonneg]
  exact isEigenvector_of_isMaxOn_unitSphereNonneg hr hSym hNonneg
    (principalEigenvector_mem_unitSphereNonneg hr A) (isMaxOn_principalEigenvector hr A)

/-- For symmetric nonnegative `A` (`2 ≤ r`, `[Nonempty V]`), `A.spectralRadius` is a real
eigenvalue of `A`. -/
theorem isEigenvalue_spectralRadius [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) : A.IsEigenvalue A.spectralRadius :=
  (isEigenvector_principalEigenvector hr hSym hNonneg).isEigenvalue

/-- `A.spectralRadius` is the greatest modulus of any complex eigenvalue of `toComplex A`. -/
theorem isGreatest_norm_eigenvalues_spectralRadius [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    IsGreatest { t : ℝ | ∃ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ ∧ t = ‖μ‖ }
      A.spectralRadius :=
  ⟨⟨(A.spectralRadius : ℂ), (isEigenvalue_spectralRadius hr hSym hNonneg).toComplex, by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (spectralRadius_nonneg A)]⟩,
   by rintro _ ⟨μ, hμ, rfl⟩; exact norm_le_spectralRadius (by omega) hμ⟩

/-- Rayleigh upper bound on `unitSphereNonneg r V`: `eval A x ≤ A.spectralRadius`. -/
theorem eval_le_spectralRadius [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) :
    eval A x ≤ A.spectralRadius := by
  rw [spectralRadius_eq_eval_principalEigenvector hr hSym hNonneg]
  exact isMaxOn_principalEigenvector hr A hx

/-- Homogeneous Rayleigh upper bound on `nonnegOrthant V`:
`eval A y ≤ A.spectralRadius * ∑ i, y i ^ r`. -/
theorem eval_le_spectralRadius_mul_sum_pow [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) {y : V → ℝ} (hy : y ∈ nonnegOrthant V) :
    eval A y ≤ A.spectralRadius * ∑ i : V, y i ^ r := by
  rw [spectralRadius_eq_eval_principalEigenvector hr hSym hNonneg]
  exact eval_le_mul_sum_pow_of_isMaxOn (by omega) (isMaxOn_principalEigenvector hr A) hy

/-- **Qi's variational formula**: `A.spectralRadius` is the maximum of `eval A` on
`unitSphereNonneg r V`. -/
theorem isGreatest_eval_unitSphereNonneg [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    IsGreatest (eval A '' unitSphereNonneg r V) A.spectralRadius :=
  ⟨⟨principalEigenvector hr A, principalEigenvector_mem_unitSphereNonneg hr A,
    (spectralRadius_eq_eval_principalEigenvector hr hSym hNonneg).symm⟩,
   by rintro _ ⟨x, hx, rfl⟩; exact eval_le_spectralRadius hr hSym hNonneg hx⟩

theorem spectralRadius_eq_sSup_eval_unitSphereNonneg [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    A.spectralRadius = sSup (eval A '' unitSphereNonneg r V) :=
  (isGreatest_eval_unitSphereNonneg hr hSym hNonneg).csSup_eq.symm

/-- **Qi's bidirectional variational characterization**: for `x ∈ unitSphereNonneg r V`,
`eval A x = A.spectralRadius` if and only if `x` is an eigenvector for `A.spectralRadius`. -/
theorem eval_eq_spectralRadius_iff_isEigenvector [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) :
    eval A x = A.spectralRadius ↔ A.IsEigenvector A.spectralRadius x := by
  constructor
  · intro heq
    have hmax : IsMaxOn (eval A) (unitSphereNonneg r V) x := fun y hy ↦ by
      rw [heq]; exact eval_le_spectralRadius hr hSym hNonneg hy
    rw [← heq]
    exact isEigenvector_of_isMaxOn_unitSphereNonneg hr hSym hNonneg hx hmax
  · intro heig
    rw [heig.eval_eq (by omega), hx.2, mul_one]

/-- A vector `x ∈ unitSphereNonneg r V` maximizes `eval A` on `unitSphereNonneg r V` if and only if
`x` is an eigenvector of `A` corresponding to `A.spectralRadius`. -/
theorem isMaxOn_unitSphereNonneg_iff_isEigenvector [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) :
    IsMaxOn (eval A) (unitSphereNonneg r V) x ↔ A.IsEigenvector A.spectralRadius x := by
  rw [← eval_eq_spectralRadius_iff_isEigenvector hr hSym hNonneg hx]
  refine ⟨fun hmax ↦ le_antisymm (eval_le_spectralRadius hr hSym hNonneg hx) ?_,
    fun heq y hy ↦ heq ▸ eval_le_spectralRadius hr hSym hNonneg hy⟩
  rw [spectralRadius_eq_eval_principalEigenvector hr hSym hNonneg]
  exact hmax (principalEigenvector_mem_unitSphereNonneg hr A)

/-- Entrywise monotonicity of `spectralRadius` for symmetric nonnegative hypermatrices. -/
theorem spectralRadius_mono [Nonempty V] (hr : 2 ≤ r) {A B : Hypermatrix r V ℝ}
    (hASym : A.IsSymmetric) (hANonneg : A.IsNonneg) (hBSym : B.IsSymmetric)
    (hAB : ∀ m, A m ≤ B m) : A.spectralRadius ≤ B.spectralRadius := by
  have hBNonneg : B.IsNonneg := fun m ↦ (hANonneg m).trans (hAB m)
  rw [spectralRadius_eq_eval_principalEigenvector hr hASym hANonneg]
  exact (eval_mono hAB (principalEigenvector_mem_unitSphereNonneg hr A).1).trans
    (eval_le_spectralRadius hr hBSym hBNonneg (principalEigenvector_mem_unitSphereNonneg hr A))

end QiVariational

/-! ### Section 2: Collatz–Wielandt bounds, weak irreducibility, and Perron–Frobenius theorem -/

section CollatzWielandt
variable {r : ℕ} {V : Type*} [Fintype V]

/-- **Collatz–Wielandt upper bound**: for `1 ≤ r` and nonnegative `A`, if `x ∈ nonnegOrthant V` is
an eigenvector with eigenvalue `μ₁` and `y ∈ posOrthant V` satisfies
`contract A y i ≤ μ₂ * y i ^ (r - 1)` for all `i`, then `μ₁ ≤ μ₂`. -/
theorem le_of_isEigenvector_of_contract_le_of_mem_posOrthant (hr : 1 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {μ₁ μ₂ : ℝ} {x y : V → ℝ}
    (hx_nonneg : x ∈ nonnegOrthant V) (hx : A.IsEigenvector μ₁ x)
    (hy : y ∈ posOrthant V) (hsub : ∀ i : V, contract A y i ≤ μ₂ * y i ^ (r - 1)) :
    μ₁ ≤ μ₂ := by
  obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero hx.1
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ x i / y i) ⟨i₁, Finset.mem_univ i₁⟩
  set c : ℝ := x i₀ / y i₀
  have hc_pos : 0 < c :=
    lt_of_lt_of_le (div_pos (lt_of_le_of_ne (hx_nonneg i₁) hi₁.symm) (hy i₁))
      (hmax i₁ (Finset.mem_univ i₁))
  have hxi₀ : x i₀ = c * y i₀ := (div_mul_cancel₀ (x i₀) (hy i₀).ne').symm
  have hle : ∀ j : V, x j ≤ c * y j := fun j ↦
    (div_le_iff₀ (hy j)).mp (hmax j (Finset.mem_univ j))
  have hcy_pow_pos : 0 < (c * y i₀) ^ (r - 1) := pow_pos (mul_pos hc_pos (hy i₀)) _
  have hineq : μ₁ * (c * y i₀) ^ (r - 1) ≤ μ₂ * (c * y i₀) ^ (r - 1) := by
    calc μ₁ * (c * y i₀) ^ (r - 1) = μ₁ * x i₀ ^ (r - 1) := by rw [hxi₀]
      _ = contract A x i₀ := (congrFun hx.2 i₀).symm
      _ ≤ contract A (c • y) i₀ := contract_mono_vec hNonneg hx_nonneg hle i₀
      _ = c ^ (r - 1) * contract A y i₀ := by rw [contract_smul_right hr]; rfl
      _ ≤ c ^ (r - 1) * (μ₂ * y i₀ ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (hsub i₀) (pow_nonneg hc_pos.le _)
      _ = μ₂ * (c * y i₀) ^ (r - 1) := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right hineq hcy_pow_pos

/-- **Collatz–Wielandt lower bound**: for `1 ≤ r` and nonnegative `A`, if `x ∈ posOrthant V` is an
eigenvector with eigenvalue `μ₁` and nonzero `y ∈ nonnegOrthant V` satisfies
`μ₂ * y i ^ (r - 1) ≤ contract A y i` for all `i`, then `μ₂ ≤ μ₁`. -/
theorem ge_of_isEigenvector_of_le_contract_of_mem_posOrthant (hr : 1 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {μ₁ μ₂ : ℝ} {x y : V → ℝ}
    (hx_pos : x ∈ posOrthant V) (hx : A.IsEigenvector μ₁ x)
    (hy_nonneg : y ∈ nonnegOrthant V) (hy_ne : y ≠ 0)
    (hsup : ∀ i : V, μ₂ * y i ^ (r - 1) ≤ contract A y i) :
    μ₂ ≤ μ₁ := by
  obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero hy_ne
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ y i / x i) ⟨i₁, Finset.mem_univ i₁⟩
  set c : ℝ := y i₀ / x i₀
  have hc_pos : 0 < c :=
    lt_of_lt_of_le (div_pos (lt_of_le_of_ne (hy_nonneg i₁) hi₁.symm) (hx_pos i₁))
      (hmax i₁ (Finset.mem_univ i₁))
  have hyi₀ : y i₀ = c * x i₀ := (div_mul_cancel₀ (y i₀) (hx_pos i₀).ne').symm
  have hle : ∀ j : V, y j ≤ c * x j := fun j ↦
    (div_le_iff₀ (hx_pos j)).mp (hmax j (Finset.mem_univ j))
  have hcx_pow_pos : 0 < (c * x i₀) ^ (r - 1) := pow_pos (mul_pos hc_pos (hx_pos i₀)) _
  have hineq : μ₂ * (c * x i₀) ^ (r - 1) ≤ μ₁ * (c * x i₀) ^ (r - 1) := by
    calc μ₂ * (c * x i₀) ^ (r - 1) = μ₂ * y i₀ ^ (r - 1) := by rw [hyi₀]
      _ ≤ contract A y i₀ := hsup i₀
      _ ≤ contract A (c • x) i₀ := contract_mono_vec hNonneg hy_nonneg hle i₀
      _ = c ^ (r - 1) * contract A x i₀ := by rw [contract_smul_right hr]; rfl
      _ = c ^ (r - 1) * (μ₁ * x i₀ ^ (r - 1)) := by rw [congrFun hx.2 i₀]; rfl
      _ = μ₁ * (c * x i₀) ^ (r - 1) := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right hineq hcx_pow_pos

/-- Any two eigenpairs of a nonnegative hypermatrix (`1 ≤ r`) having strictly positive eigenvectors
share the same eigenvalue. -/
theorem eq_of_isEigenvector_of_mem_posOrthant (hr : 1 ≤ r) {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {μ₁ μ₂ : ℝ} {x y : V → ℝ}
    (hx_pos : x ∈ posOrthant V) (hy_pos : y ∈ posOrthant V)
    (hx : A.IsEigenvector μ₁ x) (hy : A.IsEigenvector μ₂ y) : μ₁ = μ₂ :=
  le_antisymm
    (le_of_isEigenvector_of_contract_le_of_mem_posOrthant hr hNonneg
      (posOrthant_subset_nonnegOrthant V hx_pos) hx hy_pos fun i ↦ by rw [congrFun hy.2 i]; rfl)
    (le_of_isEigenvector_of_contract_le_of_mem_posOrthant hr hNonneg
      (posOrthant_subset_nonnegOrthant V hy_pos) hy hx_pos fun i ↦ by rw [congrFun hx.2 i]; rfl)

/-- Any strictly positive eigenvector of a symmetric nonnegative order-`r` (`2 ≤ r`) hypermatrix
corresponds to `A.spectralRadius`. -/
theorem eq_spectralRadius_of_isEigenvector_of_mem_posOrthant [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    {μ : ℝ} {x : V → ℝ} (hx_pos : x ∈ posOrthant V) (hx : A.IsEigenvector μ x) :
    μ = A.spectralRadius := by
  apply le_antisymm
  · exact (le_abs_self μ).trans (abs_le_spectralRadius (by omega) hx.isEigenvalue)
  · exact le_of_isEigenvector_of_contract_le_of_mem_posOrthant (by omega) hNonneg
      (principalEigenvector_mem_unitSphereNonneg hr A).1
      (isEigenvector_principalEigenvector hr hSym hNonneg) hx_pos
      fun i ↦ by rw [congrFun hx.2 i]; rfl

end CollatzWielandt

section WeakIrreducibility
variable {r : ℕ} {V R : Type*}

/-- Friedland–Gaubert–Han weak irreducibility of an order-`r` hypermatrix: for every nonempty proper
subset `I ⊂ V`, there is a multi-index `m` with `0 < A m`, head `m 0 ∈ I`, and some coordinate
outside `I` (equivalently, strong connectivity of the associated directed graph when `1 ≤ r`). -/
def IsWeaklyIrreducible [Zero R] [LT R] (A : Hypermatrix r V R) : Prop :=
  ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
    ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ ∈ I) ∧ ∃ j : Fin r, m j ∉ I

theorem isWeaklyIrreducible_def [Zero R] [LT R] (A : Hypermatrix r V R) :
    A.IsWeaklyIrreducible =
      ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
        ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ ∈ I) ∧ ∃ j : Fin r, m j ∉ I := rfl

@[simp, grind =] theorem isWeaklyIrreducible_iff [Zero R] [LT R] (A : Hypermatrix r V R) :
    A.IsWeaklyIrreducible ↔
      ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
        ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ ∈ I) ∧ ∃ j : Fin r, m j ∉ I := Iff.rfl

theorem isWeaklyIrreducible_iff_of_pos [Zero R] [LT R] (hr : 0 < r) (A : Hypermatrix r V R) :
    A.IsWeaklyIrreducible ↔
      ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
        ∃ m : Fin r → V, 0 < A m ∧ m ⟨0, hr⟩ ∈ I ∧ ∃ j : Fin r, m j ∉ I :=
  ⟨fun h I hne huniv ↦ by
    obtain ⟨m, hm, ⟨_, h0⟩, hj⟩ := h I hne huniv; exact ⟨m, hm, h0, hj⟩,
   fun h I hne huniv ↦ by
    obtain ⟨m, hm, h0, hj⟩ := h I hne huniv; exact ⟨m, hm, ⟨hr, h0⟩, hj⟩⟩

theorem isWeaklyIrreducible_of_subsingleton [Subsingleton V] [Zero R] [LT R]
    (A : Hypermatrix r V R) : A.IsWeaklyIrreducible := fun _ ⟨a, ha⟩ huniv ↦
  absurd (Set.eq_univ_iff_forall.mpr fun b ↦ Subsingleton.elim b a ▸ ha) huniv

/-- Every entrywise strictly positive hypermatrix of order `2 ≤ r` is weakly irreducible. -/
theorem isWeaklyIrreducible_of_pos [Zero R] [LT R] (hr : 2 ≤ r) {A : Hypermatrix r V R}
    (hpos : ∀ m : Fin r → V, 0 < A m) : A.IsWeaklyIrreducible := by
  classical
  rw [isWeaklyIrreducible_iff_of_pos (by omega)]
  intro I ⟨a, ha⟩ huniv
  have ⟨b, hb⟩ : ∃ b : V, b ∉ I := by
    by_contra hall; push Not at hall; exact huniv (Set.eq_univ_iff_forall.mpr hall)
  let m : Fin r → V := fun j ↦ if j.val = 0 then a else b
  exact ⟨m, hpos m, by simp [m, ha], ⟨1, by omega⟩, by simp [m, hb]⟩

/-- Weak irreducibility is upward-closed under entrywise inequalities `A ≤ B`. -/
theorem IsWeaklyIrreducible.mono [Zero R] [Preorder R] {A B : Hypermatrix r V R}
    (hA : A.IsWeaklyIrreducible) (hAB : ∀ m, A m ≤ B m) : B.IsWeaklyIrreducible :=
  fun I hne huniv ↦ by
    obtain ⟨m, hm, h0, hj⟩ := hA I hne huniv
    exact ⟨m, lt_of_lt_of_le hm (hAB m), h0, hj⟩

end WeakIrreducibility

section PerronFrobenius
variable {r : ℕ} {V : Type*} [Fintype V]

/-- **Perron–Frobenius positivity**: for a nonnegative weakly irreducible hypermatrix `A` of order
`2 ≤ r`, every maximizer `x` of `eval A` on `unitSphereNonneg r V` is strictly positive. -/
theorem mem_posOrthant_of_isMaxOn_unitSphereNonneg (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) {x : V → ℝ}
    (hx : x ∈ unitSphereNonneg r V) (hmax : IsMaxOn (eval A) (unitSphereNonneg r V) x) :
    x ∈ posOrthant V := by
  classical
  by_contra hnot
  simp only [mem_posOrthant, not_forall, not_lt] at hnot
  obtain ⟨i₀, hi₀_le⟩ := hnot
  have hi₀0 : x i₀ = 0 := le_antisymm hi₀_le (hx.1 i₀)
  let J : Set V := { i : V | 0 < x i }
  have hJ_ne : J.Nonempty := by
    obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero (ne_zero_of_mem_unitSphereNonneg (by omega) hx)
    exact ⟨i₁, lt_of_le_of_ne (hx.1 i₁) hi₁.symm⟩
  have hJ_univ : J ≠ Set.univ := fun h ↦ by
    have : i₀ ∈ J := h ▸ Set.mem_univ i₀; linarith [this.out]
  obtain ⟨m₀, hm₀_pos, hm₀_head, ⟨k₀, hk₀⟩⟩ :=
    (isWeaklyIrreducible_iff_of_pos (by omega) A).mp hIrr J hJ_ne hJ_univ
  let K : Finset (Fin r) := Finset.univ.filter (fun s ↦ m₀ s ∉ J)
  let Jc : Finset V := Finset.univ.filter (fun i ↦ i ∉ J)
  have hK_lt : K.card < r := by
    have hss : K ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
      have : (⟨0, by omega⟩ : Fin r) ∈ K := h ▸ Finset.mem_univ _
      exact (Finset.mem_filter.mp this).2 hm₀_head
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  have hx0 : ∀ i : V, i ∉ J → x i = 0 := fun i hi ↦ le_antisymm (not_lt.mp hi) (hx.1 i)
  have hprod_x_m0 : ∏ s : Fin r, x (m₀ s) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k₀) (hx0 _ hk₀)
  set P : ℝ := A m₀ * ∏ s ∈ Kᶜ, x (m₀ s)
  have hP_pos : 0 < P := mul_pos hm₀_pos (Finset.prod_pos fun s hs ↦ by
    have hs' : s ∉ K := Finset.mem_compl.mp hs
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs'
    exact hs')
  have hkey (ε : ℝ) (hε : 0 < ε) : P * ε ^ K.card ≤ (eval A x * (Jc.card : ℝ)) * ε ^ r := by
    let y : V → ℝ := fun i ↦ if i ∈ J then x i else ε
    have hy_nonneg : y ∈ nonnegOrthant V := fun i ↦ by
      dsimp only [y]; split_ifs; exacts [hx.1 i, hε.le]
    have hxy : ∀ i : V, x i ≤ y i := fun i ↦ by
      dsimp only [y]; split_ifs with hi; exacts [le_rfl, (hx0 i hi).trans_le hε.le]
    have hprod_y_m0 : A m₀ * ∏ s : Fin r, y (m₀ s) = P * ε ^ K.card := by
      rw [← Finset.prod_mul_prod_compl K (fun s ↦ y (m₀ s))]
      have h1 : ∏ s ∈ K, y (m₀ s) = ε ^ K.card :=
        (Finset.prod_congr rfl fun s hs ↦ by
          simp [y, (Finset.mem_filter.mp hs).2]).trans (Finset.prod_const ε)
      have h2 : ∏ s ∈ Kᶜ, y (m₀ s) = ∏ s ∈ Kᶜ, x (m₀ s) :=
        Finset.prod_congr rfl fun s hs ↦ by
          have hs' : m₀ s ∈ J := by simpa [K] using Finset.mem_compl.mp hs
          simp [y, hs']
      rw [h1, h2]; simp only [P]; ring
    have heval_lo : eval A x + P * ε ^ K.card ≤ eval A y := by
      rw [eval_def A x, eval_def A y,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀),
        hprod_x_m0, mul_zero, zero_add, hprod_y_m0, add_comm]
      refine add_le_add_right (Finset.sum_le_sum fun m _ ↦ ?_) _
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod_of_nonneg (fun s _ ↦ hx.1 (m s)) (fun s _ ↦ hxy (m s))) (hNonneg m)
    have hsum_y : ∑ i : V, y i ^ r = 1 + (Jc.card : ℝ) * ε ^ r := by
      rw [← Finset.sum_add_sum_compl Jc (fun i ↦ y i ^ r)]
      have h1 : ∑ i ∈ Jc, y i ^ r = (Jc.card : ℝ) * ε ^ r :=
        (Finset.sum_congr rfl fun i hi ↦ show y i ^ r = ε ^ r by
          simp [y, (Finset.mem_filter.mp hi).2]).trans (by simp [nsmul_eq_mul])
      have h2 : ∑ i ∈ Jcᶜ, y i ^ r = 1 := by
        have hsub : ∑ i ∈ Jcᶜ, y i ^ r = ∑ i ∈ Jcᶜ, x i ^ r :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hi' : i ∈ J := by simpa [Jc] using Finset.mem_compl.mp hi
            simp [y, hi']
        have h0 : ∑ i ∈ Jc, x i ^ r = 0 := Finset.sum_eq_zero fun i hi ↦ by
          rw [hx0 i (Finset.mem_filter.mp hi).2, zero_pow (by omega)]
        rw [hsub, ← hx.2, ← Finset.sum_add_sum_compl Jc (fun i ↦ x i ^ r), h0, zero_add]
      rw [h1, h2, add_comm]
    have heval_hi : eval A y ≤ eval A x * (1 + (Jc.card : ℝ) * ε ^ r) := by
      rw [← hsum_y]; exact eval_le_mul_sum_pow_of_isMaxOn (by omega) hmax hy_nonneg
    linarith
  set M : ℝ := eval A x * (Jc.card : ℝ)
  have hM_nonneg : 0 ≤ M := mul_nonneg (eval_nonneg hNonneg hx.1) (Nat.cast_nonneg _)
  set ε : ℝ := min (1 / 2) (P / (2 * (M + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hP_pos (by linarith))
  have hpow : ε ^ r ≤ ε ^ (K.card + 1) :=
    pow_le_pow_of_le_one hε_pos.le ((min_le_left _ _).trans (by norm_num)) hK_lt
  have hbound : P * ε ^ K.card ≤ (M * ε) * ε ^ K.card := by
    calc P * ε ^ K.card ≤ M * ε ^ r := hkey ε hε_pos
      _ ≤ M * ε ^ (K.card + 1) := mul_le_mul_of_nonneg_left hpow hM_nonneg
      _ = (M * ε) * ε ^ K.card := by rw [pow_succ]; ring
  have hP_le : P ≤ M * ε := le_of_mul_le_mul_right hbound (pow_pos hε_pos K.card)
  have hMε_lt : M * ε < P := by
    have hM1_pos : (0 : ℝ) < M + 1 := by linarith
    calc M * ε ≤ M * (P / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nonneg
      _ < (M + 1) * (P / (2 * (M + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hP_pos (by linarith))
      _ = P / 2 := by field_simp
      _ < P := by linarith
  linarith

/-- For nonnegative weakly irreducible `A` (`2 ≤ r`, `[Nonempty V]`), `principalEigenvector hr A`
lies in `posOrthant V`. -/
theorem principalEigenvector_mem_posOrthant [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    principalEigenvector hr A ∈ posOrthant V :=
  mem_posOrthant_of_isMaxOn_unitSphereNonneg hr hNonneg hIrr
    (principalEigenvector_mem_unitSphereNonneg hr A) (isMaxOn_principalEigenvector hr A)

/-- For a symmetric nonnegative weakly irreducible hypermatrix `A` of order `2 ≤ r` on a nontrivial
finite index set `V`, `0 < A.spectralRadius`. -/
theorem spectralRadius_pos_of_isWeaklyIrreducible [Nontrivial V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) : 0 < A.spectralRadius := by
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have huniv : ({v₀} : Set V) ≠ Set.univ := fun h ↦
    hne (h ▸ Set.mem_univ v₁ : v₁ ∈ ({v₀} : Set V)).symm
  obtain ⟨m, hm_pos, -, -⟩ :=
    (isWeaklyIrreducible_iff_of_pos (by omega) A).mp hIrr {v₀} ⟨v₀, rfl⟩ huniv
  have hu_pos : uniformVec r V ∈ posOrthant V := uniformVec_mem_posOrthant
  have hterm : 0 < A m * ∏ j : Fin r, uniformVec r V (m j) :=
    mul_pos hm_pos (Finset.prod_pos fun j _ ↦ hu_pos (m j))
  have hle : A m * ∏ j : Fin r, uniformVec r V (m j) ≤ eval A (uniformVec r V) :=
    Finset.single_le_sum (fun n _ ↦ mul_nonneg (hNonneg n)
      (Finset.prod_nonneg fun j _ ↦ (hu_pos (n j)).le)) (Finset.mem_univ m)
  exact (lt_of_lt_of_le hterm hle).trans_le
    (eval_le_spectralRadius hr hSym hNonneg (uniformVec_mem_unitSphereNonneg (by omega)))

/-- **Perron–Frobenius positive eigenvector uniqueness (up to positive scaling)**: if `A` (`2 ≤ r`)
is nonnegative and weakly irreducible, any two strictly positive eigenvectors of `A` are positive
scalar multiples of each other. -/
theorem exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    {μ₁ μ₂ : ℝ} {x y : V → ℝ} (hx_pos : x ∈ posOrthant V) (hy_pos : y ∈ posOrthant V)
    (hx : A.IsEigenvector μ₁ x) (hy : A.IsEigenvector μ₂ y) :
    ∃ c : ℝ, 0 < c ∧ x = c • y := by
  have hμ : μ₁ = μ₂ := eq_of_isEigenvector_of_mem_posOrthant (by omega) hNonneg hx_pos hy_pos hx hy
  subst hμ
  by_cases hV : Nonempty V
  · obtain ⟨i₀, -, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ x i / y i) Finset.univ_nonempty
    set c : ℝ := x i₀ / y i₀
    have hc_pos : 0 < c := div_pos (hx_pos i₀) (hy_pos i₀)
    have hci₀ : x i₀ = c * y i₀ := (div_mul_cancel₀ (x i₀) (hy_pos i₀).ne').symm
    have hle : ∀ i : V, c * y i ≤ x i := fun i ↦
      (le_div_iff₀ (hy_pos i)).mp (hmin i (Finset.mem_univ i))
    refine ⟨c, hc_pos, funext fun i ↦ ?_⟩
    by_contra hne
    let J : Set V := { j : V | x j = c * y j }
    have hJ_univ : J ≠ Set.univ := fun h ↦
      hne (by have hiJ : i ∈ J := h ▸ Set.mem_univ i; exact hiJ)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    obtain ⟨m₀, hm₀_pos, hm₀_head, ⟨k₀, hk₀⟩⟩ :=
      (isWeaklyIrreducible_iff_of_pos (Nat.succ_pos k) A).mp hIrr J ⟨i₀, hci₀⟩ hJ_univ
    have hm₀0 : m₀ 0 ∈ J := hm₀_head
    have hk₀_ne0 : k₀ ≠ 0 := fun h ↦ hk₀ (h ▸ hm₀0)
    let j₀ : Fin k := k₀.pred hk₀_ne0
    let i' : V := m₀ 0
    let t₀ : Fin k → V := Fin.tail m₀
    have ht₀_j₀ : t₀ j₀ = m₀ k₀ := by simp only [t₀, Fin.tail, j₀, Fin.succ_pred]
    have hlt_j₀ : (c • y) (t₀ j₀) < x (t₀ j₀) := by
      rw [Pi.smul_apply, smul_eq_mul]
      exact lt_of_le_of_ne (hle (t₀ j₀)) (fun heq ↦ hk₀ (ht₀_j₀ ▸ heq.symm))
    have hprod_lt : ∏ j : Fin k, (c • y) (t₀ j) < ∏ j : Fin k, x (t₀ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      exact lt_of_lt_of_le
        (mul_lt_mul_of_pos_right hlt_j₀
          (Finset.prod_pos fun j _ ↦ mul_pos hc_pos (hy_pos (t₀ j))))
        (mul_le_mul_of_nonneg_left
          (prod_le_prod_of_nonneg (fun j _ ↦ (mul_pos hc_pos (hy_pos (t₀ j))).le)
            (fun j _ ↦ hle (t₀ j))) (hx_pos (t₀ j₀)).le)
    have hlt_contract : contract A (c • y) i' < contract A x i' := by
      simp only [contract_apply_succ]
      refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (prod_le_prod_of_nonneg (fun j _ ↦ (mul_pos hc_pos (hy_pos (t j))).le)
            (fun j _ ↦ hle (t j))) (hNonneg _)
      · rw [Fin.cons_self_tail m₀]; exact mul_lt_mul_of_pos_left hprod_lt hm₀_pos
    have heq_contract : contract A (c • y) i' = contract A x i' := by
      rw [contract_smul_right (Nat.succ_pos k), Pi.smul_apply, smul_eq_mul,
        congrFun hy.2 i', congrFun hx.2 i']
      simp only [Nat.succ_sub_one, Pi.smul_apply, smul_eq_mul, powVec_apply]
      have hi' : x i' = c * y i' := hm₀0
      rw [hi', mul_pow]; ring
    exact hlt_contract.ne heq_contract
  · exact ⟨1, one_pos, funext fun i ↦ (hV ⟨i⟩).elim⟩

/-- Two strictly positive unit-sphere eigenvectors of a nonnegative weakly irreducible hypermatrix
(`2 ≤ r`) are equal. -/
theorem eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    {μ₁ μ₂ : ℝ} {x y : V → ℝ}
    (hx_sph : x ∈ unitSphereNonneg r V) (hy_sph : y ∈ unitSphereNonneg r V)
    (hx_pos : x ∈ posOrthant V) (hy_pos : y ∈ posOrthant V)
    (hx : A.IsEigenvector μ₁ x) (hy : A.IsEigenvector μ₂ y) : x = y := by
  obtain ⟨c, hc_pos, hxy⟩ :=
    exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hr hNonneg hIrr hx_pos hy_pos hx hy
  have hcr : c ^ r = 1 := by
    have hsum := hx_sph.2; rw [hxy] at hsum
    simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hy_sph.2, mul_one] using hsum
  have hc1 : c = 1 :=
    (pow_left_inj₀ hc_pos.le zero_le_one (by omega : r ≠ 0)).mp (hcr.trans (one_pow r).symm)
  rw [hxy, hc1, one_smul]

/-- For a symmetric nonnegative weakly irreducible hypermatrix `A` (`2 ≤ r`, `[Nonempty V]`),
`principalEigenvector hr A` is the unique nonnegative unit-sphere eigenvector corresponding to
`A.spectralRadius`. -/
theorem eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) {x : V → ℝ} (hx_sph : x ∈ unitSphereNonneg r V)
    (hx : A.IsEigenvector A.spectralRadius x) : x = principalEigenvector hr A := by
  have hx_pos := mem_posOrthant_of_isMaxOn_unitSphereNonneg hr hNonneg hIrr hx_sph
    ((isMaxOn_unitSphereNonneg_iff_isEigenvector hr hSym hNonneg hx_sph).mpr hx)
  exact eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hr hNonneg hIrr
    hx_sph (principalEigenvector_mem_unitSphereNonneg hr A)
    hx_pos (principalEigenvector_mem_posOrthant hr hNonneg hIrr)
    hx (isEigenvector_principalEigenvector hr hSym hNonneg)

/-- **Perron–Frobenius theorem for symmetric nonnegative weakly irreducible hypermatrices**:
there is a unique strictly positive unit-sphere vector `x` that is an eigenvector of `A`, and its
eigenvalue is `A.spectralRadius`. -/
theorem existsUnique_isEigenvector_unitSphereNonneg_posOrthant [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) :
    ∃! x : V → ℝ, x ∈ unitSphereNonneg r V ∧ x ∈ posOrthant V ∧ ∃ μ : ℝ, A.IsEigenvector μ x :=
  ⟨principalEigenvector hr A,
    ⟨principalEigenvector_mem_unitSphereNonneg hr A,
     principalEigenvector_mem_posOrthant hr hNonneg hIrr,
     A.spectralRadius, isEigenvector_principalEigenvector hr hSym hNonneg⟩,
    fun _ ⟨hx_sph, hx_pos, _, hx⟩ ↦
      eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hr hNonneg hIrr
        hx_sph (principalEigenvector_mem_unitSphereNonneg hr A)
        hx_pos (principalEigenvector_mem_posOrthant hr hNonneg hIrr)
        hx (isEigenvector_principalEigenvector hr hSym hNonneg)⟩

end PerronFrobenius

/-! ### Section 3: Spectral theory of the all-distinct tensor `allDistinctTensor r` -/

section AllDistinctTensor

/-- Homogeneous form of `allDistinctTensor r`: `eval (allDistinctTensor r) x = r! * ∏ j, x j`. -/
theorem eval_allDistinctTensor {r : ℕ} {R : Type*} [CommSemiring R] (x : Fin r → R) :
    eval (allDistinctTensor r) x = (r.factorial : R) * ∏ j : Fin r, x j := by
  classical
  rw [eval_def]
  have hfilter :
      (∑ m : Fin r → Fin r,
          (allDistinctTensor r : Hypermatrix r (Fin r) R) m * ∏ j : Fin r, x (m j)) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin r → Fin r ↦ Function.Injective m),
        ∏ j : Fin r, x (m j) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [allDistinctTensor_apply]; split_ifs <;> simp
  rw [hfilter]
  have hbij :
      (∑ m ∈ Finset.univ.filter (fun m : Fin r → Fin r ↦ Function.Injective m),
        ∏ j : Fin r, x (m j)) = ∑ _σ : Equiv.Perm (Fin r), ∏ j : Fin r, x j := by
    symm
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin r)) _ ↦ (σ : Fin r → Fin r))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun j ↦ congrFun h j)
      (fun m hm ↦ ⟨Equiv.ofBijective m (Finite.injective_iff_bijective.mp
        (Finset.mem_filter.mp hm).2), Finset.mem_univ _, rfl⟩)
      (fun σ _ ↦ (Equiv.prod_comp σ x).symm)
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Contraction of `allDistinctTensor r` (`1 ≤ r`) at index `i` equals
`(r - 1)! * ∏ j ∈ Finset.univ.erase i, x j`. -/
theorem contract_allDistinctTensor_apply {r : ℕ} {R : Type*} [CommSemiring R] (hr : 1 ≤ r)
    (x : Fin r → R) (i : Fin r) :
    contract (allDistinctTensor r) x i =
      ((r - 1).factorial : R) * ∏ j ∈ Finset.univ.erase i, x j := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, contract_apply_succ]
  have hfilter :
      (∑ m : Fin k → Fin (k + 1),
        (allDistinctTensor (k + 1) : Hypermatrix (k + 1) (Fin (k + 1)) R) (Fin.cons i m) *
          ∏ j : Fin k, x (m j)) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin (k + 1) ↦ Function.Injective (Fin.cons i m)),
        ∏ j : Fin k, x (m j) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [allDistinctTensor_apply]; split_ifs <;> simp
  rw [hfilter]
  have hprod_erase : (∏ j : Fin k, x (i.succAbove j)) = ∏ a ∈ Finset.univ.erase i, x a :=
    Finset.prod_bij (fun j _ ↦ i.succAbove j)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun a ha ↦ by
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp ha).1
        exact ⟨j, Finset.mem_univ j, hj⟩) (fun _ _ ↦ rfl)
  have hbij :
      (∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin (k + 1) ↦ Function.Injective (Fin.cons i m)),
        ∏ j : Fin k, x (m j)) =
      ∑ _σ : Equiv.Perm (Fin k), ∏ a ∈ Finset.univ.erase i, x a := by
    symm
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin k)) _ ↦ fun j ↦ i.succAbove (σ j))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ by
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
            simp only [Fin.cons_zero, Fin.cons_succ] at hab
            exact absurd hab.symm (Fin.succAbove_ne i (σ b'))
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ] at hab
            exact absurd hab (Fin.succAbove_ne i (σ a'))
          | succ b' =>
            simp only [Fin.cons_succ] at hab
            exact congrArg Fin.succ (σ.injective (Fin.succAbove_right_injective hab))⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun j ↦ Fin.succAbove_right_injective (congrFun h j))
      (fun m hm ↦ by
        have hinj := (Finset.mem_filter.mp hm).2
        have hne : ∀ j : Fin k, m j ≠ i := fun j heq ↦
          Fin.succ_ne_zero j (hinj (by simpa using heq))
        let f : Fin k → Fin k := fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose
        have hf_eq : ∀ j : Fin k, i.succAbove (f j) = m j := fun j ↦
          (Fin.exists_succAbove_eq (hne j)).choose_spec
        have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
          have hm_eq : m j₁ = m j₂ := by rw [← hf_eq j₁, ← hf_eq j₂, h]
          exact Fin.succ_injective _ (hinj (by simpa using hm_eq))
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
          Finset.mem_univ _, funext hf_eq⟩)
      (fun σ _ ↦ by rw [← hprod_erase]; exact (Equiv.prod_comp σ (fun j ↦ x (i.succAbove j))).symm)
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Contracting `allDistinctTensor r` (`1 ≤ r`) with the all-ones vector gives `(r - 1)!`. -/
theorem contract_allDistinctTensor_one {r : ℕ} {R : Type*} [CommSemiring R] (hr : 1 ≤ r) :
    contract (allDistinctTensor r) (1 : Fin r → R) = fun _ ↦ ((r - 1).factorial : R) :=
  funext fun i ↦ by simp [contract_allDistinctTensor_apply hr]

/-- For `1 ≤ r`, `allDistinctTensor r` is weakly irreducible whenever `0 < (1 : R)`. -/
theorem isWeaklyIrreducible_allDistinctTensor {r : ℕ} {R : Type*} [Zero R] [One R] [PartialOrder R]
    [ZeroLEOneClass R] [NeZero (1 : R)] (hr : 1 ≤ r) :
    (allDistinctTensor r : Hypermatrix r (Fin r) R).IsWeaklyIrreducible := by
  by_cases hr2 : 2 ≤ r
  · rw [isWeaklyIrreducible_iff_of_pos (by omega)]
    intro I ⟨a, ha⟩ huniv
    have ⟨b, hb⟩ : ∃ b : Fin r, b ∉ I := by
      by_contra hall; push Not at hall; exact huniv (Set.eq_univ_iff_forall.mpr hall)
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    let z0 : Fin r := ⟨0, by omega⟩; let z1 : Fin r := ⟨1, by omega⟩
    let τ₁ : Equiv.Perm (Fin r) := Equiv.swap z0 a
    let τ₂ : Equiv.Perm (Fin r) := Equiv.swap (τ₁ z1) b
    let σ : Equiv.Perm (Fin r) := τ₁.trans τ₂
    have h01 : z0 ≠ z1 := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hτ₁ : τ₁ z0 = a := Equiv.swap_apply_left z0 a
    have ha_ne : a ≠ τ₁ z1 := fun h ↦ h01 (τ₁.injective (hτ₁.trans h))
    refine ⟨σ, ?_, ?_, z1, ?_⟩
    · rw [allDistinctTensor_eq_one_of_injective σ.injective]; exact zero_lt_one
    · change τ₂ (τ₁ z0) ∈ I; rw [hτ₁, Equiv.swap_apply_of_ne_of_ne ha_ne hab]; exact ha
    · change τ₂ (τ₁ z1) ∉ I; rw [Equiv.swap_apply_left]; exact hb
  · have hr1 : r = 1 := by omega
    subst hr1; exact isWeaklyIrreducible_of_subsingleton _

/-- `uniformVec r (Fin r)` is an eigenvector of `allDistinctTensor r` with eigenvalue `(r - 1)!`. -/
theorem isEigenvector_allDistinctTensor_uniformVec {r : ℕ} (hr : 2 ≤ r) :
    (allDistinctTensor r : Hypermatrix r (Fin r) ℝ).IsEigenvector
      ((r - 1).factorial : ℝ) (uniformVec r (Fin r)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have h1 : (allDistinctTensor r : Hypermatrix r (Fin r) ℝ).IsEigenvector
      ((r - 1).factorial : ℝ) (1 : Fin r → ℝ) :=
    ⟨fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩),
     funext fun _ ↦ by rw [contract_allDistinctTensor_one (by omega)]; simp⟩
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin r) : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hu : uniformVec r (Fin r) =
      ((Fintype.card (Fin r) : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) • (1 : Fin r → ℝ) :=
    funext fun _ ↦ by simp [uniformVec_apply]
  rw [hu]; exact h1.smul (by omega) hc_pos.ne'

/-- Evaluation of `allDistinctTensor r` at `uniformVec r (Fin r)` equals `(r - 1)!`. -/
theorem eval_allDistinctTensor_uniformVec {r : ℕ} (hr : 2 ≤ r) :
    eval (allDistinctTensor r : Hypermatrix r (Fin r) ℝ) (uniformVec r (Fin r)) =
      ((r - 1).factorial : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  rw [(isEigenvector_allDistinctTensor_uniformVec hr).eval_eq (by omega),
    (uniformVec_mem_unitSphereNonneg (r := r) (V := Fin r) (by omega)).2, mul_one]

/-- The spectral radius of `allDistinctTensor r` (`2 ≤ r`) is `(r - 1)!`. -/
theorem spectralRadius_allDistinctTensor {r : ℕ} (hr : 2 ≤ r) :
    (allDistinctTensor r : Hypermatrix r (Fin r) ℝ).spectralRadius = ((r - 1).factorial : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  exact (eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hr
    (isSymmetric_allDistinctTensor r) (isNonneg_allDistinctTensor r)
    uniformVec_mem_posOrthant (isEigenvector_allDistinctTensor_uniformVec hr)).symm

/-- For `2 ≤ r` and `z ∈ unitSphereNonneg r (Fin r)`, `eval (allDistinctTensor r) z ≤ (r - 1)!`. -/
theorem eval_allDistinctTensor_le_factorial {r : ℕ} (hr : 2 ≤ r) {z : Fin r → ℝ}
    (hz : z ∈ unitSphereNonneg r (Fin r)) :
    eval (allDistinctTensor r : Hypermatrix r (Fin r) ℝ) z ≤ ((r - 1).factorial : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  rw [← spectralRadius_allDistinctTensor hr]
  exact eval_le_spectralRadius hr (isSymmetric_allDistinctTensor r)
    (isNonneg_allDistinctTensor r) hz

/-- Equality characterization for `allDistinctTensor r`: on `unitSphereNonneg r (Fin r)`,
`eval (allDistinctTensor r) z = (r - 1)!` if and only if every coordinate equals `r ^ (-1 / r)`. -/
theorem eval_allDistinctTensor_eq_iff_forall_eq {r : ℕ} (hr : 2 ≤ r) {z : Fin r → ℝ}
    (hz : z ∈ unitSphereNonneg r (Fin r)) :
    eval (allDistinctTensor r : Hypermatrix r (Fin r) ℝ) z = ((r - 1).factorial : ℝ) ↔
      ∀ j : Fin r, z j = (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro heq
    rw [← spectralRadius_allDistinctTensor hr] at heq
    have hz_eig := (eval_eq_spectralRadius_iff_isEigenvector hr
      (isSymmetric_allDistinctTensor r) (isNonneg_allDistinctTensor r) hz).mp heq
    have hu_eig : (allDistinctTensor r : Hypermatrix r (Fin r) ℝ).IsEigenvector
        (allDistinctTensor r : Hypermatrix r (Fin r) ℝ).spectralRadius (uniformVec r (Fin r)) := by
      rw [spectralRadius_allDistinctTensor hr]; exact isEigenvector_allDistinctTensor_uniformVec hr
    have hz_eq := (eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hr
      (isSymmetric_allDistinctTensor r) (isNonneg_allDistinctTensor r)
      (isWeaklyIrreducible_allDistinctTensor (by omega)) hz hz_eig).trans
      (eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hr
        (isSymmetric_allDistinctTensor r) (isNonneg_allDistinctTensor r)
        (isWeaklyIrreducible_allDistinctTensor (by omega))
        (uniformVec_mem_unitSphereNonneg (by omega)) hu_eig).symm
    exact fun j ↦ by simpa [uniformVec_apply, Fintype.card_fin] using congrFun hz_eq j
  · intro hall
    have hz_eq : z = uniformVec r (Fin r) :=
      funext fun j ↦ by simpa [uniformVec_apply, Fintype.card_fin] using hall j
    rw [hz_eq, eval_allDistinctTensor_uniformVec hr]

end AllDistinctTensor

/-! ### Section 4: Positive perturbation and Kronecker spectral radius multiplicativity -/

section PerturbationAndKronecker

/-- Additive all-ones perturbation `A + ε • allOnesTensor r V` of an order-`r` hypermatrix `A`. -/
def perturbAllOnes {r : ℕ} {V R : Type*} [Add R] [One R] [Mul R]
    (A : Hypermatrix r V R) (ε : R) : Hypermatrix r V R := A + ε • allOnesTensor r V

theorem perturbAllOnes_def {r : ℕ} {V R : Type*} [Add R] [One R] [Mul R]
    (A : Hypermatrix r V R) (ε : R) : perturbAllOnes A ε = A + ε • allOnesTensor r V := rfl

@[simp, grind =] theorem perturbAllOnes_apply {r : ℕ} {V R : Type*} [Add R] [MulOneClass R]
    (A : Hypermatrix r V R) (ε : R) (m : Fin r → V) : perturbAllOnes A ε m = A m + ε := by
  simp [perturbAllOnes_def]

@[simp] theorem perturbAllOnes_zero {r : ℕ} {V R : Type*} [Semiring R]
    (A : Hypermatrix r V R) : perturbAllOnes A 0 = A := funext fun _ ↦ by simp

theorem IsSymmetric.perturbAllOnes {r : ℕ} {V R : Type*} [Add R] [One R] [Mul R]
    {A : Hypermatrix r V R} (hA : A.IsSymmetric) (ε : R) : (perturbAllOnes A ε).IsSymmetric :=
  hA.add ((isSymmetric_allOnesTensor r V).smul ε)

theorem IsNonneg.perturbAllOnes {r : ℕ} {V R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Hypermatrix r V R} (hA : A.IsNonneg) {ε : R} (hε : 0 ≤ ε) :
    (perturbAllOnes A ε).IsNonneg := hA.add ((isNonneg_allOnesTensor r V).smul hε)

theorem perturbAllOnes_pos {r : ℕ} {V R : Type*} [Semiring R] [PartialOrder R]
    [AddLeftStrictMono R] {A : Hypermatrix r V R} (hA : A.IsNonneg) {ε : R} (hε : 0 < ε)
    (m : Fin r → V) : 0 < perturbAllOnes A ε m := by
  rw [perturbAllOnes_apply]; exact add_pos_of_nonneg_of_pos (hA m) hε

theorem isWeaklyIrreducible_perturbAllOnes {r : ℕ} {V R : Type*} [Semiring R] [PartialOrder R]
    [AddLeftStrictMono R] (hr : 2 ≤ r) {A : Hypermatrix r V R}
    (hA : A.IsNonneg) {ε : R} (hε : 0 < ε) : (perturbAllOnes A ε).IsWeaklyIrreducible :=
  isWeaklyIrreducible_of_pos hr (perturbAllOnes_pos hA hε)

theorem eval_perturbAllOnes {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (ε : R) (x : V → R) :
    eval (perturbAllOnes A ε) x = eval A x + ε * (∑ i : V, x i) ^ r := by
  rw [perturbAllOnes_def, eval_add, eval_smul_left, eval_allOnesTensor]

variable {r : ℕ} {V W : Type*} [Fintype V] [Nonempty V]

/-- Nonnegative all-ones perturbations do not decrease the spectral radius. -/
theorem spectralRadius_le_perturbAllOnes (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) {ε : ℝ} (hε : 0 ≤ ε) :
    A.spectralRadius ≤ (perturbAllOnes A ε).spectralRadius :=
  spectralRadius_mono hr hSym hNonneg (hSym.perturbAllOnes ε) fun m ↦ by
    rw [perturbAllOnes_apply]; linarith

/-- Explicit upper bound on the spectral radius under nonnegative all-ones perturbation. -/
theorem spectralRadius_perturbAllOnes_le (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) {ε : ℝ} (hε : 0 ≤ ε) :
    (perturbAllOnes A ε).spectralRadius ≤ A.spectralRadius + ε * (Fintype.card V : ℝ) ^ r := by
  set u := principalEigenvector hr (perturbAllOnes A ε)
  have hu := principalEigenvector_mem_unitSphereNonneg hr (perturbAllOnes A ε)
  rw [spectralRadius_eq_eval_principalEigenvector hr (hSym.perturbAllOnes ε)
    (hNonneg.perturbAllOnes hε), eval_perturbAllOnes]
  have hsum_le : ∑ i : V, u i ≤ (Fintype.card V : ℝ) := by
    calc ∑ i : V, u i ≤ ∑ _i : V, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ coord_le_one_of_mem_unitSphereNonneg (by omega) hu i
      _ = (Fintype.card V : ℝ) := by simp
  exact add_le_add (eval_le_spectralRadius hr hSym hNonneg hu)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hu.1 i) hsum_le r) hε)

/-- Right-continuity of `ε ↦ (perturbAllOnes A ε).spectralRadius` at `ε = 0`. -/
theorem tendsto_spectralRadius_perturbAllOnes_Ioi (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    Filter.Tendsto (fun ε : ℝ ↦ (perturbAllOnes A ε).spectralRadius)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A.spectralRadius) := by
  have hupper : Filter.Tendsto (fun ε : ℝ ↦ A.spectralRadius + ε * (Fintype.card V : ℝ) ^ r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A.spectralRadius) := by
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * (Fintype.card V : ℝ) ^ r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) * (Fintype.card V : ℝ) ^ r)) :=
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
    simpa using tendsto_const_nhds.add hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      spectralRadius_le_perturbAllOnes hr hSym hNonneg hε.le)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      spectralRadius_perturbAllOnes_le hr hSym hNonneg hε.le)

/-- **Kronecker spectral radius multiplicativity (weakly irreducible case)**: for symmetric
nonnegative weakly irreducible hypermatrices `A` and `B` of order `2 ≤ r`,
`(kronecker A B).spectralRadius = A.spectralRadius * B.spectralRadius`. -/
theorem spectralRadius_kronecker_of_isWeaklyIrreducible [Fintype W] [Nonempty W] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} {B : Hypermatrix r W ℝ}
    (hASym : A.IsSymmetric) (hANonneg : A.IsNonneg) (hAIrr : A.IsWeaklyIrreducible)
    (hBSym : B.IsSymmetric) (hBNonneg : B.IsNonneg) (hBIrr : B.IsWeaklyIrreducible) :
    (kronecker A B).spectralRadius = A.spectralRadius * B.spectralRadius :=
  (eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hr (hASym.kronecker hBSym)
    (hANonneg.kronecker hBNonneg)
    (kroneckerVec_mem_posOrthant (principalEigenvector_mem_posOrthant hr hANonneg hAIrr)
      (principalEigenvector_mem_posOrthant hr hBNonneg hBIrr))
    ((isEigenvector_principalEigenvector hr hASym hANonneg).kronecker
      (isEigenvector_principalEigenvector hr hBSym hBNonneg))).symm

/-- **Kronecker spectral radius multiplicativity**: for any two symmetric nonnegative hypermatrices
`A` and `B` of order `2 ≤ r` on nonempty finite index sets,
`(kronecker A B).spectralRadius = A.spectralRadius * B.spectralRadius`. -/
theorem spectralRadius_kronecker [Fintype W] [Nonempty W] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} {B : Hypermatrix r W ℝ}
    (hASym : A.IsSymmetric) (hANonneg : A.IsNonneg)
    (hBSym : B.IsSymmetric) (hBNonneg : B.IsNonneg) :
    (kronecker A B).spectralRadius = A.spectralRadius * B.spectralRadius := by
  apply le_antisymm
  · have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ (perturbAllOnes A ε).spectralRadius * (perturbAllOnes B ε).spectralRadius)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.spectralRadius * B.spectralRadius)) :=
      (tendsto_spectralRadius_perturbAllOnes_Ioi hr hASym hANonneg).mul
        (tendsto_spectralRadius_perturbAllOnes_Ioi hr hBSym hBNonneg)
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    rw [← spectralRadius_kronecker_of_isWeaklyIrreducible hr
      (hASym.perturbAllOnes ε) (hANonneg.perturbAllOnes hε.le)
      (isWeaklyIrreducible_perturbAllOnes hr hANonneg hε)
      (hBSym.perturbAllOnes ε) (hBNonneg.perturbAllOnes hε.le)
      (isWeaklyIrreducible_perturbAllOnes hr hBNonneg hε)]
    exact spectralRadius_mono hr (hASym.kronecker hBSym) (hANonneg.kronecker hBNonneg)
      ((hASym.perturbAllOnes ε).kronecker (hBSym.perturbAllOnes ε)) fun m ↦ by
        simp only [kronecker_apply, perturbAllOnes_apply]
        exact mul_le_mul (by linarith) (by linarith) (hBNonneg _)
          (by linarith [hANonneg (Prod.fst ∘ m)])
  · rw [spectralRadius_eq_eval_principalEigenvector hr hASym hANonneg,
      spectralRadius_eq_eval_principalEigenvector hr hBSym hBNonneg, ← eval_kronecker]
    exact eval_le_spectralRadius hr (hASym.kronecker hBSym) (hANonneg.kronecker hBNonneg)
      (kroneckerVec_mem_unitSphereNonneg (principalEigenvector_mem_unitSphereNonneg hr A)
        (principalEigenvector_mem_unitSphereNonneg hr B))

end PerturbationAndKronecker

/-! ### Section 5: Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

theorem not_isWeaklyIrreducible_unitTensor_fin_two :
    ¬ (unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ).IsWeaklyIrreducible := by
  intro h
  have huniv : ({(0 : Fin 2)} : Set (Fin 2)) ≠ Set.univ := fun heq ↦
    (by decide : (1 : Fin 2) ≠ 0)
      (heq ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ ({0} : Set (Fin 2)))
  obtain ⟨m, hm_pos, hm0, ⟨j, hj⟩⟩ :=
    (isWeaklyIrreducible_iff_of_pos (by decide : 0 < 2) _).mp h {0} ⟨0, rfl⟩ huniv
  have h0 : (unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ) m = 0 :=
    diagonalTensor_apply_of_ne _ fun heq ↦ hj (heq.trans hm0)
  linarith

theorem exists_isWeaklyIrreducible_fin_two :
    ∃ A : Hypermatrix 2 (Fin 2) ℝ, A.IsWeaklyIrreducible :=
  ⟨allDistinctTensor 2, isWeaklyIrreducible_allDistinctTensor (by decide)⟩

theorem exists_not_isWeaklyIrreducible_fin_two :
    ∃ A : Hypermatrix 2 (Fin 2) ℝ, ¬ A.IsWeaklyIrreducible :=
  ⟨unitTensor 2 (Fin 2), not_isWeaklyIrreducible_unitTensor_fin_two⟩

theorem spectralRadius_allDistinctTensor_fin_two :
    (allDistinctTensor 2 : Hypermatrix 2 (Fin 2) ℝ).spectralRadius = 1 := by
  simpa using spectralRadius_allDistinctTensor (by decide : 2 ≤ 2)

end Witnesses

end Hypermatrix
