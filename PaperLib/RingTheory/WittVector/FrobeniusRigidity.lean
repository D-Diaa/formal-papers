module

public import PaperLib.RingTheory.WittVector.HopfAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.NumberTheory.Wilson

/-!
# Invariant Witt Derivation and Frobenius Subalgebra Rigidity

Constructs the left-invariant Witt derivation $D = \mathrm{leftInvOp}(y_0)$ on the coordinate
Hopf algebra $\mathcal{O}_{W_R} = R[X_0, X_1, \dots]$, proves the convolution identity
$y_0^{* p} = y_0 \circ V^*$ and the exact characteristic-$p$ kernel equality
$\ker(D) = \mathcal{O}_{F_* W_k}$, and establishes graded Hopf subalgebra rigidity for
$\mathcal{O}_{F_*^n W_k} = \mathrm{im}((F^*)^n)$ over fields of characteristic $p$.

## Main declarations

- `WittVector.y0`, `WittVector.leftInvOp`, `WittVector.wittDeriv`, `WittVector.convFuncMul`,
  `WittVector.convFuncPow`, `WittVector.convPow_p_y0_eq_comp_coVerschiebung`,
  `WittVector.ker_wittDeriv_eq_frobeniusImageSubalgebra`.
- `WittVector.wittDeriv_mem_of_comul_mem`,
  `WittVector.le_frobeniusImageSubalgebra_one_of_wittDeriv_mem`,
  `WittVector.le_frobeniusImageSubalgebra_of_isGradedSubcoalgebra`,
  `WittVector.eq_frobeniusImageSubalgebra_of_finrank_eq`,
  `WittVector.frobeniusImageSubalgebra_inf_wittGradedSubmodule_eq_bot`.
- `WittVector.instNontrivialFrobeniusImageSubalgebra`,
  `WittVector.X_one_notMem_frobeniusImageSubalgebra_zmod2`,
  `WittVector.wittDeriv_X_one_zmod2`, `WittVector.X_zero_sq_mem_frobeniusImageSubalgebra_zmod2`.
-/

open MvPolynomial
open scoped TensorProduct

namespace WittVector

private lemma mul_pow_le_weight (p : ℕ) (m : ℕ →₀ ℕ) (i : ℕ) :
    m i * p ^ i ≤ Finsupp.weight (wittWeight p) m := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hi : i ∈ m.support
  · simpa [wittWeight_apply] using
      Finset.single_le_sum (fun a _ ↦ Nat.zero_le (m a • wittWeight p a)) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

/-! ### Invariant Witt Derivation and Frobenius-Subalgebra Rigidity -/

section DerivationAndRigidity

section Y0Def
variable (R : Type*) [CommRing R]
/-- Tangent-vector functional `y0 : MvPolynomial ℕ R →ₗ[R] R` extracting the coefficient of
`X 0`. -/
@[expose] public noncomputable def y0 : MvPolynomial ℕ R →ₗ[R] R :=
  MvPolynomial.lcoeff R (Finsupp.single 0 1)

/-- Definitional unfolding of `y0`. -/
public theorem y0_def : y0 R = MvPolynomial.lcoeff R (Finsupp.single 0 1) := rfl

public theorem y0_apply (f : MvPolynomial ℕ R) : y0 R f = f.coeff (Finsupp.single 0 1) := rfl

@[simp] public theorem y0_X_zero : y0 R (X 0) = 1 := by simp [y0_apply]

@[simp] public theorem y0_X_succ (n : ℕ) : y0 R (X (n + 1)) = 0 := by
  rw [y0_apply, coeff_X]; split_ifs with h
  · exact absurd (congrArg (fun d : ℕ →₀ ℕ ↦ d 0) h) (by simp)
  · rfl

@[simp] public theorem y0_one : y0 R 1 = 0 := by
  rw [y0_apply, coeff_one]; simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]

@[simp] public theorem y0_C (r : R) : y0 R (C r) = 0 := by
  rw [y0_apply, coeff_C]; simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]

/-- The functional `y0` is a derivation at `wittCounit R`. -/
public theorem y0_mul (f g : MvPolynomial ℕ R) :
    y0 R (f * g) = y0 R f * wittCounit R g + wittCounit R f * y0 R g := by
  have hy0 : ∀ h : MvPolynomial ℕ R, y0 R h = wittCounit R (pderiv 0 h) := fun h ↦ by
    rw [wittCounit_eq_constantCoeff, constantCoeff_eq, coeff_pderiv, zero_add]; simp [y0_apply]
  rw [hy0 (f * g), hy0 f, hy0 g, pderiv_mul, map_add, map_mul, map_mul]
end Y0Def

section WittDerivGeneral
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

/-- Left-invariant operator `(id ⊗ φ) ∘ wittComul` attached to `φ : MvPolynomial ℕ R →ₗ[R] R`. -/
@[expose] public noncomputable def leftInvOp (φ : MvPolynomial ℕ R →ₗ[R] R) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  (TensorProduct.rid R (MvPolynomial ℕ R)).toLinearMap ∘ₗ
    φ.lTensor (MvPolynomial ℕ R) ∘ₗ (wittComul p R).toLinearMap

/-- Definitional unfolding of `leftInvOp`. -/
public theorem leftInvOp_def (φ : MvPolynomial ℕ R →ₗ[R] R) : leftInvOp p R φ =
    (TensorProduct.rid R (MvPolynomial ℕ R)).toLinearMap ∘ₗ
      φ.lTensor (MvPolynomial ℕ R) ∘ₗ (wittComul p R).toLinearMap := rfl

/-- Applying `wittCounit` after `leftInvOp p R φ` recovers `φ`. -/
public theorem wittCounit_comp_leftInvOp (φ : MvPolynomial ℕ R →ₗ[R] R) :
    (wittCounit R).toLinearMap ∘ₗ leftInvOp p R φ = φ := by
  let H := MvPolynomial ℕ R
  have hl : (wittCounit R).toLinearMap ∘ₗ (TensorProduct.rid R H).toLinearMap ∘ₗ φ.lTensor H =
      (TensorProduct.lid R R).toLinearMap ∘ₗ φ.lTensor R ∘ₗ
        (Algebra.TensorProduct.map (wittCounit R) (.id R H)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  refine LinearMap.ext fun f ↦ ?_
  change ((wittCounit R).toLinearMap ∘ₗ (TensorProduct.rid R H).toLinearMap ∘ₗ φ.lTensor H)
    (wittComul p R f) = φ f
  rw [hl]; simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, wittCounit_left]
  change (TensorProduct.lid R R) (φ.lTensor R (1 ⊗ₜ[R] f)) = φ f; simp

private lemma leftInvOp_mul_of_deriv (φ : MvPolynomial ℕ R →ₗ[R] R)
    (hφ : ∀ a b, φ (a * b) = φ a * wittCounit R b + wittCounit R a * φ b)
    (f g : MvPolynomial ℕ R) :
    leftInvOp p R φ (f * g) = f * leftInvOp p R φ g + leftInvOp p R φ f * g := by
  let H := MvPolynomial ℕ R
  let L : H ⊗[R] H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ φ.lTensor H
  let E : H ⊗[R] H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ
    (wittCounit R).toLinearMap.lTensor H
  have hE : ∀ h : H, E (wittComul p R h) = h := fun h ↦ by
    change (TensorProduct.rid R H)
      ((Algebra.TensorProduct.map (.id R H) (wittCounit R)) (wittComul p R h)) = h
    rw [← AlgHom.comp_apply, wittCounit_right]; simp
  have hLmul : ∀ x y : H ⊗[R] H, L (x * y) = E x * L y + L x * E y := fun x y ↦
    TensorProduct.inductionOn x (fun _ _ ↦ TensorProduct.inductionOn y (fun _ _ ↦ by
      simp only [L, E, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, hφ, Algebra.smul_def, map_add, map_mul]; ring)
      (fun _ _ ih₁ ih₂ ↦ by simp only [mul_add, map_add, ih₁, ih₂]; ring))
      (fun _ _ ih₁ ih₂ ↦ by simp only [add_mul, map_add, ih₁, ih₂]; ring)
  change L (wittComul p R (f * g)) = f * L (wittComul p R g) + L (wittComul p R f) * g
  rw [map_mul, hLmul, hE f, hE g]

/-- The left-invariant Witt derivation `wittDeriv p R = (id ⊗ y0) ∘ wittComul`. -/
@[expose] public noncomputable def wittDeriv : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  leftInvOp p R (y0 R)

/-- Definitional unfolding of `wittDeriv`. -/
public theorem wittDeriv_def : wittDeriv p R = leftInvOp p R (y0 R) := rfl

/-- `wittDeriv p R` satisfies the Leibniz rule and is an `R`-derivation. -/
public theorem wittDeriv_mul (f g : MvPolynomial ℕ R) :
    wittDeriv p R (f * g) = f * wittDeriv p R g + wittDeriv p R f * g :=
  leftInvOp_mul_of_deriv p R (y0 R) (y0_mul R) f g

@[simp] public theorem wittDeriv_one : wittDeriv p R 1 = 0 := by
  have h := wittDeriv_mul p R 1 1; simp only [one_mul, mul_one] at h; linear_combination -h

@[simp] public theorem wittDeriv_C (r : R) : wittDeriv p R (C r) = 0 := by
  rw [← mul_one (C r), ← smul_eq_C_mul, map_smul, wittDeriv_one, smul_zero]

/-- Power rule for `wittDeriv`. -/
public theorem wittDeriv_pow (f : MvPolynomial ℕ R) (n : ℕ) :
    wittDeriv p R (f ^ n) = (n : R) • (f ^ (n - 1) * wittDeriv p R f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, wittDeriv_mul, ih]; cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [Algebra.smul_def, Algebra.smul_def, pow_succ]; ring

@[simp] public theorem wittDeriv_X_zero : wittDeriv p R (X 0) = 1 := by
  rw [wittDeriv_def, leftInvOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, wittComul_X_zero, map_add, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, y0_one, y0_X_zero, map_add]; simp

/-- `wittDeriv p R` lowers Witt weight by `1`. -/
public theorem wittDeriv_mem_wittGradedSubmodule {d : ℕ} {f : MvPolynomial ℕ R}
    (hf : f ∈ wittGradedSubmodule p R (d + 1)) : wittDeriv p R f ∈ wittGradedSubmodule p R d := by
  let H := MvPolynomial ℕ R
  refine (iSup₂_le (a := (wittGradedSubmodule p R d).comap
      ((TensorProduct.rid R H).toLinearMap ∘ₗ (y0 R).lTensor H)) fun a ha _ ⟨z₀, hz₀⟩ ↦ ?_)
    (wittComul_mem_gradedTensor p R hf); subst hz₀
  refine TensorProduct.inductionOn z₀ (fun u v ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add]; exact add_mem ih₁ ih₂)
  change y0 R v • (u : H) ∈ wittGradedSubmodule p R d
  by_cases h1 : d + 1 - a = 1
  · obtain rfl : a = d := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); omega
    exact Submodule.smul_mem _ _ u.2
  · have hy : y0 R v = 0 := by
      by_contra hne; have hwt := v.2 hne
      simp [Finsupp.weight_apply, wittWeight_apply] at hwt; exact h1 hwt.symm
    simp [hy]

/-- `wittDeriv p R` annihilates weight-`0` polynomials. -/
public theorem wittDeriv_eq_zero_of_weight_zero {f : MvPolynomial ℕ R}
    (hf : f ∈ wittGradedSubmodule p R 0) : wittDeriv p R f = 0 := by
  refine IsWeightedHomogeneous.induction_on (motive := fun q _ ↦ wittDeriv p R q = 0)
    (by simp) (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero]) (fun m c hm ↦ ?_) hf
  obtain rfl : m = 0 := by
    ext i; by_contra hmi; have := hm ▸ mul_pow_le_weight p m i
    have := Nat.mul_pos (Nat.pos_of_ne_zero hmi) (pow_pos (Fact.out : p.Prime).pos i); omega
  simp [monomial_zero']

private lemma iterate_linear_zero {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (L : M →ₗ[S] M) : ∀ n, (⇑L)^[n] 0 = 0
  | 0 => rfl | n + 1 => by rw [Function.iterate_succ_apply', iterate_linear_zero L n, map_zero]

private lemma iterate_linear_smul {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (L : M →ₗ[S] M) (r : S) (x : M) : ∀ n, (⇑L)^[n] (r • x) = r • (⇑L)^[n] x
  | 0 => rfl | n + 1 => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_linear_smul L r x n, map_smul]

private lemma wittDeriv_iter_zero_of_weight_lt :
    ∀ r (q : MvPolynomial ℕ R) (w : ℕ),
      w < r → q ∈ wittGradedSubmodule p R w → (wittDeriv p R)^[r] q = 0
  | 0, _, _, hw, _ => by omega
  | r + 1, q, 0, _, hq => by
      rw [Function.iterate_succ_apply, wittDeriv_eq_zero_of_weight_zero p R hq, iterate_linear_zero]
  | r + 1, q, w + 1, hw, hq => by
      rw [Function.iterate_succ_apply]; exact wittDeriv_iter_zero_of_weight_lt r _ w (by omega)
        (wittDeriv_mem_wittGradedSubmodule p R hq)

private lemma wittDeriv_iter_mem_wittGradedSubmodule :
    ∀ r (q : MvPolynomial ℕ R) (w : ℕ), r ≤ w → q ∈ wittGradedSubmodule p R w →
      (wittDeriv p R)^[r] q ∈ wittGradedSubmodule p R (w - r)
  | 0, _, _, _, hq => by simpa using hq
  | _ + 1, _, 0, hrw, _ => by omega
  | r + 1, q, w + 1, hrw, hq => by
      rw [Function.iterate_succ_apply, Nat.succ_sub_succ_eq_sub]
      exact wittDeriv_iter_mem_wittGradedSubmodule r _ w (by omega)
        (wittDeriv_mem_wittGradedSubmodule p R hq)

/-- `(wittDeriv p R)^[p ^ r]` vanishes on `X j` for every `j < r`. -/
theorem wittDeriv_iter_prime_pow_X_of_lt {j r : ℕ} (hjr : j < r) :
    (wittDeriv p R)^[p ^ r] (X j) = 0 :=
  wittDeriv_iter_zero_of_weight_lt p R (p ^ r) (X j) (p ^ j)
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hjr) (isWeightedHomogeneous_X R _ j)

private lemma wittAdd_one_eq : wittAdd p 1 = X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0) *
    ∑ i ∈ Finset.Ioo 0 p, X (0, 0) ^ (i - 1) * X (1, 0) ^ (p - i - 1) *
      ((p.choose i / p : ℕ) : MvPolynomial (Fin 2 × ℕ) ℤ) := by
  have hp : p.Prime := Fact.out; have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [wittAdd, map_wittStructureInt, wittStructureRat_rec]
  simp only [Finset.range_one, Finset.sum_singleton, tsub_zero, pow_zero, pow_one, one_mul,
    map_add, map_X, bind₁_X_right, wittPolynomial_one, map_mul, rename_X, map_pow,
    wittStructureRat, xInTermsOfW_zero, wittPolynomial_zero, map_sub, map_sum, map_natCast]
  let P := MvPolynomial (Fin 2 × ℕ) ℚ
  rw [(Commute.all (X (0, 0) : P) (X (1, 0) : P)).add_pow_prime_eq hp]
  have hcancel : (C (1 / (p : ℚ)) : P) * (p : P) = 1 := by
    rw [← C_eq_natCast, ← C_mul, one_div_mul_cancel hp0, C_1]
  linear_combination ((X (0, 1) : P) + X (1, 1) - X (0, 0) * X (1, 0) *
    ∑ k ∈ Finset.Ioo 0 p, (X (0, 0) : P) ^ (k - 1) * X (1, 0) ^ (p - k - 1) *
      ((p.choose k / p : ℕ) : P)) * hcancel

/-- Explicit action of `wittDeriv p R` on `X 1`: `wittDeriv p R (X 1) = -(X 0 ^ (p - 1))`. -/
@[simp] theorem wittDeriv_X_one : wittDeriv p R (X 1) = -(X 0 ^ (p - 1) : MvPolynomial ℕ R) := by
  have hp : p.Prime := Fact.out; let H := MvPolynomial ℕ R
  let L : H ⊗[R] H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ (y0 R).lTensor H
  change L (wittComul p R (X 1)) = -(X 0 ^ (p - 1))
  rw [wittComul_X, wittAdd_one_eq, peval, map_sub, map_add, map_mul, map_mul, map_sum,
    Finset.mul_sum, aeval_X, aeval_X, aeval_X, aeval_X]
  change L ((X 1 : H) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (X 1 : H) - _) = _
  have hpow : ∀ (a b : H) (m : ℕ), (a ⊗ₜ[R] b) ^ m = (a ^ m) ⊗ₜ[R] (b ^ m) := fun a b m ↦ by
    induction m with
    | zero => simp [Algebra.TensorProduct.one_def]
    | succ m ih => simp only [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul]
  rw [map_sub, map_add,
    show L ((X 1 : H) ⊗ₜ[R] 1) = 0 from by change y0 R 1 • (X 1 : H) = 0; rw [y0_one, zero_smul],
    show L (1 ⊗ₜ[R] (X 1 : H)) = 0 from by
      change y0 R (X 1) • (1 : H) = 0; rw [y0_X_succ, zero_smul],
    add_zero, zero_sub, neg_inj, map_sum, Finset.sum_eq_single (p - 1)]
  · have h1 : p - (p - 1) - 1 = 0 := by have := hp.pos; omega
    have hch : p.choose (p - 1) / p = 1 := by
      rw [Nat.choose_symm hp.pos]; simp [Nat.div_self hp.pos]
    simp only [map_pow, aeval_X, hch, Nat.cast_one, mul_one, h1, pow_zero]
    change L (((X 0 : H) ⊗ₜ[R] 1 * (1 ⊗ₜ[R] (X 0 : H))) * ((X 0 : H) ⊗ₜ[R] 1) ^ (p - 1 - 1)) = _
    rw [hpow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, mul_one, ← pow_succ', show p - 1 - 1 + 1 = p - 1 by
        have := hp.one_lt; omega]
    change y0 R (X 0) • (X 0 ^ (p - 1) : H) = _; rw [y0_X_zero, one_smul]
  · intro i hi hne; rw [Finset.mem_Ioo] at hi; simp only [map_mul, map_pow, aeval_X, map_natCast]
    change L (((X 0 : H) ⊗ₜ[R] 1 * (1 ⊗ₜ[R] (X 0 : H))) * (((X 0 : H) ⊗ₜ[R] 1) ^ (i - 1) *
      (1 ⊗ₜ[R] (X 0 : H)) ^ (p - i - 1) * ((p.choose i / p : ℕ) : H ⊗[R] H))) = 0
    rw [← mul_assoc, mul_comm _ ((p.choose i / p : ℕ) : H ⊗[R] H), ← nsmul_eq_mul, map_nsmul,
      hpow, hpow, one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      mul_one, one_mul, ← pow_succ', ← pow_succ']
    have hy : y0 R (X 0 ^ (p - i - 1 + 1)) = 0 := by
      rw [y0_apply, coeff_X_pow]; split_ifs with h
      · have := congrArg (fun d : ℕ →₀ ℕ ↦ d 0) h; simp at this; omega
      · rfl
    change (p.choose i / p : ℕ) • (y0 R (X 0 ^ (p - i - 1 + 1)) • (X 0 ^ (i - 1 + 1) : H)) = 0
    rw [hy, zero_smul, smul_zero]
  · exact fun habs ↦ absurd (Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hp.one_lt,
      Nat.sub_lt hp.pos zero_lt_one⟩) habs

/-- Convolution product `φ ★ ψ = mul ∘ (φ ⊗ ψ) ∘ wittComul` of linear functionals. -/
noncomputable def convFuncMul (φ ψ : MvPolynomial ℕ R →ₗ[R] R) : MvPolynomial ℕ R →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ ∘ₗ (wittComul p R).toLinearMap

/-- Definitional unfolding of `convFuncMul`. -/
theorem convFuncMul_def (φ ψ : MvPolynomial ℕ R →ₗ[R] R) : convFuncMul p R φ ψ =
    LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ ∘ₗ (wittComul p R).toLinearMap := rfl

/-- Iterated convolution power `φ^{* m}` of a linear functional on `MvPolynomial ℕ R`. -/
noncomputable def convFuncPow (φ : MvPolynomial ℕ R →ₗ[R] R) : ℕ → (MvPolynomial ℕ R →ₗ[R] R)
  | 0 => (wittCounit R).toLinearMap
  | m + 1 => convFuncMul p R φ (convFuncPow φ m)

private lemma leftInvOp_convFuncMul (φ ψ : MvPolynomial ℕ R →ₗ[R] R) :
    leftInvOp p R (convFuncMul p R φ ψ) = leftInvOp p R φ ∘ₗ leftInvOp p R ψ := by
  let H := MvPolynomial ℕ R
  let Lψ : H ⊗[R] H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ ψ.lTensor H
  let Lφ : H ⊗[R] H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ φ.lTensor H
  have hlhs : (TensorProduct.rid R H).toLinearMap ∘ₗ (convFuncMul p R φ ψ).lTensor H =
      (TensorProduct.rid R H).toLinearMap ∘ₗ (LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ).lTensor H
        ∘ₗ (Algebra.TensorProduct.map (.id R H) (wittComul p R)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hrhs : (wittComul p R).toLinearMap ∘ₗ Lψ =
      (TensorProduct.rid R (H ⊗[R] H)).toLinearMap ∘ₗ ψ.lTensor (H ⊗[R] H) ∘ₗ
        (Algebra.TensorProduct.map (wittComul p R) (.id R H)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ by simp [Lψ]
  have hstep : (TensorProduct.rid R H).toLinearMap ∘ₗ
        (LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ).lTensor H ∘ₗ
        (Algebra.TensorProduct.assoc R R R H H H).toAlgHom.toLinearMap =
      Lφ ∘ₗ (TensorProduct.rid R (H ⊗[R] H)).toLinearMap ∘ₗ ψ.lTensor (H ⊗[R] H) :=
    TensorProduct.ext_threefold fun _ _ _ ↦ by simp [Lφ, mul_comm, smul_smul]
  refine LinearMap.ext fun f ↦ ?_
  have hco := congrArg (fun g : H →ₐ[R] H ⊗[R] (H ⊗[R] H) ↦ g f) (wittComul_coassoc p R)
  have h1 := LinearMap.congr_fun hlhs (wittComul p R f)
  have h2 := LinearMap.congr_fun hrhs (wittComul p R f)
  have h3 := LinearMap.congr_fun hstep
    ((Algebra.TensorProduct.map (wittComul p R) (.id R H)) (wittComul p R f))
  simp only [AlgHom.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hco h1 h2 h3
  dsimp only [leftInvOp, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [h1, ← hco, h3, ← h2]; rfl

/-- Iterating `leftInvOp p R φ` `m` times equals `leftInvOp p R (convFuncPow p R φ m)`. -/
theorem leftInvOp_convFuncPow (φ : MvPolynomial ℕ R →ₗ[R] R) (m : ℕ) (f : MvPolynomial ℕ R) :
    leftInvOp p R (convFuncPow p R φ m) f = (leftInvOp p R φ)^[m] f := by
  induction m generalizing f with
  | zero =>
    simp only [convFuncPow, Function.iterate_zero, id_eq, leftInvOp_def, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    change (TensorProduct.rid R (MvPolynomial ℕ R))
      ((Algebra.TensorProduct.map (.id R _) (wittCounit R)) (wittComul p R f)) = f
    rw [← AlgHom.comp_apply, wittCounit_right]; simp
  | succ m ih =>
    rw [convFuncPow, leftInvOp_convFuncMul, LinearMap.comp_apply, ih, Function.iterate_succ_apply']

/-- Any sub-coalgebra of `MvPolynomial ℕ R` is closed under `wittDeriv p R`. -/
theorem wittDeriv_mem_of_comul_mem (A : Submodule R (MvPolynomial ℕ R))
    (hcomul : ∀ f ∈ A, wittComul p R f ∈ LinearMap.range (TensorProduct.map A.subtype A.subtype))
    {f : MvPolynomial ℕ R} (hf : f ∈ A) : wittDeriv p R f ∈ A := by
  obtain ⟨z, hz⟩ := hcomul f hf
  rw [wittDeriv_def, leftInvOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, ← hz]
  exact TensorProduct.inductionOn z (fun u v ↦ A.smul_mem (y0 R v) u.2)
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add]; exact A.add_mem ih₁ ih₂)

private lemma convFuncPow_comp_coVerschiebung (φ : MvPolynomial ℕ R →ₗ[R] R) : ∀ m,
    convFuncPow p R (φ.comp (coVerschiebung R).toLinearMap) m =
      (convFuncPow p R φ m).comp (coVerschiebung R).toLinearMap
  | 0 => LinearMap.ext fun f ↦ (congrArg (· f) (coVerschiebung_counit R)).symm
  | m + 1 => LinearMap.ext fun f ↦ by
      simp only [convFuncPow, convFuncMul_def, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        convFuncPow_comp_coVerschiebung φ m]
      have hcomul := congrArg (· f) (coVerschiebung_comul p R)
      simp only [AlgHom.comp_apply] at hcomul; rw [← hcomul]; congr 1
      exact TensorProduct.inductionOn (wittComul p R f) (fun _ _ ↦ rfl)
        (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])

end WittDerivGeneral

private lemma lcoeff_single_coVerschiebung (k : Type*) [CommRing k] (r : ℕ) (f : MvPolynomial ℕ k) :
    (coVerschiebung k f).coeff (Finsupp.single r 1) = f.coeff (Finsupp.single (r + 1) 1) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [coeff_C, (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
  | add f g ihf ihg => simp [AddMonoidAlgebra.coeff_add, ihf, ihg]
  | mul_X f i _ =>
    have hc : ∀ (q : MvPolynomial ℕ k) (m : ℕ),
        (q * X m).coeff (Finsupp.single m 1) = MvPolynomial.constantCoeff q := fun q m ↦ by
      rw [mul_comm, coeff_X_mul']; simp [constantCoeff_eq]
    have hne : ∀ (q : MvPolynomial ℕ k) (a b : ℕ), a ≠ b →
        (q * X a).coeff (Finsupp.single b 1) = 0 := fun q a b hab ↦ by
      rw [mul_comm, coeff_X_mul']; split_ifs with h
      · exact absurd (by simpa using h) hab
      · rfl
    rw [map_mul]; cases i with
    | zero => rw [coVerschiebung_X_zero, mul_zero,
        show (0 : MvPolynomial ℕ k).coeff (Finsupp.single r 1) = 0 from rfl,
        hne f 0 (r + 1) (Nat.succ_ne_zero r).symm]
    | succ j =>
      rw [coVerschiebung_X_succ]
      by_cases hj : j = r
      · subst hj; rw [hc, hc, ← wittCounit_eq_constantCoeff, ← wittCounit_eq_constantCoeff,
          ← AlgHom.comp_apply, coVerschiebung_counit]
      · rw [hne _ j r hj, hne _ (j + 1) (r + 1) (Nat.succ_ne_succ_iff.mpr hj)]

section CharPKernel
variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]

/-- Over `[CharP k p]`, `wittDeriv^[p] (X 1) = 1` by Wilson's theorem. -/
theorem wittDeriv_iter_prime_X_one : (wittDeriv p k)^[p] (X 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hpow : ∀ m n, (wittDeriv p k)^[m] (X 0 ^ n) = (n.descFactorial m : k) • X 0 ^ (n - m) := by
    intro m; induction m with
    | zero => intro n; simp
    | succ m ih => intro n; rw [Function.iterate_succ_apply', ih, map_smul, wittDeriv_pow,
        wittDeriv_X_zero, mul_one, smul_smul, ← Nat.cast_mul, Nat.sub_sub, mul_comm,
        ← Nat.descFactorial_succ]
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨q, hq⟩
  have hsub : p - 1 = q := by omega
  have hwilson : (q.factorial : k) = -1 := by
    simpa [hsub, map_natCast, map_neg, map_one] using
      congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.wilsons_lemma p)
  rw [congrArg (fun n ↦ (⇑(wittDeriv p k))^[n] (X 1)) hq, Function.iterate_succ_apply,
    wittDeriv_X_one, show -(X 0 ^ (p - 1) : MvPolynomial ℕ k) = (-1 : k) • (X 0 ^ (p - 1)) by simp,
    iterate_linear_smul, hpow, hsub, tsub_self, pow_zero, Nat.descFactorial_self, hwilson,
    neg_one_smul, neg_one_smul, neg_neg]

/-- Over `[CharP k p]`, `(y0 k)^{* p} = y0 k ∘ coVerschiebung k`. -/
theorem convPow_p_y0_eq_comp_coVerschiebung :
    convFuncPow p k (y0 k) p = (y0 k).comp (coVerschiebung k).toLinearMap := by
  have hp : p.Prime := Fact.out
  refine LinearMap.ext fun f ↦ ?_; rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hc := LinearMap.congr_fun (wittCounit_comp_leftInvOp p k (convFuncPow p k (y0 k) p))
    (monomial m (f.coeff m))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc
  rw [← hc, leftInvOp_convFuncPow, ← wittDeriv_def, show ((y0 k).comp
      (coVerschiebung k).toLinearMap) (monomial m (f.coeff m)) =
      (monomial m (f.coeff m)).coeff (Finsupp.single 1 1) from
    lcoeff_single_coVerschiebung k 0 (monomial m (f.coeff m))]
  by_cases hm1 : m = Finsupp.single 1 1
  · subst hm1; simp only [coeff_monomial, ↓reduceIte]
    rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_single_index (by simp), pow_one,
      iterate_linear_smul, wittDeriv_iter_prime_X_one, map_smul, map_one, smul_eq_mul, mul_one]
  · simp only [coeff_monomial, hm1, ↓reduceIte]
    let d := Finsupp.weight (wittWeight p) m
    have hhom : monomial m (f.coeff m) ∈ wittGradedSubmodule p k d :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    rcases lt_trichotomy d p with hlt | heq | hgt
    · rw [wittDeriv_iter_zero_of_weight_lt p k p _ d hlt hhom, map_zero]
    · have hm0p : m = Finsupp.single 0 p := by
        have hnone : ∀ i ≥ 2, m i = 0 := fun i hi ↦ by
          by_contra hmi
          have : m i * p ^ i ≤ p := by simpa [d, heq] using mul_pow_le_weight p m i
          have := Nat.mul_le_mul (Nat.pos_of_ne_zero hmi)
            (sq p ▸ Nat.pow_le_pow_right hp.pos hi)
          have : p < p * p := (lt_mul_iff_one_lt_right hp.pos).mpr hp.one_lt; omega
        have h01 : m 0 + m 1 * p = p := by
          have hw : ∑ a ∈ m.support, m a * p ^ a = p := by
            simpa [d, Finsupp.weight_apply, Finsupp.sum, wittWeight_apply] using heq
          have hsupp : m.support ⊆ ({0, 1} : Finset ℕ) := fun i hi ↦ by
            rcases i with _ | _ | j
            · simp
            · simp
            · exact absurd (hnone (j + 2) (by omega)) (Finsupp.mem_support_iff.mp hi)
          rw [Finset.sum_subset hsupp fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]] at hw
          simpa using hw
        have hm10 : m 1 = 0 := by
          by_contra hm1ne
          have hm1_eq : m 1 = 1 := by
            have := hp.pos; by_contra hgt1
            have : 2 * p ≤ m 1 * p := Nat.mul_le_mul_right p (by omega); omega
          have hm0_eq : m 0 = 0 := by rw [hm1_eq, one_mul] at h01; omega
          exact hm1 (Finsupp.ext fun i ↦ by
            rcases i with _ | _ | j <;> simp [hm0_eq, hm1_eq, hnone])
        have hm0_eq : m 0 = p := by rw [hm10, zero_mul, add_zero] at h01; exact h01
        ext i; rcases i with _ | _ | j <;> simp [hm0_eq, hm10, hnone]
      subst hm0p
      rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_single_index (by simp), iterate_linear_smul]
      rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨q, hq⟩
      rw [congrArg (fun n ↦ (⇑(wittDeriv p k))^[n] (X 0 ^ p)) hq, Function.iterate_succ_apply,
        wittDeriv_pow, CharP.cast_eq_zero, zero_smul, iterate_linear_zero, smul_zero, map_zero]
    · have hmem := wittDeriv_iter_mem_wittGradedSubmodule p k p _ d (le_of_lt hgt) hhom
      rw [wittCounit_eq_constantCoeff, constantCoeff_eq]
      by_contra hne0; have hw0 := hmem hne0; simp at hw0; omega

/-- Over `[CharP k p]`, `(wittDeriv p k)^[p] = leftInvOp p k (y0 k ∘ coVerschiebung k)`. -/
theorem wittDeriv_iter_prime_eq_leftInvOp_coVerschiebung (f : MvPolynomial ℕ k) :
    (wittDeriv p k)^[p] f = leftInvOp p k ((y0 k).comp (coVerschiebung k).toLinearMap) f := by
  rw [← convPow_p_y0_eq_comp_coVerschiebung, leftInvOp_convFuncPow, wittDeriv_def]

private noncomputable def y0Shift : ℕ → (MvPolynomial ℕ k →ₗ[k] k)
  | 0 => y0 k | r + 1 => (y0Shift r).comp (coVerschiebung k).toLinearMap

private lemma y0Shift_eq_lcoeff : ∀ r, y0Shift k r = MvPolynomial.lcoeff k (Finsupp.single r 1)
  | 0 => rfl
  | r + 1 => LinearMap.ext fun f ↦ by
      rw [y0Shift, LinearMap.comp_apply, y0Shift_eq_lcoeff r]
      exact lcoeff_single_coVerschiebung k r f

private lemma y0Shift_mul (r : ℕ) (f g : MvPolynomial ℕ k) :
    y0Shift k r (f * g) = y0Shift k r f * wittCounit k g + wittCounit k f * y0Shift k r g := by
  induction r generalizing f g with
  | zero => exact y0_mul k f g
  | succ r ih =>
    simp only [y0Shift, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ih]
    have hc := congrArg (fun ψ : MvPolynomial ℕ k →ₐ[k] k ↦ (ψ f, ψ g)) (coVerschiebung_counit k)
    simp only [AlgHom.comp_apply, Prod.mk.injEq] at hc; rw [hc.1, hc.2]

private lemma wittDeriv_iter_prime_pow_eq_leftInvOp (r : ℕ) (f : MvPolynomial ℕ k) :
    (wittDeriv p k)^[p ^ r] f = leftInvOp p k (y0Shift k r) f := by
  induction r generalizing f with
  | zero => simp [y0Shift, wittDeriv_def]
  | succ r ih =>
    have hfun : (⇑(wittDeriv p k))^[p ^ r] = ⇑(leftInvOp p k (y0Shift k r)) := funext ih
    rw [pow_succ, Function.iterate_mul, hfun, ← leftInvOp_convFuncPow, y0Shift]
    have hpow : convFuncPow p k (y0Shift k r) p =
        (y0Shift k r).comp (coVerschiebung k).toLinearMap := by
      clear f ih hfun; induction r with
      | zero => exact convPow_p_y0_eq_comp_coVerschiebung p k
      | succ r ihr => rw [y0Shift, convFuncPow_comp_coVerschiebung, ihr]
    rw [hpow]

/-- Over `[CharP k p]`, `(wittDeriv p k)^[p ^ r]` is a `k`-derivation on `MvPolynomial ℕ k`. -/
theorem wittDeriv_iter_prime_pow_mul (r : ℕ) (f g : MvPolynomial ℕ k) :
    (wittDeriv p k)^[p ^ r] (f * g) =
      f * (wittDeriv p k)^[p ^ r] g + (wittDeriv p k)^[p ^ r] f * g := by
  simp only [wittDeriv_iter_prime_pow_eq_leftInvOp]
  exact leftInvOp_mul_of_deriv p k (y0Shift k r) (y0Shift_mul k r) f g

/-- Over `[CharP k p]`, `(wittDeriv p k)^[p ^ r] (X r) = 1`. -/
@[simp] theorem wittDeriv_iter_prime_pow_X_self (r : ℕ) : (wittDeriv p k)^[p ^ r] (X r) = 1 := by
  have hp : p.Prime := Fact.out
  have hdeg : (wittDeriv p k)^[p ^ r] (X r) ∈ wittGradedSubmodule p k 0 := by
    simpa using wittDeriv_iter_mem_wittGradedSubmodule p k (p ^ r) (X r) (p ^ r) (le_refl _)
      (isWeightedHomogeneous_X k (wittWeight p) r)
  have hconst : ∀ g : MvPolynomial ℕ k, g ∈ wittGradedSubmodule p k 0 → g = C (wittCounit k g) := by
    classical intro g hg; rw [wittCounit_eq_constantCoeff, constantCoeff_eq]; ext d; rw [coeff_C]
    split_ifs with hd; · subst hd; rfl
    · by_contra hne; have hw := hg hne; apply hd; symm; ext i; by_contra hdi
      have := hw ▸ mul_pow_le_weight p d i
      have := Nat.mul_pos (Nat.pos_of_ne_zero hdi) (pow_pos hp.pos i); omega
  rw [hconst _ hdeg, wittDeriv_iter_prime_pow_eq_leftInvOp]
  have hc := LinearMap.congr_fun (wittCounit_comp_leftInvOp p k (y0Shift k r)) (X r)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc
  rw [hc, y0Shift_eq_lcoeff, lcoeff_apply, coeff_X_same, C_1]

private lemma wittDeriv_vanishes_on_coFrobenius (g : MvPolynomial ℕ k) :
    wittDeriv p k (coFrobenius p k g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [coFrobenius_def]
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X f i ih =>
    rw [map_mul, coFrobenius_X, wittDeriv_mul, ih, zero_mul, add_zero, wittDeriv_pow,
      CharP.cast_eq_zero, zero_smul, mul_zero]

private lemma wittDeriv_iter_prime_pow_derivation (r : ℕ) :
    ∃ D : Derivation k (MvPolynomial ℕ k) (MvPolynomial ℕ k),
      ∀ f, D f = (wittDeriv p k)^[p ^ r] f :=
  ⟨{ toLinearMap :=
      { toFun := (wittDeriv p k)^[p ^ r]
        map_add' := fun x y ↦ by
          have hadd : ∀ n, (⇑(wittDeriv p k))^[n] (x + y) =
              (⇑(wittDeriv p k))^[n] x + (⇑(wittDeriv p k))^[n] y := fun n ↦ by
            induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
          exact hadd (p ^ r)
        map_smul' := fun c x ↦ iterate_linear_smul (wittDeriv p k) c x (p ^ r) }
     map_one_eq_zero' := by
       rcases Nat.exists_eq_succ_of_ne_zero (pow_ne_zero r (Fact.out : p.Prime).ne_zero) with
         ⟨m, hm⟩
       change (wittDeriv p k)^[p ^ r] 1 = 0
       rw [hm, Function.iterate_succ_apply, wittDeriv_one, iterate_linear_zero]
     leibniz' := fun a b ↦ by
       change (wittDeriv p k)^[p ^ r] (a * b) =
         a * (wittDeriv p k)^[p ^ r] b + b * (wittDeriv p k)^[p ^ r] a
       rw [wittDeriv_iter_prime_pow_mul]; ring }, fun _ ↦ rfl⟩

/-- Exact kernel of `wittDeriv` over any commutative ring `k` of prime characteristic `p`. -/
theorem mem_ker_wittDeriv_iff (f : MvPolynomial ℕ k) :
    f ∈ LinearMap.ker (wittDeriv p k) ↔ f ∈ frobeniusImageSubalgebra p k 1 := by
  classical
  have hp : p.Prime := Fact.out
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rw [LinearMap.mem_ker] at hf; rw [mem_frobeniusImageSubalgebra_iff]
    by_contra hnot; push Not at hnot
    let badIdx : Finset ℕ := f.support.biUnion fun d ↦ d.support.filter fun i ↦ ¬ p ∣ d i
    have hbadIdx_ne : badIdx.Nonempty := by
      rcases hnot with ⟨d₀, hd₀, i₀, hi₀⟩; rw [pow_one] at hi₀
      exact ⟨i₀, Finset.mem_biUnion.mpr ⟨d₀, hd₀, Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hi₀ (h0 ▸ dvd_zero p), hi₀⟩⟩⟩
    let r : ℕ := badIdx.max' hbadIdx_ne
    obtain ⟨d_star, hd_star_supp, hr_dstar⟩ :=
      Finset.mem_biUnion.mp (Finset.max'_mem badIdx hbadIdx_ne)
    obtain ⟨hr_supp_star, hr_ndvd_star⟩ := Finset.mem_filter.mp hr_dstar
    obtain ⟨Dr, hDr⟩ := wittDeriv_iter_prime_pow_derivation p k r
    have hDr_eq_pderiv : Dr f = pderiv r f := by
      conv_lhs => rw [f.as_sum]
      conv_rhs => rw [f.as_sum]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hgen : Set.EqOn Dr (pderiv r) {g : MvPolynomial ℕ k | ∃ i, g = X i ^ d i} := by
        rintro _ ⟨i, rfl⟩; rw [Dr.leibniz_pow, (pderiv r).leibniz_pow, hDr]
        rcases lt_trichotomy i r with hlt | rfl | hgt
        · rw [wittDeriv_iter_prime_pow_X_of_lt p k hlt, pderiv_X_of_ne hlt.ne, smul_zero, smul_zero]
        · rw [wittDeriv_iter_prime_pow_X_self, pderiv_X_self]
        · obtain ⟨q, hq⟩ : p ∣ d i := by
            by_contra hndvd
            have := Finset.le_max' badIdx i (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr
              ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hndvd (h0 ▸ dvd_zero p), hndvd⟩⟩); omega
          have h0 : ∀ x : MvPolynomial ℕ k, d i • x = 0 := fun x ↦ by
            rw [← Nat.cast_smul_eq_nsmul k, hq, Nat.cast_mul, CharP.cast_eq_zero, zero_mul,
              zero_smul]
          rw [h0, h0]
      rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod, Dr.map_smul, (pderiv r).map_smul,
        Dr.eqOn_adjoin hgen (Subalgebra.prod_mem _ fun i _ ↦ Algebra.subset_adjoin ⟨i, rfl⟩)]
    have hcoeff0 : (pderiv r f).coeff (d_star - Finsupp.single r 1) = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero (pow_ne_zero r hp.ne_zero) with ⟨m, hm⟩
      rw [← hDr_eq_pderiv, hDr, hm, Function.iterate_succ_apply, hf, iterate_linear_zero]; simp
    have hdr_pos : 1 ≤ d_star r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr_supp_star)
    have hcancel : d_star - Finsupp.single r 1 + Finsupp.single r 1 = d_star := by
      ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hj : j = r
      · subst hj; simp; omega
      · rw [Finsupp.single_eq_of_ne hj]; simp
    have hcast : (((d_star - Finsupp.single r 1 : ℕ →₀ ℕ) r : k) + 1) = (d_star r : k) := by
      rw [← Nat.cast_one (R := k), ← Nat.cast_add]; exact congrArg Nat.cast (by simp; omega)
    rw [coeff_pderiv, hcancel, hcast] at hcoeff0
    let φ : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime (d_star r)
      (hp.coprime_iff_not_dvd.mpr hr_ndvd_star).symm
    have hu_inv : (d_star r : k) * φ (↑u⁻¹ : ZMod p) = 1 := by
      have h2 := congrArg φ (Units.mul_inv u)
      rwa [map_mul, map_one, ZMod.coe_unitOfCoprime, map_natCast] at h2
    refine (mem_support_iff.mp hd_star_supp) ?_
    calc f.coeff d_star = (f.coeff d_star * (d_star r : k)) * φ (↑u⁻¹ : ZMod p) := by
          rw [mul_assoc, hu_inv, mul_one]
      _ = 0 := by rw [hcoeff0, zero_mul]
  · rw [LinearMap.mem_ker, ← show coFrobenius p k g = f by simpa [coFrobeniusIter_one] using hg]
    exact wittDeriv_vanishes_on_coFrobenius p k g

/-- Over `[CharP k p]`, `LinearMap.ker (wittDeriv p k) = (frobeniusImageSubalgebra p k 1)`. -/
theorem ker_wittDeriv_eq_frobeniusImageSubalgebra :
    LinearMap.ker (wittDeriv p k) = (frobeniusImageSubalgebra p k 1).toSubmodule :=
  Submodule.ext (mem_ker_wittDeriv_iff p k)

/-- **Single-step Frobenius rigidity**: over `[CommRing k] [CharP k p]`, any Witt-graded
`k`-submodule closed under `wittDeriv` and vanishing in degrees not divisible by `p` lies in
`frobeniusImageSubalgebra p k 1`. -/
theorem le_frobeniusImageSubalgebra_one_of_wittDeriv_mem (M : Submodule k (MvPolynomial ℕ k))
    (hgraded : ∀ f ∈ M, ∀ d, weightedHomogeneousComponent (wittWeight p) d f ∈ M)
    (hderiv : ∀ f ∈ M, wittDeriv p k f ∈ M)
    (hdeg : ∀ d, ¬ p ∣ d → M ⊓ wittGradedSubmodule p k d = ⊥) :
    M ≤ (frobeniusImageSubalgebra p k 1).toSubmodule := fun f hf ↦ by
  rw [← sum_weightedHomogeneousComponent (wittWeight p) f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  set g := weightedHomogeneousComponent (wittWeight p) d f
  have hghom : g ∈ wittGradedSubmodule p k d := weightedHomogeneousComponent_mem (wittWeight p) f d
  rw [← ker_wittDeriv_eq_frobeniusImageSubalgebra, LinearMap.mem_ker]
  cases d with
  | zero => exact wittDeriv_eq_zero_of_weight_zero p k hghom
  | succ d' =>
    by_cases hdvd : p ∣ d' + 1
    · have hndvd : ¬ p ∣ d' := fun hd' ↦
        (Fact.out : p.Prime).not_dvd_one (Nat.add_sub_cancel_left d' 1 ▸ Nat.dvd_sub hdvd hd')
      have hDg : wittDeriv p k g ∈ M ⊓ wittGradedSubmodule p k d' :=
        ⟨hderiv g (hgraded f hf _), wittDeriv_mem_wittGradedSubmodule p k hghom⟩
      rwa [hdeg d' hndvd, Submodule.mem_bot] at hDg
    · have hg_bot : g ∈ M ⊓ wittGradedSubmodule p k (d' + 1) := ⟨hgraded f hf _, hghom⟩
      rw [hdeg (d' + 1) hdvd, Submodule.mem_bot] at hg_bot; rw [hg_bot, map_zero]

/-- `frobeniusImageSubalgebra p k n` is itself a sub-coalgebra under `wittComul`. -/
theorem frobeniusImageSubalgebra_comul_mem (n : ℕ) {f : MvPolynomial ℕ k}
    (hf : f ∈ frobeniusImageSubalgebra p k n) : wittComul p k f ∈ LinearMap.range
      (TensorProduct.map (frobeniusImageSubalgebra p k n).toSubmodule.subtype
        (frobeniusImageSubalgebra p k n).toSubmodule.subtype) := by
  rcases hf with ⟨g, hg⟩; have hg' : coFrobeniusIter p k n g = f := hg
  have h := congrArg (· g) (coFrobeniusIter_comul p k n)
  simp only [AlgHom.comp_apply] at h; rw [← hg', ← h]
  exact TensorProduct.inductionOn (wittComul p k g)
    (fun u v ↦ ⟨⟨coFrobeniusIter p k n u, ⟨u, rfl⟩⟩ ⊗ₜ[k] ⟨coFrobeniusIter p k n v, ⟨v, rfl⟩⟩, rfl⟩)
    (fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, map_add, hw₁, hw₂]⟩)

end CharPKernel

section CharPFieldRigidity
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]

private lemma comap_coFrobenius_subcoalgebra (A : Subalgebra k (MvPolynomial ℕ k))
    (hcomul : ∀ f ∈ A, wittComul p k f ∈
      LinearMap.range (TensorProduct.map A.toSubmodule.subtype A.toSubmodule.subtype))
    (hle1 : A ≤ frobeniusImageSubalgebra p k 1) :
    let B := A.comap (coFrobenius p k)
    ∀ g ∈ B, wittComul p k g ∈
      LinearMap.range (TensorProduct.map B.toSubmodule.subtype B.toSubmodule.subtype) := by
  intro B g hg; let F := (coFrobenius p k).toLinearMap
  obtain ⟨r, hr⟩ := F.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coFrobenius_injective (Fact.out : p.Prime).pos k))
  have hTP_inj : Function.Injective (TensorProduct.map F F) := fun x y hxy ↦ by
    have hinv := congrArg (TensorProduct.map r r) hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hr,
      TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply] at hinv
  obtain ⟨z, hz⟩ := hcomul (coFrobenius p k g) hg
  obtain ⟨w, hw⟩ : ∃ w : B.toSubmodule ⊗[k] B.toSubmodule,
      TensorProduct.map A.toSubmodule.subtype A.toSubmodule.subtype z =
      TensorProduct.map F F (TensorProduct.map B.toSubmodule.subtype B.toSubmodule.subtype w) :=
    TensorProduct.inductionOn z (fun a₁ a₂ ↦ by
      rcases hle1 a₁.2 with ⟨b₁, hb₁⟩; rcases hle1 a₂.2 with ⟨b₂, hb₂⟩
      have hb₁' : coFrobenius p k b₁ = a₁.1 := by simpa [coFrobeniusIter_one] using hb₁
      have hb₂' : coFrobenius p k b₂ = a₂.1 := by simpa [coFrobeniusIter_one] using hb₂
      refine ⟨⟨b₁, show coFrobenius p k b₁ ∈ A by rw [hb₁']; exact a₁.2⟩ ⊗ₜ[k]
        ⟨b₂, show coFrobenius p k b₂ ∈ A by rw [hb₂']; exact a₂.2⟩, ?_⟩
      change a₁.1 ⊗ₜ[k] a₂.1 = coFrobenius p k b₁ ⊗ₜ[k] coFrobenius p k b₂; rw [hb₁', hb₂'])
      (fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, map_add, map_add, hw₁, hw₂]⟩)
  refine ⟨w, hTP_inj ?_⟩; rw [← hw, hz]
  have hc := congrArg (· g) (coFrobeniusIter_comul p k 1)
  simp only [AlgHom.comp_apply, coFrobeniusIter_one] at hc; exact hc.symm

/-- **Graded Hopf subalgebra rigidity** over a field `k` of prime characteristic `p`:
any Witt-graded subalgebra `A ≤ MvPolynomial ℕ k` that is a sub-coalgebra under `wittComul`
and vanishes in all Witt weights not divisible by `p ^ n` satisfies
`A ≤ frobeniusImageSubalgebra p k n`. -/
theorem le_frobeniusImageSubalgebra_of_isGradedSubcoalgebra (n : ℕ)
    (A : Subalgebra k (MvPolynomial ℕ k))
    (hgraded : ∀ f ∈ A, ∀ d, weightedHomogeneousComponent (wittWeight p) d f ∈ A)
    (hcomul : ∀ f ∈ A, wittComul p k f ∈
      LinearMap.range (TensorProduct.map A.toSubmodule.subtype A.toSubmodule.subtype))
    (hdeg : ∀ d, ¬ p ^ n ∣ d → A.toSubmodule ⊓ wittGradedSubmodule p k d = ⊥) :
    A ≤ frobeniusImageSubalgebra p k n := by
  have hp : p.Prime := Fact.out
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have hle1 : A ≤ frobeniusImageSubalgebra p k 1 :=
      le_frobeniusImageSubalgebra_one_of_wittDeriv_mem p k A.toSubmodule hgraded
        (fun _ hf ↦ wittDeriv_mem_of_comul_mem p k A.toSubmodule hcomul hf) fun d hndvd ↦
          hdeg d fun hdvd ↦ hndvd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero n)) hdvd)
    let B : Subalgebra k (MvPolynomial ℕ k) := A.comap (coFrobenius p k)
    have hB_graded : ∀ g ∈ B, ∀ d, weightedHomogeneousComponent (wittWeight p) d g ∈ B := by
      intro g hg d; change coFrobenius p k (weightedHomogeneousComponent (wittWeight p) d g) ∈ A
      suffices coFrobenius p k (weightedHomogeneousComponent (wittWeight p) d g) =
          weightedHomogeneousComponent (wittWeight p) (p * d) (coFrobenius p k g) by
        rw [this]; exact hgraded (coFrobenius p k g) hg (p * d)
      classical
      conv_lhs => rw [g.as_sum]
      conv_rhs => rw [g.as_sum]
      simp only [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_hom := isWeightedHomogeneous_monomial (wittWeight p) m (g.coeff m) rfl
      have hF_hom : (coFrobenius p k (monomial m (g.coeff m))).IsWeightedHomogeneous
          (wittWeight p) (p * Finsupp.weight (wittWeight p) m) := by
        simpa [coFrobeniusIter_one] using coFrobeniusIter_mem_wittGradedSubmodule p k 1 hm_hom
      by_cases hmd : Finsupp.weight (wittWeight p) m = d
      · subst hmd
        rw [hm_hom.weightedHomogeneousComponent_same, hF_hom.weightedHomogeneousComponent_same]
      · rw [hm_hom.weightedHomogeneousComponent_ne d (Ne.symm hmd), map_zero,
          hF_hom.weightedHomogeneousComponent_ne (p * d)
            fun h ↦ hmd ((Nat.mul_right_inj hp.ne_zero).mp h).symm]
    have hB_deg : ∀ d, ¬ p ^ n ∣ d → B.toSubmodule ⊓ wittGradedSubmodule p k d = ⊥ := by
      intro d hndvd; rw [Submodule.eq_bot_iff]; rintro g ⟨hgB, hg_deg⟩
      have hFg : coFrobenius p k g ∈ A.toSubmodule ⊓ wittGradedSubmodule p k (p * d) :=
        ⟨hgB, by simpa [coFrobeniusIter_one] using
          coFrobeniusIter_mem_wittGradedSubmodule p k 1 hg_deg⟩
      rw [hdeg (p * d) (by rwa [pow_succ', mul_dvd_mul_iff_left hp.ne_zero]),
        Submodule.mem_bot] at hFg
      exact coFrobenius_injective hp.pos k (by simpa using hFg)
    have hB_le := ih B hB_graded (comap_coFrobenius_subcoalgebra p k A hcomul hle1) hB_deg
    intro f hf; rcases hle1 hf with ⟨g, hg_eq⟩
    have hg_eq' : coFrobenius p k g = f := by simpa [coFrobeniusIter_one] using hg_eq
    rcases hB_le (show coFrobenius p k g ∈ A by rwa [hg_eq']) with ⟨h, hh_eq⟩
    exact ⟨h, by
      change coFrobeniusIter p k (n + 1) h = f
      rw [coFrobeniusIter_succ, AlgHom.comp_apply, show coFrobeniusIter p k n h = g from hh_eq,
        hg_eq']⟩

/-- **Graded Hopf subalgebra uniqueness**: if `A ≤ MvPolynomial ℕ k` over a field `k` of
characteristic `p` satisfies the hypotheses of
`le_frobeniusImageSubalgebra_of_isGradedSubcoalgebra` and has the same `k`-dimension as
`frobeniusImageSubalgebra p k n` in every Witt weight `d`, then
`A = frobeniusImageSubalgebra p k n`. -/
theorem eq_frobeniusImageSubalgebra_of_finrank_eq (n : ℕ) (A : Subalgebra k (MvPolynomial ℕ k))
    (hgraded : ∀ f ∈ A, ∀ d, weightedHomogeneousComponent (wittWeight p) d f ∈ A)
    (hcomul : ∀ f ∈ A, wittComul p k f ∈
      LinearMap.range (TensorProduct.map A.toSubmodule.subtype A.toSubmodule.subtype))
    (hdeg : ∀ d, ¬ p ^ n ∣ d → A.toSubmodule ⊓ wittGradedSubmodule p k d = ⊥)
    (hfinrank : ∀ d, Module.finrank k ↥(A.toSubmodule ⊓ wittGradedSubmodule p k d) =
      Module.finrank k
        ↥((frobeniusImageSubalgebra p k n).toSubmodule ⊓ wittGradedSubmodule p k d)) :
    A = frobeniusImageSubalgebra p k n := by
  have hle := le_frobeniusImageSubalgebra_of_isGradedSubcoalgebra p k n A hgraded hcomul hdeg
  refine le_antisymm hle fun f hf ↦ ?_
  rw [← sum_weightedHomogeneousComponent (wittWeight p) f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
  refine A.sum_mem fun d _ ↦ ?_
  have hfd_F : weightedHomogeneousComponent (wittWeight p) d f ∈
      (frobeniusImageSubalgebra p k n).toSubmodule ⊓ wittGradedSubmodule p k d :=
    ⟨frobeniusImageSubalgebra_graded p k n hf d,
      weightedHomogeneousComponent_mem (wittWeight p) f d⟩
  have : FiniteDimensional k
      ↥((frobeniusImageSubalgebra p k n).toSubmodule ⊓ wittGradedSubmodule p k d) :=
    Submodule.finiteDimensional_inf_right _ _
  rw [← Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ hle) (hfinrank d)] at hfd_F
  exact hfd_F.1

end CharPFieldRigidity

/-- `frobeniusImageSubalgebra p R n` vanishes in every Witt weight `d` not divisible by `p ^ n`. -/
theorem frobeniusImageSubalgebra_inf_wittGradedSubmodule_eq_bot (p : ℕ) (R : Type*) [CommRing R]
    (n d : ℕ) (hndvd : ¬ p ^ n ∣ d) :
    (frobeniusImageSubalgebra p R n).toSubmodule ⊓ wittGradedSubmodule p R d = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro f ⟨hf_mem, hf_deg⟩
  by_contra hne; obtain ⟨m, hm⟩ := exists_coeff_ne_zero hne
  have hm_dvd := (mem_frobeniusImageSubalgebra_iff p R n f).mp hf_mem m (mem_support_iff.mpr hm)
  apply hndvd; rw [← hf_deg hm, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.dvd_sum fun i _ ↦ smul_eq_mul (m i) _ ▸ dvd_mul_of_dvd_left (hm_dvd i) _

/-! ### 4. Concrete Nontrivial Witnesses at `p = 2` -/

/-- `frobeniusImageSubalgebra p R m` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivialFrobeniusImageSubalgebra (p : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
    (m : ℕ) : Nontrivial (frobeniusImageSubalgebra p R m) := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- At `p = 2, n = 1` over `ZMod 2`, `X 1 ∉ frobeniusImageSubalgebra 2 (ZMod 2) 1`. -/
theorem X_one_notMem_frobeniusImageSubalgebra_zmod2 :
    (X 1 : MvPolynomial ℕ (ZMod 2)) ∉ frobeniusImageSubalgebra 2 (ZMod 2) 1 := by
  rw [mem_frobeniusImageSubalgebra_iff]; intro h
  have hdvd := h (Finsupp.single 1 1) (by rw [mem_support_iff, coeff_X_same]; exact one_ne_zero) 1
  simp at hdvd

/-- At `p = 2` over `ZMod 2`, `wittDeriv 2 (ZMod 2) (X 1) = X 0 ≠ 0`. -/
theorem wittDeriv_X_one_zmod2 :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    wittDeriv 2 (ZMod 2) (X 1) = X 0 ∧ (X 0 : MvPolynomial ℕ (ZMod 2)) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by rw [wittDeriv_X_one]; simp [CharTwo.neg_eq], fun h ↦ ?_⟩
  have := congrArg (fun f : MvPolynomial ℕ (ZMod 2) ↦ f.coeff (Finsupp.single 0 1)) h; simp at this

/-- At `p = 2, n = 1` over `ZMod 2`, `X 0 ^ 2 ∈ frobeniusImageSubalgebra 2 (ZMod 2) 1` and `≠ 0`. -/
theorem X_zero_sq_mem_frobeniusImageSubalgebra_zmod2 :
    (X 0 ^ 2 : MvPolynomial ℕ (ZMod 2)) ∈ frobeniusImageSubalgebra 2 (ZMod 2) 1 ∧
      (X 0 ^ 2 : MvPolynomial ℕ (ZMod 2)) ≠ 0 := by
  refine ⟨⟨X 0, by simp⟩, fun h ↦ ?_⟩
  have := congrArg (fun f : MvPolynomial ℕ (ZMod 2) ↦ f.coeff (Finsupp.single 0 2)) h
  simp [coeff_X_pow] at this

end DerivationAndRigidity

end WittVector
