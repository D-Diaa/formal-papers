module

public import PaperLib.NumberTheory.ModularForms.KodairaSpencerDerivation
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.WittVector.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.MvPowerSeries.Ideal

/-!
# Mahler–Taylor Binomial Integrality, Stirling–Hasse Normal Ordering, and Kummer Congruences

Over any commutative ring $R$ (including $\mathbb{W}(k)$ and $\mathbb{Z}$), this module develops
the formal power series algebra of $\theta = (1 + T)\,\partial/\partial T$: invariant derivations
`mahlerTheta`, `iteratedMahlerTheta`, `mvMahlerTheta`, `multiMahlerTheta` (commutativity, ideal
stability, quotient descent, Leibniz rules), denominator-free Hasse–Schmidt divided derivatives
`powerSeriesHasseDeriv`, `mvHasseDeriv` and Stirling normal ordering, binomial Taylor integrality
and eigenfunction laws of `mahlerBinomialChar` and `mvMahlerChar`, and unconditional plus
$p$-depleted Kummer congruences (`pDepletedMahlerSeries`) with sharpness at $r = 0$. See Katz
(1978, *Invent. Math.* **49**, §§2.6, 3.2), Eischen (2014, *J. Reine Angew. Math.* **699**), and
de Shalit–Goren (2016).
-/

namespace ModularForm

@[expose] public section

noncomputable section

section Operators

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- Univariate Mahler invariant operator $\theta f = (1 + X)\,\frac{df}{dX}$ on `PowerSeries R`. -/
def mahlerTheta : Derivation R (PowerSeries R) (PowerSeries R) :=
  ((1 : PowerSeries R) + PowerSeries.X) • PowerSeries.derivative

/-- Pointwise evaluation of `ModularForm.mahlerTheta`. -/
@[scoped simp] theorem mahlerTheta_apply (f : PowerSeries R) :
    mahlerTheta f = (1 + PowerSeries.X) * PowerSeries.derivative f := rfl

/-- `ModularForm.mahlerTheta` agrees with `ModularForm.serreTateSingleDeriv`. -/
theorem mahlerTheta_eq_serreTateSingleDeriv :
    mahlerTheta (R := R) = serreTateSingleDeriv :=
  Derivation.ext fun f ↦ (mahlerTheta_apply f).trans (serreTateSingleDeriv_apply f).symm

/-- Exact Taylor coefficient formula $\mathrm{coeff}_n(\theta f) = (n + 1) a_{n+1} + n a_n$. -/
theorem coeff_mahlerTheta (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (mahlerTheta f) =
      (n + 1 : R) * PowerSeries.coeff (n + 1) f + (n : R) * PowerSeries.coeff n f := by
  rw [mahlerTheta_eq_serreTateSingleDeriv, coeff_serreTateSingleDeriv, Nat.cast_add, Nat.cast_one,
    add_comm]

/-- `ModularForm.mahlerTheta` vanishes on constants. -/
theorem mahlerTheta_C (r : R) : mahlerTheta (PowerSeries.C r) = 0 := by simp [mahlerTheta_apply]

/-- `ModularForm.mahlerTheta` sends `X` to `1 + X`. -/
theorem mahlerTheta_X : mahlerTheta (PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by
  rw [mahlerTheta_eq_serreTateSingleDeriv, serreTateSingleDeriv_X]

/-- Eigenfunction action of `ModularForm.mahlerTheta` on `(1 + X) ^ n`. -/
theorem mahlerTheta_one_add_X_pow (n : ℕ) :
    mahlerTheta ((1 + PowerSeries.X : PowerSeries R) ^ n) =
      (n : R) • (1 + PowerSeries.X : PowerSeries R) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [mahlerTheta.leibniz_pow, map_add, Derivation.map_one_eq_zero, zero_add, mahlerTheta_X,
      smul_eq_mul, Nat.add_sub_cancel, ← pow_succ, ← Nat.cast_smul_eq_nsmul R]

/-- The $k$-fold iterated univariate Mahler operator $\theta^k$ on `PowerSeries R`. -/
def iteratedMahlerTheta (k : ℕ) : PowerSeries R →ₗ[R] PowerSeries R :=
  (mahlerTheta (R := R)).toLinearMap ^ k

/-- At order $0$, `ModularForm.iteratedMahlerTheta` is the identity. -/
@[scoped simp] theorem iteratedMahlerTheta_zero (f : PowerSeries R) :
    iteratedMahlerTheta 0 f = f := rfl

/-- At order $1$, `ModularForm.iteratedMahlerTheta` agrees with `ModularForm.mahlerTheta`. -/
@[scoped simp] theorem iteratedMahlerTheta_one (f : PowerSeries R) :
    iteratedMahlerTheta 1 f = mahlerTheta f := by simp [iteratedMahlerTheta]

/-- Recurrence $\theta^{k + 1} f = \theta(\theta^k f)$ for `ModularForm.iteratedMahlerTheta`. -/
theorem iteratedMahlerTheta_succ (k : ℕ) (f : PowerSeries R) :
    iteratedMahlerTheta (k + 1) f = mahlerTheta (iteratedMahlerTheta k f) := by
  simp [iteratedMahlerTheta, pow_succ', mul_apply_eq_comp]

/-- Addition law $\theta^{k + m} f = \theta^k(\theta^m f)$ for `ModularForm.iteratedMahlerTheta`. -/
theorem iteratedMahlerTheta_add (k m : ℕ) (f : PowerSeries R) :
    iteratedMahlerTheta (k + m) f = iteratedMahlerTheta k (iteratedMahlerTheta m f) := by
  simp [iteratedMahlerTheta, pow_add, mul_apply_eq_comp]

/-- Coordinate Mahler derivation $\theta_a f = (1 + X_a)\,\partial_a f$ on `MvPowerSeries σ R`. -/
def mvMahlerTheta (a : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  ((1 : MvPowerSeries σ R) + MvPowerSeries.X a) • MvPowerSeries.pderiv a

/-- Pointwise evaluation of `ModularForm.mvMahlerTheta`. -/
@[scoped simp] theorem mvMahlerTheta_apply (a : σ) (f : MvPowerSeries σ R) :
    mvMahlerTheta a f = (1 + MvPowerSeries.X a) * MvPowerSeries.pderiv a f := rfl

/-- `ModularForm.mvMahlerTheta` agrees with `ModularForm.serreTateDeriv`. -/
theorem mvMahlerTheta_eq_serreTateDeriv (a : σ) :
    mvMahlerTheta (R := R) a = serreTateDeriv a :=
  Derivation.ext fun f ↦ (mvMahlerTheta_apply a f).trans (serreTateDeriv_apply a f).symm

/-- Multi-index Taylor coefficient formula for `ModularForm.mvMahlerTheta`. -/
theorem coeff_mvMahlerTheta (a : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (mvMahlerTheta a f) =
      (n a + 1 : R) * MvPowerSeries.coeff (n + Finsupp.single a 1) f +
        (n a : R) * MvPowerSeries.coeff n f := by
  rw [mvMahlerTheta_eq_serreTateDeriv, coeff_serreTateDeriv, Nat.cast_add, Nat.cast_one, add_comm]

/-- `ModularForm.mvMahlerTheta` vanishes on constants. -/
theorem mvMahlerTheta_C (a : σ) (r : R) :
    mvMahlerTheta a (MvPowerSeries.C r : MvPowerSeries σ R) = 0 := by simp [mvMahlerTheta_apply]

/-- `ModularForm.mvMahlerTheta a` sends `X a` to `1 + X a`. -/
theorem mvMahlerTheta_X_self (a : σ) :
    mvMahlerTheta a (MvPowerSeries.X a : MvPowerSeries σ R) = 1 + MvPowerSeries.X a := by
  simp [mvMahlerTheta_apply]

/-- `ModularForm.mvMahlerTheta a` annihilates `X b` for `b ≠ a`. -/
theorem mvMahlerTheta_X_of_ne {a b : σ} (hne : b ≠ a) :
    mvMahlerTheta a (MvPowerSeries.X b : MvPowerSeries σ R) = 0 := by
  simp [mvMahlerTheta_apply, MvPowerSeries.pderiv_X_of_ne hne]

/-- Eigenfunction action of `ModularForm.mvMahlerTheta a` on `(1 + X a) ^ n`. -/
theorem mvMahlerTheta_one_add_X_pow_self (a : σ) (n : ℕ) :
    mvMahlerTheta a ((1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ n) =
      (n : R) • (1 + MvPowerSeries.X a : MvPowerSeries σ R) ^ n := by
  rw [mvMahlerTheta_eq_serreTateDeriv, serreTateDeriv_one_add_X_pow]

/-- `ModularForm.mvMahlerTheta a` annihilates `(1 + X b) ^ n` when `b ≠ a`. -/
theorem mvMahlerTheta_one_add_X_pow_of_ne {a b : σ} (hne : b ≠ a) (n : ℕ) :
    mvMahlerTheta a ((1 + MvPowerSeries.X b : MvPowerSeries σ R) ^ n) = 0 := by
  rw [(mvMahlerTheta a).leibniz_pow, map_add, Derivation.map_one_eq_zero,
    mvMahlerTheta_X_of_ne hne, add_zero, smul_zero, smul_zero]

/-- Coordinate Mahler derivations commute: $\theta_a(\theta_b f) = \theta_b(\theta_a f)$. -/
theorem mvMahlerTheta_comm (a b : σ) (f : MvPowerSeries σ R) :
    mvMahlerTheta a (mvMahlerTheta b f) = mvMahlerTheta b (mvMahlerTheta a f) := by
  rw [mvMahlerTheta_eq_serreTateDeriv, mvMahlerTheta_eq_serreTateDeriv, serreTateDeriv_comm]

/-- The underlying $R$-linear endomorphisms of `ModularForm.mvMahlerTheta` commute pairwise. -/
theorem commute_mvMahlerTheta_toLinearMap (a b : σ) :
    Commute (mvMahlerTheta (R := R) a).toLinearMap (mvMahlerTheta (R := R) b).toLinearMap :=
  LinearMap.ext fun f ↦ mvMahlerTheta_comm a b f

private def mvMahlerThetaFinset (s : Finset σ) (r : σ → ℕ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  s.noncommProd (fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ r a)
    (fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (r a) (r b))

private theorem mvMahlerThetaFinset_subset {t s : Finset σ} {r : σ → ℕ} (hts : t ⊆ s)
    (hz : ∀ a ∈ s, a ∉ t → r a = 0) :
    mvMahlerThetaFinset (R := R) t r = mvMahlerThetaFinset (R := R) s r := by
  classical
  have hunion : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset hts
  have hcomm : ((t ∪ (s \ t) : Finset σ) : Set σ).Pairwise
      (Function.onFun Commute fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ r a) :=
    fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (r a) (r b)
  have hcongr := Finset.noncommProd_congr hunion.symm
    (fun _ _ ↦ (rfl : ((mvMahlerTheta (R := R) _).toLinearMap ^ r _) = _))
    (fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (r a) (r b))
  have hsplit := Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff
    (fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ r a) hcomm
  have hone : (s \ t).noncommProd (fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ r a)
      (hcomm.mono (Finset.coe_subset.2 Finset.subset_union_right)) = 1 := by
    refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun a ha ↦ ?_).trans (one_pow _)
    rw [hz a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2, pow_zero]
  exact ((mul_one _).symm.trans (congrArg _ hone.symm)).trans (hsplit.symm.trans hcongr.symm)

/-- Multi-index iterated Mahler operator $\theta^r$ on `MvPowerSeries σ R`. -/
def multiMahlerTheta (r : σ →₀ ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  r.support.noncommProd (fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ r a)
    (fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (r a) (r b))

/-- At the zero multi-index, `ModularForm.multiMahlerTheta` is the identity linear map. -/
@[scoped simp] theorem multiMahlerTheta_zero :
    multiMahlerTheta (0 : σ →₀ ℕ) =
      (LinearMap.id : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R) := by
  simp only [multiMahlerTheta, Finsupp.support_zero, Finset.noncommProd_empty]
  rfl

/-- On `Finsupp.single a k`, `ModularForm.multiMahlerTheta` is `(mvMahlerTheta a) ^ k`. -/
theorem multiMahlerTheta_single (a : σ) (k : ℕ) :
    multiMahlerTheta (R := R) (Finsupp.single a k) =
      (mvMahlerTheta (R := R) a).toLinearMap ^ k := by
  classical
  exact (mvMahlerThetaFinset_subset Finsupp.support_single_subset
    fun _ _ hn ↦ Finsupp.notMem_support_iff.mp hn).trans
      ((Finset.noncommProd_singleton a _).trans (by simp))

/-- Semigroup addition law $\theta^{r + s} = \theta^r \circ \theta^s$. -/
theorem multiMahlerTheta_add (r s : σ →₀ ℕ) :
    multiMahlerTheta (R := R) (r + s) =
      (multiMahlerTheta (R := R) r).comp (multiMahlerTheta (R := R) s) := by
  classical
  let u : Finset σ := r.support ∪ s.support
  change mvMahlerThetaFinset (r + s).support (fun x ↦ (r + s) x) =
    (mvMahlerThetaFinset r.support fun x ↦ r x).comp (mvMahlerThetaFinset s.support fun x ↦ s x)
  rw [mvMahlerThetaFinset_subset (s := u) Finsupp.support_add
        (fun _ _ hn ↦ Finsupp.notMem_support_iff.mp hn),
    mvMahlerThetaFinset_subset (s := u) Finset.subset_union_left
      (fun _ _ hn ↦ Finsupp.notMem_support_iff.mp hn),
    mvMahlerThetaFinset_subset (s := u) Finset.subset_union_right
      (fun _ _ hn ↦ Finsupp.notMem_support_iff.mp hn)]
  have hgf : (u : Set σ).Pairwise fun x y ↦
      Commute ((mvMahlerTheta (R := R) x).toLinearMap ^ s x)
        ((mvMahlerTheta (R := R) y).toLinearMap ^ r y) :=
    fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (s a) (r b)
  have hcongr : mvMahlerThetaFinset (R := R) u (fun x ↦ (r + s) x) =
      u.noncommProd
        (((fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ r a) *
          (fun a ↦ (mvMahlerTheta (R := R) a).toLinearMap ^ s a)))
        (Finset.noncommProd_mul_distrib_aux
          (fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (r a) (r b))
          (fun a _ b _ _ ↦ (commute_mvMahlerTheta_toLinearMap a b).pow_pow (s a) (s b)) hgf) :=
    Finset.noncommProd_congr rfl (fun a _ ↦ by simp [pow_add]) _
  exact (hcongr.trans (Finset.noncommProd_mul_distrib _ _ _ _ hgf)).trans rfl

/-- Pointwise addition law $\theta^{r + s} f = \theta^r(\theta^s f)$. -/
theorem multiMahlerTheta_add_apply (r s : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    multiMahlerTheta (r + s) f = multiMahlerTheta r (multiMahlerTheta s f) := by
  rw [multiMahlerTheta_add, LinearMap.comp_apply]

/-- Multi-index Mahler operators commute: $\theta^r(\theta^s f) = \theta^s(\theta^r f)$. -/
theorem multiMahlerTheta_comm (r s : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    multiMahlerTheta r (multiMahlerTheta s f) = multiMahlerTheta s (multiMahlerTheta r f) := by
  rw [← multiMahlerTheta_add_apply, add_comm, multiMahlerTheta_add_apply]

/-- `ModularForm.mvMahlerTheta` commutes with `MvPowerSeries.map φ`. -/
theorem map_mvMahlerTheta (φ : R →+* S) (a : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map φ (mvMahlerTheta a f) = mvMahlerTheta a (MvPowerSeries.map φ f) := by
  ext n
  rw [MvPowerSeries.coeff_map, coeff_mvMahlerTheta, coeff_mvMahlerTheta]
  simp

/-- `ModularForm.multiMahlerTheta` commutes with `MvPowerSeries.map φ` for any `φ : R →+* S`. -/
theorem map_multiMahlerTheta (φ : R →+* S) (r : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map φ (multiMahlerTheta r f) = multiMahlerTheta r (MvPowerSeries.map φ f) := by
  classical
  induction r using Finsupp.induction_linear generalizing f with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ => rw [multiMahlerTheta_add_apply, multiMahlerTheta_add_apply, ih₁, ih₂]
  | single a k =>
    rw [multiMahlerTheta_single, multiMahlerTheta_single]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (map_mvMahlerTheta φ a _).trans (congrArg (mvMahlerTheta a) ih)

/-- `ModularForm.mahlerTheta` commutes with `PowerSeries.map φ`. -/
theorem map_mahlerTheta (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (mahlerTheta f) = mahlerTheta (PowerSeries.map φ f) :=
  map_mvMahlerTheta φ () f

/-- `ModularForm.iteratedMahlerTheta` commutes with `PowerSeries.map φ`. -/
theorem map_iteratedMahlerTheta (φ : R →+* S) (k : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (iteratedMahlerTheta k f) =
      iteratedMahlerTheta k (PowerSeries.map φ f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedMahlerTheta_succ, iteratedMahlerTheta_succ, map_mahlerTheta, ih]

/-- Ideal stability of multi-index Taylor coefficients under `ModularForm.mvMahlerTheta`. -/
theorem coeff_mvMahlerTheta_mem_ideal {I : Ideal R} {f : MvPowerSeries σ R}
    (hf : ∀ n, MvPowerSeries.coeff n f ∈ I) (a : σ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (mvMahlerTheta a f) ∈ I := by
  rw [coeff_mvMahlerTheta]
  exact I.add_mem (I.mul_mem_left _ (hf (n + Finsupp.single a 1))) (I.mul_mem_left _ (hf n))

/-- Ideal stability of multi-index Taylor coefficients under `ModularForm.multiMahlerTheta`. -/
theorem coeff_multiMahlerTheta_mem_ideal {I : Ideal R} {f : MvPowerSeries σ R}
    (hf : ∀ n, MvPowerSeries.coeff n f ∈ I) (r n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (multiMahlerTheta r f) ∈ I := by
  classical
  induction r using Finsupp.induction_linear generalizing f n with
  | zero => simpa using hf n
  | add r₁ r₂ ih₁ ih₂ => exact multiMahlerTheta_add_apply r₁ r₂ f ▸ ih₁ (fun m ↦ ih₂ hf m) n
  | single a k =>
    rw [multiMahlerTheta_single]
    induction k generalizing n with
    | zero => exact hf n
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact coeff_mvMahlerTheta_mem_ideal ih a n

/-- Ideal stability of Taylor coefficients under `ModularForm.iteratedMahlerTheta`. -/
theorem coeff_iteratedMahlerTheta_mem_ideal {I : Ideal R} {f : PowerSeries R}
    (hf : ∀ n, PowerSeries.coeff n f ∈ I) (k n : ℕ) :
    PowerSeries.coeff n (iteratedMahlerTheta k f) ∈ I := by
  induction k generalizing n with
  | zero => exact hf n
  | succ k ih =>
    rw [iteratedMahlerTheta_succ, coeff_mahlerTheta]
    exact I.add_mem (I.mul_mem_left _ (ih (n + 1))) (I.mul_mem_left _ (ih n))

/-- Quotient descent of `ModularForm.multiMahlerTheta` along `Ideal.Quotient.mk I`. -/
theorem quotient_mk_multiMahlerTheta (I : Ideal R) (r : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map (Ideal.Quotient.mk I) (multiMahlerTheta r f) =
      multiMahlerTheta r (MvPowerSeries.map (Ideal.Quotient.mk I) f) :=
  map_multiMahlerTheta (Ideal.Quotient.mk I) r f

/-- Stability of `I.map MvPowerSeries.C` under `ModularForm.multiMahlerTheta` when `I.FG`. -/
theorem multiMahlerTheta_mem_map_C_of_fg {I : Ideal R} (hI : I.FG) {f : MvPowerSeries σ R}
    (hf : f ∈ I.map MvPowerSeries.C) (r : σ →₀ ℕ) :
    multiMahlerTheta r f ∈ I.map MvPowerSeries.C :=
  (MvPowerSeries.mem_map_C_iff_of_fg hI).mpr
    (coeff_multiMahlerTheta_mem_ideal ((MvPowerSeries.mem_map_C_iff_of_fg hI).mp hf) r)

/-- Stability of principal scalar ideals under `ModularForm.multiMahlerTheta`. -/
theorem multiMahlerTheta_mem_span_C (c : R) {f : MvPowerSeries σ R}
    (hf : f ∈ Ideal.span {MvPowerSeries.C c}) (r : σ →₀ ℕ) :
    multiMahlerTheta r f ∈ Ideal.span {MvPowerSeries.C c} := by
  have hmap : Ideal.map (MvPowerSeries.C (σ := σ)) (Ideal.span {c}) =
      Ideal.span {MvPowerSeries.C c} := by rw [Ideal.map_span, Set.image_singleton]
  rw [← hmap] at hf ⊢
  exact multiMahlerTheta_mem_map_C_of_fg (Submodule.fg_span_singleton c) hf r


private theorem support_single_add_eq [DecidableEq σ] {a : σ} {k : ℕ} {r : σ →₀ ℕ}
    (ha : a ∉ r.support) (hk : k ≠ 0) :
    (Finsupp.single a k + r).support = insert a r.support := by
  rw [Finsupp.support_single_add ha hk, Finset.cons_eq_insert]

private theorem derivation_pow_mul {A : Type*} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (k : ℕ) (f g : A) :
    (D.toLinearMap ^ k) (f * g) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) • ((D.toLinearMap ^ j) f * (D.toLinearMap ^ (k - j)) g) := by
  let p (a b : ℕ) : A := (D.toLinearMap ^ a) f * (D.toLinearMap ^ b) g
  change (D.toLinearMap ^ k) (f * g) = ∑ j ∈ Finset.range (k + 1), (k.choose j) • p j (k - j)
  induction k with
  | zero => simp [p]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hstep : ∑ j ∈ Finset.range (k + 1), D.toLinearMap ((k.choose j) • p j (k - j)) =
        (∑ j ∈ Finset.range (k + 1), (k.choose j) • p (j + 1) (k - j)) +
          ∑ j ∈ Finset.range (k + 1), (k.choose j) • p j (k - j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [p]
      rw [LinearMap.map_smul_of_tower, Derivation.coeFn_coe, D.leibniz, smul_eq_mul, smul_eq_mul,
        smul_add, add_comm]
      congr 2
      · simp [mul_comm, pow_succ', mul_apply_eq_comp]
      · simp [pow_succ', mul_apply_eq_comp]
    rw [hstep, Finset.sum_range_succ (fun j ↦ (k.choose j) • p (j + 1) (k - j)) k,
      Finset.sum_range_succ' (fun j ↦ (k.choose j) • p j (k - j + 1)) k,
      Finset.sum_range_succ' (fun j ↦ ((k + 1).choose j) • p j (k + 1 - j)) (k + 1),
      Finset.sum_range_succ (fun j ↦ ((k + 1).choose (j + 1)) • p (j + 1) (k + 1 - (j + 1))) k]
    simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, one_smul]
    have hmid : (∑ j ∈ Finset.range k, (k.choose j) • p (j + 1) (k - j)) +
          ∑ j ∈ Finset.range k, (k.choose (j + 1)) • p (j + 1) (k - (j + 1) + 1) =
        ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1)) • p (j + 1) (k - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
      rw [show k - (j + 1) + 1 = k - j by omega, ← add_smul, Nat.choose_succ_succ]
    rw [← hmid]
    abel

/-- Univariate Leibniz rule for `ModularForm.iteratedMahlerTheta`. -/
theorem iteratedMahlerTheta_mul (k : ℕ) (f g : PowerSeries R) :
    iteratedMahlerTheta k (f * g) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j) • (iteratedMahlerTheta j f * iteratedMahlerTheta (k - j) g) :=
  derivation_pow_mul (mahlerTheta (R := R)) k f g

private theorem sum_Iic_single_add [DecidableEq σ] {M : Type*} [AddCommMonoid M]
    {a : σ} {k : ℕ} {r : σ →₀ ℕ} (ha : a ∉ r.support) (F : (σ →₀ ℕ) → M) :
    ∑ j ∈ Finset.Iic (Finsupp.single a k + r), F j =
      ∑ l ∈ Finset.range (k + 1), ∑ j' ∈ Finset.Iic r, F (Finsupp.single a l + j') := by
  have hra : r a = 0 := Finsupp.notMem_support_iff.mp ha
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p ↦ Finsupp.single a p.1 + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Iic] at hp
    exact Finset.mem_Iic.mpr
      (add_le_add (Finsupp.single_le_single.mpr (Nat.lt_succ_iff.mp hp.1)) hp.2)
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
    have hp₂' := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
    have hj₁a : p₁.2 a = 0 := Nat.eq_zero_of_le_zero (((Finset.mem_Iic.mp hp₁') a).trans_eq hra)
    have hj₂a : p₂.2 a = 0 := Nat.eq_zero_of_le_zero (((Finset.mem_Iic.mp hp₂') a).trans_eq hra)
    have hl : p₁.1 = p₂.1 := by simpa [hj₁a, hj₂a] using congr($heq a)
    dsimp only at heq
    rw [hl] at heq
    exact Prod.ext hl (add_left_cancel heq)
  · intro m hm
    have hm' := Finset.mem_Iic.mp (Finset.mem_coe.mp hm)
    refine ⟨(m a, m.erase a), Finset.mem_coe.mpr ?_, Finsupp.single_add_erase a m⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Iic]
    refine ⟨Nat.lt_succ_of_le (by simpa [hra] using hm' a), fun b ↦ ?_⟩
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simpa [Finsupp.erase_ne hb, hb] using hm' b

/-- Multi-index Leibniz rule for `ModularForm.multiMahlerTheta`. -/
theorem multiMahlerTheta_mul [DecidableEq σ] (r : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    multiMahlerTheta r (f * g) =
      ∑ j ∈ Finset.Iic r,
        (∏ a ∈ r.support, (r a).choose (j a)) •
          (multiMahlerTheta j f * multiMahlerTheta (r - j) g) := by
  induction r using Finsupp.induction with
  | zero => simp
  | single_add a k r ha hk ih =>
    have hra : r a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [multiMahlerTheta_add_apply, ih, map_sum, multiMahlerTheta_single, sum_Iic_single_add ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hj'a : j' a = 0 := Nat.eq_zero_of_le_zero (((Finset.mem_Iic.mp hj') a).trans_eq hra)
    rw [LinearMap.map_smul_of_tower, derivation_pow_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsub : Finsupp.single a k + r - (Finsupp.single a l + j') =
        Finsupp.single a (k - l) + (r - j') := by
      ext b
      rcases eq_or_ne b a with rfl | hb
      · simp [hra, hj'a]
      · simp [hb]
    rw [smul_smul, mul_comm _ (k.choose l), hsub, multiMahlerTheta_add_apply,
      multiMahlerTheta_add_apply, multiMahlerTheta_single, multiMahlerTheta_single]
    refine congrArg (· • _) ?_
    rw [support_single_add_eq ha hk, Finset.prod_insert ha]
    exact congrArg₂ (· * ·) (by simp [hra, hj'a])
      (Finset.prod_congr rfl fun b hb ↦ by simp [show b ≠ a from fun h ↦ ha (h ▸ hb)])

end Operators

section HasseAndMahler

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- Univariate Hasse–Schmidt divided-power derivative $D^{(j)}$ on `PowerSeries R`. -/
def powerSeriesHasseDeriv (j : ℕ) : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun m ↦ ((m + j).choose j : R) * PowerSeries.coeff (m + j) f
  map_add' _ _ := PowerSeries.ext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := PowerSeries.ext fun _ ↦ by simp [mul_left_comm]

/-- Taylor coefficient formula for `ModularForm.powerSeriesHasseDeriv`. -/
@[scoped simp] theorem coeff_powerSeriesHasseDeriv (j m : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff m (powerSeriesHasseDeriv j f) =
      ((m + j).choose j : R) * PowerSeries.coeff (m + j) f := by simp [powerSeriesHasseDeriv]

/-- At order $0$, `ModularForm.powerSeriesHasseDeriv` is the identity map. -/
@[scoped simp] theorem powerSeriesHasseDeriv_zero (f : PowerSeries R) :
    powerSeriesHasseDeriv 0 f = f := PowerSeries.ext fun _ ↦ by simp

/-- Constant coefficient $\mathrm{constantCoeff}(D^{(j)} f) = \mathrm{coeff}_j(f)$. -/
theorem constantCoeff_powerSeriesHasseDeriv (j : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (powerSeriesHasseDeriv j f) = PowerSeries.coeff j f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesHasseDeriv, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul]

/-- Relation $j!\,D^{(j)} f = \frac{d^j f}{dX^j}$ with iterated formal differentiation. -/
theorem factorial_smul_powerSeriesHasseDeriv (j : ℕ) (f : PowerSeries R) :
    j.factorial • powerSeriesHasseDeriv j f = (PowerSeries.derivative (R := R))^[j] f := by
  ext m
  rw [PowerSeries.coeff_iterate_derivative, map_nsmul, coeff_powerSeriesHasseDeriv, nsmul_eq_mul,
    ← mul_assoc]
  have hnat : j.factorial * (m + j).choose j = (m + 1).ascFactorial j :=
    Nat.mul_left_cancel m.factorial_pos <|
      (by ring : m.factorial * (j.factorial * (m + j).choose j) =
          (m + j).choose j * m.factorial * j.factorial).trans
        ((Nat.add_choose_mul_factorial_mul_factorial m j).trans
          (Nat.factorial_mul_ascFactorial m j).symm)
  exact congrArg (· * PowerSeries.coeff (m + j) f) (by simpa using congrArg (Nat.cast : ℕ → R) hnat)

/-- `ModularForm.powerSeriesHasseDeriv` commutes with `PowerSeries.map φ`. -/
theorem map_powerSeriesHasseDeriv (φ : R →+* S) (j : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (powerSeriesHasseDeriv j f) =
      powerSeriesHasseDeriv j (PowerSeries.map φ f) := PowerSeries.ext fun _ ↦ by simp

private theorem choose_succ_mul_succ_eq (m j : ℕ) :
    (m + 1) * (m + 1 + j).choose j = (j + 1) * (m + (j + 1)).choose (j + 1) := by
  apply Nat.mul_right_cancel (Nat.mul_pos m.factorial_pos j.factorial_pos)
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (m + 1) j
  have h2 := Nat.add_choose_mul_factorial_mul_factorial m (j + 1)
  rw [show m + 1 + j = m + (j + 1) by omega] at h1 ⊢
  calc (m + 1) * (m + (j + 1)).choose j * (m.factorial * j.factorial)
    _ = (m + (j + 1)).choose j * (m + 1).factorial * j.factorial := by
        rw [Nat.factorial_succ]
        ring
    _ = (j + 1) * (m + (j + 1)).choose (j + 1) * (m.factorial * j.factorial) := by
        rw [h1, ← h2, Nat.factorial_succ]
        ring

/-- Multi-index Hasse–Schmidt divided-power derivative $D^{(j)}$ on `MvPowerSeries σ R`. -/
def mvHasseDeriv (j : σ →₀ ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f m := (∏ a ∈ j.support, ((m a + j a).choose (j a) : R)) * MvPowerSeries.coeff (m + j) f
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' c _ := funext fun _ ↦ mul_left_comm _ c _

/-- Multi-index Taylor coefficient formula for `ModularForm.mvHasseDeriv`. -/
@[scoped simp] theorem coeff_mvHasseDeriv (j m : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.coeff m (mvHasseDeriv j f) =
      (∏ a ∈ j.support, ((m a + j a).choose (j a) : R)) * MvPowerSeries.coeff (m + j) f := rfl

/-- At the zero multi-index, `ModularForm.mvHasseDeriv` is the identity map. -/
@[scoped simp] theorem mvHasseDeriv_zero (f : MvPowerSeries σ R) :
    mvHasseDeriv (0 : σ →₀ ℕ) f = f := MvPowerSeries.ext fun _ ↦ by simp

/-- Constant coefficient $\mathrm{constantCoeff}(D^{(j)} f) = \mathrm{coeff}_j(f)$. -/
theorem constantCoeff_mvHasseDeriv (j : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (mvHasseDeriv j f) = MvPowerSeries.coeff j f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvHasseDeriv, zero_add,
    Finset.prod_eq_one fun _ _ ↦ by simp, one_mul]

/-- `ModularForm.mvHasseDeriv` commutes with `MvPowerSeries.map φ`. -/
theorem map_mvHasseDeriv (φ : R →+* S) (j : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map φ (mvHasseDeriv j f) = mvHasseDeriv j (MvPowerSeries.map φ f) :=
  MvPowerSeries.ext fun _ ↦ by simp

/-- Coordinate partial-derivative step for `ModularForm.mvHasseDeriv`. -/
theorem pderiv_mvHasseDeriv_single (a : σ) (l : ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.pderiv a (mvHasseDeriv (Finsupp.single a l) f) =
      (l + 1) • mvHasseDeriv (Finsupp.single a (l + 1)) f := by
  classical
  ext m
  rw [MvPowerSeries.coeff_pderiv, map_nsmul, coeff_mvHasseDeriv, coeff_mvHasseDeriv, nsmul_eq_mul]
  have hprod1 : (∏ b ∈ (Finsupp.single a l).support,
        ((((m + Finsupp.single a 1 : σ →₀ ℕ) b) + Finsupp.single a l b).choose
          (Finsupp.single a l b) : R)) = ((m a + 1 + l).choose l : R) := by
    cases l with
    | zero => simp
    | succ l' =>
      rw [Finsupp.support_single a (Nat.succ_ne_zero l'), Finset.prod_singleton]
      simp
  have hprod2 : (∏ b ∈ (Finsupp.single a (l + 1)).support,
        ((m b + Finsupp.single a (l + 1) b).choose (Finsupp.single a (l + 1) b) : R)) =
      ((m a + (l + 1)).choose (l + 1) : R) := by
    rw [Finsupp.support_single a (Nat.succ_ne_zero l), Finset.prod_singleton]
    simp
  have hnat : ((m a + 1 : ℕ) : R) * ((m a + 1 + l).choose l : R) =
      ((l + 1 : ℕ) : R) * ((m a + (l + 1)).choose (l + 1) : R) := by
    simpa using congrArg (Nat.cast : ℕ → R) (choose_succ_mul_succ_eq (m a) l)
  rw [hprod1, hprod2, add_assoc m, ← Finsupp.single_add, add_comm 1 l,
    show ((m a + 1 + l).choose l : R) * MvPowerSeries.coeff (m + Finsupp.single a (l + 1)) f *
      (m a + 1) = (((m a + 1 : ℕ) : R) * ((m a + 1 + l).choose l : R)) *
        MvPowerSeries.coeff (m + Finsupp.single a (l + 1)) f by push_cast
                                                                ring, hnat, mul_assoc]

private theorem powerSeriesHasseDeriv_eq_mvHasseDeriv_unit (j : ℕ) (f : PowerSeries R) :
    powerSeriesHasseDeriv j f = mvHasseDeriv (Finsupp.single () j) f := by
  ext m
  rw [coeff_powerSeriesHasseDeriv, PowerSeries.coeff, PowerSeries.coeff, coeff_mvHasseDeriv,
    ← Finsupp.single_add]
  cases j with
  | zero => simp
  | succ j' =>
    rw [Finsupp.support_single () (Nat.succ_ne_zero j'), Finset.prod_singleton]
    simp

/-- Denominator-free step identity $\frac{d}{dX}(D^{(j)} f) = (j + 1)\,D^{(j + 1)} f$. -/
theorem derivative_powerSeriesHasseDeriv (j : ℕ) (f : PowerSeries R) :
    PowerSeries.derivative (powerSeriesHasseDeriv j f) =
      (j + 1) • powerSeriesHasseDeriv (j + 1) f := by
  simpa [PowerSeries.derivative, powerSeriesHasseDeriv_eq_mvHasseDeriv_unit] using
    pderiv_mvHasseDeriv_single () j f

/-- Action of `ModularForm.mahlerTheta` on $(1 + X)^j\,D^{(j)} f$. -/
theorem mahlerTheta_one_add_X_pow_mul_hasseDeriv (j : ℕ) (f : PowerSeries R) :
    mahlerTheta ((1 + PowerSeries.X : PowerSeries R) ^ j * powerSeriesHasseDeriv j f) =
      j • ((1 + PowerSeries.X : PowerSeries R) ^ j * powerSeriesHasseDeriv j f) +
        (j + 1) • ((1 + PowerSeries.X : PowerSeries R) ^ (j + 1) *
          powerSeriesHasseDeriv (j + 1) f) := by
  rw [mahlerTheta.leibniz, smul_eq_mul, smul_eq_mul, mahlerTheta_one_add_X_pow,
    mahlerTheta_apply (powerSeriesHasseDeriv j f), derivative_powerSeriesHasseDeriv,
    Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul, pow_succ]
  push_cast
  ring

/-- Disjoint-support composition $D^{(j_1)}(D^{(j_2)} f) = D^{(j_1 + j_2)} f$. -/
theorem mvHasseDeriv_comp_of_disjoint {j₁ j₂ : σ →₀ ℕ}
    (hdisj : Disjoint j₁.support j₂.support) (f : MvPowerSeries σ R) :
    mvHasseDeriv j₁ (mvHasseDeriv j₂ f) = mvHasseDeriv (j₁ + j₂) f := by
  classical
  ext m
  rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, coeff_mvHasseDeriv, add_assoc]
  have hsupp : (j₁ + j₂).support = j₁.support ∪ j₂.support := by
    ext b
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
    refine ⟨fun h ↦ by
      by_contra hnot
      push Not at hnot
      exact h (by omega), fun h ↦ ?_⟩
    rcases h with h₁ | h₂
    · have := Finsupp.notMem_support_iff.mp
        (Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr h₁))
      omega
    · have := Finsupp.notMem_support_iff.mp
        (Finset.disjoint_right.mp hdisj (Finsupp.mem_support_iff.mpr h₂))
      omega
  rw [hsupp, Finset.prod_union hdisj, ← mul_assoc]
  exact congrArg (· * _) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun b hb ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hb)])
    (Finset.prod_congr rfl fun b hb ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hb)]))

/-- Univariate Mahler binomial character $q^n = (1 + X)^n \in R[\![X]\!]$. -/
def mahlerBinomialChar (n : ℕ) : PowerSeries R := (1 + PowerSeries.X) ^ n

/-- At exponent $0$, `ModularForm.mahlerBinomialChar` is $1$. -/
@[scoped simp] theorem mahlerBinomialChar_zero : mahlerBinomialChar (R := R) 0 = 1 := rfl

/-- Multiplicativity $(1 + X)^{m + n} = (1 + X)^m (1 + X)^n$. -/
theorem mahlerBinomialChar_add (m n : ℕ) :
    mahlerBinomialChar (R := R) (m + n) = mahlerBinomialChar m * mahlerBinomialChar n :=
  pow_add _ m n

/-- Identification with `PowerSeries.binomialSeries R (n : ℤ)`. -/
theorem mahlerBinomialChar_eq_binomialSeries (n : ℕ) :
    mahlerBinomialChar (R := R) n = PowerSeries.binomialSeries R (n : ℤ) := by
  simp [mahlerBinomialChar]

/-- Exact binomial Taylor coefficient formula $\mathrm{coeff}_m((1 + X)^n) = \binom{n}{m}$. -/
theorem coeff_mahlerBinomialChar (n m : ℕ) :
    PowerSeries.coeff m (mahlerBinomialChar (R := R) n) = (n.choose m : R) := by
  rw [show mahlerBinomialChar (R := R) n =
      ((((1 : Polynomial R) + Polynomial.X) ^ n : Polynomial R) : PowerSeries R) by
    simp [mahlerBinomialChar], Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Constant coefficient $\mathrm{constantCoeff}((1 + X)^n) = 1$. -/
@[scoped simp] theorem constantCoeff_mahlerBinomialChar (n : ℕ) :
    PowerSeries.constantCoeff (mahlerBinomialChar (R := R) n) = 1 := by simp [mahlerBinomialChar]

/-- Eigenfunction action $\theta^k((1 + X)^n) = n^k\,(1 + X)^n$. -/
theorem iteratedMahlerTheta_mahlerBinomialChar (k n : ℕ) :
    iteratedMahlerTheta k (mahlerBinomialChar (R := R) n) =
      ((n : R) ^ k) • mahlerBinomialChar n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedMahlerTheta_succ, ih, Derivation.map_smul, mahlerBinomialChar,
      mahlerTheta_one_add_X_pow, smul_smul, ← pow_succ]

/-- Multivariable Mahler character $(1 + X)^n = \prod_{a \in \mathrm{supp}(n)} (1 + X_a)^{n_a}$. -/
def mvMahlerChar (n : σ →₀ ℕ) : MvPowerSeries σ R :=
  ∏ a ∈ n.support, (1 + MvPowerSeries.X a) ^ (n a)

/-- At exponent $0$, `ModularForm.mvMahlerChar` is $1$. -/
@[scoped simp] theorem mvMahlerChar_zero : mvMahlerChar (0 : σ →₀ ℕ) = (1 : MvPowerSeries σ R) := by
  simp [mvMahlerChar]

/-- On `Finsupp.single a k`, `ModularForm.mvMahlerChar` is `(1 + X a) ^ k`. -/
theorem mvMahlerChar_single (a : σ) (k : ℕ) :
    mvMahlerChar (R := R) (Finsupp.single a k) = (1 + MvPowerSeries.X a) ^ k := by
  cases k with
  | zero => simp [mvMahlerChar]
  | succ k' =>
    rw [mvMahlerChar, Finsupp.support_single a (Nat.succ_ne_zero k'), Finset.prod_singleton,
      Finsupp.single_eq_same]

/-- Multiplicativity $(1 + X)^{m + n} = (1 + X)^m (1 + X)^n$ of `ModularForm.mvMahlerChar`. -/
theorem mvMahlerChar_add (m n : σ →₀ ℕ) :
    mvMahlerChar (R := R) (m + n) = mvMahlerChar m * mvMahlerChar n := by
  classical
  let u : Finset σ := m.support ∪ n.support
  have hsub {v : σ →₀ ℕ} (hv : v.support ⊆ u) :
      mvMahlerChar (R := R) v = ∏ a ∈ u, (1 + MvPowerSeries.X a) ^ (v a) :=
    Finset.prod_subset hv fun _ _ ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, pow_zero]
  rw [hsub Finset.subset_union_left, hsub Finset.subset_union_right, hsub Finsupp.support_add,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [Finsupp.add_apply, pow_add]

/-- Constant coefficient $\mathrm{constantCoeff}((1 + X)^n) = 1$ of `ModularForm.mvMahlerChar`. -/
@[scoped simp] theorem constantCoeff_mvMahlerChar (n : σ →₀ ℕ) :
    MvPowerSeries.constantCoeff (mvMahlerChar (R := R) n) = 1 := by
  rw [mvMahlerChar, map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- `ModularForm.mvMahlerChar` commutes with `MvPowerSeries.map φ`. -/
theorem map_mvMahlerChar (φ : R →+* S) (n : σ →₀ ℕ) :
    MvPowerSeries.map φ (mvMahlerChar n) = mvMahlerChar n := by simp [mvMahlerChar]

/-- Exact binomial Taylor coefficient formula for `ModularForm.mvMahlerChar` (Katz 1978, §2.6):
$\mathrm{coeff}_m((1 + X)^n) = \prod_{a \in \mathrm{supp}(m) \cup \mathrm{supp}(n)}
\binom{n_a}{m_a}$, proving integrality of all Serre–Tate Taylor coefficients of $q^n$. -/
theorem coeff_mvMahlerChar [DecidableEq σ] (n m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (mvMahlerChar (R := R) n) =
      ∏ a ∈ m.support ∪ n.support, ((n a).choose (m a) : R) := by
  induction n using Finsupp.induction generalizing m with
  | zero =>
    rw [mvMahlerChar_zero, Finsupp.support_zero, Finset.union_empty, MvPowerSeries.coeff_one]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ite_eq_right hm]
      obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hm
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      exact (Finset.prod_eq_zero ha
        (by rw [Finsupp.coe_zero, Pi.zero_apply, ht, Nat.choose_zero_succ, Nat.cast_zero])).symm
  | single_add b k n hb hk ih =>
    have hnb : n b = 0 := Finsupp.notMem_support_iff.mp hb
    have hexp : (1 + MvPowerSeries.X b : MvPowerSeries σ R) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          MvPowerSeries.monomial (Finsupp.single b i) (k.choose i : R) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, MvPowerSeries.X_pow_eq, ← map_natCast (MvPowerSeries.C (σ := σ)),
        ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
        add_zero, one_mul]
    rw [mvMahlerChar_add, mvMahlerChar_single, hexp, Finset.sum_mul, map_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        MvPowerSeries.coeff m
          (MvPowerSeries.monomial (Finsupp.single b i) (k.choose i : R) * mvMahlerChar n) =
        if i = m b then (k.choose (m b) : R) * MvPowerSeries.coeff (m.erase b) (mvMahlerChar n)
        else 0 := fun i _ ↦ by
      rw [MvPowerSeries.coeff_monomial_mul]
      rcases eq_or_ne i (m b) with rfl | hi
      · have hle : Finsupp.single b (m b) ≤ m := fun c ↦ by
          rcases eq_or_ne c b with rfl | hc
          · simp
          · simp [hc]
        have hsub : m - Finsupp.single b (m b) = m.erase b := by
          ext c
          rcases eq_or_ne c b with rfl | hc
          · simp
          · simp [Finsupp.erase_ne hc, hc]
        rw [ite_eq_left hle, ite_eq_left rfl, hsub]
      · rw [ite_eq_right hi]
        by_cases hle : Finsupp.single b i ≤ m
        · rw [ite_eq_left hle, ih (m - Finsupp.single b i)]
          have hmbi : ((m - Finsupp.single b i : σ →₀ ℕ) b) ≠ 0 := by
            have hleb : i ≤ m b := by simpa using hle b
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hmbi
          rw [Finset.prod_eq_zero (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hmbi))
            (by rw [hnb, ht, Nat.choose_zero_succ, Nat.cast_zero]), mul_zero]
        · rw [ite_eq_right hle]
    have hsupp_union : m.support ∪ (Finsupp.single b k + n).support =
        insert b ((m.erase b).support ∪ n.support) := by
      ext c
      by_cases hcb : c = b
      · simp [hcb, hnb, hk]
      · simp [hcb]
    have hb_notMem : b ∉ (m.erase b).support ∪ n.support := by simp [hb]
    have hprod_eq : ∏ a ∈ (m.erase b).support ∪ n.support,
          (((Finsupp.single b k + n) a).choose (m a) : R) =
        ∏ a ∈ (m.erase b).support ∪ n.support, ((n a).choose ((m.erase b) a) : R) :=
      Finset.prod_congr rfl fun a ha ↦ by
        have hab : a ≠ b := fun h ↦ hb_notMem (h ▸ ha)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hab, zero_add, Finsupp.erase_ne hab]
    rw [Finset.sum_congr rfl hterm, hsupp_union, Finset.prod_insert hb_notMem, hprod_eq,
      Finsupp.add_apply, Finsupp.single_eq_same, hnb, add_zero]
    by_cases hmb : m b < k + 1
    · rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (m b), ite_eq_left (Finset.mem_range.mpr hmb),
        ih (m.erase b)]
    · rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Nat.ne_of_lt (lt_of_lt_of_le
          (Finset.mem_range.mp hx) (not_lt.mp hmb))),
        Nat.choose_eq_zero_of_lt (by omega : k < m b), Nat.cast_zero, zero_mul]

private theorem mvMahlerTheta_prod_kill {s : Finset σ} (a : σ) (g : σ → MvPowerSeries σ R)
    (hkill : ∀ b ∈ s, mvMahlerTheta a (g b) = 0) :
    mvMahlerTheta a (∏ b ∈ s, g b) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.prod_insert hbs, (mvMahlerTheta a).leibniz,
      hkill b (Finset.mem_insert_self b s), ih fun c hc ↦ hkill c (Finset.mem_insert_of_mem hc),
      smul_zero, smul_zero, add_zero]

/-- Eigenfunction action $\theta_a((1 + X)^n) = n_a\,(1 + X)^n$ on `ModularForm.mvMahlerChar`. -/
theorem mvMahlerTheta_mvMahlerChar (a : σ) (n : σ →₀ ℕ) :
    mvMahlerTheta a (mvMahlerChar (R := R) n) = (n a : R) • mvMahlerChar n := by
  classical
  by_cases ha : a ∈ n.support
  · rw [mvMahlerChar, ← Finset.mul_prod_erase n.support _ ha, (mvMahlerTheta a).leibniz,
      mvMahlerTheta_prod_kill a _ fun b hb ↦
        mvMahlerTheta_one_add_X_pow_of_ne (Finset.ne_of_mem_erase hb) (n b),
      smul_zero, zero_add, mvMahlerTheta_one_add_X_pow_self, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def]
    ring
  · rw [Finsupp.notMem_support_iff.mp ha, Nat.cast_zero, zero_smul, mvMahlerChar]
    exact mvMahlerTheta_prod_kill a _ fun b hb ↦
      mvMahlerTheta_one_add_X_pow_of_ne (fun h : b = a ↦ ha (h ▸ hb)) (n b)

private theorem mvMahlerTheta_pow_mvMahlerChar (a : σ) (k : ℕ) (n : σ →₀ ℕ) :
    ((mvMahlerTheta (R := R) a).toLinearMap ^ k) (mvMahlerChar n) =
      ((n a : R) ^ k) • mvMahlerChar n := by
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ', mul_apply_eq_comp, ihm, LinearMap.map_smul, Derivation.coeFn_coe,
      mvMahlerTheta_mvMahlerChar, smul_smul, ← pow_succ]

/-- Multi-index eigenfunction law $\theta^r((1 + X)^n) = (\prod_{a} n_a^{r_a})\,(1 + X)^n$. -/
theorem multiMahlerTheta_mvMahlerChar (r n : σ →₀ ℕ) :
    multiMahlerTheta r (mvMahlerChar (R := R) n) =
      (∏ a ∈ r.support, (n a : R) ^ (r a)) • mvMahlerChar n := by
  classical
  induction r using Finsupp.induction with
  | zero => simp
  | single_add a k r ha hk ih =>
    have hra : r a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [multiMahlerTheta_add_apply, ih, LinearMap.map_smul, multiMahlerTheta_single,
      mvMahlerTheta_pow_mvMahlerChar, smul_smul, support_single_add_eq ha hk,
      Finset.prod_insert ha, mul_comm]
    exact congrArg (· • mvMahlerChar n) (congrArg₂ (· * ·) (by simp [hra])
      (Finset.prod_congr rfl fun b hb ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h : b = a ↦ ha (h ▸ hb)), zero_add]))

private theorem mvMahlerTheta_pow_coord_hasse (a : σ) (k : ℕ) (f : MvPowerSeries σ R) :
    ((mvMahlerTheta (R := R) a).toLinearMap ^ k) f =
      ∑ l ∈ Finset.range (k + 1),
        ((l.factorial * Nat.stirlingSecond k l : ℕ) : R) •
          ((1 + MvPowerSeries.X a) ^ l * mvHasseDeriv (Finsupp.single a l) f) := by
  let g (l : ℕ) : MvPowerSeries σ R :=
    (1 + MvPowerSeries.X a) ^ l * mvHasseDeriv (Finsupp.single a l) f
  change ((mvMahlerTheta (R := R) a).toLinearMap ^ k) f =
    ∑ l ∈ Finset.range (k + 1), ((l.factorial * Nat.stirlingSecond k l : ℕ) : R) • g l
  induction k with
  | zero => simp [g]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hstep :
        ∑ l ∈ Finset.range (k + 1),
          (mvMahlerTheta a).toLinearMap (((l.factorial * Nat.stirlingSecond k l : ℕ) : R) • g l) =
        (∑ l ∈ Finset.range (k + 1),
          ((l.factorial * (l * Nat.stirlingSecond k l) : ℕ) : R) • g l) +
          ∑ l ∈ Finset.range (k + 1),
            (((l + 1).factorial * Nat.stirlingSecond k l : ℕ) : R) • g (l + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [g]
      rw [LinearMap.map_smul, Derivation.coeFn_coe, (mvMahlerTheta a).leibniz, smul_eq_mul,
        smul_eq_mul, mvMahlerTheta_one_add_X_pow_self,
        mvMahlerTheta_apply a (mvHasseDeriv (Finsupp.single a l) f), pderiv_mvHasseDeriv_single]
      simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.factorial_succ, pow_succ]
      push_cast
      ring
    have hfirst_ext :
        ∑ l ∈ Finset.range (k + 1), ((l.factorial * (l * Nat.stirlingSecond k l) : ℕ) : R) • g l =
        ∑ l ∈ Finset.range (k + 1),
          (((l + 1).factorial * ((l + 1) * Nat.stirlingSecond k (l + 1)) : ℕ) : R) • g (l + 1) := by
      have htop : ∑ l ∈ Finset.range (k + 1 + 1),
            ((l.factorial * (l * Nat.stirlingSecond k l) : ℕ) : R) • g l =
          ∑ l ∈ Finset.range (k + 1),
            ((l.factorial * (l * Nat.stirlingSecond k l) : ℕ) : R) • g l := by
        rw [Finset.sum_range_succ _ (k + 1), Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp
      rw [← htop, Finset.sum_range_succ' _ (k + 1)]
      simp
    rw [hstep, hfirst_ext, Finset.sum_range_succ' (fun l ↦
        ((l.factorial * Nat.stirlingSecond (k + 1) l : ℕ) : R) • g l) (k + 1)]
    simp only [Nat.stirlingSecond_succ_zero, mul_zero, Nat.cast_zero, zero_smul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← add_smul, Nat.stirlingSecond_succ_succ]
    refine congrArg (· • g (l + 1)) (by push_cast
                                        ring)

/-- **Denominator-Free Univariate Stirling–Hasse Expansion**. -/
theorem iteratedMahlerTheta_eq_sum_stirlingSecond_hasseDeriv (k : ℕ) (f : PowerSeries R) :
    iteratedMahlerTheta k f =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial * Nat.stirlingSecond k j : ℕ) : R) •
          ((1 + PowerSeries.X) ^ j * powerSeriesHasseDeriv j f) := by
  simpa [iteratedMahlerTheta, mahlerTheta, mvMahlerTheta, PowerSeries.X, PowerSeries.derivative,
    powerSeriesHasseDeriv_eq_mvHasseDeriv_unit] using mvMahlerTheta_pow_coord_hasse () k f

/-- **CM-Origin ($X = 0$) Constant-Coefficient Formula** for `ModularForm.iteratedMahlerTheta`. -/
theorem constantCoeff_iteratedMahlerTheta (k : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (iteratedMahlerTheta k f) =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial * Nat.stirlingSecond k j : ℕ) : R) * PowerSeries.coeff j f := by
  rw [iteratedMahlerTheta_eq_sum_stirlingSecond_hasseDeriv, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [PowerSeries.constantCoeff_smul, constantCoeff_powerSeriesHasseDeriv]

private theorem mvMahlerTheta_pow_mvMahlerChar_mul_of_notMem {a : σ} {j : σ →₀ ℕ}
    (ha : a ∉ j.support) (k : ℕ) (g : MvPowerSeries σ R) :
    ((mvMahlerTheta (R := R) a).toLinearMap ^ k) (mvMahlerChar j * g) =
      mvMahlerChar j * ((mvMahlerTheta (R := R) a).toLinearMap ^ k) g := by
  have hja : j a = 0 := Finsupp.notMem_support_iff.mp ha
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    change mvMahlerTheta a (mvMahlerChar j * ((mvMahlerTheta a).toLinearMap ^ k) g) =
      mvMahlerChar j * mvMahlerTheta a (((mvMahlerTheta a).toLinearMap ^ k) g)
    rw [(mvMahlerTheta a).leibniz, mvMahlerTheta_mvMahlerChar, hja, Nat.cast_zero, zero_smul,
      smul_zero, add_zero, smul_eq_mul]

/-- **Denominator-Free Multi-Index Stirling–Hasse Expansion**. -/
theorem multiMahlerTheta_eq_sum_stirlingSecond_mvHasseDeriv [DecidableEq σ] (r : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    multiMahlerTheta r f =
      ∑ j ∈ Finset.Iic r,
        ((∏ a ∈ r.support, (j a).factorial * Nat.stirlingSecond (r a) (j a) : ℕ) : R) •
          (mvMahlerChar j * mvHasseDeriv j f) := by
  induction r using Finsupp.induction with
  | zero => simp
  | single_add a k r ha hk ih =>
    have hra : r a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [multiMahlerTheta_add_apply, ih, map_sum, multiMahlerTheta_single, sum_Iic_single_add ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hj'a : j' a = 0 := Nat.eq_zero_of_le_zero (((Finset.mem_Iic.mp hj') a).trans_eq hra)
    have haj' : a ∉ j'.support := Finsupp.notMem_support_iff.mpr hj'a
    rw [LinearMap.map_smul, mvMahlerTheta_pow_mvMahlerChar_mul_of_notMem haj',
      mvMahlerTheta_pow_coord_hasse, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_smul_comm, smul_smul, ← mul_assoc, mul_comm (mvMahlerChar j'),
      ← mvMahlerChar_single a l, ← mvMahlerChar_add,
      mvHasseDeriv_comp_of_disjoint (Finset.disjoint_left.mpr fun b hb ↦
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hb)) ▸ haj'), ← Nat.cast_mul]
    refine congrArg (fun c : ℕ ↦ (c : R) • _) ?_
    rw [support_single_add_eq ha hk, Finset.prod_insert ha, Nat.mul_comm]
    exact congrArg₂ (· * ·) (by simp [hra, hj'a])
      (Finset.prod_congr rfl fun b hb ↦ by simp [show b ≠ a from fun h ↦ ha (h ▸ hb)])

/-- **CM-Origin ($T = 0$) Constant-Coefficient Formula** for `ModularForm.multiMahlerTheta`. -/
theorem constantCoeff_multiMahlerTheta [DecidableEq σ] (r : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (multiMahlerTheta r f) =
      ∑ j ∈ Finset.Iic r,
        ((∏ a ∈ r.support, (j a).factorial * Nat.stirlingSecond (r a) (j a) : ℕ) : R) *
          MvPowerSeries.coeff j f := by
  rw [multiMahlerTheta_eq_sum_stirlingSecond_mvHasseDeriv, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [MvPowerSeries.constantCoeff_smul, constantCoeff_mvHasseDeriv]

/-- Univariate Katz moment evaluation on $f(X) = \sum_{n \in S} c_n (1 + X)^n$. -/
theorem constantCoeff_iteratedMahlerTheta_sum_mahlerBinomialChar (k : ℕ) (S : Finset ℕ)
    (c : ℕ → R) :
    PowerSeries.constantCoeff (iteratedMahlerTheta k (∑ n ∈ S, c n • mahlerBinomialChar n)) =
      ∑ n ∈ S, (n : R) ^ k * c n := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [LinearMap.map_smul, iteratedMahlerTheta_mahlerBinomialChar, smul_smul,
      PowerSeries.constantCoeff_smul, constantCoeff_mahlerBinomialChar, smul_eq_mul, mul_one,
      mul_comm]

/-- Multi-index Katz moment evaluation on $f(T) = \sum_{n \in S} c_n (1 + T)^n$ (Katz 1978). -/
theorem constantCoeff_multiMahlerTheta_sum_mvMahlerChar (r : σ →₀ ℕ) (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → R) :
    MvPowerSeries.constantCoeff (multiMahlerTheta r (∑ n ∈ S, c n • mvMahlerChar n)) =
      ∑ n ∈ S, (∏ a ∈ r.support, (n a : R) ^ (r a)) * c n := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [LinearMap.map_smul, multiMahlerTheta_mvMahlerChar, smul_smul,
      MvPowerSeries.constantCoeff_smul, constantCoeff_mvMahlerChar, smul_eq_mul, mul_one, mul_comm]

/-- Combinatorial Stirling–binomial moment identity in $\mathbb{N}$. -/
theorem sum_factorial_mul_stirlingSecond_mul_choose (k n : ℕ) :
    ∑ j ∈ Finset.range (k + 1), j.factorial * Nat.stirlingSecond k j * n.choose j = n ^ k := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring

end HasseAndMahler

section KummerAndInstantiations

variable {σ R : Type*} [CommRing R]

private theorem sub_mul_choose_succ_eq (j i : ℕ) (hi : i ≤ j) :
    (j + 1 - i) * (j + 1).choose i = (j + 1) * j.choose i := by
  apply Nat.mul_right_cancel (Nat.mul_pos i.factorial_pos (j - i).factorial_pos)
  have h1 : (j + 1).choose i * (j + 1 - i).factorial * i.factorial = (j + 1).factorial := by
    simpa [Nat.sub_add_cancel (by omega : i ≤ j + 1)] using
      Nat.add_choose_mul_factorial_mul_factorial (j + 1 - i) i
  have h2 : j.choose i * (j - i).factorial * i.factorial = j.factorial := by
    simpa [Nat.sub_add_cancel hi] using Nat.add_choose_mul_factorial_mul_factorial (j - i) i
  calc (j + 1 - i) * (j + 1).choose i * (i.factorial * (j - i).factorial)
    _ = (j + 1).choose i * (j + 1 - i).factorial * i.factorial := by
        rw [show j + 1 - i = (j - i) + 1 by omega, Nat.factorial_succ]
        ring
    _ = (j + 1) * j.choose i * (i.factorial * (j - i).factorial) := by
        rw [h1, Nat.factorial_succ, ← h2]
        ring

/-- Alternating binomial sum formula for scaled Stirling numbers. -/
theorem factorial_mul_stirlingSecond_eq_alternating_sum (r j : ℕ) :
    ((j.factorial * Nat.stirlingSecond r j : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ r := by
  induction r generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ l =>
      simp only [Nat.stirlingSecond_zero_succ, mul_zero, Nat.cast_zero, pow_zero, mul_one]
      have hbin := add_pow (1 : ℤ) (-1 : ℤ) (l + 1)
      rw [show ((1 : ℤ) + (-1 : ℤ)) ^ (l + 1) = 0 by simp] at hbin
      exact hbin.trans (Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, one_mul])
  | succ r ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hrecZ : (((j + 1).factorial * Nat.stirlingSecond (r + 1) (j + 1) : ℕ) : ℤ) =
          ((j + 1 : ℕ) : ℤ) * ((((j + 1).factorial * Nat.stirlingSecond r (j + 1) : ℕ) : ℤ) +
            ((j.factorial * Nat.stirlingSecond r j : ℕ) : ℤ)) := by
        simpa [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast : ℕ → ℤ)
          (by rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
              ring :
            (j + 1).factorial * Nat.stirlingSecond (r + 1) (j + 1) =
              (j + 1) * ((j + 1).factorial * Nat.stirlingSecond r (j + 1) +
                j.factorial * Nat.stirlingSecond r j))
      let d (i : ℕ) : ℤ := (-1 : ℤ) ^ (j + 1 - i) * (((j + 1 : ℕ) : ℤ) - (i : ℤ)) *
        ((j + 1).choose i : ℤ) * (i : ℤ) ^ r
      have hsplit : ∑ i ∈ Finset.range (j + 1 + 1),
            (-1 : ℤ) ^ (j + 1 - i) * ((j + 1).choose i : ℤ) * (i : ℤ) ^ (r + 1) =
          ((j + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.range (j + 1 + 1),
              (-1 : ℤ) ^ (j + 1 - i) * ((j + 1).choose i : ℤ) * (i : ℤ) ^ r) -
            ∑ i ∈ Finset.range (j + 1 + 1), d i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [d]
          ring
      rw [hrecZ, ih (j + 1), ih j, hsplit, Finset.sum_range_succ d (j + 1),
        show d (j + 1) = 0 by simp [d], add_zero, sub_eq_add_neg]
      have hsecond : -(∑ i ∈ Finset.range (j + 1), d i) = ((j + 1 : ℕ) : ℤ) *
          ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ r := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        dsimp only [d]
        have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : (-1 : ℤ) ^ (j + 1 - i) = -((-1 : ℤ) ^ (j - i)) := by
          rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ]
          ring
        have hchoose : ((j + 1 - i : ℕ) : ℤ) * ((j + 1).choose i : ℤ) =
            ((j + 1 : ℕ) : ℤ) * (j.choose i : ℤ) := by
          simpa using congrArg (Nat.cast : ℕ → ℤ) (sub_mul_choose_succ_eq j i hle)
        rw [hpow, (Nat.cast_sub (by omega : i ≤ j + 1)).symm,
          show -(-(-1 : ℤ) ^ (j - i) * ((j + 1 - i : ℕ) : ℤ) * ((j + 1).choose i : ℤ) *
            (i : ℤ) ^ r) = (-1 : ℤ) ^ (j - i) * (((j + 1 - i : ℕ) : ℤ) * ((j + 1).choose i : ℤ)) *
              (i : ℤ) ^ r by ring, hchoose]
        ring
      rw [hsecond, mul_add]

private theorem coprime_pow_modEq_of_modEq_totient {p m r r' i : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ i) (hmod : r ≡ r' [MOD Nat.totient (p ^ m)]) :
    i ^ r' ≡ i ^ r [MOD p ^ m] := by
  have heuler := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right m)
  rcases le_total r r' with hle | hle
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    rw [show r' = r + Nat.totient (p ^ m) * t by omega, pow_add, pow_mul]
    simpa using (heuler.pow t).mul_left (i ^ r)
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    rw [show r = r' + Nat.totient (p ^ m) * t by omega, pow_add, pow_mul]
    simpa using ((heuler.pow t).mul_left (i ^ r')).symm

/-- Euler-totient congruence $i^{r'} \equiv i^r \pmod{p^m}$ when $r, r' \ge m$. -/
theorem pow_modEq_of_ge_of_modEq_totient {p m r r' : ℕ} (hp : p.Prime) (hr : m ≤ r)
    (hr' : m ≤ r') (hmod : r ≡ r' [MOD Nat.totient (p ^ m)]) (i : ℕ) :
    i ^ r' ≡ i ^ r [MOD p ^ m] := by
  by_cases hdvd : p ∣ i
  · obtain ⟨c, rfl⟩ := hdvd
    exact (Nat.modEq_zero_iff_dvd.mpr
      (mul_pow p c r' ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hr') (c ^ r'))).trans
      (Nat.modEq_zero_iff_dvd.mpr
        (mul_pow p c r ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hr) (c ^ r))).symm
  · exact coprime_pow_modEq_of_modEq_totient hp hdvd hmod

/-- **Scaled Stirling / Ordered-Bell Kummer Congruence** modulo $p^m$. -/
theorem factorial_mul_stirlingSecond_int_modEq {p m r r' : ℕ} (hp : p.Prime)
    (hr : m ≤ r) (hr' : m ≤ r') (hmod : r ≡ r' [MOD Nat.totient (p ^ m)]) (j : ℕ) :
    ((j.factorial * Nat.stirlingSecond r' j : ℕ) : ℤ) ≡
      ((j.factorial * Nat.stirlingSecond r j : ℕ) : ℤ) [ZMOD (p ^ m : ℤ)] := by
  rw [factorial_mul_stirlingSecond_eq_alternating_sum r' j,
    factorial_mul_stirlingSecond_eq_alternating_sum r j,
    Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have hdvd : (p ^ m : ℤ) ∣ (i : ℤ) ^ r - (i : ℤ) ^ r' := by
    simpa [Int.modEq_iff_dvd] using
      Int.natCast_modEq_iff.mpr (pow_modEq_of_ge_of_modEq_totient hp hr hr' hmod i)
  rw [show (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ r -
      (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ r' =
      (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * ((i : ℤ) ^ r - (i : ℤ) ^ r') by ring]
  exact dvd_mul_of_dvd_right hdvd _

private theorem dvd_prod_sub_prod_int {α : Type*} (s : Finset α) (x y : α → ℤ) {d : ℤ}
    (hd : ∀ a ∈ s, d ∣ x a - y a) :
    d ∣ (∏ a ∈ s, x a) - ∏ a ∈ s, y a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      show x a * (∏ b ∈ s, x b) - y a * (∏ b ∈ s, y b) =
        (x a - y a) * (∏ b ∈ s, x b) + y a * ((∏ b ∈ s, x b) - ∏ b ∈ s, y b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hd a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)) _)

private theorem constantCoeff_multiMahlerTheta_ambient [DecidableEq σ] (r : σ →₀ ℕ)
    {M : σ →₀ ℕ} (hM : r ≤ M) {U : Finset σ} (hU : M.support ⊆ U)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (multiMahlerTheta r f) =
      ∑ j ∈ Finset.Iic M,
        ((∏ a ∈ U, (j a).factorial * Nat.stirlingSecond (r a) (j a) : ℕ) : R) *
          MvPowerSeries.coeff j f := by
  rw [constantCoeff_multiMahlerTheta r f]
  have hrU : r.support ⊆ U := (Finsupp.support_mono hM).trans hU
  rw [← Finset.sum_subset (Finset.Iic_subset_Iic.mpr hM)]
  · refine Finset.sum_congr rfl fun j hj ↦ congrArg (· * MvPowerSeries.coeff j f) <|
      congrArg Nat.cast <| Finset.prod_subset hrU fun a _ ha ↦ by
        have hra : r a = 0 := Finsupp.notMem_support_iff.mp ha
        simp [hra, Nat.eq_zero_of_le_zero (((Finset.mem_Iic.mp hj) a).trans_eq hra)]
  · intro j hjM hjnot
    rw [Finset.mem_Iic] at hjM hjnot
    have hex : ∃ a, r a < j a := by
      by_contra hall
      push Not at hall
      exact hjnot hall
    obtain ⟨a, ha⟩ := hex
    have hMa : M a ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le (r a))
      (lt_of_lt_of_le ha (hjM a)))
    rw [Finset.prod_eq_zero (hU (Finsupp.mem_support_iff.mpr hMa))
      (by rw [Nat.stirlingSecond_eq_zero_of_lt ha, mul_zero]), Nat.cast_zero, zero_mul]

/-- **Main Unconditional Arbitrary-Power-Series Kummer Congruence** (Katz 1978, Ch. III). -/
theorem kummer_congruence_constantCoeff_multiMahlerTheta {p : ℕ} (hp : p.Prime) (m : ℕ)
    {r r' : σ →₀ ℕ}
    (hrr' : ∀ a, r a = r' a ∨
      (m ≤ r a ∧ m ≤ r' a ∧ r a ≡ r' a [MOD Nat.totient (p ^ m)]))
    (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (multiMahlerTheta r' f) -
        MvPowerSeries.constantCoeff (multiMahlerTheta r f) ∈
      Ideal.span {(p : R) ^ m} := by
  classical
  let U : Finset σ := r.support ∪ r'.support
  have hU : (r ⊔ r').support ⊆ U := fun a ha ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.sup_apply] at ha
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra h
    exact ha (by omega)
  rw [constantCoeff_multiMahlerTheta_ambient r' le_sup_right hU f,
    constantCoeff_multiMahlerTheta_ambient r le_sup_left hU f, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [← sub_mul]
  refine Ideal.mul_mem_right _ _ ?_
  have hdvd_int : (p : ℤ) ^ m ∣
      (∏ a ∈ U, (((j a).factorial * Nat.stirlingSecond (r' a) (j a) : ℕ) : ℤ)) -
        ∏ a ∈ U, (((j a).factorial * Nat.stirlingSecond (r a) (j a) : ℕ) : ℤ) := by
    refine dvd_prod_sub_prod_int U _ _ fun a _ ↦ ?_
    rcases hrr' a with heq | ⟨hra, hr'a, hmoda⟩
    · simp [heq]
    · simpa [Int.modEq_iff_dvd] using
        (factorial_mul_stirlingSecond_int_modEq hp hra hr'a hmoda (j a)).symm
  obtain ⟨q, hq⟩ := hdvd_int
  rw [Ideal.mem_span_singleton]
  exact ⟨(q : R), by
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → R) hq⟩

/-- Univariate unconditional Kummer congruence for arbitrary $f \in R[\![X]\!]$. -/
theorem kummer_congruence_constantCoeff_iteratedMahlerTheta {p m r r' : ℕ} (hp : p.Prime)
    (hr : m ≤ r) (hr' : m ≤ r') (hmod : r ≡ r' [MOD Nat.totient (p ^ m)]) (f : PowerSeries R) :
    PowerSeries.constantCoeff (iteratedMahlerTheta r' f) -
        PowerSeries.constantCoeff (iteratedMahlerTheta r f) ∈ Ideal.span {(p : R) ^ m} := by
  have heq (k : ℕ) : PowerSeries.constantCoeff (iteratedMahlerTheta k f) =
      MvPowerSeries.constantCoeff (multiMahlerTheta (Finsupp.single () k) f) := by
    simp [PowerSeries.constantCoeff_eq, multiMahlerTheta_single]
    rfl
  rw [heq r', heq r]
  exact kummer_congruence_constantCoeff_multiMahlerTheta hp m
    (fun | () => Or.inr ⟨by simpa using hr, by simpa using hr', by simpa using hmod⟩) f

/-- Modulo-$p$ Fermat specialization ($m = 1$, $r = 1$, $r' = p$) for $f \in R[\![X]\!]$. -/
theorem kummer_congruence_prime_constantCoeff_mahlerTheta {p : ℕ} (hp : p.Prime)
    (f : PowerSeries R) :
    PowerSeries.constantCoeff (iteratedMahlerTheta p f) -
        PowerSeries.constantCoeff (mahlerTheta f) ∈ Ideal.span {(p : R)} := by
  rw [← iteratedMahlerTheta_one f, ← pow_one (p : R)]
  refine kummer_congruence_constantCoeff_iteratedMahlerTheta hp le_rfl hp.one_lt.le ?_ f
  rw [pow_one, Nat.totient_prime hp, Nat.modEq_iff_dvd' hp.one_lt.le]

/-- Finite $p$-depleted Mahler series $f^{(p)}(X) = \sum_{n \in S,\, p \nmid n} c_n (1+X)^n$. -/
def pDepletedMahlerSeries (p : ℕ) (S : Finset ℕ) (c : ℕ → R) : PowerSeries R :=
  ∑ n ∈ S with ¬ p ∣ n, c n • mahlerBinomialChar n

/-- Constant coefficient ($X = 0$ evaluation) of `ModularForm.pDepletedMahlerSeries`. -/
theorem constantCoeff_pDepletedMahlerSeries (p : ℕ) (S : Finset ℕ) (c : ℕ → R) :
    PowerSeries.constantCoeff (pDepletedMahlerSeries p S c) = ∑ n ∈ S with ¬ p ∣ n, c n := by
  simp [pDepletedMahlerSeries, PowerSeries.constantCoeff_smul]

/-- Iterated $\theta^k$ evaluation at $X = 0$ on `ModularForm.pDepletedMahlerSeries`. -/
theorem constantCoeff_iteratedMahlerTheta_pDepletedMahlerSeries (p k : ℕ) (S : Finset ℕ)
    (c : ℕ → R) :
    PowerSeries.constantCoeff (iteratedMahlerTheta k (pDepletedMahlerSeries p S c)) =
      ∑ n ∈ S with ¬ p ∣ n, (n : R) ^ k * c n :=
  constantCoeff_iteratedMahlerTheta_sum_mahlerBinomialChar k {n ∈ S | ¬ p ∣ n} c

/-- **$p$-Depleted Kummer Congruence Down to $r = 0$**. -/
theorem kummer_congruence_pDepletedMahlerSeries {p : ℕ} (hp : p.Prime) (m : ℕ) {r r' : ℕ}
    (hmod : r ≡ r' [MOD Nat.totient (p ^ m)]) (S : Finset ℕ) (c : ℕ → R) :
    PowerSeries.constantCoeff (iteratedMahlerTheta r' (pDepletedMahlerSeries p S c)) -
        PowerSeries.constantCoeff (iteratedMahlerTheta r (pDepletedMahlerSeries p S c)) ∈
      Ideal.span {(p : R) ^ m} := by
  rw [constantCoeff_iteratedMahlerTheta_pDepletedMahlerSeries,
    constantCoeff_iteratedMahlerTheta_pDepletedMahlerSeries, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun n hn ↦ ?_
  rw [← sub_mul]
  refine Ideal.mul_mem_right _ _ ?_
  obtain ⟨q, hq⟩ : (p : ℤ) ^ m ∣ (n : ℤ) ^ r' - (n : ℤ) ^ r := by
    simpa [Int.modEq_iff_dvd] using (Int.natCast_modEq_iff.mpr
      (coprime_pow_modEq_of_modEq_totient hp (Finset.mem_filter.mp hn).2 hmod)).symm
  exact Ideal.mem_span_singleton.mpr ⟨(q : R), by
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → R) hq⟩

/-- Weight-zero ($r = 0$) specialization on `ModularForm.pDepletedMahlerSeries`. -/
theorem kummer_congruence_pDepletedMahlerSeries_at_zero {p : ℕ} (hp : p.Prime) (m t : ℕ)
    (S : Finset ℕ) (c : ℕ → R) :
    PowerSeries.constantCoeff
        (iteratedMahlerTheta (t * Nat.totient (p ^ m)) (pDepletedMahlerSeries p S c)) -
        PowerSeries.constantCoeff (pDepletedMahlerSeries p S c) ∈ Ideal.span {(p : R) ^ m} := by
  simpa using kummer_congruence_pDepletedMahlerSeries hp m
    ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (Nat.totient (p ^ m)) t)).symm) S c

/-- **Sharpness of $p$-Depletion at $r = 0$** on $f = (1 + X)^p \in \mathbb{Z}[\![X]\!]$. -/
theorem not_kummer_congruence_at_zero_without_p_depletion {p : ℕ} (hp : p.Prime) :
    0 ≡ p - 1 [MOD Nat.totient p] ∧
      PowerSeries.constantCoeff (iteratedMahlerTheta 0 (mahlerBinomialChar (R := ℤ) p)) = 1 ∧
      PowerSeries.constantCoeff
          (iteratedMahlerTheta (p - 1) (mahlerBinomialChar (R := ℤ) p)) = (p : ℤ) ^ (p - 1) ∧
      PowerSeries.constantCoeff
          (iteratedMahlerTheta (p - 1) (mahlerBinomialChar (R := ℤ) p)) -
          PowerSeries.constantCoeff (iteratedMahlerTheta 0 (mahlerBinomialChar (R := ℤ) p)) ∉
        Ideal.span {(p : ℤ)} := by
  have hc0 : PowerSeries.constantCoeff
      (iteratedMahlerTheta 0 (mahlerBinomialChar (R := ℤ) p)) = 1 := by simp
  have hcp : PowerSeries.constantCoeff
      (iteratedMahlerTheta (p - 1) (mahlerBinomialChar (R := ℤ) p)) = (p : ℤ) ^ (p - 1) := by
    simp [iteratedMahlerTheta_mahlerBinomialChar, PowerSeries.constantCoeff_smul]
  refine ⟨by rw [Nat.totient_prime hp]
             exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm, hc0, hcp, ?_⟩
  rw [hc0, hcp, Ideal.mem_span_singleton]
  exact fun hdvd ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp
    (by simpa using dvd_sub (dvd_pow_self (p : ℤ) (Nat.sub_ne_zero_of_lt hp.one_lt)) hdvd))

/-- Ideal stability of $(p^m)$-divisible series over `WittVector p (ZMod p)`. -/
theorem coeff_multiMahlerTheta_mem_span_p_pow_wittVector (p : ℕ) [Fact p.Prime] (m : ℕ)
    {f : MvPowerSeries σ (WittVector p (ZMod p))}
    (hf : ∀ n, MvPowerSeries.coeff n f ∈ Ideal.span {(p : WittVector p (ZMod p)) ^ m})
    (r n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (multiMahlerTheta r f) ∈
      Ideal.span {(p : WittVector p (ZMod p)) ^ m} := coeff_multiMahlerTheta_mem_ideal hf r n

/-- Dimension-$1$ unconditional Kummer congruence over `WittVector p (ZMod p)`. -/
theorem kummer_congruence_wittVector_dim1 (p : ℕ) [Fact p.Prime] {m r r' : ℕ} (hm : 1 ≤ m)
    (hr : m ≤ r) (hr' : m ≤ r') (hmod : r ≡ r' [MOD p ^ (m - 1) * (p - 1)])
    (f : PowerSeries (WittVector p (ZMod p))) :
    PowerSeries.constantCoeff (iteratedMahlerTheta r' f) -
        PowerSeries.constantCoeff (iteratedMahlerTheta r f) ∈
      Ideal.span {(p : WittVector p (ZMod p)) ^ m} :=
  kummer_congruence_constantCoeff_iteratedMahlerTheta (Fact.out : p.Prime) hr hr'
    (by simpa [Nat.totient_prime_pow (Fact.out : p.Prime) hm] using hmod) f

/-- Dimension-$2$ (`Fin 2`) unconditional Kummer congruence over `WittVector p (ZMod p)`. -/
theorem kummer_congruence_wittVector_fin2 (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    {r r' : Fin 2 →₀ ℕ}
    (hrr' : ∀ i : Fin 2,
      r i = r' i ∨ (m ≤ r i ∧ m ≤ r' i ∧ r i ≡ r' i [MOD p ^ (m - 1) * (p - 1)]))
    (f : MvPowerSeries (Fin 2) (WittVector p (ZMod p))) :
    MvPowerSeries.constantCoeff (multiMahlerTheta r' f) -
        MvPowerSeries.constantCoeff (multiMahlerTheta r f) ∈
      Ideal.span {(p : WittVector p (ZMod p)) ^ m} :=
  kummer_congruence_constantCoeff_multiMahlerTheta (Fact.out : p.Prime) m
    (fun i ↦ by simpa [Nat.totient_prime_pow (Fact.out : p.Prime) hm] using hrr' i) f

/-- Dimension-$1$ unconditional Kummer congruence over $\mathbb{Z}$ as integer divisibility. -/
theorem kummer_congruence_int_dim1 {p m r r' : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hr : m ≤ r)
    (hr' : m ≤ r') (hmod : r ≡ r' [MOD p ^ (m - 1) * (p - 1)]) (f : PowerSeries ℤ) :
    (p : ℤ) ^ m ∣ PowerSeries.constantCoeff (iteratedMahlerTheta r' f) -
      PowerSeries.constantCoeff (iteratedMahlerTheta r f) := by
  rw [← Ideal.mem_span_singleton, ← Nat.totient_prime_pow hp hm] at *
  exact kummer_congruence_constantCoeff_iteratedMahlerTheta hp hr hr' hmod f

/-- Concrete $d = 1$ integer witness at $p = 3$ on $(1 + X)^2$ vs.\ $(1 + X)^3$. -/
theorem sharpness_mahlerBinomialChar_three_int :
    PowerSeries.constantCoeff (iteratedMahlerTheta 3 (mahlerBinomialChar (R := ℤ) 2)) -
        PowerSeries.constantCoeff (iteratedMahlerTheta 1 (mahlerBinomialChar (R := ℤ) 2)) = 6 ∧
      (3 : ℤ) ∣ PowerSeries.constantCoeff (iteratedMahlerTheta 3 (mahlerBinomialChar (R := ℤ) 2)) -
        PowerSeries.constantCoeff (iteratedMahlerTheta 1 (mahlerBinomialChar (R := ℤ) 2)) ∧
      PowerSeries.constantCoeff (iteratedMahlerTheta 2 (mahlerBinomialChar (R := ℤ) 3)) -
        PowerSeries.constantCoeff (iteratedMahlerTheta 0 (mahlerBinomialChar (R := ℤ) 3)) = 8 ∧
      ¬ ((3 : ℤ) ∣
        PowerSeries.constantCoeff (iteratedMahlerTheta 2 (mahlerBinomialChar (R := ℤ) 3)) -
          PowerSeries.constantCoeff (iteratedMahlerTheta 0 (mahlerBinomialChar (R := ℤ) 3))) := by
  have eval_char (k n : ℕ) :
      PowerSeries.constantCoeff (iteratedMahlerTheta k (mahlerBinomialChar (R := ℤ) n)) =
        (n : ℤ) ^ k := by
    simp [iteratedMahlerTheta_mahlerBinomialChar, PowerSeries.constantCoeff_smul]
  rw [eval_char 3 2, eval_char 1 2, eval_char 2 3, eval_char 0 3]
  exact ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, by omega⟩

/-- Concrete $d = 2$ (`Fin 2`) integer Mahler character evaluation and eigenvalue formula. -/
theorem mvMahlerChar_fin2_int_eigen_and_coeff (a b i j r₀ r₁ : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j)
        (mvMahlerChar (R := ℤ) (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)) =
      (a.choose i : ℤ) * (b.choose j : ℤ) ∧
      MvPowerSeries.constantCoeff
        (multiMahlerTheta (Finsupp.single (0 : Fin 2) r₀ + Finsupp.single (1 : Fin 2) r₁)
          (mvMahlerChar (R := ℤ)
            (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b))) =
        (a : ℤ) ^ r₀ * (b : ℤ) ^ r₁ := by
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hpair (s : Finset (Fin 2)) : s ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ ↦ by
    fin_cases x
    · simp
    · simp
  refine ⟨(coeff_mvMahlerChar _ _).trans ?_, ?_⟩
  · rw [Finset.prod_subset (hpair _) fun x _ hx ↦ by
      rw [Finset.mem_union, not_or] at hx
      simp [Finsupp.notMem_support_iff.mp hx.1, Finsupp.notMem_support_iff.mp hx.2],
      Finset.prod_pair h01]
    simp [h01, h01.symm]
  · rw [multiMahlerTheta_mvMahlerChar, MvPowerSeries.constantCoeff_smul,
      constantCoeff_mvMahlerChar, smul_eq_mul, mul_one,
      Finset.prod_subset (hpair _) fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero],
      Finset.prod_pair h01]
    simp [h01, h01.symm]

/-- Dimension-$2$ (`Fin 2`) unconditional Kummer congruence over $\mathbb{Z}$. -/
theorem kummer_congruence_int_fin2 {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {r r' : Fin 2 →₀ ℕ}
    (hrr' : ∀ i : Fin 2,
      r i = r' i ∨ (m ≤ r i ∧ m ≤ r' i ∧ r i ≡ r' i [MOD p ^ (m - 1) * (p - 1)]))
    (f : MvPowerSeries (Fin 2) ℤ) :
    (p : ℤ) ^ m ∣ MvPowerSeries.constantCoeff (multiMahlerTheta r' f) -
      MvPowerSeries.constantCoeff (multiMahlerTheta r f) :=
  Ideal.mem_span_singleton.mp <| kummer_congruence_constantCoeff_multiMahlerTheta hp m
    (fun i ↦ by simpa [Nat.totient_prime_pow hp hm] using hrr' i) f

end KummerAndInstantiations

section GaussManinIntegrality

variable {σ R : Type*} [CommRing R]

/-- Single-coordinate `ModularForm.multiMahlerTheta` coincides with iterated
`ModularForm.serreTateDeriv`. -/
theorem multiMahlerTheta_single_eq_iterate_serreTateDeriv (a : σ) (r : ℕ)
    (f : MvPowerSeries σ R) :
    multiMahlerTheta (Finsupp.single a r) f = ((serreTateDeriv a)^[r]) f := by
  rw [multiMahlerTheta_single]
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply',
      Derivation.coeFn_coe, mvMahlerTheta_eq_serreTateDeriv]

/-- **Hida–Katz Stirling–Hasse Expansion of Compressed Iterated Gauss–Manin Connection**. -/
theorem unitRootCompress_iterate_gaussManin_eq_stirling_hasse {g k : ℕ}
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ) (r : ℕ)
    (f : MvPowerSeries σ R) (idxH : Fin k → Fin g) :
    unitRootCompress ((gaussManinTensorTheta K a)^[r] (f • hodgeBasisTensor idxH)) idxH =
      ∑ l ∈ Finset.range (r + 1),
        ((l.factorial * Nat.stirlingSecond r l : ℕ) : R) •
          ((1 + MvPowerSeries.X a) ^ l * mvHasseDeriv (Finsupp.single a l) f) := by
  rw [unitRootCompress_iterate_gaussManin_eq_iterate_serreTateDeriv,
    ← multiMahlerTheta_single_eq_iterate_serreTateDeriv, multiMahlerTheta_single,
    mvMahlerTheta_pow_coord_hasse]

/-- **Hida–Katz Integral Ideal Stability of Compressed Iterated Gauss–Manin Derivatives**. -/
theorem coeff_unitRootCompress_iterate_gaussManin_mem_ideal {g k : ℕ}
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) {I : Ideal R}
    {f : MvPowerSeries σ R} (hf : ∀ n, MvPowerSeries.coeff n f ∈ I) (a : σ) (r : ℕ)
    (idxH : Fin k → Fin g) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (unitRootCompress
      ((gaussManinTensorTheta K a)^[r] (f • hodgeBasisTensor idxH)) idxH) ∈ I := by
  rw [unitRootCompress_iterate_gaussManin_eq_iterate_serreTateDeriv,
    ← multiMahlerTheta_single_eq_iterate_serreTateDeriv]
  exact coeff_multiMahlerTheta_mem_ideal hf (Finsupp.single a r) n

/-- **Hida–Katz Weight-$k$ Gauss–Manin CM-Origin Kummer Congruence** (Katz 1978, Ch. III). -/
theorem kummer_congruence_unitRootCompress_iterate_gaussManin {g k p m r r' : ℕ}
    (hp : p.Prime) (hr : m ≤ r) (hr' : m ≤ r') (hmod : r ≡ r' [MOD Nat.totient (p ^ m)])
    (K : σ → Matrix (Fin g) (Fin g) (MvPowerSeries σ R)) (a : σ)
    (f : MvPowerSeries σ R) (idxH : Fin k → Fin g) :
    MvPowerSeries.constantCoeff (unitRootCompress
        ((gaussManinTensorTheta K a)^[r'] (f • hodgeBasisTensor idxH)) idxH) -
      MvPowerSeries.constantCoeff (unitRootCompress
        ((gaussManinTensorTheta K a)^[r] (f • hodgeBasisTensor idxH)) idxH) ∈
      Ideal.span {(p : R) ^ m} := by
  classical
  rw [unitRootCompress_iterate_gaussManin_eq_iterate_serreTateDeriv,
    unitRootCompress_iterate_gaussManin_eq_iterate_serreTateDeriv,
    ← multiMahlerTheta_single_eq_iterate_serreTateDeriv,
    ← multiMahlerTheta_single_eq_iterate_serreTateDeriv]
  refine kummer_congruence_constantCoeff_multiMahlerTheta hp m (fun b ↦ ?_) f
  rcases eq_or_ne b a with rfl | hba
  · exact Or.inr ⟨by simpa using hr, by simpa using hr', by simpa using hmod⟩
  · exact Or.inl (by simp [hba])

/-- Universal genus-`g` (`Sym2 (Fin g)`) Kodaira–Spencer Gauss–Manin Kummer congruence
over `WittVector p (ZMod p)`. -/
theorem kummer_congruence_universalSerreTateKS_wittVector (p g k : ℕ) [Fact p.Prime]
    {m r r' : ℕ} (hm : 1 ≤ m) (hr : m ≤ r) (hr' : m ≤ r')
    (hmod : r ≡ r' [MOD p ^ (m - 1) * (p - 1)]) (a : Sym2 (Fin g))
    (f : MvPowerSeries (Sym2 (Fin g)) (WittVector p (ZMod p))) (idxH : Fin k → Fin g) :
    MvPowerSeries.constantCoeff (unitRootCompress ((gaussManinTensorTheta
        (universalSerreTateKS (WittVector p (ZMod p)) g) a)^[r']
          (f • hodgeBasisTensor idxH)) idxH) -
      MvPowerSeries.constantCoeff (unitRootCompress ((gaussManinTensorTheta
        (universalSerreTateKS (WittVector p (ZMod p)) g) a)^[r]
          (f • hodgeBasisTensor idxH)) idxH) ∈
      Ideal.span {(p : WittVector p (ZMod p)) ^ m} :=
  kummer_congruence_unitRootCompress_iterate_gaussManin (Fact.out : p.Prime) hr hr'
    (by simpa [Nat.totient_prime_pow (Fact.out : p.Prime) hm] using hmod)
    (universalSerreTateKS (WittVector p (ZMod p)) g) a f idxH

/-- Universal genus-`g` (`Sym2 (Fin g)`) Kodaira–Spencer Gauss–Manin Kummer congruence over `ℤ`. -/
theorem kummer_congruence_universalSerreTateKS_int {p g k m r r' : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hr : m ≤ r) (hr' : m ≤ r') (hmod : r ≡ r' [MOD p ^ (m - 1) * (p - 1)])
    (a : Sym2 (Fin g)) (f : MvPowerSeries (Sym2 (Fin g)) ℤ) (idxH : Fin k → Fin g) :
    (p : ℤ) ^ m ∣ MvPowerSeries.constantCoeff (unitRootCompress
        ((gaussManinTensorTheta (universalSerreTateKS ℤ g) a)^[r']
          (f • hodgeBasisTensor idxH)) idxH) -
      MvPowerSeries.constantCoeff (unitRootCompress
        ((gaussManinTensorTheta (universalSerreTateKS ℤ g) a)^[r]
          (f • hodgeBasisTensor idxH)) idxH) :=
  Ideal.mem_span_singleton.mp <| kummer_congruence_unitRootCompress_iterate_gaussManin hp hr hr'
    (by simpa [Nat.totient_prime_pow hp hm] using hmod) (universalSerreTateKS ℤ g) a f idxH

end GaussManinIntegrality
end
end
end ModularForm
