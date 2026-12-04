module

public import PaperLib.Algebra.MvPolynomial.HasseDeriv
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Order

import Mathlib.Data.Nat.Choose.Lucas

/-!
# PEL Serre–Tate Formal Torus Completion, Torus Characters, and Hasse–Schmidt Taylor Recovery

At an ordinary point of a PEL unitary Shimura variety of signature `(a, b)` over a commutative
base ring `R`, Serre–Tate local deformation theory identifies the formal moduli completion with the
matrix-indexed formal torus $\widehat{\mathbb{G}}_m^{a \times b}$ over $\mathrm{Spf}(R)$ whose
completed coordinate ring is `MvPowerSeries (Fin a × Fin b) R`. This module develops the
characteristic-free commutative and differential algebra of that formal torus coordinate ring:

1. **Matrix-indexed Serre–Tate coordinate ring, CM augmentation, and Krull separation
   (`SerreTateRing`, `serreTateVar`, `cmOriginEval`, `cmAugIdeal`, `serreTateTrunc`,
   `cmAugIdeal_le_jacobson`, `eq_zero_of_forall_trunc_eq_zero`)**: the canonical coordinate ring
   `MvPowerSeries (Fin a × Fin b) R`, local coordinates `T_{i,j} = X (i, j)`, CM origin evaluation
   `constantCoeff`, augmentation splitting, unit criterion `1 + g * h`, containment in the Jacobson
   radical `Ring.jacobson` (`Ideal.jacobson ⊥`), and Krull–Serre–Tate formal neighborhood
   separation via total-degree polynomial truncations and powers of `cmAugIdeal`.
2. **Hasse–Schmidt differential operators and origin Taylor coefficient recovery
   (`serreTateHasseDeriv`, `taylorCoeffAtOrigin`, `taylorAtOriginLinearMap`, `coordHasseDeriv`,
   `taylorCoeffAtOrigin_eq_coeff`, `ext_taylorCoeffAtOrigin`, `taylorCoeffAtOrigin_mul`)**:
   exact recovery `taylorCoeffAtOrigin ν f = MvPowerSeries.coeff ν f` over arbitrary commutative
   rings, characteristic-free jet faithfulness, the origin Leibniz Taylor formula, operator
   commutation, multi-index binomial composition weights, and factorial comparison with iterated
   partial derivations `MvPowerSeries.pderiv`.
3. **Formal torus characters, $\mathbb{Z}$-lattice extension, binomial Taylor expansion, and
   characteristic-$p$ Frobenius (`torusCharSeries`, `torusCharProd`, `torusCharUnit`,
   `torusLatticeChar`, `formalMultGroupAdd`, `taylorCoeffAtOrigin_torusCharSeries`,
   `one_add_pow_prime_sub_one_charP`, `taylorCoeffAtOrigin_nsmul_prime_torusCharSeries_charP`)**:
   equivalence of the Hasse–Taylor jet `hasseJetAtHom 1 (monomial β 1)` with
   `∏ p ∈ β.support, (1 + X p) ^ (β p)`, character monoid and unit laws, extension to the
   $\mathbb{Z}$-character lattice `(Fin a × Fin b) →₀ ℤ`, the exact binomial Taylor formula, and
   the formal multiplicative group `[p]`-endomorphism reducing modulo `p` to Frobenius `T ↦ T ^ p`
   with Lucas congruence on Taylor coefficients.
4. **Concrete witnesses over `ℤ` and `ZMod 9`, and positive-characteristic vanishing of naive
   derivations (`witness_sig12_int_taylor`, `witness_sig22_int_taylor`,
   `witness_sig22_zmod9_taylor`, `pderiv_serreTateVar_pow_prime_eq_zero`,
   `taylorCoeffAtOrigin_serreTateVar_pow_prime`)**: explicit evaluations in signatures `(1, 2)` and
   `(2, 2)`, torsion witnesses over `ZMod 9`, and sharpness over `ZMod p` (`[Fact p.Prime]`) on
   `T_{0,0} ^ p`, where all positive iterates of `pderiv` vanish while Hasse–Schmidt differentiation
   recovers `1 ≠ 0`.

## Main declarations

* `UnitaryShimura.SerreTateCompletion.FormalTorusJet.SerreTateRing`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.serreTateVar`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.cmOriginEval`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.cmAugIdeal`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.serreTateTrunc`
* `UnitaryShimura.SerreTateCompletion.FormalTorusJet.mem_cmAugIdeal_iff`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.isUnit_one_add_of_mem_cmAugIdeal`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.cmAugIdeal_le_jacobson`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.eq_zero_of_forall_trunc_eq_zero`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.eq_zero_of_forall_mem_cmAugIdeal_pow`
* `UnitaryShimura.SerreTateCompletion.FormalTorusJet.serreTateHasseDeriv`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.taylorCoeffAtOrigin`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.taylorCoeffAtOrigin_eq_coeff`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.ext_taylorCoeffAtOrigin`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.taylorCoeffAtOrigin_mul`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.serreTateHasseDeriv_comp_apply`
* `UnitaryShimura.SerreTateCompletion.FormalTorusJet.torusCharSeries`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.torusCharProd`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.torusCharUnit`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.torusLatticeChar`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.torusCharSeries_eq_torusCharProd`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.taylorCoeffAtOrigin_torusCharSeries`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.formalMultGroupAdd`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.one_add_pow_prime_sub_one_charP`
* `UnitaryShimura.SerreTateCompletion.FormalTorusJet.witness_sig12_int_taylor`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.witness_sig22_int_taylor`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.witness_sig22_zmod9_taylor`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.pderiv_serreTateVar_pow_prime_eq_zero`,
  `UnitaryShimura.SerreTateCompletion.FormalTorusJet.taylorCoeffAtOrigin_serreTateVar_pow_prime`

## References

* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics,
  2004, §§6.3.3, 8.4.1.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, LMS Monographs 36,
  2013, Chapters 5–7.
* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Mathematics 868, Springer, 1981, §§3–4.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.SerreTateCompletion.FormalTorusJet

open Finsupp

/-! ### 1. Matrix-Indexed Serre–Tate Coordinate Ring, Augmentation, and Krull Separation -/

section CoordRingDefs

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- Matrix-indexed Serre–Tate formal torus coordinate ring $R[\![T_{i,j}]\!]$ of PEL signature
`(a, b)` (`\label{def:st-coord-ring}`). -/
abbrev SerreTateRing : Type _ := MvPowerSeries (Fin a × Fin b) R

/-- The `(i, j)`-th Serre–Tate canonical local coordinate $T_{i,j} = X_{(i,j)}$ on
`SerreTateRing R a b` (`\label{def:st-coord-ring}`). -/
def serreTateVar (i : Fin a) (j : Fin b) : SerreTateRing R a b := MvPowerSeries.X (i, j)

/-- Definitional unfolding of `serreTateVar` (`\label{def:st-coord-ring}`). -/
theorem serreTateVar_def (i : Fin a) (j : Fin b) :
    serreTateVar R a b i j = MvPowerSeries.X (i, j) := rfl

/-- Evaluation at the canonical CM origin $T_{i,j} = 0$, given by the constant-coefficient ring
homomorphism $\varepsilon_0 : R[\![T_{i,j}]\!] \to R$ (`\label{def:st-coord-ring}`). -/
def cmOriginEval : SerreTateRing R a b →+* R := MvPowerSeries.constantCoeff

/-- Definitional unfolding of `cmOriginEval` (`\label{def:st-coord-ring}`). -/
theorem cmOriginEval_def : cmOriginEval R a b = MvPowerSeries.constantCoeff := rfl

/-- The CM augmentation ideal $\mathfrak{m}_0 = \ker(\varepsilon_0)$ consisting of formal power
series vanishing at the canonical lifting (`\label{def:st-coord-ring}`). -/
def cmAugIdeal : Ideal (SerreTateRing R a b) := RingHom.ker MvPowerSeries.constantCoeff

/-- Definitional unfolding of `cmAugIdeal` (`\label{def:st-coord-ring}`). -/
theorem cmAugIdeal_def : cmAugIdeal R a b = RingHom.ker MvPowerSeries.constantCoeff := rfl

/-- Order-`N` formal neighborhood polynomial truncation $\mathrm{trunc}_{< N}$ retaining all
monomials of total degree strictly less than `N` (`\label{def:st-coord-ring}`). -/
def serreTateTrunc (N : ℕ) : SerreTateRing R a b →ₗ[R] MvPolynomial (Fin a × Fin b) R :=
  MvPowerSeries.truncTotal N

/-- Definitional unfolding of `serreTateTrunc` (`\label{def:st-coord-ring}`). -/
theorem serreTateTrunc_def (N : ℕ) : serreTateTrunc R a b N = MvPowerSeries.truncTotal N := rfl

end CoordRingDefs

section AugmentationAndKrull

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Pointwise evaluation of `cmOriginEval` (`\label{def:st-coord-ring}`). -/
theorem cmOriginEval_apply (f : SerreTateRing R a b) :
    cmOriginEval R a b f = MvPowerSeries.constantCoeff f := rfl

/-- CM origin evaluation extracts the multi-index `0` coefficient (`\label{def:st-coord-ring}`). -/
theorem cmOriginEval_eq_coeff_zero (f : SerreTateRing R a b) :
    cmOriginEval R a b f = MvPowerSeries.coeff 0 f := by
  rw [cmOriginEval_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Evaluating `C r` at the CM origin recovers `r` (`\label{prop:st-aug-jacobson}`). -/
theorem cmOriginEval_C (r : R) : cmOriginEval R a b (MvPowerSeries.C r) = r := by
  rw [cmOriginEval_apply, MvPowerSeries.constantCoeff_C]

/-- `cmOriginEval R a b` is split surjective via `MvPowerSeries.C`
(`\label{prop:st-aug-jacobson}`). -/
theorem cmOriginEval_rightInverse :
    Function.RightInverse (MvPowerSeries.C (σ := Fin a × Fin b) (R := R))
      (cmOriginEval R a b) := cmOriginEval_C

/-- Surjectivity of `cmOriginEval R a b` onto `R` (`\label{prop:st-aug-jacobson}`). -/
theorem cmOriginEval_surjective : Function.Surjective (cmOriginEval R a b) :=
  cmOriginEval_rightInverse.surjective

/-- Every Serre–Tate coordinate vanishes at the CM origin (`\label{prop:st-aug-jacobson}`). -/
theorem cmOriginEval_serreTateVar (i : Fin a) (j : Fin b) :
    cmOriginEval R a b (serreTateVar R a b i j) = 0 := by
  rw [cmOriginEval_apply, serreTateVar_def, MvPowerSeries.constantCoeff_X]

/-- Membership in `cmAugIdeal R a b` holds iff the constant coefficient vanishes
(`\label{prop:st-aug-jacobson}`). -/
theorem mem_cmAugIdeal_iff (f : SerreTateRing R a b) :
    f ∈ cmAugIdeal R a b ↔ MvPowerSeries.constantCoeff f = 0 := RingHom.mem_ker

/-- Membership in `cmAugIdeal R a b` characterized via `cmOriginEval`
(`\label{prop:st-aug-jacobson}`). -/
theorem mem_cmAugIdeal_iff_cmOriginEval (f : SerreTateRing R a b) :
    f ∈ cmAugIdeal R a b ↔ cmOriginEval R a b f = 0 := RingHom.mem_ker

/-- Membership in `cmAugIdeal R a b` via vanishing of the `0`-th coefficient
(`\label{prop:st-aug-jacobson}`). -/
theorem mem_cmAugIdeal_iff_coeff_zero (f : SerreTateRing R a b) :
    f ∈ cmAugIdeal R a b ↔ MvPowerSeries.coeff 0 f = 0 := by
  rw [mem_cmAugIdeal_iff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Every Serre–Tate coordinate lies in `cmAugIdeal R a b` (`\label{prop:st-aug-jacobson}`). -/
theorem serreTateVar_mem_cmAugIdeal (i : Fin a) (j : Fin b) :
    serreTateVar R a b i j ∈ cmAugIdeal R a b := by
  rw [mem_cmAugIdeal_iff_cmOriginEval, cmOriginEval_serreTateVar]

/-- Positive powers of Serre–Tate coordinates lie in `cmAugIdeal R a b`
(`\label{prop:st-aug-jacobson}`). -/
theorem serreTateVar_pow_mem_cmAugIdeal (i : Fin a) (j : Fin b) {k : ℕ} (hk : 1 ≤ k) :
    serreTateVar R a b i j ^ k ∈ cmAugIdeal R a b :=
  Ideal.pow_mem_of_mem (cmAugIdeal R a b) (serreTateVar_mem_cmAugIdeal i j) k hk

/-- Subtracting `C (cmOriginEval R a b f)` projects `f` into `cmAugIdeal R a b`
(`\label{prop:st-aug-jacobson}`). -/
theorem sub_C_cmOriginEval_mem_cmAugIdeal (f : SerreTateRing R a b) :
    f - MvPowerSeries.C (cmOriginEval R a b f) ∈ cmAugIdeal R a b := by
  rw [mem_cmAugIdeal_iff_cmOriginEval, map_sub, cmOriginEval_C, sub_self]

/-- Canonical augmentation decomposition $f = c(\varepsilon_0(f)) + (f - c(\varepsilon_0(f)))$
(`\label{prop:st-aug-jacobson}`). -/
theorem eq_C_cmOriginEval_add_sub (f : SerreTateRing R a b) :
    f = MvPowerSeries.C (cmOriginEval R a b f) +
      (f - MvPowerSeries.C (cmOriginEval R a b f)) := by abel

/-- Vanishing order at least `1` holds iff `f ∈ cmAugIdeal R a b`
(`\label{prop:st-aug-jacobson}`). -/
theorem one_le_order_iff_mem_cmAugIdeal (f : SerreTateRing R a b) :
    1 ≤ f.order ↔ f ∈ cmAugIdeal R a b := by
  rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero, mem_cmAugIdeal_iff]

/-- The ideal spanned by all `serreTateVar` coordinates lies in `cmAugIdeal R a b`
(`\label{prop:st-aug-jacobson}`). -/
theorem span_serreTateVar_le_cmAugIdeal :
    Ideal.span (Set.range fun p : Fin a × Fin b ↦ serreTateVar R a b p.1 p.2) ≤
      cmAugIdeal R a b := by
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  exact serreTateVar_mem_cmAugIdeal p.1 p.2

/-- Over a nontrivial ring `R`, `cmAugIdeal R a b` is proper (`\label{prop:st-aug-jacobson}`). -/
theorem cmAugIdeal_ne_top [Nontrivial R] : cmAugIdeal R a b ≠ ⊤ := by
  intro htop
  have h1 : (1 : SerreTateRing R a b) ∈ cmAugIdeal R a b := htop ▸ Submodule.mem_top
  rw [mem_cmAugIdeal_iff, map_one] at h1
  exact one_ne_zero h1

/-- Invertibility in `SerreTateRing R a b` is equivalent to invertibility at the CM origin
(`\label{prop:st-aug-jacobson}`). -/
theorem isUnit_iff_isUnit_cmOriginEval (f : SerreTateRing R a b) :
    IsUnit f ↔ IsUnit (cmOriginEval R a b f) := MvPowerSeries.isUnit_iff_constantCoeff

/-- For `g ∈ cmAugIdeal R a b` and `h`, `1 + g * h` is a unit (`\label{prop:st-aug-jacobson}`). -/
theorem isUnit_one_add_mul_of_mem_cmAugIdeal {g : SerreTateRing R a b}
    (hg : g ∈ cmAugIdeal R a b) (h : SerreTateRing R a b) : IsUnit (1 + g * h) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul]
  rw [(mem_cmAugIdeal_iff g).mp hg, zero_mul, add_zero]
  exact isUnit_one

/-- For every `g ∈ cmAugIdeal R a b`, `1 + g` is a unit (`\label{prop:st-aug-jacobson}`). -/
theorem isUnit_one_add_of_mem_cmAugIdeal {g : SerreTateRing R a b}
    (hg : g ∈ cmAugIdeal R a b) : IsUnit (1 + g) := by
  simpa only [mul_one] using isUnit_one_add_mul_of_mem_cmAugIdeal hg 1

/-- For every `g ∈ cmAugIdeal R a b`, `1 - g` is a unit (`\label{prop:st-aug-jacobson}`). -/
theorem isUnit_one_sub_of_mem_cmAugIdeal {g : SerreTateRing R a b}
    (hg : g ∈ cmAugIdeal R a b) : IsUnit (1 - g) := by
  rw [sub_eq_add_neg]
  exact isUnit_one_add_of_mem_cmAugIdeal ((cmAugIdeal R a b).neg_mem hg)

/-- Adding `g ∈ cmAugIdeal R a b` to an invertible scalar `C u` gives a unit
(`\label{prop:st-aug-jacobson}`). -/
theorem isUnit_C_add_of_mem_cmAugIdeal {u : R} (hu : IsUnit u) {g : SerreTateRing R a b}
    (hg : g ∈ cmAugIdeal R a b) : IsUnit (MvPowerSeries.C u + g) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, MvPowerSeries.constantCoeff_C]
  rw [(mem_cmAugIdeal_iff g).mp hg, add_zero]
  exact hu

/-- Containment of `cmAugIdeal R a b` in `Ideal.jacobson ⊥` (`\label{prop:st-aug-jacobson}`). -/
theorem cmAugIdeal_le_jacobson_bot :
    cmAugIdeal R a b ≤ Ideal.jacobson (⊥ : Ideal (SerreTateRing R a b)) := by
  intro g hg
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hunit : IsUnit (y * g + 1) := by
    rw [add_comm, mul_comm]
    exact isUnit_one_add_mul_of_mem_cmAugIdeal hg y
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹, ?_⟩
  rw [Ideal.mem_bot]
  have hcalc : (↑u⁻¹ : SerreTateRing R a b) * y * g + ↑u⁻¹ - 1 =
      (↑u⁻¹ : SerreTateRing R a b) * (y * g + 1) - 1 := by ring
  rw [hcalc, ← hu, Units.inv_mul, sub_self]

/-- **Jacobson radical containment** (`\label{prop:st-aug-jacobson}`). -/
theorem cmAugIdeal_le_jacobson :
    cmAugIdeal R a b ≤ Ring.jacobson (SerreTateRing R a b) := by
  rw [← Ideal.jacobson_bot]
  exact cmAugIdeal_le_jacobson_bot

/-- Below total degree `N`, `serreTateTrunc R a b N f` agrees with `f`
(`\label{thm:st-krull-separation}`). -/
theorem coeff_serreTateTrunc_of_lt {N : ℕ} {ν : (Fin a × Fin b) →₀ ℕ} (hν : ν.degree < N)
    (f : SerreTateRing R a b) :
    (serreTateTrunc R a b N f).coeff ν = MvPowerSeries.coeff ν f :=
  MvPowerSeries.coeff_truncTotal f hν

/-- At total degree `≥ N`, `serreTateTrunc R a b N f` vanishes
(`\label{thm:st-krull-separation}`). -/
theorem coeff_serreTateTrunc_of_le {N : ℕ} {ν : (Fin a × Fin b) →₀ ℕ} (hν : N ≤ ν.degree)
    (f : SerreTateRing R a b) : (serreTateTrunc R a b N f).coeff ν = 0 :=
  MvPowerSeries.coeff_truncTotal_eq_zero f hν

/-- Exact if-then-else formula for `(serreTateTrunc R a b N f).coeff ν`
(`\label{thm:st-krull-separation}`). -/
theorem coeff_serreTateTrunc_eq_ite (N : ℕ) (ν : (Fin a × Fin b) →₀ ℕ)
    (f : SerreTateRing R a b) :
    (serreTateTrunc R a b N f).coeff ν =
      if ν.degree < N then MvPowerSeries.coeff ν f else 0 :=
  MvPowerSeries.coeff_truncTotal_eq_ite f

/-- `serreTateTrunc R a b N f = 0` iff all coefficients of total degree `< N` vanish
(`\label{thm:st-krull-separation}`). -/
theorem serreTateTrunc_eq_zero_iff (N : ℕ) (f : SerreTateRing R a b) :
    serreTateTrunc R a b N f = 0 ↔
      ∀ ν : (Fin a × Fin b) →₀ ℕ, ν.degree < N → MvPowerSeries.coeff ν f = 0 := by
  constructor
  · intro h ν hν
    rw [← coeff_serreTateTrunc_of_lt hν f, h]
    simp
  · intro h
    ext ν
    rw [coeff_serreTateTrunc_eq_ite]
    by_cases hν : ν.degree < N
    · simp [hν, h ν hν]
    · simp [hν]

/-- `(N : ℕ∞) ≤ f.order` iff `serreTateTrunc R a b N f = 0` (`\label{thm:st-krull-separation}`). -/
theorem le_order_iff_serreTateTrunc_eq_zero (N : ℕ) (f : SerreTateRing R a b) :
    (N : ℕ∞) ≤ f.order ↔ serreTateTrunc R a b N f = 0 := by
  rw [MvPowerSeries.le_order_iff, serreTateTrunc_eq_zero_iff]
  exact ⟨fun h ν hν ↦ h ν (Nat.cast_lt.mpr hν), fun h ν hν ↦ h ν (Nat.cast_lt.mp hν)⟩

/-- Vanishing of all coefficients below every total degree `N` implies `f = 0`
(`\label{thm:st-krull-separation}`). -/
theorem eq_zero_of_forall_coeff_degree_lt_eq_zero {f : SerreTateRing R a b}
    (hf : ∀ (N : ℕ) (ν : (Fin a × Fin b) →₀ ℕ), ν.degree < N → MvPowerSeries.coeff ν f = 0) :
    f = 0 := by
  refine MvPowerSeries.ext fun ν ↦ ?_
  rw [map_zero]
  exact hf (ν.degree + 1) ν (Nat.lt_succ_self ν.degree)

/-- **Krull–Serre–Tate formal neighborhood separation** (`\label{thm:st-krull-separation}`). -/
theorem eq_zero_of_forall_trunc_eq_zero {f : SerreTateRing R a b}
    (hf : ∀ N : ℕ, serreTateTrunc R a b N f = 0) : f = 0 :=
  eq_zero_of_forall_coeff_degree_lt_eq_zero fun N ν hν ↦
    (serreTateTrunc_eq_zero_iff N f).mp (hf N) ν hν

/-- Truncation extensionality on `SerreTateRing R a b` (`\label{thm:st-krull-separation}`). -/
theorem ext_serreTateTrunc {f g : SerreTateRing R a b} :
    f = g ↔ ∀ N : ℕ, serreTateTrunc R a b N f = serreTateTrunc R a b N g := by
  refine ⟨fun h N ↦ h ▸ rfl, fun h ↦ sub_eq_zero.mp ?_⟩
  refine eq_zero_of_forall_trunc_eq_zero fun N ↦ ?_
  rw [map_sub, h N, sub_self]

/-- Every element of `cmAugIdeal R a b ^ N` has vanishing order `≥ N`
(`\label{thm:st-krull-separation}`). -/
theorem nat_le_order_of_mem_cmAugIdeal_pow :
    ∀ {N : ℕ} {f : SerreTateRing R a b}, f ∈ cmAugIdeal R a b ^ N → (N : ℕ∞) ≤ f.order
  | 0, _, _ => by simp
  | N + 1, f, hf => by
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ (fun _ _ hx hy ↦ MvPowerSeries.le_order_add hx hy)
      intro x hx y hy
      calc
        ((N + 1 : ℕ) : ℕ∞) = (N : ℕ∞) + 1 := Nat.cast_add_one N
        _ ≤ x.order + y.order :=
          add_le_add (nat_le_order_of_mem_cmAugIdeal_pow hx)
            ((one_le_order_iff_mem_cmAugIdeal y).mpr hy)
        _ ≤ (x * y).order := MvPowerSeries.le_order_mul

/-- Elements of `cmAugIdeal R a b ^ N` have zero order-`N` truncation
(`\label{thm:st-krull-separation}`). -/
theorem serreTateTrunc_eq_zero_of_mem_cmAugIdeal_pow {N : ℕ} {f : SerreTateRing R a b}
    (hf : f ∈ cmAugIdeal R a b ^ N) : serreTateTrunc R a b N f = 0 :=
  (le_order_iff_serreTateTrunc_eq_zero N f).mp (nat_le_order_of_mem_cmAugIdeal_pow hf)

/-- **Krull intersection theorem on `SerreTateRing R a b`** (`\label{thm:st-krull-separation}`). -/
theorem eq_zero_of_forall_mem_cmAugIdeal_pow {f : SerreTateRing R a b}
    (hf : ∀ N : ℕ, f ∈ cmAugIdeal R a b ^ N) : f = 0 :=
  eq_zero_of_forall_trunc_eq_zero fun N ↦ serreTateTrunc_eq_zero_of_mem_cmAugIdeal_pow (hf N)

/-- $\bigcap_{N \ge 0} \mathfrak{m}_0^N = \bot$ (`\label{thm:st-krull-separation}`). -/
theorem iInf_cmAugIdeal_pow_eq_bot : (⨅ N : ℕ, cmAugIdeal R a b ^ N) = ⊥ :=
  eq_bot_iff.mpr fun _ hf ↦ Ideal.mem_bot.mpr
    (eq_zero_of_forall_mem_cmAugIdeal_pow (Ideal.mem_iInf.mp hf))

end AugmentationAndKrull

/-! ### 2. Hasse–Schmidt Differential Operators and Origin Taylor Coefficient Recovery -/

section HasseTaylorDefs

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- The `ν`-th Hasse–Schmidt differential operator $\Delta_\nu$ on `SerreTateRing R a b`
(`\label{def:st-taylor-origin}`). -/
def serreTateHasseDeriv (ν : (Fin a × Fin b) →₀ ℕ) :
    SerreTateRing R a b →ₗ[R] SerreTateRing R a b := MvPowerSeries.hasseDeriv ν

/-- Definitional unfolding of `serreTateHasseDeriv` (`\label{def:st-taylor-origin}`). -/
theorem serreTateHasseDeriv_def (ν : (Fin a × Fin b) →₀ ℕ) :
    serreTateHasseDeriv R a b ν = MvPowerSeries.hasseDeriv ν := rfl

/-- Coordinate divided partial derivative $\Delta_{i,j}^{(k)} = \Delta_{k e_{(i,j)}}$ along the
`(i, j)`-th Serre–Tate parameter (`\label{def:st-taylor-origin}`). -/
def coordHasseDeriv (i : Fin a) (j : Fin b) (k : ℕ) (f : SerreTateRing R a b) :
    SerreTateRing R a b := MvPowerSeries.hasseDeriv (Finsupp.single (i, j) k) f

/-- Definitional unfolding of `coordHasseDeriv` (`\label{def:st-taylor-origin}`). -/
theorem coordHasseDeriv_def (i : Fin a) (j : Fin b) (k : ℕ) (f : SerreTateRing R a b) :
    coordHasseDeriv R a b i j k f = MvPowerSeries.hasseDeriv (Finsupp.single (i, j) k) f := rfl

end HasseTaylorDefs

/-- Origin Taylor coefficient functional $\tau_\nu(f) = \varepsilon_0(\Delta_\nu f)$
(`\label{def:st-taylor-origin}`). -/
def taylorCoeffAtOrigin {R : Type*} [CommRing R] {a b : ℕ}
    (ν : (Fin a × Fin b) →₀ ℕ) (f : MvPowerSeries (Fin a × Fin b) R) : R :=
  MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν f)

section HasseTaylorLinearMap

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- `R`-linear map bundling `taylorCoeffAtOrigin ν` on `SerreTateRing R a b`
(`\label{def:st-taylor-origin}`). -/
def taylorAtOriginLinearMap (ν : (Fin a × Fin b) →₀ ℕ) : SerreTateRing R a b →ₗ[R] R where
  toFun := taylorCoeffAtOrigin ν
  map_add' f g := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν (f + g)) =
      MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν f) +
        MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν g)
    rw [map_add, map_add]
  map_smul' r f := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν (r • f)) =
      r • MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν f)
    rw [map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C, smul_eq_mul]

end HasseTaylorLinearMap

section HasseTaylorOrigin

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Definitional unfolding of `taylorCoeffAtOrigin` (`\label{def:st-taylor-origin}`). -/
theorem taylorCoeffAtOrigin_def (ν : (Fin a × Fin b) →₀ ℕ)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν f = MvPowerSeries.constantCoeff (MvPowerSeries.hasseDeriv ν f) := rfl

/-- Expression of `taylorCoeffAtOrigin` via `cmOriginEval` and `serreTateHasseDeriv`
(`\label{def:st-taylor-origin}`). -/
theorem taylorCoeffAtOrigin_eq_cmOriginEval_serreTateHasseDeriv (ν : (Fin a × Fin b) →₀ ℕ)
    (f : SerreTateRing R a b) :
    taylorCoeffAtOrigin ν f = cmOriginEval R a b (serreTateHasseDeriv R a b ν f) := rfl

/-- Pointwise evaluation of `taylorAtOriginLinearMap` (`\label{def:st-taylor-origin}`). -/
theorem taylorAtOriginLinearMap_apply (ν : (Fin a × Fin b) →₀ ℕ) (f : SerreTateRing R a b) :
    taylorAtOriginLinearMap R a b ν f = taylorCoeffAtOrigin ν f := rfl

/-- The `0`-th coordinate divided derivative is the identity (`\label{def:st-taylor-origin}`). -/
@[scoped simp]
theorem coordHasseDeriv_zero (i : Fin a) (j : Fin b) (f : SerreTateRing R a b) :
    coordHasseDeriv R a b i j 0 f = f := by
  rw [coordHasseDeriv_def, Finsupp.single_zero, MvPowerSeries.hasseDeriv_zero, LinearMap.id_apply]

/-- **Exact origin Taylor recovery**: `taylorCoeffAtOrigin ν f = MvPowerSeries.coeff ν f`
(`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_eq_coeff (ν : (Fin a × Fin b) →₀ ℕ)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν f = MvPowerSeries.coeff ν f := by
  rw [taylorCoeffAtOrigin_def, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [MvPowerSeries.coeff_hasseDeriv, zero_add]
  have hprod : (ν.prod fun p k ↦ ((0 : (Fin a × Fin b) →₀ ℕ) p + k).choose k) = 1 :=
    Finset.prod_eq_one fun p _ ↦ by simp
  rw [hprod, Nat.cast_one, one_mul]

/-- Origin Taylor coefficient of `0` (`\label{thm:st-taylor-recovery}`). -/
@[scoped simp]
theorem taylorCoeffAtOrigin_zero (ν : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin ν (0 : MvPowerSeries (Fin a × Fin b) R) = 0 := by
  rw [taylorCoeffAtOrigin_eq_coeff, map_zero]

/-- At `0`, `taylorCoeffAtOrigin 0 f = cmOriginEval R a b f` (`\label{thm:st-taylor-recovery}`). -/
@[scoped simp]
theorem taylorCoeffAtOrigin_zero_index (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin 0 f = cmOriginEval R a b f := by
  rw [taylorCoeffAtOrigin_eq_coeff, cmOriginEval_eq_coeff_zero]

/-- Additivity of `taylorCoeffAtOrigin` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_add (ν : (Fin a × Fin b) →₀ ℕ)
    (f g : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν (f + g) = taylorCoeffAtOrigin ν f + taylorCoeffAtOrigin ν g := by
  rw [taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff]
  exact map_add (MvPowerSeries.coeff ν) f g

/-- Subtraction compatibility of `taylorCoeffAtOrigin` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_sub (ν : (Fin a × Fin b) →₀ ℕ)
    (f g : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν (f - g) = taylorCoeffAtOrigin ν f - taylorCoeffAtOrigin ν g := by
  rw [taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff]
  exact map_sub (MvPowerSeries.coeff ν) f g

/-- Negation compatibility of `taylorCoeffAtOrigin` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_neg (ν : (Fin a × Fin b) →₀ ℕ)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν (-f) = -taylorCoeffAtOrigin ν f := by
  rw [taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff, map_neg]

/-- Scalar compatibility of `taylorCoeffAtOrigin` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_smul (ν : (Fin a × Fin b) →₀ ℕ) (r : R)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν (r • f) = r * taylorCoeffAtOrigin ν f := by
  rw [taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff, map_smul, smul_eq_mul]

/-- Origin Taylor coefficients of `monomial μ r` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_monomial (ν μ : (Fin a × Fin b) →₀ ℕ) (r : R) :
    taylorCoeffAtOrigin ν (MvPowerSeries.monomial μ r : MvPowerSeries (Fin a × Fin b) R) =
      if ν = μ then r else 0 := by
  rw [taylorCoeffAtOrigin_eq_coeff, MvPowerSeries.coeff_monomial]

/-- Origin Taylor coefficients of `MvPowerSeries.C r` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_C (ν : (Fin a × Fin b) →₀ ℕ) (r : R) :
    taylorCoeffAtOrigin ν (MvPowerSeries.C r : MvPowerSeries (Fin a × Fin b) R) =
      if ν = 0 then r else 0 := by
  rw [taylorCoeffAtOrigin_eq_coeff, MvPowerSeries.coeff_C]

/-- Origin Taylor coefficients of `1` (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_one (ν : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin ν (1 : MvPowerSeries (Fin a × Fin b) R) = if ν = 0 then 1 else 0 := by
  rw [taylorCoeffAtOrigin_eq_coeff, MvPowerSeries.coeff_one]

/-- Origin Taylor coefficients of a coordinate power (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_serreTateVar_pow (ν : (Fin a × Fin b) →₀ ℕ) (i : Fin a) (j : Fin b)
    (k : ℕ) :
    taylorCoeffAtOrigin ν (serreTateVar R a b i j ^ k) =
      if ν = Finsupp.single (i, j) k then 1 else 0 := by
  rw [serreTateVar_def, MvPowerSeries.X_pow_eq, taylorCoeffAtOrigin_monomial]

/-- Origin Taylor coefficients of a coerced polynomial (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_coe_mvPolynomial (ν : (Fin a × Fin b) →₀ ℕ)
    (P : MvPolynomial (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν (P : MvPowerSeries (Fin a × Fin b) R) = P.coeff ν := by
  rw [taylorCoeffAtOrigin_eq_coeff, MvPolynomial.coeff_coe]

/-- Base-change naturality of `taylorCoeffAtOrigin` (`\label{thm:st-taylor-recovery}`). -/
theorem map_taylorCoeffAtOrigin {S : Type*} [CommRing S] (φ : R →+* S)
    (ν : (Fin a × Fin b) →₀ ℕ) (f : MvPowerSeries (Fin a × Fin b) R) :
    φ (taylorCoeffAtOrigin ν f) = taylorCoeffAtOrigin ν (MvPowerSeries.map φ f) := by
  rw [taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff, MvPowerSeries.coeff_map]

/-- **Characteristic-free Hasse–Schmidt jet faithfulness**: `f = g` iff all origin Taylor
coefficients agree (`\label{thm:st-taylor-recovery}`, `\label{rem:st-igusa-qexp}`). -/
theorem ext_taylorCoeffAtOrigin {f g : MvPowerSeries (Fin a × Fin b) R} :
    f = g ↔ ∀ ν : (Fin a × Fin b) →₀ ℕ, taylorCoeffAtOrigin ν f = taylorCoeffAtOrigin ν g := by
  constructor
  · intro h ν
    rw [h]
  · intro h
    refine MvPowerSeries.ext fun ν ↦ ?_
    rw [← taylorCoeffAtOrigin_eq_coeff, ← taylorCoeffAtOrigin_eq_coeff]
    exact h ν

/-- `f = 0` iff all origin Taylor coefficients vanish (`\label{thm:st-taylor-recovery}`). -/
theorem eq_zero_iff_forall_taylorCoeffAtOrigin_eq_zero {f : MvPowerSeries (Fin a × Fin b) R} :
    f = 0 ↔ ∀ ν : (Fin a × Fin b) →₀ ℕ, taylorCoeffAtOrigin ν f = 0 := by
  rw [ext_taylorCoeffAtOrigin]
  simp only [taylorCoeffAtOrigin_zero]

/-- Membership in `cmAugIdeal R a b` via `taylorCoeffAtOrigin 0`
(`\label{thm:st-taylor-recovery}`). -/
theorem mem_cmAugIdeal_iff_taylorCoeffAtOrigin_zero (f : SerreTateRing R a b) :
    f ∈ cmAugIdeal R a b ↔ taylorCoeffAtOrigin 0 f = 0 := by
  rw [mem_cmAugIdeal_iff_cmOriginEval, taylorCoeffAtOrigin_zero_index]

/-- Vanishing order `≥ N` characterized via `taylorCoeffAtOrigin`
(`\label{thm:st-taylor-recovery}`). -/
theorem le_order_iff_taylorCoeffAtOrigin_eq_zero (N : ℕ) (f : SerreTateRing R a b) :
    (N : ℕ∞) ≤ f.order ↔
      ∀ ν : (Fin a × Fin b) →₀ ℕ, ν.degree < N → taylorCoeffAtOrigin ν f = 0 := by
  rw [le_order_iff_serreTateTrunc_eq_zero, serreTateTrunc_eq_zero_iff]
  simp_rw [taylorCoeffAtOrigin_eq_coeff]

/-- **Origin Leibniz Taylor formula** (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_mul (ν : (Fin a × Fin b) →₀ ℕ)
    (f g : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin ν (f * g) =
      ∑ x ∈ Finset.antidiagonal ν, taylorCoeffAtOrigin x.1 f * taylorCoeffAtOrigin x.2 g := by
  rw [taylorCoeffAtOrigin_def, MvPowerSeries.hasseDeriv_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, ← taylorCoeffAtOrigin_def, ← taylorCoeffAtOrigin_def]

/-- Pointwise commutativity of `MvPowerSeries.hasseDeriv` (`\label{thm:st-taylor-recovery}`). -/
theorem hasseDeriv_hasseDeriv_comm (μ ν : (Fin a × Fin b) →₀ ℕ)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    MvPowerSeries.hasseDeriv μ (MvPowerSeries.hasseDeriv ν f) =
      MvPowerSeries.hasseDeriv ν (MvPowerSeries.hasseDeriv μ f) :=
  LinearMap.congr_fun (MvPowerSeries.hasseDeriv_comm μ ν) f

/-- Pointwise commutativity of `serreTateHasseDeriv` (`\label{thm:st-taylor-recovery}`). -/
theorem serreTateHasseDeriv_comm (μ ν : (Fin a × Fin b) →₀ ℕ) (f : SerreTateRing R a b) :
    serreTateHasseDeriv R a b μ (serreTateHasseDeriv R a b ν f) =
      serreTateHasseDeriv R a b ν (serreTateHasseDeriv R a b μ f) :=
  hasseDeriv_hasseDeriv_comm μ ν f

/-- **Hasse–Schmidt composition weight** on `MvPowerSeries (Fin a × Fin b) R`
(`\label{thm:st-taylor-recovery}`). -/
theorem hasseDeriv_comp_fintype_weight (μ ν : (Fin a × Fin b) →₀ ℕ)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    MvPowerSeries.hasseDeriv μ (MvPowerSeries.hasseDeriv ν f) =
      (∏ p : Fin a × Fin b, (μ p + ν p).choose (μ p)) •
        MvPowerSeries.hasseDeriv (μ + ν) f := by
  have hcomp := LinearMap.congr_fun (MvPowerSeries.hasseDeriv_comp (R := R) μ ν) f
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, Finsupp.prod_fintype μ (fun p k ↦ (k + ν p).choose k) (fun p ↦ by simp)]

/-- Composition formula for `serreTateHasseDeriv` (`\label{thm:st-taylor-recovery}`). -/
theorem serreTateHasseDeriv_comp_apply (μ ν : (Fin a × Fin b) →₀ ℕ) (f : SerreTateRing R a b) :
    serreTateHasseDeriv R a b μ (serreTateHasseDeriv R a b ν f) =
      (∏ p : Fin a × Fin b, (μ p + ν p).choose (μ p)) •
        serreTateHasseDeriv R a b (μ + ν) f :=
  hasseDeriv_comp_fintype_weight μ ν f

/-- Origin Taylor coefficient of `MvPowerSeries.hasseDeriv ν f`
(`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_hasseDeriv (μ ν : (Fin a × Fin b) →₀ ℕ)
    (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin μ (MvPowerSeries.hasseDeriv ν f) =
      (∏ p : Fin a × Fin b, (μ p + ν p).choose (μ p)) •
        taylorCoeffAtOrigin (μ + ν) f := by
  rw [taylorCoeffAtOrigin_def, hasseDeriv_comp_fintype_weight, map_nsmul, taylorCoeffAtOrigin_def]

/-- Disjointly supported `serreTateHasseDeriv` operators compose without prefactor
(`\label{thm:st-taylor-recovery}`). -/
theorem serreTateHasseDeriv_apply_of_disjoint {μ ν : (Fin a × Fin b) →₀ ℕ}
    (hdisj : Disjoint μ.support ν.support) (f : SerreTateRing R a b) :
    serreTateHasseDeriv R a b μ (serreTateHasseDeriv R a b ν f) =
      serreTateHasseDeriv R a b (μ + ν) f := by
  rw [serreTateHasseDeriv_comp_apply]
  have h1 : (∏ p : Fin a × Fin b, (μ p + ν p).choose (μ p)) = 1 := by
    refine Finset.prod_eq_one fun p _ ↦ ?_
    by_cases hp : p ∈ μ.support
    · rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)]
      rw [add_zero, Nat.choose_self]
    · rw [Finsupp.notMem_support_iff.mp hp, zero_add, Nat.choose_zero_right]
  rw [h1, one_smul]

/-- Disjoint-support composition at the origin (`\label{thm:st-taylor-recovery}`). -/
theorem taylorCoeffAtOrigin_hasseDeriv_of_disjoint {μ ν : (Fin a × Fin b) →₀ ℕ}
    (hdisj : Disjoint μ.support ν.support) (f : MvPowerSeries (Fin a × Fin b) R) :
    taylorCoeffAtOrigin μ (MvPowerSeries.hasseDeriv ν f) =
      taylorCoeffAtOrigin (μ + ν) f := by
  rw [taylorCoeffAtOrigin_def, ← serreTateHasseDeriv_def, ← serreTateHasseDeriv_def]
  rw [serreTateHasseDeriv_apply_of_disjoint hdisj, serreTateHasseDeriv_def]
  rfl

/-- First-order `coordHasseDeriv` coincides with `pderiv` (`\label{thm:st-taylor-recovery}`). -/
theorem coordHasseDeriv_one_eq_pderiv (i : Fin a) (j : Fin b) (f : SerreTateRing R a b) :
    coordHasseDeriv R a b i j 1 f = MvPowerSeries.pderiv (i, j) f := by
  rw [coordHasseDeriv_def, MvPowerSeries.hasseDeriv_single_one]

/-- Factorial comparison $k!\,\Delta_{i,j}^{(k)} f = \partial_{i,j}^k f$
(`\label{thm:st-taylor-recovery}`). -/
theorem factorial_smul_coordHasseDeriv (i : Fin a) (j : Fin b) (k : ℕ)
    (f : SerreTateRing R a b) :
    k.factorial • coordHasseDeriv R a b i j k f = (MvPowerSeries.pderiv (i, j))^[k] f := by
  rw [coordHasseDeriv_def]
  exact MvPowerSeries.factorial_smul_hasseDeriv_single (i, j) k f

/-- Factorial relation at the CM origin (`\label{thm:st-taylor-recovery}`). -/
theorem factorial_smul_taylorCoeffAtOrigin_single (i : Fin a) (j : Fin b) (k : ℕ)
    (f : SerreTateRing R a b) :
    k.factorial • taylorCoeffAtOrigin (Finsupp.single (i, j) k) f =
      cmOriginEval R a b ((MvPowerSeries.pderiv (i, j))^[k] f) := by
  rw [← factorial_smul_coordHasseDeriv i j k f, coordHasseDeriv_def, cmOriginEval_apply]
  rw [map_nsmul, taylorCoeffAtOrigin_def]

end HasseTaylorOrigin

/-! ### 3. Formal Torus Characters, Binomial Taylor Expansion, and Formal Group Frobenius -/

section TorusCharDefs

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- Formal torus character $\chi_\beta = j_{\mathbf{1}}(X^\beta)$ (`\label{def:st-torus-char}`). -/
def torusCharSeries (β : (Fin a × Fin b) →₀ ℕ) : MvPowerSeries (Fin a × Fin b) R :=
  MvPolynomial.hasseJetAtHom (fun _ ↦ (1 : R)) (MvPolynomial.monomial β 1)

/-- Definitional unfolding of `torusCharSeries` (`\label{def:st-torus-char}`). -/
theorem torusCharSeries_def (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b β =
      MvPolynomial.hasseJetAtHom (fun _ ↦ (1 : R)) (MvPolynomial.monomial β 1) := rfl

/-- Explicit shifted-coordinate product $\widetilde{\chi}_\beta = \prod_{p \in \mathrm{supp}(\beta)}
(1 + T_p)^{\beta_p}$ (`\label{def:st-torus-char}`). -/
def torusCharProd (β : (Fin a × Fin b) →₀ ℕ) : MvPowerSeries (Fin a × Fin b) R :=
  ∏ p ∈ β.support, (1 + MvPowerSeries.X p) ^ (β p)

/-- Definitional unfolding of `torusCharProd` (`\label{def:st-torus-char}`). -/
theorem torusCharProd_def (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharProd R a b β = ∏ p ∈ β.support, (1 + MvPowerSeries.X p) ^ (β p) := rfl

end TorusCharDefs

section TorusCharLaws

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- **Equivalence of jet and product definitions** (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_eq_torusCharProd (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b β = torusCharProd R a b β := by
  rw [torusCharSeries_def, torusCharProd_def, ← MvPolynomial.prod_X_pow_eq_monomial, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_pow, MvPolynomial.hasseJetAtHom_eq_coe_taylor, MvPolynomial.taylor_X]
  simp [add_comm]

/-- Support-product expansion of `torusCharSeries` (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_eq_support_prod (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b β = ∏ p ∈ β.support, (1 + MvPowerSeries.X p) ^ (β p) := by
  rw [torusCharSeries_eq_torusCharProd, torusCharProd_def]

/-- Full matrix-product expansion of `torusCharSeries` (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_eq_fintype_prod (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b β = ∏ p : Fin a × Fin b, (1 + MvPowerSeries.X p) ^ (β p) := by
  rw [torusCharSeries_eq_support_prod]
  exact Finsupp.prod_fintype β (fun p k ↦ (1 + MvPowerSeries.X p) ^ k) (fun _ ↦ pow_zero _)

/-- Single-coordinate specialization $\chi_{m e_{(i,j)}} = (1 + T_{i,j})^m$
(`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_single (i : Fin a) (j : Fin b) (m : ℕ) :
    torusCharSeries R a b (Finsupp.single (i, j) m) = (1 + serreTateVar R a b i j) ^ m := by
  rw [torusCharSeries_eq_support_prod, serreTateVar_def]
  exact Finsupp.prod_single_index (h := fun p k ↦ (1 + MvPowerSeries.X p) ^ k) (pow_zero _)

/-- Trivial character law `torusCharSeries R a b 0 = 1` (`\label{thm:st-torus-char-laws}`). -/
@[scoped simp]
theorem torusCharSeries_zero : torusCharSeries R a b 0 = 1 := by
  rw [torusCharSeries_def, MvPolynomial.monomial_zero', map_one, map_one]

/-- Trivial product character law `torusCharProd R a b 0 = 1` (`\label{thm:st-torus-char-laws}`). -/
@[scoped simp]
theorem torusCharProd_zero : torusCharProd R a b 0 = 1 := by
  rw [← torusCharSeries_eq_torusCharProd, torusCharSeries_zero]

/-- Multiplicative character law $\chi_{\beta + \gamma} = \chi_\beta \cdot \chi_\gamma$
(`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_add (β γ : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b (β + γ) = torusCharSeries R a b β * torusCharSeries R a b γ := by
  rw [torusCharSeries_def, torusCharSeries_def, torusCharSeries_def]
  have hmon : (MvPolynomial.monomial (β + γ) (1 : R)) =
      MvPolynomial.monomial β 1 * MvPolynomial.monomial γ 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon, map_mul]

/-- Scaling `β` by `n : ℕ` raises `torusCharSeries` to the `n`-th power
(`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_nsmul (n : ℕ) (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b (n • β) = torusCharSeries R a b β ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, torusCharSeries_zero]
  | succ n ih => rw [succ_nsmul, torusCharSeries_add, ih, pow_succ]

/-- Finite-sum character law (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_sum {ι : Type*} (s : Finset ι) (β : ι → ((Fin a × Fin b) →₀ ℕ)) :
    torusCharSeries R a b (∑ u ∈ s, β u) = ∏ u ∈ s, torusCharSeries R a b (β u) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, torusCharSeries_zero]
  | insert u s hu ih => rw [Finset.sum_insert hu, Finset.prod_insert hu, torusCharSeries_add, ih]

/-- Base-change naturality of `torusCharSeries` (`\label{thm:st-torus-char-laws}`). -/
theorem map_torusCharSeries {S : Type*} [CommRing S] (φ : R →+* S)
    (β : (Fin a × Fin b) →₀ ℕ) :
    MvPowerSeries.map φ (torusCharSeries R a b β) = torusCharSeries S a b β := by
  rw [torusCharSeries_eq_support_prod, torusCharSeries_eq_support_prod, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_pow, map_add, map_one, MvPowerSeries.map_X]

/-- Every formal torus character evaluates to `1` at the CM origin
(`\label{thm:st-torus-char-laws}`). -/
theorem cmOriginEval_torusCharSeries (β : (Fin a × Fin b) →₀ ℕ) :
    cmOriginEval R a b (torusCharSeries R a b β) = 1 := by
  rw [cmOriginEval_apply, torusCharSeries_def, MvPolynomial.constantCoeff_hasseJetAtHom]
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  exact Finset.prod_eq_one fun _ _ ↦ one_pow _

/-- `torusCharSeries R a b β - 1` lies in `cmAugIdeal R a b` (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharSeries_sub_one_mem_cmAugIdeal (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b β - 1 ∈ cmAugIdeal R a b := by
  rw [mem_cmAugIdeal_iff_cmOriginEval, map_sub, map_one, cmOriginEval_torusCharSeries, sub_self]

/-- Every `torusCharSeries R a b β` is a unit (`\label{thm:st-torus-char-laws}`). -/
theorem isUnit_torusCharSeries (β : (Fin a × Fin b) →₀ ℕ) :
    IsUnit (torusCharSeries R a b β) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, ← cmOriginEval_apply, cmOriginEval_torusCharSeries]
  exact isUnit_one

end TorusCharLaws

section TorusCharUnitDefs

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- Shifted coordinate unit `(1 + X p)ˣ` (`\label{def:st-torus-char}`). -/
def torusCoordUnit (p : Fin a × Fin b) : (SerreTateRing R a b)ˣ :=
  let φ : SerreTateRing R a b := 1 + MvPowerSeries.X p
  have hφ : MvPowerSeries.constantCoeff φ = (1 : Rˣ) := by simp [φ]
  ⟨φ, MvPowerSeries.invOfUnit φ 1, MvPowerSeries.mul_invOfUnit φ 1 hφ,
    MvPowerSeries.invOfUnit_mul φ 1 hφ⟩

/-- Canonical unit attached to `torusCharSeries R a b β` (`\label{def:st-torus-char}`). -/
def torusCharUnit (β : (Fin a × Fin b) →₀ ℕ) : (SerreTateRing R a b)ˣ :=
  let φ : SerreTateRing R a b := torusCharSeries R a b β
  have hφ : MvPowerSeries.constantCoeff φ = (1 : Rˣ) := cmOriginEval_torusCharSeries β
  ⟨φ, MvPowerSeries.invOfUnit φ 1, MvPowerSeries.mul_invOfUnit φ 1 hφ,
    MvPowerSeries.invOfUnit_mul φ 1 hφ⟩

/-- Extension of formal torus characters to the $\mathbb{Z}$-character lattice
`(Fin a × Fin b) →₀ ℤ` (`\label{def:st-torus-char}`). -/
def torusLatticeChar (ℓ : (Fin a × Fin b) →₀ ℤ) : (SerreTateRing R a b)ˣ :=
  ℓ.prod fun p m ↦ torusCoordUnit R a b p ^ m

end TorusCharUnitDefs

section TorusCharBinomial

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Underlying series of `torusCoordUnit R a b p` (`\label{def:st-torus-char}`). -/
theorem val_torusCoordUnit (p : Fin a × Fin b) :
    ((torusCoordUnit R a b p : (SerreTateRing R a b)ˣ) : SerreTateRing R a b) =
      1 + MvPowerSeries.X p := rfl

/-- Underlying series of `torusCharUnit R a b β` (`\label{def:st-torus-char}`). -/
theorem val_torusCharUnit (β : (Fin a × Fin b) →₀ ℕ) :
    ((torusCharUnit R a b β : (SerreTateRing R a b)ˣ) : SerreTateRing R a b) =
      torusCharSeries R a b β := rfl

/-- `torusCharUnit R a b 0 = 1` (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharUnit_zero : torusCharUnit R a b 0 = 1 := by
  ext
  rw [val_torusCharUnit, Units.val_one, torusCharSeries_zero]

/-- `torusCharUnit` maps sums to products (`\label{thm:st-torus-char-laws}`). -/
theorem torusCharUnit_add (β γ : (Fin a × Fin b) →₀ ℕ) :
    torusCharUnit R a b (β + γ) = torusCharUnit R a b β * torusCharUnit R a b γ := by
  ext
  rw [val_torusCharUnit, Units.val_mul, val_torusCharUnit, val_torusCharUnit, torusCharSeries_add]

/-- Definitional unfolding of `torusLatticeChar` (`\label{def:st-torus-char}`). -/
theorem torusLatticeChar_def (ℓ : (Fin a × Fin b) →₀ ℤ) :
    torusLatticeChar R a b ℓ = ℓ.prod fun p m ↦ torusCoordUnit R a b p ^ m := rfl

/-- Zero lattice weight maps to `1` (`\label{thm:st-torus-char-laws}`). -/
@[scoped simp]
theorem torusLatticeChar_zero : torusLatticeChar R a b 0 = 1 := by
  rw [torusLatticeChar_def, Finsupp.prod_zero_index]

/-- Group homomorphism law on the $\mathbb{Z}$-character lattice
(`\label{thm:st-torus-char-laws}`). -/
theorem torusLatticeChar_add (ℓ₁ ℓ₂ : (Fin a × Fin b) →₀ ℤ) :
    torusLatticeChar R a b (ℓ₁ + ℓ₂) =
      torusLatticeChar R a b ℓ₁ * torusLatticeChar R a b ℓ₂ := by
  rw [torusLatticeChar_def, torusLatticeChar_def, torusLatticeChar_def]
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

/-- Inversion law on the $\mathbb{Z}$-character lattice (`\label{thm:st-torus-char-laws}`). -/
theorem torusLatticeChar_neg (ℓ : (Fin a × Fin b) →₀ ℤ) :
    torusLatticeChar R a b (-ℓ) = (torusLatticeChar R a b ℓ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← torusLatticeChar_add, neg_add_cancel, torusLatticeChar_zero]

/-- Subtraction law on the $\mathbb{Z}$-character lattice (`\label{thm:st-torus-char-laws}`). -/
theorem torusLatticeChar_sub (ℓ₁ ℓ₂ : (Fin a × Fin b) →₀ ℤ) :
    torusLatticeChar R a b (ℓ₁ - ℓ₂) =
      torusLatticeChar R a b ℓ₁ * (torusLatticeChar R a b ℓ₂)⁻¹ := by
  rw [sub_eq_add_neg, torusLatticeChar_add, torusLatticeChar_neg]

/-- Compatibility of `torusLatticeChar` with nonnegative multi-indices
(`\label{thm:st-torus-char-laws}`). -/
theorem torusLatticeChar_coe_nat (β : (Fin a × Fin b) →₀ ℕ) :
    ((torusLatticeChar R a b (β.mapRange Int.ofNat rfl) : (SerreTateRing R a b)ˣ) :
      SerreTateRing R a b) = torusCharSeries R a b β := by
  rw [torusLatticeChar_def, torusCharSeries_eq_support_prod]
  rw [Finsupp.prod_mapRange_index (fun _ ↦ zpow_zero _), Finsupp.prod]
  rw [← Units.coeHom_apply, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Units.coeHom_apply, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [val_torusCoordUnit]

/-- **Hasse–Schmidt action on formal torus characters**
(`\label{thm:st-torus-binomial-taylor}`). -/
theorem serreTateHasseDeriv_torusCharSeries (ν β : (Fin a × Fin b) →₀ ℕ) :
    serreTateHasseDeriv R a b ν (torusCharSeries R a b β) =
      (∏ p ∈ β.support ∪ ν.support, ((β p).choose (ν p) : R)) •
        torusCharSeries R a b (β - ν) := by
  rw [serreTateHasseDeriv_def, torusCharSeries_def, torusCharSeries_def]
  rw [MvPolynomial.hasseDeriv_hasseJetAtHom, MvPolynomial.hasseDeriv_monomial, mul_one]
  have hsmul : MvPolynomial.monomial (β - ν) ((ν.prod fun p k ↦ (β p).choose k : ℕ) : R) =
      ((ν.prod fun p k ↦ (β p).choose k : ℕ) : R) •
        (MvPolynomial.monomial (β - ν) (1 : R)) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  have hsub : ν.support ⊆ β.support ∪ ν.support := Finset.subset_union_right
  have hnat : (ν.prod fun p k ↦ (β p).choose k) =
      ∏ p ∈ β.support ∪ ν.support, (β p).choose (ν p) :=
    Finsupp.prod_of_support_subset ν hsub (fun p k ↦ (β p).choose k)
      (fun p _ ↦ Nat.choose_zero_right (β p))
  have hprod : ((ν.prod fun p k ↦ (β p).choose k : ℕ) : R) =
      ∏ p ∈ β.support ∪ ν.support, ((β p).choose (ν p) : R) := by
    rw [hnat, Nat.cast_prod]
  rw [hprod]

/-- Support cutoff for `serreTateHasseDeriv` on `torusCharSeries`
(`\label{thm:st-torus-binomial-taylor}`). -/
theorem serreTateHasseDeriv_torusCharSeries_eq_zero_of_not_le {ν β : (Fin a × Fin b) →₀ ℕ}
    (h : ¬ ν ≤ β) :
    serreTateHasseDeriv R a b ν (torusCharSeries R a b β) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, β p < ν p := by simpa [Finsupp.le_def] using h
  have hp_mem : p ∈ β.support ∪ ν.support :=
    Finset.mem_union_right _
      (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_le (β p) |>.trans_lt hp)))
  rw [serreTateHasseDeriv_torusCharSeries]
  have hzero : (∏ q ∈ β.support ∪ ν.support, ((β q).choose (ν q) : R)) = 0 := by
    refine Finset.prod_eq_zero hp_mem ?_
    rw [Nat.choose_eq_zero_of_lt hp, Nat.cast_zero]
  rw [hzero, zero_smul]

/-- **Exact binomial Taylor formula** (`\label{thm:st-torus-binomial-taylor}`,
`\label{rem:st-igusa-qexp}`). -/
theorem taylorCoeffAtOrigin_torusCharSeries (ν β : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin ν (torusCharSeries R a b β) =
      ∏ p ∈ β.support ∪ ν.support, ((β p).choose (ν p) : R) := by
  rw [taylorCoeffAtOrigin_eq_cmOriginEval_serreTateHasseDeriv, serreTateHasseDeriv_torusCharSeries]
  rw [cmOriginEval_apply, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C]
  rw [← cmOriginEval_apply, cmOriginEval_torusCharSeries, mul_one]

/-- Full matrix-indexed binomial Taylor formula (`\label{thm:st-torus-binomial-taylor}`). -/
theorem taylorCoeffAtOrigin_torusCharSeries_fintype (ν β : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin ν (torusCharSeries R a b β) =
      ∏ p : Fin a × Fin b, ((β p).choose (ν p) : R) := by
  rw [taylorCoeffAtOrigin_torusCharSeries]
  refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  have hpν : p ∉ ν.support := fun h ↦ hp (Finset.mem_union_right _ h)
  rw [Finsupp.notMem_support_iff.mp hpν, Nat.choose_zero_right, Nat.cast_one]

/-- Diagonal normalization `taylorCoeffAtOrigin β (torusCharSeries R a b β) = 1`
(`\label{thm:st-torus-binomial-taylor}`). -/
theorem taylorCoeffAtOrigin_torusCharSeries_self (β : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin β (torusCharSeries R a b β) = 1 := by
  rw [taylorCoeffAtOrigin_torusCharSeries_fintype]
  exact Finset.prod_eq_one fun p _ ↦ by rw [Nat.choose_self, Nat.cast_one]

/-- Support cutoff `taylorCoeffAtOrigin ν (torusCharSeries R a b β) = 0` when `¬ (ν ≤ β)`
(`\label{thm:st-torus-binomial-taylor}`). -/
theorem taylorCoeffAtOrigin_torusCharSeries_eq_zero_of_not_le {ν β : (Fin a × Fin b) →₀ ℕ}
    (h : ¬ ν ≤ β) : taylorCoeffAtOrigin ν (torusCharSeries R a b β) = 0 := by
  rw [taylorCoeffAtOrigin_eq_cmOriginEval_serreTateHasseDeriv]
  rw [serreTateHasseDeriv_torusCharSeries_eq_zero_of_not_le h, map_zero]

/-- Linear weight extraction along `(i, j)` (`\label{thm:st-torus-binomial-taylor}`). -/
theorem taylorCoeffAtOrigin_single_one_torusCharSeries (i : Fin a) (j : Fin b)
    (β : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin (Finsupp.single (i, j) 1) (torusCharSeries R a b β) = (β (i, j) : R) := by
  rw [taylorCoeffAtOrigin_torusCharSeries_fintype, Finset.prod_eq_single (i, j)]
  · rw [Finsupp.single_eq_same, Nat.choose_one_right]
  · intro q _ hq
    rw [Finsupp.single_eq_of_ne hq, Nat.choose_zero_right, Nat.cast_one]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (i, j)))

/-- Over characteristic-zero `R`, `torusCharSeries R a b` is injective
(`\label{thm:st-torus-binomial-taylor}`). -/
theorem torusCharSeries_injective [CharZero R] :
    Function.Injective (torusCharSeries R a b) := by
  intro β γ hβγ
  ext p
  have hlin := congrArg (taylorCoeffAtOrigin (Finsupp.single (p.1, p.2) 1)) hβγ
  rw [taylorCoeffAtOrigin_single_one_torusCharSeries] at hlin
  rw [taylorCoeffAtOrigin_single_one_torusCharSeries] at hlin
  exact Nat.cast_injective hlin

end TorusCharBinomial

section FormalMultGroupFrobenius

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Formal multiplicative group law $G_m(x, y) = x + y + x y$
(`\label{prop:st-formal-group-frob}`). -/
def formalMultGroupAdd (x y : MvPowerSeries (Fin a × Fin b) R) :
    MvPowerSeries (Fin a × Fin b) R := x + y + x * y

/-- Definitional unfolding of `formalMultGroupAdd` (`\label{prop:st-formal-group-frob}`). -/
theorem formalMultGroupAdd_def (x y : MvPowerSeries (Fin a × Fin b) R) :
    formalMultGroupAdd x y = x + y + x * y := rfl

/-- Left neutral element of `formalMultGroupAdd` (`\label{prop:st-formal-group-frob}`). -/
@[scoped simp]
theorem formalMultGroupAdd_zero_left (y : MvPowerSeries (Fin a × Fin b) R) :
    formalMultGroupAdd 0 y = y := by rw [formalMultGroupAdd_def, zero_add, zero_mul, add_zero]

/-- Right neutral element of `formalMultGroupAdd` (`\label{prop:st-formal-group-frob}`). -/
@[scoped simp]
theorem formalMultGroupAdd_zero_right (x : MvPowerSeries (Fin a × Fin b) R) :
    formalMultGroupAdd x 0 = x := by rw [formalMultGroupAdd_def, add_zero, mul_zero, add_zero]

/-- Multiplicative identity $(1 + x)(1 + y) = 1 + G_m(x, y)$
(`\label{prop:st-formal-group-frob}`). -/
theorem one_add_formalMultGroupAdd (x y : MvPowerSeries (Fin a × Fin b) R) :
    1 + formalMultGroupAdd x y = (1 + x) * (1 + y) := by
  rw [formalMultGroupAdd_def]
  ring

/-- Commutativity of `formalMultGroupAdd` (`\label{prop:st-formal-group-frob}`). -/
theorem formalMultGroupAdd_comm (x y : MvPowerSeries (Fin a × Fin b) R) :
    formalMultGroupAdd x y = formalMultGroupAdd y x := by
  rw [formalMultGroupAdd_def, formalMultGroupAdd_def]
  ring

/-- Associativity of `formalMultGroupAdd` (`\label{prop:st-formal-group-frob}`). -/
theorem formalMultGroupAdd_assoc (x y z : MvPowerSeries (Fin a × Fin b) R) :
    formalMultGroupAdd (formalMultGroupAdd x y) z =
      formalMultGroupAdd x (formalMultGroupAdd y z) := by
  rw [formalMultGroupAdd_def, formalMultGroupAdd_def, formalMultGroupAdd_def]
  rw [formalMultGroupAdd_def]
  ring

/-- Closure of `cmAugIdeal R a b` under `formalMultGroupAdd`
(`\label{prop:st-formal-group-frob}`). -/
theorem formalMultGroupAdd_mem_cmAugIdeal {x y : SerreTateRing R a b}
    (hx : x ∈ cmAugIdeal R a b) (hy : y ∈ cmAugIdeal R a b) :
    formalMultGroupAdd x y ∈ cmAugIdeal R a b := by
  rw [formalMultGroupAdd_def]
  exact (cmAugIdeal R a b).add_mem ((cmAugIdeal R a b).add_mem hx hy)
    ((cmAugIdeal R a b).mul_mem_left x hy)

/-- Characteristic `p` transfers from `R` to `MvPowerSeries (Fin a × Fin b) R`. -/
private lemma charP_mvPowerSeries {p : ℕ} [CharP R p] :
    CharP (MvPowerSeries (Fin a × Fin b) R) p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff R p x]
    constructor
    · intro hx
      have h0 := congrArg (MvPowerSeries.constantCoeff (σ := Fin a × Fin b) (R := R)) hx
      simpa using h0
    · intro hx
      rw [← map_natCast (MvPowerSeries.C (σ := Fin a × Fin b) (R := R)) x, hx, map_zero]

/-- In characteristic `p` (`[Fact p.Prime]`), `(1 + g) ^ p = 1 + g ^ p`
(`\label{prop:st-formal-group-frob}`). -/
theorem one_add_pow_prime_charP {p : ℕ} [Fact p.Prime] [CharP R p]
    (g : MvPowerSeries (Fin a × Fin b) R) : (1 + g) ^ p = 1 + g ^ p := by
  have hchar : CharP (MvPowerSeries (Fin a × Fin b) R) p := charP_mvPowerSeries
  rw [add_pow_char, one_pow]

/-- **Formal multiplicative group `[p]`-endomorphism modulo `p`**: `(1 + g) ^ p - 1 = g ^ p`
(`\label{prop:st-formal-group-frob}`). -/
theorem one_add_pow_prime_sub_one_charP {p : ℕ} [Fact p.Prime] [CharP R p]
    (g : MvPowerSeries (Fin a × Fin b) R) : (1 + g) ^ p - 1 = g ^ p := by
  rw [one_add_pow_prime_charP, add_sub_cancel_left]

/-- On `serreTateVar R a b i j`, `(1 + T_{i,j}) ^ p - 1 = T_{i,j} ^ p` in characteristic `p`
(`\label{prop:st-formal-group-frob}`). -/
theorem one_add_serreTateVar_pow_prime_sub_one_charP {p : ℕ} [Fact p.Prime] [CharP R p]
    (i : Fin a) (j : Fin b) :
    (1 + serreTateVar R a b i j) ^ p - 1 = serreTateVar R a b i j ^ p :=
  one_add_pow_prime_sub_one_charP (serreTateVar R a b i j)

/-- **Frobenius action on formal torus characters** in characteristic `p`
(`\label{prop:st-formal-group-frob}`). -/
theorem torusCharSeries_nsmul_prime_charP {p : ℕ} [Fact p.Prime] [CharP R p]
    (β : (Fin a × Fin b) →₀ ℕ) :
    torusCharSeries R a b (p • β) = ∏ q ∈ β.support, (1 + MvPowerSeries.X q ^ p) ^ (β q) := by
  rw [torusCharSeries_nsmul, torusCharSeries_eq_support_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul, one_add_pow_prime_charP]

/-- Helper casting `x ≡ y [MOD p]` to `(x : R) = (y : R)` when `[CharP R p]`. -/
private lemma natCast_eq_of_modEq_charP {p : ℕ} [CharP R p] {x y : ℕ} (h : x ≡ y [MOD p]) :
    (x : R) = (y : R) := by
  have hx : p * (x / p) + x % p = x := Nat.div_add_mod x p
  have hy : p * (y / p) + y % p = y := Nat.div_add_mod y p
  have hmod : x % p = y % p := h
  calc
    (x : R) = ((p * (x / p) + x % p : ℕ) : R) := by rw [hx]
    _ = (p : R) * ((x / p : ℕ) : R) + ((x % p : ℕ) : R) := by rw [Nat.cast_add, Nat.cast_mul]
    _ = ((x % p : ℕ) : R) := by rw [CharP.cast_eq_zero R p, zero_mul, zero_add]
    _ = ((y % p : ℕ) : R) := by rw [hmod]
    _ = (p : R) * ((y / p : ℕ) : R) + ((y % p : ℕ) : R) := by
        rw [CharP.cast_eq_zero R p, zero_mul, zero_add]
    _ = ((p * (y / p) + y % p : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_add]
    _ = (y : R) := by rw [hy]

/-- **Lucas–Frobenius Taylor congruence**: in prime characteristic `p`,
`taylorCoeffAtOrigin (p • ν) (torusCharSeries R a b (p • β)) =
taylorCoeffAtOrigin ν (torusCharSeries R a b β)` (`\label{prop:st-formal-group-frob}`). -/
theorem taylorCoeffAtOrigin_nsmul_prime_torusCharSeries_charP {p : ℕ} [Fact p.Prime] [CharP R p]
    (ν β : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin (p • ν) (torusCharSeries R a b (p • β)) =
      taylorCoeffAtOrigin ν (torusCharSeries R a b β) := by
  rw [taylorCoeffAtOrigin_torusCharSeries_fintype, taylorCoeffAtOrigin_torusCharSeries_fintype]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact natCast_eq_of_modEq_charP Choose.choose_mul_mul_modEq_choose_nat

/-- Outside `p`-divisible multi-indices, all origin Taylor coefficients of
`torusCharSeries R a b (p • β)` vanish in prime characteristic `p`
(`\label{prop:st-formal-group-frob}`). -/
theorem taylorCoeffAtOrigin_torusCharSeries_nsmul_prime_eq_zero_of_not_dvd_charP {p : ℕ}
    [Fact p.Prime] [CharP R p] {ν β : (Fin a × Fin b) →₀ ℕ} (hq : ∃ q, ¬ p ∣ ν q) :
    taylorCoeffAtOrigin ν (torusCharSeries R a b (p • β)) = 0 := by
  obtain ⟨q, hndvd⟩ := hq
  rw [taylorCoeffAtOrigin_torusCharSeries_fintype]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  have hmod : (p * β q).choose (ν q) ≡ 0 [MOD p] := by
    have hluc : (p * β q).choose (ν q) ≡
        ((p * β q) % p).choose (ν q % p) * ((p * β q) / p).choose (ν q / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hrem_pos : 0 < ν q % p :=
      Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt hrem_pos, zero_mul] at hluc
    exact hluc
  simpa using natCast_eq_of_modEq_charP (R := R) hmod

end FormalMultGroupFrobenius

/-! ### 4. Concrete Witnesses and Positive-Characteristic Failure of Naive Derivations -/

section ConcreteWitnesses

/-- Concrete `(1, 2)` weight $\beta = 2 e_{(0,0)} + 3 e_{(0,1)}$
(`\label{prop:st-concrete-witnesses}`). -/
def sig12Beta : (Fin 1 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 2 + Finsupp.single (0, 1) 3

/-- Concrete `(1, 2)` probe $\nu = e_{(0,0)} + 2 e_{(0,1)}$
(`\label{prop:st-concrete-witnesses}`). -/
def sig12NuMid : (Fin 1 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (0, 1) 2

/-- Concrete `(1, 2)` cutoff $\nu' = 3 e_{(0,0)} + e_{(0,1)}$
(`\label{prop:st-concrete-witnesses}`). -/
def sig12NuCut : (Fin 1 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 3 + Finsupp.single (0, 1) 1

/-- Unconditional signature-`(1, 2)` torus jet evaluations over `ℤ`
(`\label{prop:st-concrete-witnesses}`). -/
theorem witness_sig12_int_taylor :
    taylorCoeffAtOrigin sig12NuMid (torusCharSeries ℤ 1 2 sig12Beta) = 6 ∧
      taylorCoeffAtOrigin sig12Beta (torusCharSeries ℤ 1 2 sig12Beta) = 1 ∧
      taylorCoeffAtOrigin sig12NuCut (torusCharSeries ℤ 1 2 sig12Beta) = 0 := by
  refine ⟨?_, taylorCoeffAtOrigin_torusCharSeries_self sig12Beta, ?_⟩
  · rw [taylorCoeffAtOrigin_torusCharSeries_fintype, Fintype.prod_prod_type]
    rw [Fin.prod_univ_one, Fin.prod_univ_two]
    simp [sig12Beta, sig12NuMid]
  · refine taylorCoeffAtOrigin_torusCharSeries_eq_zero_of_not_le ?_
    intro hle
    have h00 := hle ((0 : Fin 1), (0 : Fin 2))
    simp [sig12Beta, sig12NuCut] at h00

/-- Concrete `(2, 2)` matrix weight $\beta = 2 e_{(0,0)} + e_{(0,1)} + 3 e_{(1,0)} + 2 e_{(1,1)}$
(`\label{prop:st-concrete-witnesses}`). -/
def sig22Beta : (Fin 2 × Fin 2) →₀ ℕ :=
  Finsupp.single (0, 0) 2 + Finsupp.single (0, 1) 1 +
    Finsupp.single (1, 0) 3 + Finsupp.single (1, 1) 2

/-- Concrete `(2, 2)` probe $\nu = e_{(0,0)} + e_{(0,1)} + 2 e_{(1,0)} + e_{(1,1)}$
(`\label{prop:st-concrete-witnesses}`). -/
def sig22Nu : (Fin 2 × Fin 2) →₀ ℕ :=
  Finsupp.single (0, 0) 1 + Finsupp.single (0, 1) 1 +
    Finsupp.single (1, 0) 2 + Finsupp.single (1, 1) 1

/-- Unconditional `(2, 2)` torus jet evaluation over `ℤ` (`\label{prop:st-concrete-witnesses}`). -/
theorem witness_sig22_int_taylor :
    taylorCoeffAtOrigin sig22Nu (torusCharSeries ℤ 2 2 sig22Beta) = 12 := by
  rw [taylorCoeffAtOrigin_torusCharSeries_fintype, Fintype.prod_prod_type]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [sig22Beta, sig22Nu]

/-- Concrete `(2, 2)` torsion weight $\beta = 3 e_{(0,0)} + 3 e_{(1,1)}$
(`\label{prop:st-concrete-witnesses}`). -/
def sig22TorsionBeta : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 3 + Finsupp.single (1, 1) 3

/-- Concrete `(2, 2)` torsion weight $\gamma = 9 e_{(0,0)}$ over `ZMod 9`
(`\label{prop:st-concrete-witnesses}`). -/
def sig22TorsionGamma : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 0) 9

/-- Unconditional `(2, 2)` evaluations over `ZMod 9` (`\label{prop:st-concrete-witnesses}`). -/
theorem witness_sig22_zmod9_taylor :
    taylorCoeffAtOrigin (Finsupp.single (0, 0) 1)
        (torusCharSeries (ZMod 9) 2 2 sig22TorsionBeta) = 3 ∧
      (3 : ZMod 9) ≠ 0 ∧
      taylorCoeffAtOrigin (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1)
        (torusCharSeries (ZMod 9) 2 2 sig22TorsionBeta) = 0 ∧
      taylorCoeffAtOrigin (Finsupp.single (0, 0) 3)
        (torusCharSeries (ZMod 9) 2 2 sig22TorsionBeta) = 1 ∧
      taylorCoeffAtOrigin (Finsupp.single (0, 0) 3)
        (torusCharSeries (ZMod 9) 2 2 sig22TorsionGamma) = 3 ∧
      cmOriginEval (ZMod 9) 2 2
        ((MvPowerSeries.pderiv ((0 : Fin 2), (0 : Fin 2)))^[3]
          (torusCharSeries (ZMod 9) 2 2 sig22TorsionGamma)) = 0 := by
  have hlin : taylorCoeffAtOrigin (Finsupp.single (0, 0) 1)
      (torusCharSeries (ZMod 9) 2 2 sig22TorsionBeta) = 3 := by
    rw [taylorCoeffAtOrigin_single_one_torusCharSeries]
    simp [sig22TorsionBeta]
  have h3ne : (3 : ZMod 9) ≠ 0 := by decide
  have hcross : taylorCoeffAtOrigin (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1)
      (torusCharSeries (ZMod 9) 2 2 sig22TorsionBeta) = 0 := by
    rw [taylorCoeffAtOrigin_torusCharSeries_fintype, Fintype.prod_prod_type]
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [sig22TorsionBeta, Fin.isValue, coe_add, Pi.add_apply, single_eq_same, ne_eq,
      Prod.mk.injEq, zero_ne_one, and_self, not_false_eq_true, single_eq_of_ne, add_zero,
      Nat.choose_one_right, one_ne_zero, and_false, and_true, Nat.choose_zero_right, Nat.cast_one,
      mul_one, zero_add, one_mul]
    decide
  have hdiv3 : taylorCoeffAtOrigin (Finsupp.single (0, 0) 3)
      (torusCharSeries (ZMod 9) 2 2 sig22TorsionBeta) = 1 := by
    rw [taylorCoeffAtOrigin_torusCharSeries_fintype, Fintype.prod_prod_type]
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [sig22TorsionBeta]
  have hgam3 : taylorCoeffAtOrigin (Finsupp.single (0, 0) 3)
      (torusCharSeries (ZMod 9) 2 2 sig22TorsionGamma) = 3 := by
    rw [taylorCoeffAtOrigin_torusCharSeries_fintype, Fintype.prod_prod_type]
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [sig22TorsionGamma, Fin.isValue, single_eq_same, ne_eq, Prod.mk.injEq, one_ne_zero,
      and_false, not_false_eq_true, single_eq_of_ne, Nat.choose_zero_right, Nat.cast_one, mul_one,
      and_true, and_self]
    decide
  have hnaive : cmOriginEval (ZMod 9) 2 2
      ((MvPowerSeries.pderiv ((0 : Fin 2), (0 : Fin 2)))^[3]
        (torusCharSeries (ZMod 9) 2 2 sig22TorsionGamma)) = 0 := by
    rw [← factorial_smul_taylorCoeffAtOrigin_single (R := ZMod 9) (a := 2) (b := 2) 0 0 3]
    rw [hgam3]
    decide
  exact ⟨hlin, h3ne, hcross, hdiv3, hgam3, hnaive⟩

end ConcreteWitnesses

section PositiveCharSharpness

/-- Over any commutative ring `R` of characteristic `p`, every first partial derivative
`MvPowerSeries.pderiv q` annihilates `g ^ p` (`\label{thm:st-char-p-sharpness}`). -/
theorem pderiv_pow_charP {R : Type*} [CommRing R] {a b p : ℕ} [CharP R p]
    (q : Fin a × Fin b) (g : MvPowerSeries (Fin a × Fin b) R) :
    MvPowerSeries.pderiv q (g ^ p) = 0 := by
  have hchar : CharP (MvPowerSeries (Fin a × Fin b) R) p := charP_mvPowerSeries
  rw [MvPowerSeries.pderiv_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

/-- Over any commutative ring `R` of characteristic `p`, all positive iterates `(pderiv q)^[k]`
(`1 ≤ k`) annihilate `g ^ p` (`\label{thm:st-char-p-sharpness}`). -/
theorem iterate_pderiv_pow_charP {R : Type*} [CommRing R] {a b p k : ℕ} [CharP R p]
    (hk : 1 ≤ k) (q : Fin a × Fin b) (g : MvPowerSeries (Fin a × Fin b) R) :
    (MvPowerSeries.pderiv q)^[k] (g ^ p) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, Function.iterate_add_apply, Function.iterate_one, pderiv_pow_charP]
  have hz : ∀ n : ℕ,
      (MvPowerSeries.pderiv (R := R) (σ := Fin a × Fin b) q)^[n] 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  exact hz m

/-- Over `ZMod p` (`[Fact p.Prime]`), the `p`-th power `(X (0, 0)) ^ p` lies in
`cmAugIdeal (ZMod p) 1 1` (`\label{thm:st-char-p-sharpness}`). -/
theorem serreTateVar_pow_prime_mem_cmAugIdeal (p : ℕ) [hp : Fact p.Prime] :
    (MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
      MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p ∈ cmAugIdeal (ZMod p) 1 1 := by
  rw [← serreTateVar_def (ZMod p) 1 1 0 0]
  exact serreTateVar_pow_mem_cmAugIdeal 0 0 hp.out.one_lt.le

/-- **Hasse–Schmidt recovery on `p`-th powers**: on
`f = (X (0, 0)) ^ p : MvPowerSeries (Fin 1 × Fin 1) (ZMod p)`, the `p e_{(0,0)}`-th Hasse–Schmidt
operator evaluates to `1` (`\label{thm:st-char-p-sharpness}`). -/
theorem hasseDeriv_serreTateVar_pow_prime (p : ℕ) :
    MvPowerSeries.hasseDeriv (Finsupp.single ((0 : Fin 1), (0 : Fin 1)) p)
      ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
        MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p) = 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.hasseDeriv_monomial, tsub_self]
  rw [Finsupp.prod_single_index (by simp)]
  rw [Finsupp.single_eq_same, Nat.choose_self, Nat.cast_one, one_mul]
  exact MvPowerSeries.monomial_zero_one

/-- **Origin Taylor recovery on `p`-th powers**: on
`f = (X (0, 0)) ^ p : MvPowerSeries (Fin 1 × Fin 1) (ZMod p)`,
`taylorCoeffAtOrigin (single (0, 0) p) f = 1` (`\label{thm:st-char-p-sharpness}`). -/
theorem taylorCoeffAtOrigin_serreTateVar_pow_prime (p : ℕ) :
    taylorCoeffAtOrigin (Finsupp.single ((0 : Fin 1), (0 : Fin 1)) p)
      ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
        MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p) = 1 := by
  rw [taylorCoeffAtOrigin_def, hasseDeriv_serreTateVar_pow_prime, map_one]

/-- Over `ZMod p` (`[Fact p.Prime]`), the `p e_{(0,0)}`-th Hasse–Schmidt origin Taylor coefficient
of `(X (0, 0)) ^ p` is nonzero (`\label{thm:st-char-p-sharpness}`). -/
theorem taylorCoeffAtOrigin_serreTateVar_pow_prime_ne_zero (p : ℕ) [Fact p.Prime] :
    taylorCoeffAtOrigin (Finsupp.single ((0 : Fin 1), (0 : Fin 1)) p)
      ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
        MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p) ≠ 0 := by
  rw [taylorCoeffAtOrigin_serreTateVar_pow_prime]
  exact one_ne_zero

/-- Over `ZMod p` (`[Fact p.Prime]`), `(X (0, 0)) ^ p` is nonzero in
`MvPowerSeries (Fin 1 × Fin 1) (ZMod p)` (`\label{thm:st-char-p-sharpness}`). -/
theorem serreTateVar_pow_prime_ne_zero (p : ℕ) [Fact p.Prime] :
    ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
      MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p) ≠ 0 := by
  intro h0
  have h1 := taylorCoeffAtOrigin_serreTateVar_pow_prime_ne_zero p
  rw [h0, taylorCoeffAtOrigin_zero] at h1
  exact h1 rfl

/-- **Vanishing of first partial derivative on `p`-th powers**: on
`f = (X (0, 0)) ^ p : MvPowerSeries (Fin 1 × Fin 1) (ZMod p)`,
`MvPowerSeries.pderiv (0, 0) f = 0` (`\label{thm:st-char-p-sharpness}`). -/
theorem pderiv_serreTateVar_pow_prime_eq_zero (p : ℕ) :
    MvPowerSeries.pderiv ((0 : Fin 1), (0 : Fin 1))
      ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
        MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p) = 0 :=
  pderiv_pow_charP ((0 : Fin 1), (0 : Fin 1)) _

/-- **Vanishing of all positive iterates of `pderiv` on `p`-th powers**: for every `k ≥ 1`,
`(MvPowerSeries.pderiv (0, 0))^[k]` annihilates `(X (0, 0)) ^ p` over `ZMod p`
(`\label{thm:st-char-p-sharpness}`). -/
theorem iterate_pderiv_serreTateVar_pow_prime_eq_zero (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (MvPowerSeries.pderiv ((0 : Fin 1), (0 : Fin 1)))^[k]
      ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
        MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p) = 0 :=
  iterate_pderiv_pow_charP hk ((0 : Fin 1), (0 : Fin 1)) _

/-- Every positive iterate of `pderiv (0, 0)` on `(X (0, 0)) ^ p` evaluates to `0` at the CM
origin over `ZMod p` (`\label{thm:st-char-p-sharpness}`). -/
theorem cmOriginEval_iterate_pderiv_serreTateVar_pow_prime_eq_zero (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    cmOriginEval (ZMod p) 1 1
      ((MvPowerSeries.pderiv ((0 : Fin 1), (0 : Fin 1)))^[k]
        ((MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) :
          MvPowerSeries (Fin 1 × Fin 1) (ZMod p)) ^ p)) = 0 := by
  rw [iterate_pderiv_serreTateVar_pow_prime_eq_zero p hk, map_zero]

end PositiveCharSharpness

end UnitaryShimura.SerreTateCompletion.FormalTorusJet
