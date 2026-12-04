module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.WittVector.AdicLift

import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Local Serre–Tate Coordinate Ring `W(k)⟦t⟧` and Adic Evaluation

This module develops the canonical `ℤ_[p]`-structure on Witt vectors `WittVector p k` and the
`(p, t)`-adic coordinate ring `(WittVector p k)⟦X⟧` with distinguished multiplicative coordinate
`q = 1 + t`:

1. **Canonical `ℤ_[p]`-structure on Witt vectors (`PaperLib.SerreTate.wittOfPadicInt`)**:
construction of the
   canonical ring homomorphism `ℤ_[p] →+* WittVector p k` for any `𝔽_p`-algebra `k`, Frobenius
   invariance, specialization to `ZMod p`, injectivity for any characteristic-p ring `k`, and
   uniqueness into `I`-adically Hausdorff rings with `p ∈ I` (`TauCeti.WittVector.adicLift`
   compatibility).
2. **Formal Serre–Tate coordinate ring `W(k)⟦t⟧` (`PaperLib.SerreTate.serreTateQ`,
   `PaperLib.SerreTate.residueHom`, `PaperLib.SerreTate.maximalIdeal`,
   `PaperLib.SerreTate.evalAtCoord`,
   `PaperLib.SerreTate.evalAtOneUnit`)**: the distinguished coordinate `q = 1 + t`, the maximal-like
   ideal
   `m = (p, t)`, explicit coefficient characterization of `m^n`, `m`-adic completeness of
   `(WittVector p k)⟦X⟧`, nilpotent adic completeness
   (`PaperLib.SerreTate.isAdicComplete_of_pow_eq_bot`),
   and representability of continuous evaluation into any `I`-adically complete `W(k)`-algebra.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SerreTate.wittOfPadicInt`: canonical `ℤ_[p] →+* WittVector p k` map.
* `PaperLib.SerreTate.serreTateQ`: multiplicative coordinate `q = 1 + t` in `R⟦X⟧`.
* `PaperLib.SerreTate.residueHom`, `PaperLib.SerreTate.maximalIdeal`: residue map `W(k)⟦X⟧ →+* k`
  and ideal `𝔪_{p,k} = (p, t)`.
* `PaperLib.SerreTate.evalAtCoord`, `PaperLib.SerreTate.evalAtOneUnit`: universal continuous
  `W(k)`-algebra evaluation into `I`-adically complete `W(k)`-algebras.

## Main results

* `PaperLib.SerreTate.wittOfPadicInt_injective`, `PaperLib.SerreTate.eq_of_ringHom_padicInt`:
  injectivity and uniqueness into `I`-adically Hausdorff rings with `p ∈ I`.
* `PaperLib.SerreTate.mem_maximalIdeal_pow_iff`, `PaperLib.SerreTate.isAdicComplete_maximalIdeal`:
  explicit power membership and `(p, t)`-adic completeness of `W(k)⟦X⟧`.
* `PaperLib.SerreTate.eq_evalAtOneUnit_of_apply_serreTateQ`: uniqueness of evaluation at `qA`.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, pp. 138–202.
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. III–V.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Ch. 8.2–8.3.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988.
-/

public section

noncomputable section

namespace PaperLib.SerreTate

section WittPadicInt

open WittVector

variable (p : ℕ) [hp : Fact p.Prime]

/-- The canonical ring homomorphism from `ℤ_[p]` to `WittVector p k` for any commutative
`𝔽_p`-algebra `k`, obtained by composing `(WittVector.equiv p).symm` with functoriality of
`WittVector` along `ZMod.castHom (dvd_refl p) k`. -/
def wittOfPadicInt (k : Type*) [CommRing k] [CharP k p] : ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.equiv p).symm.toRingHom

/-- Defining formula for `PaperLib.SerreTate.wittOfPadicInt`. -/
theorem wittOfPadicInt_def (k : Type*) [CommRing k] [CharP k p] :
    wittOfPadicInt p k =
      (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.equiv p).symm.toRingHom :=
  by rfl

/-- Canonical `ℤ_[p]`-algebra structure on `WittVector p k` for any commutative `𝔽_p`-algebra
`k`, induced by `PaperLib.SerreTate.wittOfPadicInt`. -/
scoped instance instAlgebraPadicIntWittVector (k : Type*) [CommRing k] [CharP k p] :
    Algebra ℤ_[p] (WittVector p k) :=
  (wittOfPadicInt p k).toAlgebra

/-- Over `k = ZMod p`, `PaperLib.SerreTate.wittOfPadicInt p (ZMod p)` coincides with
`(WittVector.equiv p).symm.toRingHom`. -/
theorem wittOfPadicInt_zmod_eq :
    wittOfPadicInt p (ZMod p) = (WittVector.equiv p).symm.toRingHom := by
  rw [wittOfPadicInt_def, ZMod.castHom_self]
  ext x n
  simp

/-- The Witt Frobenius endomorphism fixes the image of `PaperLib.SerreTate.wittOfPadicInt`. -/
theorem frobenius_comp_wittOfPadicInt (k : Type*) [CommRing k] [CharP k p] :
    (WittVector.frobenius).comp (wittOfPadicInt p k) = wittOfPadicInt p k := by
  rw [wittOfPadicInt_def, ← RingHom.comp_assoc,
    WittVector.frobenius_eq_map_frobenius (p := p) (R := k)]
  have hcomp :
      (WittVector.map (p := p) (_root_.frobenius k p)).comp
          (WittVector.map (p := p) (ZMod.castHom (dvd_refl p) k)) =
        WittVector.map (p := p)
          ((_root_.frobenius k p).comp (ZMod.castHom (dvd_refl p) k)) := by
    ext x n
    simp
  rw [hcomp, RingHom.ext_zmod ((_root_.frobenius k p).comp (ZMod.castHom (dvd_refl p) k))
    (ZMod.castHom (dvd_refl p) k)]

/-- Pointwise Frobenius invariance of `PaperLib.SerreTate.wittOfPadicInt`. -/
theorem frobenius_wittOfPadicInt (k : Type*) [CommRing k] [CharP k p] (x : ℤ_[p]) :
    WittVector.frobenius (wittOfPadicInt p k x) = wittOfPadicInt p k x :=
  RingHom.congr_fun (frobenius_comp_wittOfPadicInt p k) x

/-- For any commutative ring `k` of prime characteristic `p`, `PaperLib.SerreTate.wittOfPadicInt p
k` is
injective. -/
theorem wittOfPadicInt_injective (k : Type*) [CommRing k] [CharP k p] :
    Function.Injective (wittOfPadicInt p k) := by
  rw [wittOfPadicInt_def, RingHom.coe_comp]
  have hcast : Function.Injective (ZMod.castHom (dvd_refl p) k) :=
    ZMod.castHom_injective k
  have hmap : Function.Injective (WittVector.map (p := p) (ZMod.castHom (dvd_refl p) k)) :=
    WittVector.map_injective _ hcast
  exact hmap.comp (WittVector.equiv p).symm.injective

/-- Any ring homomorphism from `ℤ_[p]` into an `I`-adically Hausdorff commutative ring `A`
satisfying `(p : A) ∈ I` is unique. -/
theorem eq_of_ringHom_padicInt {A : Type*} [CommRing A] {I : Ideal A} [IsHausdorff I A]
    (hpI : (p : A) ∈ I) (f g : ℤ_[p] →+* A) : f = g := by
  ext x
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec (p := p) n x)
  have hsub : x - (PadicInt.appr x n : ℤ_[p]) = (p : ℤ_[p]) ^ n * y := by
    rw [← hy, mul_comm]
  have hfx : f x - (PadicInt.appr x n : A) = (p : A) ^ n * f y := by
    have := congrArg f hsub
    simpa [map_sub, map_natCast, map_mul, map_pow] using this
  have hgx : g x - (PadicInt.appr x n : A) = (p : A) ^ n * g y := by
    have := congrArg g hsub
    simpa [map_sub, map_natCast, map_mul, map_pow] using this
  have hdiff : f x - g x = (p : A) ^ n * (f y - g y) := by
    linear_combination hfx - hgx
  rw [hdiff]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpI n)

/-- Precomposing `TauCeti.WittVector.adicLift I φ` with `PaperLib.SerreTate.wittOfPadicInt p k`
yields the
unique ring homomorphism `ℤ_[p] →+* A`. -/
theorem adicLift_comp_wittOfPadicInt_eq {A : Type*} [CommRing A] (I : Ideal A)
    [IsAdicComplete I A] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    (φ : k →+* A ⧸ I) (g : ℤ_[p] →+* A) :
    (TauCeti.WittVector.adicLift I φ).comp (wittOfPadicInt p k) = g := by
  have hpI : (p : A) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast φ p,
      CharP.cast_eq_zero, map_zero]
  exact eq_of_ringHom_padicInt p hpI _ g

end WittPadicInt

section PowerSeriesRing

open PowerSeries

/-- Any commutative ring `A` equipped with a nilpotent ideal `I` (`∃ m, I ^ m = ⊥`) is `I`-adically
complete. -/
theorem isAdicComplete_of_pow_eq_bot {A : Type*} [CommRing A] {I : Ideal A}
    (hI : ∃ m : ℕ, I ^ m = ⊥) : IsAdicComplete I A := by
  obtain ⟨m, hm⟩ := hI
  refine
    { toIsHausdorff := ⟨fun x hx ↦ ?_⟩
      toIsPrecomplete := ⟨fun f hf ↦ ?_⟩ }
  · have hmem := hx m
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hm, Ideal.mem_bot] at hmem
    exact hmem
  · refine ⟨f m, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    by_cases hnm : n ≤ m
    · have hdiff := hf hnm
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hdiff
      exact hdiff
    · have hmn : m ≤ n := Nat.le_of_not_ge hnm
      have hdiff := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hm, Ideal.mem_bot, sub_eq_zero] at hdiff
      rw [hdiff, sub_self]
      exact zero_mem _

/-- The formal Serre–Tate multiplicative coordinate `q = 1 + t` inside `R⟦X⟧`. -/
def serreTateQ (R : Type*) [CommSemiring R] : R⟦X⟧ := 1 + PowerSeries.X

/-- Defining formula for `PaperLib.SerreTate.serreTateQ`. -/
theorem serreTateQ_def (R : Type*) [CommSemiring R] :
    serreTateQ R = 1 + PowerSeries.X :=
  by rfl

/-- The constant coefficient of `PaperLib.SerreTate.serreTateQ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_serreTateQ (R : Type*) [CommSemiring R] :
    PowerSeries.constantCoeff (serreTateQ R) = 1 := by
  simp [serreTateQ_def]

/-- Explicit coefficients of `PaperLib.SerreTate.serreTateQ`. -/
@[simp, grind =]
theorem coeff_serreTateQ (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (serreTateQ R) = if n = 0 then 1 else if n = 1 then 1 else 0 := by
  rw [serreTateQ_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases n with _ | _ | n <;> simp

/-- The residue homomorphism `(WittVector p k)⟦X⟧ →+* k` given by reduction at `t = 0` and
mod `p`. -/
def residueHom (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] : (WittVector p k)⟦X⟧ →+* k :=
  WittVector.constantCoeff.comp PowerSeries.constantCoeff

/-- Defining formula for `PaperLib.SerreTate.residueHom`. -/
theorem residueHom_def (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    residueHom p k = WittVector.constantCoeff.comp PowerSeries.constantCoeff :=
  by rfl

/-- Explicit evaluation of `PaperLib.SerreTate.residueHom`. -/
@[grind =]
theorem residueHom_apply (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    (F : (WittVector p k)⟦X⟧) :
    residueHom p k F = (PowerSeries.constantCoeff F).coeff 0 :=
  by rfl

/-- `PaperLib.SerreTate.residueHom` sends `PowerSeries.X` to `0`. -/
@[simp, grind =]
theorem residueHom_X (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    residueHom p k PowerSeries.X = 0 := by
  simp [residueHom_apply]

/-- `PaperLib.SerreTate.residueHom` sends `PaperLib.SerreTate.serreTateQ` to `1`. -/
@[simp, grind =]
theorem residueHom_serreTateQ (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    residueHom p k (serreTateQ (WittVector p k)) = 1 := by
  simp [serreTateQ_def, residueHom_apply]

/-- `PaperLib.SerreTate.residueHom` is surjective. -/
theorem residueHom_surjective (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    Function.Surjective (residueHom p k) := by
  intro a
  refine ⟨PowerSeries.C (WittVector.teichmuller p a), ?_⟩
  simp [residueHom_apply]

/-- The maximal-like ideal `(p, t)` of `(WittVector p k)⟦X⟧`, defined as the kernel of
`PaperLib.SerreTate.residueHom`. -/
def maximalIdeal (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    Ideal (WittVector p k)⟦X⟧ :=
  RingHom.ker (residueHom p k)

/-- Defining formula for `PaperLib.SerreTate.maximalIdeal`. -/
theorem maximalIdeal_def (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    maximalIdeal p k = RingHom.ker (residueHom p k) :=
  by rfl

/-- Membership in `PaperLib.SerreTate.maximalIdeal` is vanishing of the constant Witt coefficient of
the
constant term. -/
@[simp, grind =]
theorem mem_maximalIdeal_iff (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    {F : (WittVector p k)⟦X⟧} :
    F ∈ maximalIdeal p k ↔ (PowerSeries.constantCoeff F).coeff 0 = 0 :=
  by rfl

/-- The coordinate indeterminate `PowerSeries.X` belongs to `PaperLib.SerreTate.maximalIdeal`. -/
theorem X_mem_maximalIdeal (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    (PowerSeries.X : (WittVector p k)⟦X⟧) ∈ maximalIdeal p k := by
  simp

/-- In characteristic `p`, `PowerSeries.C (p : WittVector p k)` belongs to
`PaperLib.SerreTate.maximalIdeal`. -/
theorem C_p_mem_maximalIdeal (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] :
    PowerSeries.C (p : WittVector p k) ∈ maximalIdeal p k := by
  rw [mem_maximalIdeal_iff, PowerSeries.constantCoeff_C, ← WittVector.constantCoeff_apply,
    map_natCast, CharP.cast_eq_zero]

section PerfectResidue

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- Over a perfect `𝔽_p`-algebra `k`, `PaperLib.SerreTate.maximalIdeal p k` is the preimage of `(p)`
under
`PowerSeries.constantCoeff`. -/
theorem maximalIdeal_eq_comap_span_p :
    maximalIdeal p k = (Ideal.span {(p : WittVector p k)}).comap PowerSeries.constantCoeff := by
  ext F
  simp only [mem_maximalIdeal_iff, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero]

/-- Over a perfect `𝔽_p`-algebra `k`, `PaperLib.SerreTate.maximalIdeal p k` is generated by `C p`
and `X`. -/
theorem maximalIdeal_eq_span :
    maximalIdeal p k = Ideal.span {PowerSeries.C (p : WittVector p k), PowerSeries.X} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro F hF
    rw [mem_maximalIdeal_iff, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero] at hF
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hF
    have hdecomp : F = PowerSeries.C (PowerSeries.constantCoeff F) +
        PowerSeries.X * PowerSeries.mk (fun n ↦ F.coeff (n + 1)) := by
      have h := PowerSeries.eq_X_pow_mul_shift_add_trunc 1 F
      rw [pow_one, PowerSeries.trunc_one_left, add_comm] at h
      simpa only [Polynomial.coe_C, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
    rw [hdecomp, ← hw, mul_comm, map_mul]
    exact add_mem
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro _ (rfl | rfl)
    · exact C_p_mem_maximalIdeal p k
    · exact X_mem_maximalIdeal p k

/-- Membership of a power series `F` in `(maximalIdeal p k) ^ n` is equivalent to
`F.coeff j ∈ Ideal.span {(p : WittVector p k) ^ (n - j)}` for every `j < n`. -/
theorem mem_maximalIdeal_pow_iff (n : ℕ) (F : (WittVector p k)⟦X⟧) :
    F ∈ (maximalIdeal p k) ^ n ↔
      ∀ j < n, F.coeff j ∈ Ideal.span {(p : WittVector p k) ^ (n - j)} := by
  have hall : (∀ j < n, F.coeff j ∈ Ideal.span {(p : WittVector p k) ^ (n - j)}) ↔
      ∀ j, F.coeff j ∈ Ideal.span {(p : WittVector p k) ^ (n - j)} := by
    refine ⟨fun h j ↦ ?_, fun h j _ ↦ h j⟩
    by_cases hj : j < n
    · exact h j hj
    · have hsub : n - j = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hj)
      rw [hsub, pow_zero, Ideal.span_singleton_one]
      trivial
  rw [hall]
  clear hall
  constructor
  · intro hF
    induction n generalizing F with
    | zero =>
      intro j
      simp [Ideal.span_singleton_one]
    | succ n ih =>
      rw [pow_succ] at hF
      refine Submodule.mul_induction_on hF (fun a ha b hb j ↦ ?_)
        (fun a b ha hb j ↦ by rw [map_add]; exact add_mem (ha j) (hb j))
      rw [PowerSeries.coeff_mul]
      refine Ideal.sum_mem _ fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      have ha' := ih a ha ij.1
      have hb' : b.coeff ij.2 ∈ Ideal.span {(p : WittVector p k) ^ (1 - ij.2)} := by
        rcases Nat.eq_zero_or_pos ij.2 with h0 | hpos
        · simpa [h0, WittVector.mem_span_p_iff_coeff_zero_eq_zero] using hb
        · simp [Nat.sub_eq_zero_of_le hpos, Ideal.span_singleton_one]
      rw [← Ideal.span_singleton_pow] at ha' hb' ⊢
      have hexp : n + 1 - j ≤ (n - ij.1) + (1 - ij.2) := by omega
      refine Ideal.pow_le_pow_right hexp ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul ha' hb'
  · intro hF
    have hdecomp := PowerSeries.eq_X_pow_mul_shift_add_trunc n F
    rw [hdecomp, ← Polynomial.eval₂_C_X_eq_coe, PowerSeries.eval₂_trunc_eq_sum_range]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (X_mem_maximalIdeal p k) n))
      (Ideal.sum_mem _ fun j hj ↦ ?_)
    have hjlt : j < n := Finset.mem_range.mp hj
    have hsplit : n = (n - j) + j := (Nat.sub_add_cancel hjlt.le).symm
    rw [hsplit, pow_add]
    have hC : (Ideal.span {(p : WittVector p k)}).map PowerSeries.C ≤ maximalIdeal p k := by
      rw [Ideal.map_span, Set.image_singleton]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (C_p_mem_maximalIdeal p k))
    have hmem : PowerSeries.C (F.coeff j) ∈ (maximalIdeal p k) ^ (n - j) := by
      refine Ideal.pow_right_mono hC (n - j) ?_
      rw [← Ideal.map_pow, Ideal.span_singleton_pow]
      exact Ideal.mem_map_of_mem PowerSeries.C (hF j)
    exact Ideal.mul_mem_mul hmem (Ideal.pow_mem_pow (X_mem_maximalIdeal p k) j)

/-- `(WittVector p k)⟦X⟧` is Hausdorff with respect to `PaperLib.SerreTate.maximalIdeal p k`. -/
theorem isHausdorff_maximalIdeal :
    IsHausdorff (maximalIdeal p k) (WittVector p k)⟦X⟧ := by
  refine ⟨fun F hF ↦ PowerSeries.ext fun j ↦ ?_⟩
  refine IsHausdorff.haus (I := Ideal.span {(p : WittVector p k)}) inferInstance (F.coeff j)
    fun n ↦ ?_
  have hmem := hF (n + j + 1)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, mem_maximalIdeal_pow_iff] at hmem
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have hmemj := hmem j (by omega)
  rw [show n + j + 1 - j = n + 1 by omega, ← Ideal.span_singleton_pow] at hmemj
  exact Ideal.pow_le_pow_right (Nat.le_succ n) hmemj

/-- `(WittVector p k)⟦X⟧` is precomplete with respect to `PaperLib.SerreTate.maximalIdeal p k`. -/
theorem isPrecomplete_maximalIdeal :
    IsPrecomplete (maximalIdeal p k) (WittVector p k)⟦X⟧ := by
  refine ⟨fun f hf ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
  have hlim (j : ℕ) : ∃ L : WittVector p k,
      ∀ n, (f (n + j + 1)).coeff j - L ∈ Ideal.span {(p : WittVector p k)} ^ n := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {(p : WittVector p k)}) inferInstance
      (f := fun n ↦ (f (n + j + 1)).coeff j) fun {m n} hmn ↦ by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
        have hstep := (mem_maximalIdeal_pow_iff (m + j + 1)
          (f (m + j + 1) - f (n + j + 1))).mp (hf (show m + j + 1 ≤ n + j + 1 by omega)) j
          (by omega)
        rw [show m + j + 1 - j = m + 1 by omega, ← Ideal.span_singleton_pow] at hstep
        exact Ideal.pow_le_pow_right (Nat.le_succ m) hstep
    exact ⟨L, fun n ↦ by simpa [SModEq.sub_mem] using hL n⟩
  choose L hL using hlim
  refine ⟨PowerSeries.mk L, fun n ↦ (mem_maximalIdeal_pow_iff n (f n - PowerSeries.mk L)).mpr
    fun j hj ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le' hj with ⟨d, _⟩
  have hsub := hL j (d + 1)
  have hsub_nat : n - j = d + 1 := by omega
  have hdiff : f n - f ((d + 1) + j + 1) ∈ (maximalIdeal p k) ^ n := hf (by omega)
  have hcoeff1 : (f n).coeff j - (f ((d + 1) + j + 1)).coeff j ∈
      Ideal.span {(p : WittVector p k) ^ (n - j)} := by
    rw [← map_sub]
    exact (mem_maximalIdeal_pow_iff n (f n - f ((d + 1) + j + 1))).mp hdiff j hj
  have hcoeff2 : (f ((d + 1) + j + 1)).coeff j - L j ∈
      Ideal.span {(p : WittVector p k) ^ (n - j)} := by
    rw [← Ideal.span_singleton_pow, hsub_nat]
    exact hsub
  have hcomb := add_mem hcoeff1 hcoeff2
  rw [show (f n).coeff j - (f ((d + 1) + j + 1)).coeff j +
      ((f ((d + 1) + j + 1)).coeff j - L j) = (f n - PowerSeries.mk L).coeff j by simp] at hcomb
  exact hcomb

/-- `(WittVector p k)⟦X⟧` is adically complete with respect to `PaperLib.SerreTate.maximalIdeal p
k`. -/
instance isAdicComplete_maximalIdeal :
    IsAdicComplete (maximalIdeal p k) (WittVector p k)⟦X⟧ :=
  { toIsHausdorff := isHausdorff_maximalIdeal
    toIsPrecomplete := isPrecomplete_maximalIdeal }

end PerfectResidue

section UniversalProperty

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
  {A : Type*} [CommRing A] [Algebra (WittVector p k) A]

private theorem sum_range_mul_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) (hf : ∀ a b, n ≤ a + b → f a b = 0) :
    (∑ j ∈ Finset.range n, ∑ ab ∈ Finset.antidiagonal j, f ab.1 ab.2) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, f a b := by
  rw [Finset.sum_sigma' (s := Finset.range n) (t := Finset.antidiagonal),
    ← Finset.sum_product']
  have hfilt : (∑ x ∈ Finset.range n ×ˢ Finset.range n, f x.1 x.2) =
      ∑ x ∈ (Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 + q.2 < n),
        f x.1 x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1 + q.2 < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), hf q.1 q.2 (not_lt.mp hq)]
  rw [hfilt]
  refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx₁ hx₂
    rcases x₁ with ⟨j₁, a₁, b₁⟩
    rcases x₂ with ⟨j₂, a₂, b₂⟩
    dsimp at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hj : j₁ = j₂ := by
      have h1 : a₁ + b₁ = j₁ := hx₁.2
      have h2 : a₁ + b₁ = j₂ := hx₂.2
      exact h1.symm.trans h2
    subst hj
    rfl
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨hq.2, rfl⟩
  · intro x _
    rfl

private noncomputable def evalTruncAlgHom (I : Ideal A) (tA : A) (htA : tA ∈ I) (n : ℕ) :
    (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A ⧸ I ^ n where
  toFun F := Ideal.Quotient.mk (I ^ n) (∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j)
  map_one' := by
    rcases n with _ | n
    · have : Subsingleton (A ⧸ (I ^ 0 : Ideal A)) :=
        Ideal.Quotient.subsingleton_iff.mpr ((pow_zero I).trans Ideal.one_eq_top)
      exact Subsingleton.elim _ _
    · rw [Finset.sum_range_succ', pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_one, one_smul]
      have h0 : ∑ j ∈ Finset.range n,
          ((1 : (WittVector p k)⟦X⟧).coeff (j + 1)) • tA ^ (j + 1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [PowerSeries.coeff_one]
      rw [h0, zero_add, map_one]
  map_mul' F G := by
    let mk : A →+* A ⧸ I ^ n := Ideal.Quotient.mk (I ^ n)
    have hcoeff : ∀ j, ((F * G).coeff j) • tA ^ j =
        ∑ ab ∈ Finset.antidiagonal j, (F.coeff ab.1 * G.coeff ab.2) • tA ^ (ab.1 + ab.2) := by
      intro j
      rw [PowerSeries.coeff_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal.mp hab]
    change mk (∑ j ∈ Finset.range n, ((F * G).coeff j) • tA ^ j) =
      mk (∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j) *
        mk (∑ j ∈ Finset.range n, (G.coeff j) • tA ^ j)
    simp_rw [hcoeff, map_sum]
    rw [sum_range_mul_eq_sum_antidiagonal n (fun a b ↦ mk ((F.coeff a * G.coeff b) • tA ^ (a + b)))
      (fun a b hab ↦ by
        rw [Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hab (Ideal.pow_mem_pow htA (a + b))))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← map_mul]
    congr 1
    rw [map_mul, pow_add]
    ring
  map_zero' := by simp only [map_zero, zero_smul, Finset.sum_const_zero]
  map_add' F G := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  commutes' w := by
    rcases n with _ | n
    · have : Subsingleton (A ⧸ (I ^ 0 : Ideal A)) :=
        Ideal.Quotient.subsingleton_iff.mpr ((pow_zero I).trans Ideal.one_eq_top)
      exact Subsingleton.elim _ _
    · rw [Finset.sum_range_succ', pow_zero, PowerSeries.algebraMap_eq,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C]
      have h0 : ∑ j ∈ Finset.range n,
          ((PowerSeries.C w : (WittVector p k)⟦X⟧).coeff (j + 1)) • tA ^ (j + 1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)),
            zero_smul]
      rw [h0, zero_add, Algebra.smul_def, mul_one]
      rfl

private theorem evalTruncAlgHom_apply (I : Ideal A) (tA : A) (htA : tA ∈ I) (n : ℕ)
    (F : (WittVector p k)⟦X⟧) :
    evalTruncAlgHom I tA htA n F =
      Ideal.Quotient.mk (I ^ n) (∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j) :=
  rfl

private theorem factorPow_comp_evalTruncAlgHom (I : Ideal A) (tA : A) (htA : tA ∈ I)
    {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right hle)).comp
        (evalTruncAlgHom I tA htA n) =
      evalTruncAlgHom I tA htA m := by
  ext F
  simp only [AlgHom.comp_apply, Ideal.Quotient.factorₐ_apply, evalTruncAlgHom_apply,
    Ideal.Quotient.factor_mk, map_sum]
  refine (Finset.sum_subset (Finset.range_mono hle) fun j _ hjm ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hjm
  rw [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hjm (Ideal.pow_mem_pow htA j))

/-- Universal evaluation homomorphism `(WittVector p k)⟦X⟧ →ₐ[WittVector p k] A` sending `X` to
`tA ∈ I` (and `1 + X` to `1 + tA`) in any `I`-adically complete `WittVector p k`-algebra `A`. -/
def evalAtCoord {I : Ideal A} [IsAdicComplete I A] (tA : A) (htA : tA ∈ I) :
    (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A :=
  IsAdicComplete.liftAlgHom I (evalTruncAlgHom I tA htA)
    (fun hle ↦ factorPow_comp_evalTruncAlgHom I tA htA hle)

/-- `PaperLib.SerreTate.evalAtCoord` is congruent modulo `I ^ n` to the `n`-th partial sum
`∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j`. -/
theorem evalAtCoord_smodEq {I : Ideal A} [IsAdicComplete I A] (tA : A) (htA : tA ∈ I) (n : ℕ)
    (F : (WittVector p k)⟦X⟧) :
    evalAtCoord (p := p) (k := k) tA htA F ≡
      ∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j [SMOD (I ^ n : Ideal A)] := by
  rw [SModEq.idealQuotientMk]
  have hmk := congrArg (fun φ : (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A ⧸ I ^ n ↦ φ F)
    (IsAdicComplete.mkₐ_comp_liftAlgHom I (evalTruncAlgHom I tA htA)
      (fun hle ↦ factorPow_comp_evalTruncAlgHom I tA htA hle) n)
  simp [evalAtCoord, evalTruncAlgHom_apply] at hmk ⊢

/-- `PaperLib.SerreTate.evalAtCoord` maps `PowerSeries.X` to `tA`. -/
@[simp, grind =]
theorem evalAtCoord_X {I : Ideal A} [IsAdicComplete I A] (tA : A) (htA : tA ∈ I) :
    evalAtCoord (p := p) (k := k) tA htA PowerSeries.X = tA := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  refine (evalAtCoord_smodEq tA htA n PowerSeries.X).trans ?_
  rcases n with _ | _ | n
  · rw [pow_zero, Ideal.one_eq_top, SModEq.sub_mem]
    exact Submodule.mem_top
  · rw [pow_one, SModEq.sub_mem, Finset.sum_range_one, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm one_ne_zero), zero_smul, zero_sub, neg_mem_iff]
    exact htA
  · have hsum : (∑ j ∈ Finset.range (n + 2),
        (PowerSeries.coeff j (PowerSeries.X : (WittVector p k)⟦X⟧)) • tA ^ j) = tA := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [PowerSeries.coeff_X]
    rw [hsum]

/-- `PaperLib.SerreTate.evalAtCoord` maps `PaperLib.SerreTate.serreTateQ` to `1 + tA`. -/
@[simp, grind =]
theorem evalAtCoord_serreTateQ {I : Ideal A} [IsAdicComplete I A] (tA : A) (htA : tA ∈ I) :
    evalAtCoord (p := p) (k := k) tA htA (serreTateQ (WittVector p k)) = 1 + tA := by
  rw [serreTateQ_def, map_add, map_one, evalAtCoord_X]

/-- Any `WittVector p k`-algebra homomorphism satisfying the `I`-adic partial-sum congruences
equals `PaperLib.SerreTate.evalAtCoord`. -/
theorem eq_evalAtCoord_of_smodEq {I : Ideal A} [IsAdicComplete I A] (tA : A) (htA : tA ∈ I)
    (φ : (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A)
    (hφ : ∀ n F, φ F ≡ ∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j [SMOD (I ^ n : Ideal A)]) :
    φ = evalAtCoord tA htA := by
  ext F
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  exact (hφ n F).trans (evalAtCoord_smodEq tA htA n F).symm

/-- Any `WittVector p k`-algebra homomorphism `(WittVector p k)⟦X⟧ →ₐ[WittVector p k] A` sending
`PowerSeries.X` to `tA ∈ I` equals `PaperLib.SerreTate.evalAtCoord tA htA`. -/
theorem eq_evalAtCoord_of_apply_X {I : Ideal A} [IsAdicComplete I A] (tA : A) (htA : tA ∈ I)
    (φ : (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A) (hφX : φ PowerSeries.X = tA) :
    φ = evalAtCoord tA htA := by
  refine eq_evalAtCoord_of_smodEq tA htA φ fun n F ↦ ?_
  have hdecomp := PowerSeries.eq_X_pow_mul_shift_add_trunc n F
  rw [← Polynomial.eval₂_C_X_eq_coe, PowerSeries.eval₂_trunc_eq_sum_range] at hdecomp
  have hφ_eq := congrArg φ hdecomp
  rw [map_add, map_mul, map_pow, hφX, map_sum] at hφ_eq
  have hsum : (∑ j ∈ Finset.range n,
      φ (PowerSeries.C (F.coeff j) * PowerSeries.X ^ j)) =
      ∑ j ∈ Finset.range n, (F.coeff j) • tA ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, hφX, ← PowerSeries.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
  rw [hsum] at hφ_eq
  rw [SModEq.sub_mem, hφ_eq, add_sub_cancel_right]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow htA n)

/-- Evaluating at `PowerSeries.X` inside `(WittVector p k)⟦X⟧` itself is the identity algebra
homomorphism. -/
theorem evalAtCoord_X_self [CharP k p] [PerfectRing k p] :
    evalAtCoord (p := p) (k := k) (I := maximalIdeal p k)
        (PowerSeries.X : (WittVector p k)⟦X⟧) (X_mem_maximalIdeal p k) =
      AlgHom.id (WittVector p k) (WittVector p k)⟦X⟧ := by
  symm
  exact eq_evalAtCoord_of_apply_X _ (X_mem_maximalIdeal p k) (AlgHom.id _ _) rfl

/-- When `(p : A) ∈ I` and `k` is perfect of characteristic `p`, `PaperLib.SerreTate.evalAtCoord`
maps
`PaperLib.SerreTate.maximalIdeal p k` into `I` (and hence `(maximalIdeal p k) ^ n` into `I ^ n`). -/
theorem map_maximalIdeal_evalAtCoord_le [CharP k p] [PerfectRing k p] {I : Ideal A}
    [IsAdicComplete I A] (hpI : (p : A) ∈ I) (tA : A) (htA : tA ∈ I) :
    (maximalIdeal p k).map (evalAtCoord (p := p) (k := k) tA htA).toRingHom ≤ I := by
  rw [maximalIdeal_eq_span, Ideal.map_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_, (rfl | rfl), rfl⟩
  · change evalAtCoord (p := p) (k := k) tA htA (PowerSeries.C (p : WittVector p k)) ∈ I
    rw [map_natCast (PowerSeries.C : WittVector p k →+* _) p, map_natCast]
    exact hpI
  · change evalAtCoord (p := p) (k := k) tA htA PowerSeries.X ∈ I
    rw [evalAtCoord_X]
    exact htA

/-- Universal evaluation homomorphism sending `PaperLib.SerreTate.serreTateQ` to a `1`-unit `qA`
with
`qA - 1 ∈ I`. -/
def evalAtOneUnit {I : Ideal A} [IsAdicComplete I A] (qA : A) (hqA : qA - 1 ∈ I) :
    (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A :=
  evalAtCoord (qA - 1) hqA

/-- Defining formula for `PaperLib.SerreTate.evalAtOneUnit`. -/
theorem evalAtOneUnit_def {I : Ideal A} [IsAdicComplete I A] (qA : A) (hqA : qA - 1 ∈ I) :
    evalAtOneUnit (p := p) (k := k) qA hqA = evalAtCoord (qA - 1) hqA :=
  by rfl

/-- When `(p : A) ∈ I` and `k` is perfect of characteristic `p`, `PaperLib.SerreTate.evalAtOneUnit`
maps
`PaperLib.SerreTate.maximalIdeal p k` into `I`. -/
theorem map_maximalIdeal_evalAtOneUnit_le [CharP k p] [PerfectRing k p] {I : Ideal A}
    [IsAdicComplete I A] (hpI : (p : A) ∈ I) (qA : A) (hqA : qA - 1 ∈ I) :
    (maximalIdeal p k).map (evalAtOneUnit (p := p) (k := k) qA hqA).toRingHom ≤ I := by
  rw [evalAtOneUnit_def]
  exact map_maximalIdeal_evalAtCoord_le hpI (qA - 1) hqA

/-- `PaperLib.SerreTate.evalAtOneUnit` sends `PowerSeries.X` to `qA - 1`. -/
@[simp, grind =]
theorem evalAtOneUnit_X {I : Ideal A} [IsAdicComplete I A] (qA : A) (hqA : qA - 1 ∈ I) :
    evalAtOneUnit (p := p) (k := k) qA hqA PowerSeries.X = qA - 1 :=
  evalAtCoord_X (qA - 1) hqA

/-- `PaperLib.SerreTate.evalAtOneUnit` sends `PaperLib.SerreTate.serreTateQ` to `qA`. -/
@[simp, grind =]
theorem evalAtOneUnit_serreTateQ {I : Ideal A} [IsAdicComplete I A] (qA : A) (hqA : qA - 1 ∈ I) :
    evalAtOneUnit (p := p) (k := k) qA hqA (serreTateQ (WittVector p k)) = qA := by
  rw [evalAtOneUnit_def, evalAtCoord_serreTateQ]
  abel

/-- Any `WittVector p k`-algebra homomorphism sending `PaperLib.SerreTate.serreTateQ` to `qA` equals
`PaperLib.SerreTate.evalAtOneUnit qA hqA`. -/
theorem eq_evalAtOneUnit_of_apply_serreTateQ {I : Ideal A} [IsAdicComplete I A]
    (qA : A) (hqA : qA - 1 ∈ I) (φ : (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A)
    (hφq : φ (serreTateQ (WittVector p k)) = qA) :
    φ = evalAtOneUnit qA hqA := by
  refine eq_evalAtCoord_of_apply_X (qA - 1) hqA φ ?_
  have hq : φ PowerSeries.X = φ (serreTateQ (WittVector p k)) - 1 := by
    rw [serreTateQ_def, map_add, map_one, add_sub_cancel_left]
  rw [hq, hφq]

end UniversalProperty

end PowerSeriesRing

section Witnesses

/-- Concrete evaluation witness over `WittVector 3 (ZMod 3)⟦X⟧` into `ZMod 9`: evaluating at
`q_A = 4 = 1 + 3` sends `serreTateQ` to `4 ≠ 1`, `X` to `3 ≠ 0`, and `wittOfPadicInt 3 (ZMod 3)`
is injective. -/
private theorem wittVector3_evalAtOneUnit_zmod9_witness :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    let π : WittVector 3 (ZMod 3) →+* ZMod 9 :=
      (PadicInt.toZModPow 2).comp (WittVector.equiv 3).toRingHom
    let _ : Algebra (WittVector 3 (ZMod 3)) (ZMod 9) := π.toAlgebra
    let I : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
    have hI : I ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, eq_bot_iff]
      refine Ideal.span_le.mpr ?_
      rintro _ rfl
      change (3 : ZMod 9) ^ 2 = 0
      decide
    let _ : IsAdicComplete I (ZMod 9) := isAdicComplete_of_pow_eq_bot ⟨2, hI⟩
    let h4 : (4 : ZMod 9) - 1 ∈ I := by
      rw [show (4 : ZMod 9) - 1 = 3 by decide]
      exact Ideal.subset_span rfl
    Function.Injective (wittOfPadicInt 3 (ZMod 3)) ∧
      evalAtOneUnit (p := 3) (k := ZMod 3) (4 : ZMod 9) h4
        (serreTateQ (WittVector 3 (ZMod 3))) = 4 ∧
      evalAtOneUnit (p := 3) (k := ZMod 3) (4 : ZMod 9) h4 PowerSeries.X ≠ 0 := by
  intro _inst π _ I hI _ h4
  refine ⟨wittOfPadicInt_injective 3 (ZMod 3), evalAtOneUnit_serreTateQ 4 h4, ?_⟩
  rw [evalAtOneUnit_X]
  decide

end Witnesses

end PaperLib.SerreTate
