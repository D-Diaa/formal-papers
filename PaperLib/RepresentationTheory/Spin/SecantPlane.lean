module

public import PaperLib.LinearAlgebra.CliffordAlgebra.BivectorExponential
public import PaperLib.RepresentationTheory.Spin.SecantFieldAction
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Rational Bivector-Exponential Secant Planes in Even Half-Spin Spaces

This module constructs rational bivector-exponential secant planes in even half-spin spaces and
instantiates the quadratic similarity field action on split-even spinor polarizations:

1. **Rational bivector-exponential secant planes** (`ExteriorAlgebra.bivectorCos`,
   `ExteriorAlgebra.bivectorSin`, `TauCeti.SpinPolarizationData.bivectorSecantPlane`): over a
   characteristic-zero field `F`, the truncated even and odd power series of a bivector
   `Θ : ⋀[F]^2 W` span a `2`-dimensional even subspace whose base change over `K` with
   `α ^ 2 = algebraMap F K (-d)` contains the conjugate pure spinors `bivectorExp (±α • Θ)`.
2. **Concrete split-even witness**
   (`TauCeti.SpinPolarizationData.splitEvenPolarization_two_secantPlane_witness`): instantiates the
   entire pipeline on `splitEvenPolarization ℚ 2` over `QuadraticAlgebra ℚ (-1) 0`.

## Main declarations

- `ExteriorAlgebra.bivectorCos`, `ExteriorAlgebra.bivectorSin`,
  `ExteriorAlgebra.bivectorExp_eq_sum_pow`, `ExteriorAlgebra.exteriorBaseChangeAlgHom`,
  `ExteriorAlgebra.baseChangeBivector`, `ExteriorAlgebra.bivectorExp_smul_baseChangeBivector`,
  `ExteriorAlgebra.bivectorExp_neg_smul_baseChangeBivector`,
  `ExteriorAlgebra.linearIndependent_bivectorCos_bivectorSin`
- `TauCeti.SpinPolarizationData.bivectorSecantPlane`,
  `TauCeti.SpinPolarizationData.finrank_bivectorSecantPlane`,
  `TauCeti.SpinPolarizationData.bivectorSecantPlane_le_spinPlus`,
  `TauCeti.SpinPolarizationData.splitEvenPolarization_two_secantPlane_witness`
-/

public section

open CliffordAlgebra Module TensorProduct

/-! ### 1. Bivector-Exponential Rational Secant Planes -/

namespace ExteriorAlgebra

section BivectorTrig

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma mem_exteriorPower_pow_bivector (Θ : ⋀[F]^2 W) (k : ℕ) :
    (Θ : ExteriorAlgebra F W) ^ k ∈ ⋀[F]^(2 * k) W := by
  rw [mul_comm]
  exact SetLike.pow_mem_graded k Θ.2

private lemma bivector_mem_evenOdd_zero (Θ : ⋀[F]^2 W) :
    (Θ : ExteriorAlgebra F W) ∈ evenOdd (0 : QuadraticForm F W) 0 := by
  have hx :
      (Θ : ExteriorAlgebra F W) ∈ Submodule.span F (Set.range (ExteriorAlgebra.ιMulti F 2)) := by
    rw [exteriorPower.ιMulti_span_fixedDegree]
    exact Θ.2
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hx
  rintro _ ⟨v, rfl⟩
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
  exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (0 : QuadraticForm F W) (v 0) (v 1)

private lemma bivector_pow_mem_evenOdd_zero (Θ : ⋀[F]^2 W) (k : ℕ) :
    (Θ : ExteriorAlgebra F W) ^ k ∈ evenOdd (0 : QuadraticForm F W) 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    have hlen : Even ([] : List W).length := by simp
    simpa using CliffordAlgebra.prod_map_ι_mem_evenOdd_zero_of_even_length
      (Q := (0 : QuadraticForm F W)) hlen
  | succ k ih =>
    rw [pow_succ]
    exact CliffordAlgebra.evenOdd_mul_le (Q := (0 : QuadraticForm F W)) 0 0
      (Submodule.mul_mem_mul ih (bivector_mem_evenOdd_zero Θ))

private lemma algebraMapInv_eq_zero_of_mem_exteriorPower_pos {d : ℕ} (hd : d ≠ 0)
    {x : ExteriorAlgebra F W} (hx : x ∈ ⋀[F]^d W) : algebraMapInv x = 0 := by
  have h0 : (TauCeti.exteriorPower.proj F W 0 x : ExteriorAlgebra F W) = 0 := by
    rw [TauCeti.exteriorPower.coe_proj_of_mem hx, ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
  rw [coe_proj_zero] at h0
  have hinj : Function.Injective (algebraMap F (ExteriorAlgebra F W)) :=
    Function.LeftInverse.injective (g := algebraMapInv) fun r ↦ by
      rw [AlgHom.commutes]
      rfl
  exact hinj (h0.trans (map_zero _).symm)

private lemma bivector_pow_eq_zero_of_finrank_lt [FiniteDimensional F W] (Θ : ⋀[F]^2 W)
    {k : ℕ} (hk : Module.finrank F W < 2 * k) :
    (Θ : ExteriorAlgebra F W) ^ k = 0 := by
  let x : ⋀[F]^(2 * k) W := ⟨(Θ : ExteriorAlgebra F W) ^ k, mem_exteriorPower_pow_bivector Θ k⟩
  exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt (2 * k) hk x)

/-- Rational even (cosine) bivector exponential component:
`∑ m ≤ finrank F W, ((-d)^m / (2m)!) • Θ^(2m)`. -/
noncomputable def bivectorCos [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    ExteriorAlgebra F W :=
  ∑ m ∈ Finset.range
      (@Fintype.card (Module.Free.ChooseBasisIndex F W)
        (Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)) + 1),
    ((-d) ^ m * (((Units.mk0 ((2 * m).factorial : F)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))))⁻¹ : Fˣ) : F)) •
      (Θ : ExteriorAlgebra F W) ^ (2 * m)

/-- Defining formula for `ExteriorAlgebra.bivectorCos`. -/
theorem bivectorCos_def [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    bivectorCos d Θ =
      ∑ m ∈ Finset.range (Module.finrank F W + 1),
        ((-d) ^ m / ((2 * m).factorial : F)) • (Θ : ExteriorAlgebra F W) ^ (2 * m) := by
  have hcard :
      @Fintype.card (Module.Free.ChooseBasisIndex F W)
          (Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)) =
        Module.finrank F W := by
    let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)
    rw [Module.finrank_eq_card_chooseBasisIndex F W]
  unfold bivectorCos
  rw [hcard]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv]

/-- Rational odd (sine) bivector exponential component:
`∑ m ≤ finrank F W, ((-d)^m / (2m + 1)!) • Θ^(2m + 1)`. -/
noncomputable def bivectorSin [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    ExteriorAlgebra F W :=
  ∑ m ∈ Finset.range
      (@Fintype.card (Module.Free.ChooseBasisIndex F W)
        (Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)) + 1),
    ((-d) ^ m * (((Units.mk0 ((2 * m + 1).factorial : F)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))))⁻¹ : Fˣ) : F)) •
      (Θ : ExteriorAlgebra F W) ^ (2 * m + 1)

/-- Defining formula for `ExteriorAlgebra.bivectorSin`. -/
theorem bivectorSin_def [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    bivectorSin d Θ =
      ∑ m ∈ Finset.range (Module.finrank F W + 1),
        ((-d) ^ m / ((2 * m + 1).factorial : F)) • (Θ : ExteriorAlgebra F W) ^ (2 * m + 1) := by
  have hcard :
      @Fintype.card (Module.Free.ChooseBasisIndex F W)
          (Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)) =
        Module.finrank F W := by
    let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex F W)
    rw [Module.finrank_eq_card_chooseBasisIndex F W]
  unfold bivectorSin
  rw [hcard]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv]

/-- `bivectorCos d Θ` lies in the even exterior subalgebra `evenOdd 0 0`. -/
theorem bivectorCos_mem_evenOdd_zero [CharZero F] [FiniteDimensional F W] (d : F)
    (Θ : ⋀[F]^2 W) :
    bivectorCos d Θ ∈ evenOdd (0 : QuadraticForm F W) 0 := by
  rw [bivectorCos_def]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (bivector_pow_mem_evenOdd_zero Θ _)

/-- `bivectorSin d Θ` lies in the even exterior subalgebra `evenOdd 0 0`. -/
theorem bivectorSin_mem_evenOdd_zero [CharZero F] [FiniteDimensional F W] (d : F)
    (Θ : ⋀[F]^2 W) :
    bivectorSin d Θ ∈ evenOdd (0 : QuadraticForm F W) 0 := by
  rw [bivectorSin_def]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (bivector_pow_mem_evenOdd_zero Θ _)

/-- The degree-`0` scalar component of `bivectorCos d Θ` is `1`. -/
@[simp, grind =]
theorem algebraMapInv_bivectorCos [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    algebraMapInv (bivectorCos d Θ) = 1 := by
  rw [bivectorCos_def, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [map_smul, algebraMapInv_eq_zero_of_mem_exteriorPower_pos (by omega)
      (mem_exteriorPower_pow_bivector Θ (2 * m)), smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- The degree-`0` scalar component of `bivectorSin d Θ` is `0`. -/
@[simp, grind =]
theorem algebraMapInv_bivectorSin [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    algebraMapInv (bivectorSin d Θ) = 0 := by
  rw [bivectorSin_def, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [map_smul, algebraMapInv_eq_zero_of_mem_exteriorPower_pos (by omega)
    (mem_exteriorPower_pow_bivector Θ (2 * m + 1)), smul_zero]

/-- The degree-`2` exterior projection of `bivectorSin d Θ` recovers `Θ`. -/
@[simp, grind =]
theorem proj_two_bivectorSin [CharZero F] [FiniteDimensional F W] (d : F) (Θ : ⋀[F]^2 W) :
    TauCeti.exteriorPower.proj F W 2 (bivectorSin d Θ) = Θ := by
  apply Subtype.ext
  rw [bivectorSin_def, map_sum, Submodule.coe_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [map_smul, Submodule.coe_smul_of_tower,
      TauCeti.exteriorPower.coe_proj_of_mem (mem_exteriorPower_pow_bivector Θ (2 * m + 1)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- Whenever `Θ ≠ 0`, `bivectorCos d Θ` and `bivectorSin d Θ` are linearly independent over `F`. -/
theorem linearIndependent_bivectorCos_bivectorSin [CharZero F] [FiniteDimensional F W]
    (d : F) {Θ : ⋀[F]^2 W} (hΘ : Θ ≠ 0) :
    LinearIndependent F ![bivectorCos d Θ, bivectorSin d Θ] := by
  rw [linearIndependent_fin2]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · intro hzero
    change bivectorSin d Θ = 0 at hzero
    have hproj := congrArg (TauCeti.exteriorPower.proj F W 2) hzero
    rw [proj_two_bivectorSin, map_zero] at hproj
    exact hΘ hproj
  · change a • bivectorSin d Θ = bivectorCos d Θ at ha
    have hinv := congrArg algebraMapInv ha
    rw [map_smul, algebraMapInv_bivectorSin, algebraMapInv_bivectorCos, smul_zero] at hinv
    exact zero_ne_one hinv

private lemma contractLeft_bivector_pow (ξ : Module.Dual F W) (β : ⋀[F]^2 W) :
    ∀ k : ℕ, contractLeft (Q := (0 : QuadraticForm F W)) ξ ((β : ExteriorAlgebra F W) ^ (k + 1)) =
      (k + 1 : F) • (contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) *
        (β : ExteriorAlgebra F W) ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := contractLeft_bivector_pow ξ β k
    have hcomm : (β : ExteriorAlgebra F W) *
        contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) =
        contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) *
          (β : ExteriorAlgebra F W) :=
      (ExteriorAlgebra.commute_of_mem_evenOdd_zero (bivector_mem_evenOdd_zero β) _).eq
    have hinv : involute (Q := (0 : QuadraticForm F W)) (β : ExteriorAlgebra F W) = β :=
      involute_eq_of_mem_even (bivector_mem_evenOdd_zero β)
    rw [pow_succ' (β : ExteriorAlgebra F W) (k + 1), CliffordAlgebra.contractLeft_mul, hinv, ih,
      mul_smul_comm, ← mul_assoc, hcomm, mul_assoc, ← pow_succ']
    nth_rw 1 [← one_smul F
      (contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) *
        (β : ExteriorAlgebra F W) ^ (k + 1))]
    rw [← add_smul]
    push_cast
    rw [add_comm]

/-- **Characteristic-zero power-series formula for `bivectorExp`**: on a finite-dimensional
vector space `W` over a characteristic-zero field `F`, `bivectorExp β` equals the truncated
exponential series `∑ k ≤ finrank F W, (k!)⁻¹ • β^k`. -/
theorem bivectorExp_eq_sum_pow [CharZero F] [FiniteDimensional F W] (β : ⋀[F]^2 W) :
    bivectorExp β =
      ∑ k ∈ Finset.range (Module.finrank F W + 1),
        ((k.factorial : F)⁻¹) • (β : ExteriorAlgebra F W) ^ k := by
  symm
  refine eq_bivectorExp_of_algebraMapInv_of_contractLeft ?_ fun ξ ↦ ?_
  · rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [map_smul, algebraMapInv_eq_zero_of_mem_exteriorPower_pos (by omega)
        (mem_exteriorPower_pow_bivector β k), smul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · rw [map_sum, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_range_succ]
    have hzero : contractLeft (Q := (0 : QuadraticForm F W)) ξ
        (((Nat.factorial 0 : F)⁻¹) • (β : ExteriorAlgebra F W) ^ 0) = 0 := by
      simp
    have htop : contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) *
        (((Module.finrank F W).factorial : F)⁻¹ •
          (β : ExteriorAlgebra F W) ^ Module.finrank F W) = 0 := by
      rw [mul_smul_comm]
      have hc1 : contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) ∈
          ⋀[F]^1 W := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ β.2
      have hmem : contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) *
          (β : ExteriorAlgebra F W) ^ Module.finrank F W ∈
          ⋀[F]^(1 + 2 * Module.finrank F W) W :=
        SetLike.mul_mem_graded hc1 (mem_exteriorPower_pow_bivector β (Module.finrank F W))
      have hz : contractLeft (Q := (0 : QuadraticForm F W)) ξ (β : ExteriorAlgebra F W) *
          (β : ExteriorAlgebra F W) ^ Module.finrank F W = 0 :=
        congrArg Subtype.val
          (exteriorPower.eq_zero_of_finrank_lt (1 + 2 * Module.finrank F W) (by omega) ⟨_, hmem⟩)
      rw [hz, smul_zero]
    rw [hzero, add_zero, htop, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, contractLeft_bivector_pow ξ β k, smul_smul, mul_smul_comm]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hk : ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast at hk ⊢
    field_simp [hk]

end BivectorTrig

section BaseChange

variable {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]

/-- Canonical `F`-algebra homomorphism `ExteriorAlgebra F W →ₐ[F] ExteriorAlgebra K (K ⊗[F] W)`
induced by `w ↦ 1 ⊗ₜ[F] w`. -/
noncomputable def exteriorBaseChangeAlgHom (K : Type*) [CommRing K] [Algebra F K] :
    ExteriorAlgebra F W →ₐ[F] ExteriorAlgebra K (K ⊗[F] W) :=
  ((ExteriorAlgebra.baseChangeEquiv F W K).toAlgHom.restrictScalars F).comp
    Algebra.TensorProduct.includeRight

/-- Defining formula for `ExteriorAlgebra.exteriorBaseChangeAlgHom`. -/
theorem exteriorBaseChangeAlgHom_def (K : Type*) [CommRing K] [Algebra F K] :
    exteriorBaseChangeAlgHom (F := F) (W := W) K =
      ((ExteriorAlgebra.baseChangeEquiv F W K).toAlgHom.restrictScalars F).comp
        Algebra.TensorProduct.includeRight := by
  rfl

/-- `exteriorBaseChangeAlgHom` maps generators `ι F w` to `ι K (1 ⊗ₜ[F] w)`. -/
@[simp, grind =]
theorem exteriorBaseChangeAlgHom_ι (K : Type*) [CommRing K] [Algebra F K] (w : W) :
    exteriorBaseChangeAlgHom K (ι F w) = ι K ((1 : K) ⊗ₜ[F] w) := by
  simpa [exteriorBaseChangeAlgHom_def] using
    ExteriorAlgebra.baseChangeEquiv_apply F W K (1 : K) w

/-- `exteriorBaseChangeAlgHom` maps `⋀[F]^d W` into `⋀[K]^d (K ⊗[F] W)`. -/
theorem exteriorBaseChangeAlgHom_mem_exteriorPower (K : Type*) [CommRing K] [Algebra F K]
    (d : ℕ) {x : ExteriorAlgebra F W} (hx : x ∈ ⋀[F]^d W) :
    exteriorBaseChangeAlgHom K x ∈ ⋀[K]^d (K ⊗[F] W) := by
  induction d generalizing x with
  | zero =>
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (by simpa [pow_zero] using hx)
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _
      (SetLike.one_mem_graded (fun i : ℕ ↦ ⋀[K]^i (K ⊗[F] W)))
  | succ d ih =>
    have hx' : x ∈ LinearMap.range (ι F) * ⋀[F]^d W := by simpa [pow_succ'] using hx
    refine Submodule.mul_induction_on hx' ?_
      (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    rintro _ ⟨w, rfl⟩ y hy
    rw [map_mul, exteriorBaseChangeAlgHom_ι]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower ((1 : K) ⊗ₜ[F] w) (ih hy)

/-- Base change of a bivector `Θ : ⋀[F]^2 W` to `⋀[K]^2 (K ⊗[F] W)`. -/
noncomputable def baseChangeBivector (K : Type*) [CommRing K] [Algebra F K] (Θ : ⋀[F]^2 W) :
    ⋀[K]^2 (K ⊗[F] W) :=
  ⟨exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W),
    exteriorBaseChangeAlgHom_mem_exteriorPower K 2 Θ.2⟩

/-- Defining formula for `ExteriorAlgebra.baseChangeBivector`. -/
theorem baseChangeBivector_def (K : Type*) [CommRing K] [Algebra F K] (Θ : ⋀[F]^2 W) :
    baseChangeBivector K Θ =
      ⟨exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W),
        exteriorBaseChangeAlgHom_mem_exteriorPower K 2 Θ.2⟩ := by
  rfl

/-- Underlying exterior-algebra element of `baseChangeBivector K Θ`. -/
@[simp, grind =]
theorem coe_baseChangeBivector (K : Type*) [CommRing K] [Algebra F K] (Θ : ⋀[F]^2 W) :
    (baseChangeBivector K Θ : ExteriorAlgebra K (K ⊗[F] W)) =
      exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W) := by
  rfl

end BaseChange

section BaseChangeIdentity

variable {F K W : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

omit [CharZero F] in
private lemma finrank_baseChange_eq : Module.finrank K (K ⊗[F] W) = Module.finrank F W := by
  let b := Module.finBasis F W
  rw [Module.finrank_eq_card_basis (b.baseChange K), Fintype.card_fin]

private lemma sum_range_mul_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- **Base-change bivector exponential decomposition**: if `α : K` satisfies
`α ^ 2 = algebraMap F K (-d)`, then `bivectorExp (α • baseChangeBivector K Θ)` splits as
`exteriorBaseChangeAlgHom K (bivectorCos d Θ) +
  α • exteriorBaseChangeAlgHom K (bivectorSin d Θ)`. -/
theorem bivectorExp_smul_baseChangeBivector (d : F) (Θ : ⋀[F]^2 W) {α : K}
    (hα : α ^ 2 = algebraMap F K (-d)) :
    bivectorExp (α • baseChangeBivector K Θ) =
      exteriorBaseChangeAlgHom K (bivectorCos d Θ) +
        α • exteriorBaseChangeAlgHom K (bivectorSin d Θ) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : FiniteDimensional K (K ⊗[F] W) :=
    Module.Finite.of_basis ((Module.finBasis F W).baseChange K)
  set n := Module.finrank F W
  set β : ⋀[K]^2 (K ⊗[F] W) := α • baseChangeBivector K Θ
  have hfn : Module.finrank K (K ⊗[F] W) = n := finrank_baseChange_eq
  rw [bivectorExp_eq_sum_pow β, hfn, bivectorCos_def, bivectorSin_def,
    map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  have hext :
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : K)⁻¹) • (β : ExteriorAlgebra K (K ⊗[F] W)) ^ k =
        ∑ k ∈ Finset.range (2 * (n + 1)),
          ((k.factorial : K)⁻¹) • (β : ExteriorAlgebra K (K ⊗[F] W)) ^ k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn ↦ ?_
    rw [Finset.mem_range] at hk hkn
    rw [bivector_pow_eq_zero_of_finrank_lt β (by omega), smul_zero]
  rw [hext, sum_range_mul_two]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hβ_even : (β : ExteriorAlgebra K (K ⊗[F] W)) ^ (2 * m) =
      (algebraMap F K (-d)) ^ m •
        (exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W)) ^ (2 * m) := by
    change (α • exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W)) ^ (2 * m) = _
    rw [smul_pow, pow_mul, hα]
  have hβ_odd : (β : ExteriorAlgebra K (K ⊗[F] W)) ^ (2 * m + 1) =
      (α * (algebraMap F K (-d)) ^ m) •
        (exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W)) ^ (2 * m + 1) := by
    change (α • exteriorBaseChangeAlgHom K (Θ : ExteriorAlgebra F W)) ^ (2 * m + 1) = _
    rw [smul_pow, pow_succ, pow_mul, hα, mul_comm]
  rw [hβ_even, hβ_odd, smul_smul, smul_smul]
  simp only [map_smul, map_pow]
  rw [← algebraMap_smul K ((-d) ^ m / ((2 * m).factorial : F)),
    ← algebraMap_smul K ((-d) ^ m / ((2 * m + 1).factorial : F)),
    map_div₀, map_pow, map_natCast, map_div₀, map_pow, map_natCast, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- **Conjugate base-change bivector exponential decomposition**: if `α : K` satisfies
`α ^ 2 = algebraMap F K (-d)`, then `bivectorExp (-(α • baseChangeBivector K Θ))` equals
`exteriorBaseChangeAlgHom K (bivectorCos d Θ) -
  α • exteriorBaseChangeAlgHom K (bivectorSin d Θ)`. -/
theorem bivectorExp_neg_smul_baseChangeBivector (d : F) (Θ : ⋀[F]^2 W) {α : K}
    (hα : α ^ 2 = algebraMap F K (-d)) :
    bivectorExp (-(α • baseChangeBivector K Θ)) =
      exteriorBaseChangeAlgHom K (bivectorCos d Θ) -
        α • exteriorBaseChangeAlgHom K (bivectorSin d Θ) := by
  have hneg : (-α) ^ 2 = algebraMap F K (-d) := by rw [neg_sq, hα]
  have h := bivectorExp_smul_baseChangeBivector (K := K) d Θ hneg
  simpa [neg_smul, sub_eq_add_neg] using h

end BaseChangeIdentity

end ExteriorAlgebra

/-! ### 2. Secant Planes in Even Half-Spin Spaces and Concrete Witness -/

namespace TauCeti.SpinPolarizationData

section SecantPlane

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} (P : SpinPolarizationData Q)

/-- `ExteriorAlgebra.bivectorCos d Θ` lies in the even half-spin summand `spinPlus Q P`. -/
theorem bivectorCos_mem_spinPlus [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    ExteriorAlgebra.bivectorCos d Θ ∈ spinPlus Q P :=
  (TauCeti.mem_spinPlus (Q := Q) P).mpr (ExteriorAlgebra.bivectorCos_mem_evenOdd_zero d Θ)

/-- `ExteriorAlgebra.bivectorSin d Θ` lies in the even half-spin summand `spinPlus Q P`. -/
theorem bivectorSin_mem_spinPlus [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    ExteriorAlgebra.bivectorSin d Θ ∈ spinPlus Q P :=
  (TauCeti.mem_spinPlus (Q := Q) P).mpr (ExteriorAlgebra.bivectorSin_mem_evenOdd_zero d Θ)

/-- The **rational bivector-exponential secant plane** spanned by `bivectorCos d Θ` and
`bivectorSin d Θ` in `ExteriorAlgebra F P.W`. -/
noncomputable def bivectorSecantPlane [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    Submodule F (ExteriorAlgebra F P.W) :=
  Submodule.span F {ExteriorAlgebra.bivectorCos d Θ, ExteriorAlgebra.bivectorSin d Θ}

/-- Defining formula for `TauCeti.SpinPolarizationData.bivectorSecantPlane`. -/
theorem bivectorSecantPlane_def [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    P.bivectorSecantPlane d Θ =
      Submodule.span F {ExteriorAlgebra.bivectorCos d Θ, ExteriorAlgebra.bivectorSin d Θ} := by
  rfl

/-- `bivectorCos d Θ` lies in `P.bivectorSecantPlane d Θ`. -/
theorem bivectorCos_mem_bivectorSecantPlane [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    ExteriorAlgebra.bivectorCos d Θ ∈ P.bivectorSecantPlane d Θ :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- `bivectorSin d Θ` lies in `P.bivectorSecantPlane d Θ`. -/
theorem bivectorSin_mem_bivectorSecantPlane [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    ExteriorAlgebra.bivectorSin d Θ ∈ P.bivectorSecantPlane d Θ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- `P.bivectorSecantPlane d Θ` is contained in the even half-spin summand `spinPlus Q P`. -/
theorem bivectorSecantPlane_le_spinPlus [CharZero F] [FiniteDimensional F P.W] (d : F)
    (Θ : ⋀[F]^2 P.W) :
    P.bivectorSecantPlane d Θ ≤ spinPlus Q P := by
  rw [bivectorSecantPlane_def, Submodule.span_le]
  rintro x (rfl | rfl)
  · exact P.bivectorCos_mem_spinPlus d Θ
  · exact P.bivectorSin_mem_spinPlus d Θ

/-- Whenever `Θ ≠ 0`, `P.bivectorSecantPlane d Θ` has dimension `2`. -/
theorem finrank_bivectorSecantPlane [CharZero F] [FiniteDimensional F P.W] (d : F)
    {Θ : ⋀[F]^2 P.W} (hΘ : Θ ≠ 0) :
    Module.finrank F (P.bivectorSecantPlane d Θ) = 2 := by
  have hrange :
      Set.range ![ExteriorAlgebra.bivectorCos d Θ, ExteriorAlgebra.bivectorSin d Θ] =
        {ExteriorAlgebra.bivectorCos d Θ, ExteriorAlgebra.bivectorSin d Θ} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [bivectorSecantPlane_def, ← hrange,
    finrank_span_eq_card (ExteriorAlgebra.linearIndependent_bivectorCos_bivectorSin d hΘ),
    Fintype.card_fin]

end SecantPlane

section ConcreteWitness

private abbrev QGauss : Type := QuadraticAlgebra ℚ (-1) 0

private lemma not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  have hnn : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  linarith

local instance instFactNotIsSquareNegOne : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨not_isSquare_neg_one_rat⟩

private lemma starAlgEquiv_invol :
    (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := (-1 : ℚ)) (b := 0)).trans
      QuadraticAlgebra.starAlgEquiv = AlgEquiv.refl := by
  refine AlgEquiv.ext fun z ↦ ?_
  rw [AlgEquiv.trans_apply, QuadraticAlgebra.starAlgEquiv_apply,
    QuadraticAlgebra.starAlgEquiv_apply, star_star]
  rfl

private noncomputable def splitEvenTwoBilin :
    QGauss →ₗ[QGauss] TauCeti.SplitEvenSpace ℚ 2 →ₗ[ℚ] TauCeti.SplitEvenSpace QGauss 2 where
  toFun k :=
    { toFun := fun v ↦
        ({ toFun := fun u ↦
             ∑ j : Fin 2, k * algebraMap ℚ QGauss (v.1 (Pi.single j (1 : ℚ))) * u j
           map_add' := fun u₁ u₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
           map_smul' := fun c u ↦ by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
             refine Finset.sum_congr rfl fun j _ ↦ by ring },
         fun j ↦ k * algebraMap ℚ QGauss (v.2 j))
      map_add' := fun v₁ v₂ ↦ by
        refine Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
        · simp [add_mul, mul_add, Finset.sum_add_distrib]
        · simp [mul_add]
      map_smul' := fun c v ↦ by
        refine Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
        · simp only [Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul, map_mul,
            LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
            Algebra.smul_def]
          ring }
  map_add' k₁ k₂ := by
    refine LinearMap.ext fun v ↦ Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
    · simp [add_mul, Finset.sum_add_distrib]
    · simp [add_mul]
  map_smul' c k := by
    refine LinearMap.ext fun v ↦ Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

private noncomputable def splitEvenTwoFwd :
    (QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) →ₗ[QGauss] TauCeti.SplitEvenSpace QGauss 2 :=
  TensorProduct.AlgebraTensorModule.lift splitEvenTwoBilin

private noncomputable def splitEvenTwoInv :
    TauCeti.SplitEvenSpace QGauss 2 →ₗ[QGauss] (QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) where
  toFun w :=
    (∑ j : Fin 2, w.1 (Pi.single j 1) ⊗ₜ[ℚ] (LinearMap.proj (R := ℚ) j, 0)) +
      (∑ j : Fin 2, w.2 j ⊗ₜ[ℚ] (0, Pi.single j (1 : ℚ)))
  map_add' w₁ w₂ := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply,
      TensorProduct.add_tmul, Finset.sum_add_distrib]
    abel
  map_smul' c w := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, TensorProduct.smul_tmul' (R' := QGauss), Finset.smul_sum, smul_add]

private noncomputable def splitEvenTwoBaseChangeEquiv :
    (QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) ≃ₗ[QGauss] TauCeti.SplitEvenSpace QGauss 2 :=
  LinearEquiv.ofLinearMap splitEvenTwoFwd splitEvenTwoInv
    (by
      refine LinearMap.ext fun w ↦ Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun i ↦ ?_)
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, splitEvenTwoInv,
          splitEvenTwoFwd, splitEvenTwoBilin, map_add, map_sum,
          TensorProduct.AlgebraTensorModule.lift_tmul, Prod.fst_add, Prod.fst_sum,
          LinearMap.add_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, map_zero, mul_zero]
        simp only [Fin.sum_univ_two, Fin.isValue]
        have hu : u =
            u 0 • Pi.single (M := fun _ : Fin 2 ↦ QGauss) 0 1 +
            u 1 • Pi.single (M := fun _ : Fin 2 ↦ QGauss) 1 1 := by
          funext j
          fin_cases j <;> simp
        conv_rhs => rw [hu]
        simp only [map_add, map_smul, smul_eq_mul, LinearMap.proj_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          map_one, map_zero, mul_one, mul_zero]
        ring
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, splitEvenTwoInv,
          splitEvenTwoFwd, splitEvenTwoBilin, map_add, map_sum,
          TensorProduct.AlgebraTensorModule.lift_tmul, Prod.snd_add, Prod.snd_sum,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply, Pi.zero_apply,
          map_zero, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Fin.sum_univ_two]
        fin_cases i <;> simp)
    (by
      have hinv : (splitEvenTwoInv.comp splitEvenTwoFwd).restrictScalars ℚ =
          (LinearMap.id :
            (QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) →ₗ[QGauss] _).restrictScalars ℚ := by
        refine TensorProduct.ext' fun k v ↦ ?_
        simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.id_apply,
          splitEvenTwoFwd, TensorProduct.AlgebraTensorModule.lift_tmul, splitEvenTwoBilin,
          splitEvenTwoInv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        have hv :
            v = (v.1 (Pi.single 0 1) • (LinearMap.proj (R := ℚ) 0, (0 : Fin 2 → ℚ)) +
                v.1 (Pi.single 1 1) • (LinearMap.proj (R := ℚ) 1, (0 : Fin 2 → ℚ))) +
              (v.2 0 • ((0 : Module.Dual ℚ (Fin 2 → ℚ)), Pi.single 0 (1 : ℚ)) +
                v.2 1 • ((0 : Module.Dual ℚ (Fin 2 → ℚ)), Pi.single 1 (1 : ℚ))) := by
          refine Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun i ↦ ?_)
          · have hu : u =
                u 0 • Pi.single (M := fun _ : Fin 2 ↦ ℚ) 0 1 +
                u 1 • Pi.single (M := fun _ : Fin 2 ↦ ℚ) 1 1 := by
              funext j; fin_cases j <;> simp
            conv_lhs => rw [hu]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.zero_apply, LinearMap.proj_apply, Prod.fst_add, Prod.smul_fst,
              smul_eq_mul, mul_zero, add_zero]
            ring
          · fin_cases i <;> simp
        conv_rhs => rw [hv]
        simp only [TensorProduct.tmul_add, ← TensorProduct.smul_tmul (R' := ℚ),
          Algebra.smul_def, Fin.sum_univ_two, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          mul_one, mul_zero, zero_add, add_zero, mul_comm k]
      exact LinearMap.ext fun x ↦ LinearMap.congr_fun hinv x)

private lemma splitEvenTwoBaseChangeEquiv_tmul (k : QGauss) (v : TauCeti.SplitEvenSpace ℚ 2) :
    splitEvenTwoBaseChangeEquiv (k ⊗ₜ[ℚ] v) =
      ({ toFun := fun u ↦ ∑ j : Fin 2, k * algebraMap ℚ QGauss (v.1 (Pi.single j 1)) * u j
         map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
         map_smul' := fun c u ↦ by
           simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           refine Finset.sum_congr rfl fun j _ ↦ by ring },
       fun j ↦ k * algebraMap ℚ QGauss (v.2 j)) := by
  rfl

private lemma splitEvenTwoBaseChangeEquiv_isometry (x : QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) :
    TauCeti.splitEvenForm QGauss 2 (splitEvenTwoBaseChangeEquiv x) =
      (TauCeti.splitEvenForm ℚ 2).baseChange QGauss x := by
  have hpol : ∀ a b : QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2,
      (TauCeti.splitEvenForm QGauss 2).polarBilin (splitEvenTwoBaseChangeEquiv a)
          (splitEvenTwoBaseChangeEquiv b) =
        ((TauCeti.splitEvenForm ℚ 2).baseChange QGauss).polarBilin a b := by
    intro a b
    rw [QuadraticForm.polarBilin_baseChange]
    induction a using TensorProduct.inductionOn with
    | tmul k₁ v₁ =>
      induction b using TensorProduct.inductionOn with
      | tmul k₂ v₂ =>
        rw [splitEvenTwoBaseChangeEquiv_tmul, splitEvenTwoBaseChangeEquiv_tmul,
          QuadraticMap.polarBilin_apply_apply, TauCeti.polar_splitEvenForm,
          LinearMap.BilinForm.baseChange_tmul, QuadraticMap.polarBilin_apply_apply,
          TauCeti.polar_splitEvenForm]
        have hv1 : v₁.1 v₂.2 = ∑ j : Fin 2, v₁.1 (Pi.single j 1) * v₂.2 j := by
          have h2 : v₂.2 = ∑ j : Fin 2, v₂.2 j • Pi.single j (1 : ℚ) := by
            ext i; simp [Pi.single_apply]
          conv_lhs => rw [h2, map_sum]
          simp [mul_comm]
        have hv2 : v₂.1 v₁.2 = ∑ j : Fin 2, v₂.1 (Pi.single j 1) * v₁.2 j := by
          have h1 : v₁.2 = ∑ j : Fin 2, v₁.2 j • Pi.single j (1 : ℚ) := by
            ext i; simp [Pi.single_apply]
          conv_lhs => rw [h1, map_sum]
          simp [mul_comm]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, hv1, hv2, map_add, map_sum,
          map_mul]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        ring
      | add b₁ b₂ hb₁ hb₂ => simp [map_add, hb₁, hb₂]
    | add a₁ a₂ ha₁ ha₂ => simp [map_add, ha₁, ha₂]
  have h2 : (2 : QGauss) * TauCeti.splitEvenForm QGauss 2 (splitEvenTwoBaseChangeEquiv x) =
      (2 : QGauss) * (TauCeti.splitEvenForm ℚ 2).baseChange QGauss x := by
    have hp := hpol x x
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self] at hp
    simpa [two_smul, two_mul] using hp
  exact mul_left_cancel₀ (by norm_num : (2 : QGauss) ≠ 0) h2

private lemma splitEvenTwoBaseChangeEquiv_conj (x : QGauss ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) :
    splitEvenTwoBaseChangeEquiv (QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _ x) =
      ({ toFun := fun u ↦ ∑ j : Fin 2,
          star ((splitEvenTwoBaseChangeEquiv x).1 (Pi.single j 1)) * u j
         map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
         map_smul' := fun c u ↦ by
           simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           refine Finset.sum_congr rfl fun j _ ↦ by ring },
       fun j ↦ star ((splitEvenTwoBaseChangeEquiv x).2 j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul k v =>
    rw [QuadraticMap.baseChangeConj_tmul, splitEvenTwoBaseChangeEquiv_tmul,
      splitEvenTwoBaseChangeEquiv_tmul]
    refine Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, QuadraticAlgebra.starAlgEquiv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_apply, ↓reduceIte, mul_one, star_mul]
        have hfix : star (algebraMap ℚ QGauss (v.1 (Pi.single j 1))) =
            algebraMap ℚ QGauss (v.1 (Pi.single j 1)) :=
          QuadraticAlgebra.starAlgEquiv.commutes _
        rw [hfix]; ring
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · simp only [QuadraticAlgebra.starAlgEquiv_apply, star_mul]
      have hfix : star (algebraMap ℚ QGauss (v.2 j)) = algebraMap ℚ QGauss (v.2 j) :=
        QuadraticAlgebra.starAlgEquiv.commutes _
      rw [hfix, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    refine Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
    · simp [add_mul, Finset.sum_add_distrib]
    · simp

private lemma ιInv_contractLeft_smul_ι_mul_ι {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W]
    (d : Module.Dual R W) (c : R) (w₀ w₁ : W) :
    ExteriorAlgebra.ιInv
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R W)) d
          (c • (ExteriorAlgebra.ι R w₀ * ExteriorAlgebra.ι R w₁))) =
      (c * d w₀) • w₁ - (c * d w₁) • w₀ := by
  rw [map_smul]
  change ExteriorAlgebra.ιInv (c • CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R W)) d
      (CliffordAlgebra.ι (0 : QuadraticForm R W) w₀ *
        CliffordAlgebra.ι (0 : QuadraticForm R W) w₁)) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    ← Algebra.commutes, ← Algebra.smul_def, smul_sub, smul_smul, smul_smul,
    map_sub, map_smul, map_smul]
  change (c * d w₀) • ExteriorAlgebra.ιInv (ExteriorAlgebra.ι R w₁) -
    (c * d w₁) • ExteriorAlgebra.ιInv (ExteriorAlgebra.ι R w₀) = _
  simp [ExteriorAlgebra.ιInv]

private lemma splitEvenTwo_graph_mem
    (ΘK : ⋀[QGauss]^2 (TauCeti.splitEvenPolarization QGauss 2).W)
    (hΘK_coe : (ΘK : ExteriorAlgebra QGauss (TauCeti.splitEvenPolarization QGauss 2).W) =
      ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 0) *
        ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 1))
    (c : QGauss) (v : TauCeti.SplitEvenSpace QGauss 2) :
    v ∈ (TauCeti.splitEvenPolarization QGauss 2).bivectorGraph (c • ΘK) ↔
      v.2 0 = c * v.1 (Pi.single 1 1) ∧ v.2 1 = -(c * v.1 (Pi.single 0 1)) := by
  have hbK : ∀ i : Fin 2,
      ((TauCeti.splitEvenBasis QGauss 2 i : (TauCeti.splitEvenPolarization QGauss 2).W) :
        TauCeti.SplitEvenSpace QGauss 2) = (0, Pi.single i 1) :=
    fun i ↦ TauCeti.coe_splitEvenBasis QGauss 2 i
  have hsmul_coe :
      ((c • ΘK : ⋀[QGauss]^2 (TauCeti.splitEvenPolarization QGauss 2).W) :
        ExteriorAlgebra QGauss (TauCeti.splitEvenPolarization QGauss 2).W) =
      c • (ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 0) *
        ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 1)) := by
    rw [Submodule.coe_smul_of_tower, hΘK_coe]
  rw [(TauCeti.splitEvenPolarization QGauss 2).mem_bivectorGraph_iff]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : (y : TauCeti.SplitEvenSpace QGauss 2) ∈
        (⊤ : Submodule QGauss (Module.Dual QGauss (Fin 2 → QGauss))).prod ⊥ := by
      rw [← TauCeti.splitEvenPolarization_W']
      exact y.2
    have hy2 : (y : TauCeti.SplitEvenSpace QGauss 2).2 = 0 := hy'.2
    have hpair : ∀ i : Fin 2,
        (TauCeti.splitEvenPolarization QGauss 2).pairingEquiv y
          (TauCeti.splitEvenBasis QGauss 2 i) =
        (y : TauCeti.SplitEvenSpace QGauss 2).1 (Pi.single i 1) := by
      intro i
      rw [(TauCeti.splitEvenPolarization QGauss 2).pairingEquiv_apply,
        TauCeti.polar_splitEvenForm, hbK, hy2]
      simp
    rw [hsmul_coe, ιInv_contractLeft_smul_ι_mul_ι (R := QGauss), hpair 0, hpair 1] at hy
    have hv1 : v.1 = (y : TauCeti.SplitEvenSpace QGauss 2).1 := by
      have := congrArg Prod.fst hy
      simp only [Prod.fst_add, Prod.fst_neg, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Prod.fst_sub, Prod.smul_fst, hbK, smul_zero, sub_zero, neg_zero, zero_add] at this
      exact this.symm
    have hv2 : v.2 = (c * (y : TauCeti.SplitEvenSpace QGauss 2).1 (Pi.single 1 1)) •
        Pi.single (0 : Fin 2) 1 -
        (c * (y : TauCeti.SplitEvenSpace QGauss 2).1 (Pi.single 0 1)) •
        Pi.single (1 : Fin 2) 1 := by
      have := congrArg Prod.snd hy
      simp only [Prod.snd_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Prod.snd_sub, Prod.smul_snd, hbK, hy2, add_zero, neg_sub] at this
      exact this.symm
    rw [hv1, hv2]
    constructor <;> simp
  · rintro ⟨hv0, hv1⟩
    let y : (TauCeti.splitEvenPolarization QGauss 2).W' :=
      ⟨(v.1, 0), by rw [TauCeti.splitEvenPolarization_W']; exact ⟨trivial, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hpair : ∀ i : Fin 2,
        (TauCeti.splitEvenPolarization QGauss 2).pairingEquiv y
          (TauCeti.splitEvenBasis QGauss 2 i) =
        v.1 (Pi.single i 1) := by
      intro i
      rw [(TauCeti.splitEvenPolarization QGauss 2).pairingEquiv_apply,
        TauCeti.polar_splitEvenForm, hbK]
      simp [y]
    rw [hsmul_coe, ιInv_contractLeft_smul_ι_mul_ι (R := QGauss), hpair 0, hpair 1]
    refine Prod.ext (LinearMap.ext fun u ↦ ?_) (funext fun j ↦ ?_)
    · simp only [Prod.fst_add, Prod.fst_neg, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Prod.fst_sub, Prod.smul_fst, hbK, smul_zero, sub_zero, neg_zero, zero_add]
      rfl
    · fin_cases j <;> simp [y, hbK, hv0, hv1]

private lemma splitEvenTwo_nullSpace_isCompl
    (ΘK : ⋀[QGauss]^2 (TauCeti.splitEvenPolarization QGauss 2).W)
    (hΘK_coe : (ΘK : ExteriorAlgebra QGauss (TauCeti.splitEvenPolarization QGauss 2).W) =
      ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 0) *
        ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 1)) :
    let ω : QGauss := QuadraticAlgebra.omega
    IsCompl
      ((TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (ω • ΘK)))
      ((TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (-(ω • ΘK)))) := by
  intro ω
  have hN₁ :
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (ω • ΘK)) =
      (TauCeti.splitEvenPolarization QGauss 2).bivectorGraph (ω • ΘK) :=
    (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace_bivectorExp
      (TauCeti.splitEvenPolarization_line QGauss 2) (ω • ΘK)
  have hneg_smul : -(ω • ΘK) = (-ω) • ΘK := (neg_smul ω ΘK).symm
  have hN₂ :
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (-(ω • ΘK))) =
      (TauCeti.splitEvenPolarization QGauss 2).bivectorGraph ((-ω) • ΘK) := by
    rw [← hneg_smul]
    exact (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace_bivectorExp
      (TauCeti.splitEvenPolarization_line QGauss 2) (-(ω • ΘK))
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, hN₁, hN₂]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := Submodule.mem_inf.mp hv
    rw [splitEvenTwo_graph_mem ΘK hΘK_coe] at hv₁ hv₂
    have hω0 : ω ≠ 0 := by
      intro h
      have := congrArg QuadraticAlgebra.im h
      simp [ω] at this
    have h2ω : (2 : QGauss) * ω ≠ 0 := mul_ne_zero (by norm_num) hω0
    have hf1 : v.1 (Pi.single 1 1) = 0 := by
      have hsum : (2 : QGauss) * ω * v.1 (Pi.single 1 1) = 0 := by
        have := hv₁.1.symm.trans hv₂.1
        linear_combination this
      exact (mul_eq_zero.mp hsum).resolve_left h2ω
    have hf0 : v.1 (Pi.single 0 1) = 0 := by
      have hsum : (2 : QGauss) * ω * v.1 (Pi.single 0 1) = 0 := by
        have := hv₁.2.symm.trans hv₂.2
        linear_combination -this
      exact (mul_eq_zero.mp hsum).resolve_left h2ω
    have hv1_zero : v.1 = 0 := by
      refine LinearMap.ext fun u ↦ ?_
      have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
        refine funext fun j ↦ ?_
        fin_cases j <;> simp
      rw [hu, map_add, map_smul, map_smul, hf0, hf1]
      simp
    have hv2_zero : v.2 = 0 := by
      refine funext fun j ↦ ?_
      fin_cases j <;> simp [hv₁.1, hv₁.2, hf0, hf1]
    exact Prod.ext hv1_zero hv2_zero
  · rw [Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    have hω_sq : ω ^ 2 = -1 := by
      rw [sq]
      simpa [ω] using QuadraticAlgebra.omega_mul_omega_eq_mk (R := ℚ) (a := (-1 : ℚ)) (b := 0)
    let f₁ : Module.Dual QGauss (Fin 2 → QGauss) :=
      (2 : QGauss)⁻¹ •
        (v.1 + (ω * v.2 1) • LinearMap.proj 0 + (-(ω * v.2 0)) • LinearMap.proj 1)
    let f₂ : Module.Dual QGauss (Fin 2 → QGauss) := v.1 - f₁
    have hf1_0 : f₁ (Pi.single 0 1) = (2 : QGauss)⁻¹ * (v.1 (Pi.single 0 1) + ω * v.2 1) := by
      simp [f₁]; ring
    have hf1_1 : f₁ (Pi.single 1 1) = (2 : QGauss)⁻¹ * (v.1 (Pi.single 1 1) - ω * v.2 0) := by
      simp [f₁]; ring
    let x₁ : TauCeti.SplitEvenSpace QGauss 2 :=
      (f₁, ![ω * f₁ (Pi.single 1 1), -(ω * f₁ (Pi.single 0 1))])
    let x₂ : TauCeti.SplitEvenSpace QGauss 2 :=
      (f₂, ![(-ω) * f₂ (Pi.single 1 1), -((-ω) * f₂ (Pi.single 0 1))])
    refine ⟨x₁, (splitEvenTwo_graph_mem ΘK hΘK_coe ω x₁).mpr ⟨rfl, rfl⟩,
      x₂, (splitEvenTwo_graph_mem ΘK hΘK_coe (-ω) x₂).mpr ⟨rfl, rfl⟩, ?_⟩
    refine Prod.ext (by simp [x₁, x₂, f₂]) (funext fun j ↦ ?_)
    have h2 : (2 : QGauss) ≠ 0 := by norm_num
    fin_cases j
    · change ω * f₁ (Pi.single 1 1) + (-ω) * (v.1 (Pi.single 1 1) - f₁ (Pi.single 1 1)) = v.2 0
      rw [hf1_1]
      field_simp [h2]
      ring_nf
      rw [hω_sq]
      ring
    · change -(ω * f₁ (Pi.single 0 1)) + -((-ω) * (v.1 (Pi.single 0 1) - f₁ (Pi.single 0 1))) =
        v.2 1
      rw [hf1_0]
      field_simp [h2]
      ring_nf
      rw [hω_sq]
      ring

private lemma splitEvenTwo_conj_eq
    (ΘK : ⋀[QGauss]^2 (TauCeti.splitEvenPolarization QGauss 2).W)
    (hΘK_coe : (ΘK : ExteriorAlgebra QGauss (TauCeti.splitEvenPolarization QGauss 2).W) =
      ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 0) *
        ExteriorAlgebra.ι QGauss (TauCeti.splitEvenBasis QGauss 2 1)) :
    let ω : QGauss := QuadraticAlgebra.omega
    let W₁ :=
      ((TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (ω • ΘK))).comap splitEvenTwoBaseChangeEquiv.toLinearMap
    let W₂ :=
      ((TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (-(ω • ΘK)))).comap splitEvenTwoBaseChangeEquiv.toLinearMap
    W₂ = W₁.map (QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _) := by
  intro ω W₁ W₂
  have hN₁ :
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (ω • ΘK)) =
      (TauCeti.splitEvenPolarization QGauss 2).bivectorGraph (ω • ΘK) :=
    (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace_bivectorExp
      (TauCeti.splitEvenPolarization_line QGauss 2) (ω • ΘK)
  have hneg_smul : -(ω • ΘK) = (-ω) • ΘK := (neg_smul ω ΘK).symm
  have hN₂ :
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (-(ω • ΘK))) =
      (TauCeti.splitEvenPolarization QGauss 2).bivectorGraph ((-ω) • ΘK) := by
    rw [← hneg_smul]
    exact (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace_bivectorExp
      (TauCeti.splitEvenPolarization_line QGauss 2) (-(ω • ΘK))
  have hstar_ω : star ω = -ω := by
    ext <;> simp [ω, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ext x
  rw [Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _ x, ?_,
      QuadraticMap.baseChangeConj_involutive starAlgEquiv_invol x⟩
    change splitEvenTwoBaseChangeEquiv
      (QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _ x) ∈
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (ω • ΘK))
    rw [hN₁, splitEvenTwo_graph_mem ΘK hΘK_coe, splitEvenTwoBaseChangeEquiv_conj]
    change splitEvenTwoBaseChangeEquiv x ∈
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (-(ω • ΘK))) at hx
    rw [hN₂, splitEvenTwo_graph_mem ΘK hΘK_coe] at hx
    constructor
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, hx.1, star_mul, star_neg, hstar_ω, neg_neg]
      rw [Finset.sum_eq_single (1 : Fin 2)]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, hx.2, star_neg, star_mul, hstar_ω, neg_neg]
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
  · rintro ⟨y, hy, rfl⟩
    change splitEvenTwoBaseChangeEquiv
      (QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _ y) ∈
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (-(ω • ΘK)))
    rw [hN₂, splitEvenTwo_graph_mem ΘK hΘK_coe, splitEvenTwoBaseChangeEquiv_conj]
    change splitEvenTwoBaseChangeEquiv y ∈
      (TauCeti.splitEvenPolarization QGauss 2).spinorNullSpace
        (ExteriorAlgebra.bivectorExp (ω • ΘK)) at hy
    rw [hN₁, splitEvenTwo_graph_mem ΘK hΘK_coe] at hy
    constructor
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, hy.1, star_mul, hstar_ω]
      rw [Finset.sum_eq_single (1 : Fin 2)]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, hy.2, star_neg, star_mul, hstar_ω]
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- **Concrete non-vacuity witness on `splitEvenPolarization ℚ 2`** over
`QuadraticAlgebra ℚ (-1) 0`: for `Θ = e₀ ∧ e₁` and `d = 1`, the rational secant plane
`bivectorSecantPlane 1 Θ` is a `2`-dimensional subspace of `spinPlus`, the conjugate bivector
exponentials `exp(ω • Θ)` and `exp(-ω • Θ)` over `QuadraticAlgebra ℚ (-1) 0` are even pure spinors
whose null spaces pull back to complementary `star`-conjugate totally isotropic subspaces `W₁, W₂`,
and `secantFieldAction` yields an injective `ℚ`-algebra homomorphism
`QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] Module.End ℚ V` acting by similarities with multiplier
`QuadraticAlgebra.norm`. -/
theorem splitEvenPolarization_two_secantPlane_witness :
    let K : Type := QuadraticAlgebra ℚ (-1) 0
    have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by
      rintro ⟨r, hr⟩
      have hnn : (0 : ℚ) ≤ r * r := mul_self_nonneg r
      linarith⟩
    let P := TauCeti.splitEvenPolarization ℚ 2
    let PK := TauCeti.splitEvenPolarization K 2
    let b := TauCeti.splitEvenBasis ℚ 2
    let bK := TauCeti.splitEvenBasis K 2
    let Θ : ⋀[ℚ]^2 P.W :=
      (b.exteriorPower 2) ⟨{0, 1}, by simp⟩
    let ΘK : ⋀[K]^2 PK.W :=
      (bK.exteriorPower 2) ⟨{0, 1}, by simp⟩
    let ω : K := QuadraticAlgebra.omega
    let hσ : (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := (-1 : ℚ)) (b := 0)).trans
        QuadraticAlgebra.starAlgEquiv = AlgEquiv.refl := by
      refine AlgEquiv.ext fun z ↦ ?_
      rw [AlgEquiv.trans_apply, QuadraticAlgebra.starAlgEquiv_apply,
        QuadraticAlgebra.starAlgEquiv_apply, star_star]
      rfl
    let hfix : ∀ z : K, QuadraticAlgebra.starAlgEquiv z = z → ∃ c : ℚ, z = algebraMap ℚ K c := by
      intro z hz
      refine ⟨z.re, ?_⟩
      have him : -z.im = z.im := by
        have h := congrArg QuadraticAlgebra.im hz
        simpa [QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.im_star] using h
      have him0 : z.im = 0 := by linarith
      ext
      · rw [QuadraticAlgebra.algebraMap_re]
      · rw [him0, QuadraticAlgebra.algebraMap_im]
    Module.finrank ℚ (P.bivectorSecantPlane 1 Θ) = 2 ∧
    P.bivectorSecantPlane 1 Θ ≤ spinPlus _ P ∧
    PK.IsPureSpinor (ExteriorAlgebra.bivectorExp (ω • ΘK)) ∧
    ExteriorAlgebra.bivectorExp (ω • ΘK) ∈ spinPlus _ PK ∧
    PK.IsPureSpinor (ExteriorAlgebra.bivectorExp (-(ω • ΘK))) ∧
    ExteriorAlgebra.bivectorExp (-(ω • ΘK)) ∈ spinPlus _ PK ∧
    ∃ (W₁ W₂ : Submodule K (K ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2))
      (hcompl : IsCompl W₁ W₂)
      (hconj : W₂ = W₁.map (QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _)),
      ((TauCeti.splitEvenForm ℚ 2).baseChange K).IsTotallyIsotropic W₁ ∧
      (∃ e : (K ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) ≃ₗ[K] TauCeti.SplitEvenSpace K 2,
        (∀ x, TauCeti.splitEvenForm K 2 (e x) = (TauCeti.splitEvenForm ℚ 2).baseChange K x) ∧
        W₁ = (PK.spinorNullSpace (ExteriorAlgebra.bivectorExp (ω • ΘK))).comap e.toLinearMap ∧
        W₂ = (PK.spinorNullSpace (ExteriorAlgebra.bivectorExp (-(ω • ΘK)))).comap
          e.toLinearMap) ∧
      Function.Injective (QuadraticMap.secantFieldAction
        QuadraticAlgebra.starAlgEquiv hσ hfix W₁ W₂ hcompl hconj) ∧
      ∀ (k : K) (v w : TauCeti.SplitEvenSpace ℚ 2),
        (TauCeti.splitEvenForm ℚ 2).polarBilin
            (QuadraticMap.secantFieldAction
              QuadraticAlgebra.starAlgEquiv hσ hfix W₁ W₂ hcompl hconj k v)
            (QuadraticMap.secantFieldAction
              QuadraticAlgebra.starAlgEquiv hσ hfix W₁ W₂ hcompl hconj k w) =
          k.norm • (TauCeti.splitEvenForm ℚ 2).polarBilin v w := by
  intro K hfact P PK b bK Θ ΘK ω hσ hfix
  have hΘ_ne : Θ ≠ 0 := (b.exteriorPower 2).ne_zero ⟨{0, 1}, by simp⟩
  have hfin : Module.finrank ℚ (P.bivectorSecantPlane 1 Θ) = 2 :=
    P.finrank_bivectorSecantPlane 1 hΘ_ne
  have hle : P.bivectorSecantPlane 1 Θ ≤ spinPlus _ P := P.bivectorSecantPlane_le_spinPlus 1 Θ
  have hpure₁ : PK.IsPureSpinor (ExteriorAlgebra.bivectorExp (ω • ΘK)) :=
    PK.isPureSpinor_bivectorExp (TauCeti.splitEvenPolarization_line K 2) (ω • ΘK)
  have heven₁ : ExteriorAlgebra.bivectorExp (ω • ΘK) ∈ spinPlus _ PK :=
    PK.bivectorExp_mem_spinPlus (ω • ΘK)
  have hpure₂ : PK.IsPureSpinor (ExteriorAlgebra.bivectorExp (-(ω • ΘK))) :=
    PK.isPureSpinor_bivectorExp (TauCeti.splitEvenPolarization_line K 2) (-(ω • ΘK))
  have heven₂ : ExteriorAlgebra.bivectorExp (-(ω • ΘK)) ∈ spinPlus _ PK :=
    PK.bivectorExp_mem_spinPlus (-(ω • ΘK))
  have hΘK_coe : (ΘK : ExteriorAlgebra K PK.W) =
      ExteriorAlgebra.ι K (bK 0) * ExteriorAlgebra.ι K (bK 1) := by
    have h1 := ExteriorAlgebra.basis_eq_coe_basis (m := 2) bK ⟨{0, 1}, by simp⟩
    have h2 := TauCeti.ExteriorAlgebra.basis_pair bK (show (0 : Fin 2) < 1 by decide)
    exact h1.symm.trans h2
  let N₁ := PK.spinorNullSpace (ExteriorAlgebra.bivectorExp (ω • ΘK))
  let N₂ := PK.spinorNullSpace (ExteriorAlgebra.bivectorExp (-(ω • ΘK)))
  have hNcompl : IsCompl N₁ N₂ := splitEvenTwo_nullSpace_isCompl ΘK hΘK_coe
  let W₁ : Submodule K (K ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) :=
    N₁.comap splitEvenTwoBaseChangeEquiv.toLinearMap
  let W₂ : Submodule K (K ⊗[ℚ] TauCeti.SplitEvenSpace ℚ 2) :=
    N₂.comap splitEvenTwoBaseChangeEquiv.toLinearMap
  have hcompl : IsCompl W₁ W₂ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro x ⟨hx₁, hx₂⟩
      have h0 : splitEvenTwoBaseChangeEquiv x = 0 := by
        have hmem : splitEvenTwoBaseChangeEquiv x ∈ N₁ ⊓ N₂ := ⟨hx₁, hx₂⟩
        rwa [hNcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact splitEvenTwoBaseChangeEquiv.injective (h0.trans (map_zero _).symm)
    · rw [Submodule.eq_top_iff']
      intro x
      have hx : splitEvenTwoBaseChangeEquiv x ∈ N₁ ⊔ N₂ := by
        rw [hNcompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hx
      rw [Submodule.mem_sup]
      refine ⟨splitEvenTwoBaseChangeEquiv.symm y₁, by simpa [W₁] using hy₁,
        splitEvenTwoBaseChangeEquiv.symm y₂, by simpa [W₂] using hy₂, ?_⟩
      apply splitEvenTwoBaseChangeEquiv.injective
      simp [map_add, hy]
  have hconj : W₂ = W₁.map (QuadraticMap.baseChangeConj QuadraticAlgebra.starAlgEquiv _) :=
    splitEvenTwo_conj_eq ΘK hΘK_coe
  have hiso₁ : ((TauCeti.splitEvenForm ℚ 2).baseChange K).IsTotallyIsotropic W₁ := by
    rw [QuadraticMap.isTotallyIsotropic_iff]
    intro x hx
    rw [← splitEvenTwoBaseChangeEquiv_isometry]
    exact QuadraticMap.isTotallyIsotropic_iff.mp hpure₁.isTotallyIsotropic_spinorNullSpace _ hx
  have hW₁_ne : W₁ ≠ ⊥ := by
    intro hbot
    have h0 : N₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hmem : splitEvenTwoBaseChangeEquiv.symm y ∈ W₁ := by simpa [W₁] using hy
      rw [hbot, Submodule.mem_bot] at hmem
      simpa using congrArg splitEvenTwoBaseChangeEquiv hmem
    have hdim := hpure₁.finrank_spinorNullSpace
    rw [show PK.spinorNullSpace (ExteriorAlgebra.bivectorExp (ω • ΘK)) = N₁ from rfl, h0,
      finrank_bot, TauCeti.finrank_splitEvenPolarization_W] at hdim
    omega
  have hinj := QuadraticMap.secantFieldAction_injective QuadraticAlgebra.starAlgEquiv
    hσ hfix hcompl hconj hW₁_ne
  refine ⟨hfin, hle, hpure₁, heven₁, hpure₂, heven₂, W₁, W₂, hcompl, hconj, hiso₁,
    ⟨splitEvenTwoBaseChangeEquiv, splitEvenTwoBaseChangeEquiv_isometry, rfl, rfl⟩,
    hinj, fun k v w ↦ ?_⟩
  have hsim := QuadraticMap.polarBilin_secantFieldAction QuadraticAlgebra.starAlgEquiv
    hσ hfix (TauCeti.splitEvenForm ℚ 2) hcompl hiso₁ hconj k v w
  have hnorm : QuadraticMap.involutionNorm QuadraticAlgebra.starAlgEquiv
      hσ hfix k = k.norm := by
    apply (algebraMap ℚ K).injective
    rw [QuadraticMap.algebraMap_involutionNorm, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      QuadraticAlgebra.starAlgEquiv_apply]
  rwa [hnorm] at hsim

end ConcreteWitness

end TauCeti.SpinPolarizationData
