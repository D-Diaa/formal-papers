module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCuspInvariants
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinityChart

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.Smooth.Regular

/-!
# Formal Completion at Infinity and Regularity of the Special Fiber

Over a regular Noetherian domain `V` of characteristic zero containing a primitive `L`-th root of
unity `ζ` with `IsUnit (L : V)` (`4 ≤ L`), this module identifies the formal completion
`V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L` at `t = 1/j` with the Tate cusp invariant ring
`tateCuspInvariantsPS ζ h4 hζ`, and deduces regularity of the special fiber `κ₁ ⊗[V] Y1InfRing`
when `V` is a discrete valuation ring.

## Main Declarations

* `y1InfRingTensorPowerSeriesEquiv`: ring isomorphism
  `V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃+* tateCuspInvariantsPS ζ h4 hζ`.
* `y1InfRingTensorPowerSeriesEquiv_tmul_one`: compatibility on `V⟦X⟧ ⊗ₜ 1`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), V.1–V.2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), Ch. 8 & 10.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial PowerSeries TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateEquivariance
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspAlgebra
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspInvariants
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCuspCompletion

universe u

/-! ### 2. Formal Completion at Infinity and Regularity of the Special Fiber -/

section FormalCompletion

variable {V K₁ : Type u} [CommRing V] [Field K₁] [Algebra V K₁]
  [IsDomain V] [IsRegularRing V] [IsFractionRing V K₁] [CharZero K₁]
  {L : ℕ} [NeZero L]

/-- Polynomial-power series truncation decomposition: every `f ∈ R⟦X⟧` equals `p + X ^ k * g`
for a polynomial `p : R[X]` and a power series `g : R⟦X⟧`. -/
private theorem powerSeries_eq_poly_add_X_pow_mul {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    ∃ (p : R[X]) (g : R⟦X⟧), f = (p : R⟦X⟧) + PowerSeries.X ^ k * g := by
  let p : R[X] := f.trunc k
  let g : R⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + k) f
  refine ⟨p, g, ?_⟩
  ext n
  rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases hn : n < k
  · have hle : ¬ k ≤ n := not_le.mpr hn
    simp [hn, PowerSeries.coeff_X_pow_mul', hle]
  · push Not at hn
    have hlt : ¬ n < k := not_lt.mpr hn
    simp [hlt, PowerSeries.coeff_X_pow_mul', hn, g, Nat.sub_add_cancel hn]

/-- Every element of `R⟦X⟧ ⊗[R[X]] M` decomposes modulo `X ^ k` as
`(1 ⊗ₜ b) + (X ^ k ⊗ₜ 1) * z'`. -/
private theorem tensor_powerSeries_eq_one_tmul_add_X_pow_mul {R M : Type*} [CommRing R]
    [CommRing M] [Algebra R[X] M] (z : R⟦X⟧ ⊗[R[X]] M) (k : ℕ) :
    ∃ (b : M) (z' : R⟦X⟧ ⊗[R[X]] M),
      z = (1 : R⟦X⟧) ⊗ₜ[R[X]] b + (((PowerSeries.X : R⟦X⟧) ^ k) ⊗ₜ[R[X]] (1 : M)) * z' := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    obtain ⟨p, g, rfl⟩ := powerSeries_eq_poly_add_X_pow_mul f k
    refine ⟨p • m, g ⊗ₜ[R[X]] m, ?_⟩
    rw [TensorProduct.add_tmul]
    congr 1
    · change (algebraMap R[X] R⟦X⟧ p) ⊗ₜ[R[X]] m = (1 : R⟦X⟧) ⊗ₜ[R[X]] (p • m)
      rw [← mul_one (algebraMap R[X] R⟦X⟧ p), ← Algebra.smul_def, TensorProduct.smul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨b₁, z₁', hz₁⟩ := h₁
    obtain ⟨b₂, z₂', hz₂⟩ := h₂
    refine ⟨b₁ + b₂, z₁' + z₂', ?_⟩
    rw [hz₁, hz₂, TensorProduct.tmul_add, mul_add]
    ring

/-- Polynomial-in-Laurent intersection: if `p / X ^ r ∈ R⟦X⟧` inside `TateLaurentRing R` for a
domain `R`, then `p / X ^ r ∈ R[X]`. -/
private theorem mem_poly_of_mem_powerSeries_and_polyAway {R : Type*} [CommRing R] [IsDomain R]
    {p : R[X]} {r : ℕ} {f : R⟦X⟧}
    (h : (p : R⟦X⟧) = PowerSeries.X ^ r * f) :
    ∃ q : R[X], p = Polynomial.X ^ r * q ∧ (q : R⟦X⟧) = f := by
  have hlt : ∀ i < r, p.coeff i = 0 := fun i hi ↦ by
    have h1 := congrArg (PowerSeries.coeff i) h
    have hle : ¬ r ≤ i := not_le.mpr hi
    simpa [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', hle] using h1
  let q : R[X] := ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff (j + r)) * Polynomial.X ^ j
  have hpq : p = Polynomial.X ^ r * q := by
    ext i
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hi : r ≤ i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hdeg : i - r < p.natDegree + 1
      · rw [Finset.sum_eq_single (i - r)]
        · simp [Nat.sub_add_cancel hi]
        · intro j _ hji; simp [hji.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hdeg) hmem
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          have hjne : i - r ≠ j := fun heq ↦ hdeg (heq ▸ Finset.mem_range.mp hj)
          simp [hjne]]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact hlt i (not_le.mp hi)
  refine ⟨q, hpq, ?_⟩
  have h1 : PowerSeries.X ^ r * (q : R⟦X⟧) = PowerSeries.X ^ r * f := by
    rw [← h, hpq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  exact (powerSeries_isSMulRegular_X R).pow r (by simpa [smul_eq_mul] using h1)

/-- Monic factor integrality: if `P ∈ R[X][1/X][Y]` is monic and divides a monic polynomial
`f ∈ R⟦X⟧[Y]` over `FractionRing R⟦X⟧` (with `R` a domain), then all coefficients of `P` lie in
`R[X]`. -/
private theorem poly_coeffs_in_poly_of_dvd_powerSeries {R : Type*} [CommRing R] [IsDomain R]
    {P : (Localization.Away (Polynomial.X : R[X]))[X]}
    (hP : P.Monic) {f : (R⟦X⟧)[X]} (hf : f.Monic)
    (hmap : (P.map (IsLocalization.Away.lift (Polynomial.X : R[X])
      (g := (algebraMap R⟦X⟧ (FractionRing R⟦X⟧)).comp
        (Polynomial.coeToPowerSeries.ringHom (R := R)))
      (by
        rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        exact IsLocalization.map_units (FractionRing R⟦X⟧)
          ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩))) ∣
      f.map (algebraMap R⟦X⟧ (FractionRing R⟦X⟧))) :
    ∀ i : ℕ, ∃ q : R[X],
      P.coeff i = algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) q := by
  let ψ_loc : Localization.Away (Polynomial.X : R[X]) →+* TateLaurentRing R :=
    IsLocalization.Away.lift (Polynomial.X : R[X])
      (g := (algebraMap R⟦X⟧ (TateLaurentRing R)).comp
        (Polynomial.coeToPowerSeries.ringHom (R := R)))
      (by
        rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        exact IsLocalization.Away.algebraMap_isUnit PowerSeries.X)
  let ψ_frac : TateLaurentRing R →+* FractionRing R⟦X⟧ :=
    IsLocalization.Away.lift (PowerSeries.X : R⟦X⟧)
      (g := algebraMap R⟦X⟧ (FractionRing R⟦X⟧))
      (IsLocalization.map_units (FractionRing R⟦X⟧)
        ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩)
  have hψ_frac_inj : Function.Injective ψ_frac := by
    refine (IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_
    constructor
    · intro h
      simpa [ψ_frac] using congrArg ψ_frac h
    · intro h
      exact congrArg (algebraMap R⟦X⟧ (TateLaurentRing R))
        (IsFractionRing.injective R⟦X⟧ (FractionRing R⟦X⟧) h)
  have hcomp : ψ_frac.comp ψ_loc = IsLocalization.Away.lift (Polynomial.X : R[X])
      (g := (algebraMap R⟦X⟧ (FractionRing R⟦X⟧)).comp
        (Polynomial.coeToPowerSeries.ringHom (R := R)))
      (by
        rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        exact IsLocalization.map_units (FractionRing R⟦X⟧)
          ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : R[X]))
    apply Polynomial.ringHom_ext
    · intro r; simp [ψ_loc, ψ_frac]
    · simp [ψ_loc, ψ_frac]
  let K := FractionRing R⟦X⟧
  let E := AlgebraicClosure K
  let PE : E[X] := (P.map (ψ_frac.comp ψ_loc)).map (algebraMap K E)
  let fE : E[X] := (f.map (algebraMap R⟦X⟧ K)).map (algebraMap K E)
  have hPE_dvd : PE ∣ fE := Polynomial.map_dvd (algebraMap K E) (hcomp.symm ▸ hmap)
  have hPE_monic : PE.Monic := (hP.map _).map _
  have hPE_splits : PE.Splits := IsAlgClosed.splits PE
  have hroots_int : ∀ α ∈ PE.roots, IsIntegral R⟦X⟧ α := by
    intro α hα
    have hrootP : PE.IsRoot α := (Polynomial.mem_roots hPE_monic.ne_zero).mp hα
    have hrootf : fE.IsRoot α := by
      obtain ⟨g, hg⟩ := hPE_dvd
      rw [Polynomial.IsRoot.def, hg, Polynomial.eval_mul, hrootP, zero_mul]
    refine ⟨f, hf, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    change (f.map ((algebraMap K E).comp (algebraMap R⟦X⟧ K))).eval α = 0
    rw [← Polynomial.map_map]
    exact hrootf
  have hcoeff_int_E : ∀ i : ℕ, IsIntegral R⟦X⟧ (PE.coeff i) := by
    have hprod : PE = (PE.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      hPE_splits.eq_prod_roots_of_monic hPE_monic
    have hmult_int : ∀ (s : Multiset E), (∀ a ∈ s, IsIntegral R⟦X⟧ a) →
        ∀ i : ℕ, IsIntegral R⟦X⟧ ((s.map fun a ↦ Polynomial.X - Polynomial.C a).prod.coeff i) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ i
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      | cons a s ih =>
        intro hs i
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul]
        have ha : IsIntegral R⟦X⟧ a := hs a (Multiset.mem_cons_self a s)
        have hih := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
        refine IsIntegral.sub ?_ (ha.mul (hih i))
        cases i with
        | zero =>
          simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
          exact isIntegral_zero
        | succ n =>
          rw [Polynomial.coeff_X_mul]
          exact hih n
    rw [hprod]
    exact hmult_int PE.roots hroots_int
  intro i
  have hiE : IsIntegral R⟦X⟧ (algebraMap K E (ψ_frac (ψ_loc (P.coeff i)))) := by
    have h := hcoeff_int_E i
    simpa [PE, Polynomial.coeff_map] using h
  have hi_laurent : IsIntegral R⟦X⟧ (ψ_loc (P.coeff i)) := by
    obtain ⟨g, hg_monic, hg_eval⟩ := hiE
    refine ⟨g, hg_monic, ?_⟩
    apply hψ_frac_inj
    apply (algebraMap K E).injective
    rw [map_zero, map_zero, ← hg_eval]
    have hev : ∀ (q : (R⟦X⟧)[X]),
        algebraMap K E (ψ_frac (Polynomial.eval₂ (algebraMap R⟦X⟧ (TateLaurentRing R))
          (ψ_loc (P.coeff i)) q)) =
        Polynomial.eval₂ (algebraMap R⟦X⟧ E)
          (algebraMap K E (ψ_frac (ψ_loc (P.coeff i)))) q := by
      intro q
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1
      ext s
      simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply R⟦X⟧ K E, ψ_frac,
        IsLocalization.Away.lift_eq]
      rfl
    exact hev g
  obtain ⟨s, hs⟩ := isIntegrallyClosed_powerSeries_in_away (R := R) _ hi_laurent
  obtain ⟨⟨p, ⟨_, r, rfl⟩⟩, hp⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : R[X])) (P.coeff i)
  dsimp only at hp
  have hp_ps : (p : R⟦X⟧) = PowerSeries.X ^ r * s := by
    have hinj_ps : Function.Injective (algebraMap R⟦X⟧ (TateLaurentRing R)) :=
      IsLocalization.injective (M := Submonoid.powers (PowerSeries.X : R⟦X⟧)) (TateLaurentRing R)
        (by
          rintro _ ⟨k, rfl⟩
          rw [mem_nonZeroDivisors_iff]
          have hreg := (powerSeries_isSMulRegular_X R).pow k
          exact ⟨fun x hx ↦ hreg (by simpa [smul_eq_mul] using hx),
            fun x hx ↦ hreg (by simpa [smul_eq_mul, mul_comm] using hx)⟩)
    apply hinj_ps
    have h1 := congrArg ψ_loc hp
    rw [map_mul, map_pow, map_pow] at h1
    have hX : ψ_loc (algebraMap R[X] _ Polynomial.X) =
        algebraMap R⟦X⟧ (TateLaurentRing R) PowerSeries.X := by
      simp [ψ_loc]
    have hp' : ψ_loc (algebraMap R[X] _ p) = algebraMap R⟦X⟧ (TateLaurentRing R) (p : R⟦X⟧) := by
      simp [ψ_loc]
    rw [hX, hp', ← hs, ← map_pow, ← map_mul, mul_comm] at h1
    exact h1.symm
  obtain ⟨q, hq, _⟩ := mem_poly_of_mem_powerSeries_and_polyAway hp_ps
  refine ⟨q, ?_⟩
  have _hinj_poly : Function.Injective
      (algebraMap R[X] (Localization.Away (Polynomial.X : R[X]))) :=
    IsLocalization.injective (M := Submonoid.powers (Polynomial.X : R[X])) _ (by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k Polynomial.X_ne_zero))
  have hunitX : IsUnit (algebraMap R[X] (Localization.Away (Polynomial.X : R[X]))
      (Polynomial.X ^ r)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : R[X])).pow r
  apply hunitX.mul_right_cancel
  rw [hp, hq, map_mul, mul_comm]

/-- Universal `RingHom` lift out of `A ⊗[R] B` into any commutative ring `C` with no ambient
`R`-algebra diamond. -/
private noncomputable def ringHomTensorLift {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) :
    A ⊗[R] B →+* C := by
  let : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  exact (Algebra.TensorProduct.lift (R := R) (S := R) (A := A) (B := B) (C := C)
    { toRingHom := f, commutes' := fun _ ↦ rfl }
    { toRingHom := g, commutes' := fun r ↦ (RingHom.congr_fun h r).symm }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

private theorem ringHomTensorLift_tmul {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) (a : A) (b : B) :
    ringHomTensorLift f g h (a ⊗ₜ[R] b) = f a * g b := by
  let : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

omit [CharZero K₁] in
/-- Localized swap isomorphism `TateLaurentRing V ⊗[V[X]] Y1InfRing V K₁ L ≃+*
TateBaseLaurent V ⊗[V[X]] Y1CoordRing V L` compatible with `a ⊗ₜ 1`. -/
private theorem exists_tateLaurent_swap_equiv (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    [IsDomain (Y1CoordRing K₁ L)] [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom)
    [Algebra V[X] (Y1CoordRing V L)]
    (hY_alg : algebraMap V[X] (Y1CoordRing V L) = (y1JAlgHom V L h4).toRingHom) :
    ∃ e : TateLaurentRing V ⊗[V[X]] Y1InfRing V K₁ L ≃+*
        TateBaseLaurent V ⊗[V[X]] Y1CoordRing V L,
      ∀ a : TateLaurentRing V,
        e (a ⊗ₜ[V[X]] 1) = (tateBaseLaurentEquiv V).symm a ⊗ₜ[V[X]] 1 := by
  let B := Y1InfRing V K₁ L
  let Y := Y1CoordRing V L
  let eGL := y1InfAwayEquiv V K₁ L h4 hLV
  have hX_laur : algebraMap V[X] (TateLaurentRing V) Polynomial.X =
      algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X := by
    rw [IsScalarTower.algebraMap_apply V[X] V⟦X⟧ (TateLaurentRing V)]
    exact congrArg (algebraMap V⟦X⟧ (TateLaurentRing V)) Polynomial.coe_X
  have hY_X : algebraMap V[X] Y Polynomial.X = y1JInvariant V L := by
    rw [hY_alg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1JAlgHom_X]
  have hB_X : algebraMap V[X] B Polynomial.X = y1InfT V K₁ L := by
    rw [hAlg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1InfPolyHom_X]
  have hincA_j :
      (Algebra.TensorProduct.includeRight (R := V[X]) (A := TateBaseLaurent V) (B := Y)).toRingHom
        (y1JInvariant V L) =
      algebraMap V[X] (TateBaseLaurent V) Polynomial.X ⊗ₜ[V[X]] (1 : Y) := by
    change (1 : TateBaseLaurent V) ⊗ₜ[V[X]] y1JInvariant V L = _
    rw [← hY_X, ← mul_one (algebraMap V[X] Y Polynomial.X), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hincB_t :
      (Algebra.TensorProduct.includeRight (R := V[X]) (A := TateLaurentRing V) (B := B)).toRingHom
        (y1InfT V K₁ L) =
      algebraMap V[X] (TateLaurentRing V) Polynomial.X ⊗ₜ[V[X]] (1 : B) := by
    change (1 : TateLaurentRing V) ⊗ₜ[V[X]] y1InfT V K₁ L = _
    rw [← hB_X, ← mul_one (algebraMap V[X] B Polynomial.X), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  let toBaseA : Localization.Away (y1JInvariant V L) →+* TateBaseLaurent V ⊗[V[X]] Y :=
    IsLocalization.Away.lift (y1JInvariant V L)
      (g := (Algebra.TensorProduct.includeRight (R := V[X]) (A := TateBaseLaurent V)
        (B := Y)).toRingHom)
      (by
        refine isUnit_iff_exists_inv.mpr
          ⟨(tateBaseLaurentEquiv V).symm
            (algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X) ⊗ₜ[V[X]] 1, ?_⟩
        rw [hincA_j, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        congr 1
        apply (tateBaseLaurentEquiv V).injective
        rw [map_mul, map_one, tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_X,
          (tateBaseLaurentEquiv V).apply_symm_apply, mul_comm, IsLocalization.Away.mul_invSelf])
  let toBaseB : Localization.Away (y1InfT V K₁ L) →+* TateLaurentRing V ⊗[V[X]] B :=
    IsLocalization.Away.lift (y1InfT V K₁ L)
      (g := (Algebra.TensorProduct.includeRight (R := V[X]) (A := TateLaurentRing V)
        (B := B)).toRingHom)
      (by
        refine isUnit_iff_exists_inv.mpr
          ⟨IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] 1, ?_⟩
        rw [hincB_t, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        congr 1
        rw [hX_laur]
        exact IsLocalization.Away.mul_invSelf _)
  have htoBaseA_t : toBaseA (eGL (algebraMap B _ (y1InfT V K₁ L))) =
      (tateBaseLaurentEquiv V).symm
        (algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X) ⊗ₜ[V[X]] 1 := by
    have hmul := congrArg toBaseA (y1InfAwayEquiv_t_mul_j V K₁ L h4 hLV)
    rw [map_mul, map_one] at hmul
    have hj : toBaseA (algebraMap Y _ (y1JInvariant V L)) =
        algebraMap V[X] (TateBaseLaurent V) Polynomial.X ⊗ₜ[V[X]] 1 := by
      rw [IsLocalization.Away.lift_eq]; exact hincA_j
    have hunit : IsUnit (toBaseA (algebraMap Y _ (y1JInvariant V L))) := by
      refine isUnit_iff_exists_inv.mpr
        ⟨(tateBaseLaurentEquiv V).symm
          (algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X) ⊗ₜ[V[X]] 1, ?_⟩
      rw [hj, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      congr 1
      apply (tateBaseLaurentEquiv V).injective
      rw [map_mul, map_one, tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_X,
        (tateBaseLaurentEquiv V).apply_symm_apply, mul_comm, IsLocalization.Away.mul_invSelf]
    apply hunit.mul_right_cancel
    rw [hmul, hj, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have h1 : (tateBaseLaurentEquiv V).symm (algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X) *
        algebraMap V[X] (TateBaseLaurent V) Polynomial.X = 1 := by
      apply (tateBaseLaurentEquiv V).injective
      rw [map_mul, map_one, (tateBaseLaurentEquiv V).apply_symm_apply,
        tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_X, IsLocalization.Away.mul_invSelf]
    rw [h1]
    rfl
  let _ : CommRing (TateLaurentRing V ⊗[V[X]] B) := Algebra.TensorProduct.instCommRing
  let _ : Semiring (TateLaurentRing V ⊗[V[X]] B) := Algebra.TensorProduct.instSemiring
  have htoBaseB_j : toBaseB (eGL.symm (algebraMap Y _ (y1JInvariant V L))) =
      IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] 1 := by
    have hmul := congrArg (fun x ↦ toBaseB (eGL.symm x)) (y1InfAwayEquiv_t_mul_j V K₁ L h4 hLV)
    rw [map_mul, map_mul, map_one, map_one, eGL.symm_apply_apply] at hmul
    have ht : toBaseB (algebraMap B _ (y1InfT V K₁ L)) =
        algebraMap V[X] (TateLaurentRing V) Polynomial.X ⊗ₜ[V[X]] 1 := by
      rw [IsLocalization.Away.lift_eq]; exact hincB_t
    have hunit : IsUnit (toBaseB (algebraMap B _ (y1InfT V K₁ L))) := by
      refine isUnit_iff_exists_inv.mpr
        ⟨IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] 1, ?_⟩
      rw [ht, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      congr 1
      rw [hX_laur]
      exact IsLocalization.Away.mul_invSelf _
    apply hunit.mul_left_cancel
    rw [hmul, ht, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have h1 : algebraMap V[X] (TateLaurentRing V) Polynomial.X *
        IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧) = 1 := by
      rw [hX_laur]; exact IsLocalization.Away.mul_invSelf _
    rw [h1]
    rfl
  have hcommA :
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateBaseLaurent V)
        (B := Y)).comp (tateBaseLaurentEquiv V).symm.toRingHom).comp
        (algebraMap V[X] (TateLaurentRing V)) =
      (toBaseA.comp (eGL.toRingHom.comp (algebraMap B _))).comp (algebraMap V[X] B) := by
    apply Polynomial.ringHom_ext
    · intro c
      change (tateBaseLaurentEquiv V).symm (algebraMap V[X] (TateLaurentRing V) (Polynomial.C c))
          ⊗ₜ[V[X]] (1 : Y) =
        toBaseA (eGL (algebraMap B _ (algebraMap V[X] B (Polynomial.C c))))
      have hBC : algebraMap V[X] B (Polynomial.C c) = algebraMap V B c := by
        rw [hAlg]
        exact (y1InfPolyHom V K₁ L).commutes c
      rw [hBC, ← IsScalarTower.algebraMap_apply V B _, eGL.commutes,
        IsScalarTower.algebraMap_apply V Y _, IsLocalization.Away.lift_eq]
      have hYC : algebraMap V Y c = algebraMap V[X] Y (Polynomial.C c) := by
        rw [hY_alg]
        exact ((y1JAlgHom V L h4).commutes c).symm
      rw [hYC]
      change _ = (1 : TateBaseLaurent V) ⊗ₜ[V[X]] (algebraMap V[X] Y (Polynomial.C c))
      rw [← mul_one (algebraMap V[X] Y (Polynomial.C c)), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      congr 1
      apply (tateBaseLaurentEquiv V).injective
      rw [tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_C,
        (tateBaseLaurentEquiv V).apply_symm_apply,
        IsScalarTower.algebraMap_apply V[X] V⟦X⟧ (TateLaurentRing V)]
      change algebraMap V⟦X⟧ (TateLaurentRing V) ((Polynomial.C c : V[X]) : V⟦X⟧) =
        algebraMap V⟦X⟧ (TateLaurentRing V) (PowerSeries.C c)
      rw [Polynomial.coe_C]
    · change (tateBaseLaurentEquiv V).symm (algebraMap V[X] (TateLaurentRing V) Polynomial.X)
          ⊗ₜ[V[X]] (1 : Y) =
        toBaseA (eGL (algebraMap B _ (algebraMap V[X] B Polynomial.X)))
      rw [hB_X, hX_laur]
      exact htoBaseA_t.symm
  have hcommB :
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
        (B := B)).comp (tateBaseLaurentEquiv V).toRingHom).comp
        (algebraMap V[X] (TateBaseLaurent V)) =
      (toBaseB.comp (eGL.symm.toRingHom.comp (algebraMap Y _))).comp (algebraMap V[X] Y) := by
    apply Polynomial.ringHom_ext
    · intro c
      change (tateBaseLaurentEquiv V (algebraMap V[X] (TateBaseLaurent V) (Polynomial.C c)))
          ⊗ₜ[V[X]] (1 : B) =
        toBaseB (eGL.symm (algebraMap Y _ (algebraMap V[X] Y (Polynomial.C c))))
      have hYC : algebraMap V[X] Y (Polynomial.C c) = algebraMap V Y c := by
        rw [hY_alg]
        exact (y1JAlgHom V L h4).commutes c
      rw [hYC, ← IsScalarTower.algebraMap_apply V Y _, eGL.symm.commutes,
        IsScalarTower.algebraMap_apply V B _, IsLocalization.Away.lift_eq,
        tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_C]
      have hBC : algebraMap V B c = algebraMap V[X] B (Polynomial.C c) := by
        rw [hAlg]
        exact ((y1InfPolyHom V K₁ L).commutes c).symm
      rw [hBC]
      change _ = (1 : TateLaurentRing V) ⊗ₜ[V[X]] (algebraMap V[X] B (Polynomial.C c))
      rw [← mul_one (algebraMap V[X] B (Polynomial.C c)), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      congr 1
      rw [IsScalarTower.algebraMap_apply V[X] V⟦X⟧ (TateLaurentRing V)]
      change algebraMap V⟦X⟧ (TateLaurentRing V) (PowerSeries.C c) =
        algebraMap V⟦X⟧ (TateLaurentRing V) ((Polynomial.C c : V[X]) : V⟦X⟧)
      rw [Polynomial.coe_C]
    · change (tateBaseLaurentEquiv V (algebraMap V[X] (TateBaseLaurent V) Polynomial.X))
          ⊗ₜ[V[X]] (1 : B) =
        toBaseB (eGL.symm (algebraMap Y _ (algebraMap V[X] Y Polynomial.X)))
      rw [hY_X, tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_X]
      exact htoBaseB_j.symm
  let fwdHom : TateLaurentRing V ⊗[V[X]] B →+* TateBaseLaurent V ⊗[V[X]] Y :=
    ringHomTensorLift
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateBaseLaurent V)
        (B := Y)).comp (tateBaseLaurentEquiv V).symm.toRingHom)
      (toBaseA.comp (eGL.toRingHom.comp (algebraMap B _))) hcommA
  let bwdHom : TateBaseLaurent V ⊗[V[X]] Y →+* TateLaurentRing V ⊗[V[X]] B :=
    ringHomTensorLift
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
        (B := B)).comp (tateBaseLaurentEquiv V).toRingHom)
      (toBaseB.comp (eGL.symm.toRingHom.comp (algebraMap Y _))) hcommB
  have hfwd_tmul : ∀ (a : TateLaurentRing V) (b : B),
      fwdHom (a ⊗ₜ[V[X]] b) =
        ((tateBaseLaurentEquiv V).symm a ⊗ₜ[V[X]] (1 : Y)) * toBaseA (eGL (algebraMap B _ b)) :=
    fun a b ↦ ringHomTensorLift_tmul _ _ hcommA a b
  have hbwd_tmul : ∀ (a : TateBaseLaurent V) (y : Y),
      bwdHom (a ⊗ₜ[V[X]] y) =
        (tateBaseLaurentEquiv V a ⊗ₜ[V[X]] (1 : B)) * toBaseB (eGL.symm (algebraMap Y _ y)) :=
    fun a y ↦ ringHomTensorLift_tmul _ _ hcommB a y
  have hbwd_toBaseA : bwdHom.comp toBaseA = toBaseB.comp eGL.symm.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (y1JInvariant V L))
    ext y
    simp only [RingHom.comp_apply, toBaseA, IsLocalization.Away.lift_eq]
    change bwdHom ((1 : TateBaseLaurent V) ⊗ₜ[V[X]] y) = toBaseB (eGL.symm (algebraMap Y _ y))
    rw [hbwd_tmul, map_one]
    exact one_mul _
  have hfwd_toBaseB : fwdHom.comp toBaseB = toBaseA.comp eGL.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (y1InfT V K₁ L))
    ext b
    simp only [RingHom.comp_apply, toBaseB, IsLocalization.Away.lift_eq]
    change fwdHom ((1 : TateLaurentRing V) ⊗ₜ[V[X]] b) = toBaseA (eGL (algebraMap B _ b))
    rw [hfwd_tmul, map_one]
    exact one_mul _
  have hbwd_fwd : ∀ z, bwdHom (fwdHom z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    | tmul a b =>
      rw [hfwd_tmul, map_mul, hbwd_tmul, map_one, map_one, map_one, mul_one,
        (tateBaseLaurentEquiv V).apply_symm_apply]
      have h2 := RingHom.congr_fun hbwd_toBaseA (eGL (algebraMap B _ b))
      simp only [RingHom.comp_apply] at h2
      change (a ⊗ₜ[V[X]] (1 : B)) * bwdHom (toBaseA (eGL (algebraMap B _ b))) = a ⊗ₜ[V[X]] b
      rw [h2]
      change (a ⊗ₜ[V[X]] (1 : B)) * toBaseB (eGL.symm (eGL (algebraMap B _ b))) = a ⊗ₜ[V[X]] b
      rw [eGL.symm_apply_apply, IsLocalization.Away.lift_eq]
      change (a ⊗ₜ[V[X]] (1 : B)) * ((1 : TateLaurentRing V) ⊗ₜ[V[X]] b) = a ⊗ₜ[V[X]] b
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hfwd_bwd : ∀ z, fwdHom (bwdHom z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    | tmul a y =>
      rw [hbwd_tmul, map_mul, hfwd_tmul, map_one, map_one, map_one, mul_one,
        (tateBaseLaurentEquiv V).symm_apply_apply]
      have h2 := RingHom.congr_fun hfwd_toBaseB (eGL.symm (algebraMap Y _ y))
      simp only [RingHom.comp_apply] at h2
      change (a ⊗ₜ[V[X]] (1 : Y)) * fwdHom (toBaseB (eGL.symm (algebraMap Y _ y))) = a ⊗ₜ[V[X]] y
      rw [h2]
      change (a ⊗ₜ[V[X]] (1 : Y)) * toBaseA (eGL (eGL.symm (algebraMap Y _ y))) = a ⊗ₜ[V[X]] y
      rw [eGL.apply_symm_apply, IsLocalization.Away.lift_eq]
      change (a ⊗ₜ[V[X]] (1 : Y)) * ((1 : TateBaseLaurent V) ⊗ₜ[V[X]] y) = a ⊗ₜ[V[X]] y
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨RingEquiv.ofRingHom fwdHom bwdHom (RingHom.ext hfwd_bwd) (RingHom.ext hbwd_fwd),
    fun a ↦ ?_⟩
  change fwdHom (a ⊗ₜ[V[X]] (1 : B)) = _
  rw [hfwd_tmul, map_one, map_one, map_one, mul_one]

omit [IsDomain V] [IsFractionRing V K₁] in
/-- Injectivity of `V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L →+* TateLaurentRing V ⊗[V[X]] Y1InfRing V K₁ L`.
-/
private theorem mapToLoc_y1InfRing_injective (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    [IsDomain (Y1CoordRing K₁ L)] [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom) :
    Function.Injective
      (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom V[X] V⟦X⟧ (TateLaurentRing V))
        (AlgHom.id V[X] (Y1InfRing V K₁ L))).toRingHom := by
  have hLK₁ : IsUnit (L : K₁) := by simpa [map_natCast] using hLV.map (algebraMap V K₁)
  have : Module.Flat V[X] V⟦X⟧ := flat_polynomial_powerSeries V
  let B := Y1InfRing V K₁ L
  let L_V := V⟦X⟧ ⊗[V[X]] B
  let mapToLoc : L_V →+* TateLaurentRing V ⊗[V[X]] B :=
    (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom V[X] V⟦X⟧ (TateLaurentRing V))
      (AlgHom.id V[X] B)).toRingHom
  have hX_reg : Function.Injective
      (fun z : L_V ↦ ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) * z) := by
    have hB_t : Function.Injective (LinearMap.mulLeft V[X] (y1InfT V K₁ L)) := fun x y hxy ↦
      mul_left_cancel₀ (y1InfT_ne_zero V K₁ L h4 hLK₁) hxy
    have hflat := Module.Flat.lTensor_preserves_injective_linearMap (M := V⟦X⟧)
      (LinearMap.mulLeft V[X] (y1InfT V K₁ L)) hB_t
    have heq : ∀ z : L_V, LinearMap.lTensor V⟦X⟧ (LinearMap.mulLeft V[X] (y1InfT V K₁ L)) z =
        ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) * z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => rw [map_add, mul_add, h₁, h₂]
      | tmul f b =>
        rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]
        have ht : y1InfT V K₁ L * b = (Polynomial.X : V[X]) • b := by
          rw [Algebra.smul_def, hAlg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1InfPolyHom_X]
        rw [ht, ← TensorProduct.smul_tmul, Algebra.smul_def]
        change ((((Polynomial.X : V[X]) : V⟦X⟧) * f) ⊗ₜ[V[X]] b : L_V) =
          (((PowerSeries.X : V⟦X⟧) * f) ⊗ₜ[V[X]] b : L_V)
        rw [Polynomial.coe_X]
    intro z₁ z₂ hz
    dsimp only at hz
    exact hflat (by rw [heq, heq, hz])
  let _ : CommSemiring (TateLaurentRing V ⊗[V[X]] B) := Algebra.TensorProduct.instCommSemiring
  let _ : CommSemiring L_V := Algebra.TensorProduct.instCommSemiring
  let _ : Algebra L_V (TateLaurentRing V ⊗[V[X]] B) := mapToLoc.toAlgebra
  let eCancel : (TateLaurentRing V ⊗[V⟦X⟧] L_V) ≃ₐ[TateLaurentRing V]
      (TateLaurentRing V ⊗[V[X]] B) :=
    Algebra.TensorProduct.cancelBaseChange V[X] V⟦X⟧ (TateLaurentRing V)
      (TateLaurentRing V) B
  let : Algebra L_V (TateLaurentRing V ⊗[V⟦X⟧] L_V) :=
    Algebra.TensorProduct.rightAlgebra
  have hloc1 : IsLocalization
      (Algebra.algebraMapSubmonoid L_V (Submonoid.powers (PowerSeries.X : V⟦X⟧)))
      (TateLaurentRing V ⊗[V⟦X⟧] L_V) :=
    IsLocalization.tensorRight (S := L_V) (TateLaurentRing V)
      (Submonoid.powers (PowerSeries.X : V⟦X⟧))
  have hpow_tmul : ∀ k : ℕ,
      (((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) : L_V) ^ k =
        ((PowerSeries.X : V⟦X⟧) ^ k) ⊗ₜ[V[X]] (1 : B) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_succ]
  have hsubm : Algebra.algebraMapSubmonoid L_V (Submonoid.powers (PowerSeries.X : V⟦X⟧)) =
      Submonoid.powers ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, hpow_tmul k⟩
    · rintro ⟨k, rfl⟩
      exact ⟨PowerSeries.X ^ k, ⟨k, rfl⟩, (hpow_tmul k).symm⟩
  have hcomp : mapToLoc = eCancel.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := V⟦X⟧)
        (A := TateLaurentRing V) (B := L_V)).toRingHom := by
    ext x
    · change algebraMap V⟦X⟧ (TateLaurentRing V) x ⊗ₜ[V[X]] (1 : B) =
        eCancel (1 ⊗ₜ[V⟦X⟧] (x ⊗ₜ[V[X]] (1 : B)))
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, mapToLoc, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.id_apply]
      change (1 : TateLaurentRing V) ⊗ₜ[V[X]] x =
        eCancel (1 ⊗ₜ[V⟦X⟧] ((1 : V⟦X⟧) ⊗ₜ[V[X]] x))
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  change Function.Injective mapToLoc
  rw [hcomp]
  refine eCancel.injective.comp (IsLocalization.injective
    (M := Algebra.algebraMapSubmonoid L_V (Submonoid.powers (PowerSeries.X : V⟦X⟧)))
    (TateLaurentRing V ⊗[V⟦X⟧] L_V) ?_)
  rw [hsubm]
  rintro _ ⟨k, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  have hregk : Function.Injective (fun z : L_V ↦
      ((PowerSeries.X : V⟦X⟧) ⊗ₜ[V[X]] (1 : B)) ^ k * z) := by
    induction k with
    | zero =>
      intro x y hxy
      simpa using hxy
    | succ n ih =>
      intro x y hxy
      dsimp only at hxy
      rw [pow_succ, mul_assoc, mul_assoc] at hxy
      exact hX_reg (ih hxy)
  exact ⟨fun x hx ↦ hregk (by dsimp only; rw [mul_zero]; exact hx),
    fun x hx ↦ hregk (by dsimp only; rw [mul_zero, mul_comm]; exact hx)⟩

/-- If `E ↪ Kps` and `E ↪ F` are field extensions, `x : F` is integral over `E`, and `f : Kps[X]`
annihilates `1 ⊗ₜ[E] x` in `Kps ⊗[E] F`, then `(minpoly E x).map (algebraMap E Kps) ∣ f`. -/
private theorem minpoly_map_dvd_of_eval_tensor {E Kps F : Type*} [Field E] [Field Kps] [Field F]
    [Algebra E Kps] [Algebra E F] {x : F} (hx : IsIntegral E x) {f : Kps[X]}
    (hf : Polynomial.eval₂
      (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F))
      ((1 : Kps) ⊗ₜ[E] x) f = 0) :
    (minpoly E x).map (algebraMap E Kps) ∣ f := by
  classical
  let PE : E[X] := minpoly E x
  have hPE_monic : PE.Monic := minpoly.monic hx
  let r : Kps[X] := f %ₘ (PE.map (algebraMap E Kps))
  have hPm : (PE.map (algebraMap E Kps)).Monic := hPE_monic.map (algebraMap E Kps)
  have hdiv_eq : f = (PE.map (algebraMap E Kps)) * (f /ₘ (PE.map (algebraMap E Kps))) + r :=
    (Polynomial.modByMonic_add_div f (PE.map (algebraMap E Kps))).symm.trans (add_comm _ _)
  have hPE_eval : Polynomial.eval₂
      (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F))
      ((1 : Kps) ⊗ₜ[E] x) (PE.map (algebraMap E Kps)) = 0 := by
    rw [Polynomial.eval₂_map]
    have h1 := congrArg (Algebra.TensorProduct.includeRight (R := E) (A := Kps) (B := F)).toRingHom
      (minpoly.aeval E x)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    have hcomp : (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps)
        (B := F)).comp (algebraMap E Kps) =
        (Algebra.TensorProduct.includeRight (R := E) (A := Kps) (B := F)).toRingHom.comp
          (algebraMap E F) := by
      ext e
      change algebraMap E Kps e ⊗ₜ[E] (1 : F) = (1 : Kps) ⊗ₜ[E] (algebraMap E F e)
      rw [← mul_one (algebraMap E F e), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    rw [hcomp]
    exact h1
  have hr_eval : Polynomial.eval₂
      (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F))
      ((1 : Kps) ⊗ₜ[E] x) r = 0 := by
    have h1 := congrArg (Polynomial.eval₂
      (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F))
      ((1 : Kps) ⊗ₜ[E] x)) hdiv_eq
    rw [hf, Polynomial.eval₂_add, Polynomial.eval₂_mul, hPE_eval, zero_mul, zero_add] at h1
    exact h1.symm
  have hr0 : r = 0 := by
    by_contra hr_ne
    set d := PE.natDegree
    have hr_deg : r.natDegree < d := by
      have h1 := Polynomial.degree_modByMonic_lt f hPm
      rw [Polynomial.degree_eq_natDegree hr_ne,
        Polynomial.degree_eq_natDegree hPm.ne_zero, hPE_monic.natDegree_map] at h1
      exact WithBot.coe_lt_coe.mp h1
    let gLin : (Fin d → E) →ₗ[E] F :=
      { toFun := fun c ↦ ∑ i : Fin d, c i • x ^ (i : ℕ)
        map_add' := fun c₁ c₂ ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun e c ↦ by
          simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
    have hg_inj : Function.Injective gLin := by
      intro c₁ c₂ hc
      have hsub : gLin (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
      let q : E[X] := ∑ i : Fin d, Polynomial.C ((c₁ - c₂) i) * Polynomial.X ^ (i : ℕ)
      have hq_eval : Polynomial.aeval x q = 0 := by
        simp only [q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        simpa [gLin, Algebra.smul_def] using hsub
      have hq_deg : q.degree < PE.degree := by
        by_cases hd0 : d = 0
        · exfalso
          have := minpoly.natDegree_pos hx
          omega
        · rw [Polynomial.degree_eq_natDegree hPE_monic.ne_zero]
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe d)).mpr fun i _ ↦ ?_
          exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
      have hq0 : q = 0 := by
        by_contra hq_ne
        exact not_le_of_gt hq_deg (Polynomial.degree_le_of_dvd (minpoly.dvd E x hq_eval) hq_ne)
      funext i
      have hci : (c₁ - c₂) i = 0 := by
        have h1 := congrArg (fun p : E[X] ↦ p.coeff (i : ℕ)) hq0
        simp only [q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h1
        rw [Finset.sum_eq_single i] at h1
        · simpa using h1
        · intro j _ hji
          have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hji (Fin.ext heq.symm)
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact sub_eq_zero.mp hci
    have hlt_inj : Function.Injective (LinearMap.lTensor Kps gLin) :=
      Module.Flat.lTensor_preserves_injective_linearMap gLin hg_inj
    let v : Kps ⊗[E] (Fin d → E) := ∑ i : Fin d, (r.coeff (i : ℕ)) ⊗ₜ[E] (Pi.single i 1)
    have hv0 : LinearMap.lTensor Kps gLin v = 0 := by
      rw [map_sum]
      have hsum_eq : ∑ i : Fin d, LinearMap.lTensor Kps gLin
          ((r.coeff (i : ℕ)) ⊗ₜ[E] (Pi.single i 1)) =
          Polynomial.eval₂
            (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F))
            ((1 : Kps) ⊗ₜ[E] x) r := by
        rw [Polynomial.eval₂_eq_sum_range' (f := Algebra.TensorProduct.includeLeftRingHom
            (R := E) (A := Kps) (B := F)) (n := d) hr_deg, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.lTensor_tmul]
        have hg_single : gLin (Pi.single i 1) = x ^ (i : ℕ) := by
          simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hg_single]
        have hpow : ((1 : Kps) ⊗ₜ[E] x) ^ (i : ℕ) = (1 : Kps) ⊗ₜ[E] (x ^ (i : ℕ)) := by
          induction (i : ℕ) with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ n ih =>
            rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_succ]
        rw [hpow]
        change (r.coeff (i : ℕ)) ⊗ₜ[E] (x ^ (i : ℕ)) =
          ((r.coeff (i : ℕ)) ⊗ₜ[E] (1 : F)) * ((1 : Kps) ⊗ₜ[E] (x ^ (i : ℕ)))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsum_eq, hr_eval]
    have hv_zero : v = 0 := hlt_inj (hv0.trans (map_zero _).symm)
    have hcoeff0 : ∀ i : Fin d, r.coeff (i : ℕ) = 0 := fun i ↦ by
      have h1 := congrArg (fun u ↦ TensorProduct.piScalarRight E E Kps (Fin d) u i) hv_zero
      rw [map_zero, Pi.zero_apply] at h1
      have hpi : ∀ (c : Kps) (f : Fin d → E),
          TensorProduct.piScalarRight E E Kps (Fin d) (c ⊗ₜ[E] f) i = f i • c := fun _ _ ↦ rfl
      simp only [v, map_sum, Finset.sum_apply, hpi] at h1
      rw [Finset.sum_eq_single i] at h1
      · simpa using h1
      · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hr_ne (by
      ext n
      by_cases hn : n < d
      · exact hcoeff0 ⟨n, hn⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr_deg (not_lt.mp hn)))
  rw [hr0, add_zero] at hdiv_eq
  exact ⟨_, hdiv_eq⟩

end FormalCompletion

/-- Transporting an integral relation over `V⟦X⟧` in `TateLaurentRing V ⊗[V[X]] B` into
`FractionRing V⟦X⟧ ⊗[E] F`. -/
private theorem eval_tensor_of_eval_laurent {V B E F : Type*} [CommRing V] [IsDomain V]
    [CommRing B] [Field E] [Field F] [Algebra V[X] B] [Algebra V[X] E] [IsFractionRing V[X] E]
    [Algebra E F] [Algebra V[X] F] [IsScalarTower V[X] E F]
    (gBF : B →+* F) (hg : gBF.comp (algebraMap V[X] B) = algebraMap V[X] F)
    (hV_ps_inj : Function.Injective
      ((algebraMap V⟦X⟧ (FractionRing V⟦X⟧)).comp (Polynomial.coeToPowerSeries.ringHom (R := V))))
    [Algebra E (FractionRing V⟦X⟧)]
    (hEKps : algebraMap E (FractionRing V⟦X⟧) = IsFractionRing.lift hV_ps_inj)
    (b : B) (k : ℕ) (f : (V⟦X⟧)[X])
    (hf_loc : Polynomial.eval₂
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
        (B := B)).comp (algebraMap V⟦X⟧ (TateLaurentRing V)))
      (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] b) f = 0) :
    Polynomial.eval₂
      (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := FractionRing V⟦X⟧) (B := F))
      ((1 : FractionRing V⟦X⟧) ⊗ₜ[E] (gBF b / (algebraMap V[X] F Polynomial.X) ^ k))
      (f.map (algebraMap V⟦X⟧ (FractionRing V⟦X⟧))) = 0 := by
  let Kps := FractionRing V⟦X⟧
  let φEKps : E →+* Kps := IsFractionRing.lift hV_ps_inj
  let ψ_frac : TateLaurentRing V →+* Kps :=
    IsLocalization.Away.lift (PowerSeries.X : V⟦X⟧) (g := algebraMap V⟦X⟧ Kps)
      (IsLocalization.map_units Kps
        ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩)
  have hcommT :
      ((Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F)).comp ψ_frac).comp
        (algebraMap V[X] (TateLaurentRing V)) =
      ((Algebra.TensorProduct.includeRight (R := E) (A := Kps) (B := F)).toRingHom.comp gBF).comp
        (algebraMap V[X] B) := by
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have hL : ψ_frac (algebraMap V[X] (TateLaurentRing V) p) =
        algebraMap E Kps (algebraMap V[X] E p) := by
      rw [IsScalarTower.algebraMap_apply V[X] V⟦X⟧ (TateLaurentRing V), IsLocalization.Away.lift_eq,
        hEKps]
      exact (IsFractionRing.lift_algebraMap hV_ps_inj p).symm
    have hR : gBF (algebraMap V[X] B p) = algebraMap E F (algebraMap V[X] E p) := by
      rw [← RingHom.comp_apply gBF, hg, IsScalarTower.algebraMap_apply V[X] E F]
    rw [hL, hR, ← mul_one (algebraMap E F (algebraMap V[X] E p)), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  let toTens : TateLaurentRing V ⊗[V[X]] B →+* Kps ⊗[E] F :=
    ringHomTensorLift
      ((Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F)).comp ψ_frac)
      ((Algebra.TensorProduct.includeRight (R := E) (A := Kps) (B := F)).toRingHom.comp gBF)
      hcommT
  have htoTens_tmul : ∀ (a : TateLaurentRing V) (b' : B),
      toTens (a ⊗ₜ[V[X]] b') = (ψ_frac a ⊗ₜ[E] (1 : F)) * ((1 : Kps) ⊗ₜ[E] gBF b') :=
    fun a b' ↦ ringHomTensorLift_tmul _ _ hcommT a b'
  have htoTens_x : toTens
      (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] b) =
      (1 : Kps) ⊗ₜ[E] (gBF b / (algebraMap V[X] F Polynomial.X) ^ k) := by
    have hinv : ψ_frac (IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) =
        (φEKps (algebraMap V[X] E Polynomial.X))⁻¹ := by
      have hX : φEKps (algebraMap V[X] E Polynomial.X) = algebraMap V⟦X⟧ Kps PowerSeries.X := by
        dsimp only [φEKps]
        rw [IsFractionRing.lift_algebraMap hV_ps_inj]
        simp [Kps, Polynomial.coe_X]
      rw [hX]
      have hu : IsUnit (algebraMap V⟦X⟧ Kps PowerSeries.X) :=
        IsLocalization.map_units Kps
          ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩
      have hψX : ψ_frac (algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X) =
          algebraMap V⟦X⟧ Kps PowerSeries.X :=
        IsLocalization.Away.lift_eq (PowerSeries.X : V⟦X⟧) _ PowerSeries.X
      apply hu.mul_left_cancel
      rw [mul_inv_cancel₀ hu.ne_zero, ← hψX, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rw [htoTens_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, map_pow, hinv,
      inv_pow, ← map_pow φEKps, ← map_inv₀ φEKps]
    have hsmul : φEKps ((algebraMap V[X] E Polynomial.X ^ k)⁻¹) =
        algebraMap E Kps ((algebraMap V[X] E Polynomial.X ^ k)⁻¹) := by
      rw [hEKps]
    rw [hsmul, ← mul_one (algebraMap E Kps _), ← Algebra.smul_def, TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply V[X] E F,
      div_eq_inv_mul]
  let _ : Semiring (TateLaurentRing V ⊗[V[X]] B) := Algebra.TensorProduct.instSemiring
  let _ : Semiring (Kps ⊗[E] F) := Algebra.TensorProduct.instSemiring
  have h1 := congrArg toTens hf_loc
  rw [map_zero, Polynomial.hom_eval₂, htoTens_x] at h1
  rw [Polynomial.eval₂_map]
  have hcomp : toTens.comp
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
        (B := B)).comp (algebraMap V⟦X⟧ (TateLaurentRing V))) =
      (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := Kps) (B := F)).comp
        (algebraMap V⟦X⟧ Kps) := by
    ext s
    have hψs : ψ_frac (algebraMap V⟦X⟧ (TateLaurentRing V) s) = algebraMap V⟦X⟧ Kps s :=
      IsLocalization.Away.lift_eq (PowerSeries.X : V⟦X⟧) _ s
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      htoTens_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hψs]
  rw [hcomp] at h1
  exact h1

/-- If `V` is an integrally closed domain, `E = Frac(V[X])`, `E ↪ F` is a field extension,
`x : F` is integral over `Localization.Away (Polynomial.X : V[X])`, and `(minpoly E x).map φ`
divides a monic `f ∈ V⟦X⟧[Y]` over `FractionRing V⟦X⟧`, then `x` is integral over `V[X]`. -/
private theorem isIntegral_poly_of_minpoly_dvd_powerSeries {V E F : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [Field E] [Field F] [Algebra V[X] E] [IsFractionRing V[X] E]
    [Algebra E F] [Algebra V[X] F] [IsScalarTower V[X] E F]
    {x : F}
    (hx_loc : ∀ [Algebra (Localization.Away (Polynomial.X : V[X])) F]
      [IsScalarTower V[X] (Localization.Away (Polynomial.X : V[X])) F],
      IsIntegral (Localization.Away (Polynomial.X : V[X])) x)
    (hV_ps_inj : Function.Injective
      ((algebraMap V⟦X⟧ (FractionRing V⟦X⟧)).comp (Polynomial.coeToPowerSeries.ringHom (R := V))))
    {f : (V⟦X⟧)[X]} (hf_monic : f.Monic)
    (hPE_dvd : (minpoly E x).map (IsFractionRing.lift hV_ps_inj) ∣
      f.map (algebraMap V⟦X⟧ (FractionRing V⟦X⟧))) :
    IsIntegral V[X] x := by
  classical
  let Kps := FractionRing V⟦X⟧
  let A_loc := Localization.Away (Polynomial.X : V[X])
  have hM_le : Submonoid.powers (Polynomial.X : V[X]) ≤ nonZeroDivisors V[X] := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
  have hX_ne : algebraMap V[X] E Polynomial.X ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (IsFractionRing.injective V[X] E (h0.trans (map_zero _).symm))
  let embLocE : A_loc →+* E :=
    IsLocalization.Away.lift (Polynomial.X : V[X]) (g := algebraMap V[X] E)
      (isUnit_iff_ne_zero.mpr hX_ne)
  let : Algebra A_loc E := embLocE.toAlgebra
  have : IsScalarTower V[X] A_loc E := IsScalarTower.of_algebraMap_eq fun p ↦
    (IsLocalization.Away.lift_eq (Polynomial.X : V[X]) _ p).symm
  have : IsDomain A_loc := IsLocalization.isDomain_localization hM_le
  have : IsFractionRing A_loc E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (Polynomial.X : V[X])) A_loc E
  have : IsIntegrallyClosed V[X] := inferInstance
  have : IsIntegrallyClosed A_loc :=
    isIntegrallyClosed_of_isLocalization (R := V[X]) (S := A_loc)
      (Submonoid.powers (Polynomial.X : V[X])) hM_le
  let : Algebra A_loc F := ((algebraMap E F).comp embLocE).toAlgebra
  have : IsScalarTower A_loc E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower V[X] A_loc F := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change algebraMap V[X] F p = algebraMap E F (embLocE (algebraMap V[X] A_loc p))
    rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply V[X] E F]
  have hx_int_loc : IsIntegral A_loc x := hx_loc
  let P_loc : A_loc[X] := minpoly A_loc x
  have hP_loc_monic : P_loc.Monic := minpoly.monic hx_int_loc
  have hP_loc_map : P_loc.map embLocE = minpoly E x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' E hx_int_loc).symm
  have hX_unit_Kps : IsUnit
      (((algebraMap V⟦X⟧ Kps).comp (Polynomial.coeToPowerSeries.ringHom (R := V)))
        Polynomial.X) := by
    rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact IsLocalization.map_units Kps
      ⟨PowerSeries.X, mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero⟩
  have hcomp_loc : (IsFractionRing.lift hV_ps_inj).comp embLocE =
      IsLocalization.Away.lift (Polynomial.X : V[X])
        (g := (algebraMap V⟦X⟧ Kps).comp (Polynomial.coeToPowerSeries.ringHom (R := V)))
        hX_unit_Kps := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : V[X]))
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, embLocE, IsLocalization.Away.lift_eq]
    exact IsFractionRing.lift_algebraMap hV_ps_inj p
  have hP_loc_dvd : P_loc.map (IsLocalization.Away.lift (Polynomial.X : V[X])
      (g := (algebraMap V⟦X⟧ Kps).comp (Polynomial.coeToPowerSeries.ringHom (R := V)))
      hX_unit_Kps) ∣ f.map (algebraMap V⟦X⟧ Kps) := by
    rw [← hcomp_loc, ← Polynomial.map_map, hP_loc_map]
    exact hPE_dvd
  have hcoeffs := poly_coeffs_in_poly_of_dvd_powerSeries hP_loc_monic hf_monic hP_loc_dvd
  choose q hq using hcoeffs
  let Q_V : V[X][X] := ∑ i ∈ Finset.range (P_loc.natDegree + 1),
    Polynomial.C (q i) * Polynomial.X ^ i
  have hQ_map : Q_V.map (algebraMap V[X] A_loc) = P_loc := by
    ext i
    rw [Polynomial.coeff_map]
    simp only [Q_V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i < P_loc.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp [hq i]; rfl
      · intro j _ hji; simp [hji.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjne : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_range.mp hj)
        simp [hjne], map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hi)).symm
  have hQ_monic : Q_V.Monic := by
    have hinj_loc : Function.Injective (algebraMap V[X] A_loc) :=
      IsLocalization.injective (M := Submonoid.powers (Polynomial.X : V[X])) A_loc hM_le
    have hdeg : Q_V.natDegree = P_loc.natDegree := by
      rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective hinj_loc]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hinj_loc
    rw [← Polynomial.coeff_map, hQ_map, map_one]
    exact hP_loc_monic.leadingCoeff
  refine ⟨Q_V, hQ_monic, ?_⟩
  have h1 : Polynomial.eval₂ (algebraMap A_loc F) x P_loc = 0 := by
    simpa [P_loc, Polynomial.aeval_def] using minpoly.aeval A_loc x
  rw [← hQ_map, Polynomial.eval₂_map] at h1
  have hcomp : (algebraMap A_loc F).comp (algebraMap V[X] A_loc) = algebraMap V[X] F :=
    (IsScalarTower.algebraMap_eq V[X] A_loc F).symm
  rwa [hcomp] at h1

/-- Abstract divisibility by `X^k` for integral elements in `TateLaurentRing V ⊗[V[X]] B`,
keeping `Y1InfRing` / `Y1FunctionField` opaque during kernel typechecking. -/
private theorem exists_div_X_pow_of_integral_laurent {V B E F : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [CommRing B] [Field E] [Field F] [Algebra V[X] B] [Algebra V[X] E]
    [IsFractionRing V[X] E] [Algebra E F] [Algebra V[X] F] [IsScalarTower V[X] E F]
    (S : Subring F) (eS : V[X] ≃+* S) (eB : B ≃+* integralClosure S F)
    (gBF : B →+* F) (hgBF : ∀ b, gBF b = (eB b : F))
    (hg : gBF.comp (algebraMap V[X] B) = algebraMap V[X] F)
    (hS_eq : ∀ p : V[X], (eS p : F) = algebraMap V[X] F p)
    (hX_ne : algebraMap V[X] F Polynomial.X ≠ 0)
    (b : B) (k : ℕ) (f : (V⟦X⟧)[X]) (hf_monic : f.Monic)
    (hf_loc : Polynomial.eval₂
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
        (B := B)).comp (algebraMap V⟦X⟧ (TateLaurentRing V)))
      (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] b) f = 0) :
    ∃ b' : B, algebraMap V[X] B Polynomial.X ^ k * b' = b := by
  classical
  have hcoe_inj : Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := V)) := by
    intro p q hpq
    ext n
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hpq
  have hV_ps_inj : Function.Injective
      ((algebraMap V⟦X⟧ (FractionRing V⟦X⟧)).comp (Polynomial.coeToPowerSeries.ringHom (R := V))) :=
    (IsFractionRing.injective V⟦X⟧ (FractionRing V⟦X⟧)).comp hcoe_inj
  let : Algebra E (FractionRing V⟦X⟧) := (IsFractionRing.lift hV_ps_inj).toAlgebra
  have hf_tens := eval_tensor_of_eval_laurent (V := V) (B := B) (E := E) (F := F)
    gBF hg hV_ps_inj rfl b k f hf_loc
  let x : F := gBF b / algebraMap V[X] F Polynomial.X ^ k
  have hb_int_VX : IsIntegral V[X] (gBF b) := by
    have hb_S : IsIntegral S (gBF b) := by rw [hgBF]; exact (eB b).2
    obtain ⟨Q, hQm, hQe⟩ := hb_S
    refine ⟨Q.map eS.symm.toRingHom, hQm.map eS.symm.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap V[X] F).comp eS.symm.toRingHom = Subring.subtype S := by
      ext s
      simp only [RingHom.comp_apply, ← hS_eq, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply, Subring.coe_subtype]
    rw [hcomp]
    exact hQe
  have hx_int_E : IsIntegral E x := by
    have hb_E : IsIntegral E (gBF b) := hb_int_VX.tower_top
    have hinv_E : IsIntegral E ((algebraMap V[X] F Polynomial.X ^ k)⁻¹) := by
      have hval : algebraMap E F ((algebraMap V[X] E Polynomial.X ^ k)⁻¹) =
          (algebraMap V[X] F Polynomial.X ^ k)⁻¹ := by
        rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply V[X] E F]
      rw [← hval]
      exact isIntegral_algebraMap
    rw [show x = (algebraMap V[X] F Polynomial.X ^ k)⁻¹ * gBF b by simp [x, div_eq_inv_mul]]
    exact hinv_E.mul hb_E
  have hPE_dvd : (minpoly E x).map (IsFractionRing.lift hV_ps_inj) ∣
      f.map (algebraMap V⟦X⟧ (FractionRing V⟦X⟧)) :=
    minpoly_map_dvd_of_eval_tensor hx_int_E hf_tens
  have hx_int_VX : IsIntegral V[X] x := by
    refine isIntegral_poly_of_minpoly_dvd_powerSeries (V := V) (E := E) (F := F)
      (fun {instAlg} {instTow} ↦ ?_) hV_ps_inj hf_monic hPE_dvd
    let A_loc := Localization.Away (Polynomial.X : V[X])
    have hb_loc : IsIntegral A_loc (gBF b) := hb_int_VX.tower_top
    have hinv_loc : IsIntegral A_loc ((algebraMap V[X] F Polynomial.X ^ k)⁻¹) := by
      have hval : algebraMap A_loc F (IsLocalization.Away.invSelf (Polynomial.X : V[X]) ^ k) =
          (algebraMap V[X] F Polynomial.X ^ k)⁻¹ := by
        rw [map_pow, ← inv_pow]
        congr 1
        apply mul_left_cancel₀ hX_ne
        rw [mul_inv_cancel₀ hX_ne, IsScalarTower.algebraMap_apply V[X] A_loc F, ← map_mul,
          IsLocalization.Away.mul_invSelf, map_one]
      rw [← hval]
      exact isIntegral_algebraMap
    rw [show x = (algebraMap V[X] F Polynomial.X ^ k)⁻¹ * gBF b by simp [x, div_eq_inv_mul]]
    exact hinv_loc.mul hb_loc
  have hx_int_S : IsIntegral S x := by
    obtain ⟨Q_V, hQ_monic, hQ_eval⟩ := hx_int_VX
    refine ⟨Q_V.map eS.toRingHom, hQ_monic.map eS.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (Subring.subtype S).comp eS.toRingHom = algebraMap V[X] F :=
      RingHom.ext fun p ↦ hS_eq p
    change Polynomial.eval₂ ((Subring.subtype S).comp eS.toRingHom) x Q_V = 0
    rw [hcomp]
    exact hQ_eval
  let b' : B := eB.symm ⟨x, hx_int_S⟩
  refine ⟨b', ?_⟩
  apply eB.injective
  apply Subtype.ext
  have hmul : (eB (algebraMap V[X] B Polynomial.X ^ k * b') : F) = gBF b := by
    rw [← hgBF, map_mul, map_pow, ← RingHom.comp_apply gBF, hg, hgBF]
    have hb'val : (eB b' : F) = x := by
      dsimp only [b']
      rw [eB.apply_symm_apply]
    rw [hb'val]
    exact mul_div_cancel₀ _ (pow_ne_zero k hX_ne)
  exact hmul.trans (hgBF b)

section FormalCompletion

variable {V K₁ : Type u} [CommRing V] [Field K₁] [Algebra V K₁]
  [IsDomain V] [IsRegularRing V] [IsFractionRing V K₁] [CharZero K₁]
  {L : ℕ} [NeZero L]

omit [CharZero K₁] in
/-- If `(invSelf X ^ k) ⊗ₜ b` in `TateLaurentRing V ⊗[V[X]] Y1InfRing V K₁ L` is integral over
`V⟦X⟧`, then `b` is divisible by `y1InfT ^ k` inside `Y1InfRing V K₁ L`. -/
private theorem exists_y1InfRing_div_t_pow_of_integral_laurent (h4 : 4 ≤ L)
    (hLV : IsUnit (L : V)) [IsDomain (Y1CoordRing K₁ L)]
    [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom)
    (b : Y1InfRing V K₁ L) (k : ℕ) (f : (V⟦X⟧)[X]) (hf_monic : f.Monic)
    (hf_loc : Polynomial.eval₂
      ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
        (B := Y1InfRing V K₁ L)).comp
        (algebraMap V⟦X⟧ (TateLaurentRing V)))
      (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] b) f = 0) :
    ∃ b' : Y1InfRing V K₁ L, y1InfT V K₁ L ^ k * b' = b := by
  classical
  have hLK₁ : IsUnit (L : K₁) := by simpa [map_natCast] using hLV.map (algebraMap V K₁)
  have hVK₁ : Function.Injective (algebraMap V K₁) := IsFractionRing.injective V K₁
  have : IsIntegrallyClosed V := TauCeti.IsRegularRing.isIntegrallyClosed V
  let F := ModularCurveReduction.Y1FunctionField K₁ L
  let E : IntermediateField K₁ F := IntermediateField.adjoin K₁ {y1InvJFunc K₁ L}
  let S := y1InvJSubring V K₁ L
  let eS : V[X] ≃+* S := polyEquivY1InvJSubring V K₁ L h4 hLK₁ hVK₁
  have hS_le_E : ∀ s : S, (s : F) ∈ E := by
    intro s
    have hs : (s : F) = Polynomial.eval₂ ((algebraMap K₁ F).comp (algebraMap V K₁))
        (y1InvJFunc K₁ L) (eS.symm s) := by
      have h1 := polyEquivY1InvJSubring_apply V K₁ L h4 hLK₁ hVK₁ (eS.symm s)
      have h2 : eS (eS.symm s) = s := eS.apply_symm_apply s
      simpa [eS, h2] using h1
    rw [hs]
    induction eS.symm s using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [Polynomial.eval₂_add]; exact E.add_mem h₁ h₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      exact E.mul_mem (E.algebraMap_mem (algebraMap V K₁ c))
        (E.pow_mem (IntermediateField.mem_adjoin_simple_self K₁ (y1InvJFunc K₁ L)) n)
  let embSE : S →+* E :=
    (Subring.subtype S).codRestrict E.toSubring fun x ↦ hS_le_E ⟨x, x.2⟩
  let : Algebra S E := embSE.toAlgebra
  have : IsFractionRing S E := isFractionRing_y1InvJSubring V K₁ L fun _ ↦ rfl
  let embVE : V[X] →+* E := embSE.comp eS.toRingHom
  let : Algebra V[X] E := embVE.toAlgebra
  have : IsFractionRing V[X] E := by
    have hinj : Function.Injective (algebraMap V[X] E) := fun x y hxy ↦
      eS.injective (Subtype.ext (congrArg (fun u : E ↦ (u : F)) hxy))
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨a, ha⟩
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero ha
        (hinj (h0.trans (map_zero _).symm))
    · intro z
      obtain ⟨⟨a, ⟨b₀, hb₀⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S) z
      have hb' : eS.symm b₀ ∈ nonZeroDivisors V[X] := mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero hb₀ (by rw [← eS.apply_symm_apply b₀, h0, map_zero])
      refine ⟨⟨eS.symm a, ⟨eS.symm b₀, hb'⟩⟩, ?_⟩
      change z * embSE (eS (eS.symm b₀)) = embSE (eS (eS.symm a))
      rw [eS.apply_symm_apply, eS.apply_symm_apply]
      exact hab
    · intro x y hxy
      exact ⟨1, by simp [hinj hxy]⟩
  let : Algebra V[X] F := ((algebraMap E F).comp embVE).toAlgebra
  have : IsScalarTower V[X] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hg : (y1InfToFuncField V K₁ L).comp (algebraMap V[X] (Y1InfRing V K₁ L)) =
      algebraMap V[X] F := by
    refine RingHom.ext fun p ↦ ?_
    change y1InfToFuncField V K₁ L (algebraMap V[X] (Y1InfRing V K₁ L) p) = ((eS p : S) : F)
    rw [hAlg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1InfToFuncField_y1InfPolyHom]
    exact (polyEquivY1InvJSubring_apply V K₁ L h4 hLK₁ hVK₁ p).symm
  have hX_ne : algebraMap V[X] F Polynomial.X ≠ 0 := by
    have hX : algebraMap V[X] F Polynomial.X = y1InvJFunc K₁ L := by
      change ((eS Polynomial.X : S) : F) = y1InvJFunc K₁ L
      simpa [eS] using polyEquivY1InvJSubring_apply V K₁ L h4 hLK₁ hVK₁ Polynomial.X
    rw [hX]
    exact y1InvJFunc_ne_zero K₁ L h4 hLK₁
  obtain ⟨b', hb'⟩ := exists_div_X_pow_of_integral_laurent (V := V) (B := Y1InfRing V K₁ L)
    (E := E) (F := F) S eS (y1InfRingEquiv V K₁ L) (y1InfToFuncField V K₁ L)
    (fun x ↦ y1InfToFuncField_apply V K₁ L x) hg (fun _ ↦ rfl) hX_ne b k f hf_monic hf_loc
  refine ⟨b', ?_⟩
  simpa [hAlg, y1InfPolyHom_X] using hb'

/-- Existence of the formal completion isomorphism at `∞`:
`V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃+* tateCuspInvariantsPS ζ h4 hζ` compatible on `V⟦X⟧ ⊗ₜ 1`. -/
private theorem exists_y1InfRing_tensor_powerSeries_equiv (ζ : V) (h4 : 4 ≤ L)
    (hLV : IsUnit (L : V)) (hζ : IsPrimitiveRoot ζ L) [IsDomain (Y1CoordRing K₁ L)]
    [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom) :
    ∃ e : V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃+* tateCuspInvariantsPS ζ h4 hζ,
      ∀ f : V⟦X⟧, e (f ⊗ₜ[V[X]] 1) = tateBaseToCuspInvariantsPS ζ h4 hζ f := by
  classical
  have _hLK₁ : IsUnit (L : K₁) := by simpa [map_natCast] using hLV.map (algebraMap V K₁)
  have _hVK₁ : Function.Injective (algebraMap V K₁) := IsFractionRing.injective V K₁
  have : IsDomain (Y1CoordRing V L) :=
    isDomain_y1CoordRing_of_fractionRing (R := V) (K := K₁) h4 hLV
  have : IsIntegrallyClosed V := TauCeti.IsRegularRing.isIntegrallyClosed V
  have : Module.Finite V[X] (Y1InfRing V K₁ L) :=
    finite_y1InfRing V K₁ L h4 hLV hAlg
  let B := Y1InfRing V K₁ L
  let Y := Y1CoordRing V L
  let L_V := V⟦X⟧ ⊗[V[X]] B
  let : Algebra V[X] Y := (y1JAlgHom V L h4).toRingHom.toAlgebra
  have hY_alg : algebraMap V[X] Y = (y1JAlgHom V L h4).toRingHom := rfl
  let eInv := tateBaseLaurentTensorY1CoordRingEquiv ζ h4 hLV hζ hY_alg
  obtain ⟨eSwap, heSwap⟩ := exists_tateLaurent_swap_equiv (V := V) (K₁ := K₁) h4 hLV hAlg hY_alg
  let Φloc : TateLaurentRing V ⊗[V[X]] B ≃+* tateCuspInvariantsSL ζ h4 hζ := eSwap.trans eInv
  let mapToLoc : L_V →+* TateLaurentRing V ⊗[V[X]] B :=
    (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom V[X] V⟦X⟧ (TateLaurentRing V))
      (AlgHom.id V[X] B)).toRingHom
  have hmapToLoc_inj : Function.Injective mapToLoc :=
    mapToLoc_y1InfRing_injective (V := V) (K₁ := K₁) h4 hLV hAlg
  let ψSL : L_V →+* tateCuspInvariantsSL ζ h4 hζ := Φloc.toRingHom.comp mapToLoc
  have hψSL_inj : Function.Injective ψSL := Φloc.injective.comp hmapToLoc_inj
  have hψSL_left : ∀ f : V⟦X⟧,
      ψSL (f ⊗ₜ[V[X]] (1 : B)) =
        tateCuspInvariantsPSToSL ζ h4 hζ (tateBaseToCuspInvariantsPS ζ h4 hζ f) := by
    intro f
    apply Subtype.ext
    funext p
    have hmap : mapToLoc (f ⊗ₜ[V[X]] (1 : B)) =
        algebraMap V⟦X⟧ (TateLaurentRing V) f ⊗ₜ[V[X]] (1 : B) := rfl
    change (eInv (eSwap (mapToLoc (f ⊗ₜ[V[X]] (1 : B))))).1 p = _
    rw [hmap, heSwap, tateBaseLaurentTensorY1CoordRingEquiv_tmul,
      (tateBaseLaurentEquiv V).apply_symm_apply, map_one, mul_one, tateBaseSLHom_algebraMap,
      tateCuspInvariantsPSToSL_apply, tateBaseToCuspInvariantsPS_apply]
  have hinj_V : Function.Injective (algebraMap V⟦X⟧ (TateLaurentRing V)) :=
    IsLocalization.injective (M := Submonoid.powers (PowerSeries.X : V⟦X⟧)) (TateLaurentRing V)
      (by
        rintro _ ⟨k, rfl⟩
        rw [mem_nonZeroDivisors_iff]
        have hreg := (powerSeries_isSMulRegular_X V).pow k
        exact ⟨fun x hx ↦ hreg (by simpa [smul_eq_mul] using hx),
          fun x hx ↦ hreg (by simpa [smul_eq_mul, mul_comm] using hx)⟩)
  have hPSToSL_inj : Function.Injective (tateCuspInvariantsPSToSL ζ h4 hζ) := by
    intro x y hxy
    apply Subtype.ext
    funext p
    have hp := congrFun (congrArg Subtype.val hxy) p
    rw [tateCuspInvariantsPSToSL_apply, tateCuspInvariantsPSToSL_apply] at hp
    exact hinj_V hp
  have hψSL_mem : ∀ z : L_V, ψSL z ∈ (tateCuspInvariantsPSToSL ζ h4 hζ).range := by
    intro z
    have : Module.Finite V⟦X⟧ L_V := inferInstance
    obtain ⟨P, hPmonic, hPeval⟩ := Algebra.IsIntegral.isIntegral (R := V⟦X⟧) z
    have hp_exists : ∀ p : TateIndex L, ∃ g : V⟦X⟧,
        algebraMap V⟦X⟧ (TateLaurentRing V) g = (ψSL z).1 p := by
      intro p
      have hint_p : IsIntegral V⟦X⟧ ((ψSL z).1 p) := by
        refine ⟨P.map (tateBasePSHom V L).toRingHom, hPmonic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : ((Pi.evalRingHom (fun _ : TateIndex L ↦ TateLaurentRing V) p).comp
            ((tateCuspInvariantsSL ζ h4 hζ).subtype.comp (ψSL.comp (algebraMap V⟦X⟧ L_V)))) =
            (algebraMap V⟦X⟧ (TateLaurentRing V)).comp (tateBasePSHom V L).toRingHom := by
          ext f
          change (ψSL (f ⊗ₜ[V[X]] (1 : B))).1 p = _
          rw [hψSL_left, tateCuspInvariantsPSToSL_apply, tateBaseToCuspInvariantsPS_apply]
          rfl
        have h3 : Polynomial.eval₂
            ((Pi.evalRingHom (fun _ : TateIndex L ↦ TateLaurentRing V) p).comp
              ((tateCuspInvariantsSL ζ h4 hζ).subtype.comp (ψSL.comp (algebraMap V⟦X⟧ L_V))))
            ((ψSL z).1 p) P = 0 := by
          have h4' := congrArg ((Pi.evalRingHom (fun _ : TateIndex L ↦ TateLaurentRing V) p).comp
            (tateCuspInvariantsSL ζ h4 hζ).subtype) (congrArg ψSL hPeval)
          rw [map_zero, map_zero, Polynomial.hom_eval₂, Polynomial.hom_eval₂] at h4'
          exact h4'
        rw [hcomp] at h3
        exact h3
      exact isIntegrallyClosed_powerSeries_in_away (R := V) ((ψSL z).1 p) hint_p
    choose g hg using hp_exists
    have hg_inv : g ∈ tateCuspInvariantsPS ζ h4 hζ := by
      rw [mem_tateCuspInvariantsPS]
      intro σ p
      apply hinj_V
      rw [tateGaloisActPS_apply, ← tateGaloisActSL_algebraMap, hg, hg]
      exact (mem_tateCuspInvariantsSL.mp (ψSL z).2) σ p
    refine ⟨⟨g, hg_inv⟩, Subtype.ext (funext fun p ↦ ?_)⟩
    rw [tateCuspInvariantsPSToSL_apply]
    exact hg p
  let ePSRange : tateCuspInvariantsPS ζ h4 hζ ≃+* (tateCuspInvariantsPSToSL ζ h4 hζ).range :=
    RingEquiv.ofBijective (tateCuspInvariantsPSToSL ζ h4 hζ).rangeRestrict
      ⟨fun x y hxy ↦ hPSToSL_inj (congrArg Subtype.val hxy),
        (tateCuspInvariantsPSToSL ζ h4 hζ).rangeRestrict_surjective⟩
  let ψ : L_V →+* tateCuspInvariantsPS ζ h4 hζ :=
    ePSRange.symm.toRingHom.comp (ψSL.codRestrict _ hψSL_mem)
  have hψ_spec : ∀ z : L_V, tateCuspInvariantsPSToSL ζ h4 hζ (ψ z) = ψSL z := fun z ↦ by
    change (ePSRange (ePSRange.symm ⟨ψSL z, hψSL_mem z⟩)).1 = ψSL z
    rw [ePSRange.apply_symm_apply]
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦
    hψSL_inj (by rw [← hψ_spec, ← hψ_spec, hxy])
  have hψ_surj : Function.Surjective ψ := by
    intro m
    let w : TateLaurentRing V ⊗[V[X]] B := Φloc.symm (tateCuspInvariantsPSToSL ζ h4 hζ m)
    -- Clear powers of `X` in `w`
    have hclear : ∀ u : TateLaurentRing V ⊗[V[X]] B, ∃ (k : ℕ) (z : L_V),
        mapToLoc (((PowerSeries.X : V⟦X⟧) ^ k) ⊗ₜ[V[X]] (1 : B)) * u = mapToLoc z := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a b =>
        obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, ha⟩ :=
          IsLocalization.surj (Submonoid.powers (PowerSeries.X : V⟦X⟧)) a
        dsimp only at ha
        refine ⟨k, f ⊗ₜ[V[X]] b, ?_⟩
        change (algebraMap V⟦X⟧ (TateLaurentRing V) (PowerSeries.X ^ k) ⊗ₜ[V[X]] (1 : B)) *
            (a ⊗ₜ[V[X]] b) = algebraMap V⟦X⟧ (TateLaurentRing V) f ⊗ₜ[V[X]] b
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, ha]
      | add u₁ u₂ h₁ h₂ =>
        obtain ⟨k₁, z₁, hz₁⟩ := h₁
        obtain ⟨k₂, z₂, hz₂⟩ := h₂
        refine ⟨k₁ + k₂,
          (((PowerSeries.X : V⟦X⟧) ^ k₂) ⊗ₜ[V[X]] (1 : B)) * z₁ +
          (((PowerSeries.X : V⟦X⟧) ^ k₁) ⊗ₜ[V[X]] (1 : B)) * z₂, ?_⟩
        have hpow_add : (((PowerSeries.X : V⟦X⟧) ^ (k₁ + k₂)) ⊗ₜ[V[X]] (1 : B) : L_V) =
            (((PowerSeries.X : V⟦X⟧) ^ k₂) ⊗ₜ[V[X]] (1 : B)) *
              (((PowerSeries.X : V⟦X⟧) ^ k₁) ⊗ₜ[V[X]] (1 : B)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_add, add_comm]
        rw [hpow_add, map_mul, mul_add, map_add, map_mul, map_mul]
        congr 1
        · rw [mul_assoc, hz₁]
        · rw [mul_comm (mapToLoc (((PowerSeries.X : V⟦X⟧) ^ k₂) ⊗ₜ[V[X]] (1 : B))),
            mul_assoc, hz₂]
    obtain ⟨k, z, hz⟩ := hclear w
    obtain ⟨b, z', hz'⟩ := tensor_powerSeries_eq_one_tmul_add_X_pow_mul z k
    let m' : tateCuspInvariantsPS ζ h4 hζ := m - ψ z'
    have hm'_eq : Φloc.symm (tateCuspInvariantsPSToSL ζ h4 hζ m') =
        ((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] b := by
      have h1 : mapToLoc (((PowerSeries.X : V⟦X⟧) ^ k) ⊗ₜ[V[X]] (1 : B)) *
          Φloc.symm (tateCuspInvariantsPSToSL ζ h4 hζ m') =
          mapToLoc ((1 : V⟦X⟧) ⊗ₜ[V[X]] b) := by
        have hsub : Φloc.symm (tateCuspInvariantsPSToSL ζ h4 hζ m') = w - mapToLoc z' := by
          simp only [m', map_sub, hψ_spec, ψSL, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, w]
        rw [hsub, mul_sub, hz, hz', map_add, map_mul, add_sub_cancel_right]
      have h2 := congrArg (fun u ↦
        (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] (1 : B)) * u) h1
      have hcancel :
          (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] (1 : B)) *
          mapToLoc (((PowerSeries.X : V⟦X⟧) ^ k) ⊗ₜ[V[X]] (1 : B)) = 1 := by
        change (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] (1 : B)) *
          (algebraMap V⟦X⟧ (TateLaurentRing V) (PowerSeries.X ^ k) ⊗ₜ[V[X]] (1 : B)) = 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_pow, ← mul_pow, mul_comm,
          IsLocalization.Away.mul_invSelf, one_pow]
        rfl
      rw [← mul_assoc, hcancel, one_mul] at h2
      rw [h2]
      have h1b : mapToLoc ((1 : V⟦X⟧) ⊗ₜ[V[X]] b) = (1 : TateLaurentRing V) ⊗ₜ[V[X]] b := by
        change (Algebra.TensorProduct.map
          (IsScalarTower.toAlgHom V[X] V⟦X⟧ (TateLaurentRing V))
          (AlgHom.id V[X] B)) ((1 : V⟦X⟧) ⊗ₜ[V[X]] b) = _
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      rw [h1b, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    -- `m'` is integral over `V⟦X⟧` via `finite_tateCuspInvariantsPS`
    let : Algebra V⟦X⟧ (tateCuspInvariantsPS ζ h4 hζ) :=
      (tateBaseToCuspInvariantsPS ζ h4 hζ).toAlgebra
    have : Module.Finite V⟦X⟧ (tateCuspInvariantsPS ζ h4 hζ) :=
      finite_tateCuspInvariantsPS ζ h4 hζ rfl
    obtain ⟨f, hf_monic, hf_eval⟩ := Algebra.IsIntegral.isIntegral (R := V⟦X⟧) m'
    have hf_loc : Polynomial.eval₂
        ((Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
          (B := B)).comp
          (algebraMap V⟦X⟧ (TateLaurentRing V)))
        (((IsLocalization.Away.invSelf (PowerSeries.X : V⟦X⟧)) ^ k) ⊗ₜ[V[X]] b) f = 0 := by
      let _ : Semiring (TateLaurentRing V ⊗[V[X]] B) := Algebra.TensorProduct.instSemiring
      have h1 := congrArg (Φloc.symm.toRingHom.comp (tateCuspInvariantsPSToSL ζ h4 hζ)) hf_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      rw [← hm'_eq]
      have hcomp : (Φloc.symm.toRingHom.comp (tateCuspInvariantsPSToSL ζ h4 hζ)).comp
          (tateBaseToCuspInvariantsPS ζ h4 hζ) =
          (Algebra.TensorProduct.includeLeftRingHom (R := V[X]) (A := TateLaurentRing V)
            (B := B)).comp
            (algebraMap V⟦X⟧ (TateLaurentRing V)) := by
        ext s
        change Φloc.symm (tateCuspInvariantsPSToSL ζ h4 hζ (tateBaseToCuspInvariantsPS ζ h4 hζ s)) =
          mapToLoc (s ⊗ₜ[V[X]] (1 : B))
        rw [← hψSL_left s]
        exact Φloc.symm_apply_apply _
      change Polynomial.eval₂
          ((Φloc.symm.toRingHom.comp (tateCuspInvariantsPSToSL ζ h4 hζ)).comp
            (tateBaseToCuspInvariantsPS ζ h4 hζ)) _ f = 0 at h1
      rw [hcomp] at h1
      exact h1
    obtain ⟨b', hb'_eq⟩ :=
      exists_y1InfRing_div_t_pow_of_integral_laurent (V := V) (K₁ := K₁) h4 hLV hAlg
        b k f hf_monic hf_loc
    refine ⟨z' + (1 : V⟦X⟧) ⊗ₜ[V[X]] b', ?_⟩
    have hmul_eq : tateBaseToCuspInvariantsPS ζ h4 hζ (PowerSeries.X ^ k) * m' =
        tateBaseToCuspInvariantsPS ζ h4 hζ (PowerSeries.X ^ k) * ψ ((1 : V⟦X⟧) ⊗ₜ[V[X]] b') := by
      apply hPSToSL_inj
      rw [map_mul, map_mul, hψ_spec, ← hψSL_left]
      apply Φloc.symm.injective
      rw [map_mul, map_mul, hm'_eq]
      simp only [ψSL, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply]
      have hmap1 : mapToLoc (((PowerSeries.X : V⟦X⟧) ^ k) ⊗ₜ[V[X]] (1 : B)) =
          algebraMap V⟦X⟧ (TateLaurentRing V) (PowerSeries.X ^ k) ⊗ₜ[V[X]] (1 : B) := by
        change (Algebra.TensorProduct.map
          (IsScalarTower.toAlgHom V[X] V⟦X⟧ (TateLaurentRing V))
          (AlgHom.id V[X] B)) (((PowerSeries.X : V⟦X⟧) ^ k) ⊗ₜ[V[X]] (1 : B)) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        rfl
      have hmap2 : mapToLoc ((1 : V⟦X⟧) ⊗ₜ[V[X]] b') = (1 : TateLaurentRing V) ⊗ₜ[V[X]] b' := by
        change (Algebra.TensorProduct.map
          (IsScalarTower.toAlgHom V[X] V⟦X⟧ (TateLaurentRing V))
          (AlgHom.id V[X] B)) ((1 : V⟦X⟧) ⊗ₜ[V[X]] b') = _
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      rw [hmap1, hmap2, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul, mul_one, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
      have hXk : (algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X) ^ k =
          algebraMap V[X] (TateLaurentRing V) (Polynomial.X ^ k) := by
        rw [IsScalarTower.algebraMap_apply V[X] V⟦X⟧ (TateLaurentRing V), map_pow, map_pow]
        congr 1
        change algebraMap V⟦X⟧ (TateLaurentRing V) PowerSeries.X =
          algebraMap V⟦X⟧ (TateLaurentRing V) ((Polynomial.X : V[X]) : V⟦X⟧)
        rw [Polynomial.coe_X]
      rw [hXk, ← mul_one (algebraMap V[X] (TateLaurentRing V) (Polynomial.X ^ k)),
        ← Algebra.smul_def, TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, hAlg, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        y1InfPolyHom_X]
      exact hb'_eq.symm
    have hm'_val : m' = ψ ((1 : V⟦X⟧) ⊗ₜ[V[X]] b') := by
      apply Subtype.ext
      funext p
      have h1 := congrFun (congrArg Subtype.val hmul_eq) p
      simp only [Subring.coe_mul, Pi.mul_apply, tateBaseToCuspInvariantsPS_apply] at h1
      rw [map_pow, tateBasePSHom_X] at h1
      obtain ⟨u, hu⟩ := tateRecipJPS_eq_X_pow_mul_unit V L
      rw [hu, mul_pow, ← pow_mul] at h1
      have h2 : PowerSeries.X ^ (L * k) * ((u : V⟦X⟧) ^ k * m'.1 p) =
          PowerSeries.X ^ (L * k) * ((u : V⟦X⟧) ^ k * (ψ ((1 : V⟦X⟧) ⊗ₜ[V[X]] b')).1 p) := by
        simpa [mul_assoc] using h1
      have h3 := (powerSeries_isSMulRegular_X V).pow (L * k) (by simpa [smul_eq_mul] using h2)
      exact h3
    rw [map_add, ← hm'_val]
    simp [m']
  refine ⟨RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, fun f ↦ hPSToSL_inj ?_⟩
  change tateCuspInvariantsPSToSL ζ h4 hζ (ψ (f ⊗ₜ[V[X]] (1 : B))) = _
  rw [hψ_spec, hψSL_left]

/-- Formal completion isomorphism at `∞`: over a regular Noetherian domain `V` with char-0 fraction
field `K₁`, `IsUnit (L : V)`, and primitive `L`-th root of unity `ζ : V`,
`V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃+* tateCuspInvariantsPS ζ h4 hζ`. -/
noncomputable def y1InfRingTensorPowerSeriesEquiv (ζ : V) (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    (hζ : IsPrimitiveRoot ζ L) [IsDomain (Y1CoordRing K₁ L)]
    [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom) :
    V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃+* tateCuspInvariantsPS ζ h4 hζ :=
  (exists_y1InfRing_tensor_powerSeries_equiv ζ h4 hLV hζ hAlg).choose

theorem y1InfRingTensorPowerSeriesEquiv_tmul_one (ζ : V) (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    (hζ : IsPrimitiveRoot ζ L) [IsDomain (Y1CoordRing K₁ L)]
    [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom)
    (f : V⟦X⟧) :
    y1InfRingTensorPowerSeriesEquiv ζ h4 hLV hζ hAlg (f ⊗ₜ[V[X]] 1) =
      tateBaseToCuspInvariantsPS ζ h4 hζ f :=
  (exists_y1InfRing_tensor_powerSeries_equiv ζ h4 hLV hζ hAlg).choose_spec f

/-- Product-of-power-series presentation of the formal completion at infinity:
`V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃ₐ[V] (ι → V⟦X⟧)` for a finite type `ι`. -/
theorem exists_y1InfRing_tensor_powerSeries_equiv_pi (ζ : V) (h4 : 4 ≤ L) (hLV : IsUnit (L : V))
    (hζ : IsPrimitiveRoot ζ L) [IsDomain (Y1CoordRing K₁ L)]
    [Algebra V[X] (Y1InfRing V K₁ L)]
    (hAlg : algebraMap V[X] (Y1InfRing V K₁ L) = (y1InfPolyHom V K₁ L).toRingHom) :
    ∃ (ι : Type) (_ : Fintype ι) (e : V⟦X⟧ ⊗[V[X]] Y1InfRing V K₁ L ≃+* (ι → V⟦X⟧)),
      ∀ (v : V) (i : ι), e ((PowerSeries.C v) ⊗ₜ[V[X]] 1) i = PowerSeries.C v := by
  obtain ⟨ι, hfin, ePi, hePi⟩ := exists_tateCuspInvariantsPS_equiv_pi_powerSeries ζ h4 hLV hζ
  refine ⟨ι, hfin, (y1InfRingTensorPowerSeriesEquiv ζ h4 hLV hζ hAlg).trans ePi,
    fun v i ↦ ?_⟩
  rw [RingEquiv.trans_apply, y1InfRingTensorPowerSeriesEquiv_tmul_one]
  exact hePi v i

end FormalCompletion

end PaperLib.GaloisRepresentation.ModularNewform.ModularCuspCompletion
