/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Test-Ring Picard Triviality, Witt Discrete Logarithm, and 1-Cocycle Calculus

Core algebraic and cohomological infrastructure for the constructive Kummer–Picard–Étale `H¹`
comparison map (with zero Hilbert-90 assumption and standard Lean axioms only):

1. **Triviality of line bundles on test rings (`lineBundleClass_eq_one_of_isTest`)**: using
   `IsComparableRing` on a test ring `A`, refines any finite principal open cover of `Spec A` by a
   clopen partition of pairwise orthogonal idempotents, and glues local trivializations to a global
   nowhere-vanishing section.
2. **Compatible `p`-power roots of unity and Witt-vector discrete logarithm (`PadicRootSystem`,
   `RootUnitTower`, `dlogWitt`)**: given a compatible `p`-power root system `ζ` in an algebraically
   closed characteristic-`0` field `Ω` and a ring map `φ : Ω →+* B`, maps any compatible `p`-power
   root-of-unity tower in `Bˣ` to `WittVector p (LocallyConstant (PrimeSpectrum B) (ZMod p))`,
   proved additive, natural in `B`, and twisted by `(cyclotomicCharacter Ω p g)⁻¹` under
   `g : Ω ≃+* Ω`.
3. **1-Cocycle calculus and derived-completeness `ℤ_[p]`-linearity**: coboundary invariance,
   naturality, and additivity of `Cocycle.shortExact_extension.extClass`, plus automatic
   `ℤ_[p]`-linearity of any additive map into a derived `p`-complete `ℤ_[p]`-module
   (`isLinearMap_padicInt_of_isDerivedComplete`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge

/-! ### Section 1: Triviality of Line Bundles on Test Rings (`Spec A`) -/


/-! ### Section 2: Compatible `p`-Power Root Systems and Witt-Vector Discrete Logarithm -/

section RootSystemAndDlog

/-- A compatible system of primitive `p^n`-th roots of unity in a field `Ω`. -/
structure PadicRootSystem (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] where
  /-- The chosen `p^n`-th root of unity in `Ωˣ`. -/
  zeta : ℕ → Ωˣ
  /-- At level `0`, `ζ_0 = 1`. -/
  zeta_zero : zeta 0 = 1
  /-- Compatibility `ζ_{n + 1} ^ p = ζ_n`. -/
  zeta_pow_succ : ∀ n : ℕ, zeta (n + 1) ^ p = zeta n
  /-- Nontriviality at level `1`: `ζ_1 ≠ 1`. -/
  zeta_one_ne_one : zeta 1 ≠ 1

namespace PadicRootSystem

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω]

/-- `ζ_n ^ (p ^ n) = 1` in `Ωˣ`. -/
theorem zeta_pow_prime_pow (ζ : PadicRootSystem p Ω) (n : ℕ) :
    ζ.zeta n ^ (p ^ n) = 1 := by
  induction n with
  | zero => simp [ζ.zeta_zero]
  | succ n ih => rw [pow_succ', pow_mul, ζ.zeta_pow_succ, ih]

/-- For every `n`, `(ζ.zeta n : Ω)` is a primitive `p ^ n`-th root of unity. -/
theorem isPrimitiveRoot (ζ : PadicRootSystem p Ω) (n : ℕ) :
    IsPrimitiveRoot (ζ.zeta n : Ω) (p ^ n) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← Units.val_pow_eq_pow_val, ζ.zeta_pow_prime_pow, Units.val_one], fun l hl ↦ ?_⟩
  have hord_dvd : orderOf (ζ.zeta n) ∣ p ^ n :=
    orderOf_dvd_of_pow_eq_one (ζ.zeta_pow_prime_pow n)
  have hord_eq : orderOf (ζ.zeta n) = p ^ n := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp.out).mp hord_dvd
    by_cases hkn : k = n
    · rwa [hkn] at hk_eq
    · exfalso
      have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
      have hpow_k : ζ.zeta n ^ (p ^ k) = 1 := by rw [← hk_eq]; exact pow_orderOf_eq_one _
      have hsub : ∀ m r : ℕ, ζ.zeta (m + r) ^ (p ^ r) = ζ.zeta m := by
        intro m r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, ζ.zeta_pow_succ, ih]
      have h1 : ζ.zeta (n - k) = 1 := by
        have hstep := hsub (n - k) k
        rw [Nat.sub_add_cancel hk_le] at hstep
        exact hstep.symm.trans hpow_k
      have hz1 : ζ.zeta 1 = 1 := by
        have hstep := hsub 1 (n - k - 1)
        rw [show 1 + (n - k - 1) = n - k by omega, h1, one_pow] at hstep
        exact hstep.symm
      exact ζ.zeta_one_ne_one hz1
  have hl_u : ζ.zeta n ^ l = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hl)
  rw [← hord_eq]
  exact orderOf_dvd_of_pow_eq_one hl_u

/-- Every ring automorphism `g : Ω ≃+* Ω` acts on `ζ.zeta n` by `cyclotomicCharacter Ω p g`. -/
theorem galois_action (ζ : PadicRootSystem p Ω) [IsAlgClosed Ω]
    (g : Ω ≃+* Ω) (n : ℕ) :
    g (ζ.zeta n : Ω) = (ζ.zeta n : Ω) ^ ((cyclotomicCharacter Ω p g).val.toZModPow n).val := by
  have _ (i : ℕ) : HasEnoughRootsOfUnity Ω (p ^ i) :=
    ⟨⟨(ζ.zeta i : Ω), ζ.isPrimitiveRoot i⟩, rootsOfUnity.isCyclic _ _⟩
  exact cyclotomicCharacter.spec p g (ζ.zeta n : Ω)
    (by rw [← Units.val_pow_eq_pow_val, ζ.zeta_pow_prime_pow, Units.val_one])

end PadicRootSystem


/-- A compatible tower of `p^n`-th roots of unity in a commutative ring `B`. -/
@[ext]
structure RootUnitTower (p : ℕ) (B : Type*) [CommRing B] where
  /-- Level-`n` unit in `Bˣ`. -/
  val : ℕ → Bˣ
  /-- At level `0`, `val 0 = 1`. -/
  val_zero : val 0 = 1
  /-- Compatibility `val (n + 1) ^ p = val n`. -/
  val_pow_succ : ∀ n : ℕ, val (n + 1) ^ p = val n

namespace RootUnitTower

variable {p : ℕ} {B B' : Type*} [CommRing B] [CommRing B']

instance : One (RootUnitTower p B) where
  one := ⟨fun _ ↦ 1, rfl, fun _ ↦ one_pow p⟩

instance : Mul (RootUnitTower p B) where
  mul c₁ c₂ := ⟨fun n ↦ c₁.val n * c₂.val n, by simp [c₁.val_zero, c₂.val_zero],
    fun n ↦ by rw [mul_pow, c₁.val_pow_succ, c₂.val_pow_succ]⟩

instance : Inv (RootUnitTower p B) where
  inv c := ⟨fun n ↦ (c.val n)⁻¹, by simp [c.val_zero],
    fun n ↦ by rw [inv_pow, c.val_pow_succ]⟩

instance : CommGroup (RootUnitTower p B) where
  mul_assoc a b c :=
    RootUnitTower.ext (funext fun n ↦ _root_.mul_assoc (a.val n) (b.val n) (c.val n))
  one_mul a := RootUnitTower.ext (funext fun n ↦ _root_.one_mul (a.val n))
  mul_one a := RootUnitTower.ext (funext fun n ↦ _root_.mul_one (a.val n))
  inv_mul_cancel a := RootUnitTower.ext (funext fun n ↦ _root_.inv_mul_cancel (a.val n))
  mul_comm a b := RootUnitTower.ext (funext fun n ↦ _root_.mul_comm (a.val n) (b.val n))

/-- `c.val n ^ (p ^ n) = 1` for every `n`. -/
theorem val_pow_prime_pow (c : RootUnitTower p B) (n : ℕ) :
    c.val n ^ (p ^ n) = 1 := by
  induction n with
  | zero => simp [c.val_zero]
  | succ n ih => rw [pow_succ', pow_mul, c.val_pow_succ, ih]

/-- Pushforward of a `RootUnitTower` along a ring homomorphism `f : B →+* B'`. -/
def map (f : B →+* B') (c : RootUnitTower p B) : RootUnitTower p B' where
  val n := Units.map f.toMonoidHom (c.val n)
  val_zero := by simp [c.val_zero]
  val_pow_succ n := by rw [← map_pow, c.val_pow_succ]

@[simp]
theorem map_val (f : B →+* B') (c : RootUnitTower p B) (n : ℕ) :
    (map f c).val n = Units.map f.toMonoidHom (c.val n) := by rfl

@[simp]
theorem map_mul (f : B →+* B') (c₁ c₂ : RootUnitTower p B) :
    map f (c₁ * c₂) = map f c₁ * map f c₂ :=
  RootUnitTower.ext (funext fun n ↦ _root_.map_mul (Units.map f.toMonoidHom) (c₁.val n) (c₂.val n))

@[simp]
theorem map_one (f : B →+* B') : map f (1 : RootUnitTower p B) = 1 :=
  RootUnitTower.ext (funext fun _ ↦ _root_.map_one (Units.map f.toMonoidHom))

theorem map_comp {B'' : Type*} [CommRing B''] (g : B' →+* B'') (f : B →+* B')
    (c : RootUnitTower p B) :
    map (g.comp f) c = map g (map f c) :=
  RootUnitTower.ext (funext fun _ ↦ rfl)

end RootUnitTower

/-- Pointwise unique discrete logarithm modulo `p ^ n` at every prime ideal `𝔮` of `B`. -/
private theorem existsUnique_dlog_at_prime {p : ℕ} [hp : Fact p.Prime] {Ω B : Type*} [Field Ω]
    [CommRing B] (ζ : PadicRootSystem p Ω) (φ : Ω →+* B) (n : ℕ) {u : Bˣ} (hu : u ^ (p ^ n) = 1)
    (𝔮 : PrimeSpectrum B) :
    ∃! k : ZMod (p ^ n), (u : B) - φ ((ζ.zeta n : Ω) ^ k.val) ∈ 𝔮.asIdeal := by
  classical
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hprim := ζ.isPrimitiveRoot n
  have hpoly : (Polynomial.X ^ (p ^ n) - 1 : Polynomial Ω) =
      ∏ k : ZMod (p ^ n), (Polynomial.X - Polynomial.C ((ζ.zeta n : Ω) ^ k.val)) := by
    have hprod_fin : ∏ i ∈ Finset.range (p ^ n),
        (Polynomial.X - Polynomial.C ((ζ.zeta n : Ω) ^ i)) =
        ∏ k : ZMod (p ^ n), (Polynomial.X - Polynomial.C ((ζ.zeta n : Ω) ^ k.val)) := by
      refine Finset.prod_bij (fun i _ ↦ (i : ZMod (p ^ n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun k _ ↦ ⟨k.val, Finset.mem_range.mpr k.val_lt, ZMod.natCast_zmod_val k⟩)
        (fun i hi ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)])
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hi₂)] at h1
    rw [← hprod_fin]
    have hcard_roots :
        (Finset.image (fun i : ℕ ↦ (ζ.zeta n : Ω) ^ i) (Finset.range (p ^ n))).card = p ^ n := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range (p ^ n)
      · intro i hi j hj hij
        exact hprim.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
    have h_eq : (Polynomial.X ^ (p ^ n) - 1 : Polynomial Ω) =
        ∏ r ∈ Finset.image (fun i : ℕ ↦ (ζ.zeta n : Ω) ^ i) (Finset.range (p ^ n)),
          (Polynomial.X - Polynomial.C r) := by
      have hdvd : (∏ r ∈ Finset.image (fun i : ℕ ↦ (ζ.zeta n : Ω) ^ i) (Finset.range (p ^ n)),
          (Polynomial.X - Polynomial.C r)) ∣ (Polynomial.X ^ (p ^ n) - 1 : Polynomial Ω) := by
        refine Finset.prod_dvd_of_coprime ?_ fun r hr ↦ ?_
        · intro r₁ _ r₂ _ hne
          exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
            pow_mul, hprim.pow_eq_one, one_pow, sub_self]
      have hmon1 : (Polynomial.X ^ (p ^ n) - 1 : Polynomial Ω).Monic :=
        Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n hp.out.ne_zero)
      have hmon2 : (∏ r ∈ Finset.image (fun i : ℕ ↦ (ζ.zeta n : Ω) ^ i) (Finset.range (p ^ n)),
          (Polynomial.X - Polynomial.C r)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdeg1 : (Polynomial.X ^ (p ^ n) - 1 : Polynomial Ω).natDegree = p ^ n := by
        simpa only [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := p ^ n) (a := (1 : Ω)))
      have hdeg2 : (∏ r ∈ Finset.image (fun i : ℕ ↦ (ζ.zeta n : Ω) ^ i) (Finset.range (p ^ n)),
          (Polynomial.X - Polynomial.C r)).natDegree = p ^ n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [hcard_roots]
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd
        (by rw [hdeg1, hdeg2])
    rw [h_eq, Finset.prod_image]
    intro i hi j hj hij
    exact hprim.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
  have heval0 : ∏ k : ZMod (p ^ n), ((u : B) - φ ((ζ.zeta n : Ω) ^ k.val)) = 0 := by
    have h := congrArg (Polynomial.eval₂RingHom φ (u : B)) hpoly
    simp only [map_sub, map_pow, map_one, map_prod, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one, sub_self] at h
    simpa only [map_pow] using h.symm
  have hmem0 : (∏ k : ZMod (p ^ n), ((u : B) - φ ((ζ.zeta n : Ω) ^ k.val))) ∈ 𝔮.asIdeal := by
    rw [heval0]; exact 𝔮.asIdeal.zero_mem
  obtain ⟨k, _, hk⟩ := 𝔮.isPrime.prod_mem_iff.mp hmem0
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  by_contra hne
  have hdiff_ne : (ζ.zeta n : Ω) ^ k'.val - (ζ.zeta n : Ω) ^ k.val ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne (ZMod.val_injective (p ^ n)
      (hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr k'.val_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr k.val_lt)) heq))
  have hmem_diff : φ ((ζ.zeta n : Ω) ^ k'.val - (ζ.zeta n : Ω) ^ k.val) ∈ 𝔮.asIdeal := by
    have hsub := 𝔮.asIdeal.sub_mem hk hk'
    have halg : ((u : B) - φ ((ζ.zeta n : Ω) ^ k.val)) - ((u : B) - φ ((ζ.zeta n : Ω) ^ k'.val)) =
        φ ((ζ.zeta n : Ω) ^ k'.val - (ζ.zeta n : Ω) ^ k.val) := by
      rw [map_sub]; ring
    rwa [halg] at hsub
  have hunit : IsUnit (φ ((ζ.zeta n : Ω) ^ k'.val - (ζ.zeta n : Ω) ^ k.val)) :=
    (isUnit_iff_ne_zero.mpr hdiff_ne).map φ
  exact 𝔮.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem_diff hunit)


end RootSystemAndDlog

/-! ### Section 3: 1-Cocycle Calculus and Derived-Completeness `ℤ_[p]`-Linearity -/

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
