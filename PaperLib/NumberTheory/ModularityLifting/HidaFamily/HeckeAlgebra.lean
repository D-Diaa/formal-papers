module

public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.FullHeckeAlgebra
public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.Iwasawa
public import PaperLib.RingTheory.Artinian.OrdinaryPart
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Hida's Universal $p$-Ordinary Hecke Algebra and Weight-Two Ordinary Lifting

Concrete construction (under standard Lean axioms) of Hida's universal $p$-ordinary cuspidal Hecke
algebra
`HidaFamily.hOrd p N` as the projective limit of finite Artinian ordinary Hecke quotients over the
Iwasawa algebra $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, together with its universal Hecke
operators $T_n$ ($n \ge 1$) and standard Lean axioms weight-$2$ $p$-ordinary character lifting:

1. **Nilpotent formal power-series evaluation**: canonical $R$-algebra evaluation homomorphism
   `HidaFamily.evalNilpotentAlgHom` from $R\llbracket X \rrbracket$ to any $R$-algebra at a
   nilpotent element via polynomial truncation, independent of the nilpotency exponent and
   natural with respect to $R$-algebra homomorphisms.
2. **Projective system of finite Artinian ordinary quotients**: the modulo-$p^m$ Hecke quotients
   `HidaFamily.HeckeMod p N r' m`, their finite Artinian $U_p$-ordinary parts
   `HidaFamily.OrdMod p N r' m`, their $\mathbb{Z}_p\llbracket X \rrbracket$-algebra structure
   sending $X$ to $\langle \gamma_{r'} \rangle - 1$, their projective limit `HidaFamily.hOrd p N`,
   and the universal Hecke operators `HidaFamily.heckeT p N n`.
3. **Weight-$2$ $p$-ordinary lifting (under standard Lean axioms)**: any $\mathbb{Z}_p$-valued
   character of
   `fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2` sending $U_p = T_p$ to a unit of $\mathbb{Z}_p$
   lifts canonically via `HidaFamily.weightTwoLiftAlgHom` to a weight-$2$ arithmetic specialization
   of `HidaFamily.hOrd p N` matching all $T_n$.

## Main declarations

- `HidaFamily.evalNilpotentAlgHom`, `HidaFamily.evalNilpotentAlgHom_X`,
  `HidaFamily.evalNilpotentAlgHom_coe`, `HidaFamily.map_evalNilpotentAlgHom`.
- `HidaFamily.HeckeMod`, `HidaFamily.OrdMod`, `HidaFamily.mkOrdMod`, `HidaFamily.hOrd`,
  `HidaFamily.projOrdMod`, `HidaFamily.heckeT`, `HidaFamily.one_add_X_hOrd_def`.
- `HidaFamily.weightTwoLiftAlgHom`, `HidaFamily.weightTwoLiftAlgHom_heckeT`,
  `HidaFamily.isArithmeticSpecializationOfWeight_two_weightTwoLiftAlgHom`.
-/

@[expose] public section

open CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups ModularForm

namespace HidaFamily

/-! ### Nilpotent formal power-series evaluation -/

section NilpotentPowerSeriesEval

private lemma aeval_trunc_coe_of_pow_eq_zero {R B : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] {x : B} {n : ℕ} (hx : x ^ n = 0) (P : Polynomial R) :
    Polynomial.aeval x (PowerSeries.trunc n (P : PowerSeries R)) = Polynomial.aeval x P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.coe_add, map_add, map_add, map_add, ihp, ihq]
  | monomial i c =>
      have htr : PowerSeries.trunc n ((Polynomial.monomial i c : Polynomial R) : PowerSeries R) =
          if i < n then Polynomial.monomial i c else 0 := by
        ext m
        rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
        split_ifs with hmn hin
        · rfl
        · rw [Polynomial.coeff_zero, Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
        · rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
        · rw [Polynomial.coeff_zero]
      rw [htr]
      split_ifs with hin
      · rfl
      · rw [map_zero, Polynomial.aeval_monomial]
        have hx0 : x ^ i = 0 := by
          rw [← Nat.add_sub_of_le (not_lt.mp hin), pow_add, hx, zero_mul]
        rw [hx0, mul_zero]

/-- Canonical $R$-algebra evaluation homomorphism $R\llbracket X \rrbracket \to_R B$ sending $X$ to
an element $x \in B$ satisfying $x^K = 0$, constructed purely algebraically via polynomial
truncation at $K + 2$. -/
noncomputable def evalNilpotentAlgHom {R B : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] (x : B) {K : ℕ} (hx : x ^ K = 0) : PowerSeries R →ₐ[R] B :=
  have hx2 : x ^ (K + 2) = 0 := by rw [pow_add, hx, zero_mul]
  { toFun := fun F ↦ Polynomial.aeval x (PowerSeries.trunc (K + 2) F)
    map_one' := by rw [PowerSeries.trunc_one, map_one]
    map_mul' := fun F G ↦ by
      rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
        aeval_trunc_coe_of_pow_eq_zero hx2, map_mul]
    map_zero' := by rw [map_zero, map_zero]
    map_add' := fun F G ↦ by rw [map_add, map_add]
    commutes' := fun r ↦ by rw [← PowerSeries.C_eq_algebraMap, PowerSeries.trunc_C,
      Polynomial.aeval_C] }

@[simp, grind =]
theorem evalNilpotentAlgHom_X {R B : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] (x : B) {K : ℕ} (hx : x ^ K = 0) :
    evalNilpotentAlgHom x hx (PowerSeries.X : PowerSeries R) = x := by
  change Polynomial.aeval x (PowerSeries.trunc (K + 2) (PowerSeries.X : PowerSeries R)) = x
  rw [PowerSeries.trunc_X (R := R) K, Polynomial.aeval_X]

@[simp, grind =]
theorem evalNilpotentAlgHom_coe {R B : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] (x : B) {K : ℕ} (hx : x ^ K = 0) (P : Polynomial R) :
    evalNilpotentAlgHom x hx (P : PowerSeries R) = Polynomial.aeval x P := by
  have hx2 : x ^ (K + 2) = 0 := by rw [pow_add, hx, zero_mul]
  exact aeval_trunc_coe_of_pow_eq_zero hx2 P

/-- Independence of `evalNilpotentAlgHom` from the nilpotency exponent and compatibility with any
$R$-algebra homomorphism $\psi : B \to_R B'$. -/
theorem map_evalNilpotentAlgHom {R B B' : Type*} [CommSemiring R] [CommSemiring B]
    [CommSemiring B'] [Algebra R B] [Algebra R B'] (ψ : B →ₐ[R] B')
    (x : B) {K₁ K₂ : ℕ} (hx₁ : x ^ K₁ = 0) (hx₂ : (ψ x) ^ K₂ = 0) (F : PowerSeries R) :
    ψ (evalNilpotentAlgHom x hx₁ F) = evalNilpotentAlgHom (ψ x) hx₂ F := by
  have hψx₁ : (ψ x) ^ (K₁ + 2) = 0 := by rw [← map_pow, pow_add, hx₁, zero_mul, map_zero]
  have hx₂' : (ψ x) ^ (K₂ + 2) = 0 := by rw [pow_add, hx₂, zero_mul]
  let N := max (K₁ + 2) (K₂ + 2)
  change ψ (Polynomial.aeval x (PowerSeries.trunc (K₁ + 2) F)) =
    Polynomial.aeval (ψ x) (PowerSeries.trunc (K₂ + 2) F)
  rw [← Polynomial.aeval_algHom_apply]
  have h1 : (Polynomial.aeval (ψ x)) (PowerSeries.trunc (K₁ + 2) F) =
      (Polynomial.aeval (ψ x)) (PowerSeries.trunc N F) := by
    rw [← PowerSeries.trunc_trunc_of_le F (le_max_left (K₁ + 2) (K₂ + 2)),
      aeval_trunc_coe_of_pow_eq_zero hψx₁]
  have h2 : (Polynomial.aeval (ψ x)) (PowerSeries.trunc (K₂ + 2) F) =
      (Polynomial.aeval (ψ x)) (PowerSeries.trunc N F) := by
    rw [← PowerSeries.trunc_trunc_of_le F (le_max_right (K₁ + 2) (K₂ + 2)),
      aeval_trunc_coe_of_pow_eq_zero hx₂']
  exact h1.trans h2.symm

end NilpotentPowerSeriesEval

/-! ### Projective system of Artinian ordinary parts and Hida's universal algebra `hOrd p N` -/

section OrdinaryProjectiveLimit

/-- The finite modulo-$p^m$ Hecke algebra quotient
$\mathbb{T}_{\mathbb{Z}}(N p^{r'+1}, 2) / (p^m)$ at weight $2$. -/
def HeckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] : Type :=
  fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 ⧸
    Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)}

/-- Commutative ring structure on `HeckeMod p N r' m`. -/
noncomputable instance instCommRingHeckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    CommRing (HeckeMod p N r' m) :=
  inferInstanceAs <| CommRing
    (fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 ⧸
      Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)})

/-- Canonical quotient homomorphism from `fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2` to
`HeckeMod p N r' m`. -/
noncomputable def mkHeckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* HeckeMod p N r' m :=
  Ideal.Quotient.mk
    (Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)})

/-- Kernel characterization of `mkHeckeMod p N r' m`. -/
theorem mkHeckeMod_eq_zero_iff (p N r' m : ℕ) [Fact p.Prime] [NeZero N]
    (x : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) :
    mkHeckeMod p N r' m x = 0 ↔
      x ∈ Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)} :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Vanishing of $p^m$ in `HeckeMod p N r' m`. -/
theorem natCast_pow_eq_zero_heckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    ((p ^ m : ℕ) : HeckeMod p N r' m) = 0 := by
  change mkHeckeMod p N r' m ((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) = 0
  exact (mkHeckeMod_eq_zero_iff p N r' m _).mpr (Ideal.mem_span_singleton_self _)

/-- The ring characteristic of `HeckeMod p N r' m` divides $p^m$. -/
theorem ringChar_dvd_pow_heckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    ringChar (HeckeMod p N r' m) ∣ p ^ m :=
  (CharP.cast_eq_zero_iff (HeckeMod p N r' m) (ringChar _) (p ^ m)).mp
    (natCast_pow_eq_zero_heckeMod p N r' m)

/-- Canonical $\mathbb{Z}/p^m\mathbb{Z}$-algebra structure on `HeckeMod p N r' m`. -/
noncomputable instance instAlgebraZModPowHeckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    Algebra (ZMod (p ^ m)) (HeckeMod p N r' m) :=
  RingHom.toAlgebra (ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' m) (HeckeMod p N r' m))

/-- Canonical $\mathbb{Z}_p$-algebra structure on `HeckeMod p N r' m`. -/
noncomputable instance instAlgebraPadicIntHeckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    Algebra ℤ_[p] (HeckeMod p N r' m) :=
  RingHom.toAlgebra ((ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' m)
    (HeckeMod p N r' m)).comp (PadicInt.toZModPow m))

/-- Finiteness of the modulo-$p^m$ Hecke quotient `HeckeMod p N r' m`. -/
instance instFiniteHeckeMod (p N r' m : ℕ) [hp : Fact p.Prime] [NeZero N] :
    Finite (HeckeMod p N r' m) := by
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have _ : Module.Finite ℤ (fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) :=
    moduleFinite_fullHeckeAlgebraInt _ le_rfl
  let Q := fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 ⧸
    Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)}
  have _ : Algebra (ZMod (p ^ m)) Q := instAlgebraZModPowHeckeMod p N r' m
  have _ : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ _).toLinearMap Ideal.Quotient.mk_surjective
  have _ : Module.Finite (ZMod (p ^ m)) Q :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (p ^ m)) Q
  change Finite Q
  exact Module.finite_of_finite (ZMod (p ^ m))

/-- `HeckeMod p N r' m` is an Artinian ring. -/
instance instIsArtinianRingHeckeMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    IsArtinianRing (HeckeMod p N r' m) :=
  isArtinian_of_finite

/-- The modulo-$p^m$ image of $U_p = T_p$ in `HeckeMod p N r' m`. -/
noncomputable def upHeckeMod (p N r' m : ℕ) [hp : Fact p.Prime] [NeZero N] :
    HeckeMod p N r' m :=
  mkHeckeMod p N r' m
    ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩

/-- Definitional unfolding of `upHeckeMod`. -/
theorem upHeckeMod_def (p N r' m : ℕ) [hp : Fact p.Prime] [NeZero N] :
    upHeckeMod p N r' m =
      mkHeckeMod p N r' m
        ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
          heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩ :=
  rfl

/-- The finite Artinian $p$-ordinary Hecke quotient
$\mathbb{T}_{\mathbb{Z}}(N p^{r'+1}, 2)^{\mathrm{ord}} / (p^m)$ with respect to $U_p = T_p$. -/
def OrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] : Type :=
  IsArtinianRing.OrdinaryPart (upHeckeMod p N r' m)

/-- Commutative ring structure on `OrdMod p N r' m`. -/
noncomputable instance instCommRingOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    CommRing (OrdMod p N r' m) :=
  inferInstanceAs <| CommRing (IsArtinianRing.OrdinaryPart (upHeckeMod p N r' m))

/-- $\mathbb{Z}_p$-algebra structure on `OrdMod p N r' m`. -/
noncomputable instance instAlgebraPadicIntOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    Algebra ℤ_[p] (OrdMod p N r' m) :=
  inferInstanceAs <| Algebra ℤ_[p] (IsArtinianRing.OrdinaryPart (upHeckeMod p N r' m))

/-- Composite ring homomorphism from `fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2` onto the finite
Artinian ordinary quotient `OrdMod p N r' m`. -/
noncomputable def mkOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* OrdMod p N r' m :=
  (Ideal.Quotient.mk
    (Ideal.span {1 - IsArtinianRing.ordinaryIdempotent (upHeckeMod p N r' m)})).comp
    (mkHeckeMod p N r' m)

/-- Surjectivity of `mkOrdMod p N r' m`. -/
theorem mkOrdMod_surjective (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    Function.Surjective (mkOrdMod p N r' m) :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

private lemma zmodPow_ringHom_eq {n : ℕ} {S : Type*} [NonAssocRing S]
    (f g : ZMod n →+* S) : f = g := by
  ext z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  simp

/-- Level-restriction $\mathbb{Z}_p$-algebra homomorphism on modulo-$p^m$ Hecke quotients. -/
noncomputable def heckeModLevelSucc (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    HeckeMod p N (r' + 1) m →ₐ[ℤ_[p]] HeckeMod p N r' m :=
  let f : HeckeMod p N (r' + 1) m →+* HeckeMod p N r' m :=
    Ideal.Quotient.lift
      (Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2)})
      ((mkHeckeMod p N r' m).comp (levelSuccAlgHom p N r').toRingHom)
      fun x hx ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
          mkHeckeMod_eq_zero_iff]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  { toRingHom := f
    commutes' := fun a ↦ by
      let g₁ : ZMod (p ^ m) →+* HeckeMod p N r' m :=
        f.comp (ZMod.castHom (ringChar_dvd_pow_heckeMod p N (r' + 1) m) _)
      let g₂ : ZMod (p ^ m) →+* HeckeMod p N r' m :=
        ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' m) _
      change g₁ (PadicInt.toZModPow m a) = g₂ (PadicInt.toZModPow m a)
      rw [zmodPow_ringHom_eq g₁ g₂] }

/-- Modulo-$p^m$ reduction $\mathbb{Z}_p$-algebra homomorphism on modulo-$p^{m+1}$ Hecke
quotients. -/
noncomputable def heckeModPowSucc (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    HeckeMod p N r' (m + 1) →ₐ[ℤ_[p]] HeckeMod p N r' m :=
  let f : HeckeMod p N r' (m + 1) →+* HeckeMod p N r' m :=
    Ideal.Quotient.factor (S := Ideal.span
      {((p ^ (m + 1) : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)})
      (T := Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)})
      fun x hx ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [Ideal.mem_span_singleton]
        refine ⟨(p : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) * c, ?_⟩
        push_cast [pow_succ]
        ring
  { toRingHom := f
    commutes' := fun a ↦ by
      let g₁ : ZMod (p ^ (m + 1)) →+* HeckeMod p N r' m :=
        f.comp (ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' (m + 1)) _)
      let g₂ : ZMod (p ^ (m + 1)) →+* HeckeMod p N r' m :=
        (ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' m) _).comp
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
      have hhom : g₁ = g₂ := zmodPow_ringHom_eq g₁ g₂
      change g₁ (PadicInt.toZModPow (m + 1) a) =
        (ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' m) _) (PadicInt.toZModPow m a)
      rw [hhom, RingHom.comp_apply]
      congr 1
      rw [ZMod.castHom_apply, PadicInt.cast_toZModPow m (m + 1) (Nat.le_succ m)] }

@[simp, grind =]
theorem heckeModLevelSucc_up (p N r' m : ℕ) [hp : Fact p.Prime] [NeZero N] :
    heckeModLevelSucc p N r' m (upHeckeMod p N (r' + 1) m) = upHeckeMod p N r' m := by
  change mkHeckeMod p N r' m (levelSuccAlgHom p N r' _) = upHeckeMod p N r' m
  rw [levelSuccAlgHom_heckeTCuspNat p N r' hp.out]
  rfl

@[simp, grind =]
theorem heckeModPowSucc_up (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    heckeModPowSucc p N r' m (upHeckeMod p N r' (m + 1)) = upHeckeMod p N r' m :=
  rfl

/-- Level-restriction $\mathbb{Z}_p$-algebra homomorphism on finite Artinian ordinary quotients. -/
noncomputable def ordLevelSucc (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    OrdMod p N (r' + 1) m →ₐ[ℤ_[p]] OrdMod p N r' m :=
  (Ideal.quotientEquivAlgOfEq ℤ_[p] (by rw [heckeModLevelSucc_up])).toAlgHom.comp
    (IsArtinianRing.OrdinaryPart.mapAlgHom (heckeModLevelSucc p N r' m)
      (upHeckeMod p N (r' + 1) m))

/-- Modulo-$p^m$ reduction $\mathbb{Z}_p$-algebra homomorphism on finite Artinian ordinary
quotients. -/
noncomputable def ordModSucc (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    OrdMod p N r' (m + 1) →ₐ[ℤ_[p]] OrdMod p N r' m :=
  (Ideal.quotientEquivAlgOfEq ℤ_[p] (by rw [heckeModPowSucc_up])).toAlgHom.comp
    (IsArtinianRing.OrdinaryPart.mapAlgHom (heckeModPowSucc p N r' m)
      (upHeckeMod p N r' (m + 1)))

@[simp, grind =]
theorem ordLevelSucc_mkOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N]
    (T : fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2) :
    ordLevelSucc p N r' m (mkOrdMod p N (r' + 1) m T) =
      mkOrdMod p N r' m (levelSuccAlgHom p N r' T) :=
  rfl

@[simp, grind =]
theorem ordModSucc_mkOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N]
    (T : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) :
    ordModSucc p N r' m (mkOrdMod p N r' (m + 1) T) = mkOrdMod p N r' m T :=
  rfl

/-- The element $\langle \gamma_{r'} \rangle - 1 \in \mathrm{OrdMod}(p, N, r', m)$ representing the
Iwasawa indeterminate $X$. -/
noncomputable def iwasawaGenOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    OrdMod p N r' m :=
  mkOrdMod p N r' m
    (⟨diamondOpCusp 2 (gammaUnit p N r'),
      diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 (gammaUnit p N r')⟩ - 1)

/-- Definitional unfolding of `iwasawaGenOrdMod`. -/
theorem iwasawaGenOrdMod_def (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    iwasawaGenOrdMod p N r' m =
      mkOrdMod p N r' m
        (⟨diamondOpCusp 2 (gammaUnit p N r'),
          diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 (gammaUnit p N r')⟩ - 1) :=
  rfl

private lemma pow_eq_zero_of_one_add_pow_eq_one {Q : Type*} [CommRing Q] (p L m : ℕ)
    [Fact p.Prime] {d : Q} (hd : (1 + d) ^ (p ^ L) = 1) (hpm : ((p ^ m : ℕ) : Q) = 0) :
    d ^ (p ^ L * m) = 0 := by
  have _ : CharP (ZMod p) p := ZMod.charP p
  let diff : Polynomial ℤ := Polynomial.X ^ (p ^ L) - ((1 + Polynomial.X) ^ (p ^ L) - 1)
  have hmap : diff.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [diff, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, add_pow_char_pow, one_pow, add_sub_cancel_left, sub_self]
  have hdvd : ∀ i, (p : ℤ) ∣ diff.coeff i := fun i ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Polynomial.coeff_map] using congrArg (fun P : Polynomial (ZMod p) ↦ P.coeff i) hmap
  choose c hc using hdvd
  have haeval : Polynomial.aeval d diff = d ^ (p ^ L) := by
    simp [diff, map_sub, map_pow, map_add, hd]
  have hsum : d ^ (p ^ L) =
      (p : Q) * ∑ i ∈ Finset.range (diff.natDegree + 1), (c i : Q) * d ^ i := by
    rw [← haeval, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i]
    simp [Algebra.smul_def, mul_assoc]
  rw [pow_mul, hsum, mul_pow, ← Nat.cast_pow, hpm, zero_mul]

private lemma diamond_gammaUnit_pow_eq_one (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    (⟨diamondOpCusp 2 (gammaUnit p N r'),
      diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 (gammaUnit p N r')⟩ :
      fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) ^ (p ^ (N.factorization p + r')) = 1 := by
  apply Subtype.ext
  change (diamondOpCusp 2 (gammaUnit p N r') : Module.End ℂ _) ^
      (p ^ (N.factorization p + r')) = 1
  rw [← diamondOpCuspHom_apply, ← map_pow, gammaUnit_pow_eq_one, map_one]

/-- Vanishing of $p^m$ in `OrdMod p N r' m`. -/
theorem natCast_pow_eq_zero_ordMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    ((p ^ m : ℕ) : OrdMod p N r' m) = 0 := by
  let qmk : HeckeMod p N r' m →+* OrdMod p N r' m :=
    Ideal.Quotient.mk (Ideal.span {1 - IsArtinianRing.ordinaryIdempotent (upHeckeMod p N r' m)})
  rw [← map_natCast qmk (p ^ m), natCast_pow_eq_zero_heckeMod, map_zero]

/-- Explicit nilpotency of `iwasawaGenOrdMod p N r' m` in `OrdMod p N r' m`. -/
theorem iwasawaGenOrdMod_pow_eq_zero (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    (iwasawaGenOrdMod p N r' m) ^ (p ^ (N.factorization p + r') * m) = 0 := by
  refine pow_eq_zero_of_one_add_pow_eq_one p (N.factorization p + r') m ?_
    (natCast_pow_eq_zero_ordMod p N r' m)
  have h1d : 1 + iwasawaGenOrdMod p N r' m =
      mkOrdMod p N r' m
        ⟨diamondOpCusp 2 (gammaUnit p N r'),
          diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 (gammaUnit p N r')⟩ := by
    rw [iwasawaGenOrdMod, (mkOrdMod p N r' m).map_sub, (mkOrdMod p N r' m).map_one, add_sub_cancel]
  rw [h1d, ← (mkOrdMod p N r' m).map_pow, diamond_gammaUnit_pow_eq_one,
    (mkOrdMod p N r' m).map_one]

private lemma ordLevelSucc_iwasawaGenOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    ordLevelSucc p N r' m (iwasawaGenOrdMod p N (r' + 1) m) = iwasawaGenOrdMod p N r' m := by
  rw [iwasawaGenOrdMod, ordLevelSucc_mkOrdMod, map_sub, map_one, levelSuccAlgHom_diamondOpCusp,
    unitsMap_gammaUnit]
  rfl

private lemma ordModSucc_iwasawaGenOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    ordModSucc p N r' m (iwasawaGenOrdMod p N r' (m + 1)) = iwasawaGenOrdMod p N r' m :=
  rfl

/-- Canonical $\mathbb{Z}_p\llbracket X \rrbracket$-algebra structure on `OrdMod p N r' m` sending
$X$ to $\langle \gamma_{r'} \rangle - 1$. -/
noncomputable instance instAlgebraIwasawaOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    Algebra (PowerSeries ℤ_[p]) (OrdMod p N r' m) :=
  RingHom.toAlgebra (evalNilpotentAlgHom (iwasawaGenOrdMod p N r' m)
    (iwasawaGenOrdMod_pow_eq_zero p N r' m)).toRingHom

/-- Scalar tower $\mathbb{Z}_p \to \mathbb{Z}_p\llbracket X \rrbracket \to
\mathrm{OrdMod}(p, N, r', m)$. -/
instance instIsScalarTowerIwasawaOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (OrdMod p N r' m) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    ((evalNilpotentAlgHom (iwasawaGenOrdMod p N r' m)
      (iwasawaGenOrdMod_pow_eq_zero p N r' m)).commutes a).symm

/-- **Hida's universal $p$-ordinary cuspidal Hecke algebra**
$\mathbf{h}^{\mathrm{ord}}(N; \mathbb{Z}_p)$ of tame level $N$, constructed as the projective limit
$\varprojlim_{r', m} \mathbb{T}_{\mathbb{Z}}(N p^{r'+1}, 2)^{\mathrm{ord}} / (p^m)$ of the finite
Artinian $U_p$-ordinary quotients of the weight-$2$ integral full cuspidal Hecke algebras at levels
$\Gamma_1(N p^{r'+1})$. -/
structure hOrd (p N : ℕ) [Fact p.Prime] [NeZero N] : Type where
  /-- Coherent family of elements in the finite Artinian ordinary quotients `OrdMod p N r' m`. -/
  val : ∀ r' m : ℕ, OrdMod p N r' m
  /-- Coherence under level restriction $r' + 1 \mapsto r'$. -/
  compat_level : ∀ r' m : ℕ, ordLevelSucc p N r' m (val (r' + 1) m) = val r' m
  /-- Coherence under modulo-$p^m$ reduction $m + 1 \mapsto m$. -/
  compat_mod : ∀ r' m : ℕ, ordModSucc p N r' m (val r' (m + 1)) = val r' m

@[ext]
theorem hOrd.ext {p N : ℕ} [Fact p.Prime] [NeZero N] {x y : hOrd p N}
    (h : ∀ r' m, x.val r' m = y.val r' m) : x = y := by
  cases x; cases y; simp only [mk.injEq]; ext r' m; exact h r' m

/-- Commutative ring structure on `hOrd p N`. -/
noncomputable instance instCommRingHOrd (p N : ℕ) [Fact p.Prime] [NeZero N] :
    CommRing (hOrd p N) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  one := ⟨fun _ _ ↦ 1, fun _ _ ↦ map_one _, fun _ _ ↦ map_one _⟩
  add x y := ⟨fun r' m ↦ x.val r' m + y.val r' m,
    fun r' m ↦ by rw [map_add, x.compat_level, y.compat_level],
    fun r' m ↦ by rw [map_add, x.compat_mod, y.compat_mod]⟩
  neg x := ⟨fun r' m ↦ -x.val r' m,
    fun r' m ↦ by rw [map_neg, x.compat_level],
    fun r' m ↦ by rw [map_neg, x.compat_mod]⟩
  sub x y := ⟨fun r' m ↦ x.val r' m - y.val r' m,
    fun r' m ↦ by rw [map_sub, x.compat_level, y.compat_level],
    fun r' m ↦ by rw [map_sub, x.compat_mod, y.compat_mod]⟩
  mul x y := ⟨fun r' m ↦ x.val r' m * y.val r' m,
    fun r' m ↦ by rw [map_mul, x.compat_level, y.compat_level],
    fun r' m ↦ by rw [map_mul, x.compat_mod, y.compat_mod]⟩
  nsmul n x := ⟨fun r' m ↦ n • x.val r' m,
    fun r' m ↦ by rw [map_nsmul, x.compat_level],
    fun r' m ↦ by rw [map_nsmul, x.compat_mod]⟩
  zsmul z x := ⟨fun r' m ↦ z • x.val r' m,
    fun r' m ↦ by rw [map_zsmul, x.compat_level],
    fun r' m ↦ by rw [map_zsmul, x.compat_mod]⟩
  npow n x := ⟨fun r' m ↦ (x.val r' m) ^ n,
    fun r' m ↦ by rw [map_pow, x.compat_level],
    fun r' m ↦ by rw [map_pow, x.compat_mod]⟩
  natCast n := ⟨fun _ _ ↦ n, fun _ _ ↦ map_natCast _ n, fun _ _ ↦ map_natCast _ n⟩
  intCast z := ⟨fun _ _ ↦ z, fun _ _ ↦ map_intCast _ z, fun _ _ ↦ map_intCast _ z⟩
  add_assoc _ _ _ := hOrd.ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := hOrd.ext fun _ _ ↦ zero_add _
  add_zero _ := hOrd.ext fun _ _ ↦ add_zero _
  add_comm _ _ := hOrd.ext fun _ _ ↦ add_comm _ _
  neg_add_cancel _ := hOrd.ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := hOrd.ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := hOrd.ext fun _ _ ↦ zero_smul ℕ _
  nsmul_succ _ _ := hOrd.ext fun _ _ ↦ succ_nsmul _ _
  zsmul_zero' _ := hOrd.ext fun _ _ ↦ zero_smul ℤ _
  zsmul_succ' _ _ := hOrd.ext fun _ _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := hOrd.ext fun _ _ ↦ SubNegMonoid.zsmul_neg' _ _
  mul_assoc _ _ _ := hOrd.ext fun _ _ ↦ mul_assoc _ _ _
  one_mul _ := hOrd.ext fun _ _ ↦ one_mul _
  mul_one _ := hOrd.ext fun _ _ ↦ mul_one _
  left_distrib _ _ _ := hOrd.ext fun _ _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := hOrd.ext fun _ _ ↦ right_distrib _ _ _
  zero_mul _ := hOrd.ext fun _ _ ↦ zero_mul _
  mul_zero _ := hOrd.ext fun _ _ ↦ mul_zero _
  mul_comm _ _ := hOrd.ext fun _ _ ↦ mul_comm _ _
  npow_zero _ := hOrd.ext fun _ _ ↦ pow_zero _
  npow_succ _ _ := hOrd.ext fun _ _ ↦ pow_succ _ _
  natCast_zero := hOrd.ext fun _ _ ↦ Nat.cast_zero
  natCast_succ _ := hOrd.ext fun _ _ ↦ Nat.cast_succ _
  intCast_ofNat _ := hOrd.ext fun _ _ ↦ Int.cast_natCast _
  intCast_negSucc _ := hOrd.ext fun _ _ ↦ Int.cast_negSucc _

private lemma evalNilpotentAlgHom_congr {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {x y : A} {M : ℕ} (hxy : x = y) (hx : x ^ M = 0) (hy : y ^ M = 0) (F : PowerSeries R) :
    evalNilpotentAlgHom x hx F = evalNilpotentAlgHom y hy F := by
  subst hxy
  rfl

/-- Canonical Iwasawa algebra map $\mathbb{Z}_p\llbracket X \rrbracket \to \mathrm{hOrd}(p, N)$. -/
noncomputable def iwasawaToHOrdRingHom (p N : ℕ) [Fact p.Prime] [NeZero N] :
    PowerSeries ℤ_[p] →+* hOrd p N where
  toFun F :=
    { val := fun r' m ↦ algebraMap (PowerSeries ℤ_[p]) (OrdMod p N r' m) F
      compat_level := fun r' m ↦ by
        refine (map_evalNilpotentAlgHom (ordLevelSucc p N r' m)
          (iwasawaGenOrdMod p N (r' + 1) m) (iwasawaGenOrdMod_pow_eq_zero p N (r' + 1) m)
          ((ordLevelSucc_iwasawaGenOrdMod p N r' m).symm ▸ iwasawaGenOrdMod_pow_eq_zero p N r' m)
          F).trans ?_
        exact evalNilpotentAlgHom_congr (ordLevelSucc_iwasawaGenOrdMod p N r' m) _ _ F
      compat_mod := fun r' m ↦ by
        refine (map_evalNilpotentAlgHom (ordModSucc p N r' m)
          (iwasawaGenOrdMod p N r' (m + 1)) (iwasawaGenOrdMod_pow_eq_zero p N r' (m + 1))
          ((ordModSucc_iwasawaGenOrdMod p N r' m).symm ▸ iwasawaGenOrdMod_pow_eq_zero p N r' m)
          F).trans ?_
        exact evalNilpotentAlgHom_congr (ordModSucc_iwasawaGenOrdMod p N r' m) _ _ F }
  map_one' := hOrd.ext fun _ _ ↦ map_one _
  map_mul' _ _ := hOrd.ext fun _ _ ↦ map_mul _ _ _
  map_zero' := hOrd.ext fun _ _ ↦ map_zero _
  map_add' _ _ := hOrd.ext fun _ _ ↦ map_add _ _ _

/-- Definitional projection of `iwasawaToHOrdRingHom p N F` at finite level `(r', m)`. -/
theorem iwasawaToHOrdRingHom_def (p N r' m : ℕ) [Fact p.Prime] [NeZero N]
    (F : PowerSeries ℤ_[p]) :
    (iwasawaToHOrdRingHom p N F).val r' m =
      algebraMap (PowerSeries ℤ_[p]) (OrdMod p N r' m) F :=
  rfl

/-- Canonical $\mathbb{Z}_p\llbracket X \rrbracket$-algebra structure on `hOrd p N`. -/
noncomputable instance instAlgebraIwasawaHOrd (p N : ℕ) [Fact p.Prime] [NeZero N] :
    Algebra (PowerSeries ℤ_[p]) (hOrd p N) :=
  RingHom.toAlgebra (iwasawaToHOrdRingHom p N)

/-- Canonical $\mathbb{Z}_p$-algebra structure on `hOrd p N`. -/
noncomputable instance instAlgebraPadicIntHOrd (p N : ℕ) [Fact p.Prime] [NeZero N] :
    Algebra ℤ_[p] (hOrd p N) :=
  RingHom.toAlgebra ((iwasawaToHOrdRingHom p N).comp PowerSeries.C)

/-- Scalar tower $\mathbb{Z}_p \to \mathbb{Z}_p\llbracket X \rrbracket \to \mathrm{hOrd}(p, N)$. -/
instance instIsScalarTowerHOrd (p N : ℕ) [Fact p.Prime] [NeZero N] :
    IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (hOrd p N) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Canonical $\mathbb{Z}_p\llbracket X \rrbracket$-algebra projection from `hOrd p N` to the finite
Artinian ordinary quotient `OrdMod p N r' m`. -/
noncomputable def projOrdMod (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    hOrd p N →ₐ[PowerSeries ℤ_[p]] OrdMod p N r' m where
  toFun x := x.val r' m
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem projOrdMod_apply (p N r' m : ℕ) [Fact p.Prime] [NeZero N] (x : hOrd p N) :
    projOrdMod p N r' m x = x.val r' m :=
  rfl

/-- The universal $n$-th Hecke operator $T_n \in \mathbf{h}^{\mathrm{ord}}(N; \mathbb{Z}_p)$
($n \in \mathbb{N}_+$). -/
noncomputable def heckeT (p N : ℕ) [Fact p.Prime] [NeZero N] (n : ℕ+) : hOrd p N where
  val r' m := mkOrdMod p N r' m
    ⟨classicalHeckeTCusp (N * p ^ (r' + 1)) 2 n,
      classicalHeckeTCusp_mem_fullHeckeAlgebraInt _ 2 n⟩
  compat_level r' m := by rw [ordLevelSucc_mkOrdMod, levelSuccAlgHom_classicalHeckeTCusp]
  compat_mod _ _ := rfl

/-- Definitional projection of `heckeT p N n` into `OrdMod p N r' m`. -/
theorem heckeT_def (p N r' m : ℕ) [Fact p.Prime] [NeZero N] (n : ℕ+) :
    (heckeT p N n).val r' m = mkOrdMod p N r' m
      ⟨classicalHeckeTCusp (N * p ^ (r' + 1)) 2 n,
        classicalHeckeTCusp_mem_fullHeckeAlgebraInt _ 2 n⟩ := rfl

@[simp, grind =]
theorem heckeT_one (p N : ℕ) [Fact p.Prime] [NeZero N] :
    heckeT p N 1 = 1 :=
  hOrd.ext fun r' m ↦ by
    rw [heckeT_def]
    have h1 : (⟨classicalHeckeTCusp (N * p ^ (r' + 1)) 2 1,
        classicalHeckeTCusp_mem_fullHeckeAlgebraInt _ 2 1⟩ :
        fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) = 1 :=
      Subtype.ext (classicalHeckeTCusp_one _ 2)
    rw [PNat.one_coe, h1, (mkOrdMod p N r' m).map_one]
    rfl

/-- Projection formula for the image of $1 + X \in \mathbb{Z}_p\llbracket X \rrbracket$ in
`hOrd p N`: at every finite level $(r', m)$ it equals the ordinary class of the diamond operator
$\langle \gamma_{r'} \rangle$. -/
theorem one_add_X_hOrd_def (p N r' m : ℕ) [Fact p.Prime] [NeZero N] :
    (algebraMap (PowerSeries ℤ_[p]) (hOrd p N) (1 + PowerSeries.X)).val r' m =
      mkOrdMod p N r' m
        ⟨diamondOpCusp 2 (gammaUnit p N r'),
          diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 (gammaUnit p N r')⟩ := by
  change algebraMap (PowerSeries ℤ_[p]) (OrdMod p N r' m) (1 + PowerSeries.X) = _
  rw [map_add, map_one]
  change 1 + evalNilpotentAlgHom _ _ PowerSeries.X = _
  rw [evalNilpotentAlgHom_X, iwasawaGenOrdMod, (mkOrdMod p N r' m).map_sub,
    (mkOrdMod p N r' m).map_one, add_sub_cancel]

end OrdinaryProjectiveLimit

/-! ### weight-$2$ $p$-ordinary character lifting (under standard Lean axioms)-/

section WeightTwoOrdinaryLift

/-- Modulo-$p^m$ reduction of a $\mathbb{Z}_p$-valued character of
`fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2`. -/
noncomputable def modCharToZModPow (p N r' m : ℕ) [Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p]) :
    HeckeMod p N r' m →+* ZMod (p ^ m) :=
  Ideal.Quotient.lift
    (Ideal.span {((p ^ m : ℕ) : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)})
    ((PadicInt.toZModPow m).comp ψ) fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      simp only [RingHom.comp_apply, map_mul, map_natCast]
      have h0 : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self (p ^ m)
      rw [h0, zero_mul]

/-- Definitional evaluation of `modCharToZModPow` on `mkHeckeMod`. -/
theorem modCharToZModPow_def (p N r' m : ℕ) [Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (T : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) :
    modCharToZModPow p N r' m ψ (mkHeckeMod p N r' m T) = PadicInt.toZModPow m (ψ T) :=
  rfl

/-- Descent of `modCharToZModPow` to the finite Artinian ordinary quotient `OrdMod p N r' m` when
$\psi(U_p)$ is a unit of $\mathbb{Z}_p$. -/
noncomputable def ordModCharToZModPow (p N r' m : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩)) :
    OrdMod p N r' m →+* ZMod (p ^ m) :=
  have _ : IsArtinianRing (ZMod (p ^ m)) :=
    have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    isArtinian_of_finite
  have hu_mod : IsUnit (modCharToZModPow p N r' m ψ (upHeckeMod p N r' m)) :=
    hu.map (PadicInt.toZModPow m)
  have hidem : IsArtinianRing.ordinaryIdempotent
      (modCharToZModPow p N r' m ψ (upHeckeMod p N r' m)) = 1 :=
    IsArtinianRing.ordinaryIdempotent_of_isUnit hu_mod
  let liftOrd : IsArtinianRing.OrdinaryPart
      (modCharToZModPow p N r' m ψ (upHeckeMod p N r' m)) →+* ZMod (p ^ m) :=
    Ideal.Quotient.lift _ (RingHom.id _) fun z hz ↦ by
      rw [hidem, sub_self, Ideal.span_singleton_zero, Ideal.mem_bot] at hz
      exact hz
  liftOrd.comp (IsArtinianRing.OrdinaryPart.mapRingHom (modCharToZModPow p N r' m ψ)
    (upHeckeMod p N r' m))

@[simp, grind =]
theorem ordModCharToZModPow_mkOrdMod (p N r' m : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (T : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2) :
    ordModCharToZModPow p N r' m ψ hu (mkOrdMod p N r' m T) = PadicInt.toZModPow m (ψ T) :=
  rfl

/-- Modulo-$p^m$ compatibility of `ordModCharToZModPow` along `projOrdMod`. -/
theorem compat_ordModCharToZModPow (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (m₁ m₂ : ℕ) (hm : m₁ ≤ m₂) :
    (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m₁))).comp
      ((ordModCharToZModPow p N r' m₂ ψ hu).comp (projOrdMod p N r' m₂).toRingHom) =
      (ordModCharToZModPow p N r' m₁ ψ hu).comp (projOrdMod p N r' m₁).toRingHom := by
  have step : ∀ k, (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))).comp
      ((ordModCharToZModPow p N r' (k + 1) ψ hu).comp (projOrdMod p N r' (k + 1)).toRingHom) =
      (ordModCharToZModPow p N r' k ψ hu).comp (projOrdMod p N r' k).toRingHom := by
    intro k
    ext x
    change ZMod.cast (ordModCharToZModPow p N r' (k + 1) ψ hu (x.val r' (k + 1))) =
      ordModCharToZModPow p N r' k ψ hu (x.val r' k)
    rw [← x.compat_mod r' k]
    obtain ⟨T, hT⟩ := mkOrdMod_surjective p N r' (k + 1) (x.val r' (k + 1))
    rw [← hT, ordModSucc_mkOrdMod, ordModCharToZModPow_mkOrdMod, ordModCharToZModPow_mkOrdMod,
      PadicInt.cast_toZModPow k (k + 1) (Nat.le_succ k)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
      ext x
      simp
  | succ d ih =>
      have hstep : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m₁ + d)))
            (ZMod (p ^ (m₁ + d)))).comp
          ((ordModCharToZModPow p N r' (m₁ + (d + 1)) ψ hu).comp
            (projOrdMod p N r' (m₁ + (d + 1))).toRingHom) =
          (ordModCharToZModPow p N r' (m₁ + d) ψ hu).comp
            (projOrdMod p N r' (m₁ + d)).toRingHom :=
        step (m₁ + d)
      have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m₁ (d + 1))) (ZMod (p ^ m₁)) =
          (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m₁ d)) (ZMod (p ^ m₁))).comp
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m₁ + d))) (ZMod (p ^ (m₁ + d)))) :=
        zmodPow_ringHom_eq _ _
      rw [hcast, RingHom.comp_assoc, hstep, ih (Nat.le_add_right m₁ d)]

/-- **Weight-$2$ $p$-ordinary character lift (under standard Lean axioms)**: any ring homomorphism
$\psi : \mathbb{T}_{\mathbb{Z}}(N p^{r'+1}, 2) \to \mathbb{Z}_p$ sending $U_p = T_p$ to a unit of
$\mathbb{Z}_p$ lifts canonically along the finite-level ordinary projection to a
$\mathbb{Z}_p$-algebra homomorphism
$\mathbf{h}^{\mathrm{ord}}(N; \mathbb{Z}_p) \to \mathbb{Z}_p$. -/
noncomputable def weightTwoLiftAlgHom (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩)) :
    hOrd p N →ₐ[ℤ_[p]] ℤ_[p] :=
  { toRingHom := PadicInt.lift (compat_ordModCharToZModPow p N r' ψ hu)
    commutes' := fun a ↦ by
      refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
      have hspec := RingHom.congr_fun
        (PadicInt.lift_spec (compat_ordModCharToZModPow p N r' ψ hu) m)
        (algebraMap ℤ_[p] (hOrd p N) a)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        projOrdMod_apply] at hspec
      refine hspec.trans ?_
      have halg : ((algebraMap ℤ_[p] (hOrd p N)) a).val r' m =
          algebraMap ℤ_[p] (OrdMod p N r' m) a :=
        (IsScalarTower.algebraMap_apply ℤ_[p] (PowerSeries ℤ_[p]) (OrdMod p N r' m) a).symm
      rw [halg]
      let qmk : HeckeMod p N r' m →+* OrdMod p N r' m :=
        Ideal.Quotient.mk
          (Ideal.span {1 - IsArtinianRing.ordinaryIdempotent (upHeckeMod p N r' m)})
      let g₁ : ZMod (p ^ m) →+* ZMod (p ^ m) :=
        (ordModCharToZModPow p N r' m ψ hu).comp
          (qmk.comp (ZMod.castHom (ringChar_dvd_pow_heckeMod p N r' m) _))
      change g₁ (PadicInt.toZModPow m a) = RingHom.id _ (PadicInt.toZModPow m a)
      rw [zmodPow_ringHom_eq g₁ (RingHom.id _)] }

private lemma weightTwoLiftAlgHom_eq_of_forall_mod (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (x : hOrd p N) (T : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2)
    (hx : ∀ m, x.val r' m = mkOrdMod p N r' m T) :
    weightTwoLiftAlgHom p N r' ψ hu x = ψ T := by
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  have hspec := RingHom.congr_fun
    (PadicInt.lift_spec (compat_ordModCharToZModPow p N r' ψ hu) m) x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    projOrdMod_apply, hx m, ordModCharToZModPow_mkOrdMod] at hspec
  exact hspec

/-- `weightTwoLiftAlgHom` evaluates every universal Hecke operator `heckeT p N n` to the finite
level-$N p^{r'+1}$ weight-$2$ eigenvalue $\psi(T_n)$. -/
@[simp, grind =]
theorem weightTwoLiftAlgHom_heckeT (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (n : ℕ+) :
    weightTwoLiftAlgHom p N r' ψ hu (heckeT p N n) =
      ψ ⟨classicalHeckeTCusp (N * p ^ (r' + 1)) 2 n,
        classicalHeckeTCusp_mem_fullHeckeAlgebraInt _ 2 n⟩ :=
  weightTwoLiftAlgHom_eq_of_forall_mod p N r' ψ hu (heckeT p N n) _ fun _ ↦ rfl

/-- Base case (under standard Lean axioms): for any $\mathbb{Z}_p$-valued $p$-ordinary character
  $\psi$ of
$\mathbb{T}_{\mathbb{Z}}(N p^{r'+1}, 2)$ and any $\mathbb{Z}_p$-field `Qpbar`, the induced
homomorphism $\mathbf{h}^{\mathrm{ord}}(N; \mathbb{Z}_p) \to \mathrm{Qpbar}$ is an arithmetic
specialization of weight $2$. -/
theorem isArithmeticSpecializationOfWeight_two_weightTwoLiftAlgHom
    (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (Qpbar : Type*) [Field Qpbar] [Algebra ℤ_[p] Qpbar] :
    IsArithmeticSpecializationOfWeight p 2
      ((Algebra.ofId ℤ_[p] Qpbar).comp (weightTwoLiftAlgHom p N r' ψ hu)) := by
  refine ⟨le_rfl, N.factorization p + r' + 1, by omega, ?_⟩
  rw [AlgHom.comp_apply, arithmeticWeightSeries_two, map_sub, map_pow, map_one, map_sub, map_pow,
    map_one]
  have h1X : weightTwoLiftAlgHom p N r' ψ hu
      (algebraMap (PowerSeries ℤ_[p]) (hOrd p N) (1 + PowerSeries.X)) =
      ψ ⟨diamondOpCusp 2 (gammaUnit p N r'),
        diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 (gammaUnit p N r')⟩ :=
    weightTwoLiftAlgHom_eq_of_forall_mod p N r' ψ hu _ _ fun m ↦ one_add_X_hOrd_def p N r' m
  have hexp : N.factorization p + r' + 1 - 1 = N.factorization p + r' := by omega
  rw [h1X, hexp, ← map_pow, diamond_gammaUnit_pow_eq_one, map_one, sub_self, map_zero]

end WeightTwoOrdinaryLift

end HidaFamily
