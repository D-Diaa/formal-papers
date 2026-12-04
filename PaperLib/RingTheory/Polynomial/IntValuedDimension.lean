module

public import PaperLib.RingTheory.KrullDimension.ValuativeDimension
public import PaperLib.RingTheory.Polynomial.IntValued

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Krull Dimension of Integer-Valued Polynomial Rings and Cahen's Universal Bounds

Given an integral domain `D` with fraction field `K`, this module establishes the fraction-field
invariance and rational-function fraction-field structure of the integer-valued polynomial algebra
`Polynomial.intValued D K`, proves the infinite-residue Lagrange denominator-clearing lemma and the
global triviality criterion identifying `Polynomial.intValued D K` with `D[X]` whenever every
maximal ideal of `D` has infinite residue field, constructs prime-ideal lifts across
infinite-residue primes of `D`, and establishes Cahen's universal lower and valuative upper bounds
on `ringKrullDim (Polynomial.intValued D K)`:

1. **Fraction-field invariance and rational function field**:
   * `Polynomial.intValuedAlgEquiv` transports `Polynomial.intValued R S` along any `R`-algebra
     equivalence `S₁ ≃ₐ[R] S₂`; `Polynomial.intValuedAlgEquivOfIsFractionRing` and
     `Polynomial.ringKrullDim_intValued_eq_of_isFractionRing` deduce canonical isomorphism and
     Krull/valuative dimension invariance across any two fraction fields `K₁, K₂` of `D`.
   * `Polynomial.isFractionRing_intValued` identifies `RatFunc K` as a fraction field of
     `Polynomial.intValued D K`.
2. **Lagrange denominator clearing and `Int(D) = D[X]` over infinite residue fields**:
   * For any prime ideal `q` of `D` with `Infinite (D ⧸ q)` and any `f ∈ Polynomial.intValued D K`,
     Lagrange interpolation over `deg(f) + 1` pairwise `q`-incongruent elements clears denominators
     outside `q`: there exist `s ∉ q` and `H ∈ D[X]` with
     `C (algebraMap D K s) * f = H.map (algebraMap D K)`
     (`Polynomial.exists_notMem_C_mul_eq_map_of_mem_intValued`).
   * Consequently, if `D ⧸ m` is infinite for every maximal ideal `m` of `D`, then
     `Polynomial.toIntValuedAlgHom D K : D[X] →ₐ[D] Polynomial.intValued D K` is bijective
     (`Polynomial.toIntValuedAlgHom_bijective_of_forall_isMaximal_infinite`); in particular,
     `Int(k[X]) = k[X][Y]` of Krull dimension `2` over every infinite (hence every algebraically
     closed) field `k`, while `Int(D) = D[X]` unconditionally whenever `IsField D`.
3. **Evaluation lower bound, Cahen's universal lower bound, and valuative upper bound**:
   * Surjectivity of evaluation at `0` with nonzero kernel element `X` yields
     `ringKrullDim D + 1 ≤ ringKrullDim (Polynomial.intValued D K)`
     (`Polynomial.ringKrullDim_add_one_le_intValued`).
   * At any prime `q` of `D` with `Infinite (D ⧸ q)`, `Polynomial.liftIntValuedPrime K q P` lifts
     every prime `P` of `D[X]` with `P ∩ D ≤ q` to a prime ideal of `Polynomial.intValued D K`
     contracting to `P` in `D[X]`, with `liftIntValuedPrime K q (q D[X])` strictly contained in
     `ev₀⁻¹(q)`. Combining prime-chain lifting with Kaplansky's fiber rigidity yields Cahen's
     universal lower bound
     `ringKrullDim D[X] ≤ ringKrullDim (Polynomial.intValued D K) + 1`
     (`Polynomial.ringKrullDim_le_ringKrullDim_intValued_add_one`).
   * Overring monotonicity of valuative dimension inside `RatFunc K` together with Arnold's
     polynomial formula yields the valuative upper bound
     `ringKrullDim (Polynomial.intValued D K) ≤ Ring.valuativeDim D + 1`
     (`Polynomial.ringKrullDim_intValued_le_valuativeDim_add_one`), giving exact equality
     `ringKrullDim (Polynomial.intValued D K) = ringKrullDim D + 1` whenever
     `Ring.valuativeDim D = ringKrullDim D` (including valuation domains and `dim Int(ℤ) = 2`,
     `Polynomial.ringKrullDim_intValued_int`).

## Main declarations

* `Polynomial.intValuedAlgEquiv`, `Polynomial.intValuedAlgEquivOfIsFractionRing`,
  `Polynomial.ringKrullDim_intValued_eq_of_isFractionRing`,
  `Polynomial.valuativeDim_intValued_eq_of_isFractionRing`, `Polynomial.isFractionRing_intValued`.
* `Polynomial.toIntValuedAlgHom_injective`,
  `Polynomial.exists_notMem_C_mul_eq_map_of_mem_intValued`,
  `Polynomial.toIntValuedAlgHom_bijective_of_forall_isMaximal_infinite`,
  `Polynomial.ringKrullDim_intValued_eq_of_forall_isMaximal_infinite`,
  `Polynomial.toIntValuedAlgHom_bijective_of_isField`,
  `Polynomial.toIntValuedAlgHom_bijective_polynomial_of_infinite`,
  `Polynomial.ringKrullDim_intValued_polynomial_of_infinite`,
  `Polynomial.toIntValuedAlgHom_bijective_polynomial_of_isAlgClosed`,
  `Polynomial.ringKrullDim_intValued_polynomial_of_isAlgClosed`.
* `Polynomial.ringKrullDim_add_one_le_intValued_of_injective`,
  `Polynomial.ringKrullDim_add_one_le_intValued`, `Polynomial.liftIntValuedPrime`,
  `Polynomial.comap_toIntValuedAlgHom_liftIntValuedPrime`,
  `Polynomial.isPrime_liftIntValuedPrime`,
  `Polynomial.liftIntValuedPrime_lt_liftIntValuedPrime`,
  `Polynomial.liftIntValuedPrime_map_C_lt_comap_eval_zero`,
  `Polynomial.ringKrullDim_le_ringKrullDim_intValued_add_one`,
  `Polynomial.sub_one_le_ringKrullDim_intValued_of_eq_natCast`,
  `Polynomial.valuativeDim_intValued_le_valuativeDim_add_one`,
  `Polynomial.ringKrullDim_intValued_le_valuativeDim_add_one`,
  `Polynomial.ringKrullDim_intValued_eq_of_valuativeDim_eq`,
  `Polynomial.ringKrullDim_intValued_of_valuationRing`,
  `Polynomial.ringKrullDim_intValued_int`.
-/

@[expose] public section

namespace Polynomial

open Finset nonZeroDivisors

/-! ### 1. Algebra equivalence transport, fraction-field invariance, and fraction field -/

section AlgEquiv

variable {R S₁ S₂ S₃ : Type*} [CommSemiring R] [CommSemiring S₁] [CommSemiring S₂]
  [CommSemiring S₃] [Algebra R S₁] [Algebra R S₂] [Algebra R S₃]

/-- Coefficientwise pushforward along an `R`-algebra homomorphism `φ : S₁ →ₐ[R] S₂` maps
`intValued R S₁` into `intValued R S₂`. -/
theorem map_algHom_mem_intValued (φ : S₁ →ₐ[R] S₂) {f : S₁[X]} (hf : f ∈ intValued R S₁) :
    f.map (φ : S₁ →+* S₂) ∈ intValued R S₂ := by
  rw [mem_intValued_iff] at hf ⊢
  intro r
  obtain ⟨y, hy⟩ := hf r
  refine ⟨y, ?_⟩
  rw [← φ.commutes r, ← φ.commutes y, eval_map, ← RingHom.coe_coe φ, eval₂_hom, hy]

/-- An `R`-algebra equivalence `e : S₁ ≃ₐ[R] S₂` induces an `R`-algebra equivalence
`intValued R S₁ ≃ₐ[R] intValued R S₂` by coefficientwise transport. -/
noncomputable def intValuedAlgEquiv (e : S₁ ≃ₐ[R] S₂) :
    intValued R S₁ ≃ₐ[R] intValued R S₂ where
  toFun f := ⟨(f : S₁[X]).map (e : S₁ →+* S₂), map_algHom_mem_intValued e.toAlgHom f.2⟩
  invFun g := ⟨(g : S₂[X]).map (e.symm : S₂ →+* S₁), map_algHom_mem_intValued e.symm.toAlgHom g.2⟩
  left_inv f := Subtype.ext <| by
    dsimp only
    rw [Polynomial.map_map,
      show (e.symm : S₂ →+* S₁).comp (e : S₁ →+* S₂) = RingHom.id S₁ by
        ext x; exact e.symm_apply_apply x,
      Polynomial.map_id]
  right_inv g := Subtype.ext <| by
    dsimp only
    rw [Polynomial.map_map,
      show (e : S₁ →+* S₂).comp (e.symm : S₂ →+* S₁) = RingHom.id S₂ by
        ext x; exact e.apply_symm_apply x,
      Polynomial.map_id]
  map_mul' f₁ f₂ := Subtype.ext <| Polynomial.map_mul (e : S₁ →+* S₂)
  map_add' f₁ f₂ := Subtype.ext <| Polynomial.map_add (e : S₁ →+* S₂)
  commutes' r := Subtype.ext <| by
    change (C (algebraMap R S₁ r)).map (e : S₁ →+* S₂) = C (algebraMap R S₂ r)
    rw [map_C, RingHom.coe_coe, e.commutes]

/-- Definitional formula for `Polynomial.intValuedAlgEquiv`. -/
theorem intValuedAlgEquiv_def (e : S₁ ≃ₐ[R] S₂) (f : intValued R S₁) :
    intValuedAlgEquiv e f =
      ⟨(f : S₁[X]).map (e : S₁ →+* S₂), map_algHom_mem_intValued e.toAlgHom f.2⟩ := rfl

/-- Underlying polynomial of `intValuedAlgEquiv e f` in `S₂[X]`. -/
@[simp, grind =] theorem coe_intValuedAlgEquiv_apply (e : S₁ ≃ₐ[R] S₂) (f : intValued R S₁) :
    (intValuedAlgEquiv e f : S₂[X]) = (f : S₁[X]).map (e : S₁ →+* S₂) := rfl

/-- Underlying polynomial of `(intValuedAlgEquiv e).symm g` in `S₁[X]`. -/
@[simp, grind =] theorem coe_intValuedAlgEquiv_symm_apply (e : S₁ ≃ₐ[R] S₂) (g : intValued R S₂) :
    ((intValuedAlgEquiv e).symm g : S₁[X]) = (g : S₂[X]).map (e.symm : S₂ →+* S₁) := rfl

/-- `intValuedAlgEquiv` sends the identity equivalence to the identity equivalence. -/
@[simp] theorem intValuedAlgEquiv_refl :
    intValuedAlgEquiv (AlgEquiv.refl : S₁ ≃ₐ[R] S₁) = AlgEquiv.refl := by
  ext f : 2; simp

/-- Symmetry of `intValuedAlgEquiv` commutes with `AlgEquiv.symm`. -/
theorem intValuedAlgEquiv_symm (e : S₁ ≃ₐ[R] S₂) :
    (intValuedAlgEquiv e).symm = intValuedAlgEquiv e.symm := rfl

/-- Composition of `intValuedAlgEquiv` commutes with `AlgEquiv.trans`. -/
theorem intValuedAlgEquiv_trans (e₁₂ : S₁ ≃ₐ[R] S₂) (e₂₃ : S₂ ≃ₐ[R] S₃) :
    (intValuedAlgEquiv e₁₂).trans (intValuedAlgEquiv e₂₃) =
      intValuedAlgEquiv (e₁₂.trans e₂₃) := by
  ext f : 2; simp [Polynomial.map_map]

end AlgEquiv

/-- If `algebraMap R S` is injective, then `toIntValuedAlgHom R S : R[X] →ₐ[R] intValued R S` is
injective. -/
theorem toIntValuedAlgHom_injective {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (toIntValuedAlgHom R S) := fun _ _ h ↦
  Polynomial.map_injective (algebraMap R S) hinj (congrArg Subtype.val h)

section FractionField

variable (D K₁ K₂ : Type*) [CommRing D]
  [Field K₁] [Algebra D K₁] [IsFractionRing D K₁]
  [Field K₂] [Algebra D K₂] [IsFractionRing D K₂]

/-- Canonical `D`-algebra equivalence `intValued D K₁ ≃ₐ[D] intValued D K₂` between the
integer-valued polynomial rings formed inside any two fraction fields `K₁` and `K₂` of `D`. -/
noncomputable def intValuedAlgEquivOfIsFractionRing :
    intValued D K₁ ≃ₐ[D] intValued D K₂ :=
  intValuedAlgEquiv (IsLocalization.algEquiv D⁰ K₁ K₂)

/-- Definitional unfolding of `Polynomial.intValuedAlgEquivOfIsFractionRing`. -/
theorem intValuedAlgEquivOfIsFractionRing_def :
    intValuedAlgEquivOfIsFractionRing D K₁ K₂ =
      intValuedAlgEquiv (IsLocalization.algEquiv D⁰ K₁ K₂) := rfl

/-- Underlying polynomial of `intValuedAlgEquivOfIsFractionRing D K₁ K₂ f`. -/
@[simp, grind =]
theorem coe_intValuedAlgEquivOfIsFractionRing_apply (f : intValued D K₁) :
    (intValuedAlgEquivOfIsFractionRing D K₁ K₂ f : K₂[X]) =
      (f : K₁[X]).map (IsLocalization.algEquiv D⁰ K₁ K₂ : K₁ →+* K₂) :=
  coe_intValuedAlgEquiv_apply (IsLocalization.algEquiv D⁰ K₁ K₂) f

/-- Underlying polynomial of `(intValuedAlgEquivOfIsFractionRing D K₁ K₂).symm g`. -/
@[simp, grind =]
theorem coe_intValuedAlgEquivOfIsFractionRing_symm_apply (g : intValued D K₂) :
    ((intValuedAlgEquivOfIsFractionRing D K₁ K₂).symm g : K₁[X]) =
      (g : K₂[X]).map ((IsLocalization.algEquiv D⁰ K₁ K₂).symm : K₂ →+* K₁) :=
  coe_intValuedAlgEquiv_symm_apply (IsLocalization.algEquiv D⁰ K₁ K₂) g

/-- The Krull dimension of `intValued D K` is independent of the choice of fraction field `K` of
`D`. -/
theorem ringKrullDim_intValued_eq_of_isFractionRing :
    ringKrullDim (intValued D K₁) = ringKrullDim (intValued D K₂) :=
  ringKrullDim_eq_of_ringEquiv (intValuedAlgEquivOfIsFractionRing D K₁ K₂).toRingEquiv

/-- The valuative dimension of `intValued D K` is independent of the choice of fraction field `K`
of `D`. -/
theorem valuativeDim_intValued_eq_of_isFractionRing :
    Ring.valuativeDim (intValued D K₁) = Ring.valuativeDim (intValued D K₂) :=
  (intValuedAlgEquivOfIsFractionRing D K₁ K₂).toRingEquiv.valuativeDim_eq

end FractionField

section FractionRingRatFunc

variable (D K : Type*) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

private lemma isFractionRing_polynomial_ratFunc :
    let _ : Algebra D[X] (RatFunc K) :=
      ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap D K))).toAlgebra
    IsFractionRing D[X] (RatFunc K) := by
  let _ : Algebra D[X] (RatFunc K) :=
    ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap D K))).toAlgebra
  have hinj : Function.Injective (algebraMap D[X] (RatFunc K)) :=
    (IsFractionRing.injective K[X] (RatFunc K)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective D K))
  have _ : FaithfulSMul D[X] (RatFunc K) :=
    (faithfulSMul_iff_algebraMap_injective D[X] (RatFunc K)).mpr hinj
  refine IsFractionRing.of_field D[X] (RatFunc K) fun z ↦ ?_
  induction z using RatFunc.induction_on with | f p q hq0 =>
  obtain ⟨b₁, hb₁, hp₁⟩ := IsLocalization.integerNormalization_spec D⁰ p
  obtain ⟨b₂, hb₂, hq₂⟩ := IsLocalization.integerNormalization_spec D⁰ q
  set p₁ := IsLocalization.integerNormalization D⁰ p
  set q₁ := IsLocalization.integerNormalization D⁰ q
  refine ⟨C b₂ * p₁, C b₁ * q₁, ?_⟩
  have hbd : algebraMap D K (b₁ * b₂) ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr
      (mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂))
  have hC : algebraMap K[X] (RatFunc K) (C (algebraMap D K (b₁ * b₂))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (C_ne_zero.mpr hbd)
  have hm₁ : (C b₂ * p₁).map (algebraMap D K) = C (algebraMap D K (b₁ * b₂)) * p := by
    rw [Polynomial.map_mul, map_C, hp₁, Algebra.smul_def, Polynomial.algebraMap_apply,
      RingHom.map_mul, C_mul]
    ring
  have hm₂ : (C b₁ * q₁).map (algebraMap D K) = C (algebraMap D K (b₁ * b₂)) * q := by
    rw [Polynomial.map_mul, map_C, hq₂, Algebra.smul_def, Polynomial.algebraMap_apply,
      RingHom.map_mul, C_mul]
    ring
  change algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q =
    algebraMap K[X] (RatFunc K) ((C b₂ * p₁).map (algebraMap D K)) /
      algebraMap K[X] (RatFunc K) ((C b₁ * q₁).map (algebraMap D K))
  rw [hm₁, hm₂, map_mul (algebraMap K[X] (RatFunc K)), map_mul (algebraMap K[X] (RatFunc K)),
    mul_div_mul_left _ _ hC]

/-- For any integral domain `D` with fraction field `K`, the rational function field `RatFunc K`
is a fraction field of `intValued D K`. -/
theorem isFractionRing_intValued : IsFractionRing (intValued D K) (RatFunc K) := by
  let _ : Algebra D[X] (RatFunc K) :=
    ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap D K))).toAlgebra
  have _ : IsFractionRing D[X] (RatFunc K) := isFractionRing_polynomial_ratFunc D K
  have hinj : Function.Injective (algebraMap (intValued D K) (RatFunc K)) :=
    (IsFractionRing.injective K[X] (RatFunc K)).comp Subtype.val_injective
  have _ : FaithfulSMul (intValued D K) (RatFunc K) :=
    (faithfulSMul_iff_algebraMap_injective (intValued D K) (RatFunc K)).mpr hinj
  refine IsFractionRing.of_field (intValued D K) (RatFunc K) fun z ↦ ?_
  obtain ⟨p, q, hq, hdiv⟩ := IsFractionRing.div_surjective (A := D[X]) z
  exact ⟨toIntValuedAlgHom D K p, toIntValuedAlgHom D K q, hdiv.symm⟩

end FractionRingRatFunc

/-! ### 2. Infinite-residue Lagrange localization and global equality `Int(D) = D[X]` -/

section LagrangeClearing

/-- **Lagrange denominator clearing at an infinite-residue prime**: if `q` is a prime ideal of a
commutative ring `D` with `Infinite (D ⧸ q)`, `K` is an integral domain over `D`, and
`f ∈ intValued D K`, then there exist `s ∈ D \ q` and `H ∈ D[X]` such that
`C (algebraMap D K s) * f = H.map (algebraMap D K)`. -/
theorem exists_notMem_C_mul_eq_map_of_mem_intValued {D K : Type*} [CommRing D] [CommRing K]
    [IsDomain K] [Algebra D K] (q : Ideal D) [q.IsPrime] [Infinite (D ⧸ q)] {f : K[X]}
    (hf : f ∈ intValued D K) :
    ∃ (s : D) (H : D[X]), s ∉ q ∧ C (algebraMap D K s) * f = H.map (algebraMap D K) := by
  classical
  by_cases hker : RingHom.ker (algebraMap D K) ≤ q
  · let e := f.natDegree
    have hdom : IsDomain (D ⧸ q) := (Ideal.Quotient.isDomain_iff_prime q).mpr ‹_›
    choose a ha using fun i : Fin (e + 1) ↦
      Ideal.Quotient.mk_surjective (Infinite.natEmbedding (D ⧸ q) i.1)
    have hsub_ne : ∀ {i j : Fin (e + 1)}, i ≠ j → Ideal.Quotient.mk q (a i - a j) ≠ 0 := by
      intro i j hij h0
      rw [map_sub, sub_eq_zero, ha i, ha j] at h0
      exact hij (Fin.ext ((Infinite.natEmbedding (D ⧸ q)).injective h0))
    have haK_inj : Function.Injective (fun i : Fin (e + 1) ↦ algebraMap D K (a i)) := by
      intro i j hij
      by_contra hne
      have hmem_ker : a i - a j ∈ RingHom.ker (algebraMap D K) := by
        dsimp only at hij
        rw [RingHom.mem_ker, map_sub, hij, sub_self]
      exact hsub_ne hne (Ideal.Quotient.eq_zero_iff_mem.mpr (hker hmem_ker))
    let δ : Fin (e + 1) → D := fun i ↦ ∏ j ∈ univ.erase i, (a i - a j)
    have hδ_ne : ∀ i : Fin (e + 1), Ideal.Quotient.mk q (δ i) ≠ 0 := fun i ↦ by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hsub_ne (Finset.ne_of_mem_erase hj).symm
    let s : D := ∏ i : Fin (e + 1), δ i
    have hs_notMem : s ∉ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hδ_ne i
    rw [mem_intValued_iff] at hf
    choose y hy using fun i : Fin (e + 1) ↦ hf (a i)
    let H : D[X] :=
      ∑ i : Fin (e + 1), C (y i * ∏ k ∈ univ.erase i, δ k) * ∏ j ∈ univ.erase i, (X - C (a j))
    have hH_eval : ∀ m : Fin (e + 1), H.eval (a m) = s * y m := fun m ↦ by
      rw [← coe_evalRingHom, map_sum (evalRingHom (a m))]
      rw [Finset.sum_eq_single m]
      · simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        have hprod : δ m * ∏ k ∈ univ.erase m, δ k = s :=
          Finset.mul_prod_erase univ δ (Finset.mem_univ m)
        calc
          (y m * ∏ k ∈ univ.erase m, δ k) * ∏ j ∈ univ.erase m, (a m - a j)
              = y m * (δ m * ∏ k ∈ univ.erase m, δ k) := by dsimp [δ]; ring
          _ = s * y m := by rw [hprod, mul_comm]
      · intro i _ him
        simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        have hm_mem : m ∈ univ.erase i := Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩
        have hzero : ∏ j ∈ univ.erase i, (a m - a j) = 0 :=
          Finset.prod_eq_zero hm_mem (sub_self (a m))
        rw [hzero, mul_zero]
      · intro hm
        exact (hm (Finset.mem_univ m)).elim
    have hH_deg : H.natDegree ≤ e := by
      refine (natDegree_sum_le univ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le (univ.erase i) _).trans ?_)
      have hle := Finset.sum_le_card_nsmul (univ.erase i) (fun j ↦ (X - C (a j)).natDegree) 1
        fun j _ ↦ natDegree_X_sub_C_le (a j)
      simpa [e] using hle
    refine ⟨s, H, hs_notMem, ?_⟩
    rw [← sub_eq_zero]
    let ΔP : K[X] := C (algebraMap D K s) * f - H.map (algebraMap D K)
    have hΔ_deg : ΔP.natDegree ≤ e :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_C_mul_le _ _) (natDegree_map_le.trans hH_deg))
    let pts : Finset K := univ.image (fun i : Fin (e + 1) ↦ algebraMap D K (a i))
    have hpts_card : pts.card = e + 1 := by
      dsimp only [pts]
      rw [Finset.card_image_of_injective _ haK_inj, Finset.card_fin]
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' ΔP pts ?_ (by omega)
    intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp [ΔP]
    rw [eval_sub, eval_mul, eval_C, eval_map, eval₂_at_apply, hH_eval m, map_mul, hy m, sub_self]
  · obtain ⟨s, hs_ker, hs_not_q⟩ := Set.not_subset.mp hker
    refine ⟨s, 0, hs_not_q, ?_⟩
    rw [RingHom.mem_ker.mp hs_ker, map_zero, zero_mul, Polynomial.map_zero]

end LagrangeClearing

section InfiniteResidue

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K] [IsFractionRing D K]

/-- **Global triviality criterion**: if every maximal ideal `m` of `D` has infinite residue field
`D ⧸ m`, then `toIntValuedAlgHom D K : D[X] →ₐ[D] intValued D K` is bijective. -/
theorem toIntValuedAlgHom_bijective_of_forall_isMaximal_infinite
    (hinf : ∀ m : Ideal D, m.IsMaximal → Infinite (D ⧸ m)) :
    Function.Bijective (toIntValuedAlgHom D K) := by
  refine ⟨toIntValuedAlgHom_injective (IsFractionRing.injective D K), fun ⟨f, hf⟩ ↦ ?_⟩
  let J : Ideal D :=
    { carrier := {s : D | ∃ H : D[X], C (algebraMap D K s) * f = H.map (algebraMap D K)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ ↦
        ⟨H₁ + H₂, by rw [map_add, C_add, add_mul, h₁, h₂, Polynomial.map_add]⟩
      smul_mem' := fun c s ⟨H, h⟩ ↦
        ⟨C c * H, by rw [smul_eq_mul, map_mul, C_mul, mul_assoc, h, Polynomial.map_mul, map_C]⟩ }
  have hJ_top : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hne
    have : m.IsPrime := hm_max.isPrime
    have : Infinite (D ⧸ m) := hinf m hm_max
    obtain ⟨s, H, hs_not_m, hsH⟩ := exists_notMem_C_mul_eq_map_of_mem_intValued m hf
    exact hs_not_m (hJm ⟨H, hsH⟩)
  obtain ⟨H, hH⟩ : (1 : D) ∈ J := hJ_top.symm ▸ Submodule.mem_top
  rw [map_one, C_1, one_mul] at hH
  exact ⟨H, Subtype.ext hH.symm⟩

/-- If every maximal ideal `m` of `D` has infinite residue field `D ⧸ m`, then
`ringKrullDim (intValued D K) = ringKrullDim D[X]`. -/
theorem ringKrullDim_intValued_eq_of_forall_isMaximal_infinite
    (hinf : ∀ m : Ideal D, m.IsMaximal → Infinite (D ⧸ m)) :
    ringKrullDim (intValued D K) = ringKrullDim D[X] :=
  (ringKrullDim_eq_of_ringEquiv
    (AlgEquiv.ofBijective (toIntValuedAlgHom D K)
      (toIntValuedAlgHom_bijective_of_forall_isMaximal_infinite hinf)).toRingEquiv).symm

private lemma bijective_algebraMap_of_isField (hD : IsField D) :
    Function.Bijective (algebraMap D K) := by
  have : Nontrivial D := hD.nontrivial
  refine ⟨IsFractionRing.injective D K, fun x ↦ ?_⟩
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj D⁰ x
  obtain ⟨b, hb⟩ := hD.mul_inv_cancel (nonZeroDivisors.ne_zero s.2)
  exact ⟨a * b, by rw [map_mul, ← hx, mul_assoc, ← map_mul, hb, map_one, mul_one]⟩

/-- When `D` is a field (`IsField D`) and `IsFractionRing D K`, every polynomial in `K[X]` is
`D`-valued (`intValued D K = ⊤`). -/
theorem intValued_eq_top_of_isField (hD : IsField D) : intValued D K = ⊤ := by
  ext f
  simp only [Algebra.mem_top, iff_true, mem_intValued_iff]
  exact fun _ ↦ (bijective_algebraMap_of_isField hD).2 _

/-- When `D` is a field (`IsField D`), including finite fields, `toIntValuedAlgHom D K` is
bijective. -/
theorem toIntValuedAlgHom_bijective_of_isField (hD : IsField D) :
    Function.Bijective (toIntValuedAlgHom D K) := by
  let e : D ≃+* K := RingEquiv.ofBijective (algebraMap D K) (bijective_algebraMap_of_isField hD)
  refine ⟨toIntValuedAlgHom_injective (IsFractionRing.injective D K), fun ⟨f, _⟩ ↦
    ⟨f.map e.symm.toRingHom, Subtype.ext ?_⟩⟩
  change (f.map e.symm.toRingHom).map (e : D →+* K) = f
  rw [Polynomial.map_map,
    show (e : D →+* K).comp e.symm.toRingHom = RingHom.id K by ext x; exact e.apply_symm_apply x,
    Polynomial.map_id]

/-- When `D` is a field (`IsField D`), `ringKrullDim (intValued D K) = 1`. -/
theorem ringKrullDim_intValued_of_isField (hD : IsField D) :
    ringKrullDim (intValued D K) = 1 := by
  let e : D ≃+* K := RingEquiv.ofBijective (algebraMap D K) (bijective_algebraMap_of_isField hD)
  rw [(ringKrullDim_eq_of_ringEquiv
      (AlgEquiv.ofBijective (toIntValuedAlgHom D K)
        (toIntValuedAlgHom_bijective_of_isField hD)).toRingEquiv).symm,
    ringKrullDim_eq_of_ringEquiv (Polynomial.mapEquiv e)]
  simp

end InfiniteResidue

section InfinitePolynomial

/-- Over an infinite field `k`, the polynomial ring `k[X]` has infinite residue field at every
maximal ideal, so `toIntValuedAlgHom k[X] K` is bijective (`Int(k[X]) ≃ₐ[k[X]] k[X][Y]`). -/
theorem toIntValuedAlgHom_bijective_polynomial_of_infinite (k K : Type*) [Field k] [Infinite k]
    [Field K] [Algebra k[X] K] [IsFractionRing k[X] K] :
    Function.Bijective (toIntValuedAlgHom k[X] K) := by
  refine toIntValuedAlgHom_bijective_of_forall_isMaximal_infinite fun m hm ↦ ?_
  have : Nontrivial (k[X] ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
  exact Infinite.of_injective ((Ideal.Quotient.mk m).comp C)
    ((Ideal.Quotient.mk m).comp C).injective

/-- Over an infinite field `k` with fraction field `K` of `k[X]`,
`ringKrullDim (intValued k[X] K) = 2`. -/
theorem ringKrullDim_intValued_polynomial_of_infinite (k K : Type*) [Field k] [Infinite k]
    [Field K] [Algebra k[X] K] [IsFractionRing k[X] K] :
    ringKrullDim (intValued k[X] K) = 2 := by
  rw [(ringKrullDim_eq_of_ringEquiv
    (AlgEquiv.ofBijective (toIntValuedAlgHom k[X] K)
      (toIntValuedAlgHom_bijective_polynomial_of_infinite k K)).toRingEquiv).symm]
  rw [ringKrullDim_of_isNoetherianRing, ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  rfl

/-- Over an algebraically closed field `k`, `toIntValuedAlgHom k[X] K` is bijective. -/
theorem toIntValuedAlgHom_bijective_polynomial_of_isAlgClosed (k K : Type*) [Field k]
    [IsAlgClosed k] [Field K] [Algebra k[X] K] [IsFractionRing k[X] K] :
    Function.Bijective (toIntValuedAlgHom k[X] K) :=
  toIntValuedAlgHom_bijective_polynomial_of_infinite k K

/-- Over an algebraically closed field `k` with fraction field `K` of `k[X]`,
`ringKrullDim (intValued k[X] K) = 2`. -/
theorem ringKrullDim_intValued_polynomial_of_isAlgClosed (k K : Type*) [Field k] [IsAlgClosed k]
    [Field K] [Algebra k[X] K] [IsFractionRing k[X] K] :
    ringKrullDim (intValued k[X] K) = 2 :=
  ringKrullDim_intValued_polynomial_of_infinite k K

end InfinitePolynomial

/-! ### 3. Evaluation lower bound, prime lifting, Cahen's lower bound, and valuative upper bound -/

section EvaluationLowerBound

/-- Whenever `algebraMap R S` is injective between commutative rings, evaluation at `0` exhibits
`ringKrullDim R + 1 ≤ ringKrullDim (intValued R S)`. -/
theorem ringKrullDim_add_one_le_intValued_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R + 1 ≤ ringKrullDim (intValued R S) := by
  let ev₀ : intValued R S →+* R := (intValuedEvalAlgHom hinj 0).toRingHom
  let xX : intValued R S := ⟨X, X_mem_intValued⟩
  have hx_nzd : xX ∈ (intValued R S)⁰ := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz ↦ Subtype.ext ?_, fun z hz ↦ Subtype.ext ?_⟩
    · exact (mem_nonZeroDivisors_iff.mp X_mem_nonZeroDivisors).1 (z : S[X])
        (congrArg Subtype.val hz)
    · exact (mem_nonZeroDivisors_iff.mp X_mem_nonZeroDivisors).2 (z : S[X])
        (congrArg Subtype.val hz)
  have hx_ker : ev₀ xX = 0 := hinj <| by
    change algebraMap R S (intValuedEvalAlgHom hinj 0 xX) = algebraMap R S 0
    rw [algebraMap_intValuedEvalAlgHom, eval_X]
  exact _root_.ringKrullDim_succ_le_of_surjective ev₀ (intValuedEvalAlgHom_surjective hinj 0)
    hx_nzd hx_ker

/-- **Evaluation lower bound**: for any commutative ring `D` with fraction field `K`,
`ringKrullDim D + 1 ≤ ringKrullDim (intValued D K)`. -/
theorem ringKrullDim_add_one_le_intValued (D K : Type*) [CommRing D] [Field K]
    [Algebra D K] [IsFractionRing D K] :
    ringKrullDim D + 1 ≤ ringKrullDim (intValued D K) :=
  ringKrullDim_add_one_le_intValued_of_injective (IsFractionRing.injective D K)

end EvaluationLowerBound

section PrimeLiftingAndCahenBounds

private lemma infinite_quotient_of_lt_of_isPrime {R : Type*} [CommRing R] {q m : Ideal R}
    [q.IsPrime] [m.IsPrime] (hlt : q < m) : Infinite (R ⧸ q) := by
  by_contra hfin
  have : Finite (R ⧸ q) := not_infinite_iff_finite.mp hfin
  have : IsDomain (R ⧸ q) := (Ideal.Quotient.isDomain_iff_prime q).mpr ‹_›
  have hmax : q.IsMaximal := Ideal.Quotient.maximal_of_isField q (Finite.isField_of_domain (R ⧸ q))
  exact hlt.ne (hmax.eq_of_le (Ideal.IsPrime.ne_top ‹m.IsPrime›) hlt.le)

private lemma isPrime_map_C_of_isPrime {R : Type*} [CommRing R] (q : Ideal R) [q.IsPrime] :
    (q.map (C : R →+* R[X])).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp (Ideal.isDomain_map_C_quotient ‹_›)

private lemma comap_C_map_C_eq {R : Type*} [CommRing R] (I : Ideal R) :
    (I.map (C : R →+* R[X])).comap C = I := by
  ext a
  simp only [Ideal.mem_comap, Ideal.mem_map_C_iff, coeff_C]
  exact ⟨fun h ↦ by simpa using h 0, fun ha n ↦ by split_ifs <;> simp [ha]⟩

variable {D : Type*} (K : Type*) [CommRing D] [Field K] [Algebra D K]

/-- Given a prime ideal `q` of `D` with `Infinite (D ⧸ q)` and an ideal `P` of `D[X]`, the lifted
ideal `liftIntValuedPrime K q P` of `intValued D K` consists of all `f ∈ intValued D K` admitting
`s ∈ D \ q` and `g ∈ P` with `C (algebraMap D K s) * f = g.map (algebraMap D K)`. -/
def liftIntValuedPrime (q : Ideal D) [q.IsPrime] [Infinite (D ⧸ q)] (P : Ideal D[X]) :
    Ideal (intValued D K) where
  carrier := {f : intValued D K |
    ∃ s : D, s ∉ q ∧ ∃ g ∈ P, C (algebraMap D K s) * (f : K[X]) = g.map (algebraMap D K)}
  zero_mem' := ⟨1, q.eq_top_iff_one.not.mp (Ideal.IsPrime.ne_top ‹_›), 0, P.zero_mem, by simp⟩
  add_mem' := fun {f₁ f₂} ⟨s₁, hs₁, g₁, hg₁, h₁⟩ ⟨s₂, hs₂, g₂, hg₂, h₂⟩ ↦
    ⟨s₁ * s₂, fun hmem ↦ (Ideal.IsPrime.mem_or_mem ‹_› hmem).elim hs₁ hs₂,
      C s₂ * g₁ + C s₁ * g₂,
      P.add_mem (P.mul_mem_left (C s₂) hg₁) (P.mul_mem_left (C s₁) hg₂), by
      calc
        C (algebraMap D K (s₁ * s₂)) * ((f₁ + f₂ : intValued D K) : K[X])
            = C (algebraMap D K s₂) * (C (algebraMap D K s₁) * (f₁ : K[X])) +
              C (algebraMap D K s₁) * (C (algebraMap D K s₂) * (f₂ : K[X])) := by
          rw [Subalgebra.coe_add, map_mul, C_mul]
          ring
        _ = (C s₂ * g₁ + C s₁ * g₂).map (algebraMap D K) := by
          rw [h₁, h₂, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C]⟩
  smul_mem' := fun h {f} ⟨s₂, hs₂, g, hg, hf⟩ ↦ by
    obtain ⟨s₁, H, hs₁, hh⟩ := exists_notMem_C_mul_eq_map_of_mem_intValued q h.2
    refine ⟨s₁ * s₂, fun hmem ↦ (Ideal.IsPrime.mem_or_mem ‹_› hmem).elim hs₁ hs₂,
      H * g, P.mul_mem_left H hg, ?_⟩
    calc
      C (algebraMap D K (s₁ * s₂)) * ((h • f : intValued D K) : K[X])
          = (C (algebraMap D K s₁) * (h : K[X])) * (C (algebraMap D K s₂) * (f : K[X])) := by
        rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, C_mul]
        ring
      _ = (H * g).map (algebraMap D K) := by rw [hh, hf, Polynomial.map_mul]

/-- Carrier set equality for `Polynomial.liftIntValuedPrime`. -/
theorem liftIntValuedPrime_def (q : Ideal D) [q.IsPrime] [Infinite (D ⧸ q)] (P : Ideal D[X]) :
    (liftIntValuedPrime K q P : Set (intValued D K)) =
      {f : intValued D K |
        ∃ s : D, s ∉ q ∧ ∃ g ∈ P, C (algebraMap D K s) * (f : K[X]) = g.map (algebraMap D K)} :=
  rfl

/-- Membership criterion for `Polynomial.liftIntValuedPrime`. -/
@[simp, grind =]
theorem mem_liftIntValuedPrime_iff {q : Ideal D} [q.IsPrime] [Infinite (D ⧸ q)]
    {P : Ideal D[X]} {f : intValued D K} :
    f ∈ liftIntValuedPrime K q P ↔
      ∃ s : D, s ∉ q ∧ ∃ g ∈ P, C (algebraMap D K s) * (f : K[X]) = g.map (algebraMap D K) :=
  Iff.rfl

/-- `liftIntValuedPrime K q` is monotone with respect to ideal inclusion in `D[X]`. -/
theorem liftIntValuedPrime_mono {q : Ideal D} [q.IsPrime] [Infinite (D ⧸ q)]
    {P₁ P₂ : Ideal D[X]} (h : P₁ ≤ P₂) :
    liftIntValuedPrime K q P₁ ≤ liftIntValuedPrime K q P₂ :=
  fun _ ⟨s, hs, g, hg, hfg⟩ ↦ ⟨s, hs, g, h hg, hfg⟩

variable [IsFractionRing D K]

/-- If `P` is a prime ideal of `D[X]` with `P.comap C ≤ q` (`Infinite (D ⧸ q)`), then
`liftIntValuedPrime K q P` contracts along `toIntValuedAlgHom D K` back to `P`. -/
theorem comap_toIntValuedAlgHom_liftIntValuedPrime {q : Ideal D} [q.IsPrime] [Infinite (D ⧸ q)]
    {P : Ideal D[X]} [P.IsPrime] (hPq : P.comap C ≤ q) :
    (liftIntValuedPrime K q P).comap (toIntValuedAlgHom D K).toRingHom = P := by
  ext p
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mem_liftIntValuedPrime_iff, coe_toIntValuedAlgHom]
  refine ⟨fun ⟨s, hs, g, hg, hsp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hmap : (C s * p).map (algebraMap D K) = g.map (algebraMap D K) := by
      rw [Polynomial.map_mul, map_C, hsp]
    have hEq : C s * p = g := Polynomial.map_injective _ (IsFractionRing.injective D K) hmap
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› (hEq.symm ▸ hg) with hcP | hpP
    · exact (hs (hPq hcP)).elim
    · exact hpP
  · exact ⟨1, q.eq_top_iff_one.not.mp (Ideal.IsPrime.ne_top ‹_›), p, hp, by simp⟩

/-- If `P` is a prime ideal of `D[X]` with `P.comap C ≤ q` (`Infinite (D ⧸ q)`), then
`liftIntValuedPrime K q P` is a prime ideal of `intValued D K`. -/
theorem isPrime_liftIntValuedPrime {q : Ideal D} [q.IsPrime] [Infinite (D ⧸ q)]
    {P : Ideal D[X]} [P.IsPrime] (hPq : P.comap C ≤ q) :
    (liftIntValuedPrime K q P).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {f₁ f₂} hmul ↦ ?_⟩
  · have hcomap := congrArg (Ideal.comap (toIntValuedAlgHom D K).toRingHom) htop
    rw [comap_toIntValuedAlgHom_liftIntValuedPrime K hPq, Ideal.comap_top] at hcomap
    exact Ideal.IsPrime.ne_top ‹P.IsPrime› hcomap
  · obtain ⟨s, hs, g, hg, hsg⟩ := hmul
    obtain ⟨t₁, H₁, ht₁, hH₁⟩ := exists_notMem_C_mul_eq_map_of_mem_intValued q f₁.2
    obtain ⟨t₂, H₂, ht₂, hH₂⟩ := exists_notMem_C_mul_eq_map_of_mem_intValued q f₂.2
    have hmap : (C s * (H₁ * H₂)).map (algebraMap D K) =
        (C (t₁ * t₂) * g).map (algebraMap D K) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, map_C, ← hH₁, ← hH₂, Polynomial.map_mul,
        map_C, map_mul, C_mul, ← hsg, Subalgebra.coe_mul]
      ring
    have hEq : C s * (H₁ * H₂) = C (t₁ * t₂) * g :=
      Polynomial.map_injective _ (IsFractionRing.injective D K) hmap
    have hmemP : C s * (H₁ * H₂) ∈ P := hEq.symm ▸ P.mul_mem_left (C (t₁ * t₂)) hg
    have hH₁₂ : H₁ * H₂ ∈ P :=
      (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hmemP).resolve_left fun hcP ↦ hs (hPq hcP)
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hH₁₂ with h₁P | h₂P
    · exact .inl ⟨t₁, ht₁, H₁, h₁P, hH₁⟩
    · exact .inr ⟨t₂, ht₂, H₂, h₂P, hH₂⟩

/-- `liftIntValuedPrime K q` strictly preserves strict inclusions between prime ideals of `D[X]`
whose contractions to `D` lie in `q`. -/
theorem liftIntValuedPrime_lt_liftIntValuedPrime {q : Ideal D} [q.IsPrime] [Infinite (D ⧸ q)]
    {P₁ P₂ : Ideal D[X]} [P₁.IsPrime] [P₂.IsPrime] (hP₂ : P₂.comap C ≤ q) (hlt : P₁ < P₂) :
    liftIntValuedPrime K q P₁ < liftIntValuedPrime K q P₂ := by
  refine (liftIntValuedPrime_mono K hlt.le).lt_of_ne fun heq ↦ hlt.ne ?_
  have hP₁ : P₁.comap C ≤ q := (Ideal.comap_mono hlt.le).trans hP₂
  rw [← comap_toIntValuedAlgHom_liftIntValuedPrime K hP₁, heq,
    comap_toIntValuedAlgHom_liftIntValuedPrime K hP₂]

/-- At the extended prime `q.map C`, `liftIntValuedPrime K q (q.map C)` is strictly contained in
the evaluation-at-zero preimage `q.comap (intValuedEvalAlgHom _ 0)`. -/
theorem liftIntValuedPrime_map_C_lt_comap_eval_zero (q : Ideal D) [q.IsPrime] [Infinite (D ⧸ q)] :
    liftIntValuedPrime K q (q.map C) <
      q.comap (intValuedEvalAlgHom (IsFractionRing.injective D K) 0).toRingHom := by
  let hinj := IsFractionRing.injective D K
  let ev₀ := (intValuedEvalAlgHom hinj 0).toRingHom
  have hle : liftIntValuedPrime K q (q.map C) ≤ q.comap ev₀ := by
    rintro f ⟨s, hs, g, hg, hfg⟩
    rw [Ideal.mem_comap]
    have hev := congrArg (eval (algebraMap D K 0)) hfg
    rw [eval_mul, eval_C, ← algebraMap_intValuedEvalAlgHom hinj 0 f, ← map_mul, eval_map,
      eval₂_at_apply, ← coeff_zero_eq_eval_zero] at hev
    have hmul : s * ev₀ f = g.coeff 0 := hinj hev
    have hg0 : g.coeff 0 ∈ q := Ideal.mem_map_C_iff.mp hg 0
    exact (Ideal.IsPrime.mem_or_mem ‹q.IsPrime› (hmul.symm ▸ hg0)).resolve_left hs
  refine hle.lt_of_ne fun heq ↦ ?_
  let xX : intValued D K := toIntValuedAlgHom D K X
  have hx_mem : xX ∈ q.comap ev₀ := by
    change intValuedEvalAlgHom hinj 0 (toIntValuedAlgHom D K X) ∈ q
    rw [intValuedEvalAlgHom_toIntValuedAlgHom, eval_X]
    exact q.zero_mem
  have : (q.map (C : D →+* D[X])).IsPrime := isPrime_map_C_of_isPrime q
  have hX_map : (X : D[X]) ∈ q.map C := by
    rw [← comap_toIntValuedAlgHom_liftIntValuedPrime K (comap_C_map_C_eq q).le]
    change xX ∈ liftIntValuedPrime K q (q.map C)
    rwa [heq]
  have h1 : (1 : D) ∈ q := by simpa using Ideal.mem_map_C_iff.mp hX_map 1
  exact Ideal.IsPrime.ne_top ‹q.IsPrime› (q.eq_top_iff_one.mpr h1)

end PrimeLiftingAndCahenBounds

section MainDimensionBounds

variable (D K : Type*) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

/-- **Cahen's universal lower bound**: for every integral domain `D` with fraction field `K`,
`ringKrullDim D[X] ≤ ringKrullDim (intValued D K) + 1`. -/
theorem ringKrullDim_le_ringKrullDim_intValued_add_one :
    ringKrullDim D[X] ≤ ringKrullDim (intValued D K) + 1 := by
  classical
  refine iSup_le fun s ↦ ?_
  let m := s.length
  by_cases hm1 : m ≤ 1
  · calc
      (m : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := by exact_mod_cast hm1
      _ = 0 + 1 := rfl
      _ ≤ ringKrullDim (intValued D K) + 1 :=
        add_le_add ringKrullDim_nonneg_of_nontrivial le_rfl
  · have hm2 : 2 ≤ m := by omega
    suffices hsub : ((m - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (intValued D K) by
      calc
        (m : WithBot ℕ∞) = (((m - 1) + 1 : ℕ) : WithBot ℕ∞) := by congr 1; omega
        _ = ((m - 1 : ℕ) : WithBot ℕ∞) + 1 := by norm_cast
        _ ≤ ringKrullDim (intValued D K) + 1 := add_le_add hsub le_rfl
    let P : Fin (m + 1) → Ideal D[X] := fun i ↦ (s i).asIdeal
    have hP_prime : ∀ i, (P i).IsPrime := fun i ↦ (s i).isPrime
    let p : Fin (m + 1) → Ideal D := fun i ↦ (P i).comap C
    have hp_prime : ∀ i, (p i).IsPrime := fun i ↦ Ideal.IsPrime.comap C
    have hp_mono : Monotone p := fun _ _ hle ↦ Ideal.comap_mono (s.monotone hle)
    let iPenult : Fin (m + 1) := ⟨m - 1, by omega⟩
    let iLast : Fin (m + 1) := Fin.last m
    rcases (hp_mono (Fin.le_last iPenult)).eq_or_lt with hEqLast | hLtLast
    · let S_eq : Finset (Fin (m - 1)) :=
        univ.filter (fun i : Fin (m - 1) ↦ p ⟨i.1, by omega⟩ = p ⟨i.1 + 1, by omega⟩)
      by_cases hS : S_eq.Nonempty
      · let k : Fin (m - 1) := S_eq.max' hS
        have hk_eq : p ⟨k.1, by omega⟩ = p ⟨k.1 + 1, by omega⟩ :=
          (Finset.mem_filter.mp (Finset.max'_mem S_eq hS)).2
        have hk_lt : k.1 < m - 2 := by
          by_contra hk_ge
          have hk_top : k.1 = m - 2 := by omega
          have h12 : s ⟨m - 2, by omega⟩ < s iPenult :=
            s.strictMono (show (⟨m - 2, by omega⟩ : Fin (m + 1)) < iPenult by
              simp [iPenult, Fin.lt_def]; omega)
          have h23 : s iPenult < s iLast :=
            s.strictMono (show iPenult < iLast by simp [iPenult, iLast, Fin.lt_def]; omega)
          have hlt_comap : p ⟨m - 2, by omega⟩ < p iPenult :=
            ValuationRing.comap_C_lt_of_lt_of_lt_of_comap_C_eq h12 h23 hEqLast
          have heq_comap : p ⟨m - 2, by omega⟩ = p iPenult := by
            have h1 : (⟨k.1, by omega⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
              Fin.ext hk_top
            have h2 : (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) = iPenult :=
              Fin.ext (by simp [iPenult]; omega)
            rwa [h1, h2] at hk_eq
          exact hlt_comap.ne heq_comap
        have hp_lt_above : ∀ j : ℕ, k.1 + 1 ≤ j → (hjm : j < m - 1) →
            p ⟨j, by omega⟩ < p ⟨j + 1, by omega⟩ := by
          intro j hjk hjm
          let jFin : Fin (m - 1) := ⟨j, hjm⟩
          have hj_notMem : jFin ∉ S_eq := fun hj ↦
            not_le_of_gt (show k < jFin by simp [jFin, Fin.lt_def]; omega)
              (Finset.le_max' S_eq jFin hj)
          have hne : p ⟨j, by omega⟩ ≠ p ⟨j + 1, by omega⟩ := by
            simpa [S_eq, jFin] using hj_notMem
          exact (hp_mono (by simp [Fin.le_def])).lt_of_ne hne
        let q : Ideal D := p ⟨k.1, by omega⟩
        have hq_prime : q.IsPrime := hp_prime _
        have hq_lt : q < p ⟨k.1 + 2, by omega⟩ :=
          hk_eq.trans_lt (hp_lt_above (k.1 + 1) le_rfl (by omega))
        have : Infinite (D ⧸ q) := infinite_quotient_of_lt_of_isPrime hq_lt
        have hPk_map : P ⟨k.1, by omega⟩ = q.map C :=
          ValuationRing.eq_map_C_comap_of_lt_of_comap_C_eq
            (s.strictMono (show (⟨k.1, by omega⟩ : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩ by
              simp [Fin.lt_def])) hk_eq
        let hinj := IsFractionRing.injective D K
        let ev₀ := (intValuedEvalAlgHom hinj 0).toRingHom
        have hev_strict : StrictMono (PrimeSpectrum.comap ev₀) := fun q₁ q₂ hlt ↦
          (Ideal.comap_mono hlt.le).lt_of_ne fun heq ↦ hlt.ne <| PrimeSpectrum.ext <| by
            rw [← Ideal.map_comap_of_surjective ev₀ (intValuedEvalAlgHom_surjective hinj 0)
                q₁.asIdeal, heq,
              Ideal.map_comap_of_surjective ev₀ (intValuedEvalAlgHom_surjective hinj 0) q₂.asIdeal]
        let tFun : Fin m → PrimeSpectrum (intValued D K) := fun idx ↦
          if hle : idx.1 ≤ k.1 then
            ⟨liftIntValuedPrime K q (P ⟨idx.1, by omega⟩),
              isPrime_liftIntValuedPrime K
                (hp_mono (show (⟨idx.1, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ by
                  simp [Fin.le_def, hle]))⟩
          else
            PrimeSpectrum.comap ev₀ ⟨p ⟨idx.1, by omega⟩, hp_prime _⟩
        let t : LTSeries (PrimeSpectrum (intValued D K)) :=
          { length := m - 1
            toFun := fun idx ↦ tFun ⟨idx.1, by omega⟩
            step := fun r ↦ by
              rcases lt_trichotomy r.1 k.1 with hlt_rk | heq_rk | hgt_rk
              · have h1 : r.1 ≤ k.1 := hlt_rk.le
                have h2 : r.1 + 1 ≤ k.1 := hlt_rk
                dsimp [tFun]
                rw [dite_eq_left h1, dite_eq_left h2]
                change liftIntValuedPrime K q (P ⟨r.1, by omega⟩) <
                  liftIntValuedPrime K q (P ⟨r.1 + 1, by omega⟩)
                refine liftIntValuedPrime_lt_liftIntValuedPrime K
                  (hp_mono (show (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ by
                    simp [Fin.le_def, h2])) ?_
                exact s.strictMono (show (⟨r.1, by omega⟩ : Fin (m + 1)) < ⟨r.1 + 1, by omega⟩ by
                  simp [Fin.lt_def])
              · have h1 : r.1 ≤ k.1 := heq_rk.le
                have h2 : ¬ r.1 + 1 ≤ k.1 := by omega
                dsimp [tFun]
                rw [dite_eq_left h1, dite_eq_right h2]
                change liftIntValuedPrime K q (P ⟨r.1, by omega⟩) <
                  (p ⟨r.1 + 1, by omega⟩).comap ev₀
                have hPr : P ⟨r.1, by omega⟩ = q.map C := by
                  have hidx : (⟨r.1, by omega⟩ : Fin (m + 1)) = ⟨k.1, by omega⟩ := Fin.ext heq_rk
                  rw [hidx, hPk_map]
                have hpr1 : p ⟨r.1 + 1, by omega⟩ = q := by
                  have hidx : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k.1 + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx, ← hk_eq]
                rw [hPr, hpr1]
                exact liftIntValuedPrime_map_C_lt_comap_eval_zero K q
              · have h1 : ¬ r.1 ≤ k.1 := by omega
                have h2 : ¬ r.1 + 1 ≤ k.1 := by omega
                dsimp [tFun]
                rw [dite_eq_right h1, dite_eq_right h2]
                exact hev_strict (hp_lt_above r.1 hgt_rk r.2) }
        exact Order.LTSeries.length_le_krullDim t
      · have hS_empty : S_eq = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        let tD : LTSeries (PrimeSpectrum D) :=
          { length := m - 1
            toFun := fun idx ↦ ⟨p ⟨idx.1, by omega⟩, hp_prime _⟩
            step := fun i ↦ by
              have hi_notMem : i ∉ S_eq := by simp [hS_empty]
              have hne : p ⟨i.1, by omega⟩ ≠ p ⟨i.1 + 1, by omega⟩ := by
                simpa [S_eq] using hi_notMem
              exact (hp_mono (by simp [Fin.le_def])).lt_of_ne hne }
        have hle_D : ((m - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim D :=
          Order.LTSeries.length_le_krullDim tD
        have hD_add : ringKrullDim D ≤ ringKrullDim D + 1 := by
          obtain ⟨dD, hdD⟩ := WithBot.ne_bot_iff_exists.mp
            ((Order.krullDim_ne_bot_iff (α := PrimeSpectrum D)).mpr inferInstance)
          rw [ringKrullDim, ← hdD, ← WithBot.coe_one, ← WithBot.coe_add]
          exact WithBot.coe_le_coe.mpr le_self_add
        exact hle_D.trans (hD_add.trans (ringKrullDim_add_one_le_intValued D K))
    · have : Infinite (D ⧸ p iPenult) := infinite_quotient_of_lt_of_isPrime hLtLast
      let t : LTSeries (PrimeSpectrum (intValued D K)) :=
        { length := m - 1
          toFun := fun j ↦
            ⟨liftIntValuedPrime K (p iPenult) (P ⟨j.1, by omega⟩),
              isPrime_liftIntValuedPrime K
                (hp_mono (show (⟨j.1, by omega⟩ : Fin (m + 1)) ≤ iPenult by
                  simp [iPenult, Fin.le_def]; omega))⟩
          step := fun j ↦ by
            change liftIntValuedPrime K (p iPenult) (P ⟨j.1, by omega⟩) <
              liftIntValuedPrime K (p iPenult) (P ⟨j.1 + 1, by omega⟩)
            refine liftIntValuedPrime_lt_liftIntValuedPrime K
              (hp_mono (show (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) ≤ iPenult by
                simp [iPenult, Fin.le_def])) ?_
            exact s.strictMono (show (⟨j.1, by omega⟩ : Fin (m + 1)) < ⟨j.1 + 1, by omega⟩ by
              simp [Fin.lt_def]) }
      exact Order.LTSeries.length_le_krullDim t

/-- Finite-dimension form of Cahen's universal lower bound: if `ringKrullDim D[X] = (m : ℕ)` for an
integral domain `D` with fraction field `K`, then
`((m - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (intValued D K)`. -/
theorem sub_one_le_ringKrullDim_intValued_of_eq_natCast {m : ℕ}
    (h : ringKrullDim D[X] = m) :
    ((m - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (intValued D K) := by
  rcases m with _ | n
  · exact ringKrullDim_nonneg_of_nontrivial
  · have hcahen := ringKrullDim_le_ringKrullDim_intValued_add_one D K
    rw [h] at hcahen
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
      ((Order.krullDim_ne_bot_iff (α := PrimeSpectrum (intValued D K))).mpr inferInstance)
    rw [ringKrullDim, ← hd] at hcahen ⊢
    rw [← WithBot.coe_one, ← WithBot.coe_add] at hcahen
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ d + 1 := WithBot.coe_le_coe.mp hcahen
    refine WithBot.coe_le_coe.mpr ?_
    by_cases htop : d = ⊤
    · simp [htop]
    · lift d to ℕ using htop
      norm_cast at hle ⊢
      omega

/-- **Valuative overring bound**: for every integral domain `D` with fraction field `K`,
`Ring.valuativeDim (intValued D K) ≤ Ring.valuativeDim D + 1`. -/
theorem valuativeDim_intValued_le_valuativeDim_add_one :
    Ring.valuativeDim (intValued D K) ≤ Ring.valuativeDim D + 1 := by
  let _ : Algebra D[X] (intValued D K) := (toIntValuedAlgHom D K).toRingHom.toAlgebra
  let _ : Algebra D[X] (RatFunc K) :=
    ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap D K))).toAlgebra
  have _ : IsScalarTower D[X] (intValued D K) (RatFunc K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsFractionRing D[X] (RatFunc K) := isFractionRing_polynomial_ratFunc D K
  have _ : IsFractionRing (intValued D K) (RatFunc K) := isFractionRing_intValued D K
  calc
    Ring.valuativeDim (intValued D K)
        ≤ Ring.valuativeDim D[X] :=
          Ring.valuativeDim_le_of_isFractionRing D[X] (intValued D K) (RatFunc K)
    _ = Ring.valuativeDim D + 1 := Polynomial.valuativeDim_eq D

/-- **Classical valuative upper bound**: for every integral domain `D` with fraction field `K`,
`ringKrullDim (intValued D K) ≤ Ring.valuativeDim D + 1`. -/
theorem ringKrullDim_intValued_le_valuativeDim_add_one :
    ringKrullDim (intValued D K) ≤ Ring.valuativeDim D + 1 :=
  (Ring.ringKrullDim_le_valuativeDim (intValued D K)).trans
    (valuativeDim_intValued_le_valuativeDim_add_one D K)

/-- Whenever `D` is a Jaffard domain (`Ring.valuativeDim D = ringKrullDim D`), the Krull dimension
of `intValued D K` equals `ringKrullDim D + 1`. -/
theorem ringKrullDim_intValued_eq_of_valuativeDim_eq
    (h : Ring.valuativeDim D = ringKrullDim D) :
    ringKrullDim (intValued D K) = ringKrullDim D + 1 :=
  le_antisymm (h ▸ ringKrullDim_intValued_le_valuativeDim_add_one D K)
    (ringKrullDim_add_one_le_intValued D K)

end MainDimensionBounds

section Benchmarks

/-- Over any valuation domain `V` with fraction field `K`,
`ringKrullDim (intValued V K) = ringKrullDim V + 1`. -/
theorem ringKrullDim_intValued_of_valuationRing (V K : Type*) [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] :
    ringKrullDim (intValued V K) = ringKrullDim V + 1 :=
  ringKrullDim_intValued_eq_of_valuativeDim_eq V K (ValuationRing.valuativeDim_eq_ringKrullDim V)

/-- The Krull dimension of the classical ring `intValuedInt = intValued ℤ ℚ` of integer-valued
polynomials over `ℤ` equals `2`. -/
@[simp]
theorem ringKrullDim_intValued_int : ringKrullDim intValuedInt = 2 := by
  have hZ : Ring.valuativeDim ℤ = ringKrullDim ℤ := by
    rw [Ring.valuativeDim_int, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rw [show ringKrullDim intValuedInt = ringKrullDim (intValued ℤ ℚ) from rfl,
    ringKrullDim_intValued_eq_of_valuativeDim_eq ℤ ℚ hZ,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rfl

end Benchmarks

end Polynomial
