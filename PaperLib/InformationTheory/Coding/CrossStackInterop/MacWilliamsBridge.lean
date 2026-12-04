module

public import PaperLib.InformationTheory.Coding.AdditiveMacWilliams
public import PaperLib.InformationTheory.Coding.ClassicalBounds.LinearMacWilliams
public import Mathlib.FieldTheory.Finite.Trace
public import TauCeti.InformationTheory.Coding.Additive.Cardinality
public import TauCeti.InformationTheory.Coding.Additive.Duality
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
public import TauCeti.InformationTheory.Coding.Hamming
public import TauCeti.InformationTheory.Coding.MacWilliams.Basic
public import TauCeti.InformationTheory.Coding.MacWilliams.Normalized
public import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard

/-!
# Cross-Stack Bridge: Linear Codes, Trace-Orthogonal Additive Duals, and MacWilliams Identities

This module bridges the linear-code stack (`TauCeti.LinearCode`, `Submodule.euclideanDual`,
`TauCeti.puncture`, `TauCeti.shorten`, `TauCeti.toHammingCode`,
`InformationTheory.CodingBounds.weightEnumerator`, and
`InformationTheory.CodingBounds.macwilliams_identity`) with the additive-code and finite
bilinear module stack (`TauCeti.AdditiveCode`, `TauCeti.FiniteBilinearModule`,
`TauCeti.AdditiveCode.kerPunctureEquivShorten`, and
`TauCeti.FiniteBilinearModule.IsNondegenerate.natCard_mul_weightEnumerator_orthogonalComplement`):

1. **Carrier, cardinality, weight-enumerator, and Hamming-space bridge**:
   `linearCodeToAdditiveCode` sends `C : TauCeti.LinearCode R ι` to its underlying
   `TauCeti.AdditiveCode R ι`, preserving membership, cardinality, weight distribution,
   bivariate/univariate weight enumerators, and minimum distance via `TauCeti.toHammingCode`.
2. **Trace-orthogonal additive dual vs. Euclidean linear dual**:
   `finiteFieldTraceBilinearModule F` equips any finite field `F` with the symmetric pairing
   `(x, y) ↦ ZMod.toRatAddCircle (ringChar F) (Algebra.trace (ZMod (ringChar F)) F (x * y))`.
   We prove nondegeneracy (`isNondegenerate_finiteFieldTraceBilinearModule`), agreement with
   `TauCeti.FiniteBilinearModule.zmodStandard p` on `ZMod p`, and exact agreement of the
   trace-orthogonal additive dual with the standard dot-product Euclidean dual
   (`dualCode_agrees_with_additiveDual`).
3. **Puncture–shorten duality and kernel-shorten isomorphism**:
   `punctureShorten_dual_commute_bridge` and `kerPunctureEquivShortenEuclideanDual` connect
   `(puncture C s)⊥ = shorten C⊥ s` and `(shorten C s)⊥ = puncture C⊥ s` across both linear and
   additive formulations together with `TauCeti.AdditiveCode.kerPunctureEquivShorten`.
4. **Four-way MacWilliams unification and Pless power-moment identities**:
   `macWilliams_homogeneous_equiv_normalized` unifies the integral bivariate polynomial,
   evaluated homogeneous bivariate, evaluated univariate, and trace-orthogonal additive
   MacWilliams transforms, and `plessPowerMoment_first_three_identities` derives the first three
   Pless power-moment identities ($r = 0, 1, 2$).

## Main declarations

All public declarations live in `namespace InformationTheory.CodingInterop`:

* `linearCodeToAdditiveCode`
* `finiteFieldTraceBilinearModule`
* `isNondegenerate_finiteFieldTraceBilinearModule`
* `dualCode_agrees_with_additiveDual`
* `punctureShorten_dual_commute_bridge`
* `kerPunctureEquivShortenEuclideanDual`
* `univariateWeightEnumerator`
* `macWilliams_homogeneous_equiv_normalized`
* `plessPowerMoment_zero`, `plessPowerMoment_one`, `plessPowerMoment_two`
* `plessPowerMoment_first_two_identities`, `plessPowerMoment_first_three_identities`
-/

public section

namespace InformationTheory.CodingInterop

open Finset MvPolynomial TauCeti

/-! ### Carrier, Metric, and Weight-Enumerator Bridge -/

section CarrierBridge

/-- View a linear code `C : TauCeti.LinearCode R ι` over a ring `R` as a `TauCeti` additive
code `TauCeti.AdditiveCode R ι` by forgetting scalar multiplication. -/
@[expose] def linearCodeToAdditiveCode {R ι : Type*} [Ring R]
    (C : TauCeti.LinearCode R ι) : TauCeti.AdditiveCode R ι :=
  C.toAddSubgroup

/-- Membership in `linearCodeToAdditiveCode C` coincides with membership in `C`. -/
@[simp, grind =]
theorem mem_linearCodeToAdditiveCode {R ι : Type*} [Ring R]
    {C : TauCeti.LinearCode R ι} {x : ι → R} :
    x ∈ linearCodeToAdditiveCode C ↔ x ∈ C :=
  Iff.rfl

/-- The underlying set of `linearCodeToAdditiveCode C` equals the carrier set of `C`. -/
@[simp, grind =]
theorem coe_linearCodeToAdditiveCode {R ι : Type*} [Ring R]
    (C : TauCeti.LinearCode R ι) :
    ((linearCodeToAdditiveCode C : AddSubgroup (ι → R)) : Set (ι → R)) =
      (C : Set (ι → R)) :=
  rfl

/-- `linearCodeToAdditiveCode` preserves `Nat.card`. -/
@[simp]
theorem natCard_linearCodeToAdditiveCode {R ι : Type*} [Ring R]
    (C : TauCeti.LinearCode R ι) :
    Nat.card (linearCodeToAdditiveCode C) = Nat.card C :=
  rfl

/-- The cardinality of `InformationTheory.CodingBounds.linearCodeFinset C` equals `Nat.card` of
`linearCodeToAdditiveCode C`. -/
theorem linearCodeFinset_card_eq_natCard_additiveCode {ι 𝔽 : Type*} [Fintype ι] [Ring 𝔽]
    [Fintype 𝔽] (C : TauCeti.LinearCode 𝔽 ι) :
    (InformationTheory.CodingBounds.linearCodeFinset C).card =
      Nat.card (linearCodeToAdditiveCode C) :=
  InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard C

/-- `linearCodeToAdditiveCode` preserves the Hamming weight distribution. -/
@[simp]
theorem weightDistribution_linearCodeToAdditiveCode {R ι : Type*} [Fintype ι]
    [Ring R] [DecidableEq R] (C : TauCeti.LinearCode R ι) (w : ℕ) :
    ((linearCodeToAdditiveCode C : AddSubgroup (ι → R)) : Set (ι → R)).weightDistribution
        w =
      (C : Set (ι → R)).weightDistribution w :=
  rfl

/-- `linearCodeToAdditiveCode` preserves the integral bivariate weight enumerator. -/
@[simp]
theorem weightEnumerator_linearCodeToAdditiveCode {R ι : Type*} [Fintype ι]
    [Ring R] [DecidableEq R] (C : TauCeti.LinearCode R ι) :
    ((linearCodeToAdditiveCode C : AddSubgroup (ι → R)) : Set (ι → R)).weightEnumerator =
      (C : Set (ι → R)).weightEnumerator :=
  rfl

/-- `linearCodeToAdditiveCode` preserves the univariate weight polynomial. -/
@[simp]
theorem weightPolynomial_linearCodeToAdditiveCode {R ι : Type*} [Fintype ι]
    [Ring R] [DecidableEq R] (C : TauCeti.LinearCode R ι) :
    ((linearCodeToAdditiveCode C : AddSubgroup (ι → R)) : Set (ι → R)).weightPolynomial =
      (C : Set (ι → R)).weightPolynomial :=
  rfl

/-- The minimum Hamming distance of a linear code `C` agrees with the minimum separation `infsep`
of its `TauCeti.toHammingCode` image. -/
theorem hammingMinDist_linearCode_eq_infsep_toHammingCode {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    (Set.hammingMinDist (C : Set (ι → F)) : ℝ) =
      (TauCeti.toHammingCode C : Set (Hamming (fun _ : ι ↦ F))).infsep :=
  TauCeti.hammingMinDist_eq_infsep_toHammingCode C

end CarrierBridge

/-! ### Trace-Orthogonal Additive Dual vs. Euclidean Linear Dual -/

section TraceDualBridge

/-- **Canonical finite-field trace bilinear module**: equips a finite field `F` with the
symmetric biadditive pairing `(x, y) ↦ ZMod.toRatAddCircle (ringChar F) (Tr_{F/𝔽_p}(x * y))`.
Defined as `abbrev` so its carrier reduces definitionally to `F`. -/
noncomputable abbrev finiteFieldTraceBilinearModule (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] : TauCeti.FiniteBilinearModule where
  carrier := F
  pairing :=
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    LinearMap.toAddMonoidHom'.comp
      ((LinearMap.mul ℤ F).compr₂
        ((ZMod.toRatAddCircle (ringChar F)).toIntLinearMap.comp
          ((Algebra.trace (ZMod (ringChar F)) F).restrictScalars ℤ))).toAddMonoidHom
  pairing_comm x y := by
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    change ZMod.toRatAddCircle (ringChar F) (Algebra.trace (ZMod (ringChar F)) F (x * y)) =
      ZMod.toRatAddCircle (ringChar F) (Algebra.trace (ZMod (ringChar F)) F (y * x))
    rw [mul_comm]

/-- Evaluating the pairing of `finiteFieldTraceBilinearModule F` on `x, y : F`. -/
@[simp]
theorem finiteFieldTraceBilinearModule_pairing (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] (x y : F) :
    (finiteFieldTraceBilinearModule F).pairing x y =
      have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
      ZMod.toRatAddCircle (ringChar F) (Algebra.trace (ZMod (ringChar F)) F (x * y)) :=
  rfl

/-- Two elements `x, y : F` are trace-orthogonal in `finiteFieldTraceBilinearModule F` iff
`Tr_{F/𝔽_p}(x * y) = 0`. -/
@[simp]
theorem finiteFieldTraceBilinearModule_pairing_eq_zero_iff (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] (x y : F) :
    (finiteFieldTraceBilinearModule F).pairing x y = 0 ↔
      Algebra.trace (ZMod (ringChar F)) F (x * y) = 0 := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  rw [finiteFieldTraceBilinearModule_pairing, ZMod.toRatAddCircle_eq_zero]

/-- The trace bilinear module `finiteFieldTraceBilinearModule F` of any finite field `F` is
nondegenerate. -/
theorem isNondegenerate_finiteFieldTraceBilinearModule (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] :
    (finiteFieldTraceBilinearModule F).IsNondegenerate := by
  refine (finiteFieldTraceBilinearModule F).isNondegenerate_of_injective fun (x y : F) hxy ↦ ?_
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hne
  have hpair : (finiteFieldTraceBilinearModule F).pairing (x - y) b = 0 := by
    rw [sub_eq_add_neg, (finiteFieldTraceBilinearModule F).pairing_add_left,
      (finiteFieldTraceBilinearModule F).pairing_neg_left,
      DFunLike.congr_fun hxy b, add_neg_cancel]
  exact hb ((finiteFieldTraceBilinearModule_pairing_eq_zero_iff F (x - y) b).mp hpair)

/-- Canonical `Algebra (ZMod (ringChar (ZMod p))) (ZMod p)` instance obtained via
`ZMod.ringChar_zmod_n p`. -/
@[instance_reducible]
def zmodRingCharAlgebra (p : ℕ) [Fact (Nat.Prime p)] :
    Algebra (ZMod (ringChar (ZMod p))) (ZMod p) := by
  rw [ZMod.ringChar_zmod_n]
  infer_instance

/-- Over a prime field `ZMod p`, `finiteFieldTraceBilinearModule (ZMod p)` coincides with
`TauCeti.FiniteBilinearModule.zmodStandard p`. -/
theorem zmodTraceBilinearModule_eq_zmodStandard (p : ℕ) [Fact (Nat.Prime p)] :
    let _ := zmodRingCharAlgebra p
    finiteFieldTraceBilinearModule (ZMod p) = TauCeti.FiniteBilinearModule.zmodStandard p := by
  let _ := zmodRingCharAlgebra p
  have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hprime_rc : Fact (ringChar (ZMod p)).Prime := ⟨by rw [hchar]; exact Fact.out⟩
  have hfinrank : Module.finrank (ZMod (ringChar (ZMod p))) (ZMod p) = 1 := by
    let e : ZMod (ringChar (ZMod p)) ≃ₗ[ZMod (ringChar (ZMod p))] ZMod p :=
      LinearEquiv.ofBijective (Algebra.linearMap (ZMod (ringChar (ZMod p))) (ZMod p))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨RingHom.injective _, by simp [hchar]⟩)
    rw [← e.finrank_eq, Module.finrank_self]
  have hpair : ∀ x y : ZMod p,
      (finiteFieldTraceBilinearModule (ZMod p)).pairing x y =
        (TauCeti.FiniteBilinearModule.zmodStandard p).pairing x y := by
    intro x y
    change ZMod.toRatAddCircle (ringChar (ZMod p))
        (Algebra.trace (ZMod (ringChar (ZMod p))) (ZMod p) (x * y)) =
      ZMod.toRatAddCircle p (x * y)
    have hlmul : Algebra.lmul (ZMod (ringChar (ZMod p))) (ZMod p) 1 = LinearMap.id := by
      ext v
      simp
    have hxy : x * y = (x * y).val • (1 : ZMod p) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have htr : Algebra.trace (ZMod (ringChar (ZMod p))) (ZMod p) (x * y) =
        ((x * y).val : ZMod (ringChar (ZMod p))) := by
      conv_lhs => rw [hxy]
      rw [map_nsmul, Algebra.trace_apply, hlmul, LinearMap.trace_id,
        hfinrank, Nat.cast_one, nsmul_eq_mul, mul_one]
    rw [htr]
    conv_rhs => rw [← ZMod.natCast_zmod_val (x * y)]
    generalize (x * y).val = k
    rw [ZMod.toRatAddCircle_natCast, ZMod.toRatAddCircle_natCast, hchar]
  have hfin : (finiteFieldTraceBilinearModule (ZMod p)).finite =
      (TauCeti.FiniteBilinearModule.zmodStandard p).finite := Subsingleton.elim _ _
  have hpair_eq : (finiteFieldTraceBilinearModule (ZMod p)).pairing =
      (TauCeti.FiniteBilinearModule.zmodStandard p).pairing :=
    AddMonoidHom.ext fun x ↦ AddMonoidHom.ext fun y ↦ hpair x y
  change TauCeti.FiniteBilinearModule.mk (ZMod p)
      (finite := (finiteFieldTraceBilinearModule (ZMod p)).finite)
      (finiteFieldTraceBilinearModule (ZMod p)).pairing
      (finiteFieldTraceBilinearModule (ZMod p)).pairing_comm =
    TauCeti.FiniteBilinearModule.mk (ZMod p)
      (finite := (TauCeti.FiniteBilinearModule.zmodStandard p).finite)
      (TauCeti.FiniteBilinearModule.zmodStandard p).pairing
      (TauCeti.FiniteBilinearModule.zmodStandard p).pairing_comm
  congr 1

/-- **Trace-orthogonal additive dual agrees with Euclidean linear dual**: for any linear code
`C : TauCeti.LinearCode F ι` over a finite field `F`, the orthogonal complement of
`linearCodeToAdditiveCode C` under `(finiteFieldTraceBilinearModule F).coordinatePower ι`
equals `linearCodeToAdditiveCode (Submodule.euclideanDual C)`. -/
theorem dualCode_agrees_with_additiveDual {F ι : Type*} [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    ((finiteFieldTraceBilinearModule F).coordinatePower ι).orthogonalComplement
        (linearCodeToAdditiveCode C) =
      linearCodeToAdditiveCode (Submodule.euclideanDual C) := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  ext (y : ι → F)
  rw [TauCeti.FiniteBilinearModule.mem_orthogonalComplement_iff,
    mem_linearCodeToAdditiveCode, Submodule.mem_euclideanDual']
  have hsum_eq (x : ι → F) :
      ((finiteFieldTraceBilinearModule F).coordinatePower ι).pairing y x =
        ZMod.toRatAddCircle (ringChar F)
          (Algebra.trace (ZMod (ringChar F)) F (y ⬝ᵥ x)) := by
    rw [TauCeti.FiniteBilinearModule.coordinatePower_pairing]
    simp only [dotProduct, map_sum]
    rfl
  simp_rw [hsum_eq, ZMod.toRatAddCircle_eq_zero]
  constructor
  · intro h x hx
    by_contra hne
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hne
    have hbx : b • x ∈ C := C.smul_mem b hx
    have htr := h (b • x) hbx
    have hdot : y ⬝ᵥ (b • x) = (y ⬝ᵥ x) * b := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot] at htr
    exact hb htr
  · intro h x hx
    rw [h x hx, map_zero]

/-- Elementwise equivalence between membership in the trace-orthogonal additive dual and
membership in `Submodule.euclideanDual C`. -/
@[simp]
theorem mem_additiveDual_linearCode_iff_mem_euclideanDual {F ι : Type*} [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] [Fintype ι] (C : TauCeti.LinearCode F ι) (y : ι → F) :
    y ∈ ((finiteFieldTraceBilinearModule F).coordinatePower ι).orthogonalComplement
        (linearCodeToAdditiveCode C) ↔
      y ∈ Submodule.euclideanDual C := by
  rw [dualCode_agrees_with_additiveDual, mem_linearCodeToAdditiveCode]

end TraceDualBridge

/-! ### Puncture–Shorten Duality and Kernel-Shorten Isomorphism Bridge -/

section PunctureShortenBridge

/-- Puncturing a linear code commutes with `linearCodeToAdditiveCode`. -/
@[simp]
theorem puncture_linearCodeToAdditiveCode {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (s : Set ι) :
    linearCodeToAdditiveCode (TauCeti.puncture C s) =
      TauCeti.AdditiveCode.puncture (linearCodeToAdditiveCode C) s :=
  TauCeti.LinearCode.puncture_toAddSubgroup C s

/-- Shortening a linear code commutes with `linearCodeToAdditiveCode`. -/
@[simp]
theorem shorten_linearCodeToAdditiveCode {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (s : Set ι) :
    linearCodeToAdditiveCode (TauCeti.shorten C s) =
      TauCeti.AdditiveCode.shorten (linearCodeToAdditiveCode C) s :=
  TauCeti.LinearCode.shorten_toAddSubgroup C s

/-- **Puncture–shorten duality bridge**: connects `(puncture C s)⊥ = shorten C⊥ s` and
`(shorten C s)⊥ = puncture C⊥ s` in `TauCeti.LinearCode` with their trace-orthogonal
counterparts in `TauCeti.AdditiveCode`. -/
theorem punctureShorten_dual_commute_bridge {F ι : Type*} [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] [Fintype ι] (C : TauCeti.LinearCode F ι)
    (s : Set ι) [Fintype s] :
    ((TauCeti.puncture C s).euclideanDual = TauCeti.shorten C.euclideanDual s) ∧
    ((TauCeti.shorten C s).euclideanDual = TauCeti.puncture C.euclideanDual s) ∧
    (((finiteFieldTraceBilinearModule F).coordinatePower s).orthogonalComplement
        (TauCeti.AdditiveCode.puncture (linearCodeToAdditiveCode C) s) =
      linearCodeToAdditiveCode (TauCeti.puncture C s).euclideanDual) ∧
    (((finiteFieldTraceBilinearModule F).coordinatePower s).orthogonalComplement
        (TauCeti.AdditiveCode.shorten (linearCodeToAdditiveCode C) s) =
      linearCodeToAdditiveCode (TauCeti.shorten C s).euclideanDual) := by
  refine ⟨TauCeti.euclideanDual_puncture s C, TauCeti.euclideanDual_shorten s C, ?_, ?_⟩
  · rw [← puncture_linearCodeToAdditiveCode, dualCode_agrees_with_additiveDual]
  · rw [← shorten_linearCodeToAdditiveCode, dualCode_agrees_with_additiveDual]

/-- Additive isomorphism `(punctureHom C⊥ sᶜ).ker ≃+ (puncture C s)⊥` combining
`TauCeti.AdditiveCode.kerPunctureEquivShorten` with puncture–shorten duality. -/
noncomputable def kerPunctureEquivShortenEuclideanDual {F ι : Type*} [Field F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (s : Set ι) [Fintype s] :
    (TauCeti.AdditiveCode.punctureHom
        (linearCodeToAdditiveCode C.euclideanDual) sᶜ).ker ≃+
      linearCodeToAdditiveCode (TauCeti.puncture C s).euclideanDual :=
  (TauCeti.AdditiveCode.kerPunctureEquivShorten
      (linearCodeToAdditiveCode C.euclideanDual) s).trans
    (AddEquiv.subsemigroupCongr (by
      rw [← shorten_linearCodeToAdditiveCode, TauCeti.euclideanDual_puncture s C]))

/-- Cardinality product identity `|shorten C s| * |puncture C sᶜ| = |C|` for linear codes,
bridged via `TauCeti.AdditiveCode.natCard_shorten_mul_natCard_puncture_compl`. -/
theorem natCard_shorten_mul_natCard_puncture_compl_linearCode {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (s : Set ι) :
    Nat.card (TauCeti.shorten C s) * Nat.card (TauCeti.puncture C sᶜ) = Nat.card C := by
  have h := TauCeti.AdditiveCode.natCard_shorten_mul_natCard_puncture_compl
    (linearCodeToAdditiveCode C) s
  rw [← shorten_linearCodeToAdditiveCode,
    ← puncture_linearCodeToAdditiveCode] at h
  exact h

end PunctureShortenBridge

/-! ### Four-Way MacWilliams Weight-Enumerator Transform Unification -/

section MacWilliamsUnification

/-- Evaluated univariate weight enumerator `W_C(z) = ∑_{c ∈ C} z^{wt(c)}` of a finite linear
code `C : TauCeti.LinearCode 𝔽 ι` over a commutative semiring `R`. -/
noncomputable def univariateWeightEnumerator {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽]
    [Fintype 𝔽] [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) (z : R) : R :=
  ∑ c ∈ InformationTheory.CodingBounds.linearCodeFinset C, z ^ hammingNorm c

/-- Defining sum formula for `univariateWeightEnumerator`. -/
theorem univariateWeightEnumerator_def {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽]
    [Fintype 𝔽] [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) (z : R) :
    univariateWeightEnumerator C z =
      ∑ c ∈ InformationTheory.CodingBounds.linearCodeFinset C, z ^ hammingNorm c :=
  (rfl)

/-- Specializing the homogeneous bivariate weight enumerator at `(1, z)` gives the univariate
weight enumerator. -/
@[simp]
theorem weightEnumerator_one_eq_univariateWeightEnumerator {ι 𝔽 R : Type*} [Fintype ι]
    [Semiring 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [CommSemiring R]
    (C : TauCeti.LinearCode 𝔽 ι) (z : R) :
    InformationTheory.CodingBounds.weightEnumerator C (1 : R) z =
      univariateWeightEnumerator C z := by
  rw [InformationTheory.CodingBounds.weightEnumerator_def, univariateWeightEnumerator_def]
  simp

/-- Over a commutative ring `R`, `univariateWeightEnumerator C z` equals the evaluation of the
integral univariate weight polynomial `(C : Set (ι → 𝔽)).weightPolynomial` at `z`. -/
theorem univariateWeightEnumerator_eq_eval_weightPolynomial {ι 𝔽 R : Type*} [Fintype ι]
    [Semiring 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [CommRing R]
    (C : TauCeti.LinearCode 𝔽 ι) (z : R) :
    univariateWeightEnumerator C z =
      Polynomial.eval z
        (Polynomial.map (Int.castRingHom R) (C : Set (ι → 𝔽)).weightPolynomial) := by
  rw [← weightEnumerator_one_eq_univariateWeightEnumerator,
    InformationTheory.CodingBounds.weightEnumerator_eq_aeval,
    Set.weightEnumerator_def, Set.weightPolynomial_def, Polynomial.eval_map]
  induction (Finset.range (Fintype.card ι + 1)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Polynomial.eval₂_add, ← ih]
    simp

/-- Homogeneous relation `W_C(X, Y) = X^n W_C(Y / X)` over any field `K` for `X ≠ 0`. -/
theorem weightEnumerator_eq_pow_mul_univariateWeightEnumerator {ι 𝔽 K : Type*} [Fintype ι]
    [Semiring 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [Field K]
    (C : TauCeti.LinearCode 𝔽 ι) {X : K} (hX : X ≠ 0) (Y : K) :
    InformationTheory.CodingBounds.weightEnumerator C X Y =
      X ^ Fintype.card ι * univariateWeightEnumerator C (Y / X) := by
  have hhom := InformationTheory.CodingBounds.weightEnumerator_homogeneous C X (1 : K) (Y / X)
  rw [mul_one, mul_div_cancel₀ Y hX, weightEnumerator_one_eq_univariateWeightEnumerator] at hhom
  exact hhom

/-- **Univariate MacWilliams identity**: for `C : TauCeti.LinearCode F ι` over a finite field `F`
and any characteristic-zero field `K`,
`W_{C⊥}(z) = |C|⁻¹ (1 + (|F| - 1) z)^n W_C((1 - z) / (1 + (|F| - 1) z))`
whenever `1 + (|F| - 1) z ≠ 0`. -/
theorem macWilliams_univariate_identity {ι F K : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [Field K] [CharZero K] (C : TauCeti.LinearCode F ι) {z : K}
    (hz : 1 + ((Fintype.card F : K) - 1) * z ≠ 0) :
    univariateWeightEnumerator C.euclideanDual z =
      ((InformationTheory.CodingBounds.linearCodeFinset C).card : K)⁻¹ *
        ((1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
          univariateWeightEnumerator C
            ((1 - z) / (1 + ((Fintype.card F : K) - 1) * z))) := by
  rw [← weightEnumerator_one_eq_univariateWeightEnumerator,
    InformationTheory.CodingBounds.macwilliams_identity,
    weightEnumerator_eq_pow_mul_univariateWeightEnumerator C hz (1 - z)]

/-- **Normalized `TauCeti` `aeval` MacWilliams bridge**: over any `ℚ`-algebra `A`, the evaluated
weight enumerator `InformationTheory.CodingBounds.weightEnumerator C.euclideanDual x y` coincides
with `Submodule.aeval_weightEnumerator_euclideanDual`. -/
theorem macWilliams_aeval_normalized_bridge {ι F A : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [CommRing A] [Algebra ℚ A] (C : TauCeti.LinearCode F ι) (x y : A) :
    InformationTheory.CodingBounds.weightEnumerator C.euclideanDual x y =
      (Nat.card C : ℚ)⁻¹ •
        MvPolynomial.aeval ![x + (Nat.card F - 1 : A) * y, x - y]
          (C : Set (ι → F)).weightEnumerator := by
  rw [InformationTheory.CodingBounds.weightEnumerator_eq_aeval]
  exact Submodule.aeval_weightEnumerator_euclideanDual C x y

/-- **Five-way MacWilliams weight-enumerator unification**: simultaneously establishes
(1) the integral bivariate polynomial identity in `MvPolynomial (Fin 2) ℤ`,
(2) the evaluated homogeneous bivariate identity over any characteristic-zero field `K`,
(3) the evaluated univariate identity,
(4) the `ℚ`-normalized `TauCeti` `aeval` MacWilliams transform, and
(5) the division-free trace-orthogonal additive MacWilliams identity in `MvPolynomial (Fin 2) ℤ`. -/
theorem macWilliams_homogeneous_equiv_normalized {ι F K : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod (ringChar F)) F] [Field K] [CharZero K]
    (C : TauCeti.LinearCode F ι) :
    ((Nat.card C : MvPolynomial (Fin 2) ℤ) *
        (Submodule.euclideanDual C : Set (ι → F)).weightEnumerator =
      MvPolynomial.aeval
        ![X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * X 1, X 0 - X 1]
        (C : Set (ι → F)).weightEnumerator) ∧
    (∀ X Y : K,
      InformationTheory.CodingBounds.weightEnumerator C.euclideanDual X Y =
        ((InformationTheory.CodingBounds.linearCodeFinset C).card : K)⁻¹ *
          InformationTheory.CodingBounds.weightEnumerator C
            (X + ((Fintype.card F : K) - 1) * Y) (X - Y)) ∧
    (∀ z : K, 1 + ((Fintype.card F : K) - 1) * z ≠ 0 →
      univariateWeightEnumerator C.euclideanDual z =
        ((InformationTheory.CodingBounds.linearCodeFinset C).card : K)⁻¹ *
          ((1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
            univariateWeightEnumerator C
              ((1 - z) / (1 + ((Fintype.card F : K) - 1) * z)))) ∧
    (∀ x y : ℚ,
      MvPolynomial.aeval ![x, y] (Submodule.euclideanDual C : Set (ι → F)).weightEnumerator =
        (Nat.card C : ℚ)⁻¹ •
          MvPolynomial.aeval ![x + (Nat.card F - 1 : ℚ) * y, x - y]
            (C : Set (ι → F)).weightEnumerator) ∧
    ((Nat.card (linearCodeToAdditiveCode C) : MvPolynomial (Fin 2) ℤ) *
        ((((finiteFieldTraceBilinearModule F).coordinatePower ι).orthogonalComplement
            (linearCodeToAdditiveCode C) : AddSubgroup (ι → F)) :
          Set (ι → F)).weightEnumerator =
      MvPolynomial.aeval
        ![X 0 +
            (Nat.card (finiteFieldTraceBilinearModule F) - 1 : MvPolynomial (Fin 2) ℤ) * X 1,
          X 0 - X 1]
        ((linearCodeToAdditiveCode C : AddSubgroup (ι → F)) :
          Set (ι → F)).weightEnumerator) := by
  refine ⟨Submodule.natCard_mul_weightEnumerator_euclideanDual C,
    fun X Y ↦ InformationTheory.CodingBounds.macwilliams_identity C X Y,
    fun z hz ↦ macWilliams_univariate_identity C hz,
    fun x y ↦ Submodule.aeval_weightEnumerator_euclideanDual C x y, ?_⟩
  exact
    TauCeti.FiniteBilinearModule.IsNondegenerate.natCard_mul_weightEnumerator_orthogonalComplement
      (isNondegenerate_finiteFieldTraceBilinearModule F) (linearCodeToAdditiveCode C)

/-- Normalized and unnormalized MacWilliams invariance bridge for Euclidean self-dual codes. -/
theorem macWilliams_selfDual_normalized_bridge {ι F K : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [Field K] [CharZero K] [Algebra ℝ K]
    {C : TauCeti.LinearCode F ι} (hC : C.IsSelfDual) (X Y : K) :
    InformationTheory.CodingBounds.weightEnumerator C X Y =
      ((InformationTheory.CodingBounds.linearCodeFinset C).card : K)⁻¹ *
        InformationTheory.CodingBounds.weightEnumerator C
          (X + ((Fintype.card F : K) - 1) * Y) (X - Y) ∧
    MvPolynomial.aeval
      ![(Real.sqrt (Nat.card F))⁻¹ • (X + (Nat.card F - 1 : K) * Y),
        (Real.sqrt (Nat.card F))⁻¹ • (X - Y)]
      (C : Set (ι → F)).weightEnumerator =
      MvPolynomial.aeval ![X, Y] (C : Set (ι → F)).weightEnumerator :=
  ⟨InformationTheory.CodingBounds.weightEnumerator_selfDual hC X Y,
    Submodule.aeval_weightEnumerator_normalized_of_isSelfDual C hC X Y⟩

end MacWilliamsUnification

/-! ### First Three Pless Power-Moment Identities -/

section PlessPowerMoments

private theorem univariate_macWilliams_poly_identity {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    (Fintype.card F : Polynomial ℤ) ^ Fintype.card ι *
        (C : Set (ι → F)).weightPolynomial =
      (Nat.card C : Polynomial ℤ) *
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          ((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
            (1 + ((Fintype.card F - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) ^
              (Fintype.card ι - j) *
            (1 - Polynomial.X) ^ j := by
  have hmac := Submodule.natCard_mul_weightEnumerator_euclideanDual C.euclideanDual
  rw [Submodule.euclideanDual_euclideanDual] at hmac
  have heval := congrArg (MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℤ)) hmac
  rw [map_mul, map_natCast, Set.aeval_weightEnumerator] at heval
  have hprod : Nat.card C * Nat.card (Submodule.euclideanDual C) =
      Fintype.card F ^ Fintype.card ι := by
    rw [Submodule.natCard_mul_natCard_euclideanDual, Nat.card_eq_fintype_card]
  have heval' := congrArg (fun p : Polynomial ℤ ↦ (Nat.card C : Polynomial ℤ) * p) heval
  rw [← mul_assoc, ← Nat.cast_mul, hprod, Nat.cast_pow] at heval'
  rw [heval', Set.weightEnumerator_def]
  have hq1 : ((Fintype.card F - 1 : ℕ) : Polynomial ℤ) = (Fintype.card F : Polynomial ℤ) - 1 := by
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
  congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_mul, map_pow, map_add, map_sub, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast, map_one,
    Nat.card_eq_fintype_card, hq1]

private lemma eval_one_sub_X_pow (j : ℕ) :
    Polynomial.eval (1 : ℤ) ((1 - Polynomial.X : Polynomial ℤ) ^ j) =
      if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp
  | succ j => simp

private lemma derivative_eval_one_sub_X_pow (j : ℕ) :
    Polynomial.eval (1 : ℤ) (Polynomial.derivative ((1 - Polynomial.X : Polynomial ℤ) ^ j)) =
      if j = 1 then -1 else 0 := by
  cases j with
  | zero => simp
  | succ j =>
    cases j with
    | zero => simp [Polynomial.derivative_sub]
    | succ j =>
      rw [Polynomial.derivative_pow]
      simp [pow_succ]

private lemma derivative2_eval_one_sub_X_pow (j : ℕ) :
    Polynomial.eval (1 : ℤ)
      (Polynomial.derivative (Polynomial.derivative ((1 - Polynomial.X : Polynomial ℤ) ^ j))) =
        if j = 2 then 2 else 0 := by
  cases j with
  | zero => simp
  | succ j =>
    cases j with
    | zero => simp [Polynomial.derivative_sub]
    | succ j =>
      cases j with
      | zero =>
        have h2 : (1 - Polynomial.X : Polynomial ℤ) ^ 2 =
            1 - 2 * Polynomial.X + Polynomial.X ^ 2 := by
          ring
        rw [h2]
        simp [Polynomial.derivative_add, Polynomial.derivative_sub]
      | succ j =>
        rw [Polynomial.derivative_pow, Polynomial.derivative_mul]
        simp [Polynomial.derivative_pow, pow_succ]

/-- **Zeroth Pless power-moment identity ($r = 0$)**:
`∑_{w=0}^n A_w(C) = |C|`. -/
theorem plessPowerMoment_zero {ι F : Type*} [Fintype ι] [Field F] [Finite F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    ∑ w ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution w : ℤ) = (Nat.card C : ℤ) := by
  have h := Set.sum_weightDistribution (C : Set (ι → F)).toFinite
  exact_mod_cast h

/-- **First Pless power-moment identity ($r = 1$)**:
`q * ∑_{w=0}^n w A_w(C) = |C| * ((q - 1) * n - A_1(C⊥))`. -/
theorem plessPowerMoment_one {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    (Fintype.card F : ℤ) *
        ∑ w ∈ Finset.range (Fintype.card ι + 1),
          (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
      (Nat.card C : ℤ) *
        (((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := by
  set q : ℕ := Fintype.card F
  set n : ℕ := Fintype.card ι
  have hq_pos : 0 < q := Fintype.card_pos
  have hpoly := univariate_macWilliams_poly_identity C
  have hderiv := congrArg Polynomial.derivative hpoly
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hderiv
  have hconst_lhs :
      Polynomial.derivative ((q : Polynomial ℤ) ^ n * (C : Set (ι → F)).weightPolynomial) =
        (q : Polynomial ℤ) ^ n * Polynomial.derivative (C : Set (ι → F)).weightPolynomial := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_natCast]
    simp
  have hconst_rhs (p : Polynomial ℤ) :
      Polynomial.derivative ((Nat.card C : Polynomial ℤ) * p) =
        (Nat.card C : Polynomial ℤ) * Polynomial.derivative p := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_natCast]
    simp
  change Polynomial.eval 1
      (Polynomial.derivative ((q : Polynomial ℤ) ^ n * (C : Set (ι → F)).weightPolynomial)) =
    Polynomial.eval 1
      (Polynomial.derivative ((Nat.card C : Polynomial ℤ) * _)) at heval
  rw [hconst_lhs, hconst_rhs, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_natCast] at heval
  rw [Set.weightPolynomial_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom] at heval
  have hlhs :
      ∑ w ∈ Finset.range (n + 1),
        Polynomial.eval (1 : ℤ)
          (Polynomial.derivative
            (Polynomial.monomial w (((C : Set (ι → F)).weightDistribution w : ℤ)))) =
        ∑ w ∈ Finset.range (n + 1),
          (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Polynomial.derivative_monomial]
    cases w with
    | zero => simp
    | succ w => simp [mul_comm]
  rw [hlhs, map_sum, ← Polynomial.coe_evalRingHom, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom] at heval
  have hrhs_term (j : ℕ) (_hj : j ∈ Finset.range (n + 1)) :
      Polynomial.eval (1 : ℤ)
        (Polynomial.derivative
          (((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
            (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) ^ (n - j) *
            (1 - Polynomial.X) ^ j)) =
        if j = 0 then ((q - 1 : ℕ) : ℤ) * (n : ℤ) * (q : ℤ) ^ (n - 1)
        else if j = 1 then -(((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
          (q : ℤ) ^ (n - 1))
        else 0 := by
    set A : Polynomial ℤ :=
      ((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
        (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) ^ (n - j)
    set B : Polynomial ℤ := (1 - Polynomial.X) ^ j
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      eval_one_sub_X_pow, derivative_eval_one_sub_X_pow]
    have hA_eval : Polynomial.eval (1 : ℤ) A =
        ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) * (q : ℤ) ^ (n - j) := by
      dsimp [A]
      rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_X, mul_one]
      have h1q : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) = (q : ℤ) := by omega
      rw [h1q]
    have hAd_eval : Polynomial.eval (1 : ℤ) (Polynomial.derivative A) =
        ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) *
          (((n - j : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (q : ℤ) ^ (n - j - 1)) := by
      dsimp [A]
      rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.derivative_pow]
      have hd1 : Polynomial.derivative (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) =
          ((q - 1 : ℕ) : Polynomial ℤ) := by
        simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_natCast]
      rw [hd1]
      simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, mul_one]
      have h1q : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) = (q : ℤ) := by omega
      rw [h1q]
      ring
    rw [hA_eval, hAd_eval]
    rcases j with _ | _ | j
    · have hA0 : ((C.euclideanDual : Set (ι → F)).weightDistribution 0 : ℤ) = 1 := by
        exact_mod_cast Set.weightDistribution_zero C.euclideanDual.zero_mem
      have h01 : ((0 : ℕ) = 1) = False := by decide
      simp only [↓reduceIte, h01, hA0, Nat.sub_zero, one_mul, mul_one, mul_zero, add_zero]
      ring
    · simp only [Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_add, mul_neg, mul_one]
    · simp
  rw [Finset.sum_congr rfl hrhs_term] at heval
  have hsum_eval :
      ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then ((q - 1 : ℕ) : ℤ) * (n : ℤ) * (q : ℤ) ^ (n - 1)
         else if j = 1 then -(((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
           (q : ℤ) ^ (n - 1))
         else 0) =
        (((q - 1 : ℕ) : ℤ) * (n : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) * (q : ℤ) ^ (n - 1) := by
    cases hn : n with
    | zero =>
      have hn_card : Fintype.card ι = 0 := hn
      have hw1 : ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) = 0 := by
        exact_mod_cast Set.weightDistribution_eq_zero_of_card_lt (by omega)
      simp [hw1]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hzero : ∀ k ∈ Finset.range m,
          (if k + 1 + 1 = 0 then ((q - 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * (q : ℤ) ^ (m + 1 - 1)
           else if k + 1 + 1 = 1 then
             -(((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) * (q : ℤ) ^ (m + 1 - 1))
           else 0) = 0 := by
        intro k _
        simp
      rw [Finset.sum_eq_zero hzero]
      have h10 : ((1 : ℕ) = 0) = False := by decide
      simp only [↓reduceIte, h10, Nat.add_sub_cancel, zero_add]
      ring
  rw [hsum_eval] at heval
  cases hn : n with
  | zero =>
    have hn_card : Fintype.card ι = 0 := hn
    have hw1 : ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) = 0 := by
      exact_mod_cast Set.weightDistribution_eq_zero_of_card_lt (by omega)
    simp [hw1]
  | succ m =>
    have hpow : (q : ℤ) ^ (m + 1) = (q : ℤ) * (q : ℤ) ^ m := by ring
    simp only [hn, Nat.add_sub_cancel] at heval
    rw [hpow] at heval
    have hmul :
        (q : ℤ) ^ m *
          ((q : ℤ) * ∑ w ∈ Finset.range (m + 1 + 1),
            (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ)) =
        (q : ℤ) ^ m *
          ((Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) -
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by
      calc (q : ℤ) ^ m *
            ((q : ℤ) * ∑ w ∈ Finset.range (m + 1 + 1),
              (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ))
          = ((q : ℤ) * (q : ℤ) ^ m) * ∑ w ∈ Finset.range (m + 1 + 1),
              (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) := by ring
        _ = (Nat.card C : ℤ) *
              ((((q - 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) -
                ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) *
                (q : ℤ) ^ m) := heval
        _ = (q : ℤ) ^ m *
              ((Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) -
                ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by ring
    exact mul_left_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr hq_pos.ne')) hmul

/-- **Second Pless power-moment identity ($r = 2$)**:
`q^2 * ∑_{w=0}^n w^2 A_w(C) =
  |C| * ((q - 1) n ((q - 1) n + 1) - (2 (q - 1) n - q + 2) A_1(C⊥) + 2 A_2(C⊥))`. -/
theorem plessPowerMoment_two {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    (Fintype.card F : ℤ) ^ 2 *
        ∑ w ∈ Finset.range (Fintype.card ι + 1),
          (w : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution w : ℤ) =
      (Nat.card C : ℤ) *
        ((((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ)) *
            (((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) + 1) -
          (2 * ((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) -
            (Fintype.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) := by
  set q : ℕ := Fintype.card F
  set n : ℕ := Fintype.card ι
  have hq_pos : 0 < q := Fintype.card_pos
  have hpoly := univariate_macWilliams_poly_identity C
  have hderiv2 :=
    congrArg (fun p : Polynomial ℤ ↦ Polynomial.derivative (Polynomial.derivative p)) hpoly
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hderiv2
  have hconst_lhs :
      Polynomial.derivative
          (Polynomial.derivative ((q : Polynomial ℤ) ^ n * (C : Set (ι → F)).weightPolynomial)) =
        (q : Polynomial ℤ) ^ n *
          Polynomial.derivative (Polynomial.derivative (C : Set (ι → F)).weightPolynomial) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_natCast]
    simp only [mul_zero, zero_mul, zero_add]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_natCast]
    simp
  have hconst_rhs (p : Polynomial ℤ) :
      Polynomial.derivative (Polynomial.derivative ((Nat.card C : Polynomial ℤ) * p)) =
        (Nat.card C : Polynomial ℤ) * Polynomial.derivative (Polynomial.derivative p) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_natCast]
    simp
  change Polynomial.eval 1
      (Polynomial.derivative
        (Polynomial.derivative ((q : Polynomial ℤ) ^ n * (C : Set (ι → F)).weightPolynomial))) =
    Polynomial.eval 1
      (Polynomial.derivative (Polynomial.derivative ((Nat.card C : Polynomial ℤ) * _))) at heval
  rw [hconst_lhs, hconst_rhs, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_natCast] at heval
  rw [Set.weightPolynomial_def, map_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom] at heval
  have hlhs :
      ∑ w ∈ Finset.range (n + 1),
        Polynomial.eval (1 : ℤ)
          (Polynomial.derivative
            (Polynomial.derivative
              (Polynomial.monomial w (((C : Set (ι → F)).weightDistribution w : ℤ))))) =
        ∑ w ∈ Finset.range (n + 1),
          (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial]
    rcases w with _ | _ | w
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Polynomial.eval_monomial, one_pow, mul_one,
        Nat.cast_add, Nat.cast_one]
      ring
  rw [hlhs, map_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom] at heval
  have hrhs_term (j : ℕ) (_hj : j ∈ Finset.range (n + 1)) :
      Polynomial.eval (1 : ℤ)
        (Polynomial.derivative
          (Polynomial.derivative
            (((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
              (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) ^ (n - j) *
              (1 - Polynomial.X) ^ j))) =
        if j = 0 then ((n : ℤ) * ((n : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2 * (q : ℤ) ^ (n - 2))
        else if j = 1 then
          -(2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
            (((n : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) * (q : ℤ) ^ (n - 2)))
        else if j = 2 then
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) * (q : ℤ) ^ (n - 2)
        else 0 := by
    set A : Polynomial ℤ :=
      ((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
        (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) ^ (n - j)
    set B : Polynomial ℤ := (1 - Polynomial.X) ^ j
    have hprod2 : Polynomial.derivative (Polynomial.derivative (A * B)) =
        Polynomial.derivative (Polynomial.derivative A) * B +
          2 * Polynomial.derivative A * Polynomial.derivative B +
          A * Polynomial.derivative (Polynomial.derivative B) := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add]
      ring
    rw [hprod2]
    dsimp [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      eval_one_sub_X_pow, derivative_eval_one_sub_X_pow, derivative2_eval_one_sub_X_pow]
    have hA_eval : Polynomial.eval (1 : ℤ) A =
        ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) * (q : ℤ) ^ (n - j) := by
      dsimp [A]
      rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_X, mul_one]
      have h1q : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) = (q : ℤ) := by omega
      rw [h1q]
    have hAd_eval : Polynomial.eval (1 : ℤ) (Polynomial.derivative A) =
        ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) *
          (((n - j : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (q : ℤ) ^ (n - j - 1)) := by
      dsimp [A]
      rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.derivative_pow]
      have hd1 : Polynomial.derivative (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) =
          ((q - 1 : ℕ) : Polynomial ℤ) := by
        simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_natCast]
      rw [hd1]
      simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, mul_one]
      have h1q : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) = (q : ℤ) := by omega
      rw [h1q]
      ring
    have hAdd_eval : Polynomial.eval (1 : ℤ) (Polynomial.derivative (Polynomial.derivative A)) =
        ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) *
          (((n - j : ℕ) : ℤ) * ((n - j - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) ^ 2 *
            (q : ℤ) ^ (n - j - 2)) := by
      dsimp [A]
      rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.derivative_pow]
      have hd1 : Polynomial.derivative (1 + ((q - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) =
          ((q - 1 : ℕ) : Polynomial ℤ) := by
        simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_natCast]
      rw [hd1, Polynomial.derivative_mul, Polynomial.derivative_mul]
      simp only [Polynomial.derivative_natCast, Polynomial.derivative_C, mul_zero, add_zero,
        Polynomial.derivative_pow, hd1, Polynomial.eval_mul, Polynomial.eval_natCast,
        Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, mul_one]
      have h1q : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) = (q : ℤ) := by omega
      have hsub2 : n - j - 1 - 1 = n - j - 2 := by omega
      rw [h1q, hsub2]
      ring
    rw [hA_eval, hAd_eval, hAdd_eval]
    rcases j with _ | _ | _ | j
    · have hA0 : ((C.euclideanDual : Set (ι → F)).weightDistribution 0 : ℤ) = 1 := by
        exact_mod_cast Set.weightDistribution_zero C.euclideanDual.zero_mem
      have h01 : ((0 : ℕ) = 1) = False := by decide
      have h02 : ((0 : ℕ) = 2) = False := by decide
      simp only [↓reduceIte, h01, h02, hA0, Nat.sub_zero, one_mul, mul_zero, add_zero]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        ring
    · simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]
      cases hn : n with
      | zero =>
        have hn_card : Fintype.card ι = 0 := hn
        have hw1 : ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) = 0 := by
          exact_mod_cast Set.weightDistribution_eq_zero_of_card_lt (by omega)
        simp [hw1]
      | succ m =>
        have hm2 : m + 1 - 2 = m - 1 := by omega
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hm2]
        ring
    · simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]
      ring
    · simp
  rw [Finset.sum_congr rfl hrhs_term] at heval
  have h1 := plessPowerMoment_one C
  have hquad :
      ∑ w ∈ Finset.range (n + 1),
        (w : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution w : ℤ) =
      (∑ w ∈ Finset.range (n + 1),
        (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ)) +
      (∑ w ∈ Finset.range (n + 1),
        (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hquad, mul_add]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hn_card : Fintype.card ι = 0 := hn0
    have hw1 : ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) = 0 := by
      exact_mod_cast Set.weightDistribution_eq_zero_of_card_lt (by omega)
    have hw2 : ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) = 0 := by
      exact_mod_cast Set.weightDistribution_eq_zero_of_card_lt (by omega)
    rw [hw1, hw2, hn0]
    simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn2
    · have hn_card : Fintype.card ι = 1 := hn1.symm
      have h1' : (q : ℤ) * ((C : Set (ι → F)).weightDistribution 1 : ℤ) =
          (Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * 1 -
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := by
        have h1_rw : (q : ℤ) * ∑ w ∈ Finset.range (n + 1),
            (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
            (Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * (n : ℤ) -
              ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := h1
        rw [← hn1, Finset.sum_range_succ, Finset.sum_range_one] at h1_rw
        simpa using h1_rw
      have hw2 : ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) = 0 := by
        exact_mod_cast Set.weightDistribution_eq_zero_of_card_lt (by omega)
      rw [hw2]
      have hsum_quad :
          ∑ w ∈ Finset.range (n + 1),
            (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ) = 0 := by
        rw [← hn1, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      have hsum_lin :
          ∑ w ∈ Finset.range (n + 1),
            (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
            ((C : Set (ι → F)).weightDistribution 1 : ℤ) := by
        rw [← hn1, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      rw [hsum_quad, hsum_lin, ← hn1, mul_zero, zero_add]
      calc (q : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution 1 : ℤ)
          = (q : ℤ) * ((q : ℤ) * ((C : Set (ι → F)).weightDistribution 1 : ℤ)) := by ring
        _ = (q : ℤ) * ((Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * 1 -
              ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by rw [h1']
        _ = (Nat.card C : ℤ) *
              ((((q - 1 : ℕ) : ℤ) * ↑(1 : ℕ)) * (((q - 1 : ℕ) : ℤ) * ↑(1 : ℕ) + 1) -
                (2 * ((q - 1 : ℕ) : ℤ) * ↑(1 : ℕ) - (q : ℤ) + 2) *
                  ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
                2 * 0) := by
          have hq_eq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          rw [hq_eq]
          simp only [Nat.cast_one]
          ring
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn2)
      set N : ℕ := m + 2
      have hN_eq : n = N := by omega
      have hsum_eval :
          ∑ j ∈ Finset.range (N + 1),
            (if j = 0 then ((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2 * (q : ℤ) ^ (N - 2))
             else if j = 1 then
               -(2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                 (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) * (q : ℤ) ^ (N - 2)))
             else if j = 2 then
               2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) * (q : ℤ) ^ (N - 2)
             else 0) =
            (((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2) -
              2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ)) +
              2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) *
              (q : ℤ) ^ m := by
        have hN2 : N - 2 = m := by omega
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero : ∀ k ∈ Finset.range m,
            (if k + 1 + 1 + 1 = 0 then
                ((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2 * (q : ℤ) ^ (N - 2))
             else if k + 1 + 1 + 1 = 1 then
                -(2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                  (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) * (q : ℤ) ^ (N - 2)))
             else if k + 1 + 1 + 1 = 2 then
                2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) * (q : ℤ) ^ (N - 2)
             else 0) = 0 := by
          intro k _
          simp
        rw [Finset.sum_eq_zero hzero]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.reduceEqDiff, hN2, zero_add]
        ring
      have heval' : (q : ℤ) ^ m *
          ((q : ℤ) ^ 2 * ∑ w ∈ Finset.range (N + 1),
            (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ)) =
          (q : ℤ) ^ m *
            ((Nat.card C : ℤ) *
              (((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2) -
                2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                  (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ)) +
                2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ))) := by
        have hpowN : (q : ℤ) ^ N = (q : ℤ) ^ m * (q : ℤ) ^ 2 := by
          have : N = m + 2 := rfl
          rw [this, pow_add]
        rw [hN_eq] at heval
        rw [hsum_eval, hpowN] at heval
        calc (q : ℤ) ^ m *
              ((q : ℤ) ^ 2 * ∑ w ∈ Finset.range (N + 1),
                (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ))
            = ((q : ℤ) ^ m * (q : ℤ) ^ 2) * ∑ w ∈ Finset.range (N + 1),
                (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ) := by ring
          _ = (Nat.card C : ℤ) *
                ((((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2) -
                  2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                    (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ)) +
                  2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) *
                  (q : ℤ) ^ m) := heval
          _ = (q : ℤ) ^ m *
                ((Nat.card C : ℤ) *
                  (((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2) -
                    2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                      (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ)) +
                    2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ))) := by ring
      have hterm0 :
          (q : ℤ) ^ 2 * ∑ w ∈ Finset.range (N + 1),
            (w : ℤ) * ((w : ℤ) - 1) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
          (Nat.card C : ℤ) *
            (((N : ℤ) * ((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ) ^ 2) -
              2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) *
                (((N : ℤ) - 1) * ((q - 1 : ℕ) : ℤ)) +
              2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) :=
        mul_left_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr hq_pos.ne')) heval'
      have hterm1 :
          (q : ℤ) ^ 2 * ∑ w ∈ Finset.range (N + 1),
            (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
          (q : ℤ) * ((Nat.card C : ℤ) *
            (((q - 1 : ℕ) : ℤ) * (N : ℤ) -
              ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by
        have h1N : (q : ℤ) * ∑ w ∈ Finset.range (N + 1),
            (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
            (Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * (N : ℤ) -
              ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := by
          have h1_rw : (q : ℤ) * ∑ w ∈ Finset.range (n + 1),
              (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
              (Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * (n : ℤ) -
                ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := h1
          rwa [hN_eq] at h1_rw
        calc (q : ℤ) ^ 2 * ∑ w ∈ Finset.range (N + 1),
                (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ)
            = (q : ℤ) * ((q : ℤ) * ∑ w ∈ Finset.range (N + 1),
                (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ)) := by ring
          _ = (q : ℤ) * ((Nat.card C : ℤ) * (((q - 1 : ℕ) : ℤ) * (N : ℤ) -
                ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by rw [h1N]
      rw [hN_eq, hterm0, hterm1]
      have hq_eq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [hq_eq]
      ring

/-- **First two Pless power-moment identities ($r = 0, 1$)** for a linear code
`C : TauCeti.LinearCode F ι` over a finite field `F`. -/
theorem plessPowerMoment_first_two_identities {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    (∑ w ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution w : ℤ) = (Nat.card C : ℤ)) ∧
    ((Fintype.card F : ℤ) *
        ∑ w ∈ Finset.range (Fintype.card ι + 1),
          (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
      (Nat.card C : ℤ) *
        (((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) :=
  ⟨plessPowerMoment_zero C, plessPowerMoment_one C⟩

/-- **First three Pless power-moment identities ($r = 0, 1, 2$)** for a linear code
`C : TauCeti.LinearCode F ι` over a finite field `F`. -/
theorem plessPowerMoment_first_three_identities {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    (∑ w ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution w : ℤ) = (Nat.card C : ℤ)) ∧
    ((Fintype.card F : ℤ) *
        ∑ w ∈ Finset.range (Fintype.card ι + 1),
          (w : ℤ) * ((C : Set (ι → F)).weightDistribution w : ℤ) =
      (Nat.card C : ℤ) *
        (((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) ∧
    ((Fintype.card F : ℤ) ^ 2 *
        ∑ w ∈ Finset.range (Fintype.card ι + 1),
          (w : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution w : ℤ) =
      (Nat.card C : ℤ) *
        ((((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ)) *
            (((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) + 1) -
          (2 * ((Fintype.card F - 1 : ℕ) : ℤ) * (Fintype.card ι : ℤ) -
            (Fintype.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ))) :=
  ⟨plessPowerMoment_zero C, plessPowerMoment_one C, plessPowerMoment_two C⟩

end PlessPowerMoments

/-! ### Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Non-vacuity witness on the `[3, 1, 3]_2` binary repetition code: verifies trace-orthogonal
additive dual agreement with `singleParityCheckCode`, cardinality `2`, and the first three Pless
power-moment identities (`2`, `6`, `36`). -/
theorem witness_binary_repetition_trace_additive_bridge :
    let _ := zmodRingCharAlgebra 2
    let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    ((finiteFieldTraceBilinearModule (ZMod 2)).coordinatePower (Fin 3)).orthogonalComplement
        (linearCodeToAdditiveCode C) =
      linearCodeToAdditiveCode (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) ∧
    Nat.card (linearCodeToAdditiveCode C) = 2 ∧
    (∑ w ∈ Finset.range 4, ((C : Set (Fin 3 → ZMod 2)).weightDistribution w : ℤ) = 2) ∧
    ((2 : ℤ) * ∑ w ∈ Finset.range 4,
      (w : ℤ) * ((C : Set (Fin 3 → ZMod 2)).weightDistribution w : ℤ) = 6) ∧
    ((4 : ℤ) * ∑ w ∈ Finset.range 4,
      (w : ℤ) ^ 2 * ((C : Set (Fin 3 → ZMod 2)).weightDistribution w : ℤ) = 36) := by
  let _ := zmodRingCharAlgebra 2
  dsimp only
  set C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
  have hdual : C.euclideanDual = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :=
    TauCeti.euclideanDual_repetitionCode (ZMod 2) (Fin 3)
  have hcard : Nat.card C = 2 := by
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard,
      InformationTheory.CodingBounds.card_linearCodeFinset,
      TauCeti.finrank_repetitionCode]
    simp
  have hmin : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    simp [C]
  have hw0 : (C : Set (Fin 3 → ZMod 2)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero C.zero_mem
  have hw1 : (C : Set (Fin 3 → ZMod 2)).weightDistribution 1 = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxw⟩ :=
      (Set.weightDistribution_ne_zero_iff (C : Set (Fin 3 → ZMod 2)).toFinite).mp hne
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hxw
      omega
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
    omega
  have hw2 : (C : Set (Fin 3 → ZMod 2)).weightDistribution 2 = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxw⟩ :=
      (Set.weightDistribution_ne_zero_iff (C : Set (Fin 3 → ZMod 2)).toFinite).mp hne
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hxw
      omega
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
    omega
  have hsumC : ∑ w ∈ Finset.range 4, (C : Set (Fin 3 → ZMod 2)).weightDistribution w = 2 := by
    simpa [hcard] using Set.sum_weightDistribution (C : Set (Fin 3 → ZMod 2)).toFinite
  have hw3 : (C : Set (Fin 3 → ZMod 2)).weightDistribution 3 = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hw0, hw1, hw2] at hsumC
    omega
  have hsp_w1 :
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).weightDistribution 1 =
        0 := by
    by_contra hne
    obtain ⟨x, hx, hxw⟩ :=
      (Set.weightDistribution_ne_zero_iff
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).toFinite).mp hne
    have hmin_sp :
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist =
          2 := by
      simp [TauCeti.hammingMinDist_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by simp)]
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hxw
      omega
    have hle := Set.hammingMinDist_le_hammingNorm
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).zero_mem hx hx0
    omega
  have hsp_w2 :
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).weightDistribution 2 =
        3 := by
    have hp1 := plessPowerMoment_one C
    rw [hdual, hcard, hsp_w1] at hp1
    simp only [Fintype.card_fin, ZMod.card, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, sub_zero] at hp1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hw0, hw1, hw2, hw3] at hp1
    have hp2 := plessPowerMoment_two C
    rw [hdual, hcard, hsp_w1] at hp2
    simp only [Fintype.card_fin, ZMod.card, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, mul_zero, sub_zero] at hp2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hw0, hw1, hw2, hw3] at hp2
    norm_num at hp2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dualCode_agrees_with_additiveDual (F := ZMod 2) (ι := Fin 3) C, hdual]
  · exact hcard
  · exact_mod_cast hsumC
  · have hp1 := plessPowerMoment_one C
    rw [hdual, hcard, hsp_w1] at hp1
    simpa using hp1
  · have hp2 := plessPowerMoment_two C
    rw [hdual, hcard, hsp_w1, hsp_w2] at hp2
    simpa using hp2

/-- Non-vacuity witness on the `[4, 2, 3]_3` ternary self-dual tetracode: verifies self-duality
under `finiteFieldTraceBilinearModule (ZMod 3)`, normalized MacWilliams invariance, and the first
three Pless power-moment identities (`9`, `72`, `648`). -/
theorem witness_tetracode_selfDual_pless_bridge :
    let _ := zmodRingCharAlgebra 3
    ((finiteFieldTraceBilinearModule (ZMod 3)).coordinatePower (Fin 4)).IsLagrangian
        (linearCodeToAdditiveCode TauCeti.tetracode) ∧
    (∑ w ∈ Finset.range 5,
      ((TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution w : ℤ) = 9) ∧
    ((3 : ℤ) * ∑ w ∈ Finset.range 5,
      (w : ℤ) * ((TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution w : ℤ) = 72) ∧
    ((9 : ℤ) * ∑ w ∈ Finset.range 5,
      (w : ℤ) ^ 2 * ((TauCeti.tetracode : Set (Fin 4 →
        ZMod 3)).weightDistribution w : ℤ) = 648) := by
  let _ := zmodRingCharAlgebra 3
  have hsd : TauCeti.tetracode.IsSelfDual := TauCeti.isSelfDual_tetracode
  have hdual : TauCeti.tetracode.euclideanDual = TauCeti.tetracode := hsd.euclideanDual_eq
  have hcard : Nat.card TauCeti.tetracode = 9 := by
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard,
      InformationTheory.CodingBounds.card_linearCodeFinset,
      TauCeti.finrank_tetracode]
    simp
  have hw1 : (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution 1 = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxw⟩ :=
      (Set.weightDistribution_ne_zero_iff
        (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).toFinite).mp hne
    have hmin : (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist = 3 :=
      TauCeti.hammingMinDist_tetracode
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hxw
      omega
    have hle := Set.hammingMinDist_le_hammingNorm TauCeti.tetracode.zero_mem hx hx0
    omega
  have hw2 : (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).weightDistribution 2 = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxw⟩ :=
      (Set.weightDistribution_ne_zero_iff
        (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).toFinite).mp hne
    have hmin : (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist = 3 :=
      TauCeti.hammingMinDist_tetracode
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hxw
      omega
    have hle := Set.hammingMinDist_le_hammingNorm TauCeti.tetracode.zero_mem hx hx0
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.FiniteBilinearModule.isLagrangian_def,
      dualCode_agrees_with_additiveDual (F := ZMod 3) (ι := Fin 4) TauCeti.tetracode, hdual]
  · simpa [hcard] using plessPowerMoment_zero TauCeti.tetracode
  · have hp1 := plessPowerMoment_one TauCeti.tetracode
    rw [hdual, hcard, hw1] at hp1
    simpa using hp1
  · have hp2 := plessPowerMoment_two TauCeti.tetracode
    rw [hdual, hcard, hw1, hw2] at hp2
    simpa using hp2

end ConcreteWitnesses

end InformationTheory.CodingInterop
