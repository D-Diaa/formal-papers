module

public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Perfect.FrobeniusRootIdeal

import PaperLib.RingTheory.Frobenius.Perfect.Permanence
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.IdempotentFG
import TauCeti.RingTheory.Perfect.TensorProduct

/-!
# Radical Ideals, Frobenius-Root Lattice Calculus, and Noetherian Perfect Rings

For a perfect ring `R` of prime characteristic `p`, this module characterizes perfection of
quotients `R ⧸ I` by radicality of `I` (including the degenerate case `(p : R) = 0` where `R` or
`R ⧸ I` may be the zero ring), shows that radical ideals of `R` form a sub-frame of `Ideal R` in
which ideal multiplication coincides with intersection (`I * J = I ⊓ J`, idempotence, stability
under arbitrary suprema), and proves that scalar extension along an algebra map `A → C` of perfect
rings identifies `C ⊗[A] I` linearly with the extended ideal `I.map (algebraMap A C)` and makes
`(A ⧸ I) ⊗[A] C` perfect even when `I = ⊤`.

It further develops the lattice and multiplicative calculus of `TauCeti.frobeniusRootIdeal`, proves
the structure theorem for Noetherian `p`-perfect rings (Krull dimension at most zero, Artinianity,
radicality and principal idempotent generation of every ideal, and equivalence with finite products
of perfect residue fields when `(p : R) = 0`), and supplies concrete domain-authentic positive and
negative witnesses over `ZMod 2`.

## Main declarations

- `Ideal.Quotient.surjective_pow_of_perfectRing`, `Ideal.Quotient.perfectRing_tfae`,
  `Ideal.Quotient.perfectRing_iff_isRadical`, `Ideal.Quotient.perfectRing_iff_isReduced`:
  surjectivity of `p`-th powers on quotients and equivalence of perfection of `R ⧸ I`, radicality
  of `I`, and reducedness of `R ⧸ I` when `(p : R) = 0`.
- `Ideal.IsRadical.perfectRing_quotient_of_natCast_eq_zero`,
  `Ideal.IsRadical.perfectRing_quotient`,
  `Ideal.IsPrime.perfectRing_quotient_of_natCast_eq_zero`,
  `Ideal.Quotient.instPerfectRingOfIsPrime`,
  `Ideal.IsMaximal.perfectField_quotient_of_natCast_eq_zero`,
  `Ideal.IsMaximal.perfectField_quotient`: perfection of radical, prime, and maximal quotients.
- `Ideal.IsRadical.mul_eq_inf`, `Ideal.IsRadical.mul`, `Ideal.IsRadical.isIdempotentElem`,
  `Ideal.IsRadical.pow_eq_self`, `Ideal.IsRadical.iSup`: multiplicative-infimum collapse,
  idempotence, and frame supremum stability of radical ideals in perfect rings.
- `Ideal.IsRadical.liftBaseChange_idealMap_bijective`, `Ideal.IsRadical.baseChangeEquivMap`,
  `Ideal.IsRadical.baseChangeEquivMap_def`, `Ideal.IsRadical.baseChangeEquivMap_tmul`,
  `Ideal.IsRadical.baseChangeEquivMap_symm_idealMap`,
  `Ideal.IsRadical.perfectRing_quotient_tensorProduct`: base-change linear isomorphism
  `C ⊗[A] I ≃ₗ[C] I.map (algebraMap A C)` and perfection of `(A ⧸ I) ⊗[A] C`.
- `RadicalIdeal.frobeniusRootIdeal_iterateFrobeniusEquiv_symm`,
  `RadicalIdeal.frobeniusRootIdeal_eq_top_iff`, `RadicalIdeal.frobeniusRootIdeal_eq_bot_iff`,
  `RadicalIdeal.frobeniusRootIdeal_isRadical`, `RadicalIdeal.frobeniusRootIdeal_pow`,
  `RadicalIdeal.frobeniusRootIdeal_pow_eq_pow`, `RadicalIdeal.frobeniusRootIdeal_mul_eq_inf`,
  `RadicalIdeal.frobeniusRootIdeal_mul_eq_mul`, `RadicalIdeal.frobeniusRootIdeal_le_iff`:
  Frobenius-root ideal lattice and multiplicative calculus.
- `PerfectRing.isField_iff_isNoetherianRing_of_isDomain`,
  `PerfectRing.isMaximal_of_isPrime_of_isNoetherianRing`,
  `PerfectRing.krullDimLE_zero_of_isNoetherianRing`,
  `PerfectRing.isArtinianRing_of_isNoetherianRing`,
  `PerfectRing.forall_ideal_isRadical_of_isNoetherianRing`,
  `PerfectRing.exists_isIdempotentElem_span_of_isNoetherianRing`,
  `PerfectRing.noetherian_tfae`, `PerfectRing.noetherian_and_perfectRing_iff_artinian`,
  `PerfectRing.noetherian_and_perfectRing_iff_artinian_isReduced_perfectField`,
  `PerfectRing.artinian_and_perfectRing_iff_isReduced_perfectField`: Noetherian perfect rings are
  reduced Artinian rings with perfect residue fields and idempotent-generated ideals.
- `PerfectRing.isArtinianRing_and_perfectRing_zmod_two_prod`,
  `PerfectRing.not_isNoetherianRing_perfectClosure_polynomial_zmod_two`,
  `PerfectRing.exists_isRadical_not_isIdempotentElem_polynomial_zmod_two`: concrete positive and
  negative witnesses over `ZMod 2`.

## References

* Bhargav Bhatt and Peter Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Inventiones mathematicae (2016), `doi:10.1007/s00222-016-0710-4`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  `doi:10.1017/cbo9781139171762`.
-/

public section

namespace PaperLib

open TensorProduct

/-! ### Private helpers -/

private theorem isReduced_of_perfectRing_prime {S : Type*} [CommSemiring S] (p : ℕ)
    [hp : Fact p.Prime] [PerfectRing S p] : IsReduced S :=
  (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr fun _ hx ↦
    PerfectRing.bijective_frobenius.1 (hx.trans (zero_pow hp.out.ne_zero).symm)

private theorem isIdempotentElem_of_surjective_pow {S : Type*} [CommSemiring S] {q : ℕ}
    (hq : 1 < q) (hsurj : Function.Surjective fun x : S ↦ x ^ q) {I : Ideal S}
    (hI : I.IsRadical) : IsIdempotentElem I := by
  refine le_antisymm Ideal.mul_le_left fun x hx ↦ ?_
  obtain ⟨y, hyx⟩ := hsurj x
  dsimp only at hyx
  have hy : y ∈ I := hI ⟨q, hyx.symm ▸ hx⟩
  rw [← hyx, ← Nat.sub_add_cancel hq.le, pow_succ]
  exact Ideal.mul_mem_mul (I.pow_mem_of_mem hy (q - 1) (Nat.sub_pos_of_lt hq)) hy

/-! ### Perfection of quotients and the frame of radical ideals -/

namespace Ideal.Quotient

section Surjective

variable {R : Type*} [CommRing R] {p : ℕ} (I : Ideal R) [PerfectRing R p]

/-- If `R` is a commutative ring whose `p`-th power map is bijective, then the `p`-th power map on
the quotient ring `R ⧸ I` is surjective for every ideal `I` of `R`. -/
theorem surjective_pow_of_perfectRing : Function.Surjective fun x : R ⧸ I ↦ x ^ p := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).2 r
  exact ⟨Ideal.Quotient.mk I y, (map_pow (Ideal.Quotient.mk I) y p).symm⟩

end Surjective

end Ideal.Quotient

namespace Ideal.IsRadical

section Quotient

variable {R : Type*} [CommRing R]

/-- For a prime `p`, a `p`-perfect commutative ring `R` satisfying `(p : R) = 0`, and a radical
ideal `I` of `R`, the quotient `R ⧸ I` is `p`-perfect (including when `I = ⊤`). -/
theorem perfectRing_quotient_of_natCast_eq_zero {p : ℕ} [hp : Fact p.Prime] [PerfectRing R p]
    {I : Ideal R} (hI : I.IsRadical) (hR : (p : R) = 0) : PerfectRing (R ⧸ I) p := by
  have hred : IsReduced (R ⧸ I) :=
    (RingHom.ker_isRadical_iff_reduced_of_surjective
      (Ideal.Quotient.mk_surjective (I := I))).mp (by rwa [Ideal.mk_ker])
  by_cases hnt : Nontrivial (R ⧸ I)
  · have : CharP (R ⧸ I) p :=
      (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
        rw [← map_natCast (Ideal.Quotient.mk I), hR, map_zero]
    have : ExpChar (R ⧸ I) p := .prime hp.out
    exact PerfectRing.ofSurjective (R ⧸ I) p (Ideal.Quotient.surjective_pow_of_perfectRing I)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.instPerfectRing p

/-- For a prime `p`, a `p`-perfect commutative ring `R` of exponential characteristic `p`, and a
radical ideal `I` of `R`, the quotient `R ⧸ I` is `p`-perfect. -/
theorem perfectRing_quotient (p : ℕ) [hp : Fact p.Prime] [ExpChar R p] [PerfectRing R p]
    {I : Ideal R} (hI : I.IsRadical) : PerfectRing (R ⧸ I) p := by
  have := (expChar_prime_iff R hp.out).mp ‹_›
  exact Ideal.IsRadical.perfectRing_quotient_of_natCast_eq_zero hI (CharP.cast_eq_zero R p)

end Quotient

end Ideal.IsRadical

namespace Ideal.Quotient

section TFAE

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {I : Ideal R} [PerfectRing R p]

/-- For a prime `p`, a `p`-perfect commutative ring `R` satisfying `(p : R) = 0`, and an ideal `I`
of `R`, the following are equivalent: `R ⧸ I` is `p`-perfect, `I` is radical, and `R ⧸ I` is
reduced. -/
theorem perfectRing_tfae (hR : (p : R) = 0) :
    List.TFAE [PerfectRing (R ⧸ I) p, I.IsRadical, IsReduced (R ⧸ I)] := by
  have hker : I.IsRadical ↔ IsReduced (R ⧸ I) := by
    simpa [Ideal.mk_ker] using
      RingHom.ker_isRadical_iff_reduced_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  tfae_have 1 → 3 := fun _ ↦ isReduced_of_perfectRing_prime p
  tfae_have 3 → 2 := hker.mpr
  tfae_have 2 → 1 := fun hI ↦ Ideal.IsRadical.perfectRing_quotient_of_natCast_eq_zero hI hR
  tfae_finish

/-- For a prime `p`, a `p`-perfect commutative ring `R` satisfying `(p : R) = 0`, and an ideal `I`
of `R`, the quotient `R ⧸ I` is `p`-perfect if and only if `I` is radical. -/
theorem perfectRing_iff_isRadical (hR : (p : R) = 0) :
    PerfectRing (R ⧸ I) p ↔ I.IsRadical :=
  (perfectRing_tfae hR).out 1 2

/-- For a prime `p`, a `p`-perfect commutative ring `R` satisfying `(p : R) = 0`, and an ideal `I`
of `R`, the quotient `R ⧸ I` is `p`-perfect if and only if `R ⧸ I` is reduced. -/
theorem perfectRing_iff_isReduced (hR : (p : R) = 0) :
    PerfectRing (R ⧸ I) p ↔ IsReduced (R ⧸ I) :=
  (perfectRing_tfae hR).out 1 3

end TFAE

end Ideal.Quotient

namespace Ideal.IsPrime

variable {R : Type*} [CommRing R]

/-- For a prime `p`, a `p`-perfect commutative ring `R` satisfying `(p : R) = 0`, and any prime
ideal `P` of `R`, the quotient `R ⧸ P` is `p`-perfect. -/
theorem perfectRing_quotient_of_natCast_eq_zero {p : ℕ} [Fact p.Prime] [PerfectRing R p]
    (hR : (p : R) = 0) (P : Ideal R) [P.IsPrime] : PerfectRing (R ⧸ P) p :=
  Ideal.IsRadical.perfectRing_quotient_of_natCast_eq_zero (Ideal.IsPrime.isRadical ‹_›) hR

end Ideal.IsPrime

namespace Ideal.Quotient

section Prime

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [ExpChar R p] [PerfectRing R p]

/-- For a prime `p` and a `p`-perfect commutative ring `R` of exponential characteristic `p`, the
quotient `R ⧸ P` by any prime ideal `P` is `p`-perfect. -/
scoped instance instPerfectRingOfIsPrime (P : Ideal R) [P.IsPrime] : PerfectRing (R ⧸ P) p := by
  have := (expChar_prime_iff R hp.out).mp ‹_›
  exact Ideal.IsPrime.perfectRing_quotient_of_natCast_eq_zero (CharP.cast_eq_zero R p) P

end Prime

end Ideal.Quotient

namespace Ideal.IsMaximal

variable {R : Type*} [CommRing R]

/-- For a prime `p`, a `p`-perfect commutative ring `R` satisfying `(p : R) = 0`, and any maximal
ideal `M` of `R`, the residue field `R ⧸ M` is a perfect field. -/
theorem perfectField_quotient_of_natCast_eq_zero {p : ℕ} [hp : Fact p.Prime] [PerfectRing R p]
    (hR : (p : R) = 0) (M : Ideal R) [M.IsMaximal] :
    @PerfectField (R ⧸ M) (Ideal.Quotient.field M) := by
  let hField : Field (R ⧸ M) := Ideal.Quotient.field M
  have : CharP (R ⧸ M) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
      rw [← map_natCast (Ideal.Quotient.mk M), hR, map_zero]
  have : ExpChar (R ⧸ M) p := .prime hp.out
  have : M.IsPrime := Ideal.IsMaximal.isPrime ‹_›
  have : PerfectRing (R ⧸ M) p := Ideal.IsPrime.perfectRing_quotient_of_natCast_eq_zero hR M
  exact PerfectRing.toPerfectField (R ⧸ M) p

/-- For a prime `p`, a `p`-perfect commutative ring `R` of exponential characteristic `p`, and any
maximal ideal `M` of `R`, the residue field `R ⧸ M` is a perfect field. -/
theorem perfectField_quotient (p : ℕ) [hp : Fact p.Prime] [ExpChar R p] [PerfectRing R p]
    {M : Ideal R} (hM : M.IsMaximal) :
    @PerfectField (R ⧸ M) (Ideal.Quotient.field M) := by
  have := (expChar_prime_iff R hp.out).mp ‹_›
  exact perfectField_quotient_of_natCast_eq_zero (CharP.cast_eq_zero R p) M

end Ideal.IsMaximal

namespace Ideal.IsRadical

section Frame

variable {R : Type*} [CommSemiring R] {I J : Ideal R}

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the product of two radical ideals equals their intersection. -/
theorem mul_eq_inf (p : ℕ) [hp : Fact p.Prime] [ExpChar R p] [PerfectRing R p]
    (hI : I.IsRadical) (hJ : J.IsRadical) : I * J = I ⊓ J := by
  refine le_antisymm Ideal.mul_le_inf fun x ⟨hxI, hxJ⟩ ↦ ?_
  set y : R := (frobeniusEquiv R p).symm x
  have hyI : y ∈ I := (TauCeti.isRadical_iff_frobeniusEquiv_symm_mem p).mp hI x hxI
  have hyJ : y ∈ J := (TauCeti.isRadical_iff_frobeniusEquiv_symm_mem p).mp hJ x hxJ
  have hyx : y ^ p = x := frobeniusEquiv_symm_pow_p R p x
  have h1 : 1 < p := hp.out.one_lt
  rw [← hyx, ← Nat.sub_add_cancel h1.le, pow_succ]
  exact Ideal.mul_mem_mul (I.pow_mem_of_mem hyI (p - 1) (Nat.sub_pos_of_lt h1)) hyJ

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the product of two radical ideals is radical. -/
theorem mul (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p]
    (hI : I.IsRadical) (hJ : J.IsRadical) : (I * J).IsRadical := by
  rw [Ideal.IsRadical.mul_eq_inf p hI hJ]
  exact hI.inf hJ

/-- For a prime `p`, in any commutative semiring `R` whose `p`-th power map is bijective,
every radical ideal is idempotent (`I * I = I`). -/
theorem isIdempotentElem (p : ℕ) [hp : Fact p.Prime] [PerfectRing R p]
    (hI : I.IsRadical) : IsIdempotentElem I :=
  isIdempotentElem_of_surjective_pow hp.out.one_lt
    (PerfectRing.bijective_frobenius (R := R) (p := p)).2 hI

/-- For a prime `p`, in any commutative semiring `R` whose `p`-th power map is bijective,
every nonzero power `I ^ n` (`n ≠ 0`) of a radical ideal `I` equals `I`. -/
theorem pow_eq_self (p : ℕ) [Fact p.Prime] [PerfectRing R p]
    (hI : I.IsRadical) {n : ℕ} (hn : n ≠ 0) : I ^ n = I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction k with
  | zero => exact pow_one I
  | succ k ih =>
    rw [pow_succ, ih]
    exact Ideal.IsRadical.isIdempotentElem p hI

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the supremum of any family of radical ideals is radical. -/
theorem iSup (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p]
    {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsRadical) :
    (⨆ i, I i).IsRadical := by
  refine (TauCeti.isRadical_iff_frobeniusEquiv_symm_mem p).mpr ?_
  change ⨆ i, I i ≤ (⨆ i, I i).comap ((frobeniusEquiv R p).symm : R →+* R)
  exact iSup_le fun i x hx ↦ Ideal.mem_iSup_of_mem i
    ((TauCeti.isRadical_iff_frobeniusEquiv_symm_mem p).mp (hI i) x hx)

end Frame

section BaseChange

variable {A : Type*} [CommRing A]

/-- For a prime `p`, a radical ideal `I` of a `p`-perfect commutative ring `A` of exponential
characteristic `p`, and any `p`-perfect commutative `A`-algebra `C` of exponential characteristic
`p`, the canonical `C`-linear map `C ⊗[A] I →ₗ[C] I.map (algebraMap A C)` is bijective. -/
theorem liftBaseChange_idealMap_bijective (p : ℕ) [Fact p.Prime] [ExpChar A p] [PerfectRing A p]
    (C : Type*) [CommRing C] [Algebra A C] [ExpChar C p] [PerfectRing C p] {I : Ideal A}
    (hI : I.IsRadical) :
    Function.Bijective ((Algebra.idealMap C I).liftBaseChange C) := by
  refine ⟨?_, Ideal.liftBaseChange_idealMap_surjective C I⟩
  have hcomp : (I.map (algebraMap A C)).subtype ∘ₗ (Algebra.idealMap C I).liftBaseChange C =
      (AlgebraTensorModule.rid A C C).toLinearMap ∘ₗ I.subtype.baseChange C := by
    apply LinearMap.restrictScalars_injective A
    ext c x
    simp [Algebra.smul_def, mul_comm]
  have hl : Function.Injective (I.subtype.lTensor C) :=
    (I.subtype.lTensor_inj_iff_rTensor_inj C).mpr
      (TauCeti.subtype_rTensor_injective_of_isRadical (p := p) C hI)
  have hbc : Function.Injective (I.subtype.baseChange C) := by
    have heq : ⇑(I.subtype.baseChange C) = ⇑(I.subtype.lTensor C) := by
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul c x => rfl
      | add x y hx hy => simp [hx, hy]
    rwa [heq]
  exact Function.Injective.of_comp (f := (I.map (algebraMap A C)).subtype) <| by
    rw [← LinearMap.coe_comp, hcomp]
    exact (AlgebraTensorModule.rid A C C).injective.comp hbc

/-- For a prime `p`, a radical ideal `I` of a `p`-perfect commutative ring `A` of exponential
characteristic `p`, and any `p`-perfect commutative `A`-algebra `C` of exponential characteristic
`p`, the canonical `C`-linear isomorphism `C ⊗[A] I ≃ₗ[C] I.map (algebraMap A C)`. -/
@[expose] noncomputable def baseChangeEquivMap (p : ℕ) [Fact p.Prime] [ExpChar A p]
    [PerfectRing A p] (C : Type*) [CommRing C] [Algebra A C] [ExpChar C p] [PerfectRing C p]
    {I : Ideal A} (hI : I.IsRadical) :
    C ⊗[A] I ≃ₗ[C] I.map (algebraMap A C) :=
  LinearEquiv.ofBijective ((Algebra.idealMap C I).liftBaseChange C)
    (Ideal.IsRadical.liftBaseChange_idealMap_bijective p C hI)

/-- For a prime `p`, a radical ideal `I` of a `p`-perfect commutative ring `A` of exponential
characteristic `p`, and any `p`-perfect commutative `A`-algebra `C` of exponential characteristic
`p`, `hI.baseChangeEquivMap p C` unfolds to `LinearEquiv.ofBijective` applied to
`(Algebra.idealMap C I).liftBaseChange C`. -/
theorem baseChangeEquivMap_def (p : ℕ) [Fact p.Prime] [ExpChar A p] [PerfectRing A p]
    (C : Type*) [CommRing C] [Algebra A C] [ExpChar C p] [PerfectRing C p] {I : Ideal A}
    (hI : I.IsRadical) :
    Ideal.IsRadical.baseChangeEquivMap p C hI =
      LinearEquiv.ofBijective ((Algebra.idealMap C I).liftBaseChange C)
        (Ideal.IsRadical.liftBaseChange_idealMap_bijective p C hI) := by
  rfl

/-- For a prime `p`, a radical ideal `I` of a `p`-perfect commutative ring `A` of exponential
characteristic `p`, and any `p`-perfect commutative `A`-algebra `C` of exponential characteristic
`p`, `hI.baseChangeEquivMap p C` sends a pure tensor `c ⊗ₜ x` to `c • Algebra.idealMap C I x`. -/
@[simp, grind =]
theorem baseChangeEquivMap_tmul (p : ℕ) [Fact p.Prime] [ExpChar A p] [PerfectRing A p]
    (C : Type*) [CommRing C] [Algebra A C] [ExpChar C p] [PerfectRing C p] {I : Ideal A}
    (hI : I.IsRadical) (c : C) (x : I) :
    Ideal.IsRadical.baseChangeEquivMap p C hI (c ⊗ₜ x) = c • Algebra.idealMap C I x := by
  rfl

/-- For a prime `p`, a radical ideal `I` of a `p`-perfect commutative ring `A` of exponential
characteristic `p`, and any `p`-perfect commutative `A`-algebra `C` of exponential characteristic
`p`, `(hI.baseChangeEquivMap p C).symm` sends `Algebra.idealMap C I x` to `1 ⊗ₜ x`. -/
@[simp, grind =]
theorem baseChangeEquivMap_symm_idealMap (p : ℕ) [Fact p.Prime] [ExpChar A p] [PerfectRing A p]
    (C : Type*) [CommRing C] [Algebra A C] [ExpChar C p] [PerfectRing C p] {I : Ideal A}
    (hI : I.IsRadical) (x : I) :
    (Ideal.IsRadical.baseChangeEquivMap p C hI).symm (Algebra.idealMap C I x) = 1 ⊗ₜ x :=
  (Ideal.IsRadical.baseChangeEquivMap p C hI).symm_apply_eq.mpr (by simp)

/-- For a prime `p`, a radical ideal `I` of a `p`-perfect commutative ring `A` of exponential
characteristic `p`, and any `p`-perfect commutative `A`-algebra `C` of exponential characteristic
`p`, the tensor product `(A ⧸ I) ⊗[A] C` is `p`-perfect (including when `I = ⊤`). -/
theorem perfectRing_quotient_tensorProduct (p : ℕ) [Fact p.Prime] [ExpChar A p] [PerfectRing A p]
    (C : Type*) [CommRing C] [Algebra A C] [ExpChar C p] [PerfectRing C p] {I : Ideal A}
    (hI : I.IsRadical) :
    PerfectRing ((A ⧸ I) ⊗[A] C) p :=
  have : PerfectRing (C ⧸ I.map (algebraMap A C)) p :=
    Ideal.IsRadical.perfectRing_quotient p (hI.map p (algebraMap A C))
  PaperLib.RingEquiv.perfectRing
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).toRingEquiv p

end BaseChange

end Ideal.IsRadical

/-! ### Lattice and multiplicative calculus of Frobenius-root ideals -/

namespace RadicalIdeal

open TauCeti

section General

variable {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p] [PerfectRing R p]

/-- In a `p`-perfect commutative semiring `R` of exponential characteristic `p`, replacing `f` by
its `p ^ m`-th root `(iterateFrobeniusEquiv R p m).symm f` leaves `frobeniusRootIdeal R p`
unchanged. -/
@[scoped simp, scoped grind =]
theorem frobeniusRootIdeal_iterateFrobeniusEquiv_symm (m : ℕ) (f : R) :
    frobeniusRootIdeal R p ((iterateFrobeniusEquiv R p m).symm f) = frobeniusRootIdeal R p f := by
  ext x
  simp only [mem_frobeniusRootIdeal]
  constructor
  · rintro ⟨n, hn⟩
    rw [← iterateFrobeniusEquiv_symm_add_apply] at hn
    exact ⟨n + m, hn⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← iterateFrobeniusEquiv_symm_add_apply]
    exact (iterateFrobeniusEquiv_symm_dvd_of_le f (Nat.le_add_right k m)).trans hk

/-- In a `p`-perfect commutative semiring `R` of exponential characteristic `p`, the Frobenius-root
ideal `frobeniusRootIdeal R p f` equals the unit ideal `⊤` if and only if `f` is a unit. -/
@[scoped simp, scoped grind =]
theorem frobeniusRootIdeal_eq_top_iff {f : R} :
    frobeniusRootIdeal R p f = ⊤ ↔ IsUnit f := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_frobeniusRootIdeal.mp ((Ideal.eq_top_iff_one _).mp h)
    simpa using (isUnit_of_dvd_one hn).map (iterateFrobeniusEquiv R p n)
  · exact fun hf ↦ Ideal.eq_top_of_isUnit_mem _ (self_mem_frobeniusRootIdeal f) hf

/-- In a `p`-perfect commutative semiring `R` of exponential characteristic `p`, the Frobenius-root
ideal `frobeniusRootIdeal R p f` equals the zero ideal `⊥` if and only if `f = 0`. -/
@[scoped simp, scoped grind =]
theorem frobeniusRootIdeal_eq_bot_iff {f : R} :
    frobeniusRootIdeal R p f = ⊥ ↔ f = 0 :=
  ⟨fun h ↦ Ideal.mem_bot.mp (h ▸ self_mem_frobeniusRootIdeal f),
    fun h ↦ h ▸ frobeniusRootIdeal_zero⟩

end General

section Prime

variable {R : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime] [ExpChar R p] [PerfectRing R p]

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the Frobenius-root ideal of any element `f` is radical. -/
theorem frobeniusRootIdeal_isRadical (f : R) : (frobeniusRootIdeal R p f).IsRadical := by
  rw [frobeniusRootIdeal_eq_radical]
  exact Ideal.radical_isRadical _

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the Frobenius-root ideal of any nonzero power `f ^ n` (`n ≠ 0`) equals the Frobenius-root ideal of
`f`. -/
theorem frobeniusRootIdeal_pow (f : R) {n : ℕ} (hn : n ≠ 0) :
    frobeniusRootIdeal R p (f ^ n) = frobeniusRootIdeal R p f := by
  rw [frobeniusRootIdeal_eq_radical, frobeniusRootIdeal_eq_radical, ← Ideal.span_singleton_pow,
    Ideal.radical_pow _ hn]

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the Frobenius-root ideal commutes with all natural powers `n : ℕ`
(`frobeniusRootIdeal R p (f ^ n) = frobeniusRootIdeal R p f ^ n`). -/
theorem frobeniusRootIdeal_pow_eq_pow (f : R) (n : ℕ) :
    frobeniusRootIdeal R p (f ^ n) = frobeniusRootIdeal R p f ^ n := by
  by_cases hn : n = 0
  · subst hn
    simp [Ideal.one_eq_top]
  · rw [frobeniusRootIdeal_pow f hn,
      Ideal.IsRadical.pow_eq_self p (frobeniusRootIdeal_isRadical f) hn]

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the Frobenius-root ideal of a product equals the intersection of the Frobenius-root ideals of its
factors. -/
theorem frobeniusRootIdeal_mul_eq_inf (f g : R) :
    frobeniusRootIdeal R p (f * g) = frobeniusRootIdeal R p f ⊓ frobeniusRootIdeal R p g := by
  rw [frobeniusRootIdeal_eq_radical, frobeniusRootIdeal_eq_radical, frobeniusRootIdeal_eq_radical,
    ← Ideal.span_singleton_mul_span_singleton, Ideal.radical_mul]

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
the Frobenius-root ideal of a product equals the ideal product of the Frobenius-root ideals of its
factors. -/
theorem frobeniusRootIdeal_mul_eq_mul (f g : R) :
    frobeniusRootIdeal R p (f * g) = frobeniusRootIdeal R p f * frobeniusRootIdeal R p g := by
  rw [frobeniusRootIdeal_mul_eq_inf,
    (Ideal.IsRadical.mul_eq_inf p
      (frobeniusRootIdeal_isRadical f) (frobeniusRootIdeal_isRadical g)).symm]

/-- For a prime `p`, in a `p`-perfect commutative semiring `R` of exponential characteristic `p`,
`frobeniusRootIdeal R p f` is contained in `frobeniusRootIdeal R p g` if and only if
`f ∈ frobeniusRootIdeal R p g`. -/
@[scoped simp, scoped grind =]
theorem frobeniusRootIdeal_le_iff {f g : R} :
    frobeniusRootIdeal R p f ≤ frobeniusRootIdeal R p g ↔ f ∈ frobeniusRootIdeal R p g := by
  rw [frobeniusRootIdeal_eq_radical (f := f),
    (frobeniusRootIdeal_isRadical g).radical_le_iff, Ideal.span_singleton_le_iff_mem]

end Prime

end RadicalIdeal

/-! ### Structure of Noetherian perfect rings -/

namespace PerfectRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem isField_of_surjective_pow_of_isNoetherianRing {D : Type*} [CommRing D]
    [IsDomain D] [IsNoetherianRing D] {q : ℕ} (hq : 1 < q)
    (hsurj : Function.Surjective fun x : D ↦ x ^ q) : IsField D where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    let J : Ideal D := (Ideal.span {a}).radical
    have hJidem : IsIdempotentElem J :=
      isIdempotentElem_of_surjective_pow hq hsurj (Ideal.radical_isRadical _)
    rcases (J.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian J)).mp hJidem with
      hbot | htop
    · exfalso
      exact ha (Ideal.mem_bot.mp (hbot ▸ Ideal.le_radical (Ideal.mem_span_singleton_self a)))
    · obtain ⟨n, hn⟩ := (Ideal.eq_top_iff_one J).mp htop
      rw [one_pow] at hn
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hn
      exact ⟨b, mul_comm b a ▸ hb⟩

/-- An integral domain whose `p`-th power map is bijective for a prime `p` is a field if and only
if it is Noetherian. -/
theorem isField_iff_isNoetherianRing_of_isDomain (p : ℕ) [hp : Fact p.Prime] [PerfectRing R p] :
    IsField R ↔ IsNoetherianRing R := by
  refine ⟨fun hf ↦ (isNoetherianRing_iff_ideal_fg R).mpr fun I ↦ ?_, fun _ ↦
    isField_of_surjective_pow_of_isNoetherianRing hp.out.one_lt
      (PerfectRing.bijective_frobenius (R := R) (p := p)).2⟩
  by_cases hbot : I = ⊥
  · exact hbot ▸ Submodule.fg_bot
  · obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨b, hab⟩ := hf.mul_inv_cancel ha0
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr (hab ▸ I.mul_mem_right b haI)
    exact htop ▸ ⟨{1}, by simp⟩

end Domain

section Noetherian

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- In a Noetherian commutative ring whose `p`-th power map is bijective for a prime `p`, every
prime ideal is maximal. -/
theorem isMaximal_of_isPrime_of_isNoetherianRing (p : ℕ) [hp : Fact p.Prime] [PerfectRing R p]
    (P : Ideal R) [P.IsPrime] : P.IsMaximal :=
  Ideal.Quotient.maximal_of_isField P <|
    isField_of_surjective_pow_of_isNoetherianRing hp.out.one_lt
      (Ideal.Quotient.surjective_pow_of_perfectRing P)

/-- A Noetherian commutative ring whose `p`-th power map is bijective for a prime `p` has Krull
dimension at most zero. -/
theorem krullDimLE_zero_of_isNoetherianRing (p : ℕ) [Fact p.Prime] [PerfectRing R p] :
    Ring.KrullDimLE 0 R :=
  Ring.krullDimLE_zero_iff.mpr fun P _ ↦ isMaximal_of_isPrime_of_isNoetherianRing p P

/-- A Noetherian commutative ring whose `p`-th power map is bijective for a prime `p` is
Artinian. -/
theorem isArtinianRing_of_isNoetherianRing (p : ℕ) [Fact p.Prime] [PerfectRing R p] :
    IsArtinianRing R := by
  have := krullDimLE_zero_of_isNoetherianRing (R := R) p
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- In a Noetherian commutative ring whose `p`-th power map is bijective for a prime `p`, every
ideal is radical. -/
theorem forall_ideal_isRadical_of_isNoetherianRing (p : ℕ) [Fact p.Prime] [PerfectRing R p]
    (I : Ideal R) : I.IsRadical := by
  have : IsArtinianRing R := isArtinianRing_of_isNoetherianRing p
  have : IsReduced R := isReduced_of_perfectRing_prime p
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let e : R ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal := (IsArtinianRing.equivPi R).toRingEquiv
  intro x ⟨n, hxn⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero] at hxn
    exact ((Ideal.eq_top_iff_one I).mpr hxn).symm ▸ Submodule.mem_top
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let w : R := e.symm (fun m ↦ (e x m)⁻¹ ^ k)
    have hxw : x ^ (k + 1) * w = x := by
      apply e.injective
      ext m
      simp only [map_mul, map_pow, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.pow_apply, w]
      by_cases hxm : e x m = 0
      · simp [hxm, zero_pow (Nat.succ_ne_zero k)]
      · rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hxm, one_pow, mul_one]
    exact hxw ▸ I.mul_mem_right w hxn

/-- In a Noetherian commutative ring whose `p`-th power map is bijective for a prime `p`, every
ideal is generated by a single idempotent element. -/
theorem exists_isIdempotentElem_span_of_isNoetherianRing (p : ℕ) [Fact p.Prime] [PerfectRing R p]
    (I : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ I = Ideal.span {e} := by
  have hrad : I.IsRadical := forall_ideal_isRadical_of_isNoetherianRing p I
  have hidem : IsIdempotentElem I := Ideal.IsRadical.isIdempotentElem p hrad
  simpa only [Ideal.submodule_span_eq] using
    (I.isIdempotentElem_iff_of_fg (IsNoetherian.noetherian I)).mp hidem

end Noetherian

section TFAE

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

/-- For any commutative ring `R` and prime `p`, `R` is Noetherian and `p`-perfect if and only if
`R` is Artinian and `p`-perfect. -/
theorem noetherian_and_perfectRing_iff_artinian :
    IsNoetherianRing R ∧ PerfectRing R p ↔ IsArtinianRing R ∧ PerfectRing R p :=
  ⟨fun ⟨_, hperf⟩ ↦ ⟨isArtinianRing_of_isNoetherianRing p, hperf⟩,
    fun ⟨_, hperf⟩ ↦ ⟨inferInstance, hperf⟩⟩

/-- For a prime `p` and a commutative ring `R` satisfying `(p : R) = 0`, the following are
equivalent: `R` is Noetherian and `p`-perfect; `R` is Artinian and `p`-perfect; `R` is Artinian,
reduced, and has a perfect residue field at every maximal ideal. -/
theorem noetherian_tfae (hR : (p : R) = 0) :
    List.TFAE
      [IsNoetherianRing R ∧ PerfectRing R p,
       IsArtinianRing R ∧ PerfectRing R p,
       IsArtinianRing R ∧ IsReduced R ∧
         ∀ m : MaximalSpectrum R,
           @PerfectField (R ⧸ m.asIdeal) (Ideal.Quotient.field m.asIdeal)] := by
  tfae_have 1 ↔ 2 := noetherian_and_perfectRing_iff_artinian p
  tfae_have 2 → 3 := fun ⟨hart, hperf⟩ ↦
    ⟨hart, isReduced_of_perfectRing_prime p, fun m ↦
      Ideal.IsMaximal.perfectField_quotient_of_natCast_eq_zero hR m.asIdeal⟩
  tfae_have 3 → 2 := by
    rintro ⟨hart, hred, hfields⟩
    refine ⟨hart, ?_⟩
    have : ∀ m : MaximalSpectrum R, PerfectRing (R ⧸ m.asIdeal) p := fun m ↦ by
      let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
      have : PerfectField (R ⧸ m.asIdeal) := hfields m
      have : CharP (R ⧸ m.asIdeal) p :=
        (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
          rw [← map_natCast (Ideal.Quotient.mk m.asIdeal), hR, map_zero]
      have : ExpChar (R ⧸ m.asIdeal) p := .prime hp.out
      exact PerfectField.toPerfectRing (K := R ⧸ m.asIdeal) p
    let _ := Pi.instPerfectRing (ι := MaximalSpectrum R) (M := fun m ↦ R ⧸ m.asIdeal) p
    exact PaperLib.RingEquiv.perfectRing (IsArtinianRing.equivPi R).symm.toRingEquiv p
  tfae_finish

/-- For a prime `p` and a commutative ring `R` satisfying `(p : R) = 0`, `R` is Noetherian and
`p`-perfect if and only if `R` is Artinian, reduced, and has a perfect residue field at every
maximal ideal. -/
theorem noetherian_and_perfectRing_iff_artinian_isReduced_perfectField (hR : (p : R) = 0) :
    IsNoetherianRing R ∧ PerfectRing R p ↔
      IsArtinianRing R ∧ IsReduced R ∧
        ∀ m : MaximalSpectrum R,
          @PerfectField (R ⧸ m.asIdeal) (Ideal.Quotient.field m.asIdeal) :=
  (noetherian_tfae p hR).out 1 3

/-- For a prime `p` and a commutative ring `R` satisfying `(p : R) = 0`, `R` is Artinian and
`p`-perfect if and only if `R` is Artinian, reduced, and has a perfect residue field at every
maximal ideal. -/
theorem artinian_and_perfectRing_iff_isReduced_perfectField (hR : (p : R) = 0) :
    IsArtinianRing R ∧ PerfectRing R p ↔
      IsArtinianRing R ∧ IsReduced R ∧
        ∀ m : MaximalSpectrum R,
          @PerfectField (R ⧸ m.asIdeal) (Ideal.Quotient.field m.asIdeal) :=
  (noetherian_tfae p hR).out 2 3

end TFAE

/-! ### Concrete witnesses over `ZMod 2` -/

section Witnesses

private theorem isDomain_perfectClosure {K : Type*} [CommRing K] [IsDomain K] (p : ℕ)
    [hp : Fact p.Prime] [CharP K p] : IsDomain (PerfectClosure K p) := by
  have : NoZeroDivisors (PerfectClosure K p) := ⟨fun {a b} ↦
    PerfectClosure.induction_on a fun ⟨m, x⟩ ↦
      PerfectClosure.induction_on b fun ⟨n, y⟩ hab ↦ by
        rw [PerfectClosure.mk_mul_mk, PerfectClosure.zero_def, PerfectClosure.eq_iff] at hab
        have hab' : x ^ p ^ n * y ^ p ^ m = 0 := by
          simpa [iterate_frobenius, zero_pow (pow_ne_zero (m + n) hp.out.ne_zero)] using hab.symm
        rcases mul_eq_zero.mp hab' with hx | hy
        · exact Or.inl (IsNilpotent.eq_zero ⟨_, hx⟩ ▸ PerfectClosure.mk_zero_right K p m)
        · exact Or.inr (IsNilpotent.eq_zero ⟨_, hy⟩ ▸ PerfectClosure.mk_zero_right K p n)⟩
  exact NoZeroDivisors.to_isDomain (PerfectClosure K p)

/-- `ZMod 2 × ZMod 2` is a nontrivial Noetherian and Artinian `2`-perfect commutative ring that is
not an integral domain. -/
theorem isArtinianRing_and_perfectRing_zmod_two_prod :
    Nontrivial (ZMod 2 × ZMod 2) ∧
      IsNoetherianRing (ZMod 2 × ZMod 2) ∧
      IsArtinianRing (ZMod 2 × ZMod 2) ∧
      PerfectRing (ZMod 2 × ZMod 2) 2 ∧
      ¬ IsDomain (ZMod 2 × ZMod 2) := by
  have : ExpChar (ZMod 2) 2 := .prime Nat.prime_two
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun hd ↦ ?_⟩
  have hmul : ((1, 0) : ZMod 2 × ZMod 2) * (0, 1) = 0 := by ext <;> simp
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact one_ne_zero (Prod.ext_iff.mp h1).1
  · exact one_ne_zero (Prod.ext_iff.mp h2).2

/-- The perfection `PerfectClosure (Polynomial (ZMod 2)) 2` is a `2`-perfect integral domain in
which the Frobenius-root ideal of `PerfectClosure.of (Polynomial (ZMod 2)) 2 Polynomial.X` is not
finitely generated, so the ring is not Noetherian. -/
theorem not_isNoetherianRing_perfectClosure_polynomial_zmod_two :
    IsDomain (PerfectClosure (Polynomial (ZMod 2)) 2) ∧
      PerfectRing (PerfectClosure (Polynomial (ZMod 2)) 2) 2 ∧
      ¬ (TauCeti.frobeniusRootIdeal (PerfectClosure (Polynomial (ZMod 2)) 2) 2
          (PerfectClosure.of (Polynomial (ZMod 2)) 2 Polynomial.X)).FG ∧
      ¬ IsNoetherianRing (PerfectClosure (Polynomial (ZMod 2)) 2) := by
  let K := Polynomial (ZMod 2)
  let P := PerfectClosure K 2
  have hdom : IsDomain P := isDomain_perfectClosure 2
  have : ExpChar P 2 := .prime Nat.prime_two
  let J : Ideal P := TauCeti.frobeniusRootIdeal P 2 (PerfectClosure.of K 2 Polynomial.X)
  have hnotfg : ¬ J.FG := fun hfg ↦ by
    have hidem : IsIdempotentElem J :=
      TauCeti.isIdempotentElem_frobeniusRootIdeal (PerfectClosure.of K 2 Polynomial.X)
    rcases (J.isIdempotentElem_iff_eq_bot_or_top hfg).mp hidem with hbot | htop
    · have hx0 : PerfectClosure.of K 2 Polynomial.X = 0 :=
        RadicalIdeal.frobeniusRootIdeal_eq_bot_iff.mp hbot
      rw [PerfectClosure.of_apply, PerfectClosure.zero_def, PerfectClosure.eq_iff] at hx0
      exact Polynomial.X_ne_zero (by simpa using hx0)
    · obtain ⟨u, hu⟩ := (RadicalIdeal.frobeniusRootIdeal_eq_top_iff.mp htop).exists_right_inv
      obtain ⟨⟨n, q⟩, rfl⟩ := PerfectClosure.mk_surjective K 2 u
      rw [PerfectClosure.of_apply, PerfectClosure.mk_mul_mk,
        PerfectClosure.one_def, PerfectClosure.eq_iff] at hu
      simp only [zero_add, iterate_frobenius, pow_zero, pow_one, one_pow] at hu
      have heval := congr_arg (Polynomial.eval 0) hu
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (pow_ne_zero n two_ne_zero), zero_mul, Polynomial.eval_one] at heval
      exact zero_ne_one heval
  exact ⟨hdom, inferInstance, hnotfg, fun hnoeth ↦ hnotfg (hnoeth.noetherian J)⟩

/-- Over `Polynomial (ZMod 2)`, there exists an ideal (namely `Ideal.span {Polynomial.X}`) that is
radical yet not idempotent. -/
theorem exists_isRadical_not_isIdempotentElem_polynomial_zmod_two :
    ∃ I : Ideal (Polynomial (ZMod 2)), I.IsRadical ∧ ¬ IsIdempotentElem I := by
  let X0 : Polynomial (ZMod 2) := Polynomial.X
  refine ⟨Ideal.span {X0}, ?_, fun hidem ↦ ?_⟩
  · have hprime : (Ideal.span {X0}).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    exact hprime.isRadical
  · have hmem : X0 ∈ Ideal.span {X0} * Ideal.span {X0} := by
      rw [hidem.eq]
      exact Ideal.mem_span_singleton_self X0
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hcoeff := congr_arg (fun f : Polynomial (ZMod 2) ↦ f.coeff 1) hq
    simp [X0, mul_assoc] at hcoeff

end Witnesses

end PerfectRing

end PaperLib
