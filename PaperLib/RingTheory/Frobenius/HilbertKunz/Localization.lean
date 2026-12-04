module

public import PaperLib.RingTheory.Frobenius.HilbertKunz.Basic
public import PaperLib.RingTheory.Frobenius.HilbertKunz.FacetCone
public import PaperLib.RingTheory.Frobenius.HilbertKunz.MonoidAlgebra
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.RingTheory.FrobeniusSplitting.CartierTrace
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Finsupp.Fintype
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Localization of Hilbert–Kunz Multiplicity, $F$-Signature, and Strong $F$-Regularity

This module develops localization invariance of Hilbert–Kunz multiplicity and $F$-signature at
maximal ideals, permanence of $F$-finiteness (`(frobenius R p).Finite`), and strong $F$-regularity
(`PaperLib.Ring.IsStronglyFRegular`) for normal affine monoid algebras and their tensor products.

## Main definitions

* `PaperLib.Ideal.quotientLocalizationAtPrimeEquiv`: canonical ring isomorphism
  `(R ⧸ I) ≃+* (Localization.AtPrime 𝔪 ⧸ I.map (algebraMap R _))` when `𝔪 ^ N ≤ I`.
* `PaperLib.Ring.localizePowInvAddHom`: unique `q⁻¹`-linear extension of `φ : R →+ R` to any
  localization `S` of `R` at `M`.
* `PaperLib.Ring.IsStronglyFRegular`: strong $F$-regularity of a commutative ring at prime `p`.
* `PaperLib.AddMonoidAlgebra.tensorProductAlgEquiv`: `k`-algebra isomorphism
  `AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N ≃ₐ[k] AddMonoidAlgebra k (M × N)`.

## Main results

* Quotient-localization & Hilbert–Kunz:
  `PaperLib.Ideal.isUnit_quotientMk_of_mem_primeCompl`,
  `PaperLib.Ideal.length_quotient_map_localizationAtPrime`,
  `PaperLib.Ideal.map_bracketPow_maximalIdeal_localizationAtPrime`,
  `PaperLib.Ideal.hilbertKunzRatio_maximalIdeal_localizationAtPrime`,
  `PaperLib.Ideal.hasHilbertKunzMultiplicity_maximalIdeal_localizationAtPrime_iff`,
  `PaperLib.Ideal.hilbertKunzMultiplicity_maximalIdeal_localizationAtPrime`.
* $F$-finiteness permanence: `PaperLib.RingHom.finite_iterateFrobenius_of_finite`,
  `PaperLib.MvPolynomial.finite_frobenius_of_perfectField`,
  `PaperLib.Algebra.FiniteType.finite_frobenius_of_perfectField`,
  `PaperLib.Localization.finite_frobenius_of_finite`,
  `PaperLib.AddMonoidAlgebra.finite_frobenius_of_fg`.
* Localization of `p ^ e`-linear maps & $F$-signature:
  `PaperLib.Ideal.frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime_le`,
  `PaperLib.Ideal.frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime`,
  `PaperLib.Ring.fSignatureRatio_maximalIdeal_localizationAtPrime`,
  `PaperLib.Ring.hasFSignature_maximalIdeal_localizationAtPrime_iff`,
  `PaperLib.Ring.fSignature_maximalIdeal_localizationAtPrime`.
* Strong $F$-regularity: `PaperLib.Ring.IsStronglyFRegular.isReduced`,
  `PaperLib.RingEquiv.isStronglyFRegular_iff`,
  `PaperLib.AddMonoidAlgebra.isStronglyFRegular_of_saturated`,
  `PaperLib.AddMonoidAlgebra.isStronglyFRegular_tensorProduct_of_saturated`.
* Witnesses: `PaperLib.Polynomial.isMaximal_span_X_zmod`,
  `PaperLib.Polynomial.hasHilbertKunzMultiplicity_localizationAtPrime_span_X_zmod`,
  `PaperLib.Polynomial.hilbertKunzMultiplicity_localizationAtPrime_span_X_zmod`,
  `PaperLib.Polynomial.hasFSignature_localizationAtPrime_span_X_zmod`,
  `PaperLib.Polynomial.fSignature_localizationAtPrime_span_X_zmod`,
  `PaperLib.AddMonoidAlgebra.isStronglyFRegular_quadricCone_zmod`,
  `PaperLib.TrivSqZeroExt.not_isStronglyFRegular_zmod`.

## References

* P. Monsky, *The Hilbert–Kunz function*, Math. Ann. 263 (1983), 43–49.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1987.
* M. Hochster and C. Huneke, *Tight closure and strong F-regularity*,
  Mém. Soc. Math. France 38 (1989), 119–133.
* M. Hochster and C. Huneke, *F-regularity, test elements, and smooth base change*,
  Trans. Amer. Math. Soc. 346 (1994), 1–62.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Univ. Press, 1998.
* C. Huneke and G. J. Leuschke, *Two theorems about maximal Cohen–Macaulay modules*,
  Math. Ann. 324 (2002), 391–404.
* I. M. Aberbach and F. Enescu, *The structure of F-pure rings*, Math. Z. 250 (2005), 791–806.
* W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Springer, 2009.
-/

public section

open Filter Topology
open scoped TensorProduct

namespace PaperLib

/-! ### 1. Quotient-localization isomorphism and Hilbert–Kunz localization invariance -/

namespace Ideal

section QuotientLocalization

variable {R : Type*} [CommRing R]

/-- If `𝔪` is a maximal ideal of `R` and `𝔪 ^ N ≤ I` for some `N`, then every `s ∈ 𝔪.primeCompl`
maps to a unit in `R ⧸ I`. -/
theorem isUnit_quotientMk_of_mem_primeCompl {𝔪 I : Ideal R} [hmax : 𝔪.IsMaximal]
    (hpow : ∃ N : ℕ, 𝔪 ^ N ≤ I) {s : R} (hs : s ∈ 𝔪.primeCompl) :
    IsUnit (Ideal.Quotient.mk I s) := by
  obtain ⟨N, hN⟩ := hpow
  have hlt : 𝔪 < 𝔪 ⊔ Ideal.span {s} :=
    lt_of_le_of_ne le_sup_left fun heq ↦
      hs (by
        have hmem : s ∈ 𝔪 ⊔ Ideal.span {s} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)
        rwa [← heq] at hmem)
  have htop : 𝔪 ⊔ Ideal.span {s} = ⊤ := by
    by_contra hne
    exact hlt.ne (hmax.eq_of_le hne le_sup_left)
  obtain ⟨m, hm, r, hr, hmr⟩ := Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
  have hnil : (Ideal.Quotient.mk I m) ^ N = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hN (Ideal.pow_mem_pow hm N)
  have h1sub : IsUnit (1 - Ideal.Quotient.mk I m) := by
    refine isUnit_iff_exists_inv.mpr ⟨∑ k ∈ Finset.range N, (Ideal.Quotient.mk I m) ^ k, ?_⟩
    have hgeom := geom_sum_mul_neg (Ideal.Quotient.mk I m) N
    rw [mul_comm, hnil, sub_zero] at hgeom
    exact hgeom
  have heq : Ideal.Quotient.mk I s * Ideal.Quotient.mk I a = 1 - Ideal.Quotient.mk I m := by
    rw [← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, hmr, map_one]
  exact isUnit_of_mul_isUnit_left (heq ▸ h1sub)

/-- Canonical ring isomorphism `(R ⧸ I) ≃+* (Localization.AtPrime 𝔪 ⧸ I.map (algebraMap R _))`
for a maximal ideal `𝔪` and an ideal `I` containing a power `𝔪 ^ N`. -/
@[expose]
noncomputable def quotientLocalizationAtPrimeEquiv {𝔪 I : Ideal R} [𝔪.IsMaximal]
    (hpow : ∃ N : ℕ, 𝔪 ^ N ≤ I) :
    (R ⧸ I) ≃+*
      (Localization.AtPrime 𝔪 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔪))) :=
  let ι := algebraMap R (Localization.AtPrime 𝔪)
  let fwd : (R ⧸ I) →+* (Localization.AtPrime 𝔪 ⧸ I.map ι) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map ι)).comp ι) fun _ ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ι ha)
  let liftLoc : Localization.AtPrime 𝔪 →+* R ⧸ I :=
    IsLocalization.lift (M := 𝔪.primeCompl) (g := Ideal.Quotient.mk I)
      fun s ↦ isUnit_quotientMk_of_mem_primeCompl hpow s.2
  have hker : I.map ι ≤ RingHom.ker liftLoc := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change liftLoc (ι a) = 0
    rw [IsLocalization.lift_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  let inv : (Localization.AtPrime 𝔪 ⧸ I.map ι) →+* (R ⧸ I) :=
    Ideal.Quotient.lift (I.map ι) liftLoc fun _ ha ↦ hker ha
  RingEquiv.ofRingHom fwd inv
    (by
      apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext 𝔪.primeCompl
      ext r
      change fwd (liftLoc (ι r)) = Ideal.Quotient.mk (I.map ι) (ι r)
      rw [IsLocalization.lift_eq]
      rfl)
    (by
      apply Ideal.Quotient.ringHom_ext
      ext r
      change liftLoc (ι r) = Ideal.Quotient.mk I r
      rw [IsLocalization.lift_eq])

/-- Definitional formula for the forward ring homomorphism of `quotientLocalizationAtPrimeEquiv`. -/
theorem quotientLocalizationAtPrimeEquiv_def {𝔪 I : Ideal R} [𝔪.IsMaximal]
    (hpow : ∃ N : ℕ, 𝔪 ^ N ≤ I) :
    (quotientLocalizationAtPrimeEquiv hpow).toRingHom =
      Ideal.Quotient.lift I
        ((Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime 𝔪)))).comp
          (algebraMap R (Localization.AtPrime 𝔪)))
        (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime 𝔪)) ha)) := rfl

@[simp, grind =]
theorem quotientLocalizationAtPrimeEquiv_apply {𝔪 I : Ideal R} [𝔪.IsMaximal]
    (hpow : ∃ N : ℕ, 𝔪 ^ N ≤ I) (r : R) :
    quotientLocalizationAtPrimeEquiv hpow (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime 𝔪)))
        (algebraMap R (Localization.AtPrime 𝔪) r) := rfl

@[grind =]
theorem quotientLocalizationAtPrimeEquiv_symm_apply {𝔪 I : Ideal R} [𝔪.IsMaximal]
    (hpow : ∃ N : ℕ, 𝔪 ^ N ≤ I) (r : R) :
    (quotientLocalizationAtPrimeEquiv hpow).symm
        (Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime 𝔪)))
          (algebraMap R (Localization.AtPrime 𝔪) r)) =
      Ideal.Quotient.mk I r := by
  rw [← quotientLocalizationAtPrimeEquiv_apply hpow r, RingEquiv.symm_apply_apply]

private lemma length_quotient_eq_length_self {A : Type*} [CommRing A] (J : Ideal A) :
    Module.length A (A ⧸ J) = Module.length (A ⧸ J) ((A ⧸ J) ⧸ (⊥ : Ideal (A ⧸ J))) := by
  rw [Module.length_quotient, Module.length_quotient]
  apply WithBot.coe_injective
  rw [Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  let e : Set.Ici J ≃o Set.Ici (⊥ : Ideal (A ⧸ J)) :=
    { toFun := fun ⟨K, _⟩ ↦ ⟨K.map (Ideal.Quotient.mk J), Set.mem_Ici.mpr bot_le⟩
      invFun := fun ⟨L, _⟩ ↦ ⟨L.comap (Ideal.Quotient.mk J), Set.mem_Ici.mpr fun x hx ↦ by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact L.zero_mem⟩
      left_inv := fun ⟨K, hK⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hK]
      right_inv := fun ⟨L, _⟩ ↦ Subtype.ext <|
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective L
      map_rel_iff' := fun {a b} ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
        change a.1.map (Ideal.Quotient.mk J) ≤ b.1.map (Ideal.Quotient.mk J) at h
        have h' := Ideal.comap_mono (f := Ideal.Quotient.mk J) h
        rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_of_le_left a.2, sup_of_le_left b.2] at h' }
  exact Order.krullDim_eq_of_orderIso e

/-- For a maximal ideal `𝔪` and an ideal `I` with `∃ N, 𝔪 ^ N ≤ I`, the composition length of
`R ⧸ I` is preserved by localizing at `𝔪`. -/
theorem length_quotient_map_localizationAtPrime {𝔪 I : Ideal R} [𝔪.IsMaximal]
    (hpow : ∃ N : ℕ, 𝔪 ^ N ≤ I) :
    Module.length (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔪))) =
      Module.length R (R ⧸ I) := by
  let e := quotientLocalizationAtPrimeEquiv hpow
  rw [length_quotient_eq_length_self (I.map (algebraMap R (Localization.AtPrime 𝔪))),
    length_quotient_eq_length_self I]
  have h := Ideal.length_quotient_map_equiv e (⊥ : Ideal (R ⧸ I))
  rwa [Ideal.map_bot] at h

/-- Extending `𝔪.bracketPow q` to `Localization.AtPrime 𝔪` yields the `q`-th bracket power of the
local maximal ideal. -/
theorem map_bracketPow_maximalIdeal_localizationAtPrime (𝔪 : Ideal R) [𝔪.IsPrime] (q : ℕ) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)).bracketPow q =
      (𝔪.bracketPow q).map (algebraMap R (Localization.AtPrime 𝔪)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪),
    Ideal.map_bracketPow_of_isLocalization 𝔪.primeCompl (Localization.AtPrime 𝔪) 𝔪 q]

private lemma exists_pow_le_bracketPow_of_fg {𝔪 : Ideal R} (hFG : 𝔪.FG) (q : ℕ) :
    ∃ N : ℕ, 𝔪 ^ N ≤ 𝔪.bracketPow q := by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, by simp⟩
  · obtain ⟨N, _, hN⟩ := hFG.exists_pow_le_bracketPow hq
    exact ⟨N, hN⟩

/-- Localization invariance of Hilbert–Kunz ratios at a finitely generated maximal ideal `𝔪`. -/
theorem hilbertKunzRatio_maximalIdeal_localizationAtPrime (𝔪 : Ideal R) [𝔪.IsMaximal]
    (hFG : 𝔪.FG) (p d e : ℕ) :
    hilbertKunzRatio (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p d e =
      hilbertKunzRatio 𝔪 p d e := by
  rw [hilbertKunzRatio_def, hilbertKunzRatio_def,
    map_bracketPow_maximalIdeal_localizationAtPrime 𝔪 (p ^ e),
    length_quotient_map_localizationAtPrime (exists_pow_le_bracketPow_of_fg hFG (p ^ e))]

/-- Localization invariance of `HasHilbertKunzMultiplicity` at a finitely generated maximal ideal
`𝔪`. -/
theorem hasHilbertKunzMultiplicity_maximalIdeal_localizationAtPrime_iff (𝔪 : Ideal R)
    [𝔪.IsMaximal] (hFG : 𝔪.FG) (p d : ℕ) (c : ℝ) :
    HasHilbertKunzMultiplicity (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p d c ↔
      HasHilbertKunzMultiplicity 𝔪 p d c := by
  have hlen : ∀ e,
      Module.length (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸
          (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)).bracketPow (p ^ e)) =
      Module.length R (R ⧸ 𝔪.bracketPow (p ^ e)) := fun e ↦ by
    rw [map_bracketPow_maximalIdeal_localizationAtPrime 𝔪 (p ^ e),
      length_quotient_map_localizationAtPrime (exists_pow_le_bracketPow_of_fg hFG (p ^ e))]
  simp only [hasHilbertKunzMultiplicity_iff, hlen,
    show hilbertKunzRatio (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p d =
        hilbertKunzRatio 𝔪 p d from
      funext fun e ↦ hilbertKunzRatio_maximalIdeal_localizationAtPrime 𝔪 hFG p d e]

/-- Localization invariance of `hilbertKunzMultiplicity` at a finitely generated maximal ideal `𝔪`.
-/
theorem hilbertKunzMultiplicity_maximalIdeal_localizationAtPrime (𝔪 : Ideal R) [𝔪.IsMaximal]
    (hFG : 𝔪.FG) (p d : ℕ) :
    hilbertKunzMultiplicity (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p d =
      hilbertKunzMultiplicity 𝔪 p d := by
  rw [hilbertKunzMultiplicity_def, hilbertKunzMultiplicity_def,
    show hilbertKunzRatio (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p d =
        hilbertKunzRatio 𝔪 p d from
      funext fun e ↦ hilbertKunzRatio_maximalIdeal_localizationAtPrime 𝔪 hFG p d e]

end QuotientLocalization

end Ideal

/-! ### 2. $F$-finiteness permanence (`RingHom.Finite` of `frobenius`) -/

section FFiniteness

/-- If `frobenius R p` is finite, then every iterate `iterateFrobenius R p e` is finite. -/
theorem RingHom.finite_iterateFrobenius_of_finite {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]
    (hfin : (frobenius R p).Finite) (e : ℕ) : (iterateFrobenius R p e).Finite := by
  induction e with
  | zero =>
    have h0 : iterateFrobenius R p 0 = RingHom.id R :=
      RingHom.ext fun x ↦ by simp
    rw [h0]
    exact RingHom.Finite.id R
  | succ e ih =>
    have hs : iterateFrobenius R p (e + 1) = (iterateFrobenius R p e).comp (frobenius R p) :=
      RingHom.ext fun x ↦ by
        simp only [RingHom.comp_apply, iterateFrobenius_def, frobenius_def, pow_succ', pow_mul]
    rw [hs]
    exact ih.comp hfin

/-- Over a perfect field `k` of prime characteristic `p`, `frobenius (MvPolynomial σ k) p` is
finite whenever `σ` is finite. -/
theorem MvPolynomial.finite_frobenius_of_perfectField {k σ : Type*} [Field k] [Finite σ]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] :
    (frobenius (MvPolynomial σ k) p).Finite := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fintype σ := Fintype.ofFinite σ
  let A := MvPolynomial σ k
  have hp0 : (p : A) = 0 := MvPolynomial.mvPolynomial_natCast_eq_zero σ k p
  have hfinBase : Module.Finite (PaperLib.FrobeniusBase A p hp0) A :=
    Module.Finite.of_basis (MvPolynomial.frobeniusBasis (σ := σ) (k := k) (p := p))
  have halg : (algebraMap (PaperLib.FrobeniusBase A p hp0) A).Finite :=
    RingHom.finite_algebraMap.mpr hfinBase
  have hcomp : frobenius A p =
      (algebraMap (PaperLib.FrobeniusBase A p hp0) A).comp
        (PaperLib.toFrobeniusBase A p hp0).toRingHom :=
    RingHom.ext fun x ↦ by
      change x ^ p = (TauCeti.powRingHom A p hp0) ((PaperLib.toFrobeniusBase A p hp0).symm
        (PaperLib.toFrobeniusBase A p hp0 x))
      rw [RingEquiv.symm_apply_apply, TauCeti.powRingHom_apply]
  rw [hcomp]
  exact halg.comp (PaperLib.toFrobeniusBase A p hp0).finite

/-- Every finite-type commutative algebra `A` over a perfect field `k` of prime characteristic `p`
is $F$-finite: `(frobenius A p).Finite`. -/
theorem Algebra.FiniteType.finite_frobenius_of_perfectField {k A : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [PerfectRing k p] [CommRing A] [Algebra k A] [ExpChar A p]
    [hft : Algebra.FiniteType k A] : (frobenius A p).Finite := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have hcomm : (frobenius A p).comp f.toRingHom =
      f.toRingHom.comp (frobenius (MvPolynomial (Fin n) k) p) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobenius_def,
        map_pow]
  have hcomp : ((frobenius A p).comp f.toRingHom).Finite := by
    rw [hcomm]
    exact (RingHom.Finite.of_surjective f.toRingHom hf).comp
      (MvPolynomial.finite_frobenius_of_perfectField p)
  exact RingHom.Finite.of_comp_finite hcomp

/-- $F$-finiteness is preserved under localization at any submonoid `M : Submonoid R`. -/
theorem Localization.finite_frobenius_of_finite {R : Type*} [CommRing R] (M : Submonoid R)
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] [ExpChar (Localization M) p]
    (hfin : (frobenius R p).Finite) : (frobenius (Localization M) p).Finite := by
  have hloc : IsLocalization (M.map (frobenius R p)) (Localization M) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      change IsUnit (algebraMap R (Localization M) (s ^ p))
      rw [map_pow]
      exact (IsLocalization.map_units (Localization M) ⟨s, hs⟩).pow p
    · intro z
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
      refine ⟨((s : R) ^ (p - 1) * r, ⟨(s : R) ^ p, s, s.2, rfl⟩), ?_⟩
      change IsLocalization.mk' (Localization M) r s *
          algebraMap R (Localization M) ((s : R) ^ p) =
        algebraMap R (Localization M) ((s : R) ^ (p - 1) * r)
      rw [map_mul, map_pow, ← pow_sub_one_mul hp.out.ne_zero (algebraMap R (Localization M) s),
        mul_left_comm, IsLocalization.mk'_spec, map_pow]
    · intro x y hxy
      obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := M) hxy
      refine ⟨⟨(s : R) ^ p, s, s.2, rfl⟩, ?_⟩
      change (s : R) ^ p * x = (s : R) ^ p * y
      rw [← pow_sub_one_mul hp.out.ne_zero (s : R), mul_assoc, mul_assoc, hs]
  have hmap : IsLocalization.map (Localization M) (frobenius R p) (Submonoid.le_comap_map M) =
      frobenius (Localization M) p := by
    apply IsLocalization.ringHom_ext M
    exact RingHom.ext fun r ↦ by
      simp only [RingHom.comp_apply, IsLocalization.map_eq, frobenius_def, map_pow]
  rw [← hmap]
  exact RingHom.finite_localizationPreserves (frobenius R p) M (Localization M) (Localization M)
    hfin

/-- Over a perfect field `k` of prime characteristic `p`, every finitely generated commutative
additive monoid algebra `AddMonoidAlgebra k M` is $F$-finite. -/
theorem AddMonoidAlgebra.finite_frobenius_of_fg {k M : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] [AddCommMonoid M] [AddMonoid.FG M]
    [ExpChar (AddMonoidAlgebra k M) p] : (frobenius (AddMonoidAlgebra k M) p).Finite :=
  Algebra.FiniteType.finite_frobenius_of_perfectField (k := k) p

end FFiniteness

/-! ### 3. Localization of $p^{-e}$-linear maps, Frobenius splitting ideals, and $F$-signature -/

namespace Ring

section LocalizePowInv

variable {R : Type*} [CommRing R]

private lemma localizePowInv_mk'_wellDefined (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] {q : ℕ} (hq : 0 < q) (φ : R →+ R)
    (hφ : ∀ a y : R, φ (a ^ q * y) = a * φ y) {r₁ r₂ : R} {m₁ m₂ : M}
    (h : IsLocalization.mk' S r₁ m₁ = IsLocalization.mk' S r₂ m₂) :
    IsLocalization.mk' S (φ ((m₁ : R) ^ (q - 1) * r₁)) m₁ =
      IsLocalization.mk' S (φ ((m₂ : R) ^ (q - 1) * r₂)) m₂ := by
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp ((IsLocalization.mk'_eq_iff_eq).mp h)
  refine (IsLocalization.mk'_eq_iff_eq).mpr ((IsLocalization.eq_iff_exists M S).mpr ⟨c, ?_⟩)
  have heq : ((c : R) * (m₂ : R)) ^ q * ((m₁ : R) ^ (q - 1) * r₁) =
      ((c : R) * (m₁ : R)) ^ q * ((m₂ : R) ^ (q - 1) * r₂) := by
    rw [mul_pow, mul_pow, ← pow_sub_one_mul hq.ne' (c : R),
      ← pow_sub_one_mul hq.ne' (m₁ : R), ← pow_sub_one_mul hq.ne' (m₂ : R)]
    linear_combination (c : R) ^ (q - 1) * (m₁ : R) ^ (q - 1) * (m₂ : R) ^ (q - 1) * hc
  have hφeq := congrArg φ heq
  rw [hφ, hφ] at hφeq
  linear_combination hφeq

/-- Extension of a `q⁻¹`-linear additive map `φ : R →+ R` (`φ (a ^ q * y) = a * φ y`, `0 < q`)
to any localization `S` of `R` at `M`, sending `r / s ↦ φ (s ^ (q - 1) * r) / s`. -/
@[expose]
noncomputable def localizePowInvAddHom (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] {q : ℕ} (hq : 0 < q) (φ : R →+ R)
    (hφ : ∀ a y : R, φ (a ^ q * y) = a * φ y) : S →+ S :=
  let locFun : S → S := fun z ↦
    let r := (IsLocalization.exists_mk'_eq M z).choose
    let m := (IsLocalization.exists_mk'_eq M z).choose_spec.choose
    IsLocalization.mk' S (φ ((m : R) ^ (q - 1) * r)) m
  have hmk : ∀ (r : R) (m : M), locFun (IsLocalization.mk' S r m) =
      IsLocalization.mk' S (φ ((m : R) ^ (q - 1) * r)) m := fun r m ↦ by
    have hspec :=
      (IsLocalization.exists_mk'_eq M (IsLocalization.mk' S r m)).choose_spec.choose_spec
    exact localizePowInv_mk'_wellDefined M S hq φ hφ hspec
  { toFun := locFun
    map_zero' := by
      rw [← map_zero (algebraMap R S), ← IsLocalization.mk'_one (M := M) S 0, hmk]
      simp
    map_add' := fun z₁ z₂ ↦ by
      obtain ⟨r₁, m₁, rfl⟩ := IsLocalization.exists_mk'_eq M z₁
      obtain ⟨r₂, m₂, rfl⟩ := IsLocalization.exists_mk'_eq M z₂
      rw [← IsLocalization.mk'_add, hmk, hmk, hmk, ← IsLocalization.mk'_add,
        IsLocalization.mk'_eq_iff_eq]
      congr 1
      have hexp : (((m₁ * m₂ : M) : R) ^ (q - 1) * (r₁ * (m₂ : R) + r₂ * (m₁ : R))) =
          (m₂ : R) ^ q * ((m₁ : R) ^ (q - 1) * r₁) +
            (m₁ : R) ^ q * ((m₂ : R) ^ (q - 1) * r₂) := by
        rw [Submonoid.coe_mul, mul_pow, ← pow_sub_one_mul hq.ne' (m₁ : R),
          ← pow_sub_one_mul hq.ne' (m₂ : R)]
        ring
      rw [hexp, map_add, hφ, hφ, Submonoid.coe_mul]
      ring }

@[simp, grind =]
theorem localizePowInvAddHom_mk' (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] {q : ℕ} (hq : 0 < q) (φ : R →+ R)
    (hφ : ∀ a y : R, φ (a ^ q * y) = a * φ y) (r : R) (m : M) :
    localizePowInvAddHom M S hq φ hφ (IsLocalization.mk' S r m) =
      IsLocalization.mk' S (φ ((m : R) ^ (q - 1) * r)) m :=
  localizePowInv_mk'_wellDefined M S hq φ hφ
    (IsLocalization.exists_mk'_eq M (IsLocalization.mk' S r m)).choose_spec.choose_spec

@[simp, grind =]
theorem localizePowInvAddHom_algebraMap (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] {q : ℕ} (hq : 0 < q) (φ : R →+ R)
    (hφ : ∀ a y : R, φ (a ^ q * y) = a * φ y) (r : R) :
    localizePowInvAddHom M S hq φ hφ (algebraMap R S r) = algebraMap R S (φ r) := by
  rw [← IsLocalization.mk'_one (M := M) S r, localizePowInvAddHom_mk', Submonoid.coe_one,
    one_pow, one_mul, IsLocalization.mk'_one]

/-- `PaperLib.Ring.localizePowInvAddHom` preserves `q⁻¹`-linearity on the localization `S`. -/
@[grind =]
theorem localizePowInvAddHom_pow_mul (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] {q : ℕ} (hq : 0 < q) (φ : R →+ R)
    (hφ : ∀ a y : R, φ (a ^ q * y) = a * φ y) (a b : S) :
    localizePowInvAddHom M S hq φ hφ (a ^ q * b) =
      a * localizePowInvAddHom M S hq φ hφ b := by
  obtain ⟨r₁, m₁, rfl⟩ := IsLocalization.exists_mk'_eq M a
  obtain ⟨r₂, m₂, rfl⟩ := IsLocalization.exists_mk'_eq M b
  rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, localizePowInvAddHom_mk',
    localizePowInvAddHom_mk', ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
  congr 1
  have hexp : (((m₁ ^ q * m₂ : M) : R) ^ (q - 1) * (r₁ ^ q * r₂)) =
      ((m₁ : R) ^ (q - 1) * r₁) ^ q * ((m₂ : R) ^ (q - 1) * r₂) := by
    rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow, mul_pow, ← pow_mul, mul_comm q]
    ring
  rw [hexp, hφ]
  calc
    (m₁ : R) * (m₂ : R) * ((m₁ : R) ^ (q - 1) * r₁ * φ ((m₂ : R) ^ (q - 1) * r₂)) =
        ((m₁ : R) ^ (q - 1) * (m₁ : R)) * (m₂ : R) * (r₁ * φ ((m₂ : R) ^ (q - 1) * r₂)) := by ring
    _ = (((m₁ ^ q * m₂ : M) : R) * (r₁ * φ ((m₂ : R) ^ (q - 1) * r₂))) := by
        rw [pow_sub_one_mul hq.ne' (m₁ : R), Submonoid.coe_mul, SubmonoidClass.coe_pow]

/-- Uniqueness of the `q⁻¹`-linear extension `PaperLib.Ring.localizePowInvAddHom` commuting with
`algebraMap R S`. -/
theorem localizePowInvAddHom_unique (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] {q : ℕ} (hq : 0 < q) (φ : R →+ R)
    (hφ : ∀ a y : R, φ (a ^ q * y) = a * φ y) {ψ : S →+ S}
    (hψ_lin : ∀ a b : S, ψ (a ^ q * b) = a * ψ b)
    (hψ_map : ∀ r : R, ψ (algebraMap R S r) = algebraMap R S (φ r)) :
    ψ = localizePowInvAddHom M S hq φ hφ := by
  ext z
  obtain ⟨r, m, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [localizePowInvAddHom_mk']
  apply (IsLocalization.map_units S m).mul_left_cancel
  have hspec : algebraMap R S ((m : R) ^ (q - 1) * r) =
      (algebraMap R S (m : R)) ^ q * IsLocalization.mk' S r m := by
    rw [map_mul, map_pow, ← pow_sub_one_mul hq.ne' (algebraMap R S (m : R)), mul_assoc,
      IsLocalization.mk'_spec' S r m]
  rw [IsLocalization.mk'_spec' S _ m, ← hψ_map, hspec, hψ_lin]

end LocalizePowInv

end Ring

/-! ### Localization of Frobenius splitting ideals and $F$-signature -/

section FrobeniusSplittingLocalization

private structure FrobPush (R : Type*) (p e : ℕ) where
  val : R

private def frobPushEquiv (R : Type*) (p e : ℕ) : FrobPush R p e ≃ R where
  toFun := FrobPush.val
  invFun := FrobPush.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private instance instAddCommGroupFrobPush {R : Type*} [AddCommGroup R] (p e : ℕ) :
    AddCommGroup (FrobPush R p e) :=
  (frobPushEquiv R p e).addCommGroup

private def frobPushAddEquiv (R : Type*) [AddCommGroup R] (p e : ℕ) : FrobPush R p e ≃+ R where
  toEquiv := frobPushEquiv R p e
  map_add' _ _ := rfl

private instance instModuleFrobPush {R : Type*} [CommRing R] (p e : ℕ) [ExpChar R p] :
    Module R (FrobPush R p e) :=
  @AddEquiv.module R (FrobPush R p e) R _ _ _
    (iterateFrobenius R p e).toAlgebra.toModule (frobPushAddEquiv R p e)

private lemma frobPush_add_val {R : Type*} [AddCommGroup R] {p e : ℕ}
    (x y : FrobPush R p e) : (x + y).val = x.val + y.val := rfl

private lemma frobPush_smul_val {R : Type*} [CommRing R] {p e : ℕ} [ExpChar R p]
    (a : R) (x : FrobPush R p e) : (a • x).val = a ^ (p ^ e) * x.val := by
  change (iterateFrobenius R p e a) * x.val = a ^ (p ^ e) * x.val
  rw [iterateFrobenius_def]

private lemma frobPush_smul_mk {R : Type*} [CommRing R] {p e : ℕ} [ExpChar R p]
    (a y : R) : a • (⟨y⟩ : FrobPush R p e) = ⟨a ^ (p ^ e) * y⟩ := by
  cases h : a • (⟨y⟩ : FrobPush R p e) with
  | mk v =>
    have hv := frobPush_smul_val (p := p) (e := e) a ⟨y⟩
    rw [h] at hv
    exact congrArg FrobPush.mk hv

private lemma module_finite_frobPush {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]
    (hfin : (frobenius R p).Finite) (e : ℕ) : Module.Finite R (FrobPush R p e) := by
  have hite : (iterateFrobenius R p e).Finite :=
    RingHom.finite_iterateFrobenius_of_finite hfin e
  obtain ⟨⟨s, hs⟩⟩ := hite
  let emb : R ↪ FrobPush R p e := ⟨FrobPush.mk, fun _ _ h ↦ congrArg FrobPush.val h⟩
  let T : Finset (FrobPush R p e) := s.map emb
  refine Module.finite_def.mpr ⟨T, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x⟩ _
  have hx :
      x ∈ @Submodule.span R R _ _ (iterateFrobenius R p e).toAlgebra.toModule (s : Set R) := by
    rw [hs]; trivial
  refine @Submodule.span_induction R R _ _ (iterateFrobenius R p e).toAlgebra.toModule (s : Set R)
    (fun y _ ↦ (⟨y⟩ : FrobPush R p e) ∈ Submodule.span R (T : Set (FrobPush R p e)))
    (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hy, rfl⟩)))
    (Submodule.zero_mem _)
    (fun y z _ _ hy hz ↦ Submodule.add_mem _ hy hz)
    (fun a y _ hy ↦ by
      have hsm : a • (⟨y⟩ : FrobPush R p e) = ⟨(iterateFrobenius R p e) a * y⟩ := by
        rw [frobPush_smul_mk]
        exact congrArg FrobPush.mk (by rw [iterateFrobenius_def])
      exact hsm ▸ Submodule.smul_mem _ a hy)
    x hx

namespace Ideal

variable {R : Type*} [CommRing R]

/-- General localization inclusion for Frobenius splitting ideals at any prime ideal `𝔪` and
`0 < p`: `frobeniusSplittingIdeal (maximalIdeal (Localization.AtPrime 𝔪)) p e ≤
(frobeniusSplittingIdeal 𝔪 p e).map (algebraMap R _)`. -/
theorem frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime_le (𝔪 : Ideal R) [𝔪.IsPrime]
    {p : ℕ} (hp : 0 < p) (e : ℕ) :
    frobeniusSplittingIdeal (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p e ≤
      (frobeniusSplittingIdeal 𝔪 p e).map (algebraMap R (Localization.AtPrime 𝔪)) := by
  intro z hz
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪.primeCompl z
  have hr : r ∈ frobeniusSplittingIdeal 𝔪 p e := by
    intro φ hφ
    have hq : 0 < p ^ e := pow_pos hp e
    let φₘ := Ring.localizePowInvAddHom 𝔪.primeCompl (Localization.AtPrime 𝔪) hq φ hφ
    have hlin : ∀ a b, φₘ (a ^ (p ^ e) * b) = a * φₘ b :=
      Ring.localizePowInvAddHom_pow_mul 𝔪.primeCompl (Localization.AtPrime 𝔪) hq φ hφ
    have hrz : algebraMap R (Localization.AtPrime 𝔪) r ∈
        frobeniusSplittingIdeal (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p e := by
      rw [← IsLocalization.mk'_spec' (Localization.AtPrime 𝔪) r s]
      exact Ideal.mul_mem_left _ _ hz
    have hmem : algebraMap R (Localization.AtPrime 𝔪) (φ r) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
      rw [← Ring.localizePowInvAddHom_algebraMap 𝔪.primeCompl (Localization.AtPrime 𝔪) hq φ hφ r]
      exact hrz φₘ hlin
    have hunder : φ r ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)).under R := hmem
    rwa [Localization.AtPrime.under_maximalIdeal] at hunder
  have hu : IsUnit (algebraMap R (Localization.AtPrime 𝔪) (s : R)) :=
    IsLocalization.map_units (Localization.AtPrime 𝔪) s
  rw [← Ideal.unit_mul_mem_iff_mem _ hu, IsLocalization.mk'_spec' (Localization.AtPrime 𝔪) r s]
  exact Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime 𝔪)) hr

/-- Over an $F$-finite Noetherian commutative ring of prime characteristic `p`, Frobenius splitting
ideals commute with localization at any prime ideal `𝔪`. -/
theorem frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime [IsNoetherianRing R]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] (hfin : (frobenius R p).Finite)
    (𝔪 : Ideal R) [𝔪.IsPrime] (e : ℕ) :
    frobeniusSplittingIdeal (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p e =
      (frobeniusSplittingIdeal 𝔪 p e).map (algebraMap R (Localization.AtPrime 𝔪)) := by
  refine le_antisymm
    (frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime_le 𝔪 hp.out.pos e) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro x hx ψ hψ
  let ι := algebraMap R (Localization.AtPrime 𝔪)
  have _ : Module.Finite R (FrobPush R p e) := module_finite_frobPush hfin e
  have _ : Module.FinitePresentation R (FrobPush R p e) :=
    Module.finitePresentation_of_finite R (FrobPush R p e)
  let g : FrobPush R p e →ₗ[R] Localization.AtPrime 𝔪 :=
    { toFun := fun y ↦ ψ (ι y.val)
      map_add' := fun y₁ y₂ ↦ by
        rw [frobPush_add_val, map_add, map_add]
      map_smul' := fun a y ↦ by
        rw [frobPush_smul_val, map_mul, map_pow, hψ, RingHom.id_apply, Algebra.smul_def] }
  obtain ⟨h, s, hs⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    𝔪.primeCompl (Algebra.linearMap R (Localization.AtPrime 𝔪)) g
  let φ : R →+ R :=
    { toFun := fun y ↦ h ⟨y⟩
      map_zero' := h.map_zero
      map_add' := fun y₁ y₂ ↦ h.map_add ⟨y₁⟩ ⟨y₂⟩ }
  have hlin : ∀ a y : R, φ (a ^ (p ^ e) * y) = a * φ y := fun a y ↦ by
    change h ⟨a ^ (p ^ e) * y⟩ = a * h ⟨y⟩
    rw [← frobPush_smul_mk (p := p) (e := e) a y, h.map_smul, smul_eq_mul]
  have hxs : φ x ∈ 𝔪 := hx φ hlin
  have heval : ι (φ x) = ι (s : R) * ψ (ι x) := by
    have hx' := LinearMap.congr_fun hs (⟨x⟩ : FrobPush R p e)
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.smul_apply,
      Submonoid.smul_def, Algebra.smul_def] at hx'
    exact hx'
  have hmem : ι (s : R) * ψ (ι x) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
    rw [← heval, ← Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪)]
    exact Ideal.mem_map_of_mem ι hxs
  exact (Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.map_units (Localization.AtPrime 𝔪) s)).mp hmem

end Ideal

namespace Ring

variable {R : Type*} [CommRing R]

private lemma exists_pow_le_frobeniusSplittingIdeal [IsNoetherianRing R] {p : ℕ} [hp : Fact p.Prime]
    (𝔪 : Ideal R) (e : ℕ) : ∃ N : ℕ, 𝔪 ^ N ≤ Ideal.frobeniusSplittingIdeal 𝔪 p e := by
  obtain ⟨N, _, hN⟩ := 𝔪.fg_of_isNoetherianRing.exists_pow_le_bracketPow
    (pow_pos hp.out.pos e).ne'
  exact ⟨N, hN.trans (Ideal.bracketPow_le_frobeniusSplittingIdeal 𝔪 p e)⟩

/-- Localization invariance of $F$-signature ratios at a maximal ideal `𝔪` of an $F$-finite
Noetherian ring of prime characteristic `p`. -/
theorem fSignatureRatio_maximalIdeal_localizationAtPrime [IsNoetherianRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (hfin : (frobenius R p).Finite) (𝔪 : Ideal R) [𝔪.IsMaximal]
    (d e : ℕ) :
    fSignatureRatio p d e (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) =
      fSignatureRatio p d e 𝔪 := by
  rw [fSignatureRatio_def, fSignatureRatio_def,
    Ideal.frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime hfin 𝔪 e,
    Ideal.length_quotient_map_localizationAtPrime (exists_pow_le_frobeniusSplittingIdeal 𝔪 e)]

/-- Localization invariance of `PaperLib.Ring.HasFSignature` at a maximal ideal `𝔪` of an
$F$-finite Noetherian ring of prime characteristic `p`. -/
theorem hasFSignature_maximalIdeal_localizationAtPrime_iff [IsNoetherianRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (hfin : (frobenius R p).Finite) (𝔪 : Ideal R) [𝔪.IsMaximal]
    (d : ℕ) (c : ℝ) :
    HasFSignature p d (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) c ↔
      HasFSignature p d 𝔪 c := by
  have hlen : ∀ e,
      Module.length (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸
          Ideal.frobeniusSplittingIdeal (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p e) =
      Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal 𝔪 p e) := fun e ↦ by
    rw [Ideal.frobeniusSplittingIdeal_maximalIdeal_localizationAtPrime hfin 𝔪 e,
      Ideal.length_quotient_map_localizationAtPrime (exists_pow_le_frobeniusSplittingIdeal 𝔪 e)]
  simp only [hasFSignature_iff, hlen,
    show (fun e ↦ fSignatureRatio p d e (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))) =
        (fun e ↦ fSignatureRatio p d e 𝔪) from
      funext fun e ↦ fSignatureRatio_maximalIdeal_localizationAtPrime hfin 𝔪 d e]

/-- Localization invariance of `PaperLib.Ring.fSignature` at a maximal ideal `𝔪` of an $F$-finite
Noetherian ring of prime characteristic `p`. -/
theorem fSignature_maximalIdeal_localizationAtPrime [IsNoetherianRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (hfin : (frobenius R p).Finite) (𝔪 : Ideal R) [𝔪.IsMaximal]
    (d : ℕ) :
    fSignature p d (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) =
      fSignature p d 𝔪 := by
  rw [fSignature_def, fSignature_def,
    show (fun e ↦ fSignatureRatio p d e (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))) =
        (fun e ↦ fSignatureRatio p d e 𝔪) from
      funext fun e ↦ fSignatureRatio_maximalIdeal_localizationAtPrime hfin 𝔪 d e]

end Ring

end FrobeniusSplittingLocalization

/-! ### 4. Strong $F$-regularity and normal affine monoid algebras -/

namespace Ring

section StronglyFRegular

/-- A commutative ring `R` is **strongly $F$-regular** at `p` if `p` is prime, `R` is Noetherian
with `(p : R) = 0`, and every element `c : R` outside all minimal primes admits `e > 0` and a
`p ^ e`-linear additive map `φ : R →+ R` sending `c` to `1`. -/
@[expose]
def IsStronglyFRegular (R : Type*) [CommRing R] (p : ℕ) : Prop :=
  p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧
    ∀ c : R, (∀ q ∈ minimalPrimes R, c ∉ q) →
      ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧
        (∀ r s : R, φ (r ^ (p ^ e) * s) = r * φ s) ∧ φ c = 1

/-- Definitional expansion of `PaperLib.Ring.IsStronglyFRegular`. -/
theorem isStronglyFRegular_def (R : Type*) [CommRing R] (p : ℕ) :
    IsStronglyFRegular R p =
      (p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧
        ∀ c : R, (∀ q ∈ minimalPrimes R, c ∉ q) →
          ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧
            (∀ r s : R, φ (r ^ (p ^ e) * s) = r * φ s) ∧ φ c = 1) := rfl

@[grind =]
theorem isStronglyFRegular_iff (R : Type*) [CommRing R] (p : ℕ) :
    IsStronglyFRegular R p ↔
      p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧
        ∀ c : R, (∀ q ∈ minimalPrimes R, c ∉ q) →
          ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧
            (∀ r s : R, φ (r ^ (p ^ e) * s) = r * φ s) ∧ φ c = 1 := Iff.rfl

/-- Every strongly $F$-regular commutative ring is reduced. -/
theorem IsStronglyFRegular.isReduced {R : Type*} [CommRing R] {p : ℕ}
    (h : IsStronglyFRegular R p) : IsReduced R := by
  obtain ⟨hp, _, _, hsplit⟩ := h
  obtain ⟨e, φ, he, hlin, h1⟩ := hsplit 1 fun q hq hmem ↦
    hq.1.1.ne_top (Ideal.eq_top_of_isUnit_mem q hmem isUnit_one)
  have hsq : ∀ x : R, x ^ 2 = 0 → x = 0 := fun x hx ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      (le_trans hp.two_le (Nat.le_self_pow he.ne' p))
    calc x = x * φ 1 := by rw [h1, mul_one]
      _ = φ (x ^ (p ^ e) * 1) := (hlin x 1).symm
      _ = 0 := by rw [hm, pow_add, hx, zero_mul, zero_mul, map_zero]
  suffices ∀ n (x : R), x ^ n = 0 → x = 0 from ⟨fun x ⟨n, hn⟩ ↦ this n x hn⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn
    rcases n with _ | _ | k
    · exact (subsingleton_iff_zero_eq_one.mp
        (by simpa [pow_zero, eq_comm] using hxn)).elim x 0
    · simpa using hxn
    · have h2 : (x ^ (k + 1)) ^ 2 = 0 := by
        rw [← pow_mul, show (k + 1) * 2 = (k + 2) + k by omega, pow_add, hxn, zero_mul]
      exact ih (k + 1) (by omega) x (hsq _ h2)

end StronglyFRegular

end Ring

private lemma ringEquiv_isStronglyFRegular_mp {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (f : R ≃+* S) (h : Ring.IsStronglyFRegular R p) : Ring.IsStronglyFRegular S p := by
  obtain ⟨hp, hnoeth, hchar, hsplit⟩ := h
  refine ⟨hp, isNoetherianRing_of_ringEquiv R f,
    by rw [← map_natCast (f : R →+* S) p, hchar, map_zero], fun c hc ↦ ?_⟩
  have hsymm : ∀ q ∈ minimalPrimes R, f.symm c ∉ q := by
    intro q hq hmem
    have hq_map : q.map (f : R →+* S) ∈ minimalPrimes S := by
      rw [minimalPrimes_eq_minimals] at hq ⊢
      have : q.IsPrime := hq.1
      refine ⟨Ideal.map_isPrime_of_equiv f, fun r hr hle ↦ ?_⟩
      have hcomap_le : r.comap (f : R →+* S) ≤ q := by
        intro x hx
        have hfx : f x ∈ q.map (f : R →+* S) := hle hx
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective (f : R →+* S) f.surjective).mp hfx
        rwa [← f.injective hyx]
      have hq_le : q ≤ r.comap (f : R →+* S) := hq.2 (hr.comap (f : R →+* S)) hcomap_le
      exact Ideal.map_le_iff_le_comap.mpr hq_le
    exact hc _ hq_map (by simpa using Ideal.mem_map_of_mem (f : R →+* S) hmem)
  obtain ⟨e, φ, he, hlin, h1⟩ := hsplit (f.symm c) hsymm
  refine ⟨e, f.toAddEquiv.toAddMonoidHom.comp (φ.comp f.symm.toAddEquiv.toAddMonoidHom),
    he, fun r s ↦ ?_, ?_⟩
  · change f (φ (f.symm (r ^ (p ^ e) * s))) = r * f (φ (f.symm s))
    rw [map_mul, map_pow, hlin, map_mul, f.apply_symm_apply]
  · change f (φ (f.symm c)) = 1
    rw [h1, map_one]

/-- Strong $F$-regularity is invariant under ring isomorphisms. -/
theorem RingEquiv.isStronglyFRegular_iff {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (f : R ≃+* S) : Ring.IsStronglyFRegular R p ↔ Ring.IsStronglyFRegular S p :=
  ⟨ringEquiv_isStronglyFRegular_mp f, ringEquiv_isStronglyFRegular_mp f.symm⟩

namespace AddMonoidAlgebra

open _root_.AddMonoidAlgebra

section TensorProductAlgEquiv

variable (k : Type*) [CommSemiring k] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The `k`-algebra isomorphism `k[M] ⊗[k] k[N] ≃ₐ[k] k[M × N]` upgrading
`AddMonoidAlgebra.tensorEquiv`. -/
@[expose]
noncomputable def tensorProductAlgEquiv :
    (AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N) ≃ₐ[k] AddMonoidAlgebra k (M × N) :=
  AlgEquiv.ofLinearEquiv (tensorEquiv k)
    (by
      change tensorEquiv k (single (0 : M) (1 : k) ⊗ₜ[k] single (0 : N) (1 : k)) = 1
      rw [tensorEquiv_single_tmul_single, mul_one, one_def]
      rfl)
    (fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ ih₁ ih₂ => simp [add_mul, map_add, ih₁, ih₂]
      | tmul f₁ g₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ih₁ ih₂ => simp [mul_add, map_add, ih₁, ih₂]
        | tmul f₂ g₂ =>
          induction f₁ using induction_linear with
          | zero => simp
          | add a₁ a₂ ih₁ ih₂ =>
            rw [TensorProduct.add_tmul, add_mul, map_add, ih₁, ih₂, map_add, add_mul]
          | single m₁ r₁ =>
            induction g₁ using induction_linear with
            | zero => simp
            | add b₁ b₂ ih₁ ih₂ =>
              rw [TensorProduct.tmul_add, add_mul, map_add, ih₁, ih₂, map_add, add_mul]
            | single n₁ s₁ =>
              induction f₂ using induction_linear with
              | zero => simp
              | add a₁ a₂ ih₁ ih₂ =>
                rw [TensorProduct.add_tmul, mul_add, map_add, ih₁, ih₂, map_add, mul_add]
              | single m₂ r₂ =>
                induction g₂ using induction_linear with
                | zero => simp
                | add b₁ b₂ ih₁ ih₂ =>
                  rw [TensorProduct.tmul_add, mul_add, map_add, ih₁, ih₂, map_add, mul_add]
                | single n₂ s₂ =>
                  simp only [Algebra.TensorProduct.tmul_mul_tmul, single_mul_single,
                    tensorEquiv_single_tmul_single, Prod.mk_add_mk]
                  congr 1; ring)

/-- Definitional expansion of `PaperLib.AddMonoidAlgebra.tensorProductAlgEquiv`. -/
theorem tensorProductAlgEquiv_def (x : AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N) :
    tensorProductAlgEquiv k x = tensorEquiv k x := rfl

@[simp, grind =]
theorem tensorProductAlgEquiv_tmul_single (m : M) (r₁ : k) (n : N) (r₂ : k) :
    tensorProductAlgEquiv k (single m r₁ ⊗ₜ[k] single n r₂) = single (m, n) (r₁ * r₂) :=
  tensorEquiv_single_tmul_single m r₁ n r₂

@[simp, grind =]
theorem tensorProductAlgEquiv_symm_single (mn : M × N) (r : k) :
    (tensorProductAlgEquiv k).symm (single mn r) = single mn.1 r ⊗ₜ[k] single mn.2 1 := by
  apply (tensorProductAlgEquiv k (M := M) (N := N)).injective
  rw [AlgEquiv.apply_symm_apply, tensorProductAlgEquiv_tmul_single, mul_one]

end TensorProductAlgEquiv

section ToricStronglyFRegular

private lemma uniqueSums_addSubmonoid_fin_int {d : ℕ} (S : AddSubmonoid (Fin d → ℤ)) :
    UniqueSums S := by
  let f : S →+ (Fin d →₀ ℤ) :=
    { toFun := fun u ↦ Finsupp.equivFunOnFinite.symm u.1
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  have hf : Function.Injective f := fun u v huv ↦ Subtype.ext <|
    Finsupp.equivFunOnFinite.symm.injective huv
  exact UniqueSums.of_injective_addHom f.toAddHom hf inferInstance

private lemma exists_splitting_hom_eq_one_of_large_exp {k : Type*} [Field k] {p d : ℕ}
    [ExpChar k p] {S : AddSubmonoid (Fin d → ℤ)} {e : ℕ} {f : AddMonoidAlgebra k S} {u : S}
    (huP : ∀ w : Fin d → ℤ, u.1 + ((p ^ e : ℕ) : ℤ) • w ∈ S → w ∈ S)
    (hsep : ∀ v ∈ f.coeff.support, v ≠ u →
      ¬ ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w)
    (hc : f.coeff u ≠ 0) :
    ∃ φ : AddMonoidAlgebra k S →+ AddMonoidAlgebra k S,
      (∀ a y : AddMonoidAlgebra k S, φ (a ^ (p ^ e) * y) = a * φ y) ∧ φ f = 1 := by
  classical
  have _ : ExpChar (AddMonoidAlgebra k S) p := expChar_addMonoidAlgebra k S p
  have hqpos : 0 < p ^ e := expChar_pow_pos k p e
  have hqZne : ((p ^ e : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hqpos.ne'
  obtain ⟨α, hα_lin, hα_one⟩ := Field.exists_addMonoidHom_frobenius_apply_one p e hc
  have huniq : ∀ {v w₁ w₂ : Fin d → ℤ},
      v = u.1 + ((p ^ e : ℕ) : ℤ) • w₁ → v = u.1 + ((p ^ e : ℕ) : ℤ) • w₂ → w₁ = w₂ :=
    fun h1 h2 ↦ funext fun i ↦ Int.eq_of_mul_eq_mul_left hqZne
      (congr_fun (add_left_cancel (h1.symm.trans h2)) i)
  let term : S → k → AddMonoidAlgebra k S := fun v c ↦
    if h : ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w then
      single ⟨h.choose, huP h.choose (h.choose_spec ▸ v.2)⟩ (α c)
    else 0
  have hterm0 : ∀ v, term v 0 = 0 := fun v ↦ by dsimp only [term]; split_ifs <;> simp
  let φ : AddMonoidAlgebra k S →+ AddMonoidAlgebra k S :=
    ⟨⟨fun g ↦ g.coeff.sum term, by simp⟩, fun g₁ g₂ ↦
      Finsupp.sum_add_index' hterm0 fun v c₁ c₂ ↦ by
        dsimp only [term]; split_ifs <;> simp [map_add, single_add]⟩
  have hφ_single : ∀ v c, φ (single v c) = term v c := fun v c ↦
    Finsupp.sum_single_index (hterm0 v)
  refine ⟨φ, fun a ↦ ?_, ?_⟩
  · induction a using AddMonoidAlgebra.induction_linear with
    | zero => intro y; rw [zero_pow hqpos.ne', zero_mul, map_zero, zero_mul]
    | add a₁ a₂ ih₁ ih₂ =>
      intro y; rw [add_pow_expChar_pow a₁ a₂ p e, add_mul, map_add, ih₁ y, ih₂ y, add_mul]
    | single t r =>
      intro y
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
      | single v c =>
        rw [single_pow, single_mul_single, hφ_single, hφ_single]
        have hiff : (∃ w' : Fin d → ℤ, ((p ^ e) • t + v).1 = u.1 + ((p ^ e : ℕ) : ℤ) • w') ↔
            ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w :=
          ⟨fun ⟨w', hw'⟩ ↦ ⟨w' - t.1, funext fun i ↦ by
              have hi : (p ^ e : ℕ) * t.1 i + v.1 i = u.1 i + (p ^ e : ℕ) * w' i :=
                congr_fun hw' i
              change v.1 i = u.1 i + (p ^ e : ℕ) * (w' i - t.1 i); linarith⟩,
            fun ⟨w, hw⟩ ↦ ⟨t.1 + w, funext fun i ↦ by
              have hi : v.1 i = u.1 i + (p ^ e : ℕ) * w i := congr_fun hw i
              change (p ^ e : ℕ) * t.1 i + v.1 i = u.1 i + (p ^ e : ℕ) * (t.1 i + w i); linarith⟩⟩
        by_cases hv : ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w
        · have htv := hiff.mpr hv
          simp only [term, htv, hv, ↓reduceDIte, single_mul_single, hα_lin]
          congr 1; apply Subtype.ext; refine huniq htv.choose_spec (funext fun i ↦ ?_)
          have hi : v.1 i = u.1 i + (p ^ e : ℕ) * hv.choose i := congr_fun hv.choose_spec i
          change (p ^ e : ℕ) * t.1 i + v.1 i = u.1 i + (p ^ e : ℕ) * (t.1 i + hv.choose i)
          linarith
        · simp only [term, mt hiff.mp hv, hv, ↓reduceDIte, mul_zero]
  · change f.coeff.sum term = 1
    rw [Finsupp.sum, Finset.sum_eq_single u]
    · have huex : ∃ w : Fin d → ℤ, u.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w := ⟨0, by simp⟩
      simp only [term, huex, ↓reduceDIte]
      have hsub : (⟨huex.choose, huP huex.choose (huex.choose_spec ▸ u.2)⟩ : S) = 0 :=
        Subtype.ext (huniq huex.choose_spec (by simp))
      rw [hsub, hα_one, one_def]
    · intro v hv hvu
      simp only [term, hsep v hv hvu, ↓reduceDIte]
    · intro hu; exact absurd (Finsupp.mem_support_iff.mpr hc) hu

/-- **Normal affine monoid algebras are strongly $F$-regular**: for any field `k` of prime
characteristic `p` (perfect or imperfect) and any finitely generated, saturated, full-rank lattice
submonoid `S : AddSubmonoid (Fin d → ℤ)`, `AddMonoidAlgebra k S` is strongly $F$-regular. -/
theorem isStronglyFRegular_of_saturated {k : Type*} [Field k] {p d : ℕ} [hp : Fact p.Prime]
    [CharP k p] {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    Ring.IsStronglyFRegular (AddMonoidAlgebra k S) p := by
  classical
  have _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hFG
  have _ : Algebra.FiniteType k (AddMonoidAlgebra k S) := AddMonoidAlgebra.finiteType_of_fg k S
  have _ : IsNoetherianRing (AddMonoidAlgebra k S) :=
    Algebra.FiniteType.isNoetherianRing k (AddMonoidAlgebra k S)
  have _ : UniqueSums S := uniqueSums_addSubmonoid_fin_int S
  have _ : IsDomain (AddMonoidAlgebra k S) := inferInstance
  have hp0 : (p : AddMonoidAlgebra k S) = 0 := by
    rw [← map_natCast (algebraMap k (AddMonoidAlgebra k S)) p, CharP.cast_eq_zero k p, map_zero]
  refine ⟨hp.out, inferInstance, hp0, fun c hc ↦ ?_⟩
  have hc0 : c ≠ 0 := by
    intro h0
    have hbot : (⊥ : Ideal (AddMonoidAlgebra k S)) ∈ minimalPrimes (AddMonoidAlgebra k S) := by
      rw [IsDomain.minimalPrimes_eq_singleton_bot]
      exact Set.mem_singleton _
    exact hc ⊥ hbot (h0 ▸ Ideal.zero_mem ⊥)
  have hsupp : c.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h; exact hc0 (by ext m; exact congr_fun (congrArg DFunLike.coe h) m))
  obtain ⟨u, hu⟩ := hsupp
  obtain ⟨M, _, hCone, hPF⟩ := exists_primitive_facets_realCone hFG hSat hFull
  let B₁ : ℕ := M.sup fun a ↦ (∑ i : Fin d, a i * u.1 i).toNat
  let B₂ : ℕ := c.coeff.support.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v.1 i - u.1 i).natAbs
  let e : ℕ := max B₁ B₂ + 1
  have hepos : 0 < e := Nat.succ_pos _
  have hqgt : max B₁ B₂ < p ^ e :=
    lt_trans (Nat.lt_succ_self _)
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le e))
  have hqpos : 0 < p ^ e := pow_pos hp.out.pos e
  have hqRpos : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr hqpos
  have hu_in_PF : (fun i ↦ (u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ)) ∈ fSignaturePolytope S := by
    rw [hPF]
    intro a ha
    have hnnR : 0 ≤ ∑ i : Fin d, (a i : ℝ) * (u.1 i : ℝ) :=
      (hCone _).mp (intCast_mem_realCone u.2) a ha
    have hnnZ : 0 ≤ ∑ i : Fin d, a i * u.1 i := by exact_mod_cast hnnR
    have hsum : ∑ i : Fin d, (a i : ℝ) * ((u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ)) =
        ((∑ i : Fin d, a i * u.1 i : ℤ) : ℝ) / ((p ^ e : ℕ) : ℝ) := by
      rw [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [hsum]
    refine ⟨div_nonneg (by exact_mod_cast hnnZ) hqRpos.le, ?_⟩
    rw [div_lt_one hqRpos]
    have hleB : (∑ i : Fin d, a i * u.1 i).toNat ≤ B₁ :=
      Finset.le_sup (f := fun a' ↦ (∑ i : Fin d, a' i * u.1 i).toNat) ha
    have hltq : (∑ i : Fin d, a i * u.1 i).toNat < p ^ e :=
      lt_of_le_of_lt (hleB.trans (le_max_left B₁ B₂)) hqgt
    have hltZ : ∑ i : Fin d, a i * u.1 i < ((p ^ e : ℕ) : ℤ) := by
      have hcast : ((∑ i : Fin d, a i * u.1 i).toNat : ℤ) = ∑ i : Fin d, a i * u.1 i :=
        Int.toNat_of_nonneg hnnZ
      rw [← hcast]
      exact Int.ofNat_lt.mpr hltq
    exact_mod_cast hltZ
  have huP : ∀ w : Fin d → ℤ, u.1 + ((p ^ e : ℕ) : ℤ) • w ∈ S → w ∈ S := fun w hw ↦ by
    have hscale : ((p ^ e : ℕ) : ℝ) •
        ((fun i ↦ (u.1 i : ℝ) / ((p ^ e : ℕ) : ℝ)) + fun i ↦ (w i : ℝ)) =
        fun i ↦ ((u.1 + ((p ^ e : ℕ) : ℤ) • w) i : ℝ) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
      rw [mul_div_cancel₀ _ hqRpos.ne']; push_cast; ring
    exact hu_in_PF.2 w ((smul_mem_realCone_iff hqRpos).mp (hscale.symm ▸ intCast_mem_realCone hw))
  have hsep : ∀ v ∈ c.coeff.support, v ≠ u →
      ¬ ∃ w : Fin d → ℤ, v.1 = u.1 + ((p ^ e : ℕ) : ℤ) • w := by
    rintro v hv hvu ⟨w, hw⟩
    have hne : ∃ i : Fin d, v.1 i ≠ u.1 i := by
      by_contra hall; push Not at hall
      exact hvu (Subtype.ext (funext hall))
    obtain ⟨i, hi⟩ := hne
    have hwi : v.1 i - u.1 i = ((p ^ e : ℕ) : ℤ) * w i := by
      have := congr_fun hw i
      change v.1 i = u.1 i + ((p ^ e : ℕ) : ℤ) * w i at this
      linarith
    have hwnz : w i ≠ 0 := fun h0 ↦ hi (by rw [h0, mul_zero] at hwi; omega)
    have hqle : p ^ e ≤ (v.1 i - u.1 i).natAbs := by
      rw [hwi, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hwnz)
    have hleB₂ : (v.1 i - u.1 i).natAbs ≤ B₂ :=
      (Finset.le_sup (f := fun j : Fin d ↦ (v.1 j - u.1 j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun v' ↦ Finset.univ.sup fun j : Fin d ↦ (v'.1 j - u.1 j).natAbs) hv)
    exact not_lt.mpr hqle (lt_of_le_of_lt (hleB₂.trans (le_max_right B₁ B₂)) hqgt)
  obtain ⟨φ, hφ_lin, hφ_one⟩ := exists_splitting_hom_eq_one_of_large_exp huP hsep
    (Finsupp.mem_support_iff.mp hu)
  exact ⟨e, φ, hepos, hφ_lin, hφ_one⟩

private def prodFinAddEquiv (d₁ d₂ : ℕ) :
    ((Fin d₁ → ℤ) × (Fin d₂ → ℤ)) ≃+ (Fin (d₁ + d₂) → ℤ) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun u := (fun i ↦ u (finSumFinEquiv (Sum.inl i)), fun j ↦ u (finSumFinEquiv (Sum.inr j)))
  left_inv p := by ext i <;> simp
  right_inv u := by
    ext i
    dsimp only
    cases h : finSumFinEquiv.symm i with
    | inl a =>
      have hi : finSumFinEquiv (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
      rw [Sum.elim_inl, hi]
    | inr b =>
      have hi : finSumFinEquiv (Sum.inr b) = i := by rw [← h, Equiv.apply_symm_apply]
      rw [Sum.elim_inr, hi]
  map_add' p q := by
    ext i
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    cases h : finSumFinEquiv.symm i <;> rfl

private lemma fg_prod_addSubmonoid {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    {S₁ : AddSubmonoid M₁} {S₂ : AddSubmonoid M₂} (h₁ : S₁.FG) (h₂ : S₂.FG) :
    (S₁.prod S₂).FG := by
  classical
  obtain ⟨T₁, hT₁⟩ := AddSubmonoid.isAddFG_iff.mp h₁
  obtain ⟨T₂, hT₂⟩ := AddSubmonoid.isAddFG_iff.mp h₂
  let U : Finset (M₁ × M₂) :=
    T₁.image (fun x ↦ (x, (0 : M₂))) ∪ T₂.image (fun y ↦ ((0 : M₁), y))
  refine AddSubmonoid.isAddFG_iff.mpr ⟨U, le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le]
    intro p hp
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp₁ | hp₂
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₁
      exact ⟨hT₁ ▸ AddSubmonoid.subset_closure hx, S₂.zero_mem⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp₂
      exact ⟨S₁.zero_mem, hT₂ ▸ AddSubmonoid.subset_closure hy⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : (x, (0 : M₂)) ∈ AddSubmonoid.closure (U : Set (M₁ × M₂)) := by
      rw [← hT₁] at hx
      refine AddSubmonoid.closure_induction
        (motive := fun a _ ↦ (a, (0 : M₂)) ∈ AddSubmonoid.closure (U : Set (M₁ × M₂)))
        (fun a ha ↦ AddSubmonoid.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))))
        (zero_mem _)
        (fun a b _ _ iha ihb ↦ by
          have : (a + b, (0 : M₂)) = (a, 0) + (b, 0) := by ext <;> simp
          rw [this]; exact add_mem iha ihb) hx
    have hy' : ((0 : M₁), y) ∈ AddSubmonoid.closure (U : Set (M₁ × M₂)) := by
      rw [← hT₂] at hy
      refine AddSubmonoid.closure_induction
        (motive := fun b _ ↦ ((0 : M₁), b) ∈ AddSubmonoid.closure (U : Set (M₁ × M₂)))
        (fun b hb ↦ AddSubmonoid.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))))
        (zero_mem _)
        (fun a b _ _ iha ihb ↦ by
          have : ((0 : M₁), a + b) = (0, a) + (0, b) := by ext <;> simp
          rw [this]; exact add_mem iha ihb) hy
    have hxy : (x, y) = (x, (0 : M₂)) + ((0 : M₁), y) := by ext <;> simp
    rw [hxy]
    exact add_mem hx' hy'

/-- The tensor product of two normal (finitely generated, saturated, full-rank) affine monoid
algebras over a field `k` of prime characteristic `p` is strongly $F$-regular. -/
theorem isStronglyFRegular_tensorProduct_of_saturated {k : Type*} [Field k] {p d₁ d₂ : ℕ}
    [Fact p.Prime] [CharP k p]
    {S₁ : AddSubmonoid (Fin d₁ → ℤ)} {S₂ : AddSubmonoid (Fin d₂ → ℤ)}
    (hFG₁ : S₁.FG)
    (hSat₁ : ∀ u : Fin d₁ → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S₁ → u ∈ S₁)
    (hFull₁ : ∀ w : Fin d₁ → ℤ, ∃ s ∈ S₁, w + s ∈ S₁)
    (hFG₂ : S₂.FG)
    (hSat₂ : ∀ u : Fin d₂ → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S₂ → u ∈ S₂)
    (hFull₂ : ∀ w : Fin d₂ → ℤ, ∃ s ∈ S₂, w + s ∈ S₂) :
    Ring.IsStronglyFRegular (AddMonoidAlgebra k S₁ ⊗[k] AddMonoidAlgebra k S₂) p := by
  let eFin := prodFinAddEquiv d₁ d₂
  let S₁₂ : AddSubmonoid (Fin (d₁ + d₂) → ℤ) := (S₁.prod S₂).map eFin.toAddMonoidHom
  have hFG₁₂ : S₁₂.FG := (fg_prod_addSubmonoid hFG₁ hFG₂).map eFin.toAddMonoidHom
  have hFull₁₂ : ∀ w : Fin (d₁ + d₂) → ℤ, ∃ s ∈ S₁₂, w + s ∈ S₁₂ := fun w ↦ by
    obtain ⟨s₁, hs₁, hws₁⟩ := hFull₁ (eFin.symm w).1
    obtain ⟨s₂, hs₂, hws₂⟩ := hFull₂ (eFin.symm w).2
    refine ⟨eFin (s₁, s₂), ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩,
      ⟨((eFin.symm w).1 + s₁, (eFin.symm w).2 + s₂), ⟨hws₁, hws₂⟩, ?_⟩⟩
    change eFin (eFin.symm w + (s₁, s₂)) = w + eFin (s₁, s₂)
    rw [map_add, eFin.apply_symm_apply]
  have hSat₁₂ : ∀ u : Fin (d₁ + d₂) → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S₁₂ → u ∈ S₁₂ := by
    intro u hu
    have hproj₁ : realCone S₁₂ ≤
        { carrier := {x : Fin (d₁ + d₂) → ℝ |
            (fun i ↦ x (finSumFinEquiv (Sum.inl i))) ∈ realCone S₁}
          add_mem' := fun {x y} hx hy ↦ (realCone S₁).add_mem hx hy
          zero_mem' := (realCone S₁).zero_mem
          smul_mem' := fun c _ hx ↦ Submodule.smul_mem (realCone S₁) c hx } := by
      rw [realCone_def, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨s₁, s₂⟩, ⟨hs₁, _⟩, rfl⟩, rfl⟩
      change (fun i ↦ (eFin (s₁, s₂) (finSumFinEquiv (Sum.inl i)) : ℝ)) ∈ realCone S₁
      simpa [eFin, prodFinAddEquiv] using intCast_mem_realCone hs₁
    have hproj₂ : realCone S₁₂ ≤
        { carrier := {x : Fin (d₁ + d₂) → ℝ |
            (fun j ↦ x (finSumFinEquiv (Sum.inr j))) ∈ realCone S₂}
          add_mem' := fun {x y} hx hy ↦ (realCone S₂).add_mem hx hy
          zero_mem' := (realCone S₂).zero_mem
          smul_mem' := fun c _ hx ↦ Submodule.smul_mem (realCone S₂) c hx } := by
      rw [realCone_def, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨s₁, s₂⟩, ⟨_, hs₂⟩, rfl⟩, rfl⟩
      change (fun j ↦ (eFin (s₁, s₂) (finSumFinEquiv (Sum.inr j)) : ℝ)) ∈ realCone S₂
      simpa [eFin, prodFinAddEquiv] using intCast_mem_realCone hs₂
    have hu₁ : (eFin.symm u).1 ∈ S₁ := hSat₁ _ (hproj₁ hu)
    have hu₂ : (eFin.symm u).2 ∈ S₂ := hSat₂ _ (hproj₂ hu)
    exact ⟨eFin.symm u, ⟨hu₁, hu₂⟩, eFin.apply_symm_apply u⟩
  have hS₁₂ : Ring.IsStronglyFRegular (AddMonoidAlgebra k S₁₂) p :=
    isStronglyFRegular_of_saturated hFG₁₂ hSat₁₂ hFull₁₂
  let eSub : (S₁ × S₂) ≃+ S₁₂ :=
    { toFun := fun p ↦ ⟨eFin (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
      invFun := fun u ↦
        (⟨(eFin.symm u.1).1, by
            obtain ⟨⟨a, b⟩, ⟨ha, _⟩, hab⟩ := u.2
            have hab' : eFin (a, b) = u.1 := hab
            have : eFin.symm u.1 = (a, b) := by rw [← hab', eFin.symm_apply_apply]
            simpa [this] using ha⟩,
         ⟨(eFin.symm u.1).2, by
            obtain ⟨⟨a, b⟩, ⟨_, hb⟩, hab⟩ := u.2
            have hab' : eFin (a, b) = u.1 := hab
            have : eFin.symm u.1 = (a, b) := by rw [← hab', eFin.symm_apply_apply]
            simpa [this] using hb⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        ext <;> simp [eFin]
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (eFin.apply_symm_apply u)
      map_add' := fun p q ↦ Subtype.ext (map_add eFin (p.1.1, p.2.1) (q.1.1, q.2.1)) }
  let eRing : (AddMonoidAlgebra k S₁ ⊗[k] AddMonoidAlgebra k S₂) ≃+* AddMonoidAlgebra k S₁₂ :=
    ((tensorProductAlgEquiv k).trans (AddMonoidAlgebra.domCongr k k eSub)).toRingEquiv
  exact (RingEquiv.isStronglyFRegular_iff eRing).mpr hS₁₂

end ToricStronglyFRegular

end AddMonoidAlgebra

/-! ### 5. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

namespace Polynomial

open _root_.Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ideal `Ideal.span {X}` in `Polynomial (ZMod p)` is maximal. -/
theorem isMaximal_span_X_zmod :
    (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := by
  have hker : RingHom.ker (aeval (0 : ZMod p) : Polynomial (ZMod p) →ₐ[ZMod p] ZMod p).toRingHom =
      Ideal.span {(X : Polynomial (ZMod p))} := by
    ext f
    simp [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩

private lemma finite_frobenius_polynomial_zmod :
    (frobenius (Polynomial (ZMod p)) p).Finite :=
  Algebra.FiniteType.finite_frobenius_of_perfectField (k := ZMod p) p

/-- Positive `[Nontrivial]` localization witness: localizing `Polynomial (ZMod p)` at
`Ideal.span {X}` preserves Hilbert–Kunz multiplicity `1` at dimension `1`. -/
theorem hasHilbertKunzMultiplicity_localizationAtPrime_span_X_zmod :
    have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
    Nontrivial (Localization.AtPrime (Ideal.span {(X : Polynomial (ZMod p))})) ∧
      Ideal.HasHilbertKunzMultiplicity
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime (Ideal.span {(X : Polynomial (ZMod p))}))) p 1 1 := by
  have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
  refine ⟨inferInstance, ?_⟩
  rw [Ideal.hasHilbertKunzMultiplicity_maximalIdeal_localizationAtPrime_iff _
    (Submodule.fg_span_singleton _)]
  exact hasHilbertKunzMultiplicity_span_X (ZMod p) p

/-- Value form of the localization invariance witness for `e_HK` on `Polynomial (ZMod p)` at
`Ideal.span {X}`. -/
theorem hilbertKunzMultiplicity_localizationAtPrime_span_X_zmod :
    have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
    Ideal.hilbertKunzMultiplicity
      (IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {(X : Polynomial (ZMod p))}))) p 1 = 1 := by
  have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
  exact (hasHilbertKunzMultiplicity_localizationAtPrime_span_X_zmod p).2.hilbertKunzMultiplicity_eq

/-- Positive `[Nontrivial]` localization witness: localizing `Polynomial (ZMod p)` at
`Ideal.span {X}` preserves $F$-signature `1` at dimension `1`. -/
theorem hasFSignature_localizationAtPrime_span_X_zmod :
    have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
    Nontrivial (Localization.AtPrime (Ideal.span {(X : Polynomial (ZMod p))})) ∧
      Ring.HasFSignature p 1
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime (Ideal.span {(X : Polynomial (ZMod p))}))) 1 := by
  have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
  refine ⟨inferInstance, ?_⟩
  rw [Ring.hasFSignature_maximalIdeal_localizationAtPrime_iff (finite_frobenius_polynomial_zmod p)]
  exact hasFSignature_span_X (ZMod p) p

/-- Value form of the localization invariance witness for $F$-signature on `Polynomial (ZMod p)` at
`Ideal.span {X}`. -/
theorem fSignature_localizationAtPrime_span_X_zmod :
    have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
    Ring.fSignature p 1
      (IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {(X : Polynomial (ZMod p))}))) = 1 := by
  have : (Ideal.span {(X : Polynomial (ZMod p))}).IsMaximal := isMaximal_span_X_zmod p
  exact (hasFSignature_localizationAtPrime_span_X_zmod p).2.fSignature_eq

end Polynomial

namespace AddMonoidAlgebra

private lemma quadricCone_saturated (u : Fin 2 → ℤ)
    (hu : (fun i ↦ (u i : ℝ)) ∈ realCone AddSubmonoid.quadricCone) :
    u ∈ AddSubmonoid.quadricCone := by
  have hle : realCone AddSubmonoid.quadricCone ≤
      { carrier := {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ 2 * y 0}
        add_mem' := fun {a b} ha hb ↦
          ⟨add_nonneg ha.1 hb.1, by change a 1 + b 1 ≤ 2 * (a 0 + b 0); linarith [ha.2, hb.2]⟩
        zero_mem' := ⟨le_rfl, by simp⟩
        smul_mem' := fun c _ hy ↦ ⟨mul_nonneg c.2 hy.1, by
          change (c : ℝ) * _ ≤ 2 * ((c : ℝ) * _); nlinarith [c.2, hy.2]⟩ } := by
    rw [realCone_def, Submodule.span_le]
    rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    change (0 : ℝ) ≤ (v 1 : ℝ) ∧ (v 1 : ℝ) ≤ 2 * (v 0 : ℝ)
    exact ⟨by exact_mod_cast hv1, by exact_mod_cast hv2⟩
  obtain ⟨h1, h2⟩ := hle hu
  change (0 : ℝ) ≤ (u 1 : ℝ) at h1
  change (u 1 : ℝ) ≤ 2 * (u 0 : ℝ) at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Positive `[Nontrivial]` strong $F$-regularity witness: the $A_1$-singularity toric ring
`AddMonoidAlgebra (ZMod p) AddSubmonoid.quadricCone` (`(ZMod p)[x^2, xy, y^2]`) is strongly
$F$-regular at every prime `p`. -/
theorem isStronglyFRegular_quadricCone_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (AddMonoidAlgebra (ZMod p) AddSubmonoid.quadricCone) ∧
      Ring.IsStronglyFRegular (AddMonoidAlgebra (ZMod p) AddSubmonoid.quadricCone) p :=
  ⟨inferInstance, isStronglyFRegular_of_saturated AddSubmonoid.fg_quadricCone
    quadricCone_saturated AddSubmonoid.full_quadricCone⟩

end AddMonoidAlgebra

namespace TrivSqZeroExt

/-- Negative `[Nontrivial]` strong $F$-regularity witness: the nontrivial non-reduced dual numbers
`TrivSqZeroExt (ZMod p) (ZMod p)` are not strongly $F$-regular at any prime `p`. -/
theorem not_isStronglyFRegular_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (TrivSqZeroExt (ZMod p) (ZMod p)) ∧
      ¬ Ring.IsStronglyFRegular (TrivSqZeroExt (ZMod p) (ZMod p)) p := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hred : IsReduced (TrivSqZeroExt (ZMod p) (ZMod p)) := h.isReduced
  have hε0 : (TrivSqZeroExt.inr (1 : ZMod p) : TrivSqZeroExt (ZMod p) (ZMod p)) = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd hε0 : (1 : ZMod p) = 0)

end TrivSqZeroExt

end Witnesses

end PaperLib
