module

public import PaperLib.RingTheory.Syntomic.Basic.Permanence
public import Mathlib.Algebra.MvPolynomial.Expand

import PaperLib.RingTheory.Syntomic.CompleteIntersection.Quotient
import PaperLib.RingTheory.Syntomic.Cotangent
import Mathlib.FieldTheory.Finite.Polynomial
import TauCeti.RingTheory.Node.Branches
import TauCeti.RingTheory.Node.Syntomic
import TauCeti.RingTheory.Syntomic.FittingIdeal

/-!
# The Syntomic Locus, Clopen Dimension Decomposition, and Frobenius

This module develops pointwise syntomicity (`Algebra.IsSyntomicAtOfRelativeDimension`,
`Algebra.IsSyntomicAt`), Zariski openness, Fitting-ideal smooth-locus description, and clopen
relative-dimension decomposition of `Algebra.syntomicLocus`, and the standard syntomicity of
polynomial coordinate-power maps (`Polynomial.expand`, `MvPolynomial.expand`) and the absolute
Frobenius endomorphism (`frobenius`) on `MvPolynomial ι (ZMod p)` (along with its non-smoothness
and non-étaleness in positive dimension).

## Main declarations

- `Algebra.IsSyntomicAtOfRelativeDimension`, `Algebra.IsSyntomicAt`,
  `Algebra.syntomicLocusOfRelativeDimension`, `Algebra.syntomicLocus`.
- `Algebra.isOpen_syntomicLocusOfRelativeDimension`, `Algebra.isOpen_syntomicLocus`,
  `Algebra.basicOpen_subset_syntomicLocusOfRelativeDimension_iff`,
  `Algebra.basicOpen_subset_syntomicLocus_iff`, `Algebra.syntomicLocus_eq_univ_iff`,
  `Algebra.smoothLocus_eq_compl_zeroLocus_fittingIdeal`.
- `Algebra.disjoint_syntomicLocusOfRelativeDimension`,
  `Algebra.isClopen_syntomicLocusOfRelativeDimension`,
  `Algebra.finite_nonempty_syntomicLocusOfRelativeDimension`,
  `Algebra.existsUnique_isSyntomicOfRelativeDimension_of_preconnectedSpace`,
  `Algebra.exists_rat_nodeAlgebra_syntomicAt_and_not_isSmoothAt`,
  `Algebra.syntomicLocus_int_quotient_span_two_eq_empty`.
- `Polynomial.isStandardSyntomicOfRelativeDimension_expand`,
  `MvPolynomial.isStandardSyntomicOfRelativeDimension_expand`,
  `MvPolynomial.isStandardSyntomicOfRelativeDimension_frobenius_zmod`,
  `MvPolynomial.not_smooth_frobenius_zmod`, `MvPolynomial.not_etale_frobenius_zmod`.
-/

public section

open TensorProduct
universe u v w u' v'

section Helpers

private lemma isStandardSyntomicOfRelativeDimension_localization_away_mul_left
    {n : ℕ} {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] (f g : A)
    [TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away f)] :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away (f * g)) := by
  let T := Localization.Away (algebraMap A (Localization.Away f) g)
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R T :=
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away
      (S := Localization.Away f) (algebraMap A (Localization.Away f) g)
  have : IsLocalization.Away (f * g) T := IsLocalization.Away.mul' (Localization.Away f) T f g
  exact .of_algEquiv ((IsLocalization.algEquiv (Submonoid.powers (f * g)) T
    (Localization.Away (f * g))).restrictScalars R)

private lemma isStandardSyntomicOfRelativeDimension_localization_away_mul_right
    {n : ℕ} {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] (f g : A)
    [TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away g)] :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away (f * g)) :=
  mul_comm f g ▸ isStandardSyntomicOfRelativeDimension_localization_away_mul_left g f

private noncomputable def localizationAwayAlgEquivOfAlgEquiv
    {R : Type u} {A : Type v} {A' : Type w} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') (a : A) :
    Localization.Away a ≃ₐ[R] Localization.Away (e a) := by
  let _ : Algebra A (Localization.Away (e a)) :=
    ((algebraMap A' (Localization.Away (e a))).comp e.toRingHom).toAlgebra
  have : IsScalarTower R A (Localization.Away (e a)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R _ r = algebraMap A' _ (e (algebraMap R A r))
      rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsLocalization.Away a (Localization.Away (e a)) :=
    IsLocalization.Away.mk a
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e a)) (e a))
      (fun z ↦ let ⟨n, b, hb⟩ := IsLocalization.Away.surj (e a) z
        ⟨n, e.symm b, by
          change z * algebraMap A' _ (e a) ^ n = algebraMap A' _ (e (e.symm b))
          rw [e.apply_symm_apply, hb]⟩)
      (fun x y hxy ↦ let ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (e a) hxy
        ⟨n, e.injective (by rw [map_mul, map_mul, map_pow]; exact hn)⟩)
  exact (IsLocalization.algEquiv (Submonoid.powers a) _ _).restrictScalars R

private lemma nontrivial_localization_away_of_notMem
    {A : Type v} [CommRing A] {q : Ideal A} [q.IsPrime] {f : A} (hf : f ∉ q) :
    Nontrivial (Localization.Away f) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton,
    IsLocalization.subsingleton_iff (M := Submonoid.powers f) (S := Localization.Away f)] at hsub
  obtain ⟨k, hk⟩ := hsub; dsimp at hk
  exact q.primeCompl.pow_mem hf k (hk ▸ q.zero_mem)

private lemma exists_notMem_of_span_eq_top
    {A : Type v} [CommSemiring A] {s : Set A} (hs : Ideal.span s = ⊤) (q : Ideal A) [q.IsPrime] :
    ∃ f ∈ s, f ∉ q := by
  by_contra! hall; exact ‹q.IsPrime›.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr hall))

private lemma isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj
    {n : ℕ} {A : Type u} {B : Type v} {A' : Type u'} {B' : Type v'}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {f' : A' →+* B'}
    (eA : A ≃+* A') (eB : B ≃+* B') (hcomm : eB.toRingHom.comp f = f'.comp eA.toRingHom)
    (hf : TauCeti.IsStandardSyntomicOfRelativeDimension n f) :
    TauCeti.IsStandardSyntomicOfRelativeDimension n f' := by
  let _ : Algebra A B := f.toAlgebra; let _ : Algebra A' B' := f'.toAlgebra
  let _ : Algebra A A' := eA.toRingHom.toAlgebra
  let _ : Algebra A B' := (f'.comp eA.toRingHom).toAlgebra
  have : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
  have hAB : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n A B :=
    (TauCeti.isStandardSyntomicOfRelativeDimension_iff n f).mp hf
  have hAB' : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n A B' :=
    hAB.of_algEquiv (AlgEquiv.ofRingEquiv (f := eB) fun a ↦ RingHom.congr_fun hcomm a)
  let _ : Algebra A' A := eA.symm.toRingHom.toAlgebra; let _ : Algebra A' B' := f'.toAlgebra
  have : IsScalarTower A' A B' := IsScalarTower.of_algebraMap_eq fun a' ↦ by
    change f' a' = f' (eA (eA.symm a')); rw [eA.apply_symm_apply]
  have : IsLocalization.Away (1 : A') A :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one eA.symm.bijective
  rw [TauCeti.isStandardSyntomicOfRelativeDimension_iff]
  exact TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.localization_away_trans
    (R := A') (S := A) (T := B') (1 : A')

end Helpers

/-! ### 1. Pointwise syntomicity and the syntomic locus -/

namespace Algebra

/-- An `R`-algebra `A` is **syntomic at `q` of relative dimension `n`** over `R` (Stacks Tag 00SE)
if some `Localization.Away f` (`f ∉ q`) is standard syntomic of relative dimension `n` over `R`. -/
class IsSyntomicAtOfRelativeDimension (n : ℕ) (R : Type u) {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime] : Prop where
  /-- Principal open witness `f ∉ q` with `A[1/f]` standard syntomic of relative dimension `n`. -/
  exists_notMem_isStandardSyntomicOfRelativeDimension :
    ∃ f ∉ q, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away f)

/-- Characterization of `Algebra.IsSyntomicAtOfRelativeDimension` via a standard syntomic
principal open neighbourhood. -/
@[simp, grind =] theorem isSyntomicAtOfRelativeDimension_iff (n : ℕ) (R : Type u) {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime] :
    IsSyntomicAtOfRelativeDimension n R q ↔
      ∃ f ∉ q, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away f) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An `R`-algebra `A` is **syntomic at `q`** over `R` (Stacks Tag 00SE) if it is syntomic at `q`
of some relative dimension `n : ℕ` over `R`. -/
class IsSyntomicAt (R : Type u) {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime] : Prop where
  /-- Existence of a relative dimension `n : ℕ` at which `A` is syntomic at `q`. -/
  exists_isSyntomicAtOfRelativeDimension : ∃ n : ℕ, IsSyntomicAtOfRelativeDimension n R q

/-- Characterization of `Algebra.IsSyntomicAt` via existence of a relative dimension `n : ℕ`. -/
@[simp, grind =] theorem isSyntomicAt_iff (R : Type u) {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime] :
    IsSyntomicAt R q ↔ ∃ n : ℕ, IsSyntomicAtOfRelativeDimension n R q := ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- `A` is syntomic at `q` over `R` iff `∃ f ∉ q, IsStandardSyntomic R (Localization.Away f)`. -/
theorem isSyntomicAt_iff_exists_notMem_isStandardSyntomic (R : Type u) {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime] :
    IsSyntomicAt R q ↔ ∃ f ∉ q, IsStandardSyntomic R (Localization.Away f) := by
  rw [isSyntomicAt_iff]; exact ⟨fun ⟨n, ⟨f, hf, hstd⟩⟩ ↦ ⟨f, hf, ⟨⟨n, hstd⟩⟩⟩,
    fun ⟨f, hf, ⟨n, hstd⟩⟩ ↦ ⟨n, ⟨⟨f, hf, hstd⟩⟩⟩⟩

namespace IsSyntomicAtOfRelativeDimension
variable {n m : ℕ} {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- Pointwise syntomicity of relative dimension `n` at `q` implies `IsSyntomicAt R q`. -/
theorem isSyntomicAt (n : ℕ) {q : Ideal A} [q.IsPrime] [h : IsSyntomicAtOfRelativeDimension n R q] :
    IsSyntomicAt R q := ⟨⟨n, h⟩⟩

/-- Every globally syntomic `R`-algebra of relative dimension `n` is syntomic of relative
dimension `n` at every prime ideal. -/
instance (priority := 100) of_isSyntomicOfRelativeDimension
    [h : IsSyntomicOfRelativeDimension n R A] (q : Ideal A) [q.IsPrime] :
    IsSyntomicAtOfRelativeDimension n R q :=
  let ⟨_, hs, hst⟩ := h.1; let ⟨f, hfs, hfq⟩ := exists_notMem_of_span_eq_top hs q
  ⟨⟨f, hfq, hst f hfs⟩⟩

/-- At any prime ideal `q` of `A`, the relative dimension of a standard syntomic principal-open
neighbourhood is uniquely determined. -/
theorem eq (q : Ideal A) [q.IsPrime]
    [h₁ : IsSyntomicAtOfRelativeDimension n R q] [h₂ : IsSyntomicAtOfRelativeDimension m R q] :
    n = m := by
  obtain ⟨f, hf, _⟩ := h₁.1; obtain ⟨g, hg, _⟩ := h₂.1
  have : Nontrivial (Localization.Away (f * g)) :=
    nontrivial_localization_away_of_notMem (q.primeCompl.mul_mem hf hg)
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away (f * g)) :=
    isStandardSyntomicOfRelativeDimension_localization_away_mul_left f g
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension m R (Localization.Away (f * g)) :=
    isStandardSyntomicOfRelativeDimension_localization_away_mul_right f g
  exact TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.eq_of_nontrivial
    (R := R) (S := Localization.Away (f * g))

/-- Pointwise syntomicity of relative dimension `n` transfers across `R`-algebra equivalences. -/
theorem of_algEquiv {A' : Type w} [CommRing A'] [Algebra R A'] (e : A ≃ₐ[R] A')
    (q' : Ideal A') [q'.IsPrime] [h : IsSyntomicAtOfRelativeDimension n R (q'.comap e.toRingHom)] :
    IsSyntomicAtOfRelativeDimension n R q' :=
  let ⟨f, hf, hst⟩ := h.1; ⟨⟨e f, hf, hst.of_algEquiv (localizationAwayAlgEquivOfAlgEquiv e f)⟩⟩

/-- Pointwise syntomicity of relative dimension `n` is stable under base change. -/
theorem baseChange (T : Type w) [CommRing T] [Algebra R T] (Q : Ideal (T ⊗[R] A)) [Q.IsPrime]
    [h : IsSyntomicAtOfRelativeDimension n R (Q.comap Algebra.TensorProduct.includeRight)] :
    IsSyntomicAtOfRelativeDimension n T Q :=
  let ⟨f, hf, _⟩ := h.1
  ⟨⟨(1 : T) ⊗ₜ[R] f, hf, (TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.baseChange
    (n := n) (R := R) (S := Localization.Away f) T).of_algEquiv
    (IsLocalization.Away.tensorProductEquivTMulRight R T f (Localization.Away f))⟩⟩

end IsSyntomicAtOfRelativeDimension

/-- Pointwise syntomicity of relative dimension `n` is preserved and reflected by `R`-algebra
equivalences. -/
theorem isSyntomicAtOfRelativeDimension_comap_algEquiv_iff
    {n : ℕ} {R : Type u} {A : Type v} {A' : Type w} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') (q' : Ideal A') [q'.IsPrime] :
    IsSyntomicAtOfRelativeDimension n R (q'.comap e.toRingHom) ↔
      IsSyntomicAtOfRelativeDimension n R q' :=
  ⟨fun h ↦ IsSyntomicAtOfRelativeDimension.of_algEquiv (h := h) e q', fun ⟨g, hg, hst⟩ ↦
    ⟨⟨e.symm g, by simpa using hg, hst.of_algEquiv (localizationAwayAlgEquivOfAlgEquiv e.symm g)⟩⟩⟩

/-- Pointwise syntomicity of relative dimension `n` at a prime of `Localization.Away f` agrees
with pointwise syntomicity at its contraction to `A`. -/
theorem isSyntomicAtOfRelativeDimension_comap_of_isLocalization
    {n : ℕ} {R : Type u} {A : Type v} {Af : Type w}
    [CommRing R] [CommRing A] [CommRing Af] [Algebra R A] [Algebra A Af] [Algebra R Af]
    [IsScalarTower R A Af] (f : A) [IsLocalization.Away f Af] (p : Ideal Af) [p.IsPrime] :
    IsSyntomicAtOfRelativeDimension n R (p.comap (algebraMap A Af)) ↔
      IsSyntomicAtOfRelativeDimension n R p := by
  let q := p.comap (algebraMap A Af)
  have hfq : f ∉ q := fun hfq ↦ ‹p.IsPrime›.ne_top
    (Ideal.eq_top_of_isUnit_mem p hfq (IsLocalization.Away.algebraMap_isUnit (S := Af) f))
  refine ⟨fun ⟨g, hgq, hst⟩ ↦ ⟨⟨algebraMap A Af g, hgq, ?_⟩⟩, fun ⟨x, hxp, hst⟩ ↦ ?_⟩
  · let _ : Algebra (Localization.Away g) (Localization.Away (algebraMap A Af g)) :=
      (IsLocalization.Away.map _ _ (algebraMap A Af) g).toAlgebra
    have : IsScalarTower A (Localization.Away g) (Localization.Away (algebraMap A Af g)) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ by
        simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map,
          ← IsScalarTower.algebraMap_apply]
    have : IsScalarTower R (Localization.Away g) (Localization.Away (algebraMap A Af g)) :=
      IsScalarTower.to₁₃₄ R A _ _
    have : IsLocalization.Away (algebraMap A (Localization.Away g) f)
        (Localization.Away (algebraMap A Af g)) :=
      IsLocalization.Away.commutes _ Af (Localization.Away (algebraMap A Af g)) g f
    exact TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away
      (S := Localization.Away g) (algebraMap A (Localization.Away g) f)
  · let u : A := (IsLocalization.Away.sec f x).1
    obtain ⟨c, hc⟩ := (IsLocalization.Away.associated_sec_fst (S := Af) f x).symm
    have hu : u ∉ q := fun huq ↦
      hxp (by simpa using p.mul_mem_right (↑c⁻¹) (by rw [hc]; exact huq : x * (c : Af) ∈ p))
    have : IsLocalization.Away (algebraMap A Af u) (Localization.Away x) :=
      IsLocalization.Away.of_associated (IsLocalization.Away.associated_sec_fst f x).symm
    have : IsLocalization.Away (f * u) (Localization.Away x) :=
      IsLocalization.Away.mul' Af (Localization.Away x) f u
    exact ⟨⟨f * u, q.primeCompl.mul_mem hfq hu, hst.of_algEquiv
      ((IsLocalization.algEquiv (Submonoid.powers (f * u))
        (Localization.Away x) (Localization.Away (f * u))).restrictScalars R)⟩⟩

/-- `A` is syntomic at `q` of relative dimension `n` iff `∃ f ∉ q`, `Localization.Away f` is
syntomic of relative dimension `n` over `R`. -/
theorem isSyntomicAtOfRelativeDimension_iff_exists_notMem
    {n : ℕ} {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] :
    IsSyntomicAtOfRelativeDimension n R q ↔
      ∃ f ∉ q, IsSyntomicOfRelativeDimension n R (Localization.Away f) := by
  refine ⟨fun ⟨f, hf, _⟩ ↦ ⟨f, hf, inferInstance⟩, fun ⟨f, hf, _⟩ ↦ ?_⟩
  let Af := Localization.Away f
  have hdisj : Disjoint (Submonoid.powers f : Set A) q := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let p : Ideal Af := q.map (algebraMap A Af)
  have : p.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) Af q ‹_› hdisj
  have hp_under : p.comap (algebraMap A Af) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) Af ‹_› hdisj
  obtain ⟨g, hg, hst⟩ := ((isSyntomicAtOfRelativeDimension_comap_of_isLocalization
    (n := n) (R := R) f p).mpr inferInstance).1
  exact ⟨⟨g, hp_under ▸ hg, hst⟩⟩

namespace IsSyntomicAt
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- Explicit dimension bridge from `IsSyntomicAtOfRelativeDimension n R q` to `IsSyntomicAt R q`. -/
theorem of_isSyntomicAtOfRelativeDimension (n : ℕ) {q : Ideal A} [q.IsPrime]
    [IsSyntomicAtOfRelativeDimension n R q] : IsSyntomicAt R q :=
  IsSyntomicAtOfRelativeDimension.isSyntomicAt n

/-- Every algebra syntomic at `q` of relative dimension zero is syntomic at `q`. -/
instance (priority := 100) instOfZero {q : Ideal A} [q.IsPrime]
    [IsSyntomicAtOfRelativeDimension 0 R q] : IsSyntomicAt R q :=
  of_isSyntomicAtOfRelativeDimension 0

/-- Every algebra syntomic at `q` of relative dimension one is syntomic at `q`. -/
instance (priority := 100) instOfOne {q : Ideal A} [q.IsPrime]
    [IsSyntomicAtOfRelativeDimension 1 R q] : IsSyntomicAt R q :=
  of_isSyntomicAtOfRelativeDimension 1

/-- Every globally syntomic `R`-algebra is syntomic at every prime ideal. -/
instance (priority := 100) of_isSyntomic [h : IsSyntomic R A] (q : Ideal A) [q.IsPrime] :
    IsSyntomicAt R q :=
  let ⟨_, hs, hst⟩ := h.1; let ⟨f, hfs, hfq⟩ := exists_notMem_of_span_eq_top hs q
  (isSyntomicAt_iff_exists_notMem_isStandardSyntomic R q).mpr ⟨f, hfq, hst f hfs⟩

/-- A finitely presented `R`-algebra that is smooth at a prime `q` is syntomic at `q`. -/
instance (priority := 100) of_isSmoothAt [FinitePresentation R A]
    (q : Ideal A) [q.IsPrime] [IsSmoothAt R q] : IsSyntomicAt R q := by
  obtain ⟨f, hfq, _⟩ := IsSmoothAt.exists_notMem_isStandardSmooth R q
  exact (isSyntomicAt_iff_exists_notMem_isStandardSyntomic R q).mpr ⟨f, hfq, inferInstance⟩

/-- Pointwise syntomicity transfers across `R`-algebra equivalences. -/
theorem of_algEquiv {A' : Type w} [CommRing A'] [Algebra R A'] (e : A ≃ₐ[R] A')
    (q' : Ideal A') [q'.IsPrime] [h : IsSyntomicAt R (q'.comap e.toRingHom)] : IsSyntomicAt R q' :=
  let ⟨n, hn⟩ := h.1; ⟨⟨n, IsSyntomicAtOfRelativeDimension.of_algEquiv (h := hn) e q'⟩⟩

/-- Pointwise syntomicity is stable under base change to any `R`-algebra `T`. -/
theorem baseChange (T : Type w) [CommRing T] [Algebra R T] (Q : Ideal (T ⊗[R] A)) [Q.IsPrime]
    [h : IsSyntomicAt R (Q.comap Algebra.TensorProduct.includeRight)] : IsSyntomicAt T Q :=
  let ⟨n, hn⟩ := h.1; ⟨⟨n, IsSyntomicAtOfRelativeDimension.baseChange (h := hn) T Q⟩⟩

end IsSyntomicAt

/-- Pointwise syntomicity is preserved and reflected by `R`-algebra equivalences. -/
theorem isSyntomicAt_comap_algEquiv_iff {R : Type u} {A : Type v} {A' : Type w}
    [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
    (e : A ≃ₐ[R] A') (q' : Ideal A') [q'.IsPrime] :
    IsSyntomicAt R (q'.comap e.toRingHom) ↔ IsSyntomicAt R q' := by
  simp_rw [isSyntomicAt_iff, isSyntomicAtOfRelativeDimension_comap_algEquiv_iff e q']

/-- Pointwise syntomicity at a prime of `Localization.Away f` agrees with pointwise syntomicity at
its contraction to `A`. -/
theorem isSyntomicAt_comap_of_isLocalization {R : Type u} {A : Type v} {Af : Type w}
    [CommRing R] [CommRing A] [CommRing Af] [Algebra R A] [Algebra A Af] [Algebra R Af]
    [IsScalarTower R A Af] (f : A) [IsLocalization.Away f Af] (p : Ideal Af) [p.IsPrime] :
    IsSyntomicAt R (p.comap (algebraMap A Af)) ↔ IsSyntomicAt R p := by
  simp_rw [isSyntomicAt_iff, isSyntomicAtOfRelativeDimension_comap_of_isLocalization f p]

/-- The **`n`-dimensional syntomic locus** `Synt_n(A/R)` of an `R`-algebra `A` (Stacks Tag 09Q5). -/
def syntomicLocusOfRelativeDimension (n : ℕ) (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] : Set (PrimeSpectrum A) :=
  { p | IsSyntomicAtOfRelativeDimension n R p.asIdeal }

/-- Definitional characterization of `Algebra.syntomicLocusOfRelativeDimension`. -/
theorem syntomicLocusOfRelativeDimension_def (n : ℕ) (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] :
    syntomicLocusOfRelativeDimension n R A =
      { p | IsSyntomicAtOfRelativeDimension n R p.asIdeal } := Set.ext fun _ ↦ Iff.rfl

/-- Membership in `Synt_n(A/R)` is equivalent to pointwise syntomicity of relative dimension `n`. -/
@[simp, grind =] theorem mem_syntomicLocusOfRelativeDimension_iff {n : ℕ} {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {p : PrimeSpectrum A} :
    p ∈ syntomicLocusOfRelativeDimension n R A ↔
      IsSyntomicAtOfRelativeDimension n R p.asIdeal := Iff.rfl

/-- The **syntomic locus** `Synt(A/R)` of an `R`-algebra `A` (Stacks Tag 09Q5). -/
def syntomicLocus (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] : Set (PrimeSpectrum A) :=
  { p | IsSyntomicAt R p.asIdeal }

/-- Definitional characterization of `Algebra.syntomicLocus`. -/
theorem syntomicLocus_def (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    syntomicLocus R A = { p | IsSyntomicAt R p.asIdeal } := Set.ext fun _ ↦ Iff.rfl

/-- Membership in `Synt(A/R)` is equivalent to pointwise syntomicity at `p.asIdeal`. -/
@[simp, grind =]
theorem mem_syntomicLocus_iff {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    {p : PrimeSpectrum A} : p ∈ syntomicLocus R A ↔ IsSyntomicAt R p.asIdeal := Iff.rfl

/-- The syntomic locus `Synt(A/R)` is the union over `n : ℕ` of `Synt_n(A/R)`. -/
theorem syntomicLocus_eq_iUnion (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    syntomicLocus R A = ⋃ n : ℕ, syntomicLocusOfRelativeDimension n R A := by
  ext p; simp [isSyntomicAt_iff]

/-- Every fixed-dimension syntomic stratum `Synt_n(A/R)` is contained in `Synt(A/R)`. -/
theorem subset_syntomicLocus (n : ℕ) (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] :
    syntomicLocusOfRelativeDimension n R A ⊆ syntomicLocus R A := by
  rw [syntomicLocus_eq_iUnion]
  exact Set.subset_iUnion (fun k ↦ syntomicLocusOfRelativeDimension k R A) n

/-! ### 2. Zariski openness, Fitting-ideal smooth locus, and clopen decomposition -/

/-- `Synt_n(A/R)` is the union of all basic opens `D(f)` over `f : A` for which
`Localization.Away f` is standard syntomic of relative dimension `n` over `R`. -/
theorem syntomicLocusOfRelativeDimension_eq_iUnion_basicOpen (n : ℕ) (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] :
    syntomicLocusOfRelativeDimension n R A =
      ⋃ (f : A) (_ : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R
        (Localization.Away f)), (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
  ext p
  simp only [mem_syntomicLocusOfRelativeDimension_iff, isSyntomicAtOfRelativeDimension_iff,
    Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  exact ⟨fun ⟨f, hf, hst⟩ ↦ ⟨f, hst, hf⟩, fun ⟨f, hst, hf⟩ ↦ ⟨f, hf, hst⟩⟩

/-- For every `n : ℕ`, `Synt_n(A/R)` is Zariski open in `Spec A`. -/
theorem isOpen_syntomicLocusOfRelativeDimension (n : ℕ) (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] :
    IsOpen (syntomicLocusOfRelativeDimension n R A) := by
  rw [syntomicLocusOfRelativeDimension_eq_iUnion_basicOpen]
  exact isOpen_iUnion fun f ↦ isOpen_iUnion fun _ ↦ (PrimeSpectrum.basicOpen f).isOpen

/-- The syntomic locus `Synt(A/R)` is Zariski open in `Spec A`. -/
theorem isOpen_syntomicLocus (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    IsOpen (syntomicLocus R A) := by
  rw [syntomicLocus_eq_iUnion]
  exact isOpen_iUnion fun n ↦ isOpen_syntomicLocusOfRelativeDimension n R A

section ClopenDecomposition
variable {n m : ℕ} {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- Pulling back `syntomicLocusOfRelativeDimension n R A` along `Spec Af → Spec A` for a principal
localization `Af` away from `f : A` yields `syntomicLocusOfRelativeDimension n R Af`. -/
theorem syntomicLocusOfRelativeDimension_comap_of_isLocalization
    {Af : Type w} [CommRing Af] [Algebra A Af] [Algebra R Af] [IsScalarTower R A Af]
    (f : A) [IsLocalization.Away f Af] :
    PrimeSpectrum.comap (algebraMap A Af) ⁻¹' syntomicLocusOfRelativeDimension n R A =
      syntomicLocusOfRelativeDimension n R Af := by
  ext p; exact isSyntomicAtOfRelativeDimension_comap_of_isLocalization f p.asIdeal

/-- Pulling back `syntomicLocus R A` along `Spec Af → Spec A` for a principal localization `Af`
away from `f : A` yields `syntomicLocus R Af`. -/
theorem syntomicLocus_comap_of_isLocalization
    {Af : Type w} [CommRing Af] [Algebra A Af] [Algebra R Af] [IsScalarTower R A Af]
    (f : A) [IsLocalization.Away f Af] :
    PrimeSpectrum.comap (algebraMap A Af) ⁻¹' syntomicLocus R A = syntomicLocus R Af := by
  ext p; exact isSyntomicAt_comap_of_isLocalization f p.asIdeal

/-- `Synt_n(A/R) = Spec A` if and only if `A` is syntomic of relative dimension `n` over `R`. -/
theorem syntomicLocusOfRelativeDimension_eq_univ_iff :
    syntomicLocusOfRelativeDimension n R A = Set.univ ↔ IsSyntomicOfRelativeDimension n R A := by
  refine ⟨fun huniv ↦ ?_, fun _ ↦ Set.eq_univ_of_forall fun p ↦
    mem_syntomicLocusOfRelativeDimension_iff.mpr inferInstance⟩
  let s : Set A :=
    { f : A | TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away f) }
  refine ⟨⟨s, ?_, fun f hf ↦ hf⟩⟩
  by_contra hne; obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
  have hm_mem : PrimeSpectrum.mk m hm.isPrime ∈ syntomicLocusOfRelativeDimension n R A := by
    rw [huniv]; trivial
  obtain ⟨f, hfm, hstd⟩ := (mem_syntomicLocusOfRelativeDimension_iff.mp hm_mem).1
  exact hfm (hle (Ideal.subset_span hstd))

/-- If `A` is syntomic of relative dimension `n` over `R`, then `Synt_n(A/R) = Set.univ`. -/
@[simp] theorem syntomicLocusOfRelativeDimension_eq_univ [IsSyntomicOfRelativeDimension n R A] :
    syntomicLocusOfRelativeDimension n R A = Set.univ :=
  syntomicLocusOfRelativeDimension_eq_univ_iff.mpr inferInstance

/-- `Synt(A/R) = Spec A` if and only if `A` is syntomic over `R`. -/
theorem syntomicLocus_eq_univ_iff : syntomicLocus R A = Set.univ ↔ IsSyntomic R A := by
  refine ⟨fun huniv ↦ ?_, fun _ ↦ Set.eq_univ_of_forall fun p ↦
    mem_syntomicLocus_iff.mpr inferInstance⟩
  let s : Set A := { f : A | IsStandardSyntomic R (Localization.Away f) }
  refine ⟨⟨s, ?_, fun f hf ↦ hf⟩⟩
  by_contra hne; obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
  have hm_mem : PrimeSpectrum.mk m hm.isPrime ∈ syntomicLocus R A := by rw [huniv]; trivial
  obtain ⟨f, hfm, hstd⟩ :=
    (isSyntomicAt_iff_exists_notMem_isStandardSyntomic R m).mp (mem_syntomicLocus_iff.mp hm_mem)
  exact hfm (hle (Ideal.subset_span hstd))

/-- If `A` is syntomic over `R`, then `Synt(A/R) = Set.univ`. -/
@[simp] theorem syntomicLocus_eq_univ [IsSyntomic R A] : syntomicLocus R A = Set.univ :=
  syntomicLocus_eq_univ_iff.mpr inferInstance

/-- For every `f : A`, `D(f) ⊆ Synt_n(A/R)` iff `Localization.Away f` is syntomic of relative
dimension `n` over `R`. -/
theorem basicOpen_subset_syntomicLocusOfRelativeDimension_iff {f : A} :
    (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ⊆
      syntomicLocusOfRelativeDimension n R A ↔
      IsSyntomicOfRelativeDimension n R (Localization.Away f) := by
  rw [← syntomicLocusOfRelativeDimension_eq_univ_iff,
    ← syntomicLocusOfRelativeDimension_comap_of_isLocalization (Af := Localization.Away f) f,
    Set.preimage_eq_univ_iff, PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]

/-- For every `f : A`, `D(f) ⊆ Synt(A/R)` iff `Localization.Away f` is syntomic over `R`. -/
theorem basicOpen_subset_syntomicLocus_iff {f : A} :
    (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ⊆ syntomicLocus R A ↔
      IsSyntomic R (Localization.Away f) := by
  rw [← syntomicLocus_eq_univ_iff,
    ← syntomicLocus_comap_of_isLocalization (Af := Localization.Away f) f,
    Set.preimage_eq_univ_iff, PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]

/-- For a finitely presented `R`-algebra `A`, `Sm(A/R) ⊆ Synt(A/R)`. -/
theorem smoothLocus_subset_syntomicLocus [FinitePresentation R A] :
    smoothLocus R A ⊆ syntomicLocus R A := fun p hp ↦
  have : IsSmoothAt R p.asIdeal := hp; mem_syntomicLocus_iff.mpr inferInstance

/-- For a syntomic `R`-algebra `A` of relative dimension `n`, `Sm(A/R) = Spec A \ V(Fitt_n(Ω))`. -/
theorem smoothLocus_eq_compl_zeroLocus_fittingIdeal [h : IsSyntomicOfRelativeDimension n R A] :
    smoothLocus R A = (PrimeSpectrum.zeroLocus ((@TauCeti.fittingIdeal A Ω[A⁄R] _ _ _
      (by have := h.finitePresentation; infer_instance) n : Ideal A) : Set A))ᶜ := by
  ext p; rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    IsSyntomicOfRelativeDimension.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt
      (R := R) (S := A) (n := n) p.asIdeal, not_not]
  rfl

/-- Distinct relative-dimension syntomic strata `Synt_n(A/R)` and `Synt_m(A/R)` (`n ≠ m`) are
disjoint in `Spec A`. -/
theorem disjoint_syntomicLocusOfRelativeDimension (hnm : n ≠ m) :
    Disjoint (syntomicLocusOfRelativeDimension n R A)
      (syntomicLocusOfRelativeDimension m R A) := by
  rw [Set.disjoint_left]; intro p hpn hpm
  rw [mem_syntomicLocusOfRelativeDimension_iff] at hpn hpm
  exact hnm (IsSyntomicAtOfRelativeDimension.eq (h₁ := hpn) (h₂ := hpm) p.asIdeal)

/-- For `n ≠ m`, `Synt_n(A/R) ∩ Synt_m(A/R) = ∅`. -/
theorem syntomicLocusOfRelativeDimension_inter_eq_empty (hnm : n ≠ m) :
    syntomicLocusOfRelativeDimension n R A ∩ syntomicLocusOfRelativeDimension m R A = ∅ :=
  (disjoint_syntomicLocusOfRelativeDimension hnm).eq_bot

/-- The family `n ↦ Synt_n(A/R)` is pairwise disjoint on `ℕ`. -/
theorem pairwiseDisjoint_syntomicLocusOfRelativeDimension :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun n : ℕ ↦ syntomicLocusOfRelativeDimension n R A) :=
  fun _ _ _ _ hnm ↦ disjoint_syntomicLocusOfRelativeDimension hnm

/-- When `A` is syntomic over `R`, each stratum `Synt_n(A/R)` is Zariski closed in `Spec A`. -/
theorem isClosed_syntomicLocusOfRelativeDimension [IsSyntomic R A] (n : ℕ) :
    IsClosed (syntomicLocusOfRelativeDimension n R A) := by
  rw [← isOpen_compl_iff]
  have hcompl : (syntomicLocusOfRelativeDimension n R A)ᶜ =
      ⋃ (m : ℕ) (_ : m ≠ n), syntomicLocusOfRelativeDimension m R A := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_syntomicLocusOfRelativeDimension_iff]
    refine ⟨fun hnot ↦ ?_, fun ⟨m, hmn, hm⟩ hn ↦
      hmn (IsSyntomicAtOfRelativeDimension.eq (h₁ := hm) (h₂ := hn) p.asIdeal)⟩
    obtain ⟨m, hm⟩ := (inferInstance : IsSyntomicAt R p.asIdeal).1
    exact ⟨m, fun hmn ↦ hnot (hmn ▸ hm), hm⟩
  rw [hcompl]
  exact isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_syntomicLocusOfRelativeDimension m R A

/-- When `A` is syntomic over `R`, each stratum `Synt_n(A/R)` is clopen in `Spec A`. -/
theorem isClopen_syntomicLocusOfRelativeDimension [IsSyntomic R A] (n : ℕ) :
    IsClopen (syntomicLocusOfRelativeDimension n R A) :=
  ⟨isClosed_syntomicLocusOfRelativeDimension n, isOpen_syntomicLocusOfRelativeDimension n R A⟩

/-- When `A` is syntomic over `R`, only finitely many strata `Synt_n(A/R)` are nonempty. -/
theorem finite_nonempty_syntomicLocusOfRelativeDimension [IsSyntomic R A] :
    { n : ℕ | (syntomicLocusOfRelativeDimension n R A).Nonempty }.Finite := by
  have hcov : (Set.univ : Set (PrimeSpectrum A)) ⊆
      ⋃ n : ℕ, syntomicLocusOfRelativeDimension n R A := by
    rw [← syntomicLocus_eq_iUnion, syntomicLocus_eq_univ]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ syntomicLocusOfRelativeDimension n R A)
    (fun n ↦ isOpen_syntomicLocusOfRelativeDimension n R A) hcov
  refine t.finite_toSet.subset fun n ⟨p, hp⟩ ↦ ?_
  obtain ⟨m, hmt, hpm⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  rw [mem_syntomicLocusOfRelativeDimension_iff] at hp hpm
  exact IsSyntomicAtOfRelativeDimension.eq (h₁ := hp) (h₂ := hpm) p.asIdeal ▸ hmt

/-- **Connected rigidity of relative dimension.** If `A` is a nontrivial syntomic `R`-algebra whose
prime spectrum `Spec A` is preconnected, there exists a unique `n : ℕ` such that `A` is syntomic of
relative dimension `n` over `R`. -/
theorem existsUnique_isSyntomicOfRelativeDimension_of_preconnectedSpace
    [IsSyntomic R A] [Nontrivial A] [PreconnectedSpace (PrimeSpectrum A)] :
    ∃! n : ℕ, IsSyntomicOfRelativeDimension n R A := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  obtain ⟨n, hn⟩ := (inferInstance : IsSyntomicAt R p₀.asIdeal).1
  have huniv : syntomicLocusOfRelativeDimension n R A = Set.univ :=
    (isClopen_syntomicLocusOfRelativeDimension n).eq_univ
      ⟨p₀, mem_syntomicLocusOfRelativeDimension_iff.mpr hn⟩
  refine ⟨n, syntomicLocusOfRelativeDimension_eq_univ_iff.mp huniv, fun m hm ↦ ?_⟩
  have hpm : IsSyntomicAtOfRelativeDimension m R p₀.asIdeal := inferInstance
  exact IsSyntomicAtOfRelativeDimension.eq (h₁ := hpm) (h₂ := hn) p₀.asIdeal

/-- Specialization of `Algebra.existsUnique_isSyntomicOfRelativeDimension_of_preconnectedSpace` to
`[ConnectedSpace (PrimeSpectrum A)]`. -/
theorem existsUnique_isSyntomicOfRelativeDimension_of_connectedSpace
    [IsSyntomic R A] [ConnectedSpace (PrimeSpectrum A)] :
    ∃! n : ℕ, IsSyntomicOfRelativeDimension n R A := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  have : Nontrivial A := nontrivial_of_ne 0 1 fun h01 ↦
    p₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h01 ▸ p₀.asIdeal.zero_mem))
  exact existsUnique_isSyntomicOfRelativeDimension_of_preconnectedSpace

end ClopenDecomposition

/-! ### `[Nontrivial]` separation witnesses for `syntomicLocus` -/

section Witnesses
open Polynomial

/-- `[Nontrivial]` separation witness on `TauCeti.NodeAlgebra ℚ 0`: the nodal origin prime lies in
`syntomicLocusOfRelativeDimension 1 ℚ` and `syntomicLocus`, yet outside `smoothLocus`. -/
theorem exists_rat_nodeAlgebra_syntomicAt_and_not_isSmoothAt :
    Nontrivial (TauCeti.NodeAlgebra ℚ 0) ∧ ∃ p : PrimeSpectrum (TauCeti.NodeAlgebra ℚ 0),
      p ∈ syntomicLocusOfRelativeDimension 1 ℚ (TauCeti.NodeAlgebra ℚ 0) ∧
      p ∈ syntomicLocus ℚ (TauCeti.NodeAlgebra ℚ 0) ∧
      p ∉ smoothLocus ℚ (TauCeti.NodeAlgebra ℚ 0) := by
  refine ⟨(TauCeti.NodeAlgebra.origin ℚ).toRingHom.domain_nontrivial, ?_⟩
  let q : Ideal (TauCeti.NodeAlgebra ℚ 0) := RingHom.ker (TauCeti.NodeAlgebra.origin ℚ).toRingHom
  have hq : q.IsPrime := TauCeti.NodeAlgebra.isPrime_ker_origin ℚ
  refine ⟨⟨q, hq⟩, mem_syntomicLocusOfRelativeDimension_iff.mpr inferInstance,
    mem_syntomicLocus_iff.mpr inferInstance, ?_⟩
  change ¬ IsSmoothAt ℚ q
  refine (Ideal.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt
    (R := ℚ) (S := TauCeti.NodeAlgebra ℚ 0) (n := 1) q).mp ?_
  rw [TauCeti.NodeAlgebra.fittingIdeal_differential_one, ← TauCeti.NodeAlgebra.jacobianIdeal_def,
    ← TauCeti.NodeAlgebra.ker_origin]

/-- For the nontrivial mixed-dimension syntomic algebra `ℚ[X] × ℚ`, `syntomicLocus ℚ (ℚ[X] × ℚ)`
equals `Set.univ` while both `Synt_0` and `Synt_1` are nonempty clopen strata. -/
theorem nonempty_syntomicLocusOfRelativeDimension_rat_polynomial_prod :
    Nontrivial (ℚ[X] × ℚ) ∧ syntomicLocus ℚ (ℚ[X] × ℚ) = Set.univ ∧
      (syntomicLocusOfRelativeDimension 0 ℚ (ℚ[X] × ℚ)).Nonempty ∧
      (syntomicLocusOfRelativeDimension 1 ℚ (ℚ[X] × ℚ)).Nonempty := by
  have : IsSyntomic ℚ (ℚ[X] × ℚ) := isSyntomic_rat_polynomial_prod
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 ℚ ℚ :=
    TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mp
      (TauCeti.IsStandardSyntomicOfRelativeDimension.id ℚ)
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 ℚ ℚ[X] := by
    have hmv := TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.mvPolynomial ℚ PUnit.{1}
    rw [Nat.card_unique] at hmv; exact hmv.of_algEquiv (MvPolynomial.uniqueAlgEquiv ℚ PUnit.{1})
  let _ : Algebra (ℚ[X] × ℚ) ℚ[X] := (AlgHom.fst ℚ ℚ[X] ℚ).toAlgebra
  let _ : Algebra (ℚ[X] × ℚ) ℚ := (AlgHom.snd ℚ ℚ[X] ℚ).toAlgebra
  have : IsScalarTower ℚ (ℚ[X] × ℚ) ℚ[X] := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ (ℚ[X] × ℚ) ℚ := .of_algebraMap_eq' rfl
  have : IsLocalization.Away ((1, 0) : ℚ[X] × ℚ) ℚ[X] := IsLocalization.away_fst
  have : IsLocalization.Away ((0, 1) : ℚ[X] × ℚ) ℚ := IsLocalization.away_snd
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (PrimeSpectrum ℚ))
  obtain ⟨p₁⟩ := (inferInstance : Nonempty (PrimeSpectrum ℚ[X]))
  refine ⟨inferInstance, syntomicLocus_eq_univ,
    ⟨PrimeSpectrum.comap (algebraMap (ℚ[X] × ℚ) ℚ) p₀, ?_⟩,
    ⟨PrimeSpectrum.comap (algebraMap (ℚ[X] × ℚ) ℚ[X]) p₁, ?_⟩⟩
  · change p₀ ∈ PrimeSpectrum.comap (algebraMap (ℚ[X] × ℚ) ℚ) ⁻¹'
      syntomicLocusOfRelativeDimension 0 ℚ (ℚ[X] × ℚ)
    rw [syntomicLocusOfRelativeDimension_comap_of_isLocalization ((0, 1) : ℚ[X] × ℚ),
      syntomicLocusOfRelativeDimension_eq_univ]; trivial
  · change p₁ ∈ PrimeSpectrum.comap (algebraMap (ℚ[X] × ℚ) ℚ[X]) ⁻¹'
      syntomicLocusOfRelativeDimension 1 ℚ (ℚ[X] × ℚ)
    rw [syntomicLocusOfRelativeDimension_comap_of_isLocalization ((1, 0) : ℚ[X] × ℚ),
      syntomicLocusOfRelativeDimension_eq_univ]; trivial

/-- `[Nontrivial]` negative witness: `ℤ ⧸ Ideal.span {(2 : ℤ)}` is nontrivial (hence has nonempty
`PrimeSpectrum`), yet its syntomic locus over `ℤ` is empty. -/
theorem syntomicLocus_int_quotient_span_two_eq_empty : let B := ℤ ⧸ Ideal.span {(2 : ℤ)}
    Nontrivial B ∧ Nonempty (PrimeSpectrum B) ∧ syntomicLocus ℤ B = ∅ := by
  let B := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have hnotunit : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
  have hnt : Nontrivial B :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hnotunit)
  refine ⟨hnt, inferInstance, Set.eq_empty_of_forall_notMem fun p hp ↦ ?_⟩
  obtain ⟨f, hfp, hstd⟩ := (isSyntomicAt_iff_exists_notMem_isStandardSyntomic ℤ p.asIdeal).mp
    (mem_syntomicLocus_iff.mp hp)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hf1 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) a = 1 := by
    by_cases hpar : a % 2 = 0
    · exfalso
      have ha : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) a = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact ⟨a / 2, by omega⟩
      exact hfp (ha ▸ p.asIdeal.zero_mem)
    · rw [← map_one (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]; exact ⟨a / 2, by omega⟩
  rw [hf1] at hstd
  have hsub : (PrimeSpectrum.basicOpen (1 : B) : Set (PrimeSpectrum B)) ⊆ syntomicLocus ℤ B :=
    basicOpen_subset_syntomicLocus_iff.mpr inferInstance
  rw [PrimeSpectrum.basicOpen_one] at hsub; exact not_isSyntomic_int_quotient_span_two
    (syntomicLocus_eq_univ_iff.mp (Set.univ_subset_iff.mp hsub))

end Witnesses
end Algebra

/-! ### 3. Coordinate power endomorphisms and the absolute Frobenius morphism -/

namespace Polynomial

/-- For every commutative ring `A` and `m ≥ 1`, `(Polynomial.expand A m).toRingHom` (`X ↦ X ^ m`)
is standard syntomic of relative dimension `0`. -/
theorem isStandardSyntomicOfRelativeDimension_expand
    (A : Type u) [CommRing A] {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0 (Polynomial.expand A m).toRingHom := by
  let P := Polynomial A; let g : Polynomial P := Polynomial.X ^ m - Polynomial.C Polynomial.X
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C Polynomial.X (by omega)
  let Q := Polynomial P ⧸ Ideal.span {g}
  have hQ : TauCeti.IsStandardSyntomicOfRelativeDimension 0 (algebraMap P Q) :=
    TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr
      hg.isStandardSyntomicOfRelativeDimension_quotient
  let ev : Polynomial P →ₐ[A] P :=
    ((Polynomial.aeval (R := P) (Polynomial.X : P)).restrictScalars A).comp
      (Polynomial.mapAlgHom (Polynomial.expand A m))
  have hev_C (p : P) : ev (Polynomial.C p) = Polynomial.expand A m p := by
    change Polynomial.aeval (Polynomial.X : P) (Polynomial.map (Polynomial.expand A m).toRingHom
      (Polynomial.C p)) = _; rw [Polynomial.map_C, Polynomial.aeval_C]; rfl
  have hev_X : ev Polynomial.X = Polynomial.X := by
    change Polynomial.aeval (Polynomial.X : P) (Polynomial.map (Polynomial.expand A m).toRingHom
      Polynomial.X) = _; rw [Polynomial.map_X, Polynomial.aeval_X]
  have hmem : ∀ x ∈ Ideal.span {g}, ev x = 0 := fun x hx ↦ by
    have hle : Ideal.span {g} ≤ RingHom.ker ev.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [g, map_sub, map_pow, hev_X, hev_C]
    exact hle hx
  let fwd : Q →ₐ[A] P := Ideal.Quotient.liftₐ (Ideal.span {g}) ev hmem
  have hfwd_mk (x : Polynomial P) : fwd (Ideal.Quotient.mk (Ideal.span {g}) x) = ev x := rfl
  let inv : P →ₐ[A] Q := Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X)
  have h_fwd_inv : fwd.comp inv = AlgHom.id A P := Polynomial.algHom_ext
    (by change fwd (inv Polynomial.X) = Polynomial.X; rw [Polynomial.aeval_X, hfwd_mk, hev_X])
  have h_inv_fwd : inv.comp fwd = AlgHom.id A Q := by
    apply Ideal.Quotient.algHom_ext; apply AlgHom.toRingHom_injective; apply Polynomial.ringHom_ext
    · intro p
      have hlhs_rhs : (inv.comp ev).comp Polynomial.CAlgHom =
          (Ideal.Quotient.mkₐ A (Ideal.span {g})).comp Polynomial.CAlgHom :=
        Polynomial.algHom_ext (by
          change inv (ev (Polynomial.C Polynomial.X)) =
            Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C Polynomial.X)
          rw [hev_C, Polynomial.expand_X, map_pow, Polynomial.aeval_X, ← map_pow]
          exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self g))
      exact DFunLike.congr_fun hlhs_rhs p
    · change inv (ev Polynomial.X) = Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X
      rw [hev_X, Polynomial.aeval_X]
  let e : Q ≃ₐ[A] P := AlgEquiv.ofAlgHom fwd inv h_fwd_inv h_inv_fwd
  refine isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj (RingEquiv.refl P) e.toRingEquiv
    (RingHom.ext fun p ↦ ?_) hQ
  change fwd (Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C p)) = Polynomial.expand A m p
  rw [hfwd_mk, hev_C]

/-- For every commutative ring `A` and `m ≥ 1`, `(Polynomial.expand A m).toRingHom` is standard
syntomic. -/
theorem isStandardSyntomic_expand (A : Type u) [CommRing A] {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.expand A m).toRingHom.IsStandardSyntomic :=
  .of_isStandardSyntomicOfRelativeDimension (isStandardSyntomicOfRelativeDimension_expand A hm)

/-- For every commutative ring `A` and `m ≥ 1`, `(Polynomial.expand A m).toRingHom` is syntomic. -/
theorem isSyntomic_expand (A : Type u) [CommRing A] {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.expand A m).toRingHom.IsSyntomic :=
  let hstd := (RingHom.isStandardSyntomic_iff _).mp (isStandardSyntomic_expand A hm)
  (RingHom.isSyntomic_iff _).mpr (@Algebra.IsSyntomic.of_isStandardSyntomic A[X] A[X] _ _
    (Polynomial.expand A m).toRingHom.toAlgebra hstd)

end Polynomial

namespace MvPolynomial

private lemma isStandardSyntomicOfRelativeDimension_polynomial_mapRingHom
    {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : TauCeti.IsStandardSyntomicOfRelativeDimension 0 f) :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0 (Polynomial.mapRingHom f) := by
  let _ : Algebra A B := f.toAlgebra
  have hAB : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 A B :=
    (TauCeti.isStandardSyntomicOfRelativeDimension_iff 0 f).mp hf
  have hBC : TauCeti.IsStandardSyntomicOfRelativeDimension 0
      (algebraMap (Polynomial A) (Polynomial A ⊗[A] B)) :=
    TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr inferInstance
  let eB : B ⊗[A] Polynomial A ≃ₐ[B] Polynomial B :=
    (Algebra.TensorProduct.congr .refl (MvPolynomial.uniqueAlgEquiv A PUnit.{1}).symm).trans
      ((MvPolynomial.algebraTensorAlgEquiv A B).trans (MvPolynomial.uniqueAlgEquiv B PUnit.{1}))
  let e : Polynomial A ⊗[A] B ≃+* Polynomial B :=
    (Algebra.TensorProduct.comm A (Polynomial A) B).toRingEquiv.trans eB.toRingEquiv
  refine isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj
    (RingEquiv.refl (Polynomial A)) e ?_ hBC
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.refl_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hsmul : (Polynomial.C a : Polynomial A) ⊗ₜ[A] (1 : B) = (1 : Polynomial A) ⊗ₜ[A] f a := by
      calc (Polynomial.C a : Polynomial A) ⊗ₜ[A] (1 : B)
          = (a • (1 : Polynomial A)) ⊗ₜ[A] (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
        _ = (1 : Polynomial A) ⊗ₜ[A] (a • (1 : B)) := TensorProduct.smul_tmul a 1 1
        _ = (1 : Polynomial A) ⊗ₜ[A] f a := by rw [Algebra.smul_def, mul_one]; rfl
    rw [hsmul]; exact eB.commutes (f a)
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.refl_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
    change eB ((1 : B) ⊗ₜ[A] Polynomial.X) = Polynomial.X; simp [eB]

/-- For every commutative ring `R`, `d : ℕ`, and `m ≥ 1`, `MvPolynomial.expand m` on
`MvPolynomial (Fin d) R` (`X i ↦ X i ^ m`) is standard syntomic of relative dimension `0`. -/
theorem isStandardSyntomicOfRelativeDimension_expand_fin
    (R : Type u) [CommRing R] (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0
      (MvPolynomial.expand m : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R).toRingHom := by
  induction d with
  | zero =>
    let e₀ := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv
    refine isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj e₀.symm e₀.symm ?_
      (TauCeti.IsStandardSyntomicOfRelativeDimension.id R)
    ext i; simp [e₀]
  | succ d ih =>
    let A := MvPolynomial (Fin d) R
    let e := (MvPolynomial.finSuccEquiv R d).toRingEquiv
    have hcomp : TauCeti.IsStandardSyntomicOfRelativeDimension 0
        ((Polynomial.expand A m).toRingHom.comp
          (Polynomial.mapRingHom (MvPolynomial.expand m : A →ₐ[R] A).toRingHom)) :=
      (Polynomial.isStandardSyntomicOfRelativeDimension_expand A hm).comp
        (isStandardSyntomicOfRelativeDimension_polynomial_mapRingHom ih)
    have hcomm :
        ((Polynomial.expand A m).toRingHom.comp
            (Polynomial.mapRingHom (MvPolynomial.expand m : A →ₐ[R] A).toRingHom)).comp
          e.toRingHom = e.toRingHom.comp (MvPolynomial.expand m :
            MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin (d + 1)) R).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [e, MvPolynomial.finSuccEquiv_apply]
      · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [e, MvPolynomial.finSuccEquiv_X_succ]
    refine isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj e.symm e.symm
      (RingHom.ext fun x ↦ ?_) hcomp
    have hx := RingHom.congr_fun hcomm (e.symm x)
    simp only [RingHom.comp_apply] at hx ⊢
    have hxs : e.toRingHom (e.symm x) = x := e.apply_symm_apply x
    rw [hxs] at hx
    have hsym := congrArg e.symm hx
    change e.symm _ = e.symm (e _) at hsym
    rwa [e.symm_apply_apply] at hsym

/-- For every commutative ring `R`, finite index type `ι`, and `m ≥ 1`, `MvPolynomial.expand m` on
`MvPolynomial ι R` (`X i ↦ X i ^ m`) is standard syntomic of relative dimension `0`. -/
theorem isStandardSyntomicOfRelativeDimension_expand
    (R : Type u) (ι : Type v) [CommRing R] [Finite ι] {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0
      (MvPolynomial.expand m : MvPolynomial ι R →ₐ[R] MvPolynomial ι R).toRingHom := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := (MvPolynomial.renameEquiv R (Fintype.equivFin ι).symm).toRingEquiv
  refine isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj e e ?_
    (isStandardSyntomicOfRelativeDimension_expand_fin R (Fintype.card ι) hm)
  ext r <;> simp [e]

/-- For every commutative ring `R`, finite `ι`, and `m ≥ 1`, `(MvPolynomial.expand m).toRingHom`
is standard syntomic. -/
theorem isStandardSyntomic_expand
    (R : Type u) (ι : Type v) [CommRing R] [Finite ι] {m : ℕ} (hm : 1 ≤ m) :
    (MvPolynomial.expand m :
      MvPolynomial ι R →ₐ[R] MvPolynomial ι R).toRingHom.IsStandardSyntomic :=
  .of_isStandardSyntomicOfRelativeDimension (isStandardSyntomicOfRelativeDimension_expand R ι hm)

/-- For every commutative ring `R`, finite `ι`, and `m ≥ 1`, `(MvPolynomial.expand m).toRingHom`
is syntomic. -/
theorem isSyntomic_expand (R : Type u) (ι : Type v) [CommRing R] [Finite ι] {m : ℕ} (hm : 1 ≤ m) :
    (MvPolynomial.expand m : MvPolynomial ι R →ₐ[R] MvPolynomial ι R).toRingHom.IsSyntomic := by
  let f := (MvPolynomial.expand m : MvPolynomial ι R →ₐ[R] MvPolynomial ι R).toRingHom
  have hstd := (RingHom.isStandardSyntomic_iff f).mp (isStandardSyntomic_expand R ι hm)
  exact (RingHom.isSyntomic_iff f).mpr
    (@Algebra.IsSyntomic.of_isStandardSyntomic _ _ _ _ f.toAlgebra hstd)

/-- **Syntomicity of the absolute Frobenius on `𝔽_p[X_i]_{i ∈ ι}`** (Stacks Tag 0EC2): for every
prime `p` and finite `ι`, `frobenius (MvPolynomial ι (ZMod p)) p` is standard syntomic of relative
dimension `0`. -/
theorem isStandardSyntomicOfRelativeDimension_frobenius_zmod
    (p : ℕ) [Fact p.Prime] (ι : Type v) [Finite ι] :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0 (frobenius (MvPolynomial ι (ZMod p)) p) := by
  rw [show frobenius (MvPolynomial ι (ZMod p)) p =
    (MvPolynomial.expand p : MvPolynomial ι (ZMod p) →ₐ[ZMod p] _).toRingHom from
    RingHom.ext MvPolynomial.frobenius_zmod]
  exact isStandardSyntomicOfRelativeDimension_expand (ZMod p) ι (Nat.Prime.one_lt Fact.out).le

/-- Explicit `Fin d` specialization of
`MvPolynomial.isStandardSyntomicOfRelativeDimension_frobenius_zmod` (Stacks Tag 0EC2). -/
theorem isStandardSyntomicOfRelativeDimension_frobenius_zmod_fin (p : ℕ) [Fact p.Prime] (d : ℕ) :
    TauCeti.IsStandardSyntomicOfRelativeDimension 0
      (frobenius (MvPolynomial (Fin d) (ZMod p)) p) :=
  isStandardSyntomicOfRelativeDimension_frobenius_zmod p (Fin d)

/-- For every prime `p` and finite `ι`, `frobenius (MvPolynomial ι (ZMod p)) p` is standard
syntomic. -/
theorem isStandardSyntomic_frobenius_zmod (p : ℕ) [Fact p.Prime] (ι : Type v) [Finite ι] :
    (frobenius (MvPolynomial ι (ZMod p)) p).IsStandardSyntomic :=
  .of_isStandardSyntomicOfRelativeDimension
    (isStandardSyntomicOfRelativeDimension_frobenius_zmod p ι)

/-- For every prime `p` and finite `ι`, `frobenius (MvPolynomial ι (ZMod p)) p` is syntomic. -/
theorem isSyntomic_frobenius_zmod (p : ℕ) [Fact p.Prime] (ι : Type v) [Finite ι] :
    (frobenius (MvPolynomial ι (ZMod p)) p).IsSyntomic := by
  let f := frobenius (MvPolynomial ι (ZMod p)) p
  have hstd := (RingHom.isStandardSyntomic_iff f).mp (isStandardSyntomic_frobenius_zmod p ι)
  exact (RingHom.isSyntomic_iff f).mpr
    (@Algebra.IsSyntomic.of_isStandardSyntomic _ _ _ _ f.toAlgebra hstd)

/-- For every prime `p` and nonempty finite `ι`, `frobenius (MvPolynomial ι (ZMod p)) p` is not
smooth, separating standard syntomic morphisms of relative dimension `0` from smooth morphisms. -/
theorem not_smooth_frobenius_zmod (p : ℕ) [Fact p.Prime] (ι : Type v) [Finite ι] [Nonempty ι] :
    ¬ (frobenius (MvPolynomial ι (ZMod p)) p).Smooth := by
  classical
  let k := ZMod p; let B := MvPolynomial ι k; let A := MvPolynomial (ULift.{0} ι) k
  let eU : A ≃+* B := (MvPolynomial.renameEquiv k Equiv.ulift).toRingEquiv
  let f : A →+* B := (frobenius B p).comp eU.toRingHom; let _ : Algebra A B := f.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change MvPolynomial.C c = (eU (MvPolynomial.C c)) ^ p
    have heC : eU (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C Equiv.ulift c
    rw [heC, ← map_pow, ZMod.pow_card]
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 A B := by
    rw [← TauCeti.isStandardSyntomicOfRelativeDimension_iff 0 f]
    exact isStandardSyntomicOfRelativeDimension_of_ringEquiv_conj eU.symm (RingEquiv.refl B)
      (RingHom.ext fun x ↦ by simp [f]; rfl)
      (isStandardSyntomicOfRelativeDimension_frobenius_zmod p ι)
  let D₀ : Derivation k B Ω[B⁄k] := KaehlerDifferential.D k B
  have hpow_zero (a : B) : D₀ (a ^ p) = 0 := by
    rw [D₀.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]
  let δ : Derivation A B Ω[B⁄k] :=
    { toFun := D₀, map_add' := D₀.map_add, map_one_eq_zero' := D₀.map_one_eq_zero,
      leibniz' := D₀.leibniz,
      map_smul' a b := by
        change D₀ ((eU a) ^ p * b) = ((eU a) ^ p : B) • D₀ b
        rw [D₀.leibniz, hpow_zero, smul_zero, add_zero] }
  let φ : Ω[B⁄k] →ₗ[B] Ω[B⁄A] :=
    ((KaehlerDifferential.D A B).restrictScalars k).liftKaehlerDifferential
  let ψ : Ω[B⁄A] →ₗ[B] Ω[B⁄k] := δ.liftKaehlerDifferential
  have hψφ : ψ.comp φ = LinearMap.id :=
    Derivation.liftKaehlerDifferential_unique _ _ (by ext x; simp [φ, ψ, δ, D₀])
  have hφψ : φ.comp ψ = LinearMap.id :=
    Derivation.liftKaehlerDifferential_unique _ _ (by ext x; simp [φ, ψ, δ, D₀])
  let b : Module.Basis ι B Ω[B⁄A] :=
    (KaehlerDifferential.mvPolynomialBasis k ι).map (LinearEquiv.ofLinearMap ψ φ hψφ hφψ).symm
  let _ : Fintype ι := Fintype.ofFinite ι
  have : Module.Free B Ω[B⁄A] := .of_basis b; have : Module.Finite B Ω[B⁄A] := .of_basis b
  have hrank : 0 < Module.finrank B Ω[B⁄A] := by
    rw [Module.finrank_eq_card_basis b]; exact Fintype.card_pos
  have hfitt : TauCeti.fittingIdeal B Ω[B⁄A] 0 = ⊥ :=
    TauCeti.fittingIdeal_eq_bot_of_lt_finrank hrank
  obtain ⟨q, hq⟩ := Ideal.exists_maximal B; have : q.IsPrime := hq.isPrime
  have hnot_smAt : ¬ Algebra.IsSmoothAt A q :=
    (Ideal.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (R := A) (S := B) (n := 0) q).mp
      (by rw [hfitt]; exact bot_le)
  intro hsm
  have : Algebra.Smooth A B := (RingHom.Smooth.respectsIso.right (frobenius B p) eU hsm).toAlgebra
  have hsmAt : Algebra.IsSmoothAt A q := by
    have : PrimeSpectrum.mk q inferInstance ∈ Algebra.smoothLocus A B := by
      rw [Algebra.smoothLocus_eq_univ]; trivial
    exact this
  exact hnot_smAt hsmAt

/-- For every prime `p` and nonempty finite `ι`, `frobenius (MvPolynomial ι (ZMod p)) p` is not
étale. -/
theorem not_etale_frobenius_zmod (p : ℕ) [Fact p.Prime] (ι : Type v) [Finite ι] [Nonempty ι] :
    ¬ (frobenius (MvPolynomial ι (ZMod p)) p).Etale := by
  intro het; let _ := (frobenius (MvPolynomial ι (ZMod p)) p).toAlgebra
  have : Algebra.Etale (MvPolynomial ι (ZMod p)) (MvPolynomial ι (ZMod p)) := het
  exact not_smooth_frobenius_zmod p ι
    (inferInstance : Algebra.Smooth (MvPolynomial ι (ZMod p)) (MvPolynomial ι (ZMod p)))

/-- When `1 ≤ d`, `frobenius (MvPolynomial (Fin d) (ZMod p)) p` is not smooth. -/
theorem not_smooth_frobenius_zmod_fin (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    ¬ (frobenius (MvPolynomial (Fin d) (ZMod p)) p).Smooth :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; not_smooth_frobenius_zmod p (Fin d)

/-- When `1 ≤ d`, `frobenius (MvPolynomial (Fin d) (ZMod p)) p` is not étale. -/
theorem not_etale_frobenius_zmod_fin (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    ¬ (frobenius (MvPolynomial (Fin d) (ZMod p)) p).Etale :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; not_etale_frobenius_zmod p (Fin d)

end MvPolynomial
