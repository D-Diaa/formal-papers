module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RingHom.StandardSyntomic

import TauCeti.RingTheory.Syntomic.CohenMacaulay

/-!
# Dimensionless Standard Syntomic Algebras and Ring Homomorphisms

This module develops dimensionless standard syntomic algebras (`Algebra.IsStandardSyntomic`) and
ring homomorphisms (`RingHom.IsStandardSyntomic`) on top of
`TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension`, including étale and standard-smooth chart
bridges, uniqueness of relative dimension on nontrivial charts, permanence under composition,
base change, and localization away, and Cohen–Macaulay permanence.

## Main declarations

- `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.of_etale`,
  `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.eq_of_nontrivial`
- `Algebra.IsStandardSyntomic`, `Algebra.isStandardSyntomic_iff`,
  `Algebra.IsStandardSyntomic.of_isStandardSmooth`, `Algebra.IsStandardSyntomic.trans`,
  `Algebra.IsStandardSyntomic.isCohenMacaulay`
- `RingHom.IsStandardSyntomic`, `RingHom.isStandardSyntomic_stableUnderComposition`,
  `RingHom.isStandardSyntomic_isStableUnderBaseChange`,
  `RingHom.isStandardSyntomic_localizationPreserves`
-/

public section

open TensorProduct

universe u v w

namespace TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

/-- An étale algebra over a commutative ring is standard syntomic of relative dimension zero. -/
instance (priority := 100) of_etale
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [_root_.Algebra R S]
    [_root_.Algebra.Etale R S] :
    IsStandardSyntomicOfRelativeDimension 0 R S := by
  have : _root_.Algebra.IsStandardSmoothOfRelativeDimension 0 R S :=
    _root_.Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  infer_instance

/-- If a nontrivial `R`-algebra `S` is standard syntomic of relative dimensions `n` and `m`,
then `n = m`. -/
theorem eq_of_nontrivial
    {n m : ℕ} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [_root_.Algebra R S]
    [Nontrivial S] [h₁ : IsStandardSyntomicOfRelativeDimension n R S]
    [h₂ : IsStandardSyntomicOfRelativeDimension m R S] : n = m := by
  obtain ⟨q, hq⟩ := Ideal.exists_maximal S
  have : q.IsPrime := hq.isPrime
  let p := q.comap (algebraMap R S)
  have : q.LiesOver p := ⟨rfl⟩
  let Q := PrimeSpectrum.primesOverOrderIsoFiber R S p ⟨q, inferInstance, inferInstance⟩
  have : Nontrivial (p.Fiber S) := nontrivial_of_ne 0 1 fun h01 ↦
    Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h01 ▸ Ideal.zero_mem _))
  have hnm : (n : WithBot ℕ∞) = (m : WithBot ℕ∞) :=
    (h₁.ringKrullDim_fiber p).symm.trans (h₂.ringKrullDim_fiber p)
  exact_mod_cast hnm

end TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

/-! ### Dimensionless standard syntomic algebras and ring homomorphisms -/

namespace Algebra

/-- An `R`-algebra `S` is **standard syntomic** if it is standard syntomic of relative dimension
`n` over `R` for some natural number `n`. -/
class IsStandardSyntomic (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Witness that `S` is standard syntomic of some relative dimension `n` over `R`. -/
  exists_isStandardSyntomicOfRelativeDimension :
    ∃ n : ℕ, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S

/-- Characterization of `Algebra.IsStandardSyntomic` via existence of a relative dimension `n`. -/
@[simp, grind =]
theorem isStandardSyntomic_iff (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] :
    IsStandardSyntomic R S ↔
      ∃ n : ℕ, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

namespace IsStandardSyntomic

section Basic

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- An algebra that is standard syntomic of relative dimension `n` is standard syntomic. -/
theorem of_isStandardSyntomicOfRelativeDimension (n : ℕ)
    [h : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S] :
    IsStandardSyntomic R S :=
  ⟨⟨n, h⟩⟩

/-- Every standard syntomic algebra of relative dimension zero is standard syntomic. -/
instance (priority := 100) instOfZero
    [TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 R S] :
    IsStandardSyntomic R S :=
  of_isStandardSyntomicOfRelativeDimension 0

/-- Every standard syntomic algebra of relative dimension one is standard syntomic. -/
instance (priority := 100) instOfOne
    [TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R S] :
    IsStandardSyntomic R S :=
  of_isStandardSyntomicOfRelativeDimension 1

/-- Every standard smooth algebra is standard syntomic. -/
instance (priority := 100) of_isStandardSmooth [h : IsStandardSmooth R S] :
    IsStandardSyntomic R S := by
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.out
  have : IsStandardSmoothOfRelativeDimension P.dimension R S :=
    P.isStandardSmoothOfRelativeDimension rfl
  exact of_isStandardSyntomicOfRelativeDimension P.dimension

/-- A standard syntomic algebra is flat over its base ring. -/
theorem flat [h : IsStandardSyntomic R S] : Module.Flat R S :=
  let ⟨_, hn⟩ := h.1; hn.flat

/-- A standard syntomic algebra is of finite presentation over its base ring. -/
theorem finitePresentation [h : IsStandardSyntomic R S] : FinitePresentation R S :=
  let ⟨_, hn⟩ := h.1; hn.finitePresentation

/-- Standard syntomic algebras are invariant under `R`-algebra isomorphism. -/
theorem of_algEquiv {S' : Type w} [CommRing S'] [Algebra R S']
    [h : IsStandardSyntomic R S] (e : S ≃ₐ[R] S') :
    IsStandardSyntomic R S' :=
  let ⟨n, hn⟩ := h.1; ⟨⟨n, hn.of_algEquiv e⟩⟩

variable (R) in
/-- Every commutative ring is standard syntomic as an algebra over itself. -/
instance id : IsStandardSyntomic R R := by
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 R R :=
    TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mp
      (TauCeti.IsStandardSyntomicOfRelativeDimension.id R)
  exact of_isStandardSyntomicOfRelativeDimension 0

variable (R) in
/-- A polynomial algebra in finitely many variables is standard syntomic over its base ring. -/
instance mvPolynomial (ι : Type w) [Finite ι] :
    IsStandardSyntomic R (MvPolynomial ι R) :=
  ⟨⟨Nat.card ι, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.mvPolynomial R ι⟩⟩

/-- Standard syntomic algebras are stable under arbitrary base change. -/
instance baseChange (T : Type w) [CommRing T] [Algebra R T] [h : IsStandardSyntomic R S] :
    IsStandardSyntomic T (T ⊗[R] S) :=
  let ⟨n, _⟩ := h.1; of_isStandardSyntomicOfRelativeDimension n

variable (R S) in
/-- Standard syntomic algebras are closed under composition of scalar towers. -/
theorem trans (T : Type w) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [hS : IsStandardSyntomic R S] [hT : IsStandardSyntomic S T] :
    IsStandardSyntomic R T :=
  let ⟨n, _⟩ := hS.1
  let ⟨m, _⟩ := hT.1
  ⟨⟨n + m,
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans (R := R) (S := S) (T := T)⟩⟩

variable (S) in
/-- A localization of `R` away from one element is standard syntomic over `R`. -/
theorem localization_away (r : R) [IsLocalization.Away r S] : IsStandardSyntomic R S :=
  ⟨⟨0, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.localization_away S r⟩⟩

/-- Localizing a standard syntomic `R`-algebra `S` away from any `g ∈ S` yields a standard syntomic
`R`-algebra. -/
theorem trans_localization_away {T : Type w} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [h : IsStandardSyntomic R S] (g : S) [IsLocalization.Away g T] :
    IsStandardSyntomic R T :=
  let ⟨n, _⟩ := h.1
  ⟨⟨n, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away g⟩⟩

/-- An algebra that is standard syntomic over `R[1/r]` is standard syntomic over `R`. -/
theorem localization_away_trans {T : Type w} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (r : R) [IsLocalization.Away r S] [h : IsStandardSyntomic S T] :
    IsStandardSyntomic R T :=
  let ⟨n, _⟩ := h.1
  ⟨⟨n, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.localization_away_trans (S := S) r⟩⟩

end Basic

/-- A standard syntomic algebra over a field has Cohen–Macaulay prime localizations. -/
theorem isCohenMacaulay_localization {k : Type u} {A : Type v} [Field k] [CommRing A]
    [Algebra k A] [hA : IsStandardSyntomic k A] (p : Ideal A) [p.IsPrime] :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
  let ⟨n, _⟩ := hA.1
  TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay_localization
    (n := n) (k := k) p

/-- A standard syntomic algebra over a Cohen–Macaulay ring is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [TauCeti.Ring.IsCohenMacaulay R] [h : IsStandardSyntomic R S] :
    TauCeti.Ring.IsCohenMacaulay S :=
  let ⟨n, _⟩ := h.1
  TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay (n := n) (R := R)

end IsStandardSyntomic

end Algebra

namespace RingHom

/-- A ring homomorphism `f : R →+* S` is **standard syntomic** if `S` is a standard syntomic
`R`-algebra via `f.toAlgebra`. -/
def IsStandardSyntomic {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.IsStandardSyntomic R S _ _ f.toAlgebra

/-- Unfolding characterization of `RingHom.IsStandardSyntomic`. -/
theorem isStandardSyntomic_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) :
    f.IsStandardSyntomic ↔ @Algebra.IsStandardSyntomic R S _ _ f.toAlgebra :=
  Iff.rfl

/-- The ring-homomorphism and algebra notions of standard syntomicity agree on `algebraMap R S`. -/
@[simp, grind =]
theorem isStandardSyntomic_algebraMap {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).IsStandardSyntomic ↔ Algebra.IsStandardSyntomic R S := by
  rw [isStandardSyntomic_iff, toAlgebra_algebraMap]

namespace IsStandardSyntomic

/-- A ring homomorphism that is standard syntomic of relative dimension `n` is standard
syntomic. -/
theorem of_isStandardSyntomicOfRelativeDimension {n : ℕ} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S}
    (hf : TauCeti.IsStandardSyntomicOfRelativeDimension n f) :
    f.IsStandardSyntomic := by
  let _ := f.toAlgebra
  exact ⟨⟨n, (TauCeti.isStandardSyntomicOfRelativeDimension_iff n f).mp hf⟩⟩

/-- The identity homomorphism of any commutative ring is standard syntomic. -/
theorem id (R : Type u) [CommRing R] : (RingHom.id R).IsStandardSyntomic :=
  of_isStandardSyntomicOfRelativeDimension (TauCeti.IsStandardSyntomicOfRelativeDimension.id R)

/-- Standard syntomic ring homomorphisms are closed under composition. -/
theorem comp {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] {g : S →+* T} {f : R →+* S}
    (hg : g.IsStandardSyntomic) (hf : f.IsStandardSyntomic) :
    (g.comp f).IsStandardSyntomic := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  have : Algebra.IsStandardSyntomic R S := hf
  have : Algebra.IsStandardSyntomic S T := hg
  exact Algebra.IsStandardSyntomic.trans R S T

/-- Standard syntomic ring homomorphisms are flat. -/
theorem flat {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsStandardSyntomic) : f.Flat := by
  let _ := f.toAlgebra
  exact Algebra.IsStandardSyntomic.flat (h := hf)

/-- Standard syntomic ring homomorphisms are of finite presentation. -/
theorem finitePresentation {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsStandardSyntomic) : f.FinitePresentation := by
  let _ := f.toAlgebra
  exact Algebra.IsStandardSyntomic.finitePresentation (h := hf)

end IsStandardSyntomic

/-- Being standard syntomic is stable under composition of ring homomorphisms. -/
theorem isStandardSyntomic_stableUnderComposition :
    StableUnderComposition @IsStandardSyntomic :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hg.comp hf

/-- Localization away from a single element is standard syntomic. -/
theorem isStandardSyntomic_holdsForLocalizationAway :
    HoldsForLocalizationAway @IsStandardSyntomic := by
  intro R S _ _ _ r _
  rw [isStandardSyntomic_algebraMap]
  exact Algebra.IsStandardSyntomic.localization_away S r

/-- Being standard syntomic is stable under composition with localization away on either side. -/
theorem isStandardSyntomic_stableUnderCompositionWithLocalizationAway :
    StableUnderCompositionWithLocalizationAway @IsStandardSyntomic :=
  isStandardSyntomic_stableUnderComposition.stableUnderCompositionWithLocalizationAway
    isStandardSyntomic_holdsForLocalizationAway

/-- Being standard syntomic respects ring isomorphisms on both source and target. -/
theorem isStandardSyntomic_respectsIso :
    RespectsIso @IsStandardSyntomic :=
  isStandardSyntomic_stableUnderCompositionWithLocalizationAway.respectsIso

/-- Being standard syntomic is stable under arbitrary base change. -/
theorem isStandardSyntomic_isStableUnderBaseChange :
    IsStableUnderBaseChange @IsStandardSyntomic := by
  refine .mk isStandardSyntomic_respectsIso fun R S T _ _ _ _ _ h ↦ ?_
  have : Algebra.IsStandardSyntomic R T := isStandardSyntomic_algebraMap.mp h
  exact isStandardSyntomic_algebraMap.mpr inferInstance

/-- Being standard syntomic is preserved by arbitrary localizations. -/
theorem isStandardSyntomic_localizationPreserves :
    LocalizationPreserves @IsStandardSyntomic :=
  isStandardSyntomic_isStableUnderBaseChange.localizationPreserves

end RingHom
