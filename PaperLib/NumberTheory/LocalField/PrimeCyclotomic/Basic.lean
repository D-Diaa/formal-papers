module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.Monogenic
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.TotallyRamified

/-!
# Prime Cyclotomic Extensions of `ℚ_[p]`: Local-Field Structure, Valuation, and Fractional Ideals

For any prime `p`, let `K = PadicPrimeCyclotomic p := CyclotomicField p ℚ_[p]` be the `p`-th
cyclotomic extension of `ℚ_[p]`, with distinguished primitive `p`-th root of unity `θ = zeta p`
and uniformizer `κ = kappa p = θ - 1 ∈ 𝒪[K]`.

This file establishes:
1. Canonical local-field instances (`FiniteDimensional`, `IsGalois`, `ValuativeRel`,
   `TopologicalSpace`, `ValuativeExtension`, `IsNonarchimedeanLocalField`, `FinitePadicExtension`),
   total ramification (`e = p - 1`, `f = 1`), the uniformizer `κ = θ - 1` generating `𝒪[K]` over
   `𝒪[ℚ_[p]]` and `𝓂[K]`, the residue field `𝓀[K] ≃+* ZMod p`, quotient cardinalities
   `#((𝓂[K] ^ i) / (𝓂[K] ^ m)) = p ^ (m - i)`, and the congruence `κ ^ (p - 1) + p ∈ 𝓂[K] ^ p`.
2. The `WithTop ℤ`-valued normalized additive valuation `intVal p : K → WithTop ℤ` and the
   two-sided fractional ideal powers `pPow p n : Submodule 𝒪[K] K` for all `n : ℤ`, with explicit
   `𝒪[ℚ_[p]]`-bases `pPowBasis p n` (`{κ ^ (n + j) | 0 ≤ j < p - 1}`) and quotient cardinalities
   `#(pPow p i / pPow p m) = p ^ (m - i).toNat`.

## Main declarations

* `TauCeti.PadicPrimeCyclotomic`: abbreviation for `CyclotomicField p ℚ_[p]`.
* `TauCeti.PadicPrimeCyclotomic.zeta`, `TauCeti.PadicPrimeCyclotomic.integerZeta`,
  `TauCeti.PadicPrimeCyclotomic.kappa`,
  `TauCeti.PadicPrimeCyclotomic.irreducible_cyclotomic`: distinguished root of unity, uniformizer,
  and irreducibility of `Φ_p` over `ℚ_[p]`.
* `TauCeti.PadicPrimeCyclotomic.finrank_eq_pred`,
  `TauCeti.PadicPrimeCyclotomic.inertiaDegree_eq_one`,
  `TauCeti.PadicPrimeCyclotomic.ramificationIndex_eq_pred`,
  `TauCeti.PadicPrimeCyclotomic.isTotallyRamified`,
  `TauCeti.PadicPrimeCyclotomic.irreducible_kappa`,
  `TauCeti.PadicPrimeCyclotomic.isUniformizer_kappa`,
  `TauCeti.PadicPrimeCyclotomic.adjoin_kappa_eq_top`,
  `TauCeti.PadicPrimeCyclotomic.maximalIdeal_eq_span_kappa`,
  `TauCeti.PadicPrimeCyclotomic.kappa_pow_pred_add_p_mem_maximalIdeal_pow`,
  `TauCeti.PadicPrimeCyclotomic.residueFieldEquivZMod`,
  `TauCeti.PadicPrimeCyclotomic.natCard_residueField`,
  `TauCeti.PadicPrimeCyclotomic.natCard_quotient_maximalIdeal_pow`,
  `TauCeti.PadicPrimeCyclotomic.natCard_maximalIdeal_pow_quotient`.
* `TauCeti.PadicPrimeCyclotomic.intVal`, `TauCeti.PadicPrimeCyclotomic.pPow`,
  `TauCeti.PadicPrimeCyclotomic.integerRingEquivPPow`,
  `TauCeti.PadicPrimeCyclotomic.pPowBasis`,
  `TauCeti.PadicPrimeCyclotomic.natCard_pPow_quotient`.
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing

namespace TauCeti

/-- The `p`-th cyclotomic extension `ℚ_[p](ζ_p)` of `ℚ_[p]` for a prime `p`. -/
abbrev PadicPrimeCyclotomic (p : ℕ) [Fact p.Prime] : Type :=
  CyclotomicField p ℚ_[p]

namespace PadicPrimeCyclotomic

/-! ### 1. Canonical local-field instances, total ramification, and uniformizer `κ` -/

section Basic

variable (p : ℕ) [hp : Fact p.Prime]

/-- `PadicPrimeCyclotomic p` is finite-dimensional over `ℚ_[p]`. -/
instance instFiniteDimensional : FiniteDimensional ℚ_[p] (PadicPrimeCyclotomic p) :=
  IsCyclotomicExtension.finiteDimensional {p} ℚ_[p] (PadicPrimeCyclotomic p)

/-- `PadicPrimeCyclotomic p` is Galois over `ℚ_[p]`. -/
instance instIsGalois : IsGalois ℚ_[p] (PadicPrimeCyclotomic p) :=
  IsCyclotomicExtension.isGalois {p} ℚ_[p] (PadicPrimeCyclotomic p)

/-- The canonical valuative relation extending `ℚ_[p]` to `PadicPrimeCyclotomic p`. -/
@[implicit_reducible]
instance instValuativeRel : ValuativeRel (PadicPrimeCyclotomic p) :=
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (PadicPrimeCyclotomic p) :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] (PadicPrimeCyclotomic p)
  algebraicExtensionValuativeRel ℚ_[p] (PadicPrimeCyclotomic p)

/-- The canonical nonarchimedean topology on `PadicPrimeCyclotomic p`. -/
@[implicit_reducible]
instance instTopologicalSpace : TopologicalSpace (PadicPrimeCyclotomic p) :=
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (PadicPrimeCyclotomic p) :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] (PadicPrimeCyclotomic p)
  algebraicExtensionNormedFieldTopology ℚ_[p] (PadicPrimeCyclotomic p)

/-- `PadicPrimeCyclotomic p / ℚ_[p]` is a compatible valuative extension. -/
instance instValuativeExtension : ValuativeExtension ℚ_[p] (PadicPrimeCyclotomic p) :=
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (PadicPrimeCyclotomic p) :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] (PadicPrimeCyclotomic p)
  algebraicExtension_valuativeExtension ℚ_[p] (PadicPrimeCyclotomic p)

/-- `PadicPrimeCyclotomic p` is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalField : IsNonarchimedeanLocalField (PadicPrimeCyclotomic p) :=
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (PadicPrimeCyclotomic p) :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] (PadicPrimeCyclotomic p)
  finiteExtension_isNonarchimedeanLocalField ℚ_[p] (PadicPrimeCyclotomic p)

/-- `PadicPrimeCyclotomic p` is a finite compatible `p`-adic extension of `ℚ_[p]`. -/
instance instFinitePadicExtension : FinitePadicExtension (PadicPrimeCyclotomic p) p :=
  FinitePadicExtension.ofInstances (PadicPrimeCyclotomic p) p

/-- The scalar tower `𝒪[ℚ_[p]] → 𝒪[K] → K`. -/
instance instIsScalarTowerIntegerRing :
    IsScalarTower 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] (PadicPrimeCyclotomic p) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (Valuation.HasExtension.coe_algebraMap_valuationSubring_eq
      (ValuativeRel.valuation _) (ValuativeRel.valuation _) x).symm

/-- The distinguished primitive `p`-th root of unity in `PadicPrimeCyclotomic p`. -/
def zeta : PadicPrimeCyclotomic p :=
  IsCyclotomicExtension.zeta p ℚ_[p] (PadicPrimeCyclotomic p)

/-- Identify `zeta p` with Mathlib's cyclotomic generator. -/
theorem zeta_def : zeta p = IsCyclotomicExtension.zeta p ℚ_[p] (PadicPrimeCyclotomic p) := (rfl)

/-- `zeta p` is a primitive `p`-th root of unity. -/
theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta p) p :=
  IsCyclotomicExtension.zeta_spec p ℚ_[p] (PadicPrimeCyclotomic p)

/-- The `p`-th cyclotomic polynomial is irreducible over `ℚ_[p]`. -/
theorem irreducible_cyclotomic : Irreducible (cyclotomic p ℚ_[p]) := by
  simpa only [pow_one] using irreducible_cyclotomic_prime_pow_ratPadic p 1

/-- The degree of `ℚ_[p](ζ_p) / ℚ_[p]` is `p - 1`. -/
@[simp]
theorem finrank_eq_pred : Module.finrank ℚ_[p] (PadicPrimeCyclotomic p) = p - 1 := by
  rw [IsCyclotomicExtension.finrank (PadicPrimeCyclotomic p) (irreducible_cyclotomic p),
    Nat.totient_prime hp.out]

private theorem integral_zeta : IsIntegral 𝒪[ℚ_[p]] (zeta p) :=
  ⟨X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero,
    by simp [(isPrimitiveRoot_zeta p).pow_eq_one]⟩

/-- The distinguished primitive `p`-th root of unity as an element of
`𝒪[PadicPrimeCyclotomic p]`. -/
def integerZeta : 𝒪[PadicPrimeCyclotomic p] :=
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] (PadicPrimeCyclotomic p) :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] (PadicPrimeCyclotomic p)
  ⟨zeta p, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation ℚ_[p])) _).1 (integral_zeta p)⟩

/-- Coercion of `integerZeta p` to `PadicPrimeCyclotomic p`. -/
@[simp, grind =]
theorem coe_integerZeta : (integerZeta p : PadicPrimeCyclotomic p) = zeta p := (rfl)

/-- The canonical uniformizer `κ = θ - 1 ∈ 𝒪[PadicPrimeCyclotomic p]`. -/
def kappa : 𝒪[PadicPrimeCyclotomic p] := integerZeta p - 1

/-- Definition of `kappa p`. -/
theorem kappa_def : kappa p = integerZeta p - 1 := (rfl)

/-- Coercion of `kappa p` to `PadicPrimeCyclotomic p`. -/
@[simp, grind =]
theorem coe_kappa : (kappa p : PadicPrimeCyclotomic p) = zeta p - 1 := (rfl)

private theorem norm_zeta_sub_one_eq_p :
    Algebra.norm ℚ_[p] (zeta p - 1) = (p : ℚ_[p]) ∨
      Algebra.norm ℚ_[p] (zeta p - 1) = -(p : ℚ_[p]) := by
  by_cases hp2 : p = 2
  · right
    subst hp2
    have hζ : zeta 2 = -1 := (isPrimitiveRoot_zeta 2).eq_neg_one_of_two_right
    have hsub : zeta 2 - 1 = algebraMap ℚ_[2] (PadicPrimeCyclotomic 2) (-2) := by
      rw [hζ, map_neg, map_ofNat]
      ring
    rw [hsub, Algebra.norm_algebraMap, finrank_eq_pred 2]
    norm_num
  · left
    exact (isPrimitiveRoot_zeta p).norm_sub_one_of_prime_ne_two' (irreducible_cyclotomic p) hp2

private theorem norm_kappa_associated_p :
    Associated (Algebra.norm 𝒪[ℚ_[p]] (kappa p)) (p : 𝒪[ℚ_[p]]) := by
  have hnorm := norm_zeta_sub_one_eq_p p
  rcases hnorm with h | h
  · have heq : Algebra.norm 𝒪[ℚ_[p]] (kappa p) = (p : 𝒪[ℚ_[p]]) := by
      apply Subtype.ext
      rw [coe_norm_integerRing, coe_kappa, h]
      simp
    rw [heq]
  · have heq : Algebra.norm 𝒪[ℚ_[p]] (kappa p) = -(p : 𝒪[ℚ_[p]]) := by
      apply Subtype.ext
      rw [coe_norm_integerRing, coe_kappa, h]
      simp
    rw [heq]
    exact Associated.neg_left Associated.rfl

private theorem inertiaDegree_and_addVal :
    inertiaDegree ℚ_[p] (PadicPrimeCyclotomic p) = 1 ∧
      _root_.IsDiscreteValuationRing.addVal 𝒪[PadicPrimeCyclotomic p] (kappa p) = 1 := by
  have h := addVal_norm (K := ℚ_[p]) (kappa p)
  have hadd :
      _root_.IsDiscreteValuationRing.addVal 𝒪[ℚ_[p]] (Algebra.norm 𝒪[ℚ_[p]] (kappa p)) = 1 := by
    rw [(_root_.IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2
      (norm_kappa_associated_p p)]
    exact _root_.IsDiscreteValuationRing.addVal_uniformizer (Padic.irreducible_natCast_self p)
  rw [hadd, nsmul_eq_mul] at h
  obtain ⟨hf, hval⟩ := mul_eq_one.1 h.symm
  exact ⟨by exact_mod_cast hf, hval⟩

/-- The residue degree of `ℚ_[p](ζ_p) / ℚ_[p]` is `1`. -/
@[simp]
theorem inertiaDegree_eq_one : inertiaDegree ℚ_[p] (PadicPrimeCyclotomic p) = 1 :=
  (inertiaDegree_and_addVal p).1

/-- The ramification index of `ℚ_[p](ζ_p) / ℚ_[p]` is `p - 1`. -/
@[simp]
theorem ramificationIndex_eq_pred : ramificationIndex ℚ_[p] (PadicPrimeCyclotomic p) = p - 1 := by
  simpa using ramificationIndex_mul_inertiaDegree ℚ_[p] (PadicPrimeCyclotomic p)

/-- `ℚ_[p](ζ_p) / ℚ_[p]` is totally ramified. -/
theorem isTotallyRamified : IsTotallyRamified ℚ_[p] (PadicPrimeCyclotomic p) :=
  (isTotallyRamified_iff_inertiaDegree_eq_one _ _).2 (inertiaDegree_eq_one p)

/-- `κ = ζ_p - 1` is irreducible (a uniformizer) in `𝒪[PadicPrimeCyclotomic p]`. -/
theorem irreducible_kappa : Irreducible (kappa p) :=
  (TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible).1
    (inertiaDegree_and_addVal p).2

/-- `κ` is nonzero in `PadicPrimeCyclotomic p`. -/
theorem coe_kappa_ne_zero : (kappa p : PadicPrimeCyclotomic p) ≠ 0 :=
  fun h ↦ (irreducible_kappa p).ne_zero (Subtype.ext h)

/-- `κ` as a unit of `PadicPrimeCyclotomic p` is a uniformizer. -/
theorem isUniformizer_kappa :
    IsUniformizer (PadicPrimeCyclotomic p)
      (Units.mk0 (kappa p : PadicPrimeCyclotomic p) (coe_kappa_ne_zero p)) :=
  (isUniformizer_iff_exists_irreducible _ _).2 ⟨kappa p, irreducible_kappa p, rfl⟩

/-- The ring of integers `𝒪[ℚ_[p](ζ_p)]` is generated over `𝒪[ℚ_[p]]` by `κ`. -/
theorem adjoin_kappa_eq_top : Algebra.adjoin 𝒪[ℚ_[p]] {kappa p} = ⊤ :=
  (isTotallyRamified p).adjoin_eq_top_of_irreducible (irreducible_kappa p)

/-- The maximal ideal of `𝒪[ℚ_[p](ζ_p)]` is generated by `κ`. -/
theorem maximalIdeal_eq_span_kappa : 𝓂[PadicPrimeCyclotomic p] = Ideal.span {kappa p} :=
  (irreducible_kappa p).maximalIdeal_eq

/-- The residue field of `PadicPrimeCyclotomic p` has cardinality `p`. -/
@[simp high]
theorem natCard_residueField : Nat.card 𝓀[PadicPrimeCyclotomic p] = p := by
  rw [TauCeti.natCard_residueField ℚ_[p] (PadicPrimeCyclotomic p),
    inertiaDegree_eq_one p, pow_one, _root_.Padic.natCard_residueField]

/-- Canonical ring isomorphism `𝓀[PadicPrimeCyclotomic p] ≃+* ZMod p`. -/
def residueFieldEquivZMod : 𝓀[PadicPrimeCyclotomic p] ≃+* ZMod p :=
  let hbij : Function.Bijective (algebraMap 𝓀[ℚ_[p]] 𝓀[PadicPrimeCyclotomic p]) :=
    ⟨RingHom.injective _, (isTotallyRamified_iff_surjective_algebraMap_residueField _ _).1
      (isTotallyRamified p)⟩
  ((RingEquiv.ofBijective _ hbij).symm.trans
    (IsLocalRing.ResidueField.mapEquiv (_root_.Padic.integerRingEquiv p))).trans
    PadicInt.residueField

/-- The quotient `𝒪[K] ⧸ 𝓂[K] ^ k` has cardinality `p ^ k`. -/
@[simp]
theorem natCard_quotient_maximalIdeal_pow (k : ℕ) :
    Nat.card (𝒪[PadicPrimeCyclotomic p] ⧸ 𝓂[PadicPrimeCyclotomic p] ^ k) = p ^ k := by
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    natCard_residueField p]

/-- For `i ≤ m`, the quotient `𝓂[K] ^ i ⧸ (𝓂[K] ^ m).comap (𝓂[K] ^ i).subtype` has cardinality
`p ^ (m - i)`. -/
theorem natCard_maximalIdeal_pow_quotient {i m : ℕ} (him : i ≤ m) :
    Nat.card
        ((𝓂[PadicPrimeCyclotomic p] ^ i : Ideal 𝒪[PadicPrimeCyclotomic p]) ⧸
          Submodule.comap
            (𝓂[PadicPrimeCyclotomic p] ^ i : Ideal 𝒪[PadicPrimeCyclotomic p]).subtype
            (𝓂[PadicPrimeCyclotomic p] ^ m : Ideal 𝒪[PadicPrimeCyclotomic p])) =
      p ^ (m - i) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le him
  rw [Nat.add_sub_cancel_left]
  let S := 𝒪[PadicPrimeCyclotomic p]
  let I : Ideal S := 𝓂[PadicPrimeCyclotomic p] ^ i
  let J : Ideal S := 𝓂[PadicPrimeCyclotomic p] ^ (i + e)
  have hrel := TauCeti.IsDiscreteValuationRing.relIndex_maximalIdeal_pow_add (S := S) i e
  rw [natCard_residueField p] at hrel
  have hcard : Nat.card (I ⧸ Submodule.comap I.subtype J) =
      J.toAddSubgroup.relIndex I.toAddSubgroup := by
    rw [AddSubgroup.relIndex, AddSubgroup.index]
    rfl
  exact hcard.trans hrel

private lemma sum_Ico_choose_eq (k n : ℕ) :
    ∑ r ∈ Finset.Ico k n, r.choose k = n.choose (k + 1) := by
  induction n with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (Nat.zero_le k), Finset.sum_empty, Nat.choose_zero_succ]
  | succ n ih =>
    by_cases hkn : k ≤ n
    · rw [Finset.sum_Ico_succ_top hkn, ih, add_comm, Nat.choose_succ_succ]
    · have h1 : Finset.Ico k (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

/-- The fundamental congruence `κ ^ (p - 1) + p ∈ 𝓂[K] ^ p`. -/
theorem kappa_pow_pred_add_p_mem_maximalIdeal_pow :
    (kappa p) ^ (p - 1) + (p : 𝒪[PadicPrimeCyclotomic p]) ∈ 𝓂[PadicPrimeCyclotomic p] ^ p := by
  have hgeom : ∑ r ∈ Finset.range p, (integerZeta p) ^ r = 0 := by
    apply Subtype.ext
    push_cast
    simp only [coe_integerZeta]
    exact (isPrimitiveRoot_zeta p).geom_sum_eq_zero hp.out.one_lt
  have hbinom : ∀ r ∈ Finset.range p,
      (integerZeta p) ^ r =
        ∑ k ∈ Finset.range (r + 1),
          (r.choose k : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k := by
    intro r _
    have h1 : integerZeta p = kappa p + 1 := by
      rw [kappa_def]
      ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_eq :
      ∑ r ∈ Finset.range p, (integerZeta p) ^ r =
        ∑ k ∈ Finset.range p,
          ((p.choose (k + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k) := by
    calc ∑ r ∈ Finset.range p, (integerZeta p) ^ r
        = ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range (r + 1),
            (r.choose k : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k :=
          Finset.sum_congr rfl hbinom
      _ = ∑ k ∈ Finset.range p, ∑ r ∈ Finset.Ico k p,
            (r.choose k : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨r, k⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h ⊢
            omega
          · intro ⟨r₁, k₁⟩ _ ⟨r₂, k₂⟩ _ h
            cases h; rfl
          · intro ⟨k, r⟩ h
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h
            dsimp only at h
            refine ⟨⟨r, k⟩, ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
            dsimp only
            exact ⟨h.2.2, by omega⟩
          · intro _ _; rfl
      _ = ∑ k ∈ Finset.range p,
            ((∑ r ∈ Finset.Ico k p, r.choose k : ℕ) : 𝒪[PadicPrimeCyclotomic p]) *
              (kappa p) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ = ∑ k ∈ Finset.range p,
            ((p.choose (k + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_Ico_choose_eq]
  rw [hsum_eq] at hgeom
  have hp1 : 0 < p := hp.out.pos
  have hsplit : ∑ k ∈ Finset.range p,
      ((p.choose (k + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k) =
      (p : 𝒪[PadicPrimeCyclotomic p]) + (kappa p) ^ (p - 1) +
        ∑ k ∈ Finset.Ioo 0 (p - 1),
          ((p.choose (k + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k) := by
    have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
    have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp_sub
    rw [hrange, Finset.sum_range_succ]
    have hlast : (p.choose (p - 1 + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ (p - 1) =
        (kappa p) ^ (p - 1) := by
      rw [← hp_sub, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hlast]
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    rw [Finset.sum_range_eq_add_Ico _ hpos]
    have hfirst : (p.choose (0 + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ 0 =
        (p : 𝒪[PadicPrimeCyclotomic p]) := by
      simp
    rw [hfirst]
    have hico : Finset.Ico 1 (p - 1) = Finset.Ioo 0 (p - 1) := rfl
    rw [hico]
    ring
  have hmid : ∑ k ∈ Finset.Ioo 0 (p - 1),
      ((p.choose (k + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k) ∈
      𝓂[PadicPrimeCyclotomic p] ^ p := by
    refine Ideal.sum_mem _ fun k hk ↦ ?_
    simp only [Finset.mem_Ioo] at hk
    have hdvd : p ∣ p.choose (k + 1) :=
      Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.cast_mul]
    have hp_mem : (p : 𝒪[PadicPrimeCyclotomic p]) ∈ 𝓂[PadicPrimeCyclotomic p] ^ (p - 1) := by
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]
      have hval : _root_.IsDiscreteValuationRing.addVal 𝒪[PadicPrimeCyclotomic p]
          (p : 𝒪[PadicPrimeCyclotomic p]) = ((p - 1 : ℕ) : ℕ∞) := by
        rw [← map_natCast (algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p]) p, addVal_algebraMap,
          _root_.IsDiscreteValuationRing.addVal_uniformizer (Padic.irreducible_natCast_self p),
          ramificationIndex_eq_pred p, nsmul_one]
      rw [hval]
    have hk_mem : (kappa p) ^ k ∈ 𝓂[PadicPrimeCyclotomic p] ^ 1 := by
      rw [pow_one, maximalIdeal_eq_span_kappa p, Ideal.mem_span_singleton]
      exact dvd_pow_self _ (by omega)
    have hmul : (p : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k ∈
        𝓂[PadicPrimeCyclotomic p] ^ (p - 1) * 𝓂[PadicPrimeCyclotomic p] ^ 1 :=
      Ideal.mul_mem_mul hp_mem hk_mem
    rw [← pow_add, Nat.sub_add_cancel hp1] at hmul
    have hrew : (p : 𝒪[PadicPrimeCyclotomic p]) * (c : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k =
        (c : 𝒪[PadicPrimeCyclotomic p]) * ((p : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k) := by
      ring
    rw [hrew]
    exact Ideal.mul_mem_left _ _ hmul
  have heq : (kappa p) ^ (p - 1) + (p : 𝒪[PadicPrimeCyclotomic p]) =
      -(∑ k ∈ Finset.Ioo 0 (p - 1),
        ((p.choose (k + 1) : 𝒪[PadicPrimeCyclotomic p]) * (kappa p) ^ k)) := by
    linear_combination hgeom - hsplit
  rw [heq]
  exact Submodule.neg_mem _ hmid

end Basic

/-! ### 2. Normalized additive valuation `intVal` and fractional ideals `pPow` -/

section ValuationAndPPow

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `WithTop ℤ`-valued normalized additive valuation on `PadicPrimeCyclotomic p`, with
`intVal p 0 = ⊤` and `intVal p x = (normalizedValuation K (Units.mk0 x hx)).toAdd` for `x ≠ 0`. -/
def intVal (x : PadicPrimeCyclotomic p) : WithTop ℤ :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ ⊤)
    (fun hx ↦
      ((TauCeti.normalizedValuation (PadicPrimeCyclotomic p) (Units.mk0 x hx)).toAdd : WithTop ℤ))

/-- Defining formula of `intVal p`. -/
theorem intVal_def (x : PadicPrimeCyclotomic p) :
    intVal p x =
      @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ ⊤)
        (fun hx ↦
          ((TauCeti.normalizedValuation (PadicPrimeCyclotomic p) (Units.mk0 x hx)).toAdd :
            WithTop ℤ)) := (rfl)

/-- The valuation of `0` is `⊤`. -/
@[simp, grind =]
theorem intVal_zero : intVal p 0 = ⊤ := by
  rw [intVal_def, dite_eq_left rfl]

/-- For nonzero `x`, `intVal p x` is the additive normalized valuation of `Units.mk0 x hx`. -/
theorem intVal_ne_zero {x : PadicPrimeCyclotomic p} (hx : x ≠ 0) :
    intVal p x =
      ((TauCeti.normalizedValuation (PadicPrimeCyclotomic p) (Units.mk0 x hx)).toAdd :
        WithTop ℤ) := by
  rw [intVal_def, dite_eq_right hx]

/-- `intVal p x = ⊤` if and only if `x = 0`. -/
@[simp, grind =]
theorem intVal_eq_top_iff {x : PadicPrimeCyclotomic p} : intVal p x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [intVal_ne_zero p hx, hx]

/-- The valuation of `1` is `0`. -/
@[simp, grind =]
theorem intVal_one : intVal p 1 = 0 := by
  rw [intVal_ne_zero p one_ne_zero]
  have h1 : Units.mk0 (1 : PadicPrimeCyclotomic p) one_ne_zero = 1 := Units.ext rfl
  rw [h1, map_one, toAdd_one]
  rfl

/-- Negation preserves `intVal`. -/
@[simp, grind =]
theorem intVal_neg (x : PadicPrimeCyclotomic p) : intVal p (-x) = intVal p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [intVal_ne_zero p hnx, intVal_ne_zero p hx]
    have hu : Units.mk0 (-x) hnx = -(Units.mk0 x hx) := Units.ext rfl
    rw [hu, normalizedValuation_neg]

/-- `intVal` turns multiplication into addition in `WithTop ℤ`. -/
@[simp, grind =]
theorem intVal_mul (x y : PadicPrimeCyclotomic p) :
    intVal p (x * y) = intVal p x + intVal p y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [intVal_ne_zero p hxy, intVal_ne_zero p hx, intVal_ne_zero p hy]
  have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
  rw [hu, map_mul, toAdd_mul, WithTop.coe_add]

/-- `intVal` of a natural power `x ^ n` is `n • intVal p x`. -/
@[simp, grind =]
theorem intVal_pow (x : PadicPrimeCyclotomic p) (n : ℕ) :
    intVal p (x ^ n) = n • intVal p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, intVal_mul, ih, succ_nsmul]

/-- `intVal` of an integer power `x ^ n` for nonzero `x`. -/
theorem intVal_zpow {x : PadicPrimeCyclotomic p} (hx : x ≠ 0) (n : ℤ) :
    intVal p (x ^ n) =
      ((n * (TauCeti.normalizedValuation (PadicPrimeCyclotomic p) (Units.mk0 x hx)).toAdd : ℤ) :
        WithTop ℤ) := by
  have hxn : x ^ n ≠ 0 := zpow_ne_zero n hx
  rw [intVal_ne_zero p hxn]
  have hu : Units.mk0 (x ^ n) hxn = Units.mk0 x hx ^ n := Units.ext (by simp)
  rw [hu, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

/-- The uniformizer `κ` has valuation `1`. -/
theorem intVal_coe_kappa : intVal p (kappa p : PadicPrimeCyclotomic p) = 1 := by
  rw [intVal_ne_zero p (coe_kappa_ne_zero p),
    normalizedValuation_irreducible (irreducible_kappa p), toAdd_ofAdd]
  rfl

/-- The uniformizer `θ - 1` has valuation `1` (simp-normal form of `intVal_coe_kappa`). -/
@[simp, grind =]
theorem intVal_zeta_sub_one : intVal p (zeta p - 1) = 1 := by
  simpa only [coe_kappa] using intVal_coe_kappa p

/-- Order comparison between `intVal` and `ValuativeRel.valuation`:
`intVal p x ≤ intVal p y ↔ valuation K y ≤ valuation K x`. -/
theorem intVal_le_intVal_iff_valuation_le (x y : PadicPrimeCyclotomic p) :
    intVal p x ≤ intVal p y ↔
      valuation (PadicPrimeCyclotomic p) y ≤ valuation (PadicPrimeCyclotomic p) x := by
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hx : x = 0
  · subst hx
    have hvy : valuation (PadicPrimeCyclotomic p) y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
    simp [intVal_ne_zero p hy, hvy]
  rw [intVal_ne_zero p hx, intVal_ne_zero p hy, WithTop.coe_le_coe]
  exact toAdd_normalizedValuation_le_iff_valuation_le (Units.mk0 x hx) (Units.mk0 y hy)

/-- Strong triangle inequality for `intVal`: `min (intVal p x) (intVal p y) ≤ intVal p (x + y)`. -/
theorem intVal_add_ge_min (x y : PadicPrimeCyclotomic p) :
    min (intVal p x) (intVal p y) ≤ intVal p (x + y) := by
  rcases le_total (intVal p x) (intVal p y) with hxy | hyx
  · rw [min_eq_left hxy, intVal_le_intVal_iff_valuation_le]
    have hv : valuation (PadicPrimeCyclotomic p) y ≤ valuation (PadicPrimeCyclotomic p) x :=
      (intVal_le_intVal_iff_valuation_le p x y).mp hxy
    exact (Valuation.map_add_le_max' _ x y).trans (max_le le_rfl hv)
  · rw [min_eq_right hyx, intVal_le_intVal_iff_valuation_le]
    have hv : valuation (PadicPrimeCyclotomic p) x ≤ valuation (PadicPrimeCyclotomic p) y :=
      (intVal_le_intVal_iff_valuation_le p y x).mp hyx
    exact (Valuation.map_add_le_max' _ x y).trans (max_le hv le_rfl)

/-- Ultrametric equality when valuations are strictly separated:
if `intVal p x < intVal p y`, then `intVal p (x + y) = intVal p x`. -/
theorem intVal_add_eq_left_of_lt {x y : PadicPrimeCyclotomic p}
    (h : intVal p x < intVal p y) : intVal p (x + y) = intVal p x := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hx : (x + y) + (-y) = x := by ring
    have hmin : min (intVal p (x + y)) (intVal p (-y)) ≤ intVal p x := by
      simpa only [hx] using intVal_add_ge_min p (x + y) (-y)
    rw [intVal_neg] at hmin
    exact (lt_min hlt h).not_ge hmin
  · exact (le_min le_rfl h.le).trans (intVal_add_ge_min p x y)

/-- For nonzero `a : ℚ_[p]`, `intVal p (algebraMap ℚ_[p] K a) = (p - 1) * a.valuation`. -/
theorem intVal_algebraMap_ratPadic {a : ℚ_[p]} (ha : a ≠ 0) :
    intVal p (algebraMap ℚ_[p] (PadicPrimeCyclotomic p) a) =
      (((p - 1 : ℕ) * a.valuation : ℤ) : WithTop ℤ) := by
  have haK : algebraMap ℚ_[p] (PadicPrimeCyclotomic p) a ≠ 0 :=
    (map_ne_zero (algebraMap ℚ_[p] (PadicPrimeCyclotomic p))).mpr ha
  rw [intVal_ne_zero p haK]
  have hmap : Units.mk0 (algebraMap ℚ_[p] (PadicPrimeCyclotomic p) a) haK =
      Units.map (algebraMap ℚ_[p] (PadicPrimeCyclotomic p) : ℚ_[p] →* PadicPrimeCyclotomic p)
        (Units.mk0 a ha) := Units.ext rfl
  rw [hmap, toAdd_normalizedValuation_algebraMap, ramificationIndex_eq_pred p,
    _root_.Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0]

/-- Every Galois automorphism preserves `intVal`. -/
theorem intVal_galois_invariant (σ : PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p)
    (x : PadicPrimeCyclotomic p) : intVal p (σ x) = intVal p x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hσx : σ x ≠ 0 := (map_ne_zero σ).mpr hx
  rw [intVal_ne_zero p hσx, intVal_ne_zero p hx]
  have hu : Units.mk0 (σ x) hσx = Units.map (σ : _ →* _) (Units.mk0 x hx) := Units.ext rfl
  rw [hu, AlgEquiv.normalizedValuation_unitsMap]

/-- An element of `PadicPrimeCyclotomic p` lies in `𝒪[K]` iff `0 ≤ intVal p x`. -/
theorem mem_integerRing_iff_zero_le_intVal (x : PadicPrimeCyclotomic p) :
    x ∈ 𝒪[PadicPrimeCyclotomic p] ↔ (0 : WithTop ℤ) ≤ intVal p x := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [intVal_ne_zero p hx]
  have hzero : (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := rfl
  rw [hzero, WithTop.coe_le_coe]
  simpa using mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx)

/-- The `n`-th fractional ideal power `𝔭 ^ n = {x ∈ K | n ≤ intVal p x}` as an
`𝒪[K]`-submodule of `K`, for all `n : ℤ`. -/
def pPow (n : ℤ) : Submodule 𝒪[PadicPrimeCyclotomic p] (PadicPrimeCyclotomic p) where
  carrier := {x | (n : WithTop ℤ) ≤ intVal p x}
  add_mem' {a b} ha hb := (le_min ha hb).trans (intVal_add_ge_min p a b)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change (n : WithTop ℤ) ≤ intVal p ((c : PadicPrimeCyclotomic p) * x)
    rw [intVal_mul]
    have hc : (0 : WithTop ℤ) ≤ intVal p (c : PadicPrimeCyclotomic p) :=
      (mem_integerRing_iff_zero_le_intVal p c).mp c.2
    calc (n : WithTop ℤ) = 0 + (n : WithTop ℤ) := (zero_add _).symm
      _ ≤ intVal p (c : PadicPrimeCyclotomic p) + intVal p x := add_le_add hc hx

/-- Membership characterization for `pPow p n`. -/
@[simp, grind =]
theorem mem_pPow_iff (n : ℤ) (x : PadicPrimeCyclotomic p) :
    x ∈ pPow p n ↔ (n : WithTop ℤ) ≤ intVal p x := Iff.rfl

/-- `pPow p` is antitone in `n : ℤ`: if `m ≤ n`, then `pPow p n ≤ pPow p m`. -/
theorem pPow_antitone : Antitone (pPow p) := by
  intro m n hmn x hx
  rw [mem_pPow_iff] at hx ⊢
  exact (WithTop.coe_le_coe.mpr hmn).trans hx

/-- `x ∈ pPow p 0` iff `x ∈ 𝒪[K]`. -/
theorem pPow_zero_mem_iff (x : PadicPrimeCyclotomic p) :
    x ∈ pPow p 0 ↔ x ∈ 𝒪[PadicPrimeCyclotomic p] := by
  rw [mem_pPow_iff, mem_integerRing_iff_zero_le_intVal]
  rfl

/-- For `k : ℕ` and `x : 𝒪[K]`, `(x : K) ∈ pPow p k` iff `x ∈ 𝓂[K] ^ k`. -/
theorem mem_pPow_natCast_iff_mem_maximalIdeal_pow (k : ℕ) (x : 𝒪[PadicPrimeCyclotomic p]) :
    (x : PadicPrimeCyclotomic p) ∈ pPow p (k : ℤ) ↔ x ∈ 𝓂[PadicPrimeCyclotomic p] ^ k := by
  rw [mem_pPow_iff, maximalIdeal_eq_span_kappa p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  by_cases hx : (x : PadicPrimeCyclotomic p) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    subst hx0; simp
  rw [intVal_ne_zero p hx, WithTop.coe_le_coe]
  have hk0 : ((kappa p ^ k : 𝒪[PadicPrimeCyclotomic p]) : PadicPrimeCyclotomic p) ≠ 0 := by
    push_cast
    exact pow_ne_zero k (coe_kappa_ne_zero p)
  rw [dvd_iff_toAdd_normalizedValuation_le hk0 hx]
  have hku : Units.mk0 ((kappa p ^ k : 𝒪[PadicPrimeCyclotomic p]) : PadicPrimeCyclotomic p) hk0 =
      Units.mk0 (kappa p : PadicPrimeCyclotomic p) (coe_kappa_ne_zero p) ^ k := Units.ext (by simp)
  rw [hku, map_pow, normalizedValuation_irreducible (irreducible_kappa p),
    toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]

/-- `(kappa p : K) ^ n ∈ pPow p n`. -/
theorem kappa_zpow_mem_pPow (n : ℤ) :
    (kappa p : PadicPrimeCyclotomic p) ^ n ∈ pPow p n := by
  rw [mem_pPow_iff, intVal_zpow p (coe_kappa_ne_zero p),
    normalizedValuation_irreducible (irreducible_kappa p), toAdd_ofAdd, mul_one]

/-- Products of elements in `pPow p m` and `pPow p n` lie in `pPow p (m + n)`. -/
theorem mul_mem_pPow {m n : ℤ} {x y : PadicPrimeCyclotomic p}
    (hx : x ∈ pPow p m) (hy : y ∈ pPow p n) : x * y ∈ pPow p (m + n) := by
  rw [mem_pPow_iff, intVal_mul, WithTop.coe_add]
  exact add_le_add hx hy

/-- `pPow p n` is stable under every Galois automorphism. -/
theorem galois_mem_pPow (σ : PadicPrimeCyclotomic p ≃ₐ[ℚ_[p]] PadicPrimeCyclotomic p)
    {n : ℤ} {x : PadicPrimeCyclotomic p} (hx : x ∈ pPow p n) :
    σ x ∈ pPow p n := by
  rw [mem_pPow_iff, intVal_galois_invariant]
  exact hx

/-- Every element of `pPow p n` is of the form `(kappa p : K) ^ n * u` with `u : 𝒪[K]`,
and conversely. -/
theorem mem_pPow_iff_exists_integerRing_mul (n : ℤ) (x : PadicPrimeCyclotomic p) :
    x ∈ pPow p n ↔
      ∃ u : 𝒪[PadicPrimeCyclotomic p], x = (kappa p : PadicPrimeCyclotomic p) ^ n * u := by
  constructor
  · intro hx
    have hu_mem : (kappa p : PadicPrimeCyclotomic p) ^ (-n) * x ∈ 𝒪[PadicPrimeCyclotomic p] := by
      rw [mem_integerRing_iff_zero_le_intVal, intVal_mul,
        intVal_zpow p (coe_kappa_ne_zero p) (-n),
        normalizedValuation_irreducible (irreducible_kappa p), toAdd_ofAdd, mul_one]
      have h0 : (0 : WithTop ℤ) = ((-n : ℤ) : WithTop ℤ) + (n : WithTop ℤ) := by
        rw [← WithTop.coe_add, neg_add_cancel]; rfl
      rw [h0]
      exact add_le_add_right hx _
    refine ⟨⟨_, hu_mem⟩, ?_⟩
    simp only [← mul_assoc, ← zpow_add₀ (coe_kappa_ne_zero p), add_neg_cancel, zpow_zero, one_mul]
  · rintro ⟨u, rfl⟩
    have h := mul_mem_pPow p (kappa_zpow_mem_pPow p n) ((pPow_zero_mem_iff p u).mpr u.2)
    simpa only [add_zero] using h

/-- `pPow p n` equals the `𝒪[K]`-span of `{(kappa p : K) ^ n}`. -/
theorem pPow_eq_span_kappa_zpow (n : ℤ) :
    pPow p n = Submodule.span 𝒪[PadicPrimeCyclotomic p]
      {(kappa p : PadicPrimeCyclotomic p) ^ n} := by
  ext x
  rw [mem_pPow_iff_exists_integerRing_mul, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, by change (u : PadicPrimeCyclotomic p) * _ = _; ring⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, by change (u : PadicPrimeCyclotomic p) * _ = _; ring⟩

/-- Multiplication by `(kappa p : K) ^ n` gives an `𝒪[ℚ_[p]]`-linear equivalence
`𝒪[K] ≃ₗ[𝒪[ℚ_[p]]] pPow p n`. -/
def integerRingEquivPPow (n : ℤ) :
    𝒪[PadicPrimeCyclotomic p] ≃ₗ[𝒪[ℚ_[p]]]
      (pPow p n).restrictScalars 𝒪[ℚ_[p]] :=
  let f : 𝒪[PadicPrimeCyclotomic p] →ₗ[𝒪[ℚ_[p]]] (pPow p n).restrictScalars 𝒪[ℚ_[p]] :=
    { toFun := fun u ↦ ⟨(kappa p : PadicPrimeCyclotomic p) ^ n * (u : PadicPrimeCyclotomic p),
        (mem_pPow_iff_exists_integerRing_mul p n _).mpr ⟨u, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (by push_cast; ring)
      map_smul' := fun c u ↦ Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, Subring.coe_mul]
        have hc : ((algebraMap 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p] c :
            𝒪[PadicPrimeCyclotomic p]) : PadicPrimeCyclotomic p) =
            algebraMap 𝒪[ℚ_[p]] (PadicPrimeCyclotomic p) c :=
          (IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] 𝒪[PadicPrimeCyclotomic p]
            (PadicPrimeCyclotomic p) c).symm
        rw [hc]
        ring) }
  LinearEquiv.ofBijective f
    ⟨fun u v h ↦ by
      have h' : (kappa p : PadicPrimeCyclotomic p) ^ n * (u : PadicPrimeCyclotomic p) =
          (kappa p : PadicPrimeCyclotomic p) ^ n * (v : PadicPrimeCyclotomic p) :=
        congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (zpow_ne_zero n (coe_kappa_ne_zero p)) h'),
     fun ⟨x, hx⟩ ↦ by
      obtain ⟨u, hu⟩ := (mem_pPow_iff_exists_integerRing_mul p n x).mp hx
      exact ⟨u, Subtype.ext hu.symm⟩⟩

@[simp]
theorem coe_integerRingEquivPPow (n : ℤ) (u : 𝒪[PadicPrimeCyclotomic p]) :
    ((integerRingEquivPPow p n u : (pPow p n).restrictScalars 𝒪[ℚ_[p]]) :
      PadicPrimeCyclotomic p) =
      (kappa p : PadicPrimeCyclotomic p) ^ n * (u : PadicPrimeCyclotomic p) := (rfl)

/-- Explicit `𝒪[ℚ_[p]]`-basis `{κ ^ (n + j) | 0 ≤ j < p - 1}` of `pPow p n`. -/
def pPowBasis (n : ℤ) :
    Module.Basis (Fin (p - 1)) 𝒪[ℚ_[p]] ((pPow p n).restrictScalars 𝒪[ℚ_[p]]) :=
  (((isTotallyRamified p).integralPowerBasis (irreducible_kappa p)).basis.reindex
    (finCongr (by rw [(isTotallyRamified p).integralPowerBasis_dim,
      ramificationIndex_eq_pred p]))).map (integerRingEquivPPow p n)

/-- The `j`-th basis element of `pPowBasis p n` is `(kappa p : K) ^ (n + j)`. -/
@[simp]
theorem coe_pPowBasis (n : ℤ) (j : Fin (p - 1)) :
    ((pPowBasis p n j : (pPow p n).restrictScalars 𝒪[ℚ_[p]]) : PadicPrimeCyclotomic p) =
      (kappa p : PadicPrimeCyclotomic p) ^ (n + (j.val : ℤ)) := by
  simp only [pPowBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    coe_integerRingEquivPPow, PowerBasis.coe_basis,
    IsTotallyRamified.integralPowerBasis_gen, finCongr_symm, Subring.coe_pow]
  rw [finCongr_apply, Fin.val_cast, zpow_add₀ (coe_kappa_ne_zero p), zpow_natCast]

/-- For any `i ≤ m` in `ℤ`, the quotient `pPow p i ⧸ (pPow p m).comap (pPow p i).subtype`
has cardinality `p ^ (m - i).toNat`. -/
theorem natCard_pPow_quotient {i m : ℤ} (him : i ≤ m) :
    Nat.card ((pPow p i) ⧸ Submodule.comap (pPow p i).subtype (pPow p m)) =
      p ^ (m - i).toNat := by
  set k : ℕ := (m - i).toNat
  have hmk : m = i + (k : ℤ) := by omega
  let eHom : 𝒪[PadicPrimeCyclotomic p] →ₗ[𝒪[PadicPrimeCyclotomic p]] pPow p i :=
    { toFun := fun u ↦ ⟨(kappa p : PadicPrimeCyclotomic p) ^ i * (u : PadicPrimeCyclotomic p),
        (mem_pPow_iff_exists_integerRing_mul p i _).mpr ⟨u, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (by push_cast; ring)
      map_smul' := fun c u ↦ Subtype.ext (by
        change (kappa p : PadicPrimeCyclotomic p) ^ i *
            ((c : PadicPrimeCyclotomic p) * (u : PadicPrimeCyclotomic p)) =
          (c : PadicPrimeCyclotomic p) *
            ((kappa p : PadicPrimeCyclotomic p) ^ i * (u : PadicPrimeCyclotomic p))
        ring) }
  let e : 𝒪[PadicPrimeCyclotomic p] ≃ₗ[𝒪[PadicPrimeCyclotomic p]] pPow p i :=
    LinearEquiv.ofBijective eHom
      ⟨fun u v h ↦ Subtype.ext (mul_left_cancel₀ (zpow_ne_zero i (coe_kappa_ne_zero p))
          (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, hu⟩ := (mem_pPow_iff_exists_integerRing_mul p i x).mp hx
        exact ⟨u, Subtype.ext hu.symm⟩⟩
  have hmap : Submodule.map (e : 𝒪[PadicPrimeCyclotomic p] →ₗ[𝒪[PadicPrimeCyclotomic p]] pPow p i)
      (𝓂[PadicPrimeCyclotomic p] ^ k) =
      Submodule.comap (pPow p i).subtype (pPow p m) := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨u, hu, hux⟩
      have hxval : x = (kappa p : PadicPrimeCyclotomic p) ^ i * (u : PadicPrimeCyclotomic p) :=
        (congrArg Subtype.val hux).symm
      rw [hxval, hmk]
      exact mul_mem_pPow p (kappa_zpow_mem_pPow p i)
        ((mem_pPow_natCast_iff_mem_maximalIdeal_pow p k u).mpr hu)
    · intro hxm
      obtain ⟨u, hu⟩ := (mem_pPow_iff_exists_integerRing_mul p i x).mp hx
      refine ⟨u, ?_, Subtype.ext hu.symm⟩
      rw [← mem_pPow_natCast_iff_mem_maximalIdeal_pow p k u, mem_pPow_iff]
      rw [hu, hmk, mem_pPow_iff, intVal_mul, intVal_zpow p (coe_kappa_ne_zero p) i,
        normalizedValuation_irreducible (irreducible_kappa p), toAdd_ofAdd, mul_one,
        WithTop.coe_add] at hxm
      exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hxm
  let hquot := Submodule.Quotient.equiv (𝓂[PadicPrimeCyclotomic p] ^ k)
    (Submodule.comap (pPow p i).subtype (pPow p m)) e hmap
  rw [← Nat.card_congr hquot.toEquiv, natCard_quotient_maximalIdeal_pow p k]

end ValuationAndPPow

end PadicPrimeCyclotomic
end TauCeti
