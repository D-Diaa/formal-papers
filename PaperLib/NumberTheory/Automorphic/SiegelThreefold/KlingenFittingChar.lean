/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerSinnott
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGreenbergBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPseudoNull
public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.Iwasawa.FreeResolution
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Fitting–Characteristic Equality and Weierstrass Preparation over $\Lambda_{\mathcal{O}}$

Formalizes the exact comparison between initial Fitting ideals and characteristic ideals, together
with Weierstrass preparation and distinguished polynomial factorization, for finitely generated
torsion modules over the Iwasawa algebra $\Lambda_{\mathcal{O}} = \mathcal{O}\llbracket X
\rrbracket$ of an unramified finite discrete valuation ring extension $\mathcal{O}$ of
$\mathbb{Z}_\ell$, proved strictly from standard Lean axioms:

1. **Unramified Finite DVR Extensions $\mathcal{O} / \mathbb{Z}_\ell$**:
   proves that every unramified finite discrete valuation ring extension $\mathcal{O}$ of
   $\mathbb{Z}_\ell$ is automatically finite free over $\mathbb{Z}_\ell$, $\mathfrak{m}$-adically
   complete (`IsAdicComplete (maximalIdeal 𝒪) 𝒪`), of characteristic $0$, with finite residue field
   of characteristic $\ell$, and instantiates all of these unconditionally for the unramified
   quadratic DVR $\mathbb{Z}_\ell[i]$ (`BrumerSinnottGaussian ℓ`, $\ell \equiv 3 \pmod 4$).
2. **Fitting Ideal vs. Characteristic Ideal Comparison**:
   proves universal inclusion $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) \le
   \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$, height-one stalk equality, pseudo-nullity of the
   defect quotients, smallest principal-envelope duality, the Cornut–Vatsal factorization
   $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) =
   \mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M_{\mathrm{fin}}) \cdot
   \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$, the six-way exact equality equivalence
   $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) = \mathrm{char}_{\Lambda_{\mathcal{O}}}(M) \iff
   \mathrm{pd}_{\Lambda_{\mathcal{O}}}(M) \le 1 \iff$ no nontrivial finite submodule $\iff$
   existence of a square finite free resolution, and multiplicativity across products and
   pseudo-null-free short exact sequences.
3. **Weierstrass Preparation, Division, & Distinguished Polynomial Factorization**:
   proves existence and uniqueness of the uniformizer–unit–distinguished factorization
   $f = C(\iota_{\mathcal{O}}(\ell)^{\mu(f)}) \cdot u \cdot P(X)$ over $\Lambda_{\mathcal{O}}$,
   Weierstrass division and free $\mathcal{O}$-module quotient structure of rank $\lambda(g)$ when
   $\mu(g) = 0$, canonical module factorization
   $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M) =
   (C(\iota_{\mathcal{O}}(\ell)^{\mu(M)}) \cdot \mathrm{charPoly}_{\mathcal{O}}(M))$ (equaling
   $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M)$ when $\mathrm{pd} \le 1$), $(\mu, \lambda)$
   divisibility rigidity, and unramified base-change invariance of Weierstrass invariants along
   $\mathbb{Z}_\ell\llbracket X \rrbracket \hookrightarrow \mathcal{O}\llbracket X \rrbracket$.
4. **Zero-Hypothesis Ground Realizations and Sharpness Counterexample**:
   instantiates all theorems concretely over $\mathbb{Z}_{11}[i]\llbracket X \rrbracket$ and
   $\mathbb{Z}_{19}[i]\llbracket X \rrbracket$, and proves strict inclusion
   $\mathrm{Fitt}_0 < \mathrm{char}$ with $\mathrm{pd} = 2$ and non-principal Fitting ideal on
   $(\Lambda_{\mathcal{O}} / (X)) \times (\Lambda_{\mathcal{O}} / (\ell, X))$ over both
   $\mathbb{Z}_{11}\llbracket X \rrbracket$ and $\mathbb{Z}_{11}[i]\llbracket X \rrbracket$.

## References

* N. Bourbaki, *Commutative Algebra*, Chapters 1–7, Springer, 1989, Chapter VII, §4.
* C. Cornut and V. Vatsal, *Nontriviality of Rankin–Selberg $L$-functions and CM points*,
  LMS Lecture Note Ser. **320**, 2007, pp. 121–186.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapter V, §§1–5.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 7, 13.
-/

public section

noncomputable section

open CategoryTheory IsDiscreteValuationRing IsLocalRing PowerSeries Submodule
open TauCeti.Iwasawa
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Unramified Finite DVR Extensions $\mathcal{O} / \mathbb{Z}_\ell$ -/

section UnramifiedFiniteDvr

private lemma fittChar_smul_pow_maximalIdeal_padicInt {ℓ : ℕ} [Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] (n : ℕ) (x : M) :
    x ∈ (maximalIdeal ℤ_[ℓ] ^ n) • (⊤ : Submodule ℤ_[ℓ] M) ↔
      ∃ y : M, ((ℓ : ℤ_[ℓ]) ^ n) • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩⟩

private lemma fittChar_isAdicComplete_pi_padicInt {ℓ : ℕ} [Fact ℓ.Prime] (d : ℕ) :
    IsAdicComplete (maximalIdeal ℤ_[ℓ]) (Fin d → ℤ_[ℓ]) := by
  have _ : IsHausdorff (maximalIdeal ℤ_[ℓ]) (Fin d → ℤ_[ℓ]) :=
    ⟨fun x hx ↦ funext fun i ↦ by
      refine IsHausdorff.haus (I := maximalIdeal ℤ_[ℓ]) (M := ℤ_[ℓ]) inferInstance (x i) fun n ↦ ?_
      have hxn := hx n
      rw [SModEq.zero, fittChar_smul_pow_maximalIdeal_padicInt] at hxn ⊢
      obtain ⟨z, hz⟩ := hxn
      exact ⟨z i, congrFun hz i⟩⟩
  have _ : IsPrecomplete (maximalIdeal ℤ_[ℓ]) (Fin d → ℤ_[ℓ]) :=
    ⟨fun f hf ↦ by
      have hcoord : ∀ i : Fin d, ∃ L : ℤ_[ℓ], ∀ n : ℕ,
          f n i ≡ L [SMOD (maximalIdeal ℤ_[ℓ] ^ n) • (⊤ : Submodule ℤ_[ℓ] ℤ_[ℓ])] := fun i ↦ by
        refine IsPrecomplete.prec (I := maximalIdeal ℤ_[ℓ]) (M := ℤ_[ℓ]) inferInstance
          (f := fun n ↦ f n i) ?_
        intro m n hmn
        have hfm := hf hmn
        rw [SModEq.sub_mem, fittChar_smul_pow_maximalIdeal_padicInt] at hfm ⊢
        obtain ⟨z, hz⟩ := hfm
        exact ⟨z i, congrFun hz i⟩
      choose L hL using hcoord
      refine ⟨L, fun n ↦ ?_⟩
      rw [SModEq.sub_mem, fittChar_smul_pow_maximalIdeal_padicInt]
      have hci : ∀ i : Fin d, ∃ z : ℤ_[ℓ], ((ℓ : ℤ_[ℓ]) ^ n) • z = f n i - L i := fun i ↦ by
        have hi := hL i n
        rwa [SModEq.sub_mem, fittChar_smul_pow_maximalIdeal_padicInt] at hi
      choose z hz using hci
      exact ⟨z, funext hz⟩⟩
  exact {}

private lemma fittChar_isAdicComplete_of_linearEquiv_padicInt {ℓ : ℕ} [Fact ℓ.Prime]
    {M N : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup N] [Module ℤ_[ℓ] N]
    [IsAdicComplete (maximalIdeal ℤ_[ℓ]) N] (e : M ≃ₗ[ℤ_[ℓ]] N) :
    IsAdicComplete (maximalIdeal ℤ_[ℓ]) M := by
  have hiff : ∀ (n : ℕ) (x y : M),
      x ≡ y [SMOD (maximalIdeal ℤ_[ℓ] ^ n) • (⊤ : Submodule ℤ_[ℓ] M)] ↔
        e x ≡ e y [SMOD (maximalIdeal ℤ_[ℓ] ^ n) • (⊤ : Submodule ℤ_[ℓ] N)] := fun n x y ↦ by
    rw [SModEq.sub_mem, SModEq.sub_mem, fittChar_smul_pow_maximalIdeal_padicInt,
      fittChar_smul_pow_maximalIdeal_padicInt]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨e z, by rw [← map_smul, hz, map_sub]⟩
    · rintro ⟨w, hw⟩
      refine ⟨e.symm w, e.injective ?_⟩
      rw [map_smul, e.apply_symm_apply, hw, map_sub]
  have _ : IsHausdorff (maximalIdeal ℤ_[ℓ]) M :=
    ⟨fun x hx ↦ e.injective <| by
      rw [map_zero]
      refine IsHausdorff.haus (I := maximalIdeal ℤ_[ℓ]) (M := N) inferInstance (e x) fun n ↦ ?_
      have h := (hiff n x 0).mp (hx n)
      rwa [map_zero] at h⟩
  have _ : IsPrecomplete (maximalIdeal ℤ_[ℓ]) M :=
    ⟨fun f hf ↦ by
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal ℤ_[ℓ]) (M := N) inferInstance
        (f := fun n ↦ e (f n)) (fun hmn ↦ (hiff _ _ _).mp (hf hmn))
      refine ⟨e.symm L, fun n ↦ (hiff n (f n) (e.symm L)).mpr ?_⟩
      rw [e.apply_symm_apply]
      exact hL n⟩
  exact {}

/-- **Freeness of Unramified Finite $\mathbb{Z}_\ell$-DVR Extensions**:
every unramified finite discrete valuation ring extension $\mathcal{O}$ of $\mathbb{Z}_\ell$ is
torsion-free and hence finite free of positive rank over $\mathbb{Z}_\ell$. -/
theorem fittChar_unramifiedFiniteDvr_isFree {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    Module.Free ℤ_[ℓ] 𝒪 ∧ 0 < Module.finrank ℤ_[ℓ] 𝒪 := by
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] 𝒪) :=
    (pseudoNull_unramified_addVal_algebraMap hunr).1
  have htf : Module.IsTorsionFree ℤ_[ℓ] 𝒪 := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hrx
    rw [Algebra.smul_def, mul_eq_zero] at hrx
    exact hrx.imp (fun h ↦ hinj (h.trans (map_zero _).symm)) id
  have hfree : Module.Free ℤ_[ℓ] 𝒪 := Module.free_of_finite_type_torsion_free'
  exact ⟨hfree, Module.finrank_pos (R := ℤ_[ℓ]) (M := 𝒪)⟩

/-- **Automatic $\mathfrak{m}_{\mathcal{O}}$-Adic Completeness of Unramified Finite DVR
Extensions**:
every unramified finite discrete valuation ring extension $\mathcal{O}$ of $\mathbb{Z}_\ell$ is
automatically $\mathfrak{m}_{\mathcal{O}}$-adically complete. -/
theorem fittChar_unramifiedFiniteDvr_isAdicComplete {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    IsAdicComplete (maximalIdeal 𝒪) 𝒪 := by
  have _ : Module.Free ℤ_[ℓ] 𝒪 := (fittChar_unramifiedFiniteDvr_isFree hunr).1
  let d : ℕ := Module.finrank ℤ_[ℓ] 𝒪
  let b : Module.Basis (Fin d) ℤ_[ℓ] 𝒪 := Module.finBasis ℤ_[ℓ] 𝒪
  have _ : IsAdicComplete (maximalIdeal ℤ_[ℓ]) (Fin d → ℤ_[ℓ]) :=
    fittChar_isAdicComplete_pi_padicInt d
  have hcompZ : IsAdicComplete (maximalIdeal ℤ_[ℓ]) 𝒪 :=
    fittChar_isAdicComplete_of_linearEquiv_padicInt b.equivFun
  have hmap : Ideal.map (algebraMap ℤ_[ℓ] 𝒪) (maximalIdeal ℤ_[ℓ]) = maximalIdeal 𝒪 :=
    (pseudoNull_isUnramifiedDvrExt_iff.1).mp hunr
  rw [← hmap]
  exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal ℤ_[ℓ]) 𝒪).mpr hcompZ

/-- **Characteristic $0$ and Finite Characteristic-$\ell$ Residue Field**:
every unramified finite discrete valuation ring extension $\mathcal{O}$ of $\mathbb{Z}_\ell$ has
characteristic $0$ and a finite residue field of characteristic $\ell$. -/
theorem fittChar_unramifiedFiniteDvr_residue_and_char {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    CharZero 𝒪 ∧ Finite (ResidueField 𝒪) ∧ CharP (ResidueField 𝒪) ℓ := by
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] 𝒪) :=
    (pseudoNull_unramified_addVal_algebraMap hunr).1
  have hchar0 : CharZero 𝒪 :=
    ⟨fun a b hab ↦ Nat.cast_injective (hinj (by rw [map_natCast, map_natCast, hab]))⟩
  have hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
    rw [show (ℓ : 𝒪) = algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) by rw [map_natCast]]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hunr.not_isUnit
  have hres_ℓ : (ℓ : ResidueField 𝒪) = 0 := by
    change IsLocalRing.residue 𝒪 (ℓ : 𝒪) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact hℓ_mem
  have hcharP : CharP (ResidueField 𝒪) ℓ := by
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hdvd ↦ ?_⟩⟩
    · by_contra hndvd
      have hcop : Nat.Coprime ℓ n := (hℓ.out.coprime_iff_not_dvd).mpr hndvd
      have hbez : ((Nat.gcd ℓ n : ℕ) : ℤ) =
          (ℓ : ℤ) * Nat.gcdA ℓ n + (n : ℤ) * Nat.gcdB ℓ n := Nat.gcd_eq_gcd_ab ℓ n
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      have hcast := congrArg (Int.cast (R := ResidueField 𝒪)) hbez
      rw [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast, hres_ℓ, hn, zero_mul, zero_mul, add_zero] at hcast
      exact one_ne_zero hcast
    · rcases hdvd with ⟨k, rfl⟩
      rw [Nat.cast_mul, hres_ℓ, zero_mul]
  have hfin_res : Finite (ResidueField 𝒪) := by
    have _ : Module.Finite ℤ_[ℓ] (ResidueField 𝒪) :=
      Module.Finite.of_surjective ((maximalIdeal 𝒪).mkQ.restrictScalars ℤ_[ℓ])
        (Submodule.Quotient.mk_surjective _)
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := ResidueField 𝒪)
    let _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    let eval : (S → ZMod ℓ) → ResidueField 𝒪 := fun c ↦
      ∑ s : S, ((c s).val : ℤ_[ℓ]) • (s : ResidueField 𝒪)
    refine Finite.of_surjective eval fun y ↦ ?_
    have hy : y ∈ Submodule.span ℤ_[ℓ] (S : Set (ResidueField 𝒪)) := hS.symm ▸ trivial
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨f, -, hfy⟩ := hy
    refine ⟨fun s ↦ PadicInt.toZMod (f s.1), ?_⟩
    rw [← hfy]
    dsimp only [eval]
    rw [← Finset.sum_attach S (fun s ↦ f s • s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hdvd : (ℓ : ℤ_[ℓ]) ∣ (((PadicInt.toZMod (f s.1)).val : ℤ_[ℓ]) - f s.1) := by
      have hker : PadicInt.toZMod (((PadicInt.toZMod (f s.1)).val : ℤ_[ℓ]) - f s.1) = 0 := by
        rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      have hmem : (((PadicInt.toZMod (f s.1)).val : ℤ_[ℓ]) - f s.1) ∈
          RingHom.ker (PadicInt.toZMod (p := ℓ)) := hker
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
      exact hmem
    obtain ⟨q, hq⟩ := hdvd
    have hdiff : (((PadicInt.toZMod (f s.1)).val : ℤ_[ℓ]) - f s.1) • (s : ResidueField 𝒪) = 0 := by
      rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hres_ℓ, zero_mul]
    rw [sub_smul, sub_eq_zero] at hdiff
    exact hdiff
  exact ⟨hchar0, hfin_res, hcharP⟩

/-- **Unconditional Complete Unramified Quadratic DVR $\mathbb{Z}_\ell[i]$**:
for every prime $\ell \equiv 3 \pmod 4$, `BrumerSinnottGaussian ℓ` is a finite free (rank $2$),
unramified, $\mathfrak{m}$-adically complete discrete valuation ring extension of $\mathbb{Z}_\ell$
with characteristic $0$ and finite characteristic-$\ell$ residue field. -/
theorem fittChar_gaussian_complete_unramified_dvr {ℓ : ℕ} [Fact ℓ.Prime] (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) :=
      brumerSinnott_gaussian_isDvr hmod4
    Module.Finite ℤ_[ℓ] (BrumerSinnottGaussian ℓ) ∧
      Module.Free ℤ_[ℓ] (BrumerSinnottGaussian ℓ) ∧
      Module.finrank ℤ_[ℓ] (BrumerSinnottGaussian ℓ) = 2 ∧
      pseudoNullIsUnramifiedDvrExt ℓ (BrumerSinnottGaussian ℓ) ∧
      IsAdicComplete (maximalIdeal (BrumerSinnottGaussian ℓ)) (BrumerSinnottGaussian ℓ) ∧
      CharZero (BrumerSinnottGaussian ℓ) ∧
      Finite (ResidueField (BrumerSinnottGaussian ℓ)) ∧
      CharP (ResidueField (BrumerSinnottGaussian ℓ)) ℓ := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
  let e : BrumerSinnottGaussian ℓ ≃ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ]) :=
    { toFun := fun z ↦ ![z.re, z.im]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
  have _ : Module.Finite ℤ_[ℓ] (BrumerSinnottGaussian ℓ) :=
    Module.Finite.equiv e.symm
  have hfree : Module.Free ℤ_[ℓ] (BrumerSinnottGaussian ℓ) :=
    Module.Free.of_equiv e.symm
  have hrank : Module.finrank ℤ_[ℓ] (BrumerSinnottGaussian ℓ) = 2 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hmax : Ideal.span {(ℓ : BrumerSinnottGaussian ℓ)} =
      maximalIdeal (BrumerSinnottGaussian ℓ) :=
    (brumerSinnott_gaussian_unramified_and_finite hmod4).1
  have hunr : pseudoNullIsUnramifiedDvrExt ℓ (BrumerSinnottGaussian ℓ) :=
    pseudoNull_isUnramifiedDvrExt_iff.1.mpr (by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
      exact hmax)
  have hcomp : IsAdicComplete (maximalIdeal (BrumerSinnottGaussian ℓ)) (BrumerSinnottGaussian ℓ) :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  obtain ⟨hchar0, hfin, hcharP⟩ := fittChar_unramifiedFiniteDvr_residue_and_char hunr
  exact ⟨inferInstance, hfree, hrank, hunr, hcomp, hchar0, hfin, hcharP⟩

end UnramifiedFiniteDvr

/-! ### 2. Fitting Ideal vs. Characteristic Ideal Comparison over $\Lambda_{\mathcal{O}}$ -/

section FittingCharComparison

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma fittChar_ringKrullDim_powerSeries : ringKrullDim O⟦X⟧ = 2 :=
  TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing

private lemma fittChar_ufd_powerSeries : UniqueFactorizationMonoid O⟦X⟧ :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (fittChar_ringKrullDim_powerSeries (O := O)).le

/-- **General Fitting–Characteristic Inclusion, Stalk Equality, and Principal Envelope**:
for every finitely generated torsion module $M$ over $\Lambda_{\mathcal{O}} =
\mathcal{O}\llbracket X \rrbracket$:
1. $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) \neq 0$,
   $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M) \neq 0$, and
   $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$;
2. at every height-one prime $\mathfrak{p}$ of $\Lambda_{\mathcal{O}}$,
   $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M)_{\mathfrak{p}} =
   \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)_{\mathfrak{p}}$;
3. the defect quotients $\mathrm{char}(M) / \mathrm{Fitt}_0(M)$ and
   $\Lambda_{\mathcal{O}} / (\mathrm{Fitt}_0(M) : \mathrm{char}(M))$ are pseudo-null;
4. $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$ is the smallest principal ideal containing
   $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M)$. -/
theorem fittChar_fitting_le_char_and_stalks {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 ≠ ⊥ ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≠ ⊥ ∧
      TauCeti.fittingIdeal O⟦X⟧ M 0 ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      (∀ (𝔭 : PrimeSpectrum O⟦X⟧), 𝔭.asIdeal.height = 1 →
        (TauCeti.fittingIdeal O⟦X⟧ M 0).map (algebraMap O⟦X⟧ (Localization.AtPrime 𝔭.asIdeal)) =
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).map
            (algebraMap O⟦X⟧ (Localization.AtPrime 𝔭.asIdeal))) ∧
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧
        (↥(TauCeti.Iwasawa.charIdeal O⟦X⟧ M) ⧸
          Submodule.comap (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).subtype
            (TauCeti.fittingIdeal O⟦X⟧ M 0)) ∧
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧
        (O⟦X⟧ ⧸ (TauCeti.fittingIdeal O⟦X⟧ M 0).colon (TauCeti.Iwasawa.charIdeal O⟦X⟧ M)) ∧
      ∀ g : O⟦X⟧, TauCeti.fittingIdeal O⟦X⟧ M 0 ≤ Ideal.span {g} ↔
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ Ideal.span {g} := by
  let _ : UniqueFactorizationMonoid O⟦X⟧ := fittChar_ufd_powerSeries
  exact ⟨TauCeti.Iwasawa.fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hM,
    TauCeti.Iwasawa.charIdeal_ne_bot,
    TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal hM,
    fun 𝔭 h𝔭 ↦ TauCeti.Iwasawa.map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h𝔭,
    TauCeti.Iwasawa.isPseudoNull_charIdeal_quotient_fittingIdeal hM,
    TauCeti.Iwasawa.isPseudoNull_quotient_colon_fittingIdeal_charIdeal hM,
    TauCeti.Iwasawa.fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hM⟩

/-- **Cornut–Vatsal Factorization and Maximal-Ideal Power Sandwich**:
for every finitely generated torsion $\Lambda_{\mathcal{O}}$-module $M$,
$$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) =
  \mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M_{\mathrm{fin}}) \cdot
  \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$$
and there exists $k \in \mathbb{N}$ such that
$$\mathfrak{m}_{\Lambda_{\mathcal{O}}}^k \cdot \mathrm{char}_{\Lambda_{\mathcal{O}}}(M) \le
  \mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}(M).$$ -/
theorem fittChar_cornut_vatsal_and_power_sandwich {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 =
        TauCeti.fittingIdeal O⟦X⟧ (greenbergBaseMaxFinite O M) 0 *
          TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      ∃ k : ℕ,
        maximalIdeal O⟦X⟧ ^ k * TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤
            TauCeti.fittingIdeal O⟦X⟧ M 0 ∧
          TauCeti.fittingIdeal O⟦X⟧ M 0 ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ M := by
  have hdim_eq : ringKrullDim O⟦X⟧ = 2 := fittChar_ringKrullDim_powerSeries (O := O)
  let _ : UniqueFactorizationMonoid O⟦X⟧ := fittChar_ufd_powerSeries
  exact ⟨TauCeti.Iwasawa.fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal
      hdim_eq.le hM,
    TauCeti.Iwasawa.exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal hdim_eq hM⟩

/-- **Exact Fitting–Characteristic Equality Theorem (Six-Way TFAE over Unramified Finite DVRs)**:
let $\mathcal{O}$ be an unramified finite discrete valuation ring extension of $\mathbb{Z}_\ell$,
$\Lambda_{\mathcal{O}} = \mathcal{O}\llbracket X \rrbracket$, and $M$ a finitely generated torsion
$\Lambda_{\mathcal{O}}$-module. The following six statements are pairwise equivalent:
1. $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) = \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$;
2. $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M)$ is principal;
3. $\mathrm{pd}_{\Lambda_{\mathcal{O}}}(M) \le 1$;
4. $M$ is pseudo-null-free;
5. $M$ contains no nontrivial finite $\Lambda_{\mathcal{O}}$-submodule;
6. $M$ admits a square finite free resolution
   $0 \to \Lambda_{\mathcal{O}}^t \xrightarrow{\Phi} \Lambda_{\mathcal{O}}^t \to M \to 0$. -/
theorem fittChar_eq_char_tfae_of_unramified {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {M : Type u} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    List.TFAE [
      TauCeti.fittingIdeal 𝒪⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M,
      Submodule.IsPrincipal (TauCeti.fittingIdeal 𝒪⟦X⟧ M 0),
      HasProjectiveDimensionLE (ModuleCat.of 𝒪⟦X⟧ M) 1,
      TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M,
      (∀ N : Submodule 𝒪⟦X⟧ M, Finite N → N = ⊥),
      ∃ (t : ℕ) (Φ : (Fin t → 𝒪⟦X⟧) →ₗ[𝒪⟦X⟧] (Fin t → 𝒪⟦X⟧)),
        Function.Injective Φ ∧
          Nonempty (M ≃ₗ[𝒪⟦X⟧] ((Fin t → 𝒪⟦X⟧) ⧸ LinearMap.range Φ))
    ] := by
  have _ : Finite (ResidueField 𝒪) := (fittChar_unramifiedFiniteDvr_residue_and_char hunr).2.1
  have hdim : ringKrullDim 𝒪⟦X⟧ ≤ 2 := (fittChar_ringKrullDim_powerSeries (O := 𝒪)).le
  let _ : UniqueFactorizationMonoid 𝒪⟦X⟧ := fittChar_ufd_powerSeries
  have h14 : TauCeti.fittingIdeal 𝒪⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M ↔
      TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M :=
    TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM
  have h24 : Submodule.IsPrincipal (TauCeti.fittingIdeal 𝒪⟦X⟧ M 0) ↔
      TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M :=
    TauCeti.Iwasawa.isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree hdim hM
  have h34 : HasProjectiveDimensionLE (ModuleCat.of 𝒪⟦X⟧ M) 1 ↔
      TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M :=
    greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree
  have h45 : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M ↔
      ∀ N : Submodule 𝒪⟦X⟧ M, Finite N → N = ⊥ :=
    greenbergBase_noFiniteSubmodule_iff.2
  have h46 : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M ↔
      ∃ (t : ℕ) (Φ : (Fin t → 𝒪⟦X⟧) →ₗ[𝒪⟦X⟧] (Fin t → 𝒪⟦X⟧)),
        Function.Injective Φ ∧
          Nonempty (M ≃ₗ[𝒪⟦X⟧] ((Fin t → 𝒪⟦X⟧) ⧸ LinearMap.range Φ)) := by
    constructor
    · intro hpnf
      have _ : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M := hpnf
      obtain ⟨t, Φ, π, hΦ_inj, hΦπ, hπ_surj⟩ :=
        TauCeti.Iwasawa.exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree hdim hM
      have hker : LinearMap.range Φ = LinearMap.ker π := LinearMap.exact_iff.mp hΦπ |>.symm
      let e : ((Fin t → 𝒪⟦X⟧) ⧸ LinearMap.range Φ) ≃ₗ[𝒪⟦X⟧] M :=
        (Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective hπ_surj)
      exact ⟨t, Φ, hΦ_inj, ⟨e.symm⟩⟩
    · rintro ⟨t, Φ, hΦ_inj, ⟨e⟩⟩
      let Q := (Fin t → 𝒪⟦X⟧) ⧸ LinearMap.range Φ
      have hex : Function.Exact Φ (LinearMap.range Φ).mkQ := by
        rw [LinearMap.exact_iff, Submodule.ker_mkQ]
      have hq : TauCeti.fittingIdeal 𝒪⟦X⟧ Q 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ Q :=
        (TauCeti.Iwasawa.isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution
          hΦ_inj hex (Submodule.mkQ_surjective _)).2.1
      have hfit_eq : TauCeti.fittingIdeal 𝒪⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M := by
        rw [TauCeti.fittingIdeal_congr e 0, hq, e.charIdeal_eq]
      exact h14.mp hfit_eq
  tfae_have 1 ↔ 4 := h14
  tfae_have 2 ↔ 4 := h24
  tfae_have 3 ↔ 4 := h34
  tfae_have 4 ↔ 5 := h45
  tfae_have 4 ↔ 6 := h46
  tfae_finish

/-- **Direct Fitting–Characteristic Equality from Projective Dimension $\le 1$**:
if a finitely generated torsion module $M$ over $\Lambda_{\mathcal{O}}$ has
$\mathrm{pd}_{\Lambda_{\mathcal{O}}}(M) \le 1$, then
$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) = \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$, and
conversely equality forces $\mathrm{pd}_{\Lambda_{\mathcal{O}}}(M) \le 1$ and absence of
nontrivial finite submodules. -/
theorem fittChar_fitting_eq_char_of_pd_le_one {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M ∧
      Submodule.IsPrincipal (TauCeti.fittingIdeal O⟦X⟧ M 0) := by
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 := (fittChar_ringKrullDim_powerSeries (O := O)).le
  let _ : UniqueFactorizationMonoid O⟦X⟧ := fittChar_ufd_powerSeries
  have hpnf : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M :=
    greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mp hpd
  exact ⟨(TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM).mpr hpnf,
    hpnf, (TauCeti.Iwasawa.isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree hdim hM).mpr hpnf⟩

/-- **Multiplicativity of Fitting and Characteristic Ideals on Products and Exact Sequences**:
1. For finitely generated torsion $\Lambda_{\mathcal{O}}$-modules $M_1, M_2$:
   $\mathrm{Fitt}_0(M_1 \times M_2) = \mathrm{Fitt}_0(M_1) \cdot \mathrm{Fitt}_0(M_2)$,
   $\mathrm{char}(M_1 \times M_2) = \mathrm{char}(M_1) \cdot \mathrm{char}(M_2)$, and
   $M_1 \times M_2$ is pseudo-null-free iff both $M_1$ and $M_2$ are.
2. For any short exact sequence $0 \to M' \xrightarrow{i} M \xrightarrow{p} M'' \to 0$ of finitely
   generated torsion $\Lambda_{\mathcal{O}}$-modules where $M'$ and $M''$ are pseudo-null-free
   (equivalently $\mathrm{pd} \le 1$), $M$ is also pseudo-null-free ($\mathrm{pd}_{\Lambda}(M)
   \le 1$) and
   $$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) = \mathrm{char}_{\Lambda_{\mathcal{O}}}(M) =
     \mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M') \cdot
     \mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M'').$$ -/
theorem fittChar_prod_and_exact_compatibility
    {M₁ M₂ M' M M'' : Type u} [AddCommGroup M₁] [Module O⟦X⟧ M₁] [Module.Finite O⟦X⟧ M₁]
    [AddCommGroup M₂] [Module O⟦X⟧ M₂] [Module.Finite O⟦X⟧ M₂]
    [AddCommGroup M'] [Module O⟦X⟧ M'] [Module.Finite O⟦X⟧ M']
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    [AddCommGroup M''] [Module O⟦X⟧ M''] [Module.Finite O⟦X⟧ M'']
    (h₁ : Module.IsTorsion O⟦X⟧ M₁) (h₂ : Module.IsTorsion O⟦X⟧ M₂) :
    (TauCeti.fittingIdeal O⟦X⟧ (M₁ × M₂) 0 =
        TauCeti.fittingIdeal O⟦X⟧ M₁ 0 * TauCeti.fittingIdeal O⟦X⟧ M₂ 0 ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (M₁ × M₂) =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M₁ * TauCeti.Iwasawa.charIdeal O⟦X⟧ M₂ ∧
      (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (M₁ × M₂) ↔
        TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M₁ ∧
          TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M₂)) ∧
    (∀ (i : M' →ₗ[O⟦X⟧] M) (p : M →ₗ[O⟦X⟧] M''),
      Function.Injective i → Function.Surjective p → Function.Exact i p →
      Module.IsTorsion O⟦X⟧ M →
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M' →
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M'' →
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M ∧
        HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 ∧
        TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
        TauCeti.fittingIdeal O⟦X⟧ M 0 =
          TauCeti.fittingIdeal O⟦X⟧ M' 0 * TauCeti.fittingIdeal O⟦X⟧ M'' 0) := by
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 := (fittChar_ringKrullDim_powerSeries (O := O)).le
  let _ : UniqueFactorizationMonoid O⟦X⟧ := fittChar_ufd_powerSeries
  have hprod_tors : Module.IsTorsion O⟦X⟧ (M₁ × M₂) := fun ⟨x, y⟩ ↦ by
    obtain ⟨a, ha⟩ := @h₁ x
    obtain ⟨b, hb⟩ := @h₂ y
    change (a : O⟦X⟧) • x = 0 at ha
    change (b : O⟦X⟧) • y = 0 at hb
    refine ⟨a * b, Prod.ext ?_ ?_⟩
    · change ((a : O⟦X⟧) * (b : O⟦X⟧)) • x = 0
      rw [mul_comm, mul_smul, ha, smul_zero]
    · change ((a : O⟦X⟧) * (b : O⟦X⟧)) • y = 0
      rw [mul_smul, hb, smul_zero]
  have hprod_exact : Function.Exact (LinearMap.inl O⟦X⟧ M₁ M₂) (LinearMap.snd O⟦X⟧ M₁ M₂) := by
    intro z
    constructor
    · intro hz
      exact ⟨z.1, Prod.ext rfl hz.symm⟩
    · rintro ⟨a, rfl⟩
      rfl
  have hprod_char : TauCeti.Iwasawa.charIdeal O⟦X⟧ (M₁ × M₂) =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M₁ * TauCeti.Iwasawa.charIdeal O⟦X⟧ M₂ :=
    TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hprod_tors hprod_exact
      LinearMap.inl_injective LinearMap.snd_surjective
  have hprod_fit : TauCeti.fittingIdeal O⟦X⟧ (M₁ × M₂) 0 =
      TauCeti.fittingIdeal O⟦X⟧ M₁ 0 * TauCeti.fittingIdeal O⟦X⟧ M₂ 0 :=
    TauCeti.fittingIdeal_prod_zero O⟦X⟧ M₁ M₂
  have hmap_pn : ∀ {A B : Type u} [AddCommGroup A] [Module O⟦X⟧ A] [AddCommGroup B] [Module O⟦X⟧ B]
      (f : A →ₗ[O⟦X⟧] B) (N : Submodule O⟦X⟧ A),
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N → TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (N.map f) := by
    intro A B _ _ _ _ f N hN
    let g : N →ₗ[O⟦X⟧] N.map f :=
      { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul f _ _) }
    exact hN.of_surjective g fun ⟨y, hy⟩ ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hprod_pnf : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (M₁ × M₂) ↔
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M₁ ∧ TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M₂ := by
    constructor
    · intro hpnf
      refine ⟨⟨fun N hN ↦ ?_⟩, ⟨fun N hN ↦ ?_⟩⟩
      · have hbot := hpnf.eq_bot_of_isPseudoNull _ (hmap_pn (LinearMap.inl O⟦X⟧ M₁ M₂) N hN)
        rw [eq_bot_iff]
        intro x hx
        have hmem : (x, (0 : M₂)) ∈ N.map (LinearMap.inl O⟦X⟧ M₁ M₂) := ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        rw [Submodule.mem_bot]
        exact congrArg Prod.fst hmem
      · have hbot := hpnf.eq_bot_of_isPseudoNull _ (hmap_pn (LinearMap.inr O⟦X⟧ M₁ M₂) N hN)
        rw [eq_bot_iff]
        intro y hy
        have hmem : ((0 : M₁), y) ∈ N.map (LinearMap.inr O⟦X⟧ M₁ M₂) := ⟨y, hy, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        rw [Submodule.mem_bot]
        exact congrArg Prod.snd hmem
    · rintro ⟨hpnf₁, hpnf₂⟩
      refine ⟨fun N hN ↦ ?_⟩
      have hsnd_bot := hpnf₂.eq_bot_of_isPseudoNull _ (hmap_pn (LinearMap.snd O⟦X⟧ M₁ M₂) N hN)
      have hfst_bot := hpnf₁.eq_bot_of_isPseudoNull _ (hmap_pn (LinearMap.fst O⟦X⟧ M₁ M₂) N hN)
      rw [eq_bot_iff]
      intro z hz
      have hz1 : z.1 = 0 := by
        have hm : z.1 ∈ N.map (LinearMap.fst O⟦X⟧ M₁ M₂) := ⟨z, hz, rfl⟩
        rw [hfst_bot, Submodule.mem_bot] at hm
        exact hm
      have hz2 : z.2 = 0 := by
        have hm : z.2 ∈ N.map (LinearMap.snd O⟦X⟧ M₁ M₂) := ⟨z, hz, rfl⟩
        rw [hsnd_bot, Submodule.mem_bot] at hm
        exact hm
      rw [Submodule.mem_bot]
      exact Prod.ext hz1 hz2
  refine ⟨⟨hprod_fit, hprod_char, hprod_pnf⟩, ?_⟩
  intro i p hi hp hex hM hpnf' hpnf''
  have hM' : Module.IsTorsion O⟦X⟧ M' := fun x ↦ by
    obtain ⟨r, hr⟩ := @hM (i x)
    change (r : O⟦X⟧) • i x = 0 at hr
    exact ⟨r, hi (by change i ((r : O⟦X⟧) • x) = i 0; rw [map_smul, hr, map_zero])⟩
  have hM'' : Module.IsTorsion O⟦X⟧ M'' := fun y ↦ by
    obtain ⟨x, rfl⟩ := hp y
    obtain ⟨r, hr⟩ := @hM x
    change (r : O⟦X⟧) • x = 0 at hr
    exact ⟨r, by change (r : O⟦X⟧) • p x = 0; rw [← map_smul, hr, map_zero]⟩
  have hpnfM : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M := by
    refine ⟨fun N hN ↦ ?_⟩
    have hpN_bot : N.map p = ⊥ := hpnf''.eq_bot_of_isPseudoNull _ (hmap_pn p N hN)
    have hN_le_range : N ≤ LinearMap.range i := by
      intro x hx
      have hpx : p x = 0 := by
        have hm : p x ∈ N.map p := ⟨x, hx, rfl⟩
        rw [hpN_bot, Submodule.mem_bot] at hm
        exact hm
      exact (hex x).mp hpx
    let N' : Submodule O⟦X⟧ M' := N.comap i
    have hN'_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N' := by
      let eN : N' ≃ₗ[O⟦X⟧] N :=
        { toFun := fun x ↦ ⟨i x.1, x.2⟩
          invFun := fun y ↦
            ⟨(hN_le_range y.2).choose, by
              change i (hN_le_range y.2).choose ∈ N
              rw [(hN_le_range y.2).choose_spec]
              exact y.2⟩
          left_inv := fun x ↦ Subtype.ext (hi (hN_le_range x.2).choose_spec)
          right_inv := fun y ↦ Subtype.ext (hN_le_range y.2).choose_spec
          map_add' := fun _ _ ↦ Subtype.ext (map_add i _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul i _ _) }
      exact hN.of_surjective eN.symm.toLinearMap eN.symm.surjective
    have hN'_bot : N' = ⊥ := hpnf'.eq_bot_of_isPseudoNull _ hN'_pn
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨x', rfl⟩ := hN_le_range hx
    have hx' : x' ∈ N' := hx
    rw [hN'_bot, Submodule.mem_bot] at hx'
    rw [hx', map_zero]
    exact Submodule.zero_mem ⊥
  have hpdM : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 :=
    greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnfM
  have hfitM : TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM).mpr hpnfM
  have hfit' : TauCeti.fittingIdeal O⟦X⟧ M' 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M' :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM').mpr hpnf'
  have hfit'' : TauCeti.fittingIdeal O⟦X⟧ M'' 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M'' :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM'').mpr hpnf''
  have hchar_mul : TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M' * TauCeti.Iwasawa.charIdeal O⟦X⟧ M'' :=
    TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM hex hi hp
  exact ⟨hpnfM, hpdM, hfitM, by rw [hfitM, hchar_mul, hfit', hfit'']⟩

/-- **Cyclic Torsion Quotient Properties over $\Lambda_{\mathcal{O}}$**:
for every nonzero power series $f \in \Lambda_{\mathcal{O}} = \mathcal{O}\llbracket X \rrbracket$,
the cyclic quotient $\Lambda_{\mathcal{O}} / (f)$ is finitely generated, torsion, pseudo-null-free,
has projective dimension $\le 1$, and satisfies
$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(\Lambda_{\mathcal{O}} / (f)) =
\mathrm{char}_{\Lambda_{\mathcal{O}}}(\Lambda_{\mathcal{O}} / (f)) = (f)$. -/
theorem fittChar_quotient_span_singleton_properties {f : O⟦X⟧} (hf : f ≠ 0) :
    Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) ∧
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) ∧
      HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f})) 1 ∧
      TauCeti.fittingIdeal O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) 0 = Ideal.span {f} ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) = Ideal.span {f} := by
  let _ : UniqueFactorizationMonoid O⟦X⟧ := fittChar_ufd_powerSeries
  have htors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf)
  have hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) = Ideal.span {f} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf
  let Φ : (Fin 1 → O⟦X⟧) →ₗ[O⟦X⟧] (Fin 1 → O⟦X⟧) :=
    { toFun := fun v i ↦ f * v i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun r _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hΦ_inj : Function.Injective Φ := fun v w h ↦ funext fun i ↦
    mul_left_cancel₀ hf (congrFun h i)
  let πq : (Fin 1 → O⟦X⟧) →ₗ[O⟦X⟧] (O⟦X⟧ ⧸ Ideal.span {f}) :=
    (Ideal.span {f}).mkQ.comp (LinearMap.proj 0)
  have hπq_surj : Function.Surjective πq := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨fun _ ↦ r, rfl⟩
  have hex : Function.Exact Φ πq := fun v ↦ by
    change Ideal.Quotient.mk (Ideal.span {f}) (v 0) = 0 ↔ ∃ w : Fin 1 → O⟦X⟧, Φ w = v
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨fun _ ↦ a, funext fun i ↦ by fin_cases i; exact ha.symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, rfl⟩
  have hfit_eq : TauCeti.fittingIdeal O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) 0 =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
    (TauCeti.Iwasawa.isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution
      hΦ_inj hex hπq_surj).2.1
  have hpnf : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      (fittChar_ringKrullDim_powerSeries (O := O)).le htors).mp hfit_eq
  have hpd : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f})) 1 :=
    greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnf
  exact ⟨htors, hpnf, hpd, hfit_eq.trans hchar, hchar⟩

end FittingCharComparison

/-! ### 3. Weierstrass Preparation, Division, & Distinguished Factorization -/

section WeierstrassPreparation

/-- **Weierstrass Preparation over Unramified Finite DVR Extensions
$\mathcal{O} / \mathbb{Z}_\ell$**:
every nonzero power series $f \in \Lambda_{\mathcal{O}} = \mathcal{O}\llbracket X \rrbracket$ admits
a unique factorization
$$f = C(\iota_{\mathcal{O}}(\ell)^m) \cdot u \cdot P(X)$$
with $m \in \mathbb{N}$, $u \in \Lambda_{\mathcal{O}}^\times$, and $P \in \mathcal{O}[X]$
distinguished at $\mathfrak{m}_{\mathcal{O}}$; moreover $m = \mathrm{seriesMu}_{\mathcal{O}}(f)$,
$\deg P = \mathrm{seriesLambda}_{\mathcal{O}}(f)$, and $\iota_{\mathcal{O}}(\ell) \mid P_j$ for
every $j < \deg P$. -/
theorem fittChar_weierstrass_preparation {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    (∃! data : ℕ × 𝒪[X] × 𝒪⟦X⟧ˣ,
      data.2.1.IsDistinguishedAt (maximalIdeal 𝒪) ∧
        f = PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ data.1) *
          (data.2.2 : 𝒪⟦X⟧) * (data.2.1 : 𝒪⟦X⟧)) ∧
      ∃ (P : 𝒪[X]) (u : 𝒪⟦X⟧ˣ),
        P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
        P.natDegree = TauCeti.Iwasawa.seriesLambda 𝒪 f ∧
        (∀ j < P.natDegree, algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ∣ P.coeff j) ∧
        f = PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ TauCeti.Iwasawa.seriesMu 𝒪 f) *
          (u : 𝒪⟦X⟧) * (P : 𝒪⟦X⟧) := by
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  have hπ : Irreducible (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) := hunr
  obtain ⟨m, P, u, hm, hdeg, hdist, hfac⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hπ hf
  have hmu : TauCeti.Iwasawa.seriesMu 𝒪 f = m := by
    have hcoe : (TauCeti.Iwasawa.seriesMu 𝒪 f : ℕ∞) = f.muInvariant :=
      TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf
    rw [hm] at hcoe
    exact Nat.cast_injective hcoe
  have hlam : TauCeti.Iwasawa.seriesLambda 𝒪 f = f.lambdaInvariant :=
    TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f
  have hmax_span : maximalIdeal 𝒪 = Ideal.span {algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ
  have hcoeff_dvd : ∀ j < P.natDegree, algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ∣ P.coeff j := by
    intro j hj
    have hmem : P.coeff j ∈ maximalIdeal 𝒪 := hdist.mem hj
    rwa [hmax_span, Ideal.mem_span_singleton] at hmem
  refine ⟨⟨(m, P, u), ⟨hdist, hfac⟩, ?_⟩,
    P, u, hdist, by rw [hdeg, hlam], hcoeff_dvd, by rw [hmu]; exact hfac⟩
  rintro ⟨m', P', u'⟩ ⟨hdist', hfac'⟩
  have heq : PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ m') * (u' : 𝒪⟦X⟧) * (P' : 𝒪⟦X⟧) =
      PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ m) * (u : 𝒪⟦X⟧) * (P : 𝒪⟦X⟧) :=
    hfac'.symm.trans hfac
  obtain ⟨rfl, rfl, rfl⟩ := (PowerSeries.C_pow_mul_unit_mul_inj hπ hdist' hdist).mp heq
  rfl

/-- **Weierstrass Division and Free Quotient Theorem over $\Lambda_{\mathcal{O}}$**:
for any unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$ and any $g \in
\Lambda_{\mathcal{O}}$ with $\mathrm{seriesMu}_{\mathcal{O}}(g) = 0$ (equivalently
$\iota_{\mathcal{O}}(\ell) \nmid g$):
1. every $f \in \Lambda_{\mathcal{O}}$ has a unique Weierstrass division $f = g \cdot q + r$ with
   $q \in \Lambda_{\mathcal{O}}$ and $r \in \mathcal{O}[X]$ of degree
   $< \mathrm{seriesLambda}_{\mathcal{O}}(g)$;
2. $\Lambda_{\mathcal{O}} / (g) \simeq_{\mathcal{O}} \mathcal{O}[X] / (P_g)$ is a finite free
   $\mathcal{O}$-module of exact rank $\mathrm{seriesLambda}_{\mathcal{O}}(g)$. -/
theorem fittChar_weierstrass_division_and_quotient {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {g : 𝒪⟦X⟧} (hg : g ≠ 0) (hmu0 : TauCeti.Iwasawa.seriesMu 𝒪 g = 0) :
    (∀ f : 𝒪⟦X⟧, ∃! qr : 𝒪⟦X⟧ × 𝒪[X],
      qr.2.degree < (TauCeti.Iwasawa.seriesLambda 𝒪 g : WithBot ℕ) ∧
        f = g * qr.1 + (qr.2 : 𝒪⟦X⟧)) ∧
      ∃ P : 𝒪[X],
        P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
        P.natDegree = TauCeti.Iwasawa.seriesLambda 𝒪 g ∧
        Nonempty ((𝒪[X] ⧸ Ideal.span {P}) ≃ₐ[𝒪] (𝒪⟦X⟧ ⧸ Ideal.span {g})) ∧
        Module.Free 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {g}) ∧
        Module.Finite 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {g}) ∧
        Module.finrank 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {g}) = TauCeti.Iwasawa.seriesLambda 𝒪 g := by
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  have hg_mu : g.muInvariant = 0 := by
    rw [← TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hg, hmu0, Nat.cast_zero]
  have hg_map : g.map (IsLocalRing.residue 𝒪) ≠ 0 :=
    PowerSeries.muInvariant_eq_zero_iff.mp hg_mu
  have hord_toNat : (g.map (Ideal.Quotient.mk (maximalIdeal 𝒪))).order.toNat =
      TauCeti.Iwasawa.seriesLambda 𝒪 g := by
    have h1 : (g.map (IsLocalRing.residue 𝒪)).order = (g.lambdaInvariant : ℕ∞) :=
      PowerSeries.order_map_residue_eq_lambdaInvariant hg_mu
    change (g.map (IsLocalRing.residue 𝒪)).order.toNat = _
    rw [h1, ENat.toNat_natCast, TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant g]
  have hdiv : ∀ f : 𝒪⟦X⟧, ∃! qr : 𝒪⟦X⟧ × 𝒪[X],
      qr.2.degree < (TauCeti.Iwasawa.seriesLambda 𝒪 g : WithBot ℕ) ∧
        f = g * qr.1 + (qr.2 : 𝒪⟦X⟧) := fun f ↦ by
    obtain ⟨q, r, H⟩ := PowerSeries.exists_isWeierstrassDivision f hg_map
    have hr_deg : r.degree < (TauCeti.Iwasawa.seriesLambda 𝒪 g : WithBot ℕ) := by
      have hdeg := H.degree_lt
      rwa [hord_toNat] at hdeg
    refine ⟨(q, r), ⟨hr_deg, H.eq_mul_add⟩, ?_⟩
    rintro ⟨q', r'⟩ ⟨hr'_deg, hfac'⟩
    have H' : PowerSeries.IsWeierstrassDivision f g q' r' := by
      refine ⟨?_, hfac'⟩
      dsimp only at hr'_deg
      rwa [hord_toNat]
    obtain ⟨hq_eq, hr_eq⟩ := H'.elim hg_map H
    exact Prod.ext hq_eq hr_eq
  obtain ⟨P, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg_map
  have hP_deg : P.natDegree = TauCeti.Iwasawa.seriesLambda 𝒪 g := by
    rw [H.natDegree_eq_lambdaInvariant,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant g]
  have hrank : Module.finrank 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {g}) = TauCeti.Iwasawa.seriesLambda 𝒪 g := by
    rw [H.finrank_quotient, hP_deg]
  exact ⟨hdiv, P, H.isDistinguishedAt, hP_deg, ⟨H.algEquivQuotient⟩,
    H.free_quotient, H.finite_quotient, hrank⟩

/-- **Canonical Weierstrass Factorization of Characteristic and Fitting Ideals**:
for every finitely generated torsion module $M$ over $\Lambda_{\mathcal{O}}$ ($\mathcal{O}$ an
unramified finite DVR extension of $\mathbb{Z}_\ell$):
1. $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M) =
   \bigl(C(\iota_{\mathcal{O}}(\ell)^{\mu_{\mathcal{O}}(M)}) \cdot
     \mathrm{charPoly}_{\mathcal{O}}(M)\bigr)$, where $\mathrm{charPoly}_{\mathcal{O}}(M)$ is
   distinguished of degree $\lambda_{\mathcal{O}}(M)$;
2. $(\mu_{\mathcal{O}}(M), \mathrm{charPoly}_{\mathcal{O}}(M))$ is uniquely determined by
   $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$;
3. if $\mathrm{pd}_{\Lambda_{\mathcal{O}}}(M) \le 1$ (equivalently no nontrivial finite
   submodule), then
   $$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M) = \mathrm{char}_{\Lambda_{\mathcal{O}}}(M) =
     \bigl(C(\iota_{\mathcal{O}}(\ell)^{\mu_{\mathcal{O}}(M)}) \cdot
       \mathrm{charPoly}_{\mathcal{O}}(M)\bigr);$$
4. if $\mu_{\mathcal{O}}(M) = 0$, then
   $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M) = (\mathrm{charPoly}_{\mathcal{O}}(M))$. -/
theorem fittChar_charIdeal_weierstrass_canonical {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {M : Type u} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    let π := algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])
    (TauCeti.Iwasawa.charPoly 𝒪 M).IsDistinguishedAt (maximalIdeal 𝒪) ∧
      (TauCeti.Iwasawa.charPoly 𝒪 M).natDegree = TauCeti.Iwasawa.lambdaInvariant 𝒪 M ∧
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M =
        Ideal.span {PowerSeries.C (π ^ TauCeti.Iwasawa.muInvariant 𝒪 M) *
          (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧)} ∧
      (∀ (m : ℕ) (P : 𝒪[X]), P.IsDistinguishedAt (maximalIdeal 𝒪) →
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M =
          Ideal.span {PowerSeries.C (π ^ m) * (P : 𝒪⟦X⟧)} →
          m = TauCeti.Iwasawa.muInvariant 𝒪 M ∧ P = TauCeti.Iwasawa.charPoly 𝒪 M) ∧
      (HasProjectiveDimensionLE (ModuleCat.of 𝒪⟦X⟧ M) 1 →
        TauCeti.fittingIdeal 𝒪⟦X⟧ M 0 =
          Ideal.span {PowerSeries.C (π ^ TauCeti.Iwasawa.muInvariant 𝒪 M) *
            (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧)}) ∧
      (TauCeti.Iwasawa.muInvariant 𝒪 M = 0 →
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M =
          Ideal.span {(TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧)}) := by
  dsimp only
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  have hπ : Irreducible (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) := hunr
  have hchar : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M =
      Ideal.span {PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^
        TauCeti.Iwasawa.muInvariant 𝒪 M) * (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧)} :=
    TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hπ hM
  refine ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly,
    TauCeti.Iwasawa.lambdaInvariant_def.symm, hchar, ?_, ?_, ?_⟩
  · intro m P hP hspan
    have hassoc : Associated
        (PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ m) * (P : 𝒪⟦X⟧))
        (PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ TauCeti.Iwasawa.muInvariant 𝒪 M) *
          (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧)) :=
      Ideal.span_singleton_eq_span_singleton.mp (hspan.symm.trans hchar)
    obtain ⟨u, hu⟩ := hassoc
    have heq : PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ m) * (u : 𝒪⟦X⟧) * (P : 𝒪⟦X⟧) =
        PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ TauCeti.Iwasawa.muInvariant 𝒪 M) *
          ((1 : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) * (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧) := by
      rw [Units.val_one, mul_one]
      calc PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ m) * (u : 𝒪⟦X⟧) * (P : 𝒪⟦X⟧)
          = PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^ m) * (P : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧) := by
            ring
        _ = _ := hu
    obtain ⟨hm_eq, _, hP_eq⟩ := (PowerSeries.C_pow_mul_unit_mul_inj hπ hP
      TauCeti.Iwasawa.isDistinguishedAt_charPoly).mp heq
    exact ⟨hm_eq, hP_eq⟩
  · intro hpd
    rw [(fittChar_fitting_eq_char_of_pd_le_one hM hpd).1, hchar]
  · intro hmu0
    rw [hchar, hmu0, pow_zero, map_one, one_mul]

/-- **Divisibility $(\mu, \lambda)$-Rigidity over Unramified Finite DVR Extensions**:
if $(g) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}(M)$ for a nonzero $g \in \Lambda_{\mathcal{O}}$
and finitely generated torsion $M$, then:
1. $\mu_{\mathcal{O}}(M) \le \mathrm{seriesMu}_{\mathcal{O}}(g)$ and
   $\lambda_{\mathcal{O}}(M) \le \mathrm{seriesLambda}_{\mathcal{O}}(g)$;
2. $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M) = (g) \iff
   \mu_{\mathcal{O}}(M) = \mathrm{seriesMu}_{\mathcal{O}}(g) \land
   \lambda_{\mathcal{O}}(M) = \mathrm{seriesLambda}_{\mathcal{O}}(g)$;
3. when $\mathrm{seriesMu}_{\mathcal{O}}(g) = 0$, automatically $\mu_{\mathcal{O}}(M) = 0$, and
   $\mathrm{char}_{\Lambda_{\mathcal{O}}}(M) = (g) \iff
   \lambda_{\mathcal{O}}(M) = \mathrm{seriesLambda}_{\mathcal{O}}(g)$. -/
theorem fittChar_divisibility_weierstrass_rigidity {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {M : Type u} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) {g : 𝒪⟦X⟧} (hg : g ≠ 0)
    (hle : Ideal.span {g} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant 𝒪 M ≤ TauCeti.Iwasawa.seriesMu 𝒪 g ∧
      TauCeti.Iwasawa.lambdaInvariant 𝒪 M ≤ TauCeti.Iwasawa.seriesLambda 𝒪 g ∧
      (TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M = Ideal.span {g} ↔
        TauCeti.Iwasawa.muInvariant 𝒪 M = TauCeti.Iwasawa.seriesMu 𝒪 g ∧
          TauCeti.Iwasawa.lambdaInvariant 𝒪 M = TauCeti.Iwasawa.seriesLambda 𝒪 g) ∧
      (TauCeti.Iwasawa.seriesMu 𝒪 g = 0 →
        TauCeti.Iwasawa.muInvariant 𝒪 M = 0 ∧
          (TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M = Ideal.span {g} ↔
            TauCeti.Iwasawa.lambdaInvariant 𝒪 M = TauCeti.Iwasawa.seriesLambda 𝒪 g)) := by
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  have hπ : Irreducible (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) := hunr
  let f : 𝒪⟦X⟧ := PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^
    TauCeti.Iwasawa.muInvariant 𝒪 M) * (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧)
  have hchar : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M = Ideal.span {f} :=
    TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hπ hM
  have hf_ne : f ≠ 0 := by
    intro h0
    have hbot : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M = ⊥ := by rw [hchar, h0, Ideal.span_singleton_zero]
    exact TauCeti.Iwasawa.charIdeal_ne_bot hbot
  have hf_dvd_g : f ∣ g := Ideal.span_singleton_le_span_singleton.mp (by rw [← hchar]; exact hle)
  have hH_P : (TauCeti.Iwasawa.charPoly 𝒪 M : 𝒪⟦X⟧).IsWeierstrassFactorization
      (TauCeti.Iwasawa.charPoly 𝒪 M) 1 :=
    TauCeti.Iwasawa.isDistinguishedAt_charPoly.isWeierstrassFactorizationAt
  have hf_mu : TauCeti.Iwasawa.seriesMu 𝒪 f = TauCeti.Iwasawa.muInvariant 𝒪 M := by
    have h1 : (TauCeti.Iwasawa.seriesMu 𝒪 f : ℕ∞) = f.muInvariant :=
      TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf_ne
    have h2 : f.muInvariant = (TauCeti.Iwasawa.muInvariant 𝒪 M : ℕ∞) := by
      dsimp only [f]
      rw [PowerSeries.muInvariant_C_mul, hπ.addVal_pow, hH_P.muInvariant_eq_zero, add_zero]
    exact Nat.cast_injective (h1.trans h2)
  have hf_lam : TauCeti.Iwasawa.seriesLambda 𝒪 f = TauCeti.Iwasawa.lambdaInvariant 𝒪 M := by
    have h1 : TauCeti.Iwasawa.seriesLambda 𝒪 f = f.lambdaInvariant :=
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f
    have h2 : f.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant 𝒪 M := by
      dsimp only [f]
      rw [PowerSeries.lambdaInvariant_C_mul (pow_ne_zero _ hπ.ne_zero),
        ← hH_P.natDegree_eq_lambdaInvariant, TauCeti.Iwasawa.lambdaInvariant_def]
    exact h1.trans h2
  have hmu_le : TauCeti.Iwasawa.muInvariant 𝒪 M ≤ TauCeti.Iwasawa.seriesMu 𝒪 g := by
    rw [← hf_mu]
    exact TauCeti.Iwasawa.seriesMu_le_of_dvd hf_dvd_g hg
  have hlam_le : TauCeti.Iwasawa.lambdaInvariant 𝒪 M ≤ TauCeti.Iwasawa.seriesLambda 𝒪 g := by
    rw [← hf_lam]
    exact TauCeti.Iwasawa.seriesLambda_le_of_dvd hf_dvd_g hg
  have hiff : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M = Ideal.span {g} ↔
      TauCeti.Iwasawa.muInvariant 𝒪 M = TauCeti.Iwasawa.seriesMu 𝒪 g ∧
        TauCeti.Iwasawa.lambdaInvariant 𝒪 M = TauCeti.Iwasawa.seriesLambda 𝒪 g := by
    constructor
    · intro heq
      have hspan : Ideal.span {f} = Ideal.span {g} := hchar.symm.trans heq
      exact ⟨by rw [← hf_mu]; exact TauCeti.Iwasawa.seriesMu_eq_of_span_eq hspan,
        by rw [← hf_lam]; exact TauCeti.Iwasawa.seriesLambda_eq_of_span_eq hspan⟩
    · rintro ⟨hmu_eq, hlam_eq⟩
      rw [hchar]
      exact TauCeti.Iwasawa.span_eq_of_le_of_seriesMu_eq_of_seriesLambda_eq
        (by rw [← hchar]; exact hle) hg (hf_mu.trans hmu_eq) (hf_lam.trans hlam_eq)
  refine ⟨hmu_le, hlam_le, hiff, fun hg_mu0 ↦ ?_⟩
  have hM_mu0 : TauCeti.Iwasawa.muInvariant 𝒪 M = 0 :=
    Nat.eq_zero_of_le_zero (hg_mu0 ▸ hmu_le)
  refine ⟨hM_mu0, hiff.trans ?_⟩
  rw [hM_mu0, hg_mu0]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- **Unramified Base-Change Invariance of Weierstrass Invariants**:
for every unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$ and every nonzero
$f \in \mathbb{Z}_\ell\llbracket X \rrbracket$, the coefficientwise base change
$f_{\mathcal{O}} = f.\mathrm{map}(\iota_{\mathcal{O}}) \in \mathcal{O}\llbracket X \rrbracket$ is
nonzero and preserves $\mu$, $\lambda$, and the Weierstrass distinguished polynomial. -/
theorem fittChar_unramified_baseChange_invariants {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {f : ℤ_[ℓ]⟦X⟧} (hf : f ≠ 0) :
    let ι := algebraMap ℤ_[ℓ] 𝒪
    let fO := f.map ι
    fO ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu 𝒪 fO = TauCeti.Iwasawa.seriesMu ℤ_[ℓ] f ∧
      TauCeti.Iwasawa.seriesLambda 𝒪 fO = TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] f ∧
      ∀ (P : ℤ_[ℓ][X]) (u : ℤ_[ℓ]⟦X⟧ˣ),
        P.IsDistinguishedAt (maximalIdeal ℤ_[ℓ]) →
        f = PowerSeries.C ((ℓ : ℤ_[ℓ]) ^ TauCeti.Iwasawa.seriesMu ℤ_[ℓ] f) *
          (u : ℤ_[ℓ]⟦X⟧) * (P : ℤ_[ℓ]⟦X⟧) →
        (P.map ι).IsDistinguishedAt (maximalIdeal 𝒪) ∧
          fO = PowerSeries.C (ι (ℓ : ℤ_[ℓ]) ^ TauCeti.Iwasawa.seriesMu 𝒪 fO) *
            ((Units.map (PowerSeries.map ι).toMonoidHom u : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) *
            ((P.map ι : 𝒪[X]) : 𝒪⟦X⟧) := by
  dsimp only
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  obtain ⟨hinj, hval⟩ := pseudoNull_unramified_addVal_algebraMap hunr
  have hfO_ne : f.map (algebraMap ℤ_[ℓ] 𝒪) ≠ 0 := by
    intro h0
    apply hf
    refine PowerSeries.ext fun n ↦ ?_
    have hn : PowerSeries.coeff n (f.map (algebraMap ℤ_[ℓ] 𝒪)) = 0 := by
      rw [h0, map_zero]
    rw [PowerSeries.coeff_map] at hn
    rw [map_zero]
    exact hinj (hn.trans (map_zero _).symm)
  have hmu_eq : (f.map (algebraMap ℤ_[ℓ] 𝒪)).muInvariant = f.muInvariant := by
    apply le_antisymm
    · rw [PowerSeries.le_muInvariant_iff]
      intro n
      have hle := PowerSeries.muInvariant_le_addVal_coeff (f.map (algebraMap ℤ_[ℓ] 𝒪)) n
      rwa [PowerSeries.coeff_map, hval] at hle
    · rw [PowerSeries.le_muInvariant_iff]
      intro n
      rw [PowerSeries.coeff_map, hval]
      exact PowerSeries.muInvariant_le_addVal_coeff f n
  have hser_mu : TauCeti.Iwasawa.seriesMu 𝒪 (f.map (algebraMap ℤ_[ℓ] 𝒪)) =
      TauCeti.Iwasawa.seriesMu ℤ_[ℓ] f := by
    have h1 := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hfO_ne
    have h2 := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf
    exact Nat.cast_injective (h1.trans (hmu_eq.trans h2.symm))
  have hlam_eq : (f.map (algebraMap ℤ_[ℓ] 𝒪)).lambdaInvariant = f.lambdaInvariant := by
    rw [PowerSeries.lambdaInvariant_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [PowerSeries.coeff_map, hval, hmu_eq]
      exact PowerSeries.addVal_coeff_lambdaInvariant f
    · intro n hn
      rw [PowerSeries.coeff_map, hval, hmu_eq]
      exact PowerSeries.muInvariant_lt_addVal_coeff hn
  have hser_lam : TauCeti.Iwasawa.seriesLambda 𝒪 (f.map (algebraMap ℤ_[ℓ] 𝒪)) =
      TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] f := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (f.map (algebraMap ℤ_[ℓ] 𝒪)),
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f, hlam_eq]
  refine ⟨hfO_ne, hser_mu, hser_lam, fun P u hP hfac ↦ ?_⟩
  have hmax_map : Ideal.map (algebraMap ℤ_[ℓ] 𝒪) (maximalIdeal ℤ_[ℓ]) = maximalIdeal 𝒪 :=
    (pseudoNull_isUnramifiedDvrExt_iff.1).mp hunr
  have hP_map : (P.map (algebraMap ℤ_[ℓ] 𝒪)).IsDistinguishedAt (maximalIdeal 𝒪) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := hP.monic.map _ }
    rw [Polynomial.coeff_map, ← hmax_map]
    have hdeg : (P.map (algebraMap ℤ_[ℓ] 𝒪)).natDegree = P.natDegree :=
      hP.monic.natDegree_map _
    exact Ideal.mem_map_of_mem _ (hP.mem (hdeg ▸ hk))
  have hcoe_map : PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) (P : ℤ_[ℓ]⟦X⟧) =
      ((P.map (algebraMap ℤ_[ℓ] 𝒪) : 𝒪[X]) : 𝒪⟦X⟧) := by
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  refine ⟨hP_map, ?_⟩
  calc f.map (algebraMap ℤ_[ℓ] 𝒪)
      = PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪)
          (PowerSeries.C ((ℓ : ℤ_[ℓ]) ^ TauCeti.Iwasawa.seriesMu ℤ_[ℓ] f) *
            (u : ℤ_[ℓ]⟦X⟧) * (P : ℤ_[ℓ]⟦X⟧)) := by rw [← hfac]
    _ = PowerSeries.C (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ^
          TauCeti.Iwasawa.seriesMu 𝒪 (f.map (algebraMap ℤ_[ℓ] 𝒪))) *
          ((Units.map (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪)).toMonoidHom u : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) *
          ((P.map (algebraMap ℤ_[ℓ] 𝒪) : 𝒪[X]) : 𝒪⟦X⟧) := by
        rw [map_mul, map_mul, PowerSeries.map_C, map_pow, hser_mu, hcoe_map]
        rfl

end WeierstrassPreparation

/-! ### 4. Ground Realizations ($\ell = 11, 19$) & $\mathrm{pd} = 2$ Sharpness Counterexample -/

section GroundAndSharpness

private lemma fittChar_gaussian_ground_witness {ℓ : ℕ} [Fact ℓ.Prime] (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) :=
      brumerSinnott_gaussian_isDvr hmod4
    let 𝒪 := BrumerSinnottGaussian ℓ
    let Λ := 𝒪⟦X⟧
    let P : 𝒪[X] := Polynomial.X ^ 2 +
      Polynomial.C (⟨0, (ℓ : ℤ_[ℓ])⟩ : 𝒪) * Polynomial.X + Polynomial.C (ℓ : 𝒪)
    let f : Λ := PowerSeries.C ((ℓ : 𝒪) ^ 2) * (1 + PowerSeries.X) * (P : Λ)
    P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
      TauCeti.Iwasawa.seriesMu 𝒪 f = 2 ∧
      TauCeti.Iwasawa.seriesLambda 𝒪 f = 2 ∧
      Module.finrank 𝒪 (Λ ⧸ Ideal.span {(P : Λ)}) = 2 ∧
      HasProjectiveDimensionLE (ModuleCat.of Λ (Λ ⧸ Ideal.span {f})) 1 ∧
      TauCeti.fittingIdeal Λ (Λ ⧸ Ideal.span {f}) 0 =
        TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {f}) ∧
      TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {f}) = Ideal.span {f} := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
  obtain ⟨hfin, _, _, hunr, hcomp, _, _, _⟩ := fittChar_gaussian_complete_unramified_dvr hmod4
  have _ : Module.Finite ℤ_[ℓ] (BrumerSinnottGaussian ℓ) := hfin
  have _ : IsAdicComplete (maximalIdeal (BrumerSinnottGaussian ℓ))
      (BrumerSinnottGaussian ℓ) := hcomp
  let _ : UniqueFactorizationMonoid (BrumerSinnottGaussian ℓ)⟦X⟧ := fittChar_ufd_powerSeries
  let 𝒪 := BrumerSinnottGaussian ℓ
  let Λ := 𝒪⟦X⟧
  let b1 : 𝒪 := ⟨0, (ℓ : ℤ_[ℓ])⟩
  let P : 𝒪[X] := Polynomial.X ^ 2 + Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)
  let f : Λ := PowerSeries.C ((ℓ : 𝒪) ^ 2) * (1 + PowerSeries.X) * (P : Λ)
  have hmax : maximalIdeal 𝒪 = Ideal.span {(ℓ : 𝒪)} :=
    (brumerSinnott_gaussian_unramified_and_finite hmod4).1.symm
  have hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
    rw [hmax]; exact Ideal.mem_span_singleton_self _
  have hb1_eq : b1 = (ℓ : 𝒪) * ⟨0, 1⟩ := by
    rw [show (ℓ : 𝒪) = algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) from (map_natCast _ _).symm,
      ← Algebra.smul_def]
    refine QuadraticAlgebra.ext ?_ ?_
    · change (0 : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * 0
      ring
    · change (ℓ : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * 1
      ring
  have hb1_mem : b1 ∈ maximalIdeal 𝒪 := by
    rw [hb1_eq]; exact Ideal.mul_mem_right _ _ hℓ_mem
  have hP_deg : P.natDegree = 2 := by
    have hlt : (Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)).natDegree < 2 := by
      have h1 : (Polynomial.C b1 * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2 : (Polynomial.C (ℓ : 𝒪)).natDegree ≤ 1 := by simp
      have hle : (Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
      omega
    have hrewrite : P = Polynomial.X ^ 2 +
        (Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)) :=
      add_assoc _ _ _
    rw [hrewrite, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hlt
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    dsimp only [P]
    simp [Polynomial.coeff_X_pow]
  have hP_dist : P.IsDistinguishedAt (maximalIdeal 𝒪) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := hP_monic }
    rw [hP_deg] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · dsimp only [P]
      simpa [Polynomial.coeff_X_pow] using hℓ_mem
    · dsimp only [P]
      simpa [Polynomial.coeff_X_pow] using hb1_mem
  have hP_ne : (P : Λ) ≠ 0 := by
    intro h0
    have hP0 : P = 0 := Polynomial.coe_injective (R := 𝒪) (h0.trans Polynomial.coe_zero.symm)
    have h1 : P.natDegree = 0 := by rw [hP0]; simp
    omega
  have hu_unit : IsUnit (1 + PowerSeries.X : Λ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hπ : Irreducible (ℓ : 𝒪) := by
    have hπ0 : Irreducible (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) := hunr
    rwa [map_natCast] at hπ0
  have hC_ne : PowerSeries.C ((ℓ : 𝒪) ^ 2) ≠ (0 : Λ) := by
    rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]
    exact pow_ne_zero 2 hπ.ne_zero
  have hf_ne : f ≠ 0 := mul_ne_zero (mul_ne_zero hC_ne hu_unit.ne_zero) hP_ne
  have hH_P : (P : Λ).IsWeierstrassFactorization P 1 :=
    hP_dist.isWeierstrassFactorizationAt
  have hf_mu_enat : f.muInvariant = (2 : ℕ) := by
    dsimp only [f]
    rw [PowerSeries.muInvariant_mul, PowerSeries.muInvariant_mul, PowerSeries.muInvariant_C,
      hπ.addVal_pow, PowerSeries.muInvariant_eq_zero_of_isUnit hu_unit, hH_P.muInvariant_eq_zero,
      add_zero, add_zero]
  have hf_mu : TauCeti.Iwasawa.seriesMu 𝒪 f = 2 := by
    have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf_ne
    exact Nat.cast_injective (hcoe.trans hf_mu_enat)
  have hf_lam : TauCeti.Iwasawa.seriesLambda 𝒪 f = 2 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f]
    dsimp only [f]
    rw [PowerSeries.lambdaInvariant_mul (mul_ne_zero hC_ne hu_unit.ne_zero) hP_ne,
      PowerSeries.lambdaInvariant_mul hC_ne hu_unit.ne_zero, PowerSeries.lambdaInvariant_C,
      PowerSeries.lambdaInvariant_eq_zero_of_isUnit hu_unit, zero_add, zero_add,
      ← hH_P.natDegree_eq_lambdaInvariant, hP_deg]
  have hfinrank : Module.finrank 𝒪 (Λ ⧸ Ideal.span {(P : Λ)}) = 2 := by
    rw [hH_P.finrank_quotient, hP_deg]
  obtain ⟨-, -, hpd, hfit, hchar⟩ := fittChar_quotient_span_singleton_properties (O := 𝒪) hf_ne
  exact ⟨hP_dist, hf_mu, hf_lam, hfinrank, hpd, hfit.trans hchar.symm, hchar⟩

/-- **Zero-Hypothesis Ground Realization at $\ell = 11$ and $\ell = 19$ over $\mathbb{Z}_\ell[i]$**:
verifies distinguishedness, Weierstrass invariants $\mu = 2, \lambda = 2$, free quotient rank $2$,
projective dimension $\le 1$, and exact equality $\mathrm{Fitt}_0 = \mathrm{char} = (f_\ell)$ for
$f_\ell = \ell^2 (1 + X)(X^2 + \ell i X + \ell)$ over both $\mathbb{Z}_{11}[i]\llbracket X
\rrbracket$ and $\mathbb{Z}_{19}[i]\llbracket X \rrbracket$. -/
theorem fittChar_ground_ell11_and_ell19_unramified :
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
     let _ : IsDomain (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
     let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
     let 𝒪 := BrumerSinnottGaussian 11
     let Λ := 𝒪⟦X⟧
     let P : 𝒪[X] := Polynomial.X ^ 2 +
       Polynomial.C (⟨0, (11 : ℤ_[11])⟩ : 𝒪) * Polynomial.X + Polynomial.C (11 : 𝒪)
     let f : Λ := PowerSeries.C ((11 : 𝒪) ^ 2) * (1 + PowerSeries.X) * (P : Λ)
     P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
       TauCeti.Iwasawa.seriesMu 𝒪 f = 2 ∧
       TauCeti.Iwasawa.seriesLambda 𝒪 f = 2 ∧
       Module.finrank 𝒪 (Λ ⧸ Ideal.span {(P : Λ)}) = 2 ∧
       HasProjectiveDimensionLE (ModuleCat.of Λ (Λ ⧸ Ideal.span {f})) 1 ∧
       TauCeti.fittingIdeal Λ (Λ ⧸ Ideal.span {f}) 0 =
         TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {f}) ∧
       TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {f}) = Ideal.span {f}) ∧
    (let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
     let _ : IsDomain (BrumerSinnottGaussian 19) :=
       brumerSinnott_gaussian_isDomain (by norm_num : 19 % 4 = 3)
     let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 19) :=
       brumerSinnott_gaussian_isDvr (by norm_num : 19 % 4 = 3)
     let 𝒪 := BrumerSinnottGaussian 19
     let Λ := 𝒪⟦X⟧
     let P : 𝒪[X] := Polynomial.X ^ 2 +
       Polynomial.C (⟨0, (19 : ℤ_[19])⟩ : 𝒪) * Polynomial.X + Polynomial.C (19 : 𝒪)
     let f : Λ := PowerSeries.C ((19 : 𝒪) ^ 2) * (1 + PowerSeries.X) * (P : Λ)
     P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
       TauCeti.Iwasawa.seriesMu 𝒪 f = 2 ∧
       TauCeti.Iwasawa.seriesLambda 𝒪 f = 2 ∧
       Module.finrank 𝒪 (Λ ⧸ Ideal.span {(P : Λ)}) = 2 ∧
       HasProjectiveDimensionLE (ModuleCat.of Λ (Λ ⧸ Ideal.span {f})) 1 ∧
       TauCeti.fittingIdeal Λ (Λ ⧸ Ideal.span {f}) 0 =
         TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {f}) ∧
       TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {f}) = Ideal.span {f}) := by
  constructor
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact fittChar_gaussian_ground_witness (ℓ := 11) (by norm_num)
  · let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact fittChar_gaussian_ground_witness (ℓ := 19) (by norm_num)

private lemma fittChar_maximalIdeal_eq_span_C_X {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {π : 𝒪} (hπ : Irreducible π) :
    maximalIdeal 𝒪⟦X⟧ = Ideal.span {PowerSeries.C π, (PowerSeries.X : 𝒪⟦X⟧)} := by
  have hO : maximalIdeal 𝒪 = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ
  ext f
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hO, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have hsub : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
        Ideal.span {(PowerSeries.X : 𝒪⟦X⟧)} := by
      rw [← PowerSeries.ker_constantCoeff, RingHom.mem_ker, map_sub,
        PowerSeries.constantCoeff_C, sub_self]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hsub
    have hf : f = PowerSeries.C π * PowerSeries.C a + PowerSeries.X * g := by
      calc f = PowerSeries.C (PowerSeries.constantCoeff f) +
            (f - PowerSeries.C (PowerSeries.constantCoeff f)) := (add_sub_cancel _ _).symm
        _ = PowerSeries.C (π * a) + PowerSeries.X * g := by rw [hg, ha]
        _ = PowerSeries.C π * PowerSeries.C a + PowerSeries.X * g := by rw [map_mul]
    rw [hf]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · intro hf
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨a, b, rfl⟩ := hf
    refine ⟨PowerSeries.constantCoeff a, ?_⟩
    rw [map_add, map_mul, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, add_zero, mul_comm]

private lemma fittChar_sharpness_over_dvr {𝒪 : Type} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {π : 𝒪} (hπ : Irreducible π) :
    let Λ := 𝒪⟦X⟧
    let M_bad := (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ×
      (Λ ⧸ Ideal.span {PowerSeries.C π, (PowerSeries.X : Λ)})
    HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 2 ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 1 ∧
      ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M_bad ∧
      TauCeti.fittingIdeal Λ M_bad 0 < TauCeti.Iwasawa.charIdeal Λ M_bad ∧
      ¬ Submodule.IsPrincipal (TauCeti.fittingIdeal Λ M_bad 0) ∧
      TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {(PowerSeries.X : Λ)} := by
  let Λ := 𝒪⟦X⟧
  let M₁ := Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}
  let M₂ := Λ ⧸ Ideal.span {PowerSeries.C π, (PowerSeries.X : Λ)}
  let M_bad := M₁ × M₂
  have hdim : ringKrullDim Λ ≤ 2 := (fittChar_ringKrullDim_powerSeries (O := 𝒪)).le
  let _ : UniqueFactorizationMonoid Λ := fittChar_ufd_powerSeries
  have hX_ne : (PowerSeries.X : Λ) ≠ 0 := PowerSeries.X_ne_zero
  have hCπ_ne : PowerSeries.C π ≠ (0 : Λ) :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hπ.ne_zero
  have hM₁_tors : Module.IsTorsion Λ M₁ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hX_ne)
  have hM₂_tors : Module.IsTorsion Λ M₂ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.subset_span (by simp))
      (mem_nonZeroDivisors_of_ne_zero hCπ_ne)
  have hM_tors : Module.IsTorsion Λ M_bad := fun ⟨x, y⟩ ↦ by
    obtain ⟨a, ha⟩ := @hM₁_tors x
    obtain ⟨b, hb⟩ := @hM₂_tors y
    change (a : Λ) • x = 0 at ha
    change (b : Λ) • y = 0 at hb
    refine ⟨a * b, Prod.ext ?_ ?_⟩
    · change ((a : Λ) * (b : Λ)) • x = 0
      rw [mul_comm, mul_smul, ha, smul_zero]
    · change ((a : Λ) * (b : Λ)) • y = 0
      rw [mul_smul, hb, smul_zero]
  have hmax_span : maximalIdeal Λ = Ideal.span {PowerSeries.C π, (PowerSeries.X : Λ)} :=
    fittChar_maximalIdeal_eq_span_C_X hπ
  have hM₂_nt : Nontrivial M₂ := by
    change Nontrivial (Λ ⧸ Ideal.span {PowerSeries.C π, (PowerSeries.X : Λ)})
    rw [← hmax_span]
    exact Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have hM₂_pn : TauCeti.Iwasawa.IsPseudoNull Λ M₂ := by
    change TauCeti.Iwasawa.IsPseudoNull Λ (Λ ⧸ Ideal.span {PowerSeries.C π, (PowerSeries.X : Λ)})
    rw [← hmax_span, TauCeti.Iwasawa.isPseudoNull_quotient_iff]
    intro 𝔭 hle
    have heq : 𝔭.asIdeal = maximalIdeal Λ :=
      le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top 𝔭.isPrime)) hle
    have hht : (maximalIdeal Λ).height = 2 := by
      apply WithBot.coe_injective
      change ((maximalIdeal Λ).height : WithBot ℕ∞) = (2 : WithBot ℕ∞)
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        fittChar_ringKrullDim_powerSeries (O := 𝒪)]
    rw [heq, hht]
    exact Nat.cast_lt.mpr (by decide : 1 < 2)
  have hnot_pnf₂ : ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M₂ := by
    intro hpnf₂
    have htop : (⊤ : Submodule Λ M₂) = ⊥ :=
      hpnf₂.eq_bot_of_isPseudoNull ⊤
        (hM₂_pn.of_surjective (Submodule.topEquiv (R := Λ) (M := M₂)).symm.toLinearMap
          (Submodule.topEquiv (R := Λ) (M := M₂)).symm.surjective)
    let _ : Subsingleton M₂ := ⟨fun x y ↦ by
      have hx : x ∈ (⊥ : Submodule Λ M₂) := htop ▸ trivial
      have hy : y ∈ (⊥ : Submodule Λ M₂) := htop ▸ trivial
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]⟩
    exact false_of_nontrivial_of_subsingleton M₂
  have hnot_pnf : ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M_bad := by
    intro hpnf
    exact hnot_pnf₂ ((fittChar_prod_and_exact_compatibility (O := 𝒪)
      (M' := M₁) (M := M₁) (M'' := M₁) hM₁_tors hM₂_tors).1.2.2.mp hpnf).2
  have hpd2 : HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 2 :=
    greenbergBase_hasProjectiveDimensionLE_two
  have hnot_pd1 : ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 1 :=
    fun h ↦ hnot_pnf (greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mp h)
  have hfit_le : TauCeti.fittingIdeal Λ M_bad 0 ≤ TauCeti.Iwasawa.charIdeal Λ M_bad :=
    TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal hM_tors
  have hfit_ne : TauCeti.fittingIdeal Λ M_bad 0 ≠ TauCeti.Iwasawa.charIdeal Λ M_bad :=
    fun heq ↦ hnot_pnf
      ((TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM_tors).mp heq)
  have hnot_princ : ¬ Submodule.IsPrincipal (TauCeti.fittingIdeal Λ M_bad 0) :=
    fun hp ↦ hnot_pnf
      ((TauCeti.Iwasawa.isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree hdim hM_tors).mp hp)
  have hchar : TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {(PowerSeries.X : Λ)} := by
    rw [(fittChar_prod_and_exact_compatibility (O := 𝒪)
      (M' := M₁) (M := M₁) (M'' := M₁) hM₁_tors hM₂_tors).1.2.1,
      TauCeti.Iwasawa.charIdeal_quotient_span_singleton hX_ne, hM₂_pn.charIdeal_eq_top,
      Ideal.mul_top]
  exact ⟨hpd2, hnot_pd1, hnot_pnf, lt_of_le_of_ne hfit_le hfit_ne, hnot_princ, hchar⟩

/-- **Sharpness Counterexample ($\mathrm{pd} = 2$ Breaks $\mathrm{Fitt}_0 = \mathrm{char}$)**:
over BOTH $\mathbb{Z}_{11}\llbracket X \rrbracket$ and $\mathbb{Z}_{11}[i]\llbracket X \rrbracket$,
$M_{\mathrm{bad}} = (\Lambda_{\mathcal{O}} / (X)) \times (\Lambda_{\mathcal{O}} / (11, X))$ has
projective dimension exactly $2$, is NOT pseudo-null-free, has strictly smaller non-principal
Fitting ideal $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(M_{\mathrm{bad}}) < (X) =
\mathrm{char}_{\Lambda_{\mathcal{O}}}(M_{\mathrm{bad}})$. -/
theorem fittChar_sharpness_pd_two_strict_inclusion :
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
     let Λ := ℤ_[11]⟦X⟧
     let M_bad := (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ×
       (Λ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11]), (PowerSeries.X : Λ)})
     HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 2 ∧
       ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 1 ∧
       ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M_bad ∧
       TauCeti.fittingIdeal Λ M_bad 0 < TauCeti.Iwasawa.charIdeal Λ M_bad ∧
       ¬ Submodule.IsPrincipal (TauCeti.fittingIdeal Λ M_bad 0) ∧
       TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {(PowerSeries.X : Λ)}) ∧
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
     let _ : IsDomain (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
     let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
     let 𝒪 := BrumerSinnottGaussian 11
     let Λ := 𝒪⟦X⟧
     let M_bad := (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ×
       (Λ ⧸ Ideal.span {PowerSeries.C (11 : 𝒪), (PowerSeries.X : Λ)})
     HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 2 ∧
       ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M_bad) 1 ∧
       ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M_bad ∧
       TauCeti.fittingIdeal Λ M_bad 0 < TauCeti.Iwasawa.charIdeal Λ M_bad ∧
       ¬ Submodule.IsPrincipal (TauCeti.fittingIdeal Λ M_bad 0) ∧
       TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {(PowerSeries.X : Λ)}) := by
  constructor
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact fittChar_sharpness_over_dvr (𝒪 := ℤ_[11]) (π := (11 : ℤ_[11])) PadicInt.irreducible_p
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
    obtain ⟨_, _, _, hunr, _, _, _, _⟩ :=
      fittChar_gaussian_complete_unramified_dvr (ℓ := 11) (by norm_num)
    have hπ : Irreducible (11 : BrumerSinnottGaussian 11) := by
      have hπ0 : Irreducible (algebraMap ℤ_[11] (BrumerSinnottGaussian 11) (11 : ℤ_[11])) := hunr
      rwa [map_ofNat] at hπ0
    exact fittChar_sharpness_over_dvr (𝒪 := BrumerSinnottGaussian 11)
      (π := (11 : BrumerSinnottGaussian 11)) hπ

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
