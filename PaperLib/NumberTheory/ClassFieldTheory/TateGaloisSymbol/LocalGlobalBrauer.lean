/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Algebra.AddCircle
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence

import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Global $n$-Torsion Brauer Exactness, Omitted-Place Realization, and Kummer Reciprocity

Let $K$ be an algebraic number field and $n \ge 1$ a positive integer. Because $K$ has
characteristic zero, $n$ is invertible in $K$, so the Kummer sequence identifies continuous degree-2
Galois cohomology $H^2(G_K, \mu_n)$ with the $n$-torsion subgroup $\mathrm{Br}(K)[n]$ of the
cohomological Brauer group. Restricting the Albert--Brauer--Hasse--Noether exact sequence
$$0 \longrightarrow \mathrm{Br}(K) \longrightarrow \bigoplus_v \mathrm{Br}(K_v)
  \xrightarrow{\sum_v \mathrm{inv}_v} \mathbb{Q}/\mathbb{Z} \longrightarrow 0$$
to $n$-torsion yields the complete local-to-global classification of $H^2(G_K, \mu_n)$ needed for
Tate's calculation of $K_2(K)/n$ and the global Galois symbol:

1. **$n$-torsion cohomological Brauer identification and local invariants**:
   `PaperLib.TateGaloisSymbol.BrauerGlobal.h2MuNEquivBrTorsion`,
   `PaperLib.TateGaloisSymbol.BrauerGlobal.finiteH2InvAt`,
   `PaperLib.TateGaloisSymbol.BrauerGlobal.infiniteH2InvAt`,
   `PaperLib.TateGaloisSymbol.BrauerGlobal.h2Support`, together with $n$-torsion annihilation,
   archimedean $2$-torsion and complex vanishing, finiteness of ramification, and the global
   reciprocity sum formula `sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero`.
2. **Global Hasse principle, exactness on $n$-torsion, and odd-exponent archimedean vanishing**:
   `PaperLib.TateGaloisSymbol.BrauerGlobal.eq_zero_of_forall_local_h2Inv_eq_zero`,
   `PaperLib.TateGaloisSymbol.BrauerGlobal.existsUnique_h2MuN_of_sum_eq_zero`, and
   `PaperLib.TateGaloisSymbol.BrauerGlobal.infiniteH2InvAt_eq_zero_of_odd`, showing that for odd
   $n$ (in particular odd prime powers $p^k$) global classes in $H^2(G_K, \mu_n)$ have trivial
   archimedean invariants everywhere and are uniquely determined by finitely supported $n$-torsion
   invariants of sum zero at finite primes.
3. **Global Kummer--Brauer symbol reciprocity and omitted-place projection isomorphisms**:
   `PaperLib.TateGaloisSymbol.BrauerGlobal.kummerH2Class`, global reciprocity and Hasse vanishing
   for `kummerBrauerClass`, the universal quadratic specialization `quadraticKummerH2Class` at
   $\zeta = -1$, the general omitted-finite-place additive equivalence
   `PaperLib.TateGaloisSymbol.BrauerGlobal.omittedFinitePlaceEquiv` for every number field $K$ and
   every $n \ge 1$ (plus `omittedFinitePlaceEquivOfOdd`), and the canonical omitted-infinite-place
   isomorphism `PaperLib.TateGaloisSymbol.BrauerGlobal.ratMuTwoFinitePlaceEquiv` identifying
   $H^2(G_{\mathbb{Q}}, \mu_2)$ with finitely supported $2$-torsion families over all rational
   primes.
4. **Sharpness and explicit $(2, 3)$-ramified global witnesses**:
   impossibility of single-place ramification
   `PaperLib.TateGaloisSymbol.BrauerGlobal.not_existsUnique_finiteH2InvAt_ne_zero`
   and explicit nonzero classes `PaperLib.TateGaloisSymbol.BrauerGlobal.ratTwoThreeClass`
   ramified exclusively at $(2)$ and $(3)$ over $\mathbb{Q}$, establishing
   `Nontrivial (continuousCohomology 2 (muNRep n K))` for every number field $K$ and every
   $n \ge 2$.

## Main declarations

* `PaperLib.TateGaloisSymbol.BrauerGlobal.h2MuNEquivBrTorsion`: additive isomorphism
  $H^2(G_K, \mu_n) \simeq_+ \mathrm{Br}(K)[n]$.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.finiteH2InvAt`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.infiniteH2InvAt`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.h2Support`: local invariant homomorphisms and finite
  ramification support on $H^2(G_K, \mu_n)$.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.eq_zero_of_forall_local_h2Inv_eq_zero`: Hasse principle
  for $H^2(G_K, \mu_n)$.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.existsUnique_h2MuN_of_sum_eq_zero`: unique realization of
  admissible $n$-torsion local invariants of sum zero.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.infiniteH2InvAt_eq_zero_of_odd`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.existsUnique_h2MuN_of_odd_of_sum_eq_zero`: archimedean
  vanishing and purely nonarchimedean classification for odd $n$.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.kummerH2Class`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.kummerBrauerClass_eq_zero_iff`: global Kummer cup-product
  reciprocity and local-global vanishing criterion.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.omittedFinitePlaceEquiv`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.omittedFinitePlaceEquivOfOdd`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.ratMuTwoFinitePlaceEquiv`: omitted-place free realization
  isomorphisms.
* `PaperLib.TateGaloisSymbol.BrauerGlobal.ratTwoThreeClass`,
  `PaperLib.TateGaloisSymbol.BrauerGlobal.nontrivial_h2MuN`: explicit $(2,3)$-ramified rational
  cohomology classes and nontriviality for all $n \ge 2$.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257--274.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Proposition 6.2.1 and Theorem 8.1.17.
* J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Academic Press (1967),
  Chapter VII (J. Tate, *Global Class Field Theory*), §11.
-/

public section

namespace PaperLib.TateGaloisSymbol.BrauerGlobal

open TauCeti ContCohomology IsDedekindDomain _root_.NumberField TauCeti.ClassFieldTheory

/-! ### 1. $n$-torsion cohomological Brauer identification and local invariants -/

private theorem isUnit_natCast_of_numberField (K : Type) [Field K] [NumberField K]
    (n : ℕ) [NeZero n] : IsUnit (n : K) :=
  (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit

private theorem br_eq_zero_of_forall_invAt_eq_zero (K : Type) [Field K] [NumberField K]
    {x : Br K} (hf : ∀ v : HeightOneSpectrum (𝓞 K), finiteInvAt K v x = 0)
    (hg : ∀ w : InfinitePlace K, infiniteInvAt K w x = 0) : x = 0 := by
  apply brLocalization_injective K
  rw [map_zero]
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
  · rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply, ← finiteInvAt_eq_zero_iff]
    exact hf v
  · rw [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply, ← infiniteInvAt_eq_zero_iff]
    exact hg w

private theorem eq_zero_of_odd_of_two_nsmul_eq_zero {A : Type*} [AddMonoid A] {n : ℕ}
    (hn : Odd n) {z : A} (hzn : n • z = 0) (hz2 : 2 • z = 0) : z = 0 := by
  obtain ⟨k, rfl⟩ := hn
  have key : (2 * k + 1) • z = z := by
    rw [add_nsmul, one_nsmul, mul_nsmul, hz2, smul_zero, zero_add]
  exact key.symm.trans hzn

/-- **The Kummer isomorphism $H^2(G_K, \mu_n) \simeq_+ \mathrm{Br}(K)[n]$** over a number field
(`\label{def:h2_mun_brauer_torsion}`). Since $K$ has characteristic zero, $n \ne 0$ is invertible
in $K$, so `h2MuToBr n K` injects onto the $n$-torsion subgroup of $\mathrm{Br}(K)$. -/
@[expose]
noncomputable def h2MuNEquivBrTorsion (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    continuousCohomology 2 (muNRep n K) ≃+ AddSubgroup.torsionBy (Br K) n :=
  AddEquiv.ofBijective
    ((h2MuToBr n K).codRestrict (AddSubgroup.torsionBy (Br K) n) fun y ↦
      AddSubgroup.torsionBy.nsmul_iff.mpr
        ((h2MuToBr_range n K (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit _).mp ⟨y, rfl⟩))
    ⟨fun y₁ y₂ h ↦
      h2MuToBr_injective n K (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
      obtain ⟨y, hy⟩ :=
        (h2MuToBr_range n K (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit x).mpr
          (AddSubgroup.torsionBy.nsmul_iff.mp hx)
      exact ⟨y, Subtype.ext hy⟩⟩

/-- Coercing `h2MuNEquivBrTorsion K n y` into $\mathrm{Br}(K)$ recovers `h2MuToBr n K y`
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem coe_h2MuNEquivBrTorsion_apply (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (y : continuousCohomology 2 (muNRep n K)) :
    ((h2MuNEquivBrTorsion K n y : AddSubgroup.torsionBy (Br K) n) : Br K) = h2MuToBr n K y :=
  rfl

/-- Applying `h2MuToBr n K` after `(h2MuNEquivBrTorsion K n).symm` recovers the underlying
$n$-torsion Brauer class (`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem h2MuToBr_h2MuNEquivBrTorsion_symm (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (x : AddSubgroup.torsionBy (Br K) n) :
    h2MuToBr n K ((h2MuNEquivBrTorsion K n).symm x) = (x : Br K) := by
  rw [← coe_h2MuNEquivBrTorsion_apply, AddEquiv.apply_symm_apply]

/-- Every class in $H^2(G_K, \mu_n)$ over a number field is killed by $n$
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[scoped simp]
theorem nsmul_eq_zero_h2MuN (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (y : continuousCohomology 2 (muNRep n K)) : n • y = 0 := by
  apply (h2MuNEquivBrTorsion K n).injective
  rw [map_nsmul, map_zero]
  exact AddSubgroup.torsionBy.nsmul _

/-- **The finite-place local invariant on $H^2(G_K, \mu_n)$** at a height-one prime $v$ of
$\mathcal{O}_K$ (`\label{def:h2_mun_brauer_torsion}`): the composite of `h2MuToBr n K` with the
local Brauer invariant `finiteInvAt K v` valued in $\mathbb{Q}/\mathbb{Z}$. -/
@[expose]
noncomputable def finiteH2InvAt (K : Type) [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) :
    continuousCohomology 2 (muNRep n K) →+ AddCircle (1 : ℚ) :=
  (finiteInvAt K v).comp (h2MuToBr n K)

/-- **The archimedean local invariant on $H^2(G_K, \mu_n)$** at an infinite place $w$ of $K$
(`\label{def:h2_mun_brauer_torsion}`): the composite of `h2MuToBr n K` with `infiniteInvAt K w`. -/
@[expose]
noncomputable def infiniteH2InvAt (K : Type) [Field K] (n : ℕ) (w : InfinitePlace K) :
    continuousCohomology 2 (muNRep n K) →+ AddCircle (1 : ℚ) :=
  (infiniteInvAt K w).comp (h2MuToBr n K)

/-- Evaluation of `finiteH2InvAt` via `finiteInvAt` and `h2MuToBr`
(`\label{def:h2_mun_brauer_torsion}`). -/
theorem finiteH2InvAt_apply (K : Type) [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) (y : continuousCohomology 2 (muNRep n K)) :
    finiteH2InvAt K n v y = finiteInvAt K v (h2MuToBr n K y) :=
  rfl

/-- Evaluation of `infiniteH2InvAt` via `infiniteInvAt` and `h2MuToBr`
(`\label{def:h2_mun_brauer_torsion}`). -/
theorem infiniteH2InvAt_apply (K : Type) [Field K] (n : ℕ) (w : InfinitePlace K)
    (y : continuousCohomology 2 (muNRep n K)) :
    infiniteH2InvAt K n w y = infiniteInvAt K w (h2MuToBr n K y) :=
  rfl

/-- The finite-place invariant of any class in $H^2(G_K, \mu_n)$ is killed by $n$
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem nsmul_finiteH2InvAt_eq_zero (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v : HeightOneSpectrum (𝓞 K)) (y : continuousCohomology 2 (muNRep n K)) :
    n • finiteH2InvAt K n v y = 0 := by
  rw [← map_nsmul, nsmul_eq_zero_h2MuN, map_zero]

/-- Every finite-place invariant of $H^2(G_K, \mu_n)$ lies in the $n$-torsion subgroup of
$\mathbb{Q}/\mathbb{Z}$ (`\label{prop:h2_mun_local_torsion_support}`). -/
theorem finiteH2InvAt_mem_torsionBy (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v : HeightOneSpectrum (𝓞 K)) (y : continuousCohomology 2 (muNRep n K)) :
    finiteH2InvAt K n v y ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
  AddSubgroup.torsionBy.nsmul_iff.mpr (nsmul_finiteH2InvAt_eq_zero K n v y)

/-- The archimedean invariant of any class in $H^2(G_K, \mu_n)$ is killed by $n$
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem nsmul_infiniteH2InvAt_eq_zero (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (w : InfinitePlace K) (y : continuousCohomology 2 (muNRep n K)) :
    n • infiniteH2InvAt K n w y = 0 := by
  rw [← map_nsmul, nsmul_eq_zero_h2MuN, map_zero]

/-- Every archimedean invariant of $H^2(G_K, \mu_n)$ lies in the $n$-torsion subgroup of
$\mathbb{Q}/\mathbb{Z}$ (`\label{prop:h2_mun_local_torsion_support}`). -/
theorem infiniteH2InvAt_mem_torsionBy (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (w : InfinitePlace K) (y : continuousCohomology 2 (muNRep n K)) :
    infiniteH2InvAt K n w y ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
  AddSubgroup.torsionBy.nsmul_iff.mpr (nsmul_infiniteH2InvAt_eq_zero K n w y)

/-- Every archimedean invariant of $H^2(G_K, \mu_n)$ lies in the $2$-torsion subgroup of
$\mathbb{Q}/\mathbb{Z}$ (`\label{prop:h2_mun_local_torsion_support}`). -/
theorem infiniteH2InvAt_mem_torsionBy_two (K : Type) [Field K] (n : ℕ) (w : InfinitePlace K)
    (y : continuousCohomology 2 (muNRep n K)) :
    infiniteH2InvAt K n w y ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2 :=
  infiniteInvAt_mem_torsionBy_two K w (h2MuToBr n K y)

/-- Every archimedean invariant of $H^2(G_K, \mu_n)$ is killed by $2$
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem two_nsmul_infiniteH2InvAt_eq_zero (K : Type) [Field K] (n : ℕ) (w : InfinitePlace K)
    (y : continuousCohomology 2 (muNRep n K)) :
    2 • infiniteH2InvAt K n w y = 0 :=
  AddSubgroup.torsionBy.nsmul_iff.mp (infiniteH2InvAt_mem_torsionBy_two K n w y)

/-- At a complex infinite place, `infiniteH2InvAt` vanishes identically
(`\label{prop:h2_mun_local_torsion_support}`). -/
theorem infiniteH2InvAt_eq_zero_of_isComplex (K : Type) [Field K] (n : ℕ)
    {w : InfinitePlace K} (hw : w.IsComplex) (y : continuousCohomology 2 (muNRep n K)) :
    infiniteH2InvAt K n w y = 0 :=
  infiniteInvAt_eq_zero_of_isComplex K w hw (h2MuToBr n K y)

/-- A global class in $H^2(G_K, \mu_n)$ has nonzero finite-place invariant at only finitely many
primes (`\label{prop:h2_mun_local_torsion_support}`). -/
theorem hasFiniteSupport_finiteH2InvAt (K : Type) [Field K] [NumberField K] (n : ℕ)
    (y : continuousCohomology 2 (muNRep n K)) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦ finiteH2InvAt K n v y).HasFiniteSupport :=
  hasFiniteSupport_finiteInvAt K (h2MuToBr n K y)

/-- Set-theoretic finiteness of the set of finite primes where `finiteH2InvAt K n v y ≠ 0`
(`\label{prop:h2_mun_local_torsion_support}`). -/
theorem finite_support_finiteH2InvAt (K : Type) [Field K] [NumberField K] (n : ℕ)
    (y : continuousCohomology 2 (muNRep n K)) :
    {v : HeightOneSpectrum (𝓞 K) | finiteH2InvAt K n v y ≠ 0}.Finite :=
  hasFiniteSupport_finiteH2InvAt K n y

/-- **The finite ramification support of a class in $H^2(G_K, \mu_n)$**
(`\label{def:h2_mun_brauer_torsion}`): the finite set of height-one primes of $\mathcal{O}_K$ at
which `finiteH2InvAt` is nonzero. -/
@[expose]
noncomputable def h2Support (K : Type) [Field K] [NumberField K] (n : ℕ)
    (y : continuousCohomology 2 (muNRep n K)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  brauerSupport K (h2MuToBr n K y)

/-- A finite prime belongs to `h2Support K n y` if and only if `finiteH2InvAt K n v y ≠ 0`
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem mem_h2Support (K : Type) [Field K] [NumberField K] (n : ℕ)
    {y : continuousCohomology 2 (muNRep n K)} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ h2Support K n y ↔ finiteH2InvAt K n v y ≠ 0 :=
  mem_brauerSupport K

/-- The zero cohomology class has empty ramification support
(`\label{prop:h2_mun_local_torsion_support}`). -/
@[simp]
theorem h2Support_zero (K : Type) [Field K] [NumberField K] (n : ℕ) :
    h2Support K n 0 = ∅ := by
  ext v
  simp

/-- Outside `h2Support K n y`, the finite-place invariant vanishes
(`\label{prop:h2_mun_local_torsion_support}`). -/
theorem finiteH2InvAt_eq_zero_of_notMem_h2Support (K : Type) [Field K] [NumberField K] (n : ℕ)
    {y : continuousCohomology 2 (muNRep n K)} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ h2Support K n y) : finiteH2InvAt K n v y = 0 :=
  finiteInvAt_eq_zero_of_notMem_brauerSupport K hv

/-- **Global reciprocity on $H^2(G_K, \mu_n)$ in `sumLocalInv` form**
(`\label{thm:global_h2_mun_reciprocity}`). -/
theorem sumLocalInv_brLocalization_h2MuToBr_eq_zero (K : Type) [Field K] [NumberField K] (n : ℕ)
    (y : continuousCohomology 2 (muNRep n K)) :
    sumLocalInv K (brLocalization K (h2MuToBr n K y)) = 0 :=
  sumLocalInv_brLocalization_eq_zero K (h2MuToBr n K y)

/-- **Explicit finite-set global reciprocity sum formula on $H^2(G_K, \mu_n)$**
(`\label{thm:global_h2_mun_reciprocity}`): over any finite set $S$ of finite places outside which
`finiteH2InvAt` vanishes, the finite-place and infinite-place invariants sum to zero in
$\mathbb{Q}/\mathbb{Z}$. -/
theorem sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero (K : Type) [Field K] [NumberField K]
    (n : ℕ) (y : continuousCohomology 2 (muNRep n K))
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v ∉ S, finiteH2InvAt K n v y = 0) :
    ∑ v ∈ S, finiteH2InvAt K n v y + ∑ w, infiniteH2InvAt K n w y = 0 := by
  have hsub : brauerSupport K (h2MuToBr n K y) ⊆ S := by
    intro v hv
    by_contra hvS
    exact (mem_brauerSupport K).mp hv (hS v hvS)
  have hloc := sumLocalInv_brLocalization K (h2MuToBr n K y) hsub
  rw [sumLocalInv_brLocalization_eq_zero] at hloc
  exact hloc.symm

/-- Global reciprocity evaluated over the exact ramification support `h2Support K n y`
(`\label{thm:global_h2_mun_reciprocity}`). -/
@[simp]
theorem sum_h2Support_finiteH2InvAt_add_sum_infiniteH2InvAt (K : Type) [Field K] [NumberField K]
    (n : ℕ) (y : continuousCohomology 2 (muNRep n K)) :
    ∑ v ∈ h2Support K n y, finiteH2InvAt K n v y + ∑ w, infiniteH2InvAt K n w y = 0 :=
  sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n y fun _ hv ↦
    finiteH2InvAt_eq_zero_of_notMem_h2Support K n hv

/-! ### 2. Global Hasse principle, exactness, and odd-exponent archimedean vanishing -/

/-- **The Hasse principle for $H^2(G_K, \mu_n)$** (`\label{thm:hasse_principle_h2_mun}`): a global
cohomology class vanishes if and only if all of its finite-place and infinite-place invariants
vanish. -/
theorem eq_zero_of_forall_local_h2Inv_eq_zero (K : Type) [Field K] [NumberField K]
    (n : ℕ) [NeZero n] (y : continuousCohomology 2 (muNRep n K)) :
    ((∀ v, finiteH2InvAt K n v y = 0) ∧ ∀ w, infiniteH2InvAt K n w y = 0) ↔ y = 0 := by
  constructor
  · rintro ⟨hf, hg⟩
    apply h2MuToBr_injective n K (isUnit_natCast_of_numberField K n)
    rw [map_zero]
    exact br_eq_zero_of_forall_invAt_eq_zero K hf hg
  · rintro rfl
    exact ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩

/-- **Local-to-global extensionality on $H^2(G_K, \mu_n)$** (`\label{thm:hasse_principle_h2_mun}`):
two global classes with identical local invariants at all finite and infinite places are equal. -/
theorem h2MuN_ext (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    {y₁ y₂ : continuousCohomology 2 (muNRep n K)}
    (hf : ∀ v, finiteH2InvAt K n v y₁ = finiteH2InvAt K n v y₂)
    (hg : ∀ w, infiniteH2InvAt K n w y₁ = infiniteH2InvAt K n w y₂) : y₁ = y₂ := by
  rw [← sub_eq_zero]
  refine (eq_zero_of_forall_local_h2Inv_eq_zero K n (y₁ - y₂)).mp ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [map_sub, hf v, sub_self]
  · rw [map_sub, hg w, sub_self]

/-- **Exactness of the $n$-torsion global Brauer sequence**
(`\label{thm:exactness_h2_mun_prescribed_invariants}`): every finitely supported family $f$ of
$n$-torsion elements at the finite places and admissible $n$-torsion family $g$ at the infinite
places whose total sum vanishes in $\mathbb{Q}/\mathbb{Z}$ is realized by a unique global class in
$H^2(G_K, \mu_n)$. -/
theorem existsUnique_h2MuN_of_sum_eq_zero (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ))
    (hS : ∀ v ∉ S, f v = 0)
    (hfn : ∀ v, n • f v = 0)
    (g : InfinitePlace K → AddCircle (1 : ℚ))
    (hgn : ∀ w, n • g w = 0)
    (hgr : ∀ w : InfinitePlace K, w.IsReal → g w ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2)
    (hgc : ∀ w : InfinitePlace K, w.IsComplex → g w = 0)
    (hsum : ∑ v ∈ S, f v + ∑ w, g w = 0) :
    ∃! y : continuousCohomology 2 (muNRep n K),
      (∀ v, finiteH2InvAt K n v y = f v) ∧ ∀ w, infiniteH2InvAt K n w y = g w := by
  obtain ⟨x, hxf, hxg⟩ := exists_br_of_sum_eq_zero K S f hS g hgr hgc hsum
  have hnx : n • x = 0 := by
    refine br_eq_zero_of_forall_invAt_eq_zero K (fun v ↦ ?_) (fun w ↦ ?_)
    · rw [map_nsmul, hxf v, hfn v]
    · rw [map_nsmul, hxg w, hgn w]
  obtain ⟨y, hy⟩ :=
    (h2MuToBr_range n K (isUnit_natCast_of_numberField K n) x).mpr hnx
  refine ⟨y, ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun y' ⟨hy'f, hy'g⟩ ↦ ?_⟩
  · rw [finiteH2InvAt_apply, hy, hxf v]
  · rw [infiniteH2InvAt_apply, hy, hxg w]
  · refine h2MuN_ext K n (fun v ↦ ?_) (fun w ↦ ?_)
    · rw [hy'f v, finiteH2InvAt_apply, hy, hxf v]
    · rw [hy'g w, infiniteH2InvAt_apply, hy, hxg w]

/-- **Odd-exponent archimedean vanishing** (`\label{thm:odd_exponent_archimedean_vanishing}`): when
$n$ is odd, every archimedean local invariant of $H^2(G_K, \mu_n)$ vanishes identically, since it
is simultaneously killed by $n$ and by $2$. -/
theorem infiniteH2InvAt_eq_zero_of_odd (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hn : Odd n) (w : InfinitePlace K) (y : continuousCohomology 2 (muNRep n K)) :
    infiniteH2InvAt K n w y = 0 :=
  eq_zero_of_odd_of_two_nsmul_eq_zero hn
    (nsmul_infiniteH2InvAt_eq_zero K n w y)
    (two_nsmul_infiniteH2InvAt_eq_zero K n w y)

/-- For odd $n$, the finite-place invariants of any global class in $H^2(G_K, \mu_n)$ sum to zero
by themselves (`\label{thm:odd_exponent_archimedean_vanishing}`). -/
theorem sum_finiteH2InvAt_eq_zero_of_odd (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hn : Odd n) (y : continuousCohomology 2 (muNRep n K))
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v ∉ S, finiteH2InvAt K n v y = 0) :
    ∑ v ∈ S, finiteH2InvAt K n v y = 0 := by
  have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n y hS
  have hinf : ∑ w : InfinitePlace K, infiniteH2InvAt K n w y = 0 :=
    Finset.sum_eq_zero fun w _ ↦ infiniteH2InvAt_eq_zero_of_odd K hn w y
  rwa [hinf, add_zero] at hrec

/-- For odd $n$, a global class in $H^2(G_K, \mu_n)$ vanishes if and only if its finite-place
invariants vanish at all finite primes (`\label{thm:odd_exponent_archimedean_vanishing}`). -/
theorem eq_zero_iff_forall_finiteH2InvAt_eq_zero_of_odd (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (hn : Odd n) (y : continuousCohomology 2 (muNRep n K)) :
    (∀ v, finiteH2InvAt K n v y = 0) ↔ y = 0 := by
  rw [← eq_zero_of_forall_local_h2Inv_eq_zero K n y]
  exact ⟨fun hf ↦ ⟨hf, fun w ↦ infiniteH2InvAt_eq_zero_of_odd K hn w y⟩, And.left⟩

/-- **Purely nonarchimedean exactness for odd exponent $n$**
(`\label{thm:odd_exponent_archimedean_vanishing}`): when $n$ is odd, every finitely supported
family of $n$-torsion invariants at the finite places with sum zero arises from a unique global
class in $H^2(G_K, \mu_n)$. -/
theorem existsUnique_h2MuN_of_odd_of_sum_eq_zero (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (hn : Odd n)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ))
    (hS : ∀ v ∉ S, f v = 0)
    (hfn : ∀ v, n • f v = 0)
    (hsum : ∑ v ∈ S, f v = 0) :
    ∃! y : continuousCohomology 2 (muNRep n K), ∀ v, finiteH2InvAt K n v y = f v := by
  obtain ⟨y, ⟨hyf, -⟩, huniq⟩ := existsUnique_h2MuN_of_sum_eq_zero K n S f hS hfn 0
    (fun _ ↦ smul_zero n) (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) (by simp [hsum])
  exact ⟨y, hyf, fun y' hy' ↦
    huniq y' ⟨hy', fun w ↦ infiniteH2InvAt_eq_zero_of_odd K hn w y'⟩⟩

/-! ### 3. Global Kummer--Brauer symbol reciprocity and omitted-place isomorphisms -/

/-- **The global Kummer cup-product class in $H^2(G_K, \mu_n)$** selected by a primitive $n$th root
of unity $\zeta \in K$ (`\label{def:kummer_h2_class}`). -/
@[expose]
noncomputable def kummerH2Class {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    continuousCohomology 2 (muNRep n K) :=
  (kummerCupPairing ζ hζ).cup 1 1
    (kummerClass K hζ.neZero'.out.isUnit a)
    (kummerClass K hζ.neZero'.out.isUnit b)

/-- **The universal quadratic Kummer cup-product class in $H^2(G_K, \mu_2)$** over any number field
$K$, normalized by the primitive square root of unity $-1 \in K$ (`\label{def:kummer_h2_class}`). -/
@[expose]
noncomputable def quadraticKummerH2Class (K : Type) [Field K] [NumberField K] (a b : Kˣ) :
    continuousCohomology 2 (muNRep 2 K) :=
  kummerH2Class (-1 : K) (.neg_one 0 (by decide)) a b

/-- Under `h2MuToBr`, `kummerH2Class` maps to `kummerBrauerClass`
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
@[simp]
theorem h2MuToBr_kummerH2Class {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    h2MuToBr n K (kummerH2Class ζ hζ a b) = kummerBrauerClass ζ hζ a b :=
  (kummerBrauerClass_def ζ hζ a b).symm

/-- Left identity `kummerH2Class ζ hζ 1 b = 0` (`\label{thm:global_kummer_brauer_reciprocity}`). -/
@[simp]
theorem kummerH2Class_one_left {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (b : Kˣ) :
    kummerH2Class ζ hζ 1 b = 0 := by
  apply h2MuToBr_injective n K hζ.neZero'.out.isUnit
  rw [h2MuToBr_kummerH2Class, kummerBrauerClass_one_left, map_zero]

/-- Right identity `kummerH2Class ζ hζ a 1 = 0` (`\label{thm:global_kummer_brauer_reciprocity}`). -/
@[simp]
theorem kummerH2Class_one_right {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a : Kˣ) :
    kummerH2Class ζ hζ a 1 = 0 := by
  apply h2MuToBr_injective n K hζ.neZero'.out.isUnit
  rw [h2MuToBr_kummerH2Class, kummerBrauerClass_one_right, map_zero]

/-- Multiplicativity of `kummerH2Class` in its first unit argument
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
theorem kummerH2Class_mul_left {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a a' b : Kˣ) :
    kummerH2Class ζ hζ (a * a') b = kummerH2Class ζ hζ a b + kummerH2Class ζ hζ a' b := by
  apply h2MuToBr_injective n K hζ.neZero'.out.isUnit
  rw [map_add, h2MuToBr_kummerH2Class, h2MuToBr_kummerH2Class, h2MuToBr_kummerH2Class,
    kummerBrauerClass_mul_left]

/-- Multiplicativity of `kummerH2Class` in its second unit argument
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
theorem kummerH2Class_mul_right {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b b' : Kˣ) :
    kummerH2Class ζ hζ a (b * b') = kummerH2Class ζ hζ a b + kummerH2Class ζ hζ a b' := by
  apply h2MuToBr_injective n K hζ.neZero'.out.isUnit
  rw [map_add, h2MuToBr_kummerH2Class, h2MuToBr_kummerH2Class, h2MuToBr_kummerH2Class,
    kummerBrauerClass_mul_right]

/-- **The Steinberg relation in $H^2(G_K, \mu_n)$**
(`\label{thm:global_kummer_brauer_reciprocity}`): whenever $a + b = 1$ in $K$, the global Kummer
cup-product class vanishes. -/
theorem kummerH2Class_eq_zero_of_add_eq_one {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) {a b : Kˣ} (hab : (a : K) + b = 1) :
    kummerH2Class ζ hζ a b = 0 := by
  apply h2MuToBr_injective n K hζ.neZero'.out.isUnit
  rw [h2MuToBr_kummerH2Class, kummerBrauerClass_eq_zero_of_add_eq_one ζ hζ hab, map_zero]

/-- **Global reciprocity law for `kummerBrauerClass`** in `sumLocalInv` form
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
theorem sumLocalInv_kummerBrauerClass_eq_zero (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    sumLocalInv K (brLocalization K (kummerBrauerClass ζ hζ a b)) = 0 :=
  sumLocalInv_brLocalization_eq_zero K (kummerBrauerClass ζ hζ a b)

/-- **Explicit finite-set global reciprocity law for `kummerBrauerClass`**
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
theorem sum_localInv_kummerBrauerClass_eq_zero
    (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v ∉ S, finiteInvAt K v (kummerBrauerClass ζ hζ a b) = 0) :
    ∑ v ∈ S, finiteInvAt K v (kummerBrauerClass ζ hζ a b) +
      ∑ w, infiniteInvAt K w (kummerBrauerClass ζ hζ a b) = 0 := by
  rw [← h2MuToBr_kummerH2Class]
  exact sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n (kummerH2Class ζ hζ a b) fun v hv ↦ by
    rw [finiteH2InvAt_apply, h2MuToBr_kummerH2Class]
    exact hS v hv

/-- **Local-global vanishing criterion for `kummerBrauerClass`**
(`\label{thm:global_kummer_brauer_reciprocity}`): a global Kummer--Brauer symbol class vanishes if
and only if its local invariants vanish at all finite and infinite places. -/
theorem kummerBrauerClass_eq_zero_iff (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    kummerBrauerClass ζ hζ a b = 0 ↔
      (∀ v, finiteInvAt K v (kummerBrauerClass ζ hζ a b) = 0) ∧
        ∀ w, infiniteInvAt K w (kummerBrauerClass ζ hζ a b) = 0 := by
  constructor
  · intro h
    rw [h]
    exact ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  · rintro ⟨hf, hg⟩
    exact br_eq_zero_of_forall_invAt_eq_zero K hf hg

/-- Under `h2MuToBr 2 K`, `quadraticKummerH2Class` maps to the quadratic Kummer--Brauer class at
$-1$ (`\label{thm:global_kummer_brauer_reciprocity}`). -/
@[simp]
theorem h2MuToBr_quadraticKummerH2Class (K : Type) [Field K] [NumberField K] (a b : Kˣ) :
    h2MuToBr 2 K (quadraticKummerH2Class K a b) =
      kummerBrauerClass (-1 : K) (.neg_one 0 (by decide)) a b :=
  h2MuToBr_kummerH2Class (-1 : K) (.neg_one 0 (by decide)) a b

/-- Local-global vanishing criterion for `quadraticKummerH2Class` over an arbitrary number field $K$
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
theorem quadraticKummerH2Class_eq_zero_iff (K : Type) [Field K] [NumberField K] (a b : Kˣ) :
    quadraticKummerH2Class K a b = 0 ↔
      (∀ v, finiteH2InvAt K 2 v (quadraticKummerH2Class K a b) = 0) ∧
        ∀ w, infiniteH2InvAt K 2 w (quadraticKummerH2Class K a b) = 0 :=
  (eq_zero_of_forall_local_h2Inv_eq_zero K 2 (quadraticKummerH2Class K a b)).symm

/-- Global reciprocity sum formula for `quadraticKummerH2Class` over an arbitrary number field $K$
(`\label{thm:global_kummer_brauer_reciprocity}`). -/
theorem sum_local_quadraticKummerH2Class_eq_zero (K : Type) [Field K] [NumberField K] (a b : Kˣ) :
    ∑ v ∈ h2Support K 2 (quadraticKummerH2Class K a b),
        finiteH2InvAt K 2 v (quadraticKummerH2Class K a b) +
      ∑ w, infiniteH2InvAt K 2 w (quadraticKummerH2Class K a b) = 0 :=
  sum_h2Support_finiteH2InvAt_add_sum_infiniteH2InvAt K 2 (quadraticKummerH2Class K a b)

/-- **The subgroup of admissible archimedean $n$-torsion local invariant families**
(`\label{def:archimedean_h2_invariants}`): families $g$ on infinite places killed by both $n$ and
$2$ and vanishing at every complex infinite place. -/
@[expose]
def archimedeanH2Invariants (K : Type) [Field K] (n : ℕ) :
    AddSubgroup (InfinitePlace K → AddCircle (1 : ℚ)) where
  carrier := {g | (∀ w, n • g w = 0) ∧ (∀ w, 2 • g w = 0) ∧ ∀ w, w.IsComplex → g w = 0}
  zero_mem' := ⟨fun _ ↦ smul_zero n, fun _ ↦ smul_zero 2, fun _ _ ↦ rfl⟩
  add_mem' {g₁ g₂} hg₁ hg₂ :=
    ⟨fun w ↦ by rw [Pi.add_apply, smul_add, hg₁.1 w, hg₂.1 w, add_zero],
     fun w ↦ by rw [Pi.add_apply, smul_add, hg₁.2.1 w, hg₂.2.1 w, add_zero],
     fun w hw ↦ by rw [Pi.add_apply, hg₁.2.2 w hw, hg₂.2.2 w hw, add_zero]⟩
  neg_mem' {g} hg :=
    ⟨fun w ↦ by rw [Pi.neg_apply, smul_neg, hg.1 w, neg_zero],
     fun w ↦ by rw [Pi.neg_apply, smul_neg, hg.2.1 w, neg_zero],
     fun w hw ↦ by rw [Pi.neg_apply, hg.2.2 w hw, neg_zero]⟩

/-- Membership criterion for `archimedeanH2Invariants K n`
(`\label{thm:omitted_finite_place_equiv}`). -/
theorem mem_archimedeanH2Invariants_iff (K : Type) [Field K] (n : ℕ)
    {g : InfinitePlace K → AddCircle (1 : ℚ)} :
    g ∈ archimedeanH2Invariants K n ↔
      (∀ w, n • g w = 0) ∧ (∀ w, 2 • g w = 0) ∧ ∀ w, w.IsComplex → g w = 0 :=
  Iff.rfl

/-- The archimedean local invariants of any class in $H^2(G_K, \mu_n)$ form an element of
`archimedeanH2Invariants K n` (`\label{thm:omitted_finite_place_equiv}`). -/
theorem infiniteH2InvAt_mem_archimedeanH2Invariants (K : Type) [Field K] [NumberField K]
    (n : ℕ) [NeZero n] (y : continuousCohomology 2 (muNRep n K)) :
    (fun w ↦ infiniteH2InvAt K n w y) ∈ archimedeanH2Invariants K n :=
  ⟨fun w ↦ nsmul_infiniteH2InvAt_eq_zero K n w y,
   fun w ↦ two_nsmul_infiniteH2InvAt_eq_zero K n w y,
   fun _ hw ↦ infiniteH2InvAt_eq_zero_of_isComplex K n hw y⟩

/-- When $n$ is odd, `archimedeanH2Invariants K n` is the trivial subgroup
(`\label{thm:omitted_finite_place_equiv}`). -/
theorem archimedeanH2Invariants_eq_bot_of_odd (K : Type) [Field K] {n : ℕ} (hn : Odd n) :
    archimedeanH2Invariants K n = ⊥ := by
  ext g
  rw [AddSubgroup.mem_bot, mem_archimedeanH2Invariants_iff]
  constructor
  · rintro ⟨hgn, hg2, -⟩
    ext w
    exact eq_zero_of_odd_of_two_nsmul_eq_zero hn (hgn w) (hg2 w)
  · rintro rfl
    exact ⟨fun _ ↦ smul_zero n, fun _ ↦ smul_zero 2, fun _ _ ↦ rfl⟩

/-- **Omitted-finite-place free realization isomorphism**
(`\label{thm:omitted_finite_place_equiv}`): for every number field $K$, every $n \ge 1$, and every
chosen finite prime $v_0$ of $K$, forgetting the local invariant at $v_0$ defines an additive
isomorphism between $H^2(G_K, \mu_n)$ and pairs of finitely supported $n$-torsion invariants away
from $v_0$ together with admissible $n$-torsion archimedean invariants. -/
@[expose]
noncomputable def omittedFinitePlaceEquiv (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    continuousCohomology 2 (muNRep n K) ≃+
      ({v : HeightOneSpectrum (𝓞 K) // v ≠ v₀} →₀
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) ×
        archimedeanH2Invariants K n :=
  let φ : continuousCohomology 2 (muNRep n K) →+
      ({v : HeightOneSpectrum (𝓞 K) // v ≠ v₀} →₀
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) ×
        archimedeanH2Invariants K n :=
    { toFun := fun y ↦
        (Finsupp.ofSupportFinite
          (fun u : {v : HeightOneSpectrum (𝓞 K) // v ≠ v₀} ↦
            ⟨finiteH2InvAt K n u.1 y, finiteH2InvAt_mem_torsionBy K n u.1 y⟩)
          (by
            refine ((finite_support_finiteH2InvAt K n y).preimage
              Subtype.val_injective.injOn).subset fun u hu ↦ ?_
            rw [Function.mem_support, ne_eq, Subtype.ext_iff] at hu
            exact hu),
         ⟨fun w ↦ infiniteH2InvAt K n w y, infiniteH2InvAt_mem_archimedeanH2Invariants K n y⟩)
      map_zero' := by
        refine Prod.ext (Finsupp.ext fun u ↦ ?_) (Subtype.ext (funext fun w ↦ map_zero _))
        rw [Prod.fst_zero, Finsupp.zero_apply]
        exact Subtype.ext (map_zero (finiteH2InvAt K n u.1))
      map_add' := fun y₁ y₂ ↦ by
        refine Prod.ext (Finsupp.ext fun u ↦ ?_) (Subtype.ext (funext fun w ↦ map_add _ y₁ y₂))
        rw [Prod.fst_add, Finsupp.add_apply]
        exact Subtype.ext (map_add (finiteH2InvAt K n u.1) y₁ y₂) }
  AddEquiv.ofBijective φ
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      classical
      have hf_ne (v : HeightOneSpectrum (𝓞 K)) (hv : v ≠ v₀) : finiteH2InvAt K n v y = 0 := by
        have h1 := congrArg
          (fun p ↦ ((p.1 ⟨v, hv⟩ : AddSubgroup.torsionBy _ n) : AddCircle (1 : ℚ))) hy
        exact h1
      have hg_all (w : InfinitePlace K) : infiniteH2InvAt K n w y = 0 := by
        have h2 := congrArg (fun p ↦ (p.2 : InfinitePlace K → AddCircle (1 : ℚ)) w) hy
        exact h2
      have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n y (S := {v₀})
        fun v hv ↦ hf_ne v (Finset.notMem_singleton.mp hv)
      rw [Finset.sum_singleton, Finset.sum_eq_zero fun w _ ↦ hg_all w, add_zero] at hrec
      refine (eq_zero_of_forall_local_h2Inv_eq_zero K n y).mp ⟨fun v ↦ ?_, hg_all⟩
      rcases eq_or_ne v v₀ with rfl | hv
      · exact hrec
      · exact hf_ne v hv,
     fun ⟨f₀, g₀⟩ ↦ by
      classical
      let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
        f₀.support.map ⟨Subtype.val, Subtype.val_injective⟩
      let S : Finset (HeightOneSpectrum (𝓞 K)) := insert v₀ S₀
      have hv₀S₀ : v₀ ∉ S₀ := by
        intro hmem
        obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hmem
        exact u.2 hu
      let f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ) := fun v ↦
        if h : v = v₀ then
          -(∑ u ∈ f₀.support, (f₀ u : AddCircle (1 : ℚ)) + ∑ w, g₀.1 w)
        else (f₀ ⟨v, h⟩ : AddCircle (1 : ℚ))
      have hS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) : f v = 0 := by
        have hv₀ : v ≠ v₀ := fun h ↦ hv (h ▸ Finset.mem_insert_self v₀ S₀)
        have hvS₀ : ⟨v, hv₀⟩ ∉ f₀.support := fun h ↦
          hv (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨v, hv₀⟩, h, rfl⟩))
        change (if h : v = v₀ then _ else (f₀ ⟨v, h⟩ : AddCircle (1 : ℚ))) = 0
        rw [dite_eq_right hv₀, Finsupp.notMem_support_iff.mp hvS₀, ZeroMemClass.coe_zero]
      have hfn (v : HeightOneSpectrum (𝓞 K)) : n • f v = 0 := by
        by_cases hv : v = v₀
        · change n • (if h : v = v₀ then
            -(∑ u ∈ f₀.support, (f₀ u : AddCircle (1 : ℚ)) + ∑ w, g₀.1 w) else _) = 0
          rw [dite_eq_left hv, smul_neg, smul_add, Finset.smul_sum, Finset.smul_sum, neg_eq_zero]
          have h1 : ∑ u ∈ f₀.support, n • (f₀ u : AddCircle (1 : ℚ)) = 0 :=
            Finset.sum_eq_zero fun u _ ↦ AddSubgroup.torsionBy.nsmul_iff.mp (f₀ u).2
          have h2 : ∑ w : InfinitePlace K, n • g₀.1 w = 0 :=
            Finset.sum_eq_zero fun w _ ↦ g₀.2.1 w
          rw [h1, h2, add_zero]
        · change n • (if h : v = v₀ then _ else (f₀ ⟨v, h⟩ : AddCircle (1 : ℚ))) = 0
          rw [dite_eq_right hv]
          exact AddSubgroup.torsionBy.nsmul_iff.mp (f₀ ⟨v, hv⟩).2
      have hsum : ∑ v ∈ S, f v + ∑ w, g₀.1 w = 0 := by
        have hS₀_sum : ∑ v ∈ S₀, f v = ∑ u ∈ f₀.support, (f₀ u : AddCircle (1 : ℚ)) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Function.Embedding.coeFn_mk, f, dite_eq_right u.2]
        rw [Finset.sum_insert hv₀S₀, hS₀_sum]
        simp only [f, dite_true]
        abel
      obtain ⟨y, ⟨hyf, hyg⟩, -⟩ := existsUnique_h2MuN_of_sum_eq_zero K n S f hS hfn g₀.1
        g₀.2.1 (fun w _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (g₀.2.2.1 w)) g₀.2.2.2 hsum
      refine ⟨y, Prod.ext (Finsupp.ext fun u ↦ Subtype.ext ?_) (Subtype.ext (funext hyg))⟩
      change finiteH2InvAt K n u.1 y = (f₀ u : AddCircle (1 : ℚ))
      rw [hyf u.1]
      simp only [f, dite_eq_right u.2]⟩

/-- First projection of `omittedFinitePlaceEquiv` at any prime $u \ne v_0$
(`\label{thm:omitted_finite_place_equiv}`). -/
@[simp]
theorem omittedFinitePlaceEquiv_fst_apply (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v₀ : HeightOneSpectrum (𝓞 K)) (y : continuousCohomology 2 (muNRep n K))
    (u : {v : HeightOneSpectrum (𝓞 K) // v ≠ v₀}) :
    (((omittedFinitePlaceEquiv K n v₀ y).1 u : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :
      AddCircle (1 : ℚ)) = finiteH2InvAt K n u.1 y :=
  rfl

/-- Second projection of `omittedFinitePlaceEquiv` at any infinite place $w$
(`\label{thm:omitted_finite_place_equiv}`). -/
@[simp]
theorem omittedFinitePlaceEquiv_snd_apply (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v₀ : HeightOneSpectrum (𝓞 K)) (y : continuousCohomology 2 (muNRep n K))
    (w : InfinitePlace K) :
    ((omittedFinitePlaceEquiv K n v₀ y).2 : InfinitePlace K → AddCircle (1 : ℚ)) w =
      infiniteH2InvAt K n w y :=
  rfl

/-- Under `(omittedFinitePlaceEquiv K n v₀).symm`, the invariant at the omitted prime $v_0$ is
uniquely forced to equal minus the sum of all other finite-place and archimedean invariants
(`\label{thm:omitted_finite_place_equiv}`). -/
theorem finiteH2InvAt_omitted_place_symm (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v₀ : HeightOneSpectrum (𝓞 K))
    (f₀ : {v : HeightOneSpectrum (𝓞 K) // v ≠ v₀} →₀
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n)
    (g₀ : archimedeanH2Invariants K n) :
    finiteH2InvAt K n v₀ ((omittedFinitePlaceEquiv K n v₀).symm (f₀, g₀)) =
      -(∑ u ∈ f₀.support, (f₀ u : AddCircle (1 : ℚ)) + ∑ w, g₀.1 w) := by
  classical
  let y := (omittedFinitePlaceEquiv K n v₀).symm (f₀, g₀)
  have hy : omittedFinitePlaceEquiv K n v₀ y = (f₀, g₀) :=
    (omittedFinitePlaceEquiv K n v₀).apply_symm_apply (f₀, g₀)
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
    f₀.support.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv₀S₀ : v₀ ∉ S₀ := by
    intro hmem
    obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hmem
    exact u.2 hu
  have hS : ∀ v ∉ insert v₀ S₀, finiteH2InvAt K n v y = 0 := by
    intro v hv
    have hv₀ : v ≠ v₀ := fun h ↦ hv (h ▸ Finset.mem_insert_self v₀ S₀)
    have hvS₀ : ⟨v, hv₀⟩ ∉ f₀.support := fun h ↦
      hv (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨v, hv₀⟩, h, rfl⟩))
    have hval := omittedFinitePlaceEquiv_fst_apply K n v₀ y ⟨v, hv₀⟩
    rw [hy, Finsupp.notMem_support_iff.mp hvS₀, ZeroMemClass.coe_zero] at hval
    exact hval.symm
  have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n y hS
  have hS₀_sum : ∑ v ∈ S₀, finiteH2InvAt K n v y =
      ∑ u ∈ f₀.support, (f₀ u : AddCircle (1 : ℚ)) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hval := omittedFinitePlaceEquiv_fst_apply K n v₀ y u
    rw [hy] at hval
    exact hval.symm
  have hinf_sum : ∑ w : InfinitePlace K, infiniteH2InvAt K n w y = ∑ w, g₀.1 w := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hval := omittedFinitePlaceEquiv_snd_apply K n v₀ y w
    rw [hy] at hval
    exact hval.symm
  rw [Finset.sum_insert hv₀S₀, hS₀_sum, hinf_sum] at hrec
  exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hrec)

/-- **Purely nonarchimedean omitted-place isomorphism for odd exponent $n$**
(`\label{thm:omitted_finite_place_equiv}`): when $n$ is odd, omitting any chosen finite prime
$v_0$ identifies $H^2(G_K, \mu_n)$ with finitely supported $n$-torsion families on
$\{v \ne v_0\}$. -/
@[expose]
noncomputable def omittedFinitePlaceEquivOfOdd (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (hn : Odd n) (v₀ : HeightOneSpectrum (𝓞 K)) :
    continuousCohomology 2 (muNRep n K) ≃+
      ({v : HeightOneSpectrum (𝓞 K) // v ≠ v₀} →₀
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :=
  (omittedFinitePlaceEquiv K n v₀).trans
    { toFun := Prod.fst
      invFun := fun f ↦ (f, 0)
      left_inv := fun ⟨_, g⟩ ↦ by
        refine Prod.ext rfl (Subtype.ext ?_)
        have hg : g.1 ∈ (⊥ : AddSubgroup (InfinitePlace K → AddCircle (1 : ℚ))) := by
          rw [← archimedeanH2Invariants_eq_bot_of_odd K hn]
          exact g.2
        exact (AddSubgroup.mem_bot.mp hg).symm
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Evaluation of `omittedFinitePlaceEquivOfOdd` at a prime $u \ne v_0$
(`\label{thm:omitted_finite_place_equiv}`). -/
@[simp]
theorem omittedFinitePlaceEquivOfOdd_apply (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (hn : Odd n) (v₀ : HeightOneSpectrum (𝓞 K))
    (y : continuousCohomology 2 (muNRep n K))
    (u : {v : HeightOneSpectrum (𝓞 K) // v ≠ v₀}) :
    ((omittedFinitePlaceEquivOfOdd K hn v₀ y u : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :
      AddCircle (1 : ℚ)) = finiteH2InvAt K n u.1 y :=
  rfl

/-- A prime $u \ne v_0$ lies in the support of `omittedFinitePlaceEquivOfOdd K hn v₀ y` if and only
if $u \in \mathrm{supp}_{K,n}(y)$ (`\label{thm:omitted_finite_place_equiv}`). -/
theorem mem_support_omittedFinitePlaceEquivOfOdd (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (hn : Odd n) (v₀ : HeightOneSpectrum (𝓞 K))
    (y : continuousCohomology 2 (muNRep n K))
    (u : {v : HeightOneSpectrum (𝓞 K) // v ≠ v₀}) :
    u ∈ (omittedFinitePlaceEquivOfOdd K hn v₀ y).support ↔ u.1 ∈ h2Support K n y := by
  rw [Finsupp.mem_support_iff, mem_h2Support, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero,
    omittedFinitePlaceEquivOfOdd_apply]

/-- **Canonical omitted-infinite-place isomorphism over $\mathbb{Q}$ at $n = 2$**
(`\label{thm:rat_mu_two_finite_place_equiv}`): forgetting the unique real place of $\mathbb{Q}$
gives an additive equivalence between $H^2(G_{\mathbb{Q}}, \mu_2)$ and finitely supported families
of $2$-torsion elements in $\mathbb{Q}/\mathbb{Z}$ across all rational primes. -/
@[expose]
noncomputable def ratMuTwoFinitePlaceEquiv :
    continuousCohomology 2 (muNRep 2 ℚ) ≃+
      (HeightOneSpectrum (𝓞 ℚ) →₀ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2) :=
  AddEquiv.ofBijective
    ({ toFun := fun y ↦
        Finsupp.ofSupportFinite
          (fun v ↦ ⟨finiteH2InvAt ℚ 2 v y, finiteH2InvAt_mem_torsionBy ℚ 2 v y⟩)
          ((finite_support_finiteH2InvAt ℚ 2 y).subset fun v hv ↦ by
            rw [Function.mem_support, ne_eq, Subtype.ext_iff] at hv
            exact hv)
       map_zero' := Finsupp.ext fun _ ↦ Subtype.ext (map_zero _)
       map_add' := fun y₁ y₂ ↦ Finsupp.ext fun _ ↦ Subtype.ext (map_add _ y₁ y₂) } :
      continuousCohomology 2 (muNRep 2 ℚ) →+ _)
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      have hf (v : HeightOneSpectrum (𝓞 ℚ)) : finiteH2InvAt ℚ 2 v y = 0 :=
        congrArg (fun f ↦ ((f v : AddSubgroup.torsionBy _ 2) : AddCircle (1 : ℚ))) hy
      have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero ℚ 2 y (S := ∅)
        fun v _ ↦ hf v
      rw [Finset.sum_empty, zero_add, Fintype.sum_unique] at hrec
      refine (eq_zero_of_forall_local_h2Inv_eq_zero ℚ 2 y).mp ⟨hf, fun w ↦ ?_⟩
      rw [Subsingleton.elim w default]
      exact hrec,
     fun f₀ ↦ by
      let g : InfinitePlace ℚ → AddCircle (1 : ℚ) :=
        fun _ ↦ -∑ v ∈ f₀.support, (f₀ v : AddCircle (1 : ℚ))
      have h2g (w : InfinitePlace ℚ) : 2 • g w = 0 := by
        simp only [g, smul_neg, Finset.smul_sum, neg_eq_zero]
        exact Finset.sum_eq_zero fun v _ ↦ AddSubgroup.torsionBy.nsmul_iff.mp (f₀ v).2
      have hgc (w : InfinitePlace ℚ) (hw : w.IsComplex) : g w = 0 := by
        rw [Subsingleton.elim w Rat.infinitePlace] at hw
        exact False.elim
          ((InfinitePlace.not_isReal_iff_isComplex.mpr hw) Rat.isReal_infinitePlace)
      have hsum : ∑ v ∈ f₀.support, (f₀ v : AddCircle (1 : ℚ)) + ∑ w, g w = 0 := by
        rw [Fintype.sum_unique]
        exact add_neg_cancel _
      obtain ⟨y, ⟨hyf, -⟩, -⟩ := existsUnique_h2MuN_of_sum_eq_zero ℚ 2 f₀.support
        (fun v ↦ (f₀ v : AddCircle (1 : ℚ)))
        (fun v hv ↦ by simp [Finsupp.notMem_support_iff.mp hv])
        (fun v ↦ AddSubgroup.torsionBy.nsmul_iff.mp (f₀ v).2)
        g h2g (fun w _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (h2g w)) hgc hsum
      refine ⟨y, Finsupp.ext fun v ↦ Subtype.ext ?_⟩
      exact hyf v⟩

/-- Forward evaluation of `ratMuTwoFinitePlaceEquiv` at any rational prime $v$
(`\label{thm:rat_mu_two_finite_place_equiv}`). -/
@[simp]
theorem ratMuTwoFinitePlaceEquiv_apply (y : continuousCohomology 2 (muNRep 2 ℚ))
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((ratMuTwoFinitePlaceEquiv y v : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2) :
      AddCircle (1 : ℚ)) = finiteH2InvAt ℚ 2 v y :=
  rfl

/-- The support of `ratMuTwoFinitePlaceEquiv y` coincides with `h2Support ℚ 2 y`
(`\label{thm:rat_mu_two_finite_place_equiv}`). -/
@[simp]
theorem support_ratMuTwoFinitePlaceEquiv (y : continuousCohomology 2 (muNRep 2 ℚ)) :
    (ratMuTwoFinitePlaceEquiv y).support = h2Support ℚ 2 y := by
  ext v
  rw [Finsupp.mem_support_iff, mem_h2Support, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero,
    ratMuTwoFinitePlaceEquiv_apply]

/-- Inverse evaluation of `ratMuTwoFinitePlaceEquiv` at any rational prime $v$
(`\label{thm:rat_mu_two_finite_place_equiv}`). -/
@[simp]
theorem finiteH2InvAt_ratMuTwoFinitePlaceEquiv_symm
    (f₀ : HeightOneSpectrum (𝓞 ℚ) →₀ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    finiteH2InvAt ℚ 2 v (ratMuTwoFinitePlaceEquiv.symm f₀) = (f₀ v : AddCircle (1 : ℚ)) := by
  rw [← ratMuTwoFinitePlaceEquiv_apply, AddEquiv.apply_symm_apply]

/-- Under `ratMuTwoFinitePlaceEquiv.symm`, the real infinite-place invariant on $\mathbb{Q}$ equals
minus the sum of the prescribed finite-place invariants
(`\label{thm:rat_mu_two_finite_place_equiv}`). -/
theorem infiniteH2InvAt_ratMuTwoFinitePlaceEquiv_symm
    (f₀ : HeightOneSpectrum (𝓞 ℚ) →₀ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2)
    (w : InfinitePlace ℚ) :
    infiniteH2InvAt ℚ 2 w (ratMuTwoFinitePlaceEquiv.symm f₀) =
      -∑ v ∈ f₀.support, (f₀ v : AddCircle (1 : ℚ)) := by
  let y := ratMuTwoFinitePlaceEquiv.symm f₀
  have hS : ∀ v ∉ f₀.support, finiteH2InvAt ℚ 2 v y = 0 := by
    intro v hv
    rw [finiteH2InvAt_ratMuTwoFinitePlaceEquiv_symm, Finsupp.notMem_support_iff.mp hv,
      ZeroMemClass.coe_zero]
  have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero ℚ 2 y hS
  have hf_sum : ∑ v ∈ f₀.support, finiteH2InvAt ℚ 2 v y =
      ∑ v ∈ f₀.support, (f₀ v : AddCircle (1 : ℚ)) :=
    Finset.sum_congr rfl fun v _ ↦ finiteH2InvAt_ratMuTwoFinitePlaceEquiv_symm f₀ v
  rw [hf_sum, Fintype.sum_unique] at hrec
  rw [Subsingleton.elim w default]
  exact eq_neg_of_add_eq_zero_right hrec

/-! ### 4. Sharpness of single-place ramification and concrete $(2, 3)$ witnesses -/

/-- **No global class ramifies at a single finite place when archimedean invariants vanish**
(`\label{prop:sharpness_no_single_place_ramification}`): if `finiteH2InvAt` vanishes away from
$v_0$ and `infiniteH2InvAt` vanishes everywhere, then the invariant at $v_0$ and the class itself
both vanish. -/
theorem finiteH2InvAt_eq_zero_of_forall_ne
    (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    {y : continuousCohomology 2 (muNRep n K)} (v₀ : HeightOneSpectrum (𝓞 K))
    (hf : ∀ v ≠ v₀, finiteH2InvAt K n v y = 0)
    (hg : ∀ w, infiniteH2InvAt K n w y = 0) :
    finiteH2InvAt K n v₀ y = 0 ∧ y = 0 := by
  classical
  have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n y (S := {v₀})
    fun v hv ↦ hf v (Finset.notMem_singleton.mp hv)
  rw [Finset.sum_singleton, Finset.sum_eq_zero fun w _ ↦ hg w, add_zero] at hrec
  refine ⟨hrec, (eq_zero_of_forall_local_h2Inv_eq_zero K n y).mp ⟨fun v ↦ ?_, hg⟩⟩
  rcases eq_or_ne v v₀ with rfl | hv
  · exact hrec
  · exact hf v hv

/-- **No global class ramifies at a single infinite place when finite invariants vanish**
(`\label{prop:sharpness_no_single_place_ramification}`). -/
theorem infiniteH2InvAt_eq_zero_of_forall_ne
    (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    {y : continuousCohomology 2 (muNRep n K)} (w₀ : InfinitePlace K)
    (hf : ∀ v, finiteH2InvAt K n v y = 0)
    (hg : ∀ w ≠ w₀, infiniteH2InvAt K n w y = 0) :
    infiniteH2InvAt K n w₀ y = 0 ∧ y = 0 := by
  classical
  have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n y (S := ∅)
    fun v _ ↦ hf v
  rw [Finset.sum_empty, zero_add, Finset.sum_eq_single w₀ (fun w _ hw ↦ hg w hw)
    (fun hw₀ ↦ False.elim (hw₀ (Finset.mem_univ w₀)))] at hrec
  refine ⟨hrec, (eq_zero_of_forall_local_h2Inv_eq_zero K n y).mp ⟨hf, fun w ↦ ?_⟩⟩
  rcases eq_or_ne w w₀ with rfl | hw
  · exact hrec
  · exact hg w hw

/-- **Impossibility of unique finite-place ramification with trivial archimedean invariants**
(`\label{prop:sharpness_no_single_place_ramification}`). -/
theorem not_existsUnique_finiteH2InvAt_ne_zero
    (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (y : continuousCohomology 2 (muNRep n K))
    (hg : ∀ w, infiniteH2InvAt K n w y = 0) :
    ¬ ∃! v : HeightOneSpectrum (𝓞 K), finiteH2InvAt K n v y ≠ 0 := by
  rintro ⟨v₀, hv₀, huniq⟩
  have hf_ne : ∀ v ≠ v₀, finiteH2InvAt K n v y = 0 := by
    intro v hv
    by_contra hne
    exact hv (huniq v hne)
  exact hv₀ (finiteH2InvAt_eq_zero_of_forall_ne K n v₀ hf_ne hg).1

/-- For odd $n$, no global class in $H^2(G_K, \mu_n)$ can ramify at a unique finite place, with no
archimedean hypothesis needed (`\label{prop:sharpness_no_single_place_ramification}`). -/
theorem not_existsUnique_finiteH2InvAt_ne_zero_of_odd
    (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n] (hn : Odd n)
    (y : continuousCohomology 2 (muNRep n K)) :
    ¬ ∃! v : HeightOneSpectrum (𝓞 K), finiteH2InvAt K n v y ≠ 0 :=
  not_existsUnique_finiteH2InvAt_ne_zero K n y fun w ↦
    infiniteH2InvAt_eq_zero_of_odd K hn w y

/-- For odd $n$, the cardinality of `h2Support K n y` is never equal to $1$
(`\label{prop:sharpness_no_single_place_ramification}`). -/
theorem card_h2Support_ne_one_of_odd (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (hn : Odd n) (y : continuousCohomology 2 (muNRep n K)) :
    (h2Support K n y).card ≠ 1 := by
  intro hcard
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
  refine not_existsUnique_finiteH2InvAt_ne_zero_of_odd K hn y ⟨v₀, ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [← mem_h2Support K n, hv₀]
    exact Finset.mem_singleton_self v₀
  · have hmem : v ∈ h2Support K n y := (mem_h2Support K n).mpr hv
    rw [hv₀] at hmem
    exact Finset.mem_singleton.mp hmem

/-- **The dyadic prime $(2)$ of $\mathcal{O}_{\mathbb{Q}}$**
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[expose]
noncomputable def ratPrimeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

/-- **The ternary prime $(3)$ of $\mathcal{O}_{\mathbb{Q}}$**
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[expose]
noncomputable def ratPrimeThree : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩

/-- `Rat.HeightOneSpectrum.primesEquiv` sends `ratPrimeTwo` to $2$
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[simp]
theorem primesEquiv_ratPrimeTwo :
    Rat.HeightOneSpectrum.primesEquiv ratPrimeTwo = ⟨2, Nat.prime_two⟩ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨2, Nat.prime_two⟩

/-- `Rat.HeightOneSpectrum.primesEquiv` sends `ratPrimeThree` to $3$
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[simp]
theorem primesEquiv_ratPrimeThree :
    Rat.HeightOneSpectrum.primesEquiv ratPrimeThree = ⟨3, Nat.prime_three⟩ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨3, Nat.prime_three⟩

/-- The finite places $(2)$ and $(3)$ of $\mathbb{Q}$ are distinct
(`\label{thm:concrete_rat_two_three_witness}`). -/
theorem ratPrimeTwo_ne_ratPrimeThree : ratPrimeTwo ≠ ratPrimeThree := by
  intro h
  have hval := congrArg (fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) h
  simp only [primesEquiv_ratPrimeTwo, primesEquiv_ratPrimeThree] at hval
  omega

private theorem coe_one_div_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ((1 / n : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  intro h
  have h1 : (((1 : ℤ) / n : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    simpa using h
  have hdvd := (AddCircle.coe_intCast_div_natCast_eq_zero_iff (by omega : n ≠ 0) 1).mp h1
  have hle := Int.le_of_dvd zero_lt_one hdvd
  omega

/-- Given any two distinct finite primes $v_1 \ne v_2$ of a number field $K$, there exists a global
class in $H^2(G_K, \mu_n)$ with invariant $1/n$ at $v_1$, $-1/n$ at $v_2$, and $0$ at all other
places (`\label{thm:concrete_rat_two_three_witness}`). -/
theorem exists_twoPlaceH2Class (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (v₁ v₂ : HeightOneSpectrum (𝓞 K)) (hne : v₁ ≠ v₂) :
    ∃ y : continuousCohomology 2 (muNRep n K),
      finiteH2InvAt K n v₁ y = ((1 / n : ℚ) : AddCircle (1 : ℚ)) ∧
        finiteH2InvAt K n v₂ y = -((1 / n : ℚ) : AddCircle (1 : ℚ)) ∧
        (∀ v, v ≠ v₁ → v ≠ v₂ → finiteH2InvAt K n v y = 0) ∧
        ∀ w : InfinitePlace K, infiniteH2InvAt K n w y = 0 := by
  classical
  let c : AddCircle (1 : ℚ) := ((1 / n : ℚ) : AddCircle (1 : ℚ))
  let f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ) :=
    fun v ↦ if v = v₁ then c else if v = v₂ then -c else 0
  have hc : n • c = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp (AddCircle.coe_period_div_mem_torsionBy (1 : ℚ))
  have hS : ∀ v ∉ ({v₁, v₂} : Finset (HeightOneSpectrum (𝓞 K))), f v = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [f, hv.1, hv.2]
  have hfn : ∀ v, n • f v = 0 := by
    intro v
    by_cases h1 : v = v₁
    · simp [f, h1, hc]
    · by_cases h2 : v = v₂
      · simp [f, h2, hc]
      · simp [f, h1, h2]
  have hsum : ∑ v ∈ ({v₁, v₂} : Finset (HeightOneSpectrum (𝓞 K))), f v +
      ∑ _w : InfinitePlace K, (0 : AddCircle (1 : ℚ)) = 0 := by
    rw [Finset.sum_pair hne, Finset.sum_const_zero, add_zero]
    simp [f, hne.symm]
  obtain ⟨y, ⟨hyf, hyg⟩, -⟩ := existsUnique_h2MuN_of_sum_eq_zero K n {v₁, v₂} f hS hfn 0
    (fun _ ↦ smul_zero n) (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hsum
  refine ⟨y, ?_, ?_, fun v hv1 hv2 ↦ ?_, hyg⟩
  · rw [hyf v₁]
    simp [f, c]
  · rw [hyf v₂]
    simp [f, c, hne.symm]
  · rw [hyf v]
    simp [f, hv1, hv2]

/-- **Explicit global witness in $H^2(G_{\mathbb{Q}}, \mu_n)$ supported on $\{(2), (3)\}$**
(`\label{thm:concrete_rat_two_three_witness}`): constructed directly via
`omittedFinitePlaceEquiv.symm` with local invariant $1/n$ at $(2)$, $-1/n$ at $(3)$, and $0$ at all
other finite and infinite places. -/
@[expose]
noncomputable def ratTwoThreeClass (n : ℕ) [NeZero n] :
    continuousCohomology 2 (muNRep n ℚ) :=
  (omittedFinitePlaceEquiv ℚ n ratPrimeThree).symm
    (Finsupp.single ⟨ratPrimeTwo, ratPrimeTwo_ne_ratPrimeThree⟩
      ⟨((1 / n : ℚ) : AddCircle (1 : ℚ)),
        AddCircle.coe_period_div_mem_torsionBy (1 : ℚ)⟩, 0)

/-- Local invariant of `ratTwoThreeClass n` at $(2)$ equals $1/n \bmod \mathbb{Z}$
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[simp]
theorem finiteH2InvAt_ratPrimeTwo_ratTwoThreeClass (n : ℕ) [NeZero n] :
    finiteH2InvAt ℚ n ratPrimeTwo (ratTwoThreeClass n) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
  let u₂ : {v : HeightOneSpectrum (𝓞 ℚ) // v ≠ ratPrimeThree} :=
    ⟨ratPrimeTwo, ratPrimeTwo_ne_ratPrimeThree⟩
  have h := omittedFinitePlaceEquiv_fst_apply ℚ n ratPrimeThree (ratTwoThreeClass n) u₂
  rw [ratTwoThreeClass, AddEquiv.apply_symm_apply, Finsupp.single_eq_same] at h
  exact h.symm

/-- Outside $(2)$ and $(3)$, `ratTwoThreeClass n` is unramified
(`\label{thm:concrete_rat_two_three_witness}`). -/
theorem finiteH2InvAt_eq_zero_ratTwoThreeClass_of_ne (n : ℕ) [NeZero n]
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv2 : v ≠ ratPrimeTwo) (hv3 : v ≠ ratPrimeThree) :
    finiteH2InvAt ℚ n v (ratTwoThreeClass n) = 0 := by
  let u : {w : HeightOneSpectrum (𝓞 ℚ) // w ≠ ratPrimeThree} := ⟨v, hv3⟩
  let u₂ : {w : HeightOneSpectrum (𝓞 ℚ) // w ≠ ratPrimeThree} :=
    ⟨ratPrimeTwo, ratPrimeTwo_ne_ratPrimeThree⟩
  have hu : u ≠ u₂ := fun h ↦ hv2 (congrArg Subtype.val h)
  have h := omittedFinitePlaceEquiv_fst_apply ℚ n ratPrimeThree (ratTwoThreeClass n) u
  rw [ratTwoThreeClass, AddEquiv.apply_symm_apply, Finsupp.single_eq_of_ne hu,
    ZeroMemClass.coe_zero] at h
  exact h.symm

/-- `ratTwoThreeClass n` splits at the real infinite place of $\mathbb{Q}$
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[simp]
theorem infiniteH2InvAt_ratTwoThreeClass (n : ℕ) [NeZero n] (w : InfinitePlace ℚ) :
    infiniteH2InvAt ℚ n w (ratTwoThreeClass n) = 0 := by
  have h := omittedFinitePlaceEquiv_snd_apply ℚ n ratPrimeThree (ratTwoThreeClass n) w
  rw [ratTwoThreeClass, AddEquiv.apply_symm_apply] at h
  exact h.symm

/-- Local invariant of `ratTwoThreeClass n` at $(3)$ equals $-1/n \bmod \mathbb{Z}$
(`\label{thm:concrete_rat_two_three_witness}`). -/
@[simp]
theorem finiteH2InvAt_ratPrimeThree_ratTwoThreeClass (n : ℕ) [NeZero n] :
    finiteH2InvAt ℚ n ratPrimeThree (ratTwoThreeClass n) =
      -((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  have hS : ∀ v ∉ ({ratPrimeTwo, ratPrimeThree} : Finset (HeightOneSpectrum (𝓞 ℚ))),
      finiteH2InvAt ℚ n v (ratTwoThreeClass n) = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact finiteH2InvAt_eq_zero_ratTwoThreeClass_of_ne n hv.1 hv.2
  have hrec := sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero ℚ n (ratTwoThreeClass n) hS
  rw [Finset.sum_pair ratPrimeTwo_ne_ratPrimeThree, finiteH2InvAt_ratPrimeTwo_ratTwoThreeClass,
    Finset.sum_eq_zero fun w _ ↦ infiniteH2InvAt_ratTwoThreeClass n w, add_zero] at hrec
  exact eq_neg_of_add_eq_zero_right hrec

/-- For every $n \ge 2$, `ratTwoThreeClass n` is a nonzero global cohomology class in
$H^2(G_{\mathbb{Q}}, \mu_n)$ (`\label{thm:concrete_rat_two_three_witness}`). -/
theorem ratTwoThreeClass_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ratTwoThreeClass n ≠ 0 := by
  intro h0
  have hinv := congrArg (finiteH2InvAt ℚ n ratPrimeTwo) h0
  rw [finiteH2InvAt_ratPrimeTwo_ratTwoThreeClass, map_zero] at hinv
  exact coe_one_div_ne_zero_of_two_le hn hinv

/-- For every $n \ge 2$, the exact ramification support of `ratTwoThreeClass n` is
$\{(2), (3)\}$ (`\label{thm:concrete_rat_two_three_witness}`). -/
theorem h2Support_ratTwoThreeClass
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((h2Support ℚ n (ratTwoThreeClass n) : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))) = {ratPrimeTwo, ratPrimeThree} := by
  ext v
  rw [Finset.mem_coe, mem_h2Support, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_contra hnot
    rw [not_or] at hnot
    exact hv (finiteH2InvAt_eq_zero_ratTwoThreeClass_of_ne n hnot.1 hnot.2)
  · rintro (rfl | rfl)
    · rw [finiteH2InvAt_ratPrimeTwo_ratTwoThreeClass]
      exact coe_one_div_ne_zero_of_two_le hn
    · rw [finiteH2InvAt_ratPrimeThree_ratTwoThreeClass, neg_ne_zero]
      exact coe_one_div_ne_zero_of_two_le hn

/-- Concrete quadratic witness: `ratTwoThreeClass 2 ≠ 0` in $H^2(G_{\mathbb{Q}}, \mu_2)$
(`\label{thm:concrete_rat_two_three_witness}`). -/
theorem ratTwoThreeClass_two_ne_zero : ratTwoThreeClass 2 ≠ 0 :=
  ratTwoThreeClass_ne_zero (by decide)

/-- Concrete odd-prime witness: `ratTwoThreeClass 3 ≠ 0` in $H^2(G_{\mathbb{Q}}, \mu_3)$
(`\label{thm:concrete_rat_two_three_witness}`). -/
theorem ratTwoThreeClass_three_ne_zero : ratTwoThreeClass 3 ≠ 0 :=
  ratTwoThreeClass_ne_zero (by decide)

/-- **Nontriviality of $H^2(G_{\mathbb{Q}}, \mu_n)$ for every $n \ge 2$**
(`\label{thm:concrete_rat_two_three_witness}`). -/
theorem nontrivial_h2MuN_rat {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Nontrivial (continuousCohomology 2 (muNRep n ℚ)) :=
  ⟨⟨ratTwoThreeClass n, 0, ratTwoThreeClass_ne_zero hn⟩⟩

/-- **Nontriviality of $H^2(G_K, \mu_n)$ over every number field $K$ and every $n \ge 2$**
(`\label{thm:concrete_rat_two_three_witness}`). -/
theorem nontrivial_h2MuN (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Nontrivial (continuousCohomology 2 (muNRep n K)) := by
  let p₂ : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨2, Nat.prime_two⟩
  let p₃ : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨3, Nat.prime_three⟩
  have hp23 : p₂ ≠ p₃ := by
    intro h
    have hsub := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm.injective h
    have hval : (2 : ℕ) = 3 := congrArg Subtype.val hsub
    omega
  obtain ⟨w₂, hw₂⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 K) p₂
  obtain ⟨w₃, hw₃⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 K) p₃
  have hw23 : w₂ ≠ w₃ := by
    intro h
    exact hp23 (hw₂.symm.trans ((congrArg (HeightOneSpectrum.under ℤ) h).trans hw₃))
  obtain ⟨y, hy₂, -, -, -⟩ := exists_twoPlaceH2Class K n w₂ w₃ hw23
  refine ⟨⟨y, 0, fun hy0 ↦ ?_⟩⟩
  have hinv := congrArg (finiteH2InvAt K n w₂) hy0
  rw [hy₂, map_zero] at hinv
  exact coe_one_div_ne_zero_of_two_le hn hinv

end PaperLib.TateGaloisSymbol.BrauerGlobal
