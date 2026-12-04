/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.BipartiteSummandCancellation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Multiset

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Langlands Isobaric Sums, Rightmost Real-Exponent Filtration, and Real-Shift Recovery

Extension of general-rank unitary isobaric Strong Multiplicity One to arbitrary Langlands isobaric
sums $L = \boxplus_{i=1}^r (\pi_i \otimes |\det|^{t_i})$ with real determinant-twist exponents
$t_i \in \mathbb{R}$, proved under standard Lean axioms following Langlands (1979), Jacquet and
Shalika (1981), and Arthur and Clozel (1989):

* **Real-shifted constituents and slice equivalence**:
  `PaperLib.NumberTheory.Automorphic.TwistedConstituent` and the additive isomorphism
  `sliceAddEquiv` identifying `Multiset (TwistedConstituent κ)` with `ℝ →₀ Multiset κ`,
  together with `realshiftSupport` and rightmost exponent `maxRealshift`.
* **Determinant-twisted Satake parameters and polynomial scaling**: `scaleSatakeMultiset` and
  `primeRealShift` satisfying $P_p(\pi \otimes |\det|^t, X) = P_p(\pi, p^t X)$ and total rank
  equality from cofinite Euler-polynomial agreement.
* **Shifted test partial $L$-functions and rightmost filtration**: `shiftedTestPartialL` built from
  `IsRankinSelbergCuspidalSystem`, its convergent Euler product on $\mathrm{Re}(s) > 1 + t_0$, exact
  real pole order at $s = 1 + t_0$, top-slice extraction, and full Langlands isobaric Strong
  Multiplicity One.
* **Single-prime spectral-radius recovery, Dirichlet non-vacuity, and sharpness**: single-prime
  recovery for Ramanujan-tempered families, modulus gap separation under Jacquet–Shalika strip
  bounds, Dirichlet-character non-vacuity mod $3$, trivial-zero cancellation at interior abscissae
  via $\zeta(-2) = 0$, and unit-modulus preservation under imaginary twists $p^{i\gamma}$.

## Main definitions

- `PaperLib.NumberTheory.Automorphic.TwistedConstituent`, `toSliceFinsupp`, `ofSliceFinsupp`,
  `sliceAddEquiv`, `realshiftSupport`, `realshiftMultiset`, `rankWeightedRealshifts`,
  `langlandsIsobaricRank`, `langlandsRamifiedPrimes`, `maxRealshift`, `topUnitarySlice`,
  `eraseTopSlice`
- `PaperLib.NumberTheory.Automorphic.scaleSatakeMultiset`, `primeRealShift`,
  `twistedSatakeParams`, `twistedLocalEulerPoly`, `langlandsSatakeParams`, `langlandsEulerPoly`,
  `CofiniteTwistedSatakeEq`, `CofiniteTwistedEulerPolyEq`
- `PaperLib.NumberTheory.Automorphic.embedUnitary`, `shiftedTestPartialL`
- `PaperLib.NumberTheory.Automorphic.IsTemperedAtPrime`, `IsStripBoundedAtPrime`,
  `primeImaginaryShift`

## Main results

- `PaperLib.NumberTheory.Automorphic.twistedLocalEulerPoly_eq_comp`,
  `langlandsIsobaricRank_eq_of_cofiniteSatakeEq`, `langlandsIsobaricRank_eq_of_cofiniteEulerPolyEq`
- `PaperLib.NumberTheory.Automorphic.hasProd_shiftedTestPartialL`,
  `shiftedTestPartialL_eq_of_cofiniteTwistedSatakeEq`,
  `hasRealPoleOrderAtOne_shiftedTestPartialL`,
  `maxRealshift_eq_of_cofiniteTwistedSatakeEq`, `topUnitarySlice_eq_of_cofiniteTwistedSatakeEq`,
  `langlandsIsobaricSum_eq_of_cofinite_satake_eq`, `langlandsIsobaricSum_eq_of_cofiniteEulerPolyEq`,
  `realshiftSupport_eq_of_cofinite_satake_eq`
- `PaperLib.NumberTheory.Automorphic.tempered_realshiftSupport_eq_at_single_prime`,
  `strip_twisted_norm_disjoint_of_gap`, `exists_interior_abscissa_trivial_zero_cancellation`,
  `exists_nontrivial_imaginary_twist_unit_norm`

## References

* R. P. Langlands, "On the notion of an automorphic representation. A supplement to the preceding
  paper", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33,
  Part 1, AMS (1979), 203–207, doi:10.1090/pspum/033.1/9811.
* H. Jacquet and J. A. Shalika, "On Euler Products and the Classification of Automorphic Forms II",
  *American Journal of Mathematics* **103** (1981), 777–815, doi:10.2307/2374050.
* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120, Princeton University Press (1989),
  doi:10.1515/9781400882403.
-/

public section

namespace PaperLib.NumberTheory.Automorphic

open Polynomial
open scoped Topology

/-! ### Real-shifted constituents and finitely supported slice equivalence -/

/-- A real-shifted constituent $\pi \otimes |\det|^t$ pairing a unitary cuspidal constituent
$\pi \in \kappa$ with a real determinant-twist exponent $t \in \mathbb{R}$
(`\label{def:twisted-constituent-slices}`). -/
structure TwistedConstituent (κ : Type*) where
  /-- Underlying unitary cuspidal representation $\pi \in \kappa$. -/
  cusp : κ
  /-- Real determinant-twist shift $t \in \mathbb{R}$. -/
  shift : ℝ

/-- Slice decomposition $\Phi_L : \mathbb{R} \to_0 \mathrm{Multiset}(\kappa)$ sending each real
shift $t$ to the multiset $L^{(t)}$ of unitary constituents in $L$ with shift $t$
(`\label{def:twisted-constituent-slices}`). -/
@[expose] noncomputable def toSliceFinsupp {κ : Type*} (L : Multiset (TwistedConstituent κ)) :
    ℝ →₀ Multiset κ :=
  (L.map (fun x => Finsupp.single x.shift ({x.cusp} : Multiset κ))).sum

/-- Reconstruction of a Langlands isobaric sum from a finitely supported slice family
$\Phi : \mathbb{R} \to_0 \mathrm{Multiset}(\kappa)$ (`\label{def:twisted-constituent-slices}`). -/
@[expose] noncomputable def ofSliceFinsupp {κ : Type*} (Φ : ℝ →₀ Multiset κ) :
    Multiset (TwistedConstituent κ) :=
  Φ.sum (fun t slice => slice.map (fun π => ⟨π, t⟩))

/-- Finite real-shift support $\mathrm{supp}_{\mathbb{R}}(L) \subset \mathbb{R}$ of a Langlands
isobaric sum (`\label{def:twisted-constituent-slices}`). -/
@[expose] noncomputable def realshiftSupport {κ : Type*} (L : Multiset (TwistedConstituent κ)) :
    Finset ℝ :=
  (toSliceFinsupp L).support

/-- Summand-weighted real-shift multiset $\{t : (\pi, t) \in L\}$
(`\label{def:twisted-constituent-slices}`). -/
@[expose] def realshiftMultiset {κ : Type*} (L : Multiset (TwistedConstituent κ)) : Multiset ℝ :=
  L.map TwistedConstituent.shift

/-- Rank-weighted real-shift multiset $\sum_{(\pi, t) \in L} \mathrm{rank}(\pi) \cdot \{t\}$
(`\label{def:twisted-constituent-slices}`). -/
@[expose] def rankWeightedRealshifts {κ : Type*} [CuspidalSatakeFamily κ]
    (L : Multiset (TwistedConstituent κ)) : Multiset ℝ :=
  L.bind (fun x => Multiset.replicate (CuspidalSatakeFamily.rank x.cusp) x.shift)

/-- Total GL-rank $\sum_{(\pi, t) \in L} \mathrm{rank}(\pi)$ of a Langlands isobaric sum
(`\label{def:twisted-constituent-slices}`). -/
@[expose] def langlandsIsobaricRank {κ : Type*} [CuspidalSatakeFamily κ]
    (L : Multiset (TwistedConstituent κ)) : ℕ :=
  (L.map (fun x => CuspidalSatakeFamily.rank x.cusp)).sum

/-- Combined finite ramified prime set $\bigcup_{(\pi, t) \in L} S_{\mathrm{ram}}(\pi)$
(`\label{def:twisted-constituent-slices}`). -/
@[expose] def langlandsRamifiedPrimes {κ : Type*} [CuspidalSatakeFamily κ]
    (L : Multiset (TwistedConstituent κ)) : Finset ℕ :=
  (L.map (fun x => CuspidalSatakeFamily.ramifiedPrimes x.cusp)).sup

/-- Empty sum maps to zero slice family (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem toSliceFinsupp_zero {κ : Type*} :
    toSliceFinsupp (0 : Multiset (TwistedConstituent κ)) = 0 := by simp [toSliceFinsupp]

/-- Cons rule for `toSliceFinsupp` (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem toSliceFinsupp_cons {κ : Type*} (x : TwistedConstituent κ)
    (L : Multiset (TwistedConstituent κ)) :
    toSliceFinsupp (x ::ₘ L) = Finsupp.single x.shift {x.cusp} + toSliceFinsupp L := by
  rcases x with ⟨π, t⟩; simp [toSliceFinsupp]

/-- Singleton rule for `toSliceFinsupp` (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem toSliceFinsupp_singleton {κ : Type*} (x : TwistedConstituent κ) :
    toSliceFinsupp ({x} : Multiset (TwistedConstituent κ)) = Finsupp.single x.shift {x.cusp} := by
  rcases x with ⟨π, t⟩; simp [toSliceFinsupp]

/-- Additivity of `toSliceFinsupp` (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem toSliceFinsupp_add {κ : Type*}
    (L₁ L₂ : Multiset (TwistedConstituent κ)) :
    toSliceFinsupp (L₁ + L₂) = toSliceFinsupp L₁ + toSliceFinsupp L₂ := by
  simp [toSliceFinsupp, Multiset.map_add, Multiset.sum_add]

/-- Zero slice family reconstructs the empty sum (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem ofSliceFinsupp_zero {κ : Type*} :
    ofSliceFinsupp (0 : ℝ →₀ Multiset κ) = 0 := by simp [ofSliceFinsupp]

/-- Single-slice reconstruction (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem ofSliceFinsupp_single {κ : Type*} (t : ℝ) (M : Multiset κ) :
    ofSliceFinsupp (Finsupp.single t M) = M.map (fun π => ⟨π, t⟩) :=
  Finsupp.sum_single_index (by simp)

/-- Additivity of `ofSliceFinsupp` (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem ofSliceFinsupp_add {κ : Type*} (Φ₁ Φ₂ : ℝ →₀ Multiset κ) :
    ofSliceFinsupp (Φ₁ + Φ₂) = ofSliceFinsupp Φ₁ + ofSliceFinsupp Φ₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.map_add _ _ _)

/-- Left-inverse `ofSliceFinsupp (toSliceFinsupp L) = L` (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem ofSliceFinsupp_toSliceFinsupp {κ : Type*}
    (L : Multiset (TwistedConstituent κ)) : ofSliceFinsupp (toSliceFinsupp L) = L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x L' ih =>
    rcases x with ⟨π, t⟩
    simp [toSliceFinsupp_cons, ofSliceFinsupp_add, ofSliceFinsupp_single, ih]

/-- Right-inverse `toSliceFinsupp (ofSliceFinsupp Φ) = Φ` (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem toSliceFinsupp_ofSliceFinsupp {κ : Type*} (Φ : ℝ →₀ Multiset κ) :
    toSliceFinsupp (ofSliceFinsupp Φ) = Φ := by
  have hsingle : ∀ (t : ℝ) (N : Multiset κ),
      toSliceFinsupp (ofSliceFinsupp (Finsupp.single t N)) = Finsupp.single t N := by
    intro t N
    rw [ofSliceFinsupp_single]
    induction N using Multiset.induction_on with
    | empty => simp
    | @cons π M' ihM =>
      rw [Multiset.map_cons, toSliceFinsupp_cons, ihM, ← Finsupp.single_add, Multiset.singleton_add]
  induction Φ using Finsupp.induction with
  | zero => simp
  | single_add t M Φ' _ _ ih => rw [ofSliceFinsupp_add, toSliceFinsupp_add, ih, hsingle t M]

/-- Canonical additive equivalence between `Multiset (TwistedConstituent κ)` and
`ℝ →₀ Multiset κ` (`\label{prop:slice-finsupp-equiv}`). -/
@[expose] noncomputable def sliceAddEquiv (κ : Type*) :
    Multiset (TwistedConstituent κ) ≃+ (ℝ →₀ Multiset κ) where
  toFun := toSliceFinsupp
  invFun := ofSliceFinsupp
  left_inv := ofSliceFinsupp_toSliceFinsupp
  right_inv := toSliceFinsupp_ofSliceFinsupp
  map_add' := toSliceFinsupp_add

/-- Membership in the $t$-slice: $\pi \in L^{(t)} \iff (\pi, t) \in L$
(`\label{prop:slice-finsupp-equiv}`). -/
theorem mem_toSliceFinsupp_iff {κ : Type*} (L : Multiset (TwistedConstituent κ))
    (t : ℝ) (π : κ) :
    π ∈ toSliceFinsupp L t ↔ (⟨π, t⟩ : TwistedConstituent κ) ∈ L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x L' ih =>
    rcases x with ⟨σ, u⟩
    rw [toSliceFinsupp_cons, Finsupp.add_apply, Multiset.mem_add, ih, Multiset.mem_cons]
    by_cases hu : u = t
    · subst hu; simp [TwistedConstituent.mk.injEq]
    · have hmk : (⟨π, t⟩ : TwistedConstituent κ) ≠ ⟨σ, u⟩ :=
        fun hc => hu (congrArg TwistedConstituent.shift hc).symm
      simp [hu, hmk]

/-- Characterization of real-shift support: $t \in \mathrm{supp}_{\mathbb{R}}(L) \iff
\exists \pi, (\pi, t) \in L$ (`\label{prop:slice-finsupp-equiv}`). -/
theorem mem_realshiftSupport_iff {κ : Type*} (L : Multiset (TwistedConstituent κ)) (t : ℝ) :
    t ∈ realshiftSupport L ↔ ∃ π : κ, (⟨π, t⟩ : TwistedConstituent κ) ∈ L := by
  unfold realshiftSupport
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨π, hπ⟩
    exact ⟨π, (mem_toSliceFinsupp_iff L t π).mp hπ⟩
  · rintro ⟨π, hπ⟩ hzero
    have hm : π ∈ toSliceFinsupp L t := (mem_toSliceFinsupp_iff L t π).mpr hπ
    rw [hzero] at hm
    exact Multiset.notMem_zero π hm

/-- Real-shift support is empty if and only if $L = 0$ (`\label{prop:slice-finsupp-equiv}`). -/
@[scoped simp] theorem realshiftSupport_eq_empty_iff {κ : Type*}
    (L : Multiset (TwistedConstituent κ)) :
    realshiftSupport L = ∅ ↔ L = 0 := by
  unfold realshiftSupport
  rw [Finsupp.support_eq_empty]
  exact ⟨fun h0 => by rw [← ofSliceFinsupp_toSliceFinsupp L, h0, ofSliceFinsupp_zero],
    fun hL => by rw [hL, toSliceFinsupp_zero]⟩

/-- Non-empty Langlands isobaric sums have non-empty `realshiftSupport`
(`\label{prop:slice-finsupp-equiv}`). -/
theorem realshiftSupport_nonempty_of_ne_zero {κ : Type*} {L : Multiset (TwistedConstituent κ)}
    (hL : L ≠ 0) : (realshiftSupport L).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (fun hemp => hL ((realshiftSupport_eq_empty_iff L).mp hemp))

/-- Rightmost real shift $t_{\max}(L) = \max \mathrm{supp}_{\mathbb{R}}(L)$ of a non-empty
Langlands isobaric sum (`\label{prop:slice-finsupp-equiv}`). -/
@[expose] noncomputable def maxRealshift {κ : Type*} (L : Multiset (TwistedConstituent κ))
    (hL : L ≠ 0) : ℝ :=
  (realshiftSupport L).max' (realshiftSupport_nonempty_of_ne_zero hL)

/-- Membership `maxRealshift L hL ∈ realshiftSupport L` (`\label{prop:slice-finsupp-equiv}`). -/
theorem maxRealshift_mem {κ : Type*} (L : Multiset (TwistedConstituent κ)) (hL : L ≠ 0) :
    maxRealshift L hL ∈ realshiftSupport L :=
  Finset.max'_mem (realshiftSupport L) (realshiftSupport_nonempty_of_ne_zero hL)

/-- Upper-bound property: every constituent `x ∈ L` satisfies `x.shift ≤ maxRealshift L hL`
(`\label{prop:slice-finsupp-equiv}`). -/
theorem le_maxRealshift_of_mem {κ : Type*} {L : Multiset (TwistedConstituent κ)} (hL : L ≠ 0)
    {x : TwistedConstituent κ} (hx : x ∈ L) :
    x.shift ≤ maxRealshift L hL :=
  Finset.le_max' (realshiftSupport L) x.shift
    ((mem_realshiftSupport_iff L x.shift).mpr ⟨x.cusp, hx⟩)

/-- Top unitary cuspidal slice $L^{(t_{\max}(L))}$ of a non-empty Langlands isobaric sum
(`\label{prop:slice-finsupp-equiv}`). -/
@[expose] noncomputable def topUnitarySlice {κ : Type*} (L : Multiset (TwistedConstituent κ))
    (hL : L ≠ 0) : Multiset κ :=
  toSliceFinsupp L (maxRealshift L hL)

/-- The top unitary cuspidal slice $L^{(t_{\max}(L))}$ is always non-empty
(`\label{prop:slice-finsupp-equiv}`). -/
theorem topUnitarySlice_ne_zero {κ : Type*} (L : Multiset (TwistedConstituent κ)) (hL : L ≠ 0) :
    topUnitarySlice L hL ≠ 0 :=
  Finsupp.mem_support_iff.mp (maxRealshift_mem L hL)

/-- Removal of the entire top real-shift slice $L^{(t_{\max})}$ via `Finsupp.erase`
(`\label{thm:langlands-isobaric-smo}`). -/
@[expose] noncomputable def eraseTopSlice {κ : Type*} (L : Multiset (TwistedConstituent κ))
    (hL : L ≠ 0) : Multiset (TwistedConstituent κ) :=
  ofSliceFinsupp ((toSliceFinsupp L).erase (maxRealshift L hL))

/-- Splitting $L = L_{\mathbf{1}_{t_{\max}} \cdot L^{(t_{\max})}} + \mathrm{eraseTopSlice}(L)$
(`\label{thm:langlands-isobaric-smo}`). -/
theorem ofSliceFinsupp_single_add_erase {κ : Type*} (L : Multiset (TwistedConstituent κ))
    (hL : L ≠ 0) :
    ofSliceFinsupp (Finsupp.single (maxRealshift L hL) (topUnitarySlice L hL)) +
        eraseTopSlice L hL = L := by
  unfold eraseTopSlice topUnitarySlice
  rw [← ofSliceFinsupp_add, Finsupp.single_add_erase, ofSliceFinsupp_toSliceFinsupp]

private lemma card_realshiftSupport_eraseTopSlice {κ : Type*}
    (L : Multiset (TwistedConstituent κ)) (hL : L ≠ 0) :
    (realshiftSupport (eraseTopSlice L hL)).card + 1 = (realshiftSupport L).card := by
  unfold realshiftSupport eraseTopSlice
  rw [toSliceFinsupp_ofSliceFinsupp, Finsupp.support_erase]
  exact Finset.card_erase_add_one (maxRealshift_mem L hL)

/-! ### Determinant-twisted Satake parameters and polynomial variable scaling -/

/-- Scalar dilation $c \cdot A = \{c \alpha : \alpha \in A\}$ of a Satake parameter multiset
(`\label{def:twisted-satake-euler}`). -/
@[expose] def scaleSatakeMultiset (c : ℂ) (A : Multiset ℂ) : Multiset ℂ :=
  A.map (fun α => c * α)

/-- Prime real-shift factor $p^t = ((p : \mathbb{R})^t : \mathbb{C})$
(`\label{def:twisted-satake-euler}`). -/
@[expose] noncomputable def primeRealShift (p : ℕ) (t : ℝ) : ℂ :=
  (((p : ℝ) ^ t : ℝ) : ℂ)

section TwistedSatake

variable {κ : Type*} [CuspidalSatakeFamily κ]

/-- Twisted Satake multiset $\alpha_p(\pi \otimes |\det|^t) = p^t \cdot \alpha_p(\pi)$
(`\label{def:twisted-satake-euler}`). -/
@[expose] noncomputable def twistedSatakeParams (x : TwistedConstituent κ) (p : ℕ) :
    Multiset ℂ :=
  scaleSatakeMultiset (primeRealShift p x.shift) (CuspidalSatakeFamily.satakeParams x.cusp p)

/-- Local Euler polynomial $P_p(\pi \otimes |\det|^t, X) \in \mathbb{C}[X]$ of a twisted
constituent (`\label{def:twisted-satake-euler}`). -/
@[expose] noncomputable def twistedLocalEulerPoly (x : TwistedConstituent κ) (p : ℕ) :
    Polynomial ℂ :=
  satakeEulerPoly (twistedSatakeParams x p)

/-- Combined Satake parameter multiset $\alpha_p(L) = \sum_{x \in L} \alpha_p(x)$ of a Langlands
isobaric sum (`\label{def:twisted-satake-euler}`). -/
@[expose] noncomputable def langlandsSatakeParams (L : Multiset (TwistedConstituent κ)) (p : ℕ) :
    Multiset ℂ :=
  (L.map (fun x => twistedSatakeParams x p)).sum

/-- Local reciprocal Euler polynomial $P_p(L, X) = P(\alpha_p(L), X) \in \mathbb{C}[X]$
(`\label{def:twisted-satake-euler}`). -/
@[expose] noncomputable def langlandsEulerPoly (L : Multiset (TwistedConstituent κ)) (p : ℕ) :
    Polynomial ℂ :=
  satakeEulerPoly (langlandsSatakeParams L p)

/-- Cofinite Satake multiset agreement of two Langlands isobaric sums outside $S$
(`\label{def:twisted-satake-euler}`). -/
@[expose] def CofiniteTwistedSatakeEq (S : Finset ℕ)
    (L₁ L₂ : Multiset (TwistedConstituent κ)) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∉ S → langlandsSatakeParams L₁ p = langlandsSatakeParams L₂ p

/-- Cofinite local Euler-polynomial agreement of two Langlands isobaric sums outside $S$
(`\label{def:twisted-satake-euler}`). -/
@[expose] def CofiniteTwistedEulerPolyEq (S : Finset ℕ)
    (L₁ L₂ : Multiset (TwistedConstituent κ)) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∉ S → langlandsEulerPoly L₁ p = langlandsEulerPoly L₂ p

/-- Scaling a Satake multiset by $c \in \mathbb{C}$ substitutes $X \mapsto c X$ in its reciprocal
Euler polynomial (`\label{lem:twisted-euler-scaling-rank}`). -/
theorem satakeEulerPoly_scale (c : ℂ) (A : Multiset ℂ) :
    satakeEulerPoly (scaleSatakeMultiset c A) = (satakeEulerPoly A).comp (C c * X) := by
  induction A using Multiset.induction_on with
  | empty => simp [scaleSatakeMultiset, satakeEulerPoly_zero]
  | @cons α A' ih =>
    have hcons : scaleSatakeMultiset c (α ::ₘ A') = (c * α) ::ₘ scaleSatakeMultiset c A' := by
      simp [scaleSatakeMultiset]
    rw [hcons, satakeEulerPoly_cons, satakeEulerPoly_cons, mul_comp, ih]
    congr 1
    simp [sub_comp, one_comp, X_comp, C_comp, mul_assoc, mul_left_comm]

/-- Polynomial shift formula $P_p(\pi \otimes |\det|^t, X) = P_p(\pi, p^t X)$
(`\label{lem:twisted-euler-scaling-rank}`). -/
theorem twistedLocalEulerPoly_eq_comp (x : TwistedConstituent κ) (p : ℕ) :
    twistedLocalEulerPoly x p =
      (localEulerPoly x.cusp p).comp (C (primeRealShift p x.shift) * X) := by
  rcases x with ⟨π, t⟩
  exact satakeEulerPoly_scale (primeRealShift p t) (CuspidalSatakeFamily.satakeParams π p)

/-- Unit normalization $p^0 = 1$ (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem primeRealShift_zero (p : ℕ) : primeRealShift p 0 = 1 := by
  simp [primeRealShift]

/-- Exponent addition $p^{t_1 + t_2} = p^{t_1} p^{t_2}$ for $p > 0$
(`\label{lem:twisted-euler-scaling-rank}`). -/
theorem primeRealShift_add {p : ℕ} (hp : 0 < p) (t₁ t₂ : ℝ) :
    primeRealShift p (t₁ + t₂) = primeRealShift p t₁ * primeRealShift p t₂ := by
  unfold primeRealShift
  rw [Real.rpow_add (Nat.cast_pos.mpr hp), Complex.ofReal_mul]

/-- Norm $\|p^t\| = (p : \mathbb{R})^t$ for $p > 0$ (`\label{lem:twisted-euler-scaling-rank}`). -/
theorem norm_primeRealShift {p : ℕ} (hp : 0 < p) (t : ℝ) : ‖primeRealShift p t‖ = (p : ℝ) ^ t := by
  unfold primeRealShift
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) t).le]

/-- Non-vanishing $p^t \ne 0$ for $p > 0$ (`\label{lem:twisted-euler-scaling-rank}`). -/
theorem primeRealShift_ne_zero {p : ℕ} (hp : 0 < p) (t : ℝ) : primeRealShift p t ≠ 0 := by
  intro h0
  have hn := norm_primeRealShift hp t
  rw [h0, norm_zero] at hn
  linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) t]

/-- Rank of empty Langlands sum (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsIsobaricRank_zero :
    langlandsIsobaricRank (0 : Multiset (TwistedConstituent κ)) = 0 := by
  simp [langlandsIsobaricRank]

/-- Rank of `x ::ₘ L` (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsIsobaricRank_cons (x : TwistedConstituent κ)
    (L : Multiset (TwistedConstituent κ)) :
    langlandsIsobaricRank (x ::ₘ L) =
      CuspidalSatakeFamily.rank x.cusp + langlandsIsobaricRank L := by
  rcases x with ⟨π, t⟩; simp [langlandsIsobaricRank]

/-- Rank additivity on Langlands sums (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsIsobaricRank_add (L₁ L₂ : Multiset (TwistedConstituent κ)) :
    langlandsIsobaricRank (L₁ + L₂) = langlandsIsobaricRank L₁ + langlandsIsobaricRank L₂ := by
  simp [langlandsIsobaricRank, Multiset.map_add, Multiset.sum_add]

/-- Non-degeneracy $\mathrm{rank}(L) = 0 \iff L = 0$ (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsIsobaricRank_eq_zero_iff (L : Multiset (TwistedConstituent κ)) :
    langlandsIsobaricRank L = 0 ↔ L = 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x L' _ =>
    rcases x with ⟨π, t⟩
    rw [langlandsIsobaricRank_cons]
    have hpos : 0 < CuspidalSatakeFamily.rank π := CuspidalSatakeFamily.rank_pos π
    exact ⟨fun h => by dsimp only at h; omega, fun hnil => absurd hnil Multiset.cons_ne_zero⟩

/-- Empty Satake multiset (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsSatakeParams_zero (p : ℕ) :
    langlandsSatakeParams (0 : Multiset (TwistedConstituent κ)) p = 0 := by
  simp [langlandsSatakeParams]

/-- Cons rule (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsSatakeParams_cons (x : TwistedConstituent κ)
    (L : Multiset (TwistedConstituent κ)) (p : ℕ) :
    langlandsSatakeParams (x ::ₘ L) p = twistedSatakeParams x p + langlandsSatakeParams L p := by
  rcases x with ⟨π, t⟩; simp [langlandsSatakeParams]

/-- Singleton rule (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsSatakeParams_singleton (x : TwistedConstituent κ) (p : ℕ) :
    langlandsSatakeParams ({x} : Multiset (TwistedConstituent κ)) p = twistedSatakeParams x p := by
  rcases x with ⟨π, t⟩; simp [langlandsSatakeParams]

/-- Additivity (`\label{lem:twisted-euler-scaling-rank}`). -/
@[scoped simp] theorem langlandsSatakeParams_add (L₁ L₂ : Multiset (TwistedConstituent κ))
    (p : ℕ) :
    langlandsSatakeParams (L₁ + L₂) p =
      langlandsSatakeParams L₁ p + langlandsSatakeParams L₂ p := by
  simp [langlandsSatakeParams, Multiset.map_add, Multiset.sum_add]

private lemma ramified_subset_langlands {x : TwistedConstituent κ}
    {L : Multiset (TwistedConstituent κ)} (hx : x ∈ L) :
    CuspidalSatakeFamily.ramifiedPrimes x.cusp ⊆ langlandsRamifiedPrimes L := by
  change CuspidalSatakeFamily.ramifiedPrimes x.cusp ≤
    (L.map (fun y => CuspidalSatakeFamily.ramifiedPrimes y.cusp)).sup
  exact Multiset.le_sup (Multiset.mem_map_of_mem _ hx)

private lemma langlandsRamified_tail_subset (x : TwistedConstituent κ)
    (L : Multiset (TwistedConstituent κ)) :
    langlandsRamifiedPrimes L ⊆ langlandsRamifiedPrimes (x ::ₘ L) := by
  intro p hp
  simp only [langlandsRamifiedPrimes, Multiset.map_cons, Multiset.sup_cons, Finset.mem_union]
  exact Or.inr hp

private lemma unramified_of_cons {x : TwistedConstituent κ} {L : Multiset (TwistedConstituent κ)}
    {p : ℕ} (hunram : p ∉ langlandsRamifiedPrimes (x ::ₘ L)) :
    p ∉ CuspidalSatakeFamily.ramifiedPrimes x.cusp ∧ p ∉ langlandsRamifiedPrimes L :=
  ⟨fun hm => hunram (ramified_subset_langlands (Multiset.mem_cons_self x L) hm),
    fun hm => hunram (langlandsRamified_tail_subset x L hm)⟩

private lemma card_langlandsSatakeParams {L : Multiset (TwistedConstituent κ)} {p : ℕ}
    (hp : Nat.Prime p) (hunram : p ∉ langlandsRamifiedPrimes L) :
    (langlandsSatakeParams L p).card = langlandsIsobaricRank L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x L' ih =>
    rcases unramified_of_cons hunram with ⟨hx, hrest⟩
    rw [langlandsSatakeParams_cons, Multiset.card_add, langlandsIsobaricRank_cons, ih hrest]
    simp [twistedSatakeParams, scaleSatakeMultiset,
      CuspidalSatakeFamily.card_satakeParams x.cusp hp hx]

private lemma zero_notMem_langlandsSatakeParams {L : Multiset (TwistedConstituent κ)} {p : ℕ}
    (hp : Nat.Prime p) (hunram : p ∉ langlandsRamifiedPrimes L) :
    (0 : ℂ) ∉ langlandsSatakeParams L p := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x L' ih =>
    rcases unramified_of_cons hunram with ⟨hx, hrest⟩
    rw [langlandsSatakeParams_cons, Multiset.mem_add]
    rintro (h1 | h2)
    · rcases Multiset.mem_map.mp h1 with ⟨α, hα, hmul⟩
      rcases mul_eq_zero.mp hmul with hc0 | hα0
      · exact primeRealShift_ne_zero hp.pos x.shift hc0
      · exact CuspidalSatakeFamily.zero_notMem_satakeParams x.cusp hp hx (hα0 ▸ hα)
    · exact ih hrest h2

private lemma exists_unramified_prime (S : Finset ℕ) : ∃ p : ℕ, Nat.Prime p ∧ p ∉ S := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  refine ⟨p, hp, fun hmem => ?_⟩
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Equivalence of cofinite twisted Euler-polynomial and Satake equality outside $S$
(`\label{lem:twisted-euler-scaling-rank}`). -/
theorem cofiniteTwistedEulerPolyEq_iff_satakeEq {S : Finset ℕ}
    {L₁ L₂ : Multiset (TwistedConstituent κ)}
    (hS₁ : langlandsRamifiedPrimes L₁ ⊆ S) (hS₂ : langlandsRamifiedPrimes L₂ ⊆ S) :
    CofiniteTwistedEulerPolyEq S L₁ L₂ ↔ CofiniteTwistedSatakeEq S L₁ L₂ := by
  constructor
  · intro heul p hp hpS
    have h0₁ := zero_notMem_langlandsSatakeParams hp (fun hm => hpS (hS₁ hm))
    have h0₂ := zero_notMem_langlandsSatakeParams hp (fun hm => hpS (hS₂ hm))
    exact (satakeEulerPoly_eq_iff h0₁ h0₂).mp (heul p hp hpS)
  · exact fun hsat p hp hpS => by simp only [langlandsEulerPoly, hsat p hp hpS]

/-- Monotonicity of `CofiniteTwistedSatakeEq` in $S$ (`\label{lem:twisted-euler-scaling-rank}`). -/
theorem cofiniteTwistedSatakeEq_mono {S T : Finset ℕ}
    {L₁ L₂ : Multiset (TwistedConstituent κ)} (hST : S ⊆ T)
    (h : CofiniteTwistedSatakeEq S L₁ L₂) :
    CofiniteTwistedSatakeEq T L₁ L₂ :=
  fun p hp hpT => h p hp (fun hpS => hpT (hST hpS))

/-- Enlarging $S$ by ramified primes converts `CofiniteTwistedEulerPolyEq` into
`CofiniteTwistedSatakeEq` (`\label{lem:twisted-euler-scaling-rank}`). -/
theorem cofiniteTwistedSatakeEq_of_eulerPolyEq_enlarged {S : Finset ℕ}
    {L₁ L₂ : Multiset (TwistedConstituent κ)} (h : CofiniteTwistedEulerPolyEq S L₁ L₂) :
    CofiniteTwistedSatakeEq
      (S ∪ langlandsRamifiedPrimes L₁ ∪ langlandsRamifiedPrimes L₂) L₁ L₂ := by
  let S' := S ∪ langlandsRamifiedPrimes L₁ ∪ langlandsRamifiedPrimes L₂
  have hS₁ : langlandsRamifiedPrimes L₁ ⊆ S' := fun p hp => by simp [S', hp]
  have hS₂ : langlandsRamifiedPrimes L₂ ⊆ S' := fun p hp => by simp [S', hp]
  apply (cofiniteTwistedEulerPolyEq_iff_satakeEq hS₁ hS₂).mp
  exact fun p hp hpS' => h p hp (fun hpS => hpS' (by simp [S', hpS]))

/-- Total rank equality from cofinite twisted Satake agreement outside any finite set $S$
(`\label{lem:twisted-euler-scaling-rank}`). -/
theorem langlandsIsobaricRank_eq_of_cofiniteSatakeEq {S : Finset ℕ}
    {L₁ L₂ : Multiset (TwistedConstituent κ)} (h : CofiniteTwistedSatakeEq S L₁ L₂) :
    langlandsIsobaricRank L₁ = langlandsIsobaricRank L₂ := by
  let S' := S ∪ langlandsRamifiedPrimes L₁ ∪ langlandsRamifiedPrimes L₂
  rcases exists_unramified_prime S' with ⟨p, hp, hpS'⟩
  have hpS : p ∉ S := fun hm => hpS' (by simp [S', hm])
  have hp₁ : p ∉ langlandsRamifiedPrimes L₁ := fun hm => hpS' (by simp [S', hm])
  have hp₂ : p ∉ langlandsRamifiedPrimes L₂ := fun hm => hpS' (by simp [S', hm])
  rw [← card_langlandsSatakeParams hp hp₁, ← card_langlandsSatakeParams hp hp₂, h p hp hpS]

/-- Total rank equality from cofinite twisted Euler-polynomial agreement outside any finite set $S$
(`\label{lem:twisted-euler-scaling-rank}`). -/
theorem langlandsIsobaricRank_eq_of_cofiniteEulerPolyEq {S : Finset ℕ}
    {L₁ L₂ : Multiset (TwistedConstituent κ)} (h : CofiniteTwistedEulerPolyEq S L₁ L₂) :
    langlandsIsobaricRank L₁ = langlandsIsobaricRank L₂ :=
  langlandsIsobaricRank_eq_of_cofiniteSatakeEq (cofiniteTwistedSatakeEq_of_eulerPolyEq_enlarged h)

end TwistedSatake

/-! ### Shifted test partial Rankin–Selberg L-functions and rightmost filtration -/

section ShiftedTestPartialLDefs

variable {κ : Type*}

/-- Embedding of untwisted unitary isobaric sums at shift $t = 0$
(`\label{def:shifted-test-partial-l}`). -/
@[expose] def embedUnitary (P : Multiset κ) : Multiset (TwistedConstituent κ) :=
  P.map (fun π => ⟨π, 0⟩)

/-- Shifted test partial Rankin–Selberg $L$-function
$L^S_{\mathrm{test}}(s, L, \tau) = \prod_{(\pi, t) \in L} L^S(s - t, \pi \times \widetilde{\tau})$
(`\label{def:shifted-test-partial-l}`). -/
@[expose] noncomputable def shiftedTestPartialL (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (L : Multiset (TwistedConstituent κ)) (τ : κ) (s : ℂ) : ℂ :=
  (L.map fun x => partialL S x.cusp τ (s - (x.shift : ℂ))).prod

/-- Empty Langlands sum gives `shiftedTestPartialL` equal to $1$
(`\label{def:shifted-test-partial-l}`). -/
@[scoped simp] theorem shiftedTestPartialL_zero (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (τ : κ) (s : ℂ) :
    shiftedTestPartialL partialL S 0 τ s = 1 := by simp [shiftedTestPartialL]

/-- Cons rule for `shiftedTestPartialL` (`\label{def:shifted-test-partial-l}`). -/
@[scoped simp] theorem shiftedTestPartialL_cons (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (x : TwistedConstituent κ) (L : Multiset (TwistedConstituent κ))
    (τ : κ) (s : ℂ) :
    shiftedTestPartialL partialL S (x ::ₘ L) τ s =
      partialL S x.cusp τ (s - (x.shift : ℂ)) * shiftedTestPartialL partialL S L τ s := by
  rcases x with ⟨π, t⟩; simp [shiftedTestPartialL]

/-- Singleton rule for `shiftedTestPartialL` (`\label{def:shifted-test-partial-l}`). -/
@[scoped simp] theorem shiftedTestPartialL_singleton (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (x : TwistedConstituent κ) (τ : κ) (s : ℂ) :
    shiftedTestPartialL partialL S {x} τ s = partialL S x.cusp τ (s - (x.shift : ℂ)) := by
  rcases x with ⟨π, t⟩; simp [shiftedTestPartialL]

/-- Multiplicativity of `shiftedTestPartialL` (`\label{def:shifted-test-partial-l}`). -/
@[scoped simp] theorem shiftedTestPartialL_add (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (L₁ L₂ : Multiset (TwistedConstituent κ)) (τ : κ) (s : ℂ) :
    shiftedTestPartialL partialL S (L₁ + L₂) τ s =
      shiftedTestPartialL partialL S L₁ τ s * shiftedTestPartialL partialL S L₂ τ s := by
  simp [shiftedTestPartialL, Multiset.map_add, Multiset.prod_add]

/-- Restriction of `shiftedTestPartialL` along `embedUnitary` recovers `isobaricPartialL`
against $\{\tau\}$ (`\label{def:shifted-test-partial-l}`). -/
theorem shiftedTestPartialL_embedUnitary (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (P : Multiset κ) (τ : κ) (s : ℂ) :
    shiftedTestPartialL partialL S (embedUnitary P) τ s =
      isobaricPartialL partialL S P {τ} s := by
  simp [shiftedTestPartialL, embedUnitary, isobaricPartialL_singleton_right]

end ShiftedTestPartialLDefs

section FiltrationAndMainTheorem

variable {κ : Type*} [CuspidalSatakeFamily κ]

private lemma primeRealShift_mul_cpow_neg (p : Nat.Primes) (t : ℝ) (s : ℂ) :
    primeRealShift p t * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-(s - (t : ℂ))) := by
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  unfold primeRealShift
  rw [Complex.ofReal_cpow hp_nonneg t, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hp_ne]
  congr 1
  ring

/-- Convergent Euler product of `shiftedTestPartialL` on $\mathrm{Re}(s) > 1 + t_0$ when all shifts
in $L$ satisfy $t \le t_0$ (`\label{prop:shifted-euler-pole-filtration}`). -/
theorem hasProd_shiftedTestPartialL {partialL : Finset ℕ → κ → κ → ℂ → ℂ}
    (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L : Multiset (TwistedConstituent κ)} {τ : κ} {t₀ : ℝ} {s : ℂ}
    (hL : langlandsRamifiedPrimes L ⊆ S)
    (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S)
    (hle : ∀ x ∈ L, x.shift ≤ t₀) (hs : 1 + t₀ < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (langlandsSatakeParams L p)
          ((CuspidalSatakeFamily.satakeParams τ p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (shiftedTestPartialL partialL S L τ s) := by
  induction L using Multiset.induction_on with
  | empty =>
    simpa only [langlandsSatakeParams_zero, rankinSelbergDenom_zero_left, inv_one, ite_self,
      shiftedTestPartialL_zero] using (hasProd_one : HasProd (fun _ : Nat.Primes => (1 : ℂ)) 1)
  | @cons x L' ih =>
    rcases x with ⟨π, t⟩
    have hπ : CuspidalSatakeFamily.ramifiedPrimes π ⊆ S :=
      (ramified_subset_langlands (Multiset.mem_cons_self ⟨π, t⟩ L')).trans hL
    have hL' : langlandsRamifiedPrimes L' ⊆ S :=
      (langlandsRamified_tail_subset ⟨π, t⟩ L').trans hL
    have ht_le : t ≤ t₀ := hle ⟨π, t⟩ (Multiset.mem_cons_self ⟨π, t⟩ L')
    have hs_shift : 1 < (s - (t : ℂ)).re := by rw [Complex.sub_re, Complex.ofReal_re]; linarith
    have hmul := (hsys.left S π τ hπ hτ hs_shift).mul
      (ih hL' (fun y hy => hle y (Multiset.mem_cons_of_mem hy)))
    have hval : partialL S π τ (s - (t : ℂ)) * shiftedTestPartialL partialL S L' τ s =
        shiftedTestPartialL partialL S (⟨π, t⟩ ::ₘ L') τ s :=
      (shiftedTestPartialL_cons partialL S ⟨π, t⟩ L' τ s).symm
    rw [hval] at hmul
    refine hmul.congr_fun fun p => ?_
    by_cases hpS : (p : ℕ) ∈ S
    · simp [hpS]
    · simp only [hpS, ↓reduceIte, langlandsSatakeParams_cons, rankinSelbergDenom_add_left, mul_inv]
      congr 2
      have hscale :
          twistedSatakeParams ⟨π, t⟩ p =
            (CuspidalSatakeFamily.satakeParams π p).map (primeRealShift p t * ·) := rfl
      rw [hscale, rankinSelbergDenom_scale_left, primeRealShift_mul_cpow_neg]

/-- Cofinite twisted Satake equality outside $S$ forces equality of `shiftedTestPartialL` on
$\mathrm{Re}(s) > 1 + B$ via `HasProd.unique`
(`\label{prop:shifted-euler-pole-filtration}`). -/
theorem shiftedTestPartialL_eq_of_cofiniteTwistedSatakeEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)} {τ : κ} {B : ℝ} {s : ℂ}
    (hL₁ : langlandsRamifiedPrimes L₁ ⊆ S) (hL₂ : langlandsRamifiedPrimes L₂ ⊆ S)
    (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S)
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂)
    (hB₁ : ∀ x ∈ L₁, x.shift ≤ B) (hB₂ : ∀ x ∈ L₂, x.shift ≤ B)
    (hs : 1 + B < s.re) :
    shiftedTestPartialL partialL S L₁ τ s = shiftedTestPartialL partialL S L₂ τ s := by
  have hp₁ := hasProd_shiftedTestPartialL hsys hL₁ hτ hB₁ hs
  have hp₂ := hasProd_shiftedTestPartialL hsys hL₂ hτ hB₂ hs
  have hp₂' : HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (langlandsSatakeParams L₁ p)
          ((CuspidalSatakeFamily.satakeParams τ p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (shiftedTestPartialL partialL S L₂ τ s) := by
    refine hp₂.congr_fun fun p => ?_
    by_cases hpS : (p : ℕ) ∈ S
    · simp [hpS]
    · simp only [hpS, ↓reduceIte, hsat p p.prop hpS]
  exact hp₁.unique hp₂'

/-- Real pole order at $s = 1$ of $s \mapsto L^S_{\mathrm{test}}(s + t_0, L, \tau)$ equals the
slice multiplicity $\mathrm{mult}(\tau, L^{(t_0)})$ whenever all shifts in $L$ satisfy $t \le t_0$
(`\label{prop:shifted-euler-pole-filtration}`). -/
theorem hasRealPoleOrderAtOne_shiftedTestPartialL [DecidableEq κ]
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {t₀ : ℝ} (L : Multiset (TwistedConstituent κ)) (τ : κ)
    (hL : langlandsRamifiedPrimes L ⊆ S) (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S)
    (hle : ∀ x ∈ L, x.shift ≤ t₀) :
    HasRealPoleOrderAtOne (fun s : ℂ => shiftedTestPartialL partialL S L τ (s + (t₀ : ℂ)))
      ((toSliceFinsupp L t₀).count τ : ℤ) := by
  induction L using Multiset.induction_on with
  | empty =>
    have hfn : (fun s : ℂ => shiftedTestPartialL partialL S 0 τ (s + (t₀ : ℂ))) = fun _ => 1 :=
      funext fun s => shiftedTestPartialL_zero partialL S τ (s + (t₀ : ℂ))
    rw [hfn, toSliceFinsupp_zero, Finsupp.zero_apply, Multiset.count_zero, Nat.cast_zero]
    exact hasRealPoleOrderAtOne_one
  | @cons x L' ih =>
    rcases x with ⟨π, t⟩
    have hπ : CuspidalSatakeFamily.ramifiedPrimes π ⊆ S :=
      (ramified_subset_langlands (Multiset.mem_cons_self ⟨π, t⟩ L')).trans hL
    have hL' : langlandsRamifiedPrimes L' ⊆ S :=
      (langlandsRamified_tail_subset ⟨π, t⟩ L').trans hL
    have ht_le : t ≤ t₀ := hle ⟨π, t⟩ (Multiset.mem_cons_self ⟨π, t⟩ L')
    have ih_pole := ih hL' (fun y hy => hle y (Multiset.mem_cons_of_mem hy))
    have hfn :
        (fun s : ℂ => shiftedTestPartialL partialL S (⟨π, t⟩ ::ₘ L') τ (s + (t₀ : ℂ))) =
          fun s : ℂ =>
            partialL S π τ (s + (t₀ : ℂ) - (t : ℂ)) *
              shiftedTestPartialL partialL S L' τ (s + (t₀ : ℂ)) :=
      funext fun s => shiftedTestPartialL_cons partialL S ⟨π, t⟩ L' τ (s + (t₀ : ℂ))
    rw [hfn]
    rcases lt_or_eq_of_le ht_le with ht_lt | rfl
    · have hw_re : 1 < ((1 : ℂ) + (t₀ : ℂ) - (t : ℂ)).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith
      have hw_ne : (1 : ℂ) + (t₀ : ℂ) - (t : ℂ) ≠ 1 := fun h1 => by
        have := congrArg Complex.re h1; rw [Complex.one_re] at this; linarith
      have hreg := hsys.right.right S π τ hπ hτ hw_re.le (Or.inr hw_ne)
      have hhead :
          HasRealPoleOrderAtOne (fun s : ℂ => partialL S π τ (s + (t₀ : ℂ) - (t : ℂ))) 0 :=
        hasRealPoleOrderAtOne_zero_of_continuousAt
          (ContinuousAt.comp (x := (1 : ℂ)) hreg.left
            ((continuousAt_id.add continuousAt_const).sub continuousAt_const)) hreg.right
      have hcnt :
          ((toSliceFinsupp (⟨π, t⟩ ::ₘ L') t₀).count τ : ℤ) =
            0 + ((toSliceFinsupp L' t₀).count τ : ℤ) := by
        rw [toSliceFinsupp_cons]; dsimp only
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne ht_lt.ne', zero_add]
      rw [hcnt]; exact hhead.mul ih_pole
    · by_cases hπτ : π = τ
      · subst hπτ
        have hhead : HasRealPoleOrderAtOne (fun s : ℂ => partialL S π π (s + (t : ℂ) - (t : ℂ)))
            1 := by simpa only [add_sub_cancel_right] using hsys.right.left S π hπ
        have hcnt :
            ((toSliceFinsupp (⟨π, t⟩ ::ₘ L') t).count π : ℤ) =
              1 + ((toSliceFinsupp L' t).count π : ℤ) := by
          rw [toSliceFinsupp_cons]; dsimp only
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Multiset.count_add,
            Multiset.count_singleton_self, Nat.cast_add, Nat.cast_one]
        rw [hcnt]; exact hhead.mul ih_pole
      · have hreg := hsys.right.right S π τ (w := 1) hπ hτ (by norm_num) (Or.inl hπτ)
        have hhead :
            HasRealPoleOrderAtOne (fun s : ℂ => partialL S π τ (s + (t : ℂ) - (t : ℂ))) 0 := by
          simpa only [add_sub_cancel_right] using
            hasRealPoleOrderAtOne_zero_of_continuousAt hreg.left hreg.right
        have hcnt :
            ((toSliceFinsupp (⟨π, t⟩ ::ₘ L') t).count τ : ℤ) =
              0 + ((toSliceFinsupp L' t).count τ : ℤ) := by
          rw [toSliceFinsupp_cons]; dsimp only
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Multiset.count_add,
            Multiset.count_singleton, Ne.symm hπτ, ↓reduceIte, zero_add]
        rw [hcnt]; exact hhead.mul ih_pole

/-- When every constituent of $L$ has real shift strictly below $t_0$, the real pole order of
$s \mapsto L^S_{\mathrm{test}}(s + t_0, L, \tau)$ at $s = 1$ vanishes
(`\label{prop:shifted-euler-pole-filtration}`). -/
theorem hasRealPoleOrderAtOne_shiftedTestPartialL_zero_of_forall_lt
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {t₀ : ℝ} (L : Multiset (TwistedConstituent κ)) (τ : κ)
    (hL : langlandsRamifiedPrimes L ⊆ S) (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S)
    (hlt : ∀ x ∈ L, x.shift < t₀) :
    HasRealPoleOrderAtOne (fun s : ℂ => shiftedTestPartialL partialL S L τ (s + (t₀ : ℂ))) 0 := by
  classical
  have hp := hasRealPoleOrderAtOne_shiftedTestPartialL hsys L τ hL hτ (fun x hx => (hlt x hx).le)
  have hnot : t₀ ∉ realshiftSupport L := by
    rw [mem_realshiftSupport_iff]; rintro ⟨π, hmem⟩; exact (hlt ⟨π, t₀⟩ hmem).ne rfl
  have hzero : toSliceFinsupp L t₀ = 0 := Finsupp.notMem_support_iff.mp hnot
  simpa only [hzero, Multiset.count_zero, Nat.cast_zero] using hp

/-- Evaluating `hasRealPoleOrderAtOne_shiftedTestPartialL` at $t_{\max}(L)$ extracts the exact
constituent multiplicity in $L^{(t_{\max}(L))}$
(`\label{prop:shifted-euler-pole-filtration}`). -/
theorem hasRealPoleOrderAtOne_shiftedTestPartialL_at_maxRealshift [DecidableEq κ]
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L : Multiset (TwistedConstituent κ)} (hL_ne : L ≠ 0) (τ : κ)
    (hL : langlandsRamifiedPrimes L ⊆ S) (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S) :
    HasRealPoleOrderAtOne
      (fun s : ℂ => shiftedTestPartialL partialL S L τ (s + (maxRealshift L hL_ne : ℂ)))
      ((topUnitarySlice L hL_ne).count τ : ℤ) :=
  hasRealPoleOrderAtOne_shiftedTestPartialL hsys L τ hL hτ
    (fun _ hx => le_maxRealshift_of_mem hL_ne hx)

private lemma shiftedTestPartialL_eq_on_Ioi_of_cofinite
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)} (h₁ : L₁ ≠ 0)
    (τ : κ) (hsat : CofiniteTwistedSatakeEq S L₁ L₂)
    (hB₂ : ∀ x ∈ L₂, x.shift ≤ maxRealshift L₁ h₁) :
    let S' := S ∪ langlandsRamifiedPrimes L₁ ∪ langlandsRamifiedPrimes L₂ ∪
      CuspidalSatakeFamily.ramifiedPrimes τ
    ∀ σ : ℝ, 1 < σ →
      shiftedTestPartialL partialL S' L₁ τ ((σ : ℂ) + (maxRealshift L₁ h₁ : ℂ)) =
        shiftedTestPartialL partialL S' L₂ τ ((σ : ℂ) + (maxRealshift L₁ h₁ : ℂ)) := by
  intro S' σ hσ
  have hS : S ⊆ S' := fun p hp => by simp [S', hp]
  have hr₁ : langlandsRamifiedPrimes L₁ ⊆ S' := fun p hp => by simp [S', hp]
  have hr₂ : langlandsRamifiedPrimes L₂ ⊆ S' := fun p hp => by simp [S', hp]
  have hrτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S' := fun p hp => by simp [S', hp]
  have hre : 1 + maxRealshift L₁ h₁ < ((σ : ℂ) + (maxRealshift L₁ h₁ : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; linarith
  exact shiftedTestPartialL_eq_of_cofiniteTwistedSatakeEq hsys hr₁ hr₂ hrτ
    (cofiniteTwistedSatakeEq_mono hS hsat) (fun _ hx => le_maxRealshift_of_mem h₁ hx) hB₂ hre

private lemma maxRealshift_le_of_cofiniteTwistedSatakeEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂) :
    maxRealshift L₁ h₁ ≤ maxRealshift L₂ h₂ := by
  classical
  by_contra hnot
  have hgt : maxRealshift L₂ h₂ < maxRealshift L₁ h₁ := lt_of_not_ge hnot
  rcases Multiset.exists_mem_of_ne_zero (topUnitarySlice_ne_zero L₁ h₁) with ⟨τ, hτ_mem⟩
  let S' := S ∪ langlandsRamifiedPrimes L₁ ∪ langlandsRamifiedPrimes L₂ ∪
    CuspidalSatakeFamily.ramifiedPrimes τ
  have hr₁ : langlandsRamifiedPrimes L₁ ⊆ S' := fun p hp => by simp [S', hp]
  have hr₂ : langlandsRamifiedPrimes L₂ ⊆ S' := fun p hp => by simp [S', hp]
  have hrτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S' := fun p hp => by simp [S', hp]
  have hB₂ : ∀ x ∈ L₂, x.shift ≤ maxRealshift L₁ h₁ :=
    fun _ hx => (lt_of_le_of_lt (le_maxRealshift_of_mem h₂ hx) hgt).le
  have hord := HasRealPoleOrderAtOne.unique_of_eq_on_Ioi
    (shiftedTestPartialL_eq_on_Ioi_of_cofinite hsys h₁ τ hsat hB₂)
    (hasRealPoleOrderAtOne_shiftedTestPartialL_at_maxRealshift hsys h₁ τ hr₁ hrτ)
    (hasRealPoleOrderAtOne_shiftedTestPartialL_zero_of_forall_lt hsys L₂ τ hr₂ hrτ
      (fun _ hx => lt_of_le_of_lt (le_maxRealshift_of_mem h₂ hx) hgt))
  have hpos : 1 ≤ (topUnitarySlice L₁ h₁).count τ :=
    Nat.succ_le_of_lt (Multiset.count_pos.mpr hτ_mem)
  omega

/-- Rightmost real-exponent equality: non-empty Langlands isobaric sums agreeing on cofinite
primes outside $S$ have identical maximum real shift $t_{\max}(L_1) = t_{\max}(L_2)$
(`\label{prop:shifted-euler-pole-filtration}`). -/
theorem maxRealshift_eq_of_cofiniteTwistedSatakeEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂) :
    maxRealshift L₁ h₁ = maxRealshift L₂ h₂ :=
  le_antisymm (maxRealshift_le_of_cofiniteTwistedSatakeEq hsys h₁ h₂ hsat)
    (maxRealshift_le_of_cofiniteTwistedSatakeEq hsys h₂ h₁
      (fun p hp hpS => (hsat p hp hpS).symm))

/-- Top unitary cuspidal slice equality: cofinite twisted Satake agreement forces exact multiset
equality $L_1^{(t_{\max})} = L_2^{(t_{\max})}$ across arbitrary rank partitions
(`\label{prop:shifted-euler-pole-filtration}`). -/
theorem topUnitarySlice_eq_of_cofiniteTwistedSatakeEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂) :
    topUnitarySlice L₁ h₁ = topUnitarySlice L₂ h₂ := by
  classical
  have htmax := maxRealshift_eq_of_cofiniteTwistedSatakeEq hsys h₁ h₂ hsat
  ext τ
  let S' := S ∪ langlandsRamifiedPrimes L₁ ∪ langlandsRamifiedPrimes L₂ ∪
    CuspidalSatakeFamily.ramifiedPrimes τ
  have hr₁ : langlandsRamifiedPrimes L₁ ⊆ S' := fun p hp => by simp [S', hp]
  have hr₂ : langlandsRamifiedPrimes L₂ ⊆ S' := fun p hp => by simp [S', hp]
  have hrτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S' := fun p hp => by simp [S', hp]
  have heq_on := shiftedTestPartialL_eq_on_Ioi_of_cofinite hsys h₁ τ hsat
    (fun _ hx => htmax ▸ le_maxRealshift_of_mem h₂ hx)
  have hp₁ := hasRealPoleOrderAtOne_shiftedTestPartialL_at_maxRealshift hsys h₁ τ hr₁ hrτ
  have hp₂ := hasRealPoleOrderAtOne_shiftedTestPartialL_at_maxRealshift hsys h₂ τ hr₂ hrτ
  rw [← htmax] at hp₂
  exact Int.ofNat.inj (HasRealPoleOrderAtOne.unique_of_eq_on_Ioi heq_on hp₁ hp₂)

/-- Canceling the matched top real-shift slice preserves cofinite twisted Satake agreement outside
$S$ (`\label{thm:langlands-isobaric-smo}`). -/
theorem cofiniteTwistedSatakeEq_eraseTopSlice
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂) :
    CofiniteTwistedSatakeEq S (eraseTopSlice L₁ h₁) (eraseTopSlice L₂ h₂) := by
  have htmax := maxRealshift_eq_of_cofiniteTwistedSatakeEq hsys h₁ h₂ hsat
  have htop := topUnitarySlice_eq_of_cofiniteTwistedSatakeEq hsys h₁ h₂ hsat
  intro p hp hpS
  have heq := hsat p hp hpS
  rw [← ofSliceFinsupp_single_add_erase L₁ h₁, ← ofSliceFinsupp_single_add_erase L₂ h₂,
    langlandsSatakeParams_add, langlandsSatakeParams_add, htmax, htop] at heq
  exact add_left_cancel heq

private lemma langlands_support_induction_aux
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL) :
    ∀ (N : ℕ) {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)},
      (realshiftSupport L₁).card + (realshiftSupport L₂).card = N →
      CofiniteTwistedSatakeEq S L₁ L₂ → L₁ = L₂ := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S L₁ L₂ hcard hsat
    by_cases h₁ : L₁ = 0
    · subst h₁
      have hrk : langlandsIsobaricRank L₂ = 0 := by
        simpa [langlandsIsobaricRank_zero] using
          (langlandsIsobaricRank_eq_of_cofiniteSatakeEq hsat).symm
      exact ((langlandsIsobaricRank_eq_zero_iff L₂).mp hrk).symm
    · by_cases h₂ : L₂ = 0
      · subst h₂
        have hrk : langlandsIsobaricRank L₁ = 0 := by
          simpa [langlandsIsobaricRank_zero] using langlandsIsobaricRank_eq_of_cofiniteSatakeEq hsat
        exact (langlandsIsobaricRank_eq_zero_iff L₁).mp hrk
      · have htmax := maxRealshift_eq_of_cofiniteTwistedSatakeEq hsys h₁ h₂ hsat
        have htop := topUnitarySlice_eq_of_cofiniteTwistedSatakeEq hsys h₁ h₂ hsat
        have hc₁ := card_realshiftSupport_eraseTopSlice L₁ h₁
        have hc₂ := card_realshiftSupport_eraseTopSlice L₂ h₂
        have hlt : (realshiftSupport (eraseTopSlice L₁ h₁)).card +
            (realshiftSupport (eraseTopSlice L₂ h₂)).card < N := by omega
        have heq_rem := ih _ hlt rfl (cofiniteTwistedSatakeEq_eraseTopSlice hsys h₁ h₂ hsat)
        rw [← ofSliceFinsupp_single_add_erase L₁ h₁, ← ofSliceFinsupp_single_add_erase L₂ h₂,
          htmax, htop, heq_rem]

/-- **Full Langlands Isobaric Strong Multiplicity One**: cofinite Satake multiset agreement
outside any finite bad prime set $S$ uniquely determines every twisted cuspidal constituent with
multiplicity across arbitrary ranks and partitions (`\label{thm:langlands-isobaric-smo}`). -/
theorem langlandsIsobaricSum_eq_of_cofinite_satake_eq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)}
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂) : L₁ = L₂ :=
  langlands_support_induction_aux hsys
    ((realshiftSupport L₁).card + (realshiftSupport L₂).card) rfl hsat

/-- Full Langlands Isobaric Strong Multiplicity One from cofinite local Euler-polynomial equality
$P_p(L_1, X) = P_p(L_2, X)$ outside any finite prime set $S$
(`\label{thm:langlands-isobaric-smo}`). -/
theorem langlandsIsobaricSum_eq_of_cofiniteEulerPolyEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)}
    (heul : CofiniteTwistedEulerPolyEq S L₁ L₂) : L₁ = L₂ :=
  langlandsIsobaricSum_eq_of_cofinite_satake_eq hsys
    (cofiniteTwistedSatakeEq_of_eulerPolyEq_enlarged heul)

/-- Cofinite Satake agreement uniquely recovers the `Finset ℝ` real-shift support, the
summand-weighted real-shift multiset, and every real-shift unitary slice
(`\label{thm:langlands-isobaric-smo}`). -/
theorem realshiftSupport_eq_of_cofinite_satake_eq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {L₁ L₂ : Multiset (TwistedConstituent κ)}
    (hsat : CofiniteTwistedSatakeEq S L₁ L₂) :
    realshiftSupport L₁ = realshiftSupport L₂ ∧
      realshiftMultiset L₁ = realshiftMultiset L₂ ∧
      toSliceFinsupp L₁ = toSliceFinsupp L₂ := by
  have heq : L₁ = L₂ := langlandsIsobaricSum_eq_of_cofinite_satake_eq hsys hsat
  subst heq
  exact ⟨rfl, rfl, rfl⟩

end FiltrationAndMainTheorem

/-! ### Single-prime spectral-radius recovery and strip-gap separation -/

/-- Ramanujan temperedness at a prime $p$: every unramified Satake parameter has unit modulus
$|\alpha| = 1$ (`\label{prop:single-prime-spectral-radius}`). -/
@[expose] def IsTemperedAtPrime (κ : Type*) [CuspidalSatakeFamily κ] (p : ℕ) : Prop :=
  ∀ (π : κ), p ∉ CuspidalSatakeFamily.ramifiedPrimes π →
    ∀ α ∈ CuspidalSatakeFamily.satakeParams π p, ‖α‖ = 1

/-- Jacquet–Shalika unitary strip bound $p^{-\theta} \le |\alpha| \le p^\theta$ at prime $p$
(`\label{prop:single-prime-spectral-radius}`). -/
@[expose] def IsStripBoundedAtPrime (κ : Type*) [CuspidalSatakeFamily κ] (p : ℕ) (θ : ℝ) :
    Prop :=
  ∀ (π : κ), p ∉ CuspidalSatakeFamily.ramifiedPrimes π →
    ∀ α ∈ CuspidalSatakeFamily.satakeParams π p,
      (p : ℝ) ^ (-θ) ≤ ‖α‖ ∧ ‖α‖ ≤ (p : ℝ) ^ θ

section SpectralRadius

variable {κ : Type*} [CuspidalSatakeFamily κ]

private lemma prime_rpow_inj {p : ℕ} (hp : Nat.Prime p) {t₁ t₂ : ℝ} :
    (p : ℝ) ^ t₁ = (p : ℝ) ^ t₂ ↔ t₁ = t₂ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  constructor
  · intro heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (Real.rpow_lt_rpow_of_exponent_lt hp1 hlt).ne
    · rfl
    · exact absurd heq.symm (Real.rpow_lt_rpow_of_exponent_lt hp1 hgt).ne
  · intro h; rw [h]

/-- Under Ramanujan temperedness at prime $p$, equal moduli of twisted Satake parameters force
equal real shifts $t_1 = t_2$ (`\label{prop:single-prime-spectral-radius}`). -/
theorem tempered_shift_eq_of_norm_eq {p : ℕ} (hp : Nat.Prime p)
    (htemp : IsTemperedAtPrime κ p) {x₁ x₂ : TwistedConstituent κ}
    (hun₁ : p ∉ CuspidalSatakeFamily.ramifiedPrimes x₁.cusp)
    (hun₂ : p ∉ CuspidalSatakeFamily.ramifiedPrimes x₂.cusp)
    {β₁ β₂ : ℂ} (hβ₁ : β₁ ∈ twistedSatakeParams x₁ p) (hβ₂ : β₂ ∈ twistedSatakeParams x₂ p)
    (hnorm : ‖β₁‖ = ‖β₂‖) :
    x₁.shift = x₂.shift := by
  rcases Multiset.mem_map.mp hβ₁ with ⟨α₁, hα₁, rfl⟩
  rcases Multiset.mem_map.mp hβ₂ with ⟨α₂, hα₂, rfl⟩
  rw [norm_mul, norm_primeRealShift hp.pos, htemp x₁.cusp hun₁ α₁ hα₁, mul_one] at hnorm
  rw [norm_mul, norm_primeRealShift hp.pos, htemp x₂.cusp hun₂ α₂ hα₂, mul_one] at hnorm
  exact (prime_rpow_inj hp).mp hnorm

private lemma map_norm_langlandsSatake_tempered {p : ℕ} (hp : Nat.Prime p)
    (htemp : IsTemperedAtPrime κ p) {L : Multiset (TwistedConstituent κ)}
    (hunram : p ∉ langlandsRamifiedPrimes L) :
    (langlandsSatakeParams L p).map norm =
      (rankWeightedRealshifts L).map (fun t => (p : ℝ) ^ t) := by
  induction L using Multiset.induction_on with
  | empty => simp [rankWeightedRealshifts]
  | @cons x L' ih =>
    rcases unramified_of_cons hunram with ⟨hx, hrest⟩
    have hrw_cons : rankWeightedRealshifts (x ::ₘ L') =
        Multiset.replicate (CuspidalSatakeFamily.rank x.cusp) x.shift +
          rankWeightedRealshifts L' := by simp [rankWeightedRealshifts]
    rw [langlandsSatakeParams_cons, Multiset.map_add, ih hrest, hrw_cons, Multiset.map_add,
      Multiset.map_replicate]
    congr 1
    have hcard := CuspidalSatakeFamily.card_satakeParams x.cusp hp hx
    have hall : ∀ z ∈ (twistedSatakeParams x p).map norm, z = (p : ℝ) ^ x.shift := by
      intro z hz
      rcases Multiset.mem_map.mp hz with ⟨β, hβ, rfl⟩
      rcases Multiset.mem_map.mp hβ with ⟨α, hα, rfl⟩
      rw [norm_mul, norm_primeRealShift hp.pos, htemp x.cusp hx α hα, mul_one]
    have hlen : ((twistedSatakeParams x p).map norm).card = CuspidalSatakeFamily.rank x.cusp := by
      simp [twistedSatakeParams, scaleSatakeMultiset, hcard]
    rw [← hlen]
    exact Multiset.eq_replicate_card.mpr hall

private lemma mem_rankWeightedRealshifts_iff (L : Multiset (TwistedConstituent κ)) (t : ℝ) :
    t ∈ rankWeightedRealshifts L ↔ t ∈ realshiftSupport L := by
  rw [mem_realshiftSupport_iff]; unfold rankWeightedRealshifts; rw [Multiset.mem_bind]
  constructor
  · rintro ⟨x, hx, ht⟩
    have heq : t = x.shift := Multiset.eq_of_mem_replicate ht
    subst heq; exact ⟨x.cusp, hx⟩
  · rintro ⟨π, hmem⟩
    exact ⟨⟨π, t⟩, hmem, Multiset.mem_replicate.mpr ⟨(CuspidalSatakeFamily.rank_pos π).ne', rfl⟩⟩

/-- Single-prime recovery of rank-weighted real shifts for Ramanujan-tempered families
(`\label{prop:single-prime-spectral-radius}`). -/
theorem tempered_rankWeightedRealshifts_eq_at_single_prime {p : ℕ} (hp : Nat.Prime p)
    (htemp : IsTemperedAtPrime κ p) {L₁ L₂ : Multiset (TwistedConstituent κ)}
    (hun₁ : p ∉ langlandsRamifiedPrimes L₁) (hun₂ : p ∉ langlandsRamifiedPrimes L₂)
    (hsat_p : langlandsSatakeParams L₁ p = langlandsSatakeParams L₂ p) :
    rankWeightedRealshifts L₁ = rankWeightedRealshifts L₂ := by
  have hmap : (rankWeightedRealshifts L₁).map (fun t => (p : ℝ) ^ t) =
      (rankWeightedRealshifts L₂).map (fun t => (p : ℝ) ^ t) := by
    rw [← map_norm_langlandsSatake_tempered hp htemp hun₁,
      ← map_norm_langlandsSatake_tempered hp htemp hun₂, hsat_p]
  exact Multiset.map_injective (fun _ _ h => (prime_rpow_inj hp).mp h) hmap

/-- Single-prime recovery of `realshiftSupport` for Ramanujan-tempered families
(`\label{prop:single-prime-spectral-radius}`). -/
theorem tempered_realshiftSupport_eq_at_single_prime {p : ℕ} (hp : Nat.Prime p)
    (htemp : IsTemperedAtPrime κ p) {L₁ L₂ : Multiset (TwistedConstituent κ)}
    (hun₁ : p ∉ langlandsRamifiedPrimes L₁) (hun₂ : p ∉ langlandsRamifiedPrimes L₂)
    (hsat_p : langlandsSatakeParams L₁ p = langlandsSatakeParams L₂ p) :
    realshiftSupport L₁ = realshiftSupport L₂ := by
  have hrw := tempered_rankWeightedRealshifts_eq_at_single_prime hp htemp hun₁ hun₂ hsat_p
  ext t
  rw [← mem_rankWeightedRealshifts_iff, ← mem_rankWeightedRealshifts_iff, hrw]

/-- Strict Satake modulus separation across real shifts separated by $> 2\theta$ under
Jacquet–Shalika strip bounds (`\label{prop:single-prime-spectral-radius}`). -/
theorem strip_twisted_norm_disjoint_of_gap {p : ℕ} (hp : Nat.Prime p) {θ : ℝ}
    (hstrip : IsStripBoundedAtPrime κ p θ) {x₁ x₂ : TwistedConstituent κ}
    (hun₁ : p ∉ CuspidalSatakeFamily.ramifiedPrimes x₁.cusp)
    (hun₂ : p ∉ CuspidalSatakeFamily.ramifiedPrimes x₂.cusp)
    (hgap : x₁.shift + 2 * θ < x₂.shift)
    {β₁ β₂ : ℂ} (hβ₁ : β₁ ∈ twistedSatakeParams x₁ p) (hβ₂ : β₂ ∈ twistedSatakeParams x₂ p) :
    ‖β₁‖ < ‖β₂‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rcases Multiset.mem_map.mp hβ₁ with ⟨α₁, hα₁, rfl⟩
  rcases Multiset.mem_map.mp hβ₂ with ⟨α₂, hα₂, rfl⟩
  have hb₁ := (hstrip x₁.cusp hun₁ α₁ hα₁).right
  have hb₂ := (hstrip x₂.cusp hun₂ α₂ hα₂).left
  have hle₁ : ‖primeRealShift p x₁.shift * α₁‖ ≤ (p : ℝ) ^ (x₁.shift + θ) := by
    rw [norm_mul, norm_primeRealShift hp.pos, Real.rpow_add hp_pos]
    exact mul_le_mul_of_nonneg_left hb₁ (Real.rpow_pos_of_pos hp_pos x₁.shift).le
  have hle₂ : (p : ℝ) ^ (x₂.shift - θ) ≤ ‖primeRealShift p x₂.shift * α₂‖ := by
    rw [norm_mul, norm_primeRealShift hp.pos, sub_eq_add_neg, Real.rpow_add hp_pos]
    exact mul_le_mul_of_nonneg_left hb₂ (Real.rpow_pos_of_pos hp_pos x₂.shift).le
  have hmid : (p : ℝ) ^ (x₁.shift + θ) < (p : ℝ) ^ (x₂.shift - θ) :=
    Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  exact lt_of_le_of_lt hle₁ (lt_of_lt_of_le hmid hle₂)

end SpectralRadius

/-! ### Dirichlet-character non-vacuity and sharpness counterexamples -/

section DirichletWitnessAndSharpness

private local instance instCuspidalSatakeFamilyDirichlet (N : ℕ) [NeZero N] :
    CuspidalSatakeFamily (DirichletCharacter ℂ N) where
  rank _ := 1
  rank_pos _ := Nat.one_pos
  ramifiedPrimes _ := N.primeFactors
  satakeParams χ p := {χ (p : ZMod N)}
  card_satakeParams _ _ _ := by simp
  zero_notMem_satakeParams χ {p} hp hmem := by
    have hndvd : ¬ p ∣ N := fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne N⟩)
    rcases (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hndvd) with ⟨u, hu⟩
    have hnorm : ‖χ (p : ZMod N)‖ = 1 := by
      simpa only [← hu] using DirichletCharacter.unit_norm_eq_one χ u
    intro hzero
    rw [Multiset.mem_singleton] at hzero; rw [← hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm

private noncomputable def dirichletPartialL (N : ℕ) [NeZero N] (S : Finset ℕ)
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) (p : ZMod N) * (p : ℂ) ^ (-s))) *
    DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s

private lemma dirichlet_euler_factor_ne_zero {N : ℕ} (ψ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : Nat.Prime p) {w : ℂ} (hw : 1 ≤ w.re) :
    1 - ψ (p : ZMod N) * (p : ℂ) ^ (-w) ≠ 0 := by
  have h1 : ‖ψ (p : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ (p : ZMod N)
  have h2 : ‖(p : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (neg_le_neg hw)).trans
      ((Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)
        (by norm_num)).trans (by norm_num))
  have hnorm : ‖ψ (p : ZMod N) * (p : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg (ψ (p : ZMod N)), norm_nonneg ((p : ℂ) ^ (-w))]
  intro hzero
  have heq : ψ (p : ZMod N) * (p : ℂ) ^ (-w) = 1 := (sub_eq_zero.mp hzero).symm
  rw [heq, norm_one] at hnorm; norm_num at hnorm

private lemma dirichlet_conj_eq_inv_of_prime_notMem {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : Nat.Prime p) (hpN : p ∉ N.primeFactors) :
    starRingEnd ℂ (χ (p : ZMod N)) = χ⁻¹ (p : ZMod N) := by
  have hndvd : ¬ p ∣ N := fun hd => hpN (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne N⟩)
  rcases (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hndvd) with ⟨u, hu⟩
  have hnorm : ‖χ (p : ZMod N)‖ = 1 := by
    simpa only [← hu] using DirichletCharacter.unit_norm_eq_one χ u
  have hsq : χ (p : ZMod N) * starRingEnd ℂ (χ (p : ZMod N)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hinv : χ⁻¹ (p : ZMod N) = (χ (p : ZMod N))⁻¹ := by
    rw [← hu, MulChar.inv_apply, Ring.inverse_unit, ← MulChar.coe_toUnitHom, map_inv,
      Units.val_inv_eq_inv_val, MulChar.coe_toUnitHom]
  have hne : χ (p : ZMod N) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  rw [hinv]; exact mul_left_cancel₀ hne (hsq.trans (mul_inv_cancel₀ hne).symm)

private lemma dirichlet_euler_hasProd (N : ℕ) [NeZero N] (S : Finset ℕ)
    (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hS : N.primeFactors ⊆ S) (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom (CuspidalSatakeFamily.satakeParams χ₁ p)
          ((CuspidalSatakeFamily.satakeParams χ₂ p).map (starRingEnd ℂ)) ((p : ℂ) ^ (-s)))⁻¹)
      (dirichletPartialL N S χ₁ χ₂ s) := by
  let ψ := χ₁ * χ₂⁻¹
  have hL := DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ hs] at hL
  let g : Nat.Primes → ℂ := fun p =>
    if (p : ℕ) ∈ S then 1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s) else 1
  let SP : Finset Nat.Primes := (S.filter Nat.Prime).subtype (fun p => Nat.Prime p)
  have hg : HasProd g (∏ p ∈ SP, g p) := by
    have hf := Finset.hasProd SP g; rw [hasProd_subtype_iff_mulIndicator] at hf
    refine hf.congr_fun fun p => ?_
    by_cases hpSP : p ∈ SP
    · simp [hpSP]
    · have hpS : (p : ℕ) ∉ S :=
        fun hm => hpSP (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hm, p.prop⟩))
      simp [hpSP, g, hpS]
  have hprod_eq : ∏ p ∈ SP, g p =
      ∏ p ∈ S.filter Nat.Prime, (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s)) :=
    (Finset.prod_congr rfl fun _ hp => by
      simp [g, (Finset.mem_filter.mp (Finset.mem_subtype.mp hp)).left]).trans
      (Finset.prod_bij (fun p _ => (p : ℕ)) (fun _ hp => Finset.mem_subtype.mp hp)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun n hn => ⟨⟨n, (Finset.mem_filter.mp hn).right⟩, Finset.mem_subtype.mpr hn, rfl⟩)
        (fun _ _ => rfl))
  rw [hprod_eq] at hg
  have hmul := hg.mul hL; change HasProd _ (dirichletPartialL N S χ₁ χ₂ s) at hmul
  refine hmul.congr_fun fun p => ?_
  by_cases hpS : (p : ℕ) ∈ S
  · simp [g, hpS, mul_inv_cancel₀ (dirichlet_euler_factor_ne_zero ψ p.prop hs.le)]
  · have hconj := dirichlet_conj_eq_inv_of_prime_notMem χ₂ p.prop (fun hm => hpS (hS hm))
    have hdenom :
        rankinSelbergDenom (CuspidalSatakeFamily.satakeParams χ₁ p)
          ((CuspidalSatakeFamily.satakeParams χ₂ p).map (starRingEnd ℂ)) ((p : ℂ) ^ (-s)) =
        1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s) := by
      change rankinSelbergDenom {χ₁ (p : ZMod N)}
        (({χ₂ (p : ZMod N)} : Multiset ℂ).map (starRingEnd ℂ)) ((p : ℂ) ^ (-s)) = _
      rw [Multiset.map_singleton, hconj, rankinSelbergDenom_singleton_left, Multiset.map_singleton,
        Multiset.prod_singleton, ← MulChar.mul_apply]
    simp [g, hpS, hdenom]

private lemma continuousAt_dirichlet_prefactor {N : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≠ 0) (ψ : DirichletCharacter ℂ N) (w : ℂ) :
    ContinuousAt (fun z : ℂ => ∏ p ∈ S, (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-z))) w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) w)
  | @insert p S' hpS ih =>
    have hfn : (fun z : ℂ => ∏ q ∈ insert p S', (1 - ψ (q : ZMod N) * (q : ℂ) ^ (-z))) =
        fun z : ℂ => (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-z)) *
          ∏ q ∈ S', (1 - ψ (q : ZMod N) * (q : ℂ) ^ (-z)) := funext fun z => Finset.prod_insert hpS
    rw [hfn]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S'))
    exact (continuousAt_const.sub (continuousAt_const.mul
      (ContinuousAt.const_cpow continuousAt_neg (Or.inl hp0)))).mul
      (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))

private lemma tendsto_ofReal_nhdsWithin_Ioi_one_ne :
    Filter.Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun σ hσ =>
        Set.mem_compl_singleton_iff.mpr (by exact_mod_cast (hσ : (1 : ℝ) < σ).ne')⟩

private lemma tendsto_ofReal_continuousAt_Ioi {f : ℂ → ℂ} (hc : ContinuousAt f 1) :
    Filter.Tendsto (fun σ : ℝ => f (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (f 1)) :=
  (hc.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

private lemma isRankinSelbergCuspidalSystem_dirichlet (N : ℕ) [NeZero N] :
    IsRankinSelbergCuspidalSystem (DirichletCharacter ℂ N) (dirichletPartialL N) := by
  refine ⟨fun S χ₁ χ₂ s h₁ _ hs => dirichlet_euler_hasProd N S χ₁ χ₂ h₁ hs, ?_, ?_⟩
  · intro S χ _
    have hfn : dirichletPartialL N S χ χ = fun s : ℂ =>
        (∏ p ∈ S.filter Nat.Prime,
          (1 - (1 : DirichletCharacter ℂ N) (p : ZMod N) * (p : ℂ) ^ (-s))) *
          DirichletCharacter.LFunctionTrivChar N s :=
      funext fun s => by simp [dirichletPartialL, DirichletCharacter.LFunctionTrivChar]
    rw [hfn]
    let pre : ℂ → ℂ := fun s =>
      ∏ p ∈ S.filter Nat.Prime, (1 - (1 : DirichletCharacter ℂ N) (p : ZMod N) * (p : ℂ) ^ (-s))
    have hpre_cont : ContinuousAt pre 1 := continuousAt_dirichlet_prefactor (S.filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).right.ne_zero) (1 : DirichletCharacter ℂ N) 1
    have hpre_ne : pre 1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
      dirichlet_euler_factor_ne_zero (1 : DirichletCharacter ℂ N)
        (Finset.mem_filter.mp hp).right le_rfl
    have hres_ne : ∏ p ∈ N.primeFactors, (1 - ((p : ℂ)⁻¹)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp h0 =>
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one : (p : ℂ) ≠ 1)
          (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
    have hLres : Filter.Tendsto
        (fun σ : ℝ => ((σ : ℂ) - 1) ^ (1 : ℤ) * DirichletCharacter.LFunctionTrivChar N (σ : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹))) :=
      ((DirichletCharacter.LFunctionTrivChar_residue_one (N := N)).comp
        tendsto_ofReal_nhdsWithin_Ioi_one_ne).congr
        fun σ => by simp only [Function.comp_apply, zpow_one]
    refine ⟨pre 1 * ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹), mul_ne_zero hpre_ne hres_ne, ?_⟩
    exact ((tendsto_ofReal_continuousAt_Ioi hpre_cont).mul hLres).congr'
      (eventually_nhdsWithin_of_forall fun σ _ => by dsimp only; ring)
  · intro S χ₁ χ₂ w _ _ hw hne
    have hpsi : w ≠ 1 ∨ χ₁ * χ₂⁻¹ ≠ 1 :=
      hne.elim (fun hχ => Or.inr fun hm => hχ (mul_inv_eq_one.mp hm)) Or.inl
    have hpre_ne :
        (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) (p : ZMod N) * (p : ℂ) ^ (-w))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        dirichlet_euler_factor_ne_zero (χ₁ * χ₂⁻¹) (Finset.mem_filter.mp hp).right hw
    exact ⟨(continuousAt_dirichlet_prefactor (S.filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp hp).right.ne_zero) (χ₁ * χ₂⁻¹) w).mul
      (DirichletCharacter.differentiableAt_LFunction (χ₁ * χ₂⁻¹) w hpsi).continuousAt,
      mul_ne_zero hpre_ne
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ₁ * χ₂⁻¹) hpsi.symm hw)⟩

private lemma isTemperedAtPrime_dirichlet (N : ℕ) [NeZero N] {p : ℕ} (hp : Nat.Prime p) :
    IsTemperedAtPrime (DirichletCharacter ℂ N) p := by
  intro χ hram α hα
  have hmem : α = χ (p : ZMod N) := Multiset.mem_singleton.mp hα; subst hmem
  have hndvd : ¬ p ∣ N := fun hd => hram (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne N⟩)
  rcases (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hndvd) with ⟨u, hu⟩
  simpa only [← hu] using DirichletCharacter.unit_norm_eq_one χ u

private lemma realshiftSupport_pair {κ : Type*} (π₁ π₂ : κ) (t₁ t₂ : ℝ) :
    realshiftSupport ({⟨π₁, t₁⟩, ⟨π₂, t₂⟩} : Multiset (TwistedConstituent κ)) = {t₁, t₂} := by
  ext t; rw [mem_realshiftSupport_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨π, hmem⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    exact hmem.elim (fun h => Or.inl (congrArg TwistedConstituent.shift h))
      (fun h => Or.inr (congrArg TwistedConstituent.shift h))
  · exact fun h => h.elim (fun heq => heq ▸ ⟨π₁, by simp⟩) (fun heq => heq ▸ ⟨π₂, by simp⟩)

example :
    ∃ (partialL : Finset ℕ → DirichletCharacter ℂ 3 → DirichletCharacter ℂ 3 → ℂ → ℂ),
      IsRankinSelbergCuspidalSystem (DirichletCharacter ℂ 3) partialL ∧
        IsTemperedAtPrime (DirichletCharacter ℂ 3) 2 ∧
        let χq : DirichletCharacter ℂ 3 :=
          MulChar.ringHomComp (quadraticChar (ZMod 3)) (Int.castRingHom ℂ)
        let L₁ : Multiset (TwistedConstituent (DirichletCharacter ℂ 3)) :=
          {⟨1, (3 / 2 : ℝ)⟩, ⟨χq, -(1 / 2 : ℝ)⟩}
        ∃ hL₁ : L₁ ≠ 0,
          langlandsIsobaricRank L₁ = 2 ∧
            realshiftSupport L₁ = {(3 / 2 : ℝ), -(1 / 2 : ℝ)} ∧
            maxRealshift L₁ hL₁ = (3 / 2 : ℝ) ∧
            ∀ L₂ : Multiset (TwistedConstituent (DirichletCharacter ℂ 3)),
              CofiniteTwistedEulerPolyEq {3} L₁ L₂ → L₁ = L₂ := by
  let χq : DirichletCharacter ℂ 3 :=
    MulChar.ringHomComp (quadraticChar (ZMod 3)) (Int.castRingHom ℂ)
  let L₁ : Multiset (TwistedConstituent (DirichletCharacter ℂ 3)) :=
    {⟨1, (3 / 2 : ℝ)⟩, ⟨χq, -(1 / 2 : ℝ)⟩}
  have hL₁ : L₁ ≠ 0 := by simp [L₁]
  have hsupp : realshiftSupport L₁ = {(3 / 2 : ℝ), -(1 / 2 : ℝ)} :=
    realshiftSupport_pair 1 χq _ _
  have hmax : maxRealshift L₁ hL₁ = (3 / 2 : ℝ) := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun t ht => ?_
      rw [hsupp] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> norm_num
    · refine Finset.le_max' _ _ ?_; rw [hsupp]; simp
  refine ⟨dirichletPartialL 3, isRankinSelbergCuspidalSystem_dirichlet 3,
    isTemperedAtPrime_dirichlet 3 Nat.prime_two, hL₁, by simp [langlandsIsobaricRank]; rfl,
    hsupp, hmax, fun L₂ heul => langlandsIsobaricSum_eq_of_cofiniteEulerPolyEq
      (isRankinSelbergCuspidalSystem_dirichlet 3) heul⟩

private lemma dirichlet3_trivial_partialL_eq (z : ℂ) :
    dirichletPartialL 3 {3} 1 1 z = DirichletCharacter.LFunctionTrivChar 3 z := by
  unfold dirichletPartialL
  have h0 : (1 : DirichletCharacter ℂ 3) ((3 : ℕ) : ZMod 3) = 0 := by
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide]; exact MulChar.map_nonunit _ not_isUnit_zero
  rw [show ({3} : Finset ℕ).filter Nat.Prime = {3} by decide, mul_inv_cancel,
    Finset.prod_singleton, h0, zero_mul, sub_zero, one_mul]

private lemma dirichlet3_trivial_partialL_neg_two :
    dirichletPartialL 3 {3} 1 1 (1 - (3 : ℂ)) = 0 := by
  rw [dirichlet3_trivial_partialL_eq,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by norm_num : (1 - (3 : ℂ)) ≠ 1),
    show (1 - (3 : ℂ)) = -2 * ((0 : ℕ) + 1) by norm_num, riemannZeta_neg_two_mul_nat_add_one,
    mul_zero]

private lemma hasRealPoleOrderAtOne_dirichlet3_shifted_three :
    HasRealPoleOrderAtOne
      (shiftedTestPartialL (dirichletPartialL 3) {3} {⟨1, 3⟩} 1) (-1) := by
  let g : ℂ → ℂ := fun z => Complex.cos ((Real.pi : ℂ) * (4 - z) / 2)
  have hg1 : g 1 = 0 := by
    dsimp [g]
    rw [show (Real.pi : ℂ) * (4 - 1) / 2 = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) by ring,
      Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero]
  have hderiv_arg :
      HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (4 - z) / 2) (-((Real.pi : ℂ) / 2)) 1 := by
    simpa only [mul_neg_one, neg_div] using
      (((hasDerivAt_id' (1 : ℂ)).const_sub 4).const_mul (Real.pi : ℂ)).div_const 2
  have hderiv_g : HasDerivAt g (-((Real.pi : ℂ) / 2)) 1 := by
    have hcomp := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * (4 - 1) / 2)).comp 1 hderiv_arg
    have hsin : -Complex.sin ((Real.pi : ℂ) * (4 - 1) / 2) = 1 := by
      rw [show (Real.pi : ℂ) * (4 - 1) / 2 = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) by ring,
        Complex.sin_add_pi, Complex.sin_pi_div_two, neg_neg]
    simpa only [g, Function.comp_def, hsin, one_mul] using hcomp
  have hcont4 : ContinuousAt (fun z : ℂ => 4 - z) 1 := continuousAt_const.sub continuousAt_id
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpre_tend := tendsto_ofReal_continuousAt_Ioi (f := fun z : ℂ => 1 - (3 : ℂ) ^ (-(z - 3)))
    (continuousAt_const.sub (ContinuousAt.const_cpow
      (continuousAt_id.sub continuousAt_const).neg (Or.inl (by norm_num))))
  have hpi_tend := tendsto_ofReal_continuousAt_Ioi
    (f := fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-(4 - z)))
    (ContinuousAt.const_cpow hcont4.neg (Or.inl h2pi_ne))
  have hgam_tend := tendsto_ofReal_continuousAt_Ioi (f := fun z : ℂ => Complex.Gamma (4 - z))
    ((Complex.continuousAt_Gamma _ fun m h => by
      have hre := congrArg Complex.re h; norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp hcont4)
  have hzeta_tend := tendsto_ofReal_continuousAt_Ioi (f := fun z : ℂ => riemannZeta (4 - z))
    ((differentiableAt_riemannZeta (by norm_num : (4 - (1 : ℂ)) ≠ 1)).continuousAt.comp hcont4)
  let c : ℂ := (1 - (3 : ℂ) ^ (-((1 : ℂ) - 3))) * (2 * (2 * (Real.pi : ℂ)) ^ (-(4 - (1 : ℂ))) *
    Complex.Gamma (4 - (1 : ℂ)) * riemannZeta (4 - (1 : ℂ))) * (-((Real.pi : ℂ) / 2))
  have hc_ne : c ≠ 0 := by
    have h1 : (1 - (3 : ℂ) ^ (-((1 : ℂ) - 3))) ≠ 0 := by
      rw [show -((1 : ℂ) - 3) = (2 : ℕ) by norm_num, Complex.cpow_natCast]; norm_num
    have h2 := Complex.cpow_ne_zero_iff (x := 2 * (Real.pi : ℂ)) (y := -(4 - (1 : ℂ))).mpr
      (Or.inl h2pi_ne)
    have h3 : Complex.Gamma (4 - (1 : ℂ)) ≠ 0 := by
      rw [show (4 - (1 : ℂ)) = (3 : ℂ) by norm_num, Complex.Gamma_ofNat_eq_factorial 2]; norm_num
    exact mul_ne_zero (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)
      (riemannZeta_ne_zero_of_one_lt_re (show (1 : ℝ) < (4 - (1 : ℂ)).re by norm_num))))
      (neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero))
  refine ⟨c, hc_ne, ?_⟩
  have hprod := (hpre_tend.mul
    ((((tendsto_const_nhds (x := (2 : ℂ))).mul hpi_tend).mul hgam_tend).mul hzeta_tend)).mul
      (hderiv_g.tendsto_slope.comp tendsto_ofReal_nhdsWithin_Ioi_one_ne)
  refine hprod.congr' ?_
  filter_upwards [Filter.Eventually.and self_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2)))] with σ ⟨_, hσ2⟩
  have hne1 : ((σ : ℂ) - 3) ≠ 1 := fun h => by
    have hre := congrArg Complex.re h; norm_num at hre; linarith
  have hw_nat : ∀ n : ℕ, (4 - (σ : ℂ)) ≠ -(n : ℂ) := fun n h => by
    have hre := congrArg Complex.re h; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_one : (4 - (σ : ℂ)) ≠ 1 := fun h => by
    have hre := congrArg Complex.re h; norm_num at hre; linarith
  have hzeta_fe : riemannZeta ((σ : ℂ) - 3) = 2 * (2 * (Real.pi : ℂ)) ^ (-(4 - (σ : ℂ))) *
      Complex.Gamma (4 - (σ : ℂ)) * g (σ : ℂ) * riemannZeta (4 - (σ : ℂ)) := by
    rw [show (σ : ℂ) - 3 = 1 - (4 - (σ : ℂ)) by ring]; exact riemannZeta_one_sub hw_nat hw_one
  have hslope_eq : slope g 1 (σ : ℂ) = ((σ : ℂ) - 1) ^ (-1 : ℤ) * g (σ : ℂ) := by
    rw [slope_def_field, hg1, sub_zero, div_eq_inv_mul, zpow_neg_one]
  simp only [Function.comp_apply, shiftedTestPartialL_singleton, Complex.ofReal_ofNat,
    dirichlet3_trivial_partialL_eq, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1,
    Nat.Prime.primeFactors Nat.prime_three, Finset.prod_singleton, hzeta_fe, hslope_eq]
  ring

/-- **Sharpness of rightmost-downward filtration via trivial-zero cancellation**: there exist
a positive-rank cuspidal Satake family $\kappa$ with a Rankin–Selberg cuspidal system, a finite
prime set $S$, constituents $\pi_{\mathrm{top}}, \tau$, and $t_{\mathrm{top}} > 0$ such that
$L^S(1 - t_{\mathrm{top}}, \pi_{\mathrm{top}} \times \widetilde{\tau}) = 0$ and the rank-$2$
Langlands isobaric sum $L = (\pi_{\mathrm{top}} \otimes |\det|^{t_{\mathrm{top}}}) \boxplus
(\tau \otimes |\det|^0)$ has real-shift support $\{t_{\mathrm{top}}, 0\}$ and
$\tau \in L^{(0)}$, yet suffers exact zero-pole cancellation $(-1) + 1 = 0$ at $s = 1$
(`\label{prop:realshift-sharpness-counterexamples}`). -/
theorem exists_interior_abscissa_trivial_zero_cancellation :
    ∃ (κ : Type) (_ : CuspidalSatakeFamily κ)
      (partialL : Finset ℕ → κ → κ → ℂ → ℂ) (S : Finset ℕ) (π_top τ : κ) (t_top : ℝ),
      IsRankinSelbergCuspidalSystem κ partialL ∧
      CuspidalSatakeFamily.ramifiedPrimes π_top ⊆ S ∧
      CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S ∧
      0 < t_top ∧
      partialL S π_top τ (1 - (t_top : ℂ)) = 0 ∧
      HasRealPoleOrderAtOne (shiftedTestPartialL partialL S {⟨π_top, t_top⟩} τ) (-1) ∧
      HasRealPoleOrderAtOne (shiftedTestPartialL partialL S {⟨τ, 0⟩} τ) 1 ∧
      HasRealPoleOrderAtOne (shiftedTestPartialL partialL S {⟨π_top, t_top⟩, ⟨τ, 0⟩} τ) 0 ∧
      langlandsIsobaricRank ({⟨π_top, t_top⟩, ⟨τ, 0⟩} : Multiset (TwistedConstituent κ)) = 2 ∧
      realshiftSupport ({⟨π_top, t_top⟩, ⟨τ, 0⟩} : Multiset (TwistedConstituent κ)) =
        {t_top, 0} ∧
      τ ∈ toSliceFinsupp ({⟨π_top, t_top⟩, ⟨τ, 0⟩} : Multiset (TwistedConstituent κ)) 0 := by
  have hram : CuspidalSatakeFamily.ramifiedPrimes (1 : DirichletCharacter ℂ 3) ⊆ {3} := by
    change (3 : ℕ).primeFactors ⊆ {3}; rw [Nat.Prime.primeFactors Nat.prime_three]
  have hp_top := hasRealPoleOrderAtOne_dirichlet3_shifted_three
  have hp_int :
      HasRealPoleOrderAtOne (shiftedTestPartialL (dirichletPartialL 3) {3} {⟨1, 0⟩} 1) 1 := by
    have hdiag := (isRankinSelbergCuspidalSystem_dirichlet 3).right.left
      {3} (1 : DirichletCharacter ℂ 3) hram
    have hfn : shiftedTestPartialL (dirichletPartialL 3) {3}
        {⟨(1 : DirichletCharacter ℂ 3), 0⟩} 1 = dirichletPartialL 3 {3} 1 1 := funext fun s => by
      simp only [shiftedTestPartialL_singleton, Complex.ofReal_zero, sub_zero]
    rwa [hfn]
  have hp_sum :
      HasRealPoleOrderAtOne
        (shiftedTestPartialL (dirichletPartialL 3) {3} {⟨1, 3⟩, ⟨1, 0⟩} 1) 0 := by
    have hfn :
        shiftedTestPartialL (dirichletPartialL 3) {3}
          {⟨(1 : DirichletCharacter ℂ 3), 3⟩, ⟨1, 0⟩} 1 = fun s =>
            shiftedTestPartialL (dirichletPartialL 3) {3} {⟨1, 3⟩} 1 s *
              shiftedTestPartialL (dirichletPartialL 3) {3} {⟨1, 0⟩} 1 s := funext fun s => by
      rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, shiftedTestPartialL_add]
    rw [hfn]; simpa only [neg_add_cancel] using hp_top.mul hp_int
  refine ⟨DirichletCharacter ℂ 3, instCuspidalSatakeFamilyDirichlet 3, dirichletPartialL 3, {3},
    1, 1, 3, isRankinSelbergCuspidalSystem_dirichlet 3, hram, hram, by norm_num,
    dirichlet3_trivial_partialL_neg_two, hp_top, hp_int, hp_sum, ?_,
    realshiftSupport_pair (1 : DirichletCharacter ℂ 3) 1 3 0, ?_⟩
  · simp [langlandsIsobaricRank]; rfl
  · rw [mem_toSliceFinsupp_iff]; simp

/-- Imaginary prime twist $p^{i\gamma}$ (`\label{prop:realshift-sharpness-counterexamples}`). -/
@[expose] noncomputable def primeImaginaryShift (p : ℕ) (γ : ℝ) : ℂ :=
  (p : ℂ) ^ ((γ : ℂ) * Complex.I)

/-- Unit modulus $|p^{i\gamma}| = 1$ (`\label{prop:realshift-sharpness-counterexamples}`). -/
theorem norm_primeImaginaryShift {p : ℕ} (hp : 0 < p) (γ : ℝ) :
    ‖primeImaginaryShift p γ‖ = 1 := by
  unfold primeImaginaryShift
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp)]
  have hre : (((γ : ℂ) * Complex.I)).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.rpow_zero]

/-- Non-triviality $2^i \ne 1$ (`\label{prop:realshift-sharpness-counterexamples}`). -/
theorem exists_nontrivial_imaginary_twist_unit_norm :
    ∃ (p : ℕ) (γ : ℝ), Nat.Prime p ∧ γ ≠ 0 ∧
      ‖primeImaginaryShift p γ‖ = 1 ∧ primeImaginaryShift p γ ≠ 1 := by
  refine ⟨2, 1, Nat.prime_two, one_ne_zero, norm_primeImaginaryShift (by decide) 1, ?_⟩
  intro heq; unfold primeImaginaryShift at heq; push_cast at heq
  have hpos2 : (0 : ℝ) < 2 := by norm_num
  rw [one_mul, Complex.cpow_def_of_ne_zero two_ne_zero,
    show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) from (Complex.ofReal_log hpos2.le).symm] at heq
  have him := congrArg Complex.im heq
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hlog_lt_one : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp hpos2).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  exact (Real.sin_pos_of_pos_of_lt_pi (Real.log_pos (by norm_num))
    (by linarith [Real.two_le_pi])).ne' him

end DirichletWitnessAndSharpness

end PaperLib.NumberTheory.Automorphic
