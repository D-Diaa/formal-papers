/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.Algebra.Field.ZMod

/-!
# Newton Slope Duality, Connected–Étale Splittings, and Dedekind Prime Realizations

This module develops the arithmetic theory of $p$-adic Newton slopes and CM conjugation duality
inside `namespace PaperLib.NumberTheory.RingOfIntegers`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Slope duality and connected–étale strata (`IsSlopeDuality`)**: for a rational slope function
   $s : P \to \mathbb{Q}$ and an involution $c : P \to P$ satisfying $s(\nu) \ge 0$ and
   $s(\nu) + s(c(\nu)) = 1$, the pairwise disjoint partition
   $P = \mathcal{P}^{\{0\}} \sqcup \mathcal{P}^{(0,1)} \sqcup \mathcal{P}^{\{1\}}$ into étale
   ($s = 0$), local-local ($0 < s < 1$), and connected-clean ($s = 1$) places, the canonical
   involutive bijections $\mathcal{P}^{\{0\}} \simeq \mathcal{P}^{\{1\}}$ and
   $\mathcal{P}^{(0,1)} \simeq \mathcal{P}^{(0,1)}$, the three-factor product, semiring, and
   $R$-module splittings, characterizations of ordinary, almost-ordinary, and $p$-rank-zero slope
   profiles, and concrete profiles on `Fin 3`.
2. **Dedekind `HeightOneSpectrum` bridge**: for a Dedekind domain $R$ with an involutive ring
   automorphism $\sigma : R \simeq+* R$ and $\pi, q \in R$ satisfying $q \ne 0$, $\sigma(q) = q$,
   and $\pi \cdot \sigma(\pi) = q$, the ideal-multiplicity slope
   $s_{\pi, q}(\mathfrak{p}) = v_{\mathfrak{p}}(\pi) / v_{\mathfrak{p}}(q)$ on `PrimeDivisor R q`
   satisfies `IsSlopeDuality` with respect to the conjugation action induced by
   `IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ` and induces residue ring isomorphisms
   $R / \mathfrak{p} \simeq+* R / \sigma(\mathfrak{p})$ preserving `Nat.card`.
3. **Gaussian-integer realizations**: in $R = \mathbb{Z}[i]$ (`GaussianInt`) equipped with Mathlib's
   `starRingAut`, $\pi = 2 + i$ ($q = 5$) yields a nontrivial two-place ordinary slope profile,
   whereas $\pi = 1 + i$ ($q = 2$) yields an inhabited $p$-rank-zero slope profile of slope $1/2$.

## Main definitions

* `PaperLib.NumberTheory.RingOfIntegers.IsSlopeDuality`: mixin `Prop` class asserting involutivity
  of $c : P \to P$, $0 \le s(\nu)$, and $s(\nu) + s(c(\nu)) = 1$.
* `PaperLib.NumberTheory.RingOfIntegers.etalePlaces`,
  `PaperLib.NumberTheory.RingOfIntegers.localLocalPlaces`,
  `PaperLib.NumberTheory.RingOfIntegers.connectedCleanPlaces`,
  `PaperLib.NumberTheory.RingOfIntegers.conjEtaleEquivConnectedClean`,
  `PaperLib.NumberTheory.RingOfIntegers.conjLocalLocalEquiv`: the three Newton slope strata and
  CM conjugation equivalences.
* `PaperLib.NumberTheory.RingOfIntegers.IsOrdinarySlope`,
  `PaperLib.NumberTheory.RingOfIntegers.IsAlmostOrdinarySlope`,
  `PaperLib.NumberTheory.RingOfIntegers.HasPRankZeroSlope`: ordinary, almost-ordinary, and
  $p$-rank-zero predicates, with `Fin 3` realizations `almostOrdinaryFinThreeSlope`,
  `almostOrdinaryFinThreeConj`, and `almostOrdinaryFinThreeDeg`.
* `PaperLib.NumberTheory.RingOfIntegers.connectedEtalePiEquiv`,
  `PaperLib.NumberTheory.RingOfIntegers.connectedEtaleRingEquiv`,
  `PaperLib.NumberTheory.RingOfIntegers.connectedEtaleLinearEquiv`: canonical three-factor product,
  semiring, and $R$-linear decompositions.
* `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor`,
  `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor.conj`,
  `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor.elemVal`,
  `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor.newtonSlope`,
  `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor.quotientConjRingEquiv`: Dedekind
  `HeightOneSpectrum` prime divisors, ideal-multiplicity slope, and residue ring isomorphism.

## Main results

* `PaperLib.NumberTheory.RingOfIntegers.disjoint_etalePlaces_localLocalPlaces`,
  `PaperLib.NumberTheory.RingOfIntegers.disjoint_etalePlaces_connectedCleanPlaces`,
  `PaperLib.NumberTheory.RingOfIntegers.disjoint_localLocalPlaces_connectedCleanPlaces`,
  `PaperLib.NumberTheory.RingOfIntegers.etale_union_localLocal_union_clean_eq_univ`: disjointness
  and covering of $P$ by the three slope strata.
* `PaperLib.NumberTheory.RingOfIntegers.isOrdinarySlope_iff_etale_or_clean`,
  `PaperLib.NumberTheory.RingOfIntegers.IsAlmostOrdinarySlope.not_isOrdinarySlope`,
  `PaperLib.NumberTheory.RingOfIntegers.conj_eq_self_of_isAlmostOrdinarySlope`,
  `PaperLib.NumberTheory.RingOfIntegers.hasPRankZeroSlope_iff_forall_isLocalLocalSlope`:
  structural characterizations of ordinary, almost-ordinary, and $p$-rank-zero slope profiles.
* `PaperLib.NumberTheory.RingOfIntegers.isSlopeDuality_almostOrdinaryFinThree`,
  `PaperLib.NumberTheory.RingOfIntegers.isAlmostOrdinarySlope_almostOrdinaryFinThree`,
  `PaperLib.NumberTheory.RingOfIntegers.hasPRankZeroSlope_const_half`,
  `PaperLib.NumberTheory.RingOfIntegers.not_isSlopeDuality_const_zero`: concrete `Fin 3`
  realizations and separation results.
* `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor.elemVal_add_conj_eq`,
  `PaperLib.NumberTheory.RingOfIntegers.PrimeDivisor.natCard_quotient_conj`,
  `PaperLib.NumberTheory.RingOfIntegers.isSlopeDuality_primeDivisor`: Dedekind valuation duality,
  residue cardinality invariance, and `IsSlopeDuality` realization.
* `PaperLib.NumberTheory.RingOfIntegers.nontrivial_primeDivisor_gaussianInt_five`,
  `PaperLib.NumberTheory.RingOfIntegers.isOrdinarySlope_gaussianInt_two_add_I`,
  `PaperLib.NumberTheory.RingOfIntegers.newtonSlope_gaussianInt_one_add_I`,
  `PaperLib.NumberTheory.RingOfIntegers.hasPRankZeroSlope_gaussianInt_one_add_I`: ordinary and
  $p$-rank-zero realizations in $\mathbb{Z}[i]$.

## References

* [Yu. I. Manin, *Theory of commutative formal groups over fields of finite
  characteristic*][manin1963], Uspehi Mat. Nauk **18** (1963), no. 6 (114), 3--90, MR157972.
* [N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*][katz_mazur] (1985), Annals of
  Mathematics Studies **108**, Princeton University Press, Princeton, NJ, Ch. 2 & Ch. 12,
  doi:10.1515/9781400881710, ISBN 0-691-08349-5, MR772569.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften **322**, Springer-Verlag, Berlin, Ch. I, §8, doi:10.1007/978-3-662-03983-0,
  ISBN 3-540-65399-6.

## Tags

Newton slope, slope duality, connected-etale splitting, Dedekind domain, Gaussian integers
-/

public section

namespace PaperLib.NumberTheory.RingOfIntegers

section SlopeStrata

/-- Mixin predicate asserting that a rational slope profile $s : P \to \mathbb{Q}$ and conjugation
map $c : P \to P$ satisfy CM slope duality: $c$ is involutive, $0 \le s(\nu)$, and
$s(\nu) + s(c(\nu)) = 1$ for every place $\nu \in P$. -/
class IsSlopeDuality {P : Type*} (s : P → ℚ) (c : P → P) : Prop where
  /-- Involutivity $c(c(\nu)) = \nu$ of CM conjugation on places. -/
  involutive : Function.Involutive c
  /-- Nonnegativity $0 \le s(\nu)$ of rational Newton slopes. -/
  slope_nonneg : ∀ ν : P, 0 ≤ s ν
  /-- Complementary slope duality $s(\nu) + s(c(\nu)) = 1$. -/
  slope_add_conj : ∀ ν : P, s ν + s (c ν) = 1

variable {P : Type*}

/-- Explicit characterization of `PaperLib.NumberTheory.RingOfIntegers.IsSlopeDuality`. -/
lemma isSlopeDuality_iff (s : P → ℚ) (c : P → P) :
    IsSlopeDuality s c ↔
      Function.Involutive c ∧ (∀ ν : P, 0 ≤ s ν) ∧ ∀ ν : P, s ν + s (c ν) = 1 :=
  ⟨fun ⟨hi, hn, ha⟩ ↦ ⟨hi, hn, ha⟩, fun ⟨hi, hn, ha⟩ ↦ ⟨hi, hn, ha⟩⟩

/-- Every place $\nu \in P$ under `IsSlopeDuality` satisfies $s(\nu) \le 1$. -/
theorem slope_le_one (s : P → ℚ) (c : P → P) [h : IsSlopeDuality s c] (ν : P) :
    s ν ≤ 1 := by
  linarith [h.slope_nonneg (c ν), h.slope_add_conj ν]

/-- Under `IsSlopeDuality`, $s(c(\nu)) = 1 - s(\nu)$ for every $\nu \in P$. -/
theorem slope_conj (s : P → ℚ) (c : P → P) [h : IsSlopeDuality s c] (ν : P) :
    s (c ν) = 1 - s ν := by
  linarith [h.slope_add_conj ν]

/-- A place $\nu \in P$ has étale slope if $s(\nu) = 0$. -/
def IsEtaleSlope (s : P → ℚ) (ν : P) : Prop := s ν = 0

/-- Definitional characterization of `PaperLib.NumberTheory.RingOfIntegers.IsEtaleSlope`. -/
@[grind =]
lemma isEtaleSlope_iff (s : P → ℚ) (ν : P) : IsEtaleSlope s ν ↔ s ν = 0 := Iff.rfl

/-- A place $\nu \in P$ has local-local (bi-infinitesimal) slope if $0 < s(\nu) < 1$. -/
def IsLocalLocalSlope (s : P → ℚ) (ν : P) : Prop := 0 < s ν ∧ s ν < 1

/-- Definitional characterization of `PaperLib.NumberTheory.RingOfIntegers.IsLocalLocalSlope`. -/
lemma isLocalLocalSlope_iff (s : P → ℚ) (ν : P) :
    IsLocalLocalSlope s ν ↔ 0 < s ν ∧ s ν < 1 := Iff.rfl

/-- Strict positivity $0 < s(\nu)$ of a local-local slope. -/
lemma IsLocalLocalSlope.pos {s : P → ℚ} {ν : P} (h : IsLocalLocalSlope s ν) : 0 < s ν := h.1

/-- Strict upper bound $s(\nu) < 1$ of a local-local slope. -/
lemma IsLocalLocalSlope.lt_one {s : P → ℚ} {ν : P} (h : IsLocalLocalSlope s ν) : s ν < 1 := h.2

/-- A place $\nu \in P$ has connected-clean (multiplicative) slope if $s(\nu) = 1$. -/
def IsConnectedCleanSlope (s : P → ℚ) (ν : P) : Prop := s ν = 1

/-- Definitional characterization of
`PaperLib.NumberTheory.RingOfIntegers.IsConnectedCleanSlope`. -/
@[grind =]
lemma isConnectedCleanSlope_iff (s : P → ℚ) (ν : P) :
    IsConnectedCleanSlope s ν ↔ s ν = 1 := Iff.rfl

/-- The set $\mathcal{P}^{\{0\}}$ of étale (slope-$0$) places of $s$. -/
@[expose] def etalePlaces (s : P → ℚ) : Set P := {ν : P | IsEtaleSlope s ν}

/-- The set $\mathcal{P}^{(0,1)}$ of local-local (slope-$(0,1)$) places of $s$. -/
@[expose] def localLocalPlaces (s : P → ℚ) : Set P := {ν : P | IsLocalLocalSlope s ν}

/-- The set $\mathcal{P}^{\{1\}}$ of connected-clean (slope-$1$) places of $s$. -/
@[expose] def connectedCleanPlaces (s : P → ℚ) : Set P := {ν : P | IsConnectedCleanSlope s ν}

/-- Explicit set-comprehension formula for `PaperLib.NumberTheory.RingOfIntegers.etalePlaces`. -/
lemma etalePlaces_def (s : P → ℚ) : etalePlaces s = {ν : P | IsEtaleSlope s ν} := by rfl

/-- Explicit set-comprehension formula for
`PaperLib.NumberTheory.RingOfIntegers.localLocalPlaces`. -/
lemma localLocalPlaces_def (s : P → ℚ) :
    localLocalPlaces s = {ν : P | IsLocalLocalSlope s ν} := by rfl

/-- Explicit set-comprehension formula for
`PaperLib.NumberTheory.RingOfIntegers.connectedCleanPlaces`. -/
lemma connectedCleanPlaces_def (s : P → ℚ) :
    connectedCleanPlaces s = {ν : P | IsConnectedCleanSlope s ν} := by rfl

/-- Membership characterization for the étale stratum `etalePlaces`. -/
@[simp, grind =]
lemma mem_etalePlaces_iff (s : P → ℚ) (ν : P) : ν ∈ etalePlaces s ↔ s ν = 0 := by rfl

/-- Membership characterization for the local-local stratum `localLocalPlaces`. -/
@[grind =]
lemma mem_localLocalPlaces_iff (s : P → ℚ) (ν : P) :
    ν ∈ localLocalPlaces s ↔ 0 < s ν ∧ s ν < 1 := by rfl

/-- Membership characterization for the connected-clean stratum `connectedCleanPlaces`. -/
@[simp, grind =]
lemma mem_connectedCleanPlaces_iff (s : P → ℚ) (ν : P) :
    ν ∈ connectedCleanPlaces s ↔ s ν = 1 := by rfl

private lemma not_isLocalLocalSlope_of_isEtaleSlope {s : P → ℚ} {ν : P} (h : IsEtaleSlope s ν) :
    ¬ IsLocalLocalSlope s ν := by
  rw [isEtaleSlope_iff] at h
  rw [isLocalLocalSlope_iff, h]
  norm_num

private lemma not_isConnectedCleanSlope_of_isEtaleSlope {s : P → ℚ} {ν : P}
    (h : IsEtaleSlope s ν) : ¬ IsConnectedCleanSlope s ν := by
  rw [isEtaleSlope_iff] at h
  rw [isConnectedCleanSlope_iff, h]
  norm_num

private lemma not_isConnectedCleanSlope_of_isLocalLocalSlope {s : P → ℚ} {ν : P}
    (h : IsLocalLocalSlope s ν) : ¬ IsConnectedCleanSlope s ν := by
  rw [isConnectedCleanSlope_iff]
  exact h.lt_one.ne

/-- The étale and local-local place strata are disjoint. -/
theorem disjoint_etalePlaces_localLocalPlaces (s : P → ℚ) :
    Disjoint (etalePlaces s) (localLocalPlaces s) :=
  Set.disjoint_left.mpr fun _ h₀ h₁ ↦ not_isLocalLocalSlope_of_isEtaleSlope h₀ h₁

/-- The étale and connected-clean place strata are disjoint. -/
theorem disjoint_etalePlaces_connectedCleanPlaces (s : P → ℚ) :
    Disjoint (etalePlaces s) (connectedCleanPlaces s) :=
  Set.disjoint_left.mpr fun _ h₀ h₁ ↦ not_isConnectedCleanSlope_of_isEtaleSlope h₀ h₁

/-- The local-local and connected-clean place strata are disjoint. -/
theorem disjoint_localLocalPlaces_connectedCleanPlaces (s : P → ℚ) :
    Disjoint (localLocalPlaces s) (connectedCleanPlaces s) :=
  Set.disjoint_left.mpr fun _ h₀ h₁ ↦ not_isConnectedCleanSlope_of_isLocalLocalSlope h₀ h₁

/-- Under `IsSlopeDuality`, every place $\nu \in P$ is étale, local-local, or connected-clean. -/
theorem etale_or_localLocal_or_connectedClean (s : P → ℚ) (c : P → P) [h : IsSlopeDuality s c]
    (ν : P) : IsEtaleSlope s ν ∨ IsLocalLocalSlope s ν ∨ IsConnectedCleanSlope s ν := by
  rcases eq_or_lt_of_le (h.slope_nonneg ν) with heq0 | hgt0
  · exact Or.inl heq0.symm
  · exact (eq_or_lt_of_le (slope_le_one s c ν)).elim
      (Or.inr ∘ Or.inr) fun h1 ↦ Or.inr (.inl ⟨hgt0, h1⟩)

/-- Under `IsSlopeDuality`, the three slope strata $\mathcal{P}^{\{0\}}$,
$\mathcal{P}^{(0,1)}$, and $\mathcal{P}^{\{1\}}$ cover $P$. -/
theorem etale_union_localLocal_union_clean_eq_univ (s : P → ℚ) (c : P → P) [IsSlopeDuality s c] :
    etalePlaces s ∪ localLocalPlaces s ∪ connectedCleanPlaces s = Set.univ := by
  ext ν
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact (etale_or_localLocal_or_connectedClean s c ν).elim (Or.inl ∘ Or.inl) (Or.imp_left Or.inr)

/-- Under slope duality, $c(\nu)$ is étale if and only if $\nu$ is connected-clean. -/
lemma isEtaleSlope_conj_iff (s : P → ℚ) (c : P → P) [IsSlopeDuality s c] (ν : P) :
    IsEtaleSlope s (c ν) ↔ IsConnectedCleanSlope s ν := by
  rw [isEtaleSlope_iff, isConnectedCleanSlope_iff, slope_conj s c ν, sub_eq_zero, eq_comm]

/-- Under slope duality, $c(\nu)$ is local-local if and only if $\nu$ is local-local. -/
lemma isLocalLocalSlope_conj_iff (s : P → ℚ) (c : P → P) [IsSlopeDuality s c] (ν : P) :
    IsLocalLocalSlope s (c ν) ↔ IsLocalLocalSlope s ν := by
  rw [isLocalLocalSlope_iff, isLocalLocalSlope_iff, slope_conj s c ν]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Canonical bijection $\mathcal{P}^{\{0\}} \simeq \mathcal{P}^{\{1\}}$ induced by CM conjugation
$c : P \to P$. -/
def conjEtaleEquivConnectedClean (s : P → ℚ) (c : P → P) [h : IsSlopeDuality s c] :
    etalePlaces s ≃ connectedCleanPlaces s where
  toFun ν := ⟨c ν.1,
    (isEtaleSlope_conj_iff s c (c ν.1)).mp (by rw [h.involutive ν.1]; exact ν.2)⟩
  invFun ν := ⟨c ν.1, (isEtaleSlope_conj_iff s c ν.1).mpr ν.2⟩
  left_inv ν := Subtype.ext (h.involutive ν.1)
  right_inv ν := Subtype.ext (h.involutive ν.1)

/-- Underlying place of `conjEtaleEquivConnectedClean` applied to $\nu$. -/
@[simp, grind =]
lemma coe_conjEtaleEquivConnectedClean_apply (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (ν : etalePlaces s) : (conjEtaleEquivConnectedClean s c ν : P) = c ν.1 := by rfl

/-- Underlying place of the inverse of `conjEtaleEquivConnectedClean` applied to $\nu$. -/
@[simp, grind =]
lemma coe_conjEtaleEquivConnectedClean_symm_apply (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (ν : connectedCleanPlaces s) :
    ((conjEtaleEquivConnectedClean s c).symm ν : P) = c ν.1 := by rfl

/-- Canonical self-inverse bijection $\mathcal{P}^{(0,1)} \simeq \mathcal{P}^{(0,1)}$ induced by CM
conjugation $c : P \to P$. -/
def conjLocalLocalEquiv (s : P → ℚ) (c : P → P) [h : IsSlopeDuality s c] :
    localLocalPlaces s ≃ localLocalPlaces s where
  toFun ν := ⟨c ν.1, (isLocalLocalSlope_conj_iff s c ν.1).mpr ν.2⟩
  invFun ν := ⟨c ν.1, (isLocalLocalSlope_conj_iff s c ν.1).mpr ν.2⟩
  left_inv ν := Subtype.ext (h.involutive ν.1)
  right_inv ν := Subtype.ext (h.involutive ν.1)

/-- Underlying place of `conjLocalLocalEquiv` applied to $\nu$. -/
@[simp, grind =]
lemma coe_conjLocalLocalEquiv_apply (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (ν : localLocalPlaces s) : (conjLocalLocalEquiv s c ν : P) = c ν.1 := by rfl

/-- Underlying place of the inverse of `conjLocalLocalEquiv` applied to $\nu$. -/
@[simp, grind =]
lemma coe_conjLocalLocalEquiv_symm_apply (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (ν : localLocalPlaces s) : ((conjLocalLocalEquiv s c).symm ν : P) = c ν.1 := by rfl

/-- A slope profile $s : P \to \mathbb{Q}$ is ordinary if $\mathcal{P}^{(0,1)} = \emptyset$. -/
def IsOrdinarySlope (s : P → ℚ) : Prop := localLocalPlaces s = ∅

/-- Definitional characterization of `PaperLib.NumberTheory.RingOfIntegers.IsOrdinarySlope`. -/
@[grind =]
lemma isOrdinarySlope_iff (s : P → ℚ) : IsOrdinarySlope s ↔ localLocalPlaces s = ∅ := Iff.rfl

/-- An ordinary slope profile has empty local-local stratum. -/
lemma IsOrdinarySlope.localLocalPlaces_eq_empty {s : P → ℚ} (h : IsOrdinarySlope s) :
    localLocalPlaces s = ∅ := h

/-- A slope profile $s$ is ordinary if and only if no place has local-local slope. -/
lemma isOrdinarySlope_iff_forall_not_isLocalLocalSlope (s : P → ℚ) :
    IsOrdinarySlope s ↔ ∀ ν : P, ¬ IsLocalLocalSlope s ν := Set.eq_empty_iff_forall_notMem

/-- No place of an ordinary slope profile is local-local. -/
lemma IsOrdinarySlope.not_isLocalLocalSlope {s : P → ℚ} (h : IsOrdinarySlope s) (ν : P) :
    ¬ IsLocalLocalSlope s ν :=
  (isOrdinarySlope_iff_forall_not_isLocalLocalSlope s).mp h ν

/-- Under `IsSlopeDuality`, $s$ is ordinary if and only if every place is étale or
connected-clean. -/
theorem isOrdinarySlope_iff_etale_or_clean (s : P → ℚ) (c : P → P) [IsSlopeDuality s c] :
    IsOrdinarySlope s ↔ ∀ ν : P, IsEtaleSlope s ν ∨ IsConnectedCleanSlope s ν := by
  rw [isOrdinarySlope_iff_forall_not_isLocalLocalSlope]
  refine ⟨fun H ν ↦ (etale_or_localLocal_or_connectedClean s c ν).elim Or.inl
    fun h ↦ h.elim (fun hll ↦ False.elim (H ν hll)) Or.inr, fun H ν hll ↦ (H ν).elim
    (fun het ↦ not_isLocalLocalSlope_of_isEtaleSlope het hll)
    (fun hcc ↦ not_isConnectedCleanSlope_of_isLocalLocalSlope hll hcc)⟩

/-- A slope profile $s : P \to \mathbb{Q}$ with local degrees $n : P \to \mathbb{N}$ is
almost-ordinary if there is a unique local-local place $\nu_0 \in P$ and every local-local place
has slope $1/2$ and local degree $2$. -/
def IsAlmostOrdinarySlope (s : P → ℚ) (n : P → ℕ) : Prop :=
  (∃! ν₀ : P, IsLocalLocalSlope s ν₀) ∧
    ∀ ν : P, IsLocalLocalSlope s ν → s ν = 1 / 2 ∧ n ν = 2

/-- Definitional characterization of
`PaperLib.NumberTheory.RingOfIntegers.IsAlmostOrdinarySlope`. -/
lemma isAlmostOrdinarySlope_iff (s : P → ℚ) (n : P → ℕ) :
    IsAlmostOrdinarySlope s n ↔
      (∃! ν₀ : P, IsLocalLocalSlope s ν₀) ∧
        ∀ ν : P, IsLocalLocalSlope s ν → s ν = 1 / 2 ∧ n ν = 2 := Iff.rfl

/-- An almost-ordinary slope profile admits a unique local-local place. -/
lemma IsAlmostOrdinarySlope.existsUnique_isLocalLocalSlope {s : P → ℚ} {n : P → ℕ}
    (h : IsAlmostOrdinarySlope s n) : ∃! ν₀ : P, IsLocalLocalSlope s ν₀ := h.1

/-- Every local-local place of an almost-ordinary slope profile has slope $1/2$. -/
lemma IsAlmostOrdinarySlope.slope_eq_half {s : P → ℚ} {n : P → ℕ}
    (h : IsAlmostOrdinarySlope s n) {ν : P} (hν : IsLocalLocalSlope s ν) : s ν = 1 / 2 :=
  (h.2 ν hν).1

/-- Every local-local place of an almost-ordinary slope profile has local degree $2$. -/
lemma IsAlmostOrdinarySlope.deg_eq_two {s : P → ℚ} {n : P → ℕ}
    (h : IsAlmostOrdinarySlope s n) {ν : P} (hν : IsLocalLocalSlope s ν) : n ν = 2 :=
  (h.2 ν hν).2

/-- Any two local-local places of an almost-ordinary slope profile coincide. -/
lemma IsAlmostOrdinarySlope.eq_of_isLocalLocalSlope {s : P → ℚ} {n : P → ℕ}
    (h : IsAlmostOrdinarySlope s n) {ν₁ ν₂ : P}
    (h₁ : IsLocalLocalSlope s ν₁) (h₂ : IsLocalLocalSlope s ν₂) : ν₁ = ν₂ := by
  obtain ⟨_, _, huniq⟩ := h.1
  exact (huniq ν₁ h₁).trans (huniq ν₂ h₂).symm

/-- No almost-ordinary slope profile is ordinary. -/
theorem IsAlmostOrdinarySlope.not_isOrdinarySlope {s : P → ℚ} {n : P → ℕ}
    (h : IsAlmostOrdinarySlope s n) : ¬ IsOrdinarySlope s := by
  obtain ⟨⟨ν, hν, _⟩, _⟩ := h
  exact fun H ↦ H.not_isLocalLocalSlope ν hν

/-- Under `IsSlopeDuality`, any local-local place of an almost-ordinary slope profile is fixed by CM
conjugation. -/
theorem conj_eq_self_of_isAlmostOrdinarySlope (s : P → ℚ) (c : P → P) {n : P → ℕ}
    [IsSlopeDuality s c] (hao : IsAlmostOrdinarySlope s n) {ν : P}
    (hν : IsLocalLocalSlope s ν) : c ν = ν :=
  hao.eq_of_isLocalLocalSlope ((isLocalLocalSlope_conj_iff s c ν).mpr hν) hν

/-- A slope profile $s : P \to \mathbb{Q}$ has $p$-rank zero if $\mathcal{P}^{\{0\}} = \emptyset$
and $\mathcal{P}^{\{1\}} = \emptyset$. -/
def HasPRankZeroSlope (s : P → ℚ) : Prop :=
  etalePlaces s = ∅ ∧ connectedCleanPlaces s = ∅

/-- Definitional characterization of `PaperLib.NumberTheory.RingOfIntegers.HasPRankZeroSlope`. -/
lemma hasPRankZeroSlope_iff (s : P → ℚ) :
    HasPRankZeroSlope s ↔ etalePlaces s = ∅ ∧ connectedCleanPlaces s = ∅ := Iff.rfl

/-- A $p$-rank-zero slope profile has empty étale stratum. -/
lemma HasPRankZeroSlope.etalePlaces_eq_empty {s : P → ℚ} (h : HasPRankZeroSlope s) :
    etalePlaces s = ∅ := h.1

/-- A $p$-rank-zero slope profile has empty connected-clean stratum. -/
lemma HasPRankZeroSlope.connectedCleanPlaces_eq_empty {s : P → ℚ} (h : HasPRankZeroSlope s) :
    connectedCleanPlaces s = ∅ := h.2

/-- Under `IsSlopeDuality`, $s$ has $p$-rank zero if and only if every place is local-local. -/
theorem hasPRankZeroSlope_iff_forall_isLocalLocalSlope (s : P → ℚ) (c : P → P)
    [IsSlopeDuality s c] : HasPRankZeroSlope s ↔ ∀ ν : P, IsLocalLocalSlope s ν := by
  rw [hasPRankZeroSlope_iff, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨h0, h1⟩ ν ↦ (etale_or_localLocal_or_connectedClean s c ν).elim
    (fun het ↦ False.elim (h0 ν het)) (fun h ↦ h.elim id fun hcc ↦ False.elim (h1 ν hcc)),
    fun H ↦ ⟨fun ν het ↦ not_isLocalLocalSlope_of_isEtaleSlope het (H ν),
      fun ν hcc ↦ not_isConnectedCleanSlope_of_isLocalLocalSlope (H ν) hcc⟩⟩

/-- On any nonempty place type $P$, the identically zero slope profile violates `IsSlopeDuality` for
every map $c : P \to P$. -/
theorem not_isSlopeDuality_const_zero [Nonempty P] (c : P → P) :
    ¬ IsSlopeDuality (fun _ : P ↦ (0 : ℚ)) c := by
  obtain ⟨ν⟩ := ‹Nonempty P›
  intro h
  have h1 := h.slope_add_conj ν
  norm_num at h1

/-- On any place type $P$, the identically zero slope profile is never almost-ordinary for any local
degree function $n : P \to \mathbb{N}$. -/
theorem not_isAlmostOrdinarySlope_const_zero (n : P → ℕ) :
    ¬ IsAlmostOrdinarySlope (fun _ : P ↦ (0 : ℚ)) n := by
  rintro ⟨⟨ν, hν, _⟩, _⟩
  rw [isLocalLocalSlope_iff] at hν
  norm_num at hν

end SlopeStrata

section AlmostOrdinaryWitness

/-- Canonical three-place slope profile `![0, 1 / 2, 1]` on `Fin 3`, realizing an almost-ordinary
Newton polygon with one étale, one local-local, and one connected-clean place. -/
def almostOrdinaryFinThreeSlope : Fin 3 → ℚ := ![0, 1 / 2, 1]

/-- Explicit vector formula for `almostOrdinaryFinThreeSlope`. -/
lemma almostOrdinaryFinThreeSlope_def : almostOrdinaryFinThreeSlope = ![0, 1 / 2, 1] := by rfl

/-- Value of `almostOrdinaryFinThreeSlope` at place `0`, equal to $0$. -/
@[simp, grind =]
lemma almostOrdinaryFinThreeSlope_zero : almostOrdinaryFinThreeSlope 0 = 0 := by rfl

/-- Value of `almostOrdinaryFinThreeSlope` at place `1`, equal to $1 / 2$. -/
@[simp, grind =]
lemma almostOrdinaryFinThreeSlope_one : almostOrdinaryFinThreeSlope 1 = 1 / 2 := by rfl

/-- Value of `almostOrdinaryFinThreeSlope` at place `2`, equal to $1$. -/
@[simp, grind =]
lemma almostOrdinaryFinThreeSlope_two : almostOrdinaryFinThreeSlope 2 = 1 := by rfl

/-- Place `0` of `almostOrdinaryFinThreeSlope` has étale slope. -/
theorem isEtaleSlope_almostOrdinaryFinThree_zero : IsEtaleSlope almostOrdinaryFinThreeSlope 0 := by
  rfl

/-- Place `1` of `almostOrdinaryFinThreeSlope` is not étale. -/
theorem not_isEtaleSlope_almostOrdinaryFinThree_one :
    ¬ IsEtaleSlope almostOrdinaryFinThreeSlope 1 := by
  rw [isEtaleSlope_iff, almostOrdinaryFinThreeSlope_one]
  norm_num

/-- Place `1` of `almostOrdinaryFinThreeSlope` has local-local slope. -/
theorem isLocalLocalSlope_almostOrdinaryFinThree_one :
    IsLocalLocalSlope almostOrdinaryFinThreeSlope 1 := by
  rw [isLocalLocalSlope_iff, almostOrdinaryFinThreeSlope_one]
  norm_num

/-- Place `0` of `almostOrdinaryFinThreeSlope` is not local-local. -/
theorem not_isLocalLocalSlope_almostOrdinaryFinThree_zero :
    ¬ IsLocalLocalSlope almostOrdinaryFinThreeSlope 0 :=
  not_isLocalLocalSlope_of_isEtaleSlope isEtaleSlope_almostOrdinaryFinThree_zero

/-- Place `2` of `almostOrdinaryFinThreeSlope` is connected-clean. -/
theorem isConnectedCleanSlope_almostOrdinaryFinThree_two :
    IsConnectedCleanSlope almostOrdinaryFinThreeSlope 2 := by
  rfl

/-- Place `0` of `almostOrdinaryFinThreeSlope` is not connected-clean. -/
theorem not_isConnectedCleanSlope_almostOrdinaryFinThree_zero :
    ¬ IsConnectedCleanSlope almostOrdinaryFinThreeSlope 0 :=
  not_isConnectedCleanSlope_of_isEtaleSlope isEtaleSlope_almostOrdinaryFinThree_zero

/-- Order-reversing conjugation involution `Fin.rev` on `Fin 3`, swapping `0` and `2` while fixing
the local-local place `1`. -/
def almostOrdinaryFinThreeConj : Fin 3 → Fin 3 := Fin.rev

/-- Explicit definition of `almostOrdinaryFinThreeConj` as `Fin.rev`. -/
lemma almostOrdinaryFinThreeConj_def : almostOrdinaryFinThreeConj = Fin.rev := by rfl

/-- Evaluation of `almostOrdinaryFinThreeConj` at `i : Fin 3`, equal to `i.rev`. -/
@[grind =]
lemma almostOrdinaryFinThreeConj_apply (i : Fin 3) :
    almostOrdinaryFinThreeConj i = i.rev := by rfl

/-- Local degree profile `![1, 2, 1]` on `Fin 3`, assigning local degree `2` to the unique
local-local place `1 : Fin 3` and local degree `1` to `0` and `2`. -/
def almostOrdinaryFinThreeDeg : Fin 3 → ℕ := ![1, 2, 1]

/-- Explicit vector formula for `almostOrdinaryFinThreeDeg`. -/
lemma almostOrdinaryFinThreeDeg_def : almostOrdinaryFinThreeDeg = ![1, 2, 1] := by rfl

/-- Local degree of `almostOrdinaryFinThreeDeg` at place `0`, equal to $1$. -/
@[simp, grind =]
lemma almostOrdinaryFinThreeDeg_zero : almostOrdinaryFinThreeDeg 0 = 1 := by rfl

/-- Local degree of `almostOrdinaryFinThreeDeg` at place `1`, equal to $2$. -/
@[simp, grind =]
lemma almostOrdinaryFinThreeDeg_one : almostOrdinaryFinThreeDeg 1 = 2 := by rfl

/-- Local degree of `almostOrdinaryFinThreeDeg` at place `2`, equal to $1$. -/
@[simp, grind =]
lemma almostOrdinaryFinThreeDeg_two : almostOrdinaryFinThreeDeg 2 = 1 := by rfl

/-- `almostOrdinaryFinThreeSlope` and `almostOrdinaryFinThreeConj` satisfy `IsSlopeDuality`. -/
theorem isSlopeDuality_almostOrdinaryFinThree :
    IsSlopeDuality almostOrdinaryFinThreeSlope almostOrdinaryFinThreeConj where
  involutive := Fin.rev_involutive
  slope_nonneg i := by
    fin_cases i <;> norm_num [almostOrdinaryFinThreeSlope_zero,
      almostOrdinaryFinThreeSlope_one, almostOrdinaryFinThreeSlope_two]
  slope_add_conj i := by
    fin_cases i <;> norm_num [almostOrdinaryFinThreeConj_apply, Fin.rev,
      almostOrdinaryFinThreeSlope_zero, almostOrdinaryFinThreeSlope_one,
      almostOrdinaryFinThreeSlope_two]

/-- `almostOrdinaryFinThreeSlope` with `almostOrdinaryFinThreeDeg` satisfies
`IsAlmostOrdinarySlope` on `Fin 3`. -/
theorem isAlmostOrdinarySlope_almostOrdinaryFinThree :
    IsAlmostOrdinarySlope almostOrdinaryFinThreeSlope almostOrdinaryFinThreeDeg := by
  refine ⟨⟨1, isLocalLocalSlope_almostOrdinaryFinThree_one, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · dsimp only at hi
    rw [isLocalLocalSlope_iff] at hi
    fin_cases i <;> [norm_num [almostOrdinaryFinThreeSlope_zero] at hi; rfl;
      norm_num [almostOrdinaryFinThreeSlope_two] at hi]
  · rw [isLocalLocalSlope_iff] at hi
    fin_cases i <;> [norm_num [almostOrdinaryFinThreeSlope_zero] at hi;
      exact ⟨almostOrdinaryFinThreeSlope_one, almostOrdinaryFinThreeDeg_one⟩;
      norm_num [almostOrdinaryFinThreeSlope_two] at hi]

/-- The three-place profile `almostOrdinaryFinThreeSlope` is not ordinary. -/
theorem not_isOrdinarySlope_almostOrdinaryFinThree :
    ¬ IsOrdinarySlope almostOrdinaryFinThreeSlope :=
  isAlmostOrdinarySlope_almostOrdinaryFinThree.not_isOrdinarySlope

/-- `almostOrdinaryFinThreeSlope` does not have $p$-rank zero. -/
theorem not_hasPRankZeroSlope_almostOrdinaryFinThree :
    ¬ HasPRankZeroSlope almostOrdinaryFinThreeSlope := fun h ↦
  Set.eq_empty_iff_forall_notMem.mp h.etalePlaces_eq_empty 0
    isEtaleSlope_almostOrdinaryFinThree_zero

/-- The constant-$1/2$ profile and `almostOrdinaryFinThreeConj` satisfy `IsSlopeDuality`. -/
theorem isSlopeDuality_const_half :
    IsSlopeDuality (fun _ : Fin 3 ↦ (1 / 2 : ℚ)) almostOrdinaryFinThreeConj :=
  ⟨Fin.rev_involutive, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- The constant-$1/2$ profile on `Fin 3` satisfies `HasPRankZeroSlope`. -/
theorem hasPRankZeroSlope_const_half : HasPRankZeroSlope (fun _ : Fin 3 ↦ (1 / 2 : ℚ)) := by
  have := isSlopeDuality_const_half
  rw [hasPRankZeroSlope_iff_forall_isLocalLocalSlope _ almostOrdinaryFinThreeConj]
  intro _
  rw [isLocalLocalSlope_iff]
  norm_num

/-- On `Fin 3`, the constant-$1/2$ slope profile violates `IsAlmostOrdinarySlope` for every degree
profile $n : \mathrm{Fin}\,3 \to \mathbb{N}$ because local-local uniqueness fails across distinct
places. -/
theorem not_isAlmostOrdinarySlope_const_half (n : Fin 3 → ℕ) :
    ¬ IsAlmostOrdinarySlope (fun _ : Fin 3 ↦ (1 / 2 : ℚ)) n := by
  rintro ⟨⟨_, _, huniq⟩, _⟩
  have h0 : IsLocalLocalSlope (fun _ : Fin 3 ↦ (1 / 2 : ℚ)) 0 := by
    rw [isLocalLocalSlope_iff]
    norm_num
  have h1 : IsLocalLocalSlope (fun _ : Fin 3 ↦ (1 / 2 : ℚ)) 1 := by
    rw [isLocalLocalSlope_iff]
    norm_num
  exact absurd ((huniq 0 h0).trans (huniq 1 h1).symm) (by decide)

end AlmostOrdinaryWitness

section ConnectedEtaleSplitting

variable {P : Type*}

/-- Rational equality makes `IsEtaleSlope` decidable at every place $\nu \in P$. -/
instance instDecidableIsEtaleSlope (s : P → ℚ) (ν : P) :
    Decidable (IsEtaleSlope s ν) := inferInstanceAs (Decidable (s ν = 0))

/-- Rational inequality makes `IsLocalLocalSlope` decidable at every $\nu \in P$. -/
instance instDecidableIsLocalLocalSlope (s : P → ℚ) (ν : P) :
    Decidable (IsLocalLocalSlope s ν) := inferInstanceAs (Decidable (0 < s ν ∧ s ν < 1))

/-- Rational equality makes `IsConnectedCleanSlope` decidable at every $\nu \in P$. -/
instance instDecidableIsConnectedCleanSlope (s : P → ℚ) (ν : P) :
    Decidable (IsConnectedCleanSlope s ν) := inferInstanceAs (Decidable (s ν = 1))

/-- Canonical three-factor product equivalence
$(\prod_{\nu \in P} M(\nu)) \simeq (\prod_{\mathcal{P}^{\{0\}}} M(\nu)) \times
(\prod_{\mathcal{P}^{(0,1)}} M(\nu)) \times (\prod_{\mathcal{P}^{\{1\}}} M(\nu))$ under
`IsSlopeDuality`. -/
def connectedEtalePiEquiv (s : P → ℚ) (c : P → P) [IsSlopeDuality s c] (M : P → Type*) :
    (∀ ν : P, M ν) ≃ (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1) where
  toFun f := (fun ν ↦ f ν.1, fun ν ↦ f ν.1, fun ν ↦ f ν.1)
  invFun t ν :=
    if het : IsEtaleSlope s ν then t.1 ⟨ν, het⟩
    else if hll : IsLocalLocalSlope s ν then t.2.1 ⟨ν, hll⟩
    else t.2.2 ⟨ν, ((etale_or_localLocal_or_connectedClean s c ν).resolve_left het).resolve_left
      hll⟩
  left_inv f := by
    funext ν
    dsimp only
    split_ifs <;> rfl
  right_inv := by
    rintro ⟨f₀, f₁, f₂⟩
    dsimp only
    refine Prod.ext (funext fun ⟨ν, hν⟩ ↦ ?_)
      (Prod.ext (funext fun ⟨ν, hν⟩ ↦ ?_) (funext fun ⟨ν, hν⟩ ↦ ?_))
    · have het : IsEtaleSlope s ν := hν
      simp only [het, ↓reduceDIte]
    · have hll : IsLocalLocalSlope s ν := hν
      have het : ¬ IsEtaleSlope s ν := fun h ↦ not_isLocalLocalSlope_of_isEtaleSlope h hll
      simp only [het, hll, ↓reduceDIte]
    · have hcc : IsConnectedCleanSlope s ν := hν
      have het : ¬ IsEtaleSlope s ν := fun h ↦ not_isConnectedCleanSlope_of_isEtaleSlope h hcc
      have hll : ¬ IsLocalLocalSlope s ν :=
        fun h ↦ not_isConnectedCleanSlope_of_isLocalLocalSlope h hcc
      simp only [het, hll, ↓reduceDIte]

/-- First (étale) projection of `connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtalePiEquiv_apply_fst (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    {M : P → Type*} (f : ∀ ν : P, M ν) (ν : etalePlaces s) :
    (connectedEtalePiEquiv s c M f).1 ν = f ν.1 := by rfl

/-- Second (local-local) projection of `connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtalePiEquiv_apply_snd_fst (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    {M : P → Type*} (f : ∀ ν : P, M ν) (ν : localLocalPlaces s) :
    (connectedEtalePiEquiv s c M f).2.1 ν = f ν.1 := by rfl

/-- Third (connected-clean) projection of `connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtalePiEquiv_apply_snd_snd (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    {M : P → Type*} (f : ∀ ν : P, M ν) (ν : connectedCleanPlaces s) :
    (connectedEtalePiEquiv s c M f).2.2 ν = f ν.1 := by rfl

/-- Evaluation of the inverse connected–étale product equivalence on an étale place. -/
theorem connectedEtalePiEquiv_symm_apply_of_etale (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    {M : P → Type*} (t : (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1)) {ν : P} (het : IsEtaleSlope s ν) :
    (connectedEtalePiEquiv s c M).symm t ν = t.1 ⟨ν, het⟩ := by
  simp only [connectedEtalePiEquiv, Equiv.coe_fn_symm_mk, het, ↓reduceDIte]

/-- Evaluation of the inverse connected–étale product equivalence on a local-local place. -/
theorem connectedEtalePiEquiv_symm_apply_of_local (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    {M : P → Type*} (t : (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1)) {ν : P} (hll : IsLocalLocalSlope s ν) :
    (connectedEtalePiEquiv s c M).symm t ν = t.2.1 ⟨ν, hll⟩ := by
  have het : ¬ IsEtaleSlope s ν := fun h ↦ not_isLocalLocalSlope_of_isEtaleSlope h hll
  simp only [connectedEtalePiEquiv, Equiv.coe_fn_symm_mk, het, hll, ↓reduceDIte]

/-- Evaluation of the inverse connected–étale product equivalence on a connected-clean place. -/
theorem connectedEtalePiEquiv_symm_apply_of_clean (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    {M : P → Type*} (t : (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1)) {ν : P} (hcc : IsConnectedCleanSlope s ν) :
    (connectedEtalePiEquiv s c M).symm t ν = t.2.2 ⟨ν, hcc⟩ := by
  have het : ¬ IsEtaleSlope s ν := fun h ↦ not_isConnectedCleanSlope_of_isEtaleSlope h hcc
  have hll : ¬ IsLocalLocalSlope s ν :=
    fun h ↦ not_isConnectedCleanSlope_of_isLocalLocalSlope h hcc
  simp only [connectedEtalePiEquiv, Equiv.coe_fn_symm_mk, het, hll, ↓reduceDIte]

/-- Canonical three-factor ring isomorphism for a family of semirings $M$ under
`IsSlopeDuality`. -/
def connectedEtaleRingEquiv (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (M : P → Type*) [∀ ν, Semiring (M ν)] :
    (∀ ν : P, M ν) ≃+* (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1) :=
  { connectedEtalePiEquiv s c M with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Forward action of `connectedEtaleRingEquiv` agrees with `connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtaleRingEquiv_apply (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (M : P → Type*) [∀ ν, Semiring (M ν)] (f : ∀ ν : P, M ν) :
    connectedEtaleRingEquiv s c M f = connectedEtalePiEquiv s c M f := by rfl

/-- Inverse action of `connectedEtaleRingEquiv` agrees with the inverse of
`connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtaleRingEquiv_symm_apply (s : P → ℚ) (c : P → P) [IsSlopeDuality s c]
    (M : P → Type*) [∀ ν, Semiring (M ν)]
    (t : (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1)) :
    (connectedEtaleRingEquiv s c M).symm t = (connectedEtalePiEquiv s c M).symm t := by rfl

/-- Canonical three-factor $R$-linear equivalence for a family of $R$-modules $M$ over a semiring
$R$ under `IsSlopeDuality`. -/
def connectedEtaleLinearEquiv (R : Type*) [Semiring R] (s : P → ℚ) (c : P → P)
    [IsSlopeDuality s c] (M : P → Type*) [∀ ν, AddCommMonoid (M ν)] [∀ ν, Module R (M ν)] :
    (∀ ν : P, M ν) ≃ₗ[R] (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1) :=
  { connectedEtalePiEquiv s c M with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Forward action of `connectedEtaleLinearEquiv` agrees with `connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtaleLinearEquiv_apply (R : Type*) [Semiring R] (s : P → ℚ) (c : P → P)
    [IsSlopeDuality s c] (M : P → Type*) [∀ ν, AddCommMonoid (M ν)] [∀ ν, Module R (M ν)]
    (f : ∀ ν : P, M ν) :
    connectedEtaleLinearEquiv R s c M f = connectedEtalePiEquiv s c M f := by rfl

/-- Inverse action of `connectedEtaleLinearEquiv` agrees with the inverse of
`connectedEtalePiEquiv`. -/
@[simp, grind =]
lemma connectedEtaleLinearEquiv_symm_apply (R : Type*) [Semiring R] (s : P → ℚ) (c : P → P)
    [IsSlopeDuality s c] (M : P → Type*) [∀ ν, AddCommMonoid (M ν)] [∀ ν, Module R (M ν)]
    (t : (∀ ν : etalePlaces s, M ν.1) × (∀ ν : localLocalPlaces s, M ν.1) ×
      (∀ ν : connectedCleanPlaces s, M ν.1)) :
    (connectedEtaleLinearEquiv R s c M).symm t = (connectedEtalePiEquiv s c M).symm t := by rfl

end ConnectedEtaleSplitting

section HeightOnePrimeDivisors

open IsDedekindDomain

/-- Type of nonzero prime ideals $\mathfrak{p} \in \mathrm{HeightOneSpectrum}\,R$ containing a
given element $q \in R$. -/
abbrev PrimeDivisor (R : Type*) [CommRing R] (q : R) : Type _ :=
  {v : HeightOneSpectrum R // q ∈ v.asIdeal}

variable {R : Type*} [CommRing R]

/-- Every prime divisor $\nu$ of $q$ contains $q$ in its underlying prime ideal. -/
lemma PrimeDivisor.mem_asIdeal {q : R} (ν : PrimeDivisor R q) : q ∈ ν.1.asIdeal := ν.2

/-- Conjugation on `PrimeDivisor` induced by $\sigma : R \simeq+* R$ fixing $q$, via
`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv`. -/
def PrimeDivisor.conj (σ : R ≃+* R) {q : R} (hq : σ q = q) (ν : PrimeDivisor R q) :
    PrimeDivisor R q :=
  ⟨HeightOneSpectrum.equivOfRingEquiv σ ν.1, by
    change q ∈ Ideal.comap (σ.symm : R →+* R) ν.1.asIdeal
    rw [Ideal.mem_comap, RingHom.coe_coe, (RingEquiv.symm_apply_eq σ).mpr hq.symm]
    exact ν.2⟩

/-- Underlying `HeightOneSpectrum` of `PrimeDivisor.conj σ hq ν`. -/
@[grind =]
lemma PrimeDivisor.coe_conj (σ : R ≃+* R) {q : R} (hq : σ q = q) (ν : PrimeDivisor R q) :
    (ν.conj σ hq).1 = HeightOneSpectrum.equivOfRingEquiv σ ν.1 := by rfl

/-- Underlying ideal of `PrimeDivisor.conj σ hq ν`. -/
@[simp, grind =]
lemma PrimeDivisor.conj_asIdeal (σ : R ≃+* R) {q : R} (hq : σ q = q) (ν : PrimeDivisor R q) :
    (ν.conj σ hq).1.asIdeal = Ideal.map σ.toRingHom ν.1.asIdeal := by
  change Ideal.comap (σ.symm : R →+* R) ν.1.asIdeal = Ideal.map σ.toRingHom ν.1.asIdeal
  exact Ideal.comap_symm σ

/-- If $\sigma : R \simeq+* R$ is involutive and fixes $q$, `PrimeDivisor.conj σ hq` is too. -/
lemma PrimeDivisor.conj_involutive {σ : R ≃+* R} (hσ : Function.Involutive σ) {q : R}
    (hq : σ q = q) : Function.Involutive (PrimeDivisor.conj σ hq) := by
  intro ν
  apply Subtype.ext
  ext1
  rw [PrimeDivisor.conj_asIdeal, PrimeDivisor.conj_asIdeal, Ideal.map_map]
  have hcomp : σ.toRingHom.comp σ.toRingHom = RingHom.id R := RingHom.ext hσ
  rw [hcomp, Ideal.map_id]

/-- Applying `PrimeDivisor.conj` twice for an involutive ring automorphism returns the original
prime divisor. -/
lemma PrimeDivisor.conj_conj {σ : R ≃+* R} (hσ : Function.Involutive σ) {q : R} (hq : σ q = q)
    (ν : PrimeDivisor R q) : (ν.conj σ hq).conj σ hq = ν :=
  PrimeDivisor.conj_involutive hσ hq ν

/-- Ideal multiplicity $v_{\mathfrak{p}}(x) \in \mathbb{N}$ of $(x)$ at $\mathfrak{p} \ni q$. -/
noncomputable def PrimeDivisor.elemVal {q : R} (ν : PrimeDivisor R q) (x : R) : ℕ :=
  multiplicity ν.1.asIdeal (Ideal.span {x})

/-- Explicit ideal-multiplicity formula for `PrimeDivisor.elemVal`. -/
lemma PrimeDivisor.elemVal_def {q : R} (ν : PrimeDivisor R q) (x : R) :
    ν.elemVal x = multiplicity ν.1.asIdeal (Ideal.span {x}) := by rfl

private lemma multiplicity_map_ringEquiv (σ : R ≃+* R) (P I : Ideal R) :
    multiplicity (Ideal.map σ.toRingHom P) (Ideal.map σ.toRingHom I) = multiplicity P I := by
  let eI : Ideal R ≃* Ideal R :=
    { toFun := Ideal.map σ.toRingHom
      invFun := Ideal.map σ.symm.toRingHom
      left_inv := fun _ ↦ Ideal.map_of_equiv σ
      right_inv := fun _ ↦ Ideal.map_of_equiv σ.symm
      map_mul' := fun _ _ ↦ Ideal.map_mul _ _ _ }
  exact multiplicity_map_eq eI

/-- Under an involutive automorphism $\sigma : R \simeq+* R$ fixing $q$,
$v_{\sigma(\mathfrak{p})}(x) = v_{\mathfrak{p}}(\sigma(x))$ for every $x \in R$. -/
theorem PrimeDivisor.elemVal_conj {σ : R ≃+* R} (hσ : Function.Involutive σ) {q : R}
    (hq : σ q = q) (ν : PrimeDivisor R q) (x : R) :
    (ν.conj σ hq).elemVal x = ν.elemVal (σ x) := by
  rw [elemVal_def, elemVal_def, conj_asIdeal]
  have hspan : Ideal.span ({x} : Set R) = Ideal.map σ.toRingHom (Ideal.span {σ x}) := by
    rw [Ideal.map_span, Set.image_singleton]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hσ x]
  conv_lhs => rw [hspan]
  exact multiplicity_map_ringEquiv σ ν.1.asIdeal (Ideal.span {σ x})

/-- Rational Newton slope $s_{\pi, q}(\mathfrak{p}) = v_{\mathfrak{p}}(\pi) / v_{\mathfrak{p}}(q)$
at a prime divisor $\mathfrak{p}$ containing $q$. -/
noncomputable def PrimeDivisor.newtonSlope (π q : R) (ν : PrimeDivisor R q) : ℚ :=
  (ν.elemVal π : ℚ) / (ν.elemVal q : ℚ)

/-- Explicit quotient formula for `PrimeDivisor.newtonSlope`. -/
lemma PrimeDivisor.newtonSlope_def (π q : R) (ν : PrimeDivisor R q) :
    PrimeDivisor.newtonSlope π q ν = (ν.elemVal π : ℚ) / (ν.elemVal q : ℚ) := by rfl

/-- Residue ring isomorphism $R / \mathfrak{p} \simeq+* R / \sigma(\mathfrak{p})$ at conjugate
prime divisors. -/
noncomputable def PrimeDivisor.quotientConjRingEquiv (σ : R ≃+* R) {q : R} (hq : σ q = q)
    (ν : PrimeDivisor R q) : (R ⧸ ν.1.asIdeal) ≃+* (R ⧸ (ν.conj σ hq).1.asIdeal) :=
  Ideal.quotientEquiv ν.1.asIdeal (ν.conj σ hq).1.asIdeal σ (ν.conj_asIdeal σ hq)

/-- Explicit `Ideal.quotientEquiv` formula for `PrimeDivisor.quotientConjRingEquiv`. -/
lemma PrimeDivisor.quotientConjRingEquiv_def (σ : R ≃+* R) {q : R} (hq : σ q = q)
    (ν : PrimeDivisor R q) :
    ν.quotientConjRingEquiv σ hq =
      Ideal.quotientEquiv ν.1.asIdeal (ν.conj σ hq).1.asIdeal σ (ν.conj_asIdeal σ hq) := by rfl

/-- Evaluation of `PrimeDivisor.quotientConjRingEquiv` on quotient classes. -/
@[simp, grind =]
lemma PrimeDivisor.quotientConjRingEquiv_mk (σ : R ≃+* R) {q : R} (hq : σ q = q)
    (ν : PrimeDivisor R q) (x : R) :
    ν.quotientConjRingEquiv σ hq (Ideal.Quotient.mk ν.1.asIdeal x) =
      Ideal.Quotient.mk (ν.conj σ hq).1.asIdeal (σ x) := by rfl

/-- Evaluation of `(PrimeDivisor.quotientConjRingEquiv).symm` on quotient classes. -/
@[simp, grind =]
lemma PrimeDivisor.quotientConjRingEquiv_symm_mk (σ : R ≃+* R) {q : R} (hq : σ q = q)
    (ν : PrimeDivisor R q) (x : R) :
    (ν.quotientConjRingEquiv σ hq).symm (Ideal.Quotient.mk (ν.conj σ hq).1.asIdeal x) =
      Ideal.Quotient.mk ν.1.asIdeal (σ.symm x) := by rfl

/-- Conjugate prime divisors have equal residue ring cardinalities
$|R / \sigma(\mathfrak{p})| = |R / \mathfrak{p}|$. -/
theorem PrimeDivisor.natCard_quotient_conj (σ : R ≃+* R) {q : R} (hq : σ q = q)
    (ν : PrimeDivisor R q) :
    Nat.card (R ⧸ (ν.conj σ hq).1.asIdeal) = Nat.card (R ⧸ ν.1.asIdeal) :=
  Nat.card_congr (ν.quotientConjRingEquiv σ hq).symm.toEquiv

end HeightOnePrimeDivisors

section DedekindPrimeRealization

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- In a Dedekind domain $R$, every prime divisor $\mathfrak{p}$ of a nonzero $q \in R$ has strictly
positive valuation $v_{\mathfrak{p}}(q) > 0$. -/
theorem PrimeDivisor.elemVal_pos_self {q : R} (hq : q ≠ 0) (ν : PrimeDivisor R q) :
    0 < ν.elemVal q := by
  have hI : Ideal.span ({q} : Set R) ≠ 0 := by
    simpa only [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hq
  have hfin := FiniteMultiplicity.of_prime_left ν.1.prime hI
  have hdvd : ν.1.asIdeal ∣ Ideal.span ({q} : Set R) := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact ν.2
  exact Nat.pos_of_ne_zero fun h0 ↦ (multiplicity_eq_zero hfin).mp h0 hdvd

private lemma PrimeDivisor.elemVal_eq_zero_of_notMem {q x : R} (hx : x ≠ 0) (ν : PrimeDivisor R q)
    (hnot : x ∉ ν.1.asIdeal) : ν.elemVal x = 0 := by
  have hI : Ideal.span ({x} : Set R) ≠ 0 := by
    simpa only [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  rw [elemVal_def, multiplicity_eq_zero (FiniteMultiplicity.of_prime_left ν.1.prime hI),
    Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hnot

private lemma PrimeDivisor.elemVal_mul {q x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (ν : PrimeDivisor R q) :
    ν.elemVal (x * y) = ν.elemVal x + ν.elemVal y := by
  have hxy : Ideal.span ({x * y} : Set R) ≠ 0 := by
    simpa only [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using mul_ne_zero hx hy
  have hfin : FiniteMultiplicity ν.1.asIdeal (Ideal.span {x} * Ideal.span {y}) := by
    rw [Ideal.span_singleton_mul_span_singleton]
    exact FiniteMultiplicity.of_prime_left ν.1.prime hxy
  rw [elemVal_def, elemVal_def, elemVal_def, ← Ideal.span_singleton_mul_span_singleton]
  exact multiplicity_mul ν.1.prime hfin

/-- Frobenius–Verschiebung valuation duality: in a Dedekind domain $R$, if $\pi \cdot \sigma(\pi) =
q$ with $q \ne 0$ and $\sigma(q) = q$ for an involutive automorphism $\sigma$, then
$v_{\mathfrak{p}}(\pi) + v_{\sigma(\mathfrak{p})}(\pi) = v_{\mathfrak{p}}(q)$ for every
$\mathfrak{p} \mid q$. -/
theorem PrimeDivisor.elemVal_add_conj_eq {σ : R ≃+* R} (hσ : Function.Involutive σ) {π q : R}
    (hq0 : q ≠ 0) (hq_fix : σ q = q) (hnorm : π * σ π = q) (ν : PrimeDivisor R q) :
    ν.elemVal π + (ν.conj σ hq_fix).elemVal π = ν.elemVal q := by
  have hπ0 : π ≠ 0 := left_ne_zero_of_mul (hnorm ▸ hq0)
  have hσπ0 : σ π ≠ 0 := right_ne_zero_of_mul (hnorm ▸ hq0)
  rw [ν.elemVal_conj hσ hq_fix π, ← PrimeDivisor.elemVal_mul hπ0 hσπ0 ν, hnorm]

/-- Dedekind realization theorem: for any Dedekind domain $R$, involutive automorphism
$\sigma : R \simeq+* R$, and elements $\pi, q \in R$ with $q \ne 0$, $\sigma(q) = q$, and
$\pi \cdot \sigma(\pi) = q$, the Dedekind Newton slope `PrimeDivisor.newtonSlope π q` and
`PrimeDivisor.conj σ hq_fix` satisfy `IsSlopeDuality`. -/
theorem isSlopeDuality_primeDivisor {σ : R ≃+* R} (hσ : Function.Involutive σ) {π q : R}
    (hq0 : q ≠ 0) (hq_fix : σ q = q) (hnorm : π * σ π = q) :
    IsSlopeDuality (PrimeDivisor.newtonSlope π q) (PrimeDivisor.conj σ hq_fix) where
  involutive := PrimeDivisor.conj_involutive hσ hq_fix
  slope_nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  slope_add_conj ν := by
    rw [PrimeDivisor.newtonSlope_def, PrimeDivisor.newtonSlope_def]
    have hq_conj : (ν.conj σ hq_fix).elemVal q = ν.elemVal q := by
      rw [ν.elemVal_conj hσ hq_fix q, hq_fix]
    rw [hq_conj, ← add_div, ← Nat.cast_add, ν.elemVal_add_conj_eq hσ hq0 hq_fix hnorm]
    exact div_self (Nat.cast_ne_zero.mpr (ν.elemVal_pos_self hq0).ne')

end DedekindPrimeRealization

section GaussianIntWitnesses

open IsDedekindDomain

private def modFivePlusHom : GaussianInt →+* ZMod 5 where
  toFun z := (z.re - 2 * z.im : ℤ)
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := rfl
    linear_combination -(x.im * y.im) * h5
  map_add' x y := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add]
    push_cast
    ring

private lemma ker_modFivePlusHom_eq_span :
    RingHom.ker modFivePlusHom = Ideal.span ({(⟨2, 1⟩ : GaussianInt)} : Set GaussianInt) := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change ((z.re - 2 * z.im : ℤ) : ZMod 5) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨2 * k + z.im, -k⟩, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · subst hw
    refine ⟨-w.im, ?_⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

private lemma isMaximal_span_two_add_I :
    (Ideal.span ({(⟨2, 1⟩ : GaussianInt)} : Set GaussianInt)).IsMaximal := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← ker_modFivePlusHom_eq_span]
  have hsurj : Function.Surjective modFivePlusHom := fun x ↦ ⟨⟨x.val, 0⟩, by
    change ((x.val - 2 * 0 : ℤ) : ZMod 5) = x
    simp⟩
  exact Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField (ZMod 5))
      (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv)

private def gaussianPrimeFivePlus : PrimeDivisor GaussianInt 5 :=
  ⟨⟨Ideal.span {⟨2, 1⟩}, isMaximal_span_two_add_I.isPrime, fun h ↦ by
      have hmem : (⟨2, 1⟩ : GaussianInt) ∈ Ideal.span ({⟨2, 1⟩} : Set GaussianInt) :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [h, Ideal.mem_bot] at hmem
      exact absurd (congrArg Zsqrtd.re hmem) (by decide)⟩,
    Ideal.mem_span_singleton.mpr ⟨⟨2, -1⟩, by ext <;> decide⟩⟩

private def gaussianPrimeFiveMinus : PrimeDivisor GaussianInt 5 :=
  gaussianPrimeFivePlus.conj starRingAut (by simp)

/-- In $\mathbb{Z}[i]$, the conjugate prime ideals $(2 + i)\mathbb{Z}[i]$ and
$(2 - i)\mathbb{Z}[i]$ above $5$ are distinct. -/
theorem span_gaussianInt_two_add_I_ne_span_two_sub_I :
    Ideal.span ({(⟨2, 1⟩ : GaussianInt)} : Set GaussianInt) ≠ Ideal.span {⟨2, -1⟩} := fun h ↦ by
  have hmem : (⟨2, -1⟩ : GaussianInt) ∈ Ideal.span ({(⟨2, 1⟩ : GaussianInt)} : Set GaussianInt) :=
    h ▸ Ideal.subset_span (Set.mem_singleton _)
  have hker : modFivePlusHom ⟨2, -1⟩ = 0 := by rwa [← RingHom.mem_ker, ker_modFivePlusHom_eq_span]
  exact absurd hker (by decide)

/-- `PrimeDivisor GaussianInt 5` above $5 = (2 + i)(2 - i)$ in $\mathbb{Z}[i]$ is nontrivial. -/
theorem nontrivial_primeDivisor_gaussianInt_five : Nontrivial (PrimeDivisor GaussianInt 5) := by
  refine ⟨gaussianPrimeFivePlus, gaussianPrimeFiveMinus, fun h ↦
    span_gaussianInt_two_add_I_ne_span_two_sub_I ?_⟩
  have h1 := congrArg (fun ν : PrimeDivisor GaussianInt 5 ↦ ν.1.asIdeal) h
  rw [gaussianPrimeFiveMinus, PrimeDivisor.conj_asIdeal] at h1
  change Ideal.span _ = Ideal.map _ (Ideal.span _) at h1
  rw [Ideal.map_span, Set.image_singleton] at h1
  exact h1.trans (congrArg (fun x ↦ Ideal.span {x}) (by simp))

/-- In $\mathbb{Z}[i]$, the Weil integer $\pi = 2 + i$ of norm $q = 5$ has an ordinary Newton
slope profile across all prime ideals dividing $5$. -/
theorem isOrdinarySlope_gaussianInt_two_add_I :
    IsOrdinarySlope (PrimeDivisor.newtonSlope (⟨2, 1⟩ : GaussianInt) 5) := by
  have h5_ne : (5 : GaussianInt) ≠ 0 := by decide
  have h5_fix : (starRingAut : RingAut GaussianInt) 5 = 5 := by simp
  have hnorm : (⟨2, 1⟩ : GaussianInt) * (starRingAut : RingAut GaussianInt) ⟨2, 1⟩ = 5 := by
    rw [starRingAut_apply]
    ext <;> decide
  let instDuality : IsSlopeDuality (PrimeDivisor.newtonSlope (⟨2, 1⟩ : GaussianInt) 5)
      (PrimeDivisor.conj starRingAut h5_fix) :=
    isSlopeDuality_primeDivisor star_involutive h5_ne h5_fix hnorm
  rw [isOrdinarySlope_iff_etale_or_clean _ (PrimeDivisor.conj starRingAut h5_fix)]
  intro ν
  by_cases hmem : (⟨2, 1⟩ : GaussianInt) ∈ ν.1.asIdeal
  · right
    have hle : gaussianPrimeFivePlus.1.asIdeal ≤ ν.1.asIdeal :=
      (Ideal.span_singleton_le_iff_mem ν.1.asIdeal).mpr hmem
    have heq : gaussianPrimeFivePlus.1.asIdeal = ν.1.asIdeal :=
      isMaximal_span_two_add_I.eq_of_le ν.1.isPrime.ne_top hle
    have hnot : (⟨2, -1⟩ : GaussianInt) ∉ ν.1.asIdeal := by
      have hplus : gaussianPrimeFivePlus.1.asIdeal = Ideal.span {⟨2, 1⟩} := rfl
      rw [← heq, hplus, ← ker_modFivePlusHom_eq_span, RingHom.mem_ker]
      decide
    have hval_bar : ν.elemVal ((starRingAut : RingAut GaussianInt) ⟨2, 1⟩) = 0 := by
      have hst : (starRingAut : RingAut GaussianInt) ⟨2, 1⟩ = ⟨2, -1⟩ := by
        rw [starRingAut_apply]
        rfl
      rw [hst]
      exact PrimeDivisor.elemVal_eq_zero_of_notMem (by decide) ν hnot
    have hadd := ν.elemVal_add_conj_eq star_involutive h5_ne h5_fix hnorm
    rw [ν.elemVal_conj star_involutive h5_fix, hval_bar, add_zero] at hadd
    rw [isConnectedCleanSlope_iff, PrimeDivisor.newtonSlope_def, hadd]
    exact div_self (Nat.cast_ne_zero.mpr (ν.elemVal_pos_self h5_ne).ne')
  · left
    rw [isEtaleSlope_iff, PrimeDivisor.newtonSlope_def,
      PrimeDivisor.elemVal_eq_zero_of_notMem (by decide) ν hmem, Nat.cast_zero, zero_div]

private def modTwoHom : GaussianInt →+* ZMod 2 where
  toFun z := (z.re + z.im : ℤ)
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination -(x.im * y.im) * h2
  map_add' x y := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add]
    push_cast
    ring

/-- The prime divisor type `PrimeDivisor GaussianInt 2` above $2 = (1 + i)(1 - i)$ in
$\mathbb{Z}[i]$ is nonempty (witnessed by $\ker(a + b i \mapsto a + b \bmod 2)$), ensuring
`hasPRankZeroSlope_gaussianInt_one_add_I` is non-vacuous. -/
theorem nonempty_primeDivisor_gaussianInt_two :
    Nonempty (PrimeDivisor GaussianInt 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨⟨RingHom.ker modTwoHom, RingHom.ker_isPrime modTwoHom, fun h ↦ ?_⟩,
    RingHom.mem_ker.mpr rfl⟩⟩
  have hmem : (⟨1, 1⟩ : GaussianInt) ∈ RingHom.ker modTwoHom := RingHom.mem_ker.mpr rfl
  rw [h, Ideal.mem_bot] at hmem
  exact absurd (congrArg Zsqrtd.re hmem) (by decide)

/-- Every prime divisor $\mathfrak{p}$ of $2$ in $\mathbb{Z}[i]$ has slope $s_{1 + i, 2} = 1/2$. -/
theorem newtonSlope_gaussianInt_one_add_I (ν : PrimeDivisor GaussianInt 2) :
    PrimeDivisor.newtonSlope (⟨1, 1⟩ : GaussianInt) 2 ν = 1 / 2 := by
  have h2_ne : (2 : GaussianInt) ≠ 0 := by decide
  have h2_fix : (starRingAut : RingAut GaussianInt) 2 = 2 := by simp
  have hnorm : (⟨1, 1⟩ : GaussianInt) * (starRingAut : RingAut GaussianInt) ⟨1, 1⟩ = 2 := by
    rw [starRingAut_apply]
    ext <;> decide
  let instDuality : IsSlopeDuality (PrimeDivisor.newtonSlope (⟨1, 1⟩ : GaussianInt) 2)
      (PrimeDivisor.conj starRingAut h2_fix) :=
    isSlopeDuality_primeDivisor star_involutive h2_ne h2_fix hnorm
  have hstar_mem : ∀ z ∈ ν.1.asIdeal, star z ∈ ν.1.asIdeal := fun z hz ↦ by
    have hdiff : z - star z = (⟨0, 2⟩ : GaussianInt) * ⟨z.im, 0⟩ := by
      ext <;> simp only [Zsqrtd.re_sub, Zsqrtd.re_star, Zsqrtd.re_mul, Zsqrtd.im_sub,
        Zsqrtd.im_star, Zsqrtd.im_mul] <;> ring
    have h2mem : (⟨0, 2⟩ : GaussianInt) ∈ ν.1.asIdeal := by
      have heq : (⟨0, 2⟩ : GaussianInt) = ⟨0, 1⟩ * 2 := by ext <;> decide
      rw [heq]
      exact ν.1.asIdeal.mul_mem_left _ ν.2
    have hsub : z - star z ∈ ν.1.asIdeal := hdiff ▸ ν.1.asIdeal.mul_mem_right _ h2mem
    simpa only [sub_sub_cancel] using ν.1.asIdeal.sub_mem hz hsub
  have hconj_eq : ν.conj starRingAut h2_fix = ν := by
    apply Subtype.ext
    ext1
    rw [PrimeDivisor.conj_asIdeal]
    refine le_antisymm ?_ fun z hz ↦ ?_
    · rw [Ideal.map_le_iff_le_comap]
      exact fun z hz ↦ hstar_mem z hz
    · have hst : (starRingAut : RingAut GaussianInt) (star z) = z := by
        rw [starRingAut_apply, star_star]
      rw [← hst]
      exact Ideal.mem_map_of_mem _ (hstar_mem z hz)
  have hsum := instDuality.slope_add_conj ν
  rw [hconj_eq] at hsum
  linarith

/-- In $\mathbb{Z}[i]$, the ramified Weil integer $\pi = 1 + i$ of norm $q = 2$ has $p$-rank zero
(every prime dividing $2$ has local-local slope $1/2$). -/
theorem hasPRankZeroSlope_gaussianInt_one_add_I :
    HasPRankZeroSlope (PrimeDivisor.newtonSlope (⟨1, 1⟩ : GaussianInt) 2) := by
  rw [hasPRankZeroSlope_iff, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun ν h ↦ by
      rw [mem_etalePlaces_iff, newtonSlope_gaussianInt_one_add_I] at h
      norm_num at h,
    fun ν h ↦ by
      rw [mem_connectedCleanPlaces_iff, newtonSlope_gaussianInt_one_add_I] at h
      norm_num at h⟩

end GaussianIntWitnesses

end PaperLib.NumberTheory.RingOfIntegers
