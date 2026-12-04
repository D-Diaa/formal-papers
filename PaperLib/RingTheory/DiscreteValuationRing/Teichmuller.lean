/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.Henselian.Teichmuller

/-!
# Residue Systems, Teichmüller Representatives, and Truncated $\pi$-Adic Expansions

This module develops systems of residue representatives $\tau : k_S \to S$ and multiplicative
(Teichmüller) systems of residue representatives on a commutative local ring $S$ with residue field
$k_S = S / \mathfrak{m}_S$. It bridges `TauCeti.teichmuller` to construct the canonical
multiplicative Teichmüller system on any Henselian local ring with finite residue field, constructs
the constant-series Teichmüller embedding on $F\llbracket X \rrbracket$, and proves existence and
uniqueness of length-$k$ truncated $\pi$-adic digit expansions modulo $\mathfrak{m}_S^k$ in $S$ and
in indexed function spaces $G \to S$, together with congruence invariance of operator ranges modulo
$\mathfrak{m}_S^k$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IsLocalRing.IsResidueSystem`, `PaperLib.IsLocalRing.residueSystem`,
  `PaperLib.IsLocalRing.IsMultiplicativeResidueSystem`: systems of residue representatives and
  multiplicative (Teichmüller) systems of residue representatives on commutative local rings.
* `PaperLib.IsLocalRing.henselianTeichmullerSystem`, `PaperLib.PowerSeries.teichmullerRep`:
  canonical multiplicative Teichmüller systems on Henselian local rings with finite residue field
  (bridging `TauCeti.teichmuller`) and on formal power series rings $F\llbracket X \rrbracket$.
* `PaperLib.IsLocalRing.piDigitSum`, `PaperLib.IsLocalRing.piDigits`: truncated $\pi$-adic digit
  sums and canonical length-$k$ digit tuples modulo $\mathfrak{m}_S^k$.
* `PaperLib.IsLocalRing.funPiDigitSum`, `PaperLib.IsLocalRing.funPiDigits`: pointwise $\pi$-adic
  digit sums and canonical coefficientwise digit families in $G \to S$.

## Main results

* `PaperLib.LinearMap.sup_range_eq_of_sub_mem`: congruence invariance
  $\mathrm{im}(f) + P = \mathrm{im}(f') + P$ for $R$-linear maps congruent modulo a submodule $P$.
* `PaperLib.IsLocalRing.isMultiplicativeResidueSystem_henselianTeichmullerSystem`,
  `PaperLib.PowerSeries.isMultiplicativeResidueSystem`: multiplicativity of the Henselian
  Teichmüller lift and of the constant-series embedding on $F\llbracket X \rrbracket$.
* `PaperLib.IsLocalRing.piDigitSum_succ`, `PaperLib.IsLocalRing.isUnit_piDigitSum`,
  `PaperLib.IsLocalRing.piDigitSum_eq_of_dvd_sub_of_isRegular`,
  `PaperLib.IsLocalRing.existsUnique_piDigitSum_sub_mem_pow`: Horner recurrence, unit criterion,
  regularity-based digit uniqueness, and unique truncated $\pi$-adic expansions modulo
  $\mathfrak{m}_S^k$.
* `PaperLib.IsLocalRing.existsUnique_funPiDigitSum_sub_mem_pow`,
  `PaperLib.IsLocalRing.sup_range_sum_funPiDigitSum_eq`: unique pointwise truncated $\pi$-adic
  expansions in $G \to S$ and operator-image congruence modulo $\mathfrak{m}_S^k$.

## References

* J.-P. Serre, *Local Fields* (1979), Springer, Ch. II, §4, doi:10.1007/978-1-4757-5673-9,
  ISBN 978-0-387-90424-5.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer, Ch. II, §5,
  doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* O. Teichmüller, *Diskret bewertete perfekte Körper mit unvollkommenem Restklassenkörper*,
  J. Reine Angew. Math. 176 (1937), 141–152, doi:10.1515/crll.1937.176.141.
* M. Hazewinkel, *Formal Groups and Applications* (2012, orig. 1978), American Mathematical
  Society, doi:10.1090/chel/375.

## Tags

local ring, discrete valuation ring, Teichmüller representative, residue system, pi-adic expansion
-/

public section

namespace PaperLib

/-! ### 1. Congruence invariance of linear operator ranges -/

namespace LinearMap

section RangeCongruence

/-- If two $R$-linear maps $f, f' : M \to_R N$ are congruent modulo a submodule $P \le N$ in the
sense that $\forall x \in M,\ f(x) - f'(x) \in P$, then $\mathrm{im}(f) + P = \mathrm{im}(f') + P$.
-/
theorem sup_range_eq_of_sub_mem {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f f' : M →ₗ[R] N) (P : Submodule R N) (hsub : ∀ x : M, f x - f' x ∈ P) :
    _root_.LinearMap.range f ⊔ P = _root_.LinearMap.range f' ⊔ P := by
  ext y
  simp only [Submodule.mem_sup, _root_.LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, p, hp, rfl⟩
    refine ⟨f' x, ⟨x, rfl⟩, (f x - f' x) + p, P.add_mem (hsub x) hp, ?_⟩
    abel
  · rintro ⟨_, ⟨x, rfl⟩, p, hp, rfl⟩
    refine ⟨f x, ⟨x, rfl⟩, p - (f x - f' x), P.sub_mem hp (hsub x), ?_⟩
    abel

end RangeCongruence

end LinearMap

/-! ### 2. Residue systems and multiplicative Teichmüller lifts -/

namespace IsLocalRing

section ResidueSystems

variable (S : Type*) [CommRing S] [_root_.IsLocalRing S]

/-- A map $\tau : k_S \to S$ from the residue field $k_S = S / \mathfrak{m}_S$ of a commutative
local ring $S$ is a *system of residue representatives* if $\tau(0) = 0$ and
$\overline{\tau(a)} = a$ for all $a \in k_S$. -/
@[expose]
def IsResidueSystem (rep : _root_.IsLocalRing.ResidueField S → S) : Prop :=
  rep 0 = 0 ∧ ∀ a : _root_.IsLocalRing.ResidueField S, _root_.IsLocalRing.residue S (rep a) = a

/-- Definitional unfolding of `PaperLib.IsLocalRing.IsResidueSystem`. -/
theorem isResidueSystem_def (rep : _root_.IsLocalRing.ResidueField S → S) :
    IsResidueSystem S rep =
      (rep 0 = 0 ∧
        ∀ a : _root_.IsLocalRing.ResidueField S, _root_.IsLocalRing.residue S (rep a) = a) :=
  rfl

/-- Characterization of systems of residue representatives. -/
theorem isResidueSystem_iff (rep : _root_.IsLocalRing.ResidueField S → S) :
    IsResidueSystem S rep ↔
      rep 0 = 0 ∧
        ∀ a : _root_.IsLocalRing.ResidueField S, _root_.IsLocalRing.residue S (rep a) = a :=
  Iff.rfl

/-- A map $\tau : k_S \to S$ is a *multiplicative* (or *Teichmüller*) *system of residue
representatives* if it is a system of residue representatives satisfying $\tau(1) = 1$ and
$\tau(a b) = \tau(a) \tau(b)$ for all $a, b \in k_S$. -/
@[expose]
def IsMultiplicativeResidueSystem (rep : _root_.IsLocalRing.ResidueField S → S) : Prop :=
  IsResidueSystem S rep ∧ rep 1 = 1 ∧
    ∀ a b : _root_.IsLocalRing.ResidueField S, rep (a * b) = rep a * rep b

/-- Definitional unfolding of `PaperLib.IsLocalRing.IsMultiplicativeResidueSystem`. -/
theorem isMultiplicativeResidueSystem_def (rep : _root_.IsLocalRing.ResidueField S → S) :
    IsMultiplicativeResidueSystem S rep =
      (IsResidueSystem S rep ∧ rep 1 = 1 ∧
        ∀ a b : _root_.IsLocalRing.ResidueField S, rep (a * b) = rep a * rep b) :=
  rfl

/-- Characterization of multiplicative systems of residue representatives. -/
theorem isMultiplicativeResidueSystem_iff (rep : _root_.IsLocalRing.ResidueField S → S) :
    IsMultiplicativeResidueSystem S rep ↔
      IsResidueSystem S rep ∧ rep 1 = 1 ∧
        ∀ a b : _root_.IsLocalRing.ResidueField S, rep (a * b) = rep a * rep b :=
  Iff.rfl

variable {S}

/-- A system of residue representatives sends $0$ to $0$. -/
theorem IsResidueSystem.map_zero {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsResidueSystem S rep) : rep 0 = 0 :=
  hrep.1

/-- A system of residue representatives is a right inverse to the residue homomorphism. -/
theorem IsResidueSystem.residue_apply {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsResidueSystem S rep) (a : _root_.IsLocalRing.ResidueField S) :
    _root_.IsLocalRing.residue S (rep a) = a :=
  hrep.2 a

/-- Any two representatives in a system of residue representatives that are congruent modulo
$\mathfrak{m}_S$ correspond to equal residue classes. -/
theorem IsResidueSystem.eq_of_sub_mem_maximalIdeal {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsResidueSystem S rep) {a b : _root_.IsLocalRing.ResidueField S}
    (h : rep a - rep b ∈ _root_.IsLocalRing.maximalIdeal S) :
    a = b := by
  have hres : _root_.IsLocalRing.residue S (rep a - rep b) = 0 :=
    (_root_.IsLocalRing.residue_eq_zero_iff (rep a - rep b)).mpr h
  rw [map_sub, hrep.residue_apply a, hrep.residue_apply b, sub_eq_zero] at hres
  exact hres

/-- Every multiplicative system of residue representatives is a system of residue representatives.
-/
theorem IsMultiplicativeResidueSystem.isResidueSystem
    {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsMultiplicativeResidueSystem S rep) : IsResidueSystem S rep :=
  hrep.1

/-- A multiplicative system of residue representatives sends $0$ to $0$. -/
theorem IsMultiplicativeResidueSystem.map_zero {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsMultiplicativeResidueSystem S rep) : rep 0 = 0 :=
  hrep.1.1

/-- A multiplicative system of residue representatives is a right inverse to the residue map. -/
theorem IsMultiplicativeResidueSystem.residue_apply {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsMultiplicativeResidueSystem S rep) (a : _root_.IsLocalRing.ResidueField S) :
    _root_.IsLocalRing.residue S (rep a) = a :=
  hrep.1.2 a

/-- A multiplicative system of residue representatives sends $1$ to $1$. -/
theorem IsMultiplicativeResidueSystem.map_one {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsMultiplicativeResidueSystem S rep) : rep 1 = 1 :=
  hrep.2.1

/-- A multiplicative system of residue representatives preserves multiplication. -/
theorem IsMultiplicativeResidueSystem.map_mul {rep : _root_.IsLocalRing.ResidueField S → S}
    (hrep : IsMultiplicativeResidueSystem S rep) (a b : _root_.IsLocalRing.ResidueField S) :
    rep (a * b) = rep a * rep b :=
  hrep.2.2 a b

variable (S)

/-- Every commutative local ring $S$ admits a system of residue representatives
$\tau : k_S \to S$ with $\tau(0) = 0$. -/
theorem exists_isResidueSystem :
    ∃ rep : _root_.IsLocalRing.ResidueField S → S, IsResidueSystem S rep := by
  classical
  refine ⟨fun a ↦ if a = 0 then 0 else Classical.choose (_root_.IsLocalRing.residue_surjective a),
    by simp, fun a ↦ ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    exact Classical.choose_spec (_root_.IsLocalRing.residue_surjective a)

/-- Chosen system of residue representatives $\tau : k_S \to S$ for a commutative local ring $S$,
normalized by $\tau(0) = 0$ and $\overline{\tau(a)} = a$ for all $a \in k_S$. -/
noncomputable def residueSystem : _root_.IsLocalRing.ResidueField S → S :=
  (exists_isResidueSystem S).choose

/-- Definitional unfolding of `PaperLib.IsLocalRing.residueSystem`. -/
theorem residueSystem_def :
    residueSystem S = (exists_isResidueSystem S).choose := by
  rfl

/-- For any commutative local ring $S$, its chosen section $k_S \to S$ is a system of residue
representatives. -/
theorem isResidueSystem_residueSystem :
    IsResidueSystem S (residueSystem S) :=
  (exists_isResidueSystem S).choose_spec

/-- The chosen system of residue representatives of a local ring $S$ sends $0 \mapsto 0$. -/
@[simp, grind =]
theorem residueSystem_zero :
    residueSystem S 0 = 0 :=
  (isResidueSystem_residueSystem S).map_zero

/-- The chosen system of residue representatives of a local ring $S$ is a right inverse to the
residue homomorphism $S \to k_S$. -/
@[simp, grind =]
theorem residue_residueSystem (a : _root_.IsLocalRing.ResidueField S) :
    _root_.IsLocalRing.residue S (residueSystem S a) = a :=
  (isResidueSystem_residueSystem S).residue_apply a

/-- The constant zero map $k_S \to S$ is not a system of residue representatives on a local ring
$S$. -/
theorem not_isResidueSystem_zero :
    ¬ IsResidueSystem S (fun _ ↦ (0 : S)) := by
  rintro ⟨_, h⟩
  have h1 := h 1
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- Every commutative local ring $S$ admits a map $k_S \to S$ that is not a system of residue
representatives. -/
theorem exists_not_isResidueSystem :
    ∃ rep : _root_.IsLocalRing.ResidueField S → S, ¬ IsResidueSystem S rep :=
  ⟨fun _ ↦ 0, not_isResidueSystem_zero S⟩

/-- The constant zero map $k_S \to S$ is not a multiplicative system of residue representatives on
a local ring $S$. -/
theorem not_isMultiplicativeResidueSystem_zero :
    ¬ IsMultiplicativeResidueSystem S (fun _ ↦ (0 : S)) := fun h ↦
  not_isResidueSystem_zero S h.isResidueSystem

/-- Every commutative local ring $S$ admits a map $k_S \to S$ that is not a multiplicative system
of residue representatives. -/
theorem exists_not_isMultiplicativeResidueSystem :
    ∃ rep : _root_.IsLocalRing.ResidueField S → S, ¬ IsMultiplicativeResidueSystem S rep :=
  ⟨fun _ ↦ 0, not_isMultiplicativeResidueSystem_zero S⟩

end ResidueSystems

section HenselianTeichmuller

variable (S : Type*) [CommRing S] [HenselianLocalRing S]
  [Finite (_root_.IsLocalRing.ResidueField S)]

/-- Canonical multiplicative Teichmüller system of residue representatives on a Henselian local
ring $S$ with finite residue field $k_S$, extending `TauCeti.teichmuller S : k_Sˣ →* Sˣ` by
$0 \mapsto 0$. -/
noncomputable def henselianTeichmullerSystem (a : _root_.IsLocalRing.ResidueField S) : S := by
  classical
  exact if ha : a = 0 then 0 else (TauCeti.teichmuller S (Units.mk0 a ha) : S)

/-- The Henselian Teichmüller system maps $0$ to $0$. -/
@[simp, grind =]
theorem henselianTeichmullerSystem_zero :
    henselianTeichmullerSystem S 0 = 0 := by
  simp [henselianTeichmullerSystem]

/-- On any unit $u \in k_S^\times$, `henselianTeichmullerSystem` agrees with
`TauCeti.teichmuller S u`. -/
@[simp, grind =]
theorem henselianTeichmullerSystem_coe_unit (u : (_root_.IsLocalRing.ResidueField S)ˣ) :
    henselianTeichmullerSystem S (u : _root_.IsLocalRing.ResidueField S) =
      (TauCeti.teichmuller S u : S) := by
  simp only [henselianTeichmullerSystem, Units.ne_zero, ↓reduceDIte]
  congr 2
  ext
  rfl

/-- The Henselian Teichmüller system is a right inverse to reduction modulo $\mathfrak{m}_S$. -/
@[simp, grind =]
theorem residue_henselianTeichmullerSystem (a : _root_.IsLocalRing.ResidueField S) :
    _root_.IsLocalRing.residue S (henselianTeichmullerSystem S a) = a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← Units.val_mk0 ha, henselianTeichmullerSystem_coe_unit, TauCeti.residue_teichmuller]

/-- On any Henselian local ring $S$ with finite residue field, `henselianTeichmullerSystem S` is a
multiplicative system of residue representatives. -/
theorem isMultiplicativeResidueSystem_henselianTeichmullerSystem :
    IsMultiplicativeResidueSystem S (henselianTeichmullerSystem S) := by
  refine ⟨⟨henselianTeichmullerSystem_zero S, residue_henselianTeichmullerSystem S⟩, ?_, ?_⟩
  · simpa only [Units.val_one, map_one] using henselianTeichmullerSystem_coe_unit S 1
  · intro a b
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hu : a = (Units.mk0 a ha : _root_.IsLocalRing.ResidueField S) :=
          (Units.val_mk0 ha).symm
        have hv : b = (Units.mk0 b hb : _root_.IsLocalRing.ResidueField S) :=
          (Units.val_mk0 hb).symm
        rw [hu, hv, ← Units.val_mul, henselianTeichmullerSystem_coe_unit,
          henselianTeichmullerSystem_coe_unit, henselianTeichmullerSystem_coe_unit,
          map_mul, Units.val_mul]

end HenselianTeichmuller

end IsLocalRing

/-! ### 3. Teichmüller representatives on formal power series rings -/

namespace PowerSeries

/-- For a field $F$, the canonical constant-coefficient Teichmüller embedding of the residue field
of $F\llbracket X \rrbracket$ into $F\llbracket X \rrbracket$. -/
@[expose]
noncomputable def teichmullerRep (F : Type*) [Field F] :
    _root_.IsLocalRing.ResidueField (_root_.PowerSeries F) →+* _root_.PowerSeries F :=
  (_root_.PowerSeries.C (R := F)).comp
    (_root_.PowerSeries.residueFieldOfPowerSeries (k := F)).toRingHom

/-- Definitional unfolding of `PaperLib.PowerSeries.teichmullerRep`. -/
theorem teichmullerRep_def (F : Type*) [Field F] :
    teichmullerRep F =
      (_root_.PowerSeries.C (R := F)).comp
        (_root_.PowerSeries.residueFieldOfPowerSeries (k := F)).toRingHom :=
  rfl

/-- The Teichmüller representative of the residue class of $f \in F\llbracket X \rrbracket$ is the
constant power series equal to the constant coefficient of $f$. -/
@[simp, grind =]
theorem teichmullerRep_residue (F : Type*) [Field F] (f : _root_.PowerSeries F) :
    teichmullerRep F (_root_.IsLocalRing.residue (_root_.PowerSeries F) f) =
      _root_.PowerSeries.C (_root_.PowerSeries.constantCoeff f) :=
  rfl

/-- For any field $F$, the constant-coefficient embedding of the residue field of
$F\llbracket X \rrbracket$ into $F\llbracket X \rrbracket$ is a multiplicative system of residue
representatives. -/
theorem isMultiplicativeResidueSystem (F : Type*) [Field F] :
    IsLocalRing.IsMultiplicativeResidueSystem (_root_.PowerSeries F) (teichmullerRep F) := by
  refine ⟨⟨map_zero _, fun a ↦ ?_⟩, map_one _, map_mul _⟩
  obtain ⟨f, rfl⟩ := _root_.IsLocalRing.residue_surjective a
  rw [teichmullerRep_residue]
  apply (_root_.PowerSeries.residueFieldOfPowerSeries (k := F)).injective
  exact _root_.PowerSeries.constantCoeff_C (_root_.PowerSeries.constantCoeff f)

/-- For any field $F$, the discrete valuation ring $F\llbracket X \rrbracket$ admits a
multiplicative system of residue representatives. -/
theorem exists_isMultiplicativeResidueSystem (F : Type*) [Field F] :
    ∃ rep : _root_.IsLocalRing.ResidueField (_root_.PowerSeries F) → _root_.PowerSeries F,
      IsLocalRing.IsMultiplicativeResidueSystem (_root_.PowerSeries F) rep :=
  ⟨teichmullerRep F, isMultiplicativeResidueSystem F⟩

end PowerSeries

/-! ### 4. Truncated $\pi$-adic digit sums and expansions -/

namespace IsLocalRing

section PiDigitSums

variable {A : Type*} [CommRing A]

/-- Given $\pi \in A$ and a length-$n$ digit tuple $z : \mathrm{Fin}\,n \to A$, the $\pi$-adic
digit sum is $S_\pi(z) := \sum_{i \in \mathrm{Fin}\,n} z(i) \pi^i \in A$. -/
@[expose]
def piDigitSum (π : A) {n : ℕ} (z : Fin n → A) : A :=
  ∑ i : Fin n, z i * π ^ (i : ℕ)

/-- Definitional unfolding of `PaperLib.IsLocalRing.piDigitSum`. -/
theorem piDigitSum_def (π : A) {n : ℕ} (z : Fin n → A) :
    piDigitSum π z = ∑ i : Fin n, z i * π ^ (i : ℕ) :=
  rfl

/-- The length-$0$ $\pi$-adic digit sum is $0$. -/
@[simp, grind =]
theorem piDigitSum_zero (π : A) (z : Fin 0 → A) :
    piDigitSum π z = 0 := by
  simp [piDigitSum]

/-- Horner recurrence for the length-$(n + 1)$ $\pi$-adic digit sum:
$S_\pi(z) = z(0) + \pi \cdot S_\pi(\mathrm{fun}\,i \mapsto z(i + 1))$. -/
theorem piDigitSum_succ (π : A) {n : ℕ} (z : Fin (n + 1) → A) :
    piDigitSum π z = z 0 + π * piDigitSum π (fun i : Fin n ↦ z i.succ) := by
  rw [piDigitSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, piDigitSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.val_succ, pow_succ']
  ring

/-- In a commutative local ring $A$, if $\pi \in \mathfrak{m}_A$ and $z(0) \in A^\times$, then the
$\pi$-adic digit sum $S_\pi(z) = \sum_{i=0}^n z(i) \pi^i$ is a unit in $A$. -/
theorem isUnit_piDigitSum [_root_.IsLocalRing A] {π : A}
    (hπ : π ∈ _root_.IsLocalRing.maximalIdeal A)
    {n : ℕ} {z : Fin (n + 1) → A} (hz0 : IsUnit (z 0)) :
    IsUnit (piDigitSum π z) := by
  rw [piDigitSum_succ]
  by_contra hnot
  have hsum_mem : z 0 + π * piDigitSum π (fun i : Fin n ↦ z i.succ) ∈
      _root_.IsLocalRing.maximalIdeal A :=
    (_root_.IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnot)
  have hpi_mem : π * piDigitSum π (fun i : Fin n ↦ z i.succ) ∈
      _root_.IsLocalRing.maximalIdeal A :=
    Ideal.mul_mem_right _ _ hπ
  have hz0_mem : z 0 ∈ _root_.IsLocalRing.maximalIdeal A := by
    have hsub := Ideal.sub_mem (_root_.IsLocalRing.maximalIdeal A) hsum_mem hpi_mem
    rwa [add_sub_cancel_right] at hsub
  exact mem_nonunits_iff.mp ((_root_.IsLocalRing.mem_maximalIdeal _).mp hz0_mem) hz0

/-- Uniqueness of $\pi$-adic digit expansions modulo $\pi^n$: if $\pi \in A$ is regular and two
digit tuples $z, z' : \mathrm{Fin}\,n \to A$ satisfy $\pi \mid z(i) - z'(i) \implies z(i) = z'(i)$
for all $i$ together with $\pi^n \mid S_\pi(z) - S_\pi(z')$, then $z = z'$. -/
theorem piDigitSum_eq_of_dvd_sub_of_isRegular {π : A} (hπ : IsRegular π) :
    ∀ {n : ℕ} {z z' : Fin n → A},
      (∀ i : Fin n, π ∣ z i - z' i → z i = z' i) →
      π ^ n ∣ piDigitSum π z - piDigitSum π z' →
      z = z'
  | 0, z, z', _, _ => funext fun i ↦ Fin.elim0 i
  | n + 1, z, z', hsep, hdvd => by
    let tail : A := piDigitSum π (fun i : Fin n ↦ z i.succ) -
      piDigitSum π (fun i : Fin n ↦ z' i.succ)
    have hsplit : piDigitSum π z - piDigitSum π z' = (z 0 - z' 0) + π * tail := by
      rw [piDigitSum_succ, piDigitSum_succ]
      dsimp only [tail]
      ring
    rw [hsplit, pow_succ'] at hdvd
    have hdvd_zero : π ∣ z 0 - z' 0 := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨π ^ n * c - tail, ?_⟩
      calc z 0 - z' 0
          = (z 0 - z' 0 + π * tail) - π * tail := by ring
        _ = (π * π ^ n) * c - π * tail := by rw [hc]
        _ = π * (π ^ n * c - tail) := by ring
    have hz0 : z 0 = z' 0 := hsep 0 hdvd_zero
    have hdvd_tail : π ^ n ∣ tail := by
      rw [hz0, sub_self, zero_add] at hdvd
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c, hπ.left ?_⟩
      calc π * tail = (π * π ^ n) * c := hc
        _ = π * (π ^ n * c) := by ring
    have htail : (fun i : Fin n ↦ z i.succ) = (fun i : Fin n ↦ z' i.succ) :=
      piDigitSum_eq_of_dvd_sub_of_isRegular hπ (fun i hi ↦ hsep i.succ hi) hdvd_tail
    funext i
    exact Fin.cases hz0 (fun j ↦ congrFun htail j) i

/-- In a commutative ring $A$ with no zero divisors and $\pi \ne 0$, if two digit tuples
$z, z' : \mathrm{Fin}\,n \to A$ satisfy $\pi \mid z(i) - z'(i) \implies z(i) = z'(i)$ for all $i$
and $\pi^n \mid S_\pi(z) - S_\pi(z')$, then $z = z'$. -/
theorem piDigitSum_eq_of_dvd_sub [NoZeroDivisors A] {π : A} (hπ : π ≠ 0)
    {n : ℕ} {z z' : Fin n → A}
    (hsep : ∀ i : Fin n, π ∣ z i - z' i → z i = z' i)
    (hdvd : π ^ n ∣ piDigitSum π z - piDigitSum π z') :
    z = z' :=
  piDigitSum_eq_of_dvd_sub_of_isRegular (IsRegular.of_ne_zero hπ) hsep hdvd

/-- In a commutative ring $A$ with no zero divisors and principal ideal $I = (\pi)$ ($\pi \ne 0$),
if two digit tuples $z, z' : \mathrm{Fin}\,n \to A$ satisfy
$z(i) - z'(i) \in I \implies z(i) = z'(i)$ for all $i$ and $S_\pi(z) - S_\pi(z') \in I^n$, then
$z = z'$. -/
theorem piDigitSum_eq_of_sub_mem_pow [NoZeroDivisors A] {I : Ideal A} {π : A}
    (hI : I = Ideal.span {π}) (hπ : π ≠ 0) {n : ℕ} {z z' : Fin n → A}
    (hsep : ∀ i : Fin n, z i - z' i ∈ I → z i = z' i)
    (hmem : piDigitSum π z - piDigitSum π z' ∈ I ^ n) :
    z = z' := by
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  refine piDigitSum_eq_of_dvd_sub hπ (fun i hi ↦ hsep i ?_) hmem
  rwa [hI, Ideal.mem_span_singleton]

end PiDigitSums

section PiAdicExpansions

variable {S : Type*} [CommRing S] [_root_.IsLocalRing S]

/-- If $\mathfrak{m}_S = (\pi)$ in a commutative local ring $S$ and $\tau : k_S \to S$ is a system
of residue representatives, then for every $k \in \mathbb{N}$ and $x \in S$ there exists a digit
tuple $d : \mathrm{Fin}\,k \to k_S$ such that
$x - \sum_{i \in \mathrm{Fin}\,k} \tau(d(i)) \pi^i \in \mathfrak{m}_S^k$. -/
theorem exists_piDigitSum_sub_mem_pow {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep) :
    ∀ (k : ℕ) (x : S), ∃ d : Fin k → _root_.IsLocalRing.ResidueField S,
      x - piDigitSum π (fun i ↦ rep (d i)) ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k
  | 0, x => by
    refine ⟨Fin.elim0, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | k + 1, x => by
    let a₀ : _root_.IsLocalRing.ResidueField S := _root_.IsLocalRing.residue S x
    have hsub₀ : x - rep a₀ ∈ Ideal.span {π} := by
      rw [← hπ_max, ← _root_.IsLocalRing.residue_eq_zero_iff, map_sub, hrep.residue_apply a₀,
        sub_self]
    rcases Ideal.mem_span_singleton.mp hsub₀ with ⟨y, hy⟩
    obtain ⟨d', hd'⟩ := exists_piDigitSum_sub_mem_pow hπ_max hrep k y
    let d : Fin (k + 1) → _root_.IsLocalRing.ResidueField S := Fin.cases a₀ d'
    refine ⟨d, ?_⟩
    rw [piDigitSum_succ]
    have hsplit : x - (rep (d 0) + π * piDigitSum π (fun i : Fin k ↦ rep (d i.succ))) =
        π * (y - piDigitSum π (fun i : Fin k ↦ rep (d' i))) := by
      simp only [d, Fin.cases_zero, Fin.cases_succ]
      calc x - (rep a₀ + π * piDigitSum π (fun i : Fin k ↦ rep (d' i)))
          = (x - rep a₀) - π * piDigitSum π (fun i : Fin k ↦ rep (d' i)) := by ring
        _ = π * y - π * piDigitSum π (fun i : Fin k ↦ rep (d' i)) := by rw [hy]
        _ = π * (y - piDigitSum π (fun i : Fin k ↦ rep (d' i))) := by ring
    rw [hsplit, pow_succ']
    exact Ideal.mul_mem_mul (hπ_max ▸ Ideal.mem_span_singleton_self π) hd'

/-- Unique truncated $\pi$-adic expansion in a commutative local ring $S$ with principal maximal
ideal $\mathfrak{m}_S = (\pi)$ generated by a regular element $\pi \in S$: for every
$k \in \mathbb{N}$ and $x \in S$, there exists a unique digit tuple $d : \mathrm{Fin}\,k \to k_S$
such that $x - \sum_{i \in \mathrm{Fin}\,k} \tau(d(i)) \pi^i \in \mathfrak{m}_S^k$. -/
theorem existsUnique_piDigitSum_sub_mem_pow {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π}) (hπ_reg : IsRegular π)
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    (k : ℕ) (x : S) :
    ∃! d : Fin k → _root_.IsLocalRing.ResidueField S,
      x - piDigitSum π (fun i ↦ rep (d i)) ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k := by
  obtain ⟨d, hd⟩ := exists_piDigitSum_sub_mem_pow hπ_max hrep k x
  refine ⟨d, hd, fun d' hd' ↦ ?_⟩
  have hdiff : piDigitSum π (fun i ↦ rep (d' i)) - piDigitSum π (fun i ↦ rep (d i)) ∈
      (_root_.IsLocalRing.maximalIdeal S) ^ k := by
    have hsub := Ideal.sub_mem ((_root_.IsLocalRing.maximalIdeal S) ^ k) hd hd'
    rwa [sub_sub_sub_cancel_left] at hsub
  rw [hπ_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
  have hrep_eq : (fun i ↦ rep (d' i)) = (fun i ↦ rep (d i)) := by
    refine piDigitSum_eq_of_dvd_sub_of_isRegular hπ_reg (fun i hi ↦ ?_) hdiff
    have hmem : rep (d' i) - rep (d i) ∈ _root_.IsLocalRing.maximalIdeal S := by
      rwa [hπ_max, Ideal.mem_span_singleton]
    rw [hrep.eq_of_sub_mem_maximalIdeal hmem]
  funext i
  have hcongr := congrArg (_root_.IsLocalRing.residue S) (congrFun hrep_eq i)
  rwa [hrep.residue_apply, hrep.residue_apply] at hcongr

/-- For a commutative local ring $S$ with principal maximal ideal $\mathfrak{m}_S = (\pi)$ and a
system of residue representatives $\tau : k_S \to S$, the length-$k$ $\pi$-adic digit tuple
$d : \mathrm{Fin}\,k \to k_S$ satisfying
$x - \sum_{i=0}^{k-1} \tau(d(i)) \pi^i \in \mathfrak{m}_S^k$. -/
noncomputable def piDigits {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    (k : ℕ) (x : S) :
    Fin k → _root_.IsLocalRing.ResidueField S :=
  (exists_piDigitSum_sub_mem_pow hπ_max hrep k x).choose

/-- Definitional unfolding of `PaperLib.IsLocalRing.piDigits`. -/
theorem piDigits_def {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    (k : ℕ) (x : S) :
    piDigits hπ_max hrep k x = (exists_piDigitSum_sub_mem_pow hπ_max hrep k x).choose := by
  rfl

/-- For every $k \in \mathbb{N}$ and $x \in S$, the truncated $\pi$-adic sum formed from the
canonical digit tuple of $x$ is congruent to $x$ modulo $\mathfrak{m}_S^k$. -/
theorem piDigits_spec {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    (k : ℕ) (x : S) :
    x - piDigitSum π (fun i ↦ rep (piDigits hπ_max hrep k x i)) ∈
      (_root_.IsLocalRing.maximalIdeal S) ^ k :=
  (exists_piDigitSum_sub_mem_pow hπ_max hrep k x).choose_spec

/-- When $\pi \in S$ is regular and $\mathfrak{m}_S = (\pi)$, any digit tuple
$d : \mathrm{Fin}\,k \to k_S$ whose $\pi$-adic sum is congruent to $x$ modulo $\mathfrak{m}_S^k$
equals `piDigits hπ_max hrep k x`. -/
theorem eq_piDigits_of_sub_mem_pow {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π}) (hπ_reg : IsRegular π)
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {k : ℕ} {x : S} {d : Fin k → _root_.IsLocalRing.ResidueField S}
    (hd : x - piDigitSum π (fun i ↦ rep (d i)) ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k) :
    d = piDigits hπ_max hrep k x :=
  (existsUnique_piDigitSum_sub_mem_pow hπ_max hπ_reg hrep k x).unique hd
    (piDigits_spec hπ_max hrep k x)

/-- Pointwise $\pi$-adic digit sum in the function space $G \to S$, mapping $g \in G$ to
$\sum_{i \in \mathrm{Fin}\,k} \tau(d(i, g)) \pi^i$. -/
@[expose]
def funPiDigitSum (π : S) (rep : _root_.IsLocalRing.ResidueField S → S) {G : Type*} {k : ℕ}
    (d : Fin k → G → _root_.IsLocalRing.ResidueField S) (g : G) : S :=
  piDigitSum π (fun i ↦ rep (d i g))

/-- Definitional unfolding of `PaperLib.IsLocalRing.funPiDigitSum`. -/
theorem funPiDigitSum_def (π : S) (rep : _root_.IsLocalRing.ResidueField S → S) {G : Type*} {k : ℕ}
    (d : Fin k → G → _root_.IsLocalRing.ResidueField S) :
    funPiDigitSum π rep d = fun g ↦ piDigitSum π (fun i ↦ rep (d i g)) :=
  rfl

/-- Evaluating the pointwise $\pi$-adic digit sum at $g \in G$ computes the $\pi$-adic digit sum of
$i \mapsto \tau(d(i, g))$. -/
theorem funPiDigitSum_apply (π : S) (rep : _root_.IsLocalRing.ResidueField S → S) {G : Type*}
    {k : ℕ} (d : Fin k → G → _root_.IsLocalRing.ResidueField S) (g : G) :
    funPiDigitSum π rep d g = piDigitSum π (fun i ↦ rep (d i g)) :=
  rfl

/-- Unique coefficientwise truncated $\pi$-adic expansion for functions $f : G \to S$: when
$\mathfrak{m}_S = (\pi)$ is generated by a regular element $\pi \in S$, for every $k \in
\mathbb{N}$ and $f : G \to S$ there exists a unique $d : \mathrm{Fin}\,k \to G \to k_S$ such that
$f(g) - \sum_{i=0}^{k-1} \tau(d(i, g)) \pi^i \in \mathfrak{m}_S^k$ for all $g \in G$. -/
theorem existsUnique_funPiDigitSum_sub_mem_pow {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π}) (hπ_reg : IsRegular π)
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {G : Type*} (k : ℕ) (f : G → S) :
    ∃! d : Fin k → G → _root_.IsLocalRing.ResidueField S,
      ∀ g : G, f g - funPiDigitSum π rep d g ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k := by
  have hex := fun g ↦ existsUnique_piDigitSum_sub_mem_pow hπ_max hπ_reg hrep k (f g)
  choose d hd hd_uniq using hex
  refine ⟨fun i g ↦ d g i, fun g ↦ hd g, fun d' hd' ↦ ?_⟩
  funext i g
  exact congrFun (hd_uniq g (fun j ↦ d' j g) (hd' g)) i

/-- The coefficientwise length-$k$ $\pi$-adic digit family $d : \mathrm{Fin}\,k \to G \to k_S$ of
$f : G \to S$ with respect to a system of residue representatives $\tau : k_S \to S$. -/
noncomputable def funPiDigits {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {G : Type*} (k : ℕ) (f : G → S) (i : Fin k) (g : G) : _root_.IsLocalRing.ResidueField S :=
  piDigits hπ_max hrep k (f g) i

/-- Definitional unfolding of `PaperLib.IsLocalRing.funPiDigits`. -/
theorem funPiDigits_def {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {G : Type*} (k : ℕ) (f : G → S) :
    funPiDigits hπ_max hrep k f = fun i g ↦ piDigits hπ_max hrep k (f g) i := by
  rfl

/-- Evaluating the coefficientwise $\pi$-adic digit family of $f : G \to S$ at $(i, g)$ gives the
$i$-th $\pi$-adic digit of $f(g)$. -/
theorem funPiDigits_apply {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {G : Type*} (k : ℕ) (f : G → S) (i : Fin k) (g : G) :
    funPiDigits hπ_max hrep k f i g = piDigits hπ_max hrep k (f g) i := by
  rfl

/-- For every $g \in G$, the pointwise $\pi$-adic digit sum formed from the canonical coefficient
digit family of $f : G \to S$ is congruent to $f(g)$ modulo $\mathfrak{m}_S^k$. -/
theorem funPiDigits_spec {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π})
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {G : Type*} (k : ℕ) (f : G → S) (g : G) :
    f g - funPiDigitSum π rep (funPiDigits hπ_max hrep k f) g ∈
      (_root_.IsLocalRing.maximalIdeal S) ^ k :=
  piDigits_spec hπ_max hrep k (f g)

/-- When $\pi \in S$ is regular and $\mathfrak{m}_S = (\pi)$, any coefficient digit family
$d : \mathrm{Fin}\,k \to G \to k_S$ whose pointwise $\pi$-adic sum is congruent to $f$ modulo
$\mathfrak{m}_S^k$ equals `funPiDigits hπ_max hrep k f`. -/
theorem eq_funPiDigits_of_sub_mem_pow {π : S}
    (hπ_max : _root_.IsLocalRing.maximalIdeal S = Ideal.span {π}) (hπ_reg : IsRegular π)
    {rep : _root_.IsLocalRing.ResidueField S → S} (hrep : IsResidueSystem S rep)
    {G : Type*} {k : ℕ} {f : G → S} {d : Fin k → G → _root_.IsLocalRing.ResidueField S}
    (hd : ∀ g : G, f g - funPiDigitSum π rep d g ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k) :
    d = funPiDigits hπ_max hrep k f :=
  (existsUnique_funPiDigitSum_sub_mem_pow hπ_max hπ_reg hrep k f).unique hd
    (funPiDigits_spec hπ_max hrep k f)

/-- For any finite index type $G$, $R$-linear operators $\sigma_g : S \to_R S$, and coefficient
function $f : G \to S$ with length-$k$ $\pi$-adic digit family $d : \mathrm{Fin}\,k \to G \to k_S$
satisfying $f(g) - \sum_{i=0}^{k-1} \tau(d(i, g)) \pi^i \in \mathfrak{m}_S^k$ for all $g \in G$,
the image of $T_f = \sum_{g \in G} f(g) \sigma_g$ modulo $\mathfrak{m}_S^k$ coincides with that of
its length-$k$ truncation. -/
theorem sup_range_sum_funPiDigitSum_eq {R G : Type*} [CommRing R] [Algebra R S] [Fintype G]
    (π : S) (rep : _root_.IsLocalRing.ResidueField S → S) {k : ℕ}
    (σ : G → (S →ₗ[R] S)) (f : G → S) (d : Fin k → G → _root_.IsLocalRing.ResidueField S)
    (hd : ∀ g : G, f g - funPiDigitSum π rep d g ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k) :
    _root_.LinearMap.range (∑ g : G, _root_.LinearMap.mulLeft R (f g) ∘ₗ σ g) ⊔
        Submodule.restrictScalars R ((_root_.IsLocalRing.maximalIdeal S) ^ k) =
      _root_.LinearMap.range
          (∑ g : G, _root_.LinearMap.mulLeft R (funPiDigitSum π rep d g) ∘ₗ σ g) ⊔
        Submodule.restrictScalars R ((_root_.IsLocalRing.maximalIdeal S) ^ k) := by
  refine LinearMap.sup_range_eq_of_sub_mem _ _ _ fun x ↦ ?_
  simp only [_root_.LinearMap.sum_apply, _root_.LinearMap.comp_apply,
    _root_.LinearMap.mulLeft_apply, ← Finset.sum_sub_distrib, ← sub_mul,
    Submodule.restrictScalars_mem]
  exact Submodule.sum_mem _ fun g _ ↦ Ideal.mul_mem_right (σ g x) _ (hd g)

end PiAdicExpansions

end IsLocalRing

end PaperLib
