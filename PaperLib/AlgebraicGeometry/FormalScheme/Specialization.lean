/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Trivial
public import TauCeti.RingTheory.Huber.Padic.Basic

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Formal-Scheme Specialization Map and `ℤ_[p]` Witnesses

For a commutative topological ring `A`, a pair of definition `P = (A₀, I)`, and a subring `A⁺ ⊆ A`
with `A₀ ≤ A⁺`, each point `v ∈ Spa(A, A⁺)` determines an open prime center ideal
`centerIdeal P hP v = {a ∈ A₀ | v(a) < 1}` containing `I` and `supp(v) ∩ A₀`, defining the formal
specialization map `formalSp P hP : spa Aplus → Spf.carrier P.ringOfDefinition`.

The preimage of each formal basic open `D_Spf(f)` (`f ∈ A₀`) is
`spaBasicOpen Aplus {1} f = {v | v.valuation f = 1}`, making `formalSp P hP` continuous,
specialization-preserving, spectral, and functorial; for an `I`-adic ring `A = A₀ = A⁺` (`I.FG`),
`formalSp` agrees under `spaTrivialHomeomorph` with `spaTrivialRetraction` and is surjective.
Over `ℤ_[p]`, the generic and closed points of `Spa(ℤ_[p], ℤ_[p])` separate in `Spec ℤ_[p]` while
colliding at the closed point of `Spf ℤ_[p]`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.FormalScheme.centerIdeal`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalSp`: open prime center ideal `𝔠_P(v)` and formal
  specialization map `sp_{P, A⁺} : Spa(A, A⁺) → Spf(A₀)`.
* `PaperLib.AlgebraicGeometry.FormalScheme.adicRingOfDefinitionEquiv`: canonical ring equivalence
  `A ≃+* (PairOfDefinition.adic I hI hfg).ringOfDefinition` for an `I`-adic ring with `I.FG`.
* `PaperLib.AlgebraicGeometry.FormalScheme.padicIntGenericPoint`,
  `PaperLib.AlgebraicGeometry.FormalScheme.padicIntClosedPoint`: the analytic `p`-adic generic
  point and non-analytic trivial closed point of `Spa(ℤ_[p], ℤ_[p])`.

## Main results

* `PaperLib.AlgebraicGeometry.FormalScheme.instIsPrimeCenterIdeal`,
  `PaperLib.AlgebraicGeometry.FormalScheme.idealOfDefinition_le_centerIdeal`,
  `PaperLib.AlgebraicGeometry.FormalScheme.comap_supp_le_centerIdeal`,
  `PaperLib.AlgebraicGeometry.FormalScheme.isOpen_centerIdeal`: primality, ideal containment, and
  openness of the center ideal `𝔠_P(v)`.
* `PaperLib.AlgebraicGeometry.FormalScheme.formalSp_preimage_basicOpen`,
  `PaperLib.AlgebraicGeometry.FormalScheme.continuous_formalSp`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalSp_specializes`,
  `PaperLib.AlgebraicGeometry.FormalScheme.isSpectralMap_formalSp`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalSp_spaComap`,
  `PaperLib.AlgebraicGeometry.FormalScheme.spaTrivialHomeomorph_comp_formalSp_adic`,
  `PaperLib.AlgebraicGeometry.FormalScheme.surjective_formalSp_adic`: basic-open preimage formula,
  continuity, spectrality, functoriality, trivial-retraction compatibility, and surjectivity in the
  adic case.
* `PaperLib.AlgebraicGeometry.FormalScheme.padicInt_fg_maximalIdeal`,
  `PaperLib.AlgebraicGeometry.FormalScheme.suppFun_padicIntGenericPoint_ne_closedPoint`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalSp_padicIntGenericPoint_eq_closedPoint`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalSp_padicIntGenericPoint_asIdeal_eq_maximalIdeal`:
  `ℤ_[p]` witnesses separating generic `Spec` support from special-fiber `Spf` specialization.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften **166**,
  Springer-Verlag, Ch. I, §§10.1–10.2, ISBN 978-3-540-05113-8.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Mathematische
  Zeitschrift **217** (1994), 513–551.
* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020),
  Annals of Mathematics Studies **207**, Princeton University Press, Lecture II,
  ISBN 978-0-691-20209-9, MR4446467.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (2019), arXiv:1910.05934, §§6–7 (Definition 7.23,
  Definition 7.29, Example 7.59).

## Tags

formal scheme, adic space, specialization map, center ideal, spectral map, p-adic integers
-/

public section

open Topology TauCeti TauCeti.FormalScheme TauCeti.Huber TauCeti.ValuationSpectrum

namespace PaperLib.AlgebraicGeometry.FormalScheme

section FormalSpecialization

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- For a pair of definition `P = (A₀, I)` of `A` and a subring `A⁺ ⊆ A` containing `A₀`, the
*center ideal* `𝔠_P(v) = {a ∈ A₀ | v(a) < 1}` of a point `v ∈ Spa(A, A⁺)`. -/
def centerIdeal (P : PairOfDefinition A) {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus)
    (v : spa Aplus) : Ideal P.ringOfDefinition where
  carrier := {a : P.ringOfDefinition | v.1.toValuativeRel.vlt (a : A) 1}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Subring.coe_zero, ← valuation_lt_iff, map_zero, map_one]
    exact zero_lt_one
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add, ← valuation_lt_iff, map_one] at ha hb ⊢
    exact (v.1.valuation.map_add _ _).trans_lt (max_lt ha hb)
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, ← valuation_lt_iff, map_mul,
      map_one] at ha ⊢
    exact (mul_le_of_le_one_left' (valuation_le_one_of_mem_spa v.2 (hP c.2))).trans_lt ha

/-- Defining carrier set of `centerIdeal P hP v`. -/
theorem centerIdeal_def (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) :
    (centerIdeal P hP v : Set P.ringOfDefinition) =
      {a : P.ringOfDefinition | v.1.toValuativeRel.vlt (a : A) 1} := (rfl)

/-- Membership criterion for `centerIdeal P hP v`. -/
@[simp, grind =]
theorem mem_centerIdeal_iff (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) (a : P.ringOfDefinition) :
    a ∈ centerIdeal P hP v ↔ v.1.toValuativeRel.vlt (a : A) 1 := Iff.rfl

/-- An element `a ∈ A₀` lies outside `centerIdeal P hP v` if and only if `v(a) = 1`. -/
theorem notMem_centerIdeal_iff (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) (a : P.ringOfDefinition) :
    a ∉ centerIdeal P hP v ↔ v.1.valuation (a : A) = 1 := by
  rw [mem_centerIdeal_iff, ← valuation_lt_iff, map_one, not_lt, le_antisymm_iff,
    and_iff_right (valuation_le_one_of_mem_spa v.2 (hP a.2))]

/-- The center ideal `centerIdeal P hP v` is a prime ideal of `P.ringOfDefinition`. -/
instance instIsPrimeCenterIdeal (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) : (centerIdeal P hP v).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := (Ideal.eq_top_iff_one _).mp htop
    rw [mem_centerIdeal_iff, OneMemClass.coe_one, ← valuation_lt_iff, map_one] at h1
    exact lt_irrefl _ h1
  · by_contra! h
    rw [mem_centerIdeal_iff, Subring.coe_mul, ← valuation_lt_iff, map_mul, map_one,
      (notMem_centerIdeal_iff P hP v a).mp h.1, (notMem_centerIdeal_iff P hP v b).mp h.2,
      mul_one] at hab
    exact lt_irrefl _ hab

/-- The ideal of definition `P.idealOfDefinition` is contained in `centerIdeal P hP v` because
elements of `P.idealOfDefinition` are topologically nilpotent in `A`. -/
theorem idealOfDefinition_le_centerIdeal (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) :
    P.idealOfDefinition ≤ centerIdeal P hP v := fun _ ha ↦ by
  rw [mem_centerIdeal_iff, ← valuation_lt_iff, map_one]
  exact ((isContinuous_def v.1).mp ((mem_spa_iff Aplus v.1).mp
    v.2).1).lt_one_of_isTopologicallyNilpotent
    (P.isTopologicallyNilpotent_of_mem_idealOfDefinition ha)

/-- The trace `supp(v) ∩ A₀` of the support ideal in `P.ringOfDefinition` is contained in
`centerIdeal P hP v`. -/
theorem comap_supp_le_centerIdeal (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) :
    v.1.supp.comap P.ringOfDefinition.subtype ≤ centerIdeal P hP v := fun _ ha ↦ by
  rw [Ideal.mem_comap, mem_supp_iff, ← valuation_le_iff, map_zero] at ha
  rw [mem_centerIdeal_iff, ← valuation_lt_iff, map_one]
  exact ha.trans_lt zero_lt_one

/-- The center ideal `centerIdeal P hP v` is open in `P.ringOfDefinition`. -/
theorem isOpen_centerIdeal (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) :
    IsOpen ((centerIdeal P hP v : Ideal P.ringOfDefinition) : Set P.ringOfDefinition) :=
  (P.isAdic_idealOfDefinition.isOpen_iff_le_of_isRadical
    (instIsPrimeCenterIdeal P hP v).isRadical).mpr (idealOfDefinition_le_centerIdeal P hP v)

/-- The formal-scheme specialization map `sp_{P, A⁺} : Spa(A, A⁺) → Spf(A₀)` sending each point
`v ∈ Spa(A, A⁺)` to its open prime center ideal `centerIdeal P hP v ∈ Spf(A₀)`. -/
def formalSp (P : PairOfDefinition A) {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus)
    (v : spa Aplus) : Spf.carrier P.ringOfDefinition :=
  ⟨⟨centerIdeal P hP v, instIsPrimeCenterIdeal P hP v⟩,
    Spf.mem_carrier.mpr (isOpen_centerIdeal P hP v)⟩

/-- Defining constructor formula for `formalSp P hP v`. -/
theorem formalSp_def (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) :
    formalSp P hP v =
      ⟨⟨centerIdeal P hP v, instIsPrimeCenterIdeal P hP v⟩,
        Spf.mem_carrier.mpr (isOpen_centerIdeal P hP v)⟩ := (rfl)

/-- Underlying prime ideal of `formalSp P hP v` in `PrimeSpectrum P.ringOfDefinition`. -/
@[simp, grind =]
theorem formalSp_asIdeal (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) :
    ((formalSp P hP v : Spf.carrier P.ringOfDefinition) :
      PrimeSpectrum P.ringOfDefinition).asIdeal = centerIdeal P hP v := (rfl)

/-- Membership criterion in the underlying prime ideal of `formalSp P hP v`. -/
theorem mem_formalSp_asIdeal_iff (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (v : spa Aplus) (a : P.ringOfDefinition) :
    a ∈ ((formalSp P hP v : Spf.carrier P.ringOfDefinition) :
      PrimeSpectrum P.ringOfDefinition).asIdeal ↔ v.1.toValuativeRel.vlt (a : A) 1 := by
  rw [formalSp_asIdeal, mem_centerIdeal_iff]

/-- For every `f ∈ A₀`, the preimage under `formalSp P hP` of the formal basic open `D_Spf(f)` is
the unit-value rational open `spaBasicOpen Aplus {1} f`. -/
@[simp]
theorem formalSp_preimage_basicOpen (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) (f : P.ringOfDefinition) :
    formalSp P hP ⁻¹'
        (Spf.basicOpen f : Set (Spf.carrier P.ringOfDefinition)) =
      (spaBasicOpen Aplus {1} (f : A) : Set ↥(spa Aplus)) := by
  ext v
  simp only [Set.mem_preimage, SetLike.mem_coe, Spf.mem_basicOpen, formalSp_asIdeal,
    mem_centerIdeal_iff, ValuativeRel.vlt, not_not, mem_spaBasicOpen,
    mem_rationalSubset_singleton_one_iff v.2]

/-- For every `f ∈ A₀`, the preimage under `formalSp P hP` of `D_Spf(f)` is the unit-sphere locus
`{v ∈ Spa(A, A⁺) | v.valuation f = 1}`. -/
theorem formalSp_preimage_basicOpen_eq_setOf_valuation_eq_one (P : PairOfDefinition A)
    {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus) (f : P.ringOfDefinition) :
    formalSp P hP ⁻¹'
        (Spf.basicOpen f : Set (Spf.carrier P.ringOfDefinition)) =
      {v : spa Aplus | v.1.valuation (f : A) = 1} := by
  ext v
  simp only [Set.mem_preimage, SetLike.mem_coe, Spf.mem_basicOpen, formalSp_asIdeal,
    notMem_centerIdeal_iff, Set.mem_ofPred_eq]

/-- The formal specialization map `formalSp P hP : Spa(A, A⁺) → Spf(A₀)` is continuous. -/
@[fun_prop]
theorem continuous_formalSp (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) : Continuous (formalSp P hP) := by
  rw [(Spf.isBasis_basicOpen (A := P.ringOfDefinition)).continuous_iff]
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  rw [formalSp_preimage_basicOpen]
  exact (spaBasicOpen Aplus {1} (f : A)).isOpen

/-- If `v₁ ⤳ v₂` in `Spa(A, A⁺)`, then `formalSp P hP v₁ ⤳ formalSp P hP v₂` in `Spf(A₀)`. -/
theorem formalSp_specializes (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) {v₁ v₂ : spa Aplus} (h : v₁ ⤳ v₂) :
    formalSp P hP v₁ ⤳ formalSp P hP v₂ :=
  h.map (continuous_formalSp P hP)

/-- Specialization monotonicity of center ideals: `v₁ ⤳ v₂` implies
`centerIdeal P hP v₁ ≤ centerIdeal P hP v₂`. -/
theorem centerIdeal_mono_of_specializes (P : PairOfDefinition A) {Aplus : Subring A}
    (hP : P.ringOfDefinition ≤ Aplus) {v₁ v₂ : spa Aplus} (h : v₁ ⤳ v₂) :
    centerIdeal P hP v₁ ≤ centerIdeal P hP v₂ :=
  (PrimeSpectrum.le_iff_specializes _ _).mpr
    ((formalSp_specializes P hP h).map continuous_subtype_val)

/-- Over a commutative topological ring `A`, `formalSp P hP : Spa(A, A⁺) → Spf(A₀)` is a spectral
map: each formal basic open `D_Spf(f)` pulls back to the admissible rational open `R({1}/f)`, which
is quasi-compact in `Spa(A, A⁺)`. -/
theorem isSpectralMap_formalSp [IsTopologicalRing A] (P : PairOfDefinition A)
    {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus) :
    IsSpectralMap (formalSp P hP) := by
  refine TauCeti.isSpectralMap_of_isTopologicalBasis
    (Spf.isBasis_basicOpen (A := P.ringOfDefinition))
    (continuous_formalSp P hP) ?_
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  rw [formalSp_preimage_basicOpen]
  have hopen : IsOpen (Ideal.span (({1} : Finset A) : Set A) : Set A) := by
    rw [(Ideal.eq_top_iff_one _).mpr
      (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self (1 : A))))]
    exact isOpen_univ
  exact isCompact_of_mem_spaRationalFamily_of_pairOfDefinition P
    (mem_spaRationalFamily_iff.mpr ⟨{1}, (f : A), hopen, Set.ext fun _ ↦ mem_spaBasicOpen⟩)

/-- Contravariant functoriality of `formalSp` along a continuous ring homomorphism `φ : A →+* B`
compatible with rings of definition (`φ₀ : A₀ →+* B₀`) and plus subrings:
`Spf(φ₀) (sp_{Q, B⁺}(w)) = sp_{P, A⁺} (Spa(φ)(w))`. -/
theorem formalSp_spaComap {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus)
    (Q : PairOfDefinition B) {Bplus : Subring B} (hQ : Q.ringOfDefinition ≤ Bplus)
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    {φ₀ : P.ringOfDefinition →+* Q.ringOfDefinition} (hφ₀ : Continuous φ₀)
    (hcomm : ∀ a : P.ringOfDefinition, (φ₀ a : B) = φ a) (w : spa Bplus) :
    Spf.comap φ₀ hφ₀ (formalSp Q hQ w) =
      formalSp P hP (spaComap φ hφ Aplus Bplus hplus w) := by
  apply Subtype.ext
  rw [Spf.coe_comap_apply]
  ext a
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, formalSp_asIdeal, formalSp_asIdeal,
    mem_centerIdeal_iff, mem_centerIdeal_iff, spaComap_val, comap_vlt, map_one, hcomm a]

/-- Specialization of `formalSp_spaComap` to the subring restriction `φ.restrict A₀ B₀ hφ₀`. -/
theorem formalSp_spaComap_restrict {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus)
    (Q : PairOfDefinition B) {Bplus : Subring B} (hQ : Q.ringOfDefinition ≤ Bplus)
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hφ₀ : ∀ a ∈ P.ringOfDefinition, φ a ∈ Q.ringOfDefinition) (w : spa Bplus) :
    Spf.comap (φ.restrict P.ringOfDefinition Q.ringOfDefinition hφ₀)
        (Topology.IsInducing.subtypeVal.continuous_iff.mpr (hφ.comp continuous_subtype_val))
        (formalSp Q hQ w) =
      formalSp P hP (spaComap φ hφ Aplus Bplus hplus w) :=
  formalSp_spaComap P hP Q hQ φ hφ hplus _ (fun _ ↦ rfl) w

/-- Canonical ring equivalence `A ≃+* (PairOfDefinition.adic I hI hfg).ringOfDefinition`
identifying an `I`-adic ring `A` (`I.FG`) with the ring of definition `⊤` of its adic pair of
definition. -/
noncomputable def adicRingOfDefinitionEquiv {I : Ideal A} (hI : IsAdic I) (hfg : I.FG) :
    A ≃+* (PairOfDefinition.adic I hI hfg).ringOfDefinition :=
  (Subring.topEquiv : (⊤ : Subring A) ≃+* A).symm.trans
    (RingEquiv.subringCongr (PairOfDefinition.adic_ringOfDefinition I hI hfg).symm)

/-- Coercion of `adicRingOfDefinitionEquiv hI hfg a` to `A` is `a`. -/
@[simp, grind =]
theorem coe_adicRingOfDefinitionEquiv_apply {I : Ideal A} (hI : IsAdic I) (hfg : I.FG) (a : A) :
    ((adicRingOfDefinitionEquiv hI hfg a :
        (PairOfDefinition.adic I hI hfg).ringOfDefinition) : A) = a := (rfl)

/-- The inverse `(adicRingOfDefinitionEquiv hI hfg).symm` acts as subtype coercion to `A`. -/
@[simp, grind =]
theorem adicRingOfDefinitionEquiv_symm_apply {I : Ideal A} (hI : IsAdic I) (hfg : I.FG)
    (a : (PairOfDefinition.adic I hI hfg).ringOfDefinition) :
    (adicRingOfDefinitionEquiv hI hfg).symm a = (a : A) := (rfl)

/-- Continuity of `adicRingOfDefinitionEquiv hI hfg`. -/
@[fun_prop]
theorem continuous_adicRingOfDefinitionEquiv {I : Ideal A} (hI : IsAdic I) (hfg : I.FG) :
    Continuous (adicRingOfDefinitionEquiv hI hfg :
      A →+* (PairOfDefinition.adic I hI hfg).ringOfDefinition) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_id

/-- For an `I`-adic ring `A` with `I.FG` (`A₀ = A⁺ = ⊤`), `formalSp` transported to `Spf(A)` along
`adicRingOfDefinitionEquiv` agrees with `(spaTrivialHomeomorph ⊤).symm ∘ spaTrivialRetraction`. -/
theorem formalSp_adic_eq_spaTrivialRetraction {I : Ideal A} (hI : IsAdic I) (hfg : I.FG)
    (v : spa (⊤ : Subring A)) :
    Spf.comap (adicRingOfDefinitionEquiv hI hfg :
          A →+* (PairOfDefinition.adic I hI hfg).ringOfDefinition)
        (continuous_adicRingOfDefinitionEquiv hI hfg)
        (formalSp (PairOfDefinition.adic I hI hfg) le_top v) =
      (spaTrivialHomeomorph (⊤ : Subring A)).symm (spaTrivialRetraction v) := by
  apply Subtype.ext
  rw [Spf.coe_comap_apply, coe_spaTrivialHomeomorph_symm_apply]
  ext a
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, formalSp_asIdeal, mem_centerIdeal_iff,
    suppFun_asIdeal, mem_supp_spaTrivialRetraction_iff]
  rfl

/-- Compatibility of `formalSp` with Wedhorn's trivial-point retraction `spaTrivialRetraction` on an
`I`-adic ring `A` (`I.FG`): composing `formalSp` with `spaTrivialHomeomorph ⊤` recovers
`spaTrivialRetraction`. -/
theorem spaTrivialHomeomorph_comp_formalSp_adic {I : Ideal A} (hI : IsAdic I) (hfg : I.FG)
    (v : spa (⊤ : Subring A)) :
    spaTrivialHomeomorph (⊤ : Subring A)
        (Spf.comap (adicRingOfDefinitionEquiv hI hfg :
            A →+* (PairOfDefinition.adic I hI hfg).ringOfDefinition)
          (continuous_adicRingOfDefinitionEquiv hI hfg)
          (formalSp (PairOfDefinition.adic I hI hfg) le_top v)) =
      spaTrivialRetraction v := by
  rw [formalSp_adic_eq_spaTrivialRetraction hI hfg v, Homeomorph.apply_symm_apply]

/-- For an `I`-adic ring `A` with finitely generated ideal of definition `I`, the formal
specialization map `formalSp` on `Spa(A, A)` is surjective onto `Spf(A₀)`. -/
theorem surjective_formalSp_adic {I : Ideal A} (hI : IsAdic I) (hfg : I.FG) :
    Function.Surjective
      (formalSp (PairOfDefinition.adic I hI hfg) (le_top : _ ≤ (⊤ : Subring A))) := fun p ↦ by
  let φ : A →+* (PairOfDefinition.adic I hI hfg).ringOfDefinition :=
    adicRingOfDefinitionEquiv hI hfg
  have hφ := continuous_adicRingOfDefinitionEquiv hI hfg
  let y : spaTrivial (⊤ : Subring A) :=
    spaTrivialHomeomorph (⊤ : Subring A) (Spf.comap φ hφ p)
  refine ⟨(y : spa (⊤ : Subring A)), ?_⟩
  have h := formalSp_adic_eq_spaTrivialRetraction hI hfg (y : spa (⊤ : Subring A))
  rw [spaTrivialRetraction_coe, Homeomorph.symm_apply_apply] at h
  have hideal := congrArg (fun z : Spf.carrier A ↦ (z : PrimeSpectrum A).asIdeal) h
  apply Subtype.ext
  ext a
  have ha := Ideal.ext_iff.mp hideal (a : A)
  rw [Spf.coe_comap_apply, Spf.coe_comap_apply, PrimeSpectrum.comap_asIdeal,
    PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_comap] at ha
  rwa [show φ (a : A) = a from Subtype.ext (coe_adicRingOfDefinitionEquiv_apply hI hfg _)] at ha

end FormalSpecialization

section PadicIntWitness

variable (p : ℕ) [Fact p.Prime]

/-- The maximal ideal of `ℤ_[p]` is finitely generated (spanned by `p`). -/
theorem padicInt_fg_maximalIdeal : (IsLocalRing.maximalIdeal ℤ_[p]).FG := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Submodule.fg_span_singleton _

/-- The analytic generic point `η` of `Spa(ℤ_[p], ℤ_[p])`, given by the `p`-adic valuation. -/
noncomputable def padicIntGenericPoint : spa (⊤ : Subring ℤ_[p]) :=
  ⟨ofValuation (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation,
    TauCeti.IsDiscreteValuationRing.ofValuation_intValuation_mem_spa
      TauCeti.Huber.PadicInt.isAdic_maximalIdeal ⊤⟩

/-- The non-analytic closed point `s` of `Spa(ℤ_[p], ℤ_[p])`, given by the trivial valuation of the
maximal ideal `p ℤ_[p]`. -/
noncomputable def padicIntClosedPoint : spa (⊤ : Subring ℤ_[p]) :=
  ⟨trivialSection (⊤ : PrimeSpectrum ℤ_[p]),
    (trivialSection_mem_spa_iff ⊤ ⊤).mpr
      (by simpa only [pow_one, IsLocalRing.PrimeSpectrum.asIdeal_top] using
        (PadicInt.isAdic_maximalIdeal (p := p)).isOpen_pow 1)⟩

/-- The support of `padicIntGenericPoint p` in `PrimeSpectrum ℤ_[p]` is `⊥`. -/
@[simp]
theorem suppFun_padicIntGenericPoint : suppFun (padicIntGenericPoint p : Spv ℤ_[p]) = ⊥ := by
  ext x
  simp [padicIntGenericPoint, IsDedekindDomain.HeightOneSpectrum.supp_intValuation]

/-- The support ideal of `padicIntClosedPoint p` is `IsLocalRing.maximalIdeal ℤ_[p]`. -/
@[simp]
theorem supp_padicIntClosedPoint :
    (padicIntClosedPoint p : Spv ℤ_[p]).supp = IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [← suppFun_asIdeal, padicIntClosedPoint, suppFun_trivialSection,
    IsLocalRing.PrimeSpectrum.asIdeal_top]

/-- The image of `padicIntClosedPoint p` under `suppFun` has underlying prime ideal
`IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem suppFun_padicIntClosedPoint_asIdeal :
    (suppFun (padicIntClosedPoint p : Spv ℤ_[p])).asIdeal = IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [suppFun_asIdeal, supp_padicIntClosedPoint]

/-- Separation in `Spec ℤ_[p]` on `Spa(ℤ_[p], ℤ_[p])`: the analytic generic point `η` and
non-analytic closed point `s` have distinct images in `Spec ℤ_[p]` under `suppFun`. -/
theorem suppFun_padicIntGenericPoint_ne_closedPoint :
    suppFun (padicIntGenericPoint p : Spv ℤ_[p]) ≠
      suppFun (padicIntClosedPoint p : Spv ℤ_[p]) := fun h ↦ by
  have h1 := congrArg PrimeSpectrum.asIdeal h
  rw [suppFun_padicIntGenericPoint, PrimeSpectrum.asIdeal_bot,
    suppFun_padicIntClosedPoint_asIdeal] at h1
  exact IsDiscreteValuationRing.not_a_field ℤ_[p] h1.symm

/-- Collision in `Spf ℤ_[p]` on `Spa(ℤ_[p], ℤ_[p])`: both the analytic generic point `η` and the
non-analytic closed point `s` map under `formalSp` to the unique closed point of `Spf ℤ_[p]`. -/
theorem formalSp_padicIntGenericPoint_eq_closedPoint :
    formalSp (PairOfDefinition.adic (IsLocalRing.maximalIdeal ℤ_[p])
        PadicInt.isAdic_maximalIdeal (padicInt_fg_maximalIdeal p)) le_top
        (padicIntGenericPoint p) =
      formalSp (PairOfDefinition.adic (IsLocalRing.maximalIdeal ℤ_[p])
        PadicInt.isAdic_maximalIdeal (padicInt_fg_maximalIdeal p)) le_top
        (padicIntClosedPoint p) := by
  let P := PairOfDefinition.adic (IsLocalRing.maximalIdeal ℤ_[p])
    PadicInt.isAdic_maximalIdeal (padicInt_fg_maximalIdeal p)
  have hle := centerIdeal_mono_of_specializes P le_top
    (v₁ := padicIntGenericPoint p) (v₂ := padicIntClosedPoint p)
    (Topology.IsInducing.subtypeVal.specializes_iff.mp
      TauCeti.IsDiscreteValuationRing.ofValuation_intValuation_specializes_trivialSection_top)
  apply Subtype.ext
  ext a
  rw [formalSp_asIdeal, formalSp_asIdeal]
  refine ⟨fun ha ↦ hle ha, fun ha ↦ ?_⟩
  rw [mem_centerIdeal_iff] at ha
  have htriv : (a : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    change ¬ (trivialSection (⊤ : PrimeSpectrum ℤ_[p])).toValuativeRel.vle 1 (a : ℤ_[p]) at ha
    rw [trivialSection_vle_iff, IsLocalRing.PrimeSpectrum.asIdeal_top, not_or, not_not] at ha
    exact ha.2
  exact idealOfDefinition_le_centerIdeal P le_top (padicIntGenericPoint p)
    ((PairOfDefinition.mem_adic_idealOfDefinition _ _ _).mpr htriv)

/-- Under `adicRingOfDefinitionEquiv` identifying `Spf(A₀)` with `Spf ℤ_[p]`, both `η` and `s` map
under `formalSp` to the closed point `maximalIdeal ℤ_[p]`. -/
theorem formalSp_padicIntGenericPoint_asIdeal_eq_maximalIdeal :
    ((Spf.comap
        (adicRingOfDefinitionEquiv (PadicInt.isAdic_maximalIdeal (p := p))
          (padicInt_fg_maximalIdeal p) : ℤ_[p] →+* _)
        (continuous_adicRingOfDefinitionEquiv
          (PadicInt.isAdic_maximalIdeal (p := p))
          (padicInt_fg_maximalIdeal p))
        (formalSp (PairOfDefinition.adic (IsLocalRing.maximalIdeal ℤ_[p])
          PadicInt.isAdic_maximalIdeal (padicInt_fg_maximalIdeal p)) le_top
          (padicIntGenericPoint p))) : PrimeSpectrum ℤ_[p]).asIdeal =
      IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [formalSp_padicIntGenericPoint_eq_closedPoint]
  ext x
  rw [Spf.coe_comap_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, formalSp_asIdeal,
    mem_centerIdeal_iff]
  change ¬ (trivialSection (⊤ : PrimeSpectrum ℤ_[p])).toValuativeRel.vle 1 x ↔ _
  rw [trivialSection_vle_iff, IsLocalRing.PrimeSpectrum.asIdeal_top, not_or, not_not]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨fun h1 ↦ (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1), hx⟩⟩

end PadicIntWitness

end PaperLib.AlgebraicGeometry.FormalScheme
