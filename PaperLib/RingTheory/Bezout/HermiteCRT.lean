module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.Flat.TorsionFree

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bézout Domains: GCD Theory, Kaplansky Right Hermite Reduction, and Stern's CRT

A commutative integral domain $D$ is a **Bézout domain** (`[CommRing D] [IsDomain D] [IsBezout D]`)
if every finitely generated ideal of $D$ is principal — equivalently, every two-generated ideal
$(x, y)$ is principal. Bézout domains sit strictly between principal ideal domains and Prüfer/GCD
domains, capturing the non-Noetherian arithmetic of rings such as the ring of all algebraic integers
or rings of entire functions while retaining the core linear-algebraic and ideal-theoretic
properties of PIDs.

This module develops six interconnected pillars of Bézout-domain theory under
`namespace PaperLib` (`PaperLib.IsBezout`, `PaperLib.Ideal`, and `PaperLib.RingEquiv`),
verified entirely under standard Lean axioms:

1. **Bézout domain characterizations and stability**: characterizations via finitely generated and
   two-generated ideals (`PaperLib.IsBezout.domain_iff_fg_isPrincipal`,
   `PaperLib.IsBezout.domain_iff_span_pair_isPrincipal`), invariance under ring isomorphisms
   (`PaperLib.RingEquiv.isBezout_domain_iff`), inheritance from PIDs and localizations at
   multiplicative sets of nonzero elements, positive witnesses `ℤ` and `ℚ`
   (`PaperLib.IsBezout.isDomain_and_isBezout_int`, `PaperLib.IsBezout.isDomain_and_isBezout_rat`),
   and the sharp negative witness `¬ IsBezout (Polynomial ℤ)`
   (`PaperLib.IsBezout.isDomain_and_not_isBezout_polynomial_int`).
2. **GCD domain structure, Euclid's lemma, integral closure, and flat-coherence**: every Bézout
   domain is a GCD domain (`PaperLib.IsBezout.isGCDMonoid_of_isDomain`,
   `PaperLib.IsBezout.toGCDDomain_nonempty`), satisfies Euclid's lemma
   (`PaperLib.IsBezout.euclid_lemma`) and `Irreducible p ↔ Prime p`, is integrally closed
   (`PaperLib.IsBezout.isIntegrallyClosed`), has principal finite intersections of finitely
   generated ideals, and satisfies flatness iff vanishing torsion
   (`PaperLib.IsBezout.flat_iff_torsion_eq_bot`, `PaperLib.IsBezout.flat_iff_isTorsionFree`).
3. **Unimodular `SL_n` completion and Kaplansky right Hermite reduction**: characterization of
   unimodular rows (`PaperLib.Ideal.span_range_eq_top_iff_exists_dotProduct_eq_one`), direct
   `SL_n(D)` completion of unimodular rows for `n ≥ 2`
   (`PaperLib.IsBezout.exists_sl_firstRow_of_span_range_eq_top`), and **Kaplansky's right Hermite
   reduction** (`PaperLib.IsBezout.kaplansky_rightHermite_sl`): every `m × n` matrix `A` over `D`
   can be right-multiplied by a unimodular matrix `U ∈ SL_n(D)` to produce a lower-triangular
   matrix.
4. **Finitely generated torsion-free modules**: every finitely generated torsion-free module
   over a Bézout domain is free of finite rank (`PaperLib.IsBezout.fgTorsionFree_isFree`,
   `PaperLib.IsBezout.fgTorsionFree_exists_fin_basis`), yielding the four-way equivalence among
   freeness, projectivity, torsion-freeness, and flatness for finitely generated modules
   (`PaperLib.IsBezout.fg_module_tfae`).
5. **Stern's distributive ideal lattice and non-coprime Chinese Remainder Theorem**: in any
   commutative Bézout ring, the ideal lattice is distributive
   (`PaperLib.IsBezout.ideal_inf_sup_eq_sup_inf` and
   `PaperLib.IsBezout.ideal_sup_inf_eq_inf_sup`). By induction using this distributivity, pairwise
   congruence compatibility `a i - a j ∈ I i ⊔ I j` is both necessary and sufficient for a
   simultaneous solution `x - a i ∈ I i` over any finite family of (not necessarily pairwise
   coprime) ideals (`PaperLib.IsBezout.exists_forall_sub_mem_finset_iff`,
   `PaperLib.IsBezout.exists_forall_sub_mem_fin_iff`), with uniqueness modulo the intersection
   of the ideals (`PaperLib.Ideal.sub_mem_finset_inf_of_forall_sub_mem`).
6. **Chain conditions and PID characterizations**: a commutative Bézout ring is Noetherian if and
   only if it is a PID (`PaperLib.IsBezout.isNoetherianRing_iff_isPrincipalIdealRing`), and for a
   Bézout domain the properties of being a PID, Noetherian, a UFD, satisfying `WfDvdMonoid`, and
   satisfying ACCP on principal ideals are all equivalent (`PaperLib.IsBezout.pid_tfae`).
-/

public section

namespace PaperLib

universe u v

/-! ## Section 1: Bézout Domains and Foundational Equivalences -/

namespace IsBezout

/-- A commutative ring `D` is a Bézout domain (`IsDomain D ∧ IsBezout D`) if and only if it is
an integral domain in which every finitely generated ideal is principal. -/
theorem domain_iff_fg_isPrincipal (D : Type u) [CommRing D] :
    IsDomain D ∧ IsBezout D ↔ IsDomain D ∧ ∀ I : Ideal D, I.FG → I.IsPrincipal :=
  and_congr_right fun _ =>
    ⟨fun h I hI => @IsBezout.isPrincipal_of_FG D _ h I hI, fun h => ⟨h⟩⟩

/-- A commutative ring `D` is a Bézout domain (`IsDomain D ∧ IsBezout D`) if and only if it is
an integral domain in which every two-generated ideal is principal. -/
theorem domain_iff_span_pair_isPrincipal (D : Type u) [CommRing D] :
    IsDomain D ∧ IsBezout D ↔
      IsDomain D ∧ ∀ x y : D, (Ideal.span {x, y} : Ideal D).IsPrincipal := by
  rw [IsBezout.iff_span_pair_isPrincipal]

end IsBezout

namespace RingEquiv

/-- Being a Bézout domain is preserved and reflected by ring isomorphisms. -/
theorem isBezout_domain_iff {D : Type u} {E : Type v} [CommRing D] [CommRing E]
    (e : D ≃+* E) : (IsDomain D ∧ IsBezout D) ↔ (IsDomain E ∧ IsBezout E) := by
  constructor
  · rintro ⟨hDomD, hBezD⟩
    exact ⟨e.symm.injective.isDomain e.symm.toRingHom, e.surjective.isBezout e.toRingHom⟩
  · rintro ⟨hDomE, hBezE⟩
    exact ⟨e.injective.isDomain e.toRingHom, e.symm.surjective.isBezout e.symm.toRingHom⟩

end RingEquiv

namespace IsBezout

private lemma isBezout_of_isLocalization {D : Type u} [CommRing D] [IsBezout D]
    (M : Submonoid D) (S : Type v) [CommRing S] [Algebra D S] [IsLocalization M S] :
    IsBezout S := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨a, ⟨s₁, hs₁⟩, rfl⟩ := IsLocalization.exists_mk'_eq M x
  obtain ⟨b, ⟨s₂, hs₂⟩, rfl⟩ := IsLocalization.exists_mk'_eq M y
  have hpr : (Ideal.span ({a * s₂, b * s₁} : Set D) : Ideal D).IsPrincipal :=
    (IsBezout.iff_span_pair_isPrincipal.mp ‹_›) (a * s₂) (b * s₁)
  obtain ⟨d, hd⟩ := hpr.principal
  rw [Ideal.submodule_span_eq] at hd
  have has : a * s₂ ∈ (Ideal.span {d} : Ideal D) :=
    hd ▸ Ideal.subset_span (Set.mem_insert (a * s₂) {b * s₁})
  have hbs : b * s₁ ∈ (Ideal.span {d} : Ideal D) :=
    hd ▸ Ideal.subset_span (Set.mem_insert_of_mem (a * s₂) (Set.mem_singleton (b * s₁)))
  obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp has
  obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_singleton.mp hbs
  have hd_mem : d ∈ (Ideal.span ({a * s₂, b * s₁} : Set D) : Ideal D) :=
    hd ▸ Ideal.subset_span rfl
  obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hd_mem
  let u : Sˣ := (IsLocalization.map_units S (⟨s₁ * s₂, M.mul_mem hs₁ hs₂⟩ : M)).unit
  have hu : (u : S) = algebraMap D S (s₁ * s₂) := rfl
  refine ⟨⟨algebraMap D S d, ?_⟩⟩
  rw [Ideal.submodule_span_eq]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      refine ⟨(u⁻¹ : Sˣ) * algebraMap D S c₁, ?_⟩
      apply IsUnit.mul_left_cancel u.isUnit
      calc
        (u : S) * IsLocalization.mk' S a ⟨s₁, hs₁⟩
          = algebraMap D S s₂ * (IsLocalization.mk' S a ⟨s₁, hs₁⟩ * algebraMap D S s₁) := by
            rw [hu, map_mul]; ring
        _ = algebraMap D S (a * s₂) := by
            rw [IsLocalization.mk'_spec, map_mul]; ring
        _ = algebraMap D S d * algebraMap D S c₁ := by rw [hc₁, map_mul]
        _ = (u : S) * (algebraMap D S d * ((u⁻¹ : Sˣ) * algebraMap D S c₁)) := by
            rw [mul_left_comm (u : S), ← mul_assoc (u : S), Units.mul_inv, one_mul]
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      refine ⟨(u⁻¹ : Sˣ) * algebraMap D S c₂, ?_⟩
      apply IsUnit.mul_left_cancel u.isUnit
      calc
        (u : S) * IsLocalization.mk' S b ⟨s₂, hs₂⟩
          = algebraMap D S s₁ * (IsLocalization.mk' S b ⟨s₂, hs₂⟩ * algebraMap D S s₂) := by
            rw [hu, map_mul]; ring
        _ = algebraMap D S (b * s₁) := by
            rw [IsLocalization.mk'_spec, map_mul]; ring
        _ = algebraMap D S d * algebraMap D S c₂ := by rw [hc₂, map_mul]
        _ = (u : S) * (algebraMap D S d * ((u⁻¹ : Sˣ) * algebraMap D S c₂)) := by
            rw [mul_left_comm (u : S), ← mul_assoc (u : S), Units.mul_inv, one_mul]
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    refine ⟨algebraMap D S r₁ * (u : S), algebraMap D S r₂ * (u : S), ?_⟩
    calc
      algebraMap D S r₁ * (u : S) * IsLocalization.mk' S a ⟨s₁, hs₁⟩ +
          algebraMap D S r₂ * (u : S) * IsLocalization.mk' S b ⟨s₂, hs₂⟩
        = algebraMap D S r₁ * (algebraMap D S s₂ *
            (IsLocalization.mk' S a ⟨s₁, hs₁⟩ * algebraMap D S s₁)) +
          algebraMap D S r₂ * (algebraMap D S s₁ *
            (IsLocalization.mk' S b ⟨s₂, hs₂⟩ * algebraMap D S s₂)) := by
          rw [hu, map_mul]; ring
      _ = algebraMap D S (r₁ * (a * s₂) + r₂ * (b * s₁)) := by
          rw [IsLocalization.mk'_spec, IsLocalization.mk'_spec, map_add, map_mul, map_mul,
            map_mul, map_mul]
          ring
      _ = algebraMap D S d := by rw [hr]

/-- Every localization of a Bézout domain at a multiplicative submonoid of nonzero elements is
again a Bézout domain. -/
theorem isDomain_and_isBezout_of_isLocalization (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    (M : Submonoid D) (hM : M ≤ nonZeroDivisors D) (S : Type v) [CommRing S] [Algebra D S]
    [IsLocalization M S] : IsDomain S ∧ IsBezout S :=
  ⟨IsLocalization.isDomain_of_le_nonZeroDivisors S hM, isBezout_of_isLocalization M S⟩

/-- Concrete non-vacuity witness: the ring of integers `ℤ` is a Bézout domain. -/
theorem isDomain_and_isBezout_int : IsDomain ℤ ∧ IsBezout ℤ :=
  ⟨inferInstance, inferInstance⟩

/-- Concrete non-vacuity witness: the field of rational numbers `ℚ` is a Bézout domain. -/
theorem isDomain_and_isBezout_rat : IsDomain ℚ ∧ IsBezout ℚ :=
  ⟨inferInstance, inferInstance⟩

/-- Sharp negative witness: the polynomial ring `ℤ[X]` is an integral domain that is not a
Bézout domain, since `(2, X)` is not principal. -/
theorem isDomain_and_not_isBezout_polynomial_int :
    IsDomain (Polynomial ℤ) ∧ ¬ IsBezout (Polynomial ℤ) := by
  refine ⟨inferInstance, fun hBez => ?_⟩
  have hpr : (Ideal.span ({(2 : Polynomial ℤ), Polynomial.X} : Set (Polynomial ℤ)) :
      Ideal (Polynomial ℤ)).IsPrincipal :=
    (IsBezout.iff_span_pair_isPrincipal.mp hBez) 2 Polynomial.X
  obtain ⟨p, hp⟩ := hpr.principal
  rw [Ideal.submodule_span_eq] at hp
  have h2_mem : (2 : Polynomial ℤ) ∈ (Ideal.span {p} : Ideal (Polynomial ℤ)) :=
    hp ▸ Ideal.subset_span (Set.mem_insert (2 : Polynomial ℤ) {Polynomial.X})
  have hX_mem : Polynomial.X ∈ (Ideal.span {p} : Ideal (Polynomial ℤ)) :=
    hp ▸ Ideal.subset_span (Set.mem_insert_of_mem 2 (Set.mem_singleton Polynomial.X))
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp h2_mem
  obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp hX_mem
  have h2_ne : (2 : Polynomial ℤ) ≠ 0 := by norm_num
  have hp_ne : p ≠ 0 := fun h => h2_ne (by simp [h] at hq₁)
  have hq₁_ne : q₁ ≠ 0 := fun h => h2_ne (by simp [h] at hq₁)
  have hdeg : p.natDegree + q₁.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hp_ne hq₁_ne, ← hq₁]
    change (Polynomial.C (2 : ℤ)).natDegree = 0
    exact Polynomial.natDegree_C 2
  have hpC : p = Polynomial.C (p.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_add_eq_zero_right hdeg)
  have hcoeff : p.coeff 0 * q₂.coeff 1 = 1 := by
    have h1 := congrArg (fun f : Polynomial ℤ => f.coeff 1) hq₂
    rw [Polynomial.coeff_X_one, hpC, Polynomial.coeff_C_mul] at h1
    exact h1.symm
  have h1_mem : (1 : Polynomial ℤ) ∈ (Ideal.span {p} : Ideal (Polynomial ℤ)) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.C (q₂.coeff 1), ?_⟩
    rw [hpC, ← Polynomial.C_mul, hcoeff, Polynomial.C_1]
  rw [← hp, Ideal.mem_span_pair] at h1_mem
  obtain ⟨f, g, hfg⟩ := h1_mem
  change f * Polynomial.C (2 : ℤ) + g * Polynomial.X = 1 at hfg
  have hev := congrArg (fun u : Polynomial ℤ => u.eval 0) hfg
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, add_zero, Polynomial.eval_one] at hev
  omega

/-! ## Section 2: GCD Structure, Euclid's Lemma, Integral Closure, and Flat-Coherence -/

/-- Every Bézout domain admits a `GCDMonoid` structure. -/
theorem toGCDDomain_nonempty (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    Nonempty (GCDMonoid D) := by
  classical
  exact ⟨IsBezout.toGCDDomain D⟩

/-- Every Bézout domain is a GCD monoid (`IsGCDMonoid D`). -/
theorem isGCDMonoid_of_isDomain (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    IsGCDMonoid D := by
  classical
  let _ : GCDMonoid D := IsBezout.toGCDDomain D
  exact inferInstance

/-- Euclid's lemma in a commutative Bézout ring: if `a` and `b` are relatively prime and
`a ∣ b * c`, then `a ∣ c`. -/
theorem euclid_lemma {D : Type u} [CommRing D] [IsBezout D] {a b c : D}
    (hab : IsRelPrime a b) (h : a ∣ b * c) : a ∣ c :=
  (isRelPrime_iff_isCoprime.mp hab).dvd_of_dvd_mul_left h

/-- Every Bézout domain is integrally closed in its field of fractions. -/
theorem isIntegrallyClosed (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    IsIntegrallyClosed D := by
  exact GCDMonoid.toIsIntegrallyClosed

/-- In a Bézout domain, the intersection of two principal ideals is principal (generated by
a least common multiple of their generators). -/
theorem inf_isPrincipal_of_isPrincipal {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    {I J : Ideal D} (hI : I.IsPrincipal) (hJ : J.IsPrincipal) : (I ⊓ J).IsPrincipal := by
  classical
  let _ : GCDMonoid D := IsBezout.toGCDDomain D
  obtain ⟨a, ha⟩ := hI.principal
  obtain ⟨b, hb⟩ := hJ.principal
  refine ⟨⟨lcm a b, ?_⟩⟩
  ext x
  rw [Submodule.mem_inf, ha, hb, Ideal.submodule_span_eq, Ideal.submodule_span_eq,
    Ideal.submodule_span_eq, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton, lcm_dvd_iff]

/-- In a Bézout domain, the intersection of two finitely generated ideals is principal. -/
theorem inf_isPrincipal_of_fg {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    {I J : Ideal D} (hI : I.FG) (hJ : J.FG) : (I ⊓ J).IsPrincipal :=
  inf_isPrincipal_of_isPrincipal
    (IsBezout.isPrincipal_of_FG I hI) (IsBezout.isPrincipal_of_FG J hJ)

/-- In a Bézout domain, every finite intersection of finitely generated ideals is principal. -/
theorem finset_inf_isPrincipal_of_fg {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    {ι : Type*} (s : Finset ι) (I : ι → Ideal D) (hI : ∀ i ∈ s, (I i).FG) :
    (s.inf I).IsPrincipal := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.inf_empty]
    exact ⟨⟨1, by simp [Ideal.submodule_span_eq]⟩⟩
  | @insert a s _ ih =>
    rw [Finset.inf_insert]
    have ha : (I a).IsPrincipal :=
      IsBezout.isPrincipal_of_FG (I a) (hI a (Finset.mem_insert_self a s))
    have hs : (s.inf I).IsPrincipal :=
      ih fun i hi => hI i (Finset.mem_insert_of_mem hi)
    exact inf_isPrincipal_of_isPrincipal ha hs

/-- Over a Bézout domain, a module is flat if and only if its torsion submodule vanishes. -/
theorem flat_iff_torsion_eq_bot {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] :
    Module.Flat D M ↔ Submodule.torsion D M = ⊥ :=
  Module.Flat.flat_iff_torsion_eq_bot_of_isBezout

/-- Over a Bézout domain, a module is flat if and only if it is torsion-free. -/
theorem flat_iff_isTorsionFree {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] :
    Module.Flat D M ↔ Module.IsTorsionFree D M := by
  rw [flat_iff_torsion_eq_bot, Submodule.isTorsionFree_iff_torsion_eq_bot]

/-- Combined arithmetic summary for a Bézout domain: GCD structure, integral closure,
Euclid's lemma, irreducibility equals primality, and principality of binary intersections of
finitely generated ideals. -/
theorem isGCD_and_integrallyClosed (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    IsGCDMonoid D ∧ Nonempty (GCDMonoid D) ∧ IsIntegrallyClosed D ∧
      (∀ {a b c : D}, IsRelPrime a b → a ∣ b * c → a ∣ c) ∧
      (∀ {p : D}, Irreducible p ↔ Prime p) ∧
      (∀ {I J : Ideal D}, I.FG → J.FG → (I ⊓ J).IsPrincipal) :=
  ⟨isGCDMonoid_of_isDomain D, toGCDDomain_nonempty D,
    isIntegrallyClosed D, fun hab h => euclid_lemma hab h,
    fun {p} => ⟨fun hp => ⟨hp.ne_zero, hp.not_isUnit, fun a _ h =>
      (dvd_or_isCoprime p a hp).imp_right fun hc => hc.dvd_of_dvd_mul_left h⟩,
      Prime.irreducible⟩,
    fun hI hJ => inf_isPrincipal_of_fg hI hJ⟩

end IsBezout

/-! ## Section 3: Unimodular `SL_n` Completion and Kaplansky Right Hermite Reduction -/

namespace Ideal

/-- A finite family of ring elements `v : ι → R` generates the unit ideal if and only if there
exists a dual vector `c : ι → R` with `v ⬝ᵥ c = 1`. -/
theorem span_range_eq_top_iff_exists_dotProduct_eq_one {R : Type u} [CommRing R]
    {ι : Type*} [Fintype ι] (v : ι → R) :
    Ideal.span (Set.range v) = ⊤ ↔ ∃ c : ι → R, v ⬝ᵥ c = 1 := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [dotProduct, mul_comm] using hc
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [dotProduct, mul_comm] using hc

end Ideal

namespace IsBezout

private def liftBlockMatrix {R : Type u} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases 0 fun j => B i j

private lemma liftBlockMatrix_zero_zero {R : Type u} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : liftBlockMatrix B 0 0 = 1 := rfl

private lemma liftBlockMatrix_zero_succ {R : Type u} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (j : Fin n) : liftBlockMatrix B 0 j.succ = 0 := rfl

private lemma det_liftBlockMatrix {R : Type u} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : (liftBlockMatrix B).det = B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest :
      ∑ j : Fin n,
        (-1 : R) ^ (j.succ : ℕ) * liftBlockMatrix B 0 j.succ *
          ((liftBlockMatrix B).submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [liftBlockMatrix_zero_succ]
  rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, liftBlockMatrix_zero_zero, one_mul]
  rfl

private def liftBlockSL {R : Type u} [CommRing R] {n : ℕ}
    (U : Matrix.SpecialLinearGroup (Fin n) R) : Matrix.SpecialLinearGroup (Fin (n + 1)) R :=
  ⟨liftBlockMatrix (U : Matrix (Fin n) (Fin n) R), by
    rw [det_liftBlockMatrix]
    exact U.prop⟩

private lemma mul_liftBlockSL_zero_succ {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (U : Matrix.SpecialLinearGroup (Fin n) R)
    (hrow : ∀ j : Fin n, A 0 j.succ = 0) (j : Fin n) :
    (A * (liftBlockSL U : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) 0 j.succ = 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  change A 0 0 * liftBlockMatrix (U : Matrix (Fin n) (Fin n) R) 0 j.succ +
    ∑ k : Fin n, A 0 k.succ * liftBlockMatrix (U : Matrix (Fin n) (Fin n) R) k.succ j.succ = 0
  rw [liftBlockMatrix_zero_succ, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hrow k, zero_mul]

private lemma mul_liftBlockSL_succ_succ {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (U : Matrix.SpecialLinearGroup (Fin n) R) (i : Fin m) (j : Fin n) :
    (A * (liftBlockSL U : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) i.succ j.succ =
      (A.submatrix Fin.succ Fin.succ * (U : Matrix (Fin n) (Fin n) R)) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  change A i.succ 0 * liftBlockMatrix (U : Matrix (Fin n) (Fin n) R) 0 j.succ +
    ∑ k : Fin n, A i.succ k.succ * liftBlockMatrix (U : Matrix (Fin n) (Fin n) R) k.succ j.succ =
    ∑ k : Fin n, A i.succ k.succ * (U : Matrix (Fin n) (Fin n) R) k j
  rw [liftBlockMatrix_zero_succ, mul_zero, zero_add]
  rfl

private def topLeftTwoEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

private lemma topLeftTwoEquiv_symm_zero (n : ℕ) :
    (topLeftTwoEquiv n).symm 0 = Sum.inl 0 := by
  apply (topLeftTwoEquiv n).injective
  ext
  simp [topLeftTwoEquiv, finSumFinEquiv_apply_left]

private lemma topLeftTwoEquiv_symm_one (n : ℕ) :
    (topLeftTwoEquiv (n + 1)).symm (Fin.succ 0) = Sum.inl 1 := by
  apply (topLeftTwoEquiv (n + 1)).injective
  ext
  simp [topLeftTwoEquiv, finSumFinEquiv_apply_left]

private lemma topLeftTwoEquiv_symm_succ_succ {n : ℕ} (j : Fin n) :
    (topLeftTwoEquiv n).symm j.succ.succ = Sum.inr j := by
  apply (topLeftTwoEquiv n).injective
  ext
  simp [topLeftTwoEquiv, finSumFinEquiv_apply_right]

private def topLeftTwoMatrix {R : Type u} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.reindex (topLeftTwoEquiv n) (topLeftTwoEquiv n)
    (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin n) (Fin n) R))

private def topLeftTwoSL {R : Type u} [CommRing R] (n : ℕ)
    (U : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix.SpecialLinearGroup (Fin (n + 2)) R :=
  ⟨topLeftTwoMatrix n (U : Matrix (Fin 2) (Fin 2) R), by
    rw [topLeftTwoMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
    exact U.prop⟩

private lemma topLeftTwoMatrix_zero_zero {R : Type u} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) : topLeftTwoMatrix n A 0 0 = A 0 0 := by
  simp [topLeftTwoMatrix, topLeftTwoEquiv_symm_zero]

private lemma topLeftTwoMatrix_zero_one {R : Type u} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) : topLeftTwoMatrix (n + 1) A 0 (Fin.succ 0) = A 0 1 := by
  change Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    ((topLeftTwoEquiv (n + 1)).symm 0) ((topLeftTwoEquiv (n + 1)).symm (Fin.succ 0)) = A 0 1
  rw [topLeftTwoEquiv_symm_zero, topLeftTwoEquiv_symm_one]
  rfl

private lemma topLeftTwoMatrix_zero_succ_succ {R : Type u} [CommRing R] (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (j : Fin n) :
    topLeftTwoMatrix n A 0 j.succ.succ = 0 := by
  simp [topLeftTwoMatrix, topLeftTwoEquiv_symm_zero, topLeftTwoEquiv_symm_succ_succ]

private lemma exists_factor_unimodular_of_ne_zero {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] {n : ℕ} {r : Fin n → D} (hr : r ≠ 0) :
    ∃ (g : D) (w : Fin n → D),
      Ideal.span (Set.range w) = ⊤ ∧ ∀ j : Fin n, r j = g * w j := by
  classical
  have hfg : (Ideal.span (Set.range r) : Ideal D).FG :=
    Submodule.fg_span (Set.finite_range r)
  have hpr : (Ideal.span (Set.range r) : Ideal D).IsPrincipal :=
    IsBezout.isPrincipal_of_FG _ hfg
  obtain ⟨g, hg⟩ := hpr.principal
  rw [Ideal.submodule_span_eq] at hg
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hr
    ext j
    have hj : r j ∈ (Ideal.span {g} : Ideal D) := by
      rw [← hg]
      exact Ideal.subset_span ⟨j, rfl⟩
    rw [hg0, Ideal.span_singleton_zero] at hj
    exact hj
  have hdvd : ∀ j : Fin n, g ∣ r j := by
    intro j
    have hj : r j ∈ (Ideal.span {g} : Ideal D) := by
      rw [← hg]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.mp hj
  choose w hw using hdvd
  have hg_mem : g ∈ (Ideal.span (Set.range r) : Ideal D) := by
    rw [hg]
    exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg_mem
  have hdot : w ⬝ᵥ c = 1 := by
    have hmul : g * (w ⬝ᵥ c) = g * 1 := by
      calc
        g * (w ⬝ᵥ c) = ∑ j : Fin n, g * (w j * c j) := by
          simp only [dotProduct, Finset.mul_sum]
        _ = ∑ j : Fin n, c j * r j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hw j]
          ring
        _ = g := hc
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  exact ⟨g, w, (Ideal.span_range_eq_top_iff_exists_dotProduct_eq_one w).mpr ⟨c, hdot⟩, hw⟩

private lemma exists_sl_firstRow_succ_succ {D : Type u} [CommRing D] [IsDomain D] [IsBezout D] :
    ∀ (k : ℕ) (v : Fin (k + 2) → D), Ideal.span (Set.range v) = ⊤ →
      ∃ S : Matrix.SpecialLinearGroup (Fin (k + 2)) D,
        (S : Matrix (Fin (k + 2)) (Fin (k + 2)) D) 0 = v
  | 0, v, hv => by
    obtain ⟨c, hc⟩ := (Ideal.span_range_eq_top_iff_exists_dotProduct_eq_one v).mp hv
    have hdet : (Matrix.of ![![v 0, v 1], ![-c 1, c 0]]).det = 1 := by
      rw [Matrix.det_fin_two]
      simpa [dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_neg] using hc
    refine ⟨⟨Matrix.of ![![v 0, v 1], ![-c 1, c 0]], hdet⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  | k + 1, v, hv => by
    let t : Fin (k + 2) → D := fun j => v j.succ
    by_cases ht : t = 0
    · obtain ⟨c, hc⟩ := (Ideal.span_range_eq_top_iff_exists_dotProduct_eq_one v).mp hv
      have hv0c0 : v 0 * c 0 = 1 := by
        have ht0 : ∀ j : Fin (k + 2), v j.succ = 0 := fun j => congr_fun ht j
        simpa [dotProduct, Fin.sum_univ_succ, ht0] using hc
      let d : Fin (k + 3) → D := Fin.cons (v 0) (Fin.cons (c 0) fun _ => 1)
      have hdet : (Matrix.diagonal d).det = 1 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp [d, hv0c0]
      refine ⟨⟨Matrix.diagonal d, hdet⟩, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [d]
      · have hj : v j.succ = 0 := congr_fun ht j
        simp [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm, hj]
    · obtain ⟨g, w, hw, ht_eq⟩ := exists_factor_unimodular_of_ne_zero ht
      obtain ⟨S', hS'⟩ := exists_sl_firstRow_succ_succ k w hw
      obtain ⟨c, hc⟩ := (Ideal.span_range_eq_top_iff_exists_dotProduct_eq_one v).mp hv
      let a : D := c 0
      let b : D := ∑ j : Fin (k + 2), w j * c j.succ
      have hab : v 0 * a + g * b = 1 := by
        calc
          v 0 * a + g * b = v 0 * c 0 + ∑ j : Fin (k + 2), g * w j * c j.succ := by
            simp only [a, b, Finset.mul_sum, mul_assoc]
          _ = v 0 * c 0 + ∑ j : Fin (k + 2), v j.succ * c j.succ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ht_eq j]
          _ = v ⬝ᵥ c := by
            rw [dotProduct]
            symm
            exact Fin.sum_univ_succ _
          _ = 1 := hc
      have hdetU0 : (Matrix.of ![![v 0, g], ![-b, a]]).det = 1 := by
        rw [Matrix.det_fin_two]
        simpa [sub_eq_add_neg, mul_neg] using hab
      let U₀ : Matrix.SpecialLinearGroup (Fin 2) D :=
        ⟨Matrix.of ![![v 0, g], ![-b, a]], hdetU0⟩
      refine ⟨topLeftTwoSL (k + 1) U₀ * liftBlockSL S', ?_⟩
      ext i
      change (topLeftTwoMatrix (k + 1) (U₀ : Matrix (Fin 2) (Fin 2) D) *
        liftBlockMatrix (S' : Matrix (Fin (k + 2)) (Fin (k + 2)) D)) 0 i = v i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMatrix_zero_zero, mul_one,
          topLeftTwoMatrix_zero_zero]
        have hsum :
            ∑ m : Fin (k + 2),
              topLeftTwoMatrix (k + 1) (U₀ : Matrix (Fin 2) (Fin 2) D) 0 m.succ *
                liftBlockMatrix (S' : Matrix (Fin (k + 2)) (Fin (k + 2)) D) m.succ 0 = 0 :=
          Finset.sum_eq_zero fun m _ => by
            change topLeftTwoMatrix (k + 1) _ 0 m.succ * 0 = 0
            exact mul_zero _
        rw [hsum, add_zero]
        rfl
      · rw [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMatrix_zero_succ, mul_zero, zero_add,
          Fin.sum_univ_succ, topLeftTwoMatrix_zero_one]
        have hsum :
            ∑ m : Fin (k + 1),
              topLeftTwoMatrix (k + 1) (U₀ : Matrix (Fin 2) (Fin 2) D) 0 m.succ.succ *
                liftBlockMatrix (S' : Matrix (Fin (k + 2)) (Fin (k + 2)) D)
                  m.succ.succ j.succ = 0 :=
          Finset.sum_eq_zero fun m _ => by
            rw [topLeftTwoMatrix_zero_succ_succ, zero_mul]
        rw [hsum, add_zero]
        change g * (S' : Matrix (Fin (k + 2)) (Fin (k + 2)) D) 0 j = v j.succ
        rw [congr_fun hS' j, ← ht_eq j]

/-- Over a Bézout domain `D`, every unimodular row `v : Fin n → D` (satisfying
`Ideal.span (Set.range v) = ⊤`) of length `n ≥ 2` is the first row of a special linear matrix
`S ∈ SL_n(D)`. -/
theorem exists_sl_firstRow_of_span_range_eq_top (D : Type u) [CommRing D] [IsDomain D]
    [IsBezout D] {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n → D}
    (hv : Ideal.span (Set.range v) = ⊤) :
    ∃ S : Matrix.SpecialLinearGroup (Fin n) D,
      (S : Matrix (Fin n) (Fin n) D) 0 = v := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  obtain ⟨S, hS⟩ := exists_sl_firstRow_succ_succ k v hv
  refine ⟨S, ?_⟩
  convert hS

/-- **Kaplansky right Hermite reduction** over a Bézout domain: every `m × n` matrix `A` over
a Bézout domain `D` can be right-multiplied by a unimodular matrix `U ∈ SL_n(D)` so that
`A * U` is lower-triangular (`(A * U) i j = 0` whenever `i < j`). -/
theorem kaplansky_rightHermite_sl (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) :
    ∃ U : Matrix.SpecialLinearGroup (Fin n) D,
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) < (j : ℕ) →
        (A * (U : Matrix (Fin n) (Fin n) D)) i j = 0 := by
  induction m generalizing n with
  | zero =>
    exact ⟨1, fun i => Fin.elim0 i⟩
  | succ m ih =>
    match n with
    | 0 =>
      exact ⟨1, fun _ j => Fin.elim0 j⟩
    | 1 =>
      exact ⟨1, fun i j hij => by omega⟩
    | k + 2 =>
      by_cases hrow0 : A 0 = 0
      · obtain ⟨U₁, hU₁⟩ := ih (A.submatrix Fin.succ Fin.succ)
        refine ⟨liftBlockSL U₁, fun i j => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => by simp at h) (fun j' _ => ?_) j
          exact mul_liftBlockSL_zero_succ A U₁ (fun t => by simp [hrow0]) j'
        · refine Fin.cases (fun h => by simp at h) (fun j' hij => ?_) j
          rw [mul_liftBlockSL_succ_succ]
          exact hU₁ i' j' (Nat.succ_lt_succ_iff.mp hij)
      · obtain ⟨g, w, hw_uni, hw_eq⟩ := exists_factor_unimodular_of_ne_zero hrow0
        obtain ⟨S, hS⟩ :=
          exists_sl_firstRow_of_span_range_eq_top D (n := k + 2) (by omega) hw_uni
        let A₁ : Matrix (Fin (m + 1)) (Fin (k + 2)) D :=
          A * ((S⁻¹ : Matrix.SpecialLinearGroup (Fin (k + 2)) D) :
            Matrix (Fin (k + 2)) (Fin (k + 2)) D)
        have hA₁_row : ∀ j : Fin (k + 1), A₁ 0 j.succ = 0 := by
          intro j
          change (A * ((S⁻¹ : Matrix.SpecialLinearGroup (Fin (k + 2)) D) :
            Matrix (Fin (k + 2)) (Fin (k + 2)) D)) 0 j.succ = 0
          rw [Matrix.mul_apply]
          have hfact :
              ∑ t : Fin (k + 2),
                A 0 t * ((S⁻¹ : Matrix.SpecialLinearGroup (Fin (k + 2)) D) :
                  Matrix (Fin (k + 2)) (Fin (k + 2)) D) t j.succ =
                g * ((S : Matrix (Fin (k + 2)) (Fin (k + 2)) D) *
                  ((S⁻¹ : Matrix.SpecialLinearGroup (Fin (k + 2)) D) :
                    Matrix (Fin (k + 2)) (Fin (k + 2)) D)) 0 j.succ := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hw_eq t, ← congr_fun hS t, mul_assoc]
          rw [hfact]
          have hmul_inv :
              (S : Matrix (Fin (k + 2)) (Fin (k + 2)) D) *
                ((S⁻¹ : Matrix.SpecialLinearGroup (Fin (k + 2)) D) :
                  Matrix (Fin (k + 2)) (Fin (k + 2)) D) = 1 :=
            congr_arg Subtype.val (mul_inv_cancel S)
          rw [hmul_inv, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm, mul_zero]
        obtain ⟨U₁, hU₁⟩ := ih (A₁.submatrix Fin.succ Fin.succ)
        refine ⟨S⁻¹ * liftBlockSL U₁, fun i j => ?_⟩
        have hassoc :
            A * ((S⁻¹ * liftBlockSL U₁ : Matrix.SpecialLinearGroup (Fin (k + 2)) D) :
              Matrix (Fin (k + 2)) (Fin (k + 2)) D) =
              A₁ * (liftBlockSL U₁ : Matrix (Fin (k + 2)) (Fin (k + 2)) D) := by
          simp [A₁, Matrix.mul_assoc]
        rw [hassoc]
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => by simp at h) (fun j' _ => ?_) j
          exact mul_liftBlockSL_zero_succ A₁ U₁ hA₁_row j'
        · refine Fin.cases (fun h => by simp at h) (fun j' hij => ?_) j
          rw [mul_liftBlockSL_succ_succ]
          exact hU₁ i' j' (Nat.succ_lt_succ_iff.mp hij)

end IsBezout

namespace Matrix

/-- Concrete `2 × 2` witness of Kaplansky right Hermite reduction over `ℤ`: the non-triangular
matrix `!![2, 3; 4, 5]` is reduced by `U = !![-1, -3; 1, 2] ∈ SL_2(ℤ)` to the
lower-triangular matrix `!![1, 0; 1, -2]`. -/
private theorem kaplansky_rightHermite_sl_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 3], ![4, 5]]
    A 0 1 ≠ 0 ∧
      ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (∀ (i j : Fin 2), (i : ℕ) < (j : ℕ) →
          (A * (U : Matrix (Fin 2) (Fin 2) ℤ)) i j = 0) ∧
        A * (U : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![1, -2]] := by
  intro A
  refine ⟨by decide, ?_⟩
  let U : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![-1, -3], ![1, 2]], by simp [Matrix.det_fin_two]⟩
  have hprod : A * (U : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![1, -2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨U, ?_, hprod⟩
  intro i j hij
  rw [hprod]
  fin_cases i <;> fin_cases j <;> simp_all

end Matrix

namespace IsBezout

/-! ## Section 4: Finitely Generated Torsion-Free Modules over Bézout Domains -/

private lemma fg_submodule_pi_exists_fin_basis {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] :
    ∀ (r : ℕ) (N : Submodule D (Fin r → D)), N.FG →
      ∃ m : ℕ, Nonempty (Module.Basis (Fin m) D N)
  | 0, N, _ => by
    have : Subsingleton N := inferInstance
    exact ⟨0, ⟨Module.Basis.empty (N : Type u)⟩⟩
  | r + 1, N, hN => by
    classical
    have : Module.Finite D N := Module.Finite.iff_fg.mpr hN
    let π : (Fin (r + 1) → D) →ₗ[D] D := LinearMap.proj 0
    let I : Ideal D := N.map π
    have hI_fg : I.FG := hN.map π
    have hI_pr : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI_fg
    obtain ⟨d, hd⟩ := hI_pr.principal
    rw [Ideal.submodule_span_eq] at hd
    by_cases hd0 : d = 0
    · let tail : N →ₗ[D] (Fin r → D) :=
        { toFun := fun x j => (x : Fin (r + 1) → D) j.succ
          map_add' := fun x y => by ext j; simp
          map_smul' := fun a x => by ext j; simp }
      have h_inj : Function.Injective tail := by
        intro x y hxy
        apply Subtype.ext
        ext i
        refine Fin.cases ?_ (fun j => congr_fun hxy j) i
        have hx0 : (x : Fin (r + 1) → D) 0 ∈ (Ideal.span {d} : Ideal D) := by
          rw [← hd]
          exact ⟨x.1, x.2, rfl⟩
        have hy0 : (y : Fin (r + 1) → D) 0 ∈ (Ideal.span {d} : Ideal D) := by
          rw [← hd]
          exact ⟨y.1, y.2, rfl⟩
        rw [hd0, Ideal.span_singleton_zero, Ideal.mem_bot] at hx0 hy0
        rw [hx0, hy0]
      have : Module.Finite D (LinearMap.range tail) :=
        Module.Finite.of_surjective tail.rangeRestrict tail.surjective_rangeRestrict
      obtain ⟨m, ⟨b⟩⟩ :=
        fg_submodule_pi_exists_fin_basis r (LinearMap.range tail)
          (Module.Finite.iff_fg.mp inferInstance)
      let e : LinearMap.range tail ≃ₗ[D] N := (LinearEquiv.ofInjective tail h_inj).symm
      exact ⟨m, ⟨b.map e⟩⟩
    · have hd_mem : d ∈ I := by
        rw [hd]
        exact Ideal.subset_span rfl
      obtain ⟨x₀, hx₀N, hx₀_eq⟩ := hd_mem
      have hdiv : ∀ y : N, ∃ c : D, (y : Fin (r + 1) → D) 0 = c * d := by
        intro y
        have hy_mem : (y : Fin (r + 1) → D) 0 ∈ (Ideal.span {d} : Ideal D) := by
          rw [← hd]
          exact ⟨y.1, y.2, rfl⟩
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy_mem
        exact ⟨c, by rw [hc, mul_comm]⟩
      choose φFun hφFun using hdiv
      let φ : N →ₗ[D] D :=
        { toFun := φFun
          map_add' := fun y₁ y₂ => mul_right_cancel₀ hd0 <| by
            rw [add_mul, ← hφFun y₁, ← hφFun y₂, ← hφFun (y₁ + y₂)]
            rfl
          map_smul' := fun a y => mul_right_cancel₀ hd0 <| by
            rw [RingHom.id_apply, smul_eq_mul, mul_assoc, ← hφFun y, ← hφFun (a • y)]
            rfl }
      have hφx₀ : φ ⟨x₀, hx₀N⟩ = 1 := by
        change φFun ⟨x₀, hx₀N⟩ = 1
        exact mul_right_cancel₀ hd0 (by rw [one_mul, ← hφFun ⟨x₀, hx₀N⟩]; exact hx₀_eq)
      let projKer : N →ₗ[D] LinearMap.ker φ :=
        { toFun := fun y => ⟨y - φ y • ⟨x₀, hx₀N⟩, by
            rw [LinearMap.mem_ker, map_sub, map_smul, hφx₀, smul_eq_mul, mul_one, sub_self]⟩
          map_add' := fun y₁ y₂ => by
            ext1
            change (y₁ + y₂ : N) - φ (y₁ + y₂) • ⟨x₀, hx₀N⟩ =
              (y₁ - φ y₁ • ⟨x₀, hx₀N⟩) + (y₂ - φ y₂ • ⟨x₀, hx₀N⟩)
            rw [map_add, add_smul]
            abel
          map_smul' := fun a y => by
            ext1
            change (a • y : N) - φ (a • y) • ⟨x₀, hx₀N⟩ =
              a • (y - φ y • ⟨x₀, hx₀N⟩)
            rw [map_smul, smul_eq_mul, mul_smul, smul_sub] }
      have hproj_surj : Function.Surjective projKer := by
        intro k
        refine ⟨k.1, ?_⟩
        ext1
        have hk : φ k.1 = 0 := k.2
        simp [projKer, hk]
      have : Module.Finite D (LinearMap.ker φ) := Module.Finite.of_surjective projKer hproj_surj
      let splitEquiv : (D × LinearMap.ker φ) ≃ₗ[D] N :=
        { toFun := fun p => p.1 • ⟨x₀, hx₀N⟩ + p.2.1
          invFun := fun y => (φ y, projKer y)
          map_add' := fun p q => by
            ext i
            simp [add_smul]
            ring
          map_smul' := fun a p => by
            simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul,
              RingHom.id_apply, smul_add, mul_smul]
          left_inv := fun p => by
            have h1 : φ (p.1 • ⟨x₀, hx₀N⟩ + p.2.1) = p.1 := by
              rw [map_add, map_smul, hφx₀, smul_eq_mul, mul_one,
                show φ p.2.1 = 0 from p.2.2, add_zero]
            refine Prod.ext h1 ?_
            ext1
            change p.1 • ⟨x₀, hx₀N⟩ + p.2.1 - φ (p.1 • ⟨x₀, hx₀N⟩ + p.2.1) • ⟨x₀, hx₀N⟩ = p.2.1
            rw [h1]
            abel
          right_inv := fun y => by
            simp [projKer] }
      let tailK : LinearMap.ker φ →ₗ[D] (Fin r → D) :=
        { toFun := fun k j => (k.1 : Fin (r + 1) → D) j.succ
          map_add' := fun k₁ k₂ => by ext j; simp
          map_smul' := fun a k => by ext j; simp }
      have htailK_inj : Function.Injective tailK := by
        intro k₁ k₂ hk
        apply Subtype.ext
        apply Subtype.ext
        ext i
        refine Fin.cases ?_ (fun j => congr_fun hk j) i
        have hk₁ : (k₁.1 : Fin (r + 1) → D) 0 = 0 := by
          have := hφFun k₁.1
          rw [show φFun k₁.1 = φ k₁.1 from rfl, k₁.2, zero_mul] at this
          exact this
        have hk₂ : (k₂.1 : Fin (r + 1) → D) 0 = 0 := by
          have := hφFun k₂.1
          rw [show φFun k₂.1 = φ k₂.1 from rfl, k₂.2, zero_mul] at this
          exact this
        rw [hk₁, hk₂]
      have : Module.Finite D (LinearMap.range tailK) :=
        Module.Finite.of_surjective tailK.rangeRestrict tailK.surjective_rangeRestrict
      obtain ⟨m, ⟨bK⟩⟩ :=
        fg_submodule_pi_exists_fin_basis r (LinearMap.range tailK)
          (Module.Finite.iff_fg.mp inferInstance)
      let bK' : Module.Basis (Fin m) D (LinearMap.ker φ) :=
        bK.map (LinearEquiv.ofInjective tailK htailK_inj).symm
      let b1 : Module.Basis (Fin 1) D D := Module.Basis.singleton (Fin 1) D
      let bProd : Module.Basis (Fin (1 + m)) D (D × LinearMap.ker φ) :=
        (b1.prod bK').reindex finSumFinEquiv
      exact ⟨1 + m, ⟨bProd.map splitEquiv⟩⟩

/-- Every finitely generated torsion-free module over a Bézout domain admits a finite basis
indexed by `Fin r` for some `r : ℕ`. -/
theorem fgTorsionFree_exists_fin_basis (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] [Module.Finite D M] [Module.IsTorsionFree D M] :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) D M) := by
  classical
  let S := nonZeroDivisors D
  let K := Localization S
  let _ : Field K := IsFractionRing.toField D
  let V := LocalizedModule S M
  let ι : M →ₗ[D] V := LocalizedModule.mkLinearMap S M
  have hι_inj : Function.Injective ι :=
    (IsLocalizedModule.injective_iff_isRegular S ι).mpr fun c =>
      Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero c.2))
  have : Module.Finite K V := inferInstance
  let r : ℕ := Module.finrank K V
  let b : Module.Basis (Fin r) K V := Module.finBasis K V
  obtain ⟨T, hT⟩ := (‹Module.Finite D M›).fg_top
  obtain ⟨c, hc⟩ :=
    IsLocalization.exist_integer_multiples S (T ×ˢ Finset.univ)
      fun p : M × Fin r => b.repr (ι p.1) p.2
  let GoodSub : Submodule D M :=
    { carrier := {x : M | ∀ j : Fin r, IsLocalization.IsInteger D ((c : D) • b.repr (ι x) j)}
      zero_mem' := fun j => by
        simp only [map_zero, Finsupp.zero_apply, smul_zero]
        exact IsLocalization.isInteger_zero
      add_mem' := fun {x y} hx hy j => by
        simp only [map_add, Finsupp.add_apply, smul_add]
        exact IsLocalization.isInteger_add (hx j) (hy j)
      smul_mem' := fun a {x} hx j => by
        have hsm :
            (c : D) • b.repr (ι (a • x)) j = a • ((c : D) • b.repr (ι x) j) := by
          have hι_smul : ι (a • x) = (algebraMap D K a) • ι x := by
            rw [map_smul, algebraMap_smul]
          rw [hι_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
          ring
        rw [hsm]
        exact IsLocalization.isInteger_smul (hx j) }
  have hGoodTop : GoodSub = ⊤ := by
    rw [eq_top_iff, ← hT, Submodule.span_le]
    intro m hm j
    exact hc (m, j) (Finset.mem_product.mpr ⟨hm, Finset.mem_univ j⟩)
  have hAll : ∀ (x : M) (j : Fin r), ∃ d : D, algebraMap D K d = (c : D) • b.repr (ι x) j := by
    intro x j
    have hx : x ∈ GoodSub := hGoodTop ▸ Submodule.mem_top
    obtain ⟨d, hd⟩ := hx j
    exact ⟨d, hd⟩
  choose fFun hfFun using hAll
  have hK_inj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  let f : M →ₗ[D] (Fin r → D) :=
    { toFun := fFun
      map_add' := fun x y => by
        ext j
        apply hK_inj
        dsimp
        rw [map_add, hfFun, hfFun, hfFun, map_add, map_add, Finsupp.add_apply, smul_add]
      map_smul' := fun a x => by
        ext j
        apply hK_inj
        have hι_smul : ι (a • x) = (algebraMap D K a) • ι x := by
          rw [map_smul, algebraMap_smul]
        dsimp
        rw [map_mul, hfFun, hfFun, hι_smul,
          map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
        ring }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hι_inj
    rw [map_zero]
    apply b.repr.injective
    rw [map_zero]
    ext j
    have hj : algebraMap D K (fFun x j) = 0 := by
      have := congr_fun hx j
      change fFun x j = 0 at this
      rw [this, map_zero]
    rw [hfFun x j, Algebra.smul_def] at hj
    have hc_ne : algebraMap D K (c : D) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
    exact (mul_eq_zero.mp hj).resolve_left hc_ne
  have : Module.Finite D (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  obtain ⟨m, ⟨bN⟩⟩ :=
    fg_submodule_pi_exists_fin_basis r (LinearMap.range f)
      (Module.Finite.iff_fg.mp inferInstance)
  exact ⟨m, ⟨bN.map (LinearEquiv.ofInjective f hf_inj).symm⟩⟩

/-- Every finitely generated torsion-free module over a Bézout domain is free. -/
theorem fgTorsionFree_isFree (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] [Module.Finite D M] [Module.IsTorsionFree D M] :
    Module.Free D M := by
  obtain ⟨_, ⟨b⟩⟩ := fgTorsionFree_exists_fin_basis D M
  exact Module.Free.of_basis b

/-- Over a Bézout domain, a finitely generated module is free if and only if it is
projective. -/
theorem fg_free_iff_projective (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] [Module.Finite D M] :
    Module.Free D M ↔ Module.Projective D M := by
  constructor
  · intro _
    exact inferInstance
  · intro hproj
    obtain ⟨s, hs⟩ := hproj.out
    have htf : Module.IsTorsionFree D M := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro a m ham
      by_cases ha : a = 0
      · exact Or.inl ha
      · refine Or.inr ?_
        have hs0 : a • s m = 0 := by
          rw [← LinearMap.map_smul, ham, map_zero]
        have hs_eq : s m = 0 := by
          ext x
          have hax : a * s m x = 0 := by
            have := congrArg (fun f : M →₀ D => f x) hs0
            simpa [Finsupp.smul_apply, smul_eq_mul] using this
          exact (mul_eq_zero.mp hax).resolve_left ha
        calc
          m = Finsupp.linearCombination D id (s m) := (hs m).symm
          _ = Finsupp.linearCombination D id 0 := by rw [hs_eq]
          _ = 0 := map_zero _
    exact fgTorsionFree_isFree D M

/-- Over a Bézout domain, a finitely generated module is free if and only if it is
torsion-free. -/
theorem fg_free_iff_isTorsionFree (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] [Module.Finite D M] :
    Module.Free D M ↔ Module.IsTorsionFree D M := by
  constructor
  · intro _
    exact (Module.Free.chooseBasis D M).isTorsionFree
  · intro _
    exact fgTorsionFree_isFree D M

/-- Four-way equivalence for finitely generated modules over a Bézout domain: freeness,
projectivity, torsion-freeness, and flatness all coincide. -/
theorem fg_module_tfae (D : Type u) [CommRing D] [IsDomain D] [IsBezout D]
    (M : Type v) [AddCommGroup M] [Module D M] [Module.Finite D M] :
    List.TFAE [Module.Free D M, Module.Projective D M, Module.IsTorsionFree D M,
      Module.Flat D M] := by
  have h12 : Module.Free D M ↔ Module.Projective D M := fg_free_iff_projective D M
  have h13 : Module.Free D M ↔ Module.IsTorsionFree D M := fg_free_iff_isTorsionFree D M
  have h43 : Module.Flat D M ↔ Module.IsTorsionFree D M := flat_iff_isTorsionFree M
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 3 ↔ 4 := h43.symm
  tfae_finish

/-! ## Section 5: Stern's Distributive Ideal Lattice and Non-Coprime CRT -/

/-- **Stern's distributivity theorem** (meet over join): in any commutative Bézout ring, the
ideal lattice satisfies `I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)`. -/
theorem ideal_inf_sup_eq_sup_inf {R : Type u} [CommRing R] [IsBezout R]
    (I J K : Ideal R) : I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨hxI, hxJK⟩
    obtain ⟨y, hyJ, z, hzK, hyzx⟩ := Submodule.mem_sup.mp hxJK
    have hpr : (Ideal.span ({y, z} : Set R) : Ideal R).IsPrincipal :=
      (IsBezout.iff_span_pair_isPrincipal.mp inferInstance) y z
    obtain ⟨d, hd⟩ := hpr.principal
    rw [Ideal.submodule_span_eq] at hd
    have hy_mem : y ∈ (Ideal.span {d} : Ideal R) := by
      rw [← hd]
      exact Ideal.subset_span (Set.mem_insert y {z})
    have hz_mem : z ∈ (Ideal.span {d} : Ideal R) := by
      rw [← hd]
      exact Ideal.subset_span (Set.mem_insert_of_mem y (Set.mem_singleton z))
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy_mem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hz_mem
    have hd_mem : d ∈ (Ideal.span ({y, z} : Set R) : Ideal R) := by
      rw [hd]
      exact Ideal.subset_span rfl
    rw [Ideal.mem_span_pair] at hd_mem
    obtain ⟨u, v, huv⟩ := hd_mem
    have hx1I : u * a * x ∈ I := I.mul_mem_left (u * a) hxI
    have hx1J : u * a * x ∈ J := by
      have heq : u * a * x = (u * (a + b)) * y := by
        rw [← hyzx, ha, hb]
        ring
      rw [heq]
      exact J.mul_mem_left (u * (a + b)) hyJ
    have hx2I : v * b * x ∈ I := I.mul_mem_left (v * b) hxI
    have hx2K : v * b * x ∈ K := by
      have heq : v * b * x = (v * (a + b)) * z := by
        rw [← hyzx, ha, hb]
        ring
      rw [heq]
      exact K.mul_mem_left (v * (a + b)) hzK
    have hsum : u * a * x + v * b * x = x := by
      calc
        u * a * x + v * b * x = (a + b) * (u * y + v * z) := by
          rw [← hyzx, ha, hb]
          ring
        _ = (a + b) * d := by rw [huv]
        _ = y + z := by rw [ha, hb]; ring
        _ = x := hyzx
    exact Submodule.mem_sup.mpr ⟨u * a * x, ⟨hx1I, hx1J⟩, v * b * x, ⟨hx2I, hx2K⟩, hsum⟩
  · exact sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right)

/-- Dual Stern distributivity (join over meet): in any commutative Bézout ring,
`(I ⊔ J) ⊓ (I ⊔ K) = I ⊔ (J ⊓ K)`. -/
theorem ideal_sup_inf_eq_inf_sup {R : Type u} [CommRing R] [IsBezout R]
    (I J K : Ideal R) : (I ⊔ J) ⊓ (I ⊔ K) = I ⊔ (J ⊓ K) := by
  calc
    (I ⊔ J) ⊓ (I ⊔ K) = ((I ⊔ J) ⊓ I) ⊔ ((I ⊔ J) ⊓ K) :=
      ideal_inf_sup_eq_sup_inf (I ⊔ J) I K
    _ = I ⊔ (K ⊓ (I ⊔ J)) := by
      rw [inf_eq_right.mpr le_sup_left, inf_comm (I ⊔ J) K]
    _ = I ⊔ ((K ⊓ I) ⊔ (K ⊓ J)) := by
      rw [ideal_inf_sup_eq_sup_inf K I J]
    _ = (I ⊔ (K ⊓ I)) ⊔ (J ⊓ K) := by
      rw [sup_assoc, inf_comm K J]
    _ = I ⊔ (J ⊓ K) := by
      have hKI : I ⊔ (K ⊓ I) = I := sup_eq_left.mpr inf_le_right
      rw [hKI]

/-- Finite Stern distributivity: in a commutative Bézout ring, joining with an ideal `I`
distributes over any finite intersection of ideals `s.inf J`. -/
theorem ideal_sup_finset_inf {R : Type u} [CommRing R] [IsBezout R]
    {ι : Type*} (s : Finset ι) (I : Ideal R) (J : ι → Ideal R) :
    I ⊔ s.inf J = s.inf (fun i => I ⊔ J i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert k t _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih, ideal_sup_inf_eq_inf_sup]

end IsBezout

namespace Ideal

/-- Two-ideal Chinese Remainder Theorem (without coprimality): a simultaneous solution to
`x - a ∈ I` and `x - b ∈ J` exists if and only if `a - b ∈ I ⊔ J`. -/
theorem exists_forall_sub_mem_pair_iff {R : Type u} [CommRing R] (I J : Ideal R)
    (a b : R) :
    (∃ x : R, x - a ∈ I ∧ x - b ∈ J) ↔ a - b ∈ I ⊔ J := by
  constructor
  · rintro ⟨x, hI, hJ⟩
    have heq : a - b = -(x - a) + (x - b) := by ring
    rw [heq]
    exact Submodule.mem_sup.mpr ⟨-(x - a), I.neg_mem hI, x - b, hJ, rfl⟩
  · intro hab
    obtain ⟨u, huI, v, hvJ, huv⟩ := Submodule.mem_sup.mp hab
    refine ⟨a - u, ?_, ?_⟩
    · have : a - u - a = -u := by ring
      rw [this]
      exact I.neg_mem huI
    · have : a - u - b = v := by
        calc
          a - u - b = (a - b) - u := by ring
          _ = (u + v) - u := by rw [← huv]
          _ = v := by ring
      rw [this]
      exact hvJ

end Ideal

namespace IsBezout

/-- **Generalized Chinese Remainder Theorem** (non-coprime, `Finset` form) in a commutative
Bézout ring: pairwise congruence compatibility `a i - a j ∈ I i ⊔ I j` implies the existence
of a simultaneous solution `x` with `x - a i ∈ I i` for all `i ∈ s`. -/
theorem exists_forall_sub_mem_finset {R : Type u} [CommRing R] [IsBezout R] {ι : Type*}
    (s : Finset ι) (I : ι → Ideal R) (a : ι → R)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, a i - a j ∈ I i ⊔ I j) :
    ∃ x : R, ∀ i ∈ s, x - a i ∈ I i := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert k t hkt ih =>
    obtain ⟨y, hy⟩ := ih fun i hi j hj =>
      hcompat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hmem_inf : a k - y ∈ t.inf (fun i => I k ⊔ I i) := by
      rw [Finset.inf_eq_iInf]
      refine Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun hi => ?_
      have heq : a k - y = (a k - a i) + -(y - a i) := by ring
      rw [heq]
      refine Ideal.add_mem _
        (hcompat k (Finset.mem_insert_self k t) i (Finset.mem_insert_of_mem hi)) ?_
      exact Ideal.mem_sup_right ((I i).neg_mem (hy i hi))
    rw [← ideal_sup_finset_inf t (I k) I] at hmem_inf
    obtain ⟨x, hxk, hxt⟩ :=
      (Ideal.exists_forall_sub_mem_pair_iff (I k) (t.inf I) (a k) y).mpr hmem_inf
    refine ⟨x, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hxk
    · have hxy_i : x - y ∈ I i := (Finset.inf_le hit : t.inf I ≤ I i) hxt
      have heq : x - a i = (x - y) + (y - a i) := by ring
      rw [heq]
      exact (I i).add_mem hxy_i (hy i hit)

/-- Equivalence form of the generalized non-coprime Chinese Remainder Theorem over any
`Finset` in a commutative Bézout ring. -/
theorem exists_forall_sub_mem_finset_iff {R : Type u} [CommRing R] [IsBezout R] {ι : Type*}
    (s : Finset ι) (I : ι → Ideal R) (a : ι → R) :
    (∃ x : R, ∀ i ∈ s, x - a i ∈ I i) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i - a j ∈ I i ⊔ I j := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    exact (Ideal.exists_forall_sub_mem_pair_iff (I i) (I j) (a i) (a j)).mp ⟨x, hx i hi, hx j hj⟩
  · exact exists_forall_sub_mem_finset s I a

/-- Generalized non-coprime Chinese Remainder Theorem for `Fin n`-indexed families of ideals
in a commutative Bézout ring. -/
theorem exists_forall_sub_mem_fin_iff {R : Type u} [CommRing R] [IsBezout R] {n : ℕ}
    (I : Fin n → Ideal R) (a : Fin n → R) :
    (∃ x : R, ∀ i : Fin n, x - a i ∈ I i) ↔
      ∀ i j : Fin n, a i - a j ∈ I i ⊔ I j := by
  simpa using exists_forall_sub_mem_finset_iff (Finset.univ : Finset (Fin n)) I a

end IsBezout

namespace Ideal

/-- Uniqueness of simultaneous CRT solutions modulo the intersection of the ideals. -/
theorem sub_mem_finset_inf_of_forall_sub_mem {R : Type u} [CommRing R] {ι : Type*}
    (s : Finset ι) (I : ι → Ideal R) (a : ι → R) {x₁ x₂ : R}
    (hx₁ : ∀ i ∈ s, x₁ - a i ∈ I i) (hx₂ : ∀ i ∈ s, x₂ - a i ∈ I i) :
    x₁ - x₂ ∈ s.inf I := by
  rw [Finset.inf_eq_iInf]
  refine Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun hi => ?_
  have heq : x₁ - x₂ = (x₁ - a i) - (x₂ - a i) := by ring
  rw [heq]
  exact (I i).sub_mem (hx₁ i hi) (hx₂ i hi)

end Ideal

namespace Int

/-- Concrete non-coprime CRT witness over `ℤ`: the pairwise non-coprime system
`x ≡ 3 (mod 6)`, `x ≡ 7 (mod 10)`, `x ≡ 12 (mod 15)` is pairwise compatible and solved by
`x = 27`. -/
private theorem exists_forall_sub_mem_noncoprime_witness :
    let I : Fin 3 → Ideal ℤ := ![Ideal.span {6}, Ideal.span {10}, Ideal.span {15}]
    let a : Fin 3 → ℤ := ![3, 7, 12]
    (I 0 ⊔ I 1 ≠ ⊤) ∧ (I 0 ⊔ I 2 ≠ ⊤) ∧ (I 1 ⊔ I 2 ≠ ⊤) ∧
      (∀ i j : Fin 3, a i - a j ∈ I i ⊔ I j) ∧
      (∃ x : ℤ, ∀ i : Fin 3, x - a i ∈ I i) := by
  intro I a
  have hnot01 : I 0 ⊔ I 1 ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span ({6} : Set ℤ) ⊔ Ideal.span ({10} : Set ℤ) := by
      simpa [I] using htop ▸ Submodule.mem_top (x := (1 : ℤ))
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hv
    omega
  have hnot02 : I 0 ⊔ I 2 ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span ({6} : Set ℤ) ⊔ Ideal.span ({15} : Set ℤ) := by
      simpa [I] using htop ▸ Submodule.mem_top (x := (1 : ℤ))
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hv
    omega
  have hnot12 : I 1 ⊔ I 2 ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span ({10} : Set ℤ) ⊔ Ideal.span ({15} : Set ℤ) := by
      simpa [I] using htop ▸ Submodule.mem_top (x := (1 : ℤ))
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hv
    omega
  have hsol : ∃ x : ℤ, ∀ i : Fin 3, x - a i ∈ I i := by
    refine ⟨27, fun i => ?_⟩
    fin_cases i
    · change (27 : ℤ) - 3 ∈ Ideal.span ({6} : Set ℤ)
      exact Ideal.mem_span_singleton.mpr ⟨4, by norm_num⟩
    · change (27 : ℤ) - 7 ∈ Ideal.span ({10} : Set ℤ)
      exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
    · change (27 : ℤ) - 12 ∈ Ideal.span ({15} : Set ℤ)
      exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
  exact ⟨hnot01, hnot02, hnot12, (IsBezout.exists_forall_sub_mem_fin_iff I a).mp hsol, hsol⟩

end Int

namespace IsBezout

/-! ## Section 6: Chain Conditions and PID Characterizations -/

/-- A commutative Bézout ring is Noetherian if and only if it is a principal ideal ring. -/
theorem isNoetherianRing_iff_isPrincipalIdealRing (R : Type u) [CommRing R] [IsBezout R] :
    IsNoetherianRing R ↔ IsPrincipalIdealRing R := by
  constructor
  · intro hNoeth
    exact ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  · intro hPID
    exact PrincipalIdealRing.isNoetherianRing

/-- A Bézout domain satisfies the ascending chain condition on principal ideals (ACCP) if and
only if it is a principal ideal domain. -/
theorem wellFoundedOn_isPrincipal_iff_isPrincipalIdealRing (D : Type u) [CommRing D] [IsDomain D]
    [IsBezout D] :
    {I : Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·) ↔ IsPrincipalIdealRing D := by
  constructor
  · intro haccp
    have : WfDvdMonoid D := WfDvdMonoid.of_setOfPred_isPrincipal_wellFoundedOn_gt haccp
    exact ((IsBezout.tfae (R := D)).out 2 4).mpr this
  · intro hPID
    have : WfDvdMonoid D := ((IsBezout.tfae (R := D)).out 2 4).mp hPID
    exact Ideal.setOfPred_isPrincipal_wellFoundedOn_gt

/-- A Bézout domain has well-founded strict divisibility (`WfDvdMonoid`) if and only if it
is a principal ideal domain. -/
theorem wfDvdMonoid_iff_isPrincipalIdealRing (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    WfDvdMonoid D ↔ IsPrincipalIdealRing D :=
  ((IsBezout.tfae (R := D)).out 2 4).symm

/-- Five-way equivalence for a Bézout domain: being a PID, being Noetherian, being a UFD,
having well-founded strict divisibility, and satisfying ACCP on principal ideals are all
equivalent. -/
theorem pid_tfae (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    List.TFAE [IsPrincipalIdealRing D, IsNoetherianRing D, UniqueFactorizationMonoid D,
      WfDvdMonoid D, {I : Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)] := by
  have h4 := IsBezout.tfae (R := D)
  tfae_have 1 ↔ 2 := h4.out 2 1
  tfae_have 1 ↔ 3 := h4.out 2 3
  tfae_have 1 ↔ 4 := h4.out 2 4
  tfae_have 1 ↔ 5 := (wellFoundedOn_isPrincipal_iff_isPrincipalIdealRing D).symm
  tfae_finish

end IsBezout

end PaperLib
